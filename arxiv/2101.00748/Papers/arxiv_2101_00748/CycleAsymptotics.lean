module

/- Source paper attribution (adapted work):
   Adapted from: Alex Iosevich, Gail Jardine, and Brian McDonald, "Cycles of arbitrary length in
   distance graphs on F_q^d", arXiv:2101.00748 (v1), https://arxiv.org/abs/2101.00748.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2101_00748.Defs

import Papers.arxiv_2101_00748.DotProductPaths
import Papers.arxiv_2101_00748.FunctionalCycleBounds
import Papers.arxiv_2101_00748.SphereFourier
import Papers.arxiv_2101_00748.DistPathsAndPinned

/-!
# Cycle-Count Asymptotics in Finite-Field Distance and Dot-Product Graphs

Asymptotic estimates for distance and dot-product cycle counts `distCycleCount` and
`prodCycleCount` over $F^d$ (`arXiv:2101.00748v1`), without `[DecidableEq F]`:

- Inductive error bounds and doubled-main-term bounds under the explicit density condition.
- Even-cycle upper bounds `evenCycleConst` with exponent `psiExp`.
- Polynomial-saving asymptotic bounds for `5 ≤ n` and `4 ≤ n`.
- Near-threshold slack variants (`abs_distCycleCount_sub_le_near`, `abs_prodCycleCount_sub_le_near`)
  with constant `cycleErrConst n - 1` for subset pruning.

## Source correspondence

- `main.tex` (`arXiv:2101.00748v1`):
  - Section 1 & Section 3 (, `main.tex:147-174, 683-725`):
    `abs_distCycleCount_four_sub_le`, `abs_distCycleCount_five_sub_le`,
    `abs_distCycleCount_sub_le_of_six_le`, `distCycleCount_le_two_mul_of_main_hyp`, and their
    dot-product counterparts.
  - Section 3 (, `main.tex:727-751`):
    `distCycleCount_two_mul_le_evenCycleConst`, `prodCycleCount_two_mul_le_evenCycleConst`.
  - Section 1 & Section 3 (, `main.tex:176-194, 752-794`):
    `abs_distCycleCount_sub_le_of_five_le`, `abs_prodCycleCount_sub_le_of_five_le`.
  - Section 4 (, `main.tex:801-816`):
    `abs_distCycleCount_sub_le_cor`, `abs_prodCycleCount_sub_le_cor`, and near-threshold slack
    companions `abs_distCycleCount_sub_le_near`, `abs_prodCycleCount_sub_le_near`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2101_00748

/-! ### 1. Real analytic, exponent, and cycle-step helpers -/

section CycleHelpers

private lemma two_div_log_two_lt_four : 2 / Real.log 2 < 4 := by
  have hsq : (9 / 16 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg, show -(1 / 2 : ℝ) = (2 : ℕ) * -(1 / 4 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (9 / 16 : ℝ) = (3 / 4) ^ 2) ▸ pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]) 2
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    nlinarith [hsq, Real.exp_pos (1 / 2 : ℝ), mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne']
  rw [div_lt_iff₀ (Real.log_pos one_lt_two)]
  linarith [(Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp]

private lemma four_mul_div_log_two_le (b : ℕ) : 4 * (b : ℝ) / Real.log 2 ≤ 8 * (b : ℝ) := by
  have h4 : 4 / Real.log 2 < 8 := by
    rw [show (4 : ℝ) / Real.log 2 = 2 * (2 / Real.log 2) by ring]
    linarith [two_div_log_two_lt_four]
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right h4.le (Nat.cast_nonneg b)

private lemma gammaExp_le_neg_half {d : ℕ} (hd : 2 ≤ d) : gammaExp d ≤ -(1 / 2 : ℝ) := by
  by_cases h2 : d = 2
  · rw [h2, gammaExp_two]; norm_num
  · rw [gammaExp_of_ne_two h2]
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
    linarith

private lemma rpow_gammaExp_le_rpow_neg_half {q : ℝ} (hq : 1 ≤ q) {d : ℕ} (hd : 2 ≤ d) :
    q ^ gammaExp d ≤ q ^ (-(1 / 2 : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le hq (gammaExp_le_neg_half hd)

private lemma exists_nat_rpow_neg_le {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ q : ℕ, Q₀ ≤ q → (q : ℝ) ^ (-r) ≤ ε := by
  refine ⟨max 2 (Nat.ceil (Real.exp (Real.log (1 / ε) / r))), le_max_left _ _, fun q hq ↦ ?_⟩
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_max_left _ _).trans hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hexp_le : Real.exp (Real.log (1 / ε) / r) ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hq)
  have hlog_le : Real.log (1 / ε) / r ≤ Real.log (q : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at this
  have hrlog : Real.log (1 / ε) ≤ r * Real.log (q : ℝ) := by
    rw [mul_comm]; exact (div_le_iff₀ hr).mp hlog_le
  have hneg : -(r * Real.log (q : ℝ)) ≤ Real.log ε := by
    rw [one_div, Real.log_inv] at hrlog; linarith
  calc
    (q : ℝ) ^ (-r) = Real.exp (Real.log (q : ℝ) * (-r)) := Real.rpow_def_of_pos hq_pos (-r)
    _ = Real.exp (-(r * Real.log (q : ℝ))) := by ring_nf
    _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr hneg
    _ = ε := Real.exp_log hε

private lemma le_mul_rpow_of_rpow_neg_le {q r c ε : ℝ} (hq : 0 < q) (hc : 0 < c)
    (h : q ^ (-r) ≤ ε / c) : c ≤ ε * q ^ r := by
  have hqr : 0 < q ^ r := Real.rpow_pos_of_pos hq r
  rw [Real.rpow_neg hq.le] at h
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hc.le) hqr.le
  rwa [mul_div_cancel₀ _ hc.ne', mul_assoc, inv_mul_cancel₀ hqr.ne', mul_one] at h1

private lemma mul_rpow_neg_le_of_le {q r c ε : ℝ} (hc : 0 < c) (h : q ^ (-r) ≤ ε / c) :
    c * q ^ (-r) ≤ ε :=
  (mul_le_mul_of_nonneg_left h hc.le).trans_eq (mul_div_cancel₀ _ hc.ne')

private lemma rpow_half_sq {q : ℝ} (hq : 0 < q) (x : ℝ) : (q ^ (x / 2)) ^ 2 = q ^ x := by
  rw [← Real.rpow_natCast (q ^ (x / 2)) 2, ← Real.rpow_mul hq.le]; congr 1; norm_num

private lemma threshold_of_scaled {q M c α K : ℝ} {d : ℕ} (hq : 0 < q) (hc : 19 / 20 ≤ c)
    (hM : c * q ^ (((d : ℝ) + 2 - α) / 2) ≤ M)
    (hQ : K ≤ (19 / 20 : ℝ) * q ^ ((1 - α) / 2)) :
    K * q ^ (((d : ℝ) + 1) / 2) ≤ M := by
  have hQ_nn : 0 ≤ q ^ (((d : ℝ) + 1) / 2) := (Real.rpow_pos_of_pos hq _).le
  have hsplit : q ^ (((d : ℝ) + 2 - α) / 2) = q ^ (((d : ℝ) + 1) / 2) * q ^ ((1 - α) / 2) := by
    rw [← Real.rpow_add hq]; congr 1; ring
  calc
    K * q ^ (((d : ℝ) + 1) / 2)
        ≤ ((19 / 20 : ℝ) * q ^ ((1 - α) / 2)) * q ^ (((d : ℝ) + 1) / 2) :=
          mul_le_mul_of_nonneg_right hQ hQ_nn
    _ ≤ (c * q ^ ((1 - α) / 2)) * q ^ (((d : ℝ) + 1) / 2) := by gcongr
    _ = c * q ^ (((d : ℝ) + 2 - α) / 2) := by rw [hsplit]; ring
    _ ≤ M := hM

private lemma rpow_div_sq_le_of_scaled {q M c y x : ℝ} (hq : 0 < q) (hc : 19 / 20 ≤ c)
    (hM : c * q ^ (y / 2) ≤ M) :
    q ^ x / M ^ 2 ≤ (400 / 361 : ℝ) * q ^ (x - y) := by
  have hqy : 0 < q ^ y := Real.rpow_pos_of_pos hq y
  have hM2 : (361 / 400 : ℝ) * q ^ y ≤ M ^ 2 := by
    have hc2 : (361 / 400 : ℝ) ≤ c ^ 2 := by nlinarith
    have hpow : (c * q ^ (y / 2)) ^ 2 = c ^ 2 * q ^ y := by rw [mul_pow, rpow_half_sq hq]
    exact (mul_le_mul_of_nonneg_right hc2 hqy.le).trans
      (hpow ▸ pow_le_pow_left₀ (by positivity) hM 2)
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hM2), Real.rpow_sub hq]
  calc
    q ^ x = (400 / 361 : ℝ) * (q ^ x / q ^ y) * ((361 / 400 : ℝ) * q ^ y) := by
      field_simp [hqy.ne']
    _ ≤ (400 / 361 : ℝ) * (q ^ x / q ^ y) * M ^ 2 := by gcongr

private lemma rpow_div_le_of_scaled {q M c y x : ℝ} (hq : 0 < q) (hc : 19 / 20 ≤ c)
    (hM : c * q ^ y ≤ M) :
    q ^ x / M ≤ (20 / 19 : ℝ) * q ^ (x - y) := by
  have hqy : 0 < q ^ y := Real.rpow_pos_of_pos hq y
  have hM_lo : (19 / 20 : ℝ) * q ^ y ≤ M :=
    (mul_le_mul_of_nonneg_right hc hqy.le).trans hM
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hM_lo), Real.rpow_sub hq]
  calc
    q ^ x = (20 / 19 : ℝ) * (q ^ x / q ^ y) * ((19 / 20 : ℝ) * q ^ y) := by
      field_simp [hqy.ne']
    _ ≤ (20 / 19 : ℝ) * (q ^ x / q ^ y) * M := by gcongr

private lemma twelve_rpow_gammaExp_le {q : ℝ} (hq1 : 1 ≤ q) {d : ℕ} (hd : 2 ≤ d)
    {s : ℝ} (h12 : q ^ (-(1 / 2 - s)) ≤ (1 / 2 : ℝ) / 12) :
    12 * q ^ gammaExp d ≤ (1 / 2 : ℝ) * q ^ (-s) := by
  have hq : 0 < q := by linarith
  have hgam := rpow_gammaExp_le_rpow_neg_half hq1 hd
  have hsplit : q ^ (-(1 / 2 : ℝ)) = q ^ (-(1 / 2 - s)) * q ^ (-s) := by
    rw [← Real.rpow_add hq]; congr 1; ring
  have h1 := mul_rpow_neg_le_of_le (by norm_num : (0 : ℝ) < 12) h12
  calc
    12 * q ^ gammaExp d ≤ 12 * (q ^ (-(1 / 2 - s)) * q ^ (-s)) := by
        gcongr; exact hsplit ▸ hgam
    _ = (12 * q ^ (-(1 / 2 - s))) * q ^ (-s) := by ring
    _ ≤ (1 / 2 : ℝ) * q ^ (-s) := by gcongr

private lemma coef_Q_div_M_le {q M c y x s r : ℝ} (hq : 0 < q) (hc : 19 / 20 ≤ c)
    (hM : c * q ^ y ≤ M) {K : ℝ} (hK : 0 < K) (hxy : x - y = -(r + s))
    (hr : q ^ (-r) ≤ (1 / 2 : ℝ) / (K * (20 / 19))) :
    K * q ^ x / M ≤ (1 / 2 : ℝ) * q ^ (-s) := by
  have hqm : q ^ x / M ≤ (20 / 19 : ℝ) * q ^ (-(r + s)) :=
    hxy ▸ rpow_div_le_of_scaled hq hc hM
  have hsplit : q ^ (-(r + s)) = q ^ (-r) * q ^ (-s) := by
    rw [← Real.rpow_add hq]; congr 1; ring
  have hK' := mul_rpow_neg_le_of_le (by positivity : 0 < K * (20 / 19)) hr
  rw [mul_div_assoc]
  calc
    K * (q ^ x / M) ≤ K * ((20 / 19 : ℝ) * (q ^ (-r) * q ^ (-s))) := by
        gcongr; rw [← hsplit]; exact hqm
    _ = (K * (20 / 19 : ℝ) * q ^ (-r)) * q ^ (-s) := by ring
    _ ≤ (1 / 2 : ℝ) * q ^ (-s) := by gcongr

private lemma cycle_step_finish {X lhs t1 t2 t3 t2' err : ℝ}
    (hstep : lhs ≤ X * (t1 + t3) + t2) (ht2 : t2 ≤ X * t2')
    (herr : t1 + t3 + t2' ≤ err) (hX : 0 ≤ X) : lhs ≤ X * err := by
  have h1 : X * (t1 + t3) + t2 ≤ X * (t1 + t3 + t2') := by linarith
  have h2 : X * (t1 + t3 + t2') ≤ X * err := mul_le_mul_of_nonneg_left herr hX
  linarith

private lemma c2_scaled {q M c2 : ℝ} (hq : 0 < q) (h : c2 ≤ 2 * M ^ 2 / q) :
    c2 ≤ 2 * (M ^ (2 * 1) / q ^ (2 * 1)) * q ^ (1 : ℝ) := by
  rw [mul_one, Real.rpow_one]
  exact h.trans_eq (by field_simp [hq.ne'])

private lemma cycle_prod_sq_le {q M c₁ c₂ A₁ A₂ A e₁ e₂ : ℝ} {a b : ℕ}
    (hq : 0 < q) (hM : 0 ≤ M) (hc₂ : 0 ≤ c₂) (hA₁ : 0 ≤ A₁)
    (h₁ : c₁ ≤ A₁ * (M ^ (2 * a) / q ^ (2 * a)) * q ^ e₁)
    (h₂ : c₂ ≤ A₂ * (M ^ (2 * b) / q ^ (2 * b)) * q ^ e₂)
    (hA : A₁ * A₂ ≤ A ^ 2) :
    c₁ * c₂ ≤ (A * (M ^ (a + b) / q ^ (a + b)) * q ^ ((e₁ + e₂) / 2)) ^ 2 := by
  have hMp : M ^ (2 * a) * M ^ (2 * b) = (M ^ (a + b)) ^ 2 := by
    rw [← pow_add, ← pow_mul]; congr 1; omega
  have hqp : q ^ (2 * a) * q ^ (2 * b) = (q ^ (a + b)) ^ 2 := by
    rw [← pow_add, ← pow_mul]; congr 1; omega
  have hq_eq : q ^ e₁ * q ^ e₂ = (q ^ ((e₁ + e₂) / 2)) ^ 2 := by
    rw [← Real.rpow_add hq, rpow_half_sq hq]
  calc
    c₁ * c₂ ≤ (A₁ * (M ^ (2 * a) / q ^ (2 * a)) * q ^ e₁) *
        (A₂ * (M ^ (2 * b) / q ^ (2 * b)) * q ^ e₂) :=
        mul_le_mul h₁ h₂ hc₂ (by positivity)
    _ = (A₁ * A₂) * ((M ^ (a + b) / q ^ (a + b)) ^ 2) * (q ^ ((e₁ + e₂) / 2)) ^ 2 := by
        rw [div_pow, ← hMp, ← hqp, ← hq_eq]; ring
    _ ≤ _ := by rw [mul_pow, mul_pow]; gcongr

private lemma cycle_sqrt_step_le {q M c₁ c₂ A e K : ℝ} {d a b : ℕ}
    (hq : 0 < q) (hM : 0 < M) (hA : 0 ≤ A)
    (hprod : c₁ * c₂ ≤ (A * (M ^ (a + b) / q ^ (a + b)) * q ^ e) ^ 2)
    (hK : 4 * A * (q ^ ((d + 1 : ℕ) : ℝ) * q ^ e / M ^ 2) ≤ K) (hd : 1 ≤ d) :
    4 * q ^ (d - 1) * Real.sqrt (c₁ * c₂) ≤
      (M ^ (a + b + 2) / q ^ (a + b + 2)) * K := by
  have hsq : Real.sqrt (c₁ * c₂) ≤ A * (M ^ (a + b) / q ^ (a + b)) * q ^ e :=
    (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
  have hMp : M ^ (a + b + 2) = M ^ (a + b) * M ^ 2 := by rw [← pow_add]
  have hqp : q ^ (a + b + 2) = q ^ (a + b) * q ^ 2 := by rw [← pow_add]
  have hqd : q ^ (d - 1) * q ^ 2 = q ^ ((d + 1 : ℕ) : ℝ) := by
    rw [← pow_add, Real.rpow_natCast]; congr 1; omega
  have h1 : 4 * q ^ (d - 1) * Real.sqrt (c₁ * c₂) ≤
      (M ^ (a + b + 2) / q ^ (a + b + 2)) *
        (4 * A * (q ^ ((d + 1 : ℕ) : ℝ) * q ^ e / M ^ 2)) := by
    calc
      4 * q ^ (d - 1) * Real.sqrt (c₁ * c₂)
          ≤ 4 * q ^ (d - 1) * (A * (M ^ (a + b) / q ^ (a + b)) * q ^ e) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (M ^ (a + b + 2) / q ^ (a + b + 2)) *
            (4 * A * ((q ^ (d - 1) * q ^ 2) * q ^ e / M ^ 2)) := by
          rw [hMp, hqp]; field_simp [hq.ne', hM.ne']
      _ = _ := by rw [hqd]
  exact h1.trans (mul_le_mul_of_nonneg_left hK (by positivity))

private lemma distCycleCount_eq_zero_of_card_zero {F : Type*} [Ring F] {d n : ℕ} (hn : 1 ≤ n)
    {E : Finset (Fin d → F)} (hE : E.card = 0) (t : F) :
    (distCycleCount E t n : ℝ) = 0 := by
  obtain rfl : E = ∅ := Finset.card_eq_zero.mp hE
  rw [distCycleCount_def]
  have hempty :
      {x : Fin n → Fin d → F | IsDistCycleTuple (∅ : Finset (Fin d → F)) t n x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hx
    rw [isDistCycleTuple_def] at hx
    exact Finset.notMem_empty _ (hx.1 ⟨0, hn⟩)
  rw [hempty, Set.ncard_empty, Nat.cast_zero]

private lemma prodCycleCount_eq_zero_of_card_zero {F : Type*} [Semiring F] {d n : ℕ} (hn : 1 ≤ n)
    {E : Finset (Fin d → F)} (hE : E.card = 0) (t : F) :
    (prodCycleCount E t n : ℝ) = 0 := by
  obtain rfl : E = ∅ := Finset.card_eq_zero.mp hE
  rw [prodCycleCount_def]
  have hempty :
      {x : Fin n → Fin d → F | IsProdCycleTuple (∅ : Finset (Fin d → F)) t n x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hx
    rw [isProdCycleTuple_def] at hx
    exact Finset.notMem_empty _ (hx.1 ⟨0, hn⟩)
  rw [hempty, Set.ncard_empty, Nat.cast_zero]

private lemma abs_cycle_step_le {q M : ℝ} {d a b : ℕ} {γ : ℝ} (P C : ℕ → ℝ)
    (hq : 0 < q) (hM : 0 < M) (hP_nonneg : ∀ m, 0 ≤ P m) (hC_nonneg : ∀ m, 0 ≤ C m)
    (hPa : P a ≤ 2 * M ^ (a + 1) / q ^ a) (hPb : P b ≤ 2 * M ^ (b + 1) / q ^ b)
    (hP2a : P (2 * a) ≤ 2 * M ^ (2 * a + 1) / q ^ (2 * a))
    (hP2b : P (2 * b) ≤ 2 * M ^ (2 * b + 1) / q ^ (2 * b))
    (hPmul : |P a * P b / q ^ 2 - M ^ (a + b + 2) / q ^ (a + b + 2)| ≤
      (8 * (a : ℝ) + 4 * (b : ℝ)) * q ^ (((d : ℝ) + 1) / 2) *
        M ^ (a + b + 1) / q ^ (a + b + 2))
    (hCstep : |C (a + b + 2) - q ^ (-2 : ℤ) * P a * P b| ≤
      3 * q ^ (γ - 2) * P a * P b +
        4 * q ^ (d - 1) * Real.sqrt (C (2 * a) * C (2 * b)) +
        8 * q ^ (((d : ℝ) - 3) / 2) * Real.sqrt (P (2 * a) * P (2 * b))) :
    |C (a + b + 2) - M ^ (a + b + 2) / q ^ (a + b + 2)| ≤
      (M ^ (a + b + 2) / q ^ (a + b + 2)) *
        (12 * q ^ γ +
          (16 + 8 * (a : ℝ) + 4 * (b : ℝ)) * q ^ (((d : ℝ) + 1) / 2) / M) +
        4 * q ^ (d - 1) * Real.sqrt (C (2 * a) * C (2 * b)) := by
  set Q : ℝ := q ^ (((d : ℝ) + 1) / 2)
  have hQ_pos : 0 < Q := Real.rpow_pos_of_pos hq _
  have hzpow : q ^ (-2 : ℤ) * P a * P b = P a * P b / q ^ 2 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]; ring
  have htri : |C (a + b + 2) - M ^ (a + b + 2) / q ^ (a + b + 2)| ≤
      |C (a + b + 2) - q ^ (-2 : ℤ) * P a * P b| +
        |P a * P b / q ^ 2 - M ^ (a + b + 2) / q ^ (a + b + 2)| := by
    rw [hzpow]; exact abs_sub_le _ _ _
  have ht1 : 3 * q ^ (γ - 2) * P a * P b ≤
      (M ^ (a + b + 2) / q ^ (a + b + 2)) * (12 * q ^ γ) := by
    have hmul : P a * P b ≤ (2 * M ^ (a + 1) / q ^ a) * (2 * M ^ (b + 1) / q ^ b) :=
      mul_le_mul hPa hPb (hP_nonneg b) (by positivity)
    have hq2 : q ^ (γ - 2) = q ^ γ / q ^ (2 : ℝ) := Real.rpow_sub hq γ 2
    have h1 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 3 * q ^ (γ - 2))
    refine (by ring : 3 * q ^ (γ - 2) * P a * P b = 3 * q ^ (γ - 2) * (P a * P b)).symm ▸
      h1.trans_eq ?_
    rw [hq2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hMp : M ^ (a + b + 2) = M ^ (a + 1) * M ^ (b + 1) := by rw [← pow_add]; congr 1; omega
    have hqp : q ^ (a + b + 2) = q ^ 2 * q ^ a * q ^ b := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hMp, hqp]; field_simp [hq.ne']; norm_num
  have ht3 : 8 * q ^ (((d : ℝ) - 3) / 2) * Real.sqrt (P (2 * a) * P (2 * b)) ≤
      (M ^ (a + b + 2) / q ^ (a + b + 2)) * (16 * Q / M) := by
    have hmul : P (2 * a) * P (2 * b) ≤ (2 * M ^ (a + b + 1) / q ^ (a + b)) ^ 2 := by
      refine (mul_le_mul hP2a hP2b (hP_nonneg _) (by positivity)).trans_eq ?_
      have hMp : M ^ (2 * a + 1) * M ^ (2 * b + 1) = (M ^ (a + b + 1)) ^ 2 := by
        rw [← pow_add, ← pow_mul]; congr 1; omega
      have hqp : q ^ (2 * a) * q ^ (2 * b) = (q ^ (a + b)) ^ 2 := by
        rw [← pow_add, ← pow_mul]; congr 1; omega
      rw [div_mul_div_comm, mul_mul_mul_comm, div_pow, mul_pow, hMp, hqp]; norm_num
    have hsq : Real.sqrt (P (2 * a) * P (2 * b)) ≤ 2 * M ^ (a + b + 1) / q ^ (a + b) :=
      (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq (by positivity))
    have hqsub : q ^ (((d : ℝ) - 3) / 2) = Q / q ^ 2 := by
      rw [show (((d : ℝ) - 3) / 2) = ((d : ℝ) + 1) / 2 - ((2 : ℕ) : ℝ) by ring,
        Real.rpow_sub hq, Real.rpow_natCast]
    refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
    rw [hqsub, show M ^ (a + b + 2) = M ^ (a + b + 1) * M by rw [pow_succ],
      show q ^ (a + b + 2) = q ^ (a + b) * q ^ 2 by rw [pow_add]]
    field_simp [hq.ne', hM.ne']; ring
  have ht4 : (8 * (a : ℝ) + 4 * (b : ℝ)) * Q * M ^ (a + b + 1) / q ^ (a + b + 2) =
      (M ^ (a + b + 2) / q ^ (a + b + 2)) * ((8 * (a : ℝ) + 4 * (b : ℝ)) * Q / M) := by
    rw [show M ^ (a + b + 2) = M ^ (a + b + 1) * M by rw [pow_succ]]
    field_simp [hq.ne', hM.ne']
  have h2_nn : 0 ≤ 4 * q ^ (d - 1) * Real.sqrt (C (2 * a) * C (2 * b)) := by
    have _ := hC_nonneg (2 * a); positivity
  calc
    |C (a + b + 2) - M ^ (a + b + 2) / q ^ (a + b + 2)|
        ≤ (3 * q ^ (γ - 2) * P a * P b +
            4 * q ^ (d - 1) * Real.sqrt (C (2 * a) * C (2 * b)) +
            8 * q ^ (((d : ℝ) - 3) / 2) * Real.sqrt (P (2 * a) * P (2 * b))) +
            (8 * (a : ℝ) + 4 * (b : ℝ)) * Q * M ^ (a + b + 1) / q ^ (a + b + 2) :=
          htri.trans (add_le_add hCstep hPmul)
    _ ≤ (M ^ (a + b + 2) / q ^ (a + b + 2)) * (12 * q ^ γ) +
          4 * q ^ (d - 1) * Real.sqrt (C (2 * a) * C (2 * b)) +
          (M ^ (a + b + 2) / q ^ (a + b + 2)) * (16 * Q / M) +
          (M ^ (a + b + 2) / q ^ (a + b + 2)) * ((8 * (a : ℝ) + 4 * (b : ℝ)) * Q / M) := by
        linarith [ht1, ht3, ht4, h2_nn]
    _ = (M ^ (a + b + 2) / q ^ (a + b + 2)) *
          (12 * q ^ γ + (16 + 8 * (a : ℝ) + 4 * (b : ℝ)) * Q / M) +
          4 * q ^ (d - 1) * Real.sqrt (C (2 * a) * C (2 * b)) := by ring

private lemma distCycleCount_two_le_of_th {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (hchar : ringChar F ≠ 2) (hd : 2 ≤ d) (ht : t ≠ 0) {E : Finset (Fin d → F)}
    (hth : (4 / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    (distCycleCount E t 2 : ℝ) ≤ 2 * (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) := by
  rw [distCycleCount_two_eq_distPathCount_one]
  have h1 : (2 * ((1 : ℕ) : ℝ) / Real.log 2) ≤ 4 / Real.log 2 :=
    div_le_div_of_nonneg_right (by norm_num) (Real.log_pos one_lt_two).le
  simpa only [pow_one] using distPathCount_le_two_mul_of_le hchar (by omega) ht <|
    (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hth

private lemma prodCycleCount_two_le_of_th {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (ht : t ≠ 0) {E : Finset (Fin d → F)}
    (hth : (4 / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    (prodCycleCount E t 2 : ℝ) ≤ 2 * (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) := by
  rw [prodCycleCount_two_eq_prodPathCount_one]
  have h1 : (((1 : ℕ) : ℝ) / Real.log 2) ≤ 4 / Real.log 2 :=
    div_le_div_of_nonneg_right (by norm_num) (Real.log_pos one_lt_two).le
  simpa only [pow_one] using prodPathCount_le_two_mul_of_le ht <|
    (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hth

private lemma abs_distCycleCount_step_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (hchar : ringChar F ≠ 2) (hd : 2 ≤ d) (ht : t ≠ 0) {E : Finset (Fin d → F)}
    (hEpos : 0 < E.card) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hEth : (4 * (b : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤
      (E.card : ℝ)) :
    |(distCycleCount E t (a + b + 2) : ℝ) -
        (E.card : ℝ) ^ (a + b + 2) / (Fintype.card F : ℝ) ^ (a + b + 2)| ≤
      ((E.card : ℝ) ^ (a + b + 2) / (Fintype.card F : ℝ) ^ (a + b + 2)) *
        (12 * (Fintype.card F : ℝ) ^ gammaExp d +
          (16 + 8 * (a : ℝ) + 4 * (b : ℝ)) *
            (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) +
        4 * (Fintype.card F : ℝ) ^ (d - 1) *
          Real.sqrt ((distCycleCount E t (2 * a) : ℝ) * (distCycleCount E t (2 * b) : ℝ)) := by
  have hb : 1 ≤ b := ha.trans hab
  have hd1 : 1 ≤ d := by omega
  have hQ_nn : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) := by positivity
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hth_m {m : ℕ} (hm : m ≤ 2 * b) :
      (2 * (m : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ) := by
    have hm' : 2 * (m : ℝ) ≤ 4 * (b : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ 4 * b)
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm' hl2_pos.le) hQ_nn).trans hEth
  have hth_b : (2 * (b : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤
      (E.card : ℝ) := hth_m (by omega)
  have hconc := abs_distDoubleSum_sub_le_concise hchar hd ht
    (f := Function.uncurry (distPinnedPathCount E t a))
    (g := Function.uncurry (distPinnedPathCount E t b))
    (fun p ↦ distPinnedPathCount_nonneg E t a p.1 p.2)
    (fun p ↦ distPinnedPathCount_nonneg E t b p.1 p.2)
  simp only [Function.uncurry_apply_pair] at hconc
  rw [← distCycleCount_add_eq_distDoubleSum E t a b, l1Norm_uncurry_distPinnedPathCount,
    l1Norm_uncurry_distPinnedPathCount, l2Norm_uncurry_distPinnedPathCount E t ha,
    l2Norm_uncurry_distPinnedPathCount E t hb, mul_assoc (4 * _),
    ← Real.sqrt_mul (Nat.cast_nonneg _), l2Norm_fstMarginal_distPinnedPathCount,
    l2Norm_sndMarginal_distPinnedPathCount, l2Norm_fstMarginal_distPinnedPathCount,
    l2Norm_sndMarginal_distPinnedPathCount, ← two_mul, ← mul_assoc (4 * _),
    ← Real.sqrt_mul (Nat.cast_nonneg _)] at hconc
  rw [show 4 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 3) / 2) * 2 =
      8 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 3) / 2) by ring] at hconc
  exact abs_cycle_step_le (fun m ↦ (distPathCount E t m : ℝ))
    (fun n ↦ (distCycleCount E t n : ℝ)) (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr hEpos) (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _)
    (distPathCount_le_two_mul_of_le hchar hd1 ht (hth_m (by omega)))
    (distPathCount_le_two_mul_of_le hchar hd1 ht hth_b)
    (distPathCount_le_two_mul_of_le hchar hd1 ht (hth_m (by omega)))
    (distPathCount_le_two_mul_of_le hchar hd1 ht (hth_m (by omega)))
    (abs_mul_distPathCount_div_sq_sub_le hchar hd1 ht ha hab hth_b) hconc

private lemma abs_prodCycleCount_step_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (ht : t ≠ 0) {E : Finset (Fin d → F)} (hEpos : 0 < E.card) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b)
    (hEth : (4 * (b : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤
      (E.card : ℝ)) :
    |(prodCycleCount E t (a + b + 2) : ℝ) -
        (E.card : ℝ) ^ (a + b + 2) / (Fintype.card F : ℝ) ^ (a + b + 2)| ≤
      ((E.card : ℝ) ^ (a + b + 2) / (Fintype.card F : ℝ) ^ (a + b + 2)) *
        (12 * (Fintype.card F : ℝ) ^ gammaExp d +
          (16 + 8 * (a : ℝ) + 4 * (b : ℝ)) *
            (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) +
        4 * (Fintype.card F : ℝ) ^ (d - 1) *
          Real.sqrt ((prodCycleCount E t (2 * a) : ℝ) * (prodCycleCount E t (2 * b) : ℝ)) := by
  have hb : 1 ≤ b := ha.trans hab
  have hQ_nn : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) := by positivity
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hth_m {m : ℕ} (hm : m ≤ 2 * b) :
      ((m : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ) := by
    have hm' : (m : ℝ) ≤ 4 * (b : ℝ) := by exact_mod_cast (by omega : m ≤ 4 * b)
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm' hl2_pos.le) hQ_nn).trans hEth
  have hth_2b : (2 * (b : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤
      (E.card : ℝ) := by
    have hm' : 2 * (b : ℝ) ≤ 4 * (b : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) b]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm' hl2_pos.le) hQ_nn).trans hEth
  have hconc := abs_prodDoubleSum_sub_le_concise ht
    (f := Function.uncurry (prodPinnedPathCount E t a))
    (g := Function.uncurry (prodPinnedPathCount E t b))
    (fun p ↦ prodPinnedPathCount_nonneg E t a p.1 p.2)
    (fun p ↦ prodPinnedPathCount_nonneg E t b p.1 p.2)
  simp only [Function.uncurry_apply_pair] at hconc
  rw [← prodCycleCount_add_eq_prodDoubleSum E t a b, l1Norm_uncurry_prodPinnedPathCount,
    l1Norm_uncurry_prodPinnedPathCount, l2Norm_uncurry_prodPinnedPathCount E t ha,
    l2Norm_uncurry_prodPinnedPathCount E t hb, mul_assoc (4 * _),
    ← Real.sqrt_mul (Nat.cast_nonneg _), l2Norm_fstMarginal_prodPinnedPathCount,
    l2Norm_sndMarginal_prodPinnedPathCount, l2Norm_fstMarginal_prodPinnedPathCount,
    l2Norm_sndMarginal_prodPinnedPathCount, ← two_mul, ← mul_assoc (4 * _),
    ← Real.sqrt_mul (Nat.cast_nonneg _)] at hconc
  rw [show 4 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 3) / 2) * 2 =
      8 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 3) / 2) by ring] at hconc
  exact abs_cycle_step_le (fun m ↦ (prodPathCount E t m : ℝ))
    (fun n ↦ (prodCycleCount E t n : ℝ)) (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr hEpos) (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _)
    (prodPathCount_le_two_mul_of_le ht (hth_m (by omega)))
    (prodPathCount_le_two_mul_of_le ht (hth_m (by omega)))
    (prodPathCount_le_two_mul_of_le ht (hth_m (by omega)))
    (prodPathCount_le_two_mul_of_le ht (hth_m (by omega)))
    (abs_mul_prodPathCount_div_sq_sub_le ht ha hab hth_2b) hconc

end CycleHelpers

/-! ### 2. Inductive bounds under the explicit density hypothesis -/

section MainTheorem

private def MainBound (C : ℕ → ℝ) (q M : ℝ) (d n : ℕ) : Prop :=
  (n = 4 → |C 4 - M ^ 4 / q ^ 4| ≤ (M ^ 4 / q ^ 4) *
    (12 * q ^ gammaExp d + 8 * q ^ (d + 2) / M ^ 2 +
      28 * q ^ (((d : ℝ) + 1) / 2) / M)) ∧
  (n = 5 → |C 5 - M ^ 5 / q ^ 5| ≤ (M ^ 5 / q ^ 5) *
    (12 * q ^ gammaExp d + 8 * q ^ ((2 * (d : ℝ) + 3) / 2) / M ^ 2 +
      32 * q ^ (((d : ℝ) + 1) / 2) / M)) ∧
  (6 ≤ n → |C n - M ^ n / q ^ n| ≤ (M ^ n / q ^ n) *
    (12 * q ^ gammaExp d + 8 * q ^ (d + 1) / M ^ 2 +
      (24 + 12 * ((n / 2 : ℕ) : ℝ)) * q ^ (((d : ℝ) + 1) / 2) / M)) ∧
  C n ≤ 2 * M ^ n / q ^ n

private lemma cycle_main_core {d : ℕ} {q M : ℝ} (hd : 2 ≤ d) (hq : 1 ≤ q) (hM : 0 < M)
    (C : ℕ → ℝ) (hC_nn : ∀ n, 0 ≤ C n)
    (hC2 : (4 / Real.log 2) * q ^ (((d : ℝ) + 1) / 2) ≤ M → C 2 ≤ 2 * M ^ 2 / q)
    (hC_step : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      (4 * (b : ℝ) / Real.log 2) * q ^ (((d : ℝ) + 1) / 2) ≤ M →
      |C (a + b + 2) - M ^ (a + b + 2) / q ^ (a + b + 2)| ≤
        (M ^ (a + b + 2) / q ^ (a + b + 2)) *
          (12 * q ^ gammaExp d +
            (16 + 8 * (a : ℝ) + 4 * (b : ℝ)) * q ^ (((d : ℝ) + 1) / 2) / M) +
          4 * q ^ (d - 1) * Real.sqrt (C (2 * a) * C (2 * b))) :
    ∀ n : ℕ, 4 ≤ n →
      12 * q ^ gammaExp d + 8 * q ^ (d + 2) / M ^ 2 +
        (24 + 12 * ((n / 2 : ℕ) : ℝ)) * q ^ (((d : ℝ) + 1) / 2) / M ≤ 1 →
      MainBound C q M d n := by
  set Q : ℝ := q ^ (((d : ℝ) + 1) / 2)
  have hq_pos : 0 < q := by linarith
  have hQ_pos : 0 < Q := Real.rpow_pos_of_pos hq_pos _
  have hth_of : ∀ {b m : ℕ}, 2 * b ≤ 2 * m + 1 →
      12 * q ^ gammaExp d + 8 * q ^ (d + 2) / M ^ 2 + (24 + 12 * (m : ℝ)) * Q / M ≤ 1 →
      (4 * (b : ℝ) / Real.log 2) * Q ≤ M := fun {b m} hbm hE ↦ by
    have h1 : (24 + 12 * (m : ℝ)) * Q / M ≤ 1 := by
      have h0a : 0 ≤ 12 * q ^ gammaExp d := by positivity
      have h0b : 0 ≤ 8 * q ^ (d + 2) / M ^ 2 := by positivity
      linarith
    have h2 : (24 + 12 * (m : ℝ)) * Q ≤ M := (div_le_one hM).mp h1
    have h3 : 8 * (b : ℝ) ≤ 24 + 12 * (m : ℝ) := by
      have hbm' : 2 * (b : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hbm
      linarith
    exact ((mul_le_mul_of_nonneg_right (four_mul_div_log_two_le b) hQ_pos.le).trans
      (mul_le_mul_of_nonneg_right h3 hQ_pos.le)).trans h2
  have htwo_mul : ∀ {n : ℕ} {err : ℝ},
      |C n - M ^ n / q ^ n| ≤ (M ^ n / q ^ n) * err → err ≤ 1 → C n ≤ 2 * M ^ n / q ^ n := by
    intro n err hsub herr
    have hMn : 0 ≤ M ^ n / q ^ n := by positivity
    have h1 := (abs_le.mp hsub).2
    have h2 : (M ^ n / q ^ n) * err ≤ M ^ n / q ^ n := mul_le_of_le_one_right hMn herr
    linarith [show 2 * M ^ n / q ^ n = M ^ n / q ^ n + M ^ n / q ^ n by ring]
  intro n hn hE
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hE_mono : ∀ {m : ℕ}, m ≤ n →
        12 * q ^ gammaExp d + 8 * q ^ (d + 2) / M ^ 2 +
          (24 + 12 * ((m / 2 : ℕ) : ℝ)) * Q / M ≤ 1 := fun {m} hmn ↦ by
      have hdiv : ((m / 2 : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_le_div_right hmn
      have hmul : (24 + 12 * ((m / 2 : ℕ) : ℝ)) * Q / M ≤
          (24 + 12 * ((n / 2 : ℕ) : ℝ)) * Q / M := by gcongr
      linarith
    have h_four_sub : n = 4 → |C 4 - M ^ 4 / q ^ 4| ≤ (M ^ 4 / q ^ 4) *
        (12 * q ^ gammaExp d + 8 * q ^ (d + 2) / M ^ 2 + 28 * Q / M) := by
      rintro rfl
      have hth1 : (4 * ((1 : ℕ) : ℝ) / Real.log 2) * Q ≤ M := hth_of (by omega) hE
      have hstep := hC_step (a := 1) (b := 1) le_rfl le_rfl hth1
      have hC2_bd := c2_scaled hq_pos (hC2 (by simpa using hth1))
      have hprod := cycle_prod_sq_le hq_pos hM.le (hC_nn 2) (by norm_num) hC2_bd hC2_bd
        (sq (2 : ℝ)).symm.le
      have ht2 := cycle_sqrt_step_le (d := d) hq_pos hM (by norm_num) hprod
        (K := 8 * q ^ (d + 2) / M ^ 2) (by
          rw [show ((1 : ℝ) + 1) / 2 = (1 : ℝ) by norm_num, Real.rpow_one, Real.rpow_natCast,
            show q ^ (d + 1) * q = q ^ (d + 2) by ring]
          exact (by ring : 4 * 2 * (q ^ (d + 2) / M ^ 2) = 8 * q ^ (d + 2) / M ^ 2).le)
        (by omega)
      refine hstep.trans ?_
      have hc : (16 + 8 * ((1 : ℕ) : ℝ) + 4 * ((1 : ℕ) : ℝ)) = 28 := by norm_num
      rw [hc]; linarith
    have h_five_sub : n = 5 → |C 5 - M ^ 5 / q ^ 5| ≤ (M ^ 5 / q ^ 5) *
        (12 * q ^ gammaExp d + 8 * q ^ ((2 * (d : ℝ) + 3) / 2) / M ^ 2 + 32 * Q / M) := by
      rintro rfl
      have hth2 : (4 * ((2 : ℕ) : ℝ) / Real.log 2) * Q ≤ M := hth_of (by omega) hE
      have hth1 : (4 * ((1 : ℕ) : ℝ) / Real.log 2) * Q ≤ M := hth_of (by omega) hE
      have hstep := hC_step (a := 1) (b := 2) le_rfl (by omega) hth2
      have hC2_bd := c2_scaled hq_pos (hC2 (by simpa using hth1))
      have hC4_bd : C (2 * 2) ≤ 2 * (M ^ (2 * 2) / q ^ (2 * 2)) * q ^ (0 : ℝ) := by
        rw [Real.rpow_zero, mul_one, ← mul_div_assoc]
        exact (ih 4 (by omega) (by omega) (hE_mono (by omega))).2.2.2
      have hprod := cycle_prod_sq_le hq_pos hM.le (hC_nn 4) (by norm_num) hC2_bd hC4_bd
        (sq (2 : ℝ)).symm.le
      have ht2 := cycle_sqrt_step_le (d := d) hq_pos hM (by norm_num) hprod
        (K := 8 * q ^ ((2 * (d : ℝ) + 3) / 2) / M ^ 2) (by
          rw [← Real.rpow_add hq_pos, Nat.cast_add, Nat.cast_one,
            show (d : ℝ) + 1 + (1 + 0) / 2 = (2 * (d : ℝ) + 3) / 2 by ring]
          exact (by ring :
            4 * 2 * (q ^ ((2 * (d : ℝ) + 3) / 2) / M ^ 2) =
              8 * q ^ ((2 * (d : ℝ) + 3) / 2) / M ^ 2).le) (by omega)
      refine hstep.trans ?_
      have hc : (16 + 8 * ((1 : ℕ) : ℝ) + 4 * ((2 : ℕ) : ℝ)) = 32 := by norm_num
      rw [hc]; linarith
    have h_six_sub : 6 ≤ n → |C n - M ^ n / q ^ n| ≤ (M ^ n / q ^ n) *
        (12 * q ^ gammaExp d + 8 * q ^ (d + 1) / M ^ 2 +
          (24 + 12 * ((n / 2 : ℕ) : ℝ)) * Q / M) := by
      intro hn6
      set b : ℕ := (n - 1) / 2
      set a : ℕ := n - b - 2
      have hab_eq : a + b + 2 = n := by omega
      have hthk : (4 * (b : ℝ) / Real.log 2) * Q ≤ M := hth_of (b := b) (m := n / 2) (by omega) hE
      have hstep := hC_step (a := a) (b := b) (by omega) (by omega) hthk
      rw [hab_eq] at hstep
      have hC_even : ∀ m : ℕ, 2 ≤ m → m < n → 2 * m < n →
          C (2 * m) ≤ 2 * (M ^ (2 * m) / q ^ (2 * m)) * q ^ (0 : ℝ) := by
        intro m hm2 _ h2mn
        rw [Real.rpow_zero, mul_one, ← mul_div_assoc]
        exact (ih (2 * m) h2mn (by omega) (hE_mono h2mn.le)).2.2.2
      have hprod := cycle_prod_sq_le hq_pos hM.le (hC_nn (2 * b)) (by norm_num)
        (hC_even a (by omega) (by omega) (by omega))
        (hC_even b (by omega) (by omega) (by omega)) (sq (2 : ℝ)).symm.le
      have ht2 := cycle_sqrt_step_le (d := d) hq_pos hM (by norm_num) hprod
        (K := 8 * q ^ (d + 1) / M ^ 2) (by
          rw [show ((0 : ℝ) + 0) / 2 = 0 by norm_num, Real.rpow_zero, mul_one, Real.rpow_natCast]
          exact (by ring : 4 * 2 * (q ^ (d + 1) / M ^ 2) = 8 * q ^ (d + 1) / M ^ 2).le)
        (by omega)
      rw [hab_eq] at ht2
      have hcoef : 16 + 8 * (a : ℝ) + 4 * (b : ℝ) ≤ 24 + 12 * ((n / 2 : ℕ) : ℝ) := by
        have h1 : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : a ≤ b)
        have h2 : (b : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : b ≤ n / 2)
        linarith
      have hcoef_mul : (M ^ n / q ^ n) * ((16 + 8 * (a : ℝ) + 4 * (b : ℝ)) * Q / M) ≤
          (M ^ n / q ^ n) * ((24 + 12 * ((n / 2 : ℕ) : ℝ)) * Q / M) := by gcongr
      refine hstep.trans ?_; linarith
    have h_two : C n ≤ 2 * M ^ n / q ^ n := by
      rcases (by omega : n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | hn6
      · refine htwo_mul (h_four_sub rfl) ?_
        norm_num at hE
        have h28 : 28 * Q / M ≤ 48 * Q / M := by gcongr; norm_num
        linarith
      · refine htwo_mul (h_five_sub rfl) ?_
        norm_num at hE
        have hqpow : q ^ ((2 * (d : ℝ) + 3) / 2) ≤ q ^ (d + 2) := by
          rw [← Real.rpow_natCast q (d + 2), Nat.cast_add, Nat.cast_ofNat]
          exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)
        have hterm2 : 8 * q ^ ((2 * (d : ℝ) + 3) / 2) / M ^ 2 ≤ 8 * q ^ (d + 2) / M ^ 2 := by
          gcongr
        have h32 : 32 * Q / M ≤ 48 * Q / M := by gcongr; norm_num
        linarith
      · refine htwo_mul (h_six_sub hn6) ?_
        have hqpow : q ^ (d + 1) ≤ q ^ (d + 2) := pow_le_pow_right₀ hq (by omega)
        have hterm2 : 8 * q ^ (d + 1) / M ^ 2 ≤ 8 * q ^ (d + 2) / M ^ 2 := by gcongr
        linarith
    exact ⟨h_four_sub, h_five_sub, h_six_sub, h_two⟩

private lemma dist_main_summary {F : Type*} [Field F] [Fintype F] {d n : ℕ} {t : F}
    (hchar : ringChar F ≠ 2) (hd : 2 ≤ d) (hn : 4 ≤ n) (ht : t ≠ 0) {E : Finset (Fin d → F)}
    (hEpos : 0 < E.card)
    (hE : 12 * (Fintype.card F : ℝ) ^ gammaExp d +
      8 * (Fintype.card F : ℝ) ^ (d + 2) / (E.card : ℝ) ^ 2 +
      (24 + 12 * ((n / 2 : ℕ) : ℝ)) *
        (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ) ≤ 1) :
    MainBound (fun m ↦ (distCycleCount E t m : ℝ)) (Fintype.card F : ℝ) (E.card : ℝ) d n :=
  cycle_main_core hd (by exact_mod_cast Fintype.one_lt_card.le) (Nat.cast_pos.mpr hEpos)
    (fun m ↦ (distCycleCount E t m : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
    (distCycleCount_two_le_of_th hchar hd ht)
    (fun ha hab hth ↦ abs_distCycleCount_step_le hchar hd ht hEpos ha hab hth) n hn hE

private lemma prod_main_summary {F : Type*} [Field F] [Fintype F] {d n : ℕ} {t : F}
    (hd : 2 ≤ d) (hn : 4 ≤ n) (ht : t ≠ 0) {E : Finset (Fin d → F)} (hEpos : 0 < E.card)
    (hE : 12 * (Fintype.card F : ℝ) ^ gammaExp d +
      8 * (Fintype.card F : ℝ) ^ (d + 2) / (E.card : ℝ) ^ 2 +
      (24 + 12 * ((n / 2 : ℕ) : ℝ)) *
        (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ) ≤ 1) :
    MainBound (fun m ↦ (prodCycleCount E t m : ℝ)) (Fintype.card F : ℝ) (E.card : ℝ) d n :=
  cycle_main_core hd (by exact_mod_cast Fintype.one_lt_card.le) (Nat.cast_pos.mpr hEpos)
    (fun m ↦ (prodCycleCount E t m : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
    (prodCycleCount_two_le_of_th ht)
    (fun ha hab hth ↦ abs_prodCycleCount_step_le ht hEpos ha hab hth) n hn hE

/-- Distance `4`-cycle count asymptotic error bound. -/
theorem abs_distCycleCount_four_sub_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (hchar : ringChar F ≠ 2) (hd : 2 ≤ d) (ht : t ≠ 0) {E : Finset (Fin d → F)}
    (hE : 12 * (Fintype.card F : ℝ) ^ gammaExp d +
      8 * (Fintype.card F : ℝ) ^ (d + 2) / (E.card : ℝ) ^ 2 +
      48 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ) ≤ 1) :
    |(distCycleCount E t 4 : ℝ) - (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 4| ≤
      ((E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 4) *
        (12 * (Fintype.card F : ℝ) ^ gammaExp d +
          8 * (Fintype.card F : ℝ) ^ (d + 2) / (E.card : ℝ) ^ 2 +
          28 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) := by
  rcases Nat.eq_zero_or_pos E.card with hE0 | hEpos
  · simp [hE0, distCycleCount_eq_zero_of_card_zero (by omega : 1 ≤ 4) hE0 t]
  · exact (dist_main_summary hchar hd (by omega : 4 ≤ 4) ht hEpos <| by
      simpa [show ((4 / 2 : ℕ) : ℝ) = 2 by norm_num,
        show (24 : ℝ) + 12 * 2 = 48 by norm_num] using hE).1 rfl

/-- Distance `5`-cycle count asymptotic error bound. -/
theorem abs_distCycleCount_five_sub_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (hchar : ringChar F ≠ 2) (hd : 2 ≤ d) (ht : t ≠ 0) {E : Finset (Fin d → F)}
    (hE : 12 * (Fintype.card F : ℝ) ^ gammaExp d +
      8 * (Fintype.card F : ℝ) ^ (d + 2) / (E.card : ℝ) ^ 2 +
      48 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ) ≤ 1) :
    |(distCycleCount E t 5 : ℝ) - (E.card : ℝ) ^ 5 / (Fintype.card F : ℝ) ^ 5| ≤
      ((E.card : ℝ) ^ 5 / (Fintype.card F : ℝ) ^ 5) *
        (12 * (Fintype.card F : ℝ) ^ gammaExp d +
          8 * (Fintype.card F : ℝ) ^ ((2 * (d : ℝ) + 3) / 2) / (E.card : ℝ) ^ 2 +
          32 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) := by
  rcases Nat.eq_zero_or_pos E.card with hE0 | hEpos
  · simp [hE0, distCycleCount_eq_zero_of_card_zero (by omega : 1 ≤ 5) hE0 t]
  · exact (dist_main_summary hchar hd (by omega : 4 ≤ 5) ht hEpos <| by
      simpa [show ((5 / 2 : ℕ) : ℝ) = 2 by norm_num,
        show (24 : ℝ) + 12 * 2 = 48 by norm_num] using hE).2.1 rfl

/-- Distance `n`-cycle count asymptotic error bound for `6 ≤ n`. -/
theorem abs_distCycleCount_sub_le_of_six_le {F : Type*} [Field F] [Fintype F] {d n : ℕ} {t : F}
    (hchar : ringChar F ≠ 2) (hd : 2 ≤ d) (hn : 6 ≤ n) (ht : t ≠ 0) {E : Finset (Fin d → F)}
    (hE : 12 * (Fintype.card F : ℝ) ^ gammaExp d +
      8 * (Fintype.card F : ℝ) ^ (d + 2) / (E.card : ℝ) ^ 2 +
      (24 + 12 * ((n / 2 : ℕ) : ℝ)) *
        (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ) ≤ 1) :
    |(distCycleCount E t n : ℝ) - (E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n| ≤
      ((E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n) *
        (12 * (Fintype.card F : ℝ) ^ gammaExp d +
          8 * (Fintype.card F : ℝ) ^ (d + 1) / (E.card : ℝ) ^ 2 +
          (24 + 12 * ((n / 2 : ℕ) : ℝ)) *
            (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) := by
  rcases Nat.eq_zero_or_pos E.card with hE0 | hEpos
  · simp [hE0, zero_pow (by omega : n ≠ 0),
      distCycleCount_eq_zero_of_card_zero (by omega : 1 ≤ n) hE0 t]
  · exact (dist_main_summary hchar hd (by omega) ht hEpos hE).2.2.1 hn

/-- Doubled-main-term upper bound for distance `n`-cycles (`4 ≤ n`) under the explicit density
hypothesis. -/
theorem distCycleCount_le_two_mul_of_main_hyp {F : Type*} [Field F] [Fintype F] {d n : ℕ} {t : F}
    (hchar : ringChar F ≠ 2) (hd : 2 ≤ d) (hn : 4 ≤ n) (ht : t ≠ 0) {E : Finset (Fin d → F)}
    (hE : 12 * (Fintype.card F : ℝ) ^ gammaExp d +
      8 * (Fintype.card F : ℝ) ^ (d + 2) / (E.card : ℝ) ^ 2 +
      (24 + 12 * ((n / 2 : ℕ) : ℝ)) *
        (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ) ≤ 1) :
    (distCycleCount E t n : ℝ) ≤ 2 * (E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n := by
  rcases Nat.eq_zero_or_pos E.card with hE0 | hEpos
  · simp [hE0, zero_pow (by omega : n ≠ 0),
      distCycleCount_eq_zero_of_card_zero (by omega : 1 ≤ n) hE0 t]
  · exact (dist_main_summary hchar hd hn ht hEpos hE).2.2.2

/-- Dot-product `4`-cycle count asymptotic error bound. -/
theorem abs_prodCycleCount_four_sub_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (hd : 2 ≤ d) (ht : t ≠ 0) {E : Finset (Fin d → F)}
    (hE : 12 * (Fintype.card F : ℝ) ^ gammaExp d +
      8 * (Fintype.card F : ℝ) ^ (d + 2) / (E.card : ℝ) ^ 2 +
      48 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ) ≤ 1) :
    |(prodCycleCount E t 4 : ℝ) - (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 4| ≤
      ((E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 4) *
        (12 * (Fintype.card F : ℝ) ^ gammaExp d +
          8 * (Fintype.card F : ℝ) ^ (d + 2) / (E.card : ℝ) ^ 2 +
          28 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) := by
  rcases Nat.eq_zero_or_pos E.card with hE0 | hEpos
  · simp [hE0, prodCycleCount_eq_zero_of_card_zero (by omega : 1 ≤ 4) hE0 t]
  · exact (prod_main_summary hd (by omega : 4 ≤ 4) ht hEpos <| by
      simpa [show ((4 / 2 : ℕ) : ℝ) = 2 by norm_num,
        show (24 : ℝ) + 12 * 2 = 48 by norm_num] using hE).1 rfl

/-- Dot-product `5`-cycle count asymptotic error bound. -/
theorem abs_prodCycleCount_five_sub_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (hd : 2 ≤ d) (ht : t ≠ 0) {E : Finset (Fin d → F)}
    (hE : 12 * (Fintype.card F : ℝ) ^ gammaExp d +
      8 * (Fintype.card F : ℝ) ^ (d + 2) / (E.card : ℝ) ^ 2 +
      48 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ) ≤ 1) :
    |(prodCycleCount E t 5 : ℝ) - (E.card : ℝ) ^ 5 / (Fintype.card F : ℝ) ^ 5| ≤
      ((E.card : ℝ) ^ 5 / (Fintype.card F : ℝ) ^ 5) *
        (12 * (Fintype.card F : ℝ) ^ gammaExp d +
          8 * (Fintype.card F : ℝ) ^ ((2 * (d : ℝ) + 3) / 2) / (E.card : ℝ) ^ 2 +
          32 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) := by
  rcases Nat.eq_zero_or_pos E.card with hE0 | hEpos
  · simp [hE0, prodCycleCount_eq_zero_of_card_zero (by omega : 1 ≤ 5) hE0 t]
  · exact (prod_main_summary hd (by omega : 4 ≤ 5) ht hEpos <| by
      simpa [show ((5 / 2 : ℕ) : ℝ) = 2 by norm_num,
        show (24 : ℝ) + 12 * 2 = 48 by norm_num] using hE).2.1 rfl

/-- Dot-product `n`-cycle count asymptotic error bound for `6 ≤ n`. -/
theorem abs_prodCycleCount_sub_le_of_six_le {F : Type*} [Field F] [Fintype F] {d n : ℕ} {t : F}
    (hd : 2 ≤ d) (hn : 6 ≤ n) (ht : t ≠ 0) {E : Finset (Fin d → F)}
    (hE : 12 * (Fintype.card F : ℝ) ^ gammaExp d +
      8 * (Fintype.card F : ℝ) ^ (d + 2) / (E.card : ℝ) ^ 2 +
      (24 + 12 * ((n / 2 : ℕ) : ℝ)) *
        (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ) ≤ 1) :
    |(prodCycleCount E t n : ℝ) - (E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n| ≤
      ((E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n) *
        (12 * (Fintype.card F : ℝ) ^ gammaExp d +
          8 * (Fintype.card F : ℝ) ^ (d + 1) / (E.card : ℝ) ^ 2 +
          (24 + 12 * ((n / 2 : ℕ) : ℝ)) *
            (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) := by
  rcases Nat.eq_zero_or_pos E.card with hE0 | hEpos
  · simp [hE0, zero_pow (by omega : n ≠ 0),
      prodCycleCount_eq_zero_of_card_zero (by omega : 1 ≤ n) hE0 t]
  · exact (prod_main_summary hd (by omega) ht hEpos hE).2.2.1 hn

/-- Doubled-main-term upper bound for dot-product `n`-cycles (`4 ≤ n`) under the explicit density
hypothesis. -/
theorem prodCycleCount_le_two_mul_of_main_hyp {F : Type*} [Field F] [Fintype F] {d n : ℕ} {t : F}
    (hd : 2 ≤ d) (hn : 4 ≤ n) (ht : t ≠ 0) {E : Finset (Fin d → F)}
    (hE : 12 * (Fintype.card F : ℝ) ^ gammaExp d +
      8 * (Fintype.card F : ℝ) ^ (d + 2) / (E.card : ℝ) ^ 2 +
      (24 + 12 * ((n / 2 : ℕ) : ℝ)) *
        (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ) ≤ 1) :
    (prodCycleCount E t n : ℝ) ≤ 2 * (E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n := by
  rcases Nat.eq_zero_or_pos E.card with hE0 | hEpos
  · simp [hE0, zero_pow (by omega : n ≠ 0),
      prodCycleCount_eq_zero_of_card_zero (by omega : 1 ≤ n) hE0 t]
  · exact (prod_main_summary hd hn ht hEpos hE).2.2.2

end MainTheorem

/-! ### 3. Even-cycle upper bound -/

section EvenBound

private lemma alpha_ge_sub_div {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) {α : ℝ}
    (hα : ((k : ℝ) - 2) / ((k : ℝ) - 1) ≤ α) :
    ((j : ℝ) - 2) / ((j : ℝ) - 1) ≤ α := by
  have hj_r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hjk' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
  have hj1 : (0 : ℝ) < (j : ℝ) - 1 := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hfrac : ((j : ℝ) - 2) / ((j : ℝ) - 1) ≤ ((k : ℝ) - 2) / ((k : ℝ) - 1) := by
    rw [div_le_div_iff₀ hj1 hk1]; nlinarith
  exact hfrac.trans hα

private lemma psiExp_nonneg_of_le {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) {α : ℝ}
    (hα : ((k : ℝ) - 2) / ((k : ℝ) - 1) ≤ α) : 0 ≤ psiExp j α := by
  have hj_r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj1 : (0 : ℝ) < (j : ℝ) - 1 := by linarith
  have hαj := alpha_ge_sub_div hj hjk hα
  rw [psiExp_def]
  have hmul := mul_le_mul_of_nonneg_left hαj hj1.le
  rw [mul_div_cancel₀ _ hj1.ne'] at hmul
  linarith

private lemma cycle_even_bound_Q0 (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (hα_hi : α < 1) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ q : ℕ, Q₀ ≤ q →
      (4 * (k : ℝ) / Real.log 2) ≤ (19 / 20 : ℝ) * (q : ℝ) ^ ((1 - α) / 2) ∧
      12 * (q : ℝ) ^ (-(1 / 2 : ℝ)) +
        (16 + 12 * (k : ℝ)) * (20 / 19 : ℝ) * (q : ℝ) ^ (-((1 - α) / 2)) ≤ 49 / 361 := by
  have hr : 0 < (1 - α) / 2 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨Q₁, hQ₁2, hQ₁⟩ := exists_nat_rpow_neg_le hr
    (show (0 : ℝ) < (19 / 20 : ℝ) / (4 * (k : ℝ) / Real.log 2) by positivity)
  obtain ⟨Q₂, _, hQ₂⟩ := exists_nat_rpow_neg_le (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < (49 / 722 : ℝ) / 12 by norm_num)
  obtain ⟨Q₃, _, hQ₃⟩ := exists_nat_rpow_neg_le hr
    (show (0 : ℝ) < (49 / 722 : ℝ) / ((16 + 12 * (k : ℝ)) * (20 / 19)) by positivity)
  refine ⟨max Q₁ (max Q₂ Q₃), hQ₁2.trans (le_max_left _ _), fun q hq ↦ ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have : 2 ≤ q := (hQ₁2.trans (le_max_left _ _)).trans hq
    exact_mod_cast (by omega : 0 < q)
  have h1 := le_mul_rpow_of_rpow_neg_le hq_pos (by positivity) (hQ₁ q ((le_max_left _ _).trans hq))
  have ha := mul_rpow_neg_le_of_le (by norm_num : (0 : ℝ) < 12)
    (hQ₂ q ((le_max_left _ _).trans ((le_max_right _ _).trans hq)))
  have hb := mul_rpow_neg_le_of_le (by positivity : (0 : ℝ) < (16 + 12 * (k : ℝ)) * (20 / 19))
    (hQ₃ q ((le_max_right _ _).trans ((le_max_right _ _).trans hq)))
  exact ⟨h1, by linarith⟩

private lemma cycle_even_bound_scaled_core {k : ℕ} (hk : 2 ≤ k) {α : ℝ}
    (hα_lo : ((k : ℝ) - 2) / ((k : ℝ) - 1) ≤ α) {Q₀ : ℕ} (hQ₀2 : 2 ≤ Q₀)
    (hQ₀_prop : ∀ q : ℕ, Q₀ ≤ q →
      (4 * (k : ℝ) / Real.log 2) ≤ (19 / 20 : ℝ) * (q : ℝ) ^ ((1 - α) / 2) ∧
      12 * (q : ℝ) ^ (-(1 / 2 : ℝ)) +
        (16 + 12 * (k : ℝ)) * (20 / 19 : ℝ) * (q : ℝ) ^ (-((1 - α) / 2)) ≤ 49 / 361)
    {d : ℕ} (hd : 2 ≤ d) {q : ℕ} (hq : Q₀ ≤ q) {M : ℝ} (c : ℝ) (hc_lo : 19 / 20 ≤ c)
    (hM : c * (q : ℝ) ^ (((d : ℝ) + 2 - α) / 2) ≤ M) (C : ℕ → ℝ) (hC_nn : ∀ n, 0 ≤ C n)
    (hC2 : (4 / Real.log 2) * (q : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ M → C 2 ≤ 2 * M ^ 2 / (q : ℝ))
    (hC_step : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      (4 * (b : ℝ) / Real.log 2) * (q : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ M →
      |C (a + b + 2) - M ^ (a + b + 2) / (q : ℝ) ^ (a + b + 2)| ≤
        (M ^ (a + b + 2) / (q : ℝ) ^ (a + b + 2)) *
          (12 * (q : ℝ) ^ gammaExp d +
            (16 + 8 * (a : ℝ) + 4 * (b : ℝ)) * (q : ℝ) ^ (((d : ℝ) + 1) / 2) / M) +
          4 * (q : ℝ) ^ (d - 1) * Real.sqrt (C (2 * a) * C (2 * b))) :
    ∀ j : ℕ, 2 ≤ j → j ≤ k →
      C (2 * j) ≤ evenCycleConst j * (M ^ (2 * j) / (q : ℝ) ^ (2 * j)) *
        (q : ℝ) ^ psiExp j α := by
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hQ₀2.trans hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  set Q : ℝ := (q : ℝ) ^ (((d : ℝ) + 1) / 2)
  have hQ_pos : 0 < Q := Real.rpow_pos_of_pos hq_pos _
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
  obtain ⟨hQ_th, hQ_err⟩ := hQ₀_prop q hq
  have hth_j : ∀ j : ℕ, j ≤ k → (4 * (j : ℝ) / Real.log 2) * Q ≤ M := fun j hj ↦
    threshold_of_scaled hq_pos hc_lo hM <|
      (show 4 * (j : ℝ) / Real.log 2 ≤ 4 * (k : ℝ) / Real.log 2 by gcongr).trans hQ_th
  have hQ_over_M : Q / M ≤ (20 / 19 : ℝ) * (q : ℝ) ^ (-((1 - α) / 2)) :=
    (rpow_div_le_of_scaled hq_pos hc_lo hM).trans_eq <| by congr 2; ring
  have hgam : (q : ℝ) ^ gammaExp d ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) :=
    rpow_gammaExp_le_rpow_neg_half hq1 hd
  intro j
  induction j with
  | zero => intro hj; omega
  | succ j' ih =>
    intro hj2 hjk
    rcases (by omega : j' + 1 = 2 ∨ 2 ≤ j') with hj_eq | hj'2
    · rw [hj_eq]
      have hth1 : (4 * ((1 : ℕ) : ℝ) / Real.log 2) * Q ≤ M := by
        simpa using hth_j 1 (by omega)
      have hstep := hC_step (a := 1) (b := 1) le_rfl le_rfl hth1
      have hC2_bd := c2_scaled hq_pos (hC2 (by simpa using hth1))
      have hprod := cycle_prod_sq_le hq_pos hM_pos.le (hC_nn 2) (by norm_num) hC2_bd hC2_bd
        (sq (2 : ℝ)).symm.le
      have hqm : (q : ℝ) ^ ((d + 1 : ℕ) : ℝ) * (q : ℝ) ^ (((1 : ℝ) + 1) / 2) / M ^ 2 ≤
          (400 / 361 : ℝ) * (q : ℝ) ^ α := by
        rw [← Real.rpow_add hq_pos]
        exact (rpow_div_sq_le_of_scaled hq_pos hc_lo hM).trans_eq (by
          congr 2; push_cast; ring)
      have ht2 := cycle_sqrt_step_le hq_pos hM_pos (by norm_num) hprod
        (K := 3200 / 361 * (q : ℝ) ^ α)
        ((mul_le_mul_of_nonneg_left hqm (by norm_num)).trans_eq (by ring)) (by omega)
      have hsub : C 4 ≤ (M ^ 4 / (q : ℝ) ^ 4) * (1 + (12 * (q : ℝ) ^ gammaExp d + 28 * Q / M) +
          3200 / 361 * (q : ℝ) ^ α) := by
        have h1 := (abs_le.mp hstep).2
        norm_num at h1 ht2 ⊢; linarith
      have hα0 : 0 ≤ α := (alpha_ge_sub_div (by omega) hk hα_lo).trans' (by norm_num)
      have hqα1 : 1 ≤ (q : ℝ) ^ α := Real.one_le_rpow hq1 hα0
      have herr_small : 12 * (q : ℝ) ^ gammaExp d + 28 * Q / M ≤ 49 / 361 := by
        have h28 : (28 : ℝ) ≤ 16 + 12 * (k : ℝ) := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have h28q := mul_le_mul h28 hQ_over_M (div_nonneg hQ_pos.le hM_pos.le) (by positivity)
        rw [mul_div_assoc]; linarith [hgam, hQ_err]
      rw [show 2 * 2 = 4 by norm_num, evenCycleConst_two, psiExp_two]
      calc
        C 4 ≤ M ^ 4 / (q : ℝ) ^ 4 * (1 + (12 * (q : ℝ) ^ gammaExp d + 28 * Q / M) +
            3200 / 361 * (q : ℝ) ^ α) := hsub
        _ ≤ M ^ 4 / (q : ℝ) ^ 4 * ((1 + 49 / 361) * (q : ℝ) ^ α + 3200 / 361 * (q : ℝ) ^ α) := by
            gcongr; nlinarith
        _ = 10 * (M ^ 4 / (q : ℝ) ^ 4) * (q : ℝ) ^ α := by ring
    · have hih := ih hj'2 (by omega)
      have hthj' : (4 * (j' : ℝ) / Real.log 2) * Q ≤ M := hth_j j' (by omega)
      have hstep := hC_step (a := j') (b := j') (by omega) le_rfl hthj'
      have hqm : (q : ℝ) ^ ((d + 1 : ℕ) : ℝ) * (q : ℝ) ^ ((psiExp j' α + psiExp j' α) / 2) /
          M ^ 2 ≤ (400 / 361 : ℝ) * (q : ℝ) ^ psiExp (j' + 1) α := by
        rw [← Real.rpow_add hq_pos]
        refine (rpow_div_sq_le_of_scaled hq_pos hc_lo hM).trans_eq ?_
        congr 2; rw [psiExp_succ, Nat.cast_add, Nat.cast_one]; ring
      have hAj_nn : 0 ≤ evenCycleConst j' := (evenCycleConst_pos j').le
      have hprod := cycle_prod_sq_le hq_pos hM_pos.le (hC_nn (2 * j')) hAj_nn hih hih
        (sq (evenCycleConst j')).symm.le
      have ht2 := cycle_sqrt_step_le hq_pos hM_pos hAj_nn hprod
        (K := 5 * evenCycleConst j' * (q : ℝ) ^ psiExp (j' + 1) α) (by
          have h2a : 4 * evenCycleConst j' * ((q : ℝ) ^ ((d + 1 : ℕ) : ℝ) *
              (q : ℝ) ^ ((psiExp j' α + psiExp j' α) / 2) / M ^ 2) ≤
              4 * evenCycleConst j' * ((400 / 361 : ℝ) * (q : ℝ) ^ psiExp (j' + 1) α) := by
            gcongr
          have h2b := mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) * (400 / 361 : ℝ) ≤ 5)
            (mul_nonneg hAj_nn (by positivity : 0 ≤ (q : ℝ) ^ psiExp (j' + 1) α))
          linarith) (by omega)
      rw [show j' + j' + 2 = 2 * (j' + 1) by omega] at hstep ht2
      have hsub : C (2 * (j' + 1)) ≤ M ^ (2 * (j' + 1)) / (q : ℝ) ^ (2 * (j' + 1)) *
          ((1 + (12 * (q : ℝ) ^ gammaExp d + (16 + 12 * (j' : ℝ)) * Q / M)) +
            5 * evenCycleConst j' * (q : ℝ) ^ psiExp (j' + 1) α) := by
        have h1 := (abs_le.mp hstep).2
        rw [show 16 + 8 * (j' : ℝ) + 4 * (j' : ℝ) = 16 + 12 * (j' : ℝ) by ring] at h1
        linarith
      have hpsi_nn : 0 ≤ psiExp (j' + 1) α := psiExp_nonneg_of_le (by omega) hjk hα_lo
      have hqpsi1 : 1 ≤ (q : ℝ) ^ psiExp (j' + 1) α := Real.one_le_rpow hq1 hpsi_nn
      have herr_small : 12 * (q : ℝ) ^ gammaExp d + (16 + 12 * (j' : ℝ)) * Q / M ≤ 1 := by
        have hj'k : 16 + 12 * (j' : ℝ) ≤ 16 + 12 * (k : ℝ) := by
          gcongr; exact_mod_cast (by omega : j' ≤ k)
        have hj'q := mul_le_mul hj'k hQ_over_M (div_nonneg hQ_pos.le hM_pos.le) (by positivity)
        rw [mul_div_assoc]; linarith [hgam, hQ_err]
      have hAj : 10 ≤ evenCycleConst j' := by
        rw [evenCycleConst_def]
        have h6 : (1 : ℝ) ≤ 6 ^ (j' - 2) := one_le_pow₀ (by norm_num)
        linarith
      rw [evenCycleConst_succ hj'2]
      calc
        C (2 * (j' + 1)) ≤ M ^ (2 * (j' + 1)) / (q : ℝ) ^ (2 * (j' + 1)) *
            ((1 + (12 * (q : ℝ) ^ gammaExp d + (16 + 12 * (j' : ℝ)) * Q / M)) +
              5 * evenCycleConst j' * (q : ℝ) ^ psiExp (j' + 1) α) := hsub
        _ ≤ M ^ (2 * (j' + 1)) / (q : ℝ) ^ (2 * (j' + 1)) *
              ((2 + 5 * evenCycleConst j') * (q : ℝ) ^ psiExp (j' + 1) α) := by
            gcongr; nlinarith
        _ ≤ 6 * evenCycleConst j' *
              (M ^ (2 * (j' + 1)) / (q : ℝ) ^ (2 * (j' + 1))) *
              (q : ℝ) ^ psiExp (j' + 1) α := by
            have hqpsi_nn : 0 ≤ (q : ℝ) ^ psiExp (j' + 1) α := by positivity
            have h6 : (2 + 5 * evenCycleConst j') * (q : ℝ) ^ psiExp (j' + 1) α ≤
                (6 * evenCycleConst j') * (q : ℝ) ^ psiExp (j' + 1) α :=
              mul_le_mul_of_nonneg_right (by linarith) hqpsi_nn
            refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq (by ring)

/-- Even-cycle upper bound for distance graphs. -/
theorem distCycleCount_two_mul_le_evenCycleConst (k : ℕ) (hk : 2 ≤ k) (α : ℝ)
    (hα_lo : ((k : ℝ) - 2) / ((k : ℝ) - 1) ≤ α) (hα_hi : α < 1) :
    ∃ Q₀ : ℕ, ∀ {d : ℕ}, 2 ≤ d → ∀ {F : Type*} [Field F] [Fintype F],
      ringChar F ≠ 2 → Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ (E : Finset (Fin d → F)),
        (Fintype.card F : ℝ) ^ (((d : ℝ) + 2 - α) / 2) ≤ (E.card : ℝ) →
        (distCycleCount E t (2 * k) : ℝ) ≤
          evenCycleConst k * ((E.card : ℝ) ^ (2 * k) / (Fintype.card F : ℝ) ^ (2 * k)) *
            (Fintype.card F : ℝ) ^ psiExp k α := by
  obtain ⟨Q₀, hQ₀2, hQ₀⟩ := cycle_even_bound_Q0 k hk α hα_hi
  refine ⟨Q₀, fun {d} hd {F} _ _ hchar hq {t} ht E hE ↦ ?_⟩
  have hEpos : 0 < E.card := Nat.cast_pos.mp <|
    lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _) hE
  exact cycle_even_bound_scaled_core hk hα_lo hQ₀2 hQ₀ hd hq 1 (by norm_num)
    (by simpa only [one_mul] using hE) (fun n ↦ (distCycleCount E t n : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) (distCycleCount_two_le_of_th hchar hd ht)
    (fun ha hab hth ↦ abs_distCycleCount_step_le hchar hd ht hEpos ha hab hth) k hk le_rfl

/-- Even-cycle upper bound for dot-product graphs. -/
theorem prodCycleCount_two_mul_le_evenCycleConst (k : ℕ) (hk : 2 ≤ k) (α : ℝ)
    (hα_lo : ((k : ℝ) - 2) / ((k : ℝ) - 1) ≤ α) (hα_hi : α < 1) :
    ∃ Q₀ : ℕ, ∀ {d : ℕ}, 2 ≤ d → ∀ {F : Type*} [Field F] [Fintype F],
      Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ (E : Finset (Fin d → F)),
        (Fintype.card F : ℝ) ^ (((d : ℝ) + 2 - α) / 2) ≤ (E.card : ℝ) →
        (prodCycleCount E t (2 * k) : ℝ) ≤
          evenCycleConst k * ((E.card : ℝ) ^ (2 * k) / (Fintype.card F : ℝ) ^ (2 * k)) *
            (Fintype.card F : ℝ) ^ psiExp k α := by
  obtain ⟨Q₀, hQ₀2, hQ₀⟩ := cycle_even_bound_Q0 k hk α hα_hi
  refine ⟨Q₀, fun {d} hd {F} _ _ hq {t} ht E hE ↦ ?_⟩
  have hEpos : 0 < E.card := Nat.cast_pos.mp <|
    lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _) hE
  exact cycle_even_bound_scaled_core hk hα_lo hQ₀2 hQ₀ hd hq 1 (by norm_num)
    (by simpa only [one_mul] using hE) (fun n ↦ (prodCycleCount E t n : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) (prodCycleCount_two_le_of_th ht)
    (fun ha hab hth ↦ abs_prodCycleCount_step_le ht hEpos ha hab hth) k hk le_rfl

end EvenBound

/-! ### 4. Polynomial-saving asymptotics and near-threshold slack (,
) -/

section Main2AndNear

private lemma cycle_main2_finish {q M c y e s r2 K_lin A E_const : ℝ}
    {d a b : ℕ} {C : ℕ → ℝ} (hd : 2 ≤ d) (hq1 : 1 ≤ q) (hc : 19 / 20 ≤ c)
    (hM : c * q ^ (y / 2) ≤ M)
    (hstep : |C (a + b + 2) - M ^ (a + b + 2) / q ^ (a + b + 2)| ≤
      (M ^ (a + b + 2) / q ^ (a + b + 2)) *
        (12 * q ^ gammaExp d + K_lin * q ^ (((d : ℝ) + 1) / 2) / M) +
      4 * q ^ (d - 1) * Real.sqrt (C (2 * a) * C (2 * b)))
    (hA : 0 ≤ A) (hK_lin : 0 < K_lin)
    (hprod : C (2 * a) * C (2 * b) ≤ (A * (M ^ (a + b) / q ^ (a + b)) * q ^ e) ^ 2)
    (hxy_sq : ((d + 1 : ℕ) : ℝ) + e - y = -s)
    (hxy_lin : ((d : ℝ) + 1) / 2 - y / 2 = -(r2 + s))
    (hr1 : q ^ (-(1 / 2 - s)) ≤ (1 / 2 : ℝ) / 12)
    (hr2 : q ^ (-r2) ≤ (1 / 2 : ℝ) / (K_lin * (20 / 19)))
    (hE_const : 1 + 4 * A * (400 / 361 : ℝ) ≤ E_const) :
    |C (a + b + 2) - M ^ (a + b + 2) / q ^ (a + b + 2)| ≤
      E_const * (M ^ (a + b + 2) / q ^ (a + b + 2)) * q ^ (-s) := by
  have hq : 0 < q := by linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hqm : q ^ ((d + 1 : ℕ) : ℝ) * q ^ e / M ^ 2 ≤ (400 / 361 : ℝ) * q ^ (-s) := by
    rw [← Real.rpow_add hq]
    exact (rpow_div_sq_le_of_scaled hq hc hM).trans_eq (by rw [hxy_sq])
  have ht2 := cycle_sqrt_step_le hq hM_pos hA hprod
    (mul_le_mul_of_nonneg_left hqm (by positivity)) (by omega)
  have ht1 := twelve_rpow_gammaExp_le hq1 hd hr1
  have ht3 := coef_Q_div_M_le hq hc hM hK_lin hxy_lin hr2
  have herr : (12 * q ^ gammaExp d + K_lin * q ^ (((d : ℝ) + 1) / 2) / M) +
      4 * A * ((400 / 361 : ℝ) * q ^ (-s)) ≤ E_const * q ^ (-s) := by
    have hq_nn : 0 ≤ q ^ (-s) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hE_const hq_nn
    linarith
  exact (cycle_step_finish hstep ht2 herr (by positivity)).trans_eq (by ring)

private lemma cycle_main2_scaled_core (n : ℕ) (hn : 4 ≤ n) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ {d : ℕ}, 2 ≤ d → ∀ {q : ℕ}, Q₀ ≤ q → ∀ {M : ℝ} (c : ℝ),
      19 / 20 ≤ c → c * (q : ℝ) ^ sizeThresholdExp d n δ ≤ M →
      ∀ (C : ℕ → ℝ), (∀ m, 0 ≤ C m) →
      ((4 / Real.log 2) * (q : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ M → C 2 ≤ 2 * M ^ 2 / (q : ℝ)) →
      (∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
        (4 * (b : ℝ) / Real.log 2) * (q : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ M →
        |C (a + b + 2) - M ^ (a + b + 2) / (q : ℝ) ^ (a + b + 2)| ≤
          (M ^ (a + b + 2) / (q : ℝ) ^ (a + b + 2)) *
            (12 * (q : ℝ) ^ gammaExp d +
              (16 + 8 * (a : ℝ) + 4 * (b : ℝ)) * (q : ℝ) ^ (((d : ℝ) + 1) / 2) / M) +
            4 * (q : ℝ) ^ (d - 1) * Real.sqrt (C (2 * a) * C (2 * b))) →
      |C n - M ^ n / (q : ℝ) ^ n| ≤
        (cycleErrConst n - 1) * (M ^ n / (q : ℝ) ^ n) *
          (q : ℝ) ^ (-(((n : ℝ) / 2 - 1) * δ)) := by
  rcases (by omega : n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | hn6
  · have hδ8 : δ < 1 / 8 := by norm_num at hδ1; exact hδ1
    obtain ⟨Q₁, hQ₁2, hQ₁⟩ := exists_nat_rpow_neg_le (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (0 : ℝ) < (19 / 20 : ℝ) / (4 / Real.log 2) by
        have := Real.log_pos one_lt_two; positivity)
    obtain ⟨Q₂, _, hQ₂⟩ := exists_nat_rpow_neg_le (show (0 : ℝ) < 1 / 2 - δ by linarith)
      (show (0 : ℝ) < (1 / 2 : ℝ) / 12 by norm_num)
    obtain ⟨Q₃, _, hQ₃⟩ := exists_nat_rpow_neg_le (show (0 : ℝ) < 1 / 2 - δ / 2 by linarith)
      (show (0 : ℝ) < (1 / 2 : ℝ) / (28 * (20 / 19)) by norm_num)
    refine ⟨max Q₁ (max Q₂ Q₃), hQ₁2.trans (le_max_left _ _),
      fun {d} hd {q} hq {M} c hc_lo hM C hC_nn hC2 hC_step ↦ ?_⟩
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hQ₁2.trans (le_max_left _ _)).trans hq
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by linarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
    have hth_exp : sizeThresholdExp d 4 δ = ((d : ℝ) + 2 + δ) / 2 := by
      rw [sizeThresholdExp_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : Even 4) h)]
      norm_num
    have hM' : c * (q : ℝ) ^ (((d : ℝ) + 2 + δ) / 2) ≤ M := by rwa [← hth_exp]
    have hth1 : (4 / Real.log 2) * (q : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ M := by
      have h1 := le_mul_rpow_of_rpow_neg_le hq_pos (by
        have := Real.log_pos one_lt_two; positivity) (hQ₁ q ((le_max_left _ _).trans hq))
      have hQ_le : (4 / Real.log 2) ≤ (19 / 20 : ℝ) * (q : ℝ) ^ ((1 - (-δ)) / 2) := by
        refine h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ?_)
          (by norm_num))
        linarith
      exact threshold_of_scaled hq_pos hc_lo (by simpa [sub_neg_eq_add] using hM') hQ_le
    have hstep := hC_step (a := 1) (b := 1) le_rfl le_rfl (by simpa using hth1)
    rw [show 16 + 8 * ((1 : ℕ) : ℝ) + 4 * ((1 : ℕ) : ℝ) = 28 by norm_num] at hstep
    have hC2_bd := c2_scaled hq_pos (hC2 hth1)
    have hprod := cycle_prod_sq_le hq_pos hM_pos.le (hC_nn 2) (by norm_num) hC2_bd hC2_bd
      (sq (2 : ℝ)).symm.le
    rw [show -((((4 : ℕ) : ℝ) / 2 - 1) * δ) = -δ by norm_num]
    exact cycle_main2_finish (y := (d : ℝ) + 2 + δ) (s := δ) (r2 := 1 / 2 - δ / 2)
      (K_lin := 28) (A := 2) hd hq1 hc_lo hM' hstep (by norm_num) (by norm_num) hprod
      (by push_cast; ring) (by ring)
      (hQ₂ q ((le_max_left _ _).trans ((le_max_right _ _).trans hq)))
      (hQ₃ q ((le_max_right _ _).trans ((le_max_right _ _).trans hq)))
      (by rw [cycleErrConst_four]; norm_num)
  · have hδ8 : δ < 1 / 8 := by norm_num at hδ1; exact hδ1
    set α : ℝ := 1 / 3 - δ
    have hα_lo : ((2 : ℝ) - 2) / ((2 : ℝ) - 1) ≤ α := by
      rw [show ((2 : ℝ) - 2) / ((2 : ℝ) - 1) = 0 by norm_num]; dsimp only [α]; linarith
    have hα_hi : α < 1 := by dsimp only [α]; linarith
    obtain ⟨Qb, hQb2, hQb⟩ := cycle_even_bound_Q0 2 le_rfl α hα_hi
    obtain ⟨Q₁, _, hQ₁⟩ := exists_nat_rpow_neg_le (show (0 : ℝ) < (1 - α) / 2 by linarith)
      (show (0 : ℝ) < (19 / 20 : ℝ) / (8 / Real.log 2) by
        have := Real.log_pos one_lt_two; positivity)
    obtain ⟨Q₂, _, hQ₂⟩ := exists_nat_rpow_neg_le (show (0 : ℝ) < 1 / 2 - 3 / 2 * δ by linarith)
      (show (0 : ℝ) < (1 / 2 : ℝ) / 12 by norm_num)
    obtain ⟨Q₃, _, hQ₃⟩ := exists_nat_rpow_neg_le (show (0 : ℝ) < 1 / 3 - δ by linarith)
      (show (0 : ℝ) < (1 / 2 : ℝ) / (32 * (20 / 19)) by norm_num)
    refine ⟨max Qb (max Q₁ (max Q₂ Q₃)), hQb2.trans (le_max_left _ _),
      fun {d} hd {q} hq {M} c hc_lo hM C hC_nn hC2 hC_step ↦ ?_⟩
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hQb2.trans (le_max_left _ _)).trans hq
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by linarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
    have hth_exp : sizeThresholdExp d 5 δ = ((d : ℝ) + 2 - α) / 2 := by
      rw [sizeThresholdExp_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : ¬Even 5))]
      norm_num [α]; ring
    have hM' : c * (q : ℝ) ^ (((d : ℝ) + 2 - α) / 2) ≤ M := by rwa [← hth_exp]
    have hC4 : C (2 * 2) ≤ 10 * (M ^ (2 * 2) / (q : ℝ) ^ (2 * 2)) * (q : ℝ) ^ α := by
      simpa [evenCycleConst_two, psiExp_two] using
        cycle_even_bound_scaled_core le_rfl hα_lo hQb2 hQb hd ((le_max_left _ _).trans hq)
          c hc_lo hM' C hC_nn hC2 hC_step 2 le_rfl le_rfl
    have hth2 : (4 * ((2 : ℕ) : ℝ) / Real.log 2) * (q : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ M := by
      have h1 := le_mul_rpow_of_rpow_neg_le hq_pos
        (by have := Real.log_pos one_lt_two; positivity)
        (hQ₁ q ((le_max_left _ _).trans ((le_max_right _ _).trans hq)))
      rw [show (4 * ((2 : ℕ) : ℝ) / Real.log 2) = 8 / Real.log 2 by norm_num]
      exact threshold_of_scaled hq_pos hc_lo hM' h1
    have hth1 : (4 / Real.log 2) * (q : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ M := by
      have hle : (4 : ℝ) / Real.log 2 ≤ 4 * ((2 : ℕ) : ℝ) / Real.log 2 := by
        have := Real.log_pos one_lt_two; norm_num; gcongr; norm_num
      exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans hth2
    have hstep := hC_step (a := 1) (b := 2) le_rfl (by omega) hth2
    rw [show 16 + 8 * ((1 : ℕ) : ℝ) + 4 * ((2 : ℕ) : ℝ) = 32 by norm_num] at hstep
    have hC2_bd := c2_scaled hq_pos (hC2 hth1)
    have hprod := cycle_prod_sq_le hq_pos hM_pos.le (hC_nn 4) (by norm_num) hC2_bd hC4
      (by norm_num : (2 : ℝ) * 10 ≤ 5 ^ 2)
    rw [show -((((5 : ℕ) : ℝ) / 2 - 1) * δ) = -(3 / 2 * δ) by norm_num]
    exact cycle_main2_finish (y := (d : ℝ) + 2 - α) (s := 3 / 2 * δ) (r2 := 1 / 3 - δ)
      (K_lin := 32) (A := 5) hd hq1 hc_lo hM' hstep (by norm_num) (by norm_num) hprod
      (by push_cast; simp only [α]; ring) (by simp only [α]; ring)
      (hQ₂ q ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hq))))
      (hQ₃ q ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hq))))
      (by rw [cycleErrConst_of_ne_four (by decide)]; norm_num)
  · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨k, rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hk : 2 ≤ k := by omega
      have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk0 : (k : ℝ) ≠ 0 := by linarith
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hdiv_eq : (k + 1 + (k + 1)) / 2 = k + 1 := by omega
      have hδk1 : δ < 1 / (2 * ((k : ℝ) + 1) ^ 2) := by
        rw [hdiv_eq] at hδ1; push_cast at hδ1; exact hδ1
      have hδ_kk1 : δ < 1 / ((k : ℝ) * ((k : ℝ) - 1)) :=
        hδk1.trans <| one_div_lt_one_div_of_lt (mul_pos (by linarith) hk1_pos) (by nlinarith)
      set α : ℝ := ((k : ℝ) - 1) / (k : ℝ) - δ
      have hα_lo : ((k : ℝ) - 2) / ((k : ℝ) - 1) ≤ α := by
        have hdiff : ((k : ℝ) - 1) / (k : ℝ) - ((k : ℝ) - 2) / ((k : ℝ) - 1) =
            1 / ((k : ℝ) * ((k : ℝ) - 1)) := by field_simp [hk0, hk1_pos.ne']; ring
        linarith
      have hα_hi : α < 1 := by
        have h1 : ((k : ℝ) - 1) / (k : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      have hr1 : 0 < 1 / 2 - (k : ℝ) * δ := by
        have hmul : (k : ℝ) * δ < (k : ℝ) * (1 / (2 * ((k : ℝ) + 1) ^ 2)) :=
          mul_lt_mul_of_pos_left hδk1 (by linarith)
        have hle : (k : ℝ) * (1 / (2 * ((k : ℝ) + 1) ^ 2)) < 1 / 2 := by
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      have hr2 : 0 < 1 / (2 * (k : ℝ)) - ((k : ℝ) - 1 / 2) * δ := by
        have hmul : ((k : ℝ) - 1 / 2) * δ < (k : ℝ) * (1 / (2 * ((k : ℝ) + 1) ^ 2)) := by
          nlinarith
        have hle : (k : ℝ) * (1 / (2 * ((k : ℝ) + 1) ^ 2)) < 1 / (2 * (k : ℝ)) := by
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith
      obtain ⟨Qb, hQb2, hQb⟩ := cycle_even_bound_Q0 k hk α hα_hi
      obtain ⟨Q₂, _, hQ₂⟩ :=
        exists_nat_rpow_neg_le hr1 (show (0 : ℝ) < (1 / 2 : ℝ) / 12 by norm_num)
      obtain ⟨Q₃, _, hQ₃⟩ := exists_nat_rpow_neg_le hr2
        (show (0 : ℝ) < (1 / 2 : ℝ) / ((16 + 12 * (k : ℝ)) * (20 / 19)) by positivity)
      refine ⟨max Qb (max Q₂ Q₃), hQb2.trans (le_max_left _ _),
        fun {d} hd {q} hq {M} c hc_lo hM C hC_nn hC2 hC_step ↦ ?_⟩
      have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hQb2.trans (le_max_left _ _)).trans hq
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by linarith
      have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
      have hth_exp : sizeThresholdExp d (k + 1 + (k + 1)) δ = ((d : ℝ) + 2 - α) / 2 := by
        rw [sizeThresholdExp_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨k + 1, by omega⟩ h),
          hdiv_eq]
        push_cast; simp only [α]; field_simp [hk0]; ring
      have hM' : c * (q : ℝ) ^ (((d : ℝ) + 2 - α) / 2) ≤ M := by rwa [← hth_exp]
      have hQb_q := hQb q ((le_max_left _ _).trans hq)
      have hC2k := cycle_even_bound_scaled_core hk hα_lo hQb2 hQb hd ((le_max_left _ _).trans hq)
        c hc_lo hM' C hC_nn hC2 hC_step k hk le_rfl
      have hthk : (4 * (k : ℝ) / Real.log 2) * (q : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ M :=
        threshold_of_scaled hq_pos hc_lo hM' hQb_q.1
      have hstep := hC_step (a := k) (b := k) (by omega) le_rfl hthk
      rw [show 16 + 8 * (k : ℝ) + 4 * (k : ℝ) = 16 + 12 * (k : ℝ) by ring] at hstep
      have hAk_nn : 0 ≤ evenCycleConst k := (evenCycleConst_pos k).le
      have hprod := cycle_prod_sq_le hq_pos hM_pos.le (hC_nn (2 * k)) hAk_nn hC2k hC2k
        (sq (evenCycleConst k)).symm.le
      have hmn_eq : k + 1 + (k + 1) = k + k + 2 := by omega
      rw [hmn_eq, show -((((k + k + 2 : ℕ) : ℝ) / 2 - 1) * δ) = -((k : ℝ) * δ) by
        push_cast; ring]
      exact cycle_main2_finish (y := (d : ℝ) + 2 - α) (s := (k : ℝ) * δ)
        (r2 := 1 / (2 * (k : ℝ)) - ((k : ℝ) - 1 / 2) * δ) (K_lin := 16 + 12 * (k : ℝ))
        (A := evenCycleConst k) (E_const := cycleErrConst (k + k + 2) - 1)
        hd hq1 hc_lo hM' hstep hAk_nn (by positivity) hprod
        (by rw [psiExp_def]; push_cast; simp only [α]; field_simp [hk0]; ring)
        (by simp only [α]; field_simp [hk0]; ring)
        (hQ₂ q ((le_max_left _ _).trans ((le_max_right _ _).trans hq)))
        (hQ₃ q ((le_max_right _ _).trans ((le_max_right _ _).trans hq)))
        (by
          rw [cycleErrConst_eq_evenCycleConst (by omega : k + k + 2 ≠ 4),
            show (k + k + 2) / 2 = k + 1 by omega, evenCycleConst_succ hk]
          have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith)
    · have hk : 3 ≤ k := by omega
      have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hk21_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
      have hdiv_eq : (2 * k + 1) / 2 = k := by omega
      have hδk : δ < 1 / (2 * (k : ℝ) ^ 2) := by rw [hdiv_eq] at hδ1; exact hδ1
      have hδ_km1 : δ < 1 / (((k : ℝ) - 1) * (2 * (k : ℝ) - 1)) :=
        hδk.trans <| one_div_lt_one_div_of_lt (mul_pos hk1_pos hk21_pos) (by nlinarith)
      set α : ℝ := (2 * (k : ℝ) - 3) / (2 * (k : ℝ) - 1) - δ
      have hα_lo : ((k : ℝ) - 2) / ((k : ℝ) - 1) ≤ α := by
        have hdiff : (2 * (k : ℝ) - 3) / (2 * (k : ℝ) - 1) - ((k : ℝ) - 2) / ((k : ℝ) - 1) =
            1 / (((k : ℝ) - 1) * (2 * (k : ℝ) - 1)) := by
          field_simp [hk1_pos.ne', hk21_pos.ne']; ring
        linarith
      have hα_hi : α < 1 := by
        have h1 : (2 * (k : ℝ) - 3) / (2 * (k : ℝ) - 1) < 1 :=
          (div_lt_one hk21_pos).mpr (by linarith)
        linarith
      have hr1 : 0 < 1 / 2 - ((k : ℝ) - 1 / 2) * δ := by
        have hmul : ((k : ℝ) - 1 / 2) * δ < (k : ℝ) * (1 / (2 * (k : ℝ) ^ 2)) := by nlinarith
        have hle : (k : ℝ) * (1 / (2 * (k : ℝ) ^ 2)) ≤ 1 / 6 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
        linarith
      have hr2 : 0 < 1 / (2 * (k : ℝ) - 1) - ((k : ℝ) - 1) * δ := by
        have hmul : ((k : ℝ) - 1) * δ <
            ((k : ℝ) - 1) * (1 / (((k : ℝ) - 1) * (2 * (k : ℝ) - 1))) :=
          mul_lt_mul_of_pos_left hδ_km1 hk1_pos
        have heq : ((k : ℝ) - 1) * (1 / (((k : ℝ) - 1) * (2 * (k : ℝ) - 1))) =
            1 / (2 * (k : ℝ) - 1) := by field_simp [hk1_pos.ne', hk21_pos.ne']
        linarith
      obtain ⟨Qb, hQb2, hQb⟩ := cycle_even_bound_Q0 k (by omega) α hα_hi
      obtain ⟨Q₂, _, hQ₂⟩ :=
        exists_nat_rpow_neg_le hr1 (show (0 : ℝ) < (1 / 2 : ℝ) / 12 by norm_num)
      obtain ⟨Q₃, _, hQ₃⟩ := exists_nat_rpow_neg_le hr2
        (show (0 : ℝ) < (1 / 2 : ℝ) / ((8 + 12 * (k : ℝ)) * (20 / 19)) by positivity)
      refine ⟨max Qb (max Q₂ Q₃), hQb2.trans (le_max_left _ _),
        fun {d} hd {q} hq {M} c hc_lo hM C hC_nn hC2 hC_step ↦ ?_⟩
      have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hQb2.trans (le_max_left _ _)).trans hq
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by linarith
      have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
      have hth_exp : sizeThresholdExp d (2 * k + 1) δ = ((d : ℝ) + 2 - α) / 2 := by
        rw [sizeThresholdExp_def,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_two_mul_add_one k)), hdiv_eq]
        simp only [α]; ring
      have hM' : c * (q : ℝ) ^ (((d : ℝ) + 2 - α) / 2) ≤ M := by rwa [← hth_exp]
      have hQb_q := hQb q ((le_max_left _ _).trans hq)
      have hC_even := cycle_even_bound_scaled_core (by omega : 2 ≤ k) hα_lo hQb2 hQb hd
        ((le_max_left _ _).trans hq) c hc_lo hM' C hC_nn hC2 hC_step
      have hC_lo := hC_even (k - 1) (by omega) (by omega)
      have hC_hi := hC_even k (by omega) le_rfl
      have hthk : (4 * (k : ℝ) / Real.log 2) * (q : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ M :=
        threshold_of_scaled hq_pos hc_lo hM' hQb_q.1
      have hstep := hC_step (a := k - 1) (b := k) (by omega) (by omega) hthk
      rw [show 16 + 8 * ((k - 1 : ℕ) : ℝ) + 4 * (k : ℝ) = 8 + 12 * (k : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring] at hstep
      have hA_eq : evenCycleConst k = 6 * evenCycleConst (k - 1) := by
        simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using
          evenCycleConst_succ (by omega : 2 ≤ k - 1)
      have hA_sq : evenCycleConst (k - 1) * evenCycleConst k ≤ (evenCycleConst k / 2) ^ 2 := by
        have hAnn := (evenCycleConst_pos (k - 1)).le; nlinarith
      have hAk_nn : 0 ≤ evenCycleConst k := (evenCycleConst_pos k).le
      have hprod := cycle_prod_sq_le hq_pos hM_pos.le (hC_nn (2 * k))
        (evenCycleConst_pos (k - 1)).le hC_lo hC_hi hA_sq
      have hαmul : (2 * (k : ℝ) - 1) * α = (2 * (k : ℝ) - 3) - (2 * (k : ℝ) - 1) * δ := by
        dsimp only [α]; rw [mul_sub, mul_div_cancel₀ _ hk21_pos.ne']
      have hdiv1 : (2 * (k : ℝ) - 1) * (1 / (2 * (k : ℝ) - 1)) = 1 :=
        mul_one_div_cancel hk21_pos.ne'
      have hfin := cycle_main2_finish (y := (d : ℝ) + 2 - α) (s := ((k : ℝ) - 1 / 2) * δ)
        (r2 := 1 / (2 * (k : ℝ) - 1) - ((k : ℝ) - 1) * δ) (K_lin := 8 + 12 * (k : ℝ))
        (A := evenCycleConst k / 2) (E_const := cycleErrConst (2 * k + 1) - 1)
        hd hq1 hc_lo hM' hstep (by positivity) (by positivity) hprod
        (by
          rw [psiExp_def, psiExp_def, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          push_cast; linarith)
        (by apply mul_left_cancel₀ hk21_pos.ne'; linarith)
        (hQ₂ q ((le_max_left _ _).trans ((le_max_right _ _).trans hq)))
        (hQ₃ q ((le_max_right _ _).trans ((le_max_right _ _).trans hq)))
        (by
          rw [cycleErrConst_eq_evenCycleConst (by omega : 2 * k + 1 ≠ 4), hdiv_eq]
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
          linarith)
      simpa only [show k - 1 + k + 2 = 2 * k + 1 by omega,
        show -((((2 * k + 1 : ℕ) : ℝ) / 2 - 1) * δ) = -(((k : ℝ) - 1 / 2) * δ) by
          push_cast; ring] using hfin

private lemma epsExp_pos {n : ℕ} (hn : 4 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) : 0 < epsExp n δ := by
  rw [epsExp_def]
  split_ifs with he
  · obtain ⟨k, rfl⟩ := he
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    rw [show (k + k) / 2 = k by omega]
    have hlt : ((k : ℝ) - 2) / ((k : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp he
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    rw [show (2 * k + 1) / 2 = k by omega]
    have hlt : (2 * (k : ℝ) - 3) / (2 * (k : ℝ) - 1) < 1 :=
      (div_lt_one (by linarith)).mpr (by linarith)
    linarith

private lemma zero_le_cycleErrConst_sub_one (n : ℕ) : 0 ≤ cycleErrConst n - 1 := by
  by_cases h4 : n = 4
  · rw [h4, cycleErrConst_four]; norm_num
  · rw [cycleErrConst_of_ne_four h4]
    have hpow : (1 : ℝ) ≤ 6 ^ (n / 2 - 2) := one_le_pow₀ (by norm_num)
    have hdiv : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith

private lemma cycle_main2_near_of {F : Type*} [Field F] [Fintype F] {d n : ℕ} {δ M : ℝ}
    {E' : Finset (Fin d → F)} (C : ℕ → ℝ)
    (hq2 : (Fintype.card F : ℝ) ^ (-epsExp n δ) ≤ 1 / 20)
    (hM : (Fintype.card F : ℝ) ^ sizeThresholdExp d n δ ≤ M)
    (hE'_lo : (1 - (Fintype.card F : ℝ) ^ (-epsExp n δ)) * M ≤ (E'.card : ℝ))
    (hE'_hi : (E'.card : ℝ) ≤ M)
    (hQ₁ : ∀ (c : ℝ), 19 / 20 ≤ c →
      c * (Fintype.card F : ℝ) ^ sizeThresholdExp d n δ ≤ (E'.card : ℝ) → 0 < E'.card →
      |C n - (E'.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n| ≤
        (cycleErrConst n - 1) * ((E'.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n) *
          (Fintype.card F : ℝ) ^ (-(((n : ℝ) / 2 - 1) * δ))) :
    |C n - (E'.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n| ≤
      (cycleErrConst n - 1) * (M ^ n / (Fintype.card F : ℝ) ^ n) *
        (Fintype.card F : ℝ) ^ (-(((n : ℝ) / 2 - 1) * δ)) := by
  set c : ℝ := 1 - (Fintype.card F : ℝ) ^ (-epsExp n δ)
  have hc_lo : 19 / 20 ≤ c := by dsimp only [c]; linarith
  have hE'_sc : c * (Fintype.card F : ℝ) ^ sizeThresholdExp d n δ ≤ (E'.card : ℝ) :=
    (mul_le_mul_of_nonneg_left hM (by linarith)).trans hE'_lo
  have hE'pos : 0 < E'.card := Nat.cast_pos.mp <| lt_of_lt_of_le (mul_pos (by linarith)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _)) hE'_sc
  have hbd := hQ₁ c hc_lo hE'_sc hE'pos
  have hMn : (E'.card : ℝ) ^ n ≤ M ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) hE'_hi n
  have hc_nn : 0 ≤ cycleErrConst n - 1 := zero_le_cycleErrConst_sub_one n
  exact hbd.trans (by gcongr)

/-- Polynomial-saving asymptotic bound for distance `n`-cycles (`4 ≤ n`, ). -/
theorem abs_distCycleCount_sub_le_cor (n : ℕ) (hn : 4 ≤ n) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :
    ∃ Q₀ : ℕ, ∀ {d : ℕ}, 2 ≤ d → ∀ {F : Type*} [Field F] [Fintype F],
      ringChar F ≠ 2 → Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ (E : Finset (Fin d → F)),
        (Fintype.card F : ℝ) ^ sizeThresholdExp d n δ ≤ (E.card : ℝ) →
        |(distCycleCount E t n : ℝ) - (E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n| ≤
          cycleErrConst n * ((E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n) *
            (Fintype.card F : ℝ) ^ (-(((n : ℝ) / 2 - 1) * δ)) := by
  obtain ⟨Q₀, _, hQ₀⟩ := cycle_main2_scaled_core n hn δ hδ0 hδ1
  refine ⟨Q₀, fun {d} hd {F} _ _ hchar hq {t} ht E hE ↦ ?_⟩
  have hEpos : 0 < E.card := Nat.cast_pos.mp <|
    lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _) hE
  have hbd := hQ₀ hd hq 1 (by norm_num) (by simpa only [one_mul] using hE)
    (fun m ↦ (distCycleCount E t m : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
    (distCycleCount_two_le_of_th hchar hd ht)
    (fun ha hab hth ↦ abs_distCycleCount_step_le hchar hd ht hEpos ha hab hth)
  refine hbd.trans ?_
  have h1 : cycleErrConst n - 1 ≤ cycleErrConst n := by linarith
  gcongr

/-- Polynomial-saving asymptotic bound for dot-product `n`-cycles (`4 ≤ n`,
). -/
theorem abs_prodCycleCount_sub_le_cor (n : ℕ) (hn : 4 ≤ n) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :
    ∃ Q₀ : ℕ, ∀ {d : ℕ}, 2 ≤ d → ∀ {F : Type*} [Field F] [Fintype F],
      Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ (E : Finset (Fin d → F)),
        (Fintype.card F : ℝ) ^ sizeThresholdExp d n δ ≤ (E.card : ℝ) →
        |(prodCycleCount E t n : ℝ) - (E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n| ≤
          cycleErrConst n * ((E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n) *
            (Fintype.card F : ℝ) ^ (-(((n : ℝ) / 2 - 1) * δ)) := by
  obtain ⟨Q₀, _, hQ₀⟩ := cycle_main2_scaled_core n hn δ hδ0 hδ1
  refine ⟨Q₀, fun {d} hd {F} _ _ hq {t} ht E hE ↦ ?_⟩
  have hEpos : 0 < E.card := Nat.cast_pos.mp <|
    lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _) hE
  have hbd := hQ₀ hd hq 1 (by norm_num) (by simpa only [one_mul] using hE)
    (fun m ↦ (prodCycleCount E t m : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
    (prodCycleCount_two_le_of_th ht)
    (fun ha hab hth ↦ abs_prodCycleCount_step_le ht hEpos ha hab hth)
  refine hbd.trans ?_
  have h1 : cycleErrConst n - 1 ≤ cycleErrConst n := by linarith
  gcongr

/-- Polynomial-saving asymptotic bound for distance `n`-cycles (`5 ≤ n`, ). -/
theorem abs_distCycleCount_sub_le_of_five_le (n : ℕ) (hn : 5 ≤ n) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :
    ∃ Q₀ : ℕ, ∀ {d : ℕ}, 2 ≤ d → ∀ {F : Type*} [Field F] [Fintype F],
      ringChar F ≠ 2 → Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ (E : Finset (Fin d → F)),
        (Fintype.card F : ℝ) ^ sizeThresholdExp d n δ ≤ (E.card : ℝ) →
        |(distCycleCount E t n : ℝ) - (E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n| ≤
          cycleErrConst n * ((E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n) *
            (Fintype.card F : ℝ) ^ (-(((n : ℝ) / 2 - 1) * δ)) :=
  abs_distCycleCount_sub_le_cor n (by omega) δ hδ0 hδ1

/-- Polynomial-saving asymptotic bound for dot-product `n`-cycles (`5 ≤ n`, ). -/
theorem abs_prodCycleCount_sub_le_of_five_le (n : ℕ) (hn : 5 ≤ n) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :
    ∃ Q₀ : ℕ, ∀ {d : ℕ}, 2 ≤ d → ∀ {F : Type*} [Field F] [Fintype F],
      Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ (E : Finset (Fin d → F)),
        (Fintype.card F : ℝ) ^ sizeThresholdExp d n δ ≤ (E.card : ℝ) →
        |(prodCycleCount E t n : ℝ) - (E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n| ≤
          cycleErrConst n * ((E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n) *
            (Fintype.card F : ℝ) ^ (-(((n : ℝ) / 2 - 1) * δ)) :=
  abs_prodCycleCount_sub_le_cor n (by omega) δ hδ0 hδ1

/-- Near-threshold slack distance-cycle asymptotic bound with error constant `cycleErrConst n - 1`
for subset pruning (`1 - q^(-epsExp n δ)` fraction of `M`). -/
theorem abs_distCycleCount_sub_le_near (n : ℕ) (hn : 4 ≤ n) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :
    ∃ Q₀ : ℕ, ∀ {d : ℕ}, 2 ≤ d → ∀ {F : Type*} [Field F] [Fintype F],
      ringChar F ≠ 2 → Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ (E' : Finset (Fin d → F)) (M : ℝ),
        (Fintype.card F : ℝ) ^ sizeThresholdExp d n δ ≤ M →
        (1 - (Fintype.card F : ℝ) ^ (-epsExp n δ)) * M ≤ (E'.card : ℝ) →
        (E'.card : ℝ) ≤ M →
        |(distCycleCount E' t n : ℝ) - (E'.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n| ≤
          (cycleErrConst n - 1) * (M ^ n / (Fintype.card F : ℝ) ^ n) *
            (Fintype.card F : ℝ) ^ (-(((n : ℝ) / 2 - 1) * δ)) := by
  obtain ⟨Q₁, _, hQ₁⟩ := cycle_main2_scaled_core n hn δ hδ0 hδ1
  obtain ⟨Q₂, _, hQ₂⟩ := exists_nat_rpow_neg_le (epsExp_pos hn hδ0)
    (show (0 : ℝ) < 1 / 20 by norm_num)
  refine ⟨max Q₁ Q₂, fun {d} hd {F} _ _ hchar hq {t} ht E' M hM hE'_lo hE'_hi ↦
    cycle_main2_near_of (fun m ↦ (distCycleCount E' t m : ℝ))
      (hQ₂ (Fintype.card F) ((le_max_right _ _).trans hq)) hM hE'_lo hE'_hi
      fun c hc hsc hpos ↦ hQ₁ hd ((le_max_left _ _).trans hq) c hc hsc
        (fun m ↦ (distCycleCount E' t m : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
        (distCycleCount_two_le_of_th hchar hd ht)
        (fun ha hab hth ↦ abs_distCycleCount_step_le hchar hd ht hpos ha hab hth)⟩

/-- Near-threshold slack dot-product cycle asymptotic bound with error constant
`cycleErrConst n - 1` for subset pruning (`1 - q^(-epsExp n δ)` fraction of `M`). -/
theorem abs_prodCycleCount_sub_le_near (n : ℕ) (hn : 4 ≤ n) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :
    ∃ Q₀ : ℕ, ∀ {d : ℕ}, 2 ≤ d → ∀ {F : Type*} [Field F] [Fintype F],
      Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ (E' : Finset (Fin d → F)) (M : ℝ),
        (Fintype.card F : ℝ) ^ sizeThresholdExp d n δ ≤ M →
        (1 - (Fintype.card F : ℝ) ^ (-epsExp n δ)) * M ≤ (E'.card : ℝ) →
        (E'.card : ℝ) ≤ M →
        |(prodCycleCount E' t n : ℝ) - (E'.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n| ≤
          (cycleErrConst n - 1) * (M ^ n / (Fintype.card F : ℝ) ^ n) *
            (Fintype.card F : ℝ) ^ (-(((n : ℝ) / 2 - 1) * δ)) := by
  obtain ⟨Q₁, _, hQ₁⟩ := cycle_main2_scaled_core n hn δ hδ0 hδ1
  obtain ⟨Q₂, _, hQ₂⟩ := exists_nat_rpow_neg_le (epsExp_pos hn hδ0)
    (show (0 : ℝ) < 1 / 20 by norm_num)
  refine ⟨max Q₁ Q₂, fun {d} hd {F} _ _ hq {t} ht E' M hM hE'_lo hE'_hi ↦
    cycle_main2_near_of (fun m ↦ (prodCycleCount E' t m : ℝ))
      (hQ₂ (Fintype.card F) ((le_max_right _ _).trans hq)) hM hE'_lo hE'_hi
      fun c hc hsc hpos ↦ hQ₁ hd ((le_max_left _ _).trans hq) c hc hsc
        (fun m ↦ (prodCycleCount E' t m : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
        (prodCycleCount_two_le_of_th ht)
        (fun ha hab hth ↦ abs_prodCycleCount_step_le ht hpos ha hab hth)⟩

end Main2AndNear

end Papers.arxiv_2101_00748
