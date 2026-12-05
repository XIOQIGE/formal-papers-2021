module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohdan Kivva, "Improved upper bounds for
   the rigidity of Kronecker products", arXiv:2103.05631, https://arxiv.org/abs/2103.05631, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05631.HadamardApplications
public import Papers.arxiv_2103_05631.NonUniformRigidity
public import Papers.arxiv_2103_05631.PaleyRigidity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Non-Rigidity of Kronecker Closures and Hadamard Matrix Families

This module completes Section 6 (`\label{sec:Hadamard}`) and Section 1.4
(`\label{sec:Hadamard-intr}`) of Bohdan Kivva, *"Improved upper bounds for the rigidity of
Kronecker products"* (`arXiv:2103.05631`):

## Main definitions

* `kroneckerClosureFamily`: the Kronecker closure of any family of square matrices.
* `paleyOrBoundedHadamardFamily`: starter family `ℱ₀` of all Paley Type I and Paley Type II
  Hadamard matrices over arbitrary finite fields together with all integer Hadamard matrices of
  order at most `b₀`.
* `PaleyHadamardStrictRowColumnBoundConjecture`, `BabaiHadamardNotStrictlyValiantRigidConjecture`:
  open conjectures on the strict rational row–column rigidity of Paley–Hadamard matrices
  (**Remark 1.7**) and Babai's conjecture on the strict Valiant non-rigidity of Hadamard matrices
  (**Conjecture 1.5**).

## Main results

* `rowColumnRigidity_piKronecker_bounded_or_nonRigid`: dichotomy for Kronecker products of
  matrices of bounded order and sufficiently non-rigid matrices
  (**Theorem 6.1 / Theorem 1.8**, `\label{thm:bounded-and-non-rigid}`).
* `isNotValiantRigidFamily_kroneckerClosure`: closure of non-rigid and bounded-order matrix
  families under arbitrary finite Kronecker products (**Corollary 1.9**).
* `paleyHadamard_rowColumnRigidity_le`, `rowColumnRigidity_of_mem_paleyHadamardAllFamily_le`:
  row–column rigidity upper bound of Dvir–Liu (2020) and Babai–Kivva (2021) for Paley Type I and
  Type II Hadamard matrices over `ℂ` (**Theorem 6.2**, `\label{thm:paley-hadamard-bound}`).
* `isNotAbsolutelyValiantRigidFamily_kroneckerClosure_paleyHadamard`,
  `isNotValiantRigidFamily_kroneckerClosure_paleyHadamard_complex`: absolute (and complex) Valiant
  non-rigidity of the Kronecker closure of all Paley–Hadamard matrices and bounded-order Hadamard
  matrices (**Theorem 6.3 / Theorem 1.6**, `\label{thm:main-Hadamard}`).
* `isNotValiantRigidFamily_kroneckerClosure_paleyHadamard_of_strict`: strict rational Valiant
  non-rigidity conditional on `PaleyHadamardStrictRowColumnBoundConjecture`, proved under standard
  Lean axioms (**Remark 1.7**).
* `exists_unequal_paley_hadamard_in_kroneckerClosure`,
  `exists_strictMono_hadamard_kroneckerClosure_paleyHadamard`: non-degenerate Hadamard witnesses in
  `kroneckerClosureFamily (paleyOrBoundedHadamardFamily b₀)`.
-/

public section

namespace Papers.arxiv_2103_05631

open PaperLib
open scoped BigOperators Kronecker Matrix

/-! ### 1. Analytic and Kronecker-splitting helpers -/

section Helpers

private lemma two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (2 / 3 : ℝ) < 2 := by
    have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 < 8 := by
      have : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos 1]
    have h3 : (Real.exp (2 / 3 : ℝ)) ^ 3 < 2 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num; exact h2
    by_contra hge
    push Not at hge
    have hpow := pow_le_pow_left₀ (by norm_num) hge 3
    linarith
  rw [← Real.log_exp (2 / 3 : ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) hexp

private lemma log_div_self_anti {t₁ t₂ : ℝ} (ht₁ : Real.exp 1 ≤ t₁) (ht : t₁ ≤ t₂) :
    Real.log t₂ / t₂ ≤ Real.log t₁ / t₁ := by
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (Real.exp_pos 1) ht₁
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht₁_pos ht
  have hlog1 : 1 ≤ Real.log t₁ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ht₁
  have hdiff : Real.log t₂ - Real.log t₁ ≤ (t₂ / t₁ - 1) * Real.log t₁ := by
    rw [← Real.log_div ht₂_pos.ne' ht₁_pos.ne']
    have h1 : Real.log (t₂ / t₁) ≤ t₂ / t₁ - 1 :=
      Real.log_le_sub_one_of_pos (div_pos ht₂_pos ht₁_pos)
    have h2 : 0 ≤ t₂ / t₁ - 1 := sub_nonneg.mpr ((one_le_div ht₁_pos).mpr ht)
    nlinarith
  rw [div_le_div_iff₀ ht₂_pos ht₁_pos]
  have hmul : Real.log t₂ * t₁ ≤ (t₂ / t₁ * Real.log t₁) * t₁ :=
    mul_le_mul_of_nonneg_right (by linarith) ht₁_pos.le
  have hid : t₂ / t₁ * Real.log t₁ * t₁ = Real.log t₁ * t₂ := by
    field_simp [ht₁_pos.ne']
  linarith

private lemma log_sq_div_self_anti {u₁ u₂ : ℝ} (hu₁ : Real.exp 2 ≤ u₁) (hu : u₁ ≤ u₂) :
    (Real.log u₂) ^ 2 / u₂ ≤ (Real.log u₁) ^ 2 / u₁ := by
  have hu₁_pos : 0 < u₁ := lt_of_lt_of_le (Real.exp_pos 2) hu₁
  have hu₂_pos : 0 < u₂ := lt_of_lt_of_le hu₁_pos hu
  have hlog1 : 2 ≤ Real.log u₁ := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hu₁
  have hlog12 : Real.log u₁ ≤ Real.log u₂ := Real.log_le_log hu₁_pos hu
  set s : ℝ := (Real.log u₂ - Real.log u₁) / 2
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith
  have hratio : Real.log u₂ / Real.log u₁ ≤ 1 + s := by
    rw [div_le_iff₀ (by linarith)]
    dsimp only [s]
    nlinarith
  have hsq_exp : (1 + s) ^ 2 ≤ u₂ / u₁ := by
    have h1 : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    have h2 : (1 + s) ^ 2 ≤ (Real.exp s) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    have hexp : (Real.exp s) ^ 2 = u₂ / u₁ := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat]
      dsimp only [s]
      rw [mul_div_cancel₀ _ (by norm_num), Real.exp_sub, Real.exp_log hu₂_pos,
        Real.exp_log hu₁_pos]
    linarith
  have hdiv_sq : (Real.log u₂ / Real.log u₁) ^ 2 ≤ u₂ / u₁ :=
    (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hratio 2).trans hsq_exp
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos (by linarith)) hu₁_pos] at hdiv_sq
  rw [div_le_div_iff₀ hu₂_pos hu₁_pos]
  nlinarith

private lemma log_le_rpow_div {u α : ℝ} (hu : 0 < u) (hα : 0 < α) :
    Real.log u ≤ u ^ α / α := by
  rw [le_div_iff₀ hα, mul_comm, ← Real.log_rpow hu]
  linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu α)]

private lemma psi_lower_bound {ε d_max N_H γ_min : ℝ} {L : ℕ}
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hL_ge1 : 1 ≤ (L : ℝ)) (hL_le : (L : ℝ) ≤ (5 / 3) * Real.log (Real.log d_max))
    (hdmax_gt : Real.exp (Real.exp 6) < d_max) (hdmax_le : d_max ≤ N_H)
    (hNH_gt : Real.exp (Real.exp 20) < N_H)
    (hγ_ge : 12 * (Real.log (Real.log d_max)) ^ 2 / (ε ^ 3 * Real.log d_max) ≤ γ_min) :
    (3 / 2) * Real.log (Real.log N_H) / (ε * Real.log N_H) ≤
      ε ^ 2 * γ_min / (4 * (L : ℝ)) - Real.log (L : ℝ) / Real.log N_H := by
  have hdmax_pos : 0 < d_max := lt_trans (Real.exp_pos _) hdmax_gt
  have hNH_pos : 0 < N_H := lt_trans (Real.exp_pos _) hNH_gt
  have hlog_dmax_gt : Real.exp 6 < Real.log d_max := by
    rw [← Real.log_exp (Real.exp 6)]; exact Real.log_lt_log (Real.exp_pos _) hdmax_gt
  have hloglog_dmax_gt : 6 < Real.log (Real.log d_max) := by
    rw [← Real.log_exp 6]; exact Real.log_lt_log (Real.exp_pos _) hlog_dmax_gt
  have hlog_NH_gt : Real.exp 20 < Real.log N_H := by
    rw [← Real.log_exp (Real.exp 20)]; exact Real.log_lt_log (Real.exp_pos _) hNH_gt
  have hloglog_NH_gt : 20 < Real.log (Real.log N_H) := by
    rw [← Real.log_exp 20]; exact Real.log_lt_log (Real.exp_pos _) hlog_NH_gt
  have hlog_dmax_le : Real.log d_max ≤ Real.log N_H := Real.log_le_log hdmax_pos hdmax_le
  have hloglog_dmax_le : Real.log (Real.log d_max) ≤ Real.log (Real.log N_H) :=
    Real.log_le_log (lt_trans (Real.exp_pos 6) hlog_dmax_gt) hlog_dmax_le
  have h1_ratio : Real.log (Real.log N_H) / Real.log N_H ≤
      Real.log (Real.log d_max) / Real.log d_max := by
    have he1 : Real.exp 1 ≤ Real.log d_max :=
      (Real.exp_le_exp.mpr (by norm_num)).trans hlog_dmax_gt.le
    exact log_div_self_anti he1 hlog_dmax_le
  have hfirst : (9 / 5) * (Real.log (Real.log N_H) / (ε * Real.log N_H)) ≤
      ε ^ 2 * γ_min / (4 * (L : ℝ)) := by
    have hnum : ε ^ 2 * (12 * (Real.log (Real.log d_max)) ^ 2 / (ε ^ 3 * Real.log d_max)) ≤
        ε ^ 2 * γ_min := mul_le_mul_of_nonneg_left hγ_ge (sq_nonneg ε)
    have hlogd_pos : 0 < Real.log d_max := lt_trans (Real.exp_pos 6) hlog_dmax_gt
    have hloglogd_pos : 0 < Real.log (Real.log d_max) := lt_trans (by norm_num) hloglog_dmax_gt
    have hnum_nonneg :
        0 ≤ ε ^ 2 * (12 * (Real.log (Real.log d_max)) ^ 2 / (ε ^ 3 * Real.log d_max)) :=
      mul_nonneg (sq_nonneg _)
        (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (mul_nonneg (pow_nonneg hε0.le 3) hlogd_pos.le))
    have hdiv1 :
        (ε ^ 2 * (12 * (Real.log (Real.log d_max)) ^ 2 / (ε ^ 3 * Real.log d_max))) /
          (4 * ((5 / 3) * Real.log (Real.log d_max))) ≤
        ε ^ 2 * γ_min / (4 * (L : ℝ)) :=
      div_le_div₀ (hnum_nonneg.trans hnum) hnum (by linarith : 0 < 4 * (L : ℝ)) (by nlinarith)
    have hid :
        (ε ^ 2 * (12 * (Real.log (Real.log d_max)) ^ 2 / (ε ^ 3 * Real.log d_max))) /
          (4 * ((5 / 3) * Real.log (Real.log d_max))) =
        (9 / 5) * (Real.log (Real.log d_max) / (ε * Real.log d_max)) := by
      rw [← mul_div_assoc, div_div, ← mul_div_assoc,
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    have hmono : Real.log (Real.log N_H) / (ε * Real.log N_H) ≤
        Real.log (Real.log d_max) / (ε * Real.log d_max) := by
      rw [mul_comm ε, div_mul_eq_div_div, mul_comm ε, div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right h1_ratio hε0.le
    linarith
  have hsecond : Real.log (L : ℝ) / Real.log N_H ≤
      (3 / 10) * (Real.log (Real.log N_H) / (ε * Real.log N_H)) := by
    set y : ℝ := Real.log (Real.log N_H)
    have hL_le_y : (L : ℝ) ≤ (5 / 3) * y := hL_le.trans (by nlinarith)
    have hlogL_le : Real.log (L : ℝ) ≤ (3 / 5) * y := by
      have h1 : Real.log (L : ℝ) ≤ Real.log ((5 / 3) * y) :=
        Real.log_le_log (by linarith) hL_le_y
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      have h53 : Real.log (5 / 3 : ℝ) ≤ 2 / 3 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 3)]
      have hlogy : Real.log y ≤ 2 * Real.sqrt y := by
        have h := log_le_rpow_div (u := y) (α := 1 / 2) (by linarith) (by norm_num)
        rw [← Real.sqrt_eq_rpow] at h
        linarith
      have hsqrt_le : 4 * Real.sqrt y ≤ y := by
        have h4 : (4 : ℝ) ≤ Real.sqrt y := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
          exact Real.sqrt_le_sqrt (by linarith)
        have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
        nlinarith [Real.sqrt_nonneg y]
      linarith
    have hlogN_pos : 0 < Real.log N_H := lt_trans (Real.exp_pos 20) hlog_NH_gt
    have hdiv_eps : (3 / 5) * y / Real.log N_H ≤ (3 / 10) * (y / (ε * Real.log N_H)) := by
      have hid : (3 / 10) * (y / (ε * Real.log N_H)) = ((3 / 5) * y) / (2 * ε * Real.log N_H) := by
        field_simp [hε0.ne', hlogN_pos.ne']
        ring
      rw [hid]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
    exact (div_le_div_of_nonneg_right hlogL_le hlogN_pos.le).trans hdiv_eps
  rw [mul_div_assoc]
  linarith

private lemma rpow_neg_mul_psi_le {ε N_H ψ : ℝ} (hε0 : 0 < ε)
    (hNH_gt : Real.exp (Real.exp 20) < N_H)
    (hψ : (3 / 2) * Real.log (Real.log N_H) / (ε * Real.log N_H) ≤ ψ) :
    N_H ^ (-ε * ψ) ≤ 1 / (2 * Real.log N_H) := by
  have hNH_pos : 0 < N_H := lt_trans (Real.exp_pos _) hNH_gt
  have hlogN_gt : Real.exp 20 < Real.log N_H := by
    rw [← Real.log_exp (Real.exp 20)]; exact Real.log_lt_log (Real.exp_pos _) hNH_gt
  have hlogN_pos : 0 < Real.log N_H := lt_trans (Real.exp_pos 20) hlogN_gt
  have hloglogN_gt : 20 < Real.log (Real.log N_H) := by
    rw [← Real.log_exp 20]; exact Real.log_lt_log (Real.exp_pos _) hlogN_gt
  have hexp_ge : Real.log (2 * Real.log N_H) ≤ ε * ψ * Real.log N_H := by
    have h1 : (3 / 2) * Real.log (Real.log N_H) ≤ ε * ψ * Real.log N_H := by
      have hmul := mul_le_mul_of_nonneg_right hψ (mul_pos hε0 hlogN_pos).le
      rw [div_mul_cancel₀ _ (mul_pos hε0 hlogN_pos).ne'] at hmul
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [Real.log_mul (by norm_num) hlogN_pos.ne']
    linarith
  rw [Real.rpow_def_of_pos hNH_pos,
    ← Real.exp_log (by positivity : 0 < 2 * Real.log N_H),
    one_div, ← Real.exp_neg, Real.exp_le_exp]
  have hring : Real.log N_H * (-ε * ψ) = -(ε * ψ * Real.log N_H) := by ring
  linarith

private lemma bounded_part_rigidity_bound {F : Type*} [Field F] {b_star m : ℕ}
    (hbstar2 : 2 ≤ b_star) {ε γ_raw γ_b NF n : ℝ}
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hγb_pos : 0 < γ_b) (hγb_le_raw : γ_b ≤ γ_raw) (hγb_le_half : γ_b ≤ 1 / 2)
    (hpow_thresh : (b_star : ℝ) ^ (1 / γ_b) ≤ NF)
    (hexp_thresh : Real.exp ((4 / (ε ^ 2 * γ_b)) ^ 2) ≤ NF)
    (hnε_le_NF : n ^ ε ≤ NF)
    (hNF_le_n : NF ≤ n)
    {dS : Fin m → ℕ} (hsmall : ∀ u : Fin m, dS u ≤ b_star)
    (MS : ∀ u : Fin m, Matrix (Fin (dS u)) (Fin (dS u)) F)
    (hNF_eq : (∏ u : Fin m, (dS u : ℝ)) = NF)
    (hbound_small :
      ∀ {k : ℕ} {d_vec : Fin k → ℕ},
        (∀ i : Fin k, d_vec i ≤ b_star) →
        ∀ (M : (i : Fin k) → Matrix (Fin (d_vec i)) (Fin (d_vec i)) F),
          let n' : ℝ := ∏ i : Fin k, (d_vec i : ℝ)
          (b_star : ℝ) ^ (1 / γ_raw) ≤ n' →
            (rowColumnRigidity (piKronecker M) ⌊n' ^ (1 - γ_raw)⌋₊ : ℝ) ≤ n' ^ ε) :
    (rowColumnRigidity (piKronecker MS) ⌊NF ^ (1 - γ_b)⌋₊ : ℝ) ≤ NF ^ ε ∧
      NF ^ (-γ_b) ≤ 1 / (2 * Real.log n) := by
  have hbstar_gt1 : (1 : ℝ) < (b_star : ℝ) := by exact_mod_cast (by omega : 1 < b_star)
  have hpow_le : (b_star : ℝ) ^ (1 / γ_raw) ≤ NF :=
    (Real.rpow_le_rpow_of_exponent_le hbstar_gt1.le
      (one_div_le_one_div_of_le hγb_pos hγb_le_raw)).trans hpow_thresh
  have hF_raw := hbound_small hsmall MS (by rwa [hNF_eq])
  rw [hNF_eq] at hF_raw
  have hexp_ge_n : Real.exp ((4 / (ε ^ 2 * γ_b)) ^ 2) ≤ n := hexp_thresh.trans hNF_le_n
  have hn_gt1 : 1 < n := by
    have h1 : (1 : ℝ) ≤ Real.exp ((4 / (ε ^ 2 * γ_b)) ^ 2) := Real.one_le_exp (sq_nonneg _)
    have h2 : (4 / (ε ^ 2 * γ_b)) ^ 2 > 0 := by positivity
    have h3 : (1 : ℝ) < Real.exp ((4 / (ε ^ 2 * γ_b)) ^ 2) := Real.one_lt_exp_iff.mpr h2
    linarith
  have hn_pos : 0 < n := by linarith
  have hlogn_ge : (4 / (ε ^ 2 * γ_b)) ^ 2 ≤ Real.log n := by
    rw [← Real.log_exp ((4 / (ε ^ 2 * γ_b)) ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hexp_ge_n
  have hlogn_pos : 0 < Real.log n := lt_of_lt_of_le (by positivity) hlogn_ge
  have hNF_pos : 0 < NF := lt_of_lt_of_le (Real.exp_pos _) hexp_thresh
  have hNF_ge1 : 1 ≤ NF := (Real.one_le_exp (sq_nonneg _)).trans hexp_thresh
  have hlogNF_ge : (4 / (ε ^ 2 * γ_b)) ^ 2 ≤ Real.log NF := by
    rw [← Real.log_exp ((4 / (ε ^ 2 * γ_b)) ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hexp_thresh
  have hlogNF_pos : 0 < Real.log NF := lt_of_lt_of_le (by positivity) hlogNF_ge
  have hfl_le : ⌊NF ^ (1 - γ_raw)⌋₊ ≤ ⌊NF ^ (1 - γ_b)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hNF_ge1 (by linarith))
  have hrc_F : (rowColumnRigidity (piKronecker MS) ⌊NF ^ (1 - γ_b)⌋₊ : ℝ) ≤ NF ^ ε :=
    (Nat.cast_le.mpr (rowColumnRigidity_anti (piKronecker MS) hfl_le)).trans hF_raw
  have hsqrt_NF_ge : 4 / (ε ^ 2 * γ_b) ≤ Real.sqrt (Real.log NF) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 / (ε ^ 2 * γ_b))]
    exact Real.sqrt_le_sqrt hlogNF_ge
  have hε_logn_le_logNF : ε * Real.log n ≤ Real.log NF := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hnε_le_NF
    rwa [Real.log_rpow hn_pos] at h
  have hsqrt_n_le : ε * Real.sqrt (Real.log n) ≤ Real.sqrt (Real.log NF) := by
    have hsq : (ε * Real.sqrt (Real.log n)) ^ 2 ≤ Real.log NF := by
      rw [mul_pow, Real.sq_sqrt hlogn_pos.le]
      nlinarith
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (mul_nonneg hε0.le (Real.sqrt_nonneg _))] at h
  have hloglog_le : Real.log (Real.log n) ≤ 2 * Real.sqrt (Real.log n) := by
    have h := log_le_rpow_div (u := Real.log n) (α := 1 / 2) hlogn_pos (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have h4sqrt_le : 4 * Real.sqrt (Real.log n) ≤ γ_b * Real.log NF := by
    have hsq : Real.sqrt (Real.log NF) * Real.sqrt (Real.log NF) = Real.log NF :=
      Real.mul_self_sqrt hlogNF_pos.le
    have h3 : 4 ≤ γ_b * ε ^ 2 * Real.sqrt (Real.log NF) := by
      have := mul_le_mul_of_nonneg_left hsqrt_NF_ge (mul_pos hγb_pos (sq_pos_of_pos hε0)).le
      linarith [show γ_b * ε ^ 2 * (4 / (ε ^ 2 * γ_b)) = 4 by
        field_simp [hγb_pos.ne', hε0.ne']]
    have h4 : 4 * Real.sqrt (Real.log NF) ≤ γ_b * ε ^ 2 * Real.log NF := by
      calc
        4 * Real.sqrt (Real.log NF)
          ≤ (γ_b * ε ^ 2 * Real.sqrt (Real.log NF)) * Real.sqrt (Real.log NF) :=
              mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
        _ = γ_b * ε ^ 2 * (Real.sqrt (Real.log NF) * Real.sqrt (Real.log NF)) := by ring
        _ = γ_b * ε ^ 2 * Real.log NF := by rw [hsq]
    have h5 : 4 * ε * Real.sqrt (Real.log n) ≤ ε * (γ_b * ε * Real.log NF) := by
      nlinarith
    have h6 : 4 * Real.sqrt (Real.log n) ≤ γ_b * ε * Real.log NF :=
      le_of_mul_le_mul_left (by linarith) hε0
    have h7 : γ_b * ε * Real.log NF ≤ γ_b * Real.log NF := by
      simpa using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : ε ≤ 1) hγb_pos.le) hlogNF_pos.le
    linarith
  have hNF_neg : NF ^ (-γ_b) ≤ 1 / (2 * Real.log n) := by
    have h2 : Real.log (2 * Real.log n) ≤ γ_b * Real.log NF := by
      have hlogn_gt16 : 16 < Real.log n := by
        have h16 : (16 : ℝ) < 4 / (ε ^ 2 * γ_b) := by
          rw [lt_div_iff₀ (mul_pos (sq_pos_of_pos hε0) hγb_pos)]
          nlinarith
        nlinarith
      have h2_le_loglog : 2 ≤ Real.log (Real.log n) := by
        have hexp2 : Real.exp 2 ≤ Real.log n := by
          have : Real.exp 2 < 8 := by
            have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
            have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            nlinarith [Real.exp_pos 1]
          linarith
        rw [← Real.log_exp 2]
        exact Real.log_le_log (Real.exp_pos 2) hexp2
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [Real.log_mul (by norm_num) hlogn_pos.ne']
      linarith
    rw [Real.rpow_def_of_pos hNF_pos,
      ← Real.exp_log (by positivity : 0 < 2 * Real.log n),
      one_div, ← Real.exp_neg, Real.exp_le_exp]
    have hring : Real.log NF * -γ_b = -(γ_b * Real.log NF) := by ring
    linarith
  exact ⟨hrc_F, hNF_neg⟩

private lemma large_part_rigidity_bound {F : Type*} [Field F] {b_star m : ℕ}
    (hbstar2 : 2 ≤ b_star) {ε NH : ℝ}
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hbstar_ge_3ε : 3 / ε ≤ (b_star : ℝ))
    (hbstar_gt_exp6 : Real.exp (Real.exp 6) < (b_star : ℝ))
    (hgamma_bstar :
      4 * Real.log (3 / ε) ≤ 12 * (Real.log (Real.log (b_star : ℝ))) ^ 2 / ε ^ 3)
    {dSc : Fin m → ℕ} (hdSc_gt_bstar : ∀ v : Fin m, b_star < dSc v)
    (MSc : ∀ v : Fin m, Matrix (Fin (dSc v)) (Fin (dSc v)) F)
    (hMSc : ∀ v : Fin m,
      (rowColumnRigidity (MSc v)
        ⌊(dSc v : ℝ) ^ (1 - 12 * (Real.log (Real.log (dSc v))) ^ 2 /
          (ε ^ 3 * Real.log (dSc v)))⌋₊ : ℝ) ≤ (dSc v : ℝ) ^ ε)
    (hNH_eq : (∏ v : Fin m, (dSc v : ℝ)) = NH)
    (hNH_gt : Real.exp (Real.exp 20) < NH) :
    ∃ ψ_H : ℝ,
      (rowColumnRigidity (piKronecker MSc) ⌊NH ^ (1 - ψ_H)⌋₊ : ℝ) ≤ NH ^ (5 * ε) ∧
      (3 / 2) * Real.log (Real.log NH) / (ε * Real.log NH) ≤ ψ_H ∧
      NH ^ (-ε * ψ_H) ≤ 1 / (2 * Real.log NH) := by
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at hNH_eq
    have h1 : (1 : ℝ) < Real.exp (Real.exp 20) := Real.one_lt_exp_iff.mpr (Real.exp_pos 20)
    linarith
  have hbstar_pos : 0 < (b_star : ℝ) := lt_trans (Real.exp_pos _) hbstar_gt_exp6
  have hlog_bstar_gt6 : Real.exp 6 < Real.log (b_star : ℝ) := by
    rw [← Real.log_exp (Real.exp 6)]; exact Real.log_lt_log (Real.exp_pos _) hbstar_gt_exp6
  have hloglog_bstar_gt6 : 6 < Real.log (Real.log (b_star : ℝ)) := by
    rw [← Real.log_exp 6]; exact Real.log_lt_log (Real.exp_pos _) hlog_bstar_gt6
  let γSc : Fin m → ℝ := fun v ↦
    12 * (Real.log (Real.log (dSc v))) ^ 2 / (ε ^ 3 * Real.log (dSc v))
  have hdSc_ge_bstar : ∀ v : Fin m, b_star ≤ dSc v := fun v ↦ (hdSc_gt_bstar v).le
  have hγSc_pos : ∀ v : Fin m, 0 < γSc v := by
    intro v
    have hv_gt : (b_star : ℝ) < (dSc v : ℝ) := by exact_mod_cast hdSc_gt_bstar v
    have hlog_v_ge : Real.log (b_star : ℝ) ≤ Real.log (dSc v : ℝ) :=
      Real.log_le_log hbstar_pos hv_gt.le
    have hlog_v : Real.exp 6 < Real.log (dSc v : ℝ) := lt_of_lt_of_le hlog_bstar_gt6 hlog_v_ge
    have hloglog_v_ge : Real.log (Real.log (b_star : ℝ)) ≤ Real.log (Real.log (dSc v : ℝ)) :=
      Real.log_le_log (lt_trans (Real.exp_pos 6) hlog_bstar_gt6) hlog_v_ge
    have hloglog_v : 6 < Real.log (Real.log (dSc v : ℝ)) :=
      lt_of_lt_of_le hloglog_bstar_gt6 hloglog_v_ge
    have h1 : 0 < Real.log (dSc v : ℝ) := lt_trans (Real.exp_pos 6) hlog_v
    have h2 : 0 < Real.log (Real.log (dSc v : ℝ)) := by linarith
    dsimp only [γSc]
    positivity
  have hγSc_d : ∀ v : Fin m, 4 * Real.log (3 / ε) ≤ γSc v * Real.log (dSc v) := by
    intro v
    have hv_gt : (b_star : ℝ) < (dSc v : ℝ) := by exact_mod_cast hdSc_gt_bstar v
    have hlog_v_ge : Real.log (b_star : ℝ) ≤ Real.log (dSc v : ℝ) :=
      Real.log_le_log hbstar_pos hv_gt.le
    have hlog_v : Real.exp 6 < Real.log (dSc v : ℝ) := lt_of_lt_of_le hlog_bstar_gt6 hlog_v_ge
    have hloglog_v_ge : Real.log (Real.log (b_star : ℝ)) ≤ Real.log (Real.log (dSc v : ℝ)) :=
      Real.log_le_log (lt_trans (Real.exp_pos 6) hlog_bstar_gt6) hlog_v_ge
    have hlog_ne : Real.log (dSc v : ℝ) ≠ 0 := (lt_trans (Real.exp_pos 6) hlog_v).ne'
    have hsq : (Real.log (Real.log (b_star : ℝ))) ^ 2 ≤ (Real.log (Real.log (dSc v : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by linarith : 0 ≤ Real.log (Real.log (b_star : ℝ))) hloglog_v_ge 2
    have heq : γSc v * Real.log (dSc v) = 12 * (Real.log (Real.log (dSc v : ℝ))) ^ 2 / ε ^ 3 := by
      dsimp only [γSc]
      field_simp [hε0.ne', hlog_ne]
    rw [heq]
    exact hgamma_bstar.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity))
  have hlem66 := rowColumnRigidity_piKronecker_ge_bound hbstar2 hm_pos hε0 (by linarith)
    hbstar_ge_3ε hdSc_ge_bstar hγSc_pos hγSc_d MSc hMSc
  set d_max : ℕ := Finset.univ.sup dSc
  set L : ℕ := Nat.floor (Real.log (Real.log d_max) / Real.log 2) + 1
  set γ_min : ℝ := Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ γSc
  set ψ_H : ℝ := ε ^ 2 * γ_min / (4 * (L : ℝ)) - Real.log (L : ℝ) / Real.log NH
  rw [hNH_eq] at hlem66
  have hdmax_gt_bstar : b_star < d_max :=
    lt_of_lt_of_le (hdSc_gt_bstar ⟨0, hm_pos⟩) (Finset.le_sup (Finset.mem_univ _))
  have hdmax_gt_exp6 : Real.exp (Real.exp 6) < (d_max : ℝ) := by
    have h1 : (b_star : ℝ) < (d_max : ℝ) := by exact_mod_cast hdmax_gt_bstar
    linarith
  have hdmax_le_NH : (d_max : ℝ) ≤ NH := by
    rw [← hNH_eq]
    have h1 : (d_max : ℝ) ≤ ((∏ v : Fin m, dSc v : ℕ) : ℝ) := by
      refine Nat.cast_le.mpr (Finset.sup_le fun v _ ↦ ?_)
      exact Finset.single_le_prod (fun w _ ↦ by have := hdSc_gt_bstar w; omega) (Finset.mem_univ v)
    simpa [Nat.cast_prod] using h1
  have hL_ge1 : 1 ≤ (L : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  have hL_le : (L : ℝ) ≤ (5 / 3) * Real.log (Real.log (d_max : ℝ)) := by
    have hdmax_pos : 0 < (d_max : ℝ) := lt_trans (Real.exp_pos _) hdmax_gt_exp6
    have hlog_dmax : Real.exp 6 < Real.log (d_max : ℝ) := by
      rw [← Real.log_exp (Real.exp 6)]; exact Real.log_lt_log (Real.exp_pos _) hdmax_gt_exp6
    have hloglog_dmax : 6 < Real.log (Real.log (d_max : ℝ)) := by
      rw [← Real.log_exp 6]; exact Real.log_lt_log (Real.exp_pos _) hlog_dmax
    have h1 : (L : ℝ) ≤ Real.log (Real.log (d_max : ℝ)) / Real.log 2 + 1 := by
      dsimp only [L]
      push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ Real.log (Real.log (d_max : ℝ)) / Real.log 2)]
    have h2 : Real.log (Real.log (d_max : ℝ)) / Real.log 2 ≤
        (3 / 2) * Real.log (Real.log (d_max : ℝ)) := by
      rw [div_le_iff₀ (by linarith [two_thirds_lt_log_two])]
      nlinarith [two_thirds_lt_log_two]
    linarith
  have hγ_min_ge :
      12 * (Real.log (Real.log (d_max : ℝ))) ^ 2 / (ε ^ 3 * Real.log (d_max : ℝ)) ≤ γ_min := by
    dsimp only [γ_min]
    refine (Finset.le_inf'_iff _ γSc).mpr fun v _ ↦ ?_
    have hv_gt : (b_star : ℝ) < (dSc v : ℝ) := by exact_mod_cast hdSc_gt_bstar v
    have hlog_v : Real.exp 6 < Real.log (dSc v : ℝ) := by
      linarith [Real.log_lt_log hbstar_pos hv_gt]
    have hlog_le : Real.log (dSc v : ℝ) ≤ Real.log (d_max : ℝ) := by
      have hv_le : dSc v ≤ d_max := Finset.le_sup (Finset.mem_univ v)
      exact Real.log_le_log (lt_trans hbstar_pos hv_gt) (by exact_mod_cast hv_le)
    have hanti := log_sq_div_self_anti
      ((Real.exp_le_exp.mpr (by norm_num)).trans hlog_v.le) hlog_le
    dsimp only [γSc]
    rw [div_mul_eq_div_div, div_mul_eq_div_div,
      div_right_comm _ (ε ^ 3), div_right_comm _ (ε ^ 3)]
    have hmul := mul_le_mul_of_nonneg_left hanti (by norm_num : (0 : ℝ) ≤ 12)
    rw [← mul_div_assoc, ← mul_div_assoc] at hmul
    exact div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ ε ^ 3)
  have hψ_ge := psi_lower_bound hε0 hε_half hL_ge1 hL_le hdmax_gt_exp6 hdmax_le_NH
    hNH_gt hγ_min_ge
  exact ⟨ψ_H, hlem66, hψ_ge, rpow_neg_mul_psi_le hε0 hNH_gt hψ_ge⟩

end Helpers

/-! ### 2. Dichotomy for Kronecker products of bounded and non-rigid matrices (Theorem 6.1) -/

section BoundedOrNonRigid

private lemma four_case_rigidity_bound {F : Type*} [Field F] {NF_nat NH_nat : ℕ}
    (hNF_ge1 : 1 ≤ NF_nat) (hNH_ge1 : 1 ≤ NH_nat)
    (F_mat : Matrix (Fin NF_nat) (Fin NF_nat) F)
    (H_mat : Matrix (Fin NH_nat) (Fin NH_nat) F)
    {ε γ_b Nb n : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hNb_lt_nε : Nb < n ^ ε)
    (hexp20_lt_nε : Real.exp (Real.exp 20) < n ^ ε)
    (hexp20_lt_nhalf : Real.exp (Real.exp 20) < n ^ (1 / 2 : ℝ))
    (hexp20_lt_n : Real.exp (Real.exp 20) < n)
    (hn_gt1 : 1 < n)
    (hNF_mul_NH : (NF_nat : ℝ) * (NH_nat : ℝ) = n)
    (hF_apply : Nb ≤ (NF_nat : ℝ) → n ^ ε ≤ (NF_nat : ℝ) →
      (rowColumnRigidity F_mat ⌊(NF_nat : ℝ) ^ (1 - γ_b)⌋₊ : ℝ) ≤ (NF_nat : ℝ) ^ ε ∧
        (NF_nat : ℝ) ^ (-γ_b) ≤ 1 / (2 * Real.log n))
    (hH_apply : Real.exp (Real.exp 20) < (NH_nat : ℝ) →
      ∃ ψ_H : ℝ,
        (rowColumnRigidity H_mat ⌊(NH_nat : ℝ) ^ (1 - ψ_H)⌋₊ : ℝ) ≤ (NH_nat : ℝ) ^ (5 * ε) ∧
        (3 / 2) * Real.log (Real.log (NH_nat : ℝ)) / (ε * Real.log (NH_nat : ℝ)) ≤ ψ_H ∧
        (NH_nat : ℝ) ^ (-ε * ψ_H) ≤ 1 / (2 * Real.log (NH_nat : ℝ))) :
    (rowColumnRigidity (F_mat ⊗ₖ H_mat) ⌊n / Real.log n⌋₊ : ℝ) ≤ n ^ (6 * ε) := by
  set NF : ℝ := (NF_nat : ℝ)
  set NH : ℝ := (NH_nat : ℝ)
  have hNF_pos : 0 < NF := Nat.cast_pos.mpr hNF_ge1
  have hNH_pos : 0 < NH := Nat.cast_pos.mpr hNH_ge1
  have hNF_ge1_r : 1 ≤ NF := Nat.one_le_cast.mpr hNF_ge1
  have hNH_ge1_r : 1 ≤ NH := Nat.one_le_cast.mpr hNH_ge1
  have hn_pos : 0 < n := by linarith
  have hlogn_gt20 : Real.exp 20 < Real.log n := by
    rw [← Real.log_exp (Real.exp 20)]; exact Real.log_lt_log (Real.exp_pos _) hexp20_lt_n
  have hlogn_pos : 0 < Real.log n := lt_trans (Real.exp_pos 20) hlogn_gt20
  have hNF_le_n : NF ≤ n := by
    have : NF * 1 ≤ NF * NH := mul_le_mul_of_nonneg_left hNH_ge1_r hNF_pos.le
    linarith
  have hNH_le_n : NH ≤ n := by
    have : 1 * NH ≤ NF * NH := mul_le_mul_of_nonneg_right hNF_ge1_r hNH_pos.le
    linarith
  by_cases hNF_small : NF ≤ n ^ ε
  · have hnhalf_le_NH : n ^ (1 / 2 : ℝ) ≤ NH := by
      have h1 : n ^ (1 / 2 : ℝ) * NF ≤ n ^ (1 / 2 : ℝ) * n ^ ε :=
        mul_le_mul_of_nonneg_left hNF_small (Real.rpow_nonneg hn_pos.le _)
      have h2 : n ^ (1 / 2 : ℝ) * n ^ ε ≤ n := by
        rw [← Real.rpow_add hn_pos]
        calc n ^ (1 / 2 + ε) ≤ n ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)
          _ = n := Real.rpow_one n
      have h3 : n ^ (1 / 2 : ℝ) * NF ≤ NH * NF := by linarith
      exact le_of_mul_le_mul_right h3 hNF_pos
    have hNH_gt_exp20 : Real.exp (Real.exp 20) < NH := lt_of_lt_of_le hexp20_lt_nhalf hnhalf_le_NH
    obtain ⟨ψ_H, hrc_H, hψ_ge, hNH_neg⟩ := hH_apply hNH_gt_exp20
    have hlogNH_ge : (1 / 2) * Real.log n ≤ Real.log NH := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hnhalf_le_NH
      rwa [Real.log_rpow hn_pos] at h
    have hψ_pos : 0 < ψ_H := by
      have hlogNH_gt : Real.exp 20 < Real.log NH := by
        rw [← Real.log_exp (Real.exp 20)]; exact Real.log_lt_log (Real.exp_pos _) hNH_gt_exp20
      have hloglogNH_gt : 20 < Real.log (Real.log NH) := by
        rw [← Real.log_exp 20]; exact Real.log_lt_log (Real.exp_pos _) hlogNH_gt
      have hpos : 0 < (3 / 2) * Real.log (Real.log NH) / (ε * Real.log NH) := by
        have : 0 < Real.log NH := lt_trans (Real.exp_pos 20) hlogNH_gt
        positivity
      linarith
    have hrank_le : ⌊NH ^ (1 - ψ_H)⌋₊ * NF_nat ≤ ⌊n / Real.log n⌋₊ := by
      refine Nat.le_floor ?_
      rw [Nat.cast_mul]
      have hNH_pow : NH ^ (-ψ_H) ≤ NH ^ (-ε * ψ_H) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.exp_pos (Real.exp 20)])
          (by nlinarith)
      have h2log : Real.log n ≤ 2 * Real.log NH := by linarith only [hlogNH_ge]
      calc
        (⌊NH ^ (1 - ψ_H)⌋₊ : ℝ) * NF
          ≤ NH ^ (1 - ψ_H) * NF :=
              mul_le_mul_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hNH_pos.le _)) hNF_pos.le
        _ = (NF * NH) * NH ^ (-ψ_H) := by
              rw [sub_eq_add_neg, Real.rpow_add hNH_pos, Real.rpow_one]; ring
        _ ≤ n * (1 / (2 * Real.log NH)) := by
              rw [hNF_mul_NH]; exact mul_le_mul_of_nonneg_left (hNH_pow.trans hNH_neg) hn_pos.le
        _ ≤ n / Real.log n := by
              rw [mul_one_div]
              exact div_le_div_of_nonneg_left hn_pos.le hlogn_pos h2log
    have hkron := rowColumnRigidity_kronecker_le F_mat H_mat 0 ⌊NH ^ (1 - ψ_H)⌋₊
    rw [zero_mul, zero_add, Fintype.card_fin] at hkron
    have hF0 : (rowColumnRigidity F_mat 0 : ℝ) ≤ NF := by
      have h1 : rowColumnRigidity F_mat 0 ≤ NF_nat := by
        simpa using rowColumnRigidity_le_card F_mat 0
      dsimp only [NF]; exact_mod_cast h1
    calc
      (rowColumnRigidity (F_mat ⊗ₖ H_mat) ⌊n / Real.log n⌋₊ : ℝ)
        ≤ (rowColumnRigidity (F_mat ⊗ₖ H_mat) (⌊NH ^ (1 - ψ_H)⌋₊ * NF_nat) : ℝ) :=
            Nat.cast_le.mpr (rowColumnRigidity_anti _ hrank_le)
      _ ≤ (rowColumnRigidity F_mat 0 : ℝ) * (rowColumnRigidity H_mat ⌊NH ^ (1 - ψ_H)⌋₊ : ℝ) := by
            rw [← Nat.cast_mul]; exact Nat.cast_le.mpr hkron
      _ ≤ NF * NH ^ (5 * ε) :=
            mul_le_mul hF0 hrc_H (Nat.cast_nonneg _) hNF_pos.le
      _ ≤ n ^ ε * n ^ (5 * ε) :=
            mul_le_mul hNF_small (Real.rpow_le_rpow hNH_pos.le hNH_le_n (by positivity))
              (Real.rpow_nonneg hNH_pos.le _) (Real.rpow_nonneg hn_pos.le _)
      _ = n ^ (6 * ε) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  · push Not at hNF_small
    have hNF_ge_Nb : Nb ≤ NF := le_trans hNb_lt_nε.le hNF_small.le
    obtain ⟨hrc_F, hNF_neg⟩ := hF_apply hNF_ge_Nb hNF_small.le
    by_cases hNH_small : NH ≤ n ^ ε
    · have hrank_le : ⌊NF ^ (1 - γ_b)⌋₊ * NH_nat ≤ ⌊n / Real.log n⌋₊ := by
        refine Nat.le_floor ?_
        rw [Nat.cast_mul]
        calc
          (⌊NF ^ (1 - γ_b)⌋₊ : ℝ) * NH
            ≤ NF ^ (1 - γ_b) * NH :=
                mul_le_mul_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hNF_pos.le _))
                  hNH_pos.le
          _ = (NF * NH) * NF ^ (-γ_b) := by
                rw [sub_eq_add_neg, Real.rpow_add hNF_pos, Real.rpow_one]; ring
          _ ≤ n * (1 / (2 * Real.log n)) := by
                rw [hNF_mul_NH]; exact mul_le_mul_of_nonneg_left hNF_neg hn_pos.le
          _ ≤ n / Real.log n := by
                rw [mul_one_div]
                exact div_le_div_of_nonneg_left hn_pos.le hlogn_pos (by linarith only [hlogn_pos])
      have hkron := rowColumnRigidity_kronecker_le F_mat H_mat ⌊NF ^ (1 - γ_b)⌋₊ 0
      rw [zero_mul, add_zero, Fintype.card_fin] at hkron
      have hH0 : (rowColumnRigidity H_mat 0 : ℝ) ≤ NH := by
        have h1 : rowColumnRigidity H_mat 0 ≤ NH_nat := by
          simpa using rowColumnRigidity_le_card H_mat 0
        dsimp only [NH]; exact_mod_cast h1
      calc
        (rowColumnRigidity (F_mat ⊗ₖ H_mat) ⌊n / Real.log n⌋₊ : ℝ)
          ≤ (rowColumnRigidity (F_mat ⊗ₖ H_mat) (⌊NF ^ (1 - γ_b)⌋₊ * NH_nat) : ℝ) :=
              Nat.cast_le.mpr (rowColumnRigidity_anti _ hrank_le)
        _ ≤ (rowColumnRigidity F_mat ⌊NF ^ (1 - γ_b)⌋₊ : ℝ) * (rowColumnRigidity H_mat 0 : ℝ) := by
              rw [← Nat.cast_mul]; exact Nat.cast_le.mpr hkron
        _ ≤ NF ^ ε * NH :=
              mul_le_mul hrc_F hH0 (Nat.cast_nonneg _) (Real.rpow_nonneg hNF_pos.le _)
        _ ≤ n ^ ε * n ^ ε :=
              mul_le_mul (Real.rpow_le_rpow hNF_pos.le hNF_le_n hε0.le) hNH_small
                hNH_pos.le (Real.rpow_nonneg hn_pos.le _)
        _ = n ^ (2 * ε) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
        _ ≤ n ^ (6 * ε) := Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)
    · push Not at hNH_small
      have hNH_gt_exp20 : Real.exp (Real.exp 20) < NH := lt_trans hexp20_lt_nε hNH_small
      obtain ⟨ψ_H, hrc_H, hψ_ge, _⟩ := hH_apply hNH_gt_exp20
      have hψ_pos : 0 < ψ_H := by
        have hlogNH_gt : Real.exp 20 < Real.log NH := by
          rw [← Real.log_exp (Real.exp 20)]; exact Real.log_lt_log (Real.exp_pos _) hNH_gt_exp20
        have hloglogNH_gt : 20 < Real.log (Real.log NH) := by
          rw [← Real.log_exp 20]; exact Real.log_lt_log (Real.exp_pos _) hlogNH_gt
        have hpos : 0 < (3 / 2) * Real.log (Real.log NH) / (ε * Real.log NH) := by
          have : 0 < Real.log NH := lt_trans (Real.exp_pos 20) hlogNH_gt
          positivity
        linarith
      have hNH_neg_n : NH ^ (-ψ_H) ≤ 1 / (2 * Real.log n) := by
        have h1 : NH ^ (-ψ_H) ≤ (n ^ ε) ^ (-ψ_H) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hNH_small.le (by linarith)
        rw [← Real.rpow_mul hn_pos.le, mul_neg, ← neg_mul] at h1
        have hψ_n : (3 / 2) * Real.log (Real.log n) / (ε * Real.log n) ≤ ψ_H := by
          have hlogNH_gt : Real.exp 20 < Real.log NH := by
            rw [← Real.log_exp (Real.exp 20)]; exact Real.log_lt_log (Real.exp_pos _) hNH_gt_exp20
          have hmono := log_div_self_anti
            ((Real.exp_le_exp.mpr (by norm_num)).trans hlogNH_gt.le)
            (Real.log_le_log hNH_pos hNH_le_n)
          have hmono' : Real.log (Real.log n) / (ε * Real.log n) ≤
              Real.log (Real.log NH) / (ε * Real.log NH) := by
            rw [mul_comm ε, div_mul_eq_div_div, mul_comm ε, div_mul_eq_div_div]
            exact div_le_div_of_nonneg_right hmono hε0.le
          rw [mul_div_assoc]
          rw [mul_div_assoc] at hψ_ge
          linarith
        exact h1.trans (rpow_neg_mul_psi_le hε0 hexp20_lt_n hψ_n)
      have hrank_le : ⌊NF ^ (1 - γ_b)⌋₊ * NH_nat + ⌊NH ^ (1 - ψ_H)⌋₊ * NF_nat ≤
          ⌊n / Real.log n⌋₊ := by
        refine Nat.le_floor ?_
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
        have h1 : (⌊NF ^ (1 - γ_b)⌋₊ : ℝ) * NH ≤ n * NF ^ (-γ_b) := by
          calc
            (⌊NF ^ (1 - γ_b)⌋₊ : ℝ) * NH
              ≤ NF ^ (1 - γ_b) * NH :=
                  mul_le_mul_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hNF_pos.le _))
                    hNH_pos.le
            _ = (NF * NH) * NF ^ (-γ_b) := by
                  rw [sub_eq_add_neg, Real.rpow_add hNF_pos, Real.rpow_one]; ring
            _ = n * NF ^ (-γ_b) := by rw [hNF_mul_NH]
        have h2 : (⌊NH ^ (1 - ψ_H)⌋₊ : ℝ) * NF ≤ n * NH ^ (-ψ_H) := by
          calc
            (⌊NH ^ (1 - ψ_H)⌋₊ : ℝ) * NF
              ≤ NH ^ (1 - ψ_H) * NF :=
                  mul_le_mul_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hNH_pos.le _))
                    hNF_pos.le
            _ = (NF * NH) * NH ^ (-ψ_H) := by
                  rw [sub_eq_add_neg, Real.rpow_add hNH_pos, Real.rpow_one]; ring
            _ = n * NH ^ (-ψ_H) := by rw [hNF_mul_NH]
        calc
          (⌊NF ^ (1 - γ_b)⌋₊ : ℝ) * NH + (⌊NH ^ (1 - ψ_H)⌋₊ : ℝ) * NF
            ≤ n * NF ^ (-γ_b) + n * NH ^ (-ψ_H) := add_le_add h1 h2
          _ ≤ n * (1 / (2 * Real.log n)) + n * (1 / (2 * Real.log n)) :=
              add_le_add (mul_le_mul_of_nonneg_left hNF_neg hn_pos.le)
                (mul_le_mul_of_nonneg_left hNH_neg_n hn_pos.le)
          _ = n / Real.log n := by field_simp [hlogn_pos.ne']; ring
      have hkron :=
        rowColumnRigidity_kronecker_le F_mat H_mat ⌊NF ^ (1 - γ_b)⌋₊ ⌊NH ^ (1 - ψ_H)⌋₊
      rw [Fintype.card_fin, Fintype.card_fin] at hkron
      calc
        (rowColumnRigidity (F_mat ⊗ₖ H_mat) ⌊n / Real.log n⌋₊ : ℝ)
          ≤ (rowColumnRigidity (F_mat ⊗ₖ H_mat)
              (⌊NF ^ (1 - γ_b)⌋₊ * NH_nat + ⌊NH ^ (1 - ψ_H)⌋₊ * NF_nat) : ℝ) :=
              Nat.cast_le.mpr (rowColumnRigidity_anti _ hrank_le)
        _ ≤ (rowColumnRigidity F_mat ⌊NF ^ (1 - γ_b)⌋₊ : ℝ) *
              (rowColumnRigidity H_mat ⌊NH ^ (1 - ψ_H)⌋₊ : ℝ) := by
              rw [← Nat.cast_mul]; exact Nat.cast_le.mpr hkron
        _ ≤ NF ^ ε * NH ^ (5 * ε) :=
              mul_le_mul hrc_F hrc_H (Nat.cast_nonneg _) (Real.rpow_nonneg hNF_pos.le _)
        _ ≤ n ^ ε * n ^ (5 * ε) :=
              mul_le_mul (Real.rpow_le_rpow hNF_pos.le hNF_le_n hε0.le)
                (Real.rpow_le_rpow hNH_pos.le hNH_le_n (by positivity))
                (Real.rpow_nonneg hNH_pos.le _) (Real.rpow_nonneg hn_pos.le _)
        _ = n ^ (6 * ε) := by rw [← Real.rpow_add hn_pos]; congr 1; ring

/-- **Theorem 6.1 / Theorem 1.8** (`\label{thm:bounded-and-non-rigid}`):
Given `0 < ε < 1 / 2` and `b ≥ 2`, there exists `N_max ≥ 2` such that for any family
$\mathcal{F}$ of square matrices over $\mathbb{F}$ where every $d \times d$ matrix
$A \in \mathcal{F}$ satisfies either $d \le b$ or
$R_{\mathbb{F}}^{rc}(A, \lfloor d^{1-\gamma}\rfloor) \le d^\varepsilon$ for
$\gamma = \frac{12(\log\log d)^2}{\varepsilon^3 \log d}$, every finite Kronecker product
$M = \bigotimes_{i=0}^{k-1} M_i$ of matrices from $\mathcal{F}$ either has total order
$n = \prod_{i=0}^{k-1} d_i \le N_{\max}$ or satisfies
$R_{\mathbb{F}}^{rc}(M, \lfloor n / \log n \rfloor) \le n^{6\varepsilon}$. -/
theorem rowColumnRigidity_piKronecker_bounded_or_nonRigid {F : Type*} [Field F]
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) {b : ℕ} (hb : 2 ≤ b) :
    ∃ N_max : ℕ, 2 ≤ N_max ∧
      ∀ (ℱ : Set (Σ d : ℕ, Matrix (Fin d) (Fin d) F)),
        (∀ p ∈ ℱ, p.1 ≤ b ∨
          (rowColumnRigidity p.2
            ⌊(p.1 : ℝ) ^ (1 - 12 * (Real.log (Real.log p.1)) ^ 2 / (ε ^ 3 * Real.log p.1))⌋₊ :
              ℝ) ≤ (p.1 : ℝ) ^ ε) →
        ∀ {k : ℕ} {d : Fin k → ℕ}
          (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) F),
          (∀ i : Fin k, ⟨d i, M i⟩ ∈ ℱ) →
          let n : ℝ := ∏ i : Fin k, (d i : ℝ)
          ∏ i : Fin k, d i ≤ N_max ∨
            (rowColumnRigidity (piKronecker M) ⌊n / Real.log n⌋₊ : ℝ) ≤ n ^ (6 * ε) := by
  classical
  have hε1 : ε < 1 := by linarith
  have h3ε_pos : 0 < 3 / ε := by positivity
  have h3ε_gt6 : 6 < 3 / ε := by rw [lt_div_iff₀ hε0]; linarith
  have hlog3ε_gt1 : 1 < Real.log (3 / ε) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  let T : ℝ := Real.sqrt (ε ^ 3 * Real.log (3 / ε) / 3) + 2
  let b_star : ℕ :=
    max (max b (Nat.ceil (3 / ε) + 1)) (Nat.ceil (Real.exp (Real.exp (max T 6))) + 1)
  have hb_le_bstar : b ≤ b_star := (le_max_left _ _).trans (le_max_left _ _)
  have hbstar2 : 2 ≤ b_star := hb.trans hb_le_bstar
  have hbstar_ge_3ε : 3 / ε ≤ (b_star : ℝ) := by
    have h1 : Nat.ceil (3 / ε) + 1 ≤ b_star := (le_max_right _ _).trans (le_max_left _ _)
    have h2 : (Nat.ceil (3 / ε) : ℝ) + 1 ≤ (b_star : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (3 / ε)]
  have hbstar_gt_expT6 : Real.exp (Real.exp (max T 6)) < (b_star : ℝ) := by
    have h1 : Nat.ceil (Real.exp (Real.exp (max T 6))) + 1 ≤ b_star := le_max_right _ _
    have h2 : (Nat.ceil (Real.exp (Real.exp (max T 6))) : ℝ) + 1 ≤ (b_star : ℝ) := by
      exact_mod_cast h1
    linarith [Nat.le_ceil (Real.exp (Real.exp (max T 6)))]
  have hbstar_gt_exp6 : Real.exp (Real.exp 6) < (b_star : ℝ) :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_right T 6))) hbstar_gt_expT6
  have hlog_bstar_gt : Real.exp (max T 6) < Real.log (b_star : ℝ) := by
    rw [← Real.log_exp (Real.exp (max T 6))]
    exact Real.log_lt_log (Real.exp_pos _) hbstar_gt_expT6
  have hloglog_bstar_gt : max T 6 < Real.log (Real.log (b_star : ℝ)) := by
    rw [← Real.log_exp (max T 6)]
    exact Real.log_lt_log (Real.exp_pos _) hlog_bstar_gt
  have hloglog_bstar_gtT : T < Real.log (Real.log (b_star : ℝ)) :=
    lt_of_le_of_lt (le_max_left _ _) hloglog_bstar_gt
  have hgamma_bstar :
      4 * Real.log (3 / ε) ≤ 12 * (Real.log (Real.log (b_star : ℝ))) ^ 2 / ε ^ 3 := by
    have hsq_pos : 0 ≤ ε ^ 3 * Real.log (3 / ε) / 3 := by positivity
    have hrt_lt : Real.sqrt (ε ^ 3 * Real.log (3 / ε) / 3) < Real.log (Real.log (b_star : ℝ)) := by
      dsimp only [T] at hloglog_bstar_gtT; linarith
    have hsq_le : ε ^ 3 * Real.log (3 / ε) / 3 ≤ (Real.log (Real.log (b_star : ℝ))) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_lt.le 2
      rwa [Real.sq_sqrt hsq_pos] at h1
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨_, _, hnoAssum⟩ := rowColumnRigidity_piKronecker_noAssum_quant_le (F := F)
  obtain ⟨γ_raw, _, hγ_raw_pos, hbound_small⟩ := hnoAssum hbstar2 hε0 hε1
  let γ_b : ℝ := min γ_raw (1 / 2)
  have hγb_pos : 0 < γ_b := lt_min hγ_raw_pos (by norm_num)
  have hγb_le_raw : γ_b ≤ γ_raw := min_le_left _ _
  have hγb_le_half : γ_b ≤ 1 / 2 := min_le_right _ _
  let B_thresh : ℝ := max ((b_star : ℝ) ^ (1 / γ_b))
    (max (Real.exp (Real.exp 20)) (Real.exp ((4 / (ε ^ 2 * γ_b)) ^ 2)))
  let N_b_nat : ℕ := max 2 (Nat.ceil B_thresh + 1)
  have hB_lt_Nb : B_thresh < (N_b_nat : ℝ) := by
    have h1 : (Nat.ceil B_thresh : ℝ) + 1 ≤ (N_b_nat : ℝ) := by
      exact_mod_cast (le_max_right 2 (Nat.ceil B_thresh + 1))
    linarith [Nat.le_ceil B_thresh]
  let N_max : ℕ := max 2 (max (Nat.ceil ((N_b_nat : ℝ) ^ (1 / ε)) + 1)
    (Nat.ceil ((Real.exp (Real.exp 20)) ^ (1 / ε)) + 1))
  refine ⟨N_max, le_max_left _ _, ?_⟩
  intro ℱ hℱ k d M hM n
  by_cases hn_small : ∏ i : Fin k, d i ≤ N_max
  · exact Or.inl hn_small
  · right
    push Not at hn_small
    have hn_cast : ((∏ i : Fin k, d i : ℕ) : ℝ) = n := by simp [n, Nat.cast_prod]
    have hn_gt_Nmax : (N_max : ℝ) < n := by
      rw [← hn_cast]; exact_mod_cast hn_small
    have hNb_rpow_lt_n : (N_b_nat : ℝ) ^ (1 / ε) < n := by
      have h1 : (Nat.ceil ((N_b_nat : ℝ) ^ (1 / ε)) : ℝ) + 1 ≤ (N_max : ℝ) := by
        exact_mod_cast (le_max_left _ _).trans (le_max_right 2 _)
      linarith [Nat.le_ceil ((N_b_nat : ℝ) ^ (1 / ε))]
    have hNb_lt_nε : (N_b_nat : ℝ) < n ^ ε := by
      have h1 := Real.rpow_lt_rpow (by positivity) hNb_rpow_lt_n hε0
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε0.ne', Real.rpow_one] at h1
    have hexp20_rpow_lt_n : (Real.exp (Real.exp 20)) ^ (1 / ε) < n := by
      have h1 : (Nat.ceil ((Real.exp (Real.exp 20)) ^ (1 / ε)) : ℝ) + 1 ≤ (N_max : ℝ) := by
        exact_mod_cast (le_max_right _ _).trans (le_max_right 2 _)
      linarith [Nat.le_ceil ((Real.exp (Real.exp 20)) ^ (1 / ε))]
    have hexp20_lt_nε : Real.exp (Real.exp 20) < n ^ ε := by
      have h1 := Real.rpow_lt_rpow (by positivity) hexp20_rpow_lt_n hε0
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε0.ne', Real.rpow_one] at h1
    have hn_gt2 : 2 < n := lt_of_le_of_lt (by exact_mod_cast (le_max_left 2 _)) hn_gt_Nmax
    have hn_gt1 : 1 < n := by linarith
    have hn_pos : 0 < n := by linarith
    have hexp20_lt_nhalf : Real.exp (Real.exp 20) < n ^ (1 / 2 : ℝ) := by
      have h1 : n ^ ε ≤ n ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)
      linarith
    have hexp20_lt_n : Real.exp (Real.exp 20) < n := by
      have hnh : n ^ (1 / 2 : ℝ) ≤ n := by
        calc n ^ (1 / 2 : ℝ) ≤ n ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by norm_num)
          _ = n := Real.rpow_one n
      linarith
    let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ d i ≤ b_star
    let Sc : Finset (Fin k) := Finset.univ \ S
    let eS : Fin S.card ≃ ↥S := S.equivFin.symm
    let eSc : Fin Sc.card ≃ ↥Sc := Sc.equivFin.symm
    let dS : Fin S.card → ℕ := fun u ↦ d (eS u).1
    let dSc : Fin Sc.card → ℕ := fun v ↦ d (eSc v).1
    let NF_nat : ℕ := ∏ u : Fin S.card, dS u
    let NH_nat : ℕ := ∏ v : Fin Sc.card, dSc v
    have hd_ge1 : ∀ i : Fin k, 1 ≤ d i := fun i ↦
      Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
        have hzero : ∏ j : Fin k, d j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
        omega
    have hNF_ge1 : 1 ≤ NF_nat := Finset.one_le_prod fun u _ ↦ hd_ge1 (eS u).1
    have hNH_ge1 : 1 ≤ NH_nat := Finset.one_le_prod fun v _ ↦ hd_ge1 (eSc v).1
    have hN_nat_prod : NF_nat * NH_nat = ∏ i : Fin k, d i := by
      have hS_prod : NF_nat = ∏ i ∈ S, d i := by
        dsimp only [NF_nat]
        rw [Fintype.prod_equiv eS dS (fun i : ↥S ↦ d i.1) (fun _ ↦ rfl),
          Finset.prod_coe_sort S d]
      have hSc_prod : NH_nat = ∏ i ∈ Sc, d i := by
        dsimp only [NH_nat]
        rw [Fintype.prod_equiv eSc dSc (fun i : ↥Sc ↦ d i.1) (fun _ ↦ rfl),
          Finset.prod_coe_sort Sc d]
      rw [hS_prod, hSc_prod, ← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    have hNF_mul_NH : (NF_nat : ℝ) * (NH_nat : ℝ) = n := by
      have h := congrArg (Nat.cast : ℕ → ℝ) hN_nat_prod
      rw [Nat.cast_mul, hn_cast] at h
      exact h
    have hNF_le_n : (NF_nat : ℝ) ≤ n := by
      have h1 : (1 : ℝ) ≤ (NH_nat : ℝ) := Nat.one_le_cast.mpr hNH_ge1
      have h2 : (NF_nat : ℝ) * 1 ≤ (NF_nat : ℝ) * (NH_nat : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      linarith only [h2, hNF_mul_NH]
    have hcard_F : Fintype.card (TupleIndex dS) = NF_nat := by
      simp [Fintype.card_pi, NF_nat]
    have hcard_H : Fintype.card (TupleIndex dSc) = NH_nat := by
      simp [Fintype.card_pi, NH_nat]
    let eF : TupleIndex dS ≃ Fin NF_nat := Fintype.equivFinOfCardEq hcard_F
    let eH : TupleIndex dSc ≃ Fin NH_nat := Fintype.equivFinOfCardEq hcard_H
    let F_mat : Matrix (Fin NF_nat) (Fin NF_nat) F :=
      Matrix.reindex eF eF (piKronecker fun u : Fin S.card ↦ M (eS u).1)
    let H_mat : Matrix (Fin NH_nat) (Fin NH_nat) F :=
      Matrix.reindex eH eH (piKronecker fun v : Fin Sc.card ↦ M (eSc v).1)
    have hF_apply : (N_b_nat : ℝ) ≤ (NF_nat : ℝ) → n ^ ε ≤ (NF_nat : ℝ) →
        (rowColumnRigidity F_mat ⌊(NF_nat : ℝ) ^ (1 - γ_b)⌋₊ : ℝ) ≤ (NF_nat : ℝ) ^ ε ∧
          (NF_nat : ℝ) ^ (-γ_b) ≤ 1 / (2 * Real.log n) := by
      intro hNF_ge hnε_le_NF
      have hB_le : B_thresh ≤ (NF_nat : ℝ) := le_trans hB_lt_Nb.le hNF_ge
      dsimp only [F_mat]
      rw [rowColumnRigidity_reindex]
      refine bounded_part_rigidity_bound hbstar2 hε0 hε_half hγb_pos hγb_le_raw hγb_le_half
        ((le_max_left _ _).trans hB_le)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hB_le)
        hnε_le_NF
        hNF_le_n
        (fun u ↦ (Finset.mem_filter.mp (eS u).2).2)
        (fun u ↦ M (eS u).1)
        (by simp [NF_nat, dS, Nat.cast_prod])
        hbound_small
    have hH_apply : Real.exp (Real.exp 20) < (NH_nat : ℝ) →
        ∃ ψ_H : ℝ,
          (rowColumnRigidity H_mat ⌊(NH_nat : ℝ) ^ (1 - ψ_H)⌋₊ : ℝ) ≤ (NH_nat : ℝ) ^ (5 * ε) ∧
          (3 / 2) * Real.log (Real.log (NH_nat : ℝ)) / (ε * Real.log (NH_nat : ℝ)) ≤ ψ_H ∧
          (NH_nat : ℝ) ^ (-ε * ψ_H) ≤ 1 / (2 * Real.log (NH_nat : ℝ)) := by
      intro hNH_gt
      have hdSc_gt : ∀ v : Fin Sc.card, b_star < dSc v := by
        intro v
        have hnotS : (eSc v).1 ∉ S := (Finset.mem_sdiff.mp (eSc v).2).2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotS
        exact hnotS
      have hMSc : ∀ v : Fin Sc.card,
          (rowColumnRigidity (M (eSc v).1)
            ⌊(dSc v : ℝ) ^ (1 - 12 * (Real.log (Real.log (dSc v))) ^ 2 /
              (ε ^ 3 * Real.log (dSc v)))⌋₊ : ℝ) ≤ (dSc v : ℝ) ^ ε := by
        intro v
        rcases hℱ ⟨dSc v, M (eSc v).1⟩ (hM (eSc v).1) with hle_b | hbound
        · exfalso; dsimp only at hle_b; have := hdSc_gt v; omega
        · exact hbound
      dsimp only [H_mat]
      simp only [rowColumnRigidity_reindex]
      exact large_part_rigidity_bound hbstar2 hε0 hε_half hbstar_ge_3ε hbstar_gt_exp6
        hgamma_bstar hdSc_gt (fun v ↦ M (eSc v).1) hMSc
        (by simp [NH_nat, dSc, Nat.cast_prod]) hNH_gt
    have hsplit_eq :
        rowColumnRigidity (piKronecker M) ⌊n / Real.log n⌋₊ =
          rowColumnRigidity (F_mat ⊗ₖ H_mat) ⌊n / Real.log n⌋₊ := by
      rw [rowColumnRigidity_piKronecker_split S d M]
      dsimp only [F_mat, H_mat]
      have hsub : Matrix.reindex (eF.prodCongr eH) (eF.prodCongr eH)
          (piKronecker (fun u : Fin S.card ↦ M (eS u).1) ⊗ₖ
            piKronecker (fun v : Fin Sc.card ↦ M (eSc v).1)) =
          Matrix.reindex eF eF (piKronecker (fun u : Fin S.card ↦ M (eS u).1)) ⊗ₖ
            Matrix.reindex eH eH (piKronecker (fun v : Fin Sc.card ↦ M (eSc v).1)) := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp [Matrix.reindex_apply]
      rw [← hsub, rowColumnRigidity_reindex]
    rw [hsplit_eq]
    exact four_case_rigidity_bound hNF_ge1 hNH_ge1 F_mat H_mat hε0 hε_half
      hNb_lt_nε hexp20_lt_nε hexp20_lt_nhalf hexp20_lt_n hn_gt1 hNF_mul_NH hF_apply hH_apply

end BoundedOrNonRigid

/-! ### 3. Kronecker closure of non-rigid families (Corollary 1.9) -/

section KroneckerClosureNonRigid

/-- The **Kronecker closure** of a family $\mathcal{F}$ of square matrices over `R`: all
finite iterated Kronecker products $\bigotimes_{i=0}^{k-1} M_i$ of matrices from $\mathcal{F}$,
reindexed onto `Fin (∏ i, d i)` (Section 1.4, Corollary 1.9 and Theorem 1.6 of
`arXiv:2103.05631`). -/
noncomputable def kroneckerClosureFamily {R : Type*} [CommSemiring R]
    (ℱ : Set (Σ d : ℕ, Matrix (Fin d) (Fin d) R)) :
    Set (Σ d : ℕ, Matrix (Fin d) (Fin d) R) :=
  { P | ∃ (k : ℕ) (d : Fin k → ℕ) (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R),
    (∀ i : Fin k, ⟨d i, M i⟩ ∈ ℱ) ∧
    P = ⟨∏ i : Fin k, d i,
      Matrix.reindex (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi]))
        (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])) (piKronecker M)⟩ }

/-- Every finite indexed Kronecker product `piKronecker M` of Hadamard matrices is Hadamard. -/
theorem isHadamard_piKronecker {R : Type*} [CommSemiring R] [StarRing R]
    {k : ℕ} {d : Fin k → ℕ} {M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R}
    (hM : ∀ i : Fin k, (M i).IsHadamard) :
    (piKronecker M).IsHadamard := by
  classical
  induction k with
  | zero =>
      refine ⟨fun _ _ ↦ by simp [piKronecker_apply], ?_, ?_⟩ <;>
      · ext x y
        have hxy : x = y := Subsingleton.elim x y
        subst hxy
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, piKronecker_apply]
  | succ k ih =>
      let e : TupleIndex d ≃ Fin (d 0) × TupleIndex (fun j : Fin k ↦ d j.succ) :=
        { toFun := fun x ↦ (x 0, fun j ↦ x j.succ)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun x ↦ Fin.cons_self_tail x
          right_inv := fun p ↦ Prod.ext (by simp) (by ext j; simp) }
      have hreidx : piKronecker M =
          Matrix.reindex e.symm e.symm (M 0 ⊗ₖ piKronecker fun j : Fin k ↦ M j.succ) := by
        ext x y
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          piKronecker_apply, Matrix.kroneckerMap_apply]
        rw [Fin.prod_univ_succ]; rfl
      rw [hreidx]
      exact ((hM 0).kronecker (ih fun j ↦ hM j.succ)).reindex e.symm e.symm

/-- Every matrix in the Kronecker closure of a family of Hadamard matrices is Hadamard. -/
theorem isHadamard_of_mem_kroneckerClosureFamily {R : Type*} [CommSemiring R] [StarRing R]
    {ℱ : Set (Σ d : ℕ, Matrix (Fin d) (Fin d) R)} (hℱ : ∀ q ∈ ℱ, q.2.IsHadamard)
    {P : Σ d : ℕ, Matrix (Fin d) (Fin d) R} (hP : P ∈ kroneckerClosureFamily ℱ) :
    P.2.IsHadamard := by
  classical
  rcases hP with ⟨k, d, M, hM, rfl⟩
  exact (isHadamard_piKronecker fun i ↦ hℱ ⟨d i, M i⟩ (hM i)).reindex _ _

private lemma map_mem_kroneckerClosureFamily {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {ℱ : Set (Σ d : ℕ, Matrix (Fin d) (Fin d) R)}
    {P : Σ d : ℕ, Matrix (Fin d) (Fin d) R} (hP : P ∈ kroneckerClosureFamily ℱ) :
    (⟨P.1, P.2.map φ⟩ : Σ d : ℕ, Matrix (Fin d) (Fin d) S) ∈
      kroneckerClosureFamily (ℱ.image fun q ↦ ⟨q.1, q.2.map φ⟩) := by
  rcases hP with ⟨k, d, M, hM, rfl⟩
  refine ⟨k, d, fun i ↦ (M i).map φ, fun i ↦ ⟨⟨d i, M i⟩, hM i, rfl⟩, ?_⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext a b
  simp [Matrix.reindex_apply, piKronecker_apply, map_prod]

private lemma rigidity_eq_of_sigma_eq {F : Type*} [Field F]
    {p q : Σ n : ℕ, Matrix (Fin n) (Fin n) F} (hpq : p = q) (r : ℕ) :
    rigidity p.2 r = rigidity q.2 r := by
  subst hpq; rfl

private lemma rowColumnRigidity_eq_of_sigma_eq {F : Type*} [Field F]
    {p q : Σ n : ℕ, Matrix (Fin n) (Fin n) F} (hpq : p = q) (r : ℕ) :
    rowColumnRigidity p.2 r = rowColumnRigidity q.2 r := by
  subst hpq; rfl

/-- **Corollary 1.9**: If for every `0 < ε < 1 / 2` there exists `b ≥ 2` such that every
`d × d` matrix `A ∈ ℱ` satisfies either `d ≤ b` or
`R_F^{rc}(A, ⌊d ^ (1 - 12 (log log d)^2 / (ε^3 log d))⌋) ≤ d ^ ε`, then the Kronecker closure
`kroneckerClosureFamily ℱ` is not Valiant-rigid over `F`. -/
theorem isNotValiantRigidFamily_kroneckerClosure {F : Type*} [Field F]
    (ℱ : Set (Σ d : ℕ, Matrix (Fin d) (Fin d) F))
    (hℱ : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      ∃ b : ℕ, 2 ≤ b ∧
        ∀ p ∈ ℱ, p.1 ≤ b ∨
          (rowColumnRigidity p.2
            ⌊(p.1 : ℝ) ^ (1 - 12 * (Real.log (Real.log p.1)) ^ 2 / (ε ^ 3 * Real.log p.1))⌋₊ :
              ℝ) ≤ (p.1 : ℝ) ^ ε) :
    IsNotValiantRigidFamily (kroneckerClosureFamily ℱ) := by
  refine (PaperLib.Matrix.isNotValiantRigidFamily_iff _).mpr ?_
  intro dSeq A hd_mono hA_mem hrigid
  obtain ⟨ε₀, hε₀, K₀, hK₀⟩ := (PaperLib.Matrix.isValiantRigidSeq_iff _ _).mp hrigid
  set ε : ℝ := min (ε₀ / 12) (1 / 4)
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_half : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h6ε_lt : 6 * ε < ε₀ := by
    have : ε ≤ ε₀ / 12 := min_le_left _ _
    linarith
  obtain ⟨b, hb, hℱ_b⟩ := hℱ hε0 hε_half
  obtain ⟨N_max, _, hthm61⟩ := rowColumnRigidity_piKronecker_bounded_or_nonRigid (F := F)
    hε0 hε_half hb
  set m : ℕ := max (max K₀ (N_max + 1)) 16
  have hm_ge_K₀ : K₀ ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hm_gt_Nmax : N_max < m := Nat.lt_of_succ_le ((le_max_right _ _).trans (le_max_left _ _))
  have hm_ge16 : 16 ≤ m := le_max_right _ _
  have hd_ge_m : m ≤ dSeq m := hd_mono.id_le m
  have hd_gt_Nmax : N_max < dSeq m := lt_of_lt_of_le hm_gt_Nmax hd_ge_m
  have hd_ge16 : 16 ≤ dSeq m := hm_ge16.trans hd_ge_m
  rcases hA_mem m with ⟨k, d_vec, M, hM_mem, hSigma⟩
  have hprod_eq : (∏ i : Fin k, d_vec i) = dSeq m := (congrArg Sigma.fst hSigma).symm
  let n : ℝ := ∏ i : Fin k, (d_vec i : ℝ)
  have hn_eq_dm : n = (dSeq m : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hprod_eq
    simpa [n, Nat.cast_prod] using h
  have hn_ge16 : (16 : ℝ) ≤ n := by
    rw [hn_eq_dm]; exact_mod_cast hd_ge16
  have hn_gt1 : 1 < n := by linarith
  have hn_pos : 0 < n := by linarith
  have hrc_bound : (rowColumnRigidity (A m) ⌊n / Real.log n⌋₊ : ℝ) ≤ n ^ (6 * ε) := by
    rcases hthm61 ℱ hℱ_b M hM_mem with hle | hbound
    · omega
    · have h1 := rowColumnRigidity_eq_of_sigma_eq hSigma ⌊n / Real.log n⌋₊
      rw [rowColumnRigidity_reindex] at h1
      rw [h1]
      exact hbound
  have hlogn_gt1 : 1 < Real.log n := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hloglogn_pos : 0 < Real.log (Real.log n) := Real.log_pos hlogn_gt1
  have hloglogn_le_logn : Real.log (Real.log n) ≤ Real.log n := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log n)]
  have hfl_le : ⌊n / Real.log n⌋₊ ≤ ⌊n / Real.log (Real.log n)⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_left hn_pos.le hloglogn_pos hloglogn_le_logn)
  have hrig_upper :
      (rigidity (A m) ⌊n / Real.log (Real.log n)⌋₊ : ℝ) ≤ n ^ (1 + 6 * ε) := by
    calc
      (rigidity (A m) ⌊n / Real.log (Real.log n)⌋₊ : ℝ)
        ≤ (rigidity (A m) ⌊n / Real.log n⌋₊ : ℝ) :=
            Nat.cast_le.mpr (rigidity_anti (A m) hfl_le)
      _ ≤ ((Fintype.card (Fin (dSeq m)) * rowColumnRigidity (A m) ⌊n / Real.log n⌋₊ : ℕ) : ℝ) :=
            Nat.cast_le.mpr (rigidity_le_card_mul_rowColumnRigidity (A m) _)
      _ = n * (rowColumnRigidity (A m) ⌊n / Real.log n⌋₊ : ℝ) := by
            rw [Nat.cast_mul, Fintype.card_fin, ← hn_eq_dm]
      _ ≤ n * n ^ (6 * ε) := mul_le_mul_of_nonneg_left hrc_bound hn_pos.le
      _ = n ^ (1 + 6 * ε) := by rw [Real.rpow_add hn_pos, Real.rpow_one]
  have hrig_lower := hK₀ m hm_ge_K₀
  rw [← hn_eq_dm] at hrig_lower
  have hlt := Real.rpow_lt_rpow_of_exponent_lt hn_gt1 (by linarith : 1 + 6 * ε < 1 + ε₀)
  linarith

end KroneckerClosureNonRigid

/-! ### 4. Hadamard matrix non-rigidity and Babai's conjecture (Section 1.4 & Section 6) -/

section HadamardNonRigidity

/-- **Theorem 6.2** (`\label{thm:paley-hadamard-bound}`, Dvir–Liu 2020; Babai–Kivva 2021):
There exist absolute constants $c_1 > 0$ and $c_2 > 0$ such that for every $\varepsilon > 0$ and
every finite field $F$, both the bordered Paley Type I ($|F| \equiv 3 \pmod{4}$, $d = |F| + 1$)
and Paley Type II ($|F| \equiv 1 \pmod{4}$, $d = 2(|F| + 1)$) Hadamard matrices satisfy
$$R_{\mathbb{C}}^{rc}\!\left(A,
  \left\lfloor \frac{d}{\exp(\varepsilon^{c_1} (\log d)^{c_2})} \right\rfloor\right)
  \le d^{\varepsilon}.$$ -/
theorem paleyHadamard_rowColumnRigidity_le :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∀ (F : Type) [Field F] [Fintype F],
          (Fintype.card F % 4 = 3 →
            let d : ℕ := Fintype.card F + 1
            (rowColumnRigidity
              ((PaperLib.Matrix.paleyTypeIBorderMatrix F).map (Int.castRingHom ℂ))
              ⌊(d : ℝ) / Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂)⌋₊ : ℝ) ≤ (d : ℝ) ^ ε) ∧
          (Fintype.card F % 4 = 1 →
            let d : ℕ := 2 * (Fintype.card F + 1)
            (rowColumnRigidity
              ((PaperLib.Matrix.paleyTypeIIBorderMatrix F).map (Int.castRingHom ℂ))
              ⌊(d : ℝ) / Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂)⌋₊ : ℝ) ≤ (d : ℝ) ^ ε) :=
  dvirLiu_babaiKivva_paleyHadamard_rowColumnRigidity.{0}

/-- **Theorem 6.2** (`\label{thm:paley-hadamard-bound}`, reindexed family form): There exist
absolute constants $c_1 > 0$ and $c_2 > 0$ such that for every $\varepsilon > 0$ and every
$d \times d$ Paley–Hadamard matrix $A$ ($\langle d, A \rangle \in \mathrm{paleyHadamardAllFamily}$,
covering both Paley Type I and Paley Type II over arbitrary finite fields and arbitrary `Fin d`
labelings),
$R_{\mathbb{C}}^{rc}(A, \lfloor d / \exp(\varepsilon^{c_1} (\log d)^{c_2}) \rfloor) \le
d^{\varepsilon}$. -/
theorem rowColumnRigidity_of_mem_paleyHadamardAllFamily_le :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∀ p ∈ paleyHadamardAllFamily,
          (rowColumnRigidity (p.2.map (Int.castRingHom ℂ))
            ⌊(p.1 : ℝ) / Real.exp (ε ^ c₁ * (Real.log (p.1 : ℝ)) ^ c₂)⌋₊ : ℝ) ≤
            (p.1 : ℝ) ^ ε := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hP⟩ := paleyHadamard_rowColumnRigidity_le
  refine ⟨c₁, c₂, hc₁, hc₂, fun {ε} hε p hp ↦ ?_⟩
  rcases hp with ⟨F, hField, hFin, em, en, hmod, hmat⟩ | ⟨F, hField, hFin, em, en, hmod, hmat⟩
  · have hd : p.1 = Fintype.card F + 1 := by
      simpa [Fintype.card_option] using (Fintype.card_congr em).symm
    have hmap : p.2.map (Int.castRingHom ℂ) =
        Matrix.reindex em en
          ((PaperLib.Matrix.paleyTypeIBorderMatrix F).map (Int.castRingHom ℂ)) := by
      rw [hmat]; ext i j; rfl
    rw [hmap, rowColumnRigidity_reindex, hd]
    exact (hP hε F).1 hmod
  · have hd : p.1 = 2 * (Fintype.card F + 1) := by
      simpa [Fintype.card_option, Nat.mul_comm] using (Fintype.card_congr em).symm
    have hmap : p.2.map (Int.castRingHom ℂ) =
        Matrix.reindex em en
          ((PaperLib.Matrix.paleyTypeIIBorderMatrix F).map (Int.castRingHom ℂ)) := by
      rw [hmat]; ext i j; rfl
    rw [hmap, rowColumnRigidity_reindex, hd]
    exact (hP hε F).2 hmod

/-- The starter family $\mathcal{F}_0$ consisting of all Paley–Hadamard matrices (both Type I of
order $|F| + 1$ for $|F| \equiv 3 \pmod{4}$ and Type II of order $2(|F| + 1)$ for
$|F| \equiv 1 \pmod{4}$ over all finite fields) together with all integer Hadamard matrices of
order $d \le b_0$ (**Theorem 1.6 / Theorem 6.3**, `\label{thm:main-Hadamard}`). -/
def paleyOrBoundedHadamardFamily (b₀ : ℕ) : Set (Σ d : ℕ, Matrix (Fin d) (Fin d) ℤ) :=
  paleyHadamardAllFamily ∪
    { ⟨d, H⟩ | (d : ℕ) (_ : d ≤ b₀) (H : Matrix (Fin d) (Fin d) ℤ) (_ : H.IsHadamard) }

/-- Every matrix in `paleyOrBoundedHadamardFamily b₀` is an integer Hadamard matrix. -/
theorem isHadamard_of_mem_paleyOrBoundedHadamardFamily (b₀ : ℕ)
    {q : Σ d : ℕ, Matrix (Fin d) (Fin d) ℤ} (hq : q ∈ paleyOrBoundedHadamardFamily b₀) :
    q.2.IsHadamard := by
  rcases hq with hP | ⟨d, _, H, hH, rfl⟩
  · exact (isHadamard_of_mem_paleyHadamardAllFamily hP).2
  · exact hH

private lemma isNotValiantRigidFamily_kroneckerClosure_paleyHadamard_of_familyBound
    {F : Type*} [Field F]
    (hPaley : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ d₀ : ℕ, ∀ q ∈ paleyHadamardAllFamily, d₀ ≤ q.1 →
          (rowColumnRigidity (q.2.map (Int.castRingHom F))
            ⌊(q.1 : ℝ) / Real.exp (ε ^ c₁ * (Real.log (q.1 : ℝ)) ^ c₂)⌋₊ : ℝ) ≤
            (q.1 : ℝ) ^ ε)
    (b₀ : ℕ) :
    IsNotValiantRigidFamily
      (kroneckerClosureFamily
        ((paleyOrBoundedHadamardFamily b₀).image fun q ↦ ⟨q.1, q.2.map (Int.castRingHom F)⟩)) := by
  refine isNotValiantRigidFamily_kroneckerClosure _ fun {ε} hε0 _hε_half ↦ ?_
  obtain ⟨c₁, c₂, _hc₁, hc₂, hbound⟩ := hPaley
  obtain ⟨d₀, hd₀⟩ := hbound hε0
  set α : ℝ := c₂ / 4
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  set C : ℝ := 12 / (ε ^ 3 * ε ^ c₁)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  set U₀ : ℝ := (max 1 (C / α ^ 2)) ^ (2 / c₂)
  set b : ℕ := max (max (max b₀ 2) d₀) (Nat.ceil (Real.exp U₀) + 1)
  have hb2 : 2 ≤ b := ((le_max_right b₀ 2).trans (le_max_left _ d₀)).trans (le_max_left _ _)
  have hb₀_le : b₀ ≤ b := ((le_max_left b₀ 2).trans (le_max_left _ d₀)).trans (le_max_left _ _)
  have hd₀_le : d₀ ≤ b := (le_max_right _ d₀).trans (le_max_left _ _)
  refine ⟨b, hb2, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases hq with hP | ⟨d, hdb₀, H, _, rfl⟩
  · by_cases hle_b : q.1 ≤ b
    · exact Or.inl hle_b
    · right
      push Not at hle_b
      set d : ℕ := q.1
      have hd_gt_b : (b : ℝ) < (d : ℝ) := by exact_mod_cast hle_b
      have hexpU_lt_b : Real.exp U₀ < (b : ℝ) := by
        have h1 : (Nat.ceil (Real.exp U₀) : ℝ) + 1 ≤ (b : ℝ) := by
          exact_mod_cast le_max_right (max (max b₀ 2) d₀) (Nat.ceil (Real.exp U₀) + 1)
        linarith [Nat.le_ceil (Real.exp U₀)]
      have hexpU_lt_d : Real.exp U₀ < (d : ℝ) := lt_trans hexpU_lt_b hd_gt_b
      have hU₀_ge1 : 1 ≤ U₀ := Real.one_le_rpow (le_max_left 1 _) (by positivity)
      set u : ℝ := Real.log (d : ℝ)
      have hu_gt_U₀ : U₀ < u := by
        dsimp only [u]; rw [← Real.log_exp U₀]; exact Real.log_lt_log (Real.exp_pos U₀) hexpU_lt_d
      have hu_gt1 : 1 < u := lt_of_le_of_lt hU₀_ge1 hu_gt_U₀
      have hu_pos : 0 < u := by linarith
      have hlogu_le : Real.log u ≤ u ^ α / α := log_le_rpow_div hu_pos hα_pos
      have hlogu_sq : (Real.log u) ^ 2 ≤ u ^ (c₂ / 2) / α ^ 2 := by
        calc
          (Real.log u) ^ 2 ≤ (u ^ α / α) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg hu_gt1.le) hlogu_le 2
          _ = (u ^ α) ^ (2 : ℝ) / α ^ 2 := by
            rw [div_pow, ← Real.rpow_natCast (u ^ α) 2]; norm_num
          _ = u ^ (c₂ / 2) / α ^ 2 := by
            rw [← Real.rpow_mul hu_pos.le]; congr 2; dsimp only [α]; ring
      have huc2_half : C / α ^ 2 ≤ u ^ (c₂ / 2) := by
        calc
          C / α ^ 2 ≤ max 1 (C / α ^ 2) := le_max_right _ _
          _ = (max 1 (C / α ^ 2)) ^ ((2 / c₂) * (c₂ / 2)) := by
            rw [show (2 / c₂) * (c₂ / 2) = 1 by field_simp [hc₂.ne'], Real.rpow_one]
          _ = U₀ ^ (c₂ / 2) := by rw [Real.rpow_mul (by positivity)]
          _ ≤ u ^ (c₂ / 2) := Real.rpow_le_rpow (by positivity) hu_gt_U₀.le (by positivity)
      have hgamma_cmp : 12 * (Real.log u) ^ 2 / ε ^ 3 ≤ ε ^ c₁ * u ^ c₂ := by
        have h1 : C * (Real.log u) ^ 2 ≤ u ^ c₂ := by
          calc
            C * (Real.log u) ^ 2 ≤ C * (u ^ (c₂ / 2) / α ^ 2) :=
              mul_le_mul_of_nonneg_left hlogu_sq hC_pos.le
            _ = (C / α ^ 2) * u ^ (c₂ / 2) := by ring
            _ ≤ u ^ (c₂ / 2) * u ^ (c₂ / 2) :=
              mul_le_mul_of_nonneg_right huc2_half (Real.rpow_nonneg hu_pos.le _)
            _ = u ^ c₂ := by rw [← Real.rpow_add hu_pos]; congr 1; ring
        have h2 : 12 * (Real.log u) ^ 2 / ε ^ 3 = ε ^ c₁ * (C * (Real.log u) ^ 2) := by
          dsimp only [C]
          have hεc1 : ε ^ c₁ ≠ 0 := (Real.rpow_pos_of_pos hε0 c₁).ne'
          field_simp [hε0.ne', hεc1]
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hε0.le c₁)
      have hd_pos : 0 < (d : ℝ) := lt_trans (Real.exp_pos U₀) hexpU_lt_d
      have hfl_le :
          ⌊(d : ℝ) / Real.exp (ε ^ c₁ * u ^ c₂)⌋₊ ≤
            ⌊(d : ℝ) ^ (1 - 12 * (Real.log u) ^ 2 / (ε ^ 3 * u))⌋₊ := by
        refine Nat.floor_mono ?_
        have hlhs : (d : ℝ) / Real.exp (ε ^ c₁ * u ^ c₂) = Real.exp (u - ε ^ c₁ * u ^ c₂) := by
          rw [Real.exp_sub, Real.exp_log hd_pos]
        have hsub : Real.log (d : ℝ) * (1 - 12 * (Real.log u) ^ 2 / (ε ^ 3 * u)) =
            u - 12 * (Real.log u) ^ 2 / ε ^ 3 := by
          change u * (1 - 12 * (Real.log u) ^ 2 / (ε ^ 3 * u)) = u - 12 * (Real.log u) ^ 2 / ε ^ 3
          field_simp [hε0.ne', hu_pos.ne']
        have hrhs : (d : ℝ) ^ (1 - 12 * (Real.log u) ^ 2 / (ε ^ 3 * u)) =
            Real.exp (u - 12 * (Real.log u) ^ 2 / ε ^ 3) := by
          rw [Real.rpow_def_of_pos hd_pos, hsub]
        rw [hlhs, hrhs]
        exact Real.exp_le_exp.mpr (by linarith)
      exact (Nat.cast_le.mpr (rowColumnRigidity_anti _ hfl_le)).trans
        (hd₀ q hP (hd₀_le.trans hle_b.le))
  · exact Or.inl (hdb₀.trans hb₀_le)

/-- **Theorem 6.3 / Theorem 1.6** (`\label{thm:main-Hadamard}`, complex realization):
For every order bound `b₀ : ℕ`, the Kronecker closure over `ℂ` of all Paley Type I and Type II
Hadamard matrices and all Hadamard matrices of order `d ≤ b₀` is not Valiant-rigid over `ℂ`. -/
theorem isNotValiantRigidFamily_kroneckerClosure_paleyHadamard_complex (b₀ : ℕ) :
    IsNotValiantRigidFamily
      ((kroneckerClosureFamily (paleyOrBoundedHadamardFamily b₀)).image
        fun p ↦ ⟨p.1, p.2.map (Int.castRingHom ℂ)⟩) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hP⟩ := rowColumnRigidity_of_mem_paleyHadamardAllFamily_le
  have hfam := isNotValiantRigidFamily_kroneckerClosure_paleyHadamard_of_familyBound (F := ℂ)
    ⟨c₁, c₂, hc₁, hc₂, fun hε ↦ ⟨0, fun q hq _ ↦ hP hε q hq⟩⟩ b₀
  refine (PaperLib.Matrix.isNotValiantRigidFamily_iff _).mpr fun dSeq A hd_mono hA_mem hrigid ↦ ?_
  refine (PaperLib.Matrix.isNotValiantRigidFamily_iff _).mp hfam dSeq A hd_mono (fun m ↦ ?_) hrigid
  rcases hA_mem m with ⟨q, hq_mem, hq_eq⟩
  dsimp only at hq_eq
  have h1 := map_mem_kroneckerClosureFamily (Int.castRingHom ℂ) hq_mem
  rwa [hq_eq] at h1

/-- **Theorem 6.3 / Theorem 1.6** (`\label{thm:main-Hadamard}`):
For every order bound `b₀ : ℕ`, let $\mathcal{F}_0$ be the family of all Paley–Hadamard matrices
(both Type I and Type II over all finite fields) and all Hadamard matrices of order at most `b₀`,
and let $\mathcal{F}$ be the family of all finite Kronecker products of matrices from
$\mathcal{F}_0$ (viewed over $\mathbb{Q}$). Then $\mathcal{F}$ is not absolutely Valiant-rigid
(`IsNotAbsolutelyValiantRigidFamily`). -/
theorem isNotAbsolutelyValiantRigidFamily_kroneckerClosure_paleyHadamard (b₀ : ℕ) :
    IsNotAbsolutelyValiantRigidFamily
      ((kroneckerClosureFamily (paleyOrBoundedHadamardFamily b₀)).image
        fun p ↦ ⟨p.1, p.2.map (Int.castRingHom ℚ)⟩) := by
  refine (PaperLib.Matrix.isNotAbsolutelyValiantRigidFamily_iff _).mpr
    fun dSeq A hd_mono hA_mem hrigid ↦ ?_
  let emb : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hcomp_int :
      ((emb.toRingHom).comp (algebraMap ℚ (AlgebraicClosure ℚ))).comp (Int.castRingHom ℚ) =
        Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  have hmap_eq : ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ),
      ((B.map (Int.castRingHom ℚ)).map (algebraMap ℚ (AlgebraicClosure ℚ))).map emb.toRingHom =
        B.map (Int.castRingHom ℂ) := by
    intro n B
    ext i j
    simp only [Matrix.map_apply]
    exact DFunLike.congr_fun hcomp_int (B i j)
  have hB_ex : ∀ m : ℕ, ∃ B : Matrix (Fin (dSeq m)) (Fin (dSeq m)) ℤ,
      ⟨dSeq m, B⟩ ∈ kroneckerClosureFamily (paleyOrBoundedHadamardFamily b₀) ∧
        B.map (Int.castRingHom ℚ) = A m := by
    intro m
    rcases hA_mem m with ⟨⟨n_q, M_q⟩, hq_mem, hq_eq⟩
    dsimp only at hq_eq
    have hn_eq : n_q = dSeq m := congrArg Sigma.fst hq_eq
    subst hn_eq
    exact ⟨M_q, hq_mem, eq_of_heq (Sigma.mk.inj_iff.mp hq_eq).2⟩
  let B_int : ∀ m : ℕ, Matrix (Fin (dSeq m)) (Fin (dSeq m)) ℤ := fun m ↦
    Classical.choose (hB_ex m)
  have hB_spec : ∀ m : ℕ,
      ⟨dSeq m, B_int m⟩ ∈ kroneckerClosureFamily (paleyOrBoundedHadamardFamily b₀) ∧
        (B_int m).map (Int.castRingHom ℚ) = A m := fun m ↦
    Classical.choose_spec (hB_ex m)
  have hC_mem : ∀ m : ℕ,
      (⟨dSeq m, (B_int m).map (Int.castRingHom ℂ)⟩ : Σ n : ℕ, Matrix (Fin n) (Fin n) ℂ) ∈
        ((kroneckerClosureFamily (paleyOrBoundedHadamardFamily b₀)).image
          fun p ↦ (⟨p.1, p.2.map (Int.castRingHom ℂ)⟩ : Σ n : ℕ, Matrix (Fin n) (Fin n) ℂ)) :=
    fun m ↦ ⟨⟨dSeq m, B_int m⟩, (hB_spec m).1, rfl⟩
  refine (PaperLib.Matrix.isNotValiantRigidFamily_iff _).mp
      (isNotValiantRigidFamily_kroneckerClosure_paleyHadamard_complex b₀)
      dSeq (fun m ↦ (B_int m).map (Int.castRingHom ℂ)) hd_mono hC_mem
      ((PaperLib.Matrix.isValiantRigidSeq_iff _ _).mpr ?_)
  obtain ⟨ε, hε, K, hK⟩ := (PaperLib.Matrix.isValiantRigidSeq_iff _ _).mp hrigid
  refine ⟨ε, hε, K, fun m hm ↦ (hK m hm).trans ?_⟩
  have hrig_eq :
      rigidity ((A m).map (algebraMap ℚ (AlgebraicClosure ℚ)))
        ⌊(dSeq m : ℝ) / Real.log (Real.log (dSeq m))⌋₊ =
      rigidity ((B_int m).map (Int.castRingHom ℂ))
        ⌊(dSeq m : ℝ) / Real.log (Real.log (dSeq m))⌋₊ := by
    rw [← (hB_spec m).2, ← rigidity_map_eq_of_isAlgClosed emb.toRingHom, hmap_eq]
  exact Nat.cast_le.mpr hrig_eq.le

/-- Open conjecture that the Dvir–Liu / Babai–Kivva row–column rigidity upper bound holds strictly
over $\mathbb{Q}$ for all sufficiently large Paley Type I and Paley Type II Hadamard matrices
(**Remark 1.7**). -/
@[expose]
def PaleyHadamardStrictRowColumnBoundConjecture : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ {ε : ℝ}, 0 < ε →
      ∃ d₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F],
        (Fintype.card F % 4 = 3 →
          let d : ℕ := Fintype.card F + 1
          d₀ ≤ d →
            (rowColumnRigidity
              ((PaperLib.Matrix.paleyTypeIBorderMatrix F).map (Int.castRingHom ℚ))
              ⌊(d : ℝ) / Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂)⌋₊ : ℝ) ≤ (d : ℝ) ^ ε) ∧
        (Fintype.card F % 4 = 1 →
          let d : ℕ := 2 * (Fintype.card F + 1)
          d₀ ≤ d →
            (rowColumnRigidity
              ((PaperLib.Matrix.paleyTypeIIBorderMatrix F).map (Int.castRingHom ℚ))
              ⌊(d : ℝ) / Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂)⌋₊ : ℝ) ≤ (d : ℝ) ^ ε)

/-- **Remark 1.7**: If the Dvir–Liu / Babai–Kivva row–column rigidity upper bound for
Paley–Hadamard matrices holds strictly over `ℚ` (`PaleyHadamardStrictRowColumnBoundConjecture`),
then for every `b₀ : ℕ`, the Kronecker closure over `ℚ` of all Paley–Hadamard matrices and
Hadamard matrices of order `d ≤ b₀` is not strictly Valiant-rigid (`IsNotValiantRigidFamily`).
Proved under standard Lean axioms alone. -/
theorem isNotValiantRigidFamily_kroneckerClosure_paleyHadamard_of_strict
    (hStrict : PaleyHadamardStrictRowColumnBoundConjecture) (b₀ : ℕ) :
    IsNotValiantRigidFamily
      ((kroneckerClosureFamily (paleyOrBoundedHadamardFamily b₀)).image
        fun p ↦ ⟨p.1, p.2.map (Int.castRingHom ℚ)⟩) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hQ⟩ := hStrict
  have hfam := isNotValiantRigidFamily_kroneckerClosure_paleyHadamard_of_familyBound (F := ℚ)
    ⟨c₁, c₂, hc₁, hc₂, fun {ε} hε ↦ by
      obtain ⟨d₀, hd₀⟩ := hQ hε
      refine ⟨d₀, fun q hq hge ↦ ?_⟩
      rcases hq with ⟨F, _, _, em, en, hmod, hmat⟩ | ⟨F, _, _, em, en, hmod, hmat⟩
      · have hd : q.1 = Fintype.card F + 1 := by
          simpa [Fintype.card_option] using (Fintype.card_congr em).symm
        have hmap : q.2.map (Int.castRingHom ℚ) =
            Matrix.reindex em en
              ((PaperLib.Matrix.paleyTypeIBorderMatrix F).map (Int.castRingHom ℚ)) := by
          rw [hmat]; ext i j; rfl
        rw [hmap, rowColumnRigidity_reindex, hd]
        exact (hd₀ F).1 hmod (hd ▸ hge)
      · have hd : q.1 = 2 * (Fintype.card F + 1) := by
          simpa [Fintype.card_option, Nat.mul_comm] using (Fintype.card_congr em).symm
        have hmap : q.2.map (Int.castRingHom ℚ) =
            Matrix.reindex em en
              ((PaperLib.Matrix.paleyTypeIIBorderMatrix F).map (Int.castRingHom ℚ)) := by
          rw [hmat]; ext i j; rfl
        rw [hmap, rowColumnRigidity_reindex, hd]
        exact (hd₀ F).2 hmod (hd ▸ hge)⟩ b₀
  refine (PaperLib.Matrix.isNotValiantRigidFamily_iff _).mpr fun dSeq A hd_mono hA_mem hrigid ↦ ?_
  refine (PaperLib.Matrix.isNotValiantRigidFamily_iff _).mp hfam dSeq A hd_mono (fun m ↦ ?_) hrigid
  rcases hA_mem m with ⟨q, hq_mem, hq_eq⟩
  dsimp only at hq_eq
  have h1 := map_mem_kroneckerClosureFamily (Int.castRingHom ℚ) hq_mem
  rwa [hq_eq] at h1

/-- **Conjecture 1.5 (Babai's Conjecture)**: The family of Hadamard matrices over `ℚ` is not
strictly Valiant-rigid over `ℚ`. -/
@[expose]
def BabaiHadamardNotStrictlyValiantRigidConjecture : Prop :=
  IsNotValiantRigidFamily { p : Σ n : ℕ, Matrix (Fin n) (Fin n) ℚ | p.2.IsHadamard }

/-! ### 5. Non-degenerate intended-domain Hadamard Kronecker-closure witnesses -/

/-- Unconditional non-degenerate unequal-size witness: the Kronecker product of the $4 \times 4$
Paley Type I Hadamard matrix ($p = 3$) and the $8 \times 8$ Paley Type I Hadamard matrix ($p = 7$)
gives a concrete $32 \times 32$ integer Hadamard matrix in
`kroneckerClosureFamily (paleyOrBoundedHadamardFamily b₀)` for every `b₀ : ℕ`. -/
theorem exists_unequal_paley_hadamard_in_kroneckerClosure (b₀ : ℕ) :
    ∃ H : Matrix (Fin 32) (Fin 32) ℤ,
      ⟨32, H⟩ ∈ kroneckerClosureFamily (paleyOrBoundedHadamardFamily b₀) ∧ H.IsHadamard := by
  let d : Fin 2 → ℕ := ![4, 8]
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  let M : ∀ i : Fin 2, Matrix (Fin (d i)) (Fin (d i)) ℤ :=
    Fin.cases (@paleyHadamardTypeI 3 ⟨hp3⟩)
      (fun j : Fin 1 ↦ Fin.cases (@paleyHadamardTypeI 7 ⟨hp7⟩) (fun x : Fin 0 ↦ x.elim0) j)
  have hM : ∀ i : Fin 2, ⟨d i, M i⟩ ∈ paleyOrBoundedHadamardFamily b₀ := fun i ↦ by
    fin_cases i
    · exact Or.inl (paleyHadamardTypeI_mem_paleyHadamardAllFamily hp3 (by decide))
    · exact Or.inl (paleyHadamardTypeI_mem_paleyHadamardAllFamily hp7 (by decide))
  have hprod : (∏ i : Fin 2, d i) = 32 := by
    simp [Fin.prod_univ_two, d]
  have hmem :
      (⟨∏ i : Fin 2, d i,
        Matrix.reindex (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi]))
          (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])) (piKronecker M)⟩ :
          Σ n : ℕ, Matrix (Fin n) (Fin n) ℤ) ∈
        kroneckerClosureFamily (paleyOrBoundedHadamardFamily b₀) :=
    ⟨2, d, M, hM, rfl⟩
  have hhad := isHadamard_of_mem_kroneckerClosureFamily
    (fun _ hq ↦ isHadamard_of_mem_paleyOrBoundedHadamardFamily b₀ hq) hmem
  set P : Σ n : ℕ, Matrix (Fin n) (Fin n) ℤ :=
    ⟨∏ i : Fin 2, d i,
      Matrix.reindex (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi]))
        (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])) (piKronecker M)⟩
  have hP1 : P.1 = 32 := hprod
  rcases P with ⟨n, H⟩
  dsimp only at hP1 hhad
  subst hP1
  exact ⟨H, hmem, hhad⟩

/-- Non-degenerate infinite-sequence witness for **Theorem 1.6 / Theorem 6.3**: for every `b₀ : ℕ`,
there exists a strictly increasing sequence `dSeq m = 4 ^ (m + 1)` of rational Hadamard matrices
`A m` of full order `4 ^ (m + 1) ≥ 4` in the Kronecker closure of
`paleyOrBoundedHadamardFamily b₀`, none of which forms an absolutely Valiant-rigid sequence. -/
theorem exists_strictMono_hadamard_kroneckerClosure_paleyHadamard (b₀ : ℕ) :
    ∃ (dSeq : ℕ → ℕ) (A : ∀ m : ℕ, Matrix (Fin (dSeq m)) (Fin (dSeq m)) ℚ),
      StrictMono dSeq ∧
      (∀ m : ℕ, 4 ≤ dSeq m) ∧
      (∀ m : ℕ, (A m).IsHadamard) ∧
      (∀ m : ℕ, (⟨dSeq m, A m⟩ : Σ n : ℕ, Matrix (Fin n) (Fin n) ℚ) ∈
        (kroneckerClosureFamily (paleyOrBoundedHadamardFamily b₀)).image
          fun p ↦ (⟨p.1, p.2.map (Int.castRingHom ℚ)⟩ : Σ n : ℕ, Matrix (Fin n) (Fin n) ℚ)) ∧
      ¬ IsValiantRigidSeq dSeq fun m ↦ (A m).map (algebraMap ℚ (AlgebraicClosure ℚ)) := by
  have hp3 : Nat.Prime 3 := by decide
  have hH4_mem : ⟨4, @paleyHadamardTypeI 3 ⟨hp3⟩⟩ ∈ paleyOrBoundedHadamardFamily b₀ :=
    Or.inl (paleyHadamardTypeI_mem_paleyHadamardAllFamily hp3 (by decide))
  let dSeq : ℕ → ℕ := fun m ↦ ∏ _i : Fin (m + 1), 4
  have hdSeq_eq : ∀ m : ℕ, dSeq m = 4 ^ (m + 1) := fun m ↦ by simp [dSeq]
  let B : ∀ m : ℕ, Matrix (Fin (dSeq m)) (Fin (dSeq m)) ℤ := fun m ↦
    Matrix.reindex (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, dSeq]))
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, dSeq]))
      (piKronecker fun _i : Fin (m + 1) ↦ @paleyHadamardTypeI 3 ⟨hp3⟩)
  have hB_mem : ∀ m : ℕ, ⟨dSeq m, B m⟩ ∈
      kroneckerClosureFamily (paleyOrBoundedHadamardFamily b₀) :=
    fun m ↦ ⟨m + 1, fun _ ↦ 4, fun _ ↦ @paleyHadamardTypeI 3 ⟨hp3⟩, fun _ ↦ hH4_mem, rfl⟩
  let A : ∀ m : ℕ, Matrix (Fin (dSeq m)) (Fin (dSeq m)) ℚ := fun m ↦
    (B m).map (Int.castRingHom ℚ)
  have hmono : StrictMono dSeq := fun a b hab ↦ by
    rw [hdSeq_eq, hdSeq_eq]
    exact Nat.pow_lt_pow_right (by decide) (Nat.succ_lt_succ hab)
  have hge4 : ∀ m : ℕ, 4 ≤ dSeq m := fun m ↦ by
    rw [hdSeq_eq]
    exact Nat.le_self_pow (Nat.succ_ne_zero m) 4
  have hhad : ∀ m : ℕ, (A m).IsHadamard := fun m ↦
    isHadamard_map_intCast
      (isHadamard_of_mem_kroneckerClosureFamily
        (fun _ hq ↦ isHadamard_of_mem_paleyOrBoundedHadamardFamily b₀ hq) (hB_mem m))
  have hA_mem : ∀ m : ℕ, (⟨dSeq m, A m⟩ : Σ n : ℕ, Matrix (Fin n) (Fin n) ℚ) ∈
      (kroneckerClosureFamily (paleyOrBoundedHadamardFamily b₀)).image
        fun p ↦ (⟨p.1, p.2.map (Int.castRingHom ℚ)⟩ : Σ n : ℕ, Matrix (Fin n) (Fin n) ℚ) :=
    fun m ↦ ⟨⟨dSeq m, B m⟩, hB_mem m, rfl⟩
  exact ⟨dSeq, A, hmono, hge4, hhad, hA_mem,
    (PaperLib.Matrix.isNotAbsolutelyValiantRigidFamily_iff _).mp
      (isNotAbsolutelyValiantRigidFamily_kroneckerClosure_paleyHadamard b₀) dSeq A hmono hA_mem⟩

end HadamardNonRigidity

end Papers.arxiv_2103_05631
