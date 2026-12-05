module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Computations regarding
   certain graphs associated to finite polar spaces", arXiv:2105.12616,
   https://arxiv.org/abs/2105.12616. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12616.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic Degree Formulas for Pasini's Polar Space Graphs

This module defines the closed-form degree functions `kappaFormula` ($\kappa_i$), `lambdaFormula`
($\lambda_i$), `chiFormula` ($\chi_i$), `xiFormula` ($\xi_i$), `muFormula` ($\mu_i$), and
`nuFormula` ($\nu_i$) from Sections 3 and 4 of Antonio Pasini, *"Computations regarding certain
graphs associated to finite polar spaces"*, `arXiv:2105.12616v1`, together with their
positivity, boundary specializations, and algebraic relations ($\chi_i = \kappa_i + \lambda_i$,
$\mu_i = \lambda_i + \nu_i$, $\xi_i = \kappa_{i, k_{\min}}$, $\nu_i = \kappa_{i, i-1}$).
-/

public section

namespace Papers.arxiv_2105_12616

open PolarSpace

section Definitions

/-- Minimum intersection rank `rk = k_min(i) + 1 = max(2i - n + 2, 0)` in `κ_i`. -/
def rkMin (n i : ℕ) : ℕ :=
  2 * i + 2 - n

/-- Definitional unfolding of `rkMin`. -/
theorem rkMin_def (n i : ℕ) : rkMin n i = 2 * i + 2 - n := by
  rw [rkMin]

/-- The factor $F_{i,k} = B_i / D_{i,k} = \prod_{u = n - (2i + 2 - rk)}^{n - 2 - i} (s^u t + 1)$
with `rk = k + 1`. -/
def kappaFactorF (n s t i rk : ℕ) : ℕ :=
  ∏ u ∈ Finset.Ico (n - (2 * i + 2 - rk)) (n - 1 - i), (s ^ u * t + 1)

/-- Definitional unfolding of `kappaFactorF`. -/
theorem kappaFactorF_def (n s t i rk : ℕ) :
    kappaFactorF n s t i rk =
      ∏ u ∈ Finset.Ico (n - (2 * i + 2 - rk)) (n - 1 - i), (s ^ u * t + 1) := by
  rw [kappaFactorF]

/-- The factor $G_{i,k} = A_{i,k} C_{i,k}$ with `rk = k + 1`:
`s ^ ((i + 1 - rk) ^ 2) * qBinom s (i + 1) rk * qBinom s (n - 1 - i) (i + 1 - rk)`. -/
def kappaFactorG (n s i rk : ℕ) : ℕ :=
  s ^ ((i + 1 - rk) ^ 2) * qBinom s (i + 1) rk * qBinom s (n - 1 - i) (i + 1 - rk)

/-- Definitional unfolding of `kappaFactorG`. -/
theorem kappaFactorG_def (n s i rk : ℕ) :
    kappaFactorG n s i rk =
      s ^ ((i + 1 - rk) ^ 2) * qBinom s (i + 1) rk * qBinom s (n - 1 - i) (i + 1 - rk) := by
  rw [kappaFactorG]

/-- The `(i, rk)`-summand $\kappa_{i,k} = F_{i,k} G_{i,k}$ (`rk = k + 1`). -/
def kappaTerm (n s t i rk : ℕ) : ℕ :=
  kappaFactorF n s t i rk * kappaFactorG n s i rk

/-- Definitional unfolding of `kappaTerm`. -/
theorem kappaTerm_def (n s t i rk : ℕ) :
    kappaTerm n s t i rk = kappaFactorF n s t i rk * kappaFactorG n s i rk := by
  rw [kappaTerm]

/-- Arithmetic formula for the degree $\kappa_i$ of $(\Delta_i, \perp)$ (`\eqref{kappa 1}`). -/
def kappaFormula (n s t i : ℕ) : ℕ :=
  ∑ rk ∈ Finset.Icc (rkMin n i) i, kappaTerm n s t i rk

/-- Definitional unfolding of `kappaFormula`. -/
theorem kappaFormula_def (n s t i : ℕ) :
    kappaFormula n s t i = ∑ rk ∈ Finset.Icc (rkMin n i) i, kappaTerm n s t i rk := by
  rw [kappaFormula]

/-- Arithmetic formula for the non-perpendicular hyperplane-neighbor count $\lambda_i$
(Section 3.2): $s^{2n - 2i - 2} t \cdot (s^{i+1} - 1)/(s - 1)$. -/
def lambdaFormula (n s t i : ℕ) : ℕ :=
  s ^ (2 * (n - 1 - i)) * t * qBinom s (i + 1) 1

/-- Definitional unfolding of `lambdaFormula`. -/
theorem lambdaFormula_def (n s t i : ℕ) :
    lambdaFormula n s t i = s ^ (2 * (n - 1 - i)) * t * qBinom s (i + 1) 1 := by
  rw [lambdaFormula]

/-- Arithmetic formula for the degree $\chi_i = \kappa_i + \lambda_i$ of
$(\Delta_i, \perp \cup \approx)$ (`\eqref{chi 1}`). -/
def chiFormula (n s t i : ℕ) : ℕ :=
  kappaFormula n s t i + lambdaFormula n s t i

/-- Definitional unfolding of `chiFormula`. -/
theorem chiFormula_def (n s t i : ℕ) :
    chiFormula n s t i = kappaFormula n s t i + lambdaFormula n s t i := by
  rw [chiFormula]

/-- Arithmetic formula for the degree $\xi_i$ of $(\Delta_i, \perp_{\mathrm{max}})$
(`\eqref{xi 1}`), vanishing when $i < (n - 2)/2$ or $i \ge n - 1$. -/
def xiFormula (n s t i : ℕ) : ℕ :=
  if 2 * i + 2 < n ∨ n ≤ i + 1 then 0
  else
    s ^ ((n - 1 - i) ^ 2) * (∏ u ∈ Finset.range (n - 1 - i), (s ^ u * t + 1)) *
      qBinom s (i + 1) (2 * i + 2 - n)

/-- Definitional unfolding of `xiFormula`. -/
theorem xiFormula_def (n s t i : ℕ) :
    xiFormula n s t i =
      if 2 * i + 2 < n ∨ n ≤ i + 1 then 0
      else
        s ^ ((n - 1 - i) ^ 2) * (∏ u ∈ Finset.range (n - 1 - i), (s ^ u * t + 1)) *
          qBinom s (i + 1) (2 * i + 2 - n) := by
  rw [xiFormula]

/-- Arithmetic formula for the degree $\mu_i$ of $(\Delta_i, \approx)$ (Section 4). -/
def muFormula (n s t i : ℕ) : ℕ :=
  qBinom s (i + 1) 1 * ((s ^ (n - 1 - i) * t + 1) * qBinom s (n - i) 1 - 1)

/-- Definitional unfolding of `muFormula`. -/
theorem muFormula_def (n s t i : ℕ) :
    muFormula n s t i =
      qBinom s (i + 1) 1 * ((s ^ (n - 1 - i) * t + 1) * qBinom s (n - i) 1 - 1) := by
  rw [muFormula]

/-- Arithmetic formula for the degree $\nu_i$ of $(\Delta_i, \approx \cap \perp)$ (Section 4). -/
def nuFormula (n s t i : ℕ) : ℕ :=
  if n ≤ i + 1 then 0
  else s * (s ^ (n - 2 - i) * t + 1) * qBinom s (n - 1 - i) 1 * qBinom s (i + 1) 1

/-- Definitional unfolding of `nuFormula`. -/
theorem nuFormula_def (n s t i : ℕ) :
    nuFormula n s t i =
      if n ≤ i + 1 then 0
      else s * (s ^ (n - 2 - i) * t + 1) * qBinom s (n - 1 - i) 1 * qBinom s (i + 1) 1 := by
  rw [nuFormula]

end Definitions

section StructuralProperties

/-- When `i + 1 < n`, `rkMin n i ≤ i`. -/
theorem rkMin_le_i {n i : ℕ} (hi : i + 1 < n) : rkMin n i ≤ i := by
  rw [rkMin_def]; omega

/-- At `i = n - 1` (`2 ≤ n`), `kappaFormula n s t (n - 1) = 0`. -/
theorem kappaFormula_top {n : ℕ} (hn : 2 ≤ n) (s t : ℕ) : kappaFormula n s t (n - 1) = 0 := by
  rw [kappaFormula_def, rkMin_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Strict positivity of `kappaFactorF n s t i rk`. -/
theorem kappaFactorF_pos (n s t i rk : ℕ) : 0 < kappaFactorF n s t i rk := by
  rw [kappaFactorF_def]
  exact Finset.prod_pos fun _ _ ↦ Nat.succ_pos _

/-- Strict positivity of `kappaFactorG n s i rk` in the valid index range. -/
theorem kappaFactorG_pos {n s i rk : ℕ} (hs : 2 ≤ s) (hrk1 : rkMin n i ≤ rk) (hrk2 : rk ≤ i)
    (hi : i + 1 < n) :
    0 < kappaFactorG n s i rk := by
  rw [rkMin_def] at hrk1
  rw [kappaFactorG_def]
  exact Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (Nat.qBinom_pos s (by omega)))
    (Nat.qBinom_pos s (by omega))

/-- Strict positivity of `kappaTerm n s t i rk` in the valid index range. -/
theorem kappaTerm_pos {n s t i rk : ℕ} (hs : 2 ≤ s) (hrk1 : rkMin n i ≤ rk) (hrk2 : rk ≤ i)
    (hi : i + 1 < n) :
    0 < kappaTerm n s t i rk := by
  rw [kappaTerm_def]
  exact Nat.mul_pos (kappaFactorF_pos n s t i rk) (kappaFactorG_pos hs hrk1 hrk2 hi)

/-- Strict positivity of `kappaFormula n s t i` for `i + 1 < n` and `2 ≤ s`. -/
theorem kappaFormula_pos {n s t i : ℕ} (hs : 2 ≤ s) (hi : i + 1 < n) :
    0 < kappaFormula n s t i := by
  rw [kappaFormula_def]
  have hmem : i ∈ Finset.Icc (rkMin n i) i :=
    Finset.mem_Icc.mpr ⟨rkMin_le_i hi, le_rfl⟩
  exact lt_of_lt_of_le (kappaTerm_pos (t := t) hs (rkMin_le_i hi) le_rfl hi)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)

/-- Factor product identity `D_{i,k} * F_{i,k} = B_i`. -/
theorem prod_D_mul_kappaFactorF {n s t i rk : ℕ} (hrk2 : rk ≤ i) (hi : i + 1 < n) :
    (∏ u ∈ Finset.range (n - (2 * i + 2 - rk)), (s ^ u * t + 1)) * kappaFactorF n s t i rk =
      ∏ u ∈ Finset.range (n - 1 - i), (s ^ u * t + 1) := by
  rw [kappaFactorF_def]
  exact Finset.prod_range_mul_prod_Ico (fun u ↦ s ^ u * t + 1) (by omega)

/-- Strict positivity of `lambdaFormula n s t i` for `2 ≤ s` and `1 ≤ t`. -/
theorem lambdaFormula_pos {n s t i : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t) : 0 < lambdaFormula n s t i := by
  rw [lambdaFormula_def]
  exact Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) ht) (Nat.qBinom_pos s (by omega))

/-- At `i = n - 1` (`2 ≤ n`), `chiFormula n s t (n - 1) = t * qBinom s n 1`. -/
theorem chiFormula_top {n : ℕ} (hn : 2 ≤ n) (s t : ℕ) :
    chiFormula n s t (n - 1) = t * qBinom s n 1 := by
  rw [chiFormula_def, kappaFormula_top hn, zero_add, lambdaFormula_def,
    show n - 1 - (n - 1) = 0 by omega, show n - 1 + 1 = n by omega]
  simp [mul_comm]

/-- `xiFormula n s t i = 0` when `2 * i + 2 < n`. -/
theorem xiFormula_eq_zero_of_lt {n s t i : ℕ} (h : 2 * i + 2 < n) : xiFormula n s t i = 0 := by
  rw [xiFormula_def, ite_eq_left_of_eq_true _ _ (eq_true (Or.inl h))]

/-- `xiFormula n s t i = 0` when `n ≤ i + 1`. -/
theorem xiFormula_top {n s t i : ℕ} (h : n ≤ i + 1) : xiFormula n s t i = 0 := by
  rw [xiFormula_def, ite_eq_left_of_eq_true _ _ (eq_true (Or.inr h))]

/-- When `n ≤ 2 * i + 2` and `i + 1 < n`, `xiFormula n s t i = kappaTerm n s t i (rkMin n i)`. -/
theorem xiFormula_eq_kappaTerm {n s t i : ℕ} (h1 : n ≤ 2 * i + 2) (h2 : i + 1 < n) :
    xiFormula n s t i = kappaTerm n s t i (2 * i + 2 - n) := by
  rw [xiFormula_def, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    kappaTerm_def, kappaFactorF_def, kappaFactorG_def]
  have hsub1 : n - (2 * i + 2 - (2 * i + 2 - n)) = 0 := by omega
  have hsub2 : i + 1 - (2 * i + 2 - n) = n - 1 - i := by omega
  rw [hsub1, hsub2, Nat.Ico_zero_eq_range, qBinom_self, mul_one]
  ring

/-- Strict positivity of `xiFormula n s t i` for `(n - 2)/2 ≤ i < n - 1` and `2 ≤ s`. -/
theorem xiFormula_pos {n s t i : ℕ} (hs : 2 ≤ s) (h1 : n ≤ 2 * i + 2) (h2 : i + 1 < n) :
    0 < xiFormula n s t i := by
  rw [xiFormula_eq_kappaTerm h1 h2]
  exact kappaTerm_pos hs (by rw [rkMin_def]) (by omega) h2

/-- `nuFormula n s t i = 0` when `n ≤ i + 1`. -/
theorem nuFormula_top {n s t i : ℕ} (h : n ≤ i + 1) : nuFormula n s t i = 0 := by
  rw [nuFormula_def, ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- When `i + 1 < n`, `nuFormula n s t i = kappaTerm n s t i i`. -/
theorem nuFormula_eq_kappaTerm {n s t i : ℕ} (hi : i + 1 < n) :
    nuFormula n s t i = kappaTerm n s t i i := by
  rw [nuFormula_def, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    kappaTerm_def, kappaFactorF_def, kappaFactorG_def]
  have hsub1 : n - (2 * i + 2 - i) = n - 2 - i := by omega
  have hsub2 : n - 1 - i = (n - 2 - i) + 1 := by omega
  have hsub3 : i + 1 - i = 1 := by omega
  rw [hsub1, hsub2, Nat.Ico_succ_singleton, Finset.prod_singleton, hsub3, one_pow, pow_one]
  have hsym : qBinom s (i + 1) i = qBinom s (i + 1) 1 := by
    have := qBinom_symm s (by omega : 1 ≤ i + 1)
    rwa [show i + 1 - 1 = i by omega] at this
  rw [hsym]
  ring

/-- Strict positivity of `nuFormula n s t i` for `i + 1 < n` and `2 ≤ s`. -/
theorem nuFormula_pos {n s t i : ℕ} (hs : 2 ≤ s) (hi : i + 1 < n) : 0 < nuFormula n s t i := by
  rw [nuFormula_eq_kappaTerm hi]
  exact kappaTerm_pos hs (rkMin_le_i hi) le_rfl hi

/-- Fundamental identity $\mu_i = \lambda_i + \nu_i$ connecting $(\Delta_i, \approx)$,
non-perpendicular pairs $\approx \setminus \perp$, and $(\Delta_i, \approx \cap \perp)$. -/
theorem muFormula_eq_lambdaFormula_add_nuFormula {n s t i : ℕ} (hs : 2 ≤ s) (hi : i < n) :
    muFormula n s t i = lambdaFormula n s t i + nuFormula n s t i := by
  rw [muFormula_def, lambdaFormula_def, nuFormula_def]
  by_cases htop : n ≤ i + 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true htop), add_zero, show n - 1 - i = 0 by omega,
      show n - i = 1 by omega]
    simp [qBinom_self, mul_comm]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false htop)]
    have hlt : i + 1 < n := by omega
    have hpos : 0 < s - 1 := by omega
    have hq_ni : 1 ≤ qBinom s (n - i) 1 := Nat.qBinom_pos s (by omega)
    have h1 : 1 ≤ (s ^ (n - 1 - i) * t + 1) * qBinom s (n - i) 1 :=
      Nat.mul_pos (Nat.succ_pos _) hq_ni
    apply Nat.mul_right_cancel hpos
    calc
      qBinom s (i + 1) 1 * ((s ^ (n - 1 - i) * t + 1) * qBinom s (n - i) 1 - 1) * (s - 1)
          = qBinom s (i + 1) 1 *
              (((s ^ (n - 1 - i) * t + 1) * qBinom s (n - i) 1 - 1) * (s - 1)) := by ring
      _ = qBinom s (i + 1) 1 *
              ((s ^ (n - 1 - i) * t + 1) * (qBinom s (n - i) 1 * (s - 1)) - (s - 1)) := by
            rw [Nat.sub_mul, one_mul, mul_assoc]
      _ = qBinom s (i + 1) 1 *
              ((s ^ (n - 1 - i) * t + 1) * (s ^ (n - i) - 1) - (s - 1)) := by
            rw [qBinom_one_right_mul_sub_one]
      _ = qBinom s (i + 1) 1 *
              (s ^ (2 * (n - 1 - i)) * t * (s - 1) +
                s * (s ^ (n - 2 - i) * t + 1) * (s ^ (n - 1 - i) - 1)) := by
            congr 1
            have ha : 1 ≤ s ^ (n - i) := Nat.one_le_pow _ s (by omega)
            have hb : 1 ≤ s ^ (n - 1 - i) := Nat.one_le_pow _ s (by omega)
            have hs2_pow : s ≤ s ^ (n - i) := by
              calc s = s ^ 1 := (pow_one s).symm
                _ ≤ s ^ (n - i) := Nat.pow_le_pow_right (by omega) (by omega)
            have hsub_le : s - 1 ≤ (s ^ (n - 1 - i) * t + 1) * (s ^ (n - i) - 1) :=
              le_trans (Nat.sub_le_sub_right hs2_pow 1)
                (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
            have he1 : (s : ℤ) ^ (n - i) = (s : ℤ) ^ (n - 1 - i) * s := by
              rw [← pow_succ, show n - 1 - i + 1 = n - i by omega]
            have he2 : (s : ℤ) ^ (n - 1 - i) = (s : ℤ) ^ (n - 2 - i) * s := by
              rw [← pow_succ, show n - 2 - i + 1 = n - 1 - i by omega]
            have he3 : (s : ℤ) ^ (2 * (n - 1 - i)) =
                (s : ℤ) ^ (n - 1 - i) * (s : ℤ) ^ (n - 1 - i) := by
              rw [← pow_add, two_mul]
            zify [hsub_le, ha, hb, show 1 ≤ s by omega]
            rw [he3]; nth_rw 1 [he1]; rw [he2]
            ring
      _ = (s ^ (2 * (n - 1 - i)) * t * qBinom s (i + 1) 1 +
            s * (s ^ (n - 2 - i) * t + 1) * qBinom s (n - 1 - i) 1 * qBinom s (i + 1) 1) *
              (s - 1) := by
            rw [mul_add]
            have hq2 : qBinom s (n - 1 - i) 1 * (s - 1) = s ^ (n - 1 - i) - 1 :=
              qBinom_one_right_mul_sub_one s (n - 1 - i)
            calc
              qBinom s (i + 1) 1 * (s ^ (2 * (n - 1 - i)) * t * (s - 1)) +
                  qBinom s (i + 1) 1 * (s * (s ^ (n - 2 - i) * t + 1) * (s ^ (n - 1 - i) - 1))
                  = s ^ (2 * (n - 1 - i)) * t * qBinom s (i + 1) 1 * (s - 1) +
                      s * (s ^ (n - 2 - i) * t + 1) * (qBinom s (n - 1 - i) 1 * (s - 1)) *
                        qBinom s (i + 1) 1 := by
                    rw [hq2]; ring
              _ = _ := by ring

/-- Strict positivity of `muFormula n s t i` for `2 ≤ s`, `1 ≤ t`, `i < n`. -/
theorem muFormula_pos {n s t i : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t) (hi : i < n) :
    0 < muFormula n s t i := by
  rw [muFormula_eq_lambdaFormula_add_nuFormula hs hi]
  exact Nat.add_pos_left (lambdaFormula_pos hs ht) _

/-- Real closed form for `lambdaFormula` matching Section 3.2:
`s ^ (2 * n - 2 * i - 2) * t * (s ^ (i + 1) - 1) / (s - 1)`. -/
theorem lambdaFormula_real_eq {n s t i : ℕ} (hs : 2 ≤ s) (hi : i < n) :
    (lambdaFormula n s t i : ℝ) =
      (s : ℝ) ^ (2 * n - 2 * i - 2) * t * ((s : ℝ) ^ (i + 1) - 1) / ((s : ℝ) - 1) := by
  have hs1 : (s : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < s := by exact_mod_cast (by omega : 1 < s)
    linarith
  have h1 : 1 ≤ s ^ (i + 1) := Nat.one_le_pow _ s (by omega)
  have hq : ((qBinom s (i + 1) 1 : ℕ) : ℝ) * ((s : ℝ) - 1) = (s : ℝ) ^ (i + 1) - 1 := by
    have := congrArg (Nat.cast (R := ℝ)) (qBinom_one_right_mul_sub_one s (i + 1))
    push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub h1] at this
    exact this
  rw [lambdaFormula_def, show 2 * (n - 1 - i) = 2 * n - 2 * i - 2 by omega]
  field_simp [hs1]
  push_cast
  rw [mul_assoc _ ((qBinom s (i + 1) 1 : ℕ) : ℝ), hq]

/-- Real closed form for `nuFormula` matching Section 4:
`s * (s ^ (n - i - 2) * t + 1) * (s ^ (n - i - 1) - 1) * (s ^ (i + 1) - 1) / (s - 1) ^ 2`. -/
theorem nuFormula_real_eq {n s t i : ℕ} (hs : 2 ≤ s) (hi : i + 1 < n) :
    (nuFormula n s t i : ℝ) =
      (s : ℝ) * ((s : ℝ) ^ (n - i - 2) * t + 1) * ((s : ℝ) ^ (n - i - 1) - 1) *
        ((s : ℝ) ^ (i + 1) - 1) / ((s : ℝ) - 1) ^ 2 := by
  have hs1 : (s : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < s := by exact_mod_cast (by omega : 1 < s)
    linarith
  have hq1 : ((qBinom s (n - 1 - i) 1 : ℕ) : ℝ) * ((s : ℝ) - 1) =
      (s : ℝ) ^ (n - 1 - i) - 1 := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (qBinom_one_right_mul_sub_one s (n - 1 - i))
    push_cast [Nat.cast_sub (by omega : 1 ≤ s),
      Nat.cast_sub (Nat.one_le_pow _ s (by omega))] at hnat
    exact hnat
  have hq2 : ((qBinom s (i + 1) 1 : ℕ) : ℝ) * ((s : ℝ) - 1) = (s : ℝ) ^ (i + 1) - 1 := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (qBinom_one_right_mul_sub_one s (i + 1))
    push_cast [Nat.cast_sub (by omega : 1 ≤ s),
      Nat.cast_sub (Nat.one_le_pow _ s (by omega))] at hnat
    exact hnat
  rw [nuFormula_def, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    show n - i - 2 = n - 2 - i by omega, show n - i - 1 = n - 1 - i by omega]
  field_simp [hs1]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_one]
  calc
    ((s : ℝ) * ((s : ℝ) ^ (n - 2 - i) * t + 1)) *
        ((qBinom s (n - 1 - i) 1 : ℕ) : ℝ) *
        ((qBinom s (i + 1) 1 : ℕ) : ℝ) * ((s : ℝ) - 1) ^ 2
        = ((s : ℝ) * ((s : ℝ) ^ (n - 2 - i) * t + 1)) *
            (((qBinom s (n - 1 - i) 1 : ℕ) : ℝ) * ((s : ℝ) - 1)) *
            (((qBinom s (i + 1) 1 : ℕ) : ℝ) * ((s : ℝ) - 1)) := by ring
    _ = _ := by rw [hq1, hq2]

/-- Real closed form for `muFormula` matching Section 4 (using `zpow` for $i = n - 1$ safety). -/
theorem muFormula_real_eq {n s t i : ℕ} (hs : 2 ≤ s) (hi : i < n) :
    (muFormula n s t i : ℝ) =
      (s : ℝ) * ((s : ℝ) ^ (2 * n - 2 * i - 2) * t -
          (s : ℝ) ^ ((n : ℤ) - i - 2) * t + (s : ℝ) ^ (n - i - 1) - 1) *
        ((s : ℝ) ^ (i + 1) - 1) / ((s : ℝ) - 1) ^ 2 := by
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hs1 : (s : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < s := by exact_mod_cast (by omega : 1 < s)
    linarith
  rw [muFormula_eq_lambdaFormula_add_nuFormula hs hi, Nat.cast_add, lambdaFormula_real_eq hs hi]
  by_cases htop : i + 1 = n
  · rw [nuFormula_top (by omega), Nat.cast_zero, add_zero]
    have h2 : 2 * n - 2 * i - 2 = 0 := by omega
    have hz : ((n : ℤ) - i - 2 : ℤ) = -1 := by omega
    have hn1 : n - i - 1 = 0 := by omega
    have hs_eq : (s : ℝ) * ((s : ℝ) ^ (2 * n - 2 * i - 2) * t -
        (s : ℝ) ^ ((n : ℤ) - i - 2) * t + (s : ℝ) ^ (n - i - 1) - 1) =
        ((s : ℝ) - 1) * t := by
      rw [h2, hz, hn1, pow_zero, zpow_neg_one]
      field_simp [hs0]
      ring
    rw [hs_eq, h2, pow_zero, one_mul]
    field_simp [hs1]
  · have hlt : i + 1 < n := by omega
    rw [nuFormula_real_eq hs hlt]
    have hz : ((n : ℤ) - i - 2 : ℤ) = ((n - i - 2 : ℕ) : ℤ) := by omega
    have he1 : (s : ℝ) ^ (2 * n - 2 * i - 2) = (s : ℝ) ^ (n - i - 1) * (s : ℝ) ^ (n - i - 1) := by
      rw [← pow_add, show (n - i - 1) + (n - i - 1) = 2 * n - 2 * i - 2 by omega]
    have he2 : (s : ℝ) ^ (n - i - 1) = (s : ℝ) ^ (n - i - 2) * (s : ℝ) := by
      rw [← pow_succ, show n - i - 2 + 1 = n - i - 1 by omega]
    rw [hz, zpow_natCast]
    field_simp [hs1]
    rw [he1, he2]
    ring

end StructuralProperties

end Papers.arxiv_2105_12616
