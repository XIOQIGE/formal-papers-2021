module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isochronicity in 1 DOF",
   arXiv:2112.15063, https://arxiv.org/abs/2112.15063, DOI:
   https://doi.org/10.1134/s1560354722020010. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Wallis–Beta Trigonometric Integral and Gevrey-1 Abel Series Inversion

Closed-form factorial evaluation of the trigonometric Beta integral
`∫ θ in 0..(π / 2), cos θ ^ (2 * n) * sin θ ^ (2 * m)` and recursive Abel power-series inversion
`∑_{k=0}^N α̃_k β̃_{N-k} = 1` with Gevrey-1 factorial growth bounds, used in the proof of
N. Elfimov's existence theorem (§1.3 Example 2 of D. Treschev, *Isochronicity in 1 DOF*,
`arXiv:2112.15063v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_15063.integral_cos_pow_mul_sin_pow`
- `Papers.arxiv_2112_15063.tildeBeta`, `Papers.arxiv_2112_15063.tildeBeta_zero`,
  `Papers.arxiv_2112_15063.tildeBeta_succ`, `Papers.arxiv_2112_15063.tildeBeta_def`
- `Papers.arxiv_2112_15063.sum_tildeAlpha_mul_tildeBeta`
- `Papers.arxiv_2112_15063.abs_tildeBeta_le`
- `Papers.arxiv_2112_15063.beta`, `Papers.arxiv_2112_15063.beta_def`,
  `Papers.arxiv_2112_15063.beta_apply`, `Papers.arxiv_2112_15063.beta_zero`,
  `Papers.arxiv_2112_15063.abs_beta_le`

## Source correspondence

From `main.tex` (`arXiv:2112.15063v1`):
- §1.3 Example 2 (lines 269–278): `integral_cos_pow_mul_sin_pow`, `tildeBeta`, `beta`,
  `sum_tildeAlpha_mul_tildeBeta`, `abs_tildeBeta_le`, `abs_beta_le`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

@[expose] public section

namespace Papers.arxiv_2112_15063

open Finset Set intervalIntegral
open scoped Nat

/-! ### 1. Wallis–Beta Trigonometric Integral -/

private lemma integral_cos_even_pi_div_two (n : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * n) =
      (Real.pi / 2) * ((2 * n)! : ℝ) / ((4 ^ n * (n)! * (n)! : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, integral_cos_pow, Real.cos_pi_div_two,
      Real.sin_zero, zero_pow (by positivity), zero_mul, mul_zero, sub_self, zero_div, zero_add,
      ih, show (2 * k + 2)! = (2 * k + 2) * (2 * k + 1) * (2 * k)! by
        rw [Nat.factorial_succ, Nat.factorial_succ]; ring,
      show 4 ^ (k + 1) * (k + 1)! * (k + 1)! =
          4 * (k + 1) * (k + 1) * (4 ^ k * (k)! * (k)!) by
        rw [pow_succ, Nat.factorial_succ]; ring]
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (2 : ℝ) * k + 2 ≠ 0 := by positivity
    have hden : (4 : ℝ) ^ k * ((k)! : ℝ) * ((k)! : ℝ) ≠ 0 := by positivity
    field_simp; ring

private lemma wallis_step_relation (n m : ℕ) :
    (2 * (n : ℝ) + 1) * (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos θ ^ (2 * n) * Real.sin θ ^ (2 * (m + 1))) =
      (2 * (m : ℝ) + 1) * (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos θ ^ (2 * (n + 1)) * Real.sin θ ^ (2 * m)) := by
  let F : ℝ → ℝ := fun θ ↦ Real.cos θ ^ (2 * n + 1) * Real.sin θ ^ (2 * m + 1)
  let dF : ℝ → ℝ := fun θ ↦
    (2 * (m : ℝ) + 1) * (Real.cos θ ^ (2 * (n + 1)) * Real.sin θ ^ (2 * m)) -
      (2 * (n : ℝ) + 1) * (Real.cos θ ^ (2 * n) * Real.sin θ ^ (2 * (m + 1)))
  have hd : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt F (dF θ) θ := fun θ _ ↦ by
    have h1 := HasDerivAt.pow (f := fun x ↦ Real.cos x) (Real.hasDerivAt_cos θ) (2 * n + 1)
    have h2 := HasDerivAt.pow (f := fun x ↦ Real.sin x) (Real.hasDerivAt_sin θ) (2 * m + 1)
    refine (h1.mul h2).congr_deriv ?_
    simp only [dF, Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
    ring
  have hftc := integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous dF).intervalIntegrable 0 (Real.pi / 2))
  have hF0 : F 0 = 0 := by simp [F, zero_pow (Nat.succ_ne_zero _)]
  have hFpi : F (Real.pi / 2) = 0 := by simp [F, zero_pow (Nat.succ_ne_zero _)]
  rw [hFpi, hF0, sub_self, intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  linarith

/-- **Wallis–Beta trigonometric integral.** Closed-form factorial evaluation of
`∫ θ in 0..(π / 2), cos θ ^ (2 * n) * sin θ ^ (2 * m)` for all `n, m : ℕ`. -/
theorem integral_cos_pow_mul_sin_pow (n m : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * n) * Real.sin θ ^ (2 * m) =
      (Real.pi / 2) * (((2 * n)! * (2 * m)! : ℕ) : ℝ) /
        ((4 ^ (n + m) * (n)! * (m)! * (n + m)! : ℕ) : ℝ) := by
  induction m generalizing n with
  | zero => simpa [mul_assoc] using integral_cos_even_pi_div_two n
  | succ m ih =>
    have hn_pos : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have hval : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos θ ^ (2 * n) * Real.sin θ ^ (2 * (m + 1)) =
        ((2 * (m : ℝ) + 1) / (2 * (n : ℝ) + 1)) *
          (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * (n + 1)) * Real.sin θ ^ (2 * m)) := by
      rw [div_mul_eq_mul_div, eq_div_iff hn_pos, mul_comm, wallis_step_relation n m]
    rw [hval, ih (n + 1),
      show (2 * (n + 1))! = 2 * (n + 1) * (2 * n + 1) * (2 * n)! by
        change (2 * n + 2)! = _; rw [Nat.factorial_succ, Nat.factorial_succ]; ring,
      show (2 * (m + 1))! = 2 * (m + 1) * (2 * m + 1) * (2 * m)! by
        change (2 * m + 2)! = _; rw [Nat.factorial_succ, Nat.factorial_succ]; ring,
      show n + 1 + m = n + (m + 1) by ring, Nat.factorial_succ n, Nat.factorial_succ m]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hd1 : (4 : ℝ) ^ (n + (m + 1)) ≠ 0 := by positivity
    have hd2 : ((n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hd3 : ((m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hd4 : ((n + (m + 1))! : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + (m + 1)))
    field_simp

/-! ### 2. Gevrey-1 Reciprocal Bound & Abel Series Inversion -/

/-- Recursive sequence `β̃` solving `∑_{k=0}^N α̃_k β̃_{N-k} = 1` from a sequence `α̃` with
`α̃_0 = 1`. -/
def tildeBeta (tildeAlpha : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | N + 1 =>
    1 - ∑ k ∈ (Finset.Icc 1 (N + 1)).attach, tildeAlpha k.1 * tildeBeta tildeAlpha (N + 1 - k.1)
termination_by N => N
decreasing_by have := Finset.mem_Icc.mp k.2; lia

@[simp, grind =]
theorem tildeBeta_zero (tildeAlpha : ℕ → ℝ) : tildeBeta tildeAlpha 0 = 1 := by rw [tildeBeta]

@[simp, grind =]
theorem tildeBeta_succ (tildeAlpha : ℕ → ℝ) (N : ℕ) :
    tildeBeta tildeAlpha (N + 1) =
      1 - ∑ k ∈ Finset.Icc 1 (N + 1), tildeAlpha k * tildeBeta tildeAlpha (N + 1 - k) := by
  rw [tildeBeta]
  exact congrArg (1 - ·) (Finset.sum_attach (Finset.Icc 1 (N + 1))
    fun k ↦ tildeAlpha k * tildeBeta tildeAlpha (N + 1 - k))

/-- Definitional characterization of `tildeBeta`. -/
theorem tildeBeta_def (tildeAlpha : ℕ → ℝ) (N : ℕ) :
    tildeBeta tildeAlpha N =
      match N with
      | 0 => 1
      | n + 1 =>
        1 - ∑ k ∈ Finset.Icc 1 (n + 1), tildeAlpha k * tildeBeta tildeAlpha (n + 1 - k) := by
  cases N with
  | zero => exact tildeBeta_zero tildeAlpha
  | succ n => exact tildeBeta_succ tildeAlpha n

/-- Cauchy-product identity `∑_{k=0}^N α̃_k β̃_{N-k} = 1` for every `N : ℕ` when `α̃_0 = 1`. -/
theorem sum_tildeAlpha_mul_tildeBeta {tildeAlpha : ℕ → ℝ} (h0 : tildeAlpha 0 = 1) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), tildeAlpha k * tildeBeta tildeAlpha (N - k) = 1 := by
  cases N with
  | zero => simp [h0]
  | succ n =>
    have hsplit : Finset.range (n + 2) = insert 0 (Finset.Icc 1 (n + 1)) := by
      ext k; simp [Finset.mem_range, Finset.mem_Icc]; lia
    rw [hsplit, Finset.sum_insert (by simp)]; simp [h0]

private lemma factorial_mul_factorial_le (k N : ℕ) (hk : k ≤ N) : (k)! * (N - k)! ≤ (N)! := by
  calc
    (k)! * (N - k)! = 1 * ((k)! * (N - k)!) := (one_mul _).symm
    _ ≤ N.choose k * ((k)! * (N - k)!) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.choose_pos hk))
    _ = (N)! := by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk]

private lemma mul_factorial_sq_le_two_mul_factorial (m : ℕ) : (m)! * (m)! ≤ (2 * m)! := by
  simpa [Nat.two_mul, Nat.add_sub_cancel] using factorial_mul_factorial_le m (2 * m) (by lia)

private lemma geom_sum_Icc_one_succ (q : ℝ) (n : ℕ) :
    (1 - q) * ∑ k ∈ Finset.Icc 1 (n + 1), q ^ k = q - q ^ (n + 2) := by
  induction n with
  | zero => simp; ring
  | succ m ih => rw [Finset.sum_Icc_succ_top (by lia : 1 ≤ m + 2), mul_add, ih]; ring

/-- **Gevrey-1 bound for `tildeBeta`.** If `|α̃_n| ≤ C * R ^ n * (n)!` for all `n ≥ 1` with `C ≥ 0`
and `R > 0`, then `|β̃_N| ≤ M ^ N * (N)!` for `M = max (2 * R * (1 + 2 * C)) 2` and all `N : ℕ`. -/
theorem abs_tildeBeta_le {tildeAlpha : ℕ → ℝ} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hα : ∀ n ≥ 1, |tildeAlpha n| ≤ C * R ^ n * ((n)! : ℝ)) (N : ℕ) :
    |tildeBeta tildeAlpha N| ≤ (max (2 * R * (1 + 2 * C)) 2) ^ N * ((N)! : ℝ) := by
  set M : ℝ := max (2 * R * (1 + 2 * C)) 2
  have hM2 : (2 : ℝ) ≤ M := le_max_right _ _
  have hM_pos : 0 < M := by linarith
  have hMR : 2 * R * (1 + 2 * C) ≤ M := le_max_left _ _
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero => simp
    | succ n =>
      rw [tildeBeta_succ]
      have htri : |1 - ∑ k ∈ Finset.Icc 1 (n + 1),
          tildeAlpha k * tildeBeta tildeAlpha (n + 1 - k)| ≤
          1 + ∑ k ∈ Finset.Icc 1 (n + 1),
            |tildeAlpha k| * |tildeBeta tildeAlpha (n + 1 - k)| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_one]; simp_rw [← abs_mul]; gcongr; exact abs_sum_le_sum_abs _ _
      have hterm : ∀ k ∈ Finset.Icc 1 (n + 1),
          |tildeAlpha k| * |tildeBeta tildeAlpha (n + 1 - k)| ≤
            C * M ^ (n + 1) * ((n + 1)! : ℝ) * (R / M) ^ k := fun k hk ↦ by
        obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
        have h1 := hα k hk1
        have h2 := ih (n + 1 - k) (by lia)
        have hfac : ((k)! : ℝ) * ((n + 1 - k)! : ℝ) ≤ ((n + 1)! : ℝ) := by
          exact_mod_cast factorial_mul_factorial_le k (n + 1) hkn
        calc
          |tildeAlpha k| * |tildeBeta tildeAlpha (n + 1 - k)|
            ≤ (C * R ^ k * ((k)! : ℝ)) * (M ^ (n + 1 - k) * ((n + 1 - k)! : ℝ)) := by gcongr
          _ = C * (R ^ k * M ^ (n + 1 - k)) * (((k)! : ℝ) * ((n + 1 - k)! : ℝ)) := by ring
          _ ≤ C * (R ^ k * M ^ (n + 1 - k)) * ((n + 1)! : ℝ) := by gcongr
          _ = C * M ^ (n + 1) * ((n + 1)! : ℝ) * (R / M) ^ k := by
            rw [div_pow, show M ^ (n + 1) = M ^ k * M ^ (n + 1 - k) by
              rw [← pow_add, Nat.add_sub_of_le hkn]]
            field_simp [ne_of_gt (pow_pos hM_pos k)]
      let q : ℝ := R / M
      have hq_pos : 0 < q := div_pos hR hM_pos
      have hq_le : q ≤ 1 / 2 := by rw [div_le_iff₀ hM_pos]; nlinarith
      have hgeom : ∑ k ∈ Finset.Icc 1 (n + 1), q ^ k ≤ 2 * q := by
        nlinarith [geom_sum_Icc_one_succ q n, pow_nonneg hq_pos.le (n + 2)]
      have hsum_le : ∑ k ∈ Finset.Icc 1 (n + 1),
          |tildeAlpha k| * |tildeBeta tildeAlpha (n + 1 - k)| ≤
          (1 / 2) * (M ^ (n + 1) * ((n + 1)! : ℝ)) := by
        calc
          ∑ k ∈ Finset.Icc 1 (n + 1), |tildeAlpha k| * |tildeBeta tildeAlpha (n + 1 - k)|
            ≤ C * M ^ (n + 1) * ((n + 1)! : ℝ) * ∑ k ∈ Finset.Icc 1 (n + 1), q ^ k := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
          _ ≤ C * M ^ (n + 1) * ((n + 1)! : ℝ) * (2 * q) := by gcongr
          _ = (2 * C * R / M) * (M ^ (n + 1) * ((n + 1)! : ℝ)) := by simp only [q]; ring
          _ ≤ (1 / 2) * (M ^ (n + 1) * ((n + 1)! : ℝ)) :=
            mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ hM_pos]; nlinarith) (by positivity)
      have hMn : (2 : ℝ) ≤ M ^ (n + 1) :=
        (pow_one (2 : ℝ)).symm.le.trans ((pow_le_pow_right₀ (by norm_num) (by lia)).trans
          (pow_le_pow_left₀ (by norm_num) hM2 _))
      have hfn : (1 : ℝ) ≤ ((n + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
      nlinarith

/-- Rescaled Abel power-series coefficients `β_m = β̃_m * 4 ^ m * (m)! / (2 * m)!`. -/
noncomputable def beta (tildeAlpha : ℕ → ℝ) (m : ℕ) : ℝ :=
  tildeBeta tildeAlpha m * ((4 ^ m * (m)! : ℕ) : ℝ) / ((2 * m)! : ℝ)

/-- Definitional equation for `beta`. -/
theorem beta_def (tildeAlpha : ℕ → ℝ) (m : ℕ) :
    beta tildeAlpha m = tildeBeta tildeAlpha m * ((4 ^ m * (m)! : ℕ) : ℝ) / ((2 * m)! : ℝ) := rfl

@[simp, grind =]
theorem beta_apply (tildeAlpha : ℕ → ℝ) (m : ℕ) :
    beta tildeAlpha m = tildeBeta tildeAlpha m * ((4 ^ m * (m)! : ℕ) : ℝ) / ((2 * m)! : ℝ) := rfl

theorem beta_zero (tildeAlpha : ℕ → ℝ) : beta tildeAlpha 0 = 1 := by simp [beta]

/-- **Geometric bound for `beta`.** Under `|α̃_n| ≤ C * R ^ n * (n)!`, the coefficients
`β_m = β̃_m * 4 ^ m * (m)! / (2 * m)!` satisfy `|β_m| ≤ (4 * M) ^ m` for
`M = max (2 * R * (1 + 2 * C)) 2`. -/
theorem abs_beta_le {tildeAlpha : ℕ → ℝ} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hα : ∀ n ≥ 1, |tildeAlpha n| ≤ C * R ^ n * ((n)! : ℝ)) (m : ℕ) :
    |beta tildeAlpha m| ≤ (4 * max (2 * R * (1 + 2 * C)) 2) ^ m := by
  set M : ℝ := max (2 * R * (1 + 2 * C)) 2
  have hM_nonneg : 0 ≤ M := by positivity
  have hp1 : (0 : ℝ) ≤ ((4 ^ m * (m)! : ℕ) : ℝ) := Nat.cast_nonneg _
  have hp2 : (0 : ℝ) < ((2 * m)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * m))
  rw [beta_apply, abs_div, abs_mul, abs_of_nonneg hp1, abs_of_pos hp2, div_le_iff₀ hp2]
  have htb := abs_tildeBeta_le hC hR hα m
  have hfac : (((m)! : ℝ) * ((m)! : ℝ)) ≤ ((2 * m)! : ℝ) := by
    exact_mod_cast mul_factorial_sq_le_two_mul_factorial m
  calc
    |tildeBeta tildeAlpha m| * ((4 ^ m * (m)! : ℕ) : ℝ)
      ≤ (M ^ m * ((m)! : ℝ)) * ((4 : ℝ) ^ m * ((m)! : ℝ)) := by push_cast; gcongr
    _ = (4 * M) ^ m * (((m)! : ℝ) * ((m)! : ℝ)) := by rw [mul_pow]; ring
    _ ≤ (4 * M) ^ m * ((2 * m)! : ℝ) := by gcongr

end Papers.arxiv_2112_15063
