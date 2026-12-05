module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szabolcs Tengely, Maciej Ulas, "Diophantine
   problems related to cyclic cubic and quartic fields", arXiv:2106.14558,
   https://arxiv.org/abs/2106.14558v1, DOI: https://doi.org/10.1016/j.jnt.2022.01.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14558.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cubic Polynomial Congruence: Higher Degree Cases and Recursive Sequence

Formalization of Sections 2.4–2.7 of Szabolcs Tengely and Maciej Ulas, *Diophantine problems
related to cyclic cubic and quartic fields* (`arXiv:2106.14558`), under standard Lean axioms.

## Main declarations

- `cubicSol24`, `isCubicCongSol_cubicSol24`, `isPrimitivePair_cubicSol24`,
  `cubicLambda_cubicSol24`: the unique primitive degree-`(2, 4)` solution and its $\lambda$
  polynomial.
- `cubic_deg_two_four_imprimitive`, `cubic_deg_two_four_classification`: complete
  classification of degree-`(2, 4)` cubic congruence solutions.
- `cubicSol25`, `isCubicCongSol_cubicSol25`, `isPrimitivePair_cubicSol25`,
  `cubicLambda_cubicSol25`, `cubic_deg_two_five_classification`: complete classification of
  degree-`(2, 5)` cubic congruence solutions.
- `cubic_deg_two_six_classification`, `not_isPrimitivePair_of_deg_two_six`: characterization
  of degree-`(2, 6)` solutions as imprimitive compositions $g = -f^3 - 1$.
- `cubicSeqStep`, `cubicSeq`, `cubicSeq_isCubicCongSol`, `cubicSeq_natDegree_le`,
  `cubicSeq_natDegree_lt`, `cubicSeq_snd_natDegree_succ`, `cubicSeq_coprime_natDegree`,
  `cubicSeq_isPrimitivePair`, `cubicSeq_one_snd_natDegree_pos`: infinite recursive sequence of
  cubic congruence solutions and preservation of degree coprimality.

## Source correspondence

- Section 2.4 (Theorem 2.4, equation (8), $S_1(2,4)$, $S_2(2,4)$): `cubicSol24`,
  `isCubicCongSol_cubicSol24`, `isPrimitivePair_cubicSol24`, `cubicLambda_cubicSol24`,
  `cubic_deg_two_four_imprimitive`, `cubic_deg_two_four_classification`.
- Section 2.5 (Theorem 2.5, equation (9)): `cubicSol25`, `isCubicCongSol_cubicSol25`,
  `isPrimitivePair_cubicSol25`, `cubicLambda_cubicSol25`, `cubic_deg_two_five_classification`.
- Section 2.6: `cubic_deg_two_six_classification`, `not_isPrimitivePair_of_deg_two_six`.
- Section 2.7 (recursive co-prime sequence): `cubicSeqStep`, `cubicSeq`,
  `cubicSeq_isCubicCongSol`, `cubicSeq_natDegree_le`, `cubicSeq_natDegree_lt`,
  `cubicSeq_snd_natDegree_succ`, `cubicSeq_coprime_natDegree`, `cubicSeq_isPrimitivePair`,
  `cubicSeq_one_snd_natDegree_pos`.
-/

public section

open Polynomial

namespace Papers.arxiv_2106_14558

/-! ## Shared Algebraic and Degree Helpers -/

private lemma rat_cube_inj {x y : ℚ} (h : x ^ 3 = y ^ 3) : x = y := by
  have hfact : (x - y) * ((2 * x + y) ^ 2 + 3 * y ^ 2) = 0 := by
    linear_combination 4 * h
  rcases mul_eq_zero.mp hfact with hxy | hsum
  · exact sub_eq_zero.mp hxy
  · have hy2 : y ^ 2 = 0 := by linarith [sq_nonneg (2 * x + y), sq_nonneg y]
    have hy0 : y = 0 := sq_eq_zero_iff.mp hy2
    subst hy0
    have hx2 : x ^ 2 = 0 := by linarith [sq_nonneg (2 * x)]
    have hx0 : x = 0 := sq_eq_zero_iff.mp hx2
    exact hx0

private lemma natDegree_poly1_le (c₁ c₀ : ℚ) : (C c₁ * X + C c₀).natDegree ≤ 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rcases k with _ | _ | k
  · omega
  · omega
  · simp

private lemma natDegree_poly3_le (c₃ c₂ c₁ c₀ : ℚ) :
    (C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀).natDegree ≤ 3 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rcases k with _ | _ | _ | _ | k
  · omega
  · omega
  · omega
  · omega
  · simp

private lemma natDegree_poly4_le (c₄ c₃ c₂ c₁ c₀ : ℚ) :
    (C c₄ * X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀).natDegree ≤ 4 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rcases k with _ | _ | _ | _ | _ | k
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp

private lemma eq_quad_depressed_of_natDegree_two {f : ℚ[X]} (hf : f.natDegree = 2)
    (hdep : IsDepressed f) : f = C (f.coeff 2) * X ^ 2 + C (f.coeff 0) := by
  have h1 : f.coeff 1 = 0 := by
    have := (isDepressed_iff f).mp hdep (by omega)
    simpa [hf] using this
  ext k
  rcases k with _ | _ | _ | k
  · simp
  · simp [h1]
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private lemma eq_quartic_of_natDegree_four {g : ℚ[X]} (hg : g.natDegree = 4) :
    g = C (g.coeff 4) * X ^ 4 + C (g.coeff 3) * X ^ 3 + C (g.coeff 2) * X ^ 2 +
      C (g.coeff 1) * X + C (g.coeff 0) := by
  ext k
  rcases k with _ | _ | _ | _ | _ | k
  · simp
  · simp
  · simp
  · simp
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private lemma eq_quintic_of_natDegree_five {g : ℚ[X]} (hg : g.natDegree = 5) :
    g = C (g.coeff 5) * X ^ 5 + C (g.coeff 4) * X ^ 4 + C (g.coeff 3) * X ^ 3 +
      C (g.coeff 2) * X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  ext k
  rcases k with _ | _ | _ | _ | _ | _ | k
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private lemma natDegree_X_sq_add_C (r : ℚ) : (X ^ 2 + C r).natDegree = 2 := by
  have hlt : (C r).natDegree < (X ^ 2 : ℚ[X]).natDegree := by simp
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma cubic_mod_quad_depressed {a₂ a₀ A B : ℚ} (ha₂ : a₂ ≠ 0) {g q₀ : ℚ[X]}
    (hg : g = (X ^ 2 + C (a₀ / a₂)) * q₀ + (C B * X + C A))
    (hdvd : C a₂ * X ^ 2 + C a₀ ∣ g ^ 3 + 1) :
    A ^ 3 - 3 * A * B ^ 2 * (a₀ / a₂) + 1 = 0 ∧
      B * (3 * A ^ 2 - B ^ 2 * (a₀ / a₂)) = 0 := by
  set r : ℚ := a₀ / a₂
  set p : ℚ[X] := X ^ 2 + C r
  have hf_eq : C a₂ * X ^ 2 + C a₀ = C a₂ * p := by
    dsimp [p, r]
    rw [mul_add, ← C_mul, mul_div_cancel₀ a₀ ha₂]
  have hp_dvd : p ∣ g ^ 3 + 1 := dvd_trans (dvd_mul_left p (C a₂)) (hf_eq ▸ hdvd)
  set rem : ℚ[X] :=
    C (B * (3 * A ^ 2 - B ^ 2 * r)) * X + C (A ^ 3 - 3 * A * B ^ 2 * r + 1)
  set quot : ℚ[X] :=
    q₀ ^ 3 * p ^ 2 + 3 * q₀ ^ 2 * p * (C B * X + C A) +
      3 * q₀ * (C B * X + C A) ^ 2 + C (B ^ 3) * X + C (3 * A * B ^ 2)
  have hid : g ^ 3 + 1 = p * quot + rem := by
    rw [hg]
    dsimp [p, quot, rem]
    simp only [C_add, C_sub, C_mul, C_pow, map_one C, map_ofNat C]
    ring
  have hp_dvd_rem : p ∣ rem := by
    rw [hid] at hp_dvd
    exact (dvd_add_right (dvd_mul_right p quot)).mp hp_dvd
  have hrem_lt : rem.natDegree < p.natDegree := by
    rw [natDegree_X_sq_add_C r]
    exact (natDegree_poly1_le _ _).trans_lt (by decide)
  have hrem0 : rem = 0 := eq_zero_of_dvd_of_natDegree_lt hp_dvd_rem hrem_lt
  have hc0 : A ^ 3 - 3 * A * B ^ 2 * r + 1 = 0 := by
    have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) hrem0
    simp only [rem, coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at h0
    norm_num at h0
    exact h0
  have hc1 : B * (3 * A ^ 2 - B ^ 2 * r) = 0 := by
    have h1 := congrArg (fun p : ℚ[X] => p.coeff 1) hrem0
    simp only [rem, coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at h1
    norm_num at h1
    exact mul_eq_zero.mpr h1
  exact ⟨hc0, hc1⟩

private lemma solve_cubic_mod_AB {A B r : ℚ} (hB0 : B ≠ 0)
    (hA : A ^ 3 - 3 * A * B ^ 2 * r + 1 = 0)
    (hB : B * (3 * A ^ 2 - B ^ 2 * r) = 0) :
    A = 1 / 2 ∧ B ^ 2 * r = 3 / 4 := by
  have hB2r : B ^ 2 * r = 3 * A ^ 2 := by
    have h0 : 3 * A ^ 2 - B ^ 2 * r = 0 := (mul_eq_zero.mp hB).resolve_left hB0
    linarith
  have hA8 : A ^ 3 = (1 / 2 : ℚ) ^ 3 := by
    have hA' : A ^ 3 - 3 * A * (B ^ 2 * r) + 1 = 0 := by linear_combination hA
    rw [hB2r] at hA'
    linear_combination -(1 / 8 : ℚ) * hA'
  have hA_val : A = 1 / 2 := rat_cube_inj hA8
  refine ⟨hA_val, ?_⟩
  rw [hB2r, hA_val]
  norm_num

/-! ## Section 2.4: The Case $\deg f = 2, \deg g = 4$ -/

/-- Canonical primitive cubic congruence solution of degrees `(2, 4)`:
$f(t) = \frac{1}{2}(t^2 - t + 1)$ and $g(t) = \frac{1}{4}(t^2 + t + 1)(t^2 - t + 3)$. -/
@[expose] noncomputable def cubicSol24 : ℚ[X] × ℚ[X] :=
  (C (1 / 2) * (X ^ 2 - X + 1), C (1 / 4) * (X ^ 2 + X + 1) * (X ^ 2 - X + 3))

lemma cubicSol24_def :
    cubicSol24 =
      (C (1 / 2) * (X ^ 2 - X + 1), C (1 / 4) * (X ^ 2 + X + 1) * (X ^ 2 - X + 3)) :=
  rfl

lemma cubicSol24_fst : cubicSol24.1 = C (1 / 2) * (X ^ 2 - X + 1) := rfl

lemma cubicSol24_snd :
    cubicSol24.2 = C (1 / 4) * (X ^ 2 + X + 1) * (X ^ 2 - X + 3) := rfl

private lemma natDegree_quad_add_lin (b c : ℚ) :
    (X ^ 2 + (C b * X + C c)).natDegree = 2 := by
  have hlt : (C b * X + C c).natDegree < (X ^ 2 : ℚ[X]).natDegree := by
    rw [natDegree_X_pow]
    exact (natDegree_poly1_le b c).trans_lt (by decide)
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

theorem natDegree_cubicSol24_fst : cubicSol24.1.natDegree = 2 := by
  rw [cubicSol24_fst, natDegree_C_mul (by norm_num)]
  have heq : (X ^ 2 - X + 1 : ℚ[X]) = X ^ 2 + (C (-1) * X + C 1) := by
    rw [map_neg C, map_one C]
    ring
  rw [heq, natDegree_quad_add_lin]

theorem natDegree_cubicSol24_snd : cubicSol24.2.natDegree = 4 := by
  rw [cubicSol24_snd, mul_assoc, natDegree_C_mul (by norm_num)]
  have h1 : (X ^ 2 + X + 1 : ℚ[X]) ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    norm_num at this
  have h2 : (X ^ 2 - X + 3 : ℚ[X]) ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    norm_num at this
  rw [natDegree_mul h1 h2]
  have hd1 : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by
    have heq : (X ^ 2 + X + 1 : ℚ[X]) = X ^ 2 + (C 1 * X + C 1) := by
      rw [map_one C]
      ring
    rw [heq, natDegree_quad_add_lin]
  have hd2 : (X ^ 2 - X + 3 : ℚ[X]).natDegree = 2 := by
    have heq : (X ^ 2 - X + 3 : ℚ[X]) = X ^ 2 + (C (-1) * X + C 3) := by
      rw [map_neg C, map_one C, map_ofNat C]
      ring
    rw [heq, natDegree_quad_add_lin]
  rw [hd1, hd2]

private lemma cubicSol24_mul_lambda_eq :
    cubicSol24.1 * cubicSol24.2 *
        (C (1 / 8) * (X ^ 6 + X ^ 5 + 6 * X ^ 4 + 9 * X ^ 3 + 18 * X ^ 2 + 21 * X + 33)) =
      cubicSol24.1 ^ 3 + cubicSol24.2 ^ 3 + 1 := by
  have h64_ne : (C (64 : ℚ)) ≠ 0 := C_ne_zero.mpr (by norm_num)
  apply mul_left_cancel₀ h64_ne
  have h8 : (C (64 : ℚ)) * C (1 / 2 : ℚ) ^ 3 = 8 := by
    rw [← C_pow, ← C_mul]
    norm_num
    exact map_ofNat C 8
  have h1_64 : (C (64 : ℚ)) * C (1 / 4 : ℚ) ^ 3 = 1 := by
    rw [← C_pow, ← C_mul]
    norm_num
  have hprod : (C (64 : ℚ)) * C (1 / 2 : ℚ) * C (1 / 4 : ℚ) * C (1 / 8 : ℚ) = 1 := by
    rw [← C_mul, ← C_mul, ← C_mul]
    norm_num
  have h64 : (C (64 : ℚ)) = 64 := map_ofNat C 64
  rw [cubicSol24_fst, cubicSol24_snd]
  calc
    (C (64 : ℚ)) *
        (C (1 / 2) * (X ^ 2 - X + 1) *
          (C (1 / 4) * (X ^ 2 + X + 1) * (X ^ 2 - X + 3)) *
          (C (1 / 8) *
            (X ^ 6 + X ^ 5 + 6 * X ^ 4 + 9 * X ^ 3 + 18 * X ^ 2 + 21 * X + 33)))
        = (C (64 : ℚ) * C (1 / 2) * C (1 / 4) * C (1 / 8)) *
            ((X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X ^ 2 - X + 3) *
              (X ^ 6 + X ^ 5 + 6 * X ^ 4 + 9 * X ^ 3 + 18 * X ^ 2 + 21 * X + 33)) := by ring
    _ = (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X ^ 2 - X + 3) *
          (X ^ 6 + X ^ 5 + 6 * X ^ 4 + 9 * X ^ 3 + 18 * X ^ 2 + 21 * X + 33) := by
      rw [hprod, one_mul]
    _ = 8 * (X ^ 2 - X + 1) ^ 3 +
          (X ^ 2 + X + 1) ^ 3 * (X ^ 2 - X + 3) ^ 3 + 64 := by ring
    _ = (C (64 : ℚ) * C (1 / 2) ^ 3) * (X ^ 2 - X + 1) ^ 3 +
          (C (64 : ℚ) * C (1 / 4) ^ 3) * (X ^ 2 + X + 1) ^ 3 * (X ^ 2 - X + 3) ^ 3 +
          C (64 : ℚ) := by
      rw [h8, h1_64, one_mul, h64]
    _ = C (64 : ℚ) *
          ((C (1 / 2) * (X ^ 2 - X + 1)) ^ 3 +
            (C (1 / 4) * (X ^ 2 + X + 1) * (X ^ 2 - X + 3)) ^ 3 + 1) := by ring

/-- Verification that `cubicSol24` is a cubic congruence solution. -/
theorem isCubicCongSol_cubicSol24 : IsCubicCongSol cubicSol24.1 cubicSol24.2 := by
  refine (isCubicCongSol_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · intro h0
    have hev := congrArg (eval 0) h0
    rw [cubicSol24_fst] at hev
    norm_num at hev
  · intro h0
    have hev := congrArg (eval 0) h0
    rw [cubicSol24_snd] at hev
    norm_num at hev
  · exact ⟨C (1 / 8) * (X ^ 6 + X ^ 5 + 6 * X ^ 4 + 9 * X ^ 3 + 18 * X ^ 2 + 21 * X + 33),
      cubicSol24_mul_lambda_eq.symm⟩

/-- Explicit $\lambda$ polynomial for `cubicSol24`. -/
theorem cubicLambda_cubicSol24 :
    cubicLambda cubicSol24.1 cubicSol24.2 =
      C (1 / 8) * (X ^ 6 + X ^ 5 + 6 * X ^ 4 + 9 * X ^ 3 + 18 * X ^ 2 + 21 * X + 33) := by
  have hne : cubicSol24.1 * cubicSol24.2 ≠ 0 :=
    mul_ne_zero isCubicCongSol_cubicSol24.ne_zero_left isCubicCongSol_cubicSol24.ne_zero_right
  apply mul_left_cancel₀ hne
  rw [mul_cubicLambda_eq isCubicCongSol_cubicSol24, cubicSol24_mul_lambda_eq]

/-- Primitivity of `cubicSol24`. -/
theorem isPrimitivePair_cubicSol24 : IsPrimitivePair cubicSol24.1 cubicSol24.2 := by
  rw [isPrimitivePair_iff]
  rintro ⟨f₁, g₁, h, hh, hf, hg⟩
  have hdeg : 2 = f₁.natDegree * h.natDegree := by
    rw [← natDegree_cubicSol24_fst, hf, natDegree_comp]
  have hf₁_deg : f₁.natDegree = 1 := by
    rcases Nat.eq_zero_or_pos f₁.natDegree with h0 | hpos
    · simp [h0] at hdeg
    · nlinarith
  have hf₁_eq : f₁ = C (f₁.coeff 1) * X + C (f₁.coeff 0) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hf₁_ne : f₁ ≠ 0 := fun h0 => by simp [h0] at hf₁_deg
  have hf₁_c1_ne : f₁.coeff 1 ≠ 0 := by
    rw [← hf₁_deg]
    exact leadingCoeff_ne_zero.mpr hf₁_ne
  have hf01 : cubicSol24.1.eval 0 = cubicSol24.1.eval 1 := by
    rw [cubicSol24_fst]
    norm_num
  have hh01 : h.eval 0 = h.eval 1 := by
    have hev : f₁.eval (h.eval 0) = f₁.eval (h.eval 1) := by
      rw [← eval_comp, ← hf, hf01, hf, eval_comp]
    rw [hf₁_eq] at hev
    simp only [eval_add, eval_mul, eval_C, eval_X] at hev
    exact mul_left_cancel₀ hf₁_c1_ne (by linear_combination hev)
  have hg01 : cubicSol24.2.eval 0 = cubicSol24.2.eval 1 := by
    rw [hg, eval_comp, eval_comp, hh01]
  rw [cubicSol24_snd] at hg01
  norm_num at hg01

/-- Every imprimitive cubic congruence solution of degrees `(2, 4)` belongs to the trivial
family $S_1(2, 4)$ given by $g = -f^2 + f - 1$. -/
theorem cubic_deg_two_four_imprimitive {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hf : f.natDegree = 2) (hg : g.natDegree = 4) (hnprim : ¬ IsPrimitivePair f g) :
    g = -f ^ 2 + f - 1 := by
  rw [isPrimitivePair_iff, not_not] at hnprim
  rcases hnprim with ⟨f₁, g₁, h, hh, hfcomp, hgcomp⟩
  have hdeg : 2 = f₁.natDegree * h.natDegree := by
    rw [← hf, hfcomp, natDegree_comp]
  have hf₁_deg : f₁.natDegree = 1 := by
    rcases Nat.eq_zero_or_pos f₁.natDegree with h0 | hpos
    · simp [h0] at hdeg
    · nlinarith
  have hf₁_eq : f₁ = C (f₁.coeff 1) * X + C (f₁.coeff 0) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  set c₁ : ℚ := f₁.coeff 1
  set c₀ : ℚ := f₁.coeff 0
  have hf₁_ne : f₁ ≠ 0 := fun h0 => by simp [h0] at hf₁_deg
  have hc₁ : c₁ ≠ 0 := by
    dsimp [c₁]
    rw [← hf₁_deg]
    exact leadingCoeff_ne_zero.mpr hf₁_ne
  set lin : ℚ[X] := C c₁⁻¹ * X - C (c₀ / c₁)
  have hcomp_lin : lin.comp f₁ = X := by
    rw [hf₁_eq]
    dsimp [lin, c₁, c₀]
    simp only [sub_comp, mul_comp, C_comp, X_comp]
    rw [mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc₁, map_one C, one_mul,
      ← C_mul, inv_mul_eq_div, add_sub_cancel_right]
  have hh_eq : h = lin.comp f := by
    rw [hfcomp, ← comp_assoc, hcomp_lin, X_comp]
  set g₂ : ℚ[X] := g₁.comp lin
  have hg_eq : g = g₂.comp f := by
    rw [hgcomp, hh_eq, comp_assoc]
  have hg₂_deg : g₂.natDegree = 2 := by
    have h4 : 4 = g₂.natDegree * 2 := by
      rw [← hg, hg_eq, natDegree_comp, hf]
    omega
  have hg₂_dvd : g₂ ∣ X ^ 3 + 1 := by
    set q : ℚ[X] := (X ^ 3 + 1) / g₂
    set r : ℚ[X] := (X ^ 3 + 1) % g₂
    have hdiv : g₂ * q + r = X ^ 3 + 1 := EuclideanDomain.div_add_mod (X ^ 3 + 1) g₂
    have hr_comp : r.comp f = f ^ 3 + 1 - g * (q.comp f) := by
      have hc := congrArg (fun p : ℚ[X] => p.comp f) hdiv
      simp only [add_comp, mul_comp, pow_comp, X_comp, one_comp] at hc
      rw [← hg_eq] at hc
      linear_combination hc
    have hgdvd_r : g ∣ r.comp f := by
      rw [hr_comp]
      exact dvd_sub hsol.dvd_left_cube_add_one (dvd_mul_right g _)
    have hr0 : r = 0 := by
      by_contra hrne
      have hr_lt : r.natDegree < g₂.natDegree := natDegree_mod_lt (X ^ 3 + 1) (by omega)
      have hr_lt2 : r.natDegree < 2 := hg₂_deg ▸ hr_lt
      have hrcomp_lt : (r.comp f).natDegree < g.natDegree := by
        rw [natDegree_comp, hf, hg]
        omega
      have hrcomp0 : r.comp f = 0 := eq_zero_of_dvd_of_natDegree_lt hgdvd_r hrcomp_lt
      have hdeg_r : r.natDegree = 0 := by
        by_contra hrpos
        have hrcomp_deg : (r.comp f).natDegree = r.natDegree * f.natDegree := natDegree_comp
        rw [hrcomp0, natDegree_zero, hf] at hrcomp_deg
        omega
      obtain ⟨c, hcr⟩ := natDegree_eq_zero.mp hdeg_r
      rw [← hcr] at hrcomp0
      simp only [C_comp] at hrcomp0
      rw [← hcr] at hrne
      exact hrne hrcomp0
    rw [hr0, add_zero] at hdiv
    exact ⟨q, hdiv.symm⟩
  have hc0_g₂ : g₂.coeff 0 = -1 := by
    have hX := X_mul_divX_add (g₂ ^ 3 + 1)
    have hcomp := congrArg (fun p : ℚ[X] => p.comp f) hX
    simp only [add_comp, mul_comp, X_comp, pow_comp, one_comp, C_comp] at hcomp
    rw [← hg_eq] at hcomp
    have hfdvd : f ∣ C ((g₂ ^ 3 + 1).coeff 0) := by
      have : C ((g₂ ^ 3 + 1).coeff 0) = (g ^ 3 + 1) - f * ((g₂ ^ 3 + 1).divX.comp f) := by
        linear_combination hcomp
      rw [this]
      exact dvd_sub hsol.dvd_right_cube_add_one (dvd_mul_right f _)
    have hC0 : C ((g₂ ^ 3 + 1).coeff 0) = 0 :=
      eq_zero_of_dvd_of_natDegree_lt hfdvd (by rw [natDegree_C, hf]; decide)
    have h0 : (g₂ ^ 3 + 1).coeff 0 = 0 := by
      simpa using congrArg (fun p : ℚ[X] => p.coeff 0) hC0
    rw [coeff_zero_eq_eval_zero, eval_add, eval_pow, eval_one, ← coeff_zero_eq_eval_zero] at h0
    exact rat_cube_inj (by linear_combination h0)
  rcases hg₂_dvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq
    have := congrArg (eval 0) hq
    norm_num at this
  have hX3_deg : (X ^ 3 + 1 : ℚ[X]).natDegree = 3 := by
    have hlt : (1 : ℚ[X]).natDegree < (X ^ 3 : ℚ[X]).natDegree := by simp
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hg₂_ne : g₂ ≠ 0 := fun h0 => by simp [h0] at hg₂_deg
  have hq_deg : q.natDegree = 1 := by
    have hmul := congrArg natDegree hq
    rw [hX3_deg, natDegree_mul hg₂_ne hq_ne, hg₂_deg] at hmul
    omega
  have hq_eq : q = C (q.coeff 1) * X + C (q.coeff 0) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hq1_ne : q.coeff 1 ≠ 0 := by
    rw [← hq_deg]
    exact leadingCoeff_ne_zero.mpr hq_ne
  have hq0_eq : q.coeff 0 = q.coeff 1 := by
    have hq_ev0 :
        (C (q.coeff 1) * X + C (q.coeff 0)).eval (-(q.coeff 0 / q.coeff 1)) = 0 := by
      simp only [eval_add, eval_mul, eval_C, eval_X]
      field_simp [hq1_ne]
      ring
    have hq_ev : q.eval (-(q.coeff 0 / q.coeff 1)) = 0 :=
      (congrArg (eval (-(q.coeff 0 / q.coeff 1))) hq_eq).trans hq_ev0
    have hev := congrArg (eval (-(q.coeff 0 / q.coeff 1))) hq
    rw [eval_mul, hq_ev, mul_zero] at hev
    simp only [eval_add, eval_pow, eval_X, eval_one] at hev
    field_simp [hq1_ne] at hev
    exact rat_cube_inj (by linarith)
  have hq_fac : q = C (q.coeff 1) * (X + 1) := by
    conv_lhs => rw [hq_eq]
    rw [hq0_eq]
    ring
  have hX1_ne : (X + 1 : ℚ[X]) ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    norm_num at this
  have hfact3 : (X ^ 3 + 1 : ℚ[X]) = (X ^ 2 - X + 1) * (X + 1) := by ring
  have hmul_cancel : g₂ * C (q.coeff 1) = X ^ 2 - X + 1 := by
    apply mul_right_cancel₀ hX1_ne
    calc
      g₂ * C (q.coeff 1) * (X + 1) = g₂ * q := by rw [mul_assoc, ← hq_fac]
      _ = X ^ 3 + 1 := hq.symm
      _ = (X ^ 2 - X + 1) * (X + 1) := hfact3
  have hq1_val : q.coeff 1 = -1 := by
    have hc := congrArg (fun p : ℚ[X] => p.coeff 0) hmul_cancel
    simp only [mul_coeff_zero, coeff_C_zero, coeff_add, coeff_sub, coeff_X_pow, coeff_X,
      coeff_one] at hc
    rw [hc0_g₂] at hc
    norm_num at hc
    linarith
  have hg₂_eq : g₂ = -X ^ 2 + X - 1 := by
    rw [hq1_val, map_neg C, map_one C, mul_neg, mul_one] at hmul_cancel
    linear_combination -hmul_cancel
  rw [hg_eq, hg₂_eq]
  simp only [sub_comp, add_comp, neg_comp, pow_comp, X_comp, one_comp]

private lemma two_mul_affine_half (c : ℚ) : 2 * (C c * X + C (1 / 2)) = 2 * C c * X + 1 := by
  have hhalf : (2 : ℚ[X]) * C (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat C 2, ← C_mul]; norm_num
  calc
    2 * (C c * X + C (1 / 2)) = 2 * C c * X + 2 * C (1 / 2) := by ring
    _ = 2 * C c * X + 1 := by rw [hhalf]

private lemma affineSub_cubicSol24_fst (u : ℚ) :
    C (2 * u ^ 2) * X ^ 2 + C (3 / 8) = affineSub (2 * u) (1 / 2) cubicSol24.1 := by
  set p : ℚ[X] := C (2 * u) * X + C (1 / 2)
  have hp2 : 2 * p = 4 * C u * X + 1 := by
    rw [show p = C (2 * u) * X + C (1 / 2) from rfl, two_mul_affine_half, map_mul C, map_ofNat C]
    ring
  apply mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (8 : ℚ) ≠ 0))
  have ha2 : C (8 : ℚ) * C (2 * u ^ 2) = 16 * C u ^ 2 := by
    rw [← C_mul, show (8 : ℚ) * (2 * u ^ 2) = 16 * u ^ 2 by ring,
      map_mul C, map_pow C, map_ofNat C]
  have ha0 : C (8 : ℚ) * C (3 / 8 : ℚ) = 3 := by rw [← C_mul]; norm_num; exact map_ofNat C 3
  have hhalf : C (8 : ℚ) * C (1 / 2 : ℚ) = 4 := by rw [← C_mul]; norm_num; exact map_ofNat C 4
  rw [cubicSol24_fst]
  simp only [affineSub_mul, affineSub_add, affineSub_sub, affineSub_pow, affineSub_C,
    affineSub_X, affineSub_one]
  calc
    C (8 : ℚ) * (C (2 * u ^ 2) * X ^ 2 + C (3 / 8))
        = (C (8 : ℚ) * C (2 * u ^ 2)) * X ^ 2 + C (8 : ℚ) * C (3 / 8) := by ring
    _ = 16 * C u ^ 2 * X ^ 2 + 3 := by rw [ha2, ha0]
    _ = (4 * C u * X + 1) ^ 2 - 2 * (4 * C u * X + 1) + 4 := by ring
    _ = (2 * p) ^ 2 - 2 * (2 * p) + 4 := by rw [← hp2]
    _ = (C (8 : ℚ) * C (1 / 2)) * (p ^ 2 - p + 1) := by rw [hhalf]; ring
    _ = C (8 : ℚ) * (C (1 / 2) * (p ^ 2 - p + 1)) := by ring

private lemma affineSub_cubicSol24_snd (u : ℚ) :
    C (4 * u ^ 4) * X ^ 4 + C (4 * u ^ 3) * X ^ 3 + C (9 / 2 * u ^ 2) * X ^ 2 +
        C (11 / 4 * u) * X + C (77 / 64) =
      affineSub (2 * u) (1 / 2) cubicSol24.2 := by
  set p : ℚ[X] := C (2 * u) * X + C (1 / 2)
  have hp2 : 2 * p = 4 * C u * X + 1 := by
    rw [show p = C (2 * u) * X + C (1 / 2) from rfl, two_mul_affine_half, map_mul C, map_ofNat C]
    ring
  apply mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (64 : ℚ) ≠ 0))
  have h14 : C (64 : ℚ) * C (1 / 4 : ℚ) = 16 := by rw [← C_mul]; norm_num; exact map_ofNat C 16
  have hb4 : C (64 : ℚ) * C (4 * u ^ 4) = 256 * C u ^ 4 := by
    rw [← C_mul, show (64 : ℚ) * (4 * u ^ 4) = 256 * u ^ 4 by ring,
      map_mul C, map_pow C, map_ofNat C]
  have hb3 : C (64 : ℚ) * C (4 * u ^ 3) = 256 * C u ^ 3 := by
    rw [← C_mul, show (64 : ℚ) * (4 * u ^ 3) = 256 * u ^ 3 by ring,
      map_mul C, map_pow C, map_ofNat C]
  have hb2 : C (64 : ℚ) * C (9 / 2 * u ^ 2) = 288 * C u ^ 2 := by
    rw [← C_mul, show (64 : ℚ) * (9 / 2 * u ^ 2) = 288 * u ^ 2 by ring,
      map_mul C, map_pow C, map_ofNat C]
  have hb1 : C (64 : ℚ) * C (11 / 4 * u) = 176 * C u := by
    rw [← C_mul, show (64 : ℚ) * (11 / 4 * u) = 176 * u by ring, map_mul C, map_ofNat C]
  have hb0 : C (64 : ℚ) * C (77 / 64 : ℚ) = 77 := by rw [← C_mul]; norm_num; exact map_ofNat C 77
  rw [cubicSol24_snd]
  simp only [affineSub_mul, affineSub_add, affineSub_sub, affineSub_pow, affineSub_C,
    affineSub_X, affineSub_one, affineSub_ofNat]
  calc
    C (64 : ℚ) * (C (4 * u ^ 4) * X ^ 4 + C (4 * u ^ 3) * X ^ 3 + C (9 / 2 * u ^ 2) * X ^ 2 +
          C (11 / 4 * u) * X + C (77 / 64))
        = (C (64 : ℚ) * C (4 * u ^ 4)) * X ^ 4 + (C (64 : ℚ) * C (4 * u ^ 3)) * X ^ 3 +
            (C (64 : ℚ) * C (9 / 2 * u ^ 2)) * X ^ 2 +
            (C (64 : ℚ) * C (11 / 4 * u)) * X + C (64 : ℚ) * C (77 / 64) := by ring
    _ = 256 * C u ^ 4 * X ^ 4 + 256 * C u ^ 3 * X ^ 3 + 288 * C u ^ 2 * X ^ 2 +
          176 * C u * X + 77 := by rw [hb4, hb3, hb2, hb1, hb0]
    _ = ((4 * C u * X + 1) ^ 2 + 2 * (4 * C u * X + 1) + 4) *
          ((4 * C u * X + 1) ^ 2 - 2 * (4 * C u * X + 1) + 12) := by ring
    _ = ((2 * p) ^ 2 + 2 * (2 * p) + 4) * ((2 * p) ^ 2 - 2 * (2 * p) + 12) := by rw [← hp2]
    _ = (C (64 : ℚ) * C (1 / 4)) * (p ^ 2 + p + 1) * (p ^ 2 - p + 3) := by rw [h14]; ring
    _ = C (64 : ℚ) * (C (1 / 4) * (p ^ 2 + p + 1) * (p ^ 2 - p + 3)) := by ring

private lemma cubic_deg_two_four_depressed {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hdep : IsDepressed f) (hf : f.natDegree = 2) (hg : g.natDegree = 4)
    (hprim : IsPrimitivePair f g) : AffineEquivSol f g cubicSol24.1 cubicSol24.2 := by
  set a₂ : ℚ := f.coeff 2
  set a₀ : ℚ := f.coeff 0
  set b₄ : ℚ := g.coeff 4
  set b₃ : ℚ := g.coeff 3
  set b₂ : ℚ := g.coeff 2
  set b₁ : ℚ := g.coeff 1
  set b₀ : ℚ := g.coeff 0
  have hf_eq : f = C a₂ * X ^ 2 + C a₀ := eq_quad_depressed_of_natDegree_two hf hdep
  have hg_eq :
      g = C b₄ * X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ :=
    eq_quartic_of_natDegree_four hg
  have ha₂ : a₂ ≠ 0 := by
    dsimp [a₂]
    rw [← hf]
    exact leadingCoeff_ne_zero.mpr hsol.ne_zero_left
  have hb₄ : b₄ ≠ 0 := by
    dsimp [b₄]
    rw [← hg]
    exact leadingCoeff_ne_zero.mpr hsol.ne_zero_right
  set r : ℚ := a₀ / a₂
  set A : ℚ := b₄ * r ^ 2 - b₂ * r + b₀
  set B : ℚ := b₁ - b₃ * r
  have hg_mod :
      g = (X ^ 2 + C r) * (C b₄ * X ^ 2 + C b₃ * X + C (b₂ - b₄ * r)) + (C B * X + C A) := by
    rw [hg_eq]
    dsimp [A, B]
    simp only [C_add, C_sub, C_mul, C_pow]
    ring
  obtain ⟨hA_eq, hB_eq⟩ := cubic_mod_quad_depressed ha₂ hg_mod (hf_eq ▸ hsol.dvd_right_cube_add_one)
  set F₃ : ℚ :=
    -a₂ ^ 3 * b₄ ^ 2 * b₁ + 2 * a₂ ^ 3 * b₄ * b₃ * b₂ - a₂ ^ 3 * b₃ ^ 3 -
      3 * a₂ ^ 2 * a₀ * b₄ ^ 2 * b₃
  set F₂ : ℚ :=
    -a₂ ^ 3 * b₄ ^ 2 * b₀ + a₂ ^ 3 * b₄ * b₃ * b₁ + a₂ ^ 3 * b₄ * b₂ ^ 2 - a₂ ^ 3 * b₃ ^ 2 * b₂ -
      3 * a₂ ^ 2 * a₀ * b₄ ^ 2 * b₂ + 3 * a₂ * a₀ ^ 2 * b₄ ^ 3
  set F₁ : ℚ :=
    a₂ ^ 3 * b₄ * b₃ * b₀ + a₂ ^ 3 * b₄ * b₂ * b₁ - a₂ ^ 3 * b₃ ^ 2 * b₁ -
      3 * a₂ ^ 2 * a₀ * b₄ ^ 2 * b₁
  set F₀ : ℚ :=
    a₂ ^ 3 * b₄ * b₂ * b₀ - a₂ ^ 3 * b₃ ^ 2 * b₀ - 3 * a₂ ^ 2 * a₀ * b₄ ^ 2 * b₀ +
      a₀ ^ 3 * b₄ ^ 3 + b₄ ^ 3
  set qf : ℚ[X] :=
    C (a₂ ^ 3 * b₄ ^ 2) * X ^ 2 + C (-a₂ ^ 3 * b₄ * b₃) * X +
      C (a₂ ^ 2 * (3 * a₀ * b₄ ^ 2 - a₂ * b₄ * b₂ + a₂ * b₃ ^ 2))
  set rf : ℚ[X] := C F₃ * X ^ 3 + C F₂ * X ^ 2 + C F₁ * X + C F₀
  have hfg_id : C (b₄ ^ 3) * (f ^ 3 + 1) - g * qf = rf := by
    rw [hf_eq, hg_eq]
    dsimp [qf, rf, F₃, F₂, F₁, F₀]
    simp only [C_add, C_sub, C_neg, C_mul, C_pow, C_ofNat]
    ring
  have hgdvd_rf : g ∣ rf := by
    rw [← hfg_id]
    exact dvd_sub (dvd_mul_of_dvd_right hsol.dvd_left_cube_add_one _) (dvd_mul_right g qf)
  have hrf_lt : rf.natDegree < g.natDegree := by
    rw [hg]
    exact (natDegree_poly3_le F₃ F₂ F₁ F₀).trans_lt (by decide)
  have hrf0 : rf = 0 := eq_zero_of_dvd_of_natDegree_lt hgdvd_rf hrf_lt
  have hF₀ : F₀ = 0 := by
    have hc := congrArg (fun p : ℚ[X] => p.coeff 0) hrf0
    simpa [rf, coeff_X] using hc
  have hF₁ : F₁ = 0 := by
    have hc := congrArg (fun p : ℚ[X] => p.coeff 1) hrf0
    simpa [rf, coeff_X] using hc
  have hF₂ : F₂ = 0 := by
    have hc := congrArg (fun p : ℚ[X] => p.coeff 2) hrf0
    simpa [rf, coeff_X] using hc
  have hF₃ : F₃ = 0 := by
    have hc := congrArg (fun p : ℚ[X] => p.coeff 3) hrf0
    simpa [rf, coeff_X] using hc
  by_cases hB0 : B = 0
  · have hA_neg : A = -1 := by
      rw [hB0] at hA_eq
      exact rat_cube_inj (by linear_combination hA_eq)
    have hb₁_eq : b₁ = b₃ * r := by dsimp [B] at hB0; linarith
    have hb₀_eq : b₀ = b₂ * r - b₄ * r ^ 2 - 1 := by dsimp [A] at hA_neg; linarith
    have ha₀_eq : a₀ = r * a₂ := by dsimp [r]; field_simp [ha₂]
    have hcomb : F₁ - r * F₃ = -a₂ ^ 3 * b₄ * b₃ := by
      dsimp [F₁, F₃]
      rw [hb₁_eq, hb₀_eq, ha₀_eq]
      ring
    have hb₃_eq0 : b₃ = 0 := by
      have h0 : -a₂ ^ 3 * b₄ * b₃ = 0 := by rw [← hcomb, hF₁, hF₃]; ring
      rcases mul_eq_zero.mp h0 with h | hb3
      · rcases mul_eq_zero.mp h with h | hb4
        · exact absurd (pow_ne_zero 3 ha₂ (neg_eq_zero.mp h)) False.elim
        · exact absurd hb4 hb₄
      · exact hb3
    have hb₁_eq0 : b₁ = 0 := by rw [hb₁_eq, hb₃_eq0, zero_mul]
    exfalso
    rw [isPrimitivePair_iff] at hprim
    apply hprim
    refine ⟨C a₂ * X + C a₀, C b₄ * X ^ 2 + C b₂ * X + C b₀, X ^ 2,
      by rw [natDegree_X_pow], ?_, ?_⟩
    · rw [hf_eq]
      simp only [add_comp, mul_comp, C_comp, X_comp]
    · rw [hg_eq, hb₃_eq0, hb₁_eq0, map_zero C]
      simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp]
      ring
  · obtain ⟨hA_val, hB2r⟩ := solve_cubic_mod_AB hB0 hA_eq hB_eq
    have hr_val : r = 3 / (4 * B ^ 2) := by
      field_simp [hB0]
      linarith
    have ha₀_val : a₀ = 3 * a₂ / (4 * B ^ 2) := by
      have hr0 : a₀ = a₂ * r := by dsimp [r]; field_simp [ha₂]
      rw [hr0, hr_val]
      ring
    have hb₁_val : b₁ = B + 3 * b₃ / (4 * B ^ 2) := by
      have hBdef : b₁ = B + b₃ * r := by dsimp [B]; ring
      rw [hBdef, hr_val]
      ring
    have hb₀_val : b₀ = 1 / 2 + 3 * b₂ / (4 * B ^ 2) - 9 * b₄ / (16 * B ^ 4) := by
      have hAdef : b₀ = A - b₄ * r ^ 2 + b₂ * r := by dsimp [A]; ring
      rw [hAdef, hA_val, hr_val]
      field_simp [hB0]
      ring
    set c₂ : ℚ := a₂ / (4 * B ^ 2)
    set d₄ : ℚ := b₄ / (16 * B ^ 4)
    set d₃ : ℚ := b₃ / (4 * B ^ 3)
    set d₂ : ℚ := b₂ / (4 * B ^ 2)
    have hc₂ : c₂ ≠ 0 := div_ne_zero ha₂ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hB0))
    have hd₄ : d₄ ≠ 0 := div_ne_zero hb₄ (mul_ne_zero (by norm_num) (pow_ne_zero 4 hB0))
    have ha₂_d : a₂ = 4 * B ^ 2 * c₂ := by dsimp [c₂]; field_simp [hB0]
    have ha₀_d : a₀ = 3 * c₂ := by rw [ha₀_val, ha₂_d]; field_simp [hB0]
    have hb₄_d : b₄ = 16 * B ^ 4 * d₄ := by dsimp [d₄]; field_simp [hB0]
    have hb₃_d : b₃ = 4 * B ^ 3 * d₃ := by dsimp [d₃]; field_simp [hB0]
    have hb₂_d : b₂ = 4 * B ^ 2 * d₂ := by dsimp [d₂]; field_simp [hB0]
    have hb₁_d : b₁ = B * (1 + 3 * d₃) := by rw [hb₁_val, hb₃_d]; field_simp [hB0]
    have hb₀_d : b₀ = 1 / 2 + 3 * d₂ - 9 * d₄ := by
      rw [hb₀_val, hb₂_d, hb₄_d]; field_simp [hB0]
    set F₃_norm : ℚ := d₃ ^ 3 + 48 * d₄ ^ 2 * d₃ - 8 * d₄ * d₃ * d₂ + 4 * d₄ ^ 2
    set F₁_norm : ℚ :=
      d₃ ^ 2 + 3 * d₃ ^ 3 - 2 * d₄ * d₃ - 24 * d₄ * d₃ * d₂ +
        144 * d₄ ^ 2 * d₃ + 36 * d₄ ^ 2 - 4 * d₄ * d₂
    set F₂_norm : ℚ :=
      144 * d₄ ^ 3 - 48 * d₄ ^ 2 * d₂ - 2 * d₄ ^ 2 + 3 * d₄ * d₃ ^ 2 +
        d₄ * d₃ + 4 * d₄ * d₂ ^ 2 - d₃ ^ 2 * d₂
    have hF₃_norm : F₃_norm = 0 := by
      have hid : F₃ = -4096 * B ^ 15 * c₂ ^ 3 * F₃_norm := by
        dsimp [F₃, F₃_norm]
        rw [ha₂_d, ha₀_d, hb₄_d, hb₃_d, hb₂_d, hb₁_d]
        ring
      rw [hid] at hF₃
      have hnz : -4096 * B ^ 15 * c₂ ^ 3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 15 hB0)) (pow_ne_zero 3 hc₂)
      exact (mul_eq_zero.mp hF₃).resolve_left hnz
    have hF₁_norm : F₁_norm = 0 := by
      have hid : F₁ = -1024 * B ^ 13 * c₂ ^ 3 * F₁_norm := by
        dsimp [F₁, F₁_norm]
        rw [ha₂_d, ha₀_d, hb₄_d, hb₃_d, hb₂_d, hb₁_d, hb₀_d]
        ring
      rw [hid] at hF₁
      have hnz : -1024 * B ^ 13 * c₂ ^ 3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 13 hB0)) (pow_ne_zero 3 hc₂)
      exact (mul_eq_zero.mp hF₁).resolve_left hnz
    have hF₂_norm : F₂_norm = 0 := by
      have hid : F₂ = 4096 * B ^ 14 * c₂ ^ 3 * F₂_norm := by
        dsimp [F₂, F₂_norm]
        rw [ha₂_d, ha₀_d, hb₄_d, hb₃_d, hb₂_d, hb₁_d, hb₀_d]
        ring
      rw [hid] at hF₂
      have hnz : 4096 * B ^ 14 * c₂ ^ 3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 14 hB0)) (pow_ne_zero 3 hc₂)
      exact (mul_eq_zero.mp hF₂).resolve_left hnz
    have hlin : d₃ ^ 3 - 4 * d₄ * d₃ ^ 2 - 4 * d₄ ^ 2 = 0 := by
      linear_combination 2 * d₃ * hF₁_norm - (6 * d₃ + 1) * hF₃_norm
    have hd₃ : d₃ ≠ 0 := by
      intro hd30
      rw [hd30] at hlin
      have hd4sq : d₄ ^ 2 = 0 := by linarith
      exact hd₄ (sq_eq_zero_iff.mp hd4sq)
    set k : ℚ := d₄ / d₃ ^ 2
    have hk0 : k ≠ 0 := div_ne_zero hd₄ (pow_ne_zero 2 hd₃)
    have hd₄_k : d₄ = k * d₃ ^ 2 := by dsimp [k]; field_simp [hd₃]
    have hkd₃ : 4 * k * (k + 1) * d₃ = 1 := by
      have hid : d₃ ^ 3 * (1 - 4 * k * (k + 1) * d₃) = d₃ ^ 3 - 4 * d₄ * d₃ ^ 2 - 4 * d₄ ^ 2 := by
        rw [hd₄_k]
        ring
      have hmul : d₃ ^ 3 * (1 - 4 * k * (k + 1) * d₃) = 0 := by rw [hid, hlin]
      have h1 : 1 - 4 * k * (k + 1) * d₃ = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hd₃)
      linarith
    have hk1 : k + 1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_mul] at hkd₃
      norm_num at hkd₃
    have hd₃_k : d₃ = 1 / (4 * k * (k + 1)) := by field_simp [hk0, hk1]; linarith
    have hd₄_k2 : d₄ = 1 / (16 * k * (k + 1) ^ 2) := by
      rw [hd₄_k, hd₃_k]; field_simp [hk0, hk1]; ring
    have hd₂_k : d₂ = (2 * k ^ 2 + 3 * k + 4) / (8 * k * (k + 1) ^ 2) := by
      have hmul := hF₃_norm
      dsimp [F₃_norm] at hmul
      rw [hd₃_k, hd₄_k2] at hmul
      field_simp [hk0, hk1] at hmul ⊢
      linarith
    have hk_eq1 : k = 1 := by
      have hF2k : F₂_norm = (k - 1) / (64 * k ^ 3 * (k + 1) ^ 3) := by
        dsimp [F₂_norm]
        rw [hd₃_k, hd₄_k2, hd₂_k]
        field_simp [hk0, hk1]
        ring
      have hdiv0 : (k - 1) / (64 * k ^ 3 * (k + 1) ^ 3) = 0 := by rw [← hF2k, hF₂_norm]
      have hden : 64 * k ^ 3 * (k + 1) ^ 3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hk0)) (pow_ne_zero 3 hk1)
      have hk_sub : k - 1 = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hden
      linarith
    have hd₃_val : d₃ = 1 / 8 := by rw [hd₃_k, hk_eq1]; norm_num
    have hd₄_val : d₄ = 1 / 64 := by rw [hd₄_k2, hk_eq1]; norm_num
    have hd₂_val : d₂ = 9 / 32 := by rw [hd₂_k, hk_eq1]; norm_num
    have hc₂_val : c₂ = 1 / 8 := by
      have hF0_id : F₀ = (1 / 64 : ℚ) * B ^ 12 * (1 - 512 * c₂ ^ 3) := by
        dsimp [F₀]
        rw [ha₂_d, ha₀_d, hb₄_d, hb₃_d, hb₂_d, hb₀_d, hd₃_val, hd₄_val, hd₂_val]
        ring
      rw [hF0_id] at hF₀
      have h1 : 1 - 512 * c₂ ^ 3 = 0 :=
        (mul_eq_zero.mp hF₀).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 12 hB0))
      exact rat_cube_inj (by linear_combination -h1 / 512)
    set u : ℚ := B / 2
    have hu : u ≠ 0 := div_ne_zero hB0 (by norm_num)
    have hB_u : B = 2 * u := by dsimp [u]; ring
    have ha₂_u : a₂ = 2 * u ^ 2 := by rw [ha₂_d, hc₂_val, hB_u]; ring
    have ha₀_u : a₀ = 3 / 8 := by rw [ha₀_d, hc₂_val]; norm_num
    have hb₄_u : b₄ = 4 * u ^ 4 := by rw [hb₄_d, hd₄_val, hB_u]; ring
    have hb₃_u : b₃ = 4 * u ^ 3 := by rw [hb₃_d, hd₃_val, hB_u]; ring
    have hb₂_u : b₂ = 9 / 2 * u ^ 2 := by rw [hb₂_d, hd₂_val, hB_u]; ring
    have hb₁_u : b₁ = 11 / 4 * u := by rw [hb₁_d, hd₃_val, hB_u]; ring
    have hb₀_u : b₀ = 77 / 64 := by rw [hb₀_d, hd₄_val, hd₂_val]; norm_num
    refine (affineEquivSol_iff _ _ _ _).mpr ⟨2 * u, 1 / 2, mul_ne_zero (by norm_num) hu, ?_, ?_⟩
    · rw [hf_eq, ha₂_u, ha₀_u]
      exact affineSub_cubicSol24_fst u
    · rw [hg_eq, hb₄_u, hb₃_u, hb₂_u, hb₁_u, hb₀_u]
      exact affineSub_cubicSol24_snd u

/-- Classification of primitive cubic congruence solutions of degrees `(2, 4)`: every primitive
solution `(f, g)` with `f.natDegree = 2` and `g.natDegree = 4` is affine equivalent to
`cubicSol24`. -/
theorem cubic_deg_two_four_classification {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hf : f.natDegree = 2) (hg : g.natDegree = 4) (hprim : IsPrimitivePair f g) :
    AffineEquivSol f g cubicSol24.1 cubicSol24.2 := by
  obtain ⟨v, hv⟩ := exists_affine_shift_isDepressed f
  set f₁ := affineSub 1 v f
  set g₁ := affineSub 1 v g
  have h1 : (1 : ℚ) ≠ 0 := one_ne_zero
  have heq : AffineEquivSol f₁ g₁ f g := (affineEquivSol_iff _ _ _ _).mpr ⟨1, v, h1, rfl, rfl⟩
  have hdeg1 : f₁.natDegree = 2 := by simpa [f₁, affineSub_natDegree h1] using hf
  have hdeg2 : g₁.natDegree = 4 := by simpa [g₁, affineSub_natDegree h1] using hg
  have h24 : AffineEquivSol f₁ g₁ cubicSol24.1 cubicSol24.2 :=
    cubic_deg_two_four_depressed (hsol.affineSub 1 v h1) hv hdeg1 hdeg2 (hprim.affineSub 1 v h1)
  exact heq.symm.trans h24

/-- Non-trivial cubic congruence classification for $\deg f = 2$ and $\deg g = 4$. -/
theorem cubic_deg_two_four_nonTrivial_classification {f g : ℚ[X]} (hsol : IsNonTrivialCubicSol f g)
    (hf : f.natDegree = 2) (hg : g.natDegree = 4) :
    AffineEquivSol f g cubicSol24.1 cubicSol24.2 :=
  cubic_deg_two_four_classification hsol.isCubicCongSol hf hg hsol.isPrimitivePair

/-! ## Section 2.5: The Case $\deg f = 2, \deg g = 5$ -/

/-- Canonical primitive cubic congruence solution of degrees `(2, 5)`:
$f(t) = -t^2 + t - 1$ and $g(t) = t(t^4 - 2t^3 + 4t^2 - 3t + 3)$. -/
@[expose] noncomputable def cubicSol25 : ℚ[X] × ℚ[X] :=
  (-X ^ 2 + X - 1, X * (X ^ 4 - 2 * X ^ 3 + 4 * X ^ 2 - 3 * X + 3))

lemma cubicSol25_def :
    cubicSol25 = (-X ^ 2 + X - 1, X * (X ^ 4 - 2 * X ^ 3 + 4 * X ^ 2 - 3 * X + 3)) :=
  rfl

lemma cubicSol25_fst : cubicSol25.1 = -X ^ 2 + X - 1 := rfl

lemma cubicSol25_snd :
    cubicSol25.2 = X * (X ^ 4 - 2 * X ^ 3 + 4 * X ^ 2 - 3 * X + 3) := rfl

theorem natDegree_cubicSol25_fst : cubicSol25.1.natDegree = 2 := by
  have heq : cubicSol25.1 = -X ^ 2 + (C (1 : ℚ) * X + C (-1)) := by
    rw [cubicSol25_fst, map_neg C, map_one C]
    ring
  have hlt : (C (1 : ℚ) * X + C (-1)).natDegree < (-X ^ 2 : ℚ[X]).natDegree := by
    rw [natDegree_neg, natDegree_X_pow]
    exact (natDegree_poly1_le 1 (-1)).trans_lt (by decide)
  rw [heq, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_neg, natDegree_X_pow]

theorem natDegree_cubicSol25_snd : cubicSol25.2.natDegree = 5 := by
  rw [cubicSol25_snd]
  have hq_ne : (X ^ 4 - 2 * X ^ 3 + 4 * X ^ 2 - 3 * X + 3 : ℚ[X]) ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    norm_num at this
  rw [natDegree_mul X_ne_zero hq_ne, natDegree_X]
  have heq :
      (X ^ 4 - 2 * X ^ 3 + 4 * X ^ 2 - 3 * X + 3 : ℚ[X]) =
        X ^ 4 + (C (-2 : ℚ) * X ^ 3 + C 4 * X ^ 2 + C (-3) * X + C 3) := by
    simp only [map_neg, map_ofNat]
    ring
  have hlt :
      (C (-2 : ℚ) * X ^ 3 + C 4 * X ^ 2 + C (-3) * X + C 3).natDegree <
        (X ^ 4 : ℚ[X]).natDegree := by
    rw [natDegree_X_pow]
    exact (natDegree_poly3_le (-2) 4 (-3) 3).trans_lt (by decide)
  have hq_deg : (X ^ 4 - 2 * X ^ 3 + 4 * X ^ 2 - 3 * X + 3 : ℚ[X]).natDegree = 4 := by
    rw [heq, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  rw [hq_deg]

private lemma cubicSol25_mul_lambda_eq :
    cubicSol25.1 * cubicSol25.2 *
        (-X ^ 8 + 3 * X ^ 7 - 8 * X ^ 6 + 11 * X ^ 5 - 15 * X ^ 4 + 10 * X ^ 3 - 8 * X ^ 2 - 1) =
      cubicSol25.1 ^ 3 + cubicSol25.2 ^ 3 + 1 := by
  rw [cubicSol25_fst, cubicSol25_snd]
  ring

/-- Verification that `cubicSol25` is a cubic congruence solution. -/
theorem isCubicCongSol_cubicSol25 : IsCubicCongSol cubicSol25.1 cubicSol25.2 := by
  refine (isCubicCongSol_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · intro h0
    have hev := congrArg (eval 0) h0
    rw [cubicSol25_fst] at hev
    norm_num at hev
  · intro h0
    have hev := congrArg (eval 1) h0
    rw [cubicSol25_snd] at hev
    norm_num at hev
  · exact ⟨-X ^ 8 + 3 * X ^ 7 - 8 * X ^ 6 + 11 * X ^ 5 - 15 * X ^ 4 + 10 * X ^ 3 - 8 * X ^ 2 - 1,
      cubicSol25_mul_lambda_eq.symm⟩

/-- Explicit $\lambda$ polynomial for `cubicSol25`. -/
theorem cubicLambda_cubicSol25 :
    cubicLambda cubicSol25.1 cubicSol25.2 =
      -X ^ 8 + 3 * X ^ 7 - 8 * X ^ 6 + 11 * X ^ 5 - 15 * X ^ 4 + 10 * X ^ 3 - 8 * X ^ 2 - 1 := by
  have hne : cubicSol25.1 * cubicSol25.2 ≠ 0 :=
    mul_ne_zero isCubicCongSol_cubicSol25.ne_zero_left isCubicCongSol_cubicSol25.ne_zero_right
  apply mul_left_cancel₀ hne
  rw [mul_cubicLambda_eq isCubicCongSol_cubicSol25, cubicSol25_mul_lambda_eq]

/-- Primitivity of `cubicSol25`, since $\gcd(2, 5) = 1$. -/
theorem isPrimitivePair_cubicSol25 : IsPrimitivePair cubicSol25.1 cubicSol25.2 :=
  isPrimitivePair_of_coprime_natDegree
    (by rw [natDegree_cubicSol25_fst, natDegree_cubicSol25_snd]; decide)

private lemma affineSub_cubicSol25_fst (w : ℚ) :
    C (-w ^ 2) * X ^ 2 + C (-3 / 4) = affineSub w (1 / 2) cubicSol25.1 := by
  set p : ℚ[X] := C w * X + C (1 / 2)
  have hp2 : 2 * p = 2 * C w * X + 1 := two_mul_affine_half w
  apply mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (4 : ℚ) ≠ 0))
  have hc4 : (C (4 : ℚ)) = 4 := map_ofNat C 4
  have hc4f0 : C (4 : ℚ) * C (-3 / 4 : ℚ) = -3 := by rw [← C_mul]; norm_num; rw [map_ofNat C]
  have hc4w2 : C (4 : ℚ) * C (-w ^ 2) = -4 * C w ^ 2 := by
    rw [← C_mul, show (4 : ℚ) * (-w ^ 2) = -(4 * w ^ 2) by ring,
      map_neg C, map_mul C, map_ofNat C, map_pow C]
    ring
  rw [cubicSol25_fst]
  simp only [affineSub_sub, affineSub_add, affineSub_neg, affineSub_pow, affineSub_X,
    affineSub_one]
  calc
    C (4 : ℚ) * (C (-w ^ 2) * X ^ 2 + C (-3 / 4))
        = (C (4 : ℚ) * C (-w ^ 2)) * X ^ 2 + C (4 : ℚ) * C (-3 / 4) := by ring
    _ = -4 * C w ^ 2 * X ^ 2 - 3 := by rw [hc4w2, hc4f0]; ring
    _ = -(2 * C w * X + 1) ^ 2 + 2 * (2 * C w * X + 1) - 4 := by ring
    _ = -(2 * p) ^ 2 + 2 * (2 * p) - 4 := by rw [← hp2]
    _ = C (4 : ℚ) * (-p ^ 2 + p - 1) := by rw [hc4]; ring

private lemma affineSub_cubicSol25_snd (w : ℚ) :
    C (w ^ 5) * X ^ 5 + C (1 / 2 * w ^ 4) * X ^ 4 + C (5 / 2 * w ^ 3) * X ^ 3 +
        C (5 / 4 * w ^ 2) * X ^ 2 + C (37 / 16 * w) * X + C (37 / 32) =
      affineSub w (1 / 2) cubicSol25.2 := by
  set p : ℚ[X] := C w * X + C (1 / 2)
  have hp2 : 2 * p = 2 * C w * X + 1 := two_mul_affine_half w
  apply mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (32 : ℚ) ≠ 0))
  have hc32 : (C (32 : ℚ)) = 32 := map_ofNat C 32
  have hb5 : C (32 : ℚ) * C (w ^ 5) = 32 * C w ^ 5 := by rw [map_pow C, hc32]
  have hb4 : C (32 : ℚ) * C (1 / 2 * w ^ 4) = 16 * C w ^ 4 := by
    rw [← C_mul, show (32 : ℚ) * (1 / 2 * w ^ 4) = 16 * w ^ 4 by ring,
      map_mul C, map_pow C, map_ofNat C]
  have hb3 : C (32 : ℚ) * C (5 / 2 * w ^ 3) = 80 * C w ^ 3 := by
    rw [← C_mul, show (32 : ℚ) * (5 / 2 * w ^ 3) = 80 * w ^ 3 by ring,
      map_mul C, map_pow C, map_ofNat C]
  have hb2 : C (32 : ℚ) * C (5 / 4 * w ^ 2) = 40 * C w ^ 2 := by
    rw [← C_mul, show (32 : ℚ) * (5 / 4 * w ^ 2) = 40 * w ^ 2 by ring,
      map_mul C, map_pow C, map_ofNat C]
  have hb1 : C (32 : ℚ) * C (37 / 16 * w) = 74 * C w := by
    rw [← C_mul, show (32 : ℚ) * (37 / 16 * w) = 74 * w by ring, map_mul C, map_ofNat C]
  have hb0 : C (32 : ℚ) * C (37 / 32 : ℚ) = 37 := by
    rw [← C_mul]; norm_num; exact map_ofNat C 37
  rw [cubicSol25_snd]
  simp only [affineSub_mul, affineSub_add, affineSub_sub, affineSub_pow, affineSub_X,
    affineSub_ofNat]
  calc
    C (32 : ℚ) * (C (w ^ 5) * X ^ 5 + C (1 / 2 * w ^ 4) * X ^ 4 + C (5 / 2 * w ^ 3) * X ^ 3 +
          C (5 / 4 * w ^ 2) * X ^ 2 + C (37 / 16 * w) * X + C (37 / 32))
        = (C (32 : ℚ) * C (w ^ 5)) * X ^ 5 + (C (32 : ℚ) * C (1 / 2 * w ^ 4)) * X ^ 4 +
            (C (32 : ℚ) * C (5 / 2 * w ^ 3)) * X ^ 3 + (C (32 : ℚ) * C (5 / 4 * w ^ 2)) * X ^ 2 +
            (C (32 : ℚ) * C (37 / 16 * w)) * X + C (32 : ℚ) * C (37 / 32) := by ring
    _ = 32 * C w ^ 5 * X ^ 5 + 16 * C w ^ 4 * X ^ 4 + 80 * C w ^ 3 * X ^ 3 +
          40 * C w ^ 2 * X ^ 2 + 74 * C w * X + 37 := by rw [hb5, hb4, hb3, hb2, hb1, hb0]
    _ = (2 * C w * X + 1) * ((2 * C w * X + 1) ^ 4 - 4 * (2 * C w * X + 1) ^ 3 +
          16 * (2 * C w * X + 1) ^ 2 - 24 * (2 * C w * X + 1) + 48) := by ring
    _ = (2 * p) * ((2 * p) ^ 4 - 4 * (2 * p) ^ 3 + 16 * (2 * p) ^ 2 - 24 * (2 * p) + 48) := by
      rw [← hp2]
    _ = C (32 : ℚ) * (p * (p ^ 4 - 2 * p ^ 3 + 4 * p ^ 2 - 3 * p + 3)) := by rw [hc32]; ring

private lemma cubic_deg_two_five_depressed {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hdep : IsDepressed f) (hf : f.natDegree = 2) (hg : g.natDegree = 5) :
    AffineEquivSol f g cubicSol25.1 cubicSol25.2 := by
  set a₂ : ℚ := f.coeff 2
  set a₀ : ℚ := f.coeff 0
  set b₅ : ℚ := g.coeff 5
  set b₄ : ℚ := g.coeff 4
  set b₃ : ℚ := g.coeff 3
  set b₂ : ℚ := g.coeff 2
  set b₁ : ℚ := g.coeff 1
  set b₀ : ℚ := g.coeff 0
  have hf_eq : f = C a₂ * X ^ 2 + C a₀ := eq_quad_depressed_of_natDegree_two hf hdep
  have hg_eq :
      g = C b₅ * X ^ 5 + C b₄ * X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ :=
    eq_quintic_of_natDegree_five hg
  have ha₂ : a₂ ≠ 0 := by
    dsimp [a₂]
    rw [← hf]
    exact leadingCoeff_ne_zero.mpr hsol.ne_zero_left
  have hb₅ : b₅ ≠ 0 := by
    dsimp [b₅]
    rw [← hg]
    exact leadingCoeff_ne_zero.mpr hsol.ne_zero_right
  set r : ℚ := a₀ / a₂
  set A : ℚ := b₄ * r ^ 2 - b₂ * r + b₀
  set B : ℚ := b₅ * r ^ 2 - b₃ * r + b₁
  have hg_mod :
      g =
        (X ^ 2 + C r) * (C b₅ * X ^ 3 + C b₄ * X ^ 2 + C (b₃ - b₅ * r) * X + C (b₂ - b₄ * r)) +
          (C B * X + C A) := by
    rw [hg_eq]
    dsimp [A, B]
    simp only [C_add, C_sub, C_mul, C_pow]
    ring
  obtain ⟨hA_eq, hB_eq⟩ := cubic_mod_quad_depressed ha₂ hg_mod (hf_eq ▸ hsol.dvd_right_cube_add_one)
  set F₄ : ℚ := a₂ ^ 2 * (a₂ * b₄ ^ 2 + 3 * a₀ * b₅ ^ 2 - a₂ * b₅ * b₃)
  set F₃ : ℚ := a₂ ^ 3 * (b₄ * b₃ - b₅ * b₂)
  set F₂ : ℚ := a₂ * (a₂ ^ 2 * (b₄ * b₂ - b₅ * b₁) + 3 * a₀ ^ 2 * b₅ ^ 2)
  set F₁ : ℚ := a₂ ^ 3 * (b₄ * b₁ - b₅ * b₀)
  set F₀ : ℚ := a₂ ^ 3 * b₄ * b₀ + a₀ ^ 3 * b₅ ^ 2 + b₅ ^ 2
  set qf : ℚ[X] := C (a₂ ^ 3 * b₅) * X + C (-a₂ ^ 3 * b₄)
  set rf : ℚ[X] := C F₄ * X ^ 4 + C F₃ * X ^ 3 + C F₂ * X ^ 2 + C F₁ * X + C F₀
  have hfg_id : C (b₅ ^ 2) * (f ^ 3 + 1) - g * qf = rf := by
    rw [hf_eq, hg_eq]
    dsimp [qf, rf, F₄, F₃, F₂, F₁, F₀]
    simp only [C_add, C_sub, C_neg, C_mul, C_pow, C_ofNat]
    ring
  have hgdvd_rf : g ∣ rf := by
    rw [← hfg_id]
    exact dvd_sub (dvd_mul_of_dvd_right hsol.dvd_left_cube_add_one _) (dvd_mul_right g qf)
  have hrf_lt : rf.natDegree < g.natDegree := by
    rw [hg]
    exact (natDegree_poly4_le F₄ F₃ F₂ F₁ F₀).trans_lt (by decide)
  have hrf0 : rf = 0 := eq_zero_of_dvd_of_natDegree_lt hgdvd_rf hrf_lt
  have hF₁ : F₁ = 0 := by
    have hc := congrArg (fun p : ℚ[X] => p.coeff 1) hrf0
    simpa [rf, coeff_X] using hc
  have hF₂ : F₂ = 0 := by
    have hc := congrArg (fun p : ℚ[X] => p.coeff 2) hrf0
    simpa [rf, coeff_X] using hc
  have hF₃ : F₃ = 0 := by
    have hc := congrArg (fun p : ℚ[X] => p.coeff 3) hrf0
    simpa [rf, coeff_X] using hc
  have hF₄ : F₄ = 0 := by
    have hc := congrArg (fun p : ℚ[X] => p.coeff 4) hrf0
    simpa [rf, coeff_X] using hc
  have hb₄ : b₄ ≠ 0 := by
    intro hb40
    have hb0_eq : b₀ = 0 := by
      dsimp [F₁] at hF₁
      rw [hb40, zero_mul, zero_sub] at hF₁
      have h0 : b₅ * b₀ = 0 := by
        have := (mul_eq_zero.mp hF₁).resolve_left (pow_ne_zero 3 ha₂)
        linarith
      exact (mul_eq_zero.mp h0).resolve_left hb₅
    have hb2_eq : b₂ = 0 := by
      dsimp [F₃] at hF₃
      rw [hb40, zero_mul, zero_sub] at hF₃
      have h0 : b₅ * b₂ = 0 := by
        have := (mul_eq_zero.mp hF₃).resolve_left (pow_ne_zero 3 ha₂)
        linarith
      exact (mul_eq_zero.mp h0).resolve_left hb₅
    have hA0 : A = 0 := by dsimp [A]; rw [hb40, hb2_eq, hb0_eq]; ring
    rw [hA0] at hA_eq
    norm_num at hA_eq
  have hb₁_eq : b₁ = b₀ * b₅ / b₄ := by
    dsimp [F₁] at hF₁
    have h0 : b₄ * b₁ - b₅ * b₀ = 0 := (mul_eq_zero.mp hF₁).resolve_left (pow_ne_zero 3 ha₂)
    field_simp [hb₄]
    linarith
  have hb₃_eq : b₃ = b₂ * b₅ / b₄ := by
    dsimp [F₃] at hF₃
    have h0 : b₄ * b₃ - b₅ * b₂ = 0 := (mul_eq_zero.mp hF₃).resolve_left (pow_ne_zero 3 ha₂)
    field_simp [hb₄]
    linarith
  set Q : ℚ := r ^ 2 - (b₂ / b₄) * r + (b₀ / b₄)
  have hAQ : A = b₄ * Q := by
    dsimp [A, Q]
    field_simp [ha₂, hb₄]
  have hBQ : B = b₅ * Q := by
    dsimp [B, Q]
    rw [hb₁_eq, hb₃_eq]
    field_simp [ha₂, hb₄]
  have hQ0 : Q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hAQ
    rw [hAQ] at hA_eq
    norm_num at hA_eq
  have hB0 : B ≠ 0 := by
    rw [hBQ]
    exact mul_ne_zero hb₅ hQ0
  obtain ⟨hA_val, hB2r⟩ := solve_cubic_mod_AB hB0 hA_eq hB_eq
  have hQ_val : Q = 1 / (2 * b₄) := by
    rw [hA_val] at hAQ
    field_simp [hb₄]
    linarith
  have hr_val : r = 3 * b₄ ^ 2 / b₅ ^ 2 := by
    have hid : b₅ ^ 2 * r - 3 * b₄ ^ 2 = 4 * b₄ ^ 2 * (B ^ 2 * r - 3 / 4) := by
      rw [hBQ, hQ_val]
      field_simp [hb₄]
      ring
    rw [hB2r, sub_self, mul_zero] at hid
    field_simp [hb₅]
    linarith
  have hg_fac : g = (C b₅ * X + C b₄) * (X ^ 4 + C (b₂ / b₄) * X ^ 2 + C (b₀ / b₄)) := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hb₄)
    have hc41 : C b₄ * C b₁ = C (b₀ * b₅) := by
      rw [← C_mul, hb₁_eq, mul_div_cancel₀ _ hb₄]
    have hc43 : C b₄ * C b₃ = C (b₂ * b₅) := by
      rw [← C_mul, hb₃_eq, mul_div_cancel₀ _ hb₄]
    have hc42 : C b₄ * C (b₂ / b₄) = C b₂ := by
      rw [← C_mul, mul_div_cancel₀ _ hb₄]
    have hc40 : C b₄ * C (b₀ / b₄) = C b₀ := by
      rw [← C_mul, mul_div_cancel₀ _ hb₄]
    calc
      C b₄ * g =
          C b₄ * C b₅ * X ^ 5 + C b₄ ^ 2 * X ^ 4 + (C b₄ * C b₃) * X ^ 3 +
            C b₄ * C b₂ * X ^ 2 + (C b₄ * C b₁) * X + C b₄ * C b₀ := by
        rw [hg_eq]
        ring
      _ = C b₄ * C b₅ * X ^ 5 + C b₄ ^ 2 * X ^ 4 + C (b₂ * b₅) * X ^ 3 +
            C b₄ * C b₂ * X ^ 2 + C (b₀ * b₅) * X + C b₄ * C b₀ := by
        rw [hc43, hc41]
      _ = (C b₅ * X + C b₄) *
            (C b₄ * X ^ 4 + (C b₄ * C (b₂ / b₄)) * X ^ 2 + (C b₄ * C (b₀ / b₄))) := by
        rw [hc42, hc40, C_mul, C_mul]
        ring
      _ = C b₄ * ((C b₅ * X + C b₄) * (X ^ 4 + C (b₂ / b₄) * X ^ 2 + C (b₀ / b₄))) := by
        ring
  have hf_root : f.eval (-b₄ / b₅) = -1 := by
    have hgev : g.eval (-b₄ / b₅) = 0 := by
      rw [hg_fac]
      simp only [eval_mul, eval_add, eval_C, eval_X]
      have hz : b₅ * (-b₄ / b₅) + b₄ = 0 := by field_simp [hb₅]; ring
      rw [hz, zero_mul]
    rcases hsol.dvd_left_cube_add_one with ⟨q, hq⟩
    have hev := congrArg (eval (-b₄ / b₅)) hq
    simp only [eval_add, eval_pow, eval_one, eval_mul, hgev, zero_mul] at hev
    exact rat_cube_inj (by linear_combination hev)
  have ha₂_val : a₂ = -b₅ ^ 2 / (4 * b₄ ^ 2) := by
    have hev : f.eval (-b₄ / b₅) = a₂ * (b₄ ^ 2 / b₅ ^ 2 + r) := by
      rw [hf_eq]
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      dsimp [r]
      field_simp [ha₂, hb₅]
    rw [hf_root, hr_val] at hev
    field_simp [hb₄, hb₅] at hev ⊢
    linarith
  have ha₀_val : a₀ = -3 / 4 := by
    have h0 : a₀ = a₂ * r := by dsimp [r]; field_simp [ha₂]
    rw [h0, ha₂_val, hr_val]
    field_simp [hb₄, hb₅]
  have hb₂_val : b₂ = 10 * b₄ ^ 3 / b₅ ^ 2 := by
    dsimp [F₄] at hF₄
    have h0 : a₂ * b₄ ^ 2 + 3 * a₀ * b₅ ^ 2 - a₂ * b₅ * b₃ = 0 :=
      (mul_eq_zero.mp hF₄).resolve_left (pow_ne_zero 2 ha₂)
    have hid :
        a₂ * b₄ ^ 2 + 3 * a₀ * b₅ ^ 2 - a₂ * b₅ * b₃ =
          b₅ ^ 2 / (4 * b₄ ^ 3) * (b₅ ^ 2 * b₂ - 10 * b₄ ^ 3) := by
      rw [ha₂_val, ha₀_val, hb₃_eq]
      field_simp [hb₄, hb₅]
      ring
    rw [hid] at h0
    have hnz : b₅ ^ 2 / (4 * b₄ ^ 3) ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 hb₅) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hb₄))
    have hlin : b₅ ^ 2 * b₂ - 10 * b₄ ^ 3 = 0 := (mul_eq_zero.mp h0).resolve_left hnz
    field_simp [hb₅]
    linarith
  have hb₃_val : b₃ = 10 * b₄ ^ 2 / b₅ := by
    rw [hb₃_eq, hb₂_val]
    field_simp [hb₄, hb₅]
  have hb₀_val : b₀ = 1 / 2 + 21 * b₄ ^ 5 / b₅ ^ 4 := by
    have hq := hQ_val
    dsimp [Q] at hq
    rw [hr_val, hb₂_val] at hq
    field_simp [hb₄, hb₅] at hq ⊢
    linarith
  have hb₁_val : b₁ = b₅ / (2 * b₄) + 21 * b₄ ^ 4 / b₅ ^ 3 := by
    rw [hb₁_eq, hb₀_val]
    field_simp [hb₄, hb₅]
  have hb_rel : b₅ ^ 4 = 32 * b₄ ^ 5 := by
    dsimp [F₂] at hF₂
    have h0 : a₂ ^ 2 * (b₄ * b₂ - b₅ * b₁) + 3 * a₀ ^ 2 * b₅ ^ 2 = 0 :=
      (mul_eq_zero.mp hF₂).resolve_left ha₂
    have hid :
        a₂ ^ 2 * (b₄ * b₂ - b₅ * b₁) + 3 * a₀ ^ 2 * b₅ ^ 2 =
          b₅ ^ 2 / (32 * b₄ ^ 5) * (32 * b₄ ^ 5 - b₅ ^ 4) := by
      rw [ha₂_val, ha₀_val, hb₂_val, hb₁_val]
      field_simp [hb₄, hb₅]
      ring
    rw [hid] at h0
    have hnz : b₅ ^ 2 / (32 * b₄ ^ 5) ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 hb₅) (mul_ne_zero (by norm_num) (pow_ne_zero 5 hb₄))
    have hlin : 32 * b₄ ^ 5 - b₅ ^ 4 = 0 := (mul_eq_zero.mp h0).resolve_left hnz
    linarith
  set w : ℚ := b₅ / (2 * b₄)
  have hw : w ≠ 0 := div_ne_zero hb₅ (mul_ne_zero (by norm_num) hb₄)
  have hw4 : w ^ 4 = 2 * b₄ := by
    dsimp [w]
    field_simp [hb₄]
    linarith
  have hb₄_w : b₄ = 1 / 2 * w ^ 4 := by linarith
  have hb₅_w : b₅ = w ^ 5 := by
    have : b₅ = 2 * b₄ * w := by dsimp [w]; field_simp [hb₄]
    rw [this, hb₄_w]
    ring
  have ha₂_w : a₂ = -w ^ 2 := by rw [ha₂_val, hb₄_w, hb₅_w]; field_simp [hw]; ring
  have hb₃_w : b₃ = 5 / 2 * w ^ 3 := by rw [hb₃_val, hb₄_w, hb₅_w]; field_simp [hw]; ring
  have hb₂_w : b₂ = 5 / 4 * w ^ 2 := by rw [hb₂_val, hb₄_w, hb₅_w]; field_simp [hw]; ring
  have hb₀_w : b₀ = 37 / 32 := by rw [hb₀_val, hb₄_w, hb₅_w]; field_simp [hw]; ring
  have hb₁_w : b₁ = 37 / 16 * w := by rw [hb₁_val, hb₄_w, hb₅_w]; field_simp [hw]; ring
  refine (affineEquivSol_iff _ _ _ _).mpr ⟨w, 1 / 2, hw, ?_, ?_⟩
  · rw [hf_eq, ha₂_w, ha₀_val]
    exact affineSub_cubicSol25_fst w
  · rw [hg_eq, hb₅_w, hb₄_w, hb₃_w, hb₂_w, hb₁_w, hb₀_w]
    exact affineSub_cubicSol25_snd w

/-- Classification of cubic congruence solutions of degrees `(2, 5)`: every cubic congruence
solution `(f, g)` with `f.natDegree = 2` and `g.natDegree = 5` is affine equivalent to
`cubicSol25`. -/
theorem cubic_deg_two_five_classification {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hf : f.natDegree = 2) (hg : g.natDegree = 5) :
    AffineEquivSol f g cubicSol25.1 cubicSol25.2 := by
  obtain ⟨v, hv⟩ := exists_affine_shift_isDepressed f
  set f₁ := affineSub 1 v f
  set g₁ := affineSub 1 v g
  have h1 : (1 : ℚ) ≠ 0 := one_ne_zero
  have heq : AffineEquivSol f₁ g₁ f g := (affineEquivSol_iff _ _ _ _).mpr ⟨1, v, h1, rfl, rfl⟩
  have hdeg1 : f₁.natDegree = 2 := by simpa [f₁, affineSub_natDegree h1] using hf
  have hdeg2 : g₁.natDegree = 5 := by simpa [g₁, affineSub_natDegree h1] using hg
  have h25 : AffineEquivSol f₁ g₁ cubicSol25.1 cubicSol25.2 :=
    cubic_deg_two_five_depressed (hsol.affineSub 1 v h1) hv hdeg1 hdeg2
  exact heq.symm.trans h25

/-- Non-trivial cubic congruence classification for $\deg f = 2$ and $\deg g = 5$. -/
theorem cubic_deg_two_five_nonTrivial_classification {f g : ℚ[X]} (hsol : IsNonTrivialCubicSol f g)
    (hf : f.natDegree = 2) (hg : g.natDegree = 5) :
    AffineEquivSol f g cubicSol25.1 cubicSol25.2 :=
  cubic_deg_two_five_classification hsol.isCubicCongSol hf hg

/-! ## Section 2.6: The Case $\deg f = 2, \deg g = 6$ -/

/-- Classification of cubic congruence solutions of degrees `(2, 6)`: any solution `(f, g)` with
`f.natDegree = 2` and `g.natDegree = 6` satisfies $g = -f^3 - 1$. -/
theorem cubic_deg_two_six_classification {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hf : f.natDegree = 2) (hg : g.natDegree = 6) : g = -f ^ 3 - 1 := by
  rcases hsol.dvd_left_cube_add_one with ⟨q, hq⟩
  have hf3_deg : (f ^ 3 + 1).natDegree = 6 := by
    have hlt : (1 : ℚ[X]).natDegree < (f ^ 3).natDegree := by
      rw [natDegree_one, natDegree_pow, hf]
      decide
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_pow, hf]
  have hf3_ne : f ^ 3 + 1 ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hf3_deg
    omega
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hf3_ne hq
  have hq_deg : q.natDegree = 0 := by
    have hdeg := congrArg natDegree hq
    rw [hf3_deg, natDegree_mul hsol.ne_zero_right hq_ne, hg] at hdeg
    omega
  obtain ⟨c, hqc⟩ := natDegree_eq_zero.mp hq_deg
  rw [← hqc] at hq
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, map_zero C, mul_zero] at hq
    exact hf3_ne hq
  have hid : C (c ^ 3) * (g ^ 3 + 1) = f ^ 3 * (f ^ 6 + 3 * f ^ 3 + 3) + C (1 + c ^ 3) := by
    have hg3 : C c ^ 3 * g ^ 3 = (f ^ 3 + 1) ^ 3 := by
      rw [← mul_pow, mul_comm (C c) g, ← hq]
    calc
      C (c ^ 3) * (g ^ 3 + 1) = C c ^ 3 * g ^ 3 + C (c ^ 3) := by rw [C_pow]; ring
      _ = (f ^ 3 + 1) ^ 3 + C (c ^ 3) := by rw [hg3]
      _ = f ^ 3 * (f ^ 6 + 3 * f ^ 3 + 3) + (1 + C (c ^ 3)) := by ring
      _ = f ^ 3 * (f ^ 6 + 3 * f ^ 3 + 3) + C (1 + c ^ 3) := by rw [C_add, map_one C]
  have hfdvd : f ∣ C (1 + c ^ 3) := by
    have : C (1 + c ^ 3) = C (c ^ 3) * (g ^ 3 + 1) - f * (f ^ 2 * (f ^ 6 + 3 * f ^ 3 + 3)) := by
      linear_combination -hid
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right hsol.dvd_right_cube_add_one _) (dvd_mul_right f _)
  have hC0 : C (1 + c ^ 3) = 0 :=
    eq_zero_of_dvd_of_natDegree_lt hfdvd (by rw [natDegree_C, hf]; decide)
  have hc3 : c ^ 3 = (-1) ^ 3 := by
    have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) hC0
    simp only [coeff_C_zero, coeff_zero] at h0
    linear_combination h0
  have hc_neg : c = -1 := rat_cube_inj hc3
  rw [hc_neg, C_neg, map_one C, mul_neg, mul_one] at hq
  linear_combination hq

/-- Every cubic congruence solution of degrees `(2, 6)` is imprimitive. -/
theorem not_isPrimitivePair_of_deg_two_six {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hf : f.natDegree = 2) (hg : g.natDegree = 6) : ¬ IsPrimitivePair f g := by
  have hg_eq : g = -f ^ 3 - 1 := cubic_deg_two_six_classification hsol hf hg
  rw [isPrimitivePair_iff, not_not]
  refine ⟨X, -X ^ 3 - 1, f, by omega, (X_comp).symm, ?_⟩
  rw [hg_eq]
  simp only [sub_comp, neg_comp, pow_comp, X_comp, one_comp]

/-! ## Section 2.7: Infinite Recursive Sequence of Co-Prime Solutions -/

/-- One step of the recursive transformation $(f, g) \mapsto (g, (g^3 + 1)/f)$. -/
@[expose] noncomputable def cubicSeqStep (p : ℚ[X] × ℚ[X]) : ℚ[X] × ℚ[X] :=
  (p.2, (p.2 ^ 3 + 1) / p.1)

lemma cubicSeqStep_def (p : ℚ[X] × ℚ[X]) :
    cubicSeqStep p = (p.2, (p.2 ^ 3 + 1) / p.1) :=
  rfl

/-- Infinite sequence of cubic congruence pairs $(f_n, g_n)$ generated by iterating
`cubicSeqStep` starting from `(f, g)`. -/
@[expose] noncomputable def cubicSeq (f g : ℚ[X]) (n : ℕ) : ℚ[X] × ℚ[X] :=
  Nat.iterate cubicSeqStep n (f, g)

lemma cubicSeq_def (f g : ℚ[X]) (n : ℕ) :
    cubicSeq f g n = Nat.iterate cubicSeqStep n (f, g) :=
  rfl

@[simp]
theorem cubicSeq_zero (f g : ℚ[X]) : cubicSeq f g 0 = (f, g) :=
  rfl

theorem cubicSeq_succ (f g : ℚ[X]) (n : ℕ) :
    cubicSeq f g (n + 1) = cubicSeqStep (cubicSeq f g n) :=
  Function.iterate_succ_apply' cubicSeqStep n (f, g)

theorem cubicSeq_fst_succ (f g : ℚ[X]) (n : ℕ) :
    (cubicSeq f g (n + 1)).1 = (cubicSeq f g n).2 := by
  rw [cubicSeq_succ, cubicSeqStep_def]

theorem cubicSeq_snd_succ (f g : ℚ[X]) (n : ℕ) :
    (cubicSeq f g (n + 1)).2 = ((cubicSeq f g n).2 ^ 3 + 1) / (cubicSeq f g n).1 := by
  rw [cubicSeq_succ, cubicSeqStep_def]

private lemma cube_add_one_natDegree {g : ℚ[X]} (hg : 1 ≤ g.natDegree) :
    (g ^ 3 + 1).natDegree = 3 * g.natDegree := by
  have hlt : (1 : ℚ[X]).natDegree < (g ^ 3).natDegree := by
    rw [natDegree_one, natDegree_pow]
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_pow]

private lemma cube_add_one_ne_zero {g : ℚ[X]} (hg : 1 ≤ g.natDegree) : g ^ 3 + 1 ≠ 0 := by
  intro h0
  have hd := cube_add_one_natDegree hg
  rw [h0, natDegree_zero] at hd
  omega

/-- Single-step preservation of `IsCubicCongSol` whenever `1 ≤ g.natDegree`. -/
theorem cubicSeqStep_isCubicCongSol {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hg : 1 ≤ g.natDegree) :
    IsCubicCongSol (cubicSeqStep (f, g)).1 (cubicSeqStep (f, g)).2 := by
  rw [cubicSeqStep_def]
  set g₁ : ℚ[X] := (g ^ 3 + 1) / f
  have hmul : f * g₁ = g ^ 3 + 1 :=
    EuclideanDomain.mul_div_cancel' hsol.ne_zero_left hsol.dvd_right_cube_add_one
  have hg₁_ne : g₁ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact cube_add_one_ne_zero hg hmul.symm
  have hg₁_dvd : g₁ ∣ g ^ 3 + 1 := ⟨f, by rw [mul_comm, hmul]⟩
  have hid : f ^ 3 * (g₁ ^ 3 + 1) = g ^ 3 * (g ^ 6 + 3 * g ^ 3 + 3) + (f ^ 3 + 1) := by
    calc
      f ^ 3 * (g₁ ^ 3 + 1) = (f * g₁) ^ 3 + f ^ 3 := by ring
      _ = (g ^ 3 + 1) ^ 3 + f ^ 3 := by rw [hmul]
      _ = g ^ 3 * (g ^ 6 + 3 * g ^ 3 + 3) + (f ^ 3 + 1) := by ring
  have hg_dvd_mul : g ∣ f ^ 3 * (g₁ ^ 3 + 1) := by
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self g (by decide)) _) hsol.dvd_left_cube_add_one
  have hg_dvd : g ∣ g₁ ^ 3 + 1 :=
    (hsol.isCoprime.pow_left).symm.dvd_of_dvd_mul_left hg_dvd_mul
  exact (isCubicCongSol_iff_system g g₁).mpr
    ((isCubicCongSystem_iff g g₁).mpr ⟨hsol.ne_zero_right, hg₁_ne, hg₁_dvd, hg_dvd⟩)

private lemma cubicSeq_step_snd_natDegree {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hg : 1 ≤ g.natDegree) :
    ((g ^ 3 + 1) / f).natDegree = 3 * g.natDegree - f.natDegree := by
  set g₁ : ℚ[X] := (g ^ 3 + 1) / f
  have hmul : f * g₁ = g ^ 3 + 1 :=
    EuclideanDomain.mul_div_cancel' hsol.ne_zero_left hsol.dvd_right_cube_add_one
  have hg₁_ne : g₁ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact cube_add_one_ne_zero hg hmul.symm
  have hdeg := congrArg natDegree hmul
  rw [natDegree_mul hsol.ne_zero_left hg₁_ne, cube_add_one_natDegree hg] at hdeg
  omega

private lemma cubicSeq_inv {f g : ℚ[X]} (hsol : IsCubicCongSol f g) (hf : 1 ≤ f.natDegree)
    (hfg : f.natDegree ≤ g.natDegree) (n : ℕ) :
    IsCubicCongSol (cubicSeq f g n).1 (cubicSeq f g n).2 ∧
      1 ≤ (cubicSeq f g n).1.natDegree ∧
      (cubicSeq f g n).1.natDegree ≤ (cubicSeq f g n).2.natDegree ∧
      (1 ≤ n → (cubicSeq f g n).1.natDegree < (cubicSeq f g n).2.natDegree) := by
  induction n with
  | zero => exact ⟨hsol, hf, hfg, fun h => by omega⟩
  | succ n ih =>
    rcases ih with ⟨hsol_n, hf_n, hfg_n, _⟩
    have hg_n : 1 ≤ (cubicSeq f g n).2.natDegree := le_trans hf_n hfg_n
    have hsol_next := cubicSeqStep_isCubicCongSol hsol_n hg_n
    have hdeg_next := cubicSeq_step_snd_natDegree hsol_n hg_n
    rw [cubicSeq_succ, cubicSeqStep_def]
    dsimp only
    refine ⟨hsol_next, hg_n, ?_, fun _ => ?_⟩
    · rw [hdeg_next]
      omega
    · rw [hdeg_next]
      omega

/-- Every term `(f_n, g_n) = cubicSeq f g n` solves the cubic congruence when
`1 ≤ deg f ≤ deg g`. -/
theorem cubicSeq_isCubicCongSol {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hf : 1 ≤ f.natDegree) (hfg : f.natDegree ≤ g.natDegree) (n : ℕ) :
    IsCubicCongSol (cubicSeq f g n).1 (cubicSeq f g n).2 :=
  (cubicSeq_inv hsol hf hfg n).1

/-- Degree monotonicity and positivity along `cubicSeq`: `1 ≤ deg f_n ≤ deg g_n`. -/
theorem cubicSeq_natDegree_le {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hf : 1 ≤ f.natDegree) (hfg : f.natDegree ≤ g.natDegree) (n : ℕ) :
    1 ≤ (cubicSeq f g n).1.natDegree ∧
      (cubicSeq f g n).1.natDegree ≤ (cubicSeq f g n).2.natDegree :=
  ⟨(cubicSeq_inv hsol hf hfg n).2.1, (cubicSeq_inv hsol hf hfg n).2.2.1⟩

/-- Strict degree growth after step 0: for `1 ≤ n`, `deg f_n < deg g_n`. -/
theorem cubicSeq_natDegree_lt {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hf : 1 ≤ f.natDegree) (hfg : f.natDegree ≤ g.natDegree) {n : ℕ} (hn : 1 ≤ n) :
    (cubicSeq f g n).1.natDegree < (cubicSeq f g n).2.natDegree :=
  (cubicSeq_inv hsol hf hfg n).2.2.2 hn

/-- Exact degree recurrence along `cubicSeq`: $\deg g_{n+1} = 3\deg g_n - \deg f_n$. -/
theorem cubicSeq_snd_natDegree_succ {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hf : 1 ≤ f.natDegree) (hfg : f.natDegree ≤ g.natDegree) (n : ℕ) :
    (cubicSeq f g (n + 1)).2.natDegree =
      3 * (cubicSeq f g n).2.natDegree - (cubicSeq f g n).1.natDegree := by
  have hinv := cubicSeq_inv hsol hf hfg n
  have hg_n : 1 ≤ (cubicSeq f g n).2.natDegree := le_trans hinv.2.1 hinv.2.2.1
  rw [cubicSeq_snd_succ]
  exact cubicSeq_step_snd_natDegree hinv.1 hg_n

/-- Preservation of degree coprimality along `cubicSeq`. -/
theorem cubicSeq_coprime_natDegree {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hf : 1 ≤ f.natDegree) (hfg : f.natDegree ≤ g.natDegree)
    (hcop : Nat.Coprime f.natDegree g.natDegree) (n : ℕ) :
    Nat.Coprime (cubicSeq f g n).1.natDegree (cubicSeq f g n).2.natDegree := by
  induction n with
  | zero => exact hcop
  | succ n ih =>
    have hdeg_le := (cubicSeq_natDegree_le hsol hf hfg n).2
    rw [cubicSeq_fst_succ, cubicSeq_snd_natDegree_succ hsol hf hfg n]
    refine Nat.coprime_of_dvd fun p hp hpa hpb => ?_
    have hp3 : p ∣ 3 * (cubicSeq f g n).2.natDegree := dvd_mul_of_dvd_right hpa 3
    have hle3 : 3 * (cubicSeq f g n).2.natDegree - (cubicSeq f g n).1.natDegree ≤
        3 * (cubicSeq f g n).2.natDegree := Nat.sub_le _ _
    have hpf : p ∣ (cubicSeq f g n).1.natDegree := by
      have hsub : p ∣ 3 * (cubicSeq f g n).2.natDegree -
          (3 * (cubicSeq f g n).2.natDegree - (cubicSeq f g n).1.natDegree) :=
        Nat.dvd_sub hp3 hpb
      rwa [Nat.sub_sub_self (by omega)] at hsub
    have hp1 : p ∣ 1 := ih.gcd_eq_one ▸ Nat.dvd_gcd hpf hpa
    exact hp.not_dvd_one hp1

/-- Every term of `cubicSeq f g n` is a primitive pair when `1 ≤ deg f ≤ deg g` and
`Nat.Coprime f.natDegree g.natDegree`. -/
theorem cubicSeq_isPrimitivePair {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hf : 1 ≤ f.natDegree) (hfg : f.natDegree ≤ g.natDegree)
    (hcop : Nat.Coprime f.natDegree g.natDegree) (n : ℕ) :
    IsPrimitivePair (cubicSeq f g n).1 (cubicSeq f g n).2 :=
  isPrimitivePair_of_coprime_natDegree (cubicSeq_coprime_natDegree hsol hf hfg hcop n)

/-- Boundary remark without ordering `deg f ≤ deg g`: when `3 ∤ deg f` and `1 ≤ deg g`,
we have `deg f < 3 * deg g`, so the first step `cubicSeq f g 1` has `1 ≤ deg g_1` (avoiding
collapse to a degree-`0` polynomial). -/
theorem cubicSeq_one_snd_natDegree_pos {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hg : 1 ≤ g.natDegree) (hndiv : ¬ 3 ∣ f.natDegree) :
    f.natDegree < 3 * g.natDegree ∧ 1 ≤ (cubicSeq f g 1).2.natDegree := by
  have hle : f.natDegree ≤ 3 * g.natDegree := hsol.natDegree_left_le_three_mul hg
  have hne : f.natDegree ≠ 3 * g.natDegree := fun heq => hndiv ⟨g.natDegree, heq⟩
  have hlt : f.natDegree < 3 * g.natDegree := lt_of_le_of_ne hle hne
  refine ⟨hlt, ?_⟩
  rw [cubicSeq_snd_succ, cubicSeq_zero, cubicSeq_step_snd_natDegree hsol hg]
  omega

end Papers.arxiv_2106_14558
