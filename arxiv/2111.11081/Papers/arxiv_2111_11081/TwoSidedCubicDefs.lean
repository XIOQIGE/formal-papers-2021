module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Pethő, "Common values of a class of
   linear recurrence", arXiv:2111.11081, https://arxiv.org/abs/2111.11081. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2111_11081/README.md.
-/

public import Papers.arxiv_2111_11081.CharacteristicPolys
public import Papers.arxiv_2111_11081.MainTheorem

import PaperLib.Algebra.LinearRecurrence.BinetOperator

/-!
# Two-Sided Cubic Recurrences: Symmetry, Splitting, and Irreducibility

This module establishes the two-sided integer cubic recurrence `twoSidedCubicSeq` of Section 5
(`Proof of Corllary \ref{c:Bravo}`) of Pethő (`arXiv:2111.11081`), together with its reflection
symmetry $(a, b, k) \leftrightarrow (-b, -a, -k)$, the complex root splitting of
$F(X) = X^3 - aX^2 - bX - 1$ under $-27 - 18ab + a^2b^2 - 4a^3 + 4b^3 < 0$, and the
irreducibility of $F(X)$ over $\mathbb{Q}$ when $a + b \neq 0$.

## Source correspondence

* `main.tex`
  (`arXiv:2111.11081`, Section 1 Corollary 1.5 & Section 5):
  - Two-sided recurrence definition: `twoSidedCubicSeq`, `twoSidedCubicSeq_add_three`,
    `twoSidedCubicSeq_neg_rec`
  - Direction reflection symmetry: `twoSidedCubicSeq_neg_eq`
  - Characteristic polynomial splitting and $\mathbb{Q}$-irreducibility:
    `cubicFwdPoly_splitting_of_disc_lt_zero`, `irreducible_cubicFwdPoly_rat`

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2111_11081

/-! ### 1. Two-Sided Cubic Recurrence and Reflection Symmetry -/

/-- Forward branch $(f_n)_{n \ge 0}$ satisfying $f_{n+3} = a f_{n+2} + b f_{n+1} + f_n$. -/
def fwdCubicSeq (a b f₀ f₁ f₂ : ℤ) : ℕ → ℤ
  | 0 => f₀
  | 1 => f₁
  | 2 => f₂
  | n + 3 =>
      a * fwdCubicSeq a b f₀ f₁ f₂ (n + 2) +
        b * fwdCubicSeq a b f₀ f₁ f₂ (n + 1) +
        fwdCubicSeq a b f₀ f₁ f₂ n

/-- Backward branch $(f_{-n})_{n \ge 0}$ satisfying
$f_{-n} = -b f_{-n+1} - a f_{-n+2} + f_{-n+3}$ for $n \ge 1$. -/
def bwdCubicSeq (a b f₀ f₁ f₂ : ℤ) : ℕ → ℤ
  | 0 => f₀
  | 1 => -b * f₀ - a * f₁ + f₂
  | 2 => -b * (-b * f₀ - a * f₁ + f₂) - a * f₀ + f₁
  | n + 3 =>
      -b * bwdCubicSeq a b f₀ f₁ f₂ (n + 2) -
        a * bwdCubicSeq a b f₀ f₁ f₂ (n + 1) +
        bwdCubicSeq a b f₀ f₁ f₂ n

/-- Two-sided integer sequence $(f_k)_{k \in \mathbb{Z}}$ extending $(f_0, f_1, f_2)$ by
$f_{n+3} = a f_{n+2} + b f_{n+1} + f_n$ ($n \ge 0$) and
$f_{-n} = -b f_{-n+1} - a f_{-n+2} + f_{-n+3}$ ($n \ge 1$). -/
def twoSidedCubicSeq (a b f₀ f₁ f₂ : ℤ) : ℤ → ℤ
  | Int.ofNat n => fwdCubicSeq a b f₀ f₁ f₂ n
  | Int.negSucc n => bwdCubicSeq a b f₀ f₁ f₂ (n + 1)

@[simp]
theorem twoSidedCubicSeq_zero (a b f₀ f₁ f₂ : ℤ) :
    twoSidedCubicSeq a b f₀ f₁ f₂ 0 = f₀ := rfl

@[simp]
theorem twoSidedCubicSeq_one (a b f₀ f₁ f₂ : ℤ) :
    twoSidedCubicSeq a b f₀ f₁ f₂ 1 = f₁ := rfl

@[simp]
theorem twoSidedCubicSeq_two (a b f₀ f₁ f₂ : ℤ) :
    twoSidedCubicSeq a b f₀ f₁ f₂ 2 = f₂ := rfl

private lemma bwdCubicSeq_eq_twoSided_neg (a b f₀ f₁ f₂ : ℤ) (n : ℕ) :
    bwdCubicSeq a b f₀ f₁ f₂ n = twoSidedCubicSeq a b f₀ f₁ f₂ (-(n : ℤ)) := by
  cases n with
  | zero => rfl
  | succ m => rfl

/-- The two-sided cubic sequence satisfies $f_{k+3} = a f_{k+2} + b f_{k+1} + f_k$ for every
integer index $k \in \mathbb{Z}$. -/
theorem twoSidedCubicSeq_int_step (a b f₀ f₁ f₂ k : ℤ) :
    twoSidedCubicSeq a b f₀ f₁ f₂ (k + 3) =
      a * twoSidedCubicSeq a b f₀ f₁ f₂ (k + 2) +
        b * twoSidedCubicSeq a b f₀ f₁ f₂ (k + 1) +
        twoSidedCubicSeq a b f₀ f₁ f₂ k := by
  cases k with
  | ofNat n =>
    change fwdCubicSeq a b f₀ f₁ f₂ (n + 3) =
      a * fwdCubicSeq a b f₀ f₁ f₂ (n + 2) +
        b * fwdCubicSeq a b f₀ f₁ f₂ (n + 1) +
        fwdCubicSeq a b f₀ f₁ f₂ n
    rfl
  | negSucc m =>
    cases m with
    | zero =>
      change f₂ = a * f₁ + b * f₀ + (-b * f₀ - a * f₁ + f₂)
      ring
    | succ m =>
      cases m with
      | zero =>
        change f₁ = a * f₀ + b * (-b * f₀ - a * f₁ + f₂) +
          (-b * (-b * f₀ - a * f₁ + f₂) - a * f₀ + f₁)
        ring
      | succ m =>
        have hstep := bwdCubicSeq_eq_twoSided_neg a b f₀ f₁ f₂
        have hk3 : Int.negSucc (m + 2) + 3 = -(m : ℤ) := by omega
        have hk2 : Int.negSucc (m + 2) + 2 = -((m + 1 : ℕ) : ℤ) := by omega
        have hk1 : Int.negSucc (m + 2) + 1 = -((m + 2 : ℕ) : ℤ) := by omega
        have hk0 : Int.negSucc (m + 2) = -((m + 3 : ℕ) : ℤ) := by omega
        rw [hk3, hk2, hk1, hk0, ← hstep m, ← hstep (m + 1), ← hstep (m + 2), ← hstep (m + 3)]
        change bwdCubicSeq a b f₀ f₁ f₂ m =
          a * bwdCubicSeq a b f₀ f₁ f₂ (m + 1) +
            b * bwdCubicSeq a b f₀ f₁ f₂ (m + 2) +
            (-b * bwdCubicSeq a b f₀ f₁ f₂ (m + 2) -
              a * bwdCubicSeq a b f₀ f₁ f₂ (m + 1) +
              bwdCubicSeq a b f₀ f₁ f₂ m)
        ring

/-- Forward recurrence relation for $n \ge 0$ (``). -/
theorem twoSidedCubicSeq_add_three (a b f₀ f₁ f₂ : ℤ) (n : ℕ) :
    twoSidedCubicSeq a b f₀ f₁ f₂ ((n + 3 : ℕ) : ℤ) =
      a * twoSidedCubicSeq a b f₀ f₁ f₂ ((n + 2 : ℕ) : ℤ) +
        b * twoSidedCubicSeq a b f₀ f₁ f₂ ((n + 1 : ℕ) : ℤ) +
        twoSidedCubicSeq a b f₀ f₁ f₂ (n : ℤ) := by
  simpa [add_assoc] using twoSidedCubicSeq_int_step a b f₀ f₁ f₂ (n : ℤ)

/-- Backward recurrence relation for $n \ge 1$ (``). -/
theorem twoSidedCubicSeq_neg_rec (a b f₀ f₁ f₂ : ℤ) (n : ℕ) (_hn : 1 ≤ n) :
    twoSidedCubicSeq a b f₀ f₁ f₂ (-(n : ℤ)) =
      -b * twoSidedCubicSeq a b f₀ f₁ f₂ (-(n : ℤ) + 1) -
        a * twoSidedCubicSeq a b f₀ f₁ f₂ (-(n : ℤ) + 2) +
        twoSidedCubicSeq a b f₀ f₁ f₂ (-(n : ℤ) + 3) := by
  have h := twoSidedCubicSeq_int_step a b f₀ f₁ f₂ (-(n : ℤ))
  linarith

/-- Reflection symmetry: $f_{-k}$ satisfies the two-sided cubic recurrence with parameters
$(-b, -a)$ and initial values $(f_0, f_{-1}, f_{-2})$. -/
theorem twoSidedCubicSeq_neg_eq (a b f₀ f₁ f₂ k : ℤ) :
    twoSidedCubicSeq a b f₀ f₁ f₂ (-k) =
      twoSidedCubicSeq (-b) (-a) f₀
        (twoSidedCubicSeq a b f₀ f₁ f₂ (-1))
        (twoSidedCubicSeq a b f₀ f₁ f₂ (-2)) k := by
  let g₀ := f₀
  let g₁ := twoSidedCubicSeq a b f₀ f₁ f₂ (-1)
  let g₂ := twoSidedCubicSeq a b f₀ f₁ f₂ (-2)
  have hfwd : ∀ n : ℕ,
      twoSidedCubicSeq a b f₀ f₁ f₂ (-(n : ℤ)) = twoSidedCubicSeq (-b) (-a) g₀ g₁ g₂ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | _ | n
      · simp [g₀]
      · simp [g₁]
      · simp [g₂]
      · have h1 := twoSidedCubicSeq_int_step a b f₀ f₁ f₂ (-((n + 3 : ℕ) : ℤ))
        have h2 := twoSidedCubicSeq_int_step (-b) (-a) g₀ g₁ g₂ (n : ℤ)
        have heq3 : -((n + 3 : ℕ) : ℤ) + 3 = -(n : ℤ) := by omega
        have heq2 : -((n + 3 : ℕ) : ℤ) + 2 = -((n + 1 : ℕ) : ℤ) := by omega
        have heq1 : -((n + 3 : ℕ) : ℤ) + 1 = -((n + 2 : ℕ) : ℤ) := by omega
        have heq0 : ((n : ℤ) + 3) = ((n + 3 : ℕ) : ℤ) := by omega
        have heq02 : ((n : ℤ) + 2) = ((n + 2 : ℕ) : ℤ) := by omega
        have heq01 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by omega
        rw [heq3, heq2, heq1] at h1
        rw [heq0, heq02, heq01] at h2
        rw [ih n (by omega), ih (n + 1) (by omega), ih (n + 2) (by omega)] at h1
        linarith
  have hbwd : ∀ n : ℕ,
      twoSidedCubicSeq a b f₀ f₁ f₂ (n : ℤ) = twoSidedCubicSeq (-b) (-a) g₀ g₁ g₂ (-(n : ℤ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | _ | n
      · simp [g₀]
      · norm_num
        have h1 := bwdCubicSeq_eq_twoSided_neg (-b) (-a) g₀ g₁ g₂ 1
        have h2 := twoSidedCubicSeq_int_step a b f₀ f₁ f₂ (-1)
        have h3 := twoSidedCubicSeq_int_step a b f₀ f₁ f₂ (-2)
        norm_num at h1
        change f₂ = a * f₁ + b * f₀ + g₁ at h2
        change f₁ = a * f₀ + b * g₁ + g₂ at h3
        rw [← h1]
        simp only [bwdCubicSeq]
        linarith
      · norm_num
        have h1 := bwdCubicSeq_eq_twoSided_neg (-b) (-a) g₀ g₁ g₂ 2
        have h2 := twoSidedCubicSeq_int_step a b f₀ f₁ f₂ (-2)
        have h3 := twoSidedCubicSeq_int_step a b f₀ f₁ f₂ (-1)
        norm_num at h1
        change f₁ = a * f₀ + b * g₁ + g₂ at h2
        change f₂ = a * f₁ + b * f₀ + g₁ at h3
        rw [← h1]
        simp only [bwdCubicSeq]
        linear_combination a * h2 + h3
      · have h1 := twoSidedCubicSeq_int_step a b f₀ f₁ f₂ (n : ℤ)
        have h2 := twoSidedCubicSeq_int_step (-b) (-a) g₀ g₁ g₂ (-((n + 3 : ℕ) : ℤ))
        have heq3 : -((n + 3 : ℕ) : ℤ) + 3 = -(n : ℤ) := by omega
        have heq2 : -((n + 3 : ℕ) : ℤ) + 2 = -((n + 1 : ℕ) : ℤ) := by omega
        have heq1 : -((n + 3 : ℕ) : ℤ) + 1 = -((n + 2 : ℕ) : ℤ) := by omega
        have heq0 : ((n : ℤ) + 3) = ((n + 3 : ℕ) : ℤ) := by omega
        have heq02 : ((n : ℤ) + 2) = ((n + 2 : ℕ) : ℤ) := by omega
        have heq01 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by omega
        rw [heq3, heq2, heq1] at h2
        rw [heq0, heq02, heq01] at h1
        rw [ih n (by omega), ih (n + 1) (by omega), ih (n + 2) (by omega)] at h1
        linarith
  cases k with
  | ofNat n => exact hfwd n
  | negSucc n =>
    have hneg : -Int.negSucc n = ((n + 1 : ℕ) : ℤ) := by omega
    rw [hneg]
    exact hbwd (n + 1)

/-! ### 2. Characteristic Polynomial, Root Splitting, and Irreducibility over `ℚ` -/

/-- Characteristic polynomial $F(X) = X^3 - a X^2 - b X - 1$ of the forward recurrence. -/
noncomputable def cubicFwdPoly (a b : ℤ) : ℤ[X] :=
  X ^ 3 - C a * X ^ 2 - C b * X - 1

lemma cubicFwdPoly_def (a b : ℤ) :
    cubicFwdPoly a b = X ^ 3 - C a * X ^ 2 - C b * X - 1 :=
  rfl

lemma cubicFwdPoly_monic (a b : ℤ) : (cubicFwdPoly a b).Monic := by
  dsimp only [cubicFwdPoly]
  monicity!

lemma isSolution_cubicFwdPoly_of_step {a b : ℤ} {u : ℕ → ℤ}
    (hstep : ∀ n : ℕ, u (n + 3) = a * u (n + 2) + b * u (n + 1) + u n) :
    (LinearRecurrence.ofMonic (cubicFwdPoly a b)).IsSolution u := by
  rw [LinearRecurrence.isSolution_ofMonic_iff (cubicFwdPoly_monic a b)]
  ext n
  dsimp only [cubicFwdPoly]
  simp only [map_sub, map_mul, map_pow, map_one, aeval_C, aeval_X, LinearMap.sub_apply,
    mul_apply_eq_comp, one_apply_eq_self, LinearRecurrence.funLeft_succ_pow_apply,
    LinearMap.funLeft_apply, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply, Pi.zero_apply]
  have h := hstep n
  linarith

private lemma poly_three_roots_expand (r₁ r₂ r₃ : ℂ) :
    (X - C r₁) * (X - C r₂) * (X - C r₃) =
      X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 +
        C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * X - C (r₁ * r₂ * r₃) := by
  simp only [map_add, map_mul]
  ring

lemma cubicFwdPoly_splitting_of_disc_lt_zero {a b : ℤ}
    (hdisc : cubicDiscriminant a (-b) < 0) (hab : a + b ≠ 0) :
    ∃ (α : ℝ) (γ : ℂ),
      0 < α ∧ α ≠ 1 ∧ γ.im ≠ 0 ∧ α * ‖γ‖ ^ 2 = 1 ∧
      ((cubicFwdPoly a b).map (algebraMap ℤ ℂ)) =
        (X - C (α : ℂ)) * (X - C γ) * (X - C (starRingEnd ℂ γ)) := by
  have hdiscR : cubicDiscriminant (a : ℝ) ((-b : ℤ) : ℝ) < 0 := by
    simpa [cubicDiscriminant_def] using (Int.cast_lt (R := ℝ)).mpr hdisc
  obtain ⟨αQ, γQ, hγQ_im, hfacQ⟩ := cubicDiscriminant_lt_zero_iff.mpr hdiscR
  let α : ℝ := -αQ
  let γ : ℂ := -γQ
  have hγ_im : γ.im ≠ 0 := by
    dsimp only [γ]
    simpa using hγQ_im
  have hfac :
      ((cubicFwdPoly a b).map (algebraMap ℤ ℂ)) =
        (X - C (α : ℂ)) * (X - C γ) * (X - C (starRingEnd ℂ γ)) := by
    have hmapQ : ((X ^ 3 + C (a : ℝ) * X ^ 2 + C ((-b : ℤ) : ℝ) * X + 1 : ℝ[X]).map
        (algebraMap ℝ ℂ)) =
        X ^ 3 + C (a : ℂ) * X ^ 2 - C (b : ℂ) * X + C 1 := by
      simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, sub_eq_add_neg]
    rw [hmapQ] at hfacQ
    have hc2 := congrArg (fun P : ℂ[X] ↦ P.coeff 2) hfacQ
    have hc1 := congrArg (fun P : ℂ[X] ↦ P.coeff 1) hfacQ
    have hc0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) hfacQ
    rw [poly_three_roots_expand] at hc2 hc1 hc0
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      at hc2 hc1 hc0
    norm_num at hc2 hc1 hc0
    have hmapF : ((cubicFwdPoly a b).map (algebraMap ℤ ℂ)) =
        X ^ 3 - C (a : ℂ) * X ^ 2 - C (b : ℂ) * X - C 1 := by
      dsimp only [cubicFwdPoly]
      simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
    rw [hmapF, poly_three_roots_expand]
    ext k
    rcases k with _ | _ | _ | _ | k
    · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
        α, γ, map_neg]
      norm_num
      linear_combination -hc0
    · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
        α, γ, map_neg]
      norm_num
      linear_combination hc1
    · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
        α, γ, map_neg]
      norm_num
      linear_combination -hc2
    · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
  have hc0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) hfac
  have hmapF0 : (((cubicFwdPoly a b).map (algebraMap ℤ ℂ)).coeff 0) = -1 := by
    dsimp only [cubicFwdPoly]
    simp
  rw [hmapF0, poly_three_roots_expand] at hc0
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at hc0
  norm_num at hc0
  have hprod_rel : α * ‖γ‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    have hconj : (γ * starRingEnd ℂ γ : ℂ) = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, Complex.ofReal_one, ← hconj]
    linear_combination -hc0
  have hγ_ne : γ ≠ 0 := fun h0 ↦ hγ_im (by simp [h0])
  have hγ_norm_pos : 0 < ‖γ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hγ_ne)
  have hα_pos : 0 < α := by nlinarith
  have hα_ne1 : α ≠ 1 := by
    intro h1
    have hev := congrArg (fun P : ℂ[X] ↦ P.eval 1) hfac
    have hmapF1 : ((cubicFwdPoly a b).map (algebraMap ℤ ℂ)).eval 1 = -(a : ℂ) - (b : ℂ) := by
      dsimp only [cubicFwdPoly]
      simp [eval_sub, eval_mul, eval_pow, eval_X]
      ring
    rw [hmapF1, h1] at hev
    simp only [eval_mul, eval_sub, eval_X, eval_C, Complex.ofReal_one, sub_self, zero_mul] at hev
    have habℂ : (a : ℂ) + (b : ℂ) = 0 := by linear_combination -hev
    have habℤ : a + b = 0 := by exact_mod_cast habℂ
    exact hab habℤ
  exact ⟨α, γ, hα_pos, hα_ne1, hγ_im, hprod_rel, hfac⟩

lemma cubicDiscriminant_int_root_neg_one (a : ℤ) :
    0 ≤ cubicDiscriminant a (-(a + 2)) := by
  have hid : cubicDiscriminant a (-(a + 2)) = (a + 1) ^ 2 * ((a + 1) ^ 2 + 4) := by
    simp only [cubicDiscriminant_def]
    ring
  rw [hid]
  positivity

lemma irreducible_cubicFwdPoly_rat {a b : ℤ}
    (hdisc : cubicDiscriminant a (-b) < 0) (hab : a + b ≠ 0) :
    Irreducible ((cubicFwdPoly a b).map (algebraMap ℤ ℚ)) := by
  let P : ℚ[X] := (cubicFwdPoly a b).map (algebraMap ℤ ℚ)
  have hP_monic : P.Monic := (cubicFwdPoly_monic a b).map _
  have hP_deg : P.natDegree = 3 := by
    dsimp only [P, cubicFwdPoly]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_one]
    compute_degree!
  have hno_root : ∀ r : ℚ, ¬P.IsRoot r := by
    intro r hr
    have hr_int : IsIntegral ℤ r := ⟨cubicFwdPoly a b, cubicFwdPoly_monic a b, by
      simpa [P, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hr.eq_zero⟩
    obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
    have hm_root : (cubicFwdPoly a b).eval m = 0 := by
      apply Int.cast_injective (α := ℚ)
      simpa [P, Polynomial.IsRoot] using hr
    dsimp only [cubicFwdPoly] at hm_root
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one] at hm_root
    have hm_dvd : m ∣ 1 := ⟨m ^ 2 - a * m - b, by linear_combination -hm_root⟩
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hm_dvd) with rfl | rfl
    · have hab0 : a + b = 0 := by linear_combination -hm_root
      exact hab hab0
    · have hb_eq : b = a + 2 := by linear_combination hm_root
      have hnonneg := cubicDiscriminant_int_root_neg_one a
      rw [← hb_eq] at hnonneg
      linarith
  have has_root_of_deg_one : ∀ q : ℚ[X], q.natDegree = 1 → ∃ r : ℚ, q.IsRoot r := by
    intro q hq1
    refine ⟨-q.coeff 0 / q.coeff 1, ?_⟩
    have hq_ne : q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < q.natDegree)
    have hq1_ne : q.coeff 1 ≠ 0 := by
      rw [← hq1]
      exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hq_eq := Polynomial.eq_X_add_C_of_natDegree_le_one hq1.le
    suffices (C (q.coeff 1) * X + C (q.coeff 0)).IsRoot (-q.coeff 0 / q.coeff 1) by
      rwa [← hq_eq] at this
    simp only [Polynomial.IsRoot, eval_add, eval_mul, eval_X, eval_C]
    field_simp [hq1_ne]
    ring
  change Irreducible P
  rw [irreducible_iff]
  refine ⟨fun hu ↦ ?_, fun q r hpqr ↦ ?_⟩
  · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have hq0 : q ≠ 0 := left_ne_zero_of_mul (hpqr ▸ hP_monic.ne_zero)
    have hr0 : r ≠ 0 := right_ne_zero_of_mul (hpqr ▸ hP_monic.ne_zero)
    have hdeg_sum : q.natDegree + r.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hq0 hr0, ← hpqr, hP_deg]
    by_cases hq_deg0 : q.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg0] at hq0 ⊢
      exact isUnit_C.mpr (Ne.isUnit (C_ne_zero.mp hq0))
    · by_cases hr_deg0 : r.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg0] at hr0 ⊢
        exact isUnit_C.mpr (Ne.isUnit (C_ne_zero.mp hr0))
      · exfalso
        have h1_or_1 : q.natDegree = 1 ∨ r.natDegree = 1 := by omega
        rcases h1_or_1 with hq1 | hr1
        · obtain ⟨x, hx⟩ := has_root_of_deg_one q hq1
          exact hno_root x (by rw [hpqr, Polynomial.IsRoot, eval_mul, hx, zero_mul])
        · obtain ⟨x, hx⟩ := has_root_of_deg_one r hr1
          exact hno_root x (by rw [hpqr, Polynomial.IsRoot, eval_mul, hx, mul_zero])

end Papers.arxiv_2111_11081
