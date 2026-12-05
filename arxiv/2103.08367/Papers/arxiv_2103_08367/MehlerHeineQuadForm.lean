module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Ahbli, "Closed-form expressions,
   generating function and Mehler-Heine type formula for the associated Meixner polynomials and
   some applications", arXiv:2103.08367 (v1), https://arxiv.org/abs/2103.08367. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.AssociatedMeixner
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2103_08367.ClosedForm

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GaussContiguous

/-!
# Quadratic-Form Representations for Associated Meixner Polynomials

Formalization of Proposition 4.1 (`\label{AMP_QF}`, `\eqref{HR_AMP}`, `(4.1)-(4.2)`) and its
Euler-transformed variant `(5.35)` of Khalid Ahbli, *Closed-form expressions, generating function
and Mehler-Heine type formula for the associated Meixner polynomials and some applications*
(`arXiv:2103.08367v1`), under standard Lean axioms.
-/

public section

noncomputable section

open Finset Filter Hypergeometric Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2103_08367

private lemma ascPochhammer_eval_ne_zero_of_int {w : ℂ} (hw : ∀ k : ℤ, w - (k : ℂ) ≠ 0)
    (n : ℕ) : (ascPochhammer ℂ n).eval w ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, -, h0⟩
  exact hw (-(k : ℤ)) (by push_cast; linear_combination h0)

private lemma one_sub_ne_zero_of_norm_lt_one {c : ℂ} (hc : ‖c‖ < 1) : 1 - c ≠ 0 :=
  Complex.slitPlane_ne_zero (Complex.slitPlane_one_sub_of_norm_lt_one hc)

private lemma cpow_one_sub_mul_cpow_sub_one {c : ℂ} (hc : ‖c‖ < 1) (β : ℂ) :
    (1 - c) ^ (1 - β) * (1 - c) ^ (β - 1) = 1 := by
  rw [← Complex.cpow_add _ _ (one_sub_ne_zero_of_norm_lt_one hc),
    show (1 - β) + (β - 1) = 0 by ring, Complex.cpow_zero]

/-- First auxiliary Gauss hypergeometric sequence `F_n(c) = ₂F₁(x + 1, 2 - β - γ - n;
2 + x - γ - n | c)` (`(4.2)`, `main.tex:564-576`) in the quadratic-form representation of
`assocMeixner`. -/
def paperFn (β γ x : ℂ) (n : ℕ) (c : ℂ) : ℂ :=
  ordinaryHypergeometric (x + 1) (2 - β - γ - n) (2 + x - γ - n) c

/-- Second auxiliary Gauss hypergeometric sequence `G_n(c) = ₂F₁(γ + n, 1 - β - x;
γ - x + n | c)` (`(4.2)`, `main.tex:564-576`) in the quadratic-form representation of
`assocMeixner`. -/
def paperGn (β γ x : ℂ) (n : ℕ) (c : ℂ) : ℂ :=
  ordinaryHypergeometric (γ + n) (1 - β - x) (γ - x + n) c

@[simp]
theorem paperFn_apply (β γ x : ℂ) (n : ℕ) (c : ℂ) :
    paperFn β γ x n c = ordinaryHypergeometric (x + 1) (2 - β - γ - n) (2 + x - γ - n) c := by
  rfl

@[simp]
theorem paperGn_apply (β γ x : ℂ) (n : ℕ) (c : ℂ) :
    paperGn β γ x n c = ordinaryHypergeometric (γ + n) (1 - β - x) (γ - x + n) c := by
  rfl

private def hrAmpACoeff (c γ x : ℂ) : ℕ → ℂ
  | 0 => c / (γ - x - 1)
  | m + 1 => c⁻¹ ^ m * (ascPochhammer ℂ m).eval (γ - x)

private def hrAmpA (β c γ x : ℂ) (n : ℕ) : ℂ :=
  hrAmpACoeff c γ x n * paperFn β γ x n c

private def hrAmpBCoeff (β c γ x : ℂ) : ℕ → ℂ
  | 0 => c / (γ - x - 1)
  | m + 1 =>
    c * ((ascPochhammer ℂ (m + 1)).eval γ * (ascPochhammer ℂ (m + 1)).eval (γ + β - 1) /
      (ascPochhammer ℂ (m + 2)).eval (γ - x - 1))

private def hrAmpB (β c γ x : ℂ) (n : ℕ) : ℂ :=
  hrAmpBCoeff β c γ x n * paperGn β γ x n c

private lemma hrAmpACoeff_succ {c : ℂ} (hc0 : c ≠ 0) (γ x : ℂ)
    (hγx1 : γ - x - 1 ≠ 0) (n : ℕ) :
    hrAmpACoeff c γ x (n + 1) = ((γ - x - 1 + (n : ℂ)) / c) * hrAmpACoeff c γ x n := by
  cases n with
  | zero =>
    simp only [hrAmpACoeff, Nat.cast_zero, add_zero, pow_zero, one_mul, ascPochhammer_zero,
      eval_one]
    field_simp [hc0, hγx1]
  | succ m =>
    simp only [hrAmpACoeff, pow_succ', ascPochhammer_succ_eval]
    push_cast
    ring

private lemma hrAmpBCoeff_succ (β c γ x : ℂ) (hγx : ∀ k : ℤ, γ - x - (k : ℂ) ≠ 0) (n : ℕ) :
    hrAmpBCoeff β c γ x (n + 1) =
      ((γ + (n : ℂ)) * (γ + β - 1 + (n : ℂ)) / (γ - x + (n : ℂ))) *
        hrAmpBCoeff β c γ x n := by
  have hden_ne : ∀ m : ℕ, (ascPochhammer ℂ m).eval (γ - x - 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_int fun k h0 ↦
      hγx (k + 1) (by push_cast; linear_combination h0)
  cases n with
  | zero =>
    simp only [hrAmpBCoeff, Nat.cast_zero, add_zero, ascPochhammer_zero, eval_one,
      ascPochhammer_one, eval_X, ascPochhammer_succ_eval, one_mul]
    have h1 : γ - x - 1 ≠ 0 := by simpa using hγx 1
    have h0 : γ - x ≠ 0 := by simpa using hγx 0
    have h1' : -1 + γ - x ≠ 0 := fun h ↦ h1 (by linear_combination h)
    field_simp [h1, h0, h1']
    ring
  | succ m =>
    simp only [hrAmpBCoeff, ascPochhammer_succ_eval]
    push_cast
    have hm0 := hden_ne m
    have hm0' : γ - x - 1 + (m : ℂ) ≠ 0 := fun h ↦
      hγx (1 - (m : ℤ)) (by push_cast; linear_combination h)
    have hm1 : γ - x - 1 + ((m : ℂ) + 1) ≠ 0 := fun h ↦
      hγx (-(m : ℤ)) (by push_cast; linear_combination h)
    have hm2 : γ - x - 1 + ((m : ℂ) + 2) ≠ 0 := fun h ↦
      hγx (-((m + 1 : ℕ) : ℤ)) (by push_cast; linear_combination h)
    have hm' : γ - x + ((m : ℂ) + 1) ≠ 0 := fun h ↦
      hγx (-((m + 1 : ℕ) : ℤ)) (by push_cast; linear_combination h)
    field_simp
    ring

private lemma hrAmpA_rec (β : ℂ) {c : ℂ} (hc0 : c ≠ 0) (hc1 : ‖c‖ < 1) (γ x : ℂ)
    (hγx : ∀ k : ℤ, γ - x - (k : ℂ) ≠ 0) (n : ℕ) :
    c * hrAmpA β c γ x (n + 2) -
        ((c - 1) * x + (c + 1) * ((n : ℂ) + γ) + β * c) * hrAmpA β c γ x (n + 1) +
        ((n : ℂ) + γ) * ((n : ℂ) + γ + β - 1) * hrAmpA β c γ x n = 0 := by
  have he1 : ∀ k : ℕ, ((1 + x - γ - (n : ℂ)) - 1) + (k : ℂ) ≠ 0 := fun k h0 ↦
    hγx ((k : ℤ) - n) (by push_cast; linear_combination -h0)
  have hc_contig := ordinaryHypergeometric_contiguous_be (x + 1) (1 - β - γ - n)
    (e := 1 + x - γ - n) (z := c) he1 hc1
  have hF0 : ordinaryHypergeometric (x + 1) (1 - β - γ - n) (1 + x - γ - n) c =
      paperFn β γ x (n + 1) c := by
    rw [paperFn_apply, show 2 - β - γ - ((n + 1 : ℕ) : ℂ) = 1 - β - γ - n by push_cast; ring,
      show 2 + x - γ - ((n + 1 : ℕ) : ℂ) = 1 + x - γ - n by push_cast; ring]
  have hF1 : ordinaryHypergeometric (x + 1) ((1 - β - γ - n) - 1) ((1 + x - γ - n) - 1) c =
      paperFn β γ x (n + 2) c := by
    rw [paperFn_apply,
      show 2 - β - γ - ((n + 2 : ℕ) : ℂ) = (1 - β - γ - n) - 1 by push_cast; ring,
      show 2 + x - γ - ((n + 2 : ℕ) : ℂ) = (1 + x - γ - n) - 1 by push_cast; ring]
  have hF2 : ordinaryHypergeometric (x + 1) ((1 - β - γ - n) + 1) ((1 + x - γ - n) + 1) c =
      paperFn β γ x n c := by
    rw [paperFn_apply, show 2 - β - γ - (n : ℂ) = (1 - β - γ - n) + 1 by ring,
      show 2 + x - γ - (n : ℂ) = (1 + x - γ - n) + 1 by ring]
  rw [hF0, hF1, hF2] at hc_contig
  have h1 : γ - x - 1 ≠ 0 := by simpa using hγx 1
  have hc1_eq := hrAmpACoeff_succ hc0 γ x h1 n
  have hc2_eq := hrAmpACoeff_succ hc0 γ x h1 (n + 1)
  have hn0 : γ - x + (n : ℂ) ≠ 0 := fun h0 ↦ hγx (-(n : ℤ)) (by push_cast; linear_combination h0)
  have hn1 : γ - x + (n : ℂ) + 1 ≠ 0 := fun h0 ↦
    hγx (-((n + 1 : ℕ) : ℤ)) (by push_cast; linear_combination h0)
  have hn1' : γ - x + ((n : ℂ) + 1) ≠ 0 := fun h0 ↦ hn1 (by linear_combination h0)
  simp only [hrAmpA]
  rw [hc2_eq, hc1_eq]
  push_cast at hc_contig ⊢
  generalize hrAmpACoeff c γ x n = A0
  generalize paperFn β γ x n c = F0 at hc_contig ⊢
  generalize paperFn β γ x (n + 1) c = F1 at hc_contig ⊢
  generalize paperFn β γ x (n + 2) c = F2 at hc_contig ⊢
  field_simp [hc0, hn0, hn1, hn1']
  linear_combination -A0 * hc_contig

private lemma hrAmpB_rec (β : ℂ) {c : ℂ} (hc1 : ‖c‖ < 1) (γ x : ℂ)
    (hγx : ∀ k : ℤ, γ - x - (k : ℂ) ≠ 0) (n : ℕ) :
    c * hrAmpB β c γ x (n + 2) -
        ((c - 1) * x + (c + 1) * ((n : ℂ) + γ) + β * c) * hrAmpB β c γ x (n + 1) +
        ((n : ℂ) + γ) * ((n : ℂ) + γ + β - 1) * hrAmpB β c γ x n = 0 := by
  have he1 : ∀ k : ℕ, ((γ - x + ((n + 1 : ℕ) : ℂ)) - 1) + (k : ℂ) ≠ 0 := fun k h0 ↦
    hγx (-((n + k : ℕ) : ℤ)) (by push_cast at h0 ⊢; linear_combination h0)
  have hc_contig := ordinaryHypergeometric_contiguous_be (1 - β - x) (γ + ((n + 1 : ℕ) : ℂ))
    (e := γ - x + ((n + 1 : ℕ) : ℂ)) (z := c) he1 hc1
  have hG0 : ordinaryHypergeometric (1 - β - x) (γ + ((n + 1 : ℕ) : ℂ))
      (γ - x + ((n + 1 : ℕ) : ℂ)) c = paperGn β γ x (n + 1) c := by
    rw [ordinaryHypergeometric_symm, paperGn_apply]
  have hG1 : ordinaryHypergeometric (1 - β - x) ((γ + ((n + 1 : ℕ) : ℂ)) - 1)
      ((γ - x + ((n + 1 : ℕ) : ℂ)) - 1) c = paperGn β γ x n c := by
    rw [ordinaryHypergeometric_symm, paperGn_apply,
      show γ + (n : ℂ) = γ + ((n + 1 : ℕ) : ℂ) - 1 by push_cast; ring,
      show γ - x + (n : ℂ) = γ - x + ((n + 1 : ℕ) : ℂ) - 1 by push_cast; ring]
  have hG2 : ordinaryHypergeometric (1 - β - x) ((γ + ((n + 1 : ℕ) : ℂ)) + 1)
      ((γ - x + ((n + 1 : ℕ) : ℂ)) + 1) c = paperGn β γ x (n + 2) c := by
    rw [ordinaryHypergeometric_symm, paperGn_apply,
      show γ + ((n + 2 : ℕ) : ℂ) = γ + ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      show γ - x + ((n + 2 : ℕ) : ℂ) = γ - x + ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring]
  rw [hG0, hG1, hG2] at hc_contig
  have hc1_eq := hrAmpBCoeff_succ β c γ x hγx n
  have hc2_eq := hrAmpBCoeff_succ β c γ x hγx (n + 1)
  have hn0 : γ - x + (n : ℂ) ≠ 0 := fun h0 ↦ hγx (-(n : ℤ)) (by push_cast; linear_combination h0)
  have hn1 : γ - x + (n : ℂ) + 1 ≠ 0 := fun h0 ↦
    hγx (-((n + 1 : ℕ) : ℤ)) (by push_cast; linear_combination h0)
  have hn1' : γ - x + ((n : ℂ) + 1) ≠ 0 := fun h0 ↦ hn1 (by linear_combination h0)
  have hn1'' : 1 + γ + (n : ℂ) - x ≠ 0 := fun h0 ↦ hn1 (by linear_combination h0)
  simp only [hrAmpB]
  rw [hc2_eq, hc1_eq]
  push_cast at hc_contig ⊢
  generalize hrAmpBCoeff β c γ x n = B0
  generalize paperGn β γ x n c = G0 at hc_contig ⊢
  generalize paperGn β γ x (n + 1) c = G1 at hc_contig ⊢
  generalize paperGn β γ x (n + 2) c = G2 at hc_contig ⊢
  field_simp
  linear_combination -B0 * ((n : ℂ) + γ) * ((n : ℂ) + γ + β - 1) * hc_contig

/-- **Proposition 4.1 (`\label{AMP_QF}`, `\eqref{HR_AMP}`, `main.tex:557-577`)**:
quadratic-form representation of `assocMeixner β c γ n` in terms of `paperFn` and `paperGn` for
`c ≠ 0`, `‖c‖ < 1`, and `γ - x ∉ ℤ`. -/
theorem eval_assocMeixner_eq_HR_AMP (β : ℂ) {c : ℂ} (hc0 : c ≠ 0) (hc1 : ‖c‖ < 1) (γ x : ℂ)
    (hγx : ∀ k : ℤ, γ - x - (k : ℂ) ≠ 0) (n : ℕ) :
    (assocMeixner β c γ n).eval x =
      (1 - c) ^ (1 - β) *
        (c⁻¹ ^ n * (ascPochhammer ℂ n).eval (γ - x) *
            paperFn β γ x (n + 1) c * paperGn β γ x 0 c -
          c * ((ascPochhammer ℂ (n + 1)).eval γ *
              (ascPochhammer ℂ (n + 1)).eval (γ + β - 1) /
              (ascPochhammer ℂ (n + 2)).eval (γ - x - 1)) *
            paperFn β γ x 0 c * paperGn β γ x (n + 1) c) := by
  let u : ℕ → ℂ := fun m ↦
    (1 - c) ^ (1 - β) *
      (hrAmpA β c γ x (m + 1) * paperGn β γ x 0 c - hrAmpB β c γ x (m + 1) * paperFn β γ x 0 c)
  have hu0_aux : hrAmpA β c γ x 0 * paperGn β γ x 0 c -
      hrAmpB β c γ x 0 * paperFn β γ x 0 c = 0 := by
    dsimp only [hrAmpA, hrAmpB, hrAmpACoeff, hrAmpBCoeff]; ring
  have hrec : ∀ m : ℕ,
      c * u (m + 1) - ((c - 1) * x + (c + 1) * ((m : ℂ) + γ) + β * c) * u m +
        (if m = 0 then 0
         else ((m : ℂ) + γ) * ((m : ℂ) + γ + β - 1) * u (m - 1)) = 0 := by
    intro m
    have hA := hrAmpA_rec β hc0 hc1 γ x hγx m
    have hB := hrAmpB_rec β hc1 γ x hγx m
    cases m with
    | zero =>
      simp only [u, Nat.cast_zero, zero_add, ↓reduceIte]
      linear_combination (1 - c) ^ (1 - β) *
        (paperGn β γ x 0 c * hA - paperFn β γ x 0 c * hB -
          γ * (γ + β - 1) * hu0_aux)
    | succ k =>
      simp only [u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      linear_combination (1 - c) ^ (1 - β) *
        (paperGn β γ x 0 c * hA - paperFn β γ x 0 c * hB)
  have hu0 : u 0 = 1 := by
    have hF1 : paperFn β γ x 1 c =
        (1 - c) ^ (β - 1) * ordinaryHypergeometric (-γ) (β + x) (1 + x - γ) c := by
      have heu := Complex.ordinaryHypergeometric_euler_transform (x + 1) (1 - β - γ)
        (c := 1 + x - γ) (fun k h0 ↦ hγx (k + 1) (by push_cast; linear_combination -h0)) hc1
      rw [show (1 + x - γ) - (x + 1) - (1 - β - γ) = β - 1 by ring,
        show (1 + x - γ) - (x + 1) = -γ by ring,
        show (1 + x - γ) - (1 - β - γ) = β + x by ring] at heu
      rw [paperFn_apply, show (2 - β - γ - ((1 : ℕ) : ℂ)) = 1 - β - γ by push_cast; ring,
        show (2 + x - γ - ((1 : ℕ) : ℂ)) = 1 + x - γ by push_cast; ring]
      exact heu
    have hF0 : paperFn β γ x 0 c =
        (1 - c) ^ (β - 1) * ordinaryHypergeometric (1 - γ) (β + x) (2 + x - γ) c := by
      have heu := Complex.ordinaryHypergeometric_euler_transform (x + 1) (2 - β - γ)
        (c := 2 + x - γ) (fun k h0 ↦ hγx (k + 2) (by push_cast; linear_combination -h0)) hc1
      rw [show (2 + x - γ) - (x + 1) - (2 - β - γ) = β - 1 by ring,
        show (2 + x - γ) - (x + 1) = 1 - γ by ring,
        show (2 + x - γ) - (2 - β - γ) = β + x by ring] at heu
      rw [paperFn_apply, Nat.cast_zero, sub_zero, sub_zero]
      exact heu
    have hwr := ordinaryHypergeometric_wronskian_shift_ae γ (1 - β - x) (r := γ - x) (z := c)
      (fun k h0 ↦ hγx (-(k : ℤ)) (by push_cast; linear_combination h0))
      (fun k h0 ↦ hγx ((k : ℤ) + 1) (by push_cast; linear_combination -h0)) hc1
    rw [show (1 : ℂ) - (1 - β - x) = β + x by ring,
      show (1 : ℂ) - (γ - x) = 1 + x - γ by ring,
      show γ * ((γ - x) - (1 - β - x)) / ((γ - x) * (γ - x - 1)) =
        γ * (γ + β - 1) / ((γ - x - 1) * (γ - x)) by ring,
      show (2 : ℂ) - (γ - x) = 2 + x - γ by ring] at hwr
    have h1 : γ - x - 1 ≠ 0 := by simpa using hγx 1
    have h0 : γ - x ≠ 0 := by simpa using hγx 0
    have hwr' : paperGn β γ x 0 c * ordinaryHypergeometric (-γ) (β + x) (1 + x - γ) c *
          ((γ - x - 1) * (γ - x)) -
        c * γ * (γ + β - 1) *
          ordinaryHypergeometric (1 - γ) (β + x) (2 + x - γ) c * paperGn β γ x 1 c =
        (γ - x - 1) * (γ - x) := by
      rw [paperGn_apply, paperGn_apply, Nat.cast_zero, add_zero, add_zero, Nat.cast_one]
      generalize ordinaryHypergeometric γ (1 - β - x) (γ - x) c = G0 at hwr ⊢
      generalize ordinaryHypergeometric (γ + 1) (1 - β - x) (γ - x + 1) c = G1 at hwr ⊢
      generalize ordinaryHypergeometric (-γ) (β + x) (1 + x - γ) c = H1 at hwr ⊢
      generalize ordinaryHypergeometric (1 - γ) (β + x) (2 + x - γ) c = H0 at hwr ⊢
      field_simp [h1, h0] at hwr
      linear_combination hwr
    have hcpow := cpow_one_sub_mul_cpow_sub_one hc1 β
    dsimp only [u, hrAmpA, hrAmpB, hrAmpACoeff, hrAmpBCoeff]
    simp only [pow_zero, one_mul, ascPochhammer_zero, eval_one, ascPochhammer_succ_eval, zero_add]
    rw [hF1, hF0]
    generalize paperGn β γ x 0 c = G0 at hwr' ⊢
    generalize paperGn β γ x 1 c = G1 at hwr' ⊢
    generalize ordinaryHypergeometric (-γ) (β + x) (1 + x - γ) c = H1 at hwr' ⊢
    generalize ordinaryHypergeometric (1 - γ) (β + x) (2 + x - γ) c = H0 at hwr' ⊢
    field_simp [h1, h0]
    linear_combination (G0 * H1 * (γ - x - 1) * (γ - x) - c * γ * (γ + β - 1) * H0 * G1) *
      hcpow + hwr'
  have heq := (eq_mul_eval_assocMeixner_of_recurrence β hc0 γ x u hrec n).symm
  rw [hu0, one_mul] at heq
  rw [heq]
  dsimp only [u, hrAmpA, hrAmpB, hrAmpACoeff, hrAmpBCoeff]
  ring

/-- **Euler-transformed quadratic-form representation (`(5.35)`, `main.tex:990-1013`)**:
for `c ≠ 0`, `‖c‖ < 1`, and `γ - x ∉ ℤ`, cancels `(1 - c) ^ (1 - β)` from `\eqref{HR_AMP}`. -/
theorem eval_assocMeixner_eq_euler_QF (β : ℂ) {c : ℂ} (hc0 : c ≠ 0) (hc1 : ‖c‖ < 1) (γ x : ℂ)
    (hγx : ∀ k : ℤ, γ - x - (k : ℂ) ≠ 0) (n : ℕ) :
    (assocMeixner β c γ n).eval x =
      c⁻¹ ^ n * (ascPochhammer ℂ n).eval (γ - x) *
          ordinaryHypergeometric (-γ - n) (β + x) (1 + x - γ - n) c *
          ordinaryHypergeometric γ (1 - β - x) (γ - x) c -
        c * ((ascPochhammer ℂ (n + 1)).eval γ *
            (ascPochhammer ℂ (n + 1)).eval (γ + β - 1) /
            (ascPochhammer ℂ (n + 2)).eval (γ - x - 1)) *
          ordinaryHypergeometric (-x) (β + γ + n) (1 + γ - x + n) c *
          ordinaryHypergeometric (x + 1) (2 - β - γ) (2 + x - γ) c := by
  rw [eval_assocMeixner_eq_HR_AMP β hc0 hc1 γ x hγx n]
  have hF : paperFn β γ x (n + 1) c =
      (1 - c) ^ (β - 1) * ordinaryHypergeometric (-γ - n) (β + x) (1 + x - γ - n) c := by
    have heu := Complex.ordinaryHypergeometric_euler_transform (x + 1) (1 - β - γ - n)
      (c := 1 + x - γ - n)
      (fun k h0 ↦ hγx ((k : ℤ) + 1 - n) (by push_cast; linear_combination -h0)) hc1
    rw [show (1 + x - γ - n) - (x + 1) - (1 - β - γ - n) = β - 1 by ring,
      show (1 + x - γ - n) - (x + 1) = -γ - n by ring,
      show (1 + x - γ - n) - (1 - β - γ - n) = β + x by ring] at heu
    rw [paperFn_apply, show 2 - β - γ - ((n + 1 : ℕ) : ℂ) = 1 - β - γ - n by push_cast; ring,
      show 2 + x - γ - ((n + 1 : ℕ) : ℂ) = 1 + x - γ - n by push_cast; ring]
    exact heu
  have hG : paperGn β γ x (n + 1) c =
      (1 - c) ^ (β - 1) * ordinaryHypergeometric (-x) (β + γ + n) (1 + γ - x + n) c := by
    have heu := Complex.ordinaryHypergeometric_euler_transform (γ + 1 + n) (1 - β - x)
      (c := γ - x + 1 + n)
      (fun k h0 ↦ hγx (-((n + 1 + k : ℕ) : ℤ)) (by push_cast; linear_combination h0)) hc1
    rw [show (γ - x + 1 + n) - (γ + 1 + n) - (1 - β - x) = β - 1 by ring,
      show (γ - x + 1 + n) - (γ + 1 + n) = -x by ring,
      show (γ - x + 1 + n) - (1 - β - x) = β + γ + n by ring,
      show γ - x + 1 + (n : ℂ) = 1 + γ - x + n by ring] at heu
    rw [paperGn_apply, show γ + ((n + 1 : ℕ) : ℂ) = γ + 1 + n by push_cast; ring,
      show γ - x + ((n + 1 : ℕ) : ℂ) = 1 + γ - x + n by push_cast; ring]
    exact heu
  have hcpow := cpow_one_sub_mul_cpow_sub_one hc1 β
  rw [hF, hG, paperGn_apply, paperFn_apply]
  simp only [Nat.cast_zero, add_zero, sub_zero]
  generalize ordinaryHypergeometric (-γ - n) (β + x) (1 + x - γ - n) c = H1
  generalize ordinaryHypergeometric γ (1 - β - x) (γ - x) c = H2
  generalize ordinaryHypergeometric (-x) (β + γ + n) (1 + γ - x + n) c = H3
  generalize ordinaryHypergeometric (x + 1) (2 - β - γ) (2 + x - γ) c = H4
  linear_combination (c⁻¹ ^ n * (ascPochhammer ℂ n).eval (γ - x) * H1 * H2 -
    c * ((ascPochhammer ℂ (n + 1)).eval γ * (ascPochhammer ℂ (n + 1)).eval (γ + β - 1) /
      (ascPochhammer ℂ (n + 2)).eval (γ - x - 1)) * H3 * H4) * hcpow

end Papers.arxiv_2103_08367

end
