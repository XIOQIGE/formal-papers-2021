module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Serkh, Vladimir Rokhlin, "A Provably
   Componentwise Backward Stable $O(n^2)$ QR Algorithm for the Diagonalization of Colleague
   Matrices", arXiv:2102.12186 (v1), https://arxiv.org/abs/2102.12186. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ColleagueMatrix

import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
/-!
# Backward Stability of Chebyshev Rootfinding via Colleague Matrix Linearizations

Componentwise perturbation bounds for Good's colleague matrix linearization, scaling invariance for
non-monic Chebyshev series, and backward stability of Chebyshev rootfinding (`arXiv:2102.12186v1`,
Section 2.2).

## Formalization notes
- In `arXiv:2102.12186v1`, Theorem 2.6, the stated bound `ε_n + ε_q + ‖c‖ ε_A` omits `‖c‖` on `ε_n`
  from `δe_n q^*`: `counterexample_thm_coefbnds_unscaled_en` disproves any `c`-independent constant
  on `n = 2`, and `thm_coefbnds` proves the repaired bound `ε_q + ‖c‖ (ε_n + ε_A)`.
-/

public section
namespace Papers.arxiv_2102_12186
open Matrix Polynomial.Chebyshev
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Full Chebyshev Coefficient Vector and Euclidean Norm Helpers -/
/-- Full Chebyshev coefficient vector `(c_0, ..., c_{n-1}, 1)` of `monicChebyshevCombo c`. -/
def fullChebyshevCoeff {n : ℕ} (c : Fin n → ℂ) : Fin (n + 1) → ℂ := Fin.snoc c 1
/-- Definitional unfolding of `fullChebyshevCoeff`. -/
theorem fullChebyshevCoeff_def {n : ℕ} (c : Fin n → ℂ) : fullChebyshevCoeff c = Fin.snoc c 1 := by
  rfl
/-- Initial entries of `fullChebyshevCoeff c` agree with `c`. -/
@[simp, grind =] theorem fullChebyshevCoeff_castSucc {n : ℕ} (c : Fin n → ℂ) (j : Fin n) :
    fullChebyshevCoeff c j.castSucc = c j := by simp [fullChebyshevCoeff]
/-- Leading entry of `fullChebyshevCoeff c` equals `1`. -/
@[simp, grind =] theorem fullChebyshevCoeff_last {n : ℕ} (c : Fin n → ℂ) :
    fullChebyshevCoeff c (Fin.last n) = 1 := by simp [fullChebyshevCoeff]
/-- Evaluating `chebyshevCombo` on `fullChebyshevCoeff c` recovers `monicChebyshevCombo c`. -/
@[simp, grind =] theorem chebyshevCombo_fullChebyshevCoeff {n : ℕ} (c : Fin n → ℂ) :
    chebyshevCombo (fullChebyshevCoeff c) = monicChebyshevCombo c := by
  rw [chebyshevCombo_def, Fin.sum_univ_castSucc, monicChebyshevCombo_def, add_comm]; simp
private lemma norm_sq_toLp_eq_sum {m} (v : Fin m → ℂ) : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  by rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
/-- Squared Euclidean norm identity `‖fullChebyshevCoeff c‖₂² = ‖c‖₂² + 1`. -/
theorem norm_sq_fullChebyshevCoeff {n : ℕ} (c : Fin n → ℂ) :
    ‖WithLp.toLp 2 (fullChebyshevCoeff c)‖ ^ 2 = ‖WithLp.toLp 2 c‖ ^ 2 + 1 := by
  rw [norm_sq_toLp_eq_sum, norm_sq_toLp_eq_sum, Fin.sum_univ_castSucc]; simp
/-- The full Chebyshev coefficient vector of a monic Chebyshev polynomial has norm at least `1`. -/
theorem one_le_norm_fullChebyshevCoeff {n : ℕ} (c : Fin n → ℂ) :
    1 ≤ ‖WithLp.toLp 2 (fullChebyshevCoeff c)‖ := by
  rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), one_pow, norm_sq_fullChebyshevCoeff]
  linarith [sq_nonneg ‖WithLp.toLp 2 c‖]
/-- The lower-degree coefficient norm `‖c‖₂` is bounded by `‖fullChebyshevCoeff c‖₂`. -/
theorem norm_toLp_le_norm_fullChebyshevCoeff {n : ℕ} (c : Fin n → ℂ) :
    ‖WithLp.toLp 2 c‖ ≤ ‖WithLp.toLp 2 (fullChebyshevCoeff c)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_fullChebyshevCoeff]; linarith
private lemma norm_colleagueVec_le_full {n : ℕ} (c : Fin n → ℂ) :
    ‖WithLp.toLp 2 (colleagueVec c)‖ ≤ ‖WithLp.toLp 2 (fullChebyshevCoeff c)‖ :=
  (norm_toLp_colleagueVec_le c).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (by linarith [(Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.sqrt 2 ≤ 2)])).trans
      (norm_toLp_le_norm_fullChebyshevCoeff c))
private lemma norm_single_one {m : ℕ} (i : Fin m) :
    ‖WithLp.toLp 2 (Pi.single i 1 : Fin m → ℂ)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_toLp_eq_sum, Finset.sum_eq_single i
    (fun j _ h ↦ by simp [Pi.single_eq_of_ne h]) (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
private lemma norm_star_dotProduct_le {m : ℕ} (u v : Fin m → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  rw [show star u ⬝ᵥ v = @inner ℂ (EuclideanSpace ℂ (Fin m)) _ (WithLp.toLp 2 u) (WithLp.toLp 2 v)
    by rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]]; exact norm_inner_le_norm _ _
private lemma replicateCol_mulVec {m : ℕ} (R : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) :
    replicateCol (Fin 1) (R *ᵥ v) = R * replicateCol (Fin 1) v := by
  ext i j; simp [Matrix.mul_apply, mulVec, dotProduct]
private lemma norm_toLp_mulVec_le {m : ℕ} (R : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) :
    ‖WithLp.toLp 2 (R *ᵥ v)‖ ≤ ‖R‖ * ‖WithLp.toLp 2 v‖ := by
  rw [← frobenius_norm_replicateCol (ι := Fin 1), ← frobenius_norm_replicateCol (ι := Fin 1) v,
    replicateCol_mulVec]; exact frobenius_norm_mul R _

/-! ### 2. Discrete Bernstein-Ellipse Orthogonality and Coefficient Bound -/
private lemma sum_pow_eq_zero {N : ℕ} {ξ : ℂ} (h1 : ξ ^ N = 1) (hne : ξ ≠ 1) :
    ∑ k : Fin N, ξ ^ (k : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range]; refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hne)
  rw [geom_sum_mul, h1, sub_self]
private noncomputable def bernsteinRoot (N : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I)
private lemma norm_bernsteinRoot (N : ℕ) : ‖bernsteinRoot N‖ = 1 := Complex.norm_exp_ofReal_mul_I _
private lemma star_mul_self {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  simp [RCLike.star_def, RCLike.conj_mul, hz]
private lemma bernsteinRoot_pow_self {N : ℕ} (hN : 0 < N) : (bernsteinRoot N) ^ N = 1 := by
  rw [bernsteinRoot, ← Complex.exp_nat_mul, ← mul_assoc, show (N : ℂ) *
    ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) = (2 * Real.pi : ℂ) by
      exact_mod_cast mul_div_cancel₀ (2 * Real.pi) (Nat.cast_ne_zero.mpr hN.ne'),
    Complex.exp_two_pi_mul_I]
private lemma bernsteinRoot_pow_ne_one {N d : ℕ} (hd0 : 0 < d) (hdN : d < N) :
    (bernsteinRoot N) ^ d ≠ 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_trans hd0 hdN); intro h1
  rw [bernsteinRoot, ← Complex.exp_nat_mul] at h1; obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
  have him := congr_arg Complex.im hm
  rw [show (d : ℂ) * (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      (((d : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show (m : ℂ) * (2 * Real.pi * Complex.I) =
      (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.mul_I_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_re] at him
  have hdiv : (d : ℝ) / (N : ℝ) = (m : ℝ) := mul_right_cancel₀
    (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linear_combination him)
  have hd_int : (d : ℤ) = m * (N : ℤ) := (by exact_mod_cast (div_eq_iff hN_pos.ne').mp hdiv)
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · have := mul_nonpos_of_nonpos_of_nonneg hm_neg.le (by omega : (0 : ℤ) ≤ N); omega
  · omega
  · have := le_mul_of_one_le_left (by omega : (0 : ℤ) ≤ N) hm_pos; omega
private lemma sum_star_pow_mul_pow_lt {N : ℕ} (hN : 0 < N) {m₁ m₂ : Fin N}
    (hlt : (m₁ : ℕ) < (m₂ : ℕ)) : (∑ k : Fin N, star ((bernsteinRoot N) ^ ((k : ℕ) * (m₁ : ℕ))) *
      (bernsteinRoot N) ^ ((k : ℕ) * (m₂ : ℕ))) = 0 := by
  set ζ := bernsteinRoot N; let d := (m₂ : ℕ) - (m₁ : ℕ)
  have hunit (p : ℕ) : star (ζ ^ p) * ζ ^ p = 1 := star_mul_self (by simp [ζ, norm_bernsteinRoot])
  simp_rw [show ∀ k : Fin N, star (ζ ^ ((k : ℕ) * (m₁ : ℕ))) * ζ ^ ((k : ℕ) * (m₂ : ℕ)) =
    (ζ ^ d) ^ (k : ℕ) from fun k ↦ by
      rw [show (k : ℕ) * (m₂ : ℕ) = (k : ℕ) * (m₁ : ℕ) + (k : ℕ) * d by
        dsimp [d]; rw [← mul_add, Nat.add_sub_of_le hlt.le],
        pow_add, ← mul_assoc, hunit, one_mul, mul_comm (k : ℕ) d, pow_mul]]
  exact sum_pow_eq_zero (by rw [← pow_mul, mul_comm, pow_mul, bernsteinRoot_pow_self hN, one_pow])
    (bernsteinRoot_pow_ne_one (by have := m₂.isLt; omega) (by have := m₂.isLt; omega))
private lemma sum_star_pow_bernsteinRoot {N : ℕ} (hN : 0 < N) (m₁ m₂ : Fin N) :
    (∑ k : Fin N, star ((bernsteinRoot N) ^ ((k : ℕ) * (m₁ : ℕ))) *
      (bernsteinRoot N) ^ ((k : ℕ) * (m₂ : ℕ))) = if m₁ = m₂ then (N : ℂ) else 0 := by
  rcases lt_trichotomy (m₁ : ℕ) (m₂ : ℕ) with hlt | heq | hgt
  · rw [ite_eq_right (Fin.ne_of_val_ne hlt.ne)]; exact sum_star_pow_mul_pow_lt hN hlt
  · have hm : m₁ = m₂ := Fin.ext heq; subst hm; rw [ite_eq_left rfl]
    simp_rw [show ∀ p : ℕ, star ((bernsteinRoot N) ^ p) * (bernsteinRoot N) ^ p = 1 from fun p ↦
      star_mul_self (by rw [norm_pow, norm_bernsteinRoot, one_pow])]; simp
  · rw [ite_eq_right (Fin.ne_of_val_ne hgt.ne'), ← star_zero, ← sum_star_pow_mul_pow_lt hN hgt,
      star_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [star_mul', star_star, mul_comm]
private noncomputable def bernsteinRadius (n : ℕ) : ℝ := 1 + 1 / (n : ℝ)
private noncomputable def bernsteinCircle (n : ℕ) (k : Fin (2 * n)) : ℂ :=
  (bernsteinRadius n : ℂ) * (bernsteinRoot (2 * n)) ^ (k : ℕ)
private noncomputable def bernsteinNode (n : ℕ) (k : Fin (2 * n)) : ℂ :=
  (bernsteinCircle n k + (bernsteinCircle n k)⁻¹) / 2
private lemma bernsteinRadius_gt_one {n : ℕ} (hn : 0 < n) : 1 < bernsteinRadius n := by
  rw [bernsteinRadius]; linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
private lemma one_add_pow_lt_three {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / (n : ℝ)) : (1 + x) ^ m < 3 := by
  have h1 : (1 + x) ^ m ≤ (1 + 1 / (n : ℝ)) ^ n :=
    (pow_le_pow_left₀ (by linarith) (by linarith) m).trans
      (pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]) hm)
  have hexp := Real.add_one_le_exp (1 / (n : ℝ)); rw [add_comm] at hexp
  exact lt_of_le_of_lt (h1.trans ((pow_le_pow_left₀ (by positivity) hexp n).trans_eq
    ((Real.exp_nat_mul _ n).symm.trans (congr_arg Real.exp
      (mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne')))))) Real.exp_one_lt_three
private lemma norm_bernsteinCircle {n : ℕ} (hn : 0 < n) (k : Fin (2 * n)) :
    ‖bernsteinCircle n k‖ = bernsteinRadius n := by
  rw [bernsteinCircle, norm_mul, Complex.norm_real, Real.norm_of_nonneg (lt_trans zero_lt_one
    (bernsteinRadius_gt_one hn)).le, norm_pow, norm_bernsteinRoot, one_pow, mul_one]
private lemma bernsteinCircle_ne_zero {n : ℕ} (hn : 0 < n) (k : Fin (2 * n)) :
    bernsteinCircle n k ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_bernsteinCircle hn]; linarith [bernsteinRadius_gt_one hn]
private lemma bernsteinCircle_inv {n} (hn : 0 < n) (k : Fin (2 * n)) : (bernsteinCircle n k)⁻¹ =
    (((bernsteinRadius n)⁻¹ : ℝ) : ℂ) * star ((bernsteinRoot (2 * n)) ^ (k : ℕ)) := by
  have hρ_pos : 0 < bernsteinRadius n := lt_trans zero_lt_one (bernsteinRadius_gt_one hn)
  let u := (bernsteinRoot (2 * n)) ^ (k : ℕ); have huu : u * star u = 1 := by
    rw [mul_comm]; exact star_mul_self (by rw [norm_pow, norm_bernsteinRoot, one_pow])
  refine inv_eq_of_mul_eq_one_right ?_; rw [show bernsteinCircle n k *
    ((((bernsteinRadius n)⁻¹ : ℝ) : ℂ) * star u) = ((bernsteinRadius n * (bernsteinRadius n)⁻¹ :
      ℝ) : ℂ) * (u * star u) by dsimp [bernsteinCircle, u]; push_cast; ring,
    mul_inv_cancel₀ hρ_pos.ne', huu]; simp
private lemma sum_star_eval_T_bernsteinNode {n : ℕ} (hn : 2 ≤ n) (j₁ j₂ : Fin n) :
    (∑ k : Fin (2 * n), star ((T ℂ j₁).eval (bernsteinNode n k)) *
      (T ℂ j₂).eval (bernsteinNode n k)) = if j₁ = j₂ then
    ((n : ℝ) * ((bernsteinRadius n) ^ (2 * (j₁ : ℕ)) + ((bernsteinRadius n)⁻¹) ^ (2 * (j₁ : ℕ)) +
      if (j₁ : ℕ) = 0 then 2 else 0) / 2 : ℝ) else 0 := by
  have hN : 0 < 2 * n := (by omega); set ζ := bernsteinRoot (2 * n); set ρ := bernsteinRadius n
  let a (j : Fin n) : ℂ := ((ρ ^ (j : ℕ) : ℝ) : ℂ)
  let b (j : Fin n) : ℂ := (((ρ⁻¹) ^ (j : ℕ) : ℝ) : ℂ)
  have heval (j : Fin n) (k : Fin (2 * n)) : (T ℂ j).eval (bernsteinNode n k) =
      (a j * ζ ^ ((k : ℕ) * (j : ℕ)) + b j * star (ζ ^ ((k : ℕ) * (j : ℕ)))) / 2 := by
    have h1 := eval_T_half_add_inv (bernsteinCircle_ne_zero (by omega) k) j
    dsimp only [bernsteinNode] at h1 ⊢; rw [h1]; congr 1
    have hw1 : (bernsteinCircle n k) ^ (j : ℕ) = a j * ζ ^ ((k : ℕ) * (j : ℕ)) := (by
      rw [bernsteinCircle, mul_pow, ← pow_mul]; dsimp [a]; push_cast; rfl)
    have hw2 : ((bernsteinCircle n k)⁻¹) ^ (j : ℕ) = b j * star (ζ ^ ((k : ℕ) * (j : ℕ))) := (by
      rw [bernsteinCircle_inv (by omega) k, mul_pow, ← star_pow, ← pow_mul]; dsimp [b]
      push_cast; rfl); rw [hw1, hw2]
  simp_rw [heval]; have hexpand (k : Fin (2 * n)) :
      star ((a j₁ * ζ ^ ((k : ℕ) * (j₁ : ℕ)) + b j₁ * star (ζ ^ ((k : ℕ) * (j₁ : ℕ)))) / 2) *
        ((a j₂ * ζ ^ ((k : ℕ) * (j₂ : ℕ)) + b j₂ * star (ζ ^ ((k : ℕ) * (j₂ : ℕ)))) / 2) =
      (1 / 4 : ℂ) * (a j₁ * a j₂ * (star (ζ ^ ((k : ℕ) * (j₁ : ℕ))) * ζ ^ ((k : ℕ) * (j₂ : ℕ))) +
        b j₁ * b j₂ * (star (ζ ^ ((k : ℕ) * (j₂ : ℕ))) * ζ ^ ((k : ℕ) * (j₁ : ℕ))) +
        a j₁ * b j₂ * star (ζ ^ ((k : ℕ) * (j₁ : ℕ)) * ζ ^ ((k : ℕ) * (j₂ : ℕ))) +
        b j₁ * a j₂ * (ζ ^ ((k : ℕ) * (j₁ : ℕ)) * ζ ^ ((k : ℕ) * (j₂ : ℕ)))) := by
    have ⟨ha₁, hb₁⟩ : star (a j₁) = a j₁ ∧ star (b j₁) = b j₁ := ⟨by simp [a], by simp [b]⟩
    have hu12 : star (ζ ^ ((k : ℕ) * (j₁ : ℕ))) * star (ζ ^ ((k : ℕ) * (j₂ : ℕ))) =
        star (ζ ^ ((k : ℕ) * (j₁ : ℕ)) * ζ ^ ((k : ℕ) * (j₂ : ℕ))) := by rw [star_mul', mul_comm]
    rw [star_div₀, star_ofNat, star_add, star_mul', star_mul', star_star, ha₁, hb₁]
    linear_combination (1 / 4 : ℂ) * a j₁ * b j₂ * hu12
  simp_rw [hexpand, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← star_sum]
  let emb : Fin n ↪ Fin (2 * n) := Fin.castLEEmb (by omega)
  have horth (i₁ i₂ : Fin n) : (∑ k : Fin (2 * n), star (ζ ^ ((k : ℕ) * (i₁ : ℕ))) *
      ζ ^ ((k : ℕ) * (i₂ : ℕ))) = if i₁ = i₂ then ((2 * n : ℕ) : ℂ) else 0 := by
    simpa [emb] using sum_star_pow_bernsteinRoot hN (emb i₁) (emb i₂)
  have horth3 : (∑ k : Fin (2 * n), ζ ^ ((k : ℕ) * (j₁ : ℕ)) * ζ ^ ((k : ℕ) * (j₂ : ℕ))) =
      if (j₁ : ℕ) = 0 ∧ (j₂ : ℕ) = 0 then ((2 * n : ℕ) : ℂ) else 0 := by
    simp_rw [show ∀ k : Fin (2 * n), ζ ^ ((k : ℕ) * (j₁ : ℕ)) * ζ ^ ((k : ℕ) * (j₂ : ℕ)) =
      (ζ ^ ((j₁ : ℕ) + (j₂ : ℕ))) ^ (k : ℕ) from fun _ ↦ by
        rw [← pow_add, ← mul_add, mul_comm, pow_mul]]
    by_cases h00 : (j₁ : ℕ) = 0 ∧ (j₂ : ℕ) = 0
    · rw [ite_eq_left h00, h00.1, h00.2]; simp
    · rw [ite_eq_right h00]; exact sum_pow_eq_zero
        (by rw [← pow_mul, mul_comm, pow_mul, bernsteinRoot_pow_self hN, one_pow])
        (bernsteinRoot_pow_ne_one (by omega) (by have := j₁.isLt; have := j₂.isLt; omega))
  have horth2 : (∑ k : Fin (2 * n), star (ζ ^ ((k : ℕ) * (j₂ : ℕ))) *
      ζ ^ ((k : ℕ) * (j₁ : ℕ))) = if j₁ = j₂ then ((2 * n : ℕ) : ℂ) else 0 := by
    rw [horth j₂ j₁]; by_cases h : j₁ = j₂
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  rw [horth j₁ j₂, horth2, horth3]; by_cases hj : j₁ = j₂
  · subst hj; rw [ite_eq_left rfl]; by_cases hj0 : (j₁ : ℕ) = 0
    · simp [a, b, hj0]; ring
    · rw [ite_eq_right (by simp [hj0] : ¬((j₁ : ℕ) = 0 ∧ (j₁ : ℕ) = 0)), ite_eq_right hj0]
      simp only [a, b, star_zero, mul_zero, add_zero]; push_cast
      rw [← pow_add, ← pow_add, ← two_mul]; ring
  · simp [hj, show ¬((j₁ : ℕ) = 0 ∧ (j₂ : ℕ) = 0) from
      fun ⟨h1, h2⟩ ↦ hj (Fin.ext (h1.trans h2.symm))]
private lemma norm_toLp_le_two_mul_bernstein {n : ℕ} (hn : 2 ≤ n) (δc : Fin n → ℂ) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ k, ‖∑ j, δc j * (T ℂ j).eval (bernsteinNode n k)‖ ≤ B) :
    ‖WithLp.toLp 2 δc‖ ≤ 2 * B := by
  let w : Fin n → ℝ := fun j ↦ ((n : ℝ) * ((bernsteinRadius n) ^ (2 * (j : ℕ)) +
    ((bernsteinRadius n)⁻¹) ^ (2 * (j : ℕ)) + if (j : ℕ) = 0 then 2 else 0) / 2)
  have hparseval : (∑ k : Fin (2 * n),
      ‖∑ j : Fin n, δc j * (T ℂ j).eval (bernsteinNode n k)‖ ^ 2) = ∑ j, ‖δc j‖ ^ 2 * w j := by
    apply Complex.ofReal_injective; have hnsq' (z : ℂ) : (‖z‖ : ℂ) ^ 2 = star z * z := by
      rw [RCLike.star_def, RCLike.conj_mul]; rfl
    rw [Complex.ofReal_sum, Complex.ofReal_sum]; simp_rw [Complex.ofReal_mul, Complex.ofReal_pow,
      hnsq', star_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner (j₁ : Fin n) : (∑ k : Fin (2 * n), ∑ j₂ : Fin n,
        star (δc j₁ * (T ℂ j₁).eval (bernsteinNode n k)) *
          (δc j₂ * (T ℂ j₂).eval (bernsteinNode n k))) =
        ∑ j₂ : Fin n, (star (δc j₁) * δc j₂) * ∑ k : Fin (2 * n),
          star ((T ℂ j₁).eval (bernsteinNode n k)) * (T ℂ j₂).eval (bernsteinNode n k) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul']; ring
    simp_rw [hinner, sum_star_eval_T_bernsteinNode hn]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_; rw [Finset.sum_eq_single j₁
      (fun j₂ _ hj₂ ↦ by simp [hj₂.symm]) (fun h ↦ absurd (Finset.mem_univ j₁) h), ite_eq_left rfl]
  have hw_ge (j : Fin n) : (n : ℝ) ≤ w j := by
    dsimp [w]; let x : ℝ := (bernsteinRadius n) ^ (2 * (j : ℕ))
    have hx_pos : 0 < x := pow_pos (lt_trans zero_lt_one (bernsteinRadius_gt_one (by omega))) _
    rw [show ((bernsteinRadius n)⁻¹) ^ (2 * (j : ℕ)) = x⁻¹ from inv_pow _ _]
    have hsq : 0 ≤ (x - 1) ^ 2 / x := div_nonneg (sq_nonneg _) hx_pos.le
    have hamgm : 2 ≤ x + x⁻¹ := by linarith [show x + x⁻¹ - 2 = (x - 1) ^ 2 / x by field_simp; ring]
    have hite : (0 : ℝ) ≤ if (j : ℕ) = 0 then 2 else 0 := by split_ifs <;> norm_num
    nlinarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr (by omega)]
  have hlower : (n : ℝ) * ‖WithLp.toLp 2 δc‖ ^ 2 ≤ ∑ j : Fin n, ‖δc j‖ ^ 2 * w j := by
    rw [norm_sq_toLp_eq_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hw_ge j) (sq_nonneg ‖δc j‖)
  have hcomb := hlower.trans (hparseval ▸ ((Finset.sum_le_sum fun k _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hB k) 2).trans
      (by simp [Nat.cast_mul] : ∑ _k : Fin (2 * n), B ^ 2 ≤ (2 * (n : ℝ)) * B ^ 2)))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    (by nlinarith [sq_nonneg B, show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr (by omega)])

/-! ### 3. Matrix Determinant Lemma, Hadamard Inequality, and Resolvent Perturbations -/
private lemma mul_vecMulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x v : Fin n → ℂ) :
    M * vecMulVec x v = vecMulVec (M *ᵥ x) v := by
  ext i j; simp [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]
private lemma det_sub_vecMulVec {n : ℕ} {M Minv : Matrix (Fin n) (Fin n) ℂ} (hM : M * Minv = 1)
    (u v : Fin n → ℂ) : (M - vecMulVec u v).det = M.det - v ⬝ᵥ (M.adjugate *ᵥ u) := by
  rw [show M - vecMulVec u v = M * (1 - vecMulVec (Minv *ᵥ u) v) by
    rw [mul_sub, mul_one, mul_vecMulVec, mulVec_mulVec, hM, one_mulVec], det_mul,
    TauCeti.det_one_sub_vecMulVec, mul_sub, mul_one, adjugate_eq_det_smul_of_mul_eq_one hM,
    smul_mulVec, dotProduct_smul, smul_eq_mul]
private lemma frobenius_norm_unitary_mul {n} {ι : Type*} [Fintype ι] {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitaryGroup (Fin n) ℂ) (Y : Matrix (Fin n) ι ℂ) : ‖U * Y‖ = ‖Y‖ := by
  classical
  have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have htr (B : Matrix (Fin n) ι ℂ) : ((‖B‖ ^ 2 : ℝ) : ℂ) = (Bᴴ * B).trace := by
    rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective ?_)
  rw [htr, htr, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
private lemma norm_toLp_unitary_mulVec {n} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ unitaryGroup (Fin n) ℂ) (v) : ‖WithLp.toLp 2 (Q *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
  rw [← frobenius_norm_replicateCol (ι := Fin 1), ← frobenius_norm_replicateCol (ι := Fin 1) v,
    replicateCol_mulVec]; exact frobenius_norm_unitary_mul hQ _
private lemma norm_det_of_mem_unitaryGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ unitaryGroup (Fin n) ℂ) : ‖Q.det‖ = 1 := by
  have hdet := congr_arg Matrix.det (show Qᴴ * Q = 1 by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ)
  rw [det_mul, det_conjTranspose, det_one, RCLike.star_def, RCLike.conj_mul] at hdet
  have hsq : ‖Q.det‖ ^ 2 = 1 := Complex.ofReal_injective (by push_cast; simpa using hdet)
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
private lemma norm_det_le_prod_col_norm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    ‖X.det‖ ≤ ∏ j : Fin n, ‖WithLp.toLp 2 (fun i ↦ X i j)‖ := by
  obtain ⟨Q, hQ, R_up, hR_trap, _, rfl⟩ := exists_qr_factorization X
  rw [det_mul, norm_mul, norm_det_of_mem_unitaryGroup hQ, one_mul,
    det_of_isUpperTriangular (isUpperTrapezoidal_iff_isUpperTriangular.mp hR_trap), norm_prod]
  gcongr with j; rw [show (fun i ↦ (Q * R_up) i j) = Q *ᵥ (fun i ↦ R_up i j) by
    ext i; simp [Matrix.mul_apply, mulVec, dotProduct], norm_toLp_unitary_mulVec hQ]
  exact PiLp.norm_apply_le (WithLp.toLp 2 (fun i ↦ R_up i j)) j
private lemma norm_col_le {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    ‖WithLp.toLp 2 (fun i ↦ R i j)‖ ≤ ‖R‖ := by
  rw [show (fun i ↦ R i j) = R *ᵥ Pi.single j 1 by ext; simp [mulVec, dotProduct, Pi.single_apply]]
  simpa [norm_single_one] using norm_toLp_mulVec_le R (Pi.single j 1 : Fin n → ℂ)
private lemma sum_range_telescope {α : Type*} [AddCommGroup α] (g : ℕ → α) (n : ℕ) :
    ∑ m ∈ Finset.range n, (g (m + 1) - g m) = g n - g 0 := by
  induction n with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; abel
private lemma norm_det_one_sub_le {n : ℕ} (hn : 2 ≤ n) {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : ‖R‖ ≤ 1 / (4 * (n : ℝ))) : ‖(1 - R).det - 1‖ ≤ 3 * (n : ℝ) * ‖R‖ := by
  let I_n : Matrix (Fin n) (Fin n) ℂ := 1; let G : ℕ → Matrix (Fin n) (Fin n) ℂ := fun m ↦
    of fun i j ↦ if (j : ℕ) < m then (1 - R) i j else I_n i j
  have ⟨hG0, hGn⟩ : G 0 = 1 ∧ G n = 1 - R := ⟨by ext; simp [G, I_n], by ext i j; simp [G, j.isLt]⟩
  have hstep {m : ℕ} (hm : m < n) : ‖(G (m + 1)).det - (G m).det‖ ≤ 3 * ‖R‖ := by
    let jm : Fin n := ⟨m, hm⟩; let H := (G m).updateCol jm (fun i' ↦ -R i' jm)
    have hupd : G (m + 1) = (G m).updateCol jm ((fun i ↦ G m i jm) + (fun i ↦ -R i jm)) := by
      ext i j; by_cases hjm : j = jm
      · subst hjm; simp [G, I_n, jm, updateCol_self, sub_eq_add_neg]
      · simp [G, I_n, updateCol_ne hjm, show ((j : ℕ) < m + 1) ↔ ((j : ℕ) < m) by
          have : (j : ℕ) ≠ m := fun h ↦ hjm (Fin.ext h); omega]
    rw [show (G (m + 1)).det - (G m).det = H.det by
      rw [hupd, det_updateCol_add, updateCol_eq_self, add_sub_cancel_left]]
    refine (norm_det_le_prod_col_norm H).trans ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jm)]
    have hcol_jm : ‖WithLp.toLp 2 (fun i ↦ H i jm)‖ ≤ ‖R‖ := by
      simp only [H, updateCol_self]; rw [show WithLp.toLp 2 (fun i ↦ -R i jm) =
        -WithLp.toLp 2 (fun i ↦ R i jm) from rfl, norm_neg]; exact norm_col_le R jm
    have hcol_other : (∏ j ∈ Finset.univ.erase jm, ‖WithLp.toLp 2 (fun i ↦ H i j)‖) ≤
        (1 + ‖R‖) ^ (n - 1) := by
      have hle : (∏ j ∈ Finset.univ.erase jm, ‖WithLp.toLp 2 (fun i ↦ H i j)‖) ≤
          ∏ _j ∈ Finset.univ.erase jm, (1 + ‖R‖) := by
        gcongr with j hj; simp only [H, updateCol_ne (Finset.ne_of_mem_erase hj), G, of_apply]
        split_ifs
        · rw [show WithLp.toLp 2 (fun i ↦ (1 - R) i j) =
            WithLp.toLp 2 (Pi.single j 1 : Fin n → ℂ) - WithLp.toLp 2 (fun i ↦ R i j) by
            ext i; simp [Matrix.one_apply, eq_comm]]
          exact (norm_sub_le _ _).trans (by rw [norm_single_one]; linarith [norm_col_le R j])
        · rw [show (fun i ↦ I_n i j) = (Pi.single j 1 : Fin n → ℂ) by
            ext i; simp [I_n, Matrix.one_apply, Pi.single_apply, eq_comm], norm_single_one]
          linarith [norm_nonneg R]
      simpa [Finset.card_erase_of_mem (Finset.mem_univ jm)] using hle
    have hR_le : ‖R‖ ≤ 1 / (n : ℝ) :=
      hR.trans (one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (by linarith))
    have hpow_lt : (1 + ‖R‖) ^ (n - 1) ≤ 3 :=
      (one_add_pow_lt_three (by omega) (by omega) (norm_nonneg R) hR_le).le
    exact (mul_le_mul hcol_jm hcol_other (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (norm_nonneg R)).trans (by nlinarith [norm_nonneg R])
  rw [show (1 - R).det - 1 = ∑ m ∈ Finset.range n, ((G (m + 1)).det - (G m).det) by
    rw [sum_range_telescope (fun m ↦ (G m).det) n, hGn, hG0, det_one]]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m hm ↦ hstep (Finset.mem_range.mp hm)).trans
    (by simp [mul_left_comm, mul_assoc]))
private lemma exists_inv_one_sub {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ} (hR : ‖R‖ ≤ 1 / 2) :
    ∃ S : Matrix (Fin n) (Fin n) ℂ, (1 - R) * (1 + S) = 1 ∧ ‖S‖ ≤ 2 * ‖R‖ := by
  have hdet_ne : (1 - R).det ≠ 0 := by
    intro h0; obtain ⟨v, hv_ne, hv0⟩ := exists_mulVec_eq_zero_iff.mpr h0
    have hRv : v = R *ᵥ v := sub_eq_zero.mp (by simpa [sub_mulVec, one_mulVec] using hv0)
    have hv_norm := (congr_arg (fun w ↦ ‖WithLp.toLp 2 w‖) hRv).le.trans
      ((norm_toLp_mulVec_le R v).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _)))
    linarith [norm_pos_iff.mpr (fun h ↦ hv_ne (congr_arg WithLp.ofLp h) : WithLp.toLp 2 v ≠ 0)]
  let S : Matrix (Fin n) (Fin n) ℂ := (1 - R)⁻¹ - 1; have hmul : (1 - R) * (1 + S) = 1 := by
    dsimp [S]; rw [add_sub_cancel, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne)]
  have hS_eq : S = R + R * S := by
    have hexp := (show 1 + S - R - R * S = (1 - R) * (1 + S) by noncomm_ring).trans hmul
    exact (by abel : S = (1 + S - R - R * S) - 1 + (R + R * S)).trans (by rw [hexp]; abel)
  have hS_norm := (congr_arg norm hS_eq).le.trans ((norm_add_le _ _).trans (add_le_add_right
    ((frobenius_norm_mul R S).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg S))) _))
  exact ⟨S, hmul, by linarith⟩

/-! ### 4. Bernstein-Ellipse Colleague Resolvent Bounds and Repaired Perturbation Theorem -/
private lemma dist_bernsteinNode_ge {n : ℕ} (hn : 2 ≤ n) (k : Fin (2 * n)) {μ : ℝ} (hμ : |μ| ≤ 1) :
    1 / (4 * (n : ℝ) ^ 2) ≤ ‖bernsteinNode n k - (μ : ℂ)‖ := by
  have hinv_k := bernsteinCircle_inv (by omega : 0 < n) k
  set ρ := bernsteinRadius n; set u := (bernsteinRoot (2 * n)) ^ (k : ℕ)
  have hρ_pos : 0 < ρ := lt_trans zero_lt_one (bernsteinRadius_gt_one (by omega))
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hu_norm := congr_arg (· ^ 2) (show ‖u‖ = 1 by rw [norm_pow, norm_bernsteinRoot, one_pow])
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, one_pow] at hu_norm
  let a : ℝ := (ρ + ρ⁻¹) / 2; let b : ℝ := (ρ - ρ⁻¹) / 2
  have ⟨hz_re, hz_im⟩ : (bernsteinNode n k).re = a * u.re ∧ (bernsteinNode n k).im = b * u.im :=
    ⟨by rw [bernsteinNode, hinv_k, bernsteinCircle]; dsimp [a]; simp; ring,
      by rw [bernsteinNode, hinv_k, bernsteinCircle]; dsimp [b]; simp; ring⟩
  have hab : b ^ 2 = a ^ 2 - 1 := by dsimp [a, b]; linear_combination -(mul_inv_cancel₀ hρ_pos.ne')
  have hμ_bounds := abs_le.mp hμ; have hure_bounds : -1 ≤ u.re ∧ u.re ≤ 1 :=
    abs_le.mp (by simpa using Real.sqrt_le_sqrt (show u.re ^ 2 ≤ 1 by linarith [sq_nonneg u.im]))
  have ha_ge : 1 / (4 * (n : ℝ) ^ 2) ≤ a - 1 := by
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); rw [show a - 1 =
      1 / (2 * (n : ℝ) * ((n : ℝ) + 1)) by dsimp [a, ρ, bernsteinRadius]; field_simp; ring]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hsq_ge : (a - 1) ^ 2 ≤ ‖bernsteinNode n k - (μ : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, hz_re, hz_im, ← sq]
    rw [mul_pow, hab, show u.im ^ 2 = 1 - u.re ^ 2 by linarith,
      show (a * u.re - μ) ^ 2 + (a ^ 2 - 1) * (1 - u.re ^ 2) =
        (a - 1) ^ 2 + 2 * (a - 1) * (1 - u.re * μ) + (μ - u.re) ^ 2 by ring]
    nlinarith [le_trans (by positivity) ha_ge, sq_nonneg (μ - u.re),
      show 0 ≤ (1 - u.re) * (1 + μ) + (1 + u.re) * (1 - μ) by nlinarith]
  exact ha_ge.trans ((sq_le_sq₀ (le_trans (by positivity) ha_ge) (norm_nonneg _)).mp hsq_ge)
private lemma frobenius_norm_diagonal_mul_le {n m : ℕ} (d : Fin n → ℂ) {B : ℝ} (hB0 : 0 ≤ B)
    (hd : ∀ i : Fin n, ‖d i‖ ≤ B) (Y : Matrix (Fin n) (Fin m) ℂ) : ‖diagonal d * Y‖ ≤ B * ‖Y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, frobenius_norm_sq_eq_sum_normSq,
    frobenius_norm_sq_eq_sum_normSq, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [diagonal_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)
private lemma exists_jacobi_resolvent {n : ℕ} (hn : 2 ≤ n) (k : Fin (2 * n)) :
    let M₀ : Matrix (Fin n) (Fin n) ℂ := bernsteinNode n k • 1 - colleagueJacobi ℂ n
    ∃ M₀_inv : Matrix (Fin n) (Fin n) ℂ, M₀ * M₀_inv = 1 ∧
      (∀ X : Matrix (Fin n) (Fin n) ℂ, ‖M₀_inv * X‖ ≤ 4 * (n : ℝ) ^ 2 * ‖X‖) ∧
      (∀ v : Fin n → ℂ, ‖WithLp.toLp 2 (M₀_inv *ᵥ v)‖ ≤ 4 * (n : ℝ) ^ 2 * ‖WithLp.toLp 2 v‖) := by
  intro M₀; set zk := bernsteinNode n k; let hJ := isHermitian_colleagueJacobi ℂ n
  let U : Matrix (Fin n) (Fin n) ℂ := hJ.eigenvectorUnitary; have hU := hJ.eigenvectorUnitary.prop
  have ⟨hUU_right, hUU_left⟩ : U * Uᴴ = 1 ∧ Uᴴ * U = 1 :=
    ⟨by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU,
      by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU⟩
  have hU_star : Uᴴ ∈ unitaryGroup (Fin n) ℂ :=
    (by rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose, hUU_left])
  let lam : Fin n → ℂ := fun i ↦ (hJ.eigenvalues i : ℂ); have hA_spec :
      colleagueJacobi ℂ n = U * diagonal lam * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
      using hJ.spectral_theorem
  have hM₀_eq : M₀ = U * diagonal (fun i ↦ zk - lam i) * Uᴴ := by
    change zk • (1 : Matrix (Fin n) (Fin n) ℂ) - colleagueJacobi ℂ n = _
    rw [show diagonal (fun i ↦ zk - lam i) = zk • (1 : Matrix (Fin n) (Fin n) ℂ) - diagonal lam by
      ext i j; by_cases hij : i = j <;> simp [hij],
      mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU_right, ← hA_spec]
  let dinv (i : Fin n) : ℂ := (zk - lam i)⁻¹; have hbnd : (0 : ℝ) < 1 / (4 * n ^ 2) := by positivity
  have hd (i) := dist_bernsteinNode_ge hn k (abs_eigenvalues_colleagueJacobi_le_one (𝕜 := ℂ) hn i)
  have hdinv_norm (i : Fin n) : ‖dinv i‖ ≤ 4 * (n : ℝ) ^ 2 := by
    dsimp [dinv, lam]; rw [norm_inv]; simpa [one_div] using inv_anti₀ hbnd (hd i)
  have hne (i : Fin n) : zk - lam i ≠ 0 := fun h0 ↦ by
    have hdi := hd i; change zk - _ = 0 at h0; rw [h0, norm_zero] at hdi; linarith
  let M₀_inv : Matrix (Fin n) (Fin n) ℂ := U * diagonal dinv * Uᴴ
  have hd1 : diagonal (fun i ↦ (zk - lam i) * dinv i) = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; rw [diagonal_apply_eq, Matrix.one_apply_eq]; exact mul_inv_cancel₀ (hne i)
    · simp [hij]
  have hmul : M₀ * M₀_inv = 1 := by
    rw [hM₀_eq, show U * diagonal (fun i ↦ zk - lam i) * Uᴴ * M₀_inv =
      U * (diagonal (fun i ↦ zk - lam i) * (Uᴴ * U) * diagonal dinv) * Uᴴ by
        dsimp [M₀_inv]; simp only [Matrix.mul_assoc],
      hUU_left, mul_one, diagonal_mul_diagonal, hd1, mul_one, hUU_right]
  have hrect {m : ℕ} (Y : Matrix (Fin n) (Fin m) ℂ) : ‖M₀_inv * Y‖ ≤ 4 * (n : ℝ) ^ 2 * ‖Y‖ := by
    rw [show M₀_inv * Y = U * (diagonal dinv * (Uᴴ * Y)) by
      dsimp [M₀_inv]; simp only [Matrix.mul_assoc], frobenius_norm_unitary_mul hU]
    exact (frobenius_norm_diagonal_mul_le dinv (by positivity) hdinv_norm _).trans
      (by rw [frobenius_norm_unitary_mul hU_star])
  refine ⟨M₀_inv, hmul, fun X ↦ hrect X, fun v ↦ ?_⟩
  rw [← frobenius_norm_replicateCol (ι := Fin 1), ← frobenius_norm_replicateCol (ι := Fin 1) v,
    replicateCol_mulVec]; exact hrect _
private lemma jacobi_bernstein_bounds {n : ℕ} (hn : 2 ≤ n) (k : Fin (2 * n)) :
    let s : ℂ := (2 : ℂ) ^ (n - 1); let eLast : Fin n → ℂ := Pi.single ⟨n - 1, by omega⟩ 1
    let M₀ : Matrix (Fin n) (Fin n) ℂ := bernsteinNode n k • 1 - colleagueJacobi ℂ n
    ‖s * M₀.det‖ ≤ 2 ∧ ‖WithLp.toLp 2 (s • (M₀.adjugate *ᵥ eLast))‖ ≤ 4 * Real.sqrt n := by
  intro s eLast M₀; let zk := bernsteinNode n k; let wk := bernsteinCircle n k
  have hρ_gt : 1 < bernsteinRadius n := bernsteinRadius_gt_one (by omega)
  have hwk_norm : ‖wk‖ = bernsteinRadius n := norm_bernsteinCircle (by omega) k
  have heval_le (m : ℕ) (hm : m ≤ n) : ‖(T ℂ m).eval zk‖ ≤ 2 := by
    have heval := eval_T_half_add_inv (bernsteinCircle_ne_zero (by omega) k) m
    dsimp [zk, bernsteinNode, wk] at heval ⊢; rw [heval, norm_div, RCLike.norm_ofNat]
    have hpow1 : ‖wk ^ m‖ < 3 := by
      rw [norm_pow, hwk_norm]; exact one_add_pow_lt_three (by omega) hm (by positivity) le_rfl
    have hpow2 : ‖(wk⁻¹) ^ m‖ ≤ 1 := by
      rw [norm_pow, norm_inv, hwk_norm]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hρ_gt.le)
    linarith [norm_add_le (wk ^ m) ((wk⁻¹) ^ m)]
  refine ⟨by rw [show s * M₀.det = (T ℂ n).eval zk by
      dsimp [M₀, s, zk]; rw [det_sub_colleagueJacobi hn zk, ← mul_assoc,
        mul_one_div_cancel (pow_ne_zero _ two_ne_zero), one_mul]]; exact heval_le n le_rfl, ?_⟩
  rw [adjugate_sub_colleagueJacobi_mulVec_last hn zk, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), norm_sq_toLp_eq_sum]
  have h2 : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hentry (j : Fin n) : ‖((Real.sqrt 2 : ℂ) • colleagueChebyshevVec n zk) j‖ ^ 2 ≤ 16 := by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, h2, colleagueChebyshevVec_def]; dsimp only; split_ifs
    · rw [norm_one, mul_one, Real.sq_sqrt (by positivity)]; norm_num
    · rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg 2), ← mul_assoc,
        Real.mul_self_sqrt (by positivity)]
      nlinarith [heval_le (j : ℕ) j.isLt.le, norm_nonneg ((T ℂ j).eval zk)]
  exact (Finset.sum_le_sum fun j _ ↦ hentry j).trans (by simp; ring_nf; rfl)

/-- Every `n × n` complex matrix `M` uniquely determines a Chebyshev coefficient perturbation `δc`
with `M.charpoly = (1 / 2 ^ (n - 1)) • monicChebyshevCombo (c + δc)`. -/
theorem existsUnique_monicChebyshev_perturbation {n : ℕ} (c : Fin n → ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) : ∃! δc : Fin n → ℂ,
      M.charpoly = ((1 : ℂ) / (2 : ℂ) ^ (n - 1)) • monicChebyshevCombo (c + δc) := by
  let s : ℂ := (2 : ℂ) ^ (n - 1); have hs_ne : s ≠ 0 := pow_ne_zero _ two_ne_zero
  let qPoly := Polynomial.C s * M.charpoly; have ⟨hdeg, hlead⟩ :
      qPoly.natDegree = n ∧ qPoly.leadingCoeff = (2 : ℂ) ^ (n - 1) :=
    ⟨by rw [Polynomial.natDegree_C_mul hs_ne, charpoly_natDegree_eq_dim, Fintype.card_fin], by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, M.charpoly_monic.leadingCoeff,
        mul_one]⟩
  obtain ⟨c', hc', huniq⟩ := existsUnique_monicChebyshevCombo hdeg hlead
  have hiff (δc : Fin n → ℂ) : (M.charpoly = ((1 : ℂ) / s) • monicChebyshevCombo (c + δc)) ↔
      qPoly = monicChebyshevCombo (c + δc) := by
    rw [Polynomial.smul_eq_C_mul]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · dsimp [qPoly]; rw [h, ← mul_assoc, ← Polynomial.C_mul, mul_one_div_cancel hs_ne]; simp
    · dsimp [qPoly] at h; rw [← h, ← mul_assoc, ← Polynomial.C_mul, one_div_mul_cancel hs_ne]; simp
  refine ⟨c' - c, (hiff (c' - c)).mpr (by simpa [add_sub_cancel] using hc'), fun δc hδc ↦ ?_⟩
  ext j; have hj := congr_fun (huniq _ ((hiff δc).mp hδc)) j; dsimp at hj ⊢; linear_combination hj

/-- **Componentwise perturbation bound for colleague matrix linearizations**: if `A`, `e_{n-1}`, and
`q` of `colleagueMatrix c = A + e_{n-1} qᴴ` undergo perturbations `‖δA‖_F ≤ εA ≤ 1 / (16 n⁴)`,
`‖δe‖₂ ≤ εn ≤ 1`, and `‖δq‖₂ ≤ εq`, then `(A + δA) + (e_{n-1} + δe)(q + δq)ᴴ` linearizes a unique
`monicChebyshevCombo (c + δc)` with `‖δc‖₂ ≤ 512 n⁴ (εq + ‖fullChebyshevCoeff c‖₂ (εn + εA))`. -/
theorem thm_coefbnds {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℂ)
    (δA : Matrix (Fin n) (Fin n) ℂ) (δe δq : Fin n → ℂ) {εA εn εq : ℝ}
    (hδA : ‖δA‖ ≤ εA) (hδe : ‖WithLp.toLp 2 δe‖ ≤ εn) (hδq : ‖WithLp.toLp 2 δq‖ ≤ εq)
    (hεA : εA ≤ 1 / (16 * (n : ℝ) ^ 4)) (hεn : εn ≤ 1) :
    let eLast : Fin n → ℂ := Pi.single ⟨n - 1, by omega⟩ 1
    let Cpert : Matrix (Fin n) (Fin n) ℂ :=
      (colleagueJacobi ℂ n + δA) + vecMulVec (eLast + δe) (star (colleagueVec c + δq))
    ∃! δc : Fin n → ℂ,
      Cpert.charpoly = ((1 : ℂ) / (2 : ℂ) ^ (n - 1)) • monicChebyshevCombo (c + δc) ∧
      (∀ z : ℂ, (monicChebyshevCombo (c + δc)).IsRoot z ↔ Cpert.charpoly.IsRoot z) ∧
      ‖WithLp.toLp 2 δc‖ ≤
        512 * (n : ℝ) ^ 4 * (εq + ‖WithLp.toLp 2 (fullChebyshevCoeff c)‖ * (εn + εA)) := by
  intro eLast Cpert; obtain ⟨δc, hchar, huniq⟩ := existsUnique_monicChebyshev_perturbation c Cpert
  have hscale_ne : (1 : ℂ) / (2 : ℂ) ^ (n - 1) ≠ 0 := one_div_ne_zero (pow_ne_zero _ two_ne_zero)
  have hroots (z : ℂ) : (monicChebyshevCombo (c + δc)).IsRoot z ↔ Cpert.charpoly.IsRoot z := by
    rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, hchar, Polynomial.eval_smul, smul_eq_mul,
      mul_eq_zero]; exact ⟨Or.inr, fun h ↦ h.resolve_left hscale_ne⟩
  have ⟨hεA0, hεn0, hεq0⟩ : 0 ≤ εA ∧ 0 ≤ εn ∧ 0 ≤ εq :=
    ⟨(norm_nonneg δA).trans hδA, (norm_nonneg _).trans hδe, (norm_nonneg _).trans hδq⟩
  let Cnorm : ℝ := ‖WithLp.toLp 2 (fullChebyshevCoeff c)‖; have ⟨hCnorm_ge1, hq_le⟩ :
      1 ≤ Cnorm ∧ ‖WithLp.toLp 2 (colleagueVec c)‖ ≤ Cnorm :=
    ⟨one_le_norm_fullChebyshevCoeff c, norm_colleagueVec_le_full c⟩
  have hn_ge2 : (2 : ℝ) ≤ n := (by exact_mod_cast hn); have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := (by linarith); have hsqrt_le_n : Real.sqrt n ≤ n :=
    Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩
  have ⟨hn24, hn34, hsqn4⟩ : (n : ℝ) ^ 2 ≤ n ^ 4 ∧ (n : ℝ) ^ 3 ≤ n ^ 4 ∧ Real.sqrt n ≤ n ^ 4 :=
    ⟨pow_le_pow_right₀ hn1 (by decide), pow_le_pow_right₀ hn1 (by decide),
      hsqrt_le_n.trans (by simpa using pow_le_pow_right₀ hn1 (show 1 ≤ 4 by decide))⟩
  let B : ℝ := 256 * (n : ℝ) ^ 4 * (εq + Cnorm * (εn + εA)); have hB0 : 0 ≤ B := by positivity
  have hnode_bound (k : Fin (2 * n)) : ‖∑ j, δc j * (T ℂ j).eval (bernsteinNode n k)‖ ≤ B := by
    let zk := bernsteinNode n k; let s : ℂ := (2 : ℂ) ^ (n - 1); let A := colleagueJacobi ℂ n
    let I_n : Matrix (Fin n) (Fin n) ℂ := 1; have hs_ne : s ≠ 0 := pow_ne_zero _ two_ne_zero
    let q := colleagueVec c; let M₀ : Matrix (Fin n) (Fin n) ℂ := zk • I_n - A
    let M : Matrix (Fin n) (Fin n) ℂ := M₀ - δA; have heval_diff : (∑ j, δc j * (T ℂ j).eval zk) =
        s * ((zk • I_n - Cpert).det - (zk • I_n - colleagueMatrix c).det) := by
      have hc_eval := congr_arg (Polynomial.eval zk) hchar; simp only [eval_charpoly, scalar_apply,
        ← smul_one_eq_diagonal, Polynomial.eval_smul, smul_eq_mul] at hc_eval
      rw [mul_sub, ← show (monicChebyshevCombo (c + δc)).eval zk = s * (zk • I_n - Cpert).det by
          dsimp [I_n]; rw [hc_eval, ← mul_assoc, mul_one_div_cancel hs_ne, one_mul],
        ← show (monicChebyshevCombo c).eval zk = s * (zk • I_n - colleagueMatrix c).det by
          dsimp [I_n]; rw [det_sub_colleagueMatrix hn c zk, ← mul_assoc,
            mul_one_div_cancel hs_ne, one_mul]]; simp [eval_monicChebyshevCombo, add_mul,
        Finset.sum_add_distrib]
    obtain ⟨M₀_inv, hM₀_mul, hM₀_mat, hM₀_vec⟩ := exists_jacobi_resolvent hn k
    obtain ⟨hsM₀_det, hw₀_norm⟩ := jacobi_bernstein_bounds hn k
    let R : Matrix (Fin n) (Fin n) ℂ := M₀_inv * δA; have hR_norm : ‖R‖ ≤ 4 * (n : ℝ) ^ 2 * εA :=
      (hM₀_mat δA).trans (mul_le_mul_of_nonneg_left hδA (by positivity))
    have hR_small : ‖R‖ ≤ 1 / (4 * (n : ℝ)) := ((hR_norm.trans (mul_le_mul_of_nonneg_left hεA
      (by positivity))).trans_eq (by field_simp; ring : 4 * (n : ℝ) ^ 2 * (1 / (16 * (n : ℝ) ^ 4)) =
        1 / (4 * (n : ℝ) ^ 2))).trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
    have hR_half : ‖R‖ ≤ 1 / 2 :=
      hR_small.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hdet_one_sub : ‖(1 - R).det - 1‖ ≤ 12 * (n : ℝ) ^ 3 * εA := (norm_det_one_sub_le hn
      hR_small).trans ((mul_le_mul_of_nonneg_left hR_norm (by positivity)).trans_eq (by ring))
    have hdet_one_sub_le2 : ‖(1 - R).det‖ ≤ 2 := by
      have h1 : ‖(1 - R).det - 1‖ ≤ 1 := ((hdet_one_sub.trans (mul_le_mul_of_nonneg_left hεA
        (by positivity))).trans (mul_le_mul_of_nonneg_right (by linarith : 12 * (n : ℝ) ^ 3 ≤
          12 * (n : ℝ) ^ 4) (by positivity))).trans (by field_simp; norm_num)
      have h2 := norm_add_le ((1 - R).det - 1) 1; rw [sub_add_cancel, norm_one] at h2; linarith
    obtain ⟨S, hS_mul, hS_norm⟩ := exists_inv_one_sub hR_half
    have ⟨hS_le, hS_le1⟩ : ‖S‖ ≤ 8 * (n : ℝ) ^ 2 * εA ∧ ‖S‖ ≤ 1 := ⟨by linarith, by linarith⟩
    have hM_factor : M = M₀ * (1 - R) := by
      dsimp [M, M₀, I_n, A, R]; rw [mul_sub, mul_one, ← Matrix.mul_assoc, hM₀_mul, one_mul]
    let M_inv : Matrix (Fin n) (Fin n) ℂ := (1 + S) * M₀_inv; have hM_mul : M * M_inv = 1 := by
      rw [hM_factor]; dsimp [M_inv, M₀, I_n, A]
      rw [Matrix.mul_assoc _ (1 - R), ← Matrix.mul_assoc (1 - R), hS_mul, one_mul, hM₀_mul]
    rw [heval_diff, show zk • I_n - Cpert = M - vecMulVec (eLast + δe) (star (q + δq)) by
        dsimp [Cpert, M, M₀, A, q]; abel,
      show zk • I_n - colleagueMatrix c = M₀ - vecMulVec eLast (star q) by
        rw [colleagueMatrix_eq_add_vecMulVec (by omega) c]; dsimp [M₀, A, eLast, q]; abel,
      det_sub_vecMulVec hM_mul, det_sub_vecMulVec hM₀_mul]
    let w₀ := s • (M₀.adjugate *ᵥ eLast); let w := s • (M.adjugate *ᵥ (eLast + δe))
    rw [show s * ((M.det - star (q + δq) ⬝ᵥ (M.adjugate *ᵥ (eLast + δe))) -
        (M₀.det - star q ⬝ᵥ (M₀.adjugate *ᵥ eLast))) =
        s * (M.det - M₀.det) - (star (q + δq) ⬝ᵥ w - star q ⬝ᵥ w₀) by
      dsimp [w, w₀]; simp only [dotProduct_smul, smul_eq_mul]; ring]
    have hsM_sub : ‖s * (M.det - M₀.det)‖ ≤ 24 * (n : ℝ) ^ 4 * Cnorm * εA := by
      rw [show s * (M.det - M₀.det) = (s * M₀.det) * ((1 - R).det - 1) by
        rw [hM_factor, det_mul]; ring, norm_mul]
      exact ((mul_le_mul hsM₀_det hdet_one_sub (norm_nonneg _) (by positivity)).trans_eq
        (show 2 * (12 * (n : ℝ) ^ 3 * εA) = 24 * (n : ℝ) ^ 3 * 1 * εA by ring)).trans (by gcongr)
    let dw : Fin n → ℂ := w - w₀; have hdw_eq : dw = ((1 - R).det - 1) • w₀ +
        (1 - R).det • (S *ᵥ w₀) + (s * M.det) • ((1 + S) *ᵥ (M₀_inv *ᵥ δe)) := by
      have hadjM := adjugate_eq_det_smul_of_mul_eq_one hM_mul
      have hadjM₀ := adjugate_eq_det_smul_of_mul_eq_one hM₀_mul
      have hw₀_eq : w₀ = (s * M₀.det) • (M₀_inv *ᵥ eLast) := by
        dsimp [w₀, M₀, I_n, A]; rw [hadjM₀, smul_mulVec, smul_smul]
      have hM_det : s * M.det = (1 - R).det * (s * M₀.det) := by rw [hM_factor, det_mul]; ring
      dsimp [dw, w, M_inv] at hadjM ⊢; rw [mulVec_add, smul_add, hadjM, smul_mulVec, smul_mulVec,
        smul_smul, smul_smul, ← mulVec_mulVec, ← mulVec_mulVec, hM_det, ← smul_smul, ← mulVec_smul,
        ← hw₀_eq, add_mulVec, one_mulVec, smul_add]; ext i; simp [Pi.smul_apply, smul_eq_mul]; ring
    have hdw_norm : ‖WithLp.toLp 2 dw‖ ≤ 112 * (n : ℝ) ^ 4 * εA + 32 * (n : ℝ) ^ 4 * εn := by
      have h1 : ‖WithLp.toLp 2 (((1 - R).det - 1) • w₀)‖ ≤ 48 * (n : ℝ) ^ 4 * εA := by
        rw [WithLp.toLp_smul, norm_smul]
        exact ((mul_le_mul hdet_one_sub hw₀_norm (norm_nonneg _) (by positivity)).trans
          (by gcongr : _ ≤ (12 * (n : ℝ) ^ 3 * εA) * (4 * (n : ℝ)))).trans_eq (by ring)
      have h2 : ‖WithLp.toLp 2 ((1 - R).det • (S *ᵥ w₀))‖ ≤ 64 * (n : ℝ) ^ 4 * εA := by
        rw [WithLp.toLp_smul, norm_smul]; have hSw₀ := (norm_toLp_mulVec_le S w₀).trans
          (mul_le_mul hS_le hw₀_norm (norm_nonneg _) (by positivity))
        have hsqn2 : Real.sqrt n ≤ (n : ℝ) ^ 2 :=
          hsqrt_le_n.trans (by simpa using pow_le_pow_right₀ hn1 (show 1 ≤ 2 by decide))
        exact ((mul_le_mul hdet_one_sub_le2 hSw₀ (norm_nonneg _) (by positivity)).trans
          (by gcongr : _ ≤ 2 * ((8 * (n : ℝ) ^ 2 * εA) * (4 * (n : ℝ) ^ 2)))).trans_eq (by ring)
      have h3 : ‖WithLp.toLp 2 ((s * M.det) • ((1 + S) *ᵥ (M₀_inv *ᵥ δe)))‖ ≤ 32 * n ^ 4 * εn := by
        rw [WithLp.toLp_smul, norm_smul]; have hsM_det : ‖s * M.det‖ ≤ 4 := by
          rw [show s * M.det = (s * M₀.det) * (1 - R).det by rw [hM_factor, det_mul]; ring,
            norm_mul]
          exact (mul_le_mul hsM₀_det hdet_one_sub_le2 (norm_nonneg _) (by positivity)).trans
            (by norm_num)
        have hy := (hM₀_vec δe).trans (mul_le_mul_of_nonneg_left hδe (by positivity))
        have h1S : ‖WithLp.toLp 2 ((1 + S) *ᵥ (M₀_inv *ᵥ δe))‖ ≤ 2 * (4 * (n : ℝ) ^ 2 * εn) := by
          rw [add_mulVec, one_mulVec, WithLp.toLp_add]
          exact (norm_add_le _ _).trans ((add_le_add_right ((norm_toLp_mulVec_le S _).trans
            (mul_le_mul_of_nonneg_right hS_le1 (norm_nonneg _))) _).trans (by linarith))
        exact ((mul_le_mul hsM_det h1S (norm_nonneg _) (by positivity)).trans_eq
          (by ring : 4 * (2 * (4 * (n : ℝ) ^ 2 * εn)) = 32 * (n : ℝ) ^ 2 * εn)).trans (by nlinarith)
      rw [hdw_eq, WithLp.toLp_add, WithLp.toLp_add]
      exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans (by linarith))
    have hdot_bound : ‖star (q + δq) ⬝ᵥ w - star q ⬝ᵥ w₀‖ ≤ 112 * (n : ℝ) ^ 4 * Cnorm * εA +
        32 * (n : ℝ) ^ 4 * Cnorm * εn + 43 * (n : ℝ) ^ 4 * εq := by
      rw [show star (q + δq) ⬝ᵥ w - star q ⬝ᵥ w₀ = star q ⬝ᵥ dw + star δq ⬝ᵥ w by
        dsimp [dw]; simp only [star_add, add_dotProduct, dotProduct_sub]; ring]
      have ht1 := ((norm_star_dotProduct_le q dw).trans
        (mul_le_mul hq_le hdw_norm (norm_nonneg _) (by positivity))).trans_eq (by ring :
          Cnorm * (112 * (n : ℝ) ^ 4 * εA + 32 * (n : ℝ) ^ 4 * εn) =
            112 * (n : ℝ) ^ 4 * Cnorm * εA + 32 * (n : ℝ) ^ 4 * Cnorm * εn)
      have hw_norm : ‖WithLp.toLp 2 w‖ ≤ 43 * (n : ℝ) ^ 4 := by
        have hn4_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn1; have hdw_39 :
            ‖WithLp.toLp 2 dw‖ ≤ 39 * (n : ℝ) ^ 4 :=
          (hdw_norm.trans (add_le_add (mul_le_mul_of_nonneg_left hεA (by positivity))
            (mul_le_mul_of_nonneg_left hεn (by positivity)))).trans (by
              rw [show 112 * (n : ℝ) ^ 4 * (1 / (16 * (n : ℝ) ^ 4)) = 7 by field_simp; ring]
              linarith)
        rw [show w = w₀ + dw by dsimp [dw]; abel, WithLp.toLp_add]
        exact (norm_add_le _ _).trans (by linarith)
      have ht2 := ((norm_star_dotProduct_le δq w).trans
        (mul_le_mul hδq hw_norm (norm_nonneg _) hεq0)).trans_eq
          (by ring : εq * (43 * (n : ℝ) ^ 4) = 43 * (n : ℝ) ^ 4 * εq)
      exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
    refine (norm_sub_le _ _).trans ((add_le_add hsM_sub hdot_bound).trans ?_); dsimp [B]
    linarith [show 0 ≤ 213 * ((n : ℝ) ^ 4 * εq) + 224 * ((n : ℝ) ^ 4 * Cnorm * εn) +
      120 * ((n : ℝ) ^ 4 * Cnorm * εA) by positivity]
  have hnorm_δc : ‖WithLp.toLp 2 δc‖ ≤ 512 * (n : ℝ) ^ 4 * (εq + Cnorm * (εn + εA)) := by
    have h2B := norm_toLp_le_two_mul_bernstein hn δc hB0 hnode_bound; dsimp [B] at h2B; linarith
  exact ⟨δc, ⟨hchar, hroots, hnorm_δc⟩, fun δc' hδc' ↦ huniq δc' hδc'.1⟩

/-! ### 5. Counterexample to Unscaled `ε_n` Perturbation Bound -/
/-- Disproof of the unscaled `ε_n` perturbation bound on `2 × 2` colleague matrices over real monic
Chebyshev polynomials: no `c`-independent constant `K` bounds `‖δc‖₂ ≤ K * ε_n` when `δA = 0` and
`δq = 0`. -/
theorem counterexample_thm_coefbnds_unscaled_en :
    ¬ ∃ K : ℝ, ∀ (c : Fin 2 → ℝ) (ε : ℝ) (δe : Fin 2 → ℂ),
      0 < ε → ε ≤ 1 → ‖WithLp.toLp 2 δe‖ ≤ ε →
      let cC : Fin 2 → ℂ := fun j ↦ (c j : ℂ); let eLast : Fin 2 → ℂ := Pi.single ⟨1, by omega⟩ 1
      let Cpert : Matrix (Fin 2) (Fin 2) ℂ :=
        colleagueJacobi ℂ 2 + vecMulVec (eLast + δe) (star (colleagueVec cC))
      ∃ δc : Fin 2 → ℂ,
        Cpert.charpoly = ((1 : ℂ) / (2 : ℂ) ^ (2 - 1)) • monicChebyshevCombo (cC + δc) ∧
        ‖WithLp.toLp 2 δc‖ ≤ K * (ε + 0 + ‖WithLp.toLp 2 (fullChebyshevCoeff cC)‖ * 0) := by
  rintro ⟨K, hK⟩; let M : ℝ := Real.sqrt 2 * (max K 0 + 1); let c : Fin 2 → ℝ := ![0, M]
  let ε : ℝ := 1 / 2; let δe : Fin 2 → ℂ := ![(ε : ℂ), 0]; have hδe_norm :
      ‖WithLp.toLp 2 δe‖ ≤ ε := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_toLp_eq_sum, Fin.sum_univ_two]
    simp [δe, ε]
  obtain ⟨δc, hchar, hbound⟩ := hK c ε δe (by norm_num) (by norm_num) hδe_norm
  let cC : Fin 2 → ℂ := fun j ↦ (c j : ℂ); let eLast : Fin 2 → ℂ := Pi.single ⟨1, by omega⟩ 1
  let Cpert := colleagueJacobi ℂ 2 + vecMulVec (eLast + δe) (star (colleagueVec cC))
  let δc_exact : Fin 2 → ℂ := ![((ε * M / Real.sqrt 2 : ℝ) : ℂ), 0]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]; norm_cast
  have hq1 : colleagueVec cC 1 = -(M : ℂ) / 2 := by simpa [cC, c] using colleagueVec_apply_succ cC 0
  have hexact_char : Cpert.charpoly =
      ((1 : ℂ) / (2 : ℂ) ^ (2 - 1)) • monicChebyshevCombo (cC + δc_exact) := by
    apply Polynomial.eq_of_infinite_eval_eq; refine Set.infinite_univ.mono fun z _ ↦ ?_
    simp only [Set.mem_ofPred_eq, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal,
      Polynomial.eval_smul, smul_eq_mul, eval_monicChebyshevCombo, Fin.sum_univ_two]
    have hC (i j : Fin 2) : Cpert i j =
        colleagueJacobi ℂ 2 i j + (eLast i + δe i) * star (colleagueVec cC j) := by
      change (colleagueJacobi ℂ 2 + vecMulVec (eLast + δe) (star (colleagueVec cC))) i j = _
      rw [Matrix.add_apply, vecMulVec_apply, Pi.add_apply, Pi.star_apply]
    have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Cpert).det =
        z * (z + (M : ℂ) / 2) - (1 / ((Real.sqrt 2 : ℝ) : ℂ) - (ε : ℂ) * (M : ℂ) / 2) *
          (1 / ((Real.sqrt 2 : ℝ) : ℂ)) := by
      rw [det_fin_two]; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hC]
      simp [eLast, δe, cC, c, hq1, colleagueJacobi_def]; ring
    rw [hdet, show (T ℂ ((0 : Fin 2) : ℕ)).eval z = 1 by simp,
      show (T ℂ ((1 : Fin 2) : ℕ)).eval z = z by simp,
      show (T ℂ (2 : ℕ)).eval z = 2 * z ^ 2 - 1 by rw [Nat.cast_ofNat, T_two]; simp [sq],
      show (cC + δc_exact) 0 = (ε : ℂ) * M / (Real.sqrt 2 : ℝ) by simp [cC, c, δc_exact],
      show (cC + δc_exact) 1 = (M : ℂ) by simp [cC, c, δc_exact]]; field_simp
    linear_combination 2 * hs2
  rw [(existsUnique_monicChebyshev_perturbation cC Cpert).unique hchar hexact_char] at hbound
  have hnorm_val : ‖WithLp.toLp 2 δc_exact‖ = ε * (max K 0 + 1) := by
    have hval : ε * M / Real.sqrt 2 = ε * (max K 0 + 1) := by
      dsimp [M]; have := Real.sqrt_ne_zero'.mpr (by positivity : (0 : ℝ) < 2); field_simp
    have hpos : 0 ≤ ε * (max K 0 + 1) := by positivity
    rw [← sq_eq_sq₀ (norm_nonneg _) hpos, norm_sq_toLp_eq_sum, Fin.sum_univ_two,
      show δc_exact 0 = ((ε * (max K 0 + 1) : ℝ) : ℂ) by dsimp [δc_exact]; rw [hval],
      show δc_exact 1 = 0 from rfl, Complex.norm_real, Real.norm_of_nonneg hpos, norm_zero]; ring
  rw [hnorm_val] at hbound; dsimp [ε] at hbound; linarith [le_max_left K 0]

/-! ### 6. Non-Monic Scaling Invariance and Linearization Backward Stability -/
/-- **Non-monic Chebyshev scaling invariance**: for `chebyshevCombo a` with `a (Fin.last n) ≠ 0` and
monic normalization `c_j = a_j / a_n`, rescaling `δc` by `δa = (a_n δc_0, ..., a_n δc_{n-1}, 0)`
preserves factorization, roots, and `‖δa‖₂ / ‖a‖₂ = ‖δc‖₂ / ‖fullChebyshevCoeff c‖₂`. -/
theorem rem_nonmonic {n : ℕ} (a : Fin (n + 1) → ℂ) (ha : a (Fin.last n) ≠ 0) (δc : Fin n → ℂ) :
    let c : Fin n → ℂ := fun j ↦ a j.castSucc / a (Fin.last n)
    let δa : Fin (n + 1) → ℂ := Fin.snoc (fun j ↦ δc j * a (Fin.last n)) 0
    chebyshevCombo (a + δa) = Polynomial.C (a (Fin.last n)) * monicChebyshevCombo (c + δc) ∧
    (∀ z : ℂ, (chebyshevCombo (a + δa)).IsRoot z ↔ (monicChebyshevCombo (c + δc)).IsRoot z) ∧
    ‖WithLp.toLp 2 δa‖ / ‖WithLp.toLp 2 a‖ =
      ‖WithLp.toLp 2 δc‖ / ‖WithLp.toLp 2 (fullChebyshevCoeff c)‖ := by
  intro c δa; have hlast : (a + δa) (Fin.last n) = a (Fin.last n) := by simp [δa]
  have hpoly : chebyshevCombo (a + δa) =
      Polynomial.C (a (Fin.last n)) * monicChebyshevCombo (c + δc) := by
    rw [chebyshevCombo_eq_smul_monicChebyshevCombo (a + δa) (hlast ▸ ha), hlast]; congr 2; ext j
    simp only [Pi.add_apply, δa, Fin.snoc_castSucc, c]; rw [add_div, mul_div_cancel_right₀ _ ha]
  have hroots (z : ℂ) :
      (chebyshevCombo (a + δa)).IsRoot z ↔ (monicChebyshevCombo (c + δc)).IsRoot z := by
    rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, hpoly, Polynomial.eval_mul,
      Polynomial.eval_C, mul_eq_zero]; exact ⟨fun h ↦ h.resolve_left ha, Or.inr⟩
  have ha_smul : WithLp.toLp 2 a = a (Fin.last n) • WithLp.toLp 2 (fullChebyshevCoeff c) := by
    ext k; refine Fin.lastCases (by simp [fullChebyshevCoeff_last]) (fun j ↦ ?_) k
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, fullChebyshevCoeff_castSucc, c]
    exact (mul_div_cancel₀ _ ha).symm
  have hnorm_δa : ‖WithLp.toLp 2 δa‖ = ‖a (Fin.last n)‖ * ‖WithLp.toLp 2 δc‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_sq_toLp_eq_sum,
      norm_sq_toLp_eq_sum, Fin.sum_univ_castSucc, Finset.mul_sum]
    simp only [δa, Fin.snoc_castSucc, Fin.snoc_last, norm_zero, sq, mul_zero, add_zero, norm_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hnorm_δa, ha_smul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr ha)]
  exact ⟨hpoly, hroots, rfl⟩

/-- **Backward stability of Chebyshev rootfinding via componentwise backward stable colleague
eigensolvers**: under componentwise backward error bounds `‖δA‖_F ≤ K ‖A‖_F u`,
`‖δe‖₂ ≤ K ‖e_{n-1}‖₂ u`, and `‖δq‖₂ ≤ K ‖q‖₂ u` with `(K √n) u ≤ 1 / (16 n⁴)` and `K u ≤ 1`,
`(A + δA) + (e_{n-1} + δe)(q + δq)ᴴ` linearizes a unique `monicChebyshevCombo (c + δc)` with
`‖δc‖₂ ≤ 1024 K n⁵ ‖fullChebyshevCoeff c‖₂ u`. -/
theorem thm_linbackstab {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℂ)
    (δA : Matrix (Fin n) (Fin n) ℂ) (δe δq : Fin n → ℂ) {K u : ℝ} (hK : 0 ≤ K) (hu : 0 ≤ u)
    (hAu : (K * Real.sqrt n) * u ≤ 1 / (16 * (n : ℝ) ^ 4)) (hKu : K * u ≤ 1)
    (hδA : ‖δA‖ ≤ K * ‖colleagueJacobi ℂ n‖ * u)
    (hδe : ‖WithLp.toLp 2 δe‖ ≤
      K * ‖WithLp.toLp 2 (Pi.single ⟨n - 1, by omega⟩ 1 : Fin n → ℂ)‖ * u)
    (hδq : ‖WithLp.toLp 2 δq‖ ≤ K * ‖WithLp.toLp 2 (colleagueVec c)‖ * u) :
    let eLast : Fin n → ℂ := Pi.single ⟨n - 1, by omega⟩ 1
    let Cpert : Matrix (Fin n) (Fin n) ℂ :=
      (colleagueJacobi ℂ n + δA) + vecMulVec (eLast + δe) (star (colleagueVec c + δq))
    ∃! δc : Fin n → ℂ,
      Cpert.charpoly = ((1 : ℂ) / (2 : ℂ) ^ (n - 1)) • monicChebyshevCombo (c + δc) ∧
      (∀ z : ℂ, (monicChebyshevCombo (c + δc)).IsRoot z ↔ Cpert.charpoly.IsRoot z) ∧
      ‖WithLp.toLp 2 δc‖ ≤
        1024 * K * (n : ℝ) ^ 5 * ‖WithLp.toLp 2 (fullChebyshevCoeff c)‖ * u := by
  intro eLast Cpert; let Cnorm : ℝ := ‖WithLp.toLp 2 (fullChebyshevCoeff c)‖
  let εA : ℝ := (K * Real.sqrt n) * u; let εn : ℝ := K * u; let εq : ℝ := K * Cnorm * u
  have hδA' : ‖δA‖ ≤ εA := hδA.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (frobenius_norm_colleagueJacobi_le n) hK) hu)
  have hδe' : ‖WithLp.toLp 2 δe‖ ≤ εn := by simpa [εn, norm_single_one] using hδe
  have hδq' : ‖WithLp.toLp 2 δq‖ ≤ εq := hδq.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_colleagueVec_le_full c) hK) hu)
  obtain ⟨δc, ⟨hchar, hroots, hbound⟩, _⟩ := thm_coefbnds hn c δA δe δq hδA' hδe' hδq' hAu hKu
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); have h2_add_sqrt :
      2 + Real.sqrt n ≤ 2 * (n : ℝ) := by
    linarith [Real.sqrt_le_iff.mpr ⟨by positivity, show (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith⟩]
  have hfinal : ‖WithLp.toLp 2 δc‖ ≤ 1024 * K * (n : ℝ) ^ 5 * Cnorm * u :=
    ((hbound.trans_eq (by dsimp [εq, εn, εA]; ring : 512 * (n : ℝ) ^ 4 * (εq + Cnorm * (εn + εA)) =
      512 * (n : ℝ) ^ 4 * ((2 + Real.sqrt n) * (K * Cnorm * u)))).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2_add_sqrt (by positivity)) (by positivity))).trans_eq (by ring)
  exact ⟨δc, ⟨hchar, hroots, hfinal⟩, fun δc' hδc' ↦
    (existsUnique_monicChebyshev_perturbation c Cpert).unique hδc'.1 hchar⟩

end Papers.arxiv_2102_12186
end
