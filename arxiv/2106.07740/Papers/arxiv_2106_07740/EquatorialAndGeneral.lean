module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammam Qassim, Hakop Pashayan, David
   Gosset, "Improved upper bounds on the stabilizer rank of magic states", arXiv:2106.07740,
   https://arxiv.org/abs/2106.07740, DOI: https://doi.org/10.22331/q-2021-12-20-606. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2106_07740.MagicStates

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.PolynomialFamily

/-!
# Equatorial States, Watrous's Lemma, and Theorems 2–3

This module formalizes Section 2 (equatorial states and general symmetric product states) of
Qassim–Pashayan–Gosset (2021), `main.tex` lines 181–235:

* Explicit decompositions of `|cat_2(R_θ)⟩` and `|cat_6(R_θ)⟩` (Eqs. (184)–(190)), with exact rank
  `χ(cat_2(R_θ)) = 2` for `θ ∉ (π/4)ℤ` and `χ(cat_6(R_θ)) ≤ 4` for all `θ : ℝ`.
* Signed equatorial cat-state contraction via the Bell state `|Ψ⁺⟩ = 2^{-1/2}(|01⟩ + |10⟩)`,
  yielding `χ(cat_{24t + 6}(R_θ)) ≤ 4^{6t + 1}` and `χ(R_θ^{⊗ (24t + 6)}) ≤ 2^{12t + 4}`.
* Uniform upper bound `χ(R_θ^{⊗ m}) ≤ 256 · 2^{m/2}` and **Theorem 2** (`res equatorial`,
  `main.tex:200-205`).
* Symmetric subspace `symmetricSubspace m`, Dicke basis, and **Watrous's Lemma** (`watrous lemma`,
  `main.tex:218-221`) proved unconditionally via `TauCeti.det_vandermonde_smul_eq_sum_adjugate_smul`
  and `Matrix.det_vandermonde_ne_zero_iff`.
* Decomposition Eq. (232) and **Theorem 3** (`res general`, `main.tex:223-228`):
  `χ(ψ^{⊗ m}) = O((m + 1) 2^{m/2})` for every single-qubit state `ψ`.
-/

public section

noncomputable section

open Asymptotics Complex Finset InformationTheory.Coding Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2106_07740

private lemma zmod2_cases_eq (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma sqrt2_mul_sqrt2_eq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; simp

private lemma inv_sqrt2_mul_inv_sqrt2_eq :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, sqrt2_mul_sqrt2_eq]

private lemma sqrt_two_pow_eq (n : ℕ) : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

/-! ### 1. Decompositions of `|cat_2(R_θ)⟩` and `|cat_6(R_θ)⟩` (Eqs. (184)–(190)) -/

section EquatorialDecomps

/-- Coordinate formula for `equatorialCat θ m` when `1 ≤ m`. -/
theorem equatorialCat_apply_of_pos (θ : ℝ) {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ZMod 2) :
    (equatorialCat θ m).ofLp x =
      if Even (hammingNorm x) then
        ((Real.sqrt ((2 : ℝ) ^ (m - 1)) : ℂ)⁻¹) *
          Complex.exp (Complex.I * θ) ^ hammingNorm x
      else 0 := by
  rw [equatorialCat_eq, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, equatorialState_eq,
    equatorialStatePerp_eq, tensorPow_mkQubit_apply, tensorPow_mkQubit_apply]
  set w := hammingNorm x
  have hw_le : w ≤ m := by
    simpa [w, hammingNorm] using
      Finset.card_le_univ (Finset.univ.filter fun i : Fin m ↦ x i ≠ 0)
  have hpow1 : ((Real.sqrt 2 : ℂ)⁻¹) ^ (m - w) *
      (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (Complex.I * θ)) ^ w =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ m * Complex.exp (Complex.I * θ) ^ w := by
    rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hw_le]
  have hpow2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ (m - w) *
      (-(((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (Complex.I * θ))) ^ w =
      (-1 : ℂ) ^ w * (((Real.sqrt 2 : ℂ)⁻¹) ^ m * Complex.exp (Complex.I * θ) ^ w) := by
    rw [neg_eq_neg_one_mul, mul_pow, mul_left_comm, hpow1]
  rw [hpow1, hpow2]
  by_cases hev : Even w
  · simp only [hev, ↓reduceIte, Even.neg_one_pow hev, one_mul]
    have hm1 : m = (m - 1) + 1 := by omega
    have hpow_r : ((Real.sqrt 2 : ℂ)⁻¹) ^ m =
        ((Real.sqrt ((2 : ℝ) ^ (m - 1)) : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ := by
      conv_lhs => rw [hm1, pow_succ]
      rw [inv_pow, ← Complex.ofReal_pow, ← sqrt_two_pow_eq]
    rw [hpow_r]
    calc
      ((Real.sqrt 2 : ℂ)⁻¹) *
          (((Real.sqrt ((2 : ℝ) ^ (m - 1)) : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ *
              Complex.exp (Complex.I * θ) ^ w +
            ((Real.sqrt ((2 : ℝ) ^ (m - 1)) : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ *
              Complex.exp (Complex.I * θ) ^ w)
        = (2 : ℂ) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
            ((Real.sqrt ((2 : ℝ) ^ (m - 1)) : ℂ)⁻¹) * Complex.exp (Complex.I * θ) ^ w := by ring
      _ = ((Real.sqrt ((2 : ℝ) ^ (m - 1)) : ℂ)⁻¹) * Complex.exp (Complex.I * θ) ^ w := by
          rw [inv_sqrt2_mul_inv_sqrt2_eq]; simp
  · simp only [hev, ↓reduceIte]
    rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp hev)]; ring

/-- **Eq. (184)** (`main.tex:184`):
`|cat_2(R_θ)⟩ = 2^{-1/2} (|00⟩ + e^{2iθ} |11⟩)`. -/
theorem equatorialCat_two_decomp (θ : ℝ) :
    equatorialCat θ 2 =
      ((Real.sqrt 2 : ℂ)⁻¹) • ket (0 : Fin 2 → ZMod 2) +
      (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (2 * Complex.I * θ)) •
        ket (fun _ : Fin 2 ↦ (1 : ZMod 2)) := by
  have hexp2 : Complex.exp (2 * Complex.I * θ) = Complex.exp (Complex.I * θ) ^ 2 := by
    rw [show (2 : ℂ) * Complex.I * θ = Complex.I * θ + Complex.I * θ by ring,
      Complex.exp_add, sq]
  ext x
  rw [equatorialCat_apply_of_pos θ (by omega), PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, ket_apply, ket_apply, hexp2]
  simp only [Nat.reduceSub, pow_one]
  rcases zmod2_cases_eq (x 0) with h0 | h0 <;> rcases zmod2_cases_eq (x 1) with h1 | h1
  · have hx0 : x = 0 := funext fun i ↦ by fin_cases i <;> assumption
    subst hx0
    have hw : hammingNorm (0 : Fin 2 → ZMod 2) = 0 := by decide
    have hne : (0 : Fin 2 → ZMod 2) ≠ fun _ ↦ 1 := fun h ↦ by
      have := congrFun h 0; exact (by decide : (0 : ZMod 2) ≠ 1) this
    simp [hw, hne]
  · have hx : x = fun i : Fin 2 ↦ if i = 0 then 0 else 1 :=
      funext fun i ↦ by fin_cases i <;> simp [h0, h1]
    have hw : hammingNorm x = 1 := by rw [hx]; decide
    have hx0 : x ≠ 0 := fun h ↦ by have := congrFun h 1; simp [h1] at this
    have hx1 : x ≠ fun _ ↦ 1 := fun h ↦ by have := congrFun h 0; simp [h0] at this
    simp [hw, hx0, hx1]
  · have hx : x = fun i : Fin 2 ↦ if i = 0 then 1 else 0 :=
      funext fun i ↦ by fin_cases i <;> simp [h0, h1]
    have hw : hammingNorm x = 1 := by rw [hx]; decide
    have hx0 : x ≠ 0 := fun h ↦ by have := congrFun h 0; simp [h0] at this
    have hx1 : x ≠ fun _ ↦ 1 := fun h ↦ by have := congrFun h 1; simp [h1] at this
    simp [hw, hx0, hx1]
  · have hx1 : x = fun _ ↦ 1 := funext fun i ↦ by fin_cases i <;> assumption
    subst hx1
    have hw : hammingNorm (fun _ : Fin 2 ↦ (1 : ZMod 2)) = 2 := by decide
    have hne : (fun _ : Fin 2 ↦ (1 : ZMod 2)) ≠ 0 := fun h ↦ by
      have := congrFun h 0; exact (by decide : (1 : ZMod 2) ≠ 0) this
    simp [hw, hne]

/-- Upper bound `χ(cat_2(R_θ)) ≤ 2` for every `θ : ℝ`. -/
theorem stabilizerRank_equatorialCat_two_le (θ : ℝ) :
    stabilizerRank (equatorialCat θ 2) ≤ 2 := by
  refine stabilizerRank_le_of_decomp
    ![ket (0 : Fin 2 → ZMod 2), ket (fun _ : Fin 2 ↦ (1 : ZMod 2))]
    ![((Real.sqrt 2 : ℂ)⁻¹), ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (2 * Complex.I * θ)]
    (fun i ↦ by fin_cases i <;> exact isStabilizerState_ket _) ?_
  rw [Fin.sum_univ_two]
  exact equatorialCat_two_decomp θ

/-- Exact stabilizer rank `χ(cat_2(R_θ)) = 2` whenever `θ ∉ (π/4)ℤ` (`main.tex:192`). -/
theorem stabilizerRank_equatorialCat_two_eq (θ : ℝ)
    (hθ : ∀ k : ℤ, θ ≠ (k : ℝ) * (Real.pi / 4)) :
    stabilizerRank (equatorialCat θ 2) = 2 := by
  have hle := stabilizerRank_equatorialCat_two_le θ
  have hge : 2 ≤ stabilizerRank (equatorialCat θ 2) := by
    let f : Fin 2 → ZMod 2 × ZMod 2 := fun _ ↦ (1, 0)
    have hP : hermitianPauli f = PauliOp.pauliX (fun _ ↦ 1) := by
      ext i
      · simp only [hermitianPauli_eq, PauliOp.ofLocalFactors_def, PauliOp.phase_pauliX,
          Fin.sum_univ_two, f]
        decide
      · fin_cases i <;> simp [hermitianPauli_eq, PauliOp.ofLocalFactors_def,
          PauliOp.xVec_pauliX, f]
      · fin_cases i <;> simp [hermitianPauli_eq, PauliOp.ofLocalFactors_def,
          PauliOp.zVec_pauliX, f]
    have hexp : pauliExpectation (equatorialCat θ 2) f = (Real.cos (2 * θ) : ℂ) := by
      rw [pauliExpectation_eq, PiLp.inner_apply]
      have hterm : ∀ x : Fin 2 → ZMod 2,
          ⟪(equatorialCat θ 2).ofLp x,
              ((hermitianPauli f).toLin (equatorialCat θ 2)).ofLp x⟫_ℂ =
            star ((equatorialCat θ 2).ofLp x) *
              (equatorialCat θ 2).ofLp (x + fun _ ↦ 1) := fun x ↦ by
        rw [RCLike.inner_apply, hP, pauliOp_toLin_apply]
        simp only [PauliOp.phase_pauliX, PauliOp.zVec_pauliX, PauliOp.xVec_pauliX, ZMod.val_zero,
          pow_zero, Pi.zero_apply, zero_mul, Finset.prod_const_one, mul_one, one_mul,
          Complex.star_def]
        ring
      simp_rw [hterm]
      have hsupp : ∀ x : Fin 2 → ZMod 2,
          x ∉ ({(0 : Fin 2 → ZMod 2), fun _ ↦ 1} : Finset _) →
            star ((equatorialCat θ 2).ofLp x) *
              (equatorialCat θ 2).ofLp (x + fun _ ↦ 1) = 0 := fun x hx ↦ by
        have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ Finset.mem_insert_self _ _)
        have hx1 : x ≠ fun _ ↦ 1 := fun h ↦
          hx (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rw [equatorialCat_two_decomp, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
          ket_apply, ket_apply]
        simp [hx0, hx1]
      have hne01 : (0 : Fin 2 → ZMod 2) ≠ fun _ ↦ 1 := fun h ↦ by
        have := congrFun h 0; exact (by decide : (0 : ZMod 2) ≠ 1) this
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ hsupp x hx),
        Finset.sum_pair hne01]
      have hadd0 : (0 : Fin 2 → ZMod 2) + (fun _ ↦ 1) = fun _ ↦ 1 := zero_add _
      have hadd1 : (fun _ : Fin 2 ↦ (1 : ZMod 2)) + (fun _ ↦ 1) = 0 := by
        ext i; simp only [Pi.add_apply, Pi.zero_apply]; decide
      rw [hadd0, hadd1, equatorialCat_two_decomp]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, ↓reduceIte, hne01,
        hne01.symm, mul_one, mul_zero, add_zero, zero_add, Complex.star_def, map_mul,
        map_inv₀, Complex.conj_ofReal]
      have hconj : (starRingEnd ℂ) (Complex.exp (2 * Complex.I * θ)) =
          Complex.exp (-(2 * Complex.I * θ)) := by
        rw [← Complex.exp_conj]
        simp [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      rw [hconj, Complex.ofReal_cos, Complex.cos]
      have harg1 : ((2 * θ : ℝ) : ℂ) * Complex.I = 2 * Complex.I * θ := by push_cast; ring
      have harg2 : -((2 * θ : ℝ) : ℂ) * Complex.I = -(2 * Complex.I * θ) := by push_cast; ring
      rw [harg1, harg2]
      calc
        ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (2 * Complex.I * θ)) +
            ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (-(2 * Complex.I * θ)) * ((Real.sqrt 2 : ℂ)⁻¹)
          = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
              (Complex.exp (2 * Complex.I * θ) + Complex.exp (-(2 * Complex.I * θ))) := by ring
        _ = (Complex.exp (2 * Complex.I * θ) + Complex.exp (-(2 * Complex.I * θ))) / 2 := by
            rw [inv_sqrt2_mul_inv_sqrt2_eq]; ring
    have hnorm_exp : ‖pauliExpectation (equatorialCat θ 2) f‖ = |Real.cos (2 * θ)| := by
      rw [hexp, Complex.norm_real, Real.norm_eq_abs]
    have hsin4 : Real.sin (4 * θ) ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
      exact hθ k (by linarith)
    have hsin4_eq : Real.sin (4 * θ) = 2 * Real.sin (2 * θ) * Real.cos (2 * θ) := by
      rw [show 4 * θ = 2 * (2 * θ) by ring, Real.sin_two_mul]
    refine two_le_stabilizerRank_of_pauliExpectation
      (norm_equatorialCat θ (by omega)) (f := f) ?_ ?_
    · rw [hnorm_exp, abs_ne_zero]
      intro hcos
      apply hsin4
      rw [hsin4_eq, hcos, mul_zero]
    · rw [hnorm_exp]
      intro hcos
      have hcos2 : Real.cos (2 * θ) ^ 2 = 1 := by
        have := congrArg (· ^ 2) hcos; rwa [sq_abs, one_pow] at this
      have hsin2 : Real.sin (2 * θ) ^ 2 = 0 := by
        linarith [Real.sin_sq_add_cos_sq (2 * θ)]
      have hsin0 : Real.sin (2 * θ) = 0 := sq_eq_zero_iff.mp hsin2
      apply hsin4
      rw [hsin4_eq, hsin0, mul_zero, zero_mul]
  omega

/-- **Eqs. (185)–(190)** (`main.tex:185-190`):
`|cat_6(R_θ)⟩ = 2^{-5/2}((1 - e^{4iθ})|0^6⟩ + (e^{6iθ} - e^{2iθ})|1^6⟩) +`
`e^{3iθ}(cos θ |E_6⟩ + i sin θ |K_6⟩)`. -/
theorem equatorialCat_six_decomp (θ : ℝ) :
    equatorialCat θ 6 =
      (((Real.sqrt ((2 : ℝ) ^ 5) : ℂ)⁻¹) * (1 - Complex.exp (4 * Complex.I * θ))) •
        ket (0 : Fin 6 → ZMod 2) +
      (((Real.sqrt ((2 : ℝ) ^ 5) : ℂ)⁻¹) *
          (Complex.exp (6 * Complex.I * θ) - Complex.exp (2 * Complex.I * θ))) •
        ket (fun _ : Fin 6 ↦ (1 : ZMod 2)) +
      (Complex.exp (3 * Complex.I * θ) * (Real.cos θ : ℂ)) • evenWeightState 6 +
      (Complex.exp (3 * Complex.I * θ) * (Complex.I * (Real.sin θ : ℂ))) •
        czEvenWeightState 6 := by
  let z : ℂ := Complex.exp (Complex.I * θ)
  have hz_pow : ∀ n : ℕ, Complex.exp ((n : ℂ) * Complex.I * θ) = z ^ n := fun n ↦ by
    rw [show (n : ℂ) * Complex.I * θ = (n : ℂ) * (Complex.I * θ) by ring, Complex.exp_nat_mul]
  have hcos_sin_add : Complex.exp (3 * Complex.I * θ) * (Real.cos θ : ℂ) +
      Complex.exp (3 * Complex.I * θ) * (Complex.I * (Real.sin θ : ℂ)) = z ^ 4 := by
    have h1 : (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) = z := by
      rw [show z = Complex.exp ((θ : ℂ) * Complex.I) by simp [z, mul_comm],
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
    calc
      Complex.exp (3 * Complex.I * θ) * (Real.cos θ : ℂ) +
          Complex.exp (3 * Complex.I * θ) * (Complex.I * (Real.sin θ : ℂ))
        = Complex.exp (((3 : ℕ) : ℂ) * Complex.I * θ) *
            ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) := by push_cast; ring
      _ = z ^ 3 * z := by rw [hz_pow 3, h1]
      _ = z ^ 4 := by ring
  have hcos_sin_sub : Complex.exp (3 * Complex.I * θ) * (Real.cos θ : ℂ) -
      Complex.exp (3 * Complex.I * θ) * (Complex.I * (Real.sin θ : ℂ)) = z ^ 2 := by
    have h1 : (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) =
        Complex.exp (-(Complex.I * θ)) := by
      rw [show -(Complex.I * θ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    calc
      Complex.exp (3 * Complex.I * θ) * (Real.cos θ : ℂ) -
          Complex.exp (3 * Complex.I * θ) * (Complex.I * (Real.sin θ : ℂ))
        = Complex.exp (3 * Complex.I * θ) *
            ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) := by ring
      _ = Complex.exp (3 * Complex.I * θ) * Complex.exp (-(Complex.I * θ)) := by rw [h1]
      _ = Complex.exp (((2 : ℕ) : ℂ) * Complex.I * θ) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
      _ = z ^ 2 := hz_pow 2
  have h1_iff : ∀ x : Fin 6 → ZMod 2, (x = fun _ ↦ 1) ↔ hammingNorm x = 6 := fun x ↦ by
    constructor
    · intro h; subst h; decide
    · intro h
      have hfull : Finset.univ.filter (fun i : Fin 6 ↦ x i ≠ 0) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [hammingNorm] using h)
      ext i
      have hi : i ∈ Finset.univ.filter (fun i : Fin 6 ↦ x i ≠ 0) := by rw [hfull]; exact mem_univ i
      exact (zmod2_cases_eq (x i)).resolve_left (Finset.mem_filter.mp hi).2
  ext x
  rw [equatorialCat_apply_of_pos θ (by omega), PiLp.add_apply, PiLp.add_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, ket_apply, ket_apply, evenWeightState_apply, czEvenWeightState_apply]
  have hw_le : hammingNorm x ≤ 6 := by
    simpa [hammingNorm] using Finset.card_le_univ (Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0)
  have he4 : Complex.exp (4 * Complex.I * θ) = z ^ 4 := by
    simpa using hz_pow 4
  have he6 : Complex.exp (6 * Complex.I * θ) = z ^ 6 := by
    simpa using hz_pow 6
  have he2 : Complex.exp (2 * Complex.I * θ) = z ^ 2 := by
    simpa using hz_pow 2
  simp only [Nat.reduceSub, hammingNorm_eq_zero.symm, h1_iff, he4, he6, he2]
  by_cases hev : Even (hammingNorm x)
  · simp only [hev, ↓reduceIte]
    rcases hev with ⟨k, hk⟩
    have hwk : hammingNorm x = 2 * k := by omega
    have hk_le : k ≤ 3 := by omega
    change ((Real.sqrt ((2 : ℝ) ^ 5) : ℂ)⁻¹) * z ^ hammingNorm x = _
    interval_cases k <;> simp only [hwk]
    · simp only [mul_zero, pow_zero, ↓reduceIte, show (0 : ℕ) ≠ 6 by omega, mul_one, mul_zero,
        add_zero, Nat.zero_sub, Nat.zero_div]
      linear_combination -((Real.sqrt ((2 : ℝ) ^ 5) : ℂ)⁻¹) * hcos_sin_add
    · simp only [mul_one, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 6 by omega, ↓reduceIte,
        mul_zero, add_zero, zero_add, Nat.reduceSub, show (2 : ℕ) * 1 / 2 = 1 from rfl, pow_one]
      linear_combination -((Real.sqrt ((2 : ℝ) ^ 5) : ℂ)⁻¹) * hcos_sin_sub
    · simp only [show 2 * 2 = 4 from rfl, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 6 by omega,
        ↓reduceIte, mul_zero, add_zero, zero_add, show (4 : ℕ) * (4 - 1) / 2 = 6 from rfl]
      have hneg : (-1 : ℂ) ^ 6 = 1 := by norm_num
      rw [hneg, one_mul]
      linear_combination -((Real.sqrt ((2 : ℝ) ^ 5) : ℂ)⁻¹) * hcos_sin_add
    · simp only [show 2 * 3 = 6 from rfl, show (6 : ℕ) ≠ 0 by omega, ↓reduceIte, mul_zero,
        zero_add, mul_one, show (6 : ℕ) * (6 - 1) / 2 = 15 from rfl]
      have hneg : (-1 : ℂ) ^ 15 = -1 := by norm_num
      rw [hneg]
      linear_combination -((Real.sqrt ((2 : ℝ) ^ 5) : ℂ)⁻¹) * hcos_sin_sub
  · have hne0 : hammingNorm x ≠ 0 := fun h ↦ hev (by rw [h]; exact ⟨0, rfl⟩)
    have hne6 : hammingNorm x ≠ 6 := fun h ↦ hev (by rw [h]; exact ⟨3, rfl⟩)
    simp [hev, hne0, hne6]

/-- Upper bound `χ(cat_6(R_θ)) ≤ 4` for every `θ : ℝ` (`main.tex:192`). -/
theorem stabilizerRank_equatorialCat_six_le (θ : ℝ) :
    stabilizerRank (equatorialCat θ 6) ≤ 4 := by
  refine stabilizerRank_le_of_decomp
    ![ket (0 : Fin 6 → ZMod 2), ket (fun _ : Fin 6 ↦ (1 : ZMod 2)),
      evenWeightState 6, czEvenWeightState 6]
    ![((Real.sqrt ((2 : ℝ) ^ 5) : ℂ)⁻¹) * (1 - Complex.exp (4 * Complex.I * θ)),
      ((Real.sqrt ((2 : ℝ) ^ 5) : ℂ)⁻¹) *
        (Complex.exp (6 * Complex.I * θ) - Complex.exp (2 * Complex.I * θ)),
      Complex.exp (3 * Complex.I * θ) * (Real.cos θ : ℂ),
      Complex.exp (3 * Complex.I * θ) * (Complex.I * (Real.sin θ : ℂ))]
    (fun i ↦ by
      fin_cases i
      · exact isStabilizerState_ket _
      · exact isStabilizerState_ket _
      · exact isStabilizerState_evenWeightState (by omega)
      · exact isStabilizerState_czEvenWeightState (by omega)) ?_
  rw [Fin.sum_univ_four]
  exact equatorialCat_six_decomp θ

end EquatorialDecomps

/-! ### 2. Bell contraction chain and Theorem 2 (`res equatorial`) -/

section Theorem2

/-- Signed equatorial cat state `2^{-1/2} (|R_θ⟩^{⊗ m} + s |R_θ^⊥⟩^{⊗ m})`. -/
def equatorialCatSigned (s : ℂ) (θ : ℝ) (m : ℕ) : QubitHilbert (Fin m) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (tensorPow (equatorialState θ) m + s • tensorPow (equatorialStatePerp θ) m)

/-- Equation lemma for `equatorialCatSigned`. -/
theorem equatorialCatSigned_eq (s : ℂ) (θ : ℝ) (m : ℕ) :
    equatorialCatSigned s θ m = ((Real.sqrt 2 : ℂ)⁻¹) •
      (tensorPow (equatorialState θ) m + s • tensorPow (equatorialStatePerp θ) m) := by rfl

/-- `equatorialCatSigned 1 θ m = equatorialCat θ m`. -/
theorem equatorialCatSigned_one (θ : ℝ) (m : ℕ) :
    equatorialCatSigned 1 θ m = equatorialCat θ m := by
  rw [equatorialCatSigned_eq, one_smul, equatorialCat_eq]

/-- Bell state `|Ψ⁺⟩ = 2^{-1/2}(|01⟩ + |10⟩)`. -/
def bellPsiPlus : QubitHilbert (Fin 2) :=
  Matrix.toEuclideanLin (PauliOp.pauliX (Pi.single (0 : Fin 2) 1)).toMatrix
    (WithLp.toLp 2 fun x : Fin 2 → ZMod 2 ↦
      if x = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
      else if x = fun _ ↦ 1 then Complex.I ^ (0 : ZMod 4).val * ((Real.sqrt 2 : ℂ)⁻¹)
      else 0)

/-- `|Ψ⁺⟩` is a stabilizer state. -/
theorem isStabilizerState_bellPsiPlus : IsStabilizerState bellPsiPlus :=
  isStabilizerState_toEuclideanLin_of_clifford (isCliffordUnitary_pauli _)
    (isStabilizerState_ghzPhase (by omega) 0)

private lemma bellPsiPlus_apply (x : Fin 2 → ZMod 2) :
    bellPsiPlus.ofLp x =
      if (x 0 = 0 ∧ x 1 = 1) ∨ (x 0 = 1 ∧ x 1 = 0) then ((Real.sqrt 2 : ℂ)⁻¹) else 0 := by
  rw [bellPsiPlus, ← PauliOp.toLin_def, pauliOp_toLin_apply]
  simp only [PauliOp.phase_pauliX, PauliOp.zVec_pauliX, PauliOp.xVec_pauliX, ZMod.val_zero,
    pow_zero, Pi.zero_apply, zero_mul, Finset.prod_const_one, mul_one, one_mul]
  rcases zmod2_cases_eq (x 0) with h0 | h0 <;> rcases zmod2_cases_eq (x 1) with h1 | h1
  · have hne0 : x + Pi.single 0 1 ≠ 0 := fun h ↦ by
      have := congrFun h 0; simp [h0] at this
    have hne1 : x + Pi.single 0 1 ≠ fun _ ↦ 1 := fun h ↦ by
      have := congrFun h 1; simp [h1] at this
    simp [h0, h1, hne0, hne1]
  · have h1' : x + Pi.single 0 1 = fun _ ↦ 1 := funext fun i ↦ by fin_cases i <;> simp [h0, h1]
    simp [h0, h1, h1']
  · have h0' : x + Pi.single 0 1 = 0 := funext fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, h0]
        decide
      · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply,
          Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Pi.zero_apply, h1, add_zero]
    simp [h0, h1, h0']
  · have hne0 : x + Pi.single 0 1 ≠ 0 := fun h ↦ by
      have := congrFun h 1; simp [h1] at this
    have hne1 : x + Pi.single 0 1 ≠ fun _ ↦ 1 := fun h ↦ by
      have := congrFun h 0; simp [h0] at this
    simp [h0, h1, hne0, hne1]

private lemma inner_bellPsiPlus_pair (u v : QubitHilbert (Fin 1)) :
    ⟪bellPsiPlus, reindexState (finCongr (by omega : 1 + 1 = 2))
      (reindexState finSumFinEquiv (tensorProd u v))⟫_ℂ =
      ((Real.sqrt 2 : ℂ)⁻¹) *
        (u.ofLp 0 * v.ofLp (fun _ ↦ 1) + u.ofLp (fun _ ↦ 1) * v.ofLp 0) := by
  let x01 : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then 0 else 1
  let x10 : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
  have hne : x01 ≠ x10 := fun h ↦ by have := congrFun h 0; simp [x01, x10] at this
  rw [PiLp.inner_apply]
  have hsupp : ∀ x : Fin 2 → ZMod 2, x ∉ ({x01, x10} : Finset _) →
      ⟪bellPsiPlus.ofLp x, (reindexState (finCongr (by omega : 1 + 1 = 2))
        (reindexState finSumFinEquiv (tensorProd u v))).ofLp x⟫_ℂ = 0 := fun x hx ↦ by
    rw [bellPsiPlus_apply]
    have hcond : ¬ ((x 0 = 0 ∧ x 1 = 1) ∨ (x 0 = 1 ∧ x 1 = 0)) := by
      rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact hx (Finset.mem_insert.mpr
          (Or.inl (funext fun i ↦ by fin_cases i <;> simp [x01, h0, h1])))
      · exact hx (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          (funext fun i ↦ by fin_cases i <;> simp [x10, h0, h1]))))
    simp [hcond]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ hsupp x hx), Finset.sum_pair hne]
  have hb01 : bellPsiPlus.ofLp x01 = (Real.sqrt 2 : ℂ)⁻¹ := by rw [bellPsiPlus_apply]; simp [x01]
  have hb10 : bellPsiPlus.ofLp x10 = (Real.sqrt 2 : ℂ)⁻¹ := by rw [bellPsiPlus_apply]; simp [x10]
  have hp01 : (reindexState (finCongr (by omega : 1 + 1 = 2))
      (reindexState finSumFinEquiv (tensorProd u v))).ofLp x01 =
      u.ofLp 0 * v.ofLp (fun _ ↦ 1) := by
    rw [reindexState_apply, reindexState_apply, tensorProd_apply]
    have hL : ((x01 ∘ ⇑(finCongr (by omega : 1 + 1 = 2))) ∘ ⇑finSumFinEquiv) ∘ Sum.inl = 0 :=
      funext fun i ↦ by fin_cases i; rfl
    have hR : ((x01 ∘ ⇑(finCongr (by omega : 1 + 1 = 2))) ∘ ⇑finSumFinEquiv) ∘ Sum.inr =
        fun _ ↦ 1 := funext fun i ↦ by fin_cases i; rfl
    rw [hL, hR]
  have hp10 : (reindexState (finCongr (by omega : 1 + 1 = 2))
      (reindexState finSumFinEquiv (tensorProd u v))).ofLp x10 =
      u.ofLp (fun _ ↦ 1) * v.ofLp 0 := by
    rw [reindexState_apply, reindexState_apply, tensorProd_apply]
    have hL : ((x10 ∘ ⇑(finCongr (by omega : 1 + 1 = 2))) ∘ ⇑finSumFinEquiv) ∘ Sum.inl =
        fun _ ↦ 1 := funext fun i ↦ by fin_cases i; rfl
    have hR : ((x10 ∘ ⇑(finCongr (by omega : 1 + 1 = 2))) ∘ ⇑finSumFinEquiv) ∘ Sum.inr = 0 :=
      funext fun i ↦ by fin_cases i; rfl
    rw [hL, hR]
  rw [hb01, hb10, hp01, hp10, RCLike.inner_apply, RCLike.inner_apply]
  simp only [map_inv₀, Complex.conj_ofReal]; ring

/-- Contracting `⟨Ψ⁺|` against one qubit of `equatorialCatSigned s₁ θ a` and one qubit of
`equatorialCatSigned s₂ θ b` yields `equatorialCatSigned (-(s₁ * s₂)) θ ((a - 1) + (b - 1))`
with stabilizer rank at most the product of their ranks. -/
theorem stabilizerRank_equatorialCatSigned_contract_le (s₁ s₂ : ℂ) (θ : ℝ)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    stabilizerRank (equatorialCatSigned (-(s₁ * s₂)) θ ((a - 1) + (b - 1))) ≤
      stabilizerRank (equatorialCatSigned s₁ θ a) *
        stabilizerRank (equatorialCatSigned s₂ θ b) := by
  let e1 : Fin 1 ⊕ Fin (a - 1) ≃ Fin a :=
    finSumFinEquiv.trans (finCongr (by omega : 1 + (a - 1) = a))
  let e2 : Fin 1 ⊕ Fin (b - 1) ≃ Fin b :=
    finSumFinEquiv.trans (finCongr (by omega : 1 + (b - 1) = b))
  let eSwap : Fin 2 ⊕ (Fin (a - 1) ⊕ Fin (b - 1)) ≃ Fin a ⊕ Fin b :=
    (Equiv.sumCongr (finCongr (by omega : 2 = 1 + 1) |>.trans finSumFinEquiv.symm)
      (Equiv.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans
        ((Equiv.sumCongr (Equiv.refl _)
          ((Equiv.sumAssoc _ _ _).symm.trans
            ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans
              (Equiv.sumAssoc _ _ _)))).trans
          ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr e1 e2))))
  have hreidx_pair : ∀ (ψ₁ ψ₂ : QubitHilbert (Fin 1)),
      reindexState eSwap.symm (tensorProd (tensorPow ψ₁ a) (tensorPow ψ₂ b)) =
        tensorProd (reindexState (finCongr (by omega : 1 + 1 = 2))
          (reindexState finSumFinEquiv (tensorProd ψ₁ ψ₂)))
          (tensorProd (tensorPow ψ₁ (a - 1)) (tensorPow ψ₂ (b - 1))) := by
    intro ψ₁ ψ₂
    ext x
    rw [reindexState_apply, tensorProd_apply, tensorProd_apply, tensorProd_apply,
      reindexState_apply, reindexState_apply, tensorProd_apply,
      tensorPow_apply, tensorPow_apply, tensorPow_apply, tensorPow_apply]
    have hl : (∏ i : Fin a, ψ₁.ofLp (fun _ ↦ ((x ∘ eSwap.symm) ∘ Sum.inl) i)) =
        ψ₁.ofLp (fun _ ↦ x (Sum.inl 0)) *
          ∏ j : Fin (a - 1), ψ₁.ofLp (fun _ ↦ x (Sum.inr (Sum.inl j))) := by
      refine (Fintype.prod_equiv e1.symm
        (fun i : Fin a ↦ ψ₁.ofLp (fun _ ↦ ((x ∘ eSwap.symm) ∘ Sum.inl) i))
        (fun s : Fin 1 ⊕ Fin (a - 1) ↦
          ψ₁.ofLp (fun _ ↦ x (match s with
            | Sum.inl _ => Sum.inl 0
            | Sum.inr j => Sum.inr (Sum.inl j))))
        fun i ↦ ?_).trans ?_
      · refine congrArg ψ₁.ofLp (funext fun _ ↦ congrArg x ?_)
        apply eSwap.injective; rw [Equiv.apply_symm_apply]
        cases h : e1.symm i with
        | inl u =>
          have hu : u = 0 := Subsingleton.elim _ _; subst hu
          have : i = e1 (Sum.inl 0) := by rw [← h, Equiv.apply_symm_apply]
          rw [this]; rfl
        | inr j =>
          have : i = e1 (Sum.inr j) := by rw [← h, Equiv.apply_symm_apply]
          rw [this]; rfl
      · rw [Fintype.prod_sum_type, Fin.prod_univ_one]
    have hr : (∏ i : Fin b, ψ₂.ofLp (fun _ ↦ ((x ∘ eSwap.symm) ∘ Sum.inr) i)) =
        ψ₂.ofLp (fun _ ↦ x (Sum.inl 1)) *
          ∏ j : Fin (b - 1), ψ₂.ofLp (fun _ ↦ x (Sum.inr (Sum.inr j))) := by
      refine (Fintype.prod_equiv e2.symm
        (fun i : Fin b ↦ ψ₂.ofLp (fun _ ↦ ((x ∘ eSwap.symm) ∘ Sum.inr) i))
        (fun s : Fin 1 ⊕ Fin (b - 1) ↦
          ψ₂.ofLp (fun _ ↦ x (match s with
            | Sum.inl _ => Sum.inl 1
            | Sum.inr j => Sum.inr (Sum.inr j))))
        fun i ↦ ?_).trans ?_
      · refine congrArg ψ₂.ofLp (funext fun _ ↦ congrArg x ?_)
        apply eSwap.injective; rw [Equiv.apply_symm_apply]
        cases h : e2.symm i with
        | inl u =>
          have hu : u = 0 := Subsingleton.elim _ _; subst hu
          have : i = e2 (Sum.inl 0) := by rw [← h, Equiv.apply_symm_apply]
          rw [this]; rfl
        | inr j =>
          have : i = e2 (Sum.inr j) := by rw [← h, Equiv.apply_symm_apply]
          rw [this]; rfl
      · rw [Fintype.prod_sum_type, Fin.prod_univ_one]
    rw [hl, hr]
    have h0 : (((x ∘ Sum.inl) ∘ ⇑(finCongr (by omega : 1 + 1 = 2))) ∘ ⇑finSumFinEquiv) ∘ Sum.inl =
        fun _ : Fin 1 ↦ x (Sum.inl 0) := funext fun i ↦ by fin_cases i; rfl
    have h1 : (((x ∘ Sum.inl) ∘ ⇑(finCongr (by omega : 1 + 1 = 2))) ∘ ⇑finSumFinEquiv) ∘ Sum.inr =
        fun _ : Fin 1 ↦ x (Sum.inl 1) := funext fun i ↦ by fin_cases i; rfl
    rw [h0, h1]
    have hL2 : (∏ j : Fin (a - 1), ψ₁.ofLp (fun _ ↦ x (Sum.inr (Sum.inl j)))) =
        ∏ j : Fin (a - 1), ψ₁.ofLp (fun _ ↦ ((x ∘ Sum.inr) ∘ Sum.inl) j) := rfl
    have hR2 : (∏ j : Fin (b - 1), ψ₂.ofLp (fun _ ↦ x (Sum.inr (Sum.inr j)))) =
        ∏ j : Fin (b - 1), ψ₂.ofLp (fun _ ↦ ((x ∘ Sum.inr) ∘ Sum.inr) j) := rfl
    rw [hL2, hR2]; ring
  let z : ℂ := Complex.exp (Complex.I * θ)
  have hR0 : (equatorialState θ).ofLp 0 = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [equatorialState_eq, mkQubit_apply]; simp
  have hR1 : (equatorialState θ).ofLp (fun _ ↦ 1) = ((Real.sqrt 2 : ℂ)⁻¹) * z := by
    rw [equatorialState_eq, mkQubit_apply]; simp [show (1 : ZMod 2) ≠ 0 by decide, z]
  have hRp0 : (equatorialStatePerp θ).ofLp 0 = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [equatorialStatePerp_eq, mkQubit_apply]; simp
  have hRp1 : (equatorialStatePerp θ).ofLp (fun _ ↦ 1) = -(((Real.sqrt 2 : ℂ)⁻¹) * z) := by
    rw [equatorialStatePerp_eq, mkQubit_apply]; simp [show (1 : ZMod 2) ≠ 0 by decide, z]
  have h11 : ⟪bellPsiPlus, reindexState (finCongr (by omega : 1 + 1 = 2))
      (reindexState finSumFinEquiv (tensorProd (equatorialState θ) (equatorialState θ)))⟫_ℂ =
      ((Real.sqrt 2 : ℂ)⁻¹) * z := by
    rw [inner_bellPsiPlus_pair, hR0, hR1]
    calc
      ((Real.sqrt 2 : ℂ)⁻¹) *
          (((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt 2 : ℂ)⁻¹) * z) +
            (((Real.sqrt 2 : ℂ)⁻¹) * z) * ((Real.sqrt 2 : ℂ)⁻¹))
        = (2 : ℂ) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
            ((Real.sqrt 2 : ℂ)⁻¹) * z := by ring
      _ = ((Real.sqrt 2 : ℂ)⁻¹) * z := by rw [inv_sqrt2_mul_inv_sqrt2_eq]; simp
  have h12 : ⟪bellPsiPlus, reindexState (finCongr (by omega : 1 + 1 = 2))
      (reindexState finSumFinEquiv
        (tensorProd (equatorialState θ) (equatorialStatePerp θ)))⟫_ℂ = 0 := by
    rw [inner_bellPsiPlus_pair, hR0, hR1, hRp0, hRp1]; ring
  have h21 : ⟪bellPsiPlus, reindexState (finCongr (by omega : 1 + 1 = 2))
      (reindexState finSumFinEquiv
        (tensorProd (equatorialStatePerp θ) (equatorialState θ)))⟫_ℂ = 0 := by
    rw [inner_bellPsiPlus_pair, hR0, hR1, hRp0, hRp1]; ring
  have h22 : ⟪bellPsiPlus, reindexState (finCongr (by omega : 1 + 1 = 2))
      (reindexState finSumFinEquiv
        (tensorProd (equatorialStatePerp θ) (equatorialStatePerp θ)))⟫_ℂ =
      -(((Real.sqrt 2 : ℂ)⁻¹) * z) := by
    rw [inner_bellPsiPlus_pair, hRp0, hRp1]
    calc
      ((Real.sqrt 2 : ℂ)⁻¹) *
          (((Real.sqrt 2 : ℂ)⁻¹) * -(((Real.sqrt 2 : ℂ)⁻¹) * z) +
            -(((Real.sqrt 2 : ℂ)⁻¹) * z) * ((Real.sqrt 2 : ℂ)⁻¹))
        = -(2 : ℂ) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
            ((Real.sqrt 2 : ℂ)⁻¹) * z := by ring
      _ = -(((Real.sqrt 2 : ℂ)⁻¹) * z) := by rw [inv_sqrt2_mul_inv_sqrt2_eq]; simp
  have hctr_eq : contractLeft bellPsiPlus
      (reindexState eSwap.symm
        (tensorProd (equatorialCatSigned s₁ θ a) (equatorialCatSigned s₂ θ b))) =
      ((2 : ℂ)⁻¹ * z) • reindexState finSumFinEquiv.symm
        (equatorialCatSigned (-(s₁ * s₂)) θ ((a - 1) + (b - 1))) := by
    rw [equatorialCatSigned_eq s₁ θ a, equatorialCatSigned_eq s₂ θ b,
      tensorProd_smul_left, tensorProd_smul_right, smul_smul,
      tensorProd_add_left, tensorProd_add_right, tensorProd_add_right,
      tensorProd_smul_right, tensorProd_smul_left, tensorProd_smul_left, tensorProd_smul_right,
      smul_smul, reindexState_smul, reindexState_add, reindexState_add, reindexState_add,
      reindexState_smul, reindexState_smul, reindexState_smul,
      contractLeft_smul_right, contractLeft_add_right, contractLeft_add_right,
      contractLeft_add_right, contractLeft_smul_right, contractLeft_smul_right,
      contractLeft_smul_right, hreidx_pair, hreidx_pair, hreidx_pair, hreidx_pair,
      contractLeft_tensorProd, contractLeft_tensorProd, contractLeft_tensorProd,
      contractLeft_tensorProd, h11, h12, h21, h22]
    simp only [zero_smul, smul_zero, add_zero, zero_add]
    rw [equatorialCatSigned_eq, reindexState_smul, reindexState_add, reindexState_smul,
      ← reindexState_tensorPow_sum (equatorialState θ) (a - 1) (b - 1),
      ← reindexState_tensorPow_sum (equatorialStatePerp θ) (a - 1) (b - 1),
      reindexState_symm_apply, reindexState_symm_apply]
    ext x
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    linear_combination
      (z * ((tensorProd (tensorPow (equatorialState θ) (a - 1))
          (tensorPow (equatorialState θ) (b - 1))).ofLp x +
        (-(s₁ * s₂)) * (tensorProd (tensorPow (equatorialStatePerp θ) (a - 1))
          (tensorPow (equatorialStatePerp θ) (b - 1))).ofLp x)) *
        ((Real.sqrt 2 : ℂ)⁻¹) * inv_sqrt2_mul_inv_sqrt2_eq
  have hcoef_ne : ((2 : ℂ)⁻¹ * z) ≠ 0 := mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  calc
    stabilizerRank (equatorialCatSigned (-(s₁ * s₂)) θ ((a - 1) + (b - 1)))
      = stabilizerRank (reindexState finSumFinEquiv.symm
          (equatorialCatSigned (-(s₁ * s₂)) θ ((a - 1) + (b - 1)))) :=
        (stabilizerRank_reindex _ _).symm
    _ = stabilizerRank (((2 : ℂ)⁻¹ * z) • reindexState finSumFinEquiv.symm
          (equatorialCatSigned (-(s₁ * s₂)) θ ((a - 1) + (b - 1)))) :=
        (stabilizerRank_smul hcoef_ne _).symm
    _ = stabilizerRank (contractLeft bellPsiPlus
          (reindexState eSwap.symm
            (tensorProd (equatorialCatSigned s₁ θ a) (equatorialCatSigned s₂ θ b)))) := by
        rw [hctr_eq]
    _ ≤ stabilizerRank (reindexState eSwap.symm
          (tensorProd (equatorialCatSigned s₁ θ a) (equatorialCatSigned s₂ θ b))) :=
        stabilizerRank_contractLeft_le_of_isStabilizerState isStabilizerState_bellPsiPlus _
    _ = stabilizerRank (tensorProd (equatorialCatSigned s₁ θ a) (equatorialCatSigned s₂ θ b)) :=
        stabilizerRank_reindex _ _
    _ ≤ stabilizerRank (equatorialCatSigned s₁ θ a) *
          stabilizerRank (equatorialCatSigned s₂ θ b) :=
        stabilizerRank_tensorProd_le _ _

/-- Chain bound `χ(cat_{8k + 6}(R_θ)) ≤ 4^{2k + 1}` for every `θ : ℝ` and `k : ℕ`. -/
theorem stabilizerRank_equatorialCat_chain (θ : ℝ) (k : ℕ) :
    stabilizerRank (equatorialCat θ (8 * k + 6)) ≤ 4 ^ (2 * k + 1) := by
  induction k with
  | zero =>
    simpa using stabilizerRank_equatorialCat_six_le θ
  | succ k ih =>
    have h6 : stabilizerRank (equatorialCatSigned 1 θ 6) ≤ 4 := by
      rw [equatorialCatSigned_one]; exact stabilizerRank_equatorialCat_six_le θ
    have ih' : stabilizerRank (equatorialCatSigned 1 θ (8 * k + 6)) ≤ 4 ^ (2 * k + 1) := by
      rw [equatorialCatSigned_one]; exact ih
    have hstep1 := stabilizerRank_equatorialCatSigned_contract_le 1 1 θ
      (a := 8 * k + 6) (b := 6) (by omega) (by omega)
    have hidx1 : (8 * k + 6 - 1) + (6 - 1) = 8 * k + 10 := by omega
    rw [hidx1, mul_one] at hstep1
    have hstep2 := stabilizerRank_equatorialCatSigned_contract_le (-1) 1 θ
      (a := 8 * k + 10) (b := 6) (by omega) (by omega)
    have hidx2 : (8 * k + 10 - 1) + (6 - 1) = 8 * (k + 1) + 6 := by omega
    rw [hidx2, neg_mul, one_mul, neg_neg, equatorialCatSigned_one] at hstep2
    calc
      stabilizerRank (equatorialCat θ (8 * (k + 1) + 6))
        ≤ stabilizerRank (equatorialCatSigned (-1) θ (8 * k + 10)) *
            stabilizerRank (equatorialCatSigned 1 θ 6) := hstep2
      _ ≤ (stabilizerRank (equatorialCatSigned 1 θ (8 * k + 6)) *
            stabilizerRank (equatorialCatSigned 1 θ 6)) *
            stabilizerRank (equatorialCatSigned 1 θ 6) := Nat.mul_le_mul_right _ hstep1
      _ ≤ (4 ^ (2 * k + 1) * 4) * 4 :=
            Nat.mul_le_mul (Nat.mul_le_mul ih' h6) h6
      _ = 4 ^ (2 * (k + 1) + 1) := by ring

/-- Exact chain bound from the proof of Theorem 2 (`main.tex:207`):
`χ(R_θ^{⊗ (24t + 6)}) ≤ 2^{12t + 4}` for every `θ : ℝ` and `t : ℕ`. -/
theorem stabilizerRank_equatorial_chain_exact (θ : ℝ) (t : ℕ) :
    stabilizerRank (tensorPow (equatorialState θ) (24 * t + 6)) ≤ 2 ^ (12 * t + 4) := by
  have hcat : stabilizerRank (genCat (equatorialState θ) (equatorialStatePerp θ) (24 * t + 6)) ≤
      4 ^ (6 * t + 1) := by
    rw [← equatorialCat_eq_genCat]
    have h := stabilizerRank_equatorialCat_chain θ (3 * t)
    have h1 : 8 * (3 * t) + 6 = 24 * t + 6 := by omega
    have h2 : 2 * (3 * t) + 1 = 6 * t + 1 := by omega
    rw [h2] at h
    exact h1 ▸ h
  calc
    stabilizerRank (tensorPow (equatorialState θ) (24 * t + 6))
      ≤ 4 * stabilizerRank (genCat (equatorialState θ) (equatorialStatePerp θ) (24 * t + 6)) :=
        stabilizerRank_tensorPow_le_four_mul_genCat (norm_equatorialState θ)
          (inner_equatorialState_perp θ) (by omega)
    _ ≤ 4 * 4 ^ (6 * t + 1) := Nat.mul_le_mul_left 4 hcat
    _ = 2 ^ (12 * t + 4) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
        congr 1; omega

/-- Uniform non-asymptotic upper bound `χ(R_θ^{⊗ m}) ≤ 256 · 2^{m/2}` for every angle `θ : ℝ`
and every `m : ℕ` (with constant independent of `θ`). -/
theorem stabilizerRank_equatorial_pow_le (θ : ℝ) (m : ℕ) :
    (stabilizerRank (tensorPow (equatorialState θ) m) : ℝ) ≤
      256 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
  let k : ℕ := m / 8 + 1
  have hm_le : m ≤ 8 * k + 6 := by omega
  have hne : equatorialState θ ≠ 0 := by
    intro h; have := norm_equatorialState θ; rw [h, norm_zero] at this; norm_num at this
  have hcat : stabilizerRank (genCat (equatorialState θ) (equatorialStatePerp θ) (8 * k + 6)) ≤
      4 ^ (2 * k + 1) := by
    rw [← equatorialCat_eq_genCat]; exact stabilizerRank_equatorialCat_chain θ k
  have hnat : stabilizerRank (tensorPow (equatorialState θ) m) ≤ 16 * 2 ^ (4 * k) := by
    calc
      stabilizerRank (tensorPow (equatorialState θ) m)
        ≤ stabilizerRank (tensorPow (equatorialState θ) (8 * k + 6)) :=
          stabilizerRank_tensorPow_le_of_le hne hm_le
      _ ≤ 4 * stabilizerRank (genCat (equatorialState θ) (equatorialStatePerp θ) (8 * k + 6)) :=
          stabilizerRank_tensorPow_le_four_mul_genCat (norm_equatorialState θ)
            (inner_equatorialState_perp θ) (by omega)
      _ ≤ 4 * 4 ^ (2 * k + 1) := Nat.mul_le_mul_left 4 hcat
      _ = 16 * 2 ^ (4 * k) := by
          rw [pow_succ, show (4 : ℕ) ^ (2 * k) = (2 ^ 2) ^ (2 * k) by norm_num, ← pow_mul]
          ring_nf
  have hreal : (stabilizerRank (tensorPow (equatorialState θ) m) : ℝ) ≤
      16 * (2 : ℝ) ^ (4 * k) := by exact_mod_cast hnat
  have h4k_le : (4 * (k : ℝ)) ≤ (m : ℝ) / 2 + 4 := by
    have h8k : 8 * k ≤ m + 8 := by omega
    have h8kr : (8 : ℝ) * (k : ℝ) ≤ (m : ℝ) + 8 := by exact_mod_cast h8k
    linarith
  have hpow_le : (2 : ℝ) ^ (4 * k) ≤ 16 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    push_cast
    calc
      (2 : ℝ) ^ (4 * (k : ℝ))
        ≤ (2 : ℝ) ^ ((m : ℝ) / 2 + 4) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h4k_le
      _ = (2 : ℝ) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ (4 : ℝ) :=
          Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _
      _ = 16 * (2 : ℝ) ^ ((m : ℝ) / 2) := by norm_num; ring
  linarith

/-- **Theorem 2** (`res equatorial`, `main.tex:200-205`):
For every angle `θ : ℝ`, `χ(R_θ^{⊗ m}) = O(2^{m/2})`. -/
theorem theorem_equatorial_bound (θ : ℝ) :
    (fun m : ℕ ↦ (stabilizerRank (tensorPow (equatorialState θ) m) : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ (2 : ℝ) ^ ((m : ℝ) / 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨256, Filter.Eventually.of_forall fun m ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact stabilizerRank_equatorial_pow_le θ m

end Theorem2

/-! ### 3. Symmetric subspace, Watrous's Lemma, and Theorem 3 (`res general`) -/

section WatrousAndTheorem3

/-- The symmetric subspace of `m` qubits: states invariant under all qubit permutations. -/
def symmetricSubspace (m : ℕ) : Submodule ℂ (QubitHilbert (Fin m)) where
  carrier := { ψ | ∀ σ : Equiv.Perm (Fin m), reindexState σ ψ = ψ }
  add_mem' := fun hψ hφ σ ↦ by rw [reindexState_add, hψ σ, hφ σ]
  zero_mem' := fun σ ↦ by ext x; simp
  smul_mem' := fun c _ hψ σ ↦ by rw [reindexState_smul, hψ σ]

/-- Membership characterization for `symmetricSubspace m`. -/
theorem mem_symmetricSubspace_iff {m : ℕ} {ψ : QubitHilbert (Fin m)} :
    ψ ∈ symmetricSubspace m ↔ ∀ σ : Equiv.Perm (Fin m), reindexState σ ψ = ψ := by rfl

/-- Unnormalized `m`-qubit Dicke vector of Hamming weight `k`: `∑_{|x| = k} |x⟩`. -/
def dickeVec (m k : ℕ) : QubitHilbert (Fin m) :=
  WithLp.toLp 2 fun x : Fin m → ZMod 2 ↦ if hammingNorm x = k then 1 else 0

@[simp]
theorem dickeVec_apply (m k : ℕ) (x : Fin m → ZMod 2) :
    (dickeVec m k).ofLp x = if hammingNorm x = k then 1 else 0 := by rfl

/-- Every symmetric tensor power `|ψ⟩^{⊗ m}` lies in `symmetricSubspace m`. -/
theorem tensorPow_mem_symmetricSubspace (ψ : QubitHilbert (Fin 1)) (m : ℕ) :
    tensorPow ψ m ∈ symmetricSubspace m := by
  rw [mem_symmetricSubspace_iff]
  intro σ
  ext x
  rw [reindexState_apply, tensorPow_apply, tensorPow_apply]
  exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl

private lemma exists_perm_of_hammingNorm_eq {m : ℕ} {x y : Fin m → ZMod 2}
    (h : hammingNorm x = hammingNorm y) :
    ∃ σ : Equiv.Perm (Fin m), y ∘ σ = x := by
  let sx : Finset (Fin m) := Finset.univ.filter fun i ↦ x i ≠ 0
  let sy : Finset (Fin m) := Finset.univ.filter fun i ↦ y i ≠ 0
  have hcard : sx.card = sy.card := h
  have hcard_c : sxᶜ.card = syᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  let e1 : { i // i ∈ sx } ≃ { i // i ∈ sy } :=
    sx.equivFin.trans (sy.equivFinOfCardEq hcard.symm).symm
  let e2 : { i // i ∉ sx } ≃ { i // i ∉ sy } :=
    (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm).trans
      ((sxᶜ.equivFin.trans (syᶜ.equivFinOfCardEq hcard_c.symm).symm).trans
        (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))
  let σ : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (· ∈ sx)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ sy)))
  refine ⟨σ, funext fun i ↦ ?_⟩
  by_cases hi : i ∈ sx
  · have hσ : σ i ∈ sy := by
      have : σ i = (e1 ⟨i, hi⟩).1 := by
        simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi,
          Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
      rw [this]; exact (e1 ⟨i, hi⟩).2
    have hxi : x i = 1 := (zmod2_cases_eq (x i)).resolve_left (Finset.mem_filter.mp hi).2
    have hyi : y (σ i) = 1 := (zmod2_cases_eq (y (σ i))).resolve_left (Finset.mem_filter.mp hσ).2
    exact hyi.trans hxi.symm
  · have hσ : σ i ∉ sy := by
      have : σ i = (e2 ⟨i, hi⟩).1 := by
        simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi,
          Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
      rw [this]; exact (e2 ⟨i, hi⟩).2
    have hxi : x i = 0 := by
      by_contra hne; exact hi (Finset.mem_filter.mpr ⟨mem_univ i, hne⟩)
    have hyi : y (σ i) = 0 := by
      by_contra hne; exact hσ (Finset.mem_filter.mpr ⟨mem_univ _, hne⟩)
    exact hyi.trans hxi.symm

private lemma symmetricSubspace_eq_sum_dicke {m : ℕ} {ψ : QubitHilbert (Fin m)}
    (hψ : ψ ∈ symmetricSubspace m) :
    ∃ c : ℕ → ℂ, ψ = ∑ k ∈ Finset.range (m + 1), c k • dickeVec m k := by
  let canon : ℕ → (Fin m → ZMod 2) := fun k i ↦ if i.val < k then 1 else 0
  have hcanon_w : ∀ k ≤ m, hammingNorm (canon k) = k := fun k hk ↦ by
    have hfil : Finset.univ.filter (fun i : Fin m ↦ canon k i ≠ 0) =
        Finset.univ.filter (fun i : Fin m ↦ i.val < k) := by
      ext i; simp [canon]
    change (Finset.univ.filter (fun i : Fin m ↦ canon k i ≠ 0)).card = k
    rw [hfil]
    refine (Finset.card_bij (fun (i : Fin m) _ ↦ i.val) ?_ ?_ ?_).trans (Finset.card_range k)
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro a _ b _ h; exact Fin.ext h
    · intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, hj'⟩, rfl⟩
  refine ⟨fun k ↦ ψ.ofLp (canon k), ?_⟩
  ext x
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hw_le : hammingNorm x ≤ m := by
    simpa [hammingNorm] using Finset.card_le_univ (Finset.univ.filter fun i : Fin m ↦ x i ≠ 0)
  rw [Finset.sum_eq_single (hammingNorm x)]
  · simp only [PiLp.smul_apply, smul_eq_mul, dickeVec_apply, ↓reduceIte, mul_one]
    obtain ⟨σ, hσ⟩ := exists_perm_of_hammingNorm_eq (hcanon_w (hammingNorm x) hw_le).symm
    have hsym := congrArg (fun v : QubitHilbert (Fin m) ↦ v.ofLp (canon (hammingNorm x))) (hψ σ)
    rw [reindexState_apply, hσ] at hsym
    exact hsym
  · intro k _ hkne
    simp only [PiLp.smul_apply, smul_eq_mul, dickeVec_apply]
    simp [Ne.symm hkne]
  · intro hmem
    exact (hmem (Finset.mem_range.mpr (by omega))).elim

private lemma tensorPow_mkQubit_eq_sum_dicke {a : ℂ} (ha : a ≠ 0) (b : ℂ) (m : ℕ) :
    tensorPow (mkQubit a b) m =
      a ^ m • ∑ k ∈ Finset.range (m + 1), (b / a) ^ k • dickeVec m k := by
  ext x
  rw [tensorPow_mkQubit_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  have hw_le : hammingNorm x ≤ m := by
    simpa [hammingNorm] using Finset.card_le_univ (Finset.univ.filter fun i : Fin m ↦ x i ≠ 0)
  rw [Finset.sum_eq_single (hammingNorm x)]
  · simp only [PiLp.smul_apply, smul_eq_mul, dickeVec_apply, ↓reduceIte, mul_one, div_pow]
    have hsplit : a ^ m = a ^ (m - hammingNorm x) * a ^ hammingNorm x := by
      rw [← pow_add, Nat.sub_add_cancel hw_le]
    rw [hsplit, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ ha)]
  · intro k _ hkne; simp [Ne.symm hkne]
  · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim

/-- **Watrous's Lemma** (`watrous lemma`, Theorem 7.5 in Watrous 2018, `main.tex:218-221`):
If `A ⊆ ℂ` has cardinality `|A| ≥ m + 1`, then `{ |v⟩^{⊗ m} : v ∈ S(A) }` spans
`symmetricSubspace m`. -/
theorem lemma_watrous_symmetric_span (m : ℕ) (A : Set ℂ)
    (hA : ((m + 1 : ℕ) : ℕ∞) ≤ A.encard) :
    Submodule.span ℂ
      { φ : QubitHilbert (Fin m) | ∃ a ∈ A, ∃ b ∈ A, φ = tensorPow (mkQubit a b) m } =
      symmetricSubspace m := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro φ ⟨a, _, b, _, rfl⟩
    exact tensorPow_mem_symmetricSubspace _ m
  · obtain ⟨f, hf_mem, hf_inj⟩ := (Set.le_encard_iff_exists_fin_injective A (m + 1)).mp hA
    by_cases hm0 : m = 0
    · subst hm0
      intro ψ hψ
      obtain ⟨c, rfl⟩ := symmetricSubspace_eq_sum_dicke hψ
      rw [Finset.range_one, Finset.sum_singleton]
      have hd0 : dickeVec 0 0 = tensorPow (mkQubit (f 0) (f 0)) 0 := by
        ext x
        rw [dickeVec_apply, tensorPow_apply, Fin.prod_univ_zero]
        have hw : hammingNorm x = 0 := by simp [hammingNorm]
        simp [hw]
      rw [hd0]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f 0, hf_mem 0, f 0, hf_mem 0, rfl⟩)
    · have ha0_ex : ∃ a₀ ∈ A, a₀ ≠ 0 := by
        by_cases h0 : f 0 = 0
        · refine ⟨f ⟨1, by omega⟩, hf_mem _, fun h1 ↦ ?_⟩
          have heq := hf_inj (h0.trans h1.symm)
          exact (by simp : (0 : Fin (m + 1)) ≠ ⟨1, by omega⟩) heq
        · exact ⟨f 0, hf_mem 0, h0⟩
      obtain ⟨a₀, ha₀_mem, ha₀_ne⟩ := ha0_ex
      let r : Fin (m + 1) → ℂ := fun i ↦ f i / a₀
      have hr_inj : Function.Injective r := fun i j hij ↦ by
        apply hf_inj
        exact (div_left_inj₀ ha₀_ne).mp hij
      have hdet_ne : (Matrix.vandermonde r).det ≠ 0 :=
        Matrix.det_vandermonde_ne_zero_iff.mpr hr_inj
      have hdicke_mem : ∀ k : Fin (m + 1),
          dickeVec m k.val ∈ Submodule.span ℂ
            { φ : QubitHilbert (Fin m) | ∃ a ∈ A, ∃ b ∈ A, φ = tensorPow (mkQubit a b) m } := by
        intro k
        have hvand := TauCeti.det_vandermonde_smul_eq_sum_adjugate_smul r (dickeVec m) k
        have hsum_mem : (Matrix.vandermonde r).det • dickeVec m k.val ∈ Submodule.span ℂ
            { φ : QubitHilbert (Fin m) | ∃ a ∈ A, ∃ b ∈ A, φ = tensorPow (mkQubit a b) m } := by
          rw [hvand]
          refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
          have hpow := tensorPow_mkQubit_eq_sum_dicke ha₀_ne (f i) m
          have hrew : (∑ j ∈ Finset.range (m + 1), r i ^ j • dickeVec m j) =
              (a₀ ^ m)⁻¹ • tensorPow (mkQubit a₀ (f i)) m := by
            rw [hpow, inv_smul_smul₀ (pow_ne_zero m ha₀_ne)]
          rw [hrew]
          exact Submodule.smul_mem _ _
            (Submodule.subset_span ⟨a₀, ha₀_mem, f i, hf_mem i, rfl⟩)
        have hsmul := Submodule.smul_mem _ ((Matrix.vandermonde r).det)⁻¹ hsum_mem
        rwa [inv_smul_smul₀ hdet_ne] at hsmul
      intro ψ hψ
      obtain ⟨c, rfl⟩ := symmetricSubspace_eq_sum_dicke hψ
      refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
      exact hdicke_mem ⟨k, Finset.mem_range.mp hk⟩

/-- **Eq. (232)** (`main.tex:232`): every symmetric tensor power `|ψ⟩^{⊗ m}` of a single-qubit state
`ψ` is a linear combination of the `m + 1` equatorial tensor powers at angles
`θ_s = 2π s / (m + 1)`. -/
theorem tensorPow_eq_sum_equatorial (ψ : QubitHilbert (Fin 1)) (m : ℕ) :
    ∃ c : Fin (m + 1) → ℂ,
      tensorPow ψ m =
        ∑ s : Fin (m + 1),
          c s • tensorPow (equatorialState (2 * Real.pi * (s : ℝ) / ((m + 1 : ℕ) : ℝ))) m := by
  let θ : Fin (m + 1) → ℝ := fun s ↦ 2 * Real.pi * (s : ℝ) / ((m + 1 : ℕ) : ℝ)
  let r : Fin (m + 1) → ℂ := fun s ↦ Complex.exp (Complex.I * θ s)
  have hr_inj : Function.Injective r := by
    intro s t hst
    have hmul : (θ s : ℂ) * Complex.I = Complex.I * θ s := mul_comm _ _
    have hmul' : (θ t : ℂ) * Complex.I = Complex.I * θ t := mul_comm _ _
    have hst' : Complex.exp (Complex.I * θ s) = Complex.exp (Complex.I * θ t) := hst
    have hsub : Complex.exp (((θ s - θ t : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      rw [sub_mul, Complex.exp_sub, hmul, hmul', hst', div_self (Complex.exp_ne_zero _)]
    rw [Complex.exp_eq_one_iff] at hsub
    obtain ⟨k, hk⟩ := hsub
    have hreal : θ s - θ t = (k : ℝ) * (2 * Real.pi) := by
      have hIm := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re] at hIm
      linarith
    have hpi : 0 < 2 * Real.pi := by positivity
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hdiff : ((s : ℝ) - (t : ℝ)) / ((m + 1 : ℕ) : ℝ) = (k : ℝ) := by
      have h1 : (2 * Real.pi) * (((s : ℝ) - (t : ℝ)) / ((m + 1 : ℕ) : ℝ)) =
          (2 * Real.pi) * (k : ℝ) := by
        simp only [θ] at hreal
        have hrew : 2 * Real.pi * (s : ℝ) / ((m + 1 : ℕ) : ℝ) -
            2 * Real.pi * (t : ℝ) / ((m + 1 : ℕ) : ℝ) =
            (2 * Real.pi) * (((s : ℝ) - (t : ℝ)) / ((m + 1 : ℕ) : ℝ)) := by ring
        linarith
      exact mul_left_cancel₀ (ne_of_gt hpi) h1
    have hlt1 : |((s : ℝ) - (t : ℝ)) / ((m + 1 : ℕ) : ℝ)| < 1 := by
      rw [abs_div, abs_of_pos hm_pos, div_lt_one hm_pos, abs_lt]
      have hs : (s : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast s.isLt
      have ht : (t : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast t.isLt
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
      constructor <;> linarith
    rw [hdiff] at hlt1
    have hk0 : k = 0 := by
      have hlt_int : |k| < 1 := by exact_mod_cast hlt1
      rw [abs_lt] at hlt_int; omega
    rw [hk0, Int.cast_zero, div_eq_zero_iff] at hdiff
    rcases hdiff with hst0 | hm0
    · have hst_eq : (s : ℝ) = (t : ℝ) := by linarith
      exact Fin.ext (by exact_mod_cast hst_eq)
    · exact absurd hm0 (ne_of_gt hm_pos)
  have hdet_ne : (Matrix.vandermonde r).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hr_inj
  have heq_dicke : ∀ s : Fin (m + 1),
      ∑ j ∈ Finset.range (m + 1), r s ^ j • dickeVec m j =
        (Real.sqrt 2 : ℂ) ^ m • tensorPow (equatorialState (θ s)) m := fun s ↦ by
    have hne : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
    have hpow := tensorPow_mkQubit_eq_sum_dicke hne
      (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (Complex.I * θ s)) m
    have hdiv : ((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * θ s)) / ((Real.sqrt 2 : ℂ)⁻¹) =
        r s := by
      rw [mul_div_cancel_left₀ _ hne]
    rw [hdiv, ← equatorialState_eq] at hpow
    rw [hpow, smul_smul, ← mul_pow, mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))), one_pow, one_smul]
  obtain ⟨α, hα⟩ := symmetricSubspace_eq_sum_dicke (tensorPow_mem_symmetricSubspace ψ m)
  refine ⟨fun s ↦ ∑ k : Fin (m + 1),
      α k.val * (Matrix.vandermonde r).det⁻¹ * (Matrix.vandermonde r).adjugate k s *
        (Real.sqrt 2 : ℂ) ^ m, ?_⟩
  rw [hα, ← Fin.sum_univ_eq_sum_range (fun k ↦ α k • dickeVec m k) (m + 1)]
  have hterm : ∀ k : Fin (m + 1),
      α k.val • dickeVec m k.val =
        ∑ s : Fin (m + 1),
          (α k.val * (Matrix.vandermonde r).det⁻¹ * (Matrix.vandermonde r).adjugate k s *
              (Real.sqrt 2 : ℂ) ^ m) • tensorPow (equatorialState (θ s)) m := fun k ↦ by
    have hvand := TauCeti.det_vandermonde_smul_eq_sum_adjugate_smul r (dickeVec m) k
    have hd : dickeVec m k.val =
        (Matrix.vandermonde r).det⁻¹ •
          ∑ s : Fin (m + 1), (Matrix.vandermonde r).adjugate k s •
            ((Real.sqrt 2 : ℂ) ^ m • tensorPow (equatorialState (θ s)) m) := by
      rw [← inv_smul_smul₀ hdet_ne (dickeVec m k.val), hvand]
      congr 1; refine Finset.sum_congr rfl fun s _ ↦ by rw [heq_dicke s]
    rw [hd, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [smul_smul]; congr 1; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_smul]

/-- Non-asymptotic upper bound `χ(ψ^{⊗ m}) ≤ 256 · (m + 1) · 2^{m/2}` for every single-qubit
state `ψ` and every `m : ℕ`. -/
theorem stabilizerRank_general_pow_le (ψ : QubitHilbert (Fin 1)) (m : ℕ) :
    (stabilizerRank (tensorPow ψ m) : ℝ) ≤
      256 * ((m : ℝ) + 1) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
  obtain ⟨c, hc⟩ := tensorPow_eq_sum_equatorial ψ m
  let θ : Fin (m + 1) → ℝ := fun s ↦ 2 * Real.pi * (s : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hsum : stabilizerRank (tensorPow ψ m) ≤
      ∑ s : Fin (m + 1), stabilizerRank (tensorPow (equatorialState (θ s)) m) := by
    rw [hc]
    exact (stabilizerRank_sum_le _ _).trans
      (Finset.sum_le_sum fun s _ ↦ stabilizerRank_smul_le (c s) _)
  have hreal : (stabilizerRank (tensorPow ψ m) : ℝ) ≤
      ∑ s : Fin (m + 1), (stabilizerRank (tensorPow (equatorialState (θ s)) m) : ℝ) := by
    exact_mod_cast hsum
  calc
    (stabilizerRank (tensorPow ψ m) : ℝ)
      ≤ ∑ s : Fin (m + 1), (stabilizerRank (tensorPow (equatorialState (θ s)) m) : ℝ) := hreal
    _ ≤ ∑ _s : Fin (m + 1), (256 * (2 : ℝ) ^ ((m : ℝ) / 2)) :=
        Finset.sum_le_sum fun s _ ↦ stabilizerRank_equatorial_pow_le (θ s) m
    _ = ((m + 1 : ℕ) : ℝ) * (256 * (2 : ℝ) ^ ((m : ℝ) / 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 256 * ((m : ℝ) + 1) * (2 : ℝ) ^ ((m : ℝ) / 2) := by push_cast; ring

/-- **Theorem 3** (`res general`, `main.tex:223-228`):
For every single-qubit state `ψ`, `χ(ψ^{⊗ m}) = O((m + 1) 2^{m/2})`. -/
theorem theorem_general_bound (ψ : QubitHilbert (Fin 1)) :
    (fun m : ℕ ↦ (stabilizerRank (tensorPow ψ m) : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ ((m : ℝ) + 1) * (2 : ℝ) ^ ((m : ℝ) / 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨256, Filter.Eventually.of_forall fun m ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  simpa [mul_assoc] using stabilizerRank_general_pow_le ψ m

end WatrousAndTheorem3

end Papers.arxiv_2106_07740
