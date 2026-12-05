module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João H. Romeiro, Frederico Brito, "Quantum
   amplitude damping for solving homogeneous linear differential equations: A noninterferometric
   algorithm", arXiv:2111.05646, https://arxiv.org/abs/2111.05646, DOI:
   https://doi.org/10.1103/PhysRevA.107.012431. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05646.ErrorAnalysis
public import Papers.arxiv_2111_05646.ProbabilityBoost

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Notes: Counterexample Witnesses and Non-Degenerate Domain Instantiations

Provides compiling counterexamples (under standard Lean axioms) for the four source-level
discrepancies identified in Appendices A and C of `arXiv:2111.05646` (each paired with its sharp
repair in `Algorithm.lean` and `ErrorAnalysis.lean`), together with concrete non-diagonal `2 × 2`
intended-domain witnesses demonstrating joint satisfiability of all headline theorem hypotheses:

* `counterexample_appendixA_missing_sqrt` (`main.tex:370`): omitting the square root in
  `G₀|ψ₂⟩ / ⟨ψ₂|G₀†G₀|ψ₂⟩` produces a non-unit vector whenever `0 < ‖G₀|ψ₂⟩‖ < 1`.
* `counterexample_appendixC_linear_vs_sq_qpe_tail` (`main.tex:482, 493`): the linear-amplitude tail
  square `(∑_{|j|>p} |α_{j|i}|)²` strictly exceeds `∑_{|j|>p} |α_{j|i}|²` at `l = 3, φ = 1/32,
  p = 1, t = 0`.
* `counterexample_appendixC_precision_endpoint` (`main.tex:517`): `|e^{b_{+p|i} t} - e^{a_i t}|²`
  strictly exceeds `|e^{b_{-p|i} t} - e^{a_i t}|²` at `L = 10, p = 1, ‖A‖ = 1, t = 1, d_i = 5,
  a_i = 0.54`.
* `counterexample_appendixC_missing_At_factor` (`main.tex:524`): omitting the `‖A‖ t` factor from
  `e^{‖A‖ t p / L} - 1` fails at `‖A‖ = 2, t = 1, p = 1, L = 2`.
* `counterexample_appendixC_upper_gap_wraparound` (`main.tex:538`, Eq. 18): bounding only `1/κ`
  without the upper spectral gap `Δ_top` allows wraparound at `m = L - 1` with `Ω(e^t)` circuit
  error for every `l ≥ 2` and `t > 0` even with `‖A‖ = 1` and `κ ≤ 2`.
* `witness_posDef_nonDiagonal_exact_phase` and `witness_negDef_nonDiagonal_generalized`: concrete
  non-diagonal `2 × 2` Hermitian matrices instantiating the positive-definite, generalized
  Hermitian, probability-boosting, and end-to-end error theorems.
-/

public section

namespace Papers.arxiv_2111_05646

open scoped ComplexOrder Kronecker Matrix
open Filter Matrix Topology

section Counterexamples

/-- **Counterexample to Appendix A (`main.tex:370`):** dividing the post-selected state
`v = G₀ |ψ₂⟩` by `⟨ψ₂|G₀†G₀|ψ₂⟩ = ‖v‖²` instead of `√⟨ψ₂|G₀†G₀|ψ₂⟩ = ‖v‖` fails to yield a
normalized quantum state. Concretely, for a single `sim`-AD module with `θ = π / 2` acting on
`|0⟩_env ⊗ |1⟩`, `‖v‖ = cos(π / 4) = √2 / 2`, so `‖(‖v‖²)⁻¹ • v‖ = √2 ≠ 1`. -/
theorem counterexample_appendixA_missing_sqrt :
    let v : EuclideanSpace ℂ Bool :=
      Cslib.Quantum.condState false
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (simADGate (Real.pi / 2))
          (Cslib.Quantum.prodState (Cslib.Quantum.ket false) (Cslib.Quantum.ket true)))
    ‖((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ • v‖ ≠ 1 ∧ 1 < ‖((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ • v‖ := by
  dsimp only
  set v : EuclideanSpace ℂ Bool :=
    Cslib.Quantum.condState false
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (simADGate (Real.pi / 2))
        (Cslib.Quantum.prodState (Cslib.Quantum.ket false) (Cslib.Quantum.ket true)))
  have hv_eq : v = ((Real.cos (Real.pi / 4) : ℝ) : ℂ) • Cslib.Quantum.ket true := by
    dsimp only [v]
    rw [simADGate_condState_zero]
    apply PiLp.ext
    intro b
    rw [Matrix.ofLp_toEuclideanCLM]
    cases b
    · simp [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, krausE0_apply]
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, Cslib.Quantum.ket_apply,
        ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, krausE0_apply]
      congr 2; ring
  have hcos_eq : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hnorm_v : ‖v‖ = Real.sqrt 2 / 2 := by
    rw [hv_eq, norm_smul, Cslib.Quantum.norm_ket, mul_one, Complex.norm_real, hcos_eq,
      Real.norm_of_nonneg (by positivity)]
  have hsq_pos : 0 < ‖v‖ ^ 2 := by rw [hnorm_v]; positivity
  have hscaled : ‖((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ • v‖ = Real.sqrt 2 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le, hnorm_v]
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [hsq]
    ring
  have hgt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [hscaled]
  exact ⟨ne_of_gt hgt, hgt⟩

/-- Auxiliary helper: for nonnegative `f`, `∑ x ∈ s, f x ^ 2 ≤ (∑ x ∈ s, f x) ^ 2`. -/
private theorem sum_sq_le_sq_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∑ x ∈ s, f x ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∑ x ∈ s, f x :=
      Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have ih' := ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith

/-- **Counterexample to Appendix C (`main.tex:482, 493`):** with `l = 3` (`L = 8`), `φ = 1 / 32`,
`p = 1`, and `t = 0`, the linear-amplitude tail square `(∑_{m ∈ tail} |β_m|)²` strictly exceeds
the squared-amplitude tail sum `∑_{m ∈ tail} |β_m|²` (reversing the claimed inequality on line 493).
-/
theorem counterexample_appendixC_linear_vs_sq_qpe_tail :
    have : NeZero (2 ^ 3) := ⟨by positivity⟩
    let tail := qpeTailSet 3 (nearestPhaseIndex (2 ^ 3) (1 / 32 : ℝ)) 1
    ∑ m ∈ tail, ‖qpeAmp (2 ^ 3) (1 / 32 : ℝ) m‖ ^ 2 <
      (∑ m ∈ tail, ‖qpeAmp (2 ^ 3) (1 / 32 : ℝ) m‖) ^ 2 := by
  have : NeZero (2 ^ 3) := ⟨by positivity⟩
  set tail := qpeTailSet 3 (nearestPhaseIndex (2 ^ 3) (1 / 32 : ℝ)) 1
  have hd0 : nearestPhaseIndex (2 ^ 3) (1 / 32 : ℝ) = 0 := by
    have hround0 : round (((2 ^ 3 : ℕ) : ℝ) * (1 / 32 : ℝ)) = 0 := by
      have hval : ((2 ^ 3 : ℕ) : ℝ) * (1 / 32 : ℝ) = 1 / 4 := by norm_num
      rw [hval, round_eq]
      norm_num
    rw [nearestPhaseIndex_eq, hround0, Int.cast_zero]
  have h2_mem : (2 : ZMod (2 ^ 3)) ∈ tail := by
    rw [mem_qpeTailSet_iff, hd0]
    intro j hj hEq
    have hj_cases : j = -1 ∨ j = 0 ∨ j = 1 := by
      have := abs_le.mp hj; omega
    rcases hj_cases with rfl | rfl | rfl <;> revert hEq <;> decide
  have h3_mem : (3 : ZMod (2 ^ 3)) ∈ tail := by
    rw [mem_qpeTailSet_iff, hd0]
    intro j hj hEq
    have hj_cases : j = -1 ∨ j = 0 ∨ j = 1 := by
      have := abs_le.mp hj; omega
    rcases hj_cases with rfl | rfl | rfl <;> revert hEq <;> decide
  have h23_ne : (2 : ZMod (2 ^ 3)) ≠ (3 : ZMod (2 ^ 3)) := by decide
  have hamp_pos : ∀ m : ZMod (2 ^ 3), 0 < ‖qpeAmp (2 ^ 3) (1 / 32 : ℝ) m‖ := by
    intro m
    set θ : ℝ := (1 / 32 : ℝ) - (m.val : ℝ) / ((2 ^ 3 : ℕ) : ℝ)
    have hθ_ne : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk' : (θ : ℂ) = (k : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hk)
      have hθk : θ = (k : ℝ) := by exact_mod_cast hk'
      have h32 : (1 : ℤ) - 4 * (m.val : ℤ) = 32 * k := by
        have hR : (1 : ℝ) - 4 * (m.val : ℝ) = 32 * (k : ℝ) := by
          simp only [θ] at hθk
          push_cast at hθk
          linarith
        exact_mod_cast hR
      omega
    rw [norm_qpeAmp_eq_sin_div (1 / 32 : ℝ) m hθ_ne]
    have hsin_num : |Real.sin (Real.pi * ((2 ^ 3 : ℕ) : ℝ) * θ)| = Real.sqrt 2 / 2 := by
      let km : ℤ := -(m.val : ℤ)
      have harg : Real.pi * ((2 ^ 3 : ℕ) : ℝ) * θ = Real.pi / 4 + (km : ℝ) * Real.pi := by
        simp only [θ, km]
        push_cast
        ring
      rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, _root_.one_zpow,
        one_mul, Real.sin_pi_div_four, abs_of_pos (by positivity)]
    have hsin_den_pos : 0 < |Real.sin (Real.pi * θ)| := by
      rw [abs_pos]
      intro hsin0
      rw [Real.sin_eq_zero_iff] at hsin0
      obtain ⟨k, hk⟩ := hsin0
      have hθk : θ = (k : ℝ) := by
        have := mul_right_cancel₀ Real.pi_ne_zero (by linarith : θ * Real.pi = (k : ℝ) * Real.pi)
        exact this
      have h32 : (1 : ℤ) - 4 * (m.val : ℤ) = 32 * k := by
        have hR : (1 : ℝ) - 4 * (m.val : ℝ) = 32 * (k : ℝ) := by
          simp only [θ] at hθk
          push_cast at hθk
          linarith
        exact_mod_cast hR
      omega
    rw [hsin_num]
    positivity
  set f : ZMod (2 ^ 3) → ℝ := fun m ↦ ‖qpeAmp (2 ^ 3) (1 / 32 : ℝ) m‖
  set rest := (tail.erase 2).erase 3
  have h3_in_er : (3 : ZMod (2 ^ 3)) ∈ tail.erase 2 := Finset.mem_erase.mpr ⟨h23_ne.symm, h3_mem⟩
  have hsum_split : ∑ m ∈ tail, f m = f 2 + f 3 + ∑ m ∈ rest, f m := by
    rw [← Finset.add_sum_erase tail f h2_mem, ← Finset.add_sum_erase (tail.erase 2) f h3_in_er]
    ring
  have hsum_sq_split : ∑ m ∈ tail, f m ^ 2 = f 2 ^ 2 + f 3 ^ 2 + ∑ m ∈ rest, f m ^ 2 := by
    rw [← Finset.add_sum_erase tail (fun m ↦ f m ^ 2) h2_mem,
      ← Finset.add_sum_erase (tail.erase 2) (fun m ↦ f m ^ 2) h3_in_er]
    ring
  have hrest_sq : ∑ m ∈ rest, f m ^ 2 ≤ (∑ m ∈ rest, f m) ^ 2 :=
    sum_sq_le_sq_sum rest f fun m _ ↦ norm_nonneg _
  have hrest_nn : 0 ≤ ∑ m ∈ rest, f m := Finset.sum_nonneg fun m _ ↦ norm_nonneg _
  have hf2 : 0 < f 2 := hamp_pos 2
  have hf3 : 0 < f 3 := hamp_pos 3
  dsimp only
  change ∑ m ∈ tail, f m ^ 2 < (∑ m ∈ tail, f m) ^ 2
  rw [hsum_split, hsum_sq_split]
  nlinarith

/-- **Counterexample to Appendix C (`main.tex:517`):** taking `L = 10`, `p = 1`, `‖A‖ = 1`,
`t = 1`, `a_i = 0.54`, and `d_i = round(10 (1 - 0.54)) = 5`, the endpoint `j = +p = +1`
(`b_{+1|i} = 0.4`) incurs strictly larger squared exponential error than `j = -p = -1`
(`b_{-1|i} = 0.6`), refuting `|e^{b_{j|i} t} - e^{a_i t}|² ≤ |e^{b_{-p|i} t} - e^{a_i t}|²`. -/
theorem counterexample_appendixC_precision_endpoint :
    let L : ℝ := 10
    let a_i : ℝ := 27 / 50
    let d_i : ℤ := round (L * (1 - a_i))
    let b : ℤ → ℝ := fun j ↦ 1 * (1 - ((d_i + j : ℤ) : ℝ) / L)
    d_i = 5 ∧
    |Real.exp (b (-1) * 1) - Real.exp (a_i * 1)| ^ 2 <
      |Real.exp (b 1 * 1) - Real.exp (a_i * 1)| ^ 2 := by
  dsimp only
  have hd : round ((10 : ℝ) * (1 - 27 / 50 : ℝ)) = 5 := by
    have hval : (10 : ℝ) * (1 - 27 / 50 : ℝ) = 23 / 5 := by norm_num
    rw [hval, round_eq]
    norm_num
  refine ⟨hd, ?_⟩
  rw [hd]
  have hb_neg : (1 : ℝ) * (1 - (((5 : ℤ) + -1 : ℤ) : ℝ) / 10) * 1 = 3 / 5 := by norm_num
  have hb_pos : (1 : ℝ) * (1 - (((5 : ℤ) + 1 : ℤ) : ℝ) / 10) * 1 = 2 / 5 := by norm_num
  have ha : (27 / 50 : ℝ) * 1 = 27 / 50 := by norm_num
  rw [hb_neg, hb_pos, ha]
  have he1 : Real.exp (3 / 50 : ℝ) ≤ 50 / 47 := by
    have h := Real.add_one_le_exp (-(3 / 50 : ℝ))
    rw [Real.exp_neg] at h
    have hpos : (0 : ℝ) < Real.exp (3 / 50 : ℝ) := Real.exp_pos _
    have hinv : (47 / 50 : ℝ) ≤ (Real.exp (3 / 50 : ℝ))⁻¹ := by linarith
    have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 47 / 50) hinv
    simp only [one_div, inv_inv] at h1
    linarith
  have he2 : Real.exp (-(7 / 50 : ℝ)) ≤ 50 / 57 := by
    have h := Real.add_one_le_exp (7 / 50 : ℝ)
    rw [Real.exp_neg]
    have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 57 / 50)
      (by linarith : 57 / 50 ≤ Real.exp (7 / 50 : ℝ))
    simp only [one_div] at h1
    linarith
  have hsum_lt : Real.exp (3 / 50 : ℝ) + Real.exp (-(7 / 50 : ℝ)) < 2 := by
    linarith [he1, he2]
  have hpos_diff1 : 0 ≤ Real.exp (3 / 5 : ℝ) - Real.exp (27 / 50 : ℝ) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num))
  have hneg_diff2 : Real.exp (2 / 5 : ℝ) - Real.exp (27 / 50 : ℝ) ≤ 0 :=
    sub_nonpos.mpr (Real.exp_le_exp.mpr (by norm_num))
  rw [abs_of_nonneg hpos_diff1, abs_of_nonpos hneg_diff2]
  have hfac1 : Real.exp (3 / 5 : ℝ) - Real.exp (27 / 50 : ℝ) =
      Real.exp (27 / 50 : ℝ) * (Real.exp (3 / 50 : ℝ) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 1; norm_num
  have hfac2 : -(Real.exp (2 / 5 : ℝ) - Real.exp (27 / 50 : ℝ)) =
      Real.exp (27 / 50 : ℝ) * (1 - Real.exp (-(7 / 50 : ℝ))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  have hstrict : Real.exp (3 / 5 : ℝ) - Real.exp (27 / 50 : ℝ) <
      -(Real.exp (2 / 5 : ℝ) - Real.exp (27 / 50 : ℝ)) := by
    rw [hfac1, hfac2]
    exact mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)
  nlinarith

/-- **Counterexample to Appendix C (`main.tex:524`):** at `‖A‖ = 2`, `t = 1`, `p = 1`, `L = 2`,
`b_{0|i} = 1`, and `b_{-p|i} = 2`, the true squared shift `e^{2 b_{0|i} t} (e^{‖A‖ t p / L} - 1)²`
strictly exceeds the paper's `e^{2 b_{0|i} t} (e^{p / L} - 1)²` (which dropped `‖A‖ t`). -/
theorem counterexample_appendixC_missing_At_factor :
    let aNorm : ℝ := 2
    let t : ℝ := 1
    let p : ℝ := 1
    let L : ℝ := 2
    let b₀ : ℝ := 1
    let b_neg_p : ℝ := b₀ + aNorm * p / L
    Real.exp (2 * b₀ * t) * |Real.exp (p / L) - 1| ^ 2 <
      |Real.exp (b_neg_p * t) - Real.exp (b₀ * t)| ^ 2 := by
  dsimp only
  have hrew : Real.exp ((1 + 2 * 1 / 2) * 1) - Real.exp (1 * 1) =
      Real.exp 1 * (Real.exp 1 - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; norm_num
  rw [hrew, abs_mul, mul_pow, abs_of_pos (Real.exp_pos 1), ← Real.exp_nat_mul]
  have h2 : (2 : ℕ) * (1 : ℝ) = 2 * 1 * 1 := by norm_num
  rw [h2]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  have h1 : 0 < Real.exp (1 / 2 : ℝ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have h2' : Real.exp (1 / 2 : ℝ) - 1 < Real.exp 1 - 1 := by
    linarith [Real.exp_lt_exp.mpr (show (1 / 2 : ℝ) < 1 by norm_num)]
  rw [abs_of_pos h1, abs_of_pos (lt_trans h1 h2')]
  nlinarith

/-- **Counterexample to Appendix C (`main.tex:538` and Eq. 18):** guarding only the lower spectral
ratio `1 / κ` without the upper spectral gap `Δ_top = min_{a_i < ‖A‖} (1 - a_i / ‖A‖)` fails to
prevent modular wraparound past `0` into `m = L - 1`. For every `l ≥ 2` (`L = 2^l`) and `t > 0`,
`A = diag(1, 1 - 1 / (2 L))` is positive definite with `‖A‖₂ = 1` and `κ ≤ 2`, yet the exact
unapproximated 3-register circuit error on `x₀ = |1⟩` is at least
`(2 / (3 π)) * (exp((1 - 1 / (2 L)) t) - exp(t / L))`. -/
theorem counterexample_appendixC_upper_gap_wraparound {l : ℕ} (hl : 2 ≤ l) {t : ℝ} (ht : 0 < t) :
    have : NeZero (2 ^ l) := ⟨by positivity⟩
    let L : ℕ := 2 ^ l
    let A : Matrix Bool Bool ℂ :=
      Matrix.diagonal fun b : Bool ↦
        if b then (((1 : ℝ) - 1 / (2 * (L : ℝ)) : ℝ) : ℂ) else (1 : ℂ)
    ∃ (hA : A.PosDef),
      spectralOpNorm A = 1 ∧
      (∀ i : Bool, (1 / 2 : ℝ) ≤ hA.1.eigenvalues i / spectralOpNorm A) ∧
      (let U : Matrix.unitaryGroup Bool ℂ := ⟨posDefUnitary A, posDefUnitary_mem_unitaryGroup hA.1⟩
       let θ : Fin l → ℝ := fun k ↦ adAngle (spectralOpNorm A) t l k.val
       let x₀ : EuclideanSpace ℂ Bool := Cslib.Quantum.ket true
       let init : EuclideanSpace ℂ ((Fin l → Bool) × (ZMod L × Bool)) :=
         Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
           (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod L)) (normalizedState x₀))
       let out : EuclideanSpace ℂ ((Fin l → Bool) × (ZMod L × Bool)) :=
         Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ).1 init
       2 / (3 * Real.pi) *
           (Real.exp ((1 - 1 / (2 * (L : ℝ))) * t) - Real.exp (t / (L : ℝ))) ≤
         ‖((‖x₀‖ * Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) •
             Cslib.Quantum.condState (fun _ : Fin l ↦ false) out -
           Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod L)) (exactSolution A x₀ t)‖) := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  set L : ℕ := 2 ^ l
  have hLge4 : 4 ≤ L :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hl)
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hLge4R : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLge4
  set μ : ℝ := 1 - 1 / (2 * (L : ℝ))
  have hμ_ge_half : (1 / 2 : ℝ) ≤ μ := by
    have : 1 / (2 * (L : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    simp only [μ]; linarith
  have hμ_lt1 : μ < 1 := by
    have : 0 < 1 / (2 * (L : ℝ)) := by positivity
    simp only [μ]; linarith
  set A : Matrix Bool Bool ℂ :=
    Matrix.diagonal fun b : Bool ↦ if b then (μ : ℂ) else (1 : ℂ)
  have hAherm : A.IsHermitian := by
    ext a b; cases a <;> cases b <;> simp [A, Matrix.conjTranspose_apply]
  have hApos : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hAherm, fun z hz ↦ ?_⟩
    have hdot : star z ⬝ᵥ (A *ᵥ z) =
        ((‖z false‖ ^ 2 + μ * ‖z true‖ ^ 2 : ℝ) : ℂ) := by
      simp only [A, Matrix.mulVec_diagonal, dotProduct, Fintype.sum_bool, Pi.star_apply,
        ↓reduceIte, Bool.false_eq_true, one_mul, Complex.ofReal_add, Complex.ofReal_mul]
      have hsq : ∀ c : ℂ, star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := fun c ↦ by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq (z false), ← mul_assoc, mul_comm (star (z true)) (μ : ℂ), mul_assoc, hsq (z true),
        add_comm]
    rw [hdot, Complex.zero_lt_real]
    have hne : z false ≠ 0 ∨ z true ≠ 0 := by
      by_contra h
      push Not at h
      apply hz
      funext b
      cases b with
      | false => exact h.1
      | true => exact h.2
    rcases hne with hf | ht'
    · have : 0 < ‖z false‖ ^ 2 := pow_pos (norm_pos_iff.mpr hf) 2
      nlinarith [sq_nonneg ‖z true‖]
    · have : 0 < ‖z true‖ ^ 2 := pow_pos (norm_pos_iff.mpr ht') 2
      nlinarith [sq_nonneg ‖z false‖]
  -- Eigenvalues of `A` belong to `{1, μ}`, with `1` achieved, so `spectralOpNorm A = 1`.
  have heig_mem : ∀ i : Bool, hAherm.eigenvalues i = 1 ∨ hAherm.eigenvalues i = μ := by
    intro i
    have hpoly : (A - (1 : Matrix Bool Bool ℂ)) * (A - (μ : ℂ) • (1 : Matrix Bool Bool ℂ)) = 0 := by
      ext a b
      cases a <;> cases b <;> simp [A, Matrix.mul_apply]
    have hvC : A *ᵥ (hAherm.eigenvectorBasis i).ofLp =
        (hAherm.eigenvalues i : ℂ) • (hAherm.eigenvectorBasis i).ofLp := by
      funext r
      simpa [Pi.smul_apply, Complex.real_smul] using congrFun (hAherm.mulVec_eigenvectorBasis i) r
    have hstep1 : (A - (μ : ℂ) • (1 : Matrix Bool Bool ℂ)) *ᵥ (hAherm.eigenvectorBasis i).ofLp =
        ((hAherm.eigenvalues i - μ : ℝ) : ℂ) • (hAherm.eigenvectorBasis i).ofLp := by
      rw [Matrix.sub_mulVec, hvC, Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul]
      congr 1; simp [Complex.ofReal_sub]
    have hstep2 :
        ((A - (1 : Matrix Bool Bool ℂ)) * (A - (μ : ℂ) • (1 : Matrix Bool Bool ℂ))) *ᵥ
          (hAherm.eigenvectorBasis i).ofLp =
        (((hAherm.eigenvalues i - 1) * (hAherm.eigenvalues i - μ) : ℝ) : ℂ) •
          (hAherm.eigenvectorBasis i).ofLp := by
      rw [← Matrix.mulVec_mulVec, hstep1, Matrix.mulVec_smul, Matrix.sub_mulVec, hvC,
        Matrix.one_mulVec]
      have hone : (hAherm.eigenvalues i : ℂ) • (hAherm.eigenvectorBasis i).ofLp -
          (hAherm.eigenvectorBasis i).ofLp =
          ((hAherm.eigenvalues i : ℂ) - 1) • (hAherm.eigenvectorBasis i).ofLp := by
        rw [sub_smul, one_smul]
      rw [hone, smul_smul]
      congr 1; push_cast; ring
    rw [hpoly, Matrix.zero_mulVec] at hstep2
    have hv_ne : (hAherm.eigenvectorBasis i).ofLp ≠ 0 := by
      intro h0
      have h1 := hAherm.eigenvectorBasis.orthonormal.1 i
      have hv0 : hAherm.eigenvectorBasis i = 0 := PiLp.ext fun k ↦ congrFun h0 k
      rw [hv0, norm_zero] at h1
      norm_num at h1
    have hsc : (((hAherm.eigenvalues i - 1) * (hAherm.eigenvalues i - μ) : ℝ) : ℂ) = 0 :=
      (smul_eq_zero.mp hstep2.symm).resolve_right hv_ne
    have hscR : (hAherm.eigenvalues i - 1) * (hAherm.eigenvalues i - μ) = 0 := by
      exact_mod_cast hsc
    rcases mul_eq_zero.mp hscR with h1 | h2
    · left; linarith
    · right; linarith
  have hAnorm : spectralOpNorm A = 1 := by
    apply le_antisymm
    · rw [spectralOpNorm_eq_sup_abs_eigenvalues hAherm]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rcases heig_mem i with h1 | h2
      · rw [h1]; norm_num
      · rw [h2, abs_of_pos (by linarith)]; linarith
    · have h1 := norm_toEuclideanCLM_le A (Cslib.Quantum.ket false)
      have hAket : Matrix.toEuclideanCLM (𝕜 := ℂ) A (Cslib.Quantum.ket false) =
          Cslib.Quantum.ket false := by
        apply PiLp.ext; intro b; rw [Matrix.ofLp_toEuclideanCLM]
        cases b <;> simp [A, Matrix.mulVec_diagonal, Cslib.Quantum.ket_apply]
      rw [hAket, Cslib.Quantum.norm_ket, mul_one] at h1
      exact h1
  refine ⟨hApos, hAnorm, ?_, ?_⟩
  · intro i
    rw [hAnorm, div_one]
    rcases heig_mem i with h1 | h2
    · linarith
    · linarith
  · dsimp only
    set U : Matrix.unitaryGroup Bool ℂ := ⟨posDefUnitary A, posDefUnitary_mem_unitaryGroup hAherm⟩
    set θ : Fin l → ℝ := fun k ↦ adAngle (spectralOpNorm A) t l k.val
    set x₀ : EuclideanSpace ℂ Bool := Cslib.Quantum.ket true
    have hG : ∀ x y : Fin l → Bool,
        tensorKrausE0 θ x y =
          dampingOp (spectralOpNorm A) t l (bitsEquivZMod l x) (bitsEquivZMod l y) :=
      fun x y ↦ tensorKrausE0_eq_dampingOp (spectralOpNorm_nonneg _) ht.le l x y
    let b : ZMod L → ℝ := fun j ↦ spectralOpNorm A * (1 - (j.val : ℝ) / (L : ℝ))
    have hdamp_eq : dampingOp (spectralOpNorm A) t l =
        Matrix.diagonal (fun j : ZMod L ↦
          ((Real.exp (-(spectralOpNorm A - b j) * t) : ℝ) : ℂ)) := by
      rw [dampingOp_eq_diagonal]
      congr 1; funext j
      have harg : -spectralOpNorm A * (j.val : ℝ) * t / (L : ℝ) =
          -(spectralOpNorm A - b j) * t := by
        simp only [b]; field_simp [hLpos.ne']; ring
      rw [harg]
    -- Show `x₀ = ket true` is an eigenvector of `A` with eigenvalue `μ`, so its support in
    -- `hAherm.eigenvectorBasis` lies entirely on indices `i` with `hAherm.eigenvalues i = μ`.
    have hAx0 : Matrix.toEuclideanCLM (𝕜 := ℂ) A x₀ = (μ : ℂ) • x₀ := by
      apply PiLp.ext; intro r; rw [Matrix.ofLp_toEuclideanCLM]
      cases r <;> simp [A, x₀, Matrix.mulVec_diagonal, Cslib.Quantum.ket_apply]
    have hcoeff_zero_of_one :
        ∀ i : Bool, hAherm.eigenvalues i = 1 → eigenCoeff hAherm x₀ i = 0 := by
      intro i hi1
      rw [eigenCoeff_eq_inner]
      have h1 : inner ℂ (hAherm.eigenvectorBasis i) (Matrix.toEuclideanCLM (𝕜 := ℂ) A x₀) =
          (μ : ℂ) * inner ℂ (hAherm.eigenvectorBasis i) x₀ := by
        rw [hAx0, inner_smul_right]
      have h2 : inner ℂ (hAherm.eigenvectorBasis i) (Matrix.toEuclideanCLM (𝕜 := ℂ) A x₀) =
          (1 : ℂ) * inner ℂ (hAherm.eigenvectorBasis i) x₀ := by
        have hself : inner ℂ (hAherm.eigenvectorBasis i) (Matrix.toEuclideanCLM (𝕜 := ℂ) A x₀) =
            inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) A (hAherm.eigenvectorBasis i)) x₀ := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM,
            dotProduct, Matrix.mulVec_diagonal, A, Fintype.sum_bool, Pi.star_apply, ↓reduceIte,
            Bool.false_eq_true, star_mul', Complex.star_def, Complex.conj_ofReal, map_one]
          ring
        have heig : Matrix.toEuclideanCLM (𝕜 := ℂ) A (hAherm.eigenvectorBasis i) =
            (1 : ℂ) • hAherm.eigenvectorBasis i := by
          apply PiLp.ext; intro r
          rw [Matrix.ofLp_toEuclideanCLM]
          have hv := congrFun (hAherm.mulVec_eigenvectorBasis i) r
          simpa [hi1] using hv
        rw [hself, heig, inner_smul_left]
        simp
      have hdiff : ((μ - 1 : ℝ) : ℂ) * inner ℂ (hAherm.eigenvectorBasis i) x₀ = 0 := by
        push_cast; linear_combination h1.symm.trans h2
      have hne : ((μ - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    -- Lower bound `‖qpeAmp L (1 / (2 L)) (-1)‖ ≥ 2 / (3 π)`.
    have hamp_wrap : 2 / (3 * Real.pi) ≤ ‖qpeAmp L (1 / (2 * (L : ℝ))) (-1 : ZMod L)‖ := by
      have hm_val : ((-1 : ZMod L).val : ℝ) = (L : ℝ) - 1 := by
        have h : (-1 : ZMod L).val = L - 1 := by
          have h1 : (-1 : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by
            rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one, ZMod.natCast_self, zero_sub]
          rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [h, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      set θw : ℝ := 1 / (2 * (L : ℝ)) - ((-1 : ZMod L).val : ℝ) / (L : ℝ)
      have hθw_eq : θw = 3 / (2 * (L : ℝ)) - 1 := by
        simp only [θw, hm_val]
        field_simp [hLpos.ne']
        ring
      have h3div_pos : 0 < 3 * Real.pi / (2 * (L : ℝ)) := by positivity
      have h3div_lt_pi : 3 * Real.pi / (2 * (L : ℝ)) < Real.pi := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      have hθw_ne : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θw : ℂ)) ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hk' : (θw : ℂ) = (k : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hk)
        have hθk : θw = (k : ℝ) := by exact_mod_cast hk'
        have hrange1 : -1 < θw := by
          rw [hθw_eq]; linarith [show 0 < 3 / (2 * (L : ℝ)) by positivity]
        have hrange2 : θw < 0 := by
          rw [hθw_eq]
          have : 3 / (2 * (L : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
          linarith
        have hk_gt : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
        have hk_lt : k < (0 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < (0 : ℝ))
        omega
      rw [norm_qpeAmp_eq_sin_div (1 / (2 * (L : ℝ))) (-1 : ZMod L) hθw_ne]
      have hnum : |Real.sin (Real.pi * (L : ℝ) * θw)| = 1 := by
        let kL : ℤ := -(L : ℤ)
        have harg : Real.pi * (L : ℝ) * θw = 3 * Real.pi / 2 + (kL : ℝ) * Real.pi := by
          rw [hθw_eq]; simp only [kL]; push_cast; field_simp [hLpos.ne']; ring
        rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, _root_.one_zpow,
          one_mul]
        have hsin32 : Real.sin (3 * Real.pi / 2) = -1 := by
          have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
          rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
        rw [hsin32]; norm_num
      have hden_eq : |Real.sin (Real.pi * θw)| = Real.sin (3 * Real.pi / (2 * (L : ℝ))) := by
        have harg : Real.pi * θw = 3 * Real.pi / (2 * (L : ℝ)) - Real.pi := by
          rw [hθw_eq]; ring
        rw [harg, Real.sin_sub_pi, abs_neg,
          abs_of_pos (Real.sin_pos_of_pos_of_lt_pi h3div_pos h3div_lt_pi)]
      have hden_pos : 0 < (L : ℝ) * Real.sin (3 * Real.pi / (2 * (L : ℝ))) :=
        mul_pos hLpos (Real.sin_pos_of_pos_of_lt_pi h3div_pos h3div_lt_pi)
      have hden_le : (L : ℝ) * Real.sin (3 * Real.pi / (2 * (L : ℝ))) ≤ 3 * Real.pi / 2 := by
        have hsin_le := Real.sin_le h3div_pos.le
        calc (L : ℝ) * Real.sin (3 * Real.pi / (2 * (L : ℝ)))
            ≤ (L : ℝ) * (3 * Real.pi / (2 * (L : ℝ))) :=
              mul_le_mul_of_nonneg_left hsin_le hLpos.le
          _ = 3 * Real.pi / 2 := by field_simp [hLpos.ne']
      rw [hnum, hden_eq]
      have hstep := one_div_le_one_div_of_le hden_pos hden_le
      have hrw : 1 / (3 * Real.pi / 2) = 2 / (3 * Real.pi) := by field_simp [Real.pi_ne_zero]
      linarith
    -- Now invoke `circuit_error_sq_eq_parseval` and keep only the `m = -1` term.
    have hparseval :
        ‖((‖x₀‖ * Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) •
            Cslib.Quantum.condState (fun _ : Fin l ↦ false)
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ).1
                (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
                  (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod L))
                    (normalizedState x₀)))) -
          Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod L)) (exactSolution A x₀ t)‖ ^ 2 =
        ∑ i : Bool, ‖eigenCoeff hAherm x₀ i‖ ^ 2 *
          ∑ j : ZMod L, ‖qpeAmp L (posDefPhase hAherm i) j‖ ^ 2 *
            (Real.exp (b j * t) - Real.exp (hAherm.eigenvalues i * t)) ^ 2 := by
      rw [fullCircuitUnitary_condState_zero U θ (dampingOp (spectralOpNorm A) t l) hG,
        rescaled_circuitOutput_eq, hdamp_eq,
        circuit_error_sq_eq_parseval hAherm U (posDefPhase hAherm)
          (posDefUnitary_toEuclideanCLM_eigenvectorBasis hAherm) l b x₀ t]
    have hb_neg1 : b (-1 : ZMod L) = 1 / (L : ℝ) := by
      have hm_val : ((-1 : ZMod L).val : ℝ) = (L : ℝ) - 1 := by
        have h : (-1 : ZMod L).val = L - 1 := by
          have h1 : (-1 : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by
            rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one, ZMod.natCast_self, zero_sub]
          rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [h, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      simp only [b, hAnorm, hm_val]
      field_simp [hLpos.ne']
      ring
    have hdiff_pos : 0 ≤ Real.exp (μ * t) - Real.exp (t / (L : ℝ)) := by
      refine sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)
      have h1 : 1 / (L : ℝ) ≤ μ := by
        have : 1 / (L : ℝ) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
        linarith
      have h2 : t / (L : ℝ) = (1 / (L : ℝ)) * t := by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 ht.le
    have hsq_ge :
        (2 / (3 * Real.pi) * (Real.exp (μ * t) - Real.exp (t / (L : ℝ)))) ^ 2 ≤
          ‖((‖x₀‖ * Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) •
              Cslib.Quantum.condState (fun _ : Fin l ↦ false)
                (Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ).1
                  (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
                    (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod L))
                      (normalizedState x₀)))) -
            Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod L))
              (exactSolution A x₀ t)‖ ^ 2 := by
      rw [hparseval]
      have hterm_ge : ∀ i : Bool,
          ‖eigenCoeff hAherm x₀ i‖ ^ 2 *
            (2 / (3 * Real.pi) * (Real.exp (μ * t) - Real.exp (t / (L : ℝ)))) ^ 2 ≤
          ‖eigenCoeff hAherm x₀ i‖ ^ 2 *
            ∑ j : ZMod L, ‖qpeAmp L (posDefPhase hAherm i) j‖ ^ 2 *
              (Real.exp (b j * t) - Real.exp (hAherm.eigenvalues i * t)) ^ 2 := by
        intro i
        rcases heig_mem i with hi1 | hiμ
        · rw [hcoeff_zero_of_one i hi1]; simp
        · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hφ_eq : posDefPhase hAherm i = 1 / (2 * (L : ℝ)) := by
            rw [posDefPhase_eq, hiμ, hAnorm, div_one]; simp only [μ]; ring
          have hsingle :
              ‖qpeAmp L (posDefPhase hAherm i) (-1 : ZMod L)‖ ^ 2 *
                (Real.exp (b (-1 : ZMod L) * t) - Real.exp (hAherm.eigenvalues i * t)) ^ 2 ≤
              ∑ j : ZMod L, ‖qpeAmp L (posDefPhase hAherm i) j‖ ^ 2 *
                (Real.exp (b j * t) - Real.exp (hAherm.eigenvalues i * t)) ^ 2 :=
            Finset.single_le_sum
              (f := fun j : ZMod L ↦ ‖qpeAmp L (posDefPhase hAherm i) j‖ ^ 2 *
                (Real.exp (b j * t) - Real.exp (hAherm.eigenvalues i * t)) ^ 2)
              (fun _ _ ↦ by positivity) (Finset.mem_univ (-1 : ZMod L))
          refine le_trans ?_ hsingle
          rw [hφ_eq, hb_neg1, hiμ, mul_pow]
          have hamp_sq : (2 / (3 * Real.pi)) ^ 2 ≤
              ‖qpeAmp L (1 / (2 * (L : ℝ))) (-1 : ZMod L)‖ ^ 2 := by
            have hnn : 0 ≤ 2 / (3 * Real.pi) := by positivity
            nlinarith
          have hsub_sq : (Real.exp (μ * t) - Real.exp (t / (L : ℝ))) ^ 2 =
              (Real.exp (1 / (L : ℝ) * t) - Real.exp (μ * t)) ^ 2 := by
            have : 1 / (L : ℝ) * t = t / (L : ℝ) := by ring
            rw [this]; ring
          rw [hsub_sq]
          exact mul_le_mul_of_nonneg_right hamp_sq (sq_nonneg _)
      calc (2 / (3 * Real.pi) * (Real.exp (μ * t) - Real.exp (t / (L : ℝ)))) ^ 2
          = ‖x₀‖ ^ 2 * (2 / (3 * Real.pi) * (Real.exp (μ * t) - Real.exp (t / (L : ℝ)))) ^ 2 := by
            simp [x₀, Cslib.Quantum.norm_ket]
        _ = (∑ i : Bool, ‖eigenCoeff hAherm x₀ i‖ ^ 2) *
              (2 / (3 * Real.pi) * (Real.exp (μ * t) - Real.exp (t / (L : ℝ)))) ^ 2 := by
            rw [sum_norm_sq_eigenCoeff hAherm x₀]
        _ = ∑ i : Bool, ‖eigenCoeff hAherm x₀ i‖ ^ 2 *
              (2 / (3 * Real.pi) * (Real.exp (μ * t) - Real.exp (t / (L : ℝ)))) ^ 2 :=
            Finset.sum_mul ..
        _ ≤ ∑ i : Bool, ‖eigenCoeff hAherm x₀ i‖ ^ 2 *
              ∑ j : ZMod L, ‖qpeAmp L (posDefPhase hAherm i) j‖ ^ 2 *
                (Real.exp (b j * t) - Real.exp (hAherm.eigenvalues i * t)) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm_ge i
    have hlhs_nn : 0 ≤ 2 / (3 * Real.pi) * (Real.exp (μ * t) - Real.exp (t / (L : ℝ))) :=
      mul_nonneg (by positivity) hdiff_pos
    nlinarith [norm_nonneg (((‖x₀‖ * Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) •
      Cslib.Quantum.condState (fun _ : Fin l ↦ false)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ).1
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
            (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod L)) (normalizedState x₀)))) -
      Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod L)) (exactSolution A x₀ t))]

end Counterexamples

section NonDegenerateWitnesses

/-- **Intended-domain non-vacuity witness (positive-definite, non-diagonal `2 × 2`):**
`A = [[3, 1], [1, 3]]` is non-diagonal, Hermitian, positive definite with eigenvalues `{2, 4}` and
`‖A‖₂ = 4`. At `l = 2` (`L = 4`), every eigenphase lies in `{0, 1/2}` (exact `2`-bit
representation), jointly satisfying all hypotheses of `exact_phase_algorithm_correct`,
`exactSuccessProb_augmented_posDef_ge_half`, and `phase_register_size_end_to_end_posDef`. -/
theorem witness_posDef_nonDiagonal_exact_phase :
    let A : Matrix Bool Bool ℂ := Matrix.of fun a b ↦ if a = b then (3 : ℂ) else (1 : ℂ)
    A false true ≠ 0 ∧
    ∃ (hA : A.PosDef),
      A ≠ 0 ∧
      spectralOpNorm A = 4 ∧
      (∀ i : Bool, hA.1.eigenvalues i = 2 ∨ hA.1.eigenvalues i = 4) ∧
      (∃ d : Bool → ZMod (2 ^ 2),
        ∀ i : Bool, ((2 ^ 2 : ℕ) : ℝ) * posDefPhase hA.1 i = ((d i).val : ℝ)) ∧
      (∀ t : ℝ, 0 ≤ t →
        let x₀ : EuclideanSpace ℂ Bool := Cslib.Quantum.ket false
        let U : Matrix.unitaryGroup (Bool × Bool) ℂ :=
          ⟨posDefUnitary (augmentedMatrix A),
            posDefUnitary_mem_unitaryGroup (augmentedMatrix_isHermitian hA.1)⟩
        let θ : Fin 2 → ℝ := fun k ↦ adAngle (spectralOpNorm (augmentedMatrix A)) t 2 k.val
        let init : EuclideanSpace ℂ ((Fin 2 → Bool) × (ZMod (2 ^ 2) × (Bool × Bool))) :=
          Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin 2 ↦ false))
            (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ 2)))
              (normalizedState (augmentedVec x₀ x₀)))
        (1 / 2 : ℝ) ≤
          ‖Cslib.Quantum.condState (fun _ : Fin 2 ↦ false)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ).1 init)‖ ^ 2) := by
  dsimp only
  set A : Matrix Bool Bool ℂ := Matrix.of fun a b ↦ if a = b then (3 : ℂ) else (1 : ℂ)
  have hnd : A false true ≠ 0 := by simp [A]
  have hAne : A ≠ 0 := fun h ↦ hnd (by rw [h]; rfl)
  have hAherm : A.IsHermitian := by
    ext a b; cases a <;> cases b <;> simp [A, Matrix.conjTranspose_apply]
  have hApos : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hAherm, fun z hz ↦ ?_⟩
    have hdot : star z ⬝ᵥ (A *ᵥ z) =
        ((2 * ‖z false‖ ^ 2 + 2 * ‖z true‖ ^ 2 + ‖z false + z true‖ ^ 2 : ℝ) : ℂ) := by
      simp only [A, Matrix.mulVec, dotProduct, Fintype.sum_bool, Matrix.of_apply, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, Pi.star_apply]
      have hsq : ∀ c : ℂ, star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := fun c ↦ by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hsum : ((‖z false + z true‖ ^ 2 : ℝ) : ℂ) =
          star (z false) * z false + star (z false) * z true +
            star (z true) * z false + star (z true) * z true := by
        rw [← hsq (z false + z true), star_add]
        ring
      rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_ofNat, hsum, ← hsq (z false), ← hsq (z true)]
      ring
    rw [hdot, Complex.zero_lt_real]
    have hne : z false ≠ 0 ∨ z true ≠ 0 := by
      by_contra h
      push Not at h
      apply hz
      funext b
      cases b with
      | false => exact h.1
      | true => exact h.2
    rcases hne with hf | ht'
    · have : 0 < ‖z false‖ ^ 2 := pow_pos (norm_pos_iff.mpr hf) 2
      nlinarith [sq_nonneg ‖z true‖, sq_nonneg ‖z false + z true‖]
    · have : 0 < ‖z true‖ ^ 2 := pow_pos (norm_pos_iff.mpr ht') 2
      nlinarith [sq_nonneg ‖z false‖, sq_nonneg ‖z false + z true‖]
  have heig : ∀ i : Bool, hAherm.eigenvalues i = 2 ∨ hAherm.eigenvalues i = 4 := by
    intro i
    have hpoly : (A - (2 : ℂ) • (1 : Matrix Bool Bool ℂ)) *
        (A - (4 : ℂ) • (1 : Matrix Bool Bool ℂ)) = 0 := by
      ext a b; cases a <;> cases b <;> simp [A, Matrix.mul_apply] <;> norm_num
    have hvC : A *ᵥ (hAherm.eigenvectorBasis i).ofLp =
        (hAherm.eigenvalues i : ℂ) • (hAherm.eigenvectorBasis i).ofLp := by
      funext r
      simpa [Pi.smul_apply, Complex.real_smul] using congrFun (hAherm.mulVec_eigenvectorBasis i) r
    have hstep1 : (A - (4 : ℂ) • (1 : Matrix Bool Bool ℂ)) *ᵥ (hAherm.eigenvectorBasis i).ofLp =
        ((hAherm.eigenvalues i - 4 : ℝ) : ℂ) • (hAherm.eigenvectorBasis i).ofLp := by
      rw [Matrix.sub_mulVec, hvC, Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul]
      congr 1; push_cast; ring
    have hstep2 :
        ((A - (2 : ℂ) • (1 : Matrix Bool Bool ℂ)) * (A - (4 : ℂ) • (1 : Matrix Bool Bool ℂ))) *ᵥ
          (hAherm.eigenvectorBasis i).ofLp =
        (((hAherm.eigenvalues i - 2) * (hAherm.eigenvalues i - 4) : ℝ) : ℂ) •
          (hAherm.eigenvectorBasis i).ofLp := by
      rw [← Matrix.mulVec_mulVec, hstep1, Matrix.mulVec_smul, Matrix.sub_mulVec, hvC,
        Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul, smul_smul]
      congr 1; push_cast; ring
    rw [hpoly, Matrix.zero_mulVec] at hstep2
    have hv_ne : (hAherm.eigenvectorBasis i).ofLp ≠ 0 := by
      intro h0
      have h1 := hAherm.eigenvectorBasis.orthonormal.1 i
      have hv0 : hAherm.eigenvectorBasis i = 0 := PiLp.ext fun k ↦ congrFun h0 k
      rw [hv0, norm_zero] at h1; norm_num at h1
    have hsc : (((hAherm.eigenvalues i - 2) * (hAherm.eigenvalues i - 4) : ℝ) : ℂ) = 0 :=
      (smul_eq_zero.mp hstep2.symm).resolve_right hv_ne
    have hscR : (hAherm.eigenvalues i - 2) * (hAherm.eigenvalues i - 4) = 0 := by exact_mod_cast hsc
    rcases mul_eq_zero.mp hscR with h2 | h4
    · left; linarith
    · right; linarith
  have hAnorm : spectralOpNorm A = 4 := by
    apply le_antisymm
    · rw [spectralOpNorm_eq_sup_abs_eigenvalues hAherm]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rcases heig i with h2 | h4
      · rw [h2]; norm_num
      · rw [h4]; norm_num
    · let v : EuclideanSpace ℂ Bool := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
      have hv_norm : ‖v‖ = Real.sqrt 2 := by
        have hsq : ‖v‖ ^ 2 = 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]; norm_num [v]
        rw [← Real.sqrt_sq (norm_nonneg v), hsq]
      have hAv : Matrix.toEuclideanCLM (𝕜 := ℂ) A v = (4 : ℂ) • v := by
        apply PiLp.ext; intro b; rw [Matrix.ofLp_toEuclideanCLM]
        cases b <;> simp [A, v, Matrix.mulVec, dotProduct] <;> norm_num
      have hle := norm_toEuclideanCLM_le A v
      rw [hAv, norm_smul, Complex.norm_ofNat, hv_norm] at hle
      have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
  refine ⟨hnd, hApos, hAne, hAnorm, heig, ?_, ?_⟩
  · refine ⟨fun i ↦ if hAherm.eigenvalues i = 2 then (2 : ZMod 4) else (0 : ZMod 4), fun i ↦ ?_⟩
    rcases heig i with h2 | h4
    · rw [posDefPhase_eq, h2, hAnorm]
      simp only [h2, ↓reduceIte]
      have hval2 : (2 : ZMod 4).val = 2 := rfl
      rw [hval2]; norm_num
    · rw [posDefPhase_eq, h4, hAnorm]
      have hne : hAherm.eigenvalues i ≠ 2 := by linarith
      simp only [hne, ↓reduceIte]
      norm_num
  · intro t ht
    have hx₀ : (Cslib.Quantum.ket (false : Bool) : EuclideanSpace ℂ Bool) ≠ 0 := by
      intro h0
      have h1 := Cslib.Quantum.norm_ket (false : Bool)
      rw [h0, norm_zero] at h1; norm_num at h1
    exact exactSuccessProb_augmented_posDef_ge_half hAherm hAne hx₀ le_rfl ht 2

/-- **Intended-domain non-vacuity witness (negative-definite, non-diagonal `2 × 2`):**
`B = [[-2, 1], [1, -2]]` is non-diagonal, Hermitian, nonzero, with eigenvalues `{-3, -1}` and
`‖B‖₂ = 3`. All eigenvalues are strictly below `‖B‖₂`, so `normFactor hB x₀ t → 0` as `t → ∞`
(Appendix B, line 449), while augmenting with `y₀` (`‖y₀‖ = ‖x₀‖`) boosts the exact generalized
circuit's success probability to `≥ 1/2` for all `t ≥ 0` and all `l ≥ 1`. -/
theorem witness_negDef_nonDiagonal_generalized :
    let B : Matrix Bool Bool ℂ := Matrix.of fun a b ↦ if a = b then (-2 : ℂ) else (1 : ℂ)
    B false true ≠ 0 ∧
    ∃ (hB : B.IsHermitian),
      B ≠ 0 ∧
      spectralOpNorm B = 3 ∧
      (∀ i : Bool, hB.eigenvalues i < spectralOpNorm B) ∧
      Tendsto (fun t : ℝ ↦ normFactor hB (Cslib.Quantum.ket false) t) atTop (𝓝 0) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ l : ℕ, 1 ≤ l →
        let x₀ : EuclideanSpace ℂ Bool := Cslib.Quantum.ket false
        let U : Matrix.unitaryGroup (Bool × Bool) ℂ :=
          ⟨genUnitary (augmentedMatrix B) (2 ^ l),
            genUnitary_mem_unitaryGroup (augmentedMatrix_isHermitian hB) (2 ^ l)⟩
        let θ : Fin l → ℝ := fun k ↦ genADAngle (spectralOpNorm (augmentedMatrix B)) t l k.val
        let init : EuclideanSpace ℂ ((Fin l → Bool) × (ZMod (2 ^ l) × (Bool × Bool))) :=
          Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
            (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l)))
              (normalizedState (augmentedVec x₀ x₀)))
        (1 / 2 : ℝ) ≤
          ‖Cslib.Quantum.condState (fun _ : Fin l ↦ false)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ).1 init)‖ ^ 2) := by
  dsimp only
  set B : Matrix Bool Bool ℂ := Matrix.of fun a b ↦ if a = b then (-2 : ℂ) else (1 : ℂ)
  have hnd : B false true ≠ 0 := by simp [B]
  have hBne : B ≠ 0 := fun h ↦ hnd (by rw [h]; rfl)
  have hBherm : B.IsHermitian := by
    ext a b; cases a <;> cases b <;> simp [B, Matrix.conjTranspose_apply]
  have heig : ∀ i : Bool, hBherm.eigenvalues i = -3 ∨ hBherm.eigenvalues i = -1 := by
    intro i
    have hpoly : (B + (3 : ℂ) • (1 : Matrix Bool Bool ℂ)) *
        (B + (1 : Matrix Bool Bool ℂ)) = 0 := by
      ext a b; cases a <;> cases b <;> simp [B, Matrix.mul_apply] <;> norm_num
    have hvC : B *ᵥ (hBherm.eigenvectorBasis i).ofLp =
        (hBherm.eigenvalues i : ℂ) • (hBherm.eigenvectorBasis i).ofLp := by
      funext r
      simpa [Pi.smul_apply, Complex.real_smul] using congrFun (hBherm.mulVec_eigenvectorBasis i) r
    have hstep1 : (B + (1 : Matrix Bool Bool ℂ)) *ᵥ (hBherm.eigenvectorBasis i).ofLp =
        ((hBherm.eigenvalues i + 1 : ℝ) : ℂ) • (hBherm.eigenvectorBasis i).ofLp := by
      rw [Matrix.add_mulVec, hvC, Matrix.one_mulVec]
      have hone : (hBherm.eigenvalues i : ℂ) • (hBherm.eigenvectorBasis i).ofLp +
          (hBherm.eigenvectorBasis i).ofLp =
          ((hBherm.eigenvalues i : ℂ) + 1) • (hBherm.eigenvectorBasis i).ofLp := by
        rw [add_smul, one_smul]
      rw [hone]; congr 1; push_cast; ring
    have hstep2 :
        ((B + (3 : ℂ) • (1 : Matrix Bool Bool ℂ)) * (B + (1 : Matrix Bool Bool ℂ))) *ᵥ
          (hBherm.eigenvectorBasis i).ofLp =
        (((hBherm.eigenvalues i + 3) * (hBherm.eigenvalues i + 1) : ℝ) : ℂ) •
          (hBherm.eigenvectorBasis i).ofLp := by
      rw [← Matrix.mulVec_mulVec, hstep1, Matrix.mulVec_smul, Matrix.add_mulVec, hvC,
        Matrix.smul_mulVec, Matrix.one_mulVec, ← add_smul, smul_smul]
      congr 1; push_cast; ring
    rw [hpoly, Matrix.zero_mulVec] at hstep2
    have hv_ne : (hBherm.eigenvectorBasis i).ofLp ≠ 0 := by
      intro h0
      have h1 := hBherm.eigenvectorBasis.orthonormal.1 i
      have hv0 : hBherm.eigenvectorBasis i = 0 := PiLp.ext fun k ↦ congrFun h0 k
      rw [hv0, norm_zero] at h1; norm_num at h1
    have hsc : (((hBherm.eigenvalues i + 3) * (hBherm.eigenvalues i + 1) : ℝ) : ℂ) = 0 :=
      (smul_eq_zero.mp hstep2.symm).resolve_right hv_ne
    have hscR : (hBherm.eigenvalues i + 3) * (hBherm.eigenvalues i + 1) = 0 := by exact_mod_cast hsc
    rcases mul_eq_zero.mp hscR with h3 | h1
    · left; linarith
    · right; linarith
  have hBnorm : spectralOpNorm B = 3 := by
    apply le_antisymm
    · rw [spectralOpNorm_eq_sup_abs_eigenvalues hBherm]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rcases heig i with h3 | h1
      · rw [h3]; norm_num
      · rw [h1]; norm_num
    · let v : EuclideanSpace ℂ Bool := WithLp.toLp 2 fun b ↦ if b then (-1 : ℂ) else (1 : ℂ)
      have hv_norm : ‖v‖ = Real.sqrt 2 := by
        have hsq : ‖v‖ ^ 2 = 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]; norm_num [v]
        rw [← Real.sqrt_sq (norm_nonneg v), hsq]
      have hBv : Matrix.toEuclideanCLM (𝕜 := ℂ) B v = (-3 : ℂ) • v := by
        apply PiLp.ext; intro b; rw [Matrix.ofLp_toEuclideanCLM]
        cases b <;> simp [B, v, Matrix.mulVec, dotProduct] <;> norm_num
      have hle := norm_toEuclideanCLM_le B v
      rw [hBv, norm_smul, norm_neg, Complex.norm_ofNat, hv_norm] at hle
      have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
  have hlt : ∀ i : Bool, hBherm.eigenvalues i < spectralOpNorm B := by
    intro i; rw [hBnorm]
    rcases heig i with h3 | h1 <;> linarith
  refine ⟨hnd, hBherm, hBne, hBnorm, hlt,
    tendsto_normFactor_zero_of_eigenvalues_lt hBherm (Cslib.Quantum.ket false) hlt, ?_⟩
  intro t ht l hl
  have hx₀ : (Cslib.Quantum.ket (false : Bool) : EuclideanSpace ℂ Bool) ≠ 0 := by
    intro h0
    have h1 := Cslib.Quantum.norm_ket (false : Bool)
    rw [h0, norm_zero] at h1; norm_num at h1
  exact exactSuccessProb_augmented_gen_ge_half hBherm hBne hx₀ le_rfl ht hl

end NonDegenerateWitnesses

end Papers.arxiv_2111_05646

end
