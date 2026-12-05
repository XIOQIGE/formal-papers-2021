module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suresh Eswarathasan, Xiaolong Han, "Fractal
   uncertainty principle for discrete Cantor sets with random alphabets", arXiv:2107.08276,
   https://arxiv.org/abs/2107.08276. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08276.ExponentialSum

import PaperLib.Analysis.Matrix.OperatorNormSchur
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Fractal Uncertainty Principle for Discrete Cantor Sets with Random Alphabets

Formalization under standard Lean axioms of the discrete Cantor fractal uncertainty principle for
random alphabets (Sections 1 and 3 of `arXiv:2107.08276`):

1. **Elementary bounds, Dyatlov–Jin theorem, and unscaled counterexamples**: extreme alphabet
   cases (`cantorNorm_eq_of_card_one`, `cantorNorm_eq_one_of_card_base`), Hilbert–Schmidt volume
   bound (`cantorNorm_volume_bound`), best-possible exponent upper bounds
   (`sharpFUPExponent_le_best_possible`, `asymptoticFUPExponent_le_best_possible`), the
   constant-prefactor Dyatlov–Jin bound (`dyatlov_jin_fup_repaired`), and concrete counterexamples
   to unit-constant variants (`counterexample_thm_DJ_four_even`,
   `counterexample_sharpFUPExponent_not_pos_four_even`, `counterexample_thm_DJ_nine_zero_three`).
2. **Main probabilistic FUP (`fup_random_alphabets`)**: for `M ≥ 3`, `δ ∈ (0, 2/3)`, and any
   `ε : ℝ`, outside a subset of `Alphabet M A` of probability at most `4 * M * exp (-M^(4ε) / 64)`,
   the sharp FUP exponent satisfies `1/2 - 3/4 * δ - ε ≤ sharpFUPExponent M a.val` (and likewise
   for `asymptoticFUPExponent` in `fup_random_alphabets_asymptotic`).
3. **Expected FUP exponent (`expectation_sharpFUPExponent_ge`,
   `expectation_sharpFUPExponent_eventually_ge`)**: explicit `o_M(1)` lower bound on the uniform
   expectation over `Alphabet M A`.
4. **Intended-domain sanity check**: `intended_domain_alphabet_ten_three`.

## Main declarations

* `Papers.arxiv_2107_08276.cantorNorm_eq_of_card_one`,
  `Papers.arxiv_2107_08276.cantorNorm_eq_one_of_card_base`,
  `Papers.arxiv_2107_08276.cantorNorm_volume_bound`,
  `Papers.arxiv_2107_08276.sharpFUPExponent_le_best_possible`,
  `Papers.arxiv_2107_08276.asymptoticFUPExponent_le_best_possible`,
  `Papers.arxiv_2107_08276.dyatlov_jin_fup_repaired`
* `Papers.arxiv_2107_08276.counterexample_thm_DJ_four_even`,
  `Papers.arxiv_2107_08276.counterexample_sharpFUPExponent_not_pos_four_even`,
  `Papers.arxiv_2107_08276.counterexample_thm_DJ_nine_zero_three`
* `Papers.arxiv_2107_08276.fup_random_alphabets`,
  `Papers.arxiv_2107_08276.fup_random_alphabets_asymptotic`
* `Papers.arxiv_2107_08276.expectation_sharpFUPExponent_ge`,
  `Papers.arxiv_2107_08276.expectation_sharpFUPExponent_eventually_ge`
* `Papers.arxiv_2107_08276.intended_domain_alphabet_ten_three`

## Source correspondence

* `main.tex` (`arXiv:2107.08276`, Sections 1 and 3):
  * Section 1 extreme cases & `\label{eq:volbd}`:
    `Papers.arxiv_2107_08276.cantorNorm_eq_of_card_one`,
    `Papers.arxiv_2107_08276.cantorNorm_eq_one_of_card_base`,
    `Papers.arxiv_2107_08276.cantorNorm_volume_bound`.
  * `\label{eq:upper}`: `Papers.arxiv_2107_08276.sharpFUPExponent_le_best_possible`,
    `Papers.arxiv_2107_08276.asymptoticFUPExponent_le_best_possible`.
  * `\label{thm:DJ}` (with multiplicative constant `C > 0`):
    `Papers.arxiv_2107_08276.dyatlov_jin_fup_repaired`,
    `Papers.arxiv_2107_08276.counterexample_thm_DJ_four_even`,
    `Papers.arxiv_2107_08276.counterexample_sharpFUPExponent_not_pos_four_even`,
    `Papers.arxiv_2107_08276.counterexample_thm_DJ_nine_zero_three`.
  * `\label{thm:FUPC}` (and Section 3 proof): `Papers.arxiv_2107_08276.fup_random_alphabets`,
    `Papers.arxiv_2107_08276.fup_random_alphabets_asymptotic`.
  * `\label{thm:Eb}`: `Papers.arxiv_2107_08276.expectation_sharpFUPExponent_ge`,
    `Papers.arxiv_2107_08276.expectation_sharpFUPExponent_eventually_ge`.

## Formalization notes

* **Unit-constant FUP bound in `\label{thm:DJ}`**: The quoted statement omits a multiplicative
  constant `C > 0` in `r_k ≤ C N^(-β)`, and the later definition of `\beta^s` in terms of `C = 1`
  is identically `0` for `M = 4`, `Ac = {0, 2}` and equals the volume exponent `1/2 - δ` for
  `M = 9`, `Ac = {0, 3}`. `dyatlov_jin_fup_repaired` includes the required constant `C > 0`, and
  the three counterexample theorems verify the failure of the `C = 1` formulation.
* **Sub-exponential / constant factor `2` in `\label{thm:FUPC}`**: In the Section 3 proof of
  `\label{thm:FUPC}`, the choice `√(2L) = M^ε` (so `L = M^(2ε) / 2`) yields
  `r_1 ≤ M^(-(1/2 - 3/4 δ - ε))` with constant `1` directly from Schur's test `2 L A^(3/2) / M`.
  For `4 M exp (-M^(4ε)/64) < 1` (the nontrivial probability regime), `M^(4ε) > 128` forces
  `L > 5 > 2`, so the source inequality `A/M + L A^(3/2)/M ≤ 2 L A^(3/2)/M` holds rigorously.
-/

@[expose] public section

namespace Papers.arxiv_2107_08276

open Fourier
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ### 1. Section 1 Elementary Bounds, Dyatlov–Jin Theorem, and Counterexamples -/

section ElementaryAndDyatlovJin

/-- Extreme case `δ = 0` (`Ac.card = 1`): `r_k = (M^k)^(-1/2)` for `1 ≤ M`. -/
theorem cantorNorm_eq_of_card_one {M : ℕ} (hM : 1 ≤ M) {Ac : Finset (Fin M)}
    (hAc : Ac.card = 1) (k : ℕ) :
    discreteCantorNorm M Ac k = ((M ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
  discreteCantorNorm_of_card_eq_one hM hAc k

/-- Extreme case `δ = 1` (`Ac.card = M`): `r_k = 1` for `1 ≤ M`. -/
theorem cantorNorm_eq_one_of_card_base {M : ℕ} (hM : 1 ≤ M) {Ac : Finset (Fin M)}
    (hAc : Ac.card = M) (k : ℕ) :
    discreteCantorNorm M Ac k = 1 :=
  discreteCantorNorm_of_card_eq_base hM hAc k

/-- Hilbert–Schmidt volume bound `r_k ≤ (M^k)^(-(1/2 - δ))` for `2 ≤ M` and `1 ≤ Ac.card`. -/
theorem cantorNorm_volume_bound {M : ℕ} (hM : 2 ≤ M) {Ac : Finset (Fin M)}
    (hA : 1 ≤ Ac.card) (k : ℕ) :
    discreteCantorNorm M Ac k ≤ ((M ^ k : ℕ) : ℝ) ^ (-(1 / 2 - cantorDim M Ac.card)) :=
  discreteCantorNorm_le_volume hM hA k

/-- Best-possible exponent upper bound `sharpFUPExponent M Ac ≤ (1 - δ) / 2` for `2 ≤ M` and
`Ac.Nonempty`. -/
theorem sharpFUPExponent_le_best_possible {M : ℕ} (hM : 2 ≤ M) {Ac : Finset (Fin M)}
    (hAc : Ac.Nonempty) :
    sharpFUPExponent M Ac ≤ (1 - cantorDim M Ac.card) / 2 :=
  sharpFUPExponent_le_upper hM hAc

/-- Best-possible exponent upper bound `asymptoticFUPExponent M Ac ≤ (1 - δ) / 2` for `2 ≤ M` and
`Ac.Nonempty`. -/
theorem asymptoticFUPExponent_le_best_possible {M : ℕ} (hM : 2 ≤ M) {Ac : Finset (Fin M)}
    (hAc : Ac.Nonempty) :
    asymptoticFUPExponent M Ac ≤ (1 - cantorDim M Ac.card) / 2 :=
  asymptoticFUPExponent_le_upper hM hAc

/-- Dyatlov–Jin discrete Cantor fractal uncertainty principle (with explicit multiplicative
constant `C > 0`): for `3 ≤ M` and `1 < Ac.card < M`, there exist
`β > max 0 (1 / 2 - cantorDim M Ac.card)` and `C > 0` such that
`discreteCantorNorm M Ac k ≤ C * (M^k)^(-β)` for all `k`. -/
theorem dyatlov_jin_fup_repaired {M : ℕ} {Ac : Finset (Fin M)}
    (hM : 3 ≤ M) (hA : 1 < Ac.card) (hAM : Ac.card < M) :
    ∃ β > max 0 (1 / 2 - cantorDim M Ac.card), ∃ C > 0, ∀ k : ℕ,
      discreteCantorNorm M Ac k ≤ C * ((M ^ k : ℕ) : ℝ) ^ (-β) :=
  dyatlov_jin_discrete_cantor_fup hM hA hAM

/-- Counterexample showing that a unit-constant (`C = 1`) bound `r_k ≤ (4^k)^(-β)` with
`β > max 0 (1/2 - δ)` fails for `M = 4` and `Ac = {0, 2}`. -/
theorem counterexample_thm_DJ_four_even :
    ¬ ∃ β > max 0 (1 / 2 - cantorDim 4 ({0, 2} : Finset (Fin 4)).card), ∀ k : ℕ,
      discreteCantorNorm 4 ({0, 2} : Finset (Fin 4)) k ≤ ((4 ^ k : ℕ) : ℝ) ^ (-β) := by
  rintro ⟨β, hβ_gt, hk⟩
  have hβ_pos : 0 < β := (le_max_left 0 _).trans_lt hβ_gt
  have h1 := hk 1
  rw [discreteCantorNorm_four_even_one] at h1
  simp only [pow_one, Nat.cast_ofNat] at h1
  have hlt : (4 : ℝ) ^ (-β) < 1 := by
    rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow (by norm_num) hβ_pos)
  linarith

/-- For `M = 4` and `Ac = {0, 2}`, the unit-constant sharp FUP exponent vanishes (`β^s = 0`). -/
theorem counterexample_sharpFUPExponent_not_pos_four_even :
    sharpFUPExponent 4 ({0, 2} : Finset (Fin 4)) = 0 :=
  sharpFUPExponent_four_even

/-- Counterexample showing that a unit-constant (`C = 1`) bound `r_k ≤ (9^k)^(-β)` with
`β > max 0 (1/2 - δ)` fails for `M = 9` and `Ac = {0, 3}`. -/
theorem counterexample_thm_DJ_nine_zero_three :
    ¬ ∃ β > max 0 (1 / 2 - cantorDim 9 ({0, 3} : Finset (Fin 9)).card), ∀ k : ℕ,
      discreteCantorNorm 9 ({0, 3} : Finset (Fin 9)) k ≤ ((9 ^ k : ℕ) : ℝ) ^ (-β) := by
  rintro ⟨β, hβ_gt, hk⟩
  have h1 := hk 1
  rw [discreteCantorNorm_nine_zero_three_one] at h1
  simp only [pow_one, Nat.cast_ofNat] at h1
  have h9 : (9 : ℝ) ^ (-β) < (9 : ℝ) ^ (-(1 / 2 - cantorDim 9 2)) := by
    have hgt : 1 / 2 - cantorDim 9 2 < β := by
      have hcard : ({0, 3} : Finset (Fin 9)).card = 2 := by decide
      rw [hcard] at hβ_gt
      exact (le_max_right 0 _).trans_lt hβ_gt
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 9) (by linarith)
  have hvol : (9 : ℝ) ^ (-(1 / 2 - cantorDim 9 2)) = 2 / 3 := by
    have h9pos : (0 : ℝ) < 9 := by norm_num
    have h9dim : (9 : ℝ) ^ cantorDim 9 2 = 2 := by
      simpa using rpow_cantorDim (M := 9) (A := 2) (by norm_num) (by norm_num)
    rw [Real.rpow_neg h9pos.le, Real.rpow_sub h9pos, h9dim,
      show (9 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 9 from (Real.sqrt_eq_rpow 9).symm,
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num
  linarith

end ElementaryAndDyatlovJin

/-! ### 2. Main Probabilistic FUP for Random Alphabets -/

section RandomFUP

/-- Extract `1 < A` and `A < M` from `3 ≤ M`, `0 < cantorDim M A`, and `cantorDim M A < 2 / 3`. -/
private lemma one_lt_and_lt_of_cantorDim {M A : ℕ} (hM : 3 ≤ M)
    (hδ0 : 0 < cantorDim M A) (hδ : cantorDim M A < 2 / 3) : 1 < A ∧ A < M := by
  have hMgt1 : 1 < M := by omega
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hMgt1)
  have hlogA_pos : 0 < Real.log (A : ℝ) := by
    rw [cantorDim_def, div_pos_iff] at hδ0
    rcases hδ0 with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · linarith
  have hA_gt1 : 1 < A := by
    by_contra hle
    have hA_le1 : A ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA_le1 with rfl | rfl <;>
      simp at hlogA_pos
  have hlogA_lt : Real.log (A : ℝ) < Real.log (M : ℝ) := by
    rw [cantorDim_def] at hδ
    have hlt1 : Real.log (A : ℝ) / Real.log (M : ℝ) < 1 := by linarith
    exact (div_lt_one hlogM_pos).mp hlt1
  have hA_ltM : A < M := by
    have hltR : (A : ℝ) < (M : ℝ) :=
      (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlogA_lt
    exact_mod_cast hltR
  exact ⟨hA_gt1, hA_ltM⟩

/-- For any square complex matrix `B`, the Euclidean operator norm satisfies
`‖B * Bᴴ‖ = ‖B‖ ^ 2`. -/
private lemma l2_opNorm_mul_conjTranspose_self {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    ‖B * Bᴴ‖ = ‖B‖ ^ 2 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Bᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h
  linarith [sq ‖B‖]

/-- Auxiliary exponential-algebra identity for the level-1 Schur bound:
`2 * (M^(2ε) / 2) * A^(3/2) / M = M^(-2 * (1/2 - 3/4 * δ - ε))` when `2 ≤ M` and `1 ≤ A`. -/
private lemma schur_bound_eq_rpow {M A : ℕ} (hM : 2 ≤ M) (hA : 1 ≤ A) (ε : ℝ) :
    2 * ((M : ℝ) ^ (2 * ε) / 2) * (A : ℝ) ^ (3 / 2 : ℝ) / (M : ℝ) =
      (M : ℝ) ^ (-2 * (1 / 2 - 3 / 4 * cantorDim M A - ε)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  rw [← rpow_cantorDim hM hA, ← Real.rpow_mul hMpos.le,
    show 2 * ((M : ℝ) ^ (2 * ε) / 2) * (M : ℝ) ^ (cantorDim M A * (3 / 2 : ℝ)) / (M : ℝ) =
      (M : ℝ) ^ (2 * ε) * (M : ℝ) ^ (cantorDim M A * (3 / 2 : ℝ)) / (M : ℝ) ^ (1 : ℝ) by
      rw [Real.rpow_one]; ring,
    ← Real.rpow_add hMpos, ← Real.rpow_sub hMpos]
  congr 1
  ring

/-- Level-1 squared norm bound via Schur's test on `M(Ac) M(Ac)ᴴ`: if `1 ≤ A` and every
off-diagonal frequency sum for `m ∈ Icc (-M + 1) (M - 1) \ {0}` has norm at most `L * √A` with
`1 ≤ L`, then `discreteCantorNorm M a.val 1 ^ 2 ≤ 2 * L * A ^ (3 / 2) / M`. -/
private lemma discreteCantorNorm_one_sq_le_of_expSum_bound {M A : ℕ} (hM : 1 ≤ M) (hA : 1 ≤ A)
    {L : ℝ} (hL : 1 ≤ L) (a : Alphabet M A)
    (ha_all : ∀ m ∈ (Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)).erase 0,
      ‖alphabetExpSum M m a.val‖ ≤ L * Real.sqrt (A : ℝ)) :
    discreteCantorNorm M a.val 1 ^ 2 ≤ 2 * L * (A : ℝ) ^ (3 / 2 : ℝ) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hB_norm : discreteCantorNorm M a.val 1 = ‖alphabetDFTMatrix M a.val‖ :=
    (norm_alphabetDFTMatrix_eq_discreteCantorNorm_one hM a.val).symm
  set B : Matrix (Fin M) (Fin M) ℂ := alphabetDFTMatrix M a.val
  set H : Matrix (Fin M) (Fin M) ℂ := B * Bᴴ
  have hH_herm : H.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self B
  have hH_norm : ‖H‖ = discreteCantorNorm M a.val 1 ^ 2 := by
    rw [hB_norm]; exact l2_opNorm_mul_conjTranspose_self B
  have hrow_le : ∀ j : Fin M,
      Matrix.rowL1Norm H j ≤ 2 * L * (A : ℝ) ^ (3 / 2 : ℝ) / (M : ℝ) := fun j ↦ by
    rw [Matrix.rowL1Norm_def]
    by_cases hj : j ∈ a.val
    · have hsplit : ∑ k : Fin M, ‖H j k‖ = ‖H j j‖ + ∑ k ∈ Finset.univ.erase j, ‖H j k‖ := by
        rw [← Finset.add_sum_erase Finset.univ (fun k : Fin M ↦ ‖H j k‖) (Finset.mem_univ j)]
      have hdiag : ‖H j j‖ = (A : ℝ) / (M : ℝ) := by
        dsimp [H, B]
        rw [alphabetDFTMatrix_mul_conjTranspose_diag a.val hj, a.card_eq, norm_div,
          Complex.norm_natCast, Complex.norm_natCast]
      have hoff_term : ∀ k ∈ Finset.univ.erase j,
          ‖H j k‖ ≤ if k ∈ a.val then L * Real.sqrt (A : ℝ) / (M : ℝ) else 0 := fun k hk ↦ by
        dsimp [H, B]
        rw [alphabetDFTMatrix_mul_conjTranspose_apply a.val j k]
        by_cases hk_mem : k ∈ a.val
        · simp only [hj, hk_mem, and_self, ↓reduceIte, norm_mul, norm_inv, Complex.norm_natCast]
          have hkj_ne : k ≠ j := (Finset.mem_erase.mp hk).1
          have hkj_I : (k.val : ℤ) - (j.val : ℤ) ∈
              (Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)).erase 0 := by
            rw [Finset.mem_erase, Finset.mem_Icc]
            have hklt := k.isLt; have hjlt := j.isLt
            refine ⟨fun h0 ↦ hkj_ne (Fin.ext (by omega)), by omega, by omega⟩
          rw [inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (ha_all _ hkj_I) hMpos.le
        · simp [hk_mem]
      have hoff_sum : ∑ k ∈ Finset.univ.erase j, ‖H j k‖ ≤
          ((A - 1 : ℕ) : ℝ) * (L * Real.sqrt (A : ℝ) / (M : ℝ)) := by
        have hfilt : (Finset.univ.erase j).filter (fun k ↦ k ∈ a.val) = a.val.erase j := by
          ext k; simp
        calc ∑ k ∈ Finset.univ.erase j, ‖H j k‖
            ≤ ∑ k ∈ Finset.univ.erase j,
                (if k ∈ a.val then L * Real.sqrt (A : ℝ) / (M : ℝ) else 0) :=
              Finset.sum_le_sum hoff_term
          _ = ∑ _k ∈ a.val.erase j, (L * Real.sqrt (A : ℝ) / (M : ℝ)) := by
              rw [← Finset.sum_filter, hfilt]
          _ = ((A - 1 : ℕ) : ℝ) * (L * Real.sqrt (A : ℝ) / (M : ℝ)) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hj, a.card_eq, nsmul_eq_mul]
      have hA32 : (A : ℝ) * Real.sqrt (A : ℝ) = (A : ℝ) ^ (3 / 2 : ℝ) := by
        have hAposR : (0 : ℝ) < (A : ℝ) := by positivity
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hAposR.le (by norm_num)]
        norm_num
      have hAm1 : ((A - 1 : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast Nat.sub_le A 1
      have hA_ge1 : (1 : ℝ) ≤ Real.sqrt (A : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hA)
      have h1_le_LsqrtA : (1 : ℝ) ≤ L * Real.sqrt (A : ℝ) := by nlinarith
      have h_off_le : ((A - 1 : ℕ) : ℝ) * (L * Real.sqrt (A : ℝ) / (M : ℝ)) ≤
          L * (A : ℝ) ^ (3 / 2 : ℝ) / (M : ℝ) := by
        calc ((A - 1 : ℕ) : ℝ) * (L * Real.sqrt (A : ℝ) / (M : ℝ))
            ≤ (A : ℝ) * (L * Real.sqrt (A : ℝ) / (M : ℝ)) :=
              mul_le_mul_of_nonneg_right hAm1 (by positivity)
          _ = L * (A : ℝ) ^ (3 / 2 : ℝ) / (M : ℝ) := by rw [← hA32]; ring
      have h_diag_le : (A : ℝ) / (M : ℝ) ≤ L * (A : ℝ) ^ (3 / 2 : ℝ) / (M : ℝ) := by
        rw [← hA32]
        refine div_le_div_of_nonneg_right ?_ hMpos.le
        calc (A : ℝ) = (A : ℝ) * 1 := (mul_one _).symm
          _ ≤ (A : ℝ) * (L * Real.sqrt (A : ℝ)) :=
              mul_le_mul_of_nonneg_left h1_le_LsqrtA (by positivity)
          _ = L * ((A : ℝ) * Real.sqrt (A : ℝ)) := by ring
      rw [hsplit, hdiag]
      calc (A : ℝ) / (M : ℝ) + ∑ k ∈ Finset.univ.erase j, ‖H j k‖
          ≤ L * (A : ℝ) ^ (3 / 2 : ℝ) / (M : ℝ) +
              ((A - 1 : ℕ) : ℝ) * (L * Real.sqrt (A : ℝ) / (M : ℝ)) :=
            add_le_add h_diag_le hoff_sum
        _ ≤ L * (A : ℝ) ^ (3 / 2 : ℝ) / (M : ℝ) + L * (A : ℝ) ^ (3 / 2 : ℝ) / (M : ℝ) :=
            add_le_add le_rfl h_off_le
        _ = 2 * L * (A : ℝ) ^ (3 / 2 : ℝ) / (M : ℝ) := by ring
    · have hzero : ∑ k : Fin M, ‖H j k‖ = 0 := Finset.sum_eq_zero fun k _ ↦ by
        dsimp [H, B]; rw [alphabetDFTMatrix_mul_conjTranspose_apply a.val j k]; simp [hj]
      rw [hzero]
      positivity
  rw [← hH_norm]
  exact (Matrix.l2_opNorm_le_maxRowL1_of_isHermitian hH_herm).trans
    ((Matrix.maxRowL1Norm_le_iff H).mpr ⟨by positivity, hrow_le⟩)

/-- **Main Fractal Uncertainty Principle for Discrete Cantor Sets with Random Alphabets**:
for `3 ≤ M`, `0 < δ < 2/3`, and any `ε : ℝ`, there exists `Gb ⊆ Alphabet M A` of complement
probability at most `4 * M * exp (-M^(4ε) / 64)` such that every `a ∈ Gb` satisfies
`1/2 - 3/4 * δ - ε ≤ sharpFUPExponent M a.val`. -/
theorem fup_random_alphabets {M A : ℕ} (hM : 3 ≤ M) (hδ0 : 0 < cantorDim M A)
    (hδ : cantorDim M A < 2 / 3) (ε : ℝ) :
    ∃ Gb : Set (Alphabet M A),
      alphabetProb (Set.univ \ Gb) ≤ 4 * (M : ℝ) * Real.exp (-(M : ℝ) ^ (4 * ε) / 64) ∧
        ∀ a ∈ Gb, 1 / 2 - 3 / 4 * cantorDim M A - ε ≤ sharpFUPExponent M a.val := by
  obtain ⟨_, hA_ltM⟩ := one_lt_and_lt_of_cantorDim hM hδ0 hδ
  have hA_pos : 0 < A := by
    obtain ⟨hA_gt1, _⟩ := one_lt_and_lt_of_cantorDim hM hδ0 hδ
    omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  by_cases htriv : 1 ≤ 4 * (M : ℝ) * Real.exp (-(M : ℝ) ^ (4 * ε) / 64)
  · refine ⟨∅, ?_, fun _ ha ↦ False.elim (Set.notMem_empty _ ha)⟩
    rw [Set.sdiff_empty, alphabetProb_univ hA_ltM.le]
    exact htriv
  · push Not at htriv
    have hexp2_lt : Real.exp 2 < 4 * (M : ℝ) := by
      have h3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hexp2_lt9 : Real.exp 2 < 9 := by nlinarith [Real.exp_pos 1]
      linarith
    have hexp_lt : Real.exp 2 < Real.exp ((M : ℝ) ^ (4 * ε) / 64) := by
      have hpos : 0 < Real.exp ((M : ℝ) ^ (4 * ε) / 64) := Real.exp_pos _
      have hdiv : 4 * (M : ℝ) < Real.exp ((M : ℝ) ^ (4 * ε) / 64) := by
        rw [neg_div, Real.exp_neg] at htriv
        have hmul := mul_lt_mul_of_pos_right htriv hpos
        rw [one_mul, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul
        exact hmul
      exact hexp2_lt.trans hdiv
    have hpow4_gt : (128 : ℝ) < (M : ℝ) ^ (4 * ε) := by
      have h2_lt := Real.exp_lt_exp.mp hexp_lt
      linarith
    set L : ℝ := (M : ℝ) ^ (2 * ε) / 2
    have hL_sq : L ^ 2 = (M : ℝ) ^ (4 * ε) / 4 := by
      dsimp [L]
      rw [div_pow, ← Real.rpow_natCast ((M : ℝ) ^ (2 * ε)) 2, ← Real.rpow_mul hMpos.le,
        show (2 * ε) * ((2 : ℕ) : ℝ) = 4 * ε by norm_num; ring]
      norm_num
    have hL_gt_one : 1 < L := by
      have h2_lt_sq : (2 : ℝ) ^ 2 < (M : ℝ) ^ (4 * ε) := by linarith
      have h2_lt_pow : 2 < (M : ℝ) ^ (2 * ε) := by
        have hsq : ((M : ℝ) ^ (2 * ε)) ^ 2 = (M : ℝ) ^ (4 * ε) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hMpos.le]
          congr 1; ring
        nlinarith [Real.rpow_pos_of_pos hMpos (2 * ε)]
      dsimp [L]; linarith
    have hL_pos : 0 < L := zero_lt_one.trans hL_gt_one
    let I : Finset ℤ := (Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)).erase 0
    have hI_ndvd : ∀ m ∈ I, ¬ ((M : ℤ) ∣ m) := fun m hm ⟨q, hq⟩ ↦ by
      have hne0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
      have hm_bounds := Finset.mem_Icc.mp (Finset.mem_erase.mp hm).2
      have hq0 : q = 0 := by nlinarith
      subst hq0; simp only [mul_zero] at hq; exact hne0 hq
    have hI_card : I.card ≤ 2 * M :=
      (Finset.card_erase_le).trans (by rw [Int.card_Icc]; omega)
    have hgood : ∀ m : ℤ, ∃ Gb_m : Set (Alphabet M A),
        (m ∈ I → alphabetProb (Set.univ \ Gb_m) ≤ 2 * Real.exp (-L ^ 2 / 16) ∧
          ∀ a ∈ Gb_m, ‖alphabetExpSum M m a.val‖ ≤ L * Real.sqrt (A : ℝ)) := fun m ↦ by
      by_cases hm : m ∈ I
      · obtain ⟨Gb_m, hpm, hbm⟩ := exists_good_alphabet_expSum hA_pos hA_ltM.le hL_pos
          (hI_ndvd m hm)
        exact ⟨Gb_m, fun _ ↦ ⟨hpm, hbm⟩⟩
      · exact ⟨Set.univ, fun h ↦ absurd h hm⟩
    choose Gb_m hGb_m using hgood
    refine ⟨⋂ m ∈ I, Gb_m m, ?_, ?_⟩
    · have hunion := alphabetProb_univ_diff_biInter_le I Gb_m
      have hsum : ∑ m ∈ I, alphabetProb (Set.univ \ Gb_m m) ≤
          (I.card : ℝ) * (2 * Real.exp (-L ^ 2 / 16)) :=
        (Finset.sum_le_sum fun m hm ↦ (hGb_m m hm).1).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
      have hcard_le : (I.card : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hI_card
      have hexp_eq : -L ^ 2 / 16 = -(M : ℝ) ^ (4 * ε) / 64 := by rw [hL_sq]; ring
      calc alphabetProb (Set.univ \ ⋂ m ∈ I, Gb_m m)
          ≤ (I.card : ℝ) * (2 * Real.exp (-L ^ 2 / 16)) := hunion.trans hsum
        _ ≤ (2 * (M : ℝ)) * (2 * Real.exp (-L ^ 2 / 16)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 4 * (M : ℝ) * Real.exp (-(M : ℝ) ^ (4 * ε) / 64) := by rw [hexp_eq]; ring
    · intro a ha
      have ha_all : ∀ m ∈ I, ‖alphabetExpSum M m a.val‖ ≤ L * Real.sqrt (A : ℝ) := fun m hm ↦
        (hGb_m m hm).2 a (Set.mem_iInter₂.mp ha m hm)
      set β : ℝ := 1 / 2 - 3 / 4 * cantorDim M A - ε
      by_cases hβ : β < 0
      · exact hβ.le.trans (sharpFUPExponent_nonneg M a.val)
      · push Not at hβ
        have hr1_sq_le := discreteCantorNorm_one_sq_le_of_expSum_bound (by omega) hA_pos
          hL_gt_one.le a ha_all
        rw [schur_bound_eq_rpow (by omega) hA_pos ε] at hr1_sq_le
        have hr1_sq : discreteCantorNorm M a.val 1 ^ 2 ≤ ((M : ℝ) ^ (-β)) ^ 2 := by
          refine hr1_sq_le.trans_eq ?_
          rw [← Real.rpow_natCast ((M : ℝ) ^ (-β)) 2, ← Real.rpow_mul hMpos.le]
          congr 1; ring
        have hr1_le : discreteCantorNorm M a.val 1 ≤ (M : ℝ) ^ (-β) := by
          have h1 := Real.sqrt_le_sqrt hr1_sq
          rwa [Real.sqrt_sq (discreteCantorNorm_nonneg _ _ _),
            Real.sqrt_sq (Real.rpow_pos_of_pos hMpos (-β)).le] at h1
        exact le_sharpFUPExponent_of_norm_one_le (by omega)
          (Finset.card_pos.mp (by rw [a.card_eq]; exact hA_pos)) hβ hr1_le

/-- Asymptotic-exponent counterpart of `Papers.arxiv_2107_08276.fup_random_alphabets` for
`asymptoticFUPExponent`. -/
theorem fup_random_alphabets_asymptotic {M A : ℕ} (hM : 3 ≤ M) (hδ0 : 0 < cantorDim M A)
    (hδ : cantorDim M A < 2 / 3) (ε : ℝ) :
    ∃ Gb : Set (Alphabet M A),
      alphabetProb (Set.univ \ Gb) ≤ 4 * (M : ℝ) * Real.exp (-(M : ℝ) ^ (4 * ε) / 64) ∧
        ∀ a ∈ Gb, 1 / 2 - 3 / 4 * cantorDim M A - ε ≤ asymptoticFUPExponent M a.val := by
  have hA_pos : 0 < A := by
    obtain ⟨hA_gt1, _⟩ := one_lt_and_lt_of_cantorDim hM hδ0 hδ
    omega
  obtain ⟨Gb, hprob, hbound⟩ := fup_random_alphabets hM hδ0 hδ ε
  refine ⟨Gb, hprob, fun a ha ↦ (hbound a ha).trans ?_⟩
  exact sharpFUPExponent_le_asymptoticFUPExponent (by omega)
    (Finset.card_pos.mp (by rw [a.card_eq]; exact hA_pos))

end RandomFUP

/-! ### 3. Expectation Bound and Quantitative Asymptotics -/

section ExpectationBound

/-- Lower bound on `alphabetRealExpectation F` from a uniform good-set lower bound and
global nonnegativity. -/
private lemma alphabetRealExpectation_ge_of_good_set {M A : ℕ} (hAM : A ≤ M)
    {F : Alphabet M A → ℝ} (hF_nonneg : ∀ a, 0 ≤ F a) {Gb : Set (Alphabet M A)} {c : ℝ}
    (hGb : ∀ a ∈ Gb, c ≤ F a) :
    (1 - alphabetProb (Set.univ \ Gb)) * c ≤ alphabetRealExpectation F := by
  classical
  set Gf : Finset (Alphabet M A) := Finset.univ.filter (fun a ↦ a ∈ Gb)
  have hGf_set : (Gf : Set (Alphabet M A)) = Gb := by ext a; simp [Gf]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Alphabet M A) : ℝ) := by
    rw [card_alphabet]
    exact_mod_cast Nat.choose_pos hAM
  have hprob_eq : 1 - alphabetProb (Set.univ \ Gb) =
      (Gf.card : ℝ) / (Fintype.card (Alphabet M A) : ℝ) := by
    rw [alphabetProb_univ_diff hAM Gb, sub_sub_cancel, ← hGf_set, alphabetProb_coe_finset]
  have hsum_ge : (Gf.card : ℝ) * c ≤ ∑ a : Alphabet M A, F a := by
    calc (Gf.card : ℝ) * c = ∑ _a ∈ Gf, c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ Gf, F a := Finset.sum_le_sum fun a ha ↦ hGb a (Finset.mem_filter.mp ha).2
      _ ≤ ∑ a : Alphabet M A, F a :=
          Finset.sum_le_univ_sum_of_nonneg hF_nonneg
  rw [hprob_eq, alphabetRealExpectation_def]
  calc ((Gf.card : ℝ) / (Fintype.card (Alphabet M A) : ℝ)) * c
      = ((Gf.card : ℝ) * c) / (Fintype.card (Alphabet M A) : ℝ) := by ring
    _ ≤ (∑ a : Alphabet M A, F a) / (Fintype.card (Alphabet M A) : ℝ) :=
        div_le_div_of_nonneg_right hsum_ge hcard_pos.le

/-- Elementary sixth-power lower bound on `Real.exp x` for `0 ≤ x`: `x ^ 6 / 720 ≤ Real.exp x`. -/
private lemma pow_six_div_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 6 / 720 ≤ Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx 6
  norm_num [Nat.factorial] at h
  linarith

/-- Decay of `4 * M * exp (-M^(4 * (log M)^(-1/2)) / 64)` to `0` as `M → ∞`. -/
private lemma tendsto_prob_tail_atTop :
    Filter.Tendsto (fun M : ℕ ↦
        4 * (M : ℝ) * Real.exp (-(M : ℝ) ^ (4 * (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ))) / 64))
      Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Filter.Tendsto (fun M : ℕ ↦ Real.sqrt (Real.log (M : ℝ)))
      Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog).congr
      (fun M ↦ (Real.sqrt_eq_rpow _).symm)
  have hev_u : ∀ᶠ M : ℕ in Filter.atTop, 16 ≤ 4 * Real.sqrt (Real.log (M : ℝ)) := by
    filter_upwards [hsqrt.eventually_ge_atTop 4] with M hM
    linarith
  have hev_M : ∀ᶠ M : ℕ in Filter.atTop, 3 ≤ M := Filter.eventually_ge_atTop 3
  have hbound : ∀ᶠ M : ℕ in Filter.atTop,
      0 ≤ 4 * (M : ℝ) * Real.exp (-(M : ℝ) ^ (4 * (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ))) / 64) ∧
        4 * (M : ℝ) * Real.exp (-(M : ℝ) ^ (4 * (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ))) / 64) ≤
          4 * Real.exp (-(Real.log (M : ℝ))) := by
    filter_upwards [hev_M, hev_u] with M hM hM_u
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hlogM_pos : 0 < Real.log (M : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hsqrt_pos : 0 < Real.sqrt (Real.log (M : ℝ)) := Real.sqrt_pos.mpr hlogM_pos
    set u : ℝ := 4 * Real.sqrt (Real.log (M : ℝ))
    have hexp_arg : Real.log (M : ℝ) * (4 * (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ))) = u := by
      dsimp [u]
      rw [Real.rpow_neg hlogM_pos.le, ← Real.sqrt_eq_rpow]
      set s : ℝ := Real.sqrt (Real.log (M : ℝ))
      have hlog_sq : Real.log (M : ℝ) = s * s := (Real.mul_self_sqrt hlogM_pos.le).symm
      rw [hlog_sq]
      field_simp [hsqrt_pos.ne']
    have hpow_eq : (M : ℝ) ^ (4 * (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ))) = Real.exp u := by
      rw [Real.rpow_def_of_pos hMpos, hexp_arg]
    have hu_sq : u ^ 2 / 8 = 2 * Real.log (M : ℝ) := by
      dsimp [u]
      rw [mul_pow, Real.sq_sqrt hlogM_pos.le]
      ring
    have hstep1 : 2 * Real.log (M : ℝ) ≤ u ^ 6 / (64 * 720) := by
      rw [← hu_sq]
      have hu4 : (64 * 90 : ℝ) ≤ u ^ 4 := by
        have h16 : (16 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hM_u 4
        nlinarith
      have : u ^ 6 = u ^ 2 * u ^ 4 := by ring
      nlinarith [sq_nonneg u]
    have hstep2 : u ^ 6 / (64 * 720) ≤ Real.exp u / 64 := by
      have hexp := pow_six_div_le_exp (show 0 ≤ u by linarith)
      linarith
    have hstep3 : 2 * Real.log (M : ℝ) ≤ Real.exp u / 64 := hstep1.trans hstep2
    refine ⟨by positivity, ?_⟩
    rw [hpow_eq]
    calc 4 * (M : ℝ) * Real.exp (-Real.exp u / 64)
        = 4 * Real.exp (Real.log (M : ℝ)) * Real.exp (-Real.exp u / 64) := by
          rw [Real.exp_log hMpos]
      _ = 4 * Real.exp (Real.log (M : ℝ) + -Real.exp u / 64) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ 4 * Real.exp (-Real.log (M : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          linarith
  have hzero : Filter.Tendsto (fun M : ℕ ↦ 4 * Real.exp (-(Real.log (M : ℝ))))
      Filter.atTop (nhds 0) := by
    have h := (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hlog)).const_mul 4
    simpa [mul_zero] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- **Expected sharp FUP exponent bound**: there exists `η : ℕ → ℝ` with `η M → 0` as
`M → ∞` such that for all `3 ≤ M` and `1 < A < M`,
`max 0 (1/2 - 3/4 * δ + η M) ≤ alphabetRealExpectation (fun a ↦ sharpFUPExponent M a.val)`. -/
theorem expectation_sharpFUPExponent_ge :
    ∃ η : ℕ → ℝ, Filter.Tendsto η Filter.atTop (nhds 0) ∧
      ∀ (M A : ℕ), 3 ≤ M → 1 < A → A < M →
        max 0 (1 / 2 - 3 / 4 * cantorDim M A + η M) ≤
          alphabetRealExpectation (fun a : Alphabet M A ↦ sharpFUPExponent M a.val) := by
  let ε : ℕ → ℝ := fun M ↦ (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ))
  let tail : ℕ → ℝ := fun M ↦ 4 * (M : ℝ) * Real.exp (-(M : ℝ) ^ (4 * ε M) / 64)
  let η : ℕ → ℝ := fun M ↦ -ε M - (1 / 2 : ℝ) * min 1 (tail M)
  have hlog : Filter.Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog
  have htail_tendsto : Filter.Tendsto tail Filter.atTop (nhds 0) := tendsto_prob_tail_atTop
  have hmin_tendsto : Filter.Tendsto (fun M ↦ min (1 : ℝ) (tail M)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).min htail_tendsto
  have hη_tendsto : Filter.Tendsto η Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun M ↦ -ε M - (1 / 2 : ℝ) * min (1 : ℝ) (tail M))
        Filter.atTop (nhds (-0 - (1 / 2 : ℝ) * 0)) :=
      hε_tendsto.neg.sub (hmin_tendsto.const_mul (1 / 2 : ℝ))
    simpa [η] using h1
  refine ⟨η, hη_tendsto, fun M A hM hA hAM ↦ ?_⟩
  have hE_nonneg :
      0 ≤ alphabetRealExpectation (fun a : Alphabet M A ↦ sharpFUPExponent M a.val) := by
    rw [← alphabetRealExpectation_const hAM.le (0 : ℝ)]
    exact alphabetRealExpectation_mono fun a ↦ sharpFUPExponent_nonneg M a.val
  refine max_le hE_nonneg ?_
  set β : ℝ := 1 / 2 - 3 / 4 * cantorDim M A - ε M
  by_cases hβ : β ≤ 0
  · have hmin_nonneg : 0 ≤ min (1 : ℝ) (tail M) :=
      le_min zero_le_one (by dsimp [tail]; positivity)
    have hle0 : 1 / 2 - 3 / 4 * cantorDim M A + η M ≤ 0 := by
      have hβ' : 1 / 2 - 3 / 4 * cantorDim M A - ε M ≤ 0 := hβ
      dsimp [η]
      linarith
    exact hle0.trans hE_nonneg
  · push Not at hβ
    have hδ0 : 0 < cantorDim M A := cantorDim_pos (by omega) hA
    have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hε_pos : 0 < ε M := Real.rpow_pos_of_pos hlogM_pos _
    have hδ_lt : cantorDim M A < 2 / 3 := by
      have hβ' : 0 < 1 / 2 - 3 / 4 * cantorDim M A - ε M := hβ
      linarith
    obtain ⟨Gb, hGb_prob, hGb_bound⟩ := fup_random_alphabets hM hδ0 hδ_lt (ε M)
    have hE_ge := alphabetRealExpectation_ge_of_good_set hAM.le
      (fun a ↦ sharpFUPExponent_nonneg M a.val) hGb_bound
    have hp_le : alphabetProb (Set.univ \ Gb) ≤ min 1 (tail M) :=
      le_min (alphabetProb_le_one _) hGb_prob
    have hβ_le : β ≤ 1 / 2 := by
      have hδ_nonneg : 0 ≤ 3 / 4 * cantorDim M A := by linarith
      have hβ_def : β = 1 / 2 - 3 / 4 * cantorDim M A - ε M := rfl
      linarith
    have h1_sub : 1 - min 1 (tail M) ≤ 1 - alphabetProb (Set.univ \ Gb) := by linarith
    have hmul := mul_le_mul_of_nonneg_right h1_sub hβ.le
    have hstep : (1 - min 1 (tail M)) * β ≤ (1 - alphabetProb (Set.univ \ Gb)) * β := hmul
    have hmin_nonneg : 0 ≤ min 1 (tail M) := le_min zero_le_one (by dsimp [tail]; positivity)
    have hη_le : 1 / 2 - 3 / 4 * cantorDim M A + η M ≤ (1 - min 1 (tail M)) * β := by
      have h1 : (1 - min 1 (tail M)) * β = β - min 1 (tail M) * β := by ring
      have h2 : min 1 (tail M) * β ≤ min 1 (tail M) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hβ_le hmin_nonneg
      dsimp [η, β] at *
      linarith
    exact hη_le.trans (hstep.trans hE_ge)

/-- Epsilon-threshold form of `expectation_sharpFUPExponent_ge`: for every `ε > 0`,
there exists `M₀ : ℕ` such that for all `M ≥ M₀` (`M ≥ 3`) and `1 < A < M`,
`max 0 (1/2 - 3/4 * δ - ε) ≤ alphabetRealExpectation (fun a ↦ sharpFUPExponent M a.val)`. -/
theorem expectation_sharpFUPExponent_eventually_ge :
    ∀ ε > 0, ∃ M₀ : ℕ, ∀ (M A : ℕ), M₀ ≤ M → 3 ≤ M → 1 < A → A < M →
      max 0 (1 / 2 - 3 / 4 * cantorDim M A - ε) ≤
        alphabetRealExpectation (fun a : Alphabet M A ↦ sharpFUPExponent M a.val) := by
  intro ε hε
  obtain ⟨η, hη_tendsto, hη_bound⟩ := expectation_sharpFUPExponent_ge
  have hev : ∀ᶠ M : ℕ in Filter.atTop, -ε ≤ η M := by
    have hball := Metric.tendsto_atTop.mp hη_tendsto ε hε
    obtain ⟨M₀, hM₀⟩ := hball
    rw [Filter.eventually_atTop]
    refine ⟨M₀, fun M hM ↦ ?_⟩
    have hdist := hM₀ M hM
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    linarith
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  refine ⟨M₀, fun M A hMM₀ hM hA hAM ↦ ?_⟩
  have h1 := hη_bound M A hM hA hAM
  have h2 := hM₀ M hMM₀
  have hmax : max (0 : ℝ) (1 / 2 - 3 / 4 * cantorDim M A - ε) ≤
      max (0 : ℝ) (1 / 2 - 3 / 4 * cantorDim M A + η M) :=
    max_le_max le_rfl (by linarith)
  exact hmax.trans h1

end ExpectationBound

/-! ### 4. Intended-Domain Non-Vacuity Sanity Check -/

section SanityCheck

/-- Concrete non-vacuous intended-domain witness: for `M = 10` and `A = 3`, all hypotheses of
`fup_random_alphabets` hold, the target exponent `1/2 - 3/4 * δ` is strictly positive,
and `Alphabet 10 3` has `120` elements. -/
theorem intended_domain_alphabet_ten_three :
    3 ≤ 10 ∧ 0 < cantorDim 10 3 ∧ cantorDim 10 3 < 2 / 3 ∧
      0 < 1 / 2 - 3 / 4 * cantorDim 10 3 ∧ Fintype.card (Alphabet 10 3) = 120 := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hdim_pos : 0 < cantorDim 10 3 := cantorDim_pos (by norm_num) (by norm_num)
  have hpow : (3 : ℝ) ^ 3 < (10 : ℝ) ^ 2 := by norm_num
  have hlog_pow : Real.log ((3 : ℝ) ^ 3) < Real.log ((10 : ℝ) ^ 2) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  have hdim_lt : cantorDim 10 3 < 2 / 3 := by
    rw [cantorDim_def]
    norm_num
    rw [div_lt_iff₀ hlog10_pos]
    norm_num at hlog_pow
    nlinarith
  have hcard : Fintype.card (Alphabet 10 3) = 120 := by
    rw [card_alphabet]
    decide
  refine ⟨by norm_num, hdim_pos, hdim_lt, ?_, hcard⟩
  linarith

end SanityCheck

end Papers.arxiv_2107_08276
