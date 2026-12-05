module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Celis, Paulo Almeida, "Binary
   quadratic forms and the factorization method of Gauss", arXiv:2103.17036 (v1),
   https://arxiv.org/abs/2103.17036. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_17036.Defs
public import Papers.arxiv_2103_17036.ClassGenus

import Papers.arxiv_2103_17036.DirectComposition
import Papers.arxiv_2103_17036.Equivalence
import Papers.arxiv_2103_17036.PosReduction

import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Gauss's Quadratic-Form Factorization Method (`arXiv:2103.17036v1`, Section 2)

This module formalizes the worked factorization of `M = 997331` in Section 2 of Celis and Almeida
using the genus and class-power quadratic-residue theory from `ClassGenus.lean`: period iterates
for `D = 997331` and `D = 2 * 997331` (Example 2.1), class powers `2C..10C` of `C = (3, 1, 332444)`
(Example 2.2), Gauss's eight direct decompositions, extraction of all 15 quadratic residues modulo
`997331`, the prime-exclusion sieve below `998` uniquely isolating `127`, and `997331 = 127 * 7853`.

## Main declarations

* `Papers.arxiv_2103_17036.ex21_part1_steps`, `ex21_part1_step_corrections`,
  `ex21_part2_steps`, `ex21_quadRes`, and `ex21_derived_quadRes`: Example 2.1 period iterates,
  arithmetic/congruence corrections, and quadratic residues (`main.tex:1094-1240`).
* `Papers.arxiv_2103_17036.ex22_threeC_sign_correction`,
  `Papers.arxiv_2103_17036.ex22_sevenC_sign_correction`, `ex22_power_chain`, and
  `ex22_quadRes`: Example 2.2 power chain `2C..10C` and extracted quadratic residues
  (`main.tex:1251-1313`).
* `Papers.arxiv_2103_17036.ex2_gauss_decomps`, `ex2_gauss_decomps_sign_correction`,
  `ex2_gauss_decomps_quadRes`, `ex2FifteenResidues`, `ex2_fifteen_residues_isQuadRes`,
  `ex2_unique_odd_prime_lt_998`, and `ex2_factorization_997331`: Gauss's eight direct
  decompositions, all 15 residues mod `997331`, unique isolation of `127` among odd primes `< 998`,
  and `997331 = 127 * 7853` (`main.tex:1320-1355`).

## Source correspondence & notes

* `main.tex` (`arXiv:2103.17036v1`), lines 1094–1356.
* Section 2 notes: `main.tex:1124` prints `a_v` for `a₅`; `1126` misprints `626²` for `891²`;
  `1130` misprints `mod 891` for `mod 325`; `1141` misprints `a₈` for `a₉`; `1193` misprints
  `a₆` for `a₇`; `1258` misprints `-2²` for `(-2)²`; `1263` writes `B ≡ 1994672 (mod 27)`
  when `-1994672 ≡ 7 [ZMOD 27]` (`1994672 ≡ -7 [ZMOD 27]`); `1271–1273` misprints `B = 209` for
  `B = -209` in `7C = (2187, -209, 476)` (`1274` gives `(476, 209, 2187)`); `1331` and `1337`
  print `-` instead of `+`; `1350` omits a comma `-102-118`; and `1353` implicitly assumes `p ≠ 2`
  (or `p ∣ 997331`), since `IsQuadRes 2 r` holds for every `r : ℤ`.
-/

public section

namespace Papers.arxiv_2103_17036

open Matrix TauCeti TauCeti.BinaryQuadraticForm

/-! ### Private arithmetic, Jacobi/Legendre, and reduction helpers -/

private theorem isQuadRes_mul {m a b : ℤ} (ha : IsQuadRes m a) (hb : IsQuadRes m b) :
    IsQuadRes m (a * b) := by
  obtain ⟨x, hx⟩ := isQuadRes_iff.mp ha
  obtain ⟨y, hy⟩ := isQuadRes_iff.mp hb
  exact isQuadRes_iff.mpr ⟨x * y, by rw [mul_pow]; exact hx.mul hy⟩

private theorem isQuadRes_of_dvd {d m a : ℤ} (hd : d ∣ m) (ha : IsQuadRes m a) :
    IsQuadRes d a := by
  obtain ⟨x, hx⟩ := isQuadRes_iff.mp ha
  exact isQuadRes_iff.mpr ⟨x, hx.of_dvd hd⟩

private theorem isQuadRes_of_mul_sq_coprime {m p a : ℤ} (hcop : IsCoprime p m)
    (h : IsQuadRes m (p ^ 2 * a)) : IsQuadRes m a := by
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨x, hx⟩ := isQuadRes_iff.mp h
  refine isQuadRes_iff.mpr ⟨u * x, ?_⟩
  have hup : u * p ≡ 1 [ZMOD m] := Int.modEq_iff_dvd.mpr ⟨v, by linear_combination -huv⟩
  calc (u * x) ^ 2 = u ^ 2 * x ^ 2 := by ring
    _ ≡ u ^ 2 * (p ^ 2 * a) [ZMOD m] := hx.mul_left (u ^ 2)
    _ = (u * p) ^ 2 * a := by ring
    _ ≡ 1 ^ 2 * a [ZMOD m] := (hup.pow 2).mul_right a
    _ = a := by ring

private theorem isQuadRes_prime_iff_isSquare {p : ℕ} (hp : p.Prime) (a : ℤ) :
    IsQuadRes (p : ℤ) a ↔ IsSquare (a : ZMod p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [isQuadRes_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, by rw [← (ZMod.intCast_eq_intCast_iff _ a p).2 hx, Int.cast_pow, sq]⟩,
    fun ⟨r, hr⟩ ↦ ⟨r.val, (ZMod.intCast_eq_intCast_iff _ a p).1
      (by push_cast; rw [ZMod.natCast_zmod_val, sq, ← hr])⟩⟩

private theorem isQuadRes_prime_iff_legendreSym {p : ℕ} [Fact p.Prime] {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) : IsQuadRes (p : ℤ) a ↔ legendreSym p a = 1 :=
  (isQuadRes_prime_iff_isSquare Fact.out a).trans
    (legendreSym.eq_one_iff p fun h ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)).symm

private theorem isProperlyEquiv_of_substForm_det_one {f g : BinaryQuadraticForm ℤ}
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 1) (hsub : substForm M f = g) :
    IsProperlyEquiv f g := by
  have hinv : substForm M.adjugate g = f := by
    rw [← hsub, substForm_mul, Matrix.mul_adjugate, hdet, one_smul, substForm_one]
  have hadj : M.adjugate.det = 1 := by simp [Matrix.det_adjugate, hdet]
  rw [isProperlyEquiv_iff]
  exact ⟨isProperlyContainedIn_iff.mpr ⟨M, by omega, hsub⟩,
    isProperlyContainedIn_iff.mpr ⟨M.adjugate, by omega, hinv⟩⟩

private theorem reductionStep_gaussForm_of_eq (a b c s b' c' : ℤ) (hc : c ≠ 0)
    (hs : Int.sqrt (4 * (b ^ 2 - a * c)) = s) (hb : 2 * b' = s - (s + 2 * b) % (2 * c))
    (hc' : c * c' = b' ^ 2 - (b ^ 2 - a * c)) :
    (gaussForm a b c).reductionStep = gaussForm c b' c' := by
  ext
  · simp
  · rw [reductionStep_b, gaussForm_discrim, gaussForm_b, gaussForm_c, hs, ← hb, gaussForm_b]
  · have h4 := four_mul_c_mul_reductionStep_c (gaussForm a b c)
    rw [gaussForm_c, gaussForm_discrim, reductionStep_b, gaussForm_discrim, gaussForm_b,
      gaussForm_c, hs, ← hb] at h4
    rw [gaussForm_c]
    exact Int.eq_of_mul_eq_mul_left (by omega : 4 * c ≠ 0) (by linear_combination h4 - 4 * hc')

/-! ### Example 2.1: periods for `M = 997331` and derived residues (`main.tex:1094-1240`) -/

private theorem int_sqrt_3989324 : Int.sqrt 3989324 = 1997 :=
  congrArg Int.ofNat (Nat.eq_sqrt.mpr (by norm_num)).symm

private theorem int_sqrt_7978648 : Int.sqrt 7978648 = 2824 :=
  congrArg Int.ofNat (Nat.eq_sqrt.mpr (by norm_num)).symm

/-- First 8 iterates of `(1, 998, -1327)` (determinant `997331`, `main.tex:1104-1156`). -/
theorem ex21_part1_steps :
    let f := gaussForm 1 998 (-1327)
    reductionStep^[1] f = gaussForm (-1327) 329 670 ∧
      reductionStep^[2] f = gaussForm 670 341 (-1315) ∧
      reductionStep^[3] f = gaussForm (-1315) 974 37 ∧
      reductionStep^[4] f = gaussForm 37 987 (-626) ∧
      reductionStep^[5] f = gaussForm (-626) 891 325 ∧
      reductionStep^[6] f = gaussForm 325 734 (-1411) ∧
      reductionStep^[7] f = gaussForm (-1411) 677 382 ∧
      reductionStep^[8] f = gaussForm 382 851 (-715) := by
  intro f
  have s1 : f.reductionStep = gaussForm (-1327) 329 670 :=
    reductionStep_gaussForm_of_eq _ _ _ 1997 _ _ (by decide) int_sqrt_3989324
      (by decide) (by decide)
  have s2 : (gaussForm (-1327) 329 670).reductionStep = gaussForm 670 341 (-1315) :=
    reductionStep_gaussForm_of_eq _ _ _ 1997 _ _ (by decide) int_sqrt_3989324
      (by decide) (by decide)
  have s3 : (gaussForm 670 341 (-1315)).reductionStep = gaussForm (-1315) 974 37 :=
    reductionStep_gaussForm_of_eq _ _ _ 1997 _ _ (by decide) int_sqrt_3989324
      (by decide) (by decide)
  have s4 : (gaussForm (-1315) 974 37).reductionStep = gaussForm 37 987 (-626) :=
    reductionStep_gaussForm_of_eq _ _ _ 1997 _ _ (by decide) int_sqrt_3989324
      (by decide) (by decide)
  have s5 : (gaussForm 37 987 (-626)).reductionStep = gaussForm (-626) 891 325 :=
    reductionStep_gaussForm_of_eq _ _ _ 1997 _ _ (by decide) int_sqrt_3989324
      (by decide) (by decide)
  have s6 : (gaussForm (-626) 891 325).reductionStep = gaussForm 325 734 (-1411) :=
    reductionStep_gaussForm_of_eq _ _ _ 1997 _ _ (by decide) int_sqrt_3989324
      (by decide) (by decide)
  have s7 : (gaussForm 325 734 (-1411)).reductionStep = gaussForm (-1411) 677 382 :=
    reductionStep_gaussForm_of_eq _ _ _ 1997 _ _ (by decide) int_sqrt_3989324
      (by decide) (by decide)
  have s8 : (gaussForm (-1411) 677 382).reductionStep = gaussForm 382 851 (-715) :=
    reductionStep_gaussForm_of_eq _ _ _ 1997 _ _ (by decide) int_sqrt_3989324
      (by decide) (by decide)
  have h1 : reductionStep^[1] f = gaussForm (-1327) 329 670 := by simpa using s1
  have h2 : reductionStep^[2] f = gaussForm 670 341 (-1315) := by
    rw [Function.iterate_succ_apply', h1, s2]
  have h3 : reductionStep^[3] f = gaussForm (-1315) 974 37 := by
    rw [Function.iterate_succ_apply', h2, s3]
  have h4 : reductionStep^[4] f = gaussForm 37 987 (-626) := by
    rw [Function.iterate_succ_apply', h3, s4]
  have h5 : reductionStep^[5] f = gaussForm (-626) 891 325 := by
    rw [Function.iterate_succ_apply', h4, s5]
  have h6 : reductionStep^[6] f = gaussForm 325 734 (-1411) := by
    rw [Function.iterate_succ_apply', h5, s6]
  have h7 : reductionStep^[7] f = gaussForm (-1411) 677 382 := by
    rw [Function.iterate_succ_apply', h6, s7]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, by rw [Function.iterate_succ_apply', h7, s8]⟩

/-- Arithmetic and congruence corrections for Example 2.1 part 1 (`main.tex:1126, 1130`):
the printed numerator `626² - 997331` does not equal `(-626) * 325` (the true numerator is
`891² - 997331 = (-626) * 325`), and `-891 ≡ 734 [ZMOD 891]` fails (the true congruence is
modulo `325`). -/
theorem ex21_part1_step_corrections :
    (626 : ℤ) ^ 2 - 997331 ≠ (-626) * 325 ∧
      (891 : ℤ) ^ 2 - 997331 = (-626) * 325 ∧
      ¬ ((-891 : ℤ) ≡ 734 [ZMOD 891]) ∧
      (-891 : ℤ) ≡ 734 [ZMOD 325] := by
  refine ⟨by norm_num, by norm_num, by decide, by decide⟩

/-- First 7 iterates of `(1, 1412, -918)` (determinant `2 * 997331`, `main.tex:1166-1214`). -/
theorem ex21_part2_steps :
    let f := gaussForm 1 1412 (-918)
    reductionStep^[1] f = gaussForm (-918) 1342 211 ∧
      reductionStep^[2] f = gaussForm 211 1401 (-151) ∧
      reductionStep^[3] f = gaussForm (-151) 1317 1723 ∧
      reductionStep^[4] f = gaussForm 1723 406 (-1062) ∧
      reductionStep^[5] f = gaussForm (-1062) 656 1473 ∧
      reductionStep^[6] f = gaussForm 1473 817 (-901) ∧
      reductionStep^[7] f = gaussForm (-901) 985 1137 := by
  intro f
  have s1 : f.reductionStep = gaussForm (-918) 1342 211 :=
    reductionStep_gaussForm_of_eq _ _ _ 2824 _ _ (by decide) int_sqrt_7978648
      (by decide) (by decide)
  have s2 : (gaussForm (-918) 1342 211).reductionStep = gaussForm 211 1401 (-151) :=
    reductionStep_gaussForm_of_eq _ _ _ 2824 _ _ (by decide) int_sqrt_7978648
      (by decide) (by decide)
  have s3 : (gaussForm 211 1401 (-151)).reductionStep = gaussForm (-151) 1317 1723 :=
    reductionStep_gaussForm_of_eq _ _ _ 2824 _ _ (by decide) int_sqrt_7978648
      (by decide) (by decide)
  have s4 : (gaussForm (-151) 1317 1723).reductionStep = gaussForm 1723 406 (-1062) :=
    reductionStep_gaussForm_of_eq _ _ _ 2824 _ _ (by decide) int_sqrt_7978648
      (by decide) (by decide)
  have s5 : (gaussForm 1723 406 (-1062)).reductionStep = gaussForm (-1062) 656 1473 :=
    reductionStep_gaussForm_of_eq _ _ _ 2824 _ _ (by decide) int_sqrt_7978648
      (by decide) (by decide)
  have s6 : (gaussForm (-1062) 656 1473).reductionStep = gaussForm 1473 817 (-901) :=
    reductionStep_gaussForm_of_eq _ _ _ 2824 _ _ (by decide) int_sqrt_7978648
      (by decide) (by decide)
  have s7 : (gaussForm 1473 817 (-901)).reductionStep = gaussForm (-901) 985 1137 :=
    reductionStep_gaussForm_of_eq _ _ _ 2824 _ _ (by decide) int_sqrt_7978648
      (by decide) (by decide)
  have h1 : reductionStep^[1] f = gaussForm (-918) 1342 211 := by simpa using s1
  have h2 : reductionStep^[2] f = gaussForm 211 1401 (-151) := by
    rw [Function.iterate_succ_apply', h1, s2]
  have h3 : reductionStep^[3] f = gaussForm (-151) 1317 1723 := by
    rw [Function.iterate_succ_apply', h2, s3]
  have h4 : reductionStep^[4] f = gaussForm 1723 406 (-1062) := by
    rw [Function.iterate_succ_apply', h3, s4]
  have h5 : reductionStep^[5] f = gaussForm (-1062) 656 1473 := by
    rw [Function.iterate_succ_apply', h4, s5]
  have h6 : reductionStep^[6] f = gaussForm 1473 817 (-901) := by
    rw [Function.iterate_succ_apply', h5, s6]
  exact ⟨h1, h2, h3, h4, h5, h6, by rw [Function.iterate_succ_apply', h6, s7]⟩

/-- Quadratic residues modulo `997331` from Example 2.1 parts (1) and (2)
(`main.tex:1160, 1217`). -/
theorem ex21_quadRes :
    ∀ r ∈ [-1327, 670, -1315, 37, -626, 325, -1411, 382, -715,
        -918, 211, -151, 1723, -1062, 1473, -901, 1137],
      IsQuadRes 997331 r := by
  have hp1 : IsGaussPrimitive (gaussForm 1 998 (-1327)) := by
    rw [isGaussPrimitive_iff, gaussForm_a, gaussB_gaussForm, gaussForm_c]
    exact ⟨isGaussForm_gaussForm _ _ _, by decide⟩
  have hp2 : IsGaussPrimitive (gaussForm 1 1412 (-918)) := by
    rw [isGaussPrimitive_iff, gaussForm_a, gaussB_gaussForm, gaussForm_c]
    exact ⟨isGaussForm_gaussForm _ _ _, by decide⟩
  have qr1 (n : ℕ) : IsQuadRes 997331 (reductionStep^[n] (gaussForm 1 998 (-1327))).a ∧
      IsQuadRes 997331 (reductionStep^[n] (gaussForm 1 998 (-1327))).c := by
    simpa using (isQuadRes_a_mul_reductionStep_iterate (isGaussForm_gaussForm 1 998 (-1327)) hp1
      (by norm_num [gaussDet_gaussForm]) (by norm_num [gaussDet_gaussForm]) n).2
  have qr2 (n : ℕ) : IsQuadRes 997331 (reductionStep^[n] (gaussForm 1 1412 (-918))).a ∧
      IsQuadRes 997331 (reductionStep^[n] (gaussForm 1 1412 (-918))).c := by
    simpa using (isQuadRes_a_mul_reductionStep_iterate (isGaussForm_gaussForm 1 1412 (-918)) hp2
      (by norm_num [gaussDet_gaussForm]) (by norm_num [gaussDet_gaussForm]) n).2
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := ex21_part1_steps
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := ex21_part2_steps
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := (qr1 1).1; rw [p1, gaussForm_a] at h; exact h
  · have h := (qr1 1).2; rw [p1, gaussForm_c] at h; exact h
  · have h := (qr1 2).2; rw [p2, gaussForm_c] at h; exact h
  · have h := (qr1 3).2; rw [p3, gaussForm_c] at h; exact h
  · have h := (qr1 4).2; rw [p4, gaussForm_c] at h; exact h
  · have h := (qr1 5).2; rw [p5, gaussForm_c] at h; exact h
  · have h := (qr1 6).2; rw [p6, gaussForm_c] at h; exact h
  · have h := (qr1 7).2; rw [p7, gaussForm_c] at h; exact h
  · have h := (qr1 8).2; rw [p8, gaussForm_c] at h; exact h
  · have h := (qr2 1).1; rw [q1, gaussForm_a] at h; exact h
  · have h := (qr2 1).2; rw [q1, gaussForm_c] at h; exact h
  · have h := (qr2 2).2; rw [q2, gaussForm_c] at h; exact h
  · have h := (qr2 3).2; rw [q3, gaussForm_c] at h; exact h
  · have h := (qr2 4).2; rw [q4, gaussForm_c] at h; exact h
  · have h := (qr2 5).2; rw [q5, gaussForm_c] at h; exact h
  · have h := (qr2 6).2; rw [q6, gaussForm_c] at h; exact h
  · have h := (qr2 7).2; rw [q7, gaussForm_c] at h; exact h

/-- Derived quadratic residues from Example 2.1 (`main.tex:1223-1240`). -/
theorem ex21_derived_quadRes :
    ∀ r ∈ [37, 2 * 5 * 67, -17 * 83, -5 * 11 * 13, -17 * 53, -2 * 59, -2 * 3 * 17, 13, -5 * 11],
      IsQuadRes 997331 r := by
  have hqr := ex21_quadRes
  have h13 : IsQuadRes 997331 13 :=
    isQuadRes_of_mul_sq_coprime (p := 5) (by decide)
      (by simpa [show (5 : ℤ) ^ 2 * 13 = 325 by norm_num] using hqr 325 (by decide))
  have hm5_11 : IsQuadRes 997331 (-5 * 11) :=
    isQuadRes_of_mul_sq_coprime (p := 13) (by decide) (by
      simpa [show (13 : ℤ) ^ 2 * (-5 * 11) = -715 * 13 by ring] using
        isQuadRes_mul (hqr (-715) (by decide)) h13)
  have hm2_59 : IsQuadRes 997331 (-2 * 59) :=
    isQuadRes_of_mul_sq_coprime (p := 3) (by decide)
      (by simpa [show (3 : ℤ) ^ 2 * (-2 * 59) = -1062 by norm_num] using hqr (-1062) (by decide))
  have hm2_3_17 : IsQuadRes 997331 (-2 * 3 * 17) :=
    isQuadRes_of_mul_sq_coprime (p := 3) (by decide)
      (by simpa [show (3 : ℤ) ^ 2 * (-2 * 3 * 17) = -918 by norm_num] using hqr (-918) (by decide))
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hqr 37 (by decide)
  · simpa [show 2 * 5 * 67 = (670 : ℤ) by norm_num] using hqr 670 (by decide)
  · simpa [show -17 * 83 = (-1411 : ℤ) by norm_num] using hqr (-1411) (by decide)
  · simpa [show -5 * 11 * 13 = (-715 : ℤ) by norm_num] using hqr (-715) (by decide)
  · simpa [show -17 * 53 = (-901 : ℤ) by norm_num] using hqr (-901) (by decide)
  · exact hm2_59
  · exact hm2_3_17
  · exact h13
  · exact hm5_11

/-! ### Example 2.2: powers `2C..10C` of `C = (3, 1, 332444)` (`main.tex:1251-1313`) -/

private theorem ex22_prim_C : (gaussForm 3 1 332444).IsPrimitive := by
  rw [isPrimitive_iff, content_def, gaussForm_a, gaussForm_b, gaussForm_c]; decide

private theorem ex22_pp_step {χ : ℕ} {b₁ c₁ k A B C : ℤ}
    (h1 : b₁ ^ 2 - (3 : ℤ) ^ χ * c₁ = -997331)
    (hprim : IsCoprime ((gaussForm ((3 : ℤ) ^ χ) b₁ c₁).content : ℤ)
      ((gaussForm ((3 : ℤ) ^ 1) 1 332444).content : ℤ))
    (hℬ₄ : (-1 : ℤ) * (b₁ + 1) ≡ (3 : ℤ) ^ 0 [ZMOD (3 : ℤ) ^ 1])
    (hgcd : Int.gcd ((3 : ℤ) ^ 1) (b₁ + 1) = 3 ^ 0)
    (hχ : 1 ≤ χ) (hA : A = (3 : ℤ) ^ (χ + 1))
    (hB : B = k * A + b₁ - (-1) * c₁ * (3 : ℤ) ^ χ)
    (hC : C = (B ^ 2 - (-997331)) / A) :
    IsCompositeOf (gaussForm A B C) (gaussForm ((3 : ℤ) ^ χ) b₁ c₁) (gaussForm 3 1 332444) := by
  have hmain := composite_of_prime_pow_not_dvd (h := 3) (χ := χ) (lam := 1) (ν := 0)
    (b₁ := b₁) (c₁ := c₁) (b₂ := 1) (c₂ := 332444) (D := -997331) (ℬ₄ := -1) (k := k)
    (by decide) hχ (by decide) hgcd h1 (by norm_num) hprim hℬ₄
  dsimp only at hmain
  simp only [Nat.cast_ofNat] at hmain
  rw [show χ + 1 - 2 * 0 = χ + 1 by omega, show χ - 0 = χ by omega, ← hA, ← hB,
    show (3 : ℤ) ^ 1 = 3 by norm_num, ← hC] at hmain
  exact hmain.2.1

/-- Sign correction for `3C` (`main.tex:1263`): `1994672 ≡ -7 [ZMOD 27]` (whereas
`¬ 1994672 ≡ 7 [ZMOD 27]`); the true congruence from `-2 - 2 * 110815 * 9 = -1994672` is
`-1994672 ≡ 7 [ZMOD 27]`. -/
theorem ex22_threeC_sign_correction :
    (1994672 : ℤ) ≡ -7 [ZMOD 27] ∧ ¬ ((1994672 : ℤ) ≡ 7 [ZMOD 27]) ∧
      (-1994672 : ℤ) ≡ 7 [ZMOD 27] :=
  ⟨by decide, by decide, by decide⟩

/-- Sign correction for `7C` (`main.tex:1271-1273`): `2081815 ≡ -209 [ZMOD 2187]` (whereas
`¬ 2081815 ≡ 209 [ZMOD 2187]`), so the seventh power composite is `(2187, -209, 476)` which is
properly equivalent to `(476, 209, 2187)`. -/
theorem ex22_sevenC_sign_correction :
    (2081815 : ℤ) ≡ -209 [ZMOD 2187] ∧ ¬ ((2081815 : ℤ) ≡ 209 [ZMOD 2187]) ∧
      IsProperlyEquiv (gaussForm 2187 (-209) 476) (gaussForm 476 209 2187) :=
  ⟨by decide, by decide, by simpa using isProperlyEquiv_swap_neg 2187 (-209) 476⟩

/-- Explicit power chain `2C..10C` starting from `C = (3, 1, 332444)` (`main.tex:1251-1293`). -/
theorem ex22_power_chain :
    let C := gaussForm 3 1 332444
    InPowerClass C 2 (gaussForm 9 (-2) 110815) ∧
      InPowerClass C 3 (gaussForm 27 7 36940) ∧
      InPowerClass C 4 (gaussForm 81 34 12327) ∧
      InPowerClass C 5 (gaussForm 243 34 4109) ∧
      InPowerClass C 6 (gaussForm 729 (-209) 1428) ∧
      InPowerClass C 7 (gaussForm 476 209 2187) ∧
      InPowerClass C 8 (gaussForm 1027 342 1085) ∧
      InPowerClass C 9 (gaussForm 932 (-437) 1275) ∧
      InPowerClass C 10 (gaussForm 425 12 2347) := by
  intro C
  have hcop (a b c : ℤ) (hc : (gaussForm a b c).content = 1) :
      IsCoprime ((gaussForm a b c).content : ℤ)
        ((gaussForm ((3 : ℤ) ^ 1) 1 332444).content : ℤ) := by
    rw [hc, Nat.cast_one]; exact isCoprime_one_left
  have hc1 : (gaussForm ((3 : ℤ) ^ 1) 1 332444).content = 1 := by
    rw [content_def, gaussForm_a, gaussForm_b, gaussForm_c]; decide
  have hc2 : (gaussForm ((3 : ℤ) ^ 2) (-2) 110815).content = 1 := by
    rw [content_def, gaussForm_a, gaussForm_b, gaussForm_c]; decide
  have hc3 : (gaussForm ((3 : ℤ) ^ 3) 7 36940).content = 1 := by
    rw [content_def, gaussForm_a, gaussForm_b, gaussForm_c]; decide
  have hc4 : (gaussForm ((3 : ℤ) ^ 4) 34 12327).content = 1 := by
    rw [content_def, gaussForm_a, gaussForm_b, gaussForm_c]; decide
  have hc5 : (gaussForm ((3 : ℤ) ^ 5) 34 4109).content = 1 := by
    rw [content_def, gaussForm_a, gaussForm_b, gaussForm_c]; decide
  have hc6 : (gaussForm ((3 : ℤ) ^ 6) (-209) 1428).content = 1 := by
    rw [content_def, gaussForm_a, gaussForm_b, gaussForm_c]; decide
  have p2 : InPowerClass C 2 (gaussForm 9 (-2) 110815) := by
    refine InPowerClass.comp InPowerClass.one InPowerClass.one ?_
      (by norm_num [gaussDet_gaussForm, C])
    simpa only [pow_one] using ex22_pp_step (χ := 1) (b₁ := 1) (c₁ := 332444) (k := -110815)
      (A := 9) (B := -2) (C := 110815) (by norm_num) (hcop _ _ _ hc1) (by decide)
      (by decide) (le_refl 1) (by norm_num) (by norm_num) (by norm_num)
  have p3 : InPowerClass C 3 (gaussForm 27 7 36940) := by
    refine InPowerClass.comp p2 InPowerClass.one ?_
      (by norm_num [gaussDet_gaussForm, C])
    exact ex22_pp_step (χ := 2) (b₁ := -2) (c₁ := 110815) (k := -36938)
      (A := 27) (B := 7) (C := 36940) (by norm_num) (hcop _ _ _ hc2) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p4 : InPowerClass C 4 (gaussForm 81 34 12327) := by
    refine InPowerClass.comp p3 InPowerClass.one ?_
      (by norm_num [gaussDet_gaussForm, C])
    exact ex22_pp_step (χ := 3) (b₁ := 7) (c₁ := 36940) (k := -12313)
      (A := 81) (B := 34) (C := 12327) (by norm_num) (hcop _ _ _ hc3) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p5 : InPowerClass C 5 (gaussForm 243 34 4109) := by
    refine InPowerClass.comp p4 InPowerClass.one ?_
      (by norm_num [gaussDet_gaussForm, C])
    exact ex22_pp_step (χ := 4) (b₁ := 34) (c₁ := 12327) (k := -4109)
      (A := 243) (B := 34) (C := 4109) (by norm_num) (hcop _ _ _ hc4) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p6 : InPowerClass C 6 (gaussForm 729 (-209) 1428) := by
    refine InPowerClass.comp p5 InPowerClass.one ?_
      (by norm_num [gaussDet_gaussForm, C])
    exact ex22_pp_step (χ := 5) (b₁ := 34) (c₁ := 4109) (k := -1370)
      (A := 729) (B := -209) (C := 1428) (by norm_num) (hcop _ _ _ hc5) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p7_raw : InPowerClass C 7 (gaussForm 2187 (-209) 476) := by
    refine InPowerClass.comp p6 InPowerClass.one ?_
      (by norm_num [gaussDet_gaussForm, C])
    exact ex22_pp_step (χ := 6) (b₁ := -209) (c₁ := 1428) (k := -476)
      (A := 2187) (B := -209) (C := 476) (by norm_num) (hcop _ _ _ hc6) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p7 : InPowerClass C 7 (gaussForm 476 209 2187) :=
    InPowerClass.equiv p7_raw (by simpa using isProperlyEquiv_swap_neg 2187 (-209) 476)
  have hC_cnt : C.content = 1 := by
    rw [content_def, gaussForm_a, gaussForm_b, gaussForm_c]; decide
  have crt_step (a₁ b₁ c₁ B A C' : ℤ) (hc : (gaussForm a₁ b₁ c₁).content = 1)
      (hd1 : b₁ ^ 2 - a₁ * c₁ = -997331) (hμ : Int.gcd a₁ (Int.gcd 3 (b₁ + 1)) = 1)
      (hcop_a : IsCoprime a₁ 3) (hB1 : B ≡ b₁ [ZMOD a₁]) (hB2 : B ≡ 1 [ZMOD 3])
      (hA : A = a₁ * 3) (hA0 : A ≠ 0) (hC' : C' = (B ^ 2 + 997331) / A) :
      IsCompositeOf (gaussForm A B C') (gaussForm a₁ b₁ c₁) C := by
    have hμz : (Int.gcd a₁ (Int.gcd 3 (b₁ + 1)) : ℤ) = 1 := by exact_mod_cast hμ
    have hr := composite_of_crt_coprime (a₁ := a₁) (b₁ := b₁) (c₁ := c₁) (a₂ := 3) (b₂ := 1)
      (c₂ := 332444) (D := -997331) (B := B) hd1 (by norm_num)
      (by rw [hc, hC_cnt]; exact isCoprime_one_left) (by omega)
      (by rwa [hμz, Int.ediv_one, Int.ediv_one])
      (by rw [hμz, Int.ediv_one, Int.ediv_one, ← hA]; exact hA0)
      (by rwa [hμz, Int.ediv_one]) (by rwa [hμz, Int.ediv_one])
    dsimp only at hr
    rw [hμz, Int.ediv_one, Int.ediv_one, ← hA, sub_neg_eq_add, ← hC'] at hr
    exact hr.2.1
  have p8_raw : InPowerClass C 8 (gaussForm 1428 685 1027) :=
    InPowerClass.comp p7 InPowerClass.one
      (crt_step 476 209 2187 685 1428 1027
        (by rw [content_def, gaussForm_a, gaussForm_b, gaussForm_c]; decide)
        (by norm_num) (by decide) ⟨-1, 159, by norm_num⟩ (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [gaussDet_gaussForm, C])
  have p8 : InPowerClass C 8 (gaussForm 1027 342 1085) :=
    InPowerClass.equiv p8_raw (isProperlyEquiv_of_substForm_det_one !![0, -1; 1, 1]
      (by decide) (by ext <;> simp [substForm_gaussForm]))
  have p9_raw : InPowerClass C 9 (gaussForm 3081 1369 932) :=
    InPowerClass.comp p8 InPowerClass.one
      (crt_step 1027 342 1085 1369 3081 932
        (by rw [content_def, gaussForm_a, gaussForm_b, gaussForm_c]; decide)
        (by norm_num) (by decide) ⟨1, -342, by norm_num⟩ (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [gaussDet_gaussForm, C])
  have p9 : InPowerClass C 9 (gaussForm 932 (-437) 1275) :=
    InPowerClass.equiv p9_raw (isProperlyEquiv_of_substForm_det_one !![0, -1; 1, 1]
      (by decide) (by ext <;> simp [substForm_gaussForm]))
  have p10_raw : InPowerClass C 10 (gaussForm 2796 2359 2347) :=
    InPowerClass.comp p9 InPowerClass.one
      (crt_step 932 (-437) 1275 2359 2796 2347
        (by rw [content_def, gaussForm_a, gaussForm_b, gaussForm_c]; decide)
        (by norm_num) (by decide) ⟨-1, 311, by norm_num⟩ (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [gaussDet_gaussForm, C])
  have p10 : InPowerClass C 10 (gaussForm 425 12 2347) :=
    InPowerClass.equiv p10_raw (isProperlyEquiv_of_substForm_det_one !![1, 0; -1, 1]
      (by decide) (by ext <;> simp [substForm_gaussForm]))
  exact ⟨p2, p3, p4, p5, p6, p7, p8, p9, p10⟩

/-- Quadratic residues modulo `997331` extracted from Example 2.2 and combined with Example 2.1
(`main.tex:1295-1313`). -/
theorem ex22_quadRes :
    ∀ r ∈ [-6, 13, -14, 17, 37, -53, -55, 79, -83, -118, -310, 670],
      IsQuadRes 997331 r := by
  let C := gaussForm 3 1 332444
  have hC : IsGaussForm C := isGaussForm_gaussForm 3 1 332444
  have hdetC : gaussDet C ≠ 0 := by norm_num [C, gaussDet_gaussForm]
  have hdvdC : (997331 : ℤ) ∣ gaussDet C := ⟨-1, by norm_num [C, gaussDet_gaussForm]⟩
  obtain ⟨_, _, _, _, _, p7, p8, _, p10⟩ := ex22_power_chain
  have h7 := (isQuadRes_of_inPowerClass hC ex22_prim_C hdetC hdvdC p7).2 ⟨3, rfl⟩
  have h8 := (isQuadRes_of_inPowerClass hC ex22_prim_C hdetC hdvdC p8).1 ⟨4, rfl⟩
  have h10 := (isQuadRes_of_inPowerClass hC ex22_prim_C hdetC hdvdC p10).1 ⟨5, rfl⟩
  have h3_7_17 : IsQuadRes 997331 (3 * 7 * 17) :=
    isQuadRes_of_mul_sq_coprime (p := 2) (by decide)
      (by simpa [C, show (2 : ℤ) ^ 2 * (3 * 7 * 17) = 3 * 476 by norm_num] using h7.1)
  have h1027 : IsQuadRes 997331 (13 * 79) := by
    simpa [show (13 * 79 : ℤ) = 1027 by norm_num] using h8.1
  have h1085 : IsQuadRes 997331 (5 * 7 * 31) := by
    simpa [show (5 * 7 * 31 : ℤ) = 1085 by norm_num] using h8.2
  have h17 : IsQuadRes 997331 17 :=
    isQuadRes_of_mul_sq_coprime (p := 5) (by decide)
      (by simpa [show (5 : ℤ) ^ 2 * 17 = 425 by norm_num] using h10.1)
  have h21 := ex21_derived_quadRes
  have hm6 : IsQuadRes 997331 (-6) :=
    isQuadRes_of_mul_sq_coprime (p := 17) (by decide) (by
      simpa [show (17 : ℤ) ^ 2 * (-6) = (-2 * 3 * 17) * 17 by ring] using
        isQuadRes_mul (h21 (-2 * 3 * 17) (by decide)) h17)
  have hm14 : IsQuadRes 997331 (-14) :=
    isQuadRes_of_mul_sq_coprime (p := 51) (by decide) (by
      simpa [show (51 : ℤ) ^ 2 * (-14) = (-2 * 3 * 17) * (3 * 7 * 17) by ring] using
        isQuadRes_mul (h21 (-2 * 3 * 17) (by decide)) h3_7_17)
  have hm53 : IsQuadRes 997331 (-53) :=
    isQuadRes_of_mul_sq_coprime (p := 17) (by decide) (by
      simpa [show (17 : ℤ) ^ 2 * (-53) = (-17 * 53) * 17 by ring] using
        isQuadRes_mul (h21 (-17 * 53) (by decide)) h17)
  have h79 : IsQuadRes 997331 79 :=
    isQuadRes_of_mul_sq_coprime (p := 13) (by decide) (by
      simpa [show (13 : ℤ) ^ 2 * 79 = (13 * 79) * 13 by ring] using
        isQuadRes_mul h1027 (h21 13 (by decide)))
  have hm83 : IsQuadRes 997331 (-83) :=
    isQuadRes_of_mul_sq_coprime (p := 17) (by decide) (by
      simpa [show (17 : ℤ) ^ 2 * (-83) = (-17 * 83) * 17 by ring] using
        isQuadRes_mul (h21 (-17 * 83) (by decide)) h17)
  have hm310 : IsQuadRes 997331 (-310) :=
    isQuadRes_of_mul_sq_coprime (p := 7) (by decide) (by
      simpa [show (7 : ℤ) ^ 2 * (-310) = (5 * 7 * 31) * (-14) by ring] using
        isQuadRes_mul h1085 hm14)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hm6
  · exact h21 13 (by decide)
  · exact hm14
  · exact h17
  · exact h21 37 (by decide)
  · exact hm53
  · simpa using h21 (-5 * 11) (by decide)
  · exact h79
  · exact hm83
  · simpa using h21 (-2 * 59) (by decide)
  · exact hm310
  · simpa using h21 (2 * 5 * 67) (by decide)

/-! ### Gauss's eight direct decompositions and all 15 residues (`main.tex:1320-1350`) -/

private theorem isQuadRes_of_decomp {M A B x y : ℤ} (hcop : IsCoprime y M)
    (heq : M = A * x ^ 2 + B * y ^ 2) : IsQuadRes M (-(A * B)) := by
  have hmod : (A * x) ^ 2 ≡ -(A * B) * y ^ 2 [ZMOD M] :=
    Int.modEq_iff_dvd.mpr ⟨-A, by rw [heq]; ring⟩
  exact isQuadRes_of_mul_sq_coprime hcop
    (by rw [mul_comm]; exact isQuadRes_iff.mpr ⟨A * x, hmod⟩)

/-- Gauss's eight direct decompositions of `997331` (`main.tex:1324-1340`, with sign corrections on
lines 1331 and 1337). -/
theorem ex2_gauss_decomps :
    (997331 : ℤ) = 1 * 999 ^ 2 + (-2 * 5 * 67) * 1 ^ 2 ∧
      (997331 : ℤ) = 1 * 994 ^ 2 + (5 * 11) * 13 ^ 2 ∧
      (997331 : ℤ) = 2 * 706 ^ 2 + (3 * 17) * 3 ^ 2 ∧
      (997331 : ℤ) = 3 * 575 ^ 2 + (11 * 31) * 4 ^ 2 ∧
      (997331 : ℤ) = 3 * 577 ^ 2 + (-7 * 13) * 4 ^ 2 ∧
      (997331 : ℤ) = 3 * 578 ^ 2 + (-7 * 19 * 37) * 1 ^ 2 ∧
      (997331 : ℤ) = 11 * 299 ^ 2 + (2 * 3 * 5 * 29) * 4 ^ 2 ∧
      (997331 : ℤ) = 11 * 301 ^ 2 + 5 * 12 ^ 2 := by
  norm_num

/-- Statement-refinement witnesses for `main.tex:1331` and `1337`: the printed `-` signs fail to
equal `997331`. -/
theorem ex2_gauss_decomps_sign_correction :
    3 * 575 ^ 2 - 11 * 31 * 4 ^ 2 ≠ (997331 : ℤ) ∧
      11 * 299 ^ 2 - 2 * 3 * 5 * 29 * 4 ^ 2 ≠ (997331 : ℤ) := by
  norm_num

/-- All eight quadratic residues read off from `ex2_gauss_decomps` (`main.tex:1324-1340`). -/
theorem ex2_gauss_decomps_quadRes :
    ∀ r ∈ [2 * 5 * 67, -5 * 11, -2 * 3 * 17, -3 * 11 * 31, 3 * 7 * 13, 3 * 7 * 19 * 37,
        -11 * 2 * 3 * 5 * 29, -11 * 5],
      IsQuadRes 997331 r := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := ex2_gauss_decomps
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [show -(1 * (-2 * 5 * 67)) = (2 * 5 * 67 : ℤ) by ring] using
      isQuadRes_of_decomp (by decide : IsCoprime (1 : ℤ) 997331) d1
  · simpa [show -(1 * (5 * 11)) = (-5 * 11 : ℤ) by ring] using
      isQuadRes_of_decomp (by decide : IsCoprime (13 : ℤ) 997331) d2
  · simpa [show -(2 * (3 * 17)) = (-2 * 3 * 17 : ℤ) by ring] using
      isQuadRes_of_decomp (by decide : IsCoprime (3 : ℤ) 997331) d3
  · simpa [show -(3 * (11 * 31)) = (-3 * 11 * 31 : ℤ) by ring] using
      isQuadRes_of_decomp (by decide : IsCoprime (4 : ℤ) 997331) d4
  · simpa [show -(3 * (-7 * 13)) = (3 * 7 * 13 : ℤ) by ring] using
      isQuadRes_of_decomp (by decide : IsCoprime (4 : ℤ) 997331) d5
  · simpa [show -(3 * (-7 * 19 * 37)) = (3 * 7 * 19 * 37 : ℤ) by ring] using
      isQuadRes_of_decomp (by decide : IsCoprime (1 : ℤ) 997331) d6
  · simpa [show -(11 * (2 * 3 * 5 * 29)) = (-11 * 2 * 3 * 5 * 29 : ℤ) by ring] using
      isQuadRes_of_decomp (by decide : IsCoprime (4 : ℤ) 997331) d7
  · simpa [show -(11 * 5) = (-11 * 5 : ℤ) by ring] using
      isQuadRes_of_decomp (by decide : IsCoprime (12 : ℤ) 997331) d8

/-- All fifteen quadratic residues modulo `997331` used to filter primes `< 998`
(`main.tex:1350`). -/
def ex2FifteenResidues : List ℤ :=
  [-6, 13, -14, 17, 19, -29, 37, -53, -55, 79, -83, -102, -118, -310, 670]

/-- Definitional formula for `ex2FifteenResidues`. -/
theorem ex2FifteenResidues_def :
    ex2FifteenResidues =
      [-6, 13, -14, 17, 19, -29, 37, -53, -55, 79, -83, -102, -118, -310, 670] := by
  rfl

/-- All 15 entries of `ex2FifteenResidues` are quadratic residues modulo `997331`. -/
theorem ex2_fifteen_residues_isQuadRes :
    ∀ r ∈ ex2FifteenResidues, IsQuadRes 997331 r := by
  have hd := ex2_gauss_decomps_quadRes
  have hm102 : IsQuadRes 997331 (-102) := by
    rw [show (-102 : ℤ) = -2 * 3 * 17 by norm_num]
    exact hd (-2 * 3 * 17) (by decide)
  have h3_7_13 := hd (3 * 7 * 13) (by decide)
  have h3_7_19_37 := hd (3 * 7 * 19 * 37) (by decide)
  have hm11_2_3_5_29 := hd (-11 * 2 * 3 * 5 * 29) (by decide)
  have hm11_5 := hd (-11 * 5) (by decide)
  have h22 := ex22_quadRes
  have h13 : IsQuadRes 997331 13 := h22 13 (by decide)
  have h37 : IsQuadRes 997331 37 := h22 37 (by decide)
  have hm6 : IsQuadRes 997331 (-6) := h22 (-6) (by decide)
  have h13_19_37 : IsQuadRes 997331 (13 * 19 * 37) :=
    isQuadRes_of_mul_sq_coprime (p := 21) (by decide) (by
      simpa [show (21 : ℤ) ^ 2 * (13 * 19 * 37) = (3 * 7 * 13) * (3 * 7 * 19 * 37) by ring] using
        isQuadRes_mul h3_7_13 h3_7_19_37)
  have h19 : IsQuadRes 997331 19 :=
    isQuadRes_of_mul_sq_coprime (p := 481) (by decide) (by
      simpa [show (481 : ℤ) ^ 2 * 19 = (13 * 19 * 37) * (13 * 37) by ring] using
        isQuadRes_mul h13_19_37 (isQuadRes_mul h13 h37))
  have h6_29 : IsQuadRes 997331 (6 * 29) :=
    isQuadRes_of_mul_sq_coprime (p := 55) (by decide) (by
      simpa [show (55 : ℤ) ^ 2 * (6 * 29) = (-11 * 2 * 3 * 5 * 29) * (-11 * 5) by ring] using
        isQuadRes_mul hm11_2_3_5_29 hm11_5)
  have hm29 : IsQuadRes 997331 (-29) :=
    isQuadRes_of_mul_sq_coprime (p := 6) (by decide) (by
      simpa [show (6 : ℤ) ^ 2 * (-29) = (6 * 29) * (-6) by ring] using
        isQuadRes_mul h6_29 hm6)
  intro r hr
  rw [ex2FifteenResidues_def] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
  · exact hm6
  · exact h13
  · exact h22 (-14) (by decide)
  · exact h22 17 (by decide)
  · exact h19
  · exact hm29
  · exact h37
  · exact h22 (-53) (by decide)
  · exact h22 (-55) (by decide)
  · exact h22 79 (by decide)
  · exact h22 (-83) (by decide)
  · exact hm102
  · exact h22 (-118) (by decide)
  · exact h22 (-310) (by decide)
  · exact h22 670 (by decide)

/-! ### Exclusion sieve for primes `< 998` and factorization of `997331` (`main.tex:1352-1355`) -/

private theorem not_isQuadRes_of_jacobiSym_eq_neg_one {p : ℕ} (hp : p.Prime) {a : ℤ}
    (hj : jacobiSym a p = -1) : ¬ IsQuadRes (p : ℤ) a := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at hj
  intro hq
  have ha : ¬ (p : ℤ) ∣ a := fun hd ↦ by
    have h0 : legendreSym p a = 0 :=
      (legendreSym.eq_zero_iff p a).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr hd)
    omega
  rw [(isQuadRes_prime_iff_legendreSym ha).mp hq] at hj
  omega

private theorem not_isQuadRes_of_range {q : ℕ} (hq : 0 < q) (a : ℤ)
    (h : ∀ x ∈ List.range q, (x : ℤ) ^ 2 % q ≠ a % q) : ¬ IsQuadRes (q : ℤ) a := by
  intro hq'
  obtain ⟨x, hx⟩ := isQuadRes_iff.mp hq'
  have h0 : 0 ≤ x % q := Int.emod_nonneg _ (by omega)
  have hlt : x % q < q := Int.emod_lt_of_pos _ (by omega)
  have hmem : (x % q).toNat ∈ List.range q := List.mem_range.mpr (by omega)
  have hcast : ((x % q).toNat : ℤ) = x % q := Int.toNat_of_nonneg h0
  refine h (x % q).toNat hmem ?_
  rw [hcast]
  calc (x % q) ^ 2 % q = x ^ 2 % q := by simp [sq, Int.mul_emod]
    _ = a % q := hx

private theorem legendreSym_three_mod24 {p r : ℕ} (hr : p % 24 = r) :
    legendreSym 3 (p : ℤ) = legendreSym 3 (r : ℤ) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [legendreSym.mod 3 p, legendreSym.mod 3 r]
  congr 1
  simp only [Nat.cast_ofNat]
  omega

private theorem mod24_of_isQuadRes_neg6 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (h6 : IsQuadRes (p : ℤ) (-6)) :
    p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3_prime : Nat.Prime 3 := by decide
  have hnd2 : ¬ (p : ℤ) ∣ -2 := fun hd ↦ hp2 ((Nat.dvd_prime Nat.prime_two).mp
    (Int.natCast_dvd.mp (by simpa using hd.neg_right)) |>.resolve_left hp.ne_one)
  have hnd3 : ¬ (p : ℤ) ∣ 3 := fun hd ↦ hp3 ((Nat.dvd_prime hp3_prime).mp
    (Int.natCast_dvd.mp hd) |>.resolve_left hp.ne_one)
  have hm2_nz : ((-2 : ℤ) : ZMod p) ≠ 0 :=
    fun h ↦ hnd2 ((ZMod.intCast_zmod_eq_zero_iff_dvd (-2) p).mp h)
  have h3_nz : ((3 : ℤ) : ZMod p) ≠ 0 :=
    fun h ↦ hnd3 ((ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp h)
  have hnd6 : ¬ (p : ℤ) ∣ -6 := fun hd ↦ by
    rw [show (-6 : ℤ) = (-2) * 3 by norm_num] at hd
    exact (Int.Prime.dvd_mul' hp hd).elim hnd2 hnd3
  have hleg6 : legendreSym p (-6) = 1 := (isQuadRes_prime_iff_legendreSym hnd6).mp h6
  rw [show (-6 : ℤ) = (-2) * 3 by norm_num, legendreSym.mul] at hleg6
  have h2_eq : legendreSym p (-2) = legendreSym p 3 := by
    rcases legendreSym.eq_one_or_neg_one p hm2_nz with h1 | h1 <;>
      rcases legendreSym.eq_one_or_neg_one p h3_nz with h2 | h2 <;> simp_all
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
  have hp_n3 : p % 3 ≠ 0 := fun h0 ↦ hp3 ((Nat.dvd_prime hp).mp
    (Nat.dvd_of_mod_eq_zero h0) |>.resolve_left (by decide)).symm
  have hn2_iff : legendreSym p (-2) = 1 ↔ p % 8 = 1 ∨ p % 8 = 3 := by
    rw [← ZMod.exists_sq_eq_neg_two_iff hp2, legendreSym.eq_one_iff p hm2_nz]
    push_cast; rfl
  have h24 : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨
      p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by omega
  have : Fact (Nat.Prime 3) := ⟨hp3_prime⟩
  rcases h24 with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exfalso
    have h8 : ¬ (p % 8 = 1 ∨ p % 8 = 3) := by omega
    have hl2 : legendreSym p (-2) = -1 :=
      (legendreSym.eq_one_or_neg_one p hm2_nz).resolve_left (fun h1 ↦ h8 (hn2_iff.mp h1))
    have hl3 : legendreSym p ((3 : ℕ) : ℤ) = 1 := by
      rw [← legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) (by omega)
        (by decide), legendreSym_three_mod24 h]; norm_num
    simp only [Nat.cast_ofNat] at hl3; rw [hl2, hl3] at h2_eq; omega
  · exfalso
    have h8 : p % 8 = 1 ∨ p % 8 = 3 := by omega
    have hl2 : legendreSym p (-2) = 1 := hn2_iff.mpr h8
    have hl3 : legendreSym p ((3 : ℕ) : ℤ) = -1 := by
      rw [← legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) (by omega)
        (by decide), legendreSym_three_mod24 h]; norm_num
    simp only [Nat.cast_ofNat] at hl3; rw [hl2, hl3] at h2_eq; omega
  · exfalso
    have h8 : p % 8 = 1 ∨ p % 8 = 3 := by omega
    have hl2 : legendreSym p (-2) = 1 := hn2_iff.mpr h8
    have hl3 : legendreSym p ((3 : ℕ) : ℤ) = -1 := by
      rw [legendreSym.quadratic_reciprocity_three_mod_four (p := 3) (q := p) (by decide)
        (by omega), legendreSym_three_mod24 h]; norm_num
    simp only [Nat.cast_ofNat] at hl3; rw [hl2, hl3] at h2_eq; omega
  · exfalso
    have h8 : ¬ (p % 8 = 1 ∨ p % 8 = 3) := by omega
    have hl2 : legendreSym p (-2) = -1 :=
      (legendreSym.eq_one_or_neg_one p hm2_nz).resolve_left (fun h1 ↦ h8 (hn2_iff.mp h1))
    have hl3 : legendreSym p ((3 : ℕ) : ℤ) = 1 := by
      rw [legendreSym.quadratic_reciprocity_three_mod_four (p := 3) (q := p) (by decide)
        (by omega), legendreSym_three_mod24 h]; norm_num
    simp only [Nat.cast_ofNat] at hl3; rw [hl2, hl3] at h2_eq; omega

private theorem mod_qr_of_one_mod_four {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime)
    (hq4 : q % 4 = 1) (hpq : p ≠ q) (hqr : IsQuadRes (p : ℤ) q) :
    ∃ x ∈ List.range q, x ^ 2 % q = p % q := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hnd : ¬ (p : ℤ) ∣ q := fun hd ↦ hpq ((Nat.dvd_prime hq).mp
    (Int.natCast_dvd.mp hd) |>.resolve_left hp.ne_one)
  have hl1 : legendreSym p q = 1 := (isQuadRes_prime_iff_legendreSym hnd).mp hqr
  rw [legendreSym.quadratic_reciprocity_one_mod_four (p := q) (q := p) hq4 hp2] at hl1
  have hpz : (p : ZMod q) ≠ 0 := fun h ↦ hpq.symm ((Nat.dvd_prime hp).mp
    ((ZMod.natCast_eq_zero_iff p q).mp h) |>.resolve_left hq.ne_one)
  obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff' q hpz).mp hl1
  refine ⟨r.val, List.mem_range.mpr (ZMod.val_lt r), ?_⟩
  have heq : ((r.val ^ 2 : ℕ) : ZMod q) = (p : ZMod q) := by
    push_cast; rw [ZMod.natCast_zmod_val, sq, ← hr]
  exact (ZMod.natCast_eq_natCast_iff _ _ q).mp heq

private theorem mod13_qr_mem {n : ℕ} (h : ∃ x ∈ List.range 13, x ^ 2 % 13 = n % 13) :
    n % 13 ∈ ([0, 1, 3, 4, 9, 10, 12] : List ℕ) := by
  have key : ∀ m ∈ List.range 13, (∃ x ∈ List.range 13, x ^ 2 % 13 = m) →
      m ∈ ([0, 1, 3, 4, 9, 10, 12] : List ℕ) := by decide
  exact key (n % 13) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) h

private theorem mod17_qr_mem {n : ℕ} (h : ∃ x ∈ List.range 17, x ^ 2 % 17 = n % 17) :
    n % 17 ∈ ([0, 1, 2, 4, 8, 9, 13, 15, 16] : List ℕ) := by
  have key : ∀ m ∈ List.range 17, (∃ x ∈ List.range 17, x ^ 2 % 17 = m) →
      m ∈ ([0, 1, 2, 4, 8, 9, 13, 15, 16] : List ℕ) := by decide
  exact key (n % 17) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) h

private theorem mod37_qr_mem {n : ℕ} (h : ∃ x ∈ List.range 37, x ^ 2 % 37 = n % 37) :
    n % 37 ∈ ([0, 1, 3, 4, 7, 9, 10, 11, 12, 16, 21, 25, 26, 27,
      28, 30, 33, 34, 36] : List ℕ) := by
  have key : ∀ m ∈ List.range 37, (∃ x ∈ List.range 37, x ^ 2 % 37 = m) →
      m ∈ ([0, 1, 3, 4, 7, 9, 10, 11, 12, 16, 21, 25, 26, 27,
        28, 30, 33, 34, 36] : List ℕ) := by decide
  exact key (n % 37) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) h

private theorem ex2_sieve_cands_list :
    ∀ k ∈ List.range 42, ∀ r ∈ ([1, 5, 7, 11] : List ℕ),
      let n := 24 * k + r
      n < 998 →
      n % 13 ∈ ([0, 1, 3, 4, 9, 10, 12] : List ℕ) →
      n % 17 ∈ ([0, 1, 2, 4, 8, 9, 13, 15, 16] : List ℕ) →
      n % 37 ∈ ([0, 1, 3, 4, 7, 9, 10, 11, 12, 16, 21, 25, 26, 27,
        28, 30, 33, 34, 36] : List ℕ) →
      n ∈ ([1, 25, 49, 53, 77, 101, 121, 127, 155, 169, 221, 247, 289, 361, 391,
        433, 443, 485, 491, 511, 529, 559, 625, 659, 731, 803, 841, 937, 961, 965, 971] :
          List ℕ) := by
  decide

private theorem ex2_sieve_composites :
    ∀ n ∈ ([25, 49, 77, 121, 155, 169, 221, 247, 289, 361, 391, 485, 511, 529,
        559, 625, 731, 803, 841, 961, 965] : List ℕ),
      ∃ d ∈ List.range 32, 2 ≤ d ∧ d ∣ n ∧ d < n := by
  decide

/-- Statement-refinement witness for `main.tex:1353`: `p = 2` makes every entry of
`ex2FifteenResidues` a quadratic residue modulo `2`, yet `2 ∤ 997331`. -/
theorem ex2_two_satisfies_fifteen_residues :
    (∀ r ∈ ex2FifteenResidues, IsQuadRes 2 r) ∧ ¬ (2 ∣ 997331) := by
  refine ⟨fun r _ ↦ ?_, by decide⟩
  rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact isQuadRes_iff.mpr ⟨0, Int.modEq_iff_dvd.mpr ⟨k, by ring⟩⟩
  · exact isQuadRes_iff.mpr ⟨1, Int.modEq_iff_dvd.mpr ⟨k, by ring⟩⟩

/-- Unique isolation of `127` (`main.tex:1352-1353`): among all odd primes `p < 998`, `p = 127`
is the unique prime for which all 15 entries of `ex2FifteenResidues` are quadratic residues mod `p`.
Moreover, `127` satisfies all 15 residues, while `p = 2` does not divide `997331`. -/
theorem ex2_unique_odd_prime_lt_998 :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p < 998 →
      (∀ r ∈ ex2FifteenResidues, IsQuadRes (p : ℤ) r) → p = 127) ∧
      (∀ r ∈ ex2FifteenResidues, IsQuadRes 127 r) ∧
      ¬ (2 ∣ 997331) := by
  refine ⟨?_, ?_, by decide⟩
  · intro p hp hp2 hlt hres
    have h17_3 : ¬ IsQuadRes (3 : ℤ) 17 := not_isQuadRes_of_range (by decide) 17 (by decide)
    have hp3 : p ≠ 3 := fun h ↦ h17_3 (by simpa [h] using hres 17 (by decide))
    have hm6_13 : ¬ IsQuadRes (13 : ℤ) (-6) := not_isQuadRes_of_range (by decide) (-6) (by decide)
    have hp13 : p ≠ 13 := fun h ↦ hm6_13 (by simpa [h] using hres (-6) (by decide))
    have hm6_17 : ¬ IsQuadRes (17 : ℤ) (-6) := not_isQuadRes_of_range (by decide) (-6) (by decide)
    have hp17 : p ≠ 17 := fun h ↦ hm6_17 (by simpa [h] using hres (-6) (by decide))
    have hm6_37 : ¬ IsQuadRes (37 : ℤ) (-6) := not_isQuadRes_of_range (by decide) (-6) (by decide)
    have hp37 : p ≠ 37 := fun h ↦ hm6_37 (by simpa [h] using hres (-6) (by decide))
    have h24 := mod24_of_isQuadRes_neg6 hp hp2 hp3 (hres (-6) (by decide))
    have h13 := mod13_qr_mem
      (mod_qr_of_one_mod_four hp hp2 (by decide) (by decide) hp13 (hres 13 (by decide)))
    have h17 := mod17_qr_mem
      (mod_qr_of_one_mod_four hp hp2 (by decide) (by decide) hp17 (hres 17 (by decide)))
    have h37 := mod37_qr_mem
      (mod_qr_of_one_mod_four hp hp2 (by decide) (by decide) hp37 (hres 37 (by decide)))
    have hcand := ex2_sieve_cands_list (p / 24) (List.mem_range.mpr (by omega)) (p % 24)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact h24)
      (by omega)
      (by simpa [show 24 * (p / 24) + p % 24 = p by omega] using h13)
      (by simpa [show 24 * (p / 24) + p % 24 = p by omega] using h17)
      (by simpa [show 24 * (p / 24) + p % 24 = p by omega] using h37)
    rw [show 24 * (p / 24) + p % 24 = p by omega] at hcand
    have hnonprime : p ∉ ([25, 49, 77, 121, 155, 169, 221, 247, 289, 361, 391, 485, 511, 529,
        559, 625, 731, 803, 841, 961, 965] : List ℕ) := fun hc ↦ by
      obtain ⟨d, _, hd2, hdn, hdlt⟩ := ex2_sieve_composites p hc
      exact (hp.eq_one_or_self_of_dvd d hdn).elim (by omega) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcand hnonprime
    rcases hcand with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
    · exact (hp.ne_one rfl).elim
    all_goals try (exfalso; apply hnonprime; decide)
    · exact (not_isQuadRes_of_jacobiSym_eq_neg_one hp (by norm_num) (hres (-14) (by decide))).elim
    · exact (not_isQuadRes_of_jacobiSym_eq_neg_one hp (by norm_num) (hres (-53) (by decide))).elim
    · rfl
    · exact (not_isQuadRes_of_jacobiSym_eq_neg_one hp (by norm_num) (hres (-14) (by decide))).elim
    · exact (not_isQuadRes_of_jacobiSym_eq_neg_one hp (by norm_num) (hres (-14) (by decide))).elim
    · exact (not_isQuadRes_of_jacobiSym_eq_neg_one hp (by norm_num) (hres (-14) (by decide))).elim
    · exact (not_isQuadRes_of_jacobiSym_eq_neg_one hp (by norm_num) (hres (-14) (by decide))).elim
    · exact (not_isQuadRes_of_jacobiSym_eq_neg_one hp (by norm_num) (hres (-14) (by decide))).elim
    · exact (not_isQuadRes_of_jacobiSym_eq_neg_one hp (by norm_num) (hres (-53) (by decide))).elim
  · have hc127 : ∀ r ∈ ex2FifteenResidues, ∃ x ∈ List.range 127,
        (x : ℤ) ^ 2 % 127 = r % 127 := by decide
    intro r hr
    obtain ⟨x, _, hx⟩ := hc127 r hr
    exact isQuadRes_iff.mpr ⟨(x : ℤ), Int.modEq_iff_dvd.mpr (by omega)⟩

/-- Prime factorization of `997331` (`main.tex:1355`): `127` and `7853` are prime, `127` is the
unique prime divisor of `997331` below `998`, and `997331 = 127 * 7853`. -/
theorem ex2_factorization_997331 :
    Nat.Prime 127 ∧ Nat.Prime 7853 ∧ (997331 : ℕ) = 127 * 7853 ∧
      (∀ p : ℕ, p.Prime → p ∣ 997331 → p < 998 → p = 127) := by
  have hp127 : Nat.Prime 127 := by norm_num
  have hp7853 : Nat.Prime 7853 := by norm_num
  refine ⟨hp127, hp7853, by norm_num, fun p hp hd hlt ↦ ?_⟩
  have hp2 : p ≠ 2 := fun h ↦ ex2_unique_odd_prime_lt_998.2.2 (h ▸ hd)
  exact ex2_unique_odd_prime_lt_998.1 p hp hp2 hlt fun r hr ↦
    isQuadRes_of_dvd (Int.natCast_dvd_natCast.mpr hd) (ex2_fifteen_residues_isQuadRes r hr)

end Papers.arxiv_2103_17036
