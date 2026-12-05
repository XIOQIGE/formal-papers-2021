module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bohra, A. Satyanarayana Reddy,
   "Permanents of $3\times3$ Invertible Matrices Modulo $n$", arXiv:2105.03602 (v1),
   https://arxiv.org/abs/2105.03602. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03602.PrimeCount
public import Papers.arxiv_2105_03602.RangeAndLifting
public import Papers.arxiv_2105_03602.SubpermClassOneOne
import Mathlib.Tactic.NormNum

/-!
# Worked Examples, Numerical Tables, and Errata Verification

This module formalizes all worked examples, numerical evaluations, and counterexamples in Sections 3
and 4 of Ayush Bohra and A. Satyanarayana Reddy, *Permanents of $3 \times 3$ Invertible Matrices
Modulo $n$* (`arXiv:2105.03602v1`).

## Main declarations
- `Papers.arxiv_2105_03602.exampleSec3Base`, `exampleSec3Lift3`, `exampleSec3Lift6` and
  `example_sec3_base_mem`, `example_sec3_lift3_mem`, `example_sec3_lift6_mem`,
  `example_sec3_fiber_card`: Section 3 example ($p = 3, k = 2$, fiber size $3^9 = 19683$, and
  explicit preimages in $G(9, 3)$ and $G(9, 6)$).
- `Papers.arxiv_2105_03602.permCount_three_zero`, `permCount_five_zero`, `permCount_seven_zero`,
  `permCount_eleven_zero`, `permCount_thirteen_zero`: Section 4 numerical values of $g(p, 0)$ for
  $p \in \{3, 5, 7, 11, 13\}$.
- `Papers.arxiv_2105_03602.example_sec4_seven_no_completion`: Section 4 non-solvable $p = 7$
  system with first two rows $(1, 1, 2)$ and $(1, 2, 1)$.
- `Papers.arxiv_2105_03602.table_g_n_0_ij_values`: all 36 entries of the Subsection 4.2 table
  giving $g(n, 0)$ and $g(n, 0, i, j)$ for $n \in \{3, 5, 7, 9, 11, 13\}$.
- `Papers.arxiv_2105_03602.erratum_table_row1_two_row2_two_nz_counterexample`: counterexample at
  $p = 3$ disproving the printed table expression $6p(p-1)^5 + 3p(p-1)^4$ in Section 4.

## Source correspondence
- `arXiv:2105.03602v1`, Section 3 (`sec:computation`), Example (`p = 3, k = 2`).
- `arXiv:2105.03602v1`, Section 4 (`sec:g(p,0)`), numerical items for $p \in \{3, 5, 7, 11, 13\}$
  and the $p = 7$ non-solvable matrix example.
- `arXiv:2105.03602v1`, Subsection 4.2 (`subsec:gpoij`), 36-entry table for
  $n \in \{3, 5, 7, 9, 11, 13\}$.

## Formalization Notes
- `erratum_table_row1_two_row2_two_nz_counterexample` witnesses at $p = 3$ that the Section 4
  table cell $6p(p-1)^5 + 3p(p-1)^4 = 720$ differs from the true stratum cardinality
  `|(row1_two_row2_two_nz 3)| = 1008 = 9p(p-1)^5 + 3p(p-1)^4`.
-/

public section

namespace Papers.arxiv_2105_03602

open Matrix

private lemma legendreSym_three_zero : legendreSym 3 (((3 : ℕ) : ℤ) - 3) = 0 := by
  have h : (((3 : ℕ) : ℤ) - 3) = 0 := by norm_num
  rw [h]
  decide

private lemma legendreSym_five_two :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    legendreSym 5 (((5 : ℕ) : ℤ) - 3) = -1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h : (((5 : ℕ) : ℤ) - 3) = 2 := by norm_num
  rw [h]
  decide

private lemma legendreSym_seven_four :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    legendreSym 7 (((7 : ℕ) : ℤ) - 3) = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h : (((7 : ℕ) : ℤ) - 3) = 4 := by norm_num
  rw [h]
  decide

private lemma legendreSym_eleven_eight :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    legendreSym 11 (((11 : ℕ) : ℤ) - 3) = -1 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h : (((11 : ℕ) : ℤ) - 3) = 8 := by norm_num
  rw [h]
  decide

private lemma legendreSym_thirteen_ten :
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    legendreSym 13 (((13 : ℕ) : ℤ) - 3) = 1 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h : (((13 : ℕ) : ℤ) - 3) = 10 := by norm_num
  rw [h]
  decide

/-! ### Section 3 Example (`p = 3, k = 2`) -/

private def exampleSec3BaseRaw : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  Matrix.of ![![1, 0, 0], ![2, 1, 2], ![1, 1, 1]]

private def exampleSec3Lift3Raw : Matrix (Fin 3) (Fin 3) (ZMod 9) :=
  Matrix.of ![![4, 0, 0], ![2, 1, 2], ![1, 1, 1]]

private def exampleSec3Lift3Inv : Matrix (Fin 3) (Fin 3) (ZMod 9) :=
  Matrix.of ![![7, 0, 0], ![0, 8, 2], ![2, 1, 8]]

private def exampleSec3Lift6Raw : Matrix (Fin 3) (Fin 3) (ZMod 9) :=
  Matrix.of ![![1, 3, 0], ![2, 1, 2], ![1, 1, 1]]

private def exampleSec3Lift6Inv : Matrix (Fin 3) (Fin 3) (ZMod 9) :=
  Matrix.of ![![1, 3, 3], ![0, 8, 2], ![8, 7, 5]]

private lemma exampleSec3BaseRaw_det : Matrix.det exampleSec3BaseRaw ≠ 0 := by
  rw [Matrix.det_fin_three]; decide

/-- Base matrix $\begin{pmatrix}1 & 0 & 0 \\ 2 & 1 & 2 \\ 1 & 1 & 1\end{pmatrix} \in G(3, 0)$
from the Section 3 example. -/
noncomputable def exampleSec3Base : Matrix.GeneralLinearGroup (Fin 3) (ZMod 3) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero exampleSec3BaseRaw exampleSec3BaseRaw_det

/-- Preimage $\begin{pmatrix}4 & 0 & 0 \\ 2 & 1 & 2 \\ 1 & 1 & 1\end{pmatrix} \in G(9, 3)$
from the Section 3 example. -/
def exampleSec3Lift3 : Matrix.GeneralLinearGroup (Fin 3) (ZMod 9) :=
  Units.mk exampleSec3Lift3Raw exampleSec3Lift3Inv (by decide) (by decide)

/-- Preimage $\begin{pmatrix}1 & 3 & 0 \\ 2 & 1 & 2 \\ 1 & 1 & 1\end{pmatrix} \in G(9, 6)$
from the Section 3 example. -/
def exampleSec3Lift6 : Matrix.GeneralLinearGroup (Fin 3) (ZMod 9) :=
  Units.mk exampleSec3Lift6Raw exampleSec3Lift6Inv (by decide) (by decide)

/-- Verification that `exampleSec3Base` belongs to $G(3, 0)$ ($\mathrm{perm} = 0 \pmod 3$). -/
theorem example_sec3_base_mem :
    Matrix.permanent (exampleSec3Base : Matrix (Fin 3) (Fin 3) (ZMod 3)) = 0 := by
  change Matrix.permanent exampleSec3BaseRaw = 0
  rw [perm_fin_three]
  decide

/-- Verification that `exampleSec3Lift3` belongs to $G(9, 3)$ and projects to `exampleSec3Base`
modulo $3$. -/
theorem example_sec3_lift3_mem :
    Matrix.permanent (exampleSec3Lift3 : Matrix (Fin 3) (Fin 3) (ZMod 9)) = 3 ∧
      (exampleSec3Lift3 : Matrix (Fin 3) (Fin 3) (ZMod 9)).map
        (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) =
        (exampleSec3Base : Matrix (Fin 3) (Fin 3) (ZMod 3)) := by
  refine ⟨?_, by decide⟩
  change Matrix.permanent exampleSec3Lift3Raw = 3
  rw [perm_fin_three]
  decide

/-- Verification that `exampleSec3Lift6` belongs to $G(9, 6)$ and projects to `exampleSec3Base`
modulo $3$. -/
theorem example_sec3_lift6_mem :
    Matrix.permanent (exampleSec3Lift6 : Matrix (Fin 3) (Fin 3) (ZMod 9)) = 6 ∧
      (exampleSec3Lift6 : Matrix (Fin 3) (Fin 3) (ZMod 9)).map
        (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) =
        (exampleSec3Base : Matrix (Fin 3) (Fin 3) (ZMod 3)) := by
  refine ⟨?_, by decide⟩
  change Matrix.permanent exampleSec3Lift6Raw = 6
  rw [perm_fin_three]
  decide

/-- Verification of the Section 3 fiber count $3^9 = 19683$ and $|G_9| = 3^9 g(3, 0)$ for
$p = 3, k = 2$. -/
theorem example_sec3_fiber_card :
    3 ^ (9 * (2 - 1)) = 19683 ∧
      (primeMultPermSet 3 2).card = 19683 * permCount 3 0 ∧
      permCount 9 0 = permCount 9 3 ∧
      permCount 9 0 = permCount 9 6 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · have h := card_primeMultPermSet_eq_lift 3 2
    simpa only [show 9 * (2 - 1) = 9 by norm_num, show 3 ^ 9 = 19683 by norm_num] using h
  · exact permCount_prime_pow_zero_eq_of_nat_dvd (p := 3) (k := 2) (x := 3) (by decide)
  · exact permCount_prime_pow_zero_eq_of_nat_dvd (p := 3) (k := 2) (x := 6) (by decide)

/-! ### Section 4 Numerical Values (`p = 3, 5, 7, 11, 13`) and `p = 7` Non-Solvable System -/

/-- Section 4 numerical check: $g(3, 0) = 3312$. -/
theorem permCount_three_zero : permCount 3 0 = 3312 := by
  rw [permCount_odd_prime_zero 3 (by decide), legendreSym_three_zero]
  norm_num

/-- Section 4 numerical check: $g(5, 0) = 288000$. -/
theorem permCount_five_zero : permCount 5 0 = 288000 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [permCount_odd_prime_zero 5 (by decide), legendreSym_five_two]
  norm_num

/-- Section 4 numerical check: $g(7, 0) = 4653936$. -/
theorem permCount_seven_zero : permCount 7 0 = 4653936 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [permCount_odd_prime_zero 7 (by decide), legendreSym_seven_four]
  norm_num

/-- Section 4 numerical check: $g(11, 0) = 192390000$. -/
theorem permCount_eleven_zero : permCount 11 0 = 192390000 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [permCount_odd_prime_zero 11 (by decide), legendreSym_eleven_eight]
  norm_num

/-- Section 4 numerical check: $g(13, 0) = 739964160$. -/
theorem permCount_thirteen_zero : permCount 13 0 = 739964160 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [permCount_odd_prime_zero 13 (by decide), legendreSym_thirteen_ten]
  norm_num

/-- Composite modulus example via Multiplicative Property (MP):
$g(15, 0) = g(3, 0) \cdot g(5, 0) = 3312 \cdot 288000 = 953856000$. -/
theorem permCount_fifteen_zero : permCount 15 0 = 953856000 := by
  calc permCount 15 0 = permCount (3 * 5) (0 : ℤ) := rfl
    _ = permCount 3 0 * permCount 5 0 := permCount_mul_of_coprime (a := 3) (b := 5) (by decide) 0
    _ = 953856000 := by rw [permCount_three_zero, permCount_five_zero]

/-- Section 4 non-solvable system modulo $7$: for the matrix
$A = \begin{pmatrix} 1 & 1 & 2 \\ 1 & 2 & 1 \\ x & y & z \end{pmatrix}$ over
$\mathbb{Z}/7\mathbb{Z}$, $\mathrm{perm}(A) = 5x + 3y + 3z$, $\det(A) = 4x + y + z$, and
$5 \cdot \mathrm{perm}(A) = \det(A)$, so no $(x, y, z) \in (\mathbb{Z}/7\mathbb{Z})^3$ yields an
invertible matrix with permanent $0 \pmod 7$. -/
theorem example_sec4_seven_no_completion (x y z : ZMod 7) :
    let A : Matrix (Fin 3) (Fin 3) (ZMod 7) := Matrix.of ![![1, 1, 2], ![1, 2, 1], ![x, y, z]]
    Matrix.permanent A = 5 * x + 3 * y + 3 * z ∧
      Matrix.det A = 4 * x + y + z ∧
      5 * Matrix.permanent A = Matrix.det A ∧
      ¬ (Matrix.permanent A = 0 ∧ IsUnit (Matrix.det A)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  dsimp only
  have hperm :
      Matrix.permanent (Matrix.of ![![1, 1, 2], ![1, 2, 1], ![x, y, z]] :
        Matrix (Fin 3) (Fin 3) (ZMod 7)) = 5 * x + 3 * y + 3 * z := by
    rw [perm_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hdet :
      Matrix.det (Matrix.of ![![1, 1, 2], ![1, 2, 1], ![x, y, z]] :
        Matrix (Fin 3) (Fin 3) (ZMod 7)) = 4 * x + y + z := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h7 : (7 : ZMod 7) = 0 := by decide +revert
    linear_combination -h7 * x
  have hrel : 5 * (5 * x + 3 * y + 3 * z) = 4 * x + y + z := by
    calc 5 * (5 * x + 3 * y + 3 * z) = (21 : ZMod 7) * x + (14 : ZMod 7) * y +
          (14 : ZMod 7) * z + (4 * x + y + z) := by ring
      _ = 4 * x + y + z := by
        have h21 : (21 : ZMod 7) = 0 := by decide +revert
        have h14 : (14 : ZMod 7) = 0 := by decide +revert
        rw [h21, h14]
        ring
  refine ⟨hperm, hdet, ?_, ?_⟩
  · rw [hperm, hdet]
    exact hrel
  · rintro ⟨hp0, hdu⟩
    rw [hperm] at hp0
    rw [hdet, ← hrel, hp0, mul_zero] at hdu
    exact not_isUnit_zero hdu

/-! ### Subsection 4.2 Table (`n = 3, 5, 7, 9, 11, 13`) -/

private lemma subPermClassCount_nine_zero (i j : Fin 3) :
    subPermClassCount 3 2 0 i j = 3 ^ 8 * subPermClassCount 3 1 0 i j := by
  have h := subPermClassCount_prime_pow_zero 3 2 i j
  simpa only [show 8 * (2 - 1) = 8 by norm_num] using h

/-- Verification of all 36 numerical entries in the Subsection 4.2 table for
$n \in \{3, 5, 7, 9, 11, 13\}$, giving $g(n, 0)$ and $g(n, 0, i, j)$ for
$(i, j) \in \{(1, 1), (1, 2), (1, 3), (2, 1), (2, 2)\}$ (indexed as `(0, 0)`, `(0, 1)`, `(0, 2)`,
`(1, 0)`, `(1, 1)` in Lean). -/
theorem table_g_n_0_ij_values :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    (permCount 3 0 = 3312 ∧
      subPermClassCount 3 1 0 0 0 = 2208 ∧
      subPermClassCount 3 1 0 0 1 = 576 ∧
      subPermClassCount 3 1 0 0 2 = 96 ∧
      subPermClassCount 3 1 0 1 0 = 384 ∧
      subPermClassCount 3 1 0 1 1 = 48) ∧
    (permCount 5 0 = 288000 ∧
      subPermClassCount 5 1 0 0 0 = 225280 ∧
      subPermClassCount 5 1 0 0 1 = 38400 ∧
      subPermClassCount 5 1 0 0 2 = 5120 ∧
      subPermClassCount 5 1 0 1 0 = 17920 ∧
      subPermClassCount 5 1 0 1 1 = 1280) ∧
    (permCount 7 0 = 4653936 ∧
      subPermClassCount 7 1 0 0 0 = 3900960 ∧
      subPermClassCount 7 1 0 0 1 = 508032 ∧
      subPermClassCount 7 1 0 0 2 = 54432 ∧
      subPermClassCount 7 1 0 1 0 = 181440 ∧
      subPermClassCount 7 1 0 1 1 = 9072) ∧
    (permCount 9 0 = 21730032 ∧
      subPermClassCount 3 2 0 0 0 = 14486688 ∧
      subPermClassCount 3 2 0 0 1 = 3779136 ∧
      subPermClassCount 3 2 0 0 2 = 629856 ∧
      subPermClassCount 3 2 0 1 0 = 2519424 ∧
      subPermClassCount 3 2 0 1 1 = 314928) ∧
    (permCount 11 0 = 192390000 ∧
      subPermClassCount 11 1 0 0 0 = 173140000 ∧
      subPermClassCount 11 1 0 0 1 = 14520000 ∧
      subPermClassCount 11 1 0 0 2 = 1100000 ∧
      subPermClassCount 11 1 0 1 0 = 3520000 ∧
      subPermClassCount 11 1 0 1 1 = 110000) ∧
    (permCount 13 0 = 739964160 ∧
      subPermClassCount 13 1 0 0 0 = 677154816 ∧
      subPermClassCount 13 1 0 0 1 = 49061376 ∧
      subPermClassCount 13 1 0 0 2 = 3234816 ∧
      subPermClassCount 13 1 0 1 0 = 10243584 ∧
      subPermClassCount 13 1 0 1 1 = 269568) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h3_11 : subPermClassCount 3 1 0 1 1 = 48 := by
    rw [subPermClassCount_prime_one_one 3 (by decide)]; norm_num
  have h3_10 : subPermClassCount 3 1 0 1 0 = 384 := by
    rw [subPermClassCount_prime_one_zero 3 (by decide), h3_11]
  have h3_02 : subPermClassCount 3 1 0 0 2 = 96 := by
    rw [subPermClassCount_prime_zero_two 3 (by decide), h3_11]
  have h3_01 : subPermClassCount 3 1 0 0 1 = 576 := by
    rw [subPermClassCount_prime_zero_one 3 (by decide), h3_11]
  have h3_00 : subPermClassCount 3 1 0 0 0 = 2208 := by
    rw [subPermClassCount_prime_zero_zero 3 (by decide), legendreSym_three_zero, h3_11]; norm_num
  have h5_11 : subPermClassCount 5 1 0 1 1 = 1280 := by
    rw [subPermClassCount_prime_one_one 5 (by decide)]; norm_num
  have h5_10 : subPermClassCount 5 1 0 1 0 = 17920 := by
    rw [subPermClassCount_prime_one_zero 5 (by decide), h5_11]
  have h5_02 : subPermClassCount 5 1 0 0 2 = 5120 := by
    rw [subPermClassCount_prime_zero_two 5 (by decide), h5_11]
  have h5_01 : subPermClassCount 5 1 0 0 1 = 38400 := by
    rw [subPermClassCount_prime_zero_one 5 (by decide), h5_11]
  have h5_00 : subPermClassCount 5 1 0 0 0 = 225280 := by
    rw [subPermClassCount_prime_zero_zero 5 (by decide), legendreSym_five_two, h5_11]; norm_num
  have h7_11 : subPermClassCount 7 1 0 1 1 = 9072 := by
    rw [subPermClassCount_prime_one_one 7 (by decide)]; norm_num
  have h7_10 : subPermClassCount 7 1 0 1 0 = 181440 := by
    rw [subPermClassCount_prime_one_zero 7 (by decide), h7_11]
  have h7_02 : subPermClassCount 7 1 0 0 2 = 54432 := by
    rw [subPermClassCount_prime_zero_two 7 (by decide), h7_11]
  have h7_01 : subPermClassCount 7 1 0 0 1 = 508032 := by
    rw [subPermClassCount_prime_zero_one 7 (by decide), h7_11]
  have h7_00 : subPermClassCount 7 1 0 0 0 = 3900960 := by
    rw [subPermClassCount_prime_zero_zero 7 (by decide), legendreSym_seven_four, h7_11]; norm_num
  have h9_0 : permCount 9 0 = 21730032 := by
    calc permCount 9 0 = permCount (3 ^ 2) 0 := rfl
      _ = 3 ^ (8 * (2 - 1)) * permCount 3 0 := permCount_prime_pow_zero 3 2
      _ = 21730032 := by rw [permCount_three_zero]; norm_num
  have h11_11 : subPermClassCount 11 1 0 1 1 = 110000 := by
    rw [subPermClassCount_prime_one_one 11 (by decide)]; norm_num
  have h11_10 : subPermClassCount 11 1 0 1 0 = 3520000 := by
    rw [subPermClassCount_prime_one_zero 11 (by decide), h11_11]
  have h11_02 : subPermClassCount 11 1 0 0 2 = 1100000 := by
    rw [subPermClassCount_prime_zero_two 11 (by decide), h11_11]
  have h11_01 : subPermClassCount 11 1 0 0 1 = 14520000 := by
    rw [subPermClassCount_prime_zero_one 11 (by decide), h11_11]
  have h11_00 : subPermClassCount 11 1 0 0 0 = 173140000 := by
    rw [subPermClassCount_prime_zero_zero 11 (by decide), legendreSym_eleven_eight, h11_11]
    norm_num
  have h13_11 : subPermClassCount 13 1 0 1 1 = 269568 := by
    rw [subPermClassCount_prime_one_one 13 (by decide)]; norm_num
  have h13_10 : subPermClassCount 13 1 0 1 0 = 10243584 := by
    rw [subPermClassCount_prime_one_zero 13 (by decide), h13_11]
  have h13_02 : subPermClassCount 13 1 0 0 2 = 3234816 := by
    rw [subPermClassCount_prime_zero_two 13 (by decide), h13_11]
  have h13_01 : subPermClassCount 13 1 0 0 1 = 49061376 := by
    rw [subPermClassCount_prime_zero_one 13 (by decide), h13_11]
  have h13_00 : subPermClassCount 13 1 0 0 0 = 677154816 := by
    rw [subPermClassCount_prime_zero_zero 13 (by decide), legendreSym_thirteen_ten, h13_11]
    norm_num
  refine ⟨⟨permCount_three_zero, h3_00, h3_01, h3_02, h3_10, h3_11⟩,
    ⟨permCount_five_zero, h5_00, h5_01, h5_02, h5_10, h5_11⟩,
    ⟨permCount_seven_zero, h7_00, h7_01, h7_02, h7_10, h7_11⟩,
    ⟨h9_0, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨permCount_eleven_zero, h11_00, h11_01, h11_02, h11_10, h11_11⟩,
    ⟨permCount_thirteen_zero, h13_00, h13_01, h13_02, h13_10, h13_11⟩⟩
  · rw [subPermClassCount_nine_zero 0 0, h3_00]; norm_num
  · rw [subPermClassCount_nine_zero 0 1, h3_01]; norm_num
  · rw [subPermClassCount_nine_zero 0 2, h3_02]; norm_num
  · rw [subPermClassCount_nine_zero 1 0, h3_10]; norm_num
  · rw [subPermClassCount_nine_zero 1 1, h3_11]; norm_num

/-! ### Section 4 Table Counterexample (`p = 3`) -/

/-- Counterexample at $p = 3$ for the Section 4 table cell (row "Only one entry in 1st row is
zero", subcondition "Only one entry in 2nd row is zero"): the true stratum cardinality is
`|(row1_two_row2_two_nz 3)| = 1008 = 9p(p-1)^5 + 3p(p-1)^4`, whereas the printed expression
$6p(p-1)^5 + 3p(p-1)^4$ evaluates to `720`. -/
theorem erratum_table_row1_two_row2_two_nz_counterexample :
    (row1_two_row2_two_nz 3).card = 1008 ∧
      (row1_two_row2_two_nz 3).card ≠ 6 * 3 * (3 - 1) ^ 5 + 3 * 3 * (3 - 1) ^ 4 := by
  rw [card_row1_two_row2_two_nz 3 (by decide)]
  norm_num

end Papers.arxiv_2105_03602
