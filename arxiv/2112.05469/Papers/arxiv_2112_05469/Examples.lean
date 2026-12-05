module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haradhan Ghosh, Sanjit Bhowmick, Pramod Kumar Maurya, Satya Bagchi, "Linear complementary dual
code-based Multi-secret sharing scheme", arXiv:2112.05469 (v1), https://arxiv.org/abs/2112.05469.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_05469.Scheme

/-!
# Worked Examples of the LCD Code-Based Multi-Secret Sharing Scheme

This module formalizes Section 4 of Haradhan Ghosh, Sanjit Bhowmick, Pramod Kumar Maurya, and
Satya Bagchi, *"Linear complementary dual code-based Multi-secret sharing scheme"*
(`arXiv:2112.05469v1`, `main.tex`).

## Main declarations

* `Papers.arxiv_2112_05469.ex1G`, `Papers.arxiv_2112_05469.ex1H`,
  `Papers.arxiv_2112_05469.ex1Secret`, `Papers.arxiv_2112_05469.ex1L`,
  `Papers.arxiv_2112_05469.ex1LRepaired`,
  `Papers.arxiv_2112_05469.ex1_mul_transpose_eq_zero`,
  `Papers.arxiv_2112_05469.ex1_isUnit_stackMatrices`,
  `Papers.arxiv_2112_05469.ex1_isGen_isParCheck_isLCD`,
  `Papers.arxiv_2112_05469.ex1_dealer_shares`,
  `Papers.arxiv_2112_05469.ex1_paper_recovery_nonunique`,
  `Papers.arxiv_2112_05469.ex1_repaired_recovery_unique`: the `[8, 4]` LCD scheme over `ZMod 4`
  (`r = 0`), dealer shares, non-uniqueness of the paper's `P_1, P_3, P_4, P_9` recovery tuple (`4`
  solutions), and unique recovery after replacing `l_9` with `![1, 1, 2, 1]`.
* `Papers.arxiv_2112_05469.ex2G`, `Papers.arxiv_2112_05469.ex2H`,
  `Papers.arxiv_2112_05469.ex2Secret`, `Papers.arxiv_2112_05469.ex2L`,
  `Papers.arxiv_2112_05469.ex2_mul_transpose_eq_zero`,
  `Papers.arxiv_2112_05469.ex2_isUnit_stackMatrices`,
  `Papers.arxiv_2112_05469.ex2_isGen_isParCheck_isLCD`,
  `Papers.arxiv_2112_05469.ex2_dealer_shares`, `Papers.arxiv_2112_05469.ex2_p6_dual_typo`,
  `Papers.arxiv_2112_05469.ex2_recovery_first_rows_fail`,
  `Papers.arxiv_2112_05469.ex2_recovery_unique`: the `[8, 5]` LCD scheme over `ZMod 2` (`r = 1`),
  dealer shares, failure of the naive first-3-row truncation, and unique recovery via minor `σ₂`.
* `Papers.arxiv_2112_05469.ex3G`, `Papers.arxiv_2112_05469.ex3H`,
  `Papers.arxiv_2112_05469.ex3Secret`, `Papers.arxiv_2112_05469.ex3L`,
  `Papers.arxiv_2112_05469.ex3_mul_transpose_eq_zero`,
  `Papers.arxiv_2112_05469.ex3_isUnit_stackMatrices`,
  `Papers.arxiv_2112_05469.ex3_isGen_isParCheck_isLCD`,
  `Papers.arxiv_2112_05469.ex3_dealer_shares`,
  `Papers.arxiv_2112_05469.ex3_p12_codeword_typo`,
  `Papers.arxiv_2112_05469.ex3_p13_dual_typo`, `Papers.arxiv_2112_05469.ex3_recovery_unique`,
  `Papers.arxiv_2112_05469.ex3_displayed_matrix_typo`: the `[8, 4]` LCD scheme over `ZMod 2`
  (`r = 0`), dealer shares, and unique recovery for `P_1, P_5, P_{11}, P_{15}`.

## Source correspondence

* `main.tex` (`arXiv:2112.05469v1`):
  * Section 4, Example 1: `ex1G`, `ex1H`, `ex1Secret`, `ex1L`, `ex1LRepaired`,
    `ex1_mul_transpose_eq_zero`, `ex1_isUnit_stackMatrices`, `ex1_isGen_isParCheck_isLCD`,
    `ex1_dealer_shares`, `ex1_paper_recovery_nonunique`, `ex1_repaired_recovery_unique`.
  * Section 4, Example 2: `ex2G`, `ex2H`, `ex2Secret`, `ex2L`, `ex2_mul_transpose_eq_zero`,
    `ex2_isUnit_stackMatrices`, `ex2_isGen_isParCheck_isLCD`, `ex2_dealer_shares`,
    `ex2_p6_dual_typo`, `ex2_recovery_first_rows_fail`, `ex2_recovery_unique`.
  * Section 4, Example 3: `ex3G`, `ex3H`, `ex3Secret`, `ex3L`, `ex3_mul_transpose_eq_zero`,
    `ex3_isUnit_stackMatrices`, `ex3_isGen_isParCheck_isLCD`, `ex3_dealer_shares`,
    `ex3_p12_codeword_typo`, `ex3_p13_dual_typo`, `ex3_recovery_unique`,
    `ex3_displayed_matrix_typo`.

## Formalization Notes

* In `arXiv:2112.05469v1`, Section 4, Example 1 uses `l_9 = 1122`, whose shares
  `(P_1, P_3, P_4, P_9)` fail linear independence over `ZMod 4` (`2 • c_9 - 2 • c_3 = 0`) and
  yield a singular `8 × 8` system with `4` distinct solutions (`ex1_paper_recovery_nonunique`).
  Replacing `l_9` by `1121` restores unique recovery (`ex1_repaired_recovery_unique`).
* In Section 4, Example 2, `c_6` is printed with 9 digits (`110001000` for `11000100`),
  `c'_6` is printed as `01011110` instead of `01110110` (`ex2_p6_dual_typo`; recovery correctly
  uses `01110110`), and the participant index list for `c''_i` writes `1, 3, 4, 6, 7` instead of
  `1, 3, 4, 6, 9`.
* In Section 4, Example 3, `c_6` is printed with 9 digits (`101011010` for `10101101`),
  `c_{12}` is printed as `11010110` instead of `11010111` (flipping `x_{12}` from `1` to `0`,
  `ex3_p12_codeword_typo`), `c'_{13}` is printed as `10100110` instead of `10100111` (flipping
  `y_{13}` from `0` to `1`, `ex3_p13_dual_typo`), and the displayed matrices `H'` and `A` print rows
  `3` and `4` of `H` (`00010010` and `11010001`) instead of `c''_{11} = 00001110` and
  `c''_{15} = 11011111` (`ex3_displayed_matrix_typo`).
-/

@[expose] public section

namespace Papers.arxiv_2112_05469

open scoped Matrix

/-! ### Private matrix/share proof helpers -/

private lemma isUnit_of_mul_eq_one_comm {n : ℕ} {R : Type*} [CommRing R]
    {M N : Matrix (Fin n) (Fin n) R} (hMN : M * N = 1) (hNM : N * M = 1) : IsUnit M :=
  ⟨⟨M, N, hMN, hNM⟩, rfl⟩

private lemma not_isUnit_of_mulVec_ne_zero {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} {v : Fin n → R} (hv : v ≠ 0) (hMv : M *ᵥ v = 0) :
    ¬ IsUnit M := by
  rintro ⟨u, hu⟩
  apply hv
  calc
    v = (1 : Matrix (Fin n) (Fin n) R) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = (↑u⁻¹ * (u : Matrix (Fin n) (Fin n) R)) *ᵥ v := by rw [Units.inv_mul]
    _ = ↑u⁻¹ *ᵥ (M *ᵥ v) := by rw [hu, Matrix.mulVec_mulVec]
    _ = 0 := by rw [hMv, Matrix.mulVec_zero]

private lemma share_eq_mk_and_dual_of_entrywise {R : Type*} [CommRing R] {n k : ℕ}
    (hkn : n - k ≤ k) (G : Matrix (Fin k) (Fin n) R) (H : Matrix (Fin (n - k)) (Fin n) R)
    (s : Fin n → R) (l : Fin k → R) (c c' : Fin n → R) (x y : R)
    (hc : ∀ j, (l ᵥ* G) j = c j) (hx : (l ᵥ* G) ⬝ᵥ s = x)
    (hy : (truncatePrefix hkn l ᵥ* H) ⬝ᵥ s = y) (hc' : ∀ j, (truncatePrefix hkn l ᵥ* H) j = c' j) :
    distributeShare hkn G H s l = Share.mk c x y ∧ truncatePrefix hkn l ᵥ* H = c' :=
  ⟨Share.ext (funext hc) hx hy, funext hc'⟩

private lemma right_inv_of_stackMatrices_mul_eq_one {k m n : ℕ} {R : Type*} [Semiring R]
    (hkm : k + m = n) {G : Matrix (Fin k) (Fin n) R} {H : Matrix (Fin m) (Fin n) R}
    {N : Matrix (Fin n) (Fin n) R} (hMN : stackMatrices hkm G H * N = 1) :
    G * N.submatrix id (Fin.castLE (by omega : k ≤ n)) = 1 := by
  ext i l
  have h1 := congrFun (congrFun hMN (Fin.castLE (by omega : k ≤ n) i))
    (Fin.castLE (by omega : k ≤ n) l)
  calc
    (G * N.submatrix id (Fin.castLE (by omega : k ≤ n))) i l =
        ∑ j : Fin n, G i j * N j (Fin.castLE (by omega : k ≤ n) l) := rfl
    _ = ∑ j : Fin n, stackMatrices hkm G H (Fin.castLE (by omega : k ≤ n) i) j *
          N j (Fin.castLE (by omega : k ≤ n) l) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hi : (Fin.castLE (by omega : k ≤ n) i : ℕ) < k := i.isLt
        rw [stackMatrices_apply, dite_eq_left hi]
        rfl
    _ = (1 : Matrix (Fin n) (Fin n) R) (Fin.castLE (by omega : k ≤ n) i)
          (Fin.castLE (by omega : k ≤ n) l) := h1
    _ = (1 : Matrix (Fin k) (Fin k) R) i l := by
        simp [Matrix.one_apply, Fin.ext_iff]

private lemma linearIndependent_distributeShare_of_stack_inv {k n : ℕ} {R : Type*} [CommRing R]
    [IsLocalRing R] [Finite R] (hkn : n - k ≤ k) (hk : k + (n - k) = n)
    {G : Matrix (Fin k) (Fin n) R} {H : Matrix (Fin (n - k)) (Fin n) R}
    {N : Matrix (Fin n) (Fin n) R} (hMN : stackMatrices hk G H * N = 1)
    (s : Fin n → R) (l : Fin k → Fin k → R) {Linv : Matrix (Fin k) (Fin k) R}
    (hLL : Matrix.of l * Linv = 1) :
    LinearIndependent R (fun i ↦ (distributeShare hkn G H s (l i)).codeword) := by
  let A₁ : Matrix (Fin k) (Fin n) R :=
    Matrix.of (fun i ↦ (distributeShare hkn G H s (l i)).codeword)
  have hA₁ : A₁ = Matrix.of l * G := by
    ext i j
    simp [A₁, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hGB : G * N.submatrix id (Fin.castLE (by omega : k ≤ n)) = 1 :=
    right_inv_of_stackMatrices_mul_eq_one hk hMN
  have hright : A₁ * (N.submatrix id (Fin.castLE (by omega : k ≤ n)) * Linv) = 1 := by
    rw [hA₁, Matrix.mul_assoc, ← Matrix.mul_assoc G _ Linv, hGB, Matrix.one_mul, hLL]
  have hrank : IsFullRowRank A₁ :=
    (isFullRowRank_iff_exists_mul_eq_one A₁).mpr ⟨_, hright⟩
  exact (isFullRowRank_iff_linearIndependent_row A₁).mp hrank

/-! ### Section 4, Example 1: `[8, 4]` LCD scheme over `ZMod 4` (`r = 0`) -/

section Example1

private local instance instIsLocalRingZModFour : IsLocalRing (ZMod 4) :=
  zmod_prime_pow_isLocalRing 2 2 (by decide)

/-- Generator matrix `G` of the `[8, 4]` LCD code over `ZMod 4`. -/
def ex1G : Matrix (Fin 4) (Fin 8) (ZMod 4) := Matrix.of ![
  ![1, 0, 0, 0, 0, 1, 2, 1],
  ![0, 1, 0, 0, 1, 2, 3, 1],
  ![0, 0, 1, 0, 0, 0, 3, 2],
  ![0, 0, 0, 1, 2, 3, 1, 1]
]

/-- Parity-check matrix `H` of the `[8, 4]` LCD code over `ZMod 4`. -/
def ex1H : Matrix (Fin 4) (Fin 8) (ZMod 4) := Matrix.of ![
  ![0, 3, 0, 2, 1, 0, 0, 0],
  ![3, 2, 0, 1, 0, 1, 0, 0],
  ![2, 1, 1, 3, 0, 0, 1, 0],
  ![3, 3, 2, 3, 0, 0, 0, 1]
]

/-- Secret vector `s = 22000000` over `ZMod 4`. -/
def ex1Secret : Fin 8 → ZMod 4 := ![2, 2, 0, 0, 0, 0, 0, 0]

/-- Dealer choice vectors `l_1, ..., l_{10}` over `ZMod 4`. -/
def ex1L : Fin 10 → Fin 4 → ZMod 4 := ![
  ![1, 0, 0, 0],
  ![0, 0, 1, 0],
  ![1, 1, 0, 0],
  ![1, 1, 1, 0],
  ![2, 0, 0, 0],
  ![0, 2, 0, 0],
  ![3, 0, 0, 0],
  ![1, 2, 0, 0],
  ![1, 1, 2, 2],
  ![2, 2, 0, 0]
]

/-- Repaired four-participant choice tuple replacing `l_9 = ![1, 1, 2, 2]` with `![1, 1, 2, 1]`. -/
def ex1LRepaired : Fin 4 → Fin 4 → ZMod 4 := ![ex1L 0, ex1L 2, ex1L 3, ![1, 1, 2, 1]]

private def ex1StackInv : Matrix (Fin 8) (Fin 8) (ZMod 4) := Matrix.of ![
  ![0, 3, 0, 3, 3, 1, 0, 2],
  ![3, 1, 2, 1, 1, 0, 0, 3],
  ![0, 2, 0, 3, 0, 3, 3, 3],
  ![3, 1, 3, 3, 1, 2, 3, 3],
  ![1, 3, 0, 3, 0, 0, 2, 1],
  ![3, 0, 1, 2, 0, 0, 1, 1],
  ![0, 0, 1, 1, 2, 1, 1, 1],
  ![2, 1, 1, 1, 1, 1, 1, 3]
]

private lemma ex1_stack_mul_inv :
    stackMatrices (by decide : 4 + 4 = 8) ex1G ex1H * ex1StackInv = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [stackMatrices_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma ex1_inv_mul_stack :
    ex1StackInv * stackMatrices (by decide : 4 + 4 = 8) ex1G ex1H = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [stackMatrices_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Orthogonality `ex1G * ex1Hᵀ = 0` over `ZMod 4`. -/
theorem ex1_mul_transpose_eq_zero : ex1G * ex1Hᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The `8 × 8` stacked matrix of `ex1G` and `ex1H` is a unit over `ZMod 4`. -/
theorem ex1_isUnit_stackMatrices :
    IsUnit (stackMatrices (by decide : 4 + 4 = 8) ex1G ex1H) :=
  isUnit_of_mul_eq_one_comm ex1_stack_mul_inv ex1_inv_mul_stack

/-- `ex1G` generates `checkCode ex1H`, `ex1H` checks `checkCode ex1H`, and `checkCode ex1H` is an
LCD code over `ZMod 4`. -/
theorem ex1_isGen_isParCheck_isLCD :
    IsGenMatrix (checkCode ex1H) ex1G ∧ IsParCheckMatrix (checkCode ex1H) ex1H ∧
      (checkCode ex1H).IsLCD := by
  have h := isGenMatrix_and_isLCD_of_mul_transpose_eq_zero_of_isUnit_stack
    (by decide : 4 ≤ 8) ex1_mul_transpose_eq_zero ex1_isUnit_stackMatrices
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Exact verification of the dealer's share triples `(c_i, x_i, y_i)` and dual codewords `c'_i`
for the ten participants over `ZMod 4`. -/
theorem ex1_dealer_shares :
    let P := fun i ↦ distributeShare (by decide : 8 - 4 ≤ 4) ex1G ex1H ex1Secret (ex1L i)
    let cExpected : Fin 10 → Fin 8 → ZMod 4 := ![
      ![1, 0, 0, 0, 0, 1, 2, 1],
      ![0, 0, 1, 0, 0, 0, 3, 2],
      ![1, 1, 0, 0, 1, 3, 1, 2],
      ![1, 1, 1, 0, 1, 3, 0, 0],
      ![2, 0, 0, 0, 0, 2, 0, 2],
      ![0, 2, 0, 0, 2, 0, 2, 2],
      ![3, 0, 0, 0, 0, 3, 2, 3],
      ![1, 2, 0, 0, 2, 1, 0, 3],
      ![1, 1, 2, 2, 1, 1, 1, 0],
      ![2, 2, 0, 0, 2, 2, 2, 0]
    ]
    let cpExpected : Fin 10 → Fin 8 → ZMod 4 := ![
      ![0, 3, 0, 2, 1, 0, 0, 0],
      ![2, 1, 1, 3, 0, 0, 1, 0],
      ![3, 1, 0, 3, 1, 1, 0, 0],
      ![1, 2, 1, 2, 1, 1, 1, 0],
      ![0, 2, 0, 0, 2, 0, 0, 0],
      ![2, 0, 0, 2, 0, 2, 0, 0],
      ![0, 1, 0, 2, 3, 0, 0, 0],
      ![2, 3, 0, 0, 1, 2, 0, 0],
      ![1, 1, 2, 3, 1, 1, 2, 2],
      ![2, 2, 0, 2, 2, 2, 0, 0]
    ]
    let xExpected : Fin 10 → ZMod 4 := ![2, 0, 0, 0, 0, 0, 2, 2, 0, 0]
    let yExpected : Fin 10 → ZMod 4 := ![2, 2, 0, 2, 0, 0, 2, 2, 0, 0]
    ∀ i : Fin 10,
      P i = Share.mk (cExpected i) (xExpected i) (yExpected i) ∧
        ex1L i ᵥ* ex1H = cpExpected i := by
  intro P cExpected cpExpected xExpected yExpected i
  fin_cases i <;>
    exact share_eq_mk_and_dual_of_entrywise _ ex1G ex1H ex1Secret _ _ _ _ _
      (fun j ↦ by fin_cases j <;> decide) (by decide) (by decide)
      (fun j ↦ by fin_cases j <;> decide)

private lemma ex1_zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have hk : x.val < 4 := ZMod.val_lt x
  have hx : (x.val : ZMod 4) = x := ZMod.natCast_zmod_val x
  match hv : x.val with
  | 0 => exact Or.inl (by rw [← hx, hv]; rfl)
  | 1 => exact Or.inr (Or.inl (by rw [← hx, hv]; rfl))
  | 2 => exact Or.inr (Or.inr (Or.inl (by rw [← hx, hv]; rfl)))
  | 3 => exact Or.inr (Or.inr (Or.inr (by rw [← hx, hv]; rfl)))
  | _ + 4 => omega

private lemma ex1_zmod4_two_mul_eq_zero_iff (x : ZMod 4) :
    (2 : ZMod 4) * x = 0 ↔ x = 0 ∨ x = 2 := by
  rcases ex1_zmod4_cases x with rfl | rfl | rfl | rfl <;> decide

private lemma ex1_L_paper_mulVec_solve (L : Matrix (Fin 4) (Fin 4) (ZMod 4))
    (hL : L = Matrix.of ![ex1L 0, ex1L 2, ex1L 3, ex1L 8]) (v : Fin 4 → ZMod 4)
    (r₂ : ZMod 4) (hr₂ : r₂ = 0 ∨ r₂ = 2) (hv : L *ᵥ v = ![2, 0, r₂, 0]) :
    v = ![2, 2, r₂, 0] ∨ v = ![2, 2, r₂, 2] := by
  subst hL
  have h0 : v 0 = 2 := by
    simpa [Matrix.mulVec, dotProduct, ex1L, Fin.sum_univ_four] using congrFun hv 0
  have h1 : v 0 + v 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, ex1L, Fin.sum_univ_four] using congrFun hv 1
  have h2 : v 0 + v 1 + v 2 = r₂ := by
    simpa [Matrix.mulVec, dotProduct, ex1L, Fin.sum_univ_four, add_assoc] using congrFun hv 2
  have h3 : v 0 + v 1 + 2 * v 2 + 2 * v 3 = 0 := by
    simpa [Matrix.mulVec, dotProduct, ex1L, Fin.sum_univ_four, add_assoc] using congrFun hv 3
  have hv1 : v 1 = 2 := by
    rw [h0] at h1
    rcases ex1_zmod4_cases (v 1) with hv1 | hv1 | hv1 | hv1 <;> rw [hv1] at h1 <;>
      first | exact hv1 | exact absurd h1 (by decide)
  have hv2 : v 2 = r₂ := by
    rw [h0, hv1] at h2
    rcases hr₂ with rfl | rfl <;>
      rcases ex1_zmod4_cases (v 2) with hv2 | hv2 | hv2 | hv2 <;> rw [hv2] at h2 <;>
        first | exact hv2 | exact absurd h2 (by decide)
  have hv3 : v 3 = 0 ∨ v 3 = 2 := by
    rw [h0, hv1, hv2] at h3
    rw [← ex1_zmod4_two_mul_eq_zero_iff]
    rcases hr₂ with rfl | rfl
    · rwa [show (2 : ZMod 4) + 2 + 2 * 0 = 0 by decide, zero_add] at h3
    · rwa [show (2 : ZMod 4) + 2 + 2 * 2 = 0 by decide, zero_add] at h3
  rcases hv3 with hv3 | hv3
  · left; ext j; fin_cases j <;> simp [h0, hv1, hv2, hv3]
  · right; ext j; fin_cases j <;> simp [h0, hv1, hv2, hv3]

/-- Counterexample showing non-uniqueness of the recovery tuple `P_1, P_3, P_4, P_9` over
`ZMod 4`: `(2 : ZMod 4) • c_9 - (2 : ZMod 4) • c_3 = 0`, the codewords are linearly dependent,
both `L_paper` and `A_paper` fail to be units, and `A_paper *ᵥ s' = B_paper` has `4` solutions. -/
theorem ex1_paper_recovery_nonunique :
    let P := fun i ↦ distributeShare (by decide : 8 - 4 ≤ 4) ex1G ex1H ex1Secret (ex1L i)
    let L_paper := Matrix.of ![ex1L 0, ex1L 2, ex1L 3, ex1L 8]
    let A_paper : Matrix (Fin 8) (Fin 8) (ZMod 4) := Matrix.of ![
      ![1, 0, 0, 0, 0, 1, 2, 1],
      ![1, 1, 0, 0, 1, 3, 1, 2],
      ![1, 1, 1, 0, 1, 3, 0, 0],
      ![1, 1, 2, 2, 1, 1, 1, 0],
      ![0, 3, 0, 2, 1, 0, 0, 0],
      ![3, 1, 0, 3, 1, 1, 0, 0],
      ![1, 2, 1, 2, 1, 1, 1, 0],
      ![1, 1, 2, 3, 1, 1, 2, 2]
    ]
    let B_paper : Fin 8 → ZMod 4 := ![2, 0, 0, 0, 2, 0, 2, 0]
    (2 : ZMod 4) • (P 8).codeword - (2 : ZMod 4) • (P 2).codeword = 0 ∧
      ¬ LinearIndependent (ZMod 4)
        ![(P 0).codeword, (P 2).codeword, (P 3).codeword, (P 8).codeword] ∧
      ¬ IsUnit L_paper ∧ ¬ IsUnit A_paper ∧
      recoveryMatrix (by decide : 4 + 4 = 8)
        (Matrix.of ![(P 0).codeword, (P 2).codeword, (P 3).codeword, (P 8).codeword])
        L_paper ex1H = A_paper ∧
      recoveryRHS (by decide : 4 + 4 = 8)
        ![(P 0).codeEval, (P 2).codeEval, (P 3).codeEval, (P 8).codeEval]
        ![(P 0).dualEval, (P 2).dualEval, (P 3).dualEval, (P 8).dualEval] = B_paper ∧
      ∀ s' : Fin 8 → ZMod 4, A_paper *ᵥ s' = B_paper ↔
        s' = ![2, 2, 0, 0, 0, 0, 0, 0] ∨ s' = ![0, 2, 0, 0, 0, 2, 0, 0] ∨
        s' = ![0, 0, 2, 2, 2, 0, 2, 2] ∨ s' = ![2, 0, 2, 2, 2, 2, 2, 2] := by
  intro P L_paper A_paper B_paper
  have hrel : (2 : ZMod 4) • (P 8).codeword - (2 : ZMod 4) • (P 2).codeword = 0 := by
    ext j
    rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, distributeShare_codeword,
      distributeShare_codeword]
    fin_cases j <;> decide
  have hnot_li :
      ¬ LinearIndependent (ZMod 4)
        ![(P 0).codeword, (P 2).codeword, (P 3).codeword, (P 8).codeword] := by
    intro hli
    have hc : ∑ i : Fin 4, (![0, (2 : ZMod 4), 0, (2 : ZMod 4)] i) •
        ![(P 0).codeword, (P 2).codeword, (P 3).codeword, (P 8).codeword] i = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_four]
      have hj := congrFun hrel j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      have hneg : -((2 : ZMod 4) * (P 2).codeword j) = (2 : ZMod 4) * (P 2).codeword j := by
        generalize hval : (P 2).codeword j = x
        fin_cases x <;> decide
      have hj' : (2 : ZMod 4) * (P 2).codeword j + (2 : ZMod 4) * (P 8).codeword j = 0 := by
        simpa [sub_eq_add_neg, hneg, add_comm] using hj
      simpa using hj'
    have h1 := Fintype.linearIndependent_iff.mp hli ![0, (2 : ZMod 4), 0, (2 : ZMod 4)] hc 1
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    exact absurd h1 (by decide)
  have hnot_L : ¬ IsUnit L_paper := by
    refine not_isUnit_of_mulVec_ne_zero (v := ![0, 0, 0, (2 : ZMod 4)]) ?_ ?_
    · intro h0
      have h3 := congrFun h0 3
      simp only [Fin.isValue, Matrix.cons_val_three, Pi.zero_apply] at h3
      exact absurd h3 (by decide)
    · ext i
      fin_cases i <;> decide
  have hnot_A : ¬ IsUnit A_paper := by
    refine not_isUnit_of_mulVec_ne_zero (v := ![(2 : ZMod 4), 0, 0, 0, 0, 2, 0, 0]) ?_ ?_
    · intro h0
      have h00 := congrFun h0 0
      simp only [Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply] at h00
      exact absurd h00 (by decide)
    · ext i
      fin_cases i <;> decide
  have hA_eq : recoveryMatrix (by decide : 4 + 4 = 8)
      (Matrix.of ![(P 0).codeword, (P 2).codeword, (P 3).codeword, (P 8).codeword])
      L_paper ex1H = A_paper := by
    ext i j
    rw [recoveryMatrix_apply]
    fin_cases i <;> fin_cases j <;> decide
  have hB_eq : recoveryRHS (by decide : 4 + 4 = 8)
      ![(P 0).codeEval, (P 2).codeEval, (P 3).codeEval, (P 8).codeEval]
      ![(P 0).dualEval, (P 2).dualEval, (P 3).dualEval, (P 8).dualEval] = B_paper := by
    ext i
    rw [recoveryRHS_apply]
    fin_cases i <;> decide
  refine ⟨hrel, hnot_li, hnot_L, hnot_A, hA_eq, hB_eq, fun s' ↦ ⟨?_, ?_⟩⟩
  · intro hs'
    have hA_rec : A_paper =
        recoveryMatrix (by decide : 4 + 4 = 8) (L_paper * ex1G) L_paper ex1H := by
      rw [← hA_eq]
      congr 1
      ext i j
      rw [Matrix.of_apply, Matrix.mul_apply]
      fin_cases i <;> fin_cases j <;> decide
    rw [hA_rec, recoveryMatrix_mulVec] at hs'
    have hLv : L_paper *ᵥ (ex1G *ᵥ s') = ![2, 0, 0, 0] := by
      ext i
      have hi := congrFun hs' (Fin.castLE (by decide : 4 ≤ 8) i)
      have hlt : (Fin.castLE (by decide : 4 ≤ 8) i : ℕ) < 4 := i.isLt
      rw [stackVec_apply, dite_eq_left hlt] at hi
      rw [Matrix.mulVec_mulVec]
      fin_cases i <;> exact hi
    have hLw : L_paper *ᵥ (ex1H *ᵥ s') = ![2, 0, 2, 0] := by
      ext i
      let idx : Fin 8 := ⟨4 + i, by omega⟩
      have hi := congrFun hs' idx
      have hnot : ¬ (idx : ℕ) < 4 := by dsimp [idx]; omega
      rw [stackVec_apply, dite_eq_right hnot] at hi
      rw [Matrix.mulVec_mulVec]
      fin_cases i <;> exact hi
    have hs'_eq : s' =
        ex1StackInv *ᵥ stackVec (by decide : 4 + 4 = 8) (ex1G *ᵥ s') (ex1H *ᵥ s') := by
      rw [← stackMatrices_mulVec_eq_stackVec, Matrix.mulVec_mulVec, ex1_inv_mul_stack,
        Matrix.one_mulVec]
    rcases ex1_L_paper_mulVec_solve L_paper rfl (ex1G *ᵥ s') 0 (Or.inl rfl) hLv with hv | hv <;>
      rcases ex1_L_paper_mulVec_solve L_paper rfl (ex1H *ᵥ s') 2 (Or.inr rfl) hLw with hw | hw
    · left; rw [hs'_eq, hv, hw]; ext j; fin_cases j <;> decide
    · right; right; right; rw [hs'_eq, hv, hw]; ext j; fin_cases j <;> decide
    · right; right; left; rw [hs'_eq, hv, hw]; ext j; fin_cases j <;> decide
    · right; left; rw [hs'_eq, hv, hw]; ext j; fin_cases j <;> decide
  · rintro (rfl | rfl | rfl | rfl) <;> ext i <;> fin_cases i <;> decide

private def ex1LRepairedInv : Matrix (Fin 4) (Fin 4) (ZMod 4) := Matrix.of ![
  ![1, 0, 0, 0],
  ![3, 1, 0, 0],
  ![0, 3, 1, 0],
  ![0, 1, 2, 1]
]

private lemma ex1LRepaired_mul_inv : Matrix.of ex1LRepaired * ex1LRepairedInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Repaired `[8, 4]` recovery over `ZMod 4`: replacing `l_9` with `![1, 1, 2, 1]` yields an
invertible minor `L_sub`, an invertible `8 × 8` recovery matrix `A`, and unique recovery of
`ex1Secret`. -/
theorem ex1_repaired_recovery_unique :
    let hkn : 2 * 4 - 4 ≤ 4 := by decide
    let hk : 4 ≤ 2 * 4 := by decide
    let P : Fin 4 → Share (ZMod 4) 8 := fun i ↦
      distributeShare hkn ex1G ex1H ex1Secret (ex1LRepaired i)
    let σ₀ : Fin (2 * 4 - 4) ↪ Fin 4 := (finCongr (by decide : 2 * 4 - 4 = 4)).toEmbedding
    let L_sub := (truncateMatrixColumns hkn (Matrix.of ex1LRepaired)).submatrix σ₀ id
    let A := recoveryMatrix (Nat.add_sub_cancel' hk) (Matrix.of fun i ↦ (P i).codeword) L_sub ex1H
    let B' := recoveryRHS (Nat.add_sub_cancel' hk) (fun i ↦ (P i).codeEval)
      (fun j ↦ (P (σ₀ j)).dualEval)
    IsUnit L_sub ∧ IsUnit A ∧ ∀ s' : Fin 8 → ZMod 4, A *ᵥ s' = B' ↔ s' = ex1Secret := by
  intro hkn hk P σ₀ L_sub A B'
  have hcode := ex1_isGen_isParCheck_isLCD
  have hInd : LinearIndependent (ZMod 4)
      (fun i ↦ (distributeShare (by omega : 2 * 4 - 4 ≤ 4) ex1G ex1H ex1Secret
        (ex1LRepaired i)).codeword) :=
    linearIndependent_distributeShare_of_stack_inv (by omega : 2 * 4 - 4 ≤ 4)
      (by decide : 4 + 4 = 8) ex1_stack_mul_inv ex1Secret ex1LRepaired ex1LRepaired_mul_inv
  have hrem := remark_even_r_zero (R := ZMod 4) (m := 4) (by decide) hcode.2.2 hcode.1 hcode.2.1
    ex1Secret ex1LRepaired hInd
  exact ⟨hrem.1, hrem.2.1, hrem.2.2.2⟩

end Example1

/-! ### Section 4, Example 2: `[8, 5]` LCD scheme over `ZMod 2` (`r = 1`) -/

section Example2

/-- Generator matrix `G` of the `[8, 5]` LCD code over `ZMod 2`. -/
def ex2G : Matrix (Fin 5) (Fin 8) (ZMod 2) := Matrix.of ![
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 1, 0, 0],
  ![0, 0, 1, 0, 0, 0, 1, 1],
  ![0, 0, 0, 1, 0, 0, 1, 0],
  ![0, 0, 0, 0, 1, 1, 1, 1]
]

/-- Parity-check matrix `H` of the `[8, 5]` LCD code over `ZMod 2`. -/
def ex2H : Matrix (Fin 3) (Fin 8) (ZMod 2) := Matrix.of ![
  ![0, 1, 0, 0, 1, 1, 0, 0],
  ![0, 0, 1, 1, 1, 0, 1, 0],
  ![0, 0, 1, 0, 1, 0, 0, 1]
]

/-- Secret vector `s = 11000000` over `ZMod 2`. -/
def ex2Secret : Fin 8 → ZMod 2 := ![1, 1, 0, 0, 0, 0, 0, 0]

/-- Dealer choice vectors `l_1, ..., l_{10}` over `ZMod 2`. -/
def ex2L : Fin 10 → Fin 5 → ZMod 2 := ![
  ![1, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0],
  ![0, 0, 1, 0, 0],
  ![0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 1],
  ![1, 1, 0, 0, 0],
  ![1, 0, 1, 0, 0],
  ![1, 0, 0, 1, 0],
  ![1, 0, 0, 0, 1],
  ![0, 1, 1, 0, 0]
]

private def ex2StackInv : Matrix (Fin 8) (Fin 8) (ZMod 2) := Matrix.of ![
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 1, 1, 1, 0, 1, 0],
  ![0, 1, 0, 1, 0, 1, 1, 0],
  ![0, 1, 1, 1, 0, 1, 0, 1],
  ![0, 1, 0, 0, 0, 1, 0, 0],
  ![0, 0, 1, 1, 1, 0, 1, 0],
  ![0, 1, 1, 0, 0, 1, 0, 1],
  ![0, 0, 0, 1, 0, 0, 1, 1]
]

private lemma ex2_stack_mul_inv :
    stackMatrices (by decide : 5 + 3 = 8) ex2G ex2H * ex2StackInv = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [stackMatrices_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma ex2_inv_mul_stack :
    ex2StackInv * stackMatrices (by decide : 5 + 3 = 8) ex2G ex2H = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [stackMatrices_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Orthogonality `ex2G * ex2Hᵀ = 0` over `ZMod 2`. -/
theorem ex2_mul_transpose_eq_zero : ex2G * ex2Hᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The `8 × 8` stacked matrix of `ex2G` and `ex2H` is a unit over `ZMod 2`. -/
theorem ex2_isUnit_stackMatrices :
    IsUnit (stackMatrices (by decide : 5 + 3 = 8) ex2G ex2H) :=
  isUnit_of_mul_eq_one_comm ex2_stack_mul_inv ex2_inv_mul_stack

/-- `ex2G` generates `checkCode ex2H`, `ex2H` checks `checkCode ex2H`, and `checkCode ex2H` is an
LCD code over `ZMod 2`. -/
theorem ex2_isGen_isParCheck_isLCD :
    IsGenMatrix (checkCode ex2H) ex2G ∧ IsParCheckMatrix (checkCode ex2H) ex2H ∧
      (checkCode ex2H).IsLCD := by
  have h := isGenMatrix_and_isLCD_of_mul_transpose_eq_zero_of_isUnit_stack
    (by decide : 5 ≤ 8) ex2_mul_transpose_eq_zero ex2_isUnit_stackMatrices
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Exact verification of the dealer's share triples `(c_i, x_i, y_i)` and truncated dual codewords
`c'_i` for the ten participants over `ZMod 2`. -/
theorem ex2_dealer_shares :
    let hkn : 8 - 5 ≤ 5 := by decide
    let P := fun i ↦ distributeShare hkn ex2G ex2H ex2Secret (ex2L i)
    let cExpected : Fin 10 → Fin 8 → ZMod 2 := ![
      ![1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 1, 0, 0],
      ![0, 0, 1, 0, 0, 0, 1, 1],
      ![0, 0, 0, 1, 0, 0, 1, 0],
      ![0, 0, 0, 0, 1, 1, 1, 1],
      ![1, 1, 0, 0, 0, 1, 0, 0],
      ![1, 0, 1, 0, 0, 0, 1, 1],
      ![1, 0, 0, 1, 0, 0, 1, 0],
      ![1, 0, 0, 0, 1, 1, 1, 1],
      ![0, 1, 1, 0, 0, 1, 1, 1]
    ]
    let cpExpected : Fin 10 → Fin 8 → ZMod 2 := ![
      ![0, 1, 0, 0, 1, 1, 0, 0],
      ![0, 0, 1, 1, 1, 0, 1, 0],
      ![0, 0, 1, 0, 1, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 1, 1, 0, 1, 1, 0],
      ![0, 1, 1, 0, 0, 1, 0, 1],
      ![0, 1, 0, 0, 1, 1, 0, 0],
      ![0, 1, 0, 0, 1, 1, 0, 0],
      ![0, 0, 0, 1, 0, 0, 1, 1]
    ]
    let xExpected : Fin 10 → ZMod 2 := ![1, 1, 0, 0, 0, 0, 1, 1, 1, 1]
    let yExpected : Fin 10 → ZMod 2 := ![1, 0, 0, 0, 0, 1, 1, 1, 1, 0]
    ∀ i : Fin 10,
      P i = Share.mk (cExpected i) (xExpected i) (yExpected i) ∧
        truncatePrefix hkn (ex2L i) ᵥ* ex2H = cpExpected i := by
  intro hkn P cExpected cpExpected xExpected yExpected i
  fin_cases i <;>
    exact share_eq_mk_and_dual_of_entrywise hkn ex2G ex2H ex2Secret _ _ _ _ _
      (fun j ↦ by fin_cases j <;> decide) (by decide) (by decide)
      (fun j ↦ by fin_cases j <;> decide)

/-- The printed value `01011110` for `c'_6` in the `[8, 5]` example differs from the true dual
codeword `01110110` computed from `truncatePrefix ... (ex2L 5) ᵥ* ex2H`. -/
theorem ex2_p6_dual_typo :
    truncatePrefix (by decide : 8 - 5 ≤ 5) (ex2L 5) ᵥ* ex2H ≠ ![0, 1, 0, 1, 1, 1, 1, 0] := by
  intro h
  have h2 := congrFun h 2
  revert h2
  decide

private def ex2LSelInv : Matrix (Fin 5) (Fin 5) (ZMod 2) := Matrix.of ![
  ![1, 0, 0, 0, 0],
  ![1, 0, 0, 1, 0],
  ![0, 1, 0, 0, 0],
  ![0, 0, 1, 0, 0],
  ![1, 0, 0, 0, 1]
]

private lemma ex2LSel_mul_inv :
    Matrix.of ![ex2L 0, ex2L 2, ex2L 3, ex2L 5, ex2L 8] * ex2LSelInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma ex2LSel_inv_mul :
    ex2LSelInv * Matrix.of ![ex2L 0, ex2L 2, ex2L 3, ex2L 5, ex2L 8] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- For the selected participants `P_1, P_3, P_4, P_6, P_9`, `L₂` is invertible, yet taking the
first `3` rows of its prefix truncation yields a matrix with zero third row and zero determinant,
illustrating why minor selection is necessary. -/
theorem ex2_recovery_first_rows_fail :
    let hkn : 8 - 5 ≤ 5 := by decide
    let L₂ : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
      Matrix.of ![ex2L 0, ex2L 2, ex2L 3, ex2L 5, ex2L 8]
    let M₃ := (truncateMatrixColumns hkn L₂).submatrix (Fin.castLE hkn) id
    IsUnit L₂ ∧ M₃.row 2 = 0 ∧ M₃.det = 0 ∧ ¬ IsUnit M₃ := by
  intro hkn L₂ M₃
  have hL₂ : IsUnit L₂ := isUnit_of_mul_eq_one_comm ex2LSel_mul_inv ex2LSel_inv_mul
  have hrow2 : M₃.row 2 = 0 := by
    ext j
    fin_cases j <;> decide
  have hdet0 : M₃.det = 0 := by
    rw [Matrix.det_fin_three]
    decide
  have hnot_u : ¬ IsUnit M₃ := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet0]
    exact not_isUnit_zero
  exact ⟨hL₂, hrow2, hdet0, hnot_u⟩

/-- Secret recovery in the `[8, 5]` LCD scheme over `ZMod 2` using participants
`P_1, P_3, P_4, P_6, P_9` and minor `σ₂` selecting `(P_1, P_3, P_6)`. -/
theorem ex2_recovery_unique :
    let hk : 5 ≤ 8 := by decide
    let hkn : 8 - 5 ≤ 5 := by decide
    let l₂ : Fin 5 → Fin 5 → ZMod 2 := ![ex2L 0, ex2L 2, ex2L 3, ex2L 5, ex2L 8]
    let P : Fin 5 → Share (ZMod 2) 8 := fun i ↦ distributeShare hkn ex2G ex2H ex2Secret (l₂ i)
    let σ₂ : Fin (8 - 5) ↪ Fin 5 := ⟨![0, 1, 3], by decide⟩
    let L_sub := (truncateMatrixColumns hkn (Matrix.of l₂)).submatrix σ₂ id
    let A := recoveryMatrix (Nat.add_sub_cancel' hk) (Matrix.of fun i ↦ (P i).codeword) L_sub ex2H
    let B' := recoveryRHS (Nat.add_sub_cancel' hk) (fun i ↦ (P i).codeEval)
      (fun j ↦ (P (σ₂ j)).dualEval)
    let AExpected : Matrix (Fin 8) (Fin 8) (ZMod 2) := Matrix.of ![
      ![1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 1, 1],
      ![0, 0, 0, 1, 0, 0, 1, 0],
      ![1, 1, 0, 0, 0, 1, 0, 0],
      ![1, 0, 0, 0, 1, 1, 1, 1],
      ![0, 1, 0, 0, 1, 1, 0, 0],
      ![0, 0, 1, 0, 1, 0, 0, 1],
      ![0, 1, 1, 1, 0, 1, 1, 0]
    ]
    A = AExpected ∧ B' = ![1, 0, 0, 0, 1, 1, 0, 1] ∧ IsUnit A ∧ IsFullRowRank A ∧
      ∀ s' : Fin 8 → ZMod 2, A *ᵥ s' = B' ↔ s' = ex2Secret := by
  intro hk hkn l₂ P σ₂ L_sub A B' AExpected
  have hcode := ex2_isGen_isParCheck_isLCD
  have hInd : LinearIndependent (ZMod 2) (fun i ↦ (P i).codeword) :=
    linearIndependent_distributeShare_of_stack_inv hkn (by decide : 5 + 3 = 8)
      ex2_stack_mul_inv ex2Secret l₂ ex2LSel_mul_inv
  have hdet : L_sub.det = 1 := by
    rw [Matrix.det_fin_three]
    decide
  have hσ : IsUnit L_sub.det := by
    rw [hdet]
    exact isUnit_one
  have hrec := secret_recover_of_minor hk hkn hcode.2.2 hcode.1 hcode.2.1 ex2Secret l₂ hInd σ₂ hσ
  have hA_eq : A = AExpected := by
    ext i j
    dsimp only [A]
    rw [recoveryMatrix_apply]
    fin_cases i <;> fin_cases j <;> decide
  have hB_eq : B' = ![1, 0, 0, 0, 1, 1, 0, 1] := by
    ext i
    dsimp only [B']
    rw [recoveryRHS_apply]
    fin_cases i <;> decide
  exact ⟨hA_eq, hB_eq, hrec.1, hrec.2.1, hrec.2.2⟩

end Example2

/-! ### Section 4, Example 3: `[8, 4]` LCD scheme over `ZMod 2` (`r = 0`) -/

section Example3

/-- Generator matrix `G` of the `[8, 4]` LCD code over `ZMod 2`. -/
def ex3G : Matrix (Fin 4) (Fin 8) (ZMod 2) := Matrix.of ![
  ![1, 0, 0, 0, 0, 0, 0, 1],
  ![0, 1, 0, 0, 1, 1, 0, 1],
  ![0, 0, 1, 0, 1, 1, 0, 0],
  ![0, 0, 0, 1, 1, 0, 1, 1]
]

/-- Parity-check matrix `H` of the `[8, 4]` LCD code over `ZMod 2`. -/
def ex3H : Matrix (Fin 4) (Fin 8) (ZMod 2) := Matrix.of ![
  ![0, 1, 1, 1, 1, 0, 0, 0],
  ![0, 1, 1, 0, 0, 1, 0, 0],
  ![0, 0, 0, 1, 0, 0, 1, 0],
  ![1, 1, 0, 1, 0, 0, 0, 1]
]

/-- Secret vector `s = 11000001` over `ZMod 2`. -/
def ex3Secret : Fin 8 → ZMod 2 := ![1, 1, 0, 0, 0, 0, 0, 1]

/-- Dealer choice vectors `l_1, ..., l_{16}` over `ZMod 2`. -/
def ex3L : Fin 16 → Fin 4 → ZMod 2 := ![
  ![1, 0, 0, 0],
  ![0, 1, 0, 0],
  ![0, 0, 1, 0],
  ![0, 0, 0, 1],
  ![1, 1, 0, 0],
  ![1, 0, 1, 0],
  ![1, 0, 0, 1],
  ![0, 1, 1, 0],
  ![0, 0, 1, 1],
  ![0, 1, 0, 1],
  ![1, 1, 1, 0],
  ![1, 1, 0, 1],
  ![0, 1, 1, 1],
  ![1, 0, 1, 1],
  ![1, 1, 1, 1],
  ![0, 0, 0, 0]
]

private def ex3StackInv : Matrix (Fin 8) (Fin 8) (ZMod 2) := Matrix.of ![
  ![0, 1, 0, 0, 1, 1, 0, 1],
  ![1, 1, 1, 1, 1, 0, 1, 1],
  ![0, 1, 0, 1, 0, 1, 1, 0],
  ![0, 1, 1, 1, 1, 0, 1, 0],
  ![1, 1, 0, 1, 1, 1, 1, 1],
  ![1, 0, 1, 0, 1, 0, 0, 1],
  ![0, 1, 1, 1, 1, 0, 0, 0],
  ![1, 1, 0, 0, 1, 1, 0, 1]
]

private lemma ex3_stack_mul_inv :
    stackMatrices (by decide : 4 + 4 = 8) ex3G ex3H * ex3StackInv = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [stackMatrices_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma ex3_inv_mul_stack :
    ex3StackInv * stackMatrices (by decide : 4 + 4 = 8) ex3G ex3H = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [stackMatrices_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Orthogonality `ex3G * ex3Hᵀ = 0` over `ZMod 2`. -/
theorem ex3_mul_transpose_eq_zero : ex3G * ex3Hᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The `8 × 8` stacked matrix of `ex3G` and `ex3H` is a unit over `ZMod 2`. -/
theorem ex3_isUnit_stackMatrices :
    IsUnit (stackMatrices (by decide : 4 + 4 = 8) ex3G ex3H) :=
  isUnit_of_mul_eq_one_comm ex3_stack_mul_inv ex3_inv_mul_stack

/-- `ex3G` generates `checkCode ex3H`, `ex3H` checks `checkCode ex3H`, and `checkCode ex3H` is an
LCD code over `ZMod 2`. -/
theorem ex3_isGen_isParCheck_isLCD :
    IsGenMatrix (checkCode ex3H) ex3G ∧ IsParCheckMatrix (checkCode ex3H) ex3H ∧
      (checkCode ex3H).IsLCD := by
  have h := isGenMatrix_and_isLCD_of_mul_transpose_eq_zero_of_isUnit_stack
    (by decide : 4 ≤ 8) ex3_mul_transpose_eq_zero ex3_isUnit_stackMatrices
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Exact verification of the dealer's share triples `(c_i, x_i, y_i)` and dual codewords `c'_i`
for all sixteen participants in the `[8, 4]` binary example. -/
theorem ex3_dealer_shares :
    let P := fun i ↦ distributeShare (by decide : 8 - 4 ≤ 4) ex3G ex3H ex3Secret (ex3L i)
    let cExpected : Fin 16 → Fin 8 → ZMod 2 := ![
      ![1, 0, 0, 0, 0, 0, 0, 1],
      ![0, 1, 0, 0, 1, 1, 0, 1],
      ![0, 0, 1, 0, 1, 1, 0, 0],
      ![0, 0, 0, 1, 1, 0, 1, 1],
      ![1, 1, 0, 0, 1, 1, 0, 0],
      ![1, 0, 1, 0, 1, 1, 0, 1],
      ![1, 0, 0, 1, 1, 0, 1, 0],
      ![0, 1, 1, 0, 0, 0, 0, 1],
      ![0, 0, 1, 1, 0, 1, 1, 1],
      ![0, 1, 0, 1, 0, 1, 1, 0],
      ![1, 1, 1, 0, 0, 0, 0, 0],
      ![1, 1, 0, 1, 0, 1, 1, 1],
      ![0, 1, 1, 1, 1, 0, 1, 0],
      ![1, 0, 1, 1, 0, 1, 1, 0],
      ![1, 1, 1, 1, 1, 0, 1, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0]
    ]
    let cpExpected : Fin 16 → Fin 8 → ZMod 2 := ![
      ![0, 1, 1, 1, 1, 0, 0, 0],
      ![0, 1, 1, 0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0, 0, 1, 0],
      ![1, 1, 0, 1, 0, 0, 0, 1],
      ![0, 0, 0, 1, 1, 1, 0, 0],
      ![0, 1, 1, 0, 1, 0, 1, 0],
      ![1, 0, 1, 0, 1, 0, 0, 1],
      ![0, 1, 1, 1, 0, 1, 1, 0],
      ![1, 1, 0, 0, 0, 0, 1, 1],
      ![1, 0, 1, 1, 0, 1, 0, 1],
      ![0, 0, 0, 0, 1, 1, 1, 0],
      ![1, 1, 0, 0, 1, 1, 0, 1],
      ![1, 0, 1, 0, 0, 1, 1, 1],
      ![1, 0, 1, 1, 1, 0, 1, 1],
      ![1, 1, 0, 1, 1, 1, 1, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0]
    ]
    let xExpected : Fin 16 → ZMod 2 := ![0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0]
    let yExpected : Fin 16 → ZMod 2 := ![1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0]
    ∀ i : Fin 16,
      P i = Share.mk (cExpected i) (xExpected i) (yExpected i) ∧
        ex3L i ᵥ* ex3H = cpExpected i := by
  intro P cExpected cpExpected xExpected yExpected i
  fin_cases i <;>
    exact share_eq_mk_and_dual_of_entrywise _ ex3G ex3H ex3Secret _ _ _ _ _
      (fun j ↦ by fin_cases j <;> decide) (by decide) (by decide)
      (fun j ↦ by fin_cases j <;> decide)

/-- The twelfth codeword `c_{12} = ex3L 11 ᵥ* ex3G` equals `11010111` (and `x_{12} = 1`),
differing from the printed value `11010110` (`x_{12} = 0`). -/
theorem ex3_p12_codeword_typo :
    ex3L 11 ᵥ* ex3G = ![1, 1, 0, 1, 0, 1, 1, 1] ∧
      ex3L 11 ᵥ* ex3G ≠ ![1, 1, 0, 1, 0, 1, 1, 0] := by
  refine ⟨funext fun j ↦ ?_, fun h ↦ ?_⟩
  · fin_cases j <;> decide
  · have h7 := congrFun h 7
    revert h7
    decide

/-- The thirteenth dual codeword `c'_{13} = ex3L 12 ᵥ* ex3H` equals `10100111` (and `y_{13} = 0`),
differing from the printed value `10100110` (`y_{13} = 1`). -/
theorem ex3_p13_dual_typo :
    ex3L 12 ᵥ* ex3H = ![1, 0, 1, 0, 0, 1, 1, 1] ∧
      ex3L 12 ᵥ* ex3H ≠ ![1, 0, 1, 0, 0, 1, 1, 0] := by
  refine ⟨funext fun j ↦ ?_, fun h ↦ ?_⟩
  · fin_cases j <;> decide
  · have h7 := congrFun h 7
    revert h7
    decide

private def ex3LSelInv : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of ![
  ![1, 0, 0, 0],
  ![1, 1, 0, 0],
  ![0, 1, 1, 0],
  ![0, 0, 1, 1]
]

private lemma ex3LSel_mul_inv :
    Matrix.of ![ex3L 0, ex3L 4, ex3L 10, ex3L 14] * ex3LSelInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Secret recovery in the `[8, 4]` binary LCD scheme using participants `P_1, P_5, P_{11}, P_{15}`
via the balanced `r = 0` recovery theorem: `L_sub` and `A` are units, `A` has full row rank, `B'`
equals `![0, 0, 0, 1, 1, 0, 0, 1]`, and `ex3Secret` is the unique solution of `A *ᵥ s' = B'`. -/
theorem ex3_recovery_unique :
    let hkn : 2 * 4 - 4 ≤ 4 := by decide
    let hk : 4 ≤ 2 * 4 := by decide
    let l₃ : Fin 4 → Fin 4 → ZMod 2 := ![ex3L 0, ex3L 4, ex3L 10, ex3L 14]
    let P : Fin 4 → Share (ZMod 2) 8 := fun i ↦ distributeShare hkn ex3G ex3H ex3Secret (l₃ i)
    let σ₀ : Fin (2 * 4 - 4) ↪ Fin 4 := (finCongr (by decide : 2 * 4 - 4 = 4)).toEmbedding
    let L_sub := (truncateMatrixColumns hkn (Matrix.of l₃)).submatrix σ₀ id
    let A := recoveryMatrix (Nat.add_sub_cancel' hk) (Matrix.of fun i ↦ (P i).codeword) L_sub ex3H
    let B' := recoveryRHS (Nat.add_sub_cancel' hk) (fun i ↦ (P i).codeEval)
      (fun j ↦ (P (σ₀ j)).dualEval)
    let AExpected : Matrix (Fin 8) (Fin 8) (ZMod 2) := Matrix.of ![
      ![1, 0, 0, 0, 0, 0, 0, 1],
      ![1, 1, 0, 0, 1, 1, 0, 0],
      ![1, 1, 1, 0, 0, 0, 0, 0],
      ![1, 1, 1, 1, 1, 0, 1, 1],
      ![0, 1, 1, 1, 1, 0, 0, 0],
      ![0, 0, 0, 1, 1, 1, 0, 0],
      ![0, 0, 0, 0, 1, 1, 1, 0],
      ![1, 1, 0, 1, 1, 1, 1, 1]
    ]
    A = AExpected ∧ B' = ![0, 0, 0, 1, 1, 0, 0, 1] ∧ IsUnit L_sub ∧ IsUnit A ∧ IsFullRowRank A ∧
      ∀ s' : Fin 8 → ZMod 2, A *ᵥ s' = B' ↔ s' = ex3Secret := by
  intro hkn hk l₃ P σ₀ L_sub A B' AExpected
  have hcode := ex3_isGen_isParCheck_isLCD
  have hInd : LinearIndependent (ZMod 2)
      (fun i ↦ (distributeShare (by omega : 2 * 4 - 4 ≤ 4) ex3G ex3H ex3Secret (l₃ i)).codeword) :=
    linearIndependent_distributeShare_of_stack_inv (by omega : 2 * 4 - 4 ≤ 4)
      (by decide : 4 + 4 = 8) ex3_stack_mul_inv ex3Secret l₃ ex3LSel_mul_inv
  have hrem := remark_even_r_zero (R := ZMod 2) (m := 4) (by decide) hcode.2.2 hcode.1 hcode.2.1
    ex3Secret l₃ hInd
  have hA_eq : A = AExpected := by
    ext i j
    dsimp only [A]
    rw [recoveryMatrix_apply]
    fin_cases i <;> fin_cases j <;> decide
  have hB_eq : B' = ![0, 0, 0, 1, 1, 0, 0, 1] := by
    ext i
    dsimp only [B']
    rw [recoveryRHS_apply]
    fin_cases i <;> decide
  exact ⟨hA_eq, hB_eq, hrem.1, hrem.2.1, hrem.2.2.1, hrem.2.2.2⟩

private def ex3DisplayedInv : Matrix (Fin 8) (Fin 8) (ZMod 2) := Matrix.of ![
  ![1, 1, 0, 0, 0, 1, 0, 1],
  ![0, 0, 0, 1, 1, 0, 1, 1],
  ![1, 1, 1, 1, 1, 1, 1, 0],
  ![1, 0, 0, 1, 1, 0, 1, 0],
  ![0, 1, 1, 1, 0, 1, 1, 1],
  ![1, 1, 1, 0, 1, 0, 0, 1],
  ![1, 0, 0, 1, 1, 0, 0, 0],
  ![0, 1, 0, 0, 0, 1, 0, 1]
]

/-- Documenting the matrix misprint in the `[8, 4]` binary example: the true dual block
`L_sub * ex3H` has rows `6` and `7` equal to `c''_{11} = 00001110` and `c''_{15} = 11011111`,
differing from the printed rows `00010010` and `11010001` (rows `2` and `3` of `ex3H`), though the
printed `8 × 8` matrix is still invertible and happens to yield the same solution `ex3Secret` for
`B'`. -/
theorem ex3_displayed_matrix_typo :
    let hkn : 2 * 4 - 4 ≤ 4 := by decide
    let hk : 4 ≤ 2 * 4 := by decide
    let l₃ : Fin 4 → Fin 4 → ZMod 2 := ![ex3L 0, ex3L 4, ex3L 10, ex3L 14]
    let P : Fin 4 → Share (ZMod 2) 8 := fun i ↦ distributeShare hkn ex3G ex3H ex3Secret (l₃ i)
    let σ₀ : Fin (2 * 4 - 4) ↪ Fin 4 := (finCongr (by decide : 2 * 4 - 4 = 4)).toEmbedding
    let L_sub := (truncateMatrixColumns hkn (Matrix.of l₃)).submatrix σ₀ id
    let A := recoveryMatrix (Nat.add_sub_cancel' hk) (Matrix.of fun i ↦ (P i).codeword) L_sub ex3H
    let ADisplayed : Matrix (Fin 8) (Fin 8) (ZMod 2) := Matrix.of ![
      ![1, 0, 0, 0, 0, 0, 0, 1],
      ![1, 1, 0, 0, 1, 1, 0, 0],
      ![1, 1, 1, 0, 0, 0, 0, 0],
      ![1, 1, 1, 1, 1, 0, 1, 1],
      ![0, 1, 1, 1, 1, 0, 0, 0],
      ![0, 0, 0, 1, 1, 1, 0, 0],
      ![0, 0, 0, 1, 0, 0, 1, 0],
      ![1, 1, 0, 1, 0, 0, 0, 1]
    ]
    A ≠ ADisplayed ∧ A.row 6 = ![0, 0, 0, 0, 1, 1, 1, 0] ∧
      A.row 7 = ![1, 1, 0, 1, 1, 1, 1, 1] ∧ IsUnit ADisplayed ∧
      ∀ s' : Fin 8 → ZMod 2, ADisplayed *ᵥ s' = ![0, 0, 0, 1, 1, 0, 0, 1] ↔ s' = ex3Secret := by
  intro hkn hk l₃ P σ₀ L_sub A ADisplayed
  have hrow6 : A.row 6 = ![0, 0, 0, 0, 1, 1, 1, 0] := by
    ext j
    change A 6 j = _
    dsimp only [A]
    rw [recoveryMatrix_apply]
    fin_cases j <;> decide
  have hrow7 : A.row 7 = ![1, 1, 0, 1, 1, 1, 1, 1] := by
    ext j
    change A 7 j = _
    dsimp only [A]
    rw [recoveryMatrix_apply]
    fin_cases j <;> decide
  have hne : A ≠ ADisplayed := by
    intro h
    have h63 := congrFun (congrFun h 6) 3
    have h63' : A 6 3 = 0 := congrFun hrow6 3
    have h63'' : ADisplayed 6 3 = 1 := by decide
    rw [h63', h63''] at h63
    exact absurd h63 (by decide)
  have hmul : ADisplayed * ex3DisplayedInv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hmul' : ex3DisplayedInv * ADisplayed = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hunit : IsUnit ADisplayed := isUnit_of_mul_eq_one_comm hmul hmul'
  have hAs : ADisplayed *ᵥ ex3Secret = ![0, 0, 0, 1, 1, 0, 0, 1] := by
    ext i
    fin_cases i <;> decide
  refine ⟨hne, hrow6, hrow7, hunit, fun s' ↦ ⟨fun hs' ↦ ?_, fun hs' ↦ hs' ▸ hAs⟩⟩
  calc
    s' = (ex3DisplayedInv * ADisplayed) *ᵥ s' := by
        rw [hmul', Matrix.one_mulVec]
    _ = ex3DisplayedInv *ᵥ (ADisplayed *ᵥ s') := (Matrix.mulVec_mulVec _ _ _).symm
    _ = ex3DisplayedInv *ᵥ (ADisplayed *ᵥ ex3Secret) := by rw [hs', hAs]
    _ = (ex3DisplayedInv * ADisplayed) *ᵥ ex3Secret := Matrix.mulVec_mulVec _ _ _
    _ = ex3Secret := by rw [hmul', Matrix.one_mulVec]

end Example3

end Papers.arxiv_2112_05469
