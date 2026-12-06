module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Linero-Bas, Daniel Nieves-Roldán,
   "The maximum of the complementary of a semigroup with restricted conditions",
   arXiv:2108.02004 (v1), https://arxiv.org/abs/2108.02004. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2108_02004.ResidueClassesHigh

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Final Bound $M = \max(\mathcal{NA}) = 1674$, Table Verification, and Bounded-$a$ Restriction

Formalizes Subsection 2.11, the Abstract / Section 1 main theorems, and the Section 3 conclusion
claim of Antonio Linero-Bas and Daniel Nieves-Roldán, *The maximum of the complementary of a
semigroup with restricted conditions* (`arXiv:2108.02004v1`):

1. **Global maximum $M = \max(\mathcal{NA}) = 1674$ and unboundedness of $\mathcal{A}$**
   (`isGreatest_NA`, `gt_1674_mem_A`, `ge_1675_mem_A`, `finite_NA`, `infinite_A`, `unbounded_A`):
   combining $N_1, \dots, N_{10}$ across the ten residue classes $\mathcal{C}_1, \dots,
   \mathcal{C}_{10}$ with $N_{11} = 1320$ for positive multiples of $11$ shows that $1674$ is the
   largest natural number outside $\mathcal{A}$ and every integer $n \ge 1675$ belongs to
   $\mathcal{A}$.
2. **Complete classification of $\mathcal{A} \cap [1, 1700]$ (Subsection 2.11, Table 1)**
   (`table1InA`, `mem_A_iff_table1InA`, and explicit witness theorems `one_not_mem_A`,
   `eight_not_mem_A`, `three_hundred_ten_mem_A`, `four_hundred_eightyNine_not_mem_A`,
   `eight_hundred_sixteen_not_mem_A`).
3. **Unbounded complement for the bounded-$a$ restriction $1 \le a \le 10$ (Section 3)**
   (`two_pow_ten_mul_succ_not_mem_restrictedA`, `exists_strictMono_two_pow_not_mem_restrictedA`,
   `infinite_compl_restrictedA_ten`).

## Main declarations

- `le_1674_of_mem_NA`, `gt_1674_mem_A`, `ge_1675_mem_A`: every $n \in \mathcal{NA}$ satisfies
  $n \le 1674$, and every $n > 1674$ belongs to $\mathcal{A}$.
- `isGreatest_NA`: $1674 = \max(\mathcal{NA})$.
- `finite_NA`, `infinite_A`, `unbounded_A`: $\mathcal{NA}$ is finite and $\mathcal{A}$ is infinite
  (unbounded above in $\mathbb{N}$).
- `table1InA`, `mem_A_iff_table1InA`: complete row-by-row characterization of
  $\mathcal{A} \cap [1, 1700]$ matching Table 1 (lines 490–528) after resolving the four
  table discrepancies at $\{1, 8, 11\}$, $310$, $489$, and $816$.
- `two_pow_ten_mul_succ_not_mem_restrictedA`, `exists_strictMono_two_pow_not_mem_restrictedA`,
  `infinite_compl_restrictedA_ten`: the strictly increasing sequence $n_j = 10(j + 1)$ satisfies
  $2^{n_j} \notin \mathcal{A}_{10}$ where $1 \le a \le 10$, so $\mathbb{N} \setminus
  \mathcal{A}_{10}$ is infinite.

## Source correspondence

- Source file `Linero_Bas_Nieves_Roldan_Maximum_of_a_semigroup_complementary.tex`:
  - Abstract & §1 (lines 64–65, 73): `isGreatest_NA`, `gt_1674_mem_A`, `infinite_A`, `unbounded_A`.
  - §2.11 final bound $M = \max\{N_m : 1 \le m \le 11\} = 1674$ (lines 479–488):
    `le_1674_of_mem_NA`, `isGreatest_NA`, `gt_1674_mem_A`, `ge_1675_mem_A`.
  - §2.11 Table 1 (lines 490–531): `table1InA`, `mem_A_iff_table1InA`,
    `one_not_mem_A`, `eight_not_mem_A`, `three_hundred_ten_mem_A`,
    `four_hundred_eightyNine_not_mem_A`, `eight_hundred_sixteen_not_mem_A`.
  - §3 Conclusion bounded-$a$ remark (lines 545–547): `two_pow_ten_mul_succ_not_mem_restrictedA`,
    `exists_strictMono_two_pow_not_mem_restrictedA`, `infinite_compl_restrictedA_ten`.

## Formalization Notes

- In Table 1 (lines 490–528):
  - Row $[1, 100]$ (line 494) includes $1, 8, 11$ (elements of
    $\mathrm{Per}(F_4) = \mathcal{A} \cup \{1, 8, 11\}$), whereas $1, 8, 11 \notin \mathcal{A}$
    (`one_not_mem_A`, `eight_not_mem_A`, `eleven_not_mem_A`).
  - Row $[301, 400]$ (lines 502–505) omits $310 = 10 \cdot 9 + 11 \cdot 20 \in \mathcal{A}$
    (`three_hundred_ten_mem_A`).
  - Row $[401, 500]$ (lines 507–509) omits $489$ from $\mathcal{NA} \cap [401, 500]$,
    although $489 \notin \mathcal{A}$ (`four_hundred_eightyNine_not_mem_A`, matching line 348).
  - Row $[801, 900]$ (line 518) omits $816$ from $\mathcal{NA} \cap [801, 900]$,
    although $816 \notin \mathcal{A}$ (`eight_hundred_sixteen_not_mem_A`, matching line 435).
- In Section 3 (line 547), the source prints $1 \ge a \ge 10$ (an empty range) instead of
  $1 \le a \le 10$ and writes $2^{n_j} \notin \mathcal{A}$ for the restricted subset;
  `restrictedA 10` formalizes the intended $1 \le a \le 10$ condition.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2108_02004

/-! ### Subsection 2.11: Global maximum $M = \max(\mathcal{NA}) = 1674$ -/

private lemma le_1674_of_mem_NA_of_ge_100 {n : ℕ} (hn100 : 100 ≤ n) (hnNA : n ∈ NA) :
    n ≤ 1674 := by
  rcases mem_posMultiplesOfEleven_or_residueClass hn100 with h11 | ⟨m, hm, hCm⟩
  · have hle := isGreatest_posMultiplesOfEleven_NA.2 ⟨h11, hnNA⟩
    omega
  · rw [Finset.mem_Icc] at hm
    rcases hm with ⟨hm1, hm10⟩
    interval_cases m
    · have hle := isGreatest_NA_inter_C1.2 ⟨hnNA, hCm⟩
      omega
    · have hle := isGreatest_NA_inter_C2.2 ⟨hnNA, hCm⟩
      omega
    · have hle := isGreatest_NA_inter_C3.2 ⟨hnNA, hCm⟩
      omega
    · have hle := isGreatest_NA_inter_C4.2 ⟨hnNA, hCm⟩
      omega
    · have hle := isGreatest_NA_inter_C5.2 ⟨hnNA, hCm⟩
      omega
    · have hle := isGreatest_NA_inter_C6.2 ⟨hnNA, hCm⟩
      omega
    · have hle := isGreatest_NA_inter_C7.2 ⟨hnNA, hCm⟩
      omega
    · have hle := isGreatest_NA_inter_C8.2 ⟨hnNA, hCm⟩
      omega
    · have hle := isGreatest_NA_inter_C9.2 ⟨hnNA, hCm⟩
      omega
    · have hle := isGreatest_NA_inter_C10.2 ⟨hnNA, hCm⟩
      omega

/-- **Subsection 2.11**: Every natural number $n \in \mathcal{NA}$ satisfies $n \le 1674$. -/
theorem le_1674_of_mem_NA {n : ℕ} (hnNA : n ∈ NA) : n ≤ 1674 := by
  by_cases hn100 : 100 ≤ n
  · exact le_1674_of_mem_NA_of_ge_100 hn100 hnNA
  · omega

/-- **Abstract / Section 1 / Subsection 2.11**: Every natural number $n > 1674$ belongs to
$\mathcal{A}$. -/
theorem gt_1674_mem_A {n : ℕ} (hgt : 1674 < n) : n ∈ A := by
  by_contra hnotA
  have hnNA : n ∈ NA := (mem_NA_iff n).mpr hnotA
  have hle := le_1674_of_mem_NA hnNA
  omega

/-- Every natural number $n \ge 1675$ belongs to $\mathcal{A}$. -/
theorem ge_1675_mem_A {n : ℕ} (hge : 1675 ≤ n) : n ∈ A :=
  gt_1674_mem_A (by omega)

/-- **Subsection 2.11**: $M = \max(\mathcal{NA}) = 1674$. -/
theorem isGreatest_NA : IsGreatest NA 1674 := by
  refine ⟨?_, fun n hn => le_1674_of_mem_NA hn⟩
  rw [mem_NA_iff]
  decide

/-- The complement $\mathcal{NA} = \mathbb{N} \setminus \mathcal{A}$ is bounded above by $1674$. -/
theorem bddAbove_NA : BddAbove NA :=
  ⟨1674, fun _ hn => le_1674_of_mem_NA hn⟩

/-- The complement $\mathcal{NA} = \mathbb{N} \setminus \mathcal{A}$ is finite. -/
theorem finite_NA : NA.Finite :=
  (Set.finite_Iic 1674).subset fun _ hn => le_1674_of_mem_NA hn

/-- **Abstract / Section 1 / Section 3**: The set $\mathcal{A}$ is infinite. -/
theorem infinite_A : A.Infinite := by
  have huniv : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
  have hdiff : ((Set.univ : Set ℕ) \ NA).Infinite := huniv.sdiff finite_NA
  have heq : (Set.univ : Set ℕ) \ NA = A := by
    ext n
    simp [mem_NA_iff]
  rwa [heq] at hdiff

/-- **Abstract / Section 1 / Section 3**: The set $\mathcal{A}$ is unbounded above in
$\mathbb{N}$. -/
theorem unbounded_A (B : ℕ) : ∃ n ∈ A, B < n :=
  ⟨max B 1674 + 1, gt_1674_mem_A (by omega), by omega⟩

/-! ### Subsection 2.11: Table 1 (lines 490–528) verification for $1 \le n \le 1700$ -/

/-- Row-by-row boolean specification of $\mathcal{A} \cap [1, 1700]$ corresponding to the 13
interval rows of Table 1 (lines 490–528), with the four table discrepancies resolved:
`1, 8, 11` excluded in `[1, 100]`, `310` included in `[301, 400]`, `489` excluded in `[401, 500]`,
and `816` excluded in `[801, 900]`. -/
@[expose] def table1InA (n : ℕ) : Bool :=
  match (n - 1) / 100 with
  | 0 =>
    n ∈ ([43, 54, 65, 75, 76, 87, 97, 98] : List ℕ)
  | 1 =>
    n ∈ ([107, 109, 118, 119, 120, 131, 139, 140, 141, 142, 151, 153, 161, 163, 164, 171, 173,
      175, 182, 183, 184, 185, 186, 193, 197] : List ℕ)
  | 2 =>
    n ∈ ([203, 204, 205, 206, 207, 208, 217, 219, 226, 227, 229, 230, 235, 237, 239, 241, 246,
      247, 248, 249, 250, 251, 252, 257, 259, 263, 267, 268, 269, 271, 272, 273, 274, 279, 281,
      283, 285, 289, 290, 292, 293, 295, 296, 299] : List ℕ)
  | 3 =>
    n ∈ ([303, 305, 307, 310, 311, 312, 313, 314, 315, 316, 317, 318, 323, 329, 331, 332, 333,
      334, 335, 336, 337, 338, 339, 340, 343, 345, 347, 349, 351, 353, 355, 356, 358, 359, 361,
      362, 363, 365, 367, 369, 371, 373, 374, 376, 377, 379, 381, 382, 383, 384, 385, 389, 391,
      395, 396, 397, 398, 399, 400] : List ℕ)
  | 4 =>
    n ∉ ([408, 410, 412, 414, 416, 420, 423, 426, 430, 432, 434, 435, 436, 452, 453, 454, 455,
      456, 458, 473, 474, 476, 478, 480, 485, 486, 489, 490, 492, 496, 498, 500] : List ℕ)
  | 5 =>
    n ∉ ([518, 519, 520, 522, 525, 532, 540, 542, 544, 546, 552, 558, 562, 564, 584, 585, 586,
      590, 594, 595, 600] : List ℕ)
  | 6 =>
    n ∉ ([606, 608, 609, 612, 618, 624, 628, 650, 672, 678, 684, 686, 690, 700] : List ℕ)
  | 7 =>
    n ∉ ([702, 705, 710, 738, 744, 750, 756] : List ℕ)
  | 8 =>
    n ∉ ([804, 810, 816, 820, 826, 836, 840, 870, 876, 882] : List ℕ)
  | 9 =>
    n ∉ ([915, 918, 920, 930, 936, 942, 948, 980, 988] : List ℕ)
  | 10 =>
    n ∉ ([1002, 1008, 1020, 1026, 1030, 1068, 1074] : List ℕ)
  | 11 | 12 =>
    n ∉ ([1134, 1140, 1200, 1260, 1266, 1274, 1288] : List ℕ)
  | _ =>
    n ∉ ([1320, 1332, 1350, 1560, 1674] : List ℕ)

private lemma forall_Ico_table1_eq (lo len : ℕ)
    (h : (List.range len).all (fun i => isInA (lo + i) == table1InA (lo + i)) = true) :
    ∀ n, lo ≤ n → n < lo + len → (n ∈ A ↔ table1InA n = true) := by
  intro n hlo hhi
  rw [List.all_eq_true] at h
  have hi : n - lo < len := by omega
  have hp := beq_iff_eq.mp (h (n - lo) (List.mem_range.mpr hi))
  have hsum : lo + (n - lo) = n := by omega
  rw [hsum] at hp
  rw [← isInA_iff, hp]

/-- **Subsection 2.11, Table 1 (lines 490–528)**: Exact membership classification in
$\mathcal{A}$ for every $1 \le n \le 1700$. -/
theorem mem_A_iff_table1InA {n : ℕ} (hn1 : 1 ≤ n) (hn1700 : n ≤ 1700) :
    n ∈ A ↔ table1InA n = true := by
  have hcheck : ∀ m, 1 ≤ m → m < 1701 → (m ∈ A ↔ table1InA m = true) := by
    intro m hm1 hm1701
    by_cases h1 : m < 101
    · exact forall_Ico_table1_eq 1 100 (by decide) m hm1 h1
    · by_cases h2 : m < 201
      · exact forall_Ico_table1_eq 101 100 (by decide) m (by omega) h2
      · by_cases h3 : m < 301
        · exact forall_Ico_table1_eq 201 100 (by decide) m (by omega) h3
        · by_cases h4 : m < 401
          · exact forall_Ico_table1_eq 301 100 (by decide) m (by omega) h4
          · by_cases h5 : m < 501
            · exact forall_Ico_table1_eq 401 100 (by decide) m (by omega) h5
            · by_cases h6 : m < 601
              · exact forall_Ico_table1_eq 501 100 (by decide) m (by omega) h6
              · by_cases h7 : m < 701
                · exact forall_Ico_table1_eq 601 100 (by decide) m (by omega) h7
                · by_cases h8 : m < 801
                  · exact forall_Ico_table1_eq 701 100 (by decide) m (by omega) h8
                  · by_cases h9 : m < 901
                    · exact forall_Ico_table1_eq 801 100 (by decide) m (by omega) h9
                    · by_cases h10 : m < 1001
                      · exact forall_Ico_table1_eq 901 100 (by decide) m (by omega) h10
                      · by_cases h11 : m < 1101
                        · exact forall_Ico_table1_eq 1001 100 (by decide) m (by omega) h11
                        · by_cases h12 : m < 1151
                          · exact forall_Ico_table1_eq 1101 50 (by decide) m (by omega) h12
                          · by_cases h13 : m < 1201
                            · exact forall_Ico_table1_eq 1151 50 (by decide) m (by omega) h13
                            · by_cases h14 : m < 1251
                              · exact forall_Ico_table1_eq 1201 50 (by decide) m (by omega) h14
                              · by_cases h15 : m < 1301
                                · exact forall_Ico_table1_eq 1251 50 (by decide) m
                                    (by omega) h15
                                · by_cases h16 : m < 1351
                                  · exact forall_Ico_table1_eq 1301 50 (by decide) m
                                      (by omega) h16
                                  · by_cases h17 : m < 1401
                                    · exact forall_Ico_table1_eq 1351 50 (by decide) m
                                        (by omega) h17
                                    · by_cases h18 : m < 1451
                                      · exact forall_Ico_table1_eq 1401 50 (by decide) m
                                          (by omega) h18
                                      · by_cases h19 : m < 1501
                                        · exact forall_Ico_table1_eq 1451 50 (by decide) m
                                            (by omega) h19
                                        · by_cases h20 : m < 1551
                                          · exact forall_Ico_table1_eq 1501 50 (by decide) m
                                              (by omega) h20
                                          · by_cases h21 : m < 1601
                                            · exact forall_Ico_table1_eq 1551 50 (by decide) m
                                                (by omega) h21
                                            · by_cases h22 : m < 1651
                                              · exact forall_Ico_table1_eq 1601 50 (by decide) m
                                                  (by omega) h22
                                              · exact forall_Ico_table1_eq 1651 50 (by decide) m
                                                  (by omega) hm1701
  exact hcheck n hn1 (by omega)

/-- Counterexample to Table 1 (`[1, 100]`): $1 \notin \mathcal{A}$. -/
theorem one_not_mem_A : 1 ∉ A :=
  not_mem_A_of_lt_fortyThree (by omega)

/-- Counterexample to Table 1 (`[1, 100]`): $8 \notin \mathcal{A}$. -/
theorem eight_not_mem_A : 8 ∉ A :=
  not_mem_A_of_lt_fortyThree (by omega)

/-- Witness to Table 1 (`[301, 400]`): $310 = 10 \cdot 9 + 11 \cdot 20 \in \mathcal{A}$. -/
theorem three_hundred_ten_mem_A : 310 ∈ A :=
  mem_A_of_witness (a := 9) (b := 20) (by decide) (by omega) (by omega) rfl

/-- Counterexample to Table 1 (`[401, 500]`): $489 \notin \mathcal{A}$. -/
theorem four_hundred_eightyNine_not_mem_A : 489 ∉ A := by
  decide

/-- Counterexample to Table 1 (`[801, 900]`): $816 \notin \mathcal{A}$. -/
theorem eight_hundred_sixteen_not_mem_A : 816 ∉ A := by
  decide

/-! ### Section 3 (Conclusion): Bounded-$a$ restriction $1 \le a \le 10$ -/

private lemma two_pow_ten_mul_succ_mod_eleven : ∀ j : ℕ, 2 ^ (10 * (j + 1)) % 11 = 1
  | 0 => by norm_num
  | j + 1 => by
      have ih := two_pow_ten_mul_succ_mod_eleven j
      have hpow : 2 ^ (10 * (j + 2)) = 2 ^ (10 * (j + 1)) * 2 ^ 10 := by
        rw [← pow_add]
        ring_nf
      rw [hpow, Nat.mul_mod, ih]
      norm_num

/-- **Section 3 (Conclusion)**: Under the additional restriction $1 \le a \le 10$
(`restrictedA 10`), no power $2^{10(j+1)}$ ($j \ge 0$) belongs to $\mathcal{A}_{10}$, because
$2^{10(j+1)} \equiv 1 \pmod{11}$ forces $a = 10$ and $b$ even, violating $\gcd(a, b) = 1$. -/
theorem two_pow_ten_mul_succ_not_mem_restrictedA (j : ℕ) :
    2 ^ (10 * (j + 1)) ∉ restrictedA 10 := by
  rintro ⟨a, b, hcop, ha1, ha10, _, heq⟩
  have hmod := two_pow_ten_mul_succ_mod_eleven j
  rw [heq] at hmod
  have ha_eq : a = 10 := by omega
  have hdvd2_pow : 2 ∣ 2 ^ (10 * (j + 1)) := dvd_pow_self 2 (by omega)
  rw [heq] at hdvd2_pow
  have hdvd2_b : 2 ∣ b := by omega
  have hdvd2_gcd : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (by omega) hdvd2_b
  rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hdvd2_gcd
  omega

/-- **Section 3 (Conclusion)**: There exists a strictly increasing sequence $(n_j)_{j \ge 0}$ of
positive integers such that $2^{n_j} \notin \mathcal{A}_{10}$ ($1 \le a \le 10$). -/
theorem exists_strictMono_two_pow_not_mem_restrictedA :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ j, 0 < n j) ∧ ∀ j, 2 ^ (n j) ∉ restrictedA 10 :=
  ⟨fun j => 10 * (j + 1), fun _ _ hlt => by dsimp; omega, fun j => by dsimp; omega,
    two_pow_ten_mul_succ_not_mem_restrictedA⟩

/-- **Section 3 (Conclusion)**: The complement $\mathbb{N} \setminus \mathcal{A}_{10}$ of the
bounded-$a$ subset ($1 \le a \le 10$) is infinite. -/
theorem infinite_compl_restrictedA_ten : (Set.univ \ restrictedA 10).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun j => 2 ^ (10 * (j + 1))) ?_ ?_
  · intro i j hij
    have hpow := Nat.pow_right_injective (by omega : 2 ≤ 2) hij
    omega
  · intro j
    exact ⟨trivial, two_pow_ten_mul_succ_not_mem_restrictedA j⟩

end Papers.arxiv_2108_02004
