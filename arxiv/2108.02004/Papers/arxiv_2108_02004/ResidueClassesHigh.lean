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

public import Papers.arxiv_2108_02004.ResidueClassesLow

/-!
# Maxima of $\mathcal{NA}$ in the Residue Classes $\mathcal{C}_6, \dots, \mathcal{C}_{10}$

Formalizes Subsections 2.6–2.10 of Antonio Linero-Bas and Daniel Nieves-Roldán,
*The maximum of the complementary of a semigroup with restricted conditions* (`arXiv:2108.02004v1`),
determining $N_m := \max(\mathcal{NA} \cap \mathcal{C}_m)$ for $m \in \{6, 7, 8, 9, 10\}$:

- $N_6 = \max(\mathcal{NA} \cap \mathcal{C}_6) = 918$ (§2.6, `isGreatest_NA_inter_C6`),
- $N_7 = \max(\mathcal{NA} \cap \mathcal{C}_7) = 840$ (§2.7, `isGreatest_NA_inter_C7`),
- $N_8 = \max(\mathcal{NA} \cap \mathcal{C}_8) = 1026$ (§2.8, `isGreatest_NA_inter_C8`),
- $N_9 = \max(\mathcal{NA} \cap \mathcal{C}_9) = 1674$ (§2.9, `isGreatest_NA_inter_C9`),
- $N_{10} = \max(\mathcal{NA} \cap \mathcal{C}_{10}) = 1332$ (§2.10, `isGreatest_NA_inter_C10`).

## Main declarations

- `isGreatest_NA_inter_C6`, `isGreatest_NA_inter_C7`, `isGreatest_NA_inter_C8`,
  `isGreatest_NA_inter_C9`, `isGreatest_NA_inter_C10`: exact maxima $N_6, \dots, N_{10}$ of
  $\mathcal{NA} \cap \mathcal{C}_m$ for $6 \le m \le 10$.

## Source correspondence

- Source file `Linero_Bas_Nieves_Roldan_Maximum_of_a_semigroup_complementary.tex`:
  - §2.6, Eq. (`\ref{Eq:paraCaso6}`) (lines 337–367): `isGreatest_NA_inter_C6`.
  - §2.7, Eq. (`\ref{Eq:paraCaso7}`) (lines 369–393): `isGreatest_NA_inter_C7`.
  - §2.8, Eq. (`\ref{Eq:paraCaso8}`) (lines 395–423): `isGreatest_NA_inter_C8`.
  - §2.9, Eq. (`\ref{Eq:paraCaso9}`) (lines 425–443): `isGreatest_NA_inter_C9`.
  - §2.10, Eq. (`\ref{Eq:paraCaso10}`) (lines 445–477): `isGreatest_NA_inter_C10`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_02004

private lemma forall_Ico_of_list_all_high (lo len : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h : (List.range len).all (fun i => decide (P (lo + i))) = true) :
    ∀ n, lo ≤ n → n < lo + len → P n := by
  intro n hlo hhi
  rw [List.all_eq_true] at h
  have hi : n - lo < len := by omega
  have hp := of_decide_eq_true (h (n - lo) (List.mem_range.mpr hi))
  have hsum : lo + (n - lo) = n := by omega
  rwa [hsum] at hp

/-! ### Subsection 2.6: Class $\mathcal{C}_6 = \{60 + 11k \mid k \ge 0\}$, $N_6 = 918$ -/

/-- **Subsection 2.6**: $N_6 = \max(\mathcal{NA} \cap \mathcal{C}_6) = 918$. -/
theorem isGreatest_NA_inter_C6 : IsGreatest (NA ∩ residueClass 6) 918 := by
  refine ⟨⟨?_, ⟨78, rfl⟩⟩, ?_⟩
  · rw [mem_NA_iff]
    decide
  · rintro n ⟨hnNA, b, rfl⟩
    rw [mem_NA_iff] at hnNA
    by_cases hb574 : 574 ≤ b
    · exfalso
      apply hnNA
      have h193P : Nat.Prime 193 := (prime_iff_isPrimeB (by omega)).mpr (by decide)
      have h193A : 193 ∈ A := (primes_le_401_mem_A_iff h193P (by omega)).mpr (by decide)
      exact mem_A_of_linear_family (a₀ := 6) (b₀ := b) (R := 17)
        (by omega) (by omega) (by omega) h193P (by omega) h193A (by omega)
    · have hcheck : ∀ m < 574,
          (∃ r ∈ List.range (m / 32 + 1),
            2 * (6 + 11 * r) + 1 ≤ m - 10 * r ∧
            Nat.Coprime (6 + 11 * r) (m - 10 * r)) ∨
          10 * 6 + 11 * m ≤ 918 := by
        intro m hm
        by_cases h1 : m < 150
        · exact forall_Ico_of_list_all_high 0 150
            (fun k => (∃ r ∈ List.range (k / 32 + 1),
              2 * (6 + 11 * r) + 1 ≤ k - 10 * r ∧
              Nat.Coprime (6 + 11 * r) (k - 10 * r)) ∨ 10 * 6 + 11 * k ≤ 918)
            (by decide) m (by omega) h1
        · by_cases h2 : m < 300
          · exact forall_Ico_of_list_all_high 150 150
              (fun k => (∃ r ∈ List.range (k / 32 + 1),
                2 * (6 + 11 * r) + 1 ≤ k - 10 * r ∧
                Nat.Coprime (6 + 11 * r) (k - 10 * r)) ∨ 10 * 6 + 11 * k ≤ 918)
              (by decide) m (by omega) h2
          · by_cases h3 : m < 450
            · exact forall_Ico_of_list_all_high 300 150
                (fun k => (∃ r ∈ List.range (k / 32 + 1),
                  2 * (6 + 11 * r) + 1 ≤ k - 10 * r ∧
                  Nat.Coprime (6 + 11 * r) (k - 10 * r)) ∨ 10 * 6 + 11 * k ≤ 918)
                (by decide) m (by omega) h3
            · exact forall_Ico_of_list_all_high 450 124
                (fun k => (∃ r ∈ List.range (k / 32 + 1),
                  2 * (6 + 11 * r) + 1 ≤ k - 10 * r ∧
                  Nat.Coprime (6 + 11 * r) (k - 10 * r)) ∨ 10 * 6 + 11 * k ≤ 918)
                (by decide) m (by omega) (by omega)
      rcases hcheck b (by omega) with hmem | hle
      · exact absurd ((mem_A_residue_iff (m := 6) (b₀ := b) (by omega) (by omega)).mpr hmem)
          hnNA
      · exact hle

/-! ### Subsection 2.7: Class $\mathcal{C}_7 = \{70 + 11k \mid k \ge 0\}$, $N_7 = 840$ -/

/-- **Subsection 2.7**: $N_7 = \max(\mathcal{NA} \cap \mathcal{C}_7) = 840$. -/
theorem isGreatest_NA_inter_C7 : IsGreatest (NA ∩ residueClass 7) 840 := by
  refine ⟨⟨?_, ⟨70, rfl⟩⟩, ?_⟩
  · rw [mem_NA_iff]
    decide
  · rintro n ⟨hnNA, b, rfl⟩
    rw [mem_NA_iff] at hnNA
    by_cases hmod7 : b % 7 ≠ 0
    · by_cases hb15 : 15 ≤ b
      · exfalso
        have hcop : Nat.Coprime 7 b :=
          (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
            (fun hdvd => hmod7 (Nat.mod_eq_zero_of_dvd hdvd))
        exact hnNA (mem_A_of_witness hcop (by omega) (by omega) (by omega))
      · omega
    · obtain ⟨j, rfl⟩ : ∃ j, b = 7 * j := ⟨b / 7, by omega⟩
      by_cases hj59 : 59 ≤ j
      · exfalso
        apply hnNA
        have h139P : Nat.Prime 139 := (prime_iff_isPrimeB (by omega)).mpr (by decide)
        have h139A : 139 ∈ A := (primes_le_401_mem_A_iff h139P (by omega)).mpr (by decide)
        exact mem_A_of_linear_family (a₀ := 18) (b₀ := 7 * j - 10) (R := 11)
          (by omega) (by omega) (by omega) h139P (by omega) h139A (by omega)
      · have hcheck := forall_Ico_of_list_all_high 0 59
          (fun k => (∃ r ∈ List.range ((7 * k) / 32 + 1),
            2 * (7 + 11 * r) + 1 ≤ 7 * k - 10 * r ∧
            Nat.Coprime (7 + 11 * r) (7 * k - 10 * r)) ∨ 10 * 7 + 11 * (7 * k) ≤ 840)
          (by decide) j (by omega) (by omega)
        rcases hcheck with hmem | hle
        · exact absurd ((mem_A_residue_iff (m := 7) (b₀ := 7 * j) (by omega) (by omega)).mpr hmem)
            hnNA
        · exact hle

/-! ### Subsection 2.8: Class $\mathcal{C}_8 = \{80 + 11k \mid k \ge 0\}$, $N_8 = 1026$ -/

/-- **Subsection 2.8**: $N_8 = \max(\mathcal{NA} \cap \mathcal{C}_8) = 1026$. -/
theorem isGreatest_NA_inter_C8 : IsGreatest (NA ∩ residueClass 8) 1026 := by
  refine ⟨⟨?_, ⟨86, rfl⟩⟩, ?_⟩
  · rw [mem_NA_iff]
    decide
  · rintro n ⟨hnNA, b, rfl⟩
    rw [mem_NA_iff] at hnNA
    by_cases hodd : b % 2 = 1
    · by_cases hb17 : 17 ≤ b
      · exfalso
        have hcop : Nat.Coprime 8 b := by
          have h2 : Nat.Coprime 2 b := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)
          simpa using h2.pow_left 3
        exact hnNA (mem_A_of_witness hcop (by omega) (by omega) (by omega))
      · omega
    · obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j := ⟨b / 2, by omega⟩
      by_cases hj157 : 157 ≤ j
      · exfalso
        apply hnNA
        have h107P : Nat.Prime 107 := (prime_iff_isPrimeB (by omega)).mpr (by decide)
        have h107A : 107 ∈ A := (primes_le_401_mem_A_iff h107P (by omega)).mpr (by decide)
        exact mem_A_of_linear_family (a₀ := 19) (b₀ := 2 * j - 10) (R := 8)
          (by omega) (by omega) (by omega) h107P (by omega) h107A (by omega)
      · have hcheck := forall_Ico_of_list_all_high 0 157
          (fun k => (∃ r ∈ List.range ((2 * k) / 32 + 1),
            2 * (8 + 11 * r) + 1 ≤ 2 * k - 10 * r ∧
            Nat.Coprime (8 + 11 * r) (2 * k - 10 * r)) ∨ 10 * 8 + 11 * (2 * k) ≤ 1026)
          (by decide) j (by omega) (by omega)
        rcases hcheck with hmem | hle
        · exact absurd ((mem_A_residue_iff (m := 8) (b₀ := 2 * j) (by omega) (by omega)).mpr hmem)
            hnNA
        · exact hle

/-! ### Subsection 2.9: Class $\mathcal{C}_9 = \{90 + 11k \mid k \ge 0\}$, $N_9 = 1674$ -/

/-- **Subsection 2.9**: $N_9 = \max(\mathcal{NA} \cap \mathcal{C}_9) = 1674$. -/
theorem isGreatest_NA_inter_C9 : IsGreatest (NA ∩ residueClass 9) 1674 := by
  refine ⟨⟨?_, ⟨144, rfl⟩⟩, ?_⟩
  · rw [mem_NA_iff]
    decide
  · rintro n ⟨hnNA, b, rfl⟩
    rw [mem_NA_iff] at hnNA
    by_cases hmod3 : b % 3 ≠ 0
    · by_cases hb19 : 19 ≤ b
      · exfalso
        have hcop : Nat.Coprime 9 b := by
          have h3 : Nat.Coprime 3 b :=
            (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
              (fun hdvd => hmod3 (Nat.mod_eq_zero_of_dvd hdvd))
          simpa using h3.pow_left 2
        exact hnNA (mem_A_of_witness hcop (by omega) (by omega) (by omega))
      · omega
    · obtain ⟨j, rfl⟩ : ∃ j, b = 3 * j := ⟨b / 3, by omega⟩
      by_cases hj95 : 95 ≤ j
      · exfalso
        apply hnNA
        have h97P : Nat.Prime 97 := (prime_iff_isPrimeB (by omega)).mpr (by decide)
        have h97A : 97 ∈ A := (primes_le_401_mem_A_iff h97P (by omega)).mpr (by decide)
        exact mem_A_of_linear_family (a₀ := 9) (b₀ := 3 * j) (R := 8)
          (by omega) (by omega) (by omega) h97P (by omega) h97A (by omega)
      · have hcheck := forall_Ico_of_list_all_high 0 95
          (fun k => (∃ r ∈ List.range ((3 * k) / 32 + 1),
            2 * (9 + 11 * r) + 1 ≤ 3 * k - 10 * r ∧
            Nat.Coprime (9 + 11 * r) (3 * k - 10 * r)) ∨ 10 * 9 + 11 * (3 * k) ≤ 1674)
          (by decide) j (by omega) (by omega)
        rcases hcheck with hmem | hle
        · exact absurd ((mem_A_residue_iff (m := 9) (b₀ := 3 * j) (by omega) (by omega)).mpr hmem)
            hnNA
        · exact hle

/-! ### Subsection 2.10: Class $\mathcal{C}_{10} = \{100 + 11k \mid k \ge 0\}$, $N_{10} = 1332$ -/

/-- **Subsection 2.10**: $N_{10} = \max(\mathcal{NA} \cap \mathcal{C}_{10}) = 1332$. -/
theorem isGreatest_NA_inter_C10 : IsGreatest (NA ∩ residueClass 10) 1332 := by
  refine ⟨⟨?_, ⟨112, rfl⟩⟩, ?_⟩
  · rw [mem_NA_iff]
    decide
  · rintro n ⟨hnNA, b, rfl⟩
    rw [mem_NA_iff] at hnNA
    by_cases hodd : b % 2 = 1
    · by_cases hb85 : 85 ≤ b
      · exfalso
        have hcop : Nat.Coprime 32 (b - 20) := by
          have h2 : Nat.Coprime 2 (b - 20) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
          simpa using h2.pow_left 5
        exact hnNA (mem_A_of_witness hcop (by omega) (by omega) (by omega))
      · omega
    · obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j := ⟨b / 2, by omega⟩
      by_cases hj159 : 159 ≤ j
      · exfalso
        apply hnNA
        have h109P : Nat.Prime 109 := (prime_iff_isPrimeB (by omega)).mpr (by decide)
        have h109A : 109 ∈ A := (primes_le_401_mem_A_iff h109P (by omega)).mpr (by decide)
        exact mem_A_of_linear_family (a₀ := 10) (b₀ := 2 * j) (R := 9)
          (by omega) (by omega) (by omega) h109P (by omega) h109A (by omega)
      · have hcheck := forall_Ico_of_list_all_high 0 159
          (fun k => (∃ r ∈ List.range ((2 * k) / 32 + 1),
            2 * (10 + 11 * r) + 1 ≤ 2 * k - 10 * r ∧
            Nat.Coprime (10 + 11 * r) (2 * k - 10 * r)) ∨ 10 * 10 + 11 * (2 * k) ≤ 1332)
          (by decide) j (by omega) (by omega)
        rcases hcheck with hmem | hle
        · exact absurd ((mem_A_residue_iff (m := 10) (b₀ := 2 * j) (by omega) (by omega)).mpr hmem)
            hnNA
        · exact hle

end Papers.arxiv_2108_02004
