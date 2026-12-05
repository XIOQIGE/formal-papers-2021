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

public import Papers.arxiv_2108_02004.PrimesAndMultiples

/-!
# Maxima of $\mathcal{NA}$ in the Residue Classes $\mathcal{C}_1, \dots, \mathcal{C}_5$

Formalizes Subsections 2.1–2.5 of Antonio Linero-Bas and Daniel Nieves-Roldán,
*The maximum of the complementary of a semigroup with restricted conditions* (`arXiv:2108.02004v1`),
determining $N_m := \max(\mathcal{NA} \cap \mathcal{C}_m)$ for $m \in \{1, 2, 3, 4, 5\}$:

- $N_1 = \max(\mathcal{NA} \cap \mathcal{C}_1) = 32$ (§2.1, `isGreatest_NA_inter_C1`),
- $N_2 = \max(\mathcal{NA} \cap \mathcal{C}_2) = 1560$ (§2.2, `isGreatest_NA_inter_C2`),
- $N_3 = \max(\mathcal{NA} \cap \mathcal{C}_3) = 1350$ (§2.3, `isGreatest_NA_inter_C3`),
- $N_4 = \max(\mathcal{NA} \cap \mathcal{C}_4) = 1140$ (§2.4, `isGreatest_NA_inter_C4`),
- $N_5 = \max(\mathcal{NA} \cap \mathcal{C}_5) = 1260$ (§2.5, `isGreatest_NA_inter_C5`).

## Main declarations

- `mem_A_of_linear_family`: shared arithmetic-progression prime-sieving lemma underlying §2.2–§2.10;
  if $n = 10a_0 + 11b_0$ satisfies $b_0 \ge 32R + 2a_0 + 1$, $p = a_0 + 11R$ is a prime $\ge 43$
  in $\mathcal{A}$, and $n \ge 33p$, then $n \in \mathcal{A}$.
- `mem_A_residue_iff`: exact equivalence characterizing membership of $10m + 11b_0$
  ($1 \le m \le 10$) in $\mathcal{A}$ via shifted pairs $(m + 11r, b_0 - 10r)$ with
  $r \le b_0 / 32$.
- `isGreatest_NA_inter_C1`, `isGreatest_NA_inter_C2`, `isGreatest_NA_inter_C3`,
  `isGreatest_NA_inter_C4`, `isGreatest_NA_inter_C5`: exact maxima $N_1, \dots, N_5$ of
  $\mathcal{NA} \cap \mathcal{C}_m$ for $1 \le m \le 5$.

## Source correspondence

- Source file `Linero_Bas_Nieves_Roldan_Maximum_of_a_semigroup_complementary.tex`:
  - §2.1 (lines 203–204): `isGreatest_NA_inter_C1`.
  - §2.2, Eq. (`\ref{Eq:paraCaso2}`) (lines 206–247): `isGreatest_NA_inter_C2`.
  - §2.3, Eq. (`\ref{Eq:paraCaso3}`) (lines 249–283): `isGreatest_NA_inter_C3`.
  - §2.4, Eq. (`\ref{Eq:paraCaso4}`) (lines 285–310): `isGreatest_NA_inter_C4`.
  - §2.5, Eq. (`\ref{Eq:paraCaso5}`) (lines 312–335): `isGreatest_NA_inter_C5`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_02004

/-- Shared arithmetic-progression prime-sieving lemma for Subsections 2.2–2.10: given
$n = 10a_0 + 11b_0$ with $a_0 \ge 1$ and $b_0 \ge 32R + 2a_0 + 1$, consider the shifted pairs
$(a_0 + 11r, b_0 - 10r)$ for $0 \le r \le R$. Either some pair is coprime (giving
$n \in \mathcal{A}$ directly), or for $r = R$ the prime $p = a_0 + 11R \in \mathcal{A}$ ($p \ge 43$)
divides $n$; when $n \ge 33p$, Proposition 2(a) (`prime_mul_mem_A_of_ge_33`) then yields
$n \in \mathcal{A}$. -/
theorem mem_A_of_linear_family {n a₀ b₀ R : ℕ} (ha₀ : 1 ≤ a₀)
    (hb₀ : 32 * R + 2 * a₀ + 1 ≤ b₀) (hn : n = 10 * a₀ + 11 * b₀)
    (hp : Nat.Prime (a₀ + 11 * R)) (hp43 : 43 ≤ a₀ + 11 * R)
    (hpA : a₀ + 11 * R ∈ A) (h33 : 33 * (a₀ + 11 * R) ≤ n) : n ∈ A := by
  by_cases hcop : ∃ r ≤ R, Nat.Coprime (a₀ + 11 * r) (b₀ - 10 * r)
  · rcases hcop with ⟨r, hrR, hcop_r⟩
    refine mem_A_of_witness hcop_r (by omega) (by omega) ?_
    omega
  · push Not at hcop
    set p := a₀ + 11 * R
    have hnot_cop_R : ¬ Nat.Coprime p (b₀ - 10 * R) := hcop R (le_refl R)
    have hp_dvd_bR : p ∣ b₀ - 10 * R := (hp.dvd_iff_not_coprime).mpr hnot_cop_R
    have hn_eq_R : n = 10 * p + 11 * (b₀ - 10 * R) := by
      dsimp [p]
      omega
    have hp_dvd_n : p ∣ n := by
      rw [hn_eq_R]
      exact Nat.dvd_add (dvd_mul_left p 10) (dvd_mul_of_dvd_right hp_dvd_bR 11)
    rcases hp_dvd_n with ⟨q, hq_eq⟩
    have hq33 : 33 ≤ q :=
      Nat.le_of_mul_le_mul_left (by omega : p * 33 ≤ p * q) (by omega : 0 < p)
    rw [hq_eq]
    exact prime_mul_mem_A_of_ge_33 hp hp43 hpA hq33

/-- Characterization of membership in $\mathcal{A}$ for elements $10m + 11b_0 \in \mathcal{C}_m$
($1 \le m \le 10$): every representation $10a + 11b = 10m + 11b_0$ has $a = m + 11r$ and
$b = b_0 - 10r$ with $0 \le r \le b_0 / 32$. -/
theorem mem_A_residue_iff {m b₀ : ℕ} (hm1 : 1 ≤ m) (hm10 : m ≤ 10) :
    10 * m + 11 * b₀ ∈ A ↔
      ∃ r ∈ List.range (b₀ / 32 + 1),
        2 * (m + 11 * r) + 1 ≤ b₀ - 10 * r ∧ Nat.Coprime (m + 11 * r) (b₀ - 10 * r) := by
  constructor
  · rintro ⟨a, b, hcop, ha, hb, heq⟩
    have h11_sub : 11 ∣ 10 * a - 10 * m ∨ 11 ∣ 10 * m - 10 * a := by
      by_cases ham : m ≤ a
      · left
        exact ⟨b₀ - b, by omega⟩
      · right
        exact ⟨b - b₀, by omega⟩
    have ha_mod : a % 11 = m := by omega
    set r := a / 11
    have ha_eq : a = m + 11 * r := by omega
    have hb_eq : b = b₀ - 10 * r := by omega
    have hr_bound : r ≤ b₀ / 32 := by omega
    refine ⟨r, List.mem_range.mpr (by omega), ?_, ?_⟩
    · rw [← ha_eq, ← hb_eq]
      exact hb
    · rw [← ha_eq, ← hb_eq]
      exact hcop
  · rintro ⟨r, hrRng, hb, hcop⟩
    rw [List.mem_range] at hrRng
    refine mem_A_of_witness hcop (by omega) hb ?_
    omega

private lemma forall_Ico_of_list_all_low (lo len : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h : (List.range len).all (fun i => decide (P (lo + i))) = true) :
    ∀ n, lo ≤ n → n < lo + len → P n := by
  intro n hlo hhi
  rw [List.all_eq_true] at h
  have hi : n - lo < len := by omega
  have hp := of_decide_eq_true (h (n - lo) (List.mem_range.mpr hi))
  have hsum : lo + (n - lo) = n := by omega
  rwa [hsum] at hp

/-! ### Subsection 2.1: Class $\mathcal{C}_1 = \{10 + 11k \mid k \ge 0\}$, $N_1 = 32$ -/

/-- **Subsection 2.1**: $N_1 = \max(\mathcal{NA} \cap \mathcal{C}_1) = 32$. -/
theorem isGreatest_NA_inter_C1 : IsGreatest (NA ∩ residueClass 1) 32 := by
  refine ⟨⟨?_, ⟨2, rfl⟩⟩, ?_⟩
  · rw [mem_NA_iff]
    decide
  · rintro n ⟨hnNA, b, rfl⟩
    rw [mem_NA_iff] at hnNA
    by_cases hb3 : 3 ≤ b
    · exfalso
      exact hnNA (mem_A_of_witness (a := 1) (b := b) (Nat.coprime_one_left b)
        (by omega) (by omega) (by omega))
    · omega

/-! ### Subsection 2.2: Class $\mathcal{C}_2 = \{20 + 11k \mid k \ge 0\}$, $N_2 = 1560$ -/

/-- **Subsection 2.2**: $N_2 = \max(\mathcal{NA} \cap \mathcal{C}_2) = 1560$. -/
theorem isGreatest_NA_inter_C2 : IsGreatest (NA ∩ residueClass 2) 1560 := by
  refine ⟨⟨?_, ⟨140, rfl⟩⟩, ?_⟩
  · rw [mem_NA_iff]
    decide
  · rintro n ⟨hnNA, b, rfl⟩
    rw [mem_NA_iff] at hnNA
    by_cases hodd : b % 2 = 1
    · by_cases hb5 : 5 ≤ b
      · exfalso
        have hcop : Nat.Coprime 2 b := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)
        exact hnNA (mem_A_of_witness hcop (by omega) (by omega) (by omega))
      · omega
    · obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j := ⟨b / 2, by omega⟩
      by_cases hj613 : 613 ≤ j
      · exfalso
        apply hnNA
        have h409P : Nat.Prime 409 := (prime_iff_isPrimeB (by omega)).mpr (by decide)
        have h409A : 409 ∈ A := prime_ge_281_mem_A h409P (by omega)
        exact mem_A_of_linear_family (a₀ := 13) (b₀ := 2 * j - 10) (R := 36)
          (by omega) (by omega) (by omega) h409P (by omega) h409A (by omega)
      · have hcheck : ∀ m < 613,
            (∃ r ∈ List.range ((2 * m) / 32 + 1),
              2 * (2 + 11 * r) + 1 ≤ 2 * m - 10 * r ∧
              Nat.Coprime (2 + 11 * r) (2 * m - 10 * r)) ∨
            10 * 2 + 11 * (2 * m) ≤ 1560 := by
          intro m hm
          by_cases h1 : m < 160
          · exact forall_Ico_of_list_all_low 0 160
              (fun k => (∃ r ∈ List.range ((2 * k) / 32 + 1),
                2 * (2 + 11 * r) + 1 ≤ 2 * k - 10 * r ∧
                Nat.Coprime (2 + 11 * r) (2 * k - 10 * r)) ∨ 10 * 2 + 11 * (2 * k) ≤ 1560)
              (by decide) m (by omega) h1
          · by_cases h2 : m < 320
            · exact forall_Ico_of_list_all_low 160 160
                (fun k => (∃ r ∈ List.range ((2 * k) / 32 + 1),
                  2 * (2 + 11 * r) + 1 ≤ 2 * k - 10 * r ∧
                  Nat.Coprime (2 + 11 * r) (2 * k - 10 * r)) ∨ 10 * 2 + 11 * (2 * k) ≤ 1560)
                (by decide) m (by omega) h2
            · by_cases h3 : m < 480
              · exact forall_Ico_of_list_all_low 320 160
                  (fun k => (∃ r ∈ List.range ((2 * k) / 32 + 1),
                    2 * (2 + 11 * r) + 1 ≤ 2 * k - 10 * r ∧
                    Nat.Coprime (2 + 11 * r) (2 * k - 10 * r)) ∨ 10 * 2 + 11 * (2 * k) ≤ 1560)
                  (by decide) m (by omega) h3
              · exact forall_Ico_of_list_all_low 480 133
                  (fun k => (∃ r ∈ List.range ((2 * k) / 32 + 1),
                    2 * (2 + 11 * r) + 1 ≤ 2 * k - 10 * r ∧
                    Nat.Coprime (2 + 11 * r) (2 * k - 10 * r)) ∨ 10 * 2 + 11 * (2 * k) ≤ 1560)
                  (by decide) m (by omega) (by omega)
        rcases hcheck j (by omega) with hmem | hle
        · exact absurd ((mem_A_residue_iff (m := 2) (b₀ := 2 * j) (by omega) (by omega)).mpr hmem)
            hnNA
        · exact hle

/-! ### Subsection 2.3: Class $\mathcal{C}_3 = \{30 + 11k \mid k \ge 0\}$, $N_3 = 1350$ -/

/-- **Subsection 2.3**: $N_3 = \max(\mathcal{NA} \cap \mathcal{C}_3) = 1350$. -/
theorem isGreatest_NA_inter_C3 : IsGreatest (NA ∩ residueClass 3) 1350 := by
  refine ⟨⟨?_, ⟨120, rfl⟩⟩, ?_⟩
  · rw [mem_NA_iff]
    decide
  · rintro n ⟨hnNA, b, rfl⟩
    rw [mem_NA_iff] at hnNA
    by_cases hmod3 : b % 3 ≠ 0
    · by_cases hb7 : 7 ≤ b
      · exfalso
        have hcop : Nat.Coprime 3 b :=
          (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
            (fun hdvd => hmod3 (Nat.mod_eq_zero_of_dvd hdvd))
        exact hnNA (mem_A_of_witness hcop (by omega) (by omega) (by omega))
      · omega
    · obtain ⟨j, rfl⟩ : ∃ j, b = 3 * j := ⟨b / 3, by omega⟩
      by_cases hj311 : 311 ≤ j
      · exfalso
        apply hnNA
        have h311P : Nat.Prime 311 := (prime_iff_isPrimeB (by omega)).mpr (by decide)
        have h311A : 311 ∈ A := prime_ge_281_mem_A h311P (by omega)
        exact mem_A_of_linear_family (a₀ := 14) (b₀ := 3 * j - 10) (R := 27)
          (by omega) (by omega) (by omega) h311P (by omega) h311A (by omega)
      · have hcheck : ∀ m < 311,
            (∃ r ∈ List.range ((3 * m) / 32 + 1),
              2 * (3 + 11 * r) + 1 ≤ 3 * m - 10 * r ∧
              Nat.Coprime (3 + 11 * r) (3 * m - 10 * r)) ∨
            10 * 3 + 11 * (3 * m) ≤ 1350 := by
          intro m hm
          by_cases h1 : m < 160
          · exact forall_Ico_of_list_all_low 0 160
              (fun k => (∃ r ∈ List.range ((3 * k) / 32 + 1),
                2 * (3 + 11 * r) + 1 ≤ 3 * k - 10 * r ∧
                Nat.Coprime (3 + 11 * r) (3 * k - 10 * r)) ∨ 10 * 3 + 11 * (3 * k) ≤ 1350)
              (by decide) m (by omega) h1
          · exact forall_Ico_of_list_all_low 160 151
              (fun k => (∃ r ∈ List.range ((3 * k) / 32 + 1),
                2 * (3 + 11 * r) + 1 ≤ 3 * k - 10 * r ∧
                Nat.Coprime (3 + 11 * r) (3 * k - 10 * r)) ∨ 10 * 3 + 11 * (3 * k) ≤ 1350)
              (by decide) m (by omega) (by omega)
        rcases hcheck j (by omega) with hmem | hle
        · exact absurd ((mem_A_residue_iff (m := 3) (b₀ := 3 * j) (by omega) (by omega)).mpr hmem)
            hnNA
        · exact hle

/-! ### Subsection 2.4: Class $\mathcal{C}_4 = \{40 + 11k \mid k \ge 0\}$, $N_4 = 1140$ -/

/-- **Subsection 2.4**: $N_4 = \max(\mathcal{NA} \cap \mathcal{C}_4) = 1140$. -/
theorem isGreatest_NA_inter_C4 : IsGreatest (NA ∩ residueClass 4) 1140 := by
  refine ⟨⟨?_, ⟨100, rfl⟩⟩, ?_⟩
  · rw [mem_NA_iff]
    decide
  · rintro n ⟨hnNA, b, rfl⟩
    rw [mem_NA_iff] at hnNA
    by_cases hodd : b % 2 = 1
    · by_cases hb9 : 9 ≤ b
      · exfalso
        have hcop : Nat.Coprime 4 b := by
          have h2 : Nat.Coprime 2 b := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)
          simpa using h2.pow_left 2
        exact hnNA (mem_A_of_witness hcop (by omega) (by omega) (by omega))
      · omega
    · obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j := ⟨b / 2, by omega⟩
      by_cases hj549 : 549 ≤ j
      · exfalso
        apply hnNA
        have h367P : Nat.Prime 367 := (prime_iff_isPrimeB (by omega)).mpr (by decide)
        have h367A : 367 ∈ A := prime_ge_281_mem_A h367P (by omega)
        exact mem_A_of_linear_family (a₀ := 15) (b₀ := 2 * j - 10) (R := 32)
          (by omega) (by omega) (by omega) h367P (by omega) h367A (by omega)
      · have hcheck : ∀ m < 549,
            (∃ r ∈ List.range ((2 * m) / 32 + 1),
              2 * (4 + 11 * r) + 1 ≤ 2 * m - 10 * r ∧
              Nat.Coprime (4 + 11 * r) (2 * m - 10 * r)) ∨
            10 * 4 + 11 * (2 * m) ≤ 1140 := by
          intro m hm
          by_cases h1 : m < 140
          · exact forall_Ico_of_list_all_low 0 140
              (fun k => (∃ r ∈ List.range ((2 * k) / 32 + 1),
                2 * (4 + 11 * r) + 1 ≤ 2 * k - 10 * r ∧
                Nat.Coprime (4 + 11 * r) (2 * k - 10 * r)) ∨ 10 * 4 + 11 * (2 * k) ≤ 1140)
              (by decide) m (by omega) h1
          · by_cases h2 : m < 280
            · exact forall_Ico_of_list_all_low 140 140
                (fun k => (∃ r ∈ List.range ((2 * k) / 32 + 1),
                  2 * (4 + 11 * r) + 1 ≤ 2 * k - 10 * r ∧
                  Nat.Coprime (4 + 11 * r) (2 * k - 10 * r)) ∨ 10 * 4 + 11 * (2 * k) ≤ 1140)
                (by decide) m (by omega) h2
            · by_cases h3 : m < 420
              · exact forall_Ico_of_list_all_low 280 140
                  (fun k => (∃ r ∈ List.range ((2 * k) / 32 + 1),
                    2 * (4 + 11 * r) + 1 ≤ 2 * k - 10 * r ∧
                    Nat.Coprime (4 + 11 * r) (2 * k - 10 * r)) ∨ 10 * 4 + 11 * (2 * k) ≤ 1140)
                  (by decide) m (by omega) h3
              · exact forall_Ico_of_list_all_low 420 129
                  (fun k => (∃ r ∈ List.range ((2 * k) / 32 + 1),
                    2 * (4 + 11 * r) + 1 ≤ 2 * k - 10 * r ∧
                    Nat.Coprime (4 + 11 * r) (2 * k - 10 * r)) ∨ 10 * 4 + 11 * (2 * k) ≤ 1140)
                  (by decide) m (by omega) (by omega)
        rcases hcheck j (by omega) with hmem | hle
        · exact absurd ((mem_A_residue_iff (m := 4) (b₀ := 2 * j) (by omega) (by omega)).mpr hmem)
            hnNA
        · exact hle

/-! ### Subsection 2.5: Class $\mathcal{C}_5 = \{50 + 11k \mid k \ge 0\}$, $N_5 = 1260$ -/

/-- **Subsection 2.5**: $N_5 = \max(\mathcal{NA} \cap \mathcal{C}_5) = 1260$. -/
theorem isGreatest_NA_inter_C5 : IsGreatest (NA ∩ residueClass 5) 1260 := by
  refine ⟨⟨?_, ⟨110, rfl⟩⟩, ?_⟩
  · rw [mem_NA_iff]
    decide
  · rintro n ⟨hnNA, b, rfl⟩
    rw [mem_NA_iff] at hnNA
    by_cases hmod5 : b % 5 ≠ 0
    · by_cases hb11 : 11 ≤ b
      · exfalso
        have hcop : Nat.Coprime 5 b :=
          (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
            (fun hdvd => hmod5 (Nat.mod_eq_zero_of_dvd hdvd))
        exact hnNA (mem_A_of_witness hcop (by omega) (by omega) (by omega))
      · omega
    · obtain ⟨j, rfl⟩ : ∃ j, b = 5 * j := ⟨b / 5, by omega⟩
      by_cases hj161 : 161 ≤ j
      · exfalso
        apply hnNA
        have h269P : Nat.Prime 269 := (prime_iff_isPrimeB (by omega)).mpr (by decide)
        have h269A : 269 ∈ A :=
          (primes_le_401_mem_A_iff h269P (by omega)).mpr (by decide)
        exact mem_A_of_linear_family (a₀ := 27) (b₀ := 5 * j - 20) (R := 22)
          (by omega) (by omega) (by omega) h269P (by omega) h269A (by omega)
      · have hcheck := forall_Ico_of_list_all_low 0 161
          (fun k => (∃ r ∈ List.range ((5 * k) / 32 + 1),
            2 * (5 + 11 * r) + 1 ≤ 5 * k - 10 * r ∧
            Nat.Coprime (5 + 11 * r) (5 * k - 10 * r)) ∨ 10 * 5 + 11 * (5 * k) ≤ 1260)
          (by decide) j (by omega) (by omega)
        rcases hcheck with hmem | hle
        · exact absurd ((mem_A_residue_iff (m := 5) (b₀ := 5 * j) (by omega) (by omega)).mpr hmem)
            hnNA
        · exact hle

end Papers.arxiv_2108_02004
