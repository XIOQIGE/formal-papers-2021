module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Soon-Mo Jung, "Hyers-Ulam stability of isometries on bounded domains",
arXiv:2105.00179 (v1), https://arxiv.org/abs/2105.00179.
Original paper copyright (c) 2021 Soon-Mo Jung, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or copyright holder is implied.
See README.md.
-/

public import Papers.arxiv_2105_00179.Defs
import Papers.arxiv_2105_00179.Preliminary
import Papers.arxiv_2105_00179.QRAndBenchmark

/-!
# Recurrence Coefficient Sequences and Theorem 3.1

This module constructs both the canonical `ε`-independent coefficient matrix `jungCoeff n`
(`4, 7, 5, 5, …` on the first subdiagonal and minimal quadratic-recurrence diagonal entries) and
the exact `ε`-dependent smallest-integer recurrence sequence `jungExactCoeff n ε` solving
eqs. (3.24) and (3.26) (main.tex:1364, 1432) in Section 3 of Soon-Mo Jung,
*Hyers-Ulam stability of isometries on bounded domains*, `arXiv:2105.00179v1`:

* `jungSubdiag`, `jungDiag`, `jungCoeff`: canonical `ε`-independent subdiagonal, diagonal, and
  lower-triangular matrix entries (`jungDiag 0 = 1`, `jungDiag 1 = 3`, `jungDiag 2 = 6`,
  `jungDiag 3 = 7`, `jungDiag 4 = 7`).
* `isJungCoeffSystem_jungCoeff`, `jungEpsUpperBound_jungCoeff_eq`: verification that
  `jungCoeff n` is an `IsJungCoeffSystem ε` for `n ≥ 2` and `0 < ε < jungEpsUpperBound _`,
  and `jungEpsUpperBound _ (jungCoeff n) = 1 / jungSigma (jungCoeff n)` for `n ≥ 3`.
* `jungCoeff_preliminary_triangular_bounds`, `exists_preliminary_triangular_bounds`:
  Theorem 3.1 (main.tex:783) for `jungCoeff n`.
* `jungExactPair`, `jungExactDiag`, `jungExactSubdiag`, `jungExactCoeff`: exact smallest-integer
  recurrence solving eqs. (3.24) and (3.26) at tolerance `ε`, with
  `isJungCoeffSystem_jungExactCoeff`, `jungExactCoeff_preliminary_triangular_bounds`, and
  `jungExactSubdiag_eq_four_of_small_eps`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2105_00179

private lemma sqrt_two_lt_twenty_nine_div_twenty : Real.sqrt 2 < 29 / 20 := by
  calc Real.sqrt 2 < Real.sqrt ((29 / 20 : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    _ = 29 / 20 := Real.sqrt_sq (by norm_num)

private lemma one_le_sqrt_two : (1 : ℝ) ≤ Real.sqrt 2 := by
  calc (1 : ℝ) = Real.sqrt (1 ^ 2) := (Real.sqrt_sq zero_le_one).symm
    _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)

private lemma sum_fin_subdiag_sq {n : ℕ} {c : Fin n → Fin n → ℕ} {seq : ℕ → ℕ} {m : ℕ}
    (hm : m < n) (hc : ∀ r : ℕ, (hr : r < m) → c ⟨r + 1, by omega⟩ ⟨r, by omega⟩ = seq r) :
    (∑ r : Fin m, (c ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩) ^ 2) =
      ∑ r ∈ Finset.range m, (seq r) ^ 2 := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hc r.1 r.isLt]

/-! ### 1. Canonical `ε`-independent subdiagonal and diagonal sequences -/

/-- Canonical `ε`-independent subdiagonal sequence `4, 7, 5, 5, …` (eq. (3.26), main.tex:1432). -/
def jungSubdiag : ℕ → ℕ
  | 0 => 4
  | 1 => 7
  | _ + 2 => 5

/-- Definitional unfolding of `jungSubdiag`. -/
theorem jungSubdiag_def :
    jungSubdiag = fun k : ℕ ↦ match k with
      | 0 => 4
      | 1 => 7
      | _ + 2 => 5 := by
  ext k; cases k with | zero => rfl | succ k => cases k <;> rfl

/-- Initial value `jungSubdiag 0 = 4` (`c_{21} = 4`). -/
@[simp, grind =]
theorem jungSubdiag_zero : jungSubdiag 0 = 4 := by rw [jungSubdiag_def]

/-- Second value `jungSubdiag 1 = 7` (`c_{32} = 7`). -/
@[simp, grind =]
theorem jungSubdiag_one : jungSubdiag 1 = 7 := by rw [jungSubdiag_def]

/-- Stabilization `jungSubdiag (k + 2) = 5` (`c_{(k+3)(k+2)} = 5`). -/
@[simp, grind =]
theorem jungSubdiag_add_two (k : ℕ) : jungSubdiag (k + 2) = 5 := by rw [jungSubdiag_def]

/-- Evaluation `jungSubdiag 2 = 5` (`c_{43} = 5`). -/
theorem jungSubdiag_two : jungSubdiag 2 = 5 := by rw [jungSubdiag_def]

/-- Evaluation `jungSubdiag 3 = 5` (`c_{54} = 5`). -/
theorem jungSubdiag_three : jungSubdiag 3 = 5 := by rw [jungSubdiag_def]

/-- For every `k ≥ 2`, `jungSubdiag k = 5`. -/
theorem jungSubdiag_eq_five_of_two_le {k : ℕ} (hk : 2 ≤ k) : jungSubdiag k = 5 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm, jungSubdiag_add_two]

/-- Every term of `jungSubdiag` satisfies `0 < jungSubdiag k ≤ 9` (Remark 3.1 (ii)). -/
theorem jungSubdiag_pos_and_le_nine (k : ℕ) : 0 < jungSubdiag k ∧ jungSubdiag k ≤ 9 := by
  rcases k with _ | _ | k <;> simp

/-- Every term of `jungSubdiag` is positive. -/
theorem jungSubdiag_pos (k : ℕ) : 0 < jungSubdiag k := (jungSubdiag_pos_and_le_nine k).1

/-- Every term of `jungSubdiag` is at most `9`. -/
theorem jungSubdiag_le_nine (k : ℕ) : jungSubdiag k ≤ 9 := (jungSubdiag_pos_and_le_nine k).2

/-- For every `S : ℕ`, there exists `c > 0` with `S ≤ (3 * c - 1) * (c - 1)`
(eq. (3.24), main.tex:1364). -/
theorem exists_diag_quadratic_witness (S : ℕ) :
    ∃ c : ℕ, 0 < c ∧ S ≤ (3 * c - 1) * (c - 1) := by
  refine ⟨S + 2, by omega, ?_⟩
  have h1 : S + 1 ≤ 3 * (S + 2) - 1 := by omega
  have h2 : 1 ≤ (S + 2) - 1 := by omega
  nlinarith

/-- Smallest positive integer `c_{jj}` satisfying `(3 c_{jj} - 1)(c_{jj} - 1) ≥ ∑_{r < j} s_r^2`
for `jungSubdiag` (eq. (3.24), main.tex:1364). -/
noncomputable def jungDiag (j : ℕ) : ℕ :=
  Nat.find (exists_diag_quadratic_witness (∑ r ∈ Finset.range j, (jungSubdiag r) ^ 2))

/-- Definitional unfolding of `jungDiag`. -/
theorem jungDiag_def (j : ℕ) :
    jungDiag j =
      Nat.find (exists_diag_quadratic_witness (∑ r ∈ Finset.range j, (jungSubdiag r) ^ 2)) := by
  rw [jungDiag]

/-- Every canonical diagonal coefficient `jungDiag j` is positive. -/
theorem jungDiag_pos (j : ℕ) : 0 < jungDiag j :=
  (Nat.find_spec (exists_diag_quadratic_witness _)).1

/-- Every canonical diagonal coefficient `jungDiag j` satisfies eq. (3.24) (main.tex:1364). -/
theorem jungDiag_spec (j : ℕ) :
    ∑ r ∈ Finset.range j, (jungSubdiag r) ^ 2 ≤ (3 * jungDiag j - 1) * (jungDiag j - 1) :=
  (Nat.find_spec (exists_diag_quadratic_witness _)).2

/-- Minimality of `jungDiag j` among positive integers satisfying eq. (3.24) (main.tex:1364). -/
theorem jungDiag_min {j c : ℕ} (hc : 0 < c)
    (hquad : ∑ r ∈ Finset.range j, (jungSubdiag r) ^ 2 ≤ (3 * c - 1) * (c - 1)) :
    jungDiag j ≤ c :=
  Nat.find_min' _ ⟨hc, hquad⟩

/-- Any positive integer `c < jungDiag j` fails eq. (3.24) (main.tex:1364). -/
theorem lt_sum_jungSubdiag_sq_of_lt_jungDiag {j c : ℕ} (hc : 0 < c) (hlt : c < jungDiag j) :
    (3 * c - 1) * (c - 1) < ∑ r ∈ Finset.range j, (jungSubdiag r) ^ 2 := by
  by_contra hle
  exact not_le_of_gt hlt (jungDiag_min hc (not_lt.mp hle))

private lemma sum_range_sq_values :
    (∑ r ∈ Finset.range 1, (jungSubdiag r) ^ 2 = 16) ∧
    (∑ r ∈ Finset.range 2, (jungSubdiag r) ^ 2 = 65) ∧
    (∑ r ∈ Finset.range 3, (jungSubdiag r) ^ 2 = 90) ∧
    (∑ r ∈ Finset.range 4, (jungSubdiag r) ^ 2 = 115) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    jungSubdiag_zero, jungSubdiag_one, jungSubdiag_two, jungSubdiag_three]
  decide

private lemma jungDiag_eq_of_sum_eq {j S c : ℕ}
    (hS : ∑ r ∈ Finset.range j, (jungSubdiag r) ^ 2 = S) (hc : 0 < c)
    (hupper : S ≤ (3 * c - 1) * (c - 1))
    (hlower : ∀ m : ℕ, 0 < m → m < c → (3 * m - 1) * (m - 1) < S) :
    jungDiag j = c := by
  have hle : jungDiag j ≤ c := jungDiag_min hc (hS ▸ hupper)
  have hge : c ≤ jungDiag j := by
    by_contra hlt
    have hspec := jungDiag_spec j
    rw [hS] at hspec
    exact not_lt_of_ge hspec (hlower (jungDiag j) (jungDiag_pos j) (not_le.mp hlt))
  omega

/-- Evaluation `jungDiag 0 = 1` (`c_{11} = 1`). -/
@[simp, grind =]
theorem jungDiag_zero : jungDiag 0 = 1 :=
  jungDiag_eq_of_sum_eq (S := 0) (by simp) (by decide) (by decide) (fun m hm hlt ↦ by omega)

/-- Evaluation `jungDiag 1 = 3` (`c_{22} = 3`). -/
@[simp, grind =]
theorem jungDiag_one : jungDiag 1 = 3 :=
  jungDiag_eq_of_sum_eq sum_range_sq_values.1 (by decide) (by decide)
    (fun m hm hlt ↦ by interval_cases m <;> omega)

/-- Evaluation `jungDiag 2 = 6` (`c_{33} = 6`). -/
@[simp, grind =]
theorem jungDiag_two : jungDiag 2 = 6 :=
  jungDiag_eq_of_sum_eq sum_range_sq_values.2.1 (by decide) (by decide)
    (fun m hm hlt ↦ by interval_cases m <;> omega)

/-- Evaluation `jungDiag 3 = 7` (`c_{44} = 7`). -/
@[simp, grind =]
theorem jungDiag_three : jungDiag 3 = 7 :=
  jungDiag_eq_of_sum_eq sum_range_sq_values.2.2.1 (by decide) (by decide)
    (fun m hm hlt ↦ by interval_cases m <;> omega)

/-- Evaluation `jungDiag 4 = 7` (`c_{55} = 7`). -/
@[simp, grind =]
theorem jungDiag_four : jungDiag 4 = 7 :=
  jungDiag_eq_of_sum_eq sum_range_sq_values.2.2.2 (by decide) (by decide)
    (fun m hm hlt ↦ by interval_cases m <;> omega)

/-! ### 2. Canonical `ε`-independent coefficient matrix `jungCoeff` -/

/-- Canonical `ε`-independent `n × n` lower-triangular coefficient matrix
(Theorem 3.1, main.tex:783). -/
noncomputable def jungCoeff (n : ℕ) (i j : Fin n) : ℕ :=
  if j < i then jungSubdiag j else if i = j then jungDiag i else 0

/-- Definitional unfolding of `jungCoeff`. -/
theorem jungCoeff_def (n : ℕ) (i j : Fin n) :
    jungCoeff n i j = if j < i then jungSubdiag j else if i = j then jungDiag i else 0 := by
  rw [jungCoeff]

/-- Below the diagonal (`j < i`), `jungCoeff n i j = jungSubdiag j`. -/
@[simp, grind =]
theorem jungCoeff_of_lt {n : ℕ} {i j : Fin n} (hji : j < i) :
    jungCoeff n i j = jungSubdiag j := by
  simp only [jungCoeff_def, hji, ↓reduceIte]

/-- On the diagonal (`i = j`), `jungCoeff n i i = jungDiag i`. -/
@[simp, grind =]
theorem jungCoeff_self {n : ℕ} (i : Fin n) : jungCoeff n i i = jungDiag i := by
  simp only [jungCoeff_def, lt_irrefl i, ↓reduceIte]

/-- Above the diagonal (`i < j`), `jungCoeff n i j = 0`. -/
@[simp, grind =]
theorem jungCoeff_of_gt {n : ℕ} {i j : Fin n} (hij : i < j) : jungCoeff n i j = 0 := by
  simp only [jungCoeff_def, not_lt.mpr hij.le, hij.ne, ↓reduceIte]

/-- Every lower-triangular entry (`j ≤ i`) of `jungCoeff n` is positive. -/
theorem jungCoeff_pos {n : ℕ} {i j : Fin n} (hji : j ≤ i) : 0 < jungCoeff n i j := by
  rcases lt_or_eq_of_le hji with hlt | rfl
  · rw [jungCoeff_of_lt hlt]; exact jungSubdiag_pos j
  · rw [jungCoeff_self]; exact jungDiag_pos j

/-- Expression of `jungSigma (jungCoeff n)` as `∑ r ∈ Finset.range (n - 1), (jungSubdiag r) ^ 2`. -/
theorem jungSigma_jungCoeff_eq_sum_range (n : ℕ) :
    jungSigma (jungCoeff n) = ∑ r ∈ Finset.range (n - 1), (jungSubdiag r) ^ 2 := by
  rcases n with _ | n
  · simp [jungSigma_def]
  · rw [jungSigma_def]
    exact sum_fin_subdiag_sq (by omega) fun r _ ↦ jungCoeff_of_lt (by simp [Fin.lt_def])

private lemma ten_mul_jungDiag_le_sum_add_twenty_five {k : ℕ} (hk : 2 ≤ k) :
    10 * jungDiag k ≤ (∑ r ∈ Finset.range k, (jungSubdiag r) ^ 2) + 25 := by
  let S : ℕ := ∑ r ∈ Finset.range k, (jungSubdiag r) ^ 2
  have hS_ge : 65 ≤ S := by
    have hle := Finset.sum_le_sum_of_subset
      (f := fun r ↦ (jungSubdiag r) ^ 2) (Finset.range_mono hk)
    rw [sum_range_sq_values.2.1] at hle
    exact hle
  let c₀ : ℕ := (S + 25) / 10
  have hc₀_pos : 0 < c₀ := by omega
  have h10c₀ : S + 16 ≤ 10 * c₀ := by omega
  have hquad_int : (100 * (S : ℤ)) ≤ 100 * ((3 * (c₀ : ℤ) - 1) * ((c₀ : ℤ) - 1)) := by
    have hS_int : (65 : ℤ) ≤ (S : ℤ) := by exact_mod_cast hS_ge
    have h10_int : (S : ℤ) + 16 ≤ 10 * (c₀ : ℤ) := by exact_mod_cast h10c₀
    nlinarith
  have hquad_nat : S ≤ (3 * c₀ - 1) * (c₀ - 1) := by
    have h1 : 1 ≤ 3 * c₀ := by omega
    have h2 : 1 ≤ c₀ := hc₀_pos
    have h100 : 100 * S ≤ 100 * ((3 * c₀ - 1) * (c₀ - 1)) := by zify [h1, h2]; exact hquad_int
    omega
  have hdiag_le : jungDiag k ≤ c₀ := jungDiag_min hc₀_pos hquad_nat
  omega

private lemma jungSubdiag_rec_bound {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < jungEpsUpperBound hn (jungCoeff n)) (k : Fin (n - 1)) :
    0 < 1 - (jungCoeff n ⟨(k : ℕ), by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ) * ε ∧
      (4 + 2 * Real.sqrt 2 + ε +
          2 * (∑ r : Fin k,
            ((jungCoeff n ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩ : ℝ) ^ 2)) * ε) /
        (2 * (1 - (jungCoeff n ⟨(k : ℕ), by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ) * ε)) ≤
      (jungCoeff n ⟨(k : ℕ) + 1, by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ) := by
  obtain ⟨hε_sig, hε_diag, hε_12⟩ := lt_jungEpsUpperBound_iff.mp hε_lt
  let k₀ : Fin n := ⟨(k : ℕ), by omega⟩
  have hdiag_eq : jungCoeff n k₀ k₀ = jungDiag k := jungCoeff_self k₀
  have hsub_eq :
      jungCoeff n ⟨(k : ℕ) + 1, by omega⟩ ⟨(k : ℕ), by omega⟩ = jungSubdiag k :=
    jungCoeff_of_lt (by simp [Fin.lt_def])
  have hckk_pos : (0 : ℝ) < 2 * (jungDiag k : ℝ) := by
    have hp : (0 : ℝ) < jungDiag k := Nat.cast_pos.mpr (jungDiag_pos k)
    positivity
  have hckk_eps : (jungDiag k : ℝ) * ε < 1 / 2 := by
    have hdiag_k₀ := hε_diag k₀
    rw [hdiag_eq] at hdiag_k₀
    have hmul := (lt_div_iff₀' hckk_pos).mp hdiag_k₀
    linarith
  have hden_pos : 0 < 1 - (jungDiag k : ℝ) * ε := by linarith
  let S : ℕ := ∑ r ∈ Finset.range k, (jungSubdiag r) ^ 2
  have hsum_eq :
      (∑ r : Fin k, ((jungCoeff n ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩ : ℝ) ^ 2)) =
        (S : ℝ) := by
    have hnat := sum_fin_subdiag_sq (n := n) (c := jungCoeff n) (seq := jungSubdiag) (m := k.1)
      (by omega) fun r _ ↦ jungCoeff_of_lt (by simp [Fin.lt_def])
    exact_mod_cast hnat
  have hsig_pos : (0 : ℝ) < jungSigma (jungCoeff n) :=
    Nat.cast_pos.mpr (jungSigma_pos hn fun _ _ hji ↦ jungCoeff_pos hji)
  have hsig_eps : (jungSigma (jungCoeff n) : ℝ) * ε < 1 := (lt_div_iff₀' hsig_pos).mp hε_sig
  have hpart_next_le : S + (jungSubdiag k) ^ 2 ≤ jungSigma (jungCoeff n) := by
    rw [jungSigma_jungCoeff_eq_sum_range, ← Finset.sum_range_succ]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hpart_next_eps : ((S : ℝ) + ((jungSubdiag k : ℝ) ^ 2)) * ε < 1 := by
    have hcast : ((S : ℝ) + ((jungSubdiag k : ℝ) ^ 2)) ≤ (jungSigma (jungCoeff n) : ℝ) := by
      exact_mod_cast hpart_next_le
    nlinarith
  have hsqrt2 := sqrt_two_lt_twenty_nine_div_twenty
  refine ⟨by simpa [hdiag_eq] using hden_pos, ?_⟩
  rw [hdiag_eq, hsub_eq, hsum_eq, div_le_iff₀ (by linarith)]
  rcases hk_cases : (k : ℕ) with _ | _ | m
  · have hS0 : S = 0 := by simp [S, hk_cases]
    simp [hS0]; linarith
  · have hS1 : S = 16 := by simp only [S, hk_cases, sum_range_sq_values.1]
    have h65 : 65 * ε < 1 := by
      rw [hk_cases, jungSubdiag_one] at hpart_next_eps
      simp only [hS1, Nat.cast_ofNat] at hpart_next_eps
      linarith
    simp [hS1]; linarith
  · have hsub_m2 : jungSubdiag (m + 2) = 5 := jungSubdiag_add_two m
    have h10diag : 10 * (jungDiag (m + 2) : ℝ) ≤ (S : ℝ) + 25 := by
      have hnat := ten_mul_jungDiag_le_sum_add_twenty_five (k := m + 2) (by omega)
      have hS_m2 : ∑ r ∈ Finset.range (m + 2), (jungSubdiag r) ^ 2 = S := by simp [S, hk_cases]
      rw [hS_m2] at hnat
      exact_mod_cast hnat
    have hS25_eps : ((S : ℝ) + 25) * ε < 1 := by
      rw [hk_cases, hsub_m2] at hpart_next_eps
      norm_num at hpart_next_eps
      exact hpart_next_eps
    have hdiag_eps_10 : 10 * (jungDiag (m + 2) : ℝ) * ε < 1 := by nlinarith
    have hS_eps : (S : ℝ) * ε < 1 := by nlinarith
    rw [hsub_m2]; norm_num; linarith

/-- For every `n ≥ 2` and `0 < ε < jungEpsUpperBound hn (jungCoeff n)`, `jungCoeff n` satisfies
`IsJungCoeffSystem ε (jungCoeff n)`. -/
theorem isJungCoeffSystem_jungCoeff {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < jungEpsUpperBound hn (jungCoeff n)) :
    IsJungCoeffSystem ε (jungCoeff n) := by
  rw [isJungCoeffSystem_iff]
  refine ⟨fun _ _ hji ↦ jungCoeff_pos hji,
    fun i₁ i₂ j h₁ h₂ ↦ by rw [jungCoeff_of_lt h₁, jungCoeff_of_lt h₂],
    fun j hj ↦ ?_,
    fun k ↦ jungSubdiag_rec_bound hn hε_pos hε_lt k⟩
  rw [jungCoeff_self,
    sum_fin_subdiag_sq j.isLt fun r _ ↦ jungCoeff_of_lt (by simp [Fin.lt_def])]
  exact jungDiag_spec j

/-- For `n ≥ 3`, `jungEpsUpperBound _ (jungCoeff n) = 1 / (jungSigma (jungCoeff n) : ℝ)`. -/
theorem jungEpsUpperBound_jungCoeff_eq {n : ℕ} (hn : 3 ≤ n) :
    jungEpsUpperBound (by omega : 2 ≤ n) (jungCoeff n) = 1 / (jungSigma (jungCoeff n) : ℝ) := by
  have h65_le_sig : 65 ≤ jungSigma (jungCoeff n) := by
    rw [jungSigma_jungCoeff_eq_sum_range]
    have hle := Finset.sum_le_sum_of_subset (f := fun r ↦ (jungSubdiag r) ^ 2)
      (Finset.range_mono (by omega : 2 ≤ n - 1))
    rw [sum_range_sq_values.2.1] at hle
    exact hle
  refine jungEpsUpperBound_eq_one_div_jungSigma (by omega)
    (fun _ _ hji ↦ jungCoeff_pos hji) (by omega) fun i ↦ ?_
  rw [jungCoeff_self]
  rcases lt_or_ge (i : ℕ) 2 with hi2 | hi2
  · have hdi : jungDiag i ≤ 3 := by interval_cases (i : ℕ) <;> simp
    omega
  · have h10 := ten_mul_jungDiag_le_sum_add_twenty_five hi2
    have hSi_le : ∑ r ∈ Finset.range i, (jungSubdiag r) ^ 2 ≤ jungSigma (jungCoeff n) := by
      rw [jungSigma_jungCoeff_eq_sum_range]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    omega

/-- Evaluation `jungSigma (jungCoeff 4) = 90` (Example 5.1, main.tex:1752). -/
@[simp, grind =]
theorem jungSigma_jungCoeff_four : jungSigma (jungCoeff 4) = 90 := by
  rw [jungSigma_jungCoeff_eq_sum_range]; exact sum_range_sq_values.2.2.1

/-- Evaluation `jungSigma (jungCoeff 5) = 115` (Example 5.2, main.tex:1828). -/
@[simp, grind =]
theorem jungSigma_jungCoeff_five : jungSigma (jungCoeff 5) = 115 := by
  rw [jungSigma_jungCoeff_eq_sum_range]; exact sum_range_sq_values.2.2.2

/-- Evaluation `jungEpsUpperBound _ (jungCoeff 4) = 1 / 90` (Example 5.1, main.tex:1752). -/
@[simp, grind =]
theorem jungEpsUpperBound_jungCoeff_four :
    jungEpsUpperBound (by decide : 2 ≤ 4) (jungCoeff 4) = 1 / 90 := by
  rw [jungEpsUpperBound_jungCoeff_eq (by decide), jungSigma_jungCoeff_four]; norm_num

/-- Evaluation `jungEpsUpperBound _ (jungCoeff 5) = 1 / 115` (Example 5.2, main.tex:1828). -/
@[simp, grind =]
theorem jungEpsUpperBound_jungCoeff_five :
    jungEpsUpperBound (by decide : 2 ≤ 5) (jungCoeff 5) = 1 / 115 := by
  rw [jungEpsUpperBound_jungCoeff_eq (by decide), jungSigma_jungCoeff_five]; norm_num

/-! ### 3. Theorem 3.1 (main.tex:783) for `jungCoeff` -/

/-- **Preliminary coordinate bounds** (Theorem 3.1, main.tex:783; eq. (3.2), main.tex:807):
for `n ≥ 2`, `standardFrame n ⊆ D`, `f(0) = 0`, and `0 < ε < jungEpsUpperBound hn (jungCoeff n)`,
upper-triangularized basis-image coordinates `e' i j` (`e' i i ≥ 0`) satisfy
`-(jungCoeff n i j) * ε ≤ e' i j ≤ (jungCoeff n i j) * ε` for `j < i` and
`1 - (jungCoeff n i i) * ε ≤ e' i i ≤ 1 + ε`. -/
theorem jungCoeff_preliminary_triangular_bounds {n : ℕ} (hn : 2 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : standardFrame n ⊆ D)
    {ε : ℝ} {f : D → EuclideanSpace ℝ (Fin n)}
    (hf0 : f ⟨0, hD (zero_mem_standardFrame n)⟩ = 0)
    (hf : ∀ x (hx : x ∈ standardFrame n) y (hy : y ∈ standardFrame n),
      |‖f ⟨x, hD hx⟩ - f ⟨y, hD hy⟩‖ - ‖x - y‖| ≤ ε)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {e' : Fin n → Fin n → ℝ}
    (he' : ∀ i j : Fin n,
      (Matrix.toEuclideanLin P
        (f ⟨EuclideanSpace.single i 1, hD (single_mem_standardFrame i)⟩)).ofLp j =
        if j ≤ i then e' i j else 0)
    (hdiag_nonneg : ∀ i : Fin n, 0 ≤ e' i i)
    (hε_pos : 0 < ε) (hε_lt : ε < jungEpsUpperBound hn (jungCoeff n)) :
    (∀ i j : Fin n, j < i →
      -(jungCoeff n i j : ℝ) * ε ≤ e' i j ∧ e' i j ≤ (jungCoeff n i j : ℝ) * ε) ∧
    (∀ i : Fin n,
      1 - (jungCoeff n i i : ℝ) * ε ≤ e' i i ∧ e' i i ≤ 1 + ε) :=
  (isJungCoeffSystem_jungCoeff hn hε_pos hε_lt).triangular_coord_bounds
    hn hD hf0 hf hP he' hdiag_nonneg hε_pos hε_lt

/-- **Existential form of Theorem 3.1** (main.tex:783): for `n ≥ 3` and
`0 < ε < 1 / jungSigma (jungCoeff n)`, there exist an orthogonal matrix `P` and upper-triangular
basis-image coordinates `e'` satisfying `0 ≤ e' i i` and eq. (3.2) (main.tex:807) with respect to
`jungCoeff n`. -/
theorem exists_preliminary_triangular_bounds {n : ℕ} (hn : 3 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : standardFrame n ⊆ D)
    {ε : ℝ} {f : D → EuclideanSpace ℝ (Fin n)}
    (hf0 : f ⟨0, hD (zero_mem_standardFrame n)⟩ = 0)
    (hf : ∀ x (hx : x ∈ standardFrame n) y (hy : y ∈ standardFrame n),
      |‖f ⟨x, hD hx⟩ - f ⟨y, hD hy⟩‖ - ‖x - y‖| ≤ ε)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / (jungSigma (jungCoeff n) : ℝ)) :
    ∃ P ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ e' : Fin n → Fin n → ℝ,
      (∀ i j : Fin n,
        (Matrix.toEuclideanLin P
          (f ⟨EuclideanSpace.single i 1, hD (single_mem_standardFrame i)⟩)).ofLp j =
          if j ≤ i then e' i j else 0) ∧
      (∀ i : Fin n, 0 ≤ e' i i) ∧
      (∀ i j : Fin n, j < i →
        -(jungCoeff n i j : ℝ) * ε ≤ e' i j ∧ e' i j ≤ (jungCoeff n i j : ℝ) * ε) ∧
      (∀ i : Fin n,
        1 - (jungCoeff n i i : ℝ) * ε ≤ e' i i ∧ e' i i ≤ 1 + ε) := by
  obtain ⟨P, hP, e', he', hdiag_nonneg⟩ :=
    exists_orthogonal_basis_images_triangular (fun i ↦ hD (single_mem_standardFrame i)) f
  have hε_lt' : ε < jungEpsUpperBound (by omega : 2 ≤ n) (jungCoeff n) := by
    rwa [jungEpsUpperBound_jungCoeff_eq hn]
  obtain ⟨hoff, hdiag⟩ :=
    jungCoeff_preliminary_triangular_bounds (by omega : 2 ≤ n) hD hf0 hf hP he' hdiag_nonneg
      hε_pos hε_lt'
  exact ⟨P, hP, e', he', hdiag_nonneg, hoff, hdiag⟩

/-! ### 4. Exact smallest-integer recurrence (`jungExactSubdiag`, `jungExactDiag`,
  `jungExactCoeff`) -/

private noncomputable def jungExactSubdiagStep (ε : ℝ) (S d : ℕ) : ℕ := by
  classical
  exact if h : ∃ q : ℕ, 0 < q ∧
      (4 + 2 * Real.sqrt 2 + ε + 2 * (S : ℝ) * ε) / (2 * (1 - (d : ℝ) * ε)) ≤ (q : ℝ) then
    Nat.find h
  else 9

/-- Coupled strong-recursion step producing the smallest positive integers `(d_k, s_k)` solving
eqs. (3.24) and (3.26) (main.tex:1364, 1432) at index `k : ℕ` for tolerance `ε : ℝ`. -/
noncomputable def jungExactPair (ε : ℝ) : ℕ → ℕ × ℕ :=
  fun k ↦ @Nat.strongRecOn (fun _ ↦ ℕ × ℕ) k fun m ih ↦
    let S : ℕ := ∑ r ∈ Finset.attach (Finset.range m), (ih r.1 (Finset.mem_range.mp r.2)).2 ^ 2
    let d : ℕ := Nat.find (exists_diag_quadratic_witness S)
    (d, jungExactSubdiagStep ε S d)

/-- Exact smallest-integer diagonal sequence `c_{kk}` solving eq. (3.24) (main.tex:1364) at `ε`. -/
noncomputable def jungExactDiag (ε : ℝ) (k : ℕ) : ℕ := (jungExactPair ε k).1

/-- Exact smallest-integer subdiagonal sequence `c_{(k+1)k}` solving eq. (3.26) (main.tex:1432)
at `ε`. -/
noncomputable def jungExactSubdiag (ε : ℝ) (k : ℕ) : ℕ := (jungExactPair ε k).2

/-- Exact `ε`-dependent `n × n` lower-triangular coefficient matrix (eqs. (3.24) and (3.26),
main.tex:1364, 1432). -/
noncomputable def jungExactCoeff (n : ℕ) (ε : ℝ) (i j : Fin n) : ℕ :=
  if j < i then jungExactSubdiag ε j else if i = j then jungExactDiag ε i else 0

/-- Definitional unfolding of `jungExactCoeff`. -/
theorem jungExactCoeff_def (n : ℕ) (ε : ℝ) (i j : Fin n) :
    jungExactCoeff n ε i j =
      if j < i then jungExactSubdiag ε j else if i = j then jungExactDiag ε i else 0 := by
  rw [jungExactCoeff]

/-- Below the diagonal (`j < i`), `jungExactCoeff n ε i j = jungExactSubdiag ε j`. -/
@[simp, grind =]
theorem jungExactCoeff_of_lt {n : ℕ} {ε : ℝ} {i j : Fin n} (hji : j < i) :
    jungExactCoeff n ε i j = jungExactSubdiag ε j := by
  simp only [jungExactCoeff_def, hji, ↓reduceIte]

/-- On the diagonal (`i = j`), `jungExactCoeff n ε i i = jungExactDiag ε i`. -/
@[simp, grind =]
theorem jungExactCoeff_self {n : ℕ} {ε : ℝ} (i : Fin n) :
    jungExactCoeff n ε i i = jungExactDiag ε i := by
  simp only [jungExactCoeff_def, lt_irrefl i, ↓reduceIte]

/-- Above the diagonal (`i < j`), `jungExactCoeff n ε i j = 0`. -/
@[simp, grind =]
theorem jungExactCoeff_of_gt {n : ℕ} {ε : ℝ} {i j : Fin n} (hij : i < j) :
    jungExactCoeff n ε i j = 0 := by
  simp only [jungExactCoeff_def, not_lt.mpr hij.le, hij.ne, ↓reduceIte]

private lemma jungExactPair_eq (ε : ℝ) (k : ℕ) :
    jungExactPair ε k =
      let S : ℕ := ∑ r ∈ Finset.range k, (jungExactSubdiag ε r) ^ 2
      let d : ℕ := Nat.find (exists_diag_quadratic_witness S)
      (d, jungExactSubdiagStep ε S d) := by
  rw [jungExactPair, @Nat.strongRecOn_eq]
  have hS :
      (∑ r ∈ Finset.attach (Finset.range k),
        (@Nat.strongRecOn (fun _ ↦ ℕ × ℕ) r.1 fun m ih ↦
          let S : ℕ :=
            ∑ r ∈ Finset.attach (Finset.range m), (ih r.1 (Finset.mem_range.mp r.2)).2 ^ 2
          let d : ℕ := Nat.find (exists_diag_quadratic_witness S)
          (d, jungExactSubdiagStep ε S d)).2 ^ 2) =
      ∑ r ∈ Finset.range k, (jungExactSubdiag ε r) ^ 2 := by
    rw [← Finset.sum_attach (Finset.range k) fun r ↦ (jungExactSubdiag ε r) ^ 2]; rfl
  dsimp only; rw [hS]

private lemma jungExactDiag_eq (ε : ℝ) (k : ℕ) :
    jungExactDiag ε k =
      Nat.find (exists_diag_quadratic_witness (∑ r ∈ Finset.range k,
        (jungExactSubdiag ε r) ^ 2)) := by
  unfold jungExactDiag; rw [jungExactPair_eq]

private lemma jungExactSubdiag_eq (ε : ℝ) (k : ℕ) :
    jungExactSubdiag ε k =
      jungExactSubdiagStep ε (∑ r ∈ Finset.range k, (jungExactSubdiag ε r) ^ 2)
        (jungExactDiag ε k) := by
  unfold jungExactSubdiag; rw [jungExactPair_eq]; dsimp only; rw [← jungExactDiag_eq]; rfl

/-- Every exact diagonal entry `jungExactDiag ε k` is positive. -/
theorem jungExactDiag_pos (ε : ℝ) (k : ℕ) : 0 < jungExactDiag ε k := by
  rw [jungExactDiag_eq]; exact (Nat.find_spec (exists_diag_quadratic_witness _)).1

/-- Every exact diagonal entry `jungExactDiag ε k` satisfies eq. (3.24) (main.tex:1364). -/
theorem jungExactDiag_spec (ε : ℝ) (k : ℕ) :
    ∑ r ∈ Finset.range k, (jungExactSubdiag ε r) ^ 2 ≤
      (3 * jungExactDiag ε k - 1) * (jungExactDiag ε k - 1) := by
  rw [jungExactDiag_eq]; exact (Nat.find_spec (exists_diag_quadratic_witness _)).2

/-- Minimality of `jungExactDiag ε k` among positive integers satisfying
eq. (3.24) (main.tex:1364). -/
theorem jungExactDiag_min {ε : ℝ} {k c : ℕ} (hc : 0 < c)
    (hquad : ∑ r ∈ Finset.range k, (jungExactSubdiag ε r) ^ 2 ≤ (3 * c - 1) * (c - 1)) :
    jungExactDiag ε k ≤ c := by
  rw [jungExactDiag_eq]; exact Nat.find_min' _ ⟨hc, hquad⟩

/-- Every exact subdiagonal entry `jungExactSubdiag ε k` is positive. -/
theorem jungExactSubdiag_pos (ε : ℝ) (k : ℕ) : 0 < jungExactSubdiag ε k := by
  rw [jungExactSubdiag_eq, jungExactSubdiagStep]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · decide

/-- Every lower-triangular entry (`j ≤ i`) of `jungExactCoeff n ε` is positive. -/
theorem jungExactCoeff_pos {n : ℕ} {ε : ℝ} {i j : Fin n} (hji : j ≤ i) :
    0 < jungExactCoeff n ε i j := by
  rcases lt_or_eq_of_le hji with hlt | rfl
  · rw [jungExactCoeff_of_lt hlt]; exact jungExactSubdiag_pos ε j
  · rw [jungExactCoeff_self]; exact jungExactDiag_pos ε j

private lemma jungExact_step_properties {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < 1 / (jungSigma (jungCoeff n) : ℝ)) :
    ∀ k : ℕ, k < n - 1 →
      jungExactSubdiag ε k ≤ jungSubdiag k ∧
      0 < 1 - (jungExactDiag ε k : ℝ) * ε ∧
      (4 + 2 * Real.sqrt 2 + ε +
          2 * ((∑ r ∈ Finset.range k, (jungExactSubdiag ε r) ^ 2 : ℕ) : ℝ) * ε) /
        (2 * (1 - (jungExactDiag ε k : ℝ) * ε)) ≤ (jungExactSubdiag ε k : ℝ) ∧
      (∀ q : ℕ, 0 < q →
        (4 + 2 * Real.sqrt 2 + ε +
            2 * ((∑ r ∈ Finset.range k, (jungExactSubdiag ε r) ^ 2 : ℕ) : ℝ) * ε) /
          (2 * (1 - (jungExactDiag ε k : ℝ) * ε)) ≤ (q : ℝ) →
        jungExactSubdiag ε k ≤ q) := by
  classical
  have hε_bound : ε < jungEpsUpperBound (by omega : 2 ≤ n) (jungCoeff n) := by
    rwa [jungEpsUpperBound_jungCoeff_eq hn]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let S_ex : ℕ := ∑ r ∈ Finset.range k, (jungExactSubdiag ε r) ^ 2
    let S_ca : ℕ := ∑ r ∈ Finset.range k, (jungSubdiag r) ^ 2
    have hS_le : S_ex ≤ S_ca := Finset.sum_le_sum fun r hr ↦
      Nat.pow_le_pow_left (ih r (Finset.mem_range.mp hr) ((Finset.mem_range.mp hr).trans hk)).1 2
    have hdiag_le : jungExactDiag ε k ≤ jungDiag k :=
      jungExactDiag_min (jungDiag_pos k) (hS_le.trans (jungDiag_spec k))
    obtain ⟨hden_canon, hrec_canon⟩ :=
      jungSubdiag_rec_bound (by omega : 2 ≤ n) hε_pos hε_bound ⟨k, hk⟩
    have hsum_canon_eq :
        (∑ r : Fin (⟨k, hk⟩ : Fin (n - 1)),
          ((jungCoeff n ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩ : ℝ) ^ 2)) = (S_ca : ℝ) := by
      exact_mod_cast sum_fin_subdiag_sq (n := n) (c := jungCoeff n) (seq := jungSubdiag) (m := k)
        (by omega) fun r _ ↦ jungCoeff_of_lt (by simp [Fin.lt_def])
    rw [jungCoeff_self] at hden_canon hrec_canon
    rw [jungCoeff_of_lt (by simp [Fin.lt_def]), hsum_canon_eq] at hrec_canon
    have hdiag_real_le : (jungExactDiag ε k : ℝ) ≤ (jungDiag k : ℝ) := by exact_mod_cast hdiag_le
    have hden_exact : 0 < 1 - (jungExactDiag ε k : ℝ) * ε := by nlinarith
    have hS_real_le : (S_ex : ℝ) ≤ (S_ca : ℝ) := by exact_mod_cast hS_le
    have hnum_ca_nonneg : 0 ≤ 4 + 2 * Real.sqrt 2 + ε + 2 * (S_ca : ℝ) * ε := by
      have hsqrt_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2; positivity
    have hlhs_le :
        (4 + 2 * Real.sqrt 2 + ε + 2 * (S_ex : ℝ) * ε) /
          (2 * (1 - (jungExactDiag ε k : ℝ) * ε)) ≤ (jungSubdiag k : ℝ) :=
      (div_le_div₀ hnum_ca_nonneg (by nlinarith) (by linarith) (by nlinarith)).trans hrec_canon
    have hex : ∃ q : ℕ, 0 < q ∧
        (4 + 2 * Real.sqrt 2 + ε + 2 * (S_ex : ℝ) * ε) /
          (2 * (1 - (jungExactDiag ε k : ℝ) * ε)) ≤ (q : ℝ) :=
      ⟨jungSubdiag k, jungSubdiag_pos k, hlhs_le⟩
    have hsub_eq : jungExactSubdiag ε k = Nat.find hex := by
      rw [jungExactSubdiag_eq, jungExactSubdiagStep, dite_eq_left hex]
    refine ⟨?_, hden_exact, ?_, fun q hq hbound ↦ ?_⟩
    · rw [hsub_eq]; exact Nat.find_min' hex ⟨jungSubdiag_pos k, hlhs_le⟩
    · rw [hsub_eq]; exact (Nat.find_spec hex).2
    · rw [hsub_eq]; exact Nat.find_min' hex ⟨hq, hbound⟩

/-- For `n ≥ 3`, `0 < ε < 1 / jungSigma (jungCoeff n)`, and `k < n - 1`,
`jungExactSubdiag ε k ≤ jungSubdiag k`. -/
theorem jungExactSubdiag_le_jungSubdiag {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < 1 / (jungSigma (jungCoeff n) : ℝ)) {k : ℕ} (hk : k < n - 1) :
    jungExactSubdiag ε k ≤ jungSubdiag k :=
  (jungExact_step_properties hn hε_pos hε_lt k hk).1

/-- For `n ≥ 3`, `0 < ε < 1 / jungSigma (jungCoeff n)`, and `k < n - 1`,
`jungExactSubdiag ε k ≤ 9` (Remark 3.1 (ii)). -/
theorem jungExactSubdiag_le_nine {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < 1 / (jungSigma (jungCoeff n) : ℝ)) {k : ℕ} (hk : k < n - 1) :
    jungExactSubdiag ε k ≤ 9 :=
  (jungExactSubdiag_le_jungSubdiag hn hε_pos hε_lt hk).trans (jungSubdiag_le_nine k)

/-- For `n ≥ 3`, `0 < ε < 1 / jungSigma (jungCoeff n)`, and `k < n`,
`jungExactDiag ε k ≤ jungDiag k`. -/
theorem jungExactDiag_le_jungDiag {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < 1 / (jungSigma (jungCoeff n) : ℝ)) {k : ℕ} (hk : k < n) :
    jungExactDiag ε k ≤ jungDiag k := by
  refine jungExactDiag_min (jungDiag_pos k) ?_
  have hS :
      ∑ r ∈ Finset.range k, (jungExactSubdiag ε r) ^ 2 ≤
        ∑ r ∈ Finset.range k, (jungSubdiag r) ^ 2 :=
    Finset.sum_le_sum fun r hr ↦ Nat.pow_le_pow_left
      (jungExactSubdiag_le_jungSubdiag hn hε_pos hε_lt (by have := Finset.mem_range.mp hr; omega)) 2
  exact hS.trans (jungDiag_spec k)

/-- For `n ≥ 3`, `0 < ε < 1 / jungSigma (jungCoeff n)`, and `k < n - 1`, `jungExactSubdiag ε k`
satisfies eq. (3.26) (main.tex:1432). -/
theorem jungExactSubdiag_spec {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < 1 / (jungSigma (jungCoeff n) : ℝ)) {k : ℕ} (hk : k < n - 1) :
    0 < 1 - (jungExactDiag ε k : ℝ) * ε ∧
      (4 + 2 * Real.sqrt 2 + ε +
          2 * ((∑ r ∈ Finset.range k, (jungExactSubdiag ε r) ^ 2 : ℕ) : ℝ) * ε) /
        (2 * (1 - (jungExactDiag ε k : ℝ) * ε)) ≤ (jungExactSubdiag ε k : ℝ) :=
  ⟨(jungExact_step_properties hn hε_pos hε_lt k hk).2.1,
    (jungExact_step_properties hn hε_pos hε_lt k hk).2.2.1⟩

/-- Minimality of `jungExactSubdiag ε k` among positive integers satisfying
eq. (3.26) (main.tex:1432). -/
theorem jungExactSubdiag_min {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < 1 / (jungSigma (jungCoeff n) : ℝ)) {k q : ℕ} (hk : k < n - 1) (hq : 0 < q)
    (hbound :
      (4 + 2 * Real.sqrt 2 + ε +
          2 * ((∑ r ∈ Finset.range k, (jungExactSubdiag ε r) ^ 2 : ℕ) : ℝ) * ε) /
        (2 * (1 - (jungExactDiag ε k : ℝ) * ε)) ≤ (q : ℝ)) :
    jungExactSubdiag ε k ≤ q :=
  (jungExact_step_properties hn hε_pos hε_lt k hk).2.2.2 q hq hbound

/-- For `n ≥ 3` and `0 < ε < 1 / jungSigma (jungCoeff n)`,
`jungSigma (jungExactCoeff n ε) ≤ jungSigma (jungCoeff n)`. -/
theorem jungSigma_jungExactCoeff_le {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < 1 / (jungSigma (jungCoeff n) : ℝ)) :
    jungSigma (jungExactCoeff n ε) ≤ jungSigma (jungCoeff n) := by
  rw [jungSigma_def, jungSigma_jungCoeff_eq_sum_range,
    sum_fin_subdiag_sq (by omega) fun r _ ↦ jungExactCoeff_of_lt (by simp [Fin.lt_def])]
  exact Finset.sum_le_sum fun r hr ↦ Nat.pow_le_pow_left
    (jungExactSubdiag_le_jungSubdiag hn hε_pos hε_lt (Finset.mem_range.mp hr)) 2

/-- For `n ≥ 3` and `0 < ε < 1 / jungSigma (jungCoeff n)`, the canonical threshold is bounded above
by `jungEpsUpperBound _ (jungExactCoeff n ε)`. -/
theorem jungEpsUpperBound_jungCoeff_le_jungExactCoeff {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / (jungSigma (jungCoeff n) : ℝ)) :
    jungEpsUpperBound (by omega : 2 ≤ n) (jungCoeff n) ≤
      jungEpsUpperBound (by omega : 2 ≤ n) (jungExactCoeff n ε) := by
  rw [jungEpsUpperBound_def, jungEpsUpperBound_def]
  refine min_le_min ?_ (min_le_min ?_ le_rfl)
  · have hsig_pos : (0 : ℝ) < jungSigma (jungExactCoeff n ε) :=
      Nat.cast_pos.mpr (jungSigma_pos (by omega) fun _ _ hji ↦ jungExactCoeff_pos hji)
    have hsig_le : (jungSigma (jungExactCoeff n ε) : ℝ) ≤ (jungSigma (jungCoeff n) : ℝ) := by
      exact_mod_cast jungSigma_jungExactCoeff_le hn hε_pos hε_lt
    exact one_div_le_one_div_of_le hsig_pos hsig_le
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    refine (Finset.inf'_le
      (fun j : Fin n ↦ 1 / (2 * (jungCoeff n j j : ℝ))) (Finset.mem_univ i)).trans ?_
    have hpos : (0 : ℝ) < 2 * (jungExactCoeff n ε i i : ℝ) := by
      have hp : (0 : ℝ) < jungExactCoeff n ε i i := Nat.cast_pos.mpr (jungExactCoeff_pos le_rfl)
      positivity
    have hle : (jungExactCoeff n ε i i : ℝ) ≤ (jungCoeff n i i : ℝ) := by
      rw [jungExactCoeff_self, jungCoeff_self]
      exact_mod_cast jungExactDiag_le_jungDiag hn hε_pos hε_lt i.isLt
    exact one_div_le_one_div_of_le hpos (by linarith)

/-- For `n ≥ 3` and `0 < ε < 1 / jungSigma (jungCoeff n)`, `jungExactCoeff n ε` satisfies
`IsJungCoeffSystem ε (jungExactCoeff n ε)`. -/
theorem isJungCoeffSystem_jungExactCoeff {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < 1 / (jungSigma (jungCoeff n) : ℝ)) :
    IsJungCoeffSystem ε (jungExactCoeff n ε) := by
  rw [isJungCoeffSystem_iff]
  refine ⟨fun _ _ hji ↦ jungExactCoeff_pos hji,
    fun i₁ i₂ j h₁ h₂ ↦ by rw [jungExactCoeff_of_lt h₁, jungExactCoeff_of_lt h₂],
    fun j hj ↦ ?_,
    fun k ↦ ?_⟩
  · rw [jungExactCoeff_self,
      sum_fin_subdiag_sq j.isLt fun r _ ↦ jungExactCoeff_of_lt (by simp [Fin.lt_def])]
    exact jungExactDiag_spec ε j
  · have hsum_eq :
        (∑ r : Fin k,
          ((jungExactCoeff n ε ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩ : ℝ) ^ 2)) =
        ((∑ r ∈ Finset.range k, (jungExactSubdiag ε r) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast sum_fin_subdiag_sq (n := n) (c := jungExactCoeff n ε)
        (seq := jungExactSubdiag ε) (m := k.1) (by omega)
        fun r _ ↦ jungExactCoeff_of_lt (by simp [Fin.lt_def])
    rw [jungExactCoeff_self, jungExactCoeff_of_lt (by simp [Fin.lt_def]), hsum_eq]
    exact jungExactSubdiag_spec hn hε_pos hε_lt k.isLt

/-- **Theorem 3.1 (main.tex:783) for `jungExactCoeff n ε`**: for `n ≥ 3` and
`0 < ε < 1 / jungSigma (jungCoeff n)`, the upper-triangularized basis-image coordinates `e' i j`
satisfy eq. (3.2) (main.tex:807) with respect to `jungExactCoeff n ε`. -/
theorem jungExactCoeff_preliminary_triangular_bounds {n : ℕ} (hn : 3 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : standardFrame n ⊆ D)
    {ε : ℝ} {f : D → EuclideanSpace ℝ (Fin n)}
    (hf0 : f ⟨0, hD (zero_mem_standardFrame n)⟩ = 0)
    (hf : ∀ x (hx : x ∈ standardFrame n) y (hy : y ∈ standardFrame n),
      |‖f ⟨x, hD hx⟩ - f ⟨y, hD hy⟩‖ - ‖x - y‖| ≤ ε)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {e' : Fin n → Fin n → ℝ}
    (he' : ∀ i j : Fin n,
      (Matrix.toEuclideanLin P
        (f ⟨EuclideanSpace.single i 1, hD (single_mem_standardFrame i)⟩)).ofLp j =
        if j ≤ i then e' i j else 0)
    (hdiag_nonneg : ∀ i : Fin n, 0 ≤ e' i i)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / (jungSigma (jungCoeff n) : ℝ)) :
    (∀ i j : Fin n, j < i →
      -(jungExactCoeff n ε i j : ℝ) * ε ≤ e' i j ∧ e' i j ≤ (jungExactCoeff n ε i j : ℝ) * ε) ∧
    (∀ i : Fin n,
      1 - (jungExactCoeff n ε i i : ℝ) * ε ≤ e' i i ∧ e' i i ≤ 1 + ε) := by
  have hε_bound : ε < jungEpsUpperBound (by omega : 2 ≤ n) (jungExactCoeff n ε) := by
    have hcanon : ε < jungEpsUpperBound (by omega : 2 ≤ n) (jungCoeff n) := by
      rwa [jungEpsUpperBound_jungCoeff_eq hn]
    exact hcanon.trans_le (jungEpsUpperBound_jungCoeff_le_jungExactCoeff hn hε_pos hε_lt)
  exact (isJungCoeffSystem_jungExactCoeff hn hε_pos hε_lt).triangular_coord_bounds
    (by omega : 2 ≤ n) hD hf0 hf hP he' hdiag_nonneg hε_pos hε_bound

/-- **Asymptotic `ε`-independence for small `ε > 0`**: for every `k : ℕ` and every `ε` with
`0 < ε < 1 / (100 * ((k : ℝ) + 1))`, the exact subdiagonal recurrence stabilizes at
`jungExactSubdiag ε k = 4`. -/
theorem jungExactSubdiag_eq_four_of_small_eps {ε : ℝ} {k : ℕ} (hε_pos : 0 < ε)
    (hε_lt : ε < 1 / (100 * ((k : ℝ) + 1))) :
    jungExactSubdiag ε k = 4 := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hS_eq : ∑ r ∈ Finset.range k, (jungExactSubdiag ε r) ^ 2 = 16 * k := by
      have hcongr :
          ∑ r ∈ Finset.range k, (jungExactSubdiag ε r) ^ 2 = ∑ _r ∈ Finset.range k, 16 := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrk : r < k := Finset.mem_range.mp hr
        have hε_r : ε < 1 / (100 * ((r : ℝ) + 1)) := by
          refine hε_lt.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
          have hrk' : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk.le
          linarith
        rw [ih r hrk hε_r]; norm_num
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    have hd_le : jungExactDiag ε k ≤ 3 * k + 1 := by
      refine jungExactDiag_min (by omega) ?_
      rw [hS_eq]
      rcases k with _ | k
      · decide
      · have h1 : 3 * (3 * (k + 1) + 1) - 1 = 9 * k + 11 := by omega
        have h2 : 3 * (k + 1) + 1 - 1 = 3 * k + 3 := by omega
        rw [h1, h2]; nlinarith
    have hd_cast : (jungExactDiag ε k : ℝ) ≤ 3 * (k : ℝ) + 1 := by exact_mod_cast hd_le
    have h100 : 100 * ((k : ℝ) + 1) * ε < 1 := (lt_div_iff₀' (by positivity)).mp hε_lt
    have hden_pos : 0 < 1 - (jungExactDiag ε k : ℝ) * ε := by nlinarith
    let B : ℝ :=
      (4 + 2 * Real.sqrt 2 + ε +
          2 * ((∑ r ∈ Finset.range k, (jungExactSubdiag ε r) ^ 2 : ℕ) : ℝ) * ε) /
        (2 * (1 - (jungExactDiag ε k : ℝ) * ε))
    have hB_le_four : B ≤ 4 := by
      simp only [B, hS_eq, Nat.cast_mul, Nat.cast_ofNat]
      rw [div_le_iff₀ (by linarith)]
      have hsqrt2 := sqrt_two_lt_twenty_nine_div_twenty
      nlinarith
    have hB_gt_three : (3 : ℝ) < B := by
      simp only [B, hS_eq, Nat.cast_mul, Nat.cast_ofNat]
      rw [lt_div_iff₀ (by linarith)]
      have hd_nonneg : (0 : ℝ) ≤ (jungExactDiag ε k : ℝ) := Nat.cast_nonneg _
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      have h1_le_sqrt := one_le_sqrt_two
      nlinarith
    have hex : ∃ q : ℕ, 0 < q ∧ B ≤ (q : ℝ) := ⟨4, by decide, hB_le_four⟩
    have hsub_eq : jungExactSubdiag ε k = Nat.find hex := by
      rw [jungExactSubdiag_eq, jungExactSubdiagStep, dite_eq_left hex]
    have hle4 : jungExactSubdiag ε k ≤ 4 := by
      rw [hsub_eq]; exact Nat.find_min' hex ⟨by decide, hB_le_four⟩
    have hgt3 : 3 < jungExactSubdiag ε k := by
      by_contra hle3
      have hreal3 : (jungExactSubdiag ε k : ℝ) ≤ 3 := by exact_mod_cast not_lt.mp hle3
      have hspec : B ≤ (jungExactSubdiag ε k : ℝ) := by rw [hsub_eq]; exact (Nat.find_spec hex).2
      linarith
    omega

end Papers.arxiv_2105_00179
