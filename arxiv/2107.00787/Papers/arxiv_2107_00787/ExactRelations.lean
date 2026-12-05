module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Sums of
   triangular numbers and sums of squares", arXiv:2107.00787, https://arxiv.org/abs/2107.00787,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126580. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00787.AlphaBetaRelations
public import Papers.arxiv_2107_00787.CuspVanishing
public import Papers.arxiv_2107_00787.PolyVanishing

/-!
# Exact Proportionality Relations (Lemma 3.1 and Theorem 1.1)

This file completes the proof of Lemma 3.1 (`identities`, parts (i) and (iii)) and establishes
Theorem 1.1 (`alp_rels3-0`, parts (i) and (ii)) of Akbary–Aygin (`arXiv:2107.00787`):

* For `0 < a + b` even, `N*(a, b; 8n + a + 3b) = C · N(a, b; 8n + a + 3b)` holds for all `n` with
  a rational constant `C` if and only if `(a, b) ∈ S`.
* For `a + b` even and `4 ∣ a + 3b`, `N*(a, b; 8n + a + 3b) = C · \widetilde{N}(a, b; 8n + a + 3b)`
  holds for all `n` with a rational constant `C` if and only if `(a, b) ∈ \widetilde{S}`.
-/

public section

open Real

namespace Papers.arxiv_2107_00787

/-! ### Extraction of Exact Rational Proportionalities from Cusp Vanishing -/

private lemma NStar_eq_limitRatioN_mul_N_of_eq {a b : ℕ} {hab4 : 4 ≤ a + b} {hab : Even (a + b)}
    (h8 : ¬ 8 ∣ a + 3 * b)
    (hpsi : psi8ModForm a b hab = psi8Eis a b hab4 hab)
    (hphi : phiModForm a b hab = phiEis a b hab4 hab)
    (C : ℚ) (hC : limitRatioN a b = (C : ℝ)) (n : ℕ) :
    (NStar a b (8 * n + a + 3 * b) : ℚ) = C * (N a b (8 * n + a + 3 * b) : ℚ) := by
  have h1 := NStar_eq_two_pow_mul_alpha_of_eq hpsi (8 * n + a + 3 * b)
  have h2 := N_eq_beta_of_eq hphi (8 * n + a + 3 * b)
  have h3 := alpha_eq_limitRatioN_mul_beta hab4 hab h8 n
  rw [hC] at h3
  have hR : ((NStar a b (8 * n + a + 3 * b) : ℚ) : ℝ) =
      ((C * (N a b (8 * n + a + 3 * b) : ℚ) : ℚ) : ℝ) := by
    have h1R : ((NStar a b (8 * n + a + 3 * b) : ℚ) : ℝ) =
        (2 : ℝ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℝ) := by exact_mod_cast h1
    have h2R : ((N a b (8 * n + a + 3 * b) : ℚ) : ℝ) = (beta a b (8 * n + a + 3 * b) : ℝ) := by
      exact_mod_cast h2
    have h2pos : (2 : ℝ) ^ (a + b) ≠ 0 := by positivity
    rw [h1R, h3, Rat.cast_mul, h2R]
    field_simp
  exact Rat.cast_injective hR

private lemma NStar_eq_limitRatioNTilde_mul_NTilde_of_eq {a b : ℕ} {hab4 : 4 ≤ a + b}
    {hab : Even (a + b)} (h4 : 4 ∣ a + 3 * b)
    (hpsi : psi8ModForm a b hab = psi8Eis a b hab4 hab)
    (hphi : phiModForm a b hab = phiEis a b hab4 hab)
    (C : ℚ) (hC : limitRatioNTilde a b = (C : ℝ)) (n : ℕ) :
    (NStar a b (8 * n + a + 3 * b) : ℚ) = C * (NTilde a b (8 * n + a + 3 * b) : ℚ) := by
  have h1 := NStar_eq_two_pow_mul_alpha_of_eq hpsi (8 * n + a + 3 * b)
  have h2a := N_eq_beta_of_eq hphi (8 * n + a + 3 * b)
  have h2b := N_eq_beta_of_eq hphi (2 * n + (a + 3 * b) / 4)
  have h3 := alpha_eq_limitRatioNTilde_mul_beta_sub hab4 hab h4 n
  rw [hC] at h3
  have hnt := NTilde_eight_mul_add a b n h4
  have hle : N a b (2 * n + (a + 3 * b) / 4) ≤ N a b (8 * n + a + 3 * b) := by
    have hdiv : 4 ∣ 8 * n + a + 3 * b := by
      obtain ⟨q, hq⟩ := h4
      exact ⟨2 * n + q, by omega⟩
    have hq : (8 * n + a + 3 * b) / 4 = 2 * n + (a + 3 * b) / 4 := by omega
    simpa only [hq] using N_div_four_le a b hdiv
  have hntQ : (NTilde a b (8 * n + a + 3 * b) : ℚ) =
      (N a b (8 * n + a + 3 * b) : ℚ) - (N a b (2 * n + (a + 3 * b) / 4) : ℚ) := by
    rw [hnt, Nat.cast_sub hle]
  have hR : ((NStar a b (8 * n + a + 3 * b) : ℚ) : ℝ) =
      ((C * (NTilde a b (8 * n + a + 3 * b) : ℚ) : ℚ) : ℝ) := by
    have h1R : ((NStar a b (8 * n + a + 3 * b) : ℚ) : ℝ) =
        (2 : ℝ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℝ) := by exact_mod_cast h1
    have hntR : ((NTilde a b (8 * n + a + 3 * b) : ℚ) : ℝ) =
        (beta a b (8 * n + a + 3 * b) : ℝ) - (beta a b (2 * n + (a + 3 * b) / 4) : ℝ) := by
      rw [hntQ, Rat.cast_sub]
      have haR : ((N a b (8 * n + a + 3 * b) : ℚ) : ℝ) =
          (beta a b (8 * n + a + 3 * b) : ℝ) := by exact_mod_cast h2a
      have hbR : ((N a b (2 * n + (a + 3 * b) / 4) : ℚ) : ℝ) =
          (beta a b (2 * n + (a + 3 * b) / 4) : ℝ) := by exact_mod_cast h2b
      rw [haR, hbR]
    have h2pos : (2 : ℝ) ^ (a + b) ≠ 0 := by positivity
    rw [h1R, h3, Rat.cast_mul, hntR]
    field_simp
  exact Rat.cast_injective hR

private lemma zero_left_mul_N_of_right {b : ℕ} {C : ℚ}
    (h : ∀ m : ℕ, (NStar b 0 (8 * m + b) : ℚ) = C * (N b 0 (8 * m + b) : ℚ)) (n : ℕ) :
    (NStar 0 b (8 * n + 0 + 3 * b) : ℚ) = C * (N 0 b (8 * n + 0 + 3 * b) : ℚ) := by
  by_cases h3 : 3 ∣ n
  · obtain ⟨m, rfl⟩ := h3
    rw [show 8 * (3 * m) + 0 + 3 * b = 3 * (8 * m + b) by ring,
      NStar_zero_left_mul_three, N_zero_left_mul_three]
    exact h m
  · have h3' : ¬ 3 ∣ 8 * n + 0 + 3 * b := by omega
    rw [NStar_zero_left_of_not_dvd h3', N_zero_left_of_not_dvd h3']
    simp

private lemma zero_left_mul_NTilde_of_right {b : ℕ} {C : ℚ}
    (h : ∀ m : ℕ, (NStar b 0 (8 * m + b) : ℚ) = C * (NTilde b 0 (8 * m + b) : ℚ)) (n : ℕ) :
    (NStar 0 b (8 * n + 0 + 3 * b) : ℚ) = C * (NTilde 0 b (8 * n + 0 + 3 * b) : ℚ) := by
  by_cases h3 : 3 ∣ n
  · obtain ⟨m, rfl⟩ := h3
    rw [show 8 * (3 * m) + 0 + 3 * b = 3 * (8 * m + b) by ring,
      NStar_zero_left_mul_three, NTilde_zero_left_mul_three]
    exact h m
  · have h3' : ¬ 3 ∣ 8 * n + 0 + 3 * b := by omega
    rw [NStar_zero_left_of_not_dvd h3', NTilde_zero_left_of_not_dvd h3']
    simp

/-! ### Explicit Constants for the Small Cases and Lemma 3.1(i), (iii) -/

/-- Exact identity for `(4, 0)`: `N*(4, 0; 8n + 4) = (2 / 3) N(4, 0; 8n + 4)`. -/
theorem NStar_four_zero_eq_two_thirds_N (n : ℕ) :
    (NStar 4 0 (8 * n + 4) : ℚ) = (2 / 3 : ℚ) * (N 4 0 (8 * n + 4) : ℚ) := by
  have hC : limitRatioN 4 0 = ((2 / 3 : ℚ) : ℝ) := by
    rw [limitRatioN_def]
    have hcos : Real.cos (Real.pi * ((4 + 3 * 0 : ℕ) : ℝ) / 4) = -1 := by
      have : Real.pi * ((4 + 3 * 0 : ℕ) : ℝ) / 4 = Real.pi := by push_cast; ring
      rw [this, Real.cos_pi]
    rw [hcos]; norm_num
  simpa using NStar_eq_limitRatioN_mul_N_of_eq (by decide) psi8ModForm_eq_psi8Eis_4_0
    phiModForm_eq_phiEis_4_0 (2 / 3) hC n

/-- Exact identity for `(3, 1)`: `N*(3, 1; 8n + 6) = (2 / 5) N(3, 1; 8n + 6)`. -/
theorem NStar_three_one_eq_two_fifths_N (n : ℕ) :
    (NStar 3 1 (8 * n + 6) : ℚ) = (2 / 5 : ℚ) * (N 3 1 (8 * n + 6) : ℚ) := by
  have hC : limitRatioN 3 1 = ((2 / 5 : ℚ) : ℝ) := by
    rw [limitRatioN_def]
    have hcos : Real.cos (Real.pi * ((3 + 3 * 1 : ℕ) : ℝ) / 4) = 0 := by
      have : Real.pi * ((3 + 3 * 1 : ℕ) : ℝ) / 4 = Real.pi + Real.pi / 2 := by push_cast; ring
      rw [this, Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]
    rw [hcos]; norm_num
  simpa using NStar_eq_limitRatioN_mul_N_of_eq (by decide) psi8ModForm_eq_psi8Eis_3_1
    phiModForm_eq_phiEis_3_1 (2 / 5) hC n

/-- **Lemma 3.1(i)** (`identities`): for all `n : ℕ`,
`N*(1, 3; 8n + 10) = (2 / 5) N(1, 3; 8n + 10)`. -/
theorem lemma_identities_i (n : ℕ) :
    (NStar 1 3 (8 * n + 10) : ℚ) = (2 / 5 : ℚ) * (N 1 3 (8 * n + 10) : ℚ) := by
  have hC : limitRatioN 1 3 = ((2 / 5 : ℚ) : ℝ) := by
    rw [limitRatioN_def]
    have hcos : Real.cos (Real.pi * ((1 + 3 * 3 : ℕ) : ℝ) / 4) = 0 := by
      have : Real.pi * ((1 + 3 * 3 : ℕ) : ℝ) / 4 = 2 * Real.pi + Real.pi / 2 := by push_cast; ring
      rw [this, Real.cos_add_pi_div_two, Real.sin_two_mul, Real.sin_pi]; ring
    rw [hcos]; norm_num
  simpa using NStar_eq_limitRatioN_mul_N_of_eq (by decide) psi8ModForm_eq_psi8Eis_1_3
    phiModForm_eq_phiEis_1_3 (2 / 5) hC n

/-- Exact identity for `(6, 0)`: `N*(6, 0; 8n + 6) = (2 / 17) N(6, 0; 8n + 6)`. -/
theorem NStar_six_zero_eq_two_seventeenths_N (n : ℕ) :
    (NStar 6 0 (8 * n + 6) : ℚ) = (2 / 17 : ℚ) * (N 6 0 (8 * n + 6) : ℚ) := by
  have hC : limitRatioN 6 0 = ((2 / 17 : ℚ) : ℝ) := by
    rw [limitRatioN_def]
    have hcos : Real.cos (Real.pi * ((6 + 3 * 0 : ℕ) : ℝ) / 4) = 0 := by
      have : Real.pi * ((6 + 3 * 0 : ℕ) : ℝ) / 4 = Real.pi + Real.pi / 2 := by push_cast; ring
      rw [this, Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]
    rw [hcos]; norm_num
  simpa using NStar_eq_limitRatioN_mul_N_of_eq (by decide) psi8ModForm_eq_psi8Eis_6_0
    phiModForm_eq_phiEis_6_0 (2 / 17) hC n

/-- Exact identity for `(2, 2)`: `N*(2, 2; 8n + 8) = (1 / 3) \widetilde{N}(2, 2; 8n + 8)`. -/
theorem NStar_two_two_eq_one_third_NTilde (n : ℕ) :
    (NStar 2 2 (8 * n + 8) : ℚ) = (1 / 3 : ℚ) * (NTilde 2 2 (8 * n + 8) : ℚ) := by
  have hC : limitRatioNTilde 2 2 = ((1 / 3 : ℚ) : ℝ) := by
    rw [limitRatioNTilde_def]
    have hcos : Real.cos (Real.pi * ((2 + 3 * 2 : ℕ) : ℝ) / 4) = 1 := by
      have : Real.pi * ((2 + 3 * 2 : ℕ) : ℝ) / 4 = 2 * Real.pi := by push_cast; ring
      rw [this, Real.cos_two_pi]
    rw [hcos]; norm_num
  simpa using NStar_eq_limitRatioNTilde_mul_NTilde_of_eq (by decide) psi8ModForm_eq_psi8Eis_2_2
    phiModForm_eq_phiEis_2_2 (1 / 3) hC n

/-- Exact identity for `(5, 1)`: `N*(5, 1; 8n + 8) = (1 / 6) \widetilde{N}(5, 1; 8n + 8)`. -/
theorem NStar_five_one_eq_one_sixth_NTilde (n : ℕ) :
    (NStar 5 1 (8 * n + 8) : ℚ) = (1 / 6 : ℚ) * (NTilde 5 1 (8 * n + 8) : ℚ) := by
  have hC : limitRatioNTilde 5 1 = ((1 / 6 : ℚ) : ℝ) := by
    rw [limitRatioNTilde_def]
    have hcos : Real.cos (Real.pi * ((5 + 3 * 1 : ℕ) : ℝ) / 4) = 1 := by
      have : Real.pi * ((5 + 3 * 1 : ℕ) : ℝ) / 4 = 2 * Real.pi := by push_cast; ring
      rw [this, Real.cos_two_pi]
    rw [hcos]; norm_num
  simpa using NStar_eq_limitRatioNTilde_mul_NTilde_of_eq (by decide) psi8ModForm_eq_psi8Eis_5_1
    phiModForm_eq_phiEis_5_1 (1 / 6) hC n

/-- **Lemma 3.1(iii)** (`identities`): for all `n : ℕ`,
`N*(1, 5; 8n + 16) = (1 / 6) \widetilde{N}(1, 5; 8n + 16)`. -/
theorem lemma_identities_iii (n : ℕ) :
    (NStar 1 5 (8 * n + 16) : ℚ) = (1 / 6 : ℚ) * (NTilde 1 5 (8 * n + 16) : ℚ) := by
  have hC : limitRatioNTilde 1 5 = ((1 / 6 : ℚ) : ℝ) := by
    rw [limitRatioNTilde_def]
    have hcos : Real.cos (Real.pi * ((1 + 3 * 5 : ℕ) : ℝ) / 4) = 1 := by
      have : Real.pi * ((1 + 3 * 5 : ℕ) : ℝ) / 4 = 2 * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.cos_two_mul, Real.cos_two_pi]; norm_num
    rw [hcos]; norm_num
  simpa using NStar_eq_limitRatioNTilde_mul_NTilde_of_eq (by decide) psi8ModForm_eq_psi8Eis_1_5
    phiModForm_eq_phiEis_1_5 (1 / 6) hC n

/-- Exact identity for `(8, 0)`: `N*(8, 0; 8n + 8) = (1 / 36) \widetilde{N}(8, 0; 8n + 8)`. -/
theorem NStar_eight_zero_eq_one_thirty_sixth_NTilde (n : ℕ) :
    (NStar 8 0 (8 * n + 8) : ℚ) = (1 / 36 : ℚ) * (NTilde 8 0 (8 * n + 8) : ℚ) := by
  have hC : limitRatioNTilde 8 0 = ((1 / 36 : ℚ) : ℝ) := by
    rw [limitRatioNTilde_def]
    have hcos : Real.cos (Real.pi * ((8 + 3 * 0 : ℕ) : ℝ) / 4) = 1 := by
      have : Real.pi * ((8 + 3 * 0 : ℕ) : ℝ) / 4 = 2 * Real.pi := by push_cast; ring
      rw [this, Real.cos_two_pi]
    rw [hcos]; norm_num
  simpa using NStar_eq_limitRatioNTilde_mul_NTilde_of_eq (by decide) psi8ModForm_eq_psi8Eis_8_0
    phiModForm_eq_phiEis_8_0 (1 / 36) hC n

/-! ### Theorem 1.1 (`alp_rels3-0`) -/

/-- **Theorem 1.1(i)** (`alp_rels3-0`): for `a, b : ℕ` with `0 < a + b` and `a + b` even,
there exists a rational constant `C` such that `N*(a, b; 8n + a + 3b) = C · N(a, b; 8n + a + 3b)`
for all `n : ℕ` if and only if `(a, b) ∈ S`. -/
theorem theorem_alp_rels3_0_i {a b : ℕ} (hab_pos : 0 < a + b) (hab : Even (a + b)) :
    (∃ C : ℚ, ∀ n : ℕ,
      (NStar a b (8 * n + a + 3 * b) : ℚ) = C * (N a b (8 * n + a + 3 * b) : ℚ)) ↔
      (a, b) ∈ S := by
  refine ⟨mem_S_of_exists_rat_mul_N hab_pos hab, fun hS ↦ ?_⟩
  rw [S_def] at hS
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hS
  rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨1, fun n ↦ by simpa using congrArg (Nat.cast : ℕ → ℚ) (NStar_zero_two_eq_N n)⟩
  · exact ⟨2 / 3, zero_left_mul_N_of_right NStar_four_zero_eq_two_thirds_N⟩
  · exact ⟨2 / 17, zero_left_mul_N_of_right NStar_six_zero_eq_two_seventeenths_N⟩
  · exact ⟨2 / 3, fun n ↦ by simpa using NStar_one_one_eq_two_thirds_N n⟩
  · exact ⟨2 / 5, fun n ↦ by simpa using lemma_identities_i n⟩
  · exact ⟨1, fun n ↦ by simpa using congrArg (Nat.cast : ℕ → ℚ) (NStar_two_zero_eq_N n)⟩
  · exact ⟨2 / 5, fun n ↦ by simpa using NStar_three_one_eq_two_fifths_N n⟩
  · exact ⟨2 / 3, fun n ↦ by simpa using NStar_four_zero_eq_two_thirds_N n⟩
  · exact ⟨2 / 17, fun n ↦ by simpa using NStar_six_zero_eq_two_seventeenths_N n⟩

/-- **Theorem 1.1(ii)** (`alp_rels3-0`): for `a, b : ℕ` with `a + b` even and `4 ∣ a + 3b`,
there exists a rational constant `C` such that
`N*(a, b; 8n + a + 3b) = C · \widetilde{N}(a, b; 8n + a + 3b)` for all `n : ℕ` if and only if
`(a, b) ∈ \widetilde{S}`. -/
theorem theorem_alp_rels3_0_ii {a b : ℕ} (hab : Even (a + b)) (h4 : 4 ∣ a + 3 * b) :
    (∃ C : ℚ, ∀ n : ℕ,
      (NStar a b (8 * n + a + 3 * b) : ℚ) = C * (NTilde a b (8 * n + a + 3 * b) : ℚ)) ↔
      (a, b) ∈ STilde := by
  refine ⟨mem_STilde_of_exists_rat_mul_NTilde hab h4, fun hS ↦ ?_⟩
  rw [STilde_def] at hS
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hS
  rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨1, fun n ↦ by simpa using congrArg (Nat.cast : ℕ → ℚ) (NStar_zero_four_eq_NTilde n)⟩
  · exact ⟨1 / 36, zero_left_mul_NTilde_of_right NStar_eight_zero_eq_one_thirty_sixth_NTilde⟩
  · exact ⟨1, fun n ↦ by
      simpa using congrArg (Nat.cast : ℕ → ℚ) (lemma_identities_ii (a := 1) (b := 1) rfl n)⟩
  · exact ⟨1 / 6, fun n ↦ by simpa using lemma_identities_iii n⟩
  · exact ⟨1 / 3, fun n ↦ by simpa using NStar_two_two_eq_one_third_NTilde n⟩
  · exact ⟨1, fun n ↦ by
      simpa using congrArg (Nat.cast : ℕ → ℚ) (lemma_identities_ii (a := 4) (b := 0) rfl n)⟩
  · exact ⟨1 / 6, fun n ↦ by simpa using NStar_five_one_eq_one_sixth_NTilde n⟩
  · exact ⟨1 / 36, fun n ↦ by simpa using NStar_eight_zero_eq_one_thirty_sixth_NTilde n⟩

end Papers.arxiv_2107_00787
