module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hester Graves, "The Minimal Euclidean
   Function on the Gaussian Integers", arXiv:2110.13112, https://arxiv.org/abs/2110.13112.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.EuclideanDomain.GaussianInt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimal $(1+i)$-ary Expansion Algorithm and Worked Example

This module formalizes Section 4 of Hester Graves, *"The Minimal Euclidean Function on the
Gaussian Integers"* (`arXiv:2110.13112v1`):

- **Even-length leading-term descent**: `evenTopTerm`, the four sector lemmas
  (`even_expansion_right`, `even_expansion_left`, `even_expansion_down`, `even_expansion_up`), and
  the combined theorem `even_expansion` determining a valid leading digit $u_{2k}$ whenever
  $\phi_{\mathbb{Z}[i]}(z) = 2k$.
- **Odd-length leading-term descent**: `oddTopTerm`, the four quadrant lemmas
  (`odd_expansion_first_quad`, `odd_expansion_third_quad`, `odd_expansion_fourth_quad`,
  `odd_expansion_second_quad`), and the combined theorem `odd_expansion` determining a valid
  leading digit $u_{2k+1}$ whenever $\phi_{\mathbb{Z}[i]}(z) = 2k + 1$.
- **Section 4 worked example on $90 + 44i$**: step-by-step minimal Euclidean function values
  along the descent chain ($90+44i \to 58+12i \to 42-4i \to 26-4i \to 18+4i \to 10+4i \to 6 \to 2$),
  the repaired expansion `example_90_add_44i_expansion` with $u_5 = -1$, and the counterexample
  `erratum_example_90_add_44i_counterexample` showing that the printed term $-i(1+i)^5$ yields
  $82 + 44i \ne 90 + 44i$.

## Main declarations

- `Papers.arxiv_2110_13112.evenTopTerm`, `Papers.arxiv_2110_13112.even_expansion`,
  `Papers.arxiv_2110_13112.even_expansion_right`,
  `Papers.arxiv_2110_13112.even_expansion_left`,
  `Papers.arxiv_2110_13112.even_expansion_down`,
  `Papers.arxiv_2110_13112.even_expansion_up`: leading-term descent when $\phi_{\mathbb{Z}[i]}(z)$
  is even.
- `Papers.arxiv_2110_13112.oddTopTerm`, `Papers.arxiv_2110_13112.odd_expansion`,
  `Papers.arxiv_2110_13112.odd_expansion_first_quad`,
  `Papers.arxiv_2110_13112.odd_expansion_third_quad`,
  `Papers.arxiv_2110_13112.odd_expansion_fourth_quad`,
  `Papers.arxiv_2110_13112.odd_expansion_second_quad`: leading-term descent when
  $\phi_{\mathbb{Z}[i]}(z)$ is odd.
- `Papers.arxiv_2110_13112.minimalEuclideanFunction_58_add_12i` through
  `Papers.arxiv_2110_13112.example_90_add_44i_expansion`,
  `Papers.arxiv_2110_13112.erratum_example_90_add_44i_counterexample`: Section 4 example chain
  and repaired expansion for $90 + 44i$.

## Source correspondence

- `main.tex` (`arXiv:2110.13112v1`):
  - Section 4 (`even_expansion`): `evenTopTerm`, `even_expansion_right`,
    `even_expansion_left`, `even_expansion_down`, `even_expansion_up`, `even_expansion`.
  - Section 4 (`odd_expansion`): `oddTopTerm`, `odd_expansion_first_quad`,
    `odd_expansion_third_quad`, `odd_expansion_fourth_quad`, `odd_expansion_second_quad`,
    `odd_expansion`.
  - Section 4 (`Example` on `90 + 44i`): `minimalEuclideanFunction_58_add_12i`,
    `minimalEuclideanFunction_42_sub_4i`, `minimalEuclideanFunction_26_sub_4i`,
    `minimalEuclideanFunction_18_add_4i`, `minimalEuclideanFunction_10_add_4i`,
    `minimalEuclideanFunction_six`, `minimalEuclideanFunction_two`,
    `two_eq_neg_i_mul_one_add_i_sq`, `example_90_add_44i_expansion`,
    `example_90_add_44i_mem_baseOnePlusISet`.

## Formalization Notes

- Section 4 `Example` on `90 + 44i` (lines 1191, 1196–1197): the paper computes
  $u_5 (1 + i)^5 = 4(1 + i)$ from $\phi_{\mathbb{Z}[i]}(10 + 4i) = 5$, which requires $u_5 = -1$
  since $(1 + i)^5 = -4(1 + i)$, but prints $u_5 = -i$ and the term $-i(1 + i)^5$ in the
  displayed expansion. Evaluating the printed expression yields $82 + 44i \ne 90 + 44i$
  (`erratum_example_90_add_44i_counterexample`), whereas replacing $u_5 = -i$ by $u_5 = -1$
  gives $90 + 44i$ (`example_90_add_44i_expansion`).
-/
@[expose] public section

namespace Papers.arxiv_2110_13112

open GaussianInt EuclideanDomain Zsqrtd

/-! ### Shared private helpers for expansions -/

private lemma one_add_i_sq_eq_two_i : (⟨1, 1⟩ : GaussianInt) ^ 2 = ⟨0, 1⟩ * 2 := by decide

private lemma two_pow_mul_re (j : ℕ) (s : GaussianInt) :
    ((2 : GaussianInt) ^ j * s).re = (2 : ℤ) ^ j * s.re := by
  rw [show (2 : GaussianInt) ^ j = (((2 : ℤ) ^ j : ℤ) : GaussianInt) by push_cast; rfl,
    Zsqrtd.re_smul]

private lemma two_pow_mul_im (j : ℕ) (s : GaussianInt) :
    ((2 : GaussianInt) ^ j * s).im = (2 : ℤ) ^ j * s.im := by
  rw [show (2 : GaussianInt) ^ j = (((2 : ℤ) ^ j : ℤ) : GaussianInt) by push_cast; rfl,
    Zsqrtd.im_smul]

private lemma two_pow_re (k : ℕ) : ((2 : GaussianInt) ^ k).re = (2 : ℤ) ^ k := by
  simpa using two_pow_mul_re k 1

private lemma two_pow_im (k : ℕ) : ((2 : GaussianInt) ^ k).im = 0 := by
  simpa using two_pow_mul_im k 1

private lemma neg_i_pow_mul_one_add_i_pow_two_mul (k : ℕ) :
    (⟨0, -1⟩ : GaussianInt) ^ k * (⟨1, 1⟩ : GaussianInt) ^ (2 * k) = (2 : GaussianInt) ^ k := by
  rw [pow_mul, one_add_i_sq_eq_two_i, mul_pow, ← mul_assoc, ← mul_pow,
    show (⟨0, -1⟩ : GaussianInt) * ⟨0, 1⟩ = 1 by decide, one_pow, one_mul]

private lemma neg_i_pow_mul_one_add_i_pow_two_mul_add_one (k : ℕ) :
    (⟨0, -1⟩ : GaussianInt) ^ k * (⟨1, 1⟩ : GaussianInt) ^ (2 * k + 1) =
      (2 : GaussianInt) ^ k * ⟨1, 1⟩ := by
  rw [pow_succ, ← mul_assoc, neg_i_pow_mul_one_add_i_pow_two_mul]

private lemma exists_expansion_snoc {m : ℕ} {b w : GaussianInt}
    (hb : b ∈ baseOnePlusISet m) (hw : w ∈ baseDigits) :
    ∃ v : Fin (m + 2) → GaussianInt,
      (∀ j, v j ∈ baseDigits) ∧
      b + w * (⟨1, 1⟩ : GaussianInt) ^ (m + 1) =
        ∑ j : Fin (m + 2), v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) ∧
      v ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = w := by
  rcases (mem_baseOnePlusISet_def m b).mp hb with ⟨v', hv', rfl⟩
  refine ⟨Fin.snoc v' w, ?_, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simpa using hw
    · simpa using hv' j'
  · conv_rhs => rw [Fin.sum_univ_castSucc]
    simp
  · exact Fin.snoc_last (α := fun _ ↦ GaussianInt) w v'

private lemma exists_expansion_of_unit_mul {N : ℕ} {u : GaussianIntˣ} {z top : GaussianInt}
    {idx : Fin N}
    (hex : ∃ v' : Fin N → GaussianInt,
      (∀ j, v' j ∈ baseDigits) ∧
      (u : GaussianInt) * z = ∑ j : Fin N, v' j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) ∧
      v' idx * (⟨1, 1⟩ : GaussianInt) ^ (idx : ℕ) = top) :
    ∃ v : Fin N → GaussianInt,
      (∀ j, v j ∈ baseDigits) ∧
      z = ∑ j : Fin N, v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) ∧
      v idx * (⟨1, 1⟩ : GaussianInt) ^ (idx : ℕ) = (↑u⁻¹ : GaussianInt) * top := by
  rcases hex with ⟨v', hv', hsum, htop⟩
  refine ⟨fun j ↦ (↑u⁻¹ : GaussianInt) * v' j, fun j ↦ ?_, ?_, ?_⟩
  · exact (unit_mul_mem_baseDigits_iff (Units.isUnit u⁻¹) _).mpr (hv' j)
  · calc z = (↑u⁻¹ : GaussianInt) * ((u : GaussianInt) * z) := by simp [← mul_assoc]
      _ = (↑u⁻¹ : GaussianInt) * ∑ j : Fin N, v' j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) := by
          rw [hsum]
      _ = ∑ j : Fin N, (↑u⁻¹ : GaussianInt) * v' j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [mul_assoc, htop]

private lemma not_two_dvd_int_gcd_iff (x y : ℤ) :
    ¬ (2 ∣ Int.gcd x y) ↔ x % 2 ≠ 0 ∨ y % 2 ≠ 0 := by
  rw [Int.gcd_eq_natAbs_gcd_natAbs, Nat.dvd_gcd_iff]
  have hx : 2 ∣ x.natAbs ↔ x % 2 = 0 := by
    rw [← Int.natCast_dvd, Int.dvd_iff_emod_eq_zero]
    norm_num
  have hy : 2 ∣ y.natAbs ↔ y % 2 = 0 := by
    rw [← Int.natCast_dvd, Int.dvd_iff_emod_eq_zero]
    norm_num
  rw [hx, hy]
  tauto

/-! ### Even-length leading-term descent -/

/-- Canonical top term $u_{2k} (1+i)^{2k}$ when $\phi_{\mathbb{Z}[i]}(z) = 2k$ is even,
selecting $2^k$, $-2^k$, $-2^k i$, or $2^k i$ according to the coordinate sector of $z$. -/
def evenTopTerm (k : ℕ) (z : GaussianInt) : GaussianInt :=
  if |z.im| ≤ z.re then (2 : GaussianInt) ^ k
  else if |z.im| ≤ -z.re then -(2 : GaussianInt) ^ k
  else if |z.re| ≤ -z.im then -(2 : GaussianInt) ^ k * ⟨0, 1⟩
  else (2 : GaussianInt) ^ k * ⟨0, 1⟩

/-- Definitional formula for `evenTopTerm`. -/
theorem evenTopTerm_def (k : ℕ) (z : GaussianInt) :
    evenTopTerm k z =
      if |z.im| ≤ z.re then (2 : GaussianInt) ^ k
      else if |z.im| ≤ -z.re then -(2 : GaussianInt) ^ k
      else if |z.re| ≤ -z.im then -(2 : GaussianInt) ^ k * ⟨0, 1⟩
      else (2 : GaussianInt) ^ k * ⟨0, 1⟩ := rfl

private lemma even_sub_pow_mem_baseOnePlusISet {z : GaussianInt} (hz : z ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) (hphi : minimalEuclideanFunction GaussianInt z = 2 * k)
    (hsec : |z.im| ≤ z.re) :
    z - (2 : GaussianInt) ^ k ∈ baseOnePlusISet (2 * k - 1) := by
  have hz_mem : z ∈ baseOnePlusISet (2 * k) :=
    (minimalEuclideanFunction_gaussianInt_le_iff z (2 * k)).mp (le_of_eq hphi)
  have hz_nmem : z ∉ baseOnePlusISet (2 * k - 1) := by
    intro h
    have hle := (minimalEuclideanFunction_gaussianInt_le_iff z (2 * k - 1)).mpr h
    omega
  have hU := (baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet (2 * k)).subset ⟨hz_mem, hz⟩
  rw [Set.mem_iUnion₂] at hU
  rcases hU with ⟨j, hj, s, hs, rfl⟩
  dsimp only at hz_mem hz_nmem hphi hsec ⊢
  have hj_le : j ≤ k := by simp only [Finset.mem_range] at hj; omega
  have hpj_pos : (0 : ℤ) < (2 : ℤ) ^ j := pow_pos (by decide : (0 : ℤ) < 2) j
  have hs_sec : |s.im| ≤ s.re := by
    rw [two_pow_mul_re, two_pow_mul_im, abs_mul, abs_of_pos hpj_pos] at hsec
    exact (mul_le_mul_iff_right₀ hpj_pos).mp (by linarith)
  have hs_nn : 0 ≤ s.re := le_trans (abs_nonneg s.im) hs_sec
  rcases eq_or_lt_of_le hj_le with rfl | hj_lt
  · rw [Nat.sub_self, snowflakeSet_zero_eq] at hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    have hs1 : s = 1 := by
      rcases hs with rfl | rfl | rfl | rfl
      · rfl
      · exfalso; simp at hs_sec
      · exfalso; simp at hs_sec
      · exfalso; simp at hs_sec
    rw [hs1, mul_one, sub_self]
    exact zero_mem_baseOnePlusISet _
  · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le hj_lt.le
    subst hm_eq
    have hm : 1 ≤ m := by omega
    have hsm : s ∈ snowflakeSet (2 * m) := by
      rwa [show 2 * (j + m) - 2 * j = 2 * m by omega] at hs
    have hs_nprev : s ∉ snowflakeSet (2 * m - 1) := by
      intro hmem
      apply hz_nmem
      exact ((baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet (2 * (j + m) - 1)).symm.subset
        (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), s,
          by rwa [show 2 * (j + m) - 1 - 2 * j = 2 * m - 1 by omega], rfl⟩)).1
    have hsm_def := (mem_snowflakeSet_def (2 * m) s).mp hsm
    have hre_abs : |s.re| = s.re := abs_of_nonneg hs_nn
    have hw_double : (wSeq (2 * m + 1) : ℤ) = 2 * (wSeq (2 * m - 1) : ℤ) := by
      have h := wSeq_add_two (2 * m - 1)
      rw [show 2 * m - 1 + 2 = 2 * m + 1 by omega] at h
      exact_mod_cast h
    have him_le : |s.im| ≤ (wSeq (2 * m - 1) : ℤ) - 2 := by
      have h1 : 2 * |s.im| ≤ s.re + |s.im| := by omega
      have h2 : s.re + |s.im| ≤ (wSeq (2 * m + 1) : ℤ) - 3 := by
        rw [← hre_abs]; exact hsm_def.2.2.2.2
      omega
    have hnot_prev : s.re > (wSeq (2 * m - 1) : ℤ) - 2 ∨
        s.re + |s.im| > (wSeq (2 * m) : ℤ) - 3 := by
      by_contra hcon
      apply hs_nprev
      rw [mem_snowflakeSet_def, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
      refine ⟨hsm_def.1, hsm_def.2.1, ?_, ?_, ?_⟩
      · rw [hre_abs]; omega
      · exact him_le
      · rw [hre_abs]; omega
    have h2m_le_w : (2 : ℤ) ^ m ≤ (wSeq (2 * m - 1) : ℤ) - 2 := by
      rcases Nat.exists_eq_add_of_le' hm with ⟨r, rfl⟩
      rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, wSeq_two_mul_add_one]
      push_cast
      have hp : (1 : ℤ) ≤ 2 ^ r := pow_pos (by decide : (0 : ℤ) < 2) r
      have h2 : (2 : ℤ) ^ (r + 2) = 4 * 2 ^ r := by ring
      have h3 : (2 : ℤ) ^ (r + 1) = 2 * 2 ^ r := by ring
      omega
    have hw_sub : (wSeq (2 * m) : ℤ) - (wSeq (2 * m - 1) : ℤ) = (2 : ℤ) ^ m := by
      have h := wSeq_pred_two_mul_add_pow hm
      zify at h
      omega
    have h2m_le_re : (2 : ℤ) ^ m ≤ s.re := by
      rcases hnot_prev with hr | hsum <;> omega
    have hstep1 : (wSeq (2 * m - 1) : ℤ) + (2 : ℤ) ^ m = wSeq (2 * m) := by
      exact_mod_cast wSeq_pred_two_mul_add_pow hm
    have hstep2 : (wSeq (2 * m) : ℤ) + (2 : ℤ) ^ m = wSeq (2 * m + 1) := by
      exact_mod_cast wSeq_two_mul_add_pow m
    have h_no2 : ¬ (2 ∣ Int.gcd (s.re - (2 : ℤ) ^ m) s.im) := by
      rw [not_two_dvd_int_gcd_iff]
      have hs_no2 := (not_two_dvd_int_gcd_iff s.re s.im).mp hsm_def.2.1
      have hpow2 : (2 : ℤ) ^ m % 2 = 0 := by
        rcases Nat.exists_eq_add_of_le' hm with ⟨r, rfl⟩
        rw [pow_succ]; omega
      rcases hs_no2 with ho | ho
      · left; omega
      · exact Or.inr ho
    have hne_sub : s - (2 : GaussianInt) ^ m ≠ 0 := by
      intro h0
      apply h_no2
      have hre0 : s.re - (2 : ℤ) ^ m = 0 := by
        simpa [two_pow_re] using congrArg Zsqrtd.re h0
      have him0 : s.im = 0 := by
        simpa [two_pow_im] using congrArg Zsqrtd.im h0
      rw [hre0, him0]
      decide
    have hsub_sn : s - (2 : GaussianInt) ^ m ∈ snowflakeSet (2 * m - 1) := by
      rw [mem_snowflakeSet_def, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
      have hre_sub : (s - (2 : GaussianInt) ^ m).re = s.re - (2 : ℤ) ^ m := by
        rw [re_sub, two_pow_re]
      have him_sub : (s - (2 : GaussianInt) ^ m).im = s.im := by
        rw [im_sub, two_pow_im, sub_zero]
      have hsub_abs : |s.re - (2 : ℤ) ^ m| = s.re - (2 : ℤ) ^ m := abs_of_nonneg (by omega)
      have hre_le : s.re ≤ (wSeq (2 * m) : ℤ) - 2 := by rw [← hre_abs]; exact hsm_def.2.2.1
      have hsum_le : s.re + |s.im| ≤ (wSeq (2 * m + 1) : ℤ) - 3 := by
        rw [← hre_abs]; exact hsm_def.2.2.2.2
      refine ⟨hne_sub, ?_, ?_, ?_, ?_⟩
      · rw [hre_sub, him_sub]; exact h_no2
      · rw [hre_sub, hsub_abs]; omega
      · rw [him_sub]; exact him_le
      · rw [hre_sub, him_sub, hsub_abs]; omega
    have hscale : (2 : GaussianInt) ^ j * s - (2 : GaussianInt) ^ (j + m) =
        (2 : GaussianInt) ^ j * (s - (2 : GaussianInt) ^ m) := by
      rw [mul_sub, ← pow_add]
    rw [hscale]
    exact ((baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet (2 * (j + m) - 1)).symm.subset
      (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), _,
        by rwa [show 2 * (j + m) - 1 - 2 * j = 2 * m - 1 by omega], rfl⟩)).1

/-- Right-sector leading term when $\phi_{\mathbb{Z}[i]}(z) = 2k$ and $|\mathrm{Im}(z)| \le
\mathrm{Re}(z)$: there is a $(1+i)$-ary expansion of length $2k+1$ with top term $2^k$. -/
theorem even_expansion_right {z : GaussianInt} (hz : z ≠ 0) {k : ℕ}
    (hphi : minimalEuclideanFunction GaussianInt z = 2 * k) (hsec : |z.im| ≤ z.re) :
    ∃ v : Fin (2 * k + 1) → GaussianInt,
      (∀ j, v j ∈ baseDigits) ∧
      z = ∑ j : Fin (2 * k + 1), v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) ∧
      v ⟨2 * k, by omega⟩ * (⟨1, 1⟩ : GaussianInt) ^ (2 * k) = (2 : GaussianInt) ^ k := by
  rcases k with _ | k'
  · have hz_mem : z ∈ baseOnePlusISet 0 :=
      (minimalEuclideanFunction_gaussianInt_le_iff z 0).mp (le_of_eq hphi)
    rw [mem_baseOnePlusISet_zero_iff] at hz_mem
    have hz1 : z = 1 := by
      simp only [mem_baseDigits_iff, isUnit_iff_eq] at hz_mem
      rcases hz_mem with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hz
      · rfl
      · exfalso; simp at hsec
      · exfalso; simp at hsec
      · exfalso; simp at hsec
    refine ⟨fun _ ↦ 1, fun _ ↦ by simp, ?_, ?_⟩
    · simp [hz1]
    · simp
  · have hsub := even_sub_pow_mem_baseOnePlusISet hz (by omega : 1 ≤ k' + 1) hphi hsec
    have hdeg : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
    rw [hdeg] at hsub
    have hu : (⟨0, -1⟩ : GaussianInt) ^ (k' + 1) ∈ baseDigits :=
      (mem_baseDigits_iff _).mpr (Or.inr ((isUnit_iff_eq.mpr (by decide)).pow _))
    obtain ⟨v, hv, hsum, htop⟩ := exists_expansion_snoc hsub hu
    refine ⟨v, hv, ?_, ?_⟩
    · have hz_eq : z = z - (2 : GaussianInt) ^ (k' + 1) +
          (⟨0, -1⟩ : GaussianInt) ^ (k' + 1) * (⟨1, 1⟩ : GaussianInt) ^ (2 * k' + 1 + 1) := by
        rw [show 2 * k' + 1 + 1 = 2 * (k' + 1) by omega, neg_i_pow_mul_one_add_i_pow_two_mul]
        ring
      exact hz_eq.trans hsum
    · change v ⟨2 * (k' + 1), _⟩ * (⟨1, 1⟩ : GaussianInt) ^ (2 * (k' + 1)) = _
      have hidx : (⟨2 * (k' + 1), by omega⟩ : Fin (2 * k' + 3)) =
          ⟨2 * k' + 1 + 1, Nat.lt_succ_self (2 * k' + 1 + 1)⟩ := by
        ext; dsimp; omega
      rw [hidx, htop, neg_i_pow_mul_one_add_i_pow_two_mul]

private lemma even_expansion_of_unit_mul {z : GaussianInt} (hz : z ≠ 0) {k : ℕ}
    (hphi : minimalEuclideanFunction GaussianInt z = 2 * k) (u : GaussianIntˣ)
    (hsec' : |((u : GaussianInt) * z).im| ≤ ((u : GaussianInt) * z).re) :
    ∃ v : Fin (2 * k + 1) → GaussianInt,
      (∀ j, v j ∈ baseDigits) ∧
      z = ∑ j : Fin (2 * k + 1), v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) ∧
      v ⟨2 * k, by omega⟩ * (⟨1, 1⟩ : GaussianInt) ^ (2 * k) =
        (↑u⁻¹ : GaussianInt) * (2 : GaussianInt) ^ k := by
  have huz : (u : GaussianInt) * z ≠ 0 := mul_ne_zero (Units.ne_zero u) hz
  have hphi' : minimalEuclideanFunction GaussianInt ((u : GaussianInt) * z) = 2 * k := by
    rw [minimalEuclideanFunction_unit_mul (Units.isUnit u) z, hphi]
  exact exists_expansion_of_unit_mul (even_expansion_right huz hphi' hsec')

/-- Left-sector leading term when $\phi_{\mathbb{Z}[i]}(z) = 2k$ and $|\mathrm{Im}(z)| \le
-\mathrm{Re}(z)$: there is a $(1+i)$-ary expansion of length $2k+1$ with top term $-2^k$. -/
theorem even_expansion_left {z : GaussianInt} (hz : z ≠ 0) {k : ℕ}
    (hphi : minimalEuclideanFunction GaussianInt z = 2 * k) (hsec : |z.im| ≤ -z.re) :
    ∃ v : Fin (2 * k + 1) → GaussianInt,
      (∀ j, v j ∈ baseDigits) ∧
      z = ∑ j : Fin (2 * k + 1), v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) ∧
      v ⟨2 * k, by omega⟩ * (⟨1, 1⟩ : GaussianInt) ^ (2 * k) = -(2 : GaussianInt) ^ k := by
  let u : GaussianIntˣ := ⟨-1, -1, by decide, by decide⟩
  obtain ⟨v, hv, hsum, htop⟩ :=
    even_expansion_of_unit_mul hz hphi u (by simpa [u] using hsec)
  refine ⟨v, hv, hsum, ?_⟩
  rw [htop]
  change (-1 : GaussianInt) * (2 : GaussianInt) ^ k = -(2 : GaussianInt) ^ k
  ring

/-- Down-sector leading term when $\phi_{\mathbb{Z}[i]}(z) = 2k$ and $|\mathrm{Re}(z)| \le
-\mathrm{Im}(z)$: there is a $(1+i)$-ary expansion of length $2k+1$ with top term $-2^k i$. -/
theorem even_expansion_down {z : GaussianInt} (hz : z ≠ 0) {k : ℕ}
    (hphi : minimalEuclideanFunction GaussianInt z = 2 * k) (hsec : |z.re| ≤ -z.im) :
    ∃ v : Fin (2 * k + 1) → GaussianInt,
      (∀ j, v j ∈ baseDigits) ∧
      z = ∑ j : Fin (2 * k + 1), v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) ∧
      v ⟨2 * k, by omega⟩ * (⟨1, 1⟩ : GaussianInt) ^ (2 * k) = -(2 : GaussianInt) ^ k * ⟨0, 1⟩ := by
  let u : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩
  obtain ⟨v, hv, hsum, htop⟩ :=
    even_expansion_of_unit_mul hz hphi u (by simpa [u] using hsec)
  refine ⟨v, hv, hsum, ?_⟩
  rw [htop]
  change (⟨0, -1⟩ : GaussianInt) * (2 : GaussianInt) ^ k = -(2 : GaussianInt) ^ k * ⟨0, 1⟩
  rw [show (⟨0, -1⟩ : GaussianInt) = -(⟨0, 1⟩ : GaussianInt) by decide]
  ring

/-- Up-sector leading term when $\phi_{\mathbb{Z}[i]}(z) = 2k$ and $|\mathrm{Re}(z)| \le
\mathrm{Im}(z)$: there is a $(1+i)$-ary expansion of length $2k+1$ with top term $2^k i$. -/
theorem even_expansion_up {z : GaussianInt} (hz : z ≠ 0) {k : ℕ}
    (hphi : minimalEuclideanFunction GaussianInt z = 2 * k) (hsec : |z.re| ≤ z.im) :
    ∃ v : Fin (2 * k + 1) → GaussianInt,
      (∀ j, v j ∈ baseDigits) ∧
      z = ∑ j : Fin (2 * k + 1), v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) ∧
      v ⟨2 * k, by omega⟩ * (⟨1, 1⟩ : GaussianInt) ^ (2 * k) = (2 : GaussianInt) ^ k * ⟨0, 1⟩ := by
  let u : GaussianIntˣ := ⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩
  obtain ⟨v, hv, hsum, htop⟩ :=
    even_expansion_of_unit_mul hz hphi u (by simpa [u] using hsec)
  refine ⟨v, hv, hsum, ?_⟩
  rw [htop]
  change (⟨0, 1⟩ : GaussianInt) * (2 : GaussianInt) ^ k = (2 : GaussianInt) ^ k * ⟨0, 1⟩
  ring

/-- Unified leading-term descent for even minimal Euclidean value: if $z \ne 0$ has
$\phi_{\mathbb{Z}[i]}(z) = 2k$, then $z$ admits a $(1+i)$-ary expansion of length $2k+1$ with
top term `evenTopTerm k z`. -/
theorem even_expansion {z : GaussianInt} (hz : z ≠ 0) {k : ℕ}
    (hphi : minimalEuclideanFunction GaussianInt z = 2 * k) :
    ∃ v : Fin (2 * k + 1) → GaussianInt,
      (∀ j, v j ∈ baseDigits) ∧
      z = ∑ j : Fin (2 * k + 1), v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) ∧
      v ⟨2 * k, by omega⟩ * (⟨1, 1⟩ : GaussianInt) ^ (2 * k) = evenTopTerm k z := by
  rw [evenTopTerm_def]
  split_ifs with h1 h2 h3
  · exact even_expansion_right hz hphi h1
  · exact even_expansion_left hz hphi h2
  · exact even_expansion_down hz hphi h3
  · have h4 : |z.re| ≤ z.im := by
      rcases le_total 0 z.re with hre | hre <;> rcases le_total 0 z.im with him | him <;>
        simp only [abs_of_nonneg, abs_of_nonpos, *] at h1 h2 h3 ⊢ <;> omega
    exact even_expansion_up hz hphi h4

/-! ### Odd-length leading-term descent -/

/-- Canonical top term $u_{2k+1} (1+i)^{2k+1}$ when $\phi_{\mathbb{Z}[i]}(z) = 2k + 1$ is odd,
selecting $\pm 2^k (1 \pm i)$ according to the quadrant of $z$. -/
def oddTopTerm (k : ℕ) (z : GaussianInt) : GaussianInt :=
  if 0 ≤ z.re ∧ 0 ≤ z.im then (2 : GaussianInt) ^ k * ⟨1, 1⟩
  else if z.re ≤ 0 ∧ z.im ≤ 0 then -(2 : GaussianInt) ^ k * ⟨1, 1⟩
  else if 0 ≤ z.re ∧ z.im ≤ 0 then (2 : GaussianInt) ^ k * ⟨1, -1⟩
  else -(2 : GaussianInt) ^ k * ⟨1, -1⟩

/-- Definitional formula for `oddTopTerm`. -/
theorem oddTopTerm_def (k : ℕ) (z : GaussianInt) :
    oddTopTerm k z =
      if 0 ≤ z.re ∧ 0 ≤ z.im then (2 : GaussianInt) ^ k * ⟨1, 1⟩
      else if z.re ≤ 0 ∧ z.im ≤ 0 then -(2 : GaussianInt) ^ k * ⟨1, 1⟩
      else if 0 ≤ z.re ∧ z.im ≤ 0 then (2 : GaussianInt) ^ k * ⟨1, -1⟩
      else -(2 : GaussianInt) ^ k * ⟨1, -1⟩ := rfl

private lemma odd_sub_pow_mem_baseOnePlusISet {z : GaussianInt} (hz : z ≠ 0) {k : ℕ}
    (hphi : minimalEuclideanFunction GaussianInt z = 2 * k + 1)
    (hquad : 0 ≤ z.re ∧ 0 ≤ z.im) :
    z - (2 : GaussianInt) ^ k * ⟨1, 1⟩ ∈ baseOnePlusISet (2 * k) := by
  have hz_mem : z ∈ baseOnePlusISet (2 * k + 1) :=
    (minimalEuclideanFunction_gaussianInt_le_iff z (2 * k + 1)).mp (le_of_eq hphi)
  have hz_nmem : z ∉ baseOnePlusISet (2 * k) := by
    intro h
    have hle := (minimalEuclideanFunction_gaussianInt_le_iff z (2 * k)).mpr h
    omega
  have hU := (baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet (2 * k + 1)).subset ⟨hz_mem, hz⟩
  rw [Set.mem_iUnion₂] at hU
  rcases hU with ⟨j, hj, s, hs, rfl⟩
  dsimp only at hz_mem hz_nmem hphi hquad ⊢
  have hj_le : j ≤ k := by simp only [Finset.mem_range] at hj; omega
  have hpj_pos : (0 : ℤ) < (2 : ℤ) ^ j := pow_pos (by decide : (0 : ℤ) < 2) j
  have hs_quad : 0 ≤ s.re ∧ 0 ≤ s.im := by
    rw [two_pow_mul_re, two_pow_mul_im] at hquad
    exact ⟨(mul_nonneg_iff_of_pos_left hpj_pos).mp hquad.1,
      (mul_nonneg_iff_of_pos_left hpj_pos).mp hquad.2⟩
  rcases eq_or_lt_of_le hj_le with rfl | hj_lt
  · rw [show 2 * j + 1 - 2 * j = 1 by omega] at hs
    have hs_n0 : s ∉ snowflakeSet 0 := by
      intro hmem
      apply hz_nmem
      exact ((baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet (2 * j)).symm.subset
        (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), s,
          by simpa using hmem, rfl⟩)).1
    have hs1 := (mem_snowflakeSet_def 1 s).mp hs
    simp only [wSeq_one, show wSeq 2 = 6 by decide, Nat.cast_ofNat, Int.reduceSub] at hs1
    have hsre_abs : |s.re| = s.re := abs_of_nonneg hs_quad.1
    have hsim_abs : |s.im| = s.im := abs_of_nonneg hs_quad.2
    rw [hsre_abs, hsim_abs] at hs1
    have hsre_nn : 0 ≤ s.re := hs_quad.1
    have hsim_nn : 0 ≤ s.im := hs_quad.2
    have hsre_le : s.re ≤ 2 := hs1.2.2.1
    have hsim_le : s.im ≤ 2 := hs1.2.2.2.1
    have hsub_base : s - ⟨1, 1⟩ ∈ baseOnePlusISet 0 := by
      rw [mem_baseOnePlusISet_zero_iff]
      interval_cases hre : s.re <;> interval_cases him : s.im
      · exfalso; apply hs1.1; ext <;> assumption
      · exfalso
        have hs_eq : s = ⟨0, 1⟩ := by ext <;> assumption
        exact hs_n0 (by rw [snowflakeSet_zero_eq, hs_eq]; simp)
      · exfalso; exact hs1.2.1 (by decide)
      · exfalso
        have hs_eq : s = 1 := by ext <;> assumption
        exact hs_n0 (by rw [snowflakeSet_zero_eq, hs_eq]; simp)
      · have : s - ⟨1, 1⟩ = 0 := by ext <;> simp [*]
        rw [this]; simp
      · have : s - ⟨1, 1⟩ = ⟨0, 1⟩ := by ext <;> simp [*]
        rw [this, mem_baseDigits_iff]; exact Or.inr (isUnit_iff_eq.mpr (by decide))
      · exfalso; exact hs1.2.1 (by decide)
      · have : s - ⟨1, 1⟩ = 1 := by ext <;> simp [*]
        rw [this, mem_baseDigits_iff]; exact Or.inr isUnit_one
      · exfalso; omega
    have hscale : (2 : GaussianInt) ^ j * s - (2 : GaussianInt) ^ j * ⟨1, 1⟩ =
        (2 : GaussianInt) ^ j * (s - ⟨1, 1⟩) := by ring
    rw [hscale]
    simpa [Nat.zero_add] using two_pow_mul_mem_baseOnePlusISet (n := 0) (j := j) hsub_base
  · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le hj_lt.le
    subst hm_eq
    have hm : 1 ≤ m := by omega
    have hsm : s ∈ snowflakeSet (2 * m + 1) := by
      rwa [show 2 * (j + m) + 1 - 2 * j = 2 * m + 1 by omega] at hs
    have hs_nprev : s ∉ snowflakeSet (2 * m) := by
      intro hmem
      apply hz_nmem
      exact ((baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet (2 * (j + m))).symm.subset
        (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), s,
          by rwa [show 2 * (j + m) - 2 * j = 2 * m by omega], rfl⟩)).1
    have hsm_def := (mem_snowflakeSet_def (2 * m + 1) s).mp hsm
    have hre_abs : |s.re| = s.re := abs_of_nonneg hs_quad.1
    have him_abs : |s.im| = s.im := abs_of_nonneg hs_quad.2
    have hw2m : (wSeq (2 * m) : ℤ) = 3 * (2 : ℤ) ^ m := by
      rw [wSeq_two_mul]; push_cast; ring
    have hw2m1 : (wSeq (2 * m + 1) : ℤ) = 4 * (2 : ℤ) ^ m := by
      rw [wSeq_two_mul_add_one]; push_cast; ring
    have hw2m2 : (wSeq (2 * m + 2) : ℤ) = 6 * (2 : ℤ) ^ m := by
      rw [wSeq_add_two]; push_cast; rw [hw2m]; ring
    have h2m_ge2 : (2 : ℤ) ≤ (2 : ℤ) ^ m := by
      rcases Nat.exists_eq_add_of_le' hm with ⟨r, rfl⟩
      have := pow_pos (by decide : (0 : ℤ) < 2) r
      rw [pow_succ]; omega
    have hsre_le : s.re ≤ 4 * (2 : ℤ) ^ m - 2 := by
      have := hsm_def.2.2.1; rw [hre_abs, hw2m1] at this; exact this
    have hsim_le : s.im ≤ 4 * (2 : ℤ) ^ m - 2 := by
      have := hsm_def.2.2.2.1; rw [him_abs, hw2m1] at this; exact this
    have hsum_le : s.re + s.im ≤ 6 * (2 : ℤ) ^ m - 3 := by
      have := hsm_def.2.2.2.2
      rw [hre_abs, him_abs, show 2 * m + 1 + 1 = 2 * m + 2 by omega, hw2m2] at this
      exact this
    have h_no2 : ¬ (2 ∣ Int.gcd (s.re - (2 : ℤ) ^ m) (s.im - (2 : ℤ) ^ m)) := by
      rw [not_two_dvd_int_gcd_iff]
      have hs_no2 := (not_two_dvd_int_gcd_iff s.re s.im).mp hsm_def.2.1
      have hpow2 : (2 : ℤ) ^ m % 2 = 0 := by
        rcases Nat.exists_eq_add_of_le' hm with ⟨r, rfl⟩
        rw [pow_succ]; omega
      rcases hs_no2 with ho | ho
      · left; omega
      · right; omega
    have hne_sub : s - (2 : GaussianInt) ^ m * ⟨1, 1⟩ ≠ 0 := by
      intro h0
      apply h_no2
      have hre_sh : ((2 : GaussianInt) ^ m * ⟨1, 1⟩).re = (2 : ℤ) ^ m := by
        simpa using two_pow_mul_re m ⟨1, 1⟩
      have him_sh : ((2 : GaussianInt) ^ m * ⟨1, 1⟩).im = (2 : ℤ) ^ m := by
        simpa using two_pow_mul_im m ⟨1, 1⟩
      have hre0 : s.re - (2 : ℤ) ^ m = 0 := by
        simpa [hre_sh] using congrArg Zsqrtd.re h0
      have him0 : s.im - (2 : ℤ) ^ m = 0 := by
        simpa [him_sh] using congrArg Zsqrtd.im h0
      rw [hre0, him0]
      decide
    have h_not_both_le : ¬ (s.re ≤ (2 : ℤ) ^ m ∧ s.im ≤ (2 : ℤ) ^ m) := by
      rintro ⟨h1, h2⟩
      apply hs_nprev
      rw [mem_snowflakeSet_def, hw2m, hw2m1]
      refine ⟨hsm_def.1, hsm_def.2.1, ?_, ?_, ?_⟩
      · rw [hre_abs]; omega
      · rw [him_abs]; omega
      · rw [hre_abs, him_abs]; omega
    have hsub_sn : s - (2 : GaussianInt) ^ m * ⟨1, 1⟩ ∈ snowflakeSet (2 * m) := by
      rw [mem_snowflakeSet_def, hw2m, hw2m1]
      have hre_sh : ((2 : GaussianInt) ^ m * ⟨1, 1⟩).re = (2 : ℤ) ^ m := by
        simpa using two_pow_mul_re m ⟨1, 1⟩
      have him_sh : ((2 : GaussianInt) ^ m * ⟨1, 1⟩).im = (2 : ℤ) ^ m := by
        simpa using two_pow_mul_im m ⟨1, 1⟩
      rw [re_sub, im_sub, hre_sh, him_sh]
      refine ⟨hne_sub, h_no2, ?_, ?_, ?_⟩
      · rw [abs_le]; constructor <;> omega
      · rw [abs_le]; constructor <;> omega
      · rcases le_total ((2 : ℤ) ^ m) s.re with hr | hr <;>
          rcases le_total ((2 : ℤ) ^ m) s.im with hi | hi
        · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
        · rw [abs_of_nonneg (by omega), abs_of_nonpos (by omega)]
          by_cases him0 : s.im = 0
          · have hsre_odd : s.re % 2 ≠ 0 := by
              have hs_no2 := (not_two_dvd_int_gcd_iff s.re s.im).mp hsm_def.2.1
              rcases hs_no2 with ho | ho
              · exact ho
              · exfalso; apply ho; simp [him0]
            have hpow_even : (4 * (2 : ℤ) ^ m - 2) % 2 = 0 := by omega
            have hsre_strict : s.re ≤ 4 * (2 : ℤ) ^ m - 3 := by omega
            omega
          · omega
        · rw [abs_of_nonpos (by omega), abs_of_nonneg (by omega)]
          by_cases hre0 : s.re = 0
          · have hsim_odd : s.im % 2 ≠ 0 := by
              have hs_no2 := (not_two_dvd_int_gcd_iff s.re s.im).mp hsm_def.2.1
              rcases hs_no2 with ho | ho
              · exfalso; apply ho; simp [hre0]
              · exact ho
            have hpow_even : (4 * (2 : ℤ) ^ m - 2) % 2 = 0 := by omega
            have hsim_strict : s.im ≤ 4 * (2 : ℤ) ^ m - 3 := by omega
            omega
          · omega
        · exfalso; exact h_not_both_le ⟨hr, hi⟩
    have hscale : (2 : GaussianInt) ^ j * s - (2 : GaussianInt) ^ (j + m) * ⟨1, 1⟩ =
        (2 : GaussianInt) ^ j * (s - (2 : GaussianInt) ^ m * ⟨1, 1⟩) := by
      rw [mul_sub, ← mul_assoc, ← pow_add]
    rw [hscale]
    exact ((baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet (2 * (j + m))).symm.subset
      (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), _,
        by rwa [show 2 * (j + m) - 2 * j = 2 * m by omega], rfl⟩)).1

/-- First-quadrant leading term when $\phi_{\mathbb{Z}[i]}(z) = 2k + 1$ and
$0 \le \mathrm{Re}(z), \mathrm{Im}(z)$: there is a $(1+i)$-ary expansion of length $2k+2$ with
top term $2^k (1 + i)$. -/
theorem odd_expansion_first_quad {z : GaussianInt} (hz : z ≠ 0) {k : ℕ}
    (hphi : minimalEuclideanFunction GaussianInt z = 2 * k + 1)
    (hquad : 0 ≤ z.re ∧ 0 ≤ z.im) :
    ∃ v : Fin (2 * k + 2) → GaussianInt,
      (∀ j, v j ∈ baseDigits) ∧
      z = ∑ j : Fin (2 * k + 2), v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) ∧
      v ⟨2 * k + 1, by omega⟩ * (⟨1, 1⟩ : GaussianInt) ^ (2 * k + 1) =
        (2 : GaussianInt) ^ k * ⟨1, 1⟩ := by
  have hsub := odd_sub_pow_mem_baseOnePlusISet hz hphi hquad
  have hu : (⟨0, -1⟩ : GaussianInt) ^ k ∈ baseDigits :=
    (mem_baseDigits_iff _).mpr (Or.inr ((isUnit_iff_eq.mpr (by decide)).pow _))
  obtain ⟨v, hv, hsum, htop⟩ := exists_expansion_snoc hsub hu
  refine ⟨v, hv, ?_, ?_⟩
  · rw [← hsum, neg_i_pow_mul_one_add_i_pow_two_mul_add_one]
    ring
  · rw [htop, neg_i_pow_mul_one_add_i_pow_two_mul_add_one]

/-- Third-quadrant leading term when $\phi_{\mathbb{Z}[i]}(z) = 2k + 1$ and
$\mathrm{Re}(z), \mathrm{Im}(z) \le 0$: there is a $(1+i)$-ary expansion of length $2k+2$ with
top term $-2^k (1 + i)$. -/
theorem odd_expansion_third_quad {z : GaussianInt} (hz : z ≠ 0) {k : ℕ}
    (hphi : minimalEuclideanFunction GaussianInt z = 2 * k + 1)
    (hquad : z.re ≤ 0 ∧ z.im ≤ 0) :
    ∃ v : Fin (2 * k + 2) → GaussianInt,
      (∀ j, v j ∈ baseDigits) ∧
      z = ∑ j : Fin (2 * k + 2), v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) ∧
      v ⟨2 * k + 1, by omega⟩ * (⟨1, 1⟩ : GaussianInt) ^ (2 * k + 1) =
        -(2 : GaussianInt) ^ k * ⟨1, 1⟩ := by
  let u : GaussianIntˣ := ⟨-1, -1, by decide, by decide⟩
  have huz : (u : GaussianInt) * z ≠ 0 := mul_ne_zero (Units.ne_zero u) hz
  have hphi' : minimalEuclideanFunction GaussianInt ((u : GaussianInt) * z) = 2 * k + 1 := by
    rw [minimalEuclideanFunction_unit_mul (Units.isUnit u) z, hphi]
  have hquad' : 0 ≤ ((u : GaussianInt) * z).re ∧ 0 ≤ ((u : GaussianInt) * z).im := by
    simpa [u] using hquad
  obtain ⟨v, hv, hsum, htop⟩ := exists_expansion_of_unit_mul
    (odd_expansion_first_quad huz hphi' hquad')
  refine ⟨v, hv, hsum, ?_⟩
  rw [htop]
  change (-1 : GaussianInt) * ((2 : GaussianInt) ^ k * ⟨1, 1⟩) = -(2 : GaussianInt) ^ k * ⟨1, 1⟩
  ring

/-- Fourth-quadrant leading term when $\phi_{\mathbb{Z}[i]}(z) = 2k + 1$ and
$0 \le \mathrm{Re}(z)$, $\mathrm{Im}(z) \le 0$: there is a $(1+i)$-ary expansion of length
$2k+2$ with top term $2^k (1 - i)$. -/
theorem odd_expansion_fourth_quad {z : GaussianInt} (hz : z ≠ 0) {k : ℕ}
    (hphi : minimalEuclideanFunction GaussianInt z = 2 * k + 1)
    (hquad : 0 ≤ z.re ∧ z.im ≤ 0) :
    ∃ v : Fin (2 * k + 2) → GaussianInt,
      (∀ j, v j ∈ baseDigits) ∧
      z = ∑ j : Fin (2 * k + 2), v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) ∧
      v ⟨2 * k + 1, by omega⟩ * (⟨1, 1⟩ : GaussianInt) ^ (2 * k + 1) =
        (2 : GaussianInt) ^ k * ⟨1, -1⟩ := by
  let u : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩
  have huz : (u : GaussianInt) * z ≠ 0 := mul_ne_zero (Units.ne_zero u) hz
  have hphi' : minimalEuclideanFunction GaussianInt ((u : GaussianInt) * z) = 2 * k + 1 := by
    rw [minimalEuclideanFunction_unit_mul (Units.isUnit u) z, hphi]
  have hquad' : 0 ≤ ((u : GaussianInt) * z).re ∧ 0 ≤ ((u : GaussianInt) * z).im := by
    simpa [u] using And.intro hquad.2 hquad.1
  obtain ⟨v, hv, hsum, htop⟩ := exists_expansion_of_unit_mul
    (odd_expansion_first_quad huz hphi' hquad')
  refine ⟨v, hv, hsum, ?_⟩
  rw [htop]
  change (⟨0, -1⟩ : GaussianInt) * ((2 : GaussianInt) ^ k * ⟨1, 1⟩) =
    (2 : GaussianInt) ^ k * ⟨1, -1⟩
  rw [show (⟨0, -1⟩ : GaussianInt) * ((2 : GaussianInt) ^ k * ⟨1, 1⟩) =
    (2 : GaussianInt) ^ k * ((⟨0, -1⟩ : GaussianInt) * ⟨1, 1⟩) by ring,
    show (⟨0, -1⟩ : GaussianInt) * ⟨1, 1⟩ = ⟨1, -1⟩ by decide]

/-- Second-quadrant leading term when $\phi_{\mathbb{Z}[i]}(z) = 2k + 1$ and
$\mathrm{Re}(z) \le 0$, $0 \le \mathrm{Im}(z)$: there is a $(1+i)$-ary expansion of length
$2k+2$ with top term $-2^k (1 - i)$. -/
theorem odd_expansion_second_quad {z : GaussianInt} (hz : z ≠ 0) {k : ℕ}
    (hphi : minimalEuclideanFunction GaussianInt z = 2 * k + 1)
    (hquad : z.re ≤ 0 ∧ 0 ≤ z.im) :
    ∃ v : Fin (2 * k + 2) → GaussianInt,
      (∀ j, v j ∈ baseDigits) ∧
      z = ∑ j : Fin (2 * k + 2), v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) ∧
      v ⟨2 * k + 1, by omega⟩ * (⟨1, 1⟩ : GaussianInt) ^ (2 * k + 1) =
        -(2 : GaussianInt) ^ k * ⟨1, -1⟩ := by
  let u : GaussianIntˣ := ⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩
  have huz : (u : GaussianInt) * z ≠ 0 := mul_ne_zero (Units.ne_zero u) hz
  have hphi' : minimalEuclideanFunction GaussianInt ((u : GaussianInt) * z) = 2 * k + 1 := by
    rw [minimalEuclideanFunction_unit_mul (Units.isUnit u) z, hphi]
  have hquad' : 0 ≤ ((u : GaussianInt) * z).re ∧ 0 ≤ ((u : GaussianInt) * z).im := by
    simpa [u] using And.intro hquad.2 hquad.1
  obtain ⟨v, hv, hsum, htop⟩ := exists_expansion_of_unit_mul
    (odd_expansion_first_quad huz hphi' hquad')
  refine ⟨v, hv, hsum, ?_⟩
  rw [htop]
  change (⟨0, 1⟩ : GaussianInt) * ((2 : GaussianInt) ^ k * ⟨1, 1⟩) =
    -(2 : GaussianInt) ^ k * ⟨1, -1⟩
  rw [show (⟨0, 1⟩ : GaussianInt) * ((2 : GaussianInt) ^ k * ⟨1, 1⟩) =
    (2 : GaussianInt) ^ k * ((⟨0, 1⟩ : GaussianInt) * ⟨1, 1⟩) by ring,
    show (⟨0, 1⟩ : GaussianInt) * ⟨1, 1⟩ = -⟨1, -1⟩ by decide]
  ring

/-- Unified leading-term descent for odd minimal Euclidean value: if $z \ne 0$ has
$\phi_{\mathbb{Z}[i]}(z) = 2k + 1$, then $z$ admits a $(1+i)$-ary expansion of length $2k+2$
with top term `oddTopTerm k z`. -/
theorem odd_expansion {z : GaussianInt} (hz : z ≠ 0) {k : ℕ}
    (hphi : minimalEuclideanFunction GaussianInt z = 2 * k + 1) :
    ∃ v : Fin (2 * k + 2) → GaussianInt,
      (∀ j, v j ∈ baseDigits) ∧
      z = ∑ j : Fin (2 * k + 2), v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) ∧
      v ⟨2 * k + 1, by omega⟩ * (⟨1, 1⟩ : GaussianInt) ^ (2 * k + 1) = oddTopTerm k z := by
  rw [oddTopTerm_def]
  split_ifs with h1 h2 h3
  · exact odd_expansion_first_quad hz hphi h1
  · exact odd_expansion_third_quad hz hphi h2
  · exact odd_expansion_fourth_quad hz hphi h3
  · have h4 : z.re ≤ 0 ∧ 0 ≤ z.im := by omega
    exact odd_expansion_second_quad hz hphi h4

/-! ### Section 4 worked example on `90 + 44i` and its erratum -/

private lemma not_two_mul_mem_baseOnePlusISet_of_octagonal_fail {n m : ℕ} (hm : 2 * 1 ≤ n)
    (hm_eq : m = n - 2) {z s : GaussianInt} (hz_eq : z = (2 : GaussianInt) * s)
    (hmem : z ∈ baseOnePlusISet n)
    (hfail : ¬ (s.linfNorm ≤ (wSeq m : ℤ) - 2 ∧ s.l1Norm ≤ (wSeq (m + 1) : ℤ) - 3)) :
    False := by
  have hmem' : (2 : GaussianInt) ^ 1 * s ∈ baseOnePlusISet n := by simpa [← hz_eq] using hmem
  have hdiv := div_two_pow_mem_baseOnePlusISet hmem' hm
  rw [← hm_eq] at hdiv
  exact hfail ((mem_octagonalBound_iff m s).mp (mem_octagonalBound_of_mem_baseOnePlusISet hdiv))

/-- Minimal Euclidean value $\phi_{\mathbb{Z}[i]}(2) = 2$. -/
theorem minimalEuclideanFunction_two :
    minimalEuclideanFunction GaussianInt (2 : GaussianInt) = 2 := by
  have hle : minimalEuclideanFunction GaussianInt (2 : GaussianInt) ≤ 2 := by
    rw [minimalEuclideanFunction_gaussianInt_le_iff]
    have h1 : (1 : GaussianInt) ∈ baseOnePlusISet 0 := by
      rw [mem_baseOnePlusISet_zero_iff, mem_baseDigits_iff]; exact Or.inr isUnit_one
    simpa using two_pow_mul_mem_baseOnePlusISet (n := 0) (j := 1) h1
  have hnot : ¬ (minimalEuclideanFunction GaussianInt (2 : GaussianInt) ≤ 1) := by
    rw [minimalEuclideanFunction_gaussianInt_le_iff]
    intro hmem
    have htv := two_mul_twoVal_le_of_mem_baseOnePlusISet hmem
    have h2 : (2 : GaussianInt).twoVal = 1 := by
      rw [twoVal_eq_iff (by decide) 1, two_pow_dvd_iff, two_pow_dvd_iff]
      decide
    omega
  omega

/-- Algebraic identity $2 = -i(1 + i)^2$ used in the final step of the $90 + 44i$ expansion. -/
theorem two_eq_neg_i_mul_one_add_i_sq :
    (2 : GaussianInt) = -(⟨0, 1⟩ : GaussianInt) * (⟨1, 1⟩ : GaussianInt) ^ 2 := by
  decide

/-- Minimal Euclidean value $\phi_{\mathbb{Z}[i]}(6) = 4$. -/
theorem minimalEuclideanFunction_six :
    minimalEuclideanFunction GaussianInt (6 : GaussianInt) = 4 := by
  have hle : minimalEuclideanFunction GaussianInt (6 : GaussianInt) ≤ 4 := by
    rw [minimalEuclideanFunction_gaussianInt_le_iff]
    have h2 : (2 : GaussianInt) ∈ baseOnePlusISet 3 :=
      baseOnePlusISet_mono (by omega)
        ((minimalEuclideanFunction_gaussianInt_le_iff 2 2).mp
          (by rw [minimalEuclideanFunction_two]))
    have heq : (6 : GaussianInt) = 2 + (-1 : GaussianInt) * (⟨1, 1⟩ : GaussianInt) ^ 4 := by
      decide
    rw [heq]
    exact mem_baseOnePlusISet_succ_of_add h2 ((mem_baseDigits_iff _).mpr (Or.inr isUnit_one.neg))
  have hnot : ¬ (minimalEuclideanFunction GaussianInt (6 : GaussianInt) ≤ 3) := by
    rw [minimalEuclideanFunction_gaussianInt_le_iff]
    intro hmem
    exact not_two_mul_mem_baseOnePlusISet_of_octagonal_fail (n := 3) (m := 1) (by omega) rfl
      (by decide : (6 : GaussianInt) = 2 * 3) hmem (by decide)
  omega

/-- Minimal Euclidean value $\phi_{\mathbb{Z}[i]}(10 + 4i) = 5$. -/
theorem minimalEuclideanFunction_10_add_4i :
    minimalEuclideanFunction GaussianInt (⟨10, 4⟩ : GaussianInt) = 5 := by
  have hle : minimalEuclideanFunction GaussianInt (⟨10, 4⟩ : GaussianInt) ≤ 5 := by
    rw [minimalEuclideanFunction_gaussianInt_le_iff]
    have h6 : (6 : GaussianInt) ∈ baseOnePlusISet 4 :=
      (minimalEuclideanFunction_gaussianInt_le_iff 6 4).mp (by rw [minimalEuclideanFunction_six])
    have heq : (⟨10, 4⟩ : GaussianInt) = 6 + (-1 : GaussianInt) * (⟨1, 1⟩ : GaussianInt) ^ 5 := by
      decide
    rw [heq]
    exact mem_baseOnePlusISet_succ_of_add h6 ((mem_baseDigits_iff _).mpr (Or.inr isUnit_one.neg))
  have hnot : ¬ (minimalEuclideanFunction GaussianInt (⟨10, 4⟩ : GaussianInt) ≤ 4) := by
    rw [minimalEuclideanFunction_gaussianInt_le_iff]
    intro hmem
    exact not_two_mul_mem_baseOnePlusISet_of_octagonal_fail (n := 4) (m := 2) (by omega) rfl
      (by decide : (⟨10, 4⟩ : GaussianInt) = 2 * ⟨5, 2⟩) hmem (by decide)
  omega

/-- Minimal Euclidean value $\phi_{\mathbb{Z}[i]}(18 + 4i) = 6$. -/
theorem minimalEuclideanFunction_18_add_4i :
    minimalEuclideanFunction GaussianInt (⟨18, 4⟩ : GaussianInt) = 6 := by
  have hle : minimalEuclideanFunction GaussianInt (⟨18, 4⟩ : GaussianInt) ≤ 6 := by
    rw [minimalEuclideanFunction_gaussianInt_le_iff]
    have h10 : (⟨10, 4⟩ : GaussianInt) ∈ baseOnePlusISet 5 :=
      (minimalEuclideanFunction_gaussianInt_le_iff ⟨10, 4⟩ 5).mp
        (by rw [minimalEuclideanFunction_10_add_4i])
    have heq : (⟨18, 4⟩ : GaussianInt) =
        ⟨10, 4⟩ + (⟨0, 1⟩ : GaussianInt) * (⟨1, 1⟩ : GaussianInt) ^ 6 := by decide
    rw [heq]
    exact mem_baseOnePlusISet_succ_of_add h10
      ((mem_baseDigits_iff _).mpr (Or.inr (isUnit_iff_eq.mpr (by decide))))
  have hnot : ¬ (minimalEuclideanFunction GaussianInt (⟨18, 4⟩ : GaussianInt) ≤ 5) := by
    rw [minimalEuclideanFunction_gaussianInt_le_iff]
    intro hmem
    exact not_two_mul_mem_baseOnePlusISet_of_octagonal_fail (n := 5) (m := 3) (by omega) rfl
      (by decide : (⟨18, 4⟩ : GaussianInt) = 2 * ⟨9, 2⟩) hmem (by decide)
  omega

/-- Minimal Euclidean value $\phi_{\mathbb{Z}[i]}(26 - 4i) = 7$. -/
theorem minimalEuclideanFunction_26_sub_4i :
    minimalEuclideanFunction GaussianInt (⟨26, -4⟩ : GaussianInt) = 7 := by
  have hle : minimalEuclideanFunction GaussianInt (⟨26, -4⟩ : GaussianInt) ≤ 7 := by
    rw [minimalEuclideanFunction_gaussianInt_le_iff]
    have h18 : (⟨18, 4⟩ : GaussianInt) ∈ baseOnePlusISet 6 :=
      (minimalEuclideanFunction_gaussianInt_le_iff ⟨18, 4⟩ 6).mp
        (by rw [minimalEuclideanFunction_18_add_4i])
    have heq : (⟨26, -4⟩ : GaussianInt) =
        ⟨18, 4⟩ + (1 : GaussianInt) * (⟨1, 1⟩ : GaussianInt) ^ 7 := by decide
    rw [heq]
    exact mem_baseOnePlusISet_succ_of_add h18 ((mem_baseDigits_iff _).mpr (Or.inr isUnit_one))
  have hnot : ¬ (minimalEuclideanFunction GaussianInt (⟨26, -4⟩ : GaussianInt) ≤ 6) := by
    rw [minimalEuclideanFunction_gaussianInt_le_iff]
    intro hmem
    exact not_two_mul_mem_baseOnePlusISet_of_octagonal_fail (n := 6) (m := 4) (by omega) rfl
      (by decide : (⟨26, -4⟩ : GaussianInt) = 2 * ⟨13, -2⟩) hmem (by decide)
  omega

/-- Minimal Euclidean value $\phi_{\mathbb{Z}[i]}(42 - 4i) = 8$. -/
theorem minimalEuclideanFunction_42_sub_4i :
    minimalEuclideanFunction GaussianInt (⟨42, -4⟩ : GaussianInt) = 8 := by
  have hle : minimalEuclideanFunction GaussianInt (⟨42, -4⟩ : GaussianInt) ≤ 8 := by
    rw [minimalEuclideanFunction_gaussianInt_le_iff]
    have h26 : (⟨26, -4⟩ : GaussianInt) ∈ baseOnePlusISet 7 :=
      (minimalEuclideanFunction_gaussianInt_le_iff ⟨26, -4⟩ 7).mp
        (by rw [minimalEuclideanFunction_26_sub_4i])
    have heq : (⟨42, -4⟩ : GaussianInt) =
        ⟨26, -4⟩ + (1 : GaussianInt) * (⟨1, 1⟩ : GaussianInt) ^ 8 := by decide
    rw [heq]
    exact mem_baseOnePlusISet_succ_of_add h26 ((mem_baseDigits_iff _).mpr (Or.inr isUnit_one))
  have hnot : ¬ (minimalEuclideanFunction GaussianInt (⟨42, -4⟩ : GaussianInt) ≤ 7) := by
    rw [minimalEuclideanFunction_gaussianInt_le_iff]
    intro hmem
    exact not_two_mul_mem_baseOnePlusISet_of_octagonal_fail (n := 7) (m := 5) (by omega) rfl
      (by decide : (⟨42, -4⟩ : GaussianInt) = 2 * ⟨21, -2⟩) hmem (by decide)
  omega

/-- Minimal Euclidean value $\phi_{\mathbb{Z}[i]}(58 + 12i) = 9$. -/
theorem minimalEuclideanFunction_58_add_12i :
    minimalEuclideanFunction GaussianInt (⟨58, 12⟩ : GaussianInt) = 9 := by
  have hle : minimalEuclideanFunction GaussianInt (⟨58, 12⟩ : GaussianInt) ≤ 9 := by
    rw [minimalEuclideanFunction_gaussianInt_le_iff]
    have h42 : (⟨42, -4⟩ : GaussianInt) ∈ baseOnePlusISet 8 :=
      (minimalEuclideanFunction_gaussianInt_le_iff ⟨42, -4⟩ 8).mp
        (by rw [minimalEuclideanFunction_42_sub_4i])
    have heq : (⟨58, 12⟩ : GaussianInt) =
        ⟨42, -4⟩ + (1 : GaussianInt) * (⟨1, 1⟩ : GaussianInt) ^ 9 := by decide
    rw [heq]
    exact mem_baseOnePlusISet_succ_of_add h42 ((mem_baseDigits_iff _).mpr (Or.inr isUnit_one))
  have hnot : ¬ (minimalEuclideanFunction GaussianInt (⟨58, 12⟩ : GaussianInt) ≤ 8) := by
    rw [minimalEuclideanFunction_gaussianInt_le_iff]
    intro hmem
    exact not_two_mul_mem_baseOnePlusISet_of_octagonal_fail (n := 8) (m := 6) (by omega) rfl
      (by decide : (⟨58, 12⟩ : GaussianInt) = 2 * ⟨29, 6⟩) hmem (by decide)
  omega

/-- Minimal Euclidean value $\phi_{\mathbb{Z}[i]}(90 + 44i) = 11$. -/
theorem minimalEuclideanFunction_90_add_44i :
    minimalEuclideanFunction GaussianInt (⟨90, 44⟩ : GaussianInt) = 11 :=
  minimalEuclideanFunction_ninety_add_44i

/-- Repaired minimal $(1+i)$-ary expansion of $90 + 44i$ with $u_5 = -1$ (correcting the printed
$u_5 = -i$). -/
theorem example_90_add_44i_expansion :
    -(⟨0, 1⟩ : GaussianInt) * ⟨1, 1⟩ ^ 11 + ⟨1, 1⟩ ^ 9 + ⟨1, 1⟩ ^ 8 + ⟨1, 1⟩ ^ 7 +
      ⟨0, 1⟩ * ⟨1, 1⟩ ^ 6 - ⟨1, 1⟩ ^ 5 - ⟨1, 1⟩ ^ 4 - ⟨0, 1⟩ * ⟨1, 1⟩ ^ 2 = ⟨90, 44⟩ := by
  decide

/-- The Gaussian integer $90 + 44i$ belongs to $B_{11}$ via the repaired digit vector with
$u_5 = -1$. -/
theorem example_90_add_44i_mem_baseOnePlusISet :
    (⟨90, 44⟩ : GaussianInt) ∈ baseOnePlusISet 11 := by
  rw [← minimalEuclideanFunction_gaussianInt_le_iff, minimalEuclideanFunction_90_add_44i]

/-- Erratum witness for the Section 4 worked example on $90 + 44i$: evaluating the printed
expression with $u_5 = -i$ yields $82 + 44i \ne 90 + 44i$. -/
theorem erratum_example_90_add_44i_counterexample :
    -(⟨0, 1⟩ : GaussianInt) * ⟨1, 1⟩ ^ 11 + ⟨1, 1⟩ ^ 9 + ⟨1, 1⟩ ^ 8 + ⟨1, 1⟩ ^ 7 +
      ⟨0, 1⟩ * ⟨1, 1⟩ ^ 6 - ⟨0, 1⟩ * ⟨1, 1⟩ ^ 5 - ⟨1, 1⟩ ^ 4 - ⟨0, 1⟩ * ⟨1, 1⟩ ^ 2 =
        (⟨82, 44⟩ : GaussianInt) ∧
      (⟨82, 44⟩ : GaussianInt) ≠ ⟨90, 44⟩ := by
  decide


end Papers.arxiv_2110_13112
