module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li and Lu Yan,
"The reciprocals of tails of the alternating Riemann zeta function",
arXiv:2106.10001v1, https://arxiv.org/abs/2106.10001. Original paper copyright
(c) 2021 Zhonghua Li and Lu Yan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.NumberTheory.LSeries.DirichletEta.Tail
public import Papers.arxiv_2106_10001.Defs
public import Papers.arxiv_2106_10001.PolyBounds
public import Papers.arxiv_2106_10001.Inequalities
public import Papers.arxiv_2106_10001.UnifiedBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Parts of Reciprocals of Alternating Riemann Zeta Tails at $s = 1, 2, 3, 4$

Formalization of Section 1 Theorems 1.1–1.4 (``, ``,
``, ``, lines 158–197) and Section 3 Subsections 3.1–3.4
(`lines 454–515`) of Zhonghua Li and Lu Yan, *The reciprocals of tails of the alternating
Riemann zeta function* (`arXiv:2106.10001v1`, `main.tex`), under
standard Lean axioms.

Building on the unified polynomial tail-enclosure theorem and real-axis reciprocal compatibility
established in `Papers.arxiv_2106_10001.UnifiedBounds` together with the telescoping rational
polynomial inequalities in `Papers.arxiv_2106_10001.Inequalities`, we prove:

1. **Explicit tail enclosures for $s = 1, 2, 3, 4$ (Subsections 3.1–3.4)**:
   - $s = 1$: `Papers.arxiv_2106_10001.dirichletEtaRealTail_one_even_bounds`,
     `Papers.arxiv_2106_10001.dirichletEtaRealTail_one_odd_bounds`.
   - $s = 2$: `Papers.arxiv_2106_10001.dirichletEtaRealTail_two_even_bounds`,
     `Papers.arxiv_2106_10001.dirichletEtaRealTail_two_odd_bounds`.
   - $s = 3$: `Papers.arxiv_2106_10001.dirichletEtaRealTail_three_even_bounds`,
     `Papers.arxiv_2106_10001.dirichletEtaRealTail_three_odd_bounds`.
   - $s = 4$: `Papers.arxiv_2106_10001.dirichletEtaRealTail_four_even_bounds`,
     `Papers.arxiv_2106_10001.dirichletEtaRealTail_four_odd_bounds`.
2. **Closed-form integer-part formulas for $\lfloor \zeta_n^*(s)^{-1} \rfloor$ (Theorems 1.1–1.4)**:
   - $s = 1$: `Papers.arxiv_2106_10001.floor_inv_dirichletEtaRealTail_one_of_even`,
     `Papers.arxiv_2106_10001.floor_inv_dirichletEtaRealTail_one_of_odd`,
     `Papers.arxiv_2106_10001.floor_inv_dirichletEtaRealTail_one`,
     `Papers.arxiv_2106_10001.floor_re_inv_dirichletEtaTail_one`.
   - $s = 2$: `Papers.arxiv_2106_10001.floor_inv_dirichletEtaRealTail_two_of_even`,
     `Papers.arxiv_2106_10001.floor_inv_dirichletEtaRealTail_two_of_odd`,
     `Papers.arxiv_2106_10001.floor_inv_dirichletEtaRealTail_two`,
     `Papers.arxiv_2106_10001.floor_re_inv_dirichletEtaTail_two`.
   - $s = 3$: `Papers.arxiv_2106_10001.floor_inv_dirichletEtaRealTail_three_two_mul`,
     `Papers.arxiv_2106_10001.floor_inv_dirichletEtaRealTail_three_two_mul_add_one`,
     `Papers.arxiv_2106_10001.floor_inv_dirichletEtaRealTail_three_of_even`,
     `Papers.arxiv_2106_10001.floor_inv_dirichletEtaRealTail_three_of_odd`,
     `Papers.arxiv_2106_10001.floor_inv_dirichletEtaRealTail_three`,
     `Papers.arxiv_2106_10001.floor_re_inv_dirichletEtaTail_three`.
   - $s = 4$: `Papers.arxiv_2106_10001.floor_inv_dirichletEtaRealTail_four_of_even`,
     `Papers.arxiv_2106_10001.floor_inv_dirichletEtaRealTail_four_of_odd`,
     `Papers.arxiv_2106_10001.floor_inv_dirichletEtaRealTail_four`,
     `Papers.arxiv_2106_10001.floor_re_inv_dirichletEtaTail_four`.

## Formalization Notes

None in Subsections 3.1–3.4 or Theorems 1.1–1.4 (for the threshold subscript typo in Theorem 3.1,
see `Papers.arxiv_2106_10001.UnifiedBounds` and `README.md#formalization-notes`).
-/

public section

open Complex Filter PaperLib.DirichletEta Polynomial
open scoped Polynomial

namespace Papers.arxiv_2106_10001

/-! ### Case $s = 1$: alternating harmonic tail bounds and reciprocal integer parts -/

/-- For every positive even integer $n \ge 1$, the alternating harmonic tail satisfies
$-\frac{1}{2n - 1} < \eta_n(1) < -\frac{1}{2n}$. -/
theorem dirichletEtaRealTail_one_even_bounds {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    -1 / (2 * (n : ℝ) - 1) < dirichletEtaRealTail n 1 ∧
      dirichletEtaRealTail n 1 < -1 / (2 * (n : ℝ)) := by
  have hn2 : 2 * 1 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
  have hb := (dirichletEtaRealTail_bounds_of_poly (s := 1) le_rfl
    (f_s := evenBoundPoly1) (g_s := oddBoundPoly1) le_rfl le_rfl
    tendsto_abs_evenBoundPoly1_atTop tendsto_abs_oddBoundPoly1_atTop
    (fun _ hk ↦ evenBoundPoly1_telescoping_bounds_pow_one hk)
    (fun _ hk ↦ oddBoundPoly1_telescoping_bounds_pow_one hk)).1 n heven hn2
  have hlo_eq : 1 / ((↑(evenBoundPoly1.eval ((n : ℚ) / 2)) : ℝ) + 1) =
      -1 / (2 * (n : ℝ) - 1) := by
    simp only [evenBoundPoly1_eval]; push_cast
    rw [show -4 * ((n : ℝ) / 2) + 1 = -(2 * (n : ℝ) - 1) by ring, div_neg, neg_div]
  have hhi_eq : 1 / (↑(evenBoundPoly1.eval ((n : ℚ) / 2)) : ℝ) = -1 / (2 * (n : ℝ)) := by
    simp only [evenBoundPoly1_eval]; push_cast
    rw [show -4 * ((n : ℝ) / 2) = -(2 * (n : ℝ)) by ring, div_neg, neg_div]
  simpa only [Nat.cast_one, hlo_eq, hhi_eq] using hb

/-- For every odd natural number $n$, the alternating harmonic tail satisfies
$\frac{1}{2n} < \eta_n(1) < \frac{1}{2n - 1}$. -/
theorem dirichletEtaRealTail_one_odd_bounds {n : ℕ} (hodd : Odd n) :
    1 / (2 * (n : ℝ)) < dirichletEtaRealTail n 1 ∧
      dirichletEtaRealTail n 1 < 1 / (2 * (n : ℝ) - 1) := by
  have hn1 : 2 * 1 - 1 ≤ n := by obtain ⟨m, rfl⟩ := hodd; omega
  have hb := (dirichletEtaRealTail_bounds_of_poly (s := 1) le_rfl
    (f_s := evenBoundPoly1) (g_s := oddBoundPoly1) le_rfl le_rfl
    tendsto_abs_evenBoundPoly1_atTop tendsto_abs_oddBoundPoly1_atTop
    (fun _ hk ↦ evenBoundPoly1_telescoping_bounds_pow_one hk)
    (fun _ hk ↦ oddBoundPoly1_telescoping_bounds_pow_one hk)).2 n hodd hn1
  have hlo_eq : 1 / ((↑(oddBoundPoly1.eval (((n : ℚ) + 1) / 2)) : ℝ) + 1) =
      1 / (2 * (n : ℝ)) := by
    simp only [oddBoundPoly1_eval]; push_cast; congr 1; ring
  have hhi_eq : 1 / (↑(oddBoundPoly1.eval (((n : ℚ) + 1) / 2)) : ℝ) =
      1 / (2 * (n : ℝ) - 1) := by
    simp only [oddBoundPoly1_eval]; push_cast; congr 1; ring
  simpa only [Nat.cast_one, hlo_eq, hhi_eq] using hb

/-- For every even integer $n \ge 2$, the integer part of the reciprocal of $\eta_n(1)$ equals
$-2n$. -/
theorem floor_inv_dirichletEtaRealTail_one_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ⌊(dirichletEtaRealTail n 1)⁻¹⌋ = -(2 * (n : ℤ)) := by
  obtain ⟨hlo, hhi⟩ := dirichletEtaRealTail_one_even_bounds (by omega) heven
  refine floor_inv_eq_of_neg_bounds (by omega) ?_ ?_
  · rwa [show ((_ : ℤ) : ℝ) + 1 = -(2 * (n : ℝ) - 1) by push_cast; ring, div_neg, ← neg_div]
  · rwa [show ((_ : ℤ) : ℝ) = -(2 * (n : ℝ)) by push_cast; ring, div_neg, ← neg_div]

/-- For every odd integer $n \ge 1$, the integer part of the reciprocal of $\eta_n(1)$ equals
$2n - 1$. -/
theorem floor_inv_dirichletEtaRealTail_one_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    ⌊(dirichletEtaRealTail n 1)⁻¹⌋ = 2 * (n : ℤ) - 1 := by
  obtain ⟨hlo, hhi⟩ := dirichletEtaRealTail_one_odd_bounds hodd
  have hm : 1 ≤ 2 * (n : ℤ) - 1 := by omega
  refine floor_inv_eq_of_pos_bounds hm ?_ ?_
  · rwa [show ((_ : ℤ) : ℝ) + 1 = 2 * (n : ℝ) by push_cast; ring]
  · rwa [show ((_ : ℤ) : ℝ) = 2 * (n : ℝ) - 1 by push_cast; ring]

/-- Closed-form formula for the integer part of $\eta_n(1)^{-1}$ for every positive integer
$n \ge 1$: $-2n$ when $n$ is even and $2n - 1$ when $n$ is odd. -/
theorem floor_inv_dirichletEtaRealTail_one {n : ℕ} (hn : 1 ≤ n) :
    ⌊(dirichletEtaRealTail n 1)⁻¹⌋ =
      if Even n then -(2 * (n : ℤ)) else 2 * (n : ℤ) - 1 := by
  split_ifs with heven
  · exact floor_inv_dirichletEtaRealTail_one_of_even (by obtain ⟨m, rfl⟩ := heven; omega) heven
  · exact floor_inv_dirichletEtaRealTail_one_of_odd hn (Nat.not_even_iff_odd.mp heven)

/-- Complex reciprocal real-part integer part at $s = 1$ (Theorem 1.1, ``):
for every integer $n \ge 1$, $\lfloor \mathrm{Re}(\zeta_n^*(1)^{-1}) \rfloor$ equals $-2n$
when $n$ is even and $2n - 1$ when $n$ is odd. -/
theorem floor_re_inv_dirichletEtaTail_one {n : ℕ} (hn : 1 ≤ n) :
    ⌊((dirichletEtaTail n 1)⁻¹).re⌋ =
      if Even n then -(2 * (n : ℤ)) else 2 * (n : ℤ) - 1 := by
  rw [← Complex.ofReal_one, inv_dirichletEtaTail_ofReal_re hn one_pos,
    floor_inv_dirichletEtaRealTail_one hn]

/-! ### Case $s = 2$: quadratic tail bounds and reciprocal integer parts -/

/-- For every positive even integer $n \ge 1$, the alternating zeta tail at $s = 2$ satisfies
$-\frac{1}{2n^2 - 2n + 1} < \eta_n(2) < -\frac{1}{2n^2 - 2n + 2}$. -/
theorem dirichletEtaRealTail_two_even_bounds {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    -1 / (2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 1) < dirichletEtaRealTail n 2 ∧
      dirichletEtaRealTail n 2 < -1 / (2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 2) := by
  have hn2 : 2 * 1 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
  have hb := (dirichletEtaRealTail_bounds_of_poly (s := 2) (by decide)
    (f_s := evenBoundPoly2) (g_s := oddBoundPoly2) le_rfl le_rfl
    tendsto_abs_evenBoundPoly2_atTop tendsto_abs_oddBoundPoly2_atTop
    (fun _ hk ↦ evenBoundPoly2_telescoping_bounds hk)
    (fun _ hk ↦ oddBoundPoly2_telescoping_bounds hk)).1 n heven hn2
  have hlo_eq : 1 / ((↑(evenBoundPoly2.eval ((n : ℚ) / 2)) : ℝ) + 1) =
      -1 / (2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 1) := by
    simp only [evenBoundPoly2_eval]; push_cast
    rw [show -2 * (2 * ((n : ℝ) / 2) - 1 / 2) ^ 2 - 3 / 2 + 1 =
        -(2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 1) by ring, div_neg, neg_div]
  have hhi_eq : 1 / (↑(evenBoundPoly2.eval ((n : ℚ) / 2)) : ℝ) =
      -1 / (2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 2) := by
    simp only [evenBoundPoly2_eval]; push_cast
    rw [show -2 * (2 * ((n : ℝ) / 2) - 1 / 2) ^ 2 - 3 / 2 =
        -(2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 2) by ring, div_neg, neg_div]
  rw [hlo_eq, hhi_eq] at hb
  simpa only [Nat.cast_ofNat] using hb

/-- For every odd natural number $n$, the alternating zeta tail at $s = 2$ satisfies
$\frac{1}{2n^2 - 2n + 2} < \eta_n(2) < \frac{1}{2n^2 - 2n + 1}$. -/
theorem dirichletEtaRealTail_two_odd_bounds {n : ℕ} (hodd : Odd n) :
    1 / (2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 2) < dirichletEtaRealTail n 2 ∧
      dirichletEtaRealTail n 2 < 1 / (2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 1) := by
  have hn1 : 2 * 1 - 1 ≤ n := by obtain ⟨m, rfl⟩ := hodd; omega
  have hb := (dirichletEtaRealTail_bounds_of_poly (s := 2) (by decide)
    (f_s := evenBoundPoly2) (g_s := oddBoundPoly2) le_rfl le_rfl
    tendsto_abs_evenBoundPoly2_atTop tendsto_abs_oddBoundPoly2_atTop
    (fun _ hk ↦ evenBoundPoly2_telescoping_bounds hk)
    (fun _ hk ↦ oddBoundPoly2_telescoping_bounds hk)).2 n hodd hn1
  have hlo_eq : 1 / ((↑(oddBoundPoly2.eval (((n : ℚ) + 1) / 2)) : ℝ) + 1) =
      1 / (2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 2) := by
    simp only [oddBoundPoly2_eval]; push_cast; congr 1; ring
  have hhi_eq : 1 / (↑(oddBoundPoly2.eval (((n : ℚ) + 1) / 2)) : ℝ) =
      1 / (2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 1) := by
    simp only [oddBoundPoly2_eval]; push_cast; congr 1; ring
  rw [hlo_eq, hhi_eq] at hb
  simpa only [Nat.cast_ofNat] using hb

/-- For every even integer $n \ge 2$, the integer part of the reciprocal of $\eta_n(2)$ equals
$-(2n^2 - 2n + 1) - 1$. -/
theorem floor_inv_dirichletEtaRealTail_two_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ⌊(dirichletEtaRealTail n 2)⁻¹⌋ = -(2 * (n : ℤ) ^ 2 - 2 * (n : ℤ) + 1) - 1 := by
  obtain ⟨hlo, hhi⟩ := dirichletEtaRealTail_two_even_bounds (by omega) heven
  have hn_int : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  refine floor_inv_eq_of_neg_bounds (by nlinarith) ?_ ?_
  · rwa [show ((_ : ℤ) : ℝ) + 1 = -(2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 1) by push_cast; ring,
      div_neg, ← neg_div]
  · rwa [show ((_ : ℤ) : ℝ) = -(2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 2) by push_cast; ring,
      div_neg, ← neg_div]

/-- For every odd integer $n \ge 1$, the integer part of the reciprocal of $\eta_n(2)$ equals
$2n^2 - 2n + 1$. -/
theorem floor_inv_dirichletEtaRealTail_two_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    ⌊(dirichletEtaRealTail n 2)⁻¹⌋ = 2 * (n : ℤ) ^ 2 - 2 * (n : ℤ) + 1 := by
  obtain ⟨hlo, hhi⟩ := dirichletEtaRealTail_two_odd_bounds hodd
  have hn_int : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  refine floor_inv_eq_of_pos_bounds (by nlinarith) ?_ ?_
  · rwa [show ((_ : ℤ) : ℝ) + 1 = 2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 2 by push_cast; ring]
  · rwa [show ((_ : ℤ) : ℝ) = 2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 1 by push_cast; ring]

/-- Closed-form formula for the integer part of $\eta_n(2)^{-1}$ for every positive integer
$n \ge 1$: $-(2n^2 - 2n + 1) - 1$ when $n$ is even and $2n^2 - 2n + 1$ when $n$ is odd. -/
theorem floor_inv_dirichletEtaRealTail_two {n : ℕ} (hn : 1 ≤ n) :
    ⌊(dirichletEtaRealTail n 2)⁻¹⌋ =
      if Even n then -(2 * (n : ℤ) ^ 2 - 2 * (n : ℤ) + 1) - 1
      else 2 * (n : ℤ) ^ 2 - 2 * (n : ℤ) + 1 := by
  split_ifs with heven
  · exact floor_inv_dirichletEtaRealTail_two_of_even (by obtain ⟨m, rfl⟩ := heven; omega) heven
  · exact floor_inv_dirichletEtaRealTail_two_of_odd hn (Nat.not_even_iff_odd.mp heven)

/-- Complex reciprocal real-part integer part at $s = 2$ (Theorem 1.2, ``):
for every integer $n \ge 1$, $\lfloor \mathrm{Re}(\zeta_n^*(2)^{-1}) \rfloor$ equals
$-(2n^2 - 2n + 1) - 1$ when $n$ is even and $2n^2 - 2n + 1$ when $n$ is odd. -/
theorem floor_re_inv_dirichletEtaTail_two {n : ℕ} (hn : 1 ≤ n) :
    ⌊((dirichletEtaTail n 2)⁻¹).re⌋ =
      if Even n then -(2 * (n : ℤ) ^ 2 - 2 * (n : ℤ) + 1) - 1
      else 2 * (n : ℤ) ^ 2 - 2 * (n : ℤ) + 1 := by
  have hre := inv_dirichletEtaTail_ofReal_re (s := 2) hn (by norm_num)
  simp only [Complex.ofReal_ofNat] at hre
  rw [hre, floor_inv_dirichletEtaRealTail_two hn]

/-! ### Case $s = 3$: cubic tail bounds and reciprocal integer parts -/

/-- For every even integer $n \ge 22$, the alternating zeta tail at $s = 3$ satisfies
$-\frac{1}{2n^3 - 3n^2 + \frac{9}{2}n - 2} < \eta_n(3)
< -\frac{1}{2n^3 - 3n^2 + \frac{9}{2}n - 1}$. -/
theorem dirichletEtaRealTail_three_even_bounds {n : ℕ} (hn : 22 ≤ n) (heven : Even n) :
    -1 / (2 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 9 / 2 * (n : ℝ) - 2) <
        dirichletEtaRealTail n 3 ∧
      dirichletEtaRealTail n 3 <
        -1 / (2 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 9 / 2 * (n : ℝ) - 1) := by
  have hb := (dirichletEtaRealTail_bounds_of_poly (s := 3) (by decide)
    (f_s := evenBoundPoly3) (g_s := oddBoundPoly3) (k_even := 11) (k_odd := 4)
    (by decide) (by decide)
    tendsto_abs_evenBoundPoly3_atTop tendsto_abs_oddBoundPoly3_atTop
    (fun _ hk ↦ evenBoundPoly3_telescoping_bounds hk)
    (fun _ hk ↦ oddBoundPoly3_telescoping_bounds hk)).1 n heven hn
  have hlo_eq : 1 / ((↑(evenBoundPoly3.eval ((n : ℚ) / 2)) : ℝ) + 1) =
      -1 / (2 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 9 / 2 * (n : ℝ) - 2) := by
    simp only [evenBoundPoly3_eval]; push_cast
    rw [show -16 * ((n : ℝ) / 2) ^ 3 + 12 * ((n : ℝ) / 2) ^ 2 - 9 * ((n : ℝ) / 2) + 1 + 1 =
        -(2 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 9 / 2 * (n : ℝ) - 2) by ring, div_neg, neg_div]
  have hhi_eq : 1 / (↑(evenBoundPoly3.eval ((n : ℚ) / 2)) : ℝ) =
      -1 / (2 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 9 / 2 * (n : ℝ) - 1) := by
    simp only [evenBoundPoly3_eval]; push_cast
    rw [show -16 * ((n : ℝ) / 2) ^ 3 + 12 * ((n : ℝ) / 2) ^ 2 - 9 * ((n : ℝ) / 2) + 1 =
        -(2 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 9 / 2 * (n : ℝ) - 1) by ring, div_neg, neg_div]
  rw [hlo_eq, hhi_eq] at hb
  simpa only [Nat.cast_ofNat] using hb

/-- For every odd integer $n \ge 7$, the alternating zeta tail at $s = 3$ satisfies
$\frac{1}{2n^3 - 3n^2 + \frac{9}{2}n - \frac{3}{2}} < \eta_n(3)
< \frac{1}{2n^3 - 3n^2 + \frac{9}{2}n - \frac{5}{2}}$. -/
theorem dirichletEtaRealTail_three_odd_bounds {n : ℕ} (hn : 7 ≤ n) (hodd : Odd n) :
    1 / (2 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 9 / 2 * (n : ℝ) - 3 / 2) <
        dirichletEtaRealTail n 3 ∧
      dirichletEtaRealTail n 3 <
        1 / (2 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 9 / 2 * (n : ℝ) - 5 / 2) := by
  have hb := (dirichletEtaRealTail_bounds_of_poly (s := 3) (by decide)
    (f_s := evenBoundPoly3) (g_s := oddBoundPoly3) (k_even := 11) (k_odd := 4)
    (by decide) (by decide)
    tendsto_abs_evenBoundPoly3_atTop tendsto_abs_oddBoundPoly3_atTop
    (fun _ hk ↦ evenBoundPoly3_telescoping_bounds hk)
    (fun _ hk ↦ oddBoundPoly3_telescoping_bounds hk)).2 n hodd hn
  have hlo_eq : 1 / ((↑(oddBoundPoly3.eval (((n : ℚ) + 1) / 2)) : ℝ) + 1) =
      1 / (2 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 9 / 2 * (n : ℝ) - 3 / 2) := by
    simp only [oddBoundPoly3_eval]; push_cast; congr 1; ring
  have hhi_eq : 1 / (↑(oddBoundPoly3.eval (((n : ℚ) + 1) / 2)) : ℝ) =
      1 / (2 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 9 / 2 * (n : ℝ) - 5 / 2) := by
    simp only [oddBoundPoly3_eval]; push_cast; congr 1; ring
  rw [hlo_eq, hhi_eq] at hb
  simpa only [Nat.cast_ofNat] using hb

/-- Integer-parameterized formula for the reciprocal floor at $s = 3$ on even indices $n = 2m$
($m \ge 11$): $\lfloor \eta_{2m}(3)^{-1} \rfloor = -(16m^3 - 12m^2 + 9m - 1)$. -/
theorem floor_inv_dirichletEtaRealTail_three_two_mul {m : ℕ} (hm : 11 ≤ m) :
    ⌊(dirichletEtaRealTail (2 * m) 3)⁻¹⌋ =
      -(16 * (m : ℤ) ^ 3 - 12 * (m : ℤ) ^ 2 + 9 * (m : ℤ) - 1) := by
  obtain ⟨hlo, hhi⟩ := dirichletEtaRealTail_three_even_bounds (n := 2 * m) (by omega) ⟨m, two_mul m⟩
  let u : ℤ := (m : ℤ) - 11
  have hu : 0 ≤ u := by simp only [u]; omega
  have hmu : (m : ℤ) = u + 11 := by simp only [u]; ring
  have hle : -(16 * (m : ℤ) ^ 3 - 12 * (m : ℤ) ^ 2 + 9 * (m : ℤ) - 1) ≤ -2 := by
    have hpos : 0 ≤ -2 - (-(16 * (m : ℤ) ^ 3 - 12 * (m : ℤ) ^ 2 + 9 * (m : ℤ) - 1)) := by
      rw [hmu, show -2 - (-(16 * (u + 11) ^ 3 - 12 * (u + 11) ^ 2 + 9 * (u + 11) - 1)) =
        16 * u ^ 3 + 516 * u ^ 2 + 5553 * u + 19940 by ring]
      positivity
    omega
  refine floor_inv_eq_of_neg_bounds hle ?_ ?_
  · rwa [show ((_ : ℤ) : ℝ) + 1 =
        -(2 * ((2 * m : ℕ) : ℝ) ^ 3 - 3 * ((2 * m : ℕ) : ℝ) ^ 2 +
          9 / 2 * ((2 * m : ℕ) : ℝ) - 2) by push_cast; ring, div_neg, ← neg_div]
  · rwa [show ((_ : ℤ) : ℝ) =
        -(2 * ((2 * m : ℕ) : ℝ) ^ 3 - 3 * ((2 * m : ℕ) : ℝ) ^ 2 +
          9 / 2 * ((2 * m : ℕ) : ℝ) - 1) by push_cast; ring, div_neg, ← neg_div]

/-- Integer-parameterized formula for the reciprocal floor at $s = 3$ on odd indices $n = 2m + 1$
($m \ge 3$): $\lfloor \eta_{2m + 1}(3)^{-1} \rfloor = 16m^3 + 12m^2 + 9m + 1$. -/
theorem floor_inv_dirichletEtaRealTail_three_two_mul_add_one {m : ℕ} (hm : 3 ≤ m) :
    ⌊(dirichletEtaRealTail (2 * m + 1) 3)⁻¹⌋ =
      16 * (m : ℤ) ^ 3 + 12 * (m : ℤ) ^ 2 + 9 * (m : ℤ) + 1 := by
  obtain ⟨hlo, hhi⟩ := dirichletEtaRealTail_three_odd_bounds (n := 2 * m + 1) (by omega) ⟨m, rfl⟩
  have hge : 1 ≤ 16 * (m : ℤ) ^ 3 + 12 * (m : ℤ) ^ 2 + 9 * (m : ℤ) + 1 := by
    have hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
    have hnn : 0 ≤ 16 * (m : ℤ) ^ 3 + 12 * (m : ℤ) ^ 2 + 9 * (m : ℤ) := by positivity
    omega
  refine floor_inv_eq_of_pos_bounds hge ?_ ?_
  · rwa [show ((_ : ℤ) : ℝ) + 1 =
        2 * ((2 * m + 1 : ℕ) : ℝ) ^ 3 - 3 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 +
          9 / 2 * ((2 * m + 1 : ℕ) : ℝ) - 3 / 2 by push_cast; ring]
  · rwa [show ((_ : ℤ) : ℝ) =
        2 * ((2 * m + 1 : ℕ) : ℝ) ^ 3 - 3 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 +
          9 / 2 * ((2 * m + 1 : ℕ) : ℝ) - 5 / 2 by push_cast; ring]

/-- For every even integer $n \ge 22$, the integer part of $\eta_n(3)^{-1}$ cast to $\mathbb{Q}$
equals $-\bigl(2n^3 - 3n^2 + \frac{9}{2}n - \frac{5}{2}\bigr) - \frac{3}{2}$. -/
theorem floor_inv_dirichletEtaRealTail_three_of_even {n : ℕ} (hn : 22 ≤ n) (heven : Even n) :
    (⌊(dirichletEtaRealTail n 3)⁻¹⌋ : ℚ) =
      -(2 * (n : ℚ) ^ 3 - 3 * (n : ℚ) ^ 2 + 9 / 2 * (n : ℚ) - 5 / 2) - 3 / 2 := by
  obtain ⟨m, rfl⟩ := heven
  rw [← two_mul] at hn ⊢
  rw [floor_inv_dirichletEtaRealTail_three_two_mul (by omega)]
  push_cast; ring

/-- For every odd integer $n \ge 7$, the integer part of $\eta_n(3)^{-1}$ cast to $\mathbb{Q}$
equals $2n^3 - 3n^2 + \frac{9}{2}n - \frac{5}{2}$. -/
theorem floor_inv_dirichletEtaRealTail_three_of_odd {n : ℕ} (hn : 7 ≤ n) (hodd : Odd n) :
    (⌊(dirichletEtaRealTail n 3)⁻¹⌋ : ℚ) =
      2 * (n : ℚ) ^ 3 - 3 * (n : ℚ) ^ 2 + 9 / 2 * (n : ℚ) - 5 / 2 := by
  obtain ⟨m, rfl⟩ := hodd
  rw [floor_inv_dirichletEtaRealTail_three_two_mul_add_one (by omega)]
  push_cast; ring

/-- Combined rational-coefficient formula for $\lfloor \eta_n(3)^{-1} \rfloor$ across all even
$n \ge 22$ and all odd $n \ge 7$. -/
theorem floor_inv_dirichletEtaRealTail_three {n : ℕ}
    (hn : (Even n ∧ 22 ≤ n) ∨ (Odd n ∧ 7 ≤ n)) :
    (⌊(dirichletEtaRealTail n 3)⁻¹⌋ : ℚ) =
      if Even n then -(2 * (n : ℚ) ^ 3 - 3 * (n : ℚ) ^ 2 + 9 / 2 * (n : ℚ) - 5 / 2) - 3 / 2
      else 2 * (n : ℚ) ^ 3 - 3 * (n : ℚ) ^ 2 + 9 / 2 * (n : ℚ) - 5 / 2 := by
  split_ifs with heven
  · rcases hn with ⟨_, hge⟩ | ⟨hodd, _⟩
    · exact floor_inv_dirichletEtaRealTail_three_of_even hge heven
    · exact absurd heven (Nat.not_even_iff_odd.mpr hodd)
  · rcases hn with ⟨heven', _⟩ | ⟨hodd, hge⟩
    · exact absurd heven' heven
    · exact floor_inv_dirichletEtaRealTail_three_of_odd hge hodd

/-- Complex reciprocal real-part integer part at $s = 3$ (Theorem 1.3, ``):
for even $n \ge 22$ and odd $n \ge 7$, $\lfloor \mathrm{Re}(\zeta_n^*(3)^{-1}) \rfloor$ cast to
$\mathbb{Q}$ equals $-\bigl(2n^3 - 3n^2 + \frac{9}{2}n - \frac{5}{2}\bigr) - \frac{3}{2}$ when
$n$ is even and $2n^3 - 3n^2 + \frac{9}{2}n - \frac{5}{2}$ when $n$ is odd. -/
theorem floor_re_inv_dirichletEtaTail_three {n : ℕ}
    (hn : (Even n ∧ 22 ≤ n) ∨ (Odd n ∧ 7 ≤ n)) :
    (⌊((dirichletEtaTail n 3)⁻¹).re⌋ : ℚ) =
      if Even n then -(2 * (n : ℚ) ^ 3 - 3 * (n : ℚ) ^ 2 + 9 / 2 * (n : ℚ) - 5 / 2) - 3 / 2
      else 2 * (n : ℚ) ^ 3 - 3 * (n : ℚ) ^ 2 + 9 / 2 * (n : ℚ) - 5 / 2 := by
  have hn1 : 1 ≤ n := by rcases hn with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hre := inv_dirichletEtaTail_ofReal_re (s := 3) hn1 (by norm_num)
  simp only [Complex.ofReal_ofNat] at hre
  rw [hre, floor_inv_dirichletEtaRealTail_three hn]

/-! ### Case $s = 4$: quartic tail bounds and reciprocal integer parts -/

/-- For every even integer $n \ge 10$, the alternating zeta tail at $s = 4$ satisfies
$-\frac{1}{2n^4 - 4n^3 + 8n^2 - 6n - 8} < \eta_n(4)
< -\frac{1}{2n^4 - 4n^3 + 8n^2 - 6n - 7}$. -/
theorem dirichletEtaRealTail_four_even_bounds {n : ℕ} (hn : 10 ≤ n) (heven : Even n) :
    -1 / (2 * (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 6 * (n : ℝ) - 8) <
        dirichletEtaRealTail n 4 ∧
      dirichletEtaRealTail n 4 <
        -1 / (2 * (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 6 * (n : ℝ) - 7) := by
  have hb := (dirichletEtaRealTail_bounds_of_poly (s := 4) (by decide)
    (f_s := evenBoundPoly4) (g_s := oddBoundPoly4) (k_even := 5) (k_odd := 6)
    (by decide) (by decide)
    tendsto_abs_evenBoundPoly4_atTop tendsto_abs_oddBoundPoly4_atTop
    (fun _ hk ↦ evenBoundPoly4_telescoping_bounds hk)
    (fun _ hk ↦ oddBoundPoly4_telescoping_bounds hk)).1 n heven hn
  have hlo_eq : 1 / ((↑(evenBoundPoly4.eval ((n : ℚ) / 2)) : ℝ) + 1) =
      -1 / (2 * (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 6 * (n : ℝ) - 8) := by
    simp only [evenBoundPoly4_eval]; push_cast
    rw [show -32 * ((n : ℝ) / 2) ^ 4 + 32 * ((n : ℝ) / 2) ^ 3 - 32 * ((n : ℝ) / 2) ^ 2 +
          12 * ((n : ℝ) / 2) + 7 + 1 =
        -(2 * (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 6 * (n : ℝ) - 8) by ring,
      div_neg, neg_div]
  have hhi_eq : 1 / (↑(evenBoundPoly4.eval ((n : ℚ) / 2)) : ℝ) =
      -1 / (2 * (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 6 * (n : ℝ) - 7) := by
    simp only [evenBoundPoly4_eval]; push_cast
    rw [show -32 * ((n : ℝ) / 2) ^ 4 + 32 * ((n : ℝ) / 2) ^ 3 - 32 * ((n : ℝ) / 2) ^ 2 +
          12 * ((n : ℝ) / 2) + 7 =
        -(2 * (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 6 * (n : ℝ) - 7) by ring,
      div_neg, neg_div]
  rw [hlo_eq, hhi_eq] at hb
  simpa only [Nat.cast_ofNat] using hb

/-- For every odd integer $n \ge 11$, the alternating zeta tail at $s = 4$ satisfies
$\frac{1}{2n^4 - 4n^3 + 8n^2 - 6n - 7} < \eta_n(4)
< \frac{1}{2n^4 - 4n^3 + 8n^2 - 6n - 8}$. -/
theorem dirichletEtaRealTail_four_odd_bounds {n : ℕ} (hn : 11 ≤ n) (hodd : Odd n) :
    1 / (2 * (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 6 * (n : ℝ) - 7) <
        dirichletEtaRealTail n 4 ∧
      dirichletEtaRealTail n 4 <
        1 / (2 * (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 6 * (n : ℝ) - 8) := by
  have hb := (dirichletEtaRealTail_bounds_of_poly (s := 4) (by decide)
    (f_s := evenBoundPoly4) (g_s := oddBoundPoly4) (k_even := 5) (k_odd := 6)
    (by decide) (by decide)
    tendsto_abs_evenBoundPoly4_atTop tendsto_abs_oddBoundPoly4_atTop
    (fun _ hk ↦ evenBoundPoly4_telescoping_bounds hk)
    (fun _ hk ↦ oddBoundPoly4_telescoping_bounds hk)).2 n hodd hn
  have hlo_eq : 1 / ((↑(oddBoundPoly4.eval (((n : ℚ) + 1) / 2)) : ℝ) + 1) =
      1 / (2 * (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 6 * (n : ℝ) - 7) := by
    simp only [oddBoundPoly4_eval]; push_cast; congr 1; ring
  have hhi_eq : 1 / (↑(oddBoundPoly4.eval (((n : ℚ) + 1) / 2)) : ℝ) =
      1 / (2 * (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 6 * (n : ℝ) - 8) := by
    simp only [oddBoundPoly4_eval]; push_cast; congr 1; ring
  rw [hlo_eq, hhi_eq] at hb
  simpa only [Nat.cast_ofNat] using hb

/-- For every even integer $n \ge 10$, the integer part of the reciprocal of $\eta_n(4)$ equals
$-(2n^4 - 4n^3 + 8n^2 - 6n - 8) - 1$. -/
theorem floor_inv_dirichletEtaRealTail_four_of_even {n : ℕ} (hn : 10 ≤ n) (heven : Even n) :
    ⌊(dirichletEtaRealTail n 4)⁻¹⌋ =
      -(2 * (n : ℤ) ^ 4 - 4 * (n : ℤ) ^ 3 + 8 * (n : ℤ) ^ 2 - 6 * (n : ℤ) - 8) - 1 := by
  obtain ⟨hlo, hhi⟩ := dirichletEtaRealTail_four_even_bounds hn heven
  let u : ℤ := (n : ℤ) - 10
  have hu : 0 ≤ u := by simp only [u]; omega
  have hnu : (n : ℤ) = u + 10 := by simp only [u]; ring
  have hle :
      -(2 * (n : ℤ) ^ 4 - 4 * (n : ℤ) ^ 3 + 8 * (n : ℤ) ^ 2 - 6 * (n : ℤ) - 8) - 1 ≤ -2 := by
    have hpos : 0 ≤ -2 -
        (-(2 * (n : ℤ) ^ 4 - 4 * (n : ℤ) ^ 3 + 8 * (n : ℤ) ^ 2 - 6 * (n : ℤ) - 8) - 1) := by
      rw [hnu, show -2 -
          (-(2 * (u + 10) ^ 4 - 4 * (u + 10) ^ 3 + 8 * (u + 10) ^ 2 - 6 * (u + 10) - 8) - 1) =
        2 * u ^ 4 + 76 * u ^ 3 + 1088 * u ^ 2 + 6954 * u + 16731 by ring]
      positivity
    omega
  refine floor_inv_eq_of_neg_bounds hle ?_ ?_
  · rwa [show ((_ : ℤ) : ℝ) + 1 =
        -(2 * (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 6 * (n : ℝ) - 8) by
        push_cast; ring, div_neg, ← neg_div]
  · rwa [show ((_ : ℤ) : ℝ) =
        -(2 * (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 6 * (n : ℝ) - 7) by
        push_cast; ring, div_neg, ← neg_div]

/-- For every odd integer $n \ge 11$, the integer part of the reciprocal of $\eta_n(4)$ equals
$2n^4 - 4n^3 + 8n^2 - 6n - 8$. -/
theorem floor_inv_dirichletEtaRealTail_four_of_odd {n : ℕ} (hn : 11 ≤ n) (hodd : Odd n) :
    ⌊(dirichletEtaRealTail n 4)⁻¹⌋ =
      2 * (n : ℤ) ^ 4 - 4 * (n : ℤ) ^ 3 + 8 * (n : ℤ) ^ 2 - 6 * (n : ℤ) - 8 := by
  obtain ⟨hlo, hhi⟩ := dirichletEtaRealTail_four_odd_bounds hn hodd
  let u : ℤ := (n : ℤ) - 11
  have hu : 0 ≤ u := by simp only [u]; omega
  have hnu : (n : ℤ) = u + 11 := by simp only [u]; ring
  have hge : 1 ≤ 2 * (n : ℤ) ^ 4 - 4 * (n : ℤ) ^ 3 + 8 * (n : ℤ) ^ 2 - 6 * (n : ℤ) - 8 := by
    have hpos : 0 ≤
        2 * (n : ℤ) ^ 4 - 4 * (n : ℤ) ^ 3 + 8 * (n : ℤ) ^ 2 - 6 * (n : ℤ) - 8 - 1 := by
      rw [hnu, show 2 * (u + 11) ^ 4 - 4 * (u + 11) ^ 3 + 8 * (u + 11) ^ 2 - 6 * (u + 11) -
          8 - 1 =
        2 * u ^ 4 + 84 * u ^ 3 + 1328 * u ^ 2 + 9366 * u + 24851 by ring]
      positivity
    omega
  refine floor_inv_eq_of_pos_bounds hge ?_ ?_
  · rwa [show ((_ : ℤ) : ℝ) + 1 =
        2 * (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 6 * (n : ℝ) - 7 by push_cast; ring]
  · rwa [show ((_ : ℤ) : ℝ) =
        2 * (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 2 - 6 * (n : ℝ) - 8 by push_cast; ring]

/-- Combined closed-form formula for $\lfloor \eta_n(4)^{-1} \rfloor$ across all even $n \ge 10$
and all odd $n \ge 11$. -/
theorem floor_inv_dirichletEtaRealTail_four {n : ℕ}
    (hn : (Even n ∧ 10 ≤ n) ∨ (Odd n ∧ 11 ≤ n)) :
    ⌊(dirichletEtaRealTail n 4)⁻¹⌋ =
      if Even n then -(2 * (n : ℤ) ^ 4 - 4 * (n : ℤ) ^ 3 + 8 * (n : ℤ) ^ 2 - 6 * (n : ℤ) - 8) - 1
      else 2 * (n : ℤ) ^ 4 - 4 * (n : ℤ) ^ 3 + 8 * (n : ℤ) ^ 2 - 6 * (n : ℤ) - 8 := by
  split_ifs with heven
  · rcases hn with ⟨_, hge⟩ | ⟨hodd, _⟩
    · exact floor_inv_dirichletEtaRealTail_four_of_even hge heven
    · exact absurd heven (Nat.not_even_iff_odd.mpr hodd)
  · rcases hn with ⟨heven', _⟩ | ⟨hodd, hge⟩
    · exact absurd heven' heven
    · exact floor_inv_dirichletEtaRealTail_four_of_odd hge hodd

/-- Complex reciprocal real-part integer part at $s = 4$ (Theorem 1.4, ``):
for even $n \ge 10$ and odd $n \ge 11$, $\lfloor \mathrm{Re}(\zeta_n^*(4)^{-1}) \rfloor$ equals
$-(2n^4 - 4n^3 + 8n^2 - 6n - 8) - 1$ when $n$ is even and $2n^4 - 4n^3 + 8n^2 - 6n - 8$ when
$n$ is odd. -/
theorem floor_re_inv_dirichletEtaTail_four {n : ℕ}
    (hn : (Even n ∧ 10 ≤ n) ∨ (Odd n ∧ 11 ≤ n)) :
    ⌊((dirichletEtaTail n 4)⁻¹).re⌋ =
      if Even n then -(2 * (n : ℤ) ^ 4 - 4 * (n : ℤ) ^ 3 + 8 * (n : ℤ) ^ 2 - 6 * (n : ℤ) - 8) - 1
      else 2 * (n : ℤ) ^ 4 - 4 * (n : ℤ) ^ 3 + 8 * (n : ℤ) ^ 2 - 6 * (n : ℤ) - 8 := by
  have hn1 : 1 ≤ n := by rcases hn with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hre := inv_dirichletEtaTail_ofReal_re (s := 4) hn1 (by norm_num)
  simp only [Complex.ofReal_ofNat] at hre
  rw [hre, floor_inv_dirichletEtaRealTail_four hn]

end Papers.arxiv_2106_10001
