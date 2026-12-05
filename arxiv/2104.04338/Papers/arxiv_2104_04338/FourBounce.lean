module

/- Source paper attribution (adapted work):
   Adapted from: Guoce Xin and Yingrui Zhang, "The q,t-symmetry of the generalized q,t-Catalan
   number C_{(k_1,k_2,k_3)}(q,t) and C_{(k,k,k,k)}(q,t)", arXiv:2104.04338 (v2),
   https://arxiv.org/abs/2104.04338. Copyright (c) 2021-2022 Guoce Xin and Yingrui Zhang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Papers.arxiv_2104_04338.Defs
public import Papers.arxiv_2104_04338.PartitionAnalysis

/-!
# Piecewise-Linear Bounce Formula and Crude Generating Series for $k^4$-Dyck Paths

This module formalizes Niu's eight-branch piecewise-linear bounce formula for uniform length-$4$
$k^4$-Dyck paths from their combinatorial capacity-depletion bounce statistic, together with the
generating series $H(x, y_2, y_3, y_4, q, t)$, its decomposition into eight sub-series
$H_{11}, H_{12}, H_{21}, H_{22}, H_{23}, H_{31}, H_{32}, H_{33}$, and the MacMahon partition
analysis $\Omega_{\ge}$ and $\Omega_{\ge}\Omega_{\mu=}$ representations in Section 4 and
Section 4.1 of Guoce Xin and Yingrui Zhang (`arXiv:2104.04338v2`).

## Main declarations

- `Papers.arxiv_2104_04338.bounce4Formula`: eight-branch piecewise-linear rational-ceiling
  formula for the bounce of a $k^4$-Dyck path in terms of $(k, a, b, c)$, with branch evaluation
  lemmas `bounce4Formula_11` through `bounce4Formula_33`.
- `Papers.arxiv_2104_04338.bounce_four_eq`: proof that the combinatorial bounce `D.bounce` of
  any `D : KDyckPath ![k, k, k, k]` equals `bounce4Formula k (D.blueSteps 0) (D.blueSteps 1)
  (D.blueSteps 2)`.
- `Papers.arxiv_2104_04338.genSeriesFour`,
  `Papers.arxiv_2104_04338.coeff_genSeriesFour_ones`: formal power series
  $H(x, y_2, y_3, y_4, q, t) \in R[[x]]$ and specialization $H(x, 1, 1, 1, q, t) =
  \sum_{k \ge 0} C_{k^4}(q, t) x^k$.
- `Papers.arxiv_2104_04338.genSeriesFour11` .. `Papers.arxiv_2104_04338.genSeriesFour33`,
  `Papers.arxiv_2104_04338.genSeriesFour_eq_sum_parts`: the eight piecewise-linear sub-series
  and their sum decomposition $H = H_{11} + H_{12} + H_{21} + H_{22} + H_{23} + H_{31} + H_{32} +
  H_{33}$.
- `Papers.arxiv_2104_04338.exp5Z`, `Papers.arxiv_2104_04338.exp6Z`,
  `Papers.arxiv_2104_04338.coeff_genSeriesFour11_eq_omegaGe` ..
  `Papers.arxiv_2104_04338.coeff_genSeriesFour33_eq_omegaGe_omegaEq`: MacMahon $\Omega_{\ge}$
  and $\Omega_{\ge}\Omega_{\mu=}$ coefficient representations of the eight crude sub-series.

## Source correspondence

- Section 4, ``, `` (pp. 11--12):
  `Papers.arxiv_2104_04338.bounce4Formula`, `Papers.arxiv_2104_04338.bounce_four_eq`,
  `Papers.arxiv_2104_04338.genSeriesFour`,
  `Papers.arxiv_2104_04338.coeff_genSeriesFour_ones`.
- Section 4.1 (pp. 12--13): `Papers.arxiv_2104_04338.genSeriesFour11` ..
  `Papers.arxiv_2104_04338.genSeriesFour33`,
  `Papers.arxiv_2104_04338.genSeriesFour_eq_sum_parts`,
  `Papers.arxiv_2104_04338.coeff_genSeriesFour11_eq_omegaGe` ..
  `Papers.arxiv_2104_04338.coeff_genSeriesFour33_eq_omegaGe_omegaEq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_04338

/-! ### Eight-Branch Piecewise-Linear Bounce Formula for $k^4$-Dyck Paths -/

/-- Eight-branch piecewise-linear rational-ceiling formula for the bounce statistic of a
$k^4$-Dyck path parameterized by `(k, a, b, c)`. -/
def bounce4Formula (k a b c : ℤ) : ℤ :=
  if 2 * k - 2 * a ≤ b then
    if 4 * k - 2 * a - 2 * b ≤ c then 6 * a + 3 * b + c - 4 * k
    else 5 * a + 2 * b + ⌈(c : ℚ) / 2⌉ - 2 * k
  else if Even b then
    if (3 * k - a : ℚ) - 3 * (b : ℚ) / 2 ≤ (c : ℚ) then 4 * a + 2 * b + c - 2 * k
    else if (3 * k - 3 * a : ℚ) - 3 * (b : ℚ) / 2 ≤ (c : ℚ) then
      2 * a + b / 2 + k + ⌈((3 * a + c - 3 * k : ℚ) + 3 * (b : ℚ) / 2) / 2⌉
    else 3 * a + b + ⌈(c : ℚ) / 3⌉
  else
    if (3 * k - a : ℚ) - 3 * ((b + 1 : ℤ) : ℚ) / 2 + 1 ≤ (c : ℚ) then
      4 * a + 2 * b + c - 2 * k + 1
    else if (3 * k - 3 * a : ℚ) - 3 * ((b + 1 : ℤ) : ℚ) / 2 + 1 ≤ (c : ℚ) then
      2 * a + (b + 1) / 2 + k +
        ⌈((3 * a + c - 3 * k - 1 : ℚ) + 3 * ((b + 1 : ℤ) : ℚ) / 2) / 2⌉
    else 3 * a + b + 1 + ⌈((c - 1 : ℤ) : ℚ) / 3⌉

/-- Definitional unfolding of `bounce4Formula`. -/
theorem bounce4Formula_def (k a b c : ℤ) :
    bounce4Formula k a b c =
      if 2 * k - 2 * a ≤ b then
        if 4 * k - 2 * a - 2 * b ≤ c then 6 * a + 3 * b + c - 4 * k
        else 5 * a + 2 * b + ⌈(c : ℚ) / 2⌉ - 2 * k
      else if Even b then
        if (3 * k - a : ℚ) - 3 * (b : ℚ) / 2 ≤ (c : ℚ) then 4 * a + 2 * b + c - 2 * k
        else if (3 * k - 3 * a : ℚ) - 3 * (b : ℚ) / 2 ≤ (c : ℚ) then
          2 * a + b / 2 + k + ⌈((3 * a + c - 3 * k : ℚ) + 3 * (b : ℚ) / 2) / 2⌉
        else 3 * a + b + ⌈(c : ℚ) / 3⌉
      else
        if (3 * k - a : ℚ) - 3 * ((b + 1 : ℤ) : ℚ) / 2 + 1 ≤ (c : ℚ) then
          4 * a + 2 * b + c - 2 * k + 1
        else if (3 * k - 3 * a : ℚ) - 3 * ((b + 1 : ℤ) : ℚ) / 2 + 1 ≤ (c : ℚ) then
          2 * a + (b + 1) / 2 + k +
            ⌈((3 * a + c - 3 * k - 1 : ℚ) + 3 * ((b + 1 : ℤ) : ℚ) / 2) / 2⌉
        else 3 * a + b + 1 + ⌈((c - 1 : ℤ) : ℚ) / 3⌉ := rfl

/-- Branch `11` of `bounce4Formula`: $2k - 2a \le b$ and $4k - 2a - 2b \le c$. -/
@[simp, grind =] theorem bounce4Formula_11 {k a b c : ℤ} (hb : 2 * k - 2 * a ≤ b)
    (hc : 4 * k - 2 * a - 2 * b ≤ c) :
    bounce4Formula k a b c = 6 * a + 3 * b + c - 4 * k := by
  rw [bounce4Formula_def, ite_eq_left hb, ite_eq_left hc]

/-- Branch `12` of `bounce4Formula`: $2k - 2a \le b$ and $c < 4k - 2a - 2b$. -/
@[simp, grind =] theorem bounce4Formula_12 {k a b c : ℤ} (hb : 2 * k - 2 * a ≤ b)
    (hc : c < 4 * k - 2 * a - 2 * b) :
    bounce4Formula k a b c = 5 * a + 2 * b + ⌈(c : ℚ) / 2⌉ - 2 * k := by
  rw [bounce4Formula_def, ite_eq_left hb, ite_eq_right (not_le_of_gt hc)]

/-- Branch `21` of `bounce4Formula`: $b < 2k - 2a$, $b$ even, and $3k - a - 3b/2 \le c$. -/
@[simp, grind =] theorem bounce4Formula_21 {k a b c : ℤ} (hb : b < 2 * k - 2 * a) (he : Even b)
    (hc : (3 * k - a : ℚ) - 3 * (b : ℚ) / 2 ≤ (c : ℚ)) :
    bounce4Formula k a b c = 4 * a + 2 * b + c - 2 * k := by
  rw [bounce4Formula_def, ite_eq_right (not_le_of_gt hb), ite_eq_left he, ite_eq_left hc]

/-- Branch `22` of `bounce4Formula`: $b < 2k - 2a$, $b$ even, and
$3k - 3a - 3b/2 \le c < 3k - a - 3b/2$. -/
@[simp, grind =] theorem bounce4Formula_22 {k a b c : ℤ} (hb : b < 2 * k - 2 * a) (he : Even b)
    (hc₁ : (3 * k - 3 * a : ℚ) - 3 * (b : ℚ) / 2 ≤ (c : ℚ))
    (hc₂ : (c : ℚ) < (3 * k - a : ℚ) - 3 * (b : ℚ) / 2) :
    bounce4Formula k a b c =
      2 * a + b / 2 + k + ⌈((3 * a + c - 3 * k : ℚ) + 3 * (b : ℚ) / 2) / 2⌉ := by
  rw [bounce4Formula_def, ite_eq_right (not_le_of_gt hb), ite_eq_left he,
    ite_eq_right (not_le_of_gt hc₂), ite_eq_left hc₁]

/-- Branch `23` of `bounce4Formula`: $0 \le a$, $b < 2k - 2a$, $b$ even, and
$c < 3k - 3a - 3b/2$. -/
@[simp, grind =] theorem bounce4Formula_23 {k a b c : ℤ} (ha : 0 ≤ a) (hb : b < 2 * k - 2 * a)
    (he : Even b) (hc : (c : ℚ) < (3 * k - 3 * a : ℚ) - 3 * (b : ℚ) / 2) :
    bounce4Formula k a b c = 3 * a + b + ⌈(c : ℚ) / 3⌉ := by
  have haq : (0 : ℚ) ≤ a := by exact_mod_cast ha
  have hc' : ¬ ((3 * k - a : ℚ) - 3 * (b : ℚ) / 2 ≤ (c : ℚ)) := by linarith
  rw [bounce4Formula_def, ite_eq_right (not_le_of_gt hb), ite_eq_left he, ite_eq_right hc',
    ite_eq_right (not_le_of_gt hc)]

/-- Branch `31` of `bounce4Formula`: $b < 2k - 2a$, $b$ odd, and $3k - a - 3(b + 1)/2 + 1 \le c$. -/
@[grind =] theorem bounce4Formula_31 {k a b c : ℤ} (hb : b < 2 * k - 2 * a) (ho : Odd b)
    (hc : (3 * k - a : ℚ) - 3 * ((b + 1 : ℤ) : ℚ) / 2 + 1 ≤ (c : ℚ)) :
    bounce4Formula k a b c = 4 * a + 2 * b + c - 2 * k + 1 := by
  rw [bounce4Formula_def, ite_eq_right (not_le_of_gt hb),
    ite_eq_right (Int.not_even_iff_odd.mpr ho), ite_eq_left hc]

/-- Branch `32` of `bounce4Formula`: $b < 2k - 2a$, $b$ odd, and
$3k - 3a - 3(b + 1)/2 + 1 \le c < 3k - a - 3(b + 1)/2 + 1$. -/
@[grind =] theorem bounce4Formula_32 {k a b c : ℤ} (hb : b < 2 * k - 2 * a) (ho : Odd b)
    (hc₁ : (3 * k - 3 * a : ℚ) - 3 * ((b + 1 : ℤ) : ℚ) / 2 + 1 ≤ (c : ℚ))
    (hc₂ : (c : ℚ) < (3 * k - a : ℚ) - 3 * ((b + 1 : ℤ) : ℚ) / 2 + 1) :
    bounce4Formula k a b c =
      2 * a + (b + 1) / 2 + k +
        ⌈((3 * a + c - 3 * k - 1 : ℚ) + 3 * ((b + 1 : ℤ) : ℚ) / 2) / 2⌉ := by
  rw [bounce4Formula_def, ite_eq_right (not_le_of_gt hb),
    ite_eq_right (Int.not_even_iff_odd.mpr ho), ite_eq_right (not_le_of_gt hc₂), ite_eq_left hc₁]

/-- Branch `33` of `bounce4Formula`: $0 \le a$, $b < 2k - 2a$, $b$ odd, and
$c < 3k - 3a - 3(b + 1)/2 + 1$. -/
@[grind =] theorem bounce4Formula_33 {k a b c : ℤ} (ha : 0 ≤ a) (hb : b < 2 * k - 2 * a)
    (ho : Odd b) (hc : (c : ℚ) < (3 * k - 3 * a : ℚ) - 3 * ((b + 1 : ℤ) : ℚ) / 2 + 1) :
    bounce4Formula k a b c = 3 * a + b + 1 + ⌈((c - 1 : ℤ) : ℚ) / 3⌉ := by
  have haq : (0 : ℚ) ≤ a := by exact_mod_cast ha
  have hc' : ¬ ((3 * k - a : ℚ) - 3 * ((b + 1 : ℤ) : ℚ) / 2 + 1 ≤ (c : ℚ)) := by linarith
  rw [bounce4Formula_def, ite_eq_right (not_le_of_gt hb),
    ite_eq_right (Int.not_even_iff_odd.mpr ho), ite_eq_right hc', ite_eq_right (not_le_of_gt hc)]

/-! ### Combinatorial Proof of `bounce_four_eq` -/

private lemma ceil_add_two_div_two_four (m : ℕ) :
    ⌈(((m + 2 : ℕ) : ℚ) / 2)⌉ = 1 + ⌈(m : ℚ) / 2⌉ := by
  have hq : (((m + 2 : ℕ) : ℚ) / 2) = (m : ℚ) / 2 + (1 : ℤ) := by push_cast; ring
  rw [hq, Int.ceil_add_intCast]; ring

private lemma ceil_add_three_div_three_four (m : ℕ) :
    ⌈(((m + 3 : ℕ) : ℚ) / 3)⌉ = 1 + ⌈(m : ℚ) / 3⌉ := by
  have hq : (((m + 3 : ℕ) : ℚ) / 3) = (m : ℚ) / 3 + (1 : ℤ) := by push_cast; ring
  rw [hq, Int.ceil_add_intCast]; ring

private lemma ceil_nat_div_two (n : ℕ) : ⌈(n : ℚ) / 2⌉ = (((n + 1) / 2 : ℕ) : ℤ) := by
  let d : ℕ := (n + 1) / 2
  change ⌈(n : ℚ) / 2⌉ = (d : ℤ)
  rw [Int.ceil_eq_iff, div_le_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]
  refine ⟨?_, ?_⟩
  · have hq : (((d : ℤ) - 1 : ℚ) * 2) = ((2 * (d : ℤ) - 2 : ℤ) : ℚ) := by push_cast; ring
    rw [hq]; exact_mod_cast (by omega : 2 * (d : ℤ) - 2 < n)
  · have hq : (((d : ℤ) : ℚ) * 2) = ((2 * (d : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [hq]; exact_mod_cast (by omega : (n : ℤ) ≤ 2 * (d : ℤ))

private lemma ceil_nat_div_three (n : ℕ) : ⌈(n : ℚ) / 3⌉ = (((n + 2) / 3 : ℕ) : ℤ) := by
  let d : ℕ := (n + 2) / 3
  change ⌈(n : ℚ) / 3⌉ = (d : ℤ)
  rw [Int.ceil_eq_iff, div_le_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]
  refine ⟨?_, ?_⟩
  · have hq : (((d : ℤ) - 1 : ℚ) * 3) = ((3 * (d : ℤ) - 3 : ℤ) : ℚ) := by push_cast; ring
    rw [hq]; exact_mod_cast (by omega : 3 * (d : ℤ) - 3 < n)
  · have hq : (((d : ℤ) : ℚ) * 3) = ((3 * (d : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [hq]; exact_mod_cast (by omega : (n : ℤ) ≤ 3 * (d : ℤ))

private lemma ceil_nat_sub_one_div_three (n : ℕ) :
    ⌈((n - 1 : ℤ) : ℚ) / 3⌉ = (((n + 1) / 3 : ℕ) : ℤ) := by
  let d : ℕ := (n + 1) / 3
  change ⌈((n - 1 : ℤ) : ℚ) / 3⌉ = (d : ℤ)
  rw [Int.ceil_eq_iff, div_le_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]
  refine ⟨?_, ?_⟩
  · have hq : (((d : ℤ) - 1 : ℚ) * 3) = ((3 * (d : ℤ) - 3 : ℤ) : ℚ) := by push_cast; ring
    rw [hq]; exact_mod_cast (by omega : 3 * (d : ℤ) - 3 < (n : ℤ) - 1)
  · have hq : (((d : ℤ) : ℚ) * 3) = ((3 * (d : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [hq]; exact_mod_cast (by omega : (n : ℤ) - 1 ≤ 3 * (d : ℤ))

private lemma ceil_intCast_nat_div_two (n : ℕ) :
    ⌈(((n : ℤ) : ℚ) / 2)⌉ = (((n + 1) / 2 : ℕ) : ℤ) := by
  rw [Int.cast_natCast, ceil_nat_div_two]

private lemma ceil_intCast_nat_div_three (n : ℕ) :
    ⌈(((n : ℤ) : ℚ) / 3)⌉ = (((n + 2) / 3 : ℕ) : ℤ) := by
  rw [Int.cast_natCast, ceil_nat_div_three]

private lemma even_rat_thresh_iff {m a b c : ℕ} (he : Even b) :
    ((3 * ((m : ℤ) : ℚ) - ((a : ℤ) : ℚ)) - 3 * ((b : ℤ) : ℚ) / 2 ≤ ((c : ℤ) : ℚ)) ↔
      6 * m ≤ 2 * a + 3 * b + 2 * c := by
  obtain ⟨s, hs⟩ := he
  have hb2s : b = 2 * s := by omega
  have hq : (3 * ((m : ℤ) : ℚ) - ((a : ℤ) : ℚ)) - 3 * ((b : ℤ) : ℚ) / 2 =
      ((3 * (m : ℤ) - a - 3 * s : ℤ) : ℚ) := by rw [hb2s]; push_cast; ring
  rw [hq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hz : 3 * (m : ℤ) - a - 3 * s ≤ c := by exact_mod_cast h
    omega
  · exact_mod_cast (by omega : 3 * (m : ℤ) - a - 3 * s ≤ c)

private lemma even_three_mul_rat_thresh_iff {m a b c : ℕ} (he : Even b) :
    ((3 * ((m : ℤ) : ℚ) - 3 * ((a : ℤ) : ℚ)) - 3 * ((b : ℤ) : ℚ) / 2 ≤ ((c : ℤ) : ℚ)) ↔
      6 * m ≤ 6 * a + 3 * b + 2 * c := by
  have h : 3 * ((a : ℤ) : ℚ) = (((3 * a : ℕ) : ℤ) : ℚ) := by push_cast; ring
  rw [h, even_rat_thresh_iff he]; omega

private lemma odd_rat_thresh_iff {m a b c : ℕ} (ho : Odd b) :
    ((3 * ((m : ℤ) : ℚ) - ((a : ℤ) : ℚ)) - 3 * (((b : ℤ) + 1 : ℤ) : ℚ) / 2 + 1 ≤ ((c : ℤ) : ℚ)) ↔
      6 * m ≤ 2 * a + 3 * b + 2 * c + 1 := by
  obtain ⟨s, hs⟩ := ho
  have hq : (3 * ((m : ℤ) : ℚ) - ((a : ℤ) : ℚ)) - 3 * (((b : ℤ) + 1 : ℤ) : ℚ) / 2 + 1 =
      ((3 * (m : ℤ) - a - 3 * (s + 1) + 1 : ℤ) : ℚ) := by rw [hs]; push_cast; ring
  rw [hq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hz : 3 * (m : ℤ) - a - 3 * (s + 1) + 1 ≤ c := by exact_mod_cast h
    omega
  · exact_mod_cast (by omega : 3 * (m : ℤ) - a - 3 * (s + 1) + 1 ≤ c)

private lemma odd_three_mul_rat_thresh_iff {m a b c : ℕ} (ho : Odd b) :
    ((3 * ((m : ℤ) : ℚ) - 3 * ((a : ℤ) : ℚ)) -
        3 * (((b : ℤ) + 1 : ℤ) : ℚ) / 2 + 1 ≤ ((c : ℤ) : ℚ)) ↔
      6 * m ≤ 6 * a + 3 * b + 2 * c + 1 := by
  have h : 3 * ((a : ℤ) : ℚ) = (((3 * a : ℕ) : ℤ) : ℚ) := by push_cast; ring
  rw [h, odd_rat_thresh_iff ho]; omega

private lemma bounceAux_fin4_col_one_pair {u₀ u₁ u₂ k : ℕ} (h₀ : 0 < u₀) (h₁ : 0 < u₁)
    (rest : List (Fin 4)) :
    bounceAux ![u₀, u₁, u₂, k] ((1 : Fin 4) :: rest) =
      2 + bounceAux ![u₀ - 1, u₁ - 1, u₂, k] ((1 :: rest).drop 2) := by
  have hact :
      Finset.univ.filter (fun j : Fin 4 ↦ j ≤ 1 ∧ 0 < (![u₀, u₁, u₂, k] : Fin 4 → ℕ) j) =
        {0, 1} := by ext j; fin_cases j <;> simp [h₀, h₁]
  have hcard :
      (Finset.univ.filter
        (fun j : Fin 4 ↦ j ≤ 1 ∧ 0 < (![u₀, u₁, u₂, k] : Fin 4 → ℕ) j)).card = 2 := by
    rw [hact]; decide
  have hu' :
      (fun j : Fin 4 ↦
        if j ≤ 1 ∧ 0 < (![u₀, u₁, u₂, k] : Fin 4 → ℕ) j then (![u₀, u₁, u₂, k] : Fin 4 → ℕ) j - 1
        else (![u₀, u₁, u₂, k] : Fin 4 → ℕ) j) = ![u₀ - 1, u₁ - 1, u₂, k] := by
    ext j; fin_cases j <;> simp [h₀, h₁]
  rw [bounceAux_cons_of_pos _ _ _ (by rw [hcard]; decide), hcard, hu']; rfl

private lemma bounceAux_fin4_col_one_steps (s u₀ u₁ u₂ k : ℕ) (h₀ : s ≤ u₀) (h₁ : s ≤ u₁)
    (rest : List (Fin 4)) :
    bounceAux ![u₀, u₁, u₂, k] (List.replicate (2 * s) (1 : Fin 4) ++ rest) =
      2 * s + bounceAux ![u₀ - s, u₁ - s, u₂, k] rest := by
  induction s generalizing u₀ u₁ with
  | zero => simp
  | succ s ih =>
    rw [show 2 * (s + 1) = (2 * s + 1) + 1 by ring, List.replicate_succ, List.replicate_succ,
      List.cons_append, List.cons_append, bounceAux_fin4_col_one_pair (by omega) (by omega),
      List.drop_succ_cons, List.drop_succ_cons, List.drop_zero,
      ih (u₀ - 1) (u₁ - 1) (by omega) (by omega)]
    rw [show u₀ - 1 - s = u₀ - (s + 1) by omega, show u₁ - 1 - s = u₁ - (s + 1) by omega]; ring

private lemma bounceAux_fin4_col_two_triple {u₀ u₁ u₂ k : ℕ} (h₀ : 0 < u₀) (h₁ : 0 < u₁)
    (h₂ : 0 < u₂) (rest : List (Fin 4)) :
    bounceAux ![u₀, u₁, u₂, k] ((2 : Fin 4) :: rest) =
      1 + bounceAux ![u₀ - 1, u₁ - 1, u₂ - 1, k] ((2 :: rest).drop 3) := by
  have hact :
      Finset.univ.filter (fun j : Fin 4 ↦ j ≤ 2 ∧ 0 < (![u₀, u₁, u₂, k] : Fin 4 → ℕ) j) =
        {0, 1, 2} := by ext j; fin_cases j <;> simp [h₀, h₁, h₂]
  have hcard :
      (Finset.univ.filter
        (fun j : Fin 4 ↦ j ≤ 2 ∧ 0 < (![u₀, u₁, u₂, k] : Fin 4 → ℕ) j)).card = 3 := by
    rw [hact]; decide
  have hu' :
      (fun j : Fin 4 ↦
        if j ≤ 2 ∧ 0 < (![u₀, u₁, u₂, k] : Fin 4 → ℕ) j then (![u₀, u₁, u₂, k] : Fin 4 → ℕ) j - 1
        else (![u₀, u₁, u₂, k] : Fin 4 → ℕ) j) = ![u₀ - 1, u₁ - 1, u₂ - 1, k] := by
    ext j; fin_cases j <;> simp [h₀, h₁, h₂]
  rw [bounceAux_cons_of_pos _ _ _ (by rw [hcard]; decide), hcard, hu']; rfl

private lemma bounceAux_fin4_col_two_triple_steps (s u₀ u₁ u₂ k m d : ℕ) (h₀ : s ≤ u₀)
    (h₁ : s ≤ u₁) (h₂ : s ≤ u₂) (hm : 3 * s ≤ m) :
    bounceAux ![u₀, u₁, u₂, k]
        (List.replicate m (2 : Fin 4) ++ List.replicate d (3 : Fin 4)) =
      s + bounceAux ![u₀ - s, u₁ - s, u₂ - s, k]
        (List.replicate (m - 3 * s) (2 : Fin 4) ++ List.replicate d (3 : Fin 4)) := by
  induction s generalizing u₀ u₁ u₂ m with
  | zero => simp
  | succ s ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
    rw [show m' + 3 = (m' + 2) + 1 by ring, List.replicate_succ,
      show m' + 2 = (m' + 1) + 1 by ring, List.replicate_succ, List.replicate_succ,
      List.cons_append, List.cons_append, List.cons_append,
      bounceAux_fin4_col_two_triple (by omega) (by omega) (by omega),
      List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero,
      ih (u₀ - 1) (u₁ - 1) (u₂ - 1) m' (by omega) (by omega) (by omega) (by omega)]
    rw [show u₀ - 1 - s = u₀ - (s + 1) by omega, show u₁ - 1 - s = u₁ - (s + 1) by omega,
      show u₂ - 1 - s = u₂ - (s + 1) by omega,
      show m' - 3 * s = m' + 1 + 1 + 1 - 3 * (s + 1) by omega]; ring

private lemma bounceAux_fin4_col_two_lt_three {u₀ u₁ u₂ k m d : ℕ} (h₀₁ : u₀ ≤ u₁)
    (h₁₂ : u₁ ≤ u₂) (hm : m < 3 * u₀) :
    (bounceAux ![u₀, u₁, u₂, k]
        (List.replicate m (2 : Fin 4) ++ List.replicate d (3 : Fin 4)) : ℤ) =
      ⌈(m : ℚ) / 3⌉ := by
  induction m using Nat.strong_induction_on generalizing u₀ u₁ u₂ with
  | ind m ih =>
    rcases m with _ | _ | _ | m'
    · rw [List.replicate_zero, List.nil_append, bounceAux_replicate_eq_zero_of_val _ 3 rfl]; simp
    · rw [List.replicate_one, List.singleton_append,
        bounceAux_fin4_col_two_triple (by omega) (by omega) (by omega),
        List.drop_succ_cons, List.drop_replicate, bounceAux_replicate_eq_zero_of_val _ 3 rfl]
      change ((1 + 0 : ℕ) : ℤ) = ⌈((1 : ℕ) : ℚ) / 3⌉
      push_cast; symm; rw [Int.ceil_eq_iff]; norm_num
    · rw [List.replicate_succ, List.replicate_one, List.cons_append, List.singleton_append,
        bounceAux_fin4_col_two_triple (by omega) (by omega) (by omega),
        List.drop_succ_cons, List.drop_succ_cons, List.drop_replicate,
        bounceAux_replicate_eq_zero_of_val _ 3 rfl]
      change ((1 + 0 : ℕ) : ℤ) = ⌈((2 : ℕ) : ℚ) / 3⌉
      push_cast; symm; rw [Int.ceil_eq_iff]; norm_num
    · rw [List.replicate_succ, List.replicate_succ, List.replicate_succ,
        List.cons_append, List.cons_append, List.cons_append,
        bounceAux_fin4_col_two_triple (by omega) (by omega) (by omega),
        List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero,
        Nat.cast_add, Nat.cast_one,
        ih m' (by omega) (h₀₁ := by omega) (h₁₂ := by omega) (by omega),
        show m' + 1 + 1 + 1 = m' + 3 from rfl, ceil_add_three_div_three_four m']

private lemma bounceAux_fin4_col_two_pair {u₁ u₂ k : ℕ} (h₁ : 0 < u₁) (h₂ : 0 < u₂)
    (rest : List (Fin 4)) :
    bounceAux ![0, u₁, u₂, k] ((2 : Fin 4) :: rest) =
      1 + bounceAux ![0, u₁ - 1, u₂ - 1, k] ((2 :: rest).drop 2) := by
  have hact :
      Finset.univ.filter (fun j : Fin 4 ↦ j ≤ 2 ∧ 0 < (![0, u₁, u₂, k] : Fin 4 → ℕ) j) =
        {1, 2} := by ext j; fin_cases j <;> simp [h₁, h₂]
  have hcard :
      (Finset.univ.filter
        (fun j : Fin 4 ↦ j ≤ 2 ∧ 0 < (![0, u₁, u₂, k] : Fin 4 → ℕ) j)).card = 2 := by
    rw [hact]; decide
  have hu' :
      (fun j : Fin 4 ↦
        if j ≤ 2 ∧ 0 < (![0, u₁, u₂, k] : Fin 4 → ℕ) j then (![0, u₁, u₂, k] : Fin 4 → ℕ) j - 1
        else (![0, u₁, u₂, k] : Fin 4 → ℕ) j) = ![0, u₁ - 1, u₂ - 1, k] := by
    ext j; fin_cases j <;> simp [h₁, h₂]
  rw [bounceAux_cons_of_pos _ _ _ (by rw [hcard]; decide), hcard, hu']; rfl

private lemma bounceAux_fin4_col_two_pair_steps (s u₁ u₂ k m d : ℕ) (h₁ : s ≤ u₁)
    (h₂ : s ≤ u₂) (hm : 2 * s ≤ m) :
    bounceAux ![0, u₁, u₂, k]
        (List.replicate m (2 : Fin 4) ++ List.replicate d (3 : Fin 4)) =
      s + bounceAux ![0, u₁ - s, u₂ - s, k]
        (List.replicate (m - 2 * s) (2 : Fin 4) ++ List.replicate d (3 : Fin 4)) := by
  induction s generalizing u₁ u₂ m with
  | zero => simp
  | succ s ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    rw [show m' + 2 = (m' + 1) + 1 by ring, List.replicate_succ, List.replicate_succ,
      List.cons_append, List.cons_append, bounceAux_fin4_col_two_pair (by omega) (by omega),
      List.drop_succ_cons, List.drop_succ_cons, List.drop_zero,
      ih (u₁ - 1) (u₂ - 1) m' (by omega) (by omega) (by omega)]
    rw [show u₁ - 1 - s = u₁ - (s + 1) by omega, show u₂ - 1 - s = u₂ - (s + 1) by omega,
      show m' - 2 * s = m' + 1 + 1 - 2 * (s + 1) by omega]; ring

private lemma bounceAux_fin4_col_two_zero_lt_two {u₁ u₂ k m d : ℕ} (h₁₂ : u₁ ≤ u₂)
    (hm : m < 2 * u₁) :
    (bounceAux ![0, u₁, u₂, k]
        (List.replicate m (2 : Fin 4) ++ List.replicate d (3 : Fin 4)) : ℤ) =
      ⌈(m : ℚ) / 2⌉ := by
  induction m using Nat.strong_induction_on generalizing u₁ u₂ with
  | ind m ih =>
    rcases m with _ | _ | m'
    · rw [List.replicate_zero, List.nil_append, bounceAux_replicate_eq_zero_of_val _ 3 rfl]; simp
    · rw [List.replicate_one, List.singleton_append,
        bounceAux_fin4_col_two_pair (by omega) (by omega),
        List.drop_succ_cons, List.drop_replicate, bounceAux_replicate_eq_zero_of_val _ 3 rfl]
      change ((1 + 0 : ℕ) : ℤ) = ⌈((1 : ℕ) : ℚ) / 2⌉
      push_cast; symm; rw [Int.ceil_eq_iff]; norm_num
    · rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append,
        bounceAux_fin4_col_two_pair (by omega) (by omega),
        List.drop_succ_cons, List.drop_succ_cons, List.drop_zero, Nat.cast_add, Nat.cast_one,
        ih m' (by omega) (h₁₂ := by omega) (by omega),
        show m' + 1 + 1 = m' + 2 from rfl, ceil_add_two_div_two_four m']

private lemma bounceAux_fin4_col_two {u₀ u₁ u₂ k m d : ℕ} (h₀₁ : u₀ ≤ u₁) (h₁₂ : u₁ ≤ u₂)
    (hm : m ≤ u₀ + u₁ + u₂) :
    (bounceAux ![u₀, u₁, u₂, k]
        (List.replicate m (2 : Fin 4) ++ List.replicate d (3 : Fin 4)) : ℤ) =
      if u₀ + 2 * u₁ ≤ m then (m : ℤ) - u₀ - u₁
      else if 3 * u₀ ≤ m then (u₀ : ℤ) + ⌈((m - 3 * u₀ : ℤ) : ℚ) / 2⌉
      else ⌈(m : ℚ) / 3⌉ := by
  by_cases h3 : 3 * u₀ ≤ m
  · rw [bounceAux_fin4_col_two_triple_steps u₀ u₀ u₁ u₂ k m d le_rfl h₀₁ (h₀₁.trans h₁₂) h3,
      Nat.sub_self]
    by_cases h2 : u₀ + 2 * u₁ ≤ m
    · rw [ite_eq_left h2,
        bounceAux_fin4_col_two_pair_steps (u₁ - u₀) (u₁ - u₀) (u₂ - u₀) k (m - 3 * u₀) d
          le_rfl (by omega) (by omega),
        Nat.sub_self]
      have hu_lt (j : Fin 4) (hj : j < 2) :
          (![0, 0, u₂ - u₀ - (u₁ - u₀), k] : Fin 4 → ℕ) j = 0 := by
        fin_cases j <;> first | rfl | exact absurd hj (by decide)
      rw [bounceAux_replicate_append_of_forall_lt_eq_zero _ 2 hu_lt (by simpa using by omega),
        bounceAux_replicate_eq_zero_of_val _ 3 rfl]
      change ((u₀ + (u₁ - u₀ + ((m - 3 * u₀ - 2 * (u₁ - u₀)) * 1 + 0)) : ℕ) : ℤ) =
        (m : ℤ) - u₀ - u₁
      omega
    · rw [ite_eq_right h2, ite_eq_left h3, Nat.cast_add,
        bounceAux_fin4_col_two_zero_lt_two (by omega) (by omega), Nat.cast_sub h3, Nat.cast_mul]
      push_cast; rfl
  · have h2 : ¬ u₀ + 2 * u₁ ≤ m := by omega
    rw [ite_eq_right h2, ite_eq_right h3, bounceAux_fin4_col_two_lt_three h₀₁ h₁₂ (by omega)]

/-- Closed-form bounce theorem for $k^4$-Dyck paths: the combinatorial bounce `D.bounce` equals
`bounce4Formula k (D.blueSteps 0) (D.blueSteps 1) (D.blueSteps 2)`. -/
theorem bounce_four_eq (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    (D.bounce : ℤ) =
      bounce4Formula (k : ℤ) (D.blueSteps 0 : ℤ) (D.blueSteps 1 : ℤ) (D.blueSteps 2 : ℤ) := by
  let a := D.blueSteps 0; let b := D.blueSteps 1; let c := D.blueSteps 2; let d := D.blueSteps 3
  obtain ⟨ha, hab, habc, _⟩ := D.blueSteps_four_bounds
  change a ≤ k at ha; change a + b ≤ 2 * k at hab; change a + b + c ≤ 3 * k at habc
  have hcols : D.blueCols = List.replicate a (0 : Fin 4) ++
      (List.replicate b (1 : Fin 4) ++
        (List.replicate c (2 : Fin 4) ++ List.replicate d (3 : Fin 4))) := by
    have hfr : List.finRange 4 = [0, 1, 2, 3] := by decide
    rw [KDyckPath.blueCols_def, hfr]; simp [a, b, c, d]
  let c0 : Fin 4 := ⟨0, Nat.zero_lt_succ 3⟩
  have hcol0 : bounceAux ![k, k, k, k] D.blueCols =
      3 * a + bounceAux ![k - a, k, k, k]
        (List.replicate b (1 : Fin 4) ++
          (List.replicate c (2 : Fin 4) ++ List.replicate d (3 : Fin 4))) := by
    rw [hcols]
    have hz := bounceAux_col_zero (hn := Nat.zero_lt_succ 3) ![k, k, k, k] (b := a)
      (by simpa using ha)
      (List.replicate b (1 : Fin 4) ++
        (List.replicate c (2 : Fin 4) ++ List.replicate d (3 : Fin 4)))
    have hupd : Function.update (![k, k, k, k] : Fin 4 → ℕ) c0
        ((![k, k, k, k] : Fin 4 → ℕ) c0 - a) = ![k - a, k, k, k] := by
      ext j; fin_cases j <;> rfl
    change bounceAux ![k, k, k, k] (List.replicate a c0 ++ _) = _
    rw [hz, hupd]; ring
  rw [KDyckPath.bounce_def, hcol0]
  change ((3 * a + bounceAux ![k - a, k, k, k] _) : ℤ) = bounce4Formula k a b c
  by_cases hb : 2 * (k - a) ≤ b
  · have hsplit : List.replicate b (1 : Fin 4) =
        List.replicate (2 * (k - a)) (1 : Fin 4) ++
          List.replicate (b - 2 * (k - a)) (1 : Fin 4) := by
      rw [← List.replicate_add, Nat.add_sub_cancel' hb]
    rw [hsplit, List.append_assoc,
      bounceAux_fin4_col_one_steps (k - a) (k - a) k k k le_rfl (by omega),
      Nat.sub_self, show k - (k - a) = a by omega]
    have hu_lt (j : Fin 4) (hj : j < 1) : (![0, a, k, k] : Fin 4 → ℕ) j = 0 := by
      fin_cases j <;> first | rfl | exact absurd hj (by decide)
    rw [bounceAux_replicate_append_of_forall_lt_eq_zero ![0, a, k, k] 1 hu_lt
        (by simpa using by omega)]
    have hupd1 : Function.update (![0, a, k, k] : Fin 4 → ℕ) 1
        ((![0, a, k, k] : Fin 4 → ℕ) 1 - (b - 2 * (k - a))) = ![0, 2 * k - a - b, k, k] := by
      ext j; fin_cases j <;> simp; omega
    rw [hupd1]
    change ((3 * a + (2 * (k - a) + ((b - 2 * (k - a)) * 2 +
      bounceAux ![0, 2 * k - a - b, k, k] _)) : ℕ) : ℤ) = bounce4Formula k a b c
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add,
      bounceAux_fin4_col_two (Nat.zero_le _) (by omega) (by omega)]
    have hbZ : 2 * (k : ℤ) - 2 * a ≤ b := by omega
    by_cases hc : 2 * (2 * k - a - b) ≤ c
    · rw [ite_eq_left (by omega), bounce4Formula_11 hbZ (by omega)]; omega
    · rw [ite_eq_right (by omega), ite_eq_left (Nat.zero_le c), bounce4Formula_12 hbZ (by omega)]
      simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add]; omega
  · have hbZ : (b : ℤ) < 2 * k - 2 * a := by omega
    rcases Nat.even_or_odd b with he | ho
    · have ⟨s, hs⟩ := he
      have hb2s : b = 2 * s := by omega
      have heZ : Even (b : ℤ) := ⟨s, by omega⟩
      rw [hb2s, bounceAux_fin4_col_one_steps s (k - a) k k k (by omega) (by omega),
        Nat.cast_add, bounceAux_fin4_col_two (by omega) (by omega) (by omega), ← hb2s]
      by_cases hc1 : (k - a - s) + 2 * (k - s) ≤ c
      · have hc1Q := (even_rat_thresh_iff (m := k) (a := a) (c := c) he).mpr (by omega)
        rw [ite_eq_left hc1, bounce4Formula_21 hbZ heZ hc1Q]; omega
      · have hc1Q := lt_of_not_ge <|
          mt (even_rat_thresh_iff (m := k) (a := a) (c := c) he).mp (by omega)
        by_cases hc2 : 3 * (k - a - s) ≤ c
        · have hc2Q := (even_three_mul_rat_thresh_iff (m := k) (a := a) (c := c) he).mpr (by omega)
          rw [ite_eq_right hc1, ite_eq_left hc2, bounce4Formula_22 hbZ heZ hc2Q hc1Q]
          have harg : (((c : ℤ) - 3 * ((k - a - s : ℕ) : ℤ) : ℤ) : ℚ) / 2 =
              ((3 * ((a : ℤ) : ℚ) + ((c : ℤ) : ℚ) - 3 * ((k : ℤ) : ℚ)) +
                3 * ((b : ℤ) : ℚ) / 2) / 2 := by
            rw [show ((k - a - s : ℕ) : ℤ) = (k : ℤ) - a - s by omega, hb2s]; push_cast; ring
          rw [harg]; omega
        · have hc2Q := lt_of_not_ge <|
            mt (even_three_mul_rat_thresh_iff (m := k) (a := a) (c := c) he).mp (by omega)
          rw [ite_eq_right hc1, ite_eq_right hc2,
            bounce4Formula_23 (Nat.cast_nonneg a) hbZ heZ hc2Q, Int.cast_natCast]; omega
    · have ⟨s, hs⟩ := ho
      have hoZ : Odd (b : ℤ) := ⟨s, by omega⟩
      have hrep : List.replicate b (1 : Fin 4) ++
          (List.replicate c (2 : Fin 4) ++ List.replicate d (3 : Fin 4)) =
          List.replicate (2 * s) (1 : Fin 4) ++
            ((1 : Fin 4) :: (List.replicate c (2 : Fin 4) ++ List.replicate d (3 : Fin 4))) := by
        rw [hs, List.replicate_succ', List.append_assoc, List.singleton_append]
      rw [hrep, bounceAux_fin4_col_one_steps s (k - a) k k k (by omega) (by omega),
        bounceAux_fin4_col_one_pair (by omega) (by omega), List.drop_succ_cons]
      rcases c with _ | m
      · rw [List.replicate_zero, List.nil_append, List.drop_replicate,
          bounceAux_replicate_eq_zero_of_val _ 3 rfl]
        have hc0Q := lt_of_not_ge <|
          mt (odd_three_mul_rat_thresh_iff (m := k) (a := a) (c := 0) ho).mp (by omega)
        rw [bounce4Formula_33 (Nat.cast_nonneg a) hbZ hoZ hc0Q]
        have hceil0 : ⌈((((0 : ℕ) : ℤ) - 1 : ℤ) : ℚ) / 3⌉ = 0 := by
          simpa using ceil_nat_sub_one_div_three 0
        rw [hceil0]; omega
      · rw [List.replicate_succ, List.cons_append, List.drop_succ_cons, List.drop_zero,
          Nat.cast_add, Nat.cast_add,
          bounceAux_fin4_col_two (by omega) (by omega) (by omega)]
        by_cases hc1 : (k - a - s - 1) + 2 * (k - s - 1) ≤ m
        · have hc1Q := (odd_rat_thresh_iff (m := k) (a := a) (c := m + 1) ho).mpr (by omega)
          rw [ite_eq_left hc1, bounce4Formula_31 hbZ hoZ hc1Q]; omega
        · have hc1Q := lt_of_not_ge <|
            mt (odd_rat_thresh_iff (m := k) (a := a) (c := m + 1) ho).mp (by omega)
          by_cases hc2 : 3 * (k - a - s - 1) ≤ m
          · have hc2Q :=
              (odd_three_mul_rat_thresh_iff (m := k) (a := a) (c := m + 1) ho).mpr (by omega)
            rw [ite_eq_right hc1, ite_eq_left hc2, bounce4Formula_32 hbZ hoZ hc2Q hc1Q]
            have harg : (((m : ℤ) - 3 * ((k - a - s - 1 : ℕ) : ℤ) : ℤ) : ℚ) / 2 =
                ((3 * ((a : ℤ) : ℚ) + (((m + 1 : ℕ) : ℤ) : ℚ) - 3 * ((k : ℤ) : ℚ) - 1) +
                  3 * (((b : ℤ) + 1 : ℤ) : ℚ) / 2) / 2 := by
              rw [show ((k - a - s - 1 : ℕ) : ℤ) = (k : ℤ) - a - s - 1 by omega, hs]
              push_cast; ring
            rw [harg]; omega
          · have hc2Q := lt_of_not_ge <|
              mt (odd_three_mul_rat_thresh_iff (m := k) (a := a) (c := m + 1) ho).mp (by omega)
            rw [ite_eq_right hc1, ite_eq_right hc2,
              bounce4Formula_33 (Nat.cast_nonneg a) hbZ hoZ hc2Q]
            have harg : ((((m + 1 : ℕ) : ℤ) - 1 : ℤ) : ℚ) / 3 = (m : ℚ) / 3 := by
              push_cast; ring
            rw [harg]; omega

/-! ### Generating Series $H(x, y_2, y_3, y_4, q, t)$ and Eight-Part Decomposition -/

/-- Constructive `Fintype` instance on valid `(a, b, c)` blue-step triples for $k^4$-Dyck paths,
transferred from `KDyckPath ![k, k, k, k]` via `blueStepsEquiv4`. -/
scoped instance instFintypeBlueStepsFour (k : ℕ) :
    Fintype { abc : ℕ × ℕ × ℕ //
      abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } :=
  Fintype.ofEquiv (KDyckPath ![k, k, k, k]) (blueStepsEquiv4 k)

section GenSeriesFour

variable {R : Type*} [CommRing R]

/-- Formal power series $H(x, y_2, y_3, y_4, q, t) \in R[[x]]$ enumerating $k^4$-Dyck paths by
area, bounce, and the first three blue-step counts $(a, b, c)$. -/
noncomputable def genSeriesFour (y₂ y₃ y₄ q t : R) : PowerSeries R :=
  PowerSeries.mk fun k ↦
    ∑ D : KDyckPath ![k, k, k, k],
      q ^ D.area * t ^ D.bounce * y₂ ^ D.blueSteps 0 * y₃ ^ D.blueSteps 1 * y₄ ^ D.blueSteps 2
/-- Definitional formula for `genSeriesFour`. -/
theorem genSeriesFour_def (y₂ y₃ y₄ q t : R) :
    genSeriesFour y₂ y₃ y₄ q t =
      PowerSeries.mk fun k ↦
        ∑ D : KDyckPath ![k, k, k, k],
          q ^ D.area * t ^ D.bounce * y₂ ^ D.blueSteps 0 * y₃ ^ D.blueSteps 1 *
            y₄ ^ D.blueSteps 2 := rfl
/-- Coefficient of $x^k$ in `genSeriesFour`. -/
@[simp, grind =] theorem coeff_genSeriesFour (y₂ y₃ y₄ q t : R) (k : ℕ) :
    PowerSeries.coeff k (genSeriesFour y₂ y₃ y₄ q t) =
      ∑ D : KDyckPath ![k, k, k, k],
        q ^ D.area * t ^ D.bounce * y₂ ^ D.blueSteps 0 * y₃ ^ D.blueSteps 1 *
          y₄ ^ D.blueSteps 2 := by
  rw [genSeriesFour_def, PowerSeries.coeff_mk]

/-- Specialization $H(x, 1, 1, 1, q, t) = \sum_{k \ge 0} C_{k^4}(q, t) x^k$ at
$y_2 = y_3 = y_4 = 1$. -/
theorem coeff_genSeriesFour_ones (q t : R) (k : ℕ) :
    PowerSeries.coeff k (genSeriesFour (1 : R) 1 1 q t) = qtCatalanUnif 4 k q t := by
  have hk : (![k, k, k, k] : Fin 4 → ℕ) = fun _ : Fin 4 ↦ k := by ext i; fin_cases i <;> rfl
  rw [coeff_genSeriesFour, qtCatalanUnif_def, ← hk, qtCatalanVec_def]; simp

/-- Sub-series $H_{11}$ corresponding to $2k \le 2a + b$ and $4k \le 2a + 2b + c$. -/
noncomputable def genSeriesFour11 (y₂ y₃ y₄ q t : R) : PowerSeries R :=
  PowerSeries.mk fun k ↦ ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
      abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
      2 * k ≤ 2 * abc.1.1 + abc.1.2.1 ∧ 4 * k ≤ 2 * abc.1.1 + 2 * abc.1.2.1 + abc.1.2.2),
    q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
      t ^ (6 * abc.1.1 + 3 * abc.1.2.1 + abc.1.2.2 - 4 * k) *
      y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2
/-- Definitional formula for `genSeriesFour11`. -/
theorem genSeriesFour11_def (y₂ y₃ y₄ q t : R) : genSeriesFour11 y₂ y₃ y₄ q t =
    PowerSeries.mk fun k ↦ ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
        abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
        2 * k ≤ 2 * abc.1.1 + abc.1.2.1 ∧ 4 * k ≤ 2 * abc.1.1 + 2 * abc.1.2.1 + abc.1.2.2),
      q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
        t ^ (6 * abc.1.1 + 3 * abc.1.2.1 + abc.1.2.2 - 4 * k) *
        y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2 := rfl
/-- Coefficient of $x^k$ in `genSeriesFour11`. -/
@[simp, grind =] theorem coeff_genSeriesFour11 (y₂ y₃ y₄ q t : R) (k : ℕ) :
    PowerSeries.coeff k (genSeriesFour11 y₂ y₃ y₄ q t) =
      ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
          abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
          2 * k ≤ 2 * abc.1.1 + abc.1.2.1 ∧ 4 * k ≤ 2 * abc.1.1 + 2 * abc.1.2.1 + abc.1.2.2),
        q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
          t ^ (6 * abc.1.1 + 3 * abc.1.2.1 + abc.1.2.2 - 4 * k) *
          y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2 := by
  rw [genSeriesFour11_def, PowerSeries.coeff_mk]

/-- Sub-series $H_{12}$ corresponding to $2k \le 2a + b$ and $2a + 2b + c < 4k$. -/
noncomputable def genSeriesFour12 (y₂ y₃ y₄ q t : R) : PowerSeries R :=
  PowerSeries.mk fun k ↦ ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
      abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
      2 * k ≤ 2 * abc.1.1 + abc.1.2.1 ∧ 2 * abc.1.1 + 2 * abc.1.2.1 + abc.1.2.2 < 4 * k),
    q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
      t ^ (5 * abc.1.1 + 2 * abc.1.2.1 + (abc.1.2.2 + 1) / 2 - 2 * k) *
      y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2
/-- Definitional formula for `genSeriesFour12`. -/
theorem genSeriesFour12_def (y₂ y₃ y₄ q t : R) : genSeriesFour12 y₂ y₃ y₄ q t =
    PowerSeries.mk fun k ↦ ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
        abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
        2 * k ≤ 2 * abc.1.1 + abc.1.2.1 ∧ 2 * abc.1.1 + 2 * abc.1.2.1 + abc.1.2.2 < 4 * k),
      q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
        t ^ (5 * abc.1.1 + 2 * abc.1.2.1 + (abc.1.2.2 + 1) / 2 - 2 * k) *
        y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2 := rfl
/-- Coefficient of $x^k$ in `genSeriesFour12`. -/
@[simp, grind =] theorem coeff_genSeriesFour12 (y₂ y₃ y₄ q t : R) (k : ℕ) :
    PowerSeries.coeff k (genSeriesFour12 y₂ y₃ y₄ q t) =
      ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
          abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
          2 * k ≤ 2 * abc.1.1 + abc.1.2.1 ∧ 2 * abc.1.1 + 2 * abc.1.2.1 + abc.1.2.2 < 4 * k),
        q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
          t ^ (5 * abc.1.1 + 2 * abc.1.2.1 + (abc.1.2.2 + 1) / 2 - 2 * k) *
          y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2 := by
  rw [genSeriesFour12_def, PowerSeries.coeff_mk]

/-- Sub-series $H_{21}$ corresponding to $2a + b < 2k$, $b$ even, and $6k \le 2a + 3b + 2c$. -/
noncomputable def genSeriesFour21 (y₂ y₃ y₄ q t : R) : PowerSeries R :=
  PowerSeries.mk fun k ↦ ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
      abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
      2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Even abc.1.2.1 ∧
        6 * k ≤ 2 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2),
    q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
      t ^ (4 * abc.1.1 + 2 * abc.1.2.1 + abc.1.2.2 - 2 * k) *
      y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2
/-- Definitional formula for `genSeriesFour21`. -/
theorem genSeriesFour21_def (y₂ y₃ y₄ q t : R) : genSeriesFour21 y₂ y₃ y₄ q t =
    PowerSeries.mk fun k ↦ ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
        abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
        2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Even abc.1.2.1 ∧
          6 * k ≤ 2 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2),
      q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
        t ^ (4 * abc.1.1 + 2 * abc.1.2.1 + abc.1.2.2 - 2 * k) *
        y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2 := rfl
/-- Coefficient of $x^k$ in `genSeriesFour21`. -/
@[simp, grind =] theorem coeff_genSeriesFour21 (y₂ y₃ y₄ q t : R) (k : ℕ) :
    PowerSeries.coeff k (genSeriesFour21 y₂ y₃ y₄ q t) =
      ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
          abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
          2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Even abc.1.2.1 ∧
            6 * k ≤ 2 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2),
        q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
          t ^ (4 * abc.1.1 + 2 * abc.1.2.1 + abc.1.2.2 - 2 * k) *
          y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2 := by
  rw [genSeriesFour21_def, PowerSeries.coeff_mk]

/-- Sub-series $H_{22}$ corresponding to $2a + b < 2k$, $b$ even, and
$6k - 6a - 3b \le 2c < 6k - 2a - 3b$. -/
noncomputable def genSeriesFour22 (y₂ y₃ y₄ q t : R) : PowerSeries R :=
  PowerSeries.mk fun k ↦ ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
      abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
      2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Even abc.1.2.1 ∧
        6 * k ≤ 6 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 ∧
        2 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 < 6 * k),
    q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
      t ^ (2 * abc.1.1 + abc.1.2.1 / 2 + k +
        (3 * abc.1.1 + 3 * (abc.1.2.1 / 2) + abc.1.2.2 + 1 - 3 * k) / 2) *
      y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2
/-- Definitional formula for `genSeriesFour22`. -/
theorem genSeriesFour22_def (y₂ y₃ y₄ q t : R) : genSeriesFour22 y₂ y₃ y₄ q t =
    PowerSeries.mk fun k ↦ ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
        abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
        2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Even abc.1.2.1 ∧
          6 * k ≤ 6 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 ∧
          2 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 < 6 * k),
      q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
        t ^ (2 * abc.1.1 + abc.1.2.1 / 2 + k +
          (3 * abc.1.1 + 3 * (abc.1.2.1 / 2) + abc.1.2.2 + 1 - 3 * k) / 2) *
        y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2 := rfl
/-- Coefficient of $x^k$ in `genSeriesFour22`. -/
@[simp, grind =] theorem coeff_genSeriesFour22 (y₂ y₃ y₄ q t : R) (k : ℕ) :
    PowerSeries.coeff k (genSeriesFour22 y₂ y₃ y₄ q t) =
      ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
          abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
          2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Even abc.1.2.1 ∧
            6 * k ≤ 6 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 ∧
            2 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 < 6 * k),
        q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
          t ^ (2 * abc.1.1 + abc.1.2.1 / 2 + k +
            (3 * abc.1.1 + 3 * (abc.1.2.1 / 2) + abc.1.2.2 + 1 - 3 * k) / 2) *
          y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2 := by
  rw [genSeriesFour22_def, PowerSeries.coeff_mk]

/-- Sub-series $H_{23}$ corresponding to $2a + b < 2k$, $b$ even, and $6a + 3b + 2c < 6k$. -/
noncomputable def genSeriesFour23 (y₂ y₃ y₄ q t : R) : PowerSeries R :=
  PowerSeries.mk fun k ↦ ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
      abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
      2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Even abc.1.2.1 ∧
        6 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 < 6 * k),
    q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
      t ^ (3 * abc.1.1 + abc.1.2.1 + (abc.1.2.2 + 2) / 3) *
      y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2
/-- Definitional formula for `genSeriesFour23`. -/
theorem genSeriesFour23_def (y₂ y₃ y₄ q t : R) : genSeriesFour23 y₂ y₃ y₄ q t =
    PowerSeries.mk fun k ↦ ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
        abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
        2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Even abc.1.2.1 ∧
          6 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 < 6 * k),
      q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
        t ^ (3 * abc.1.1 + abc.1.2.1 + (abc.1.2.2 + 2) / 3) *
        y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2 := rfl
/-- Coefficient of $x^k$ in `genSeriesFour23`. -/
@[simp, grind =] theorem coeff_genSeriesFour23 (y₂ y₃ y₄ q t : R) (k : ℕ) :
    PowerSeries.coeff k (genSeriesFour23 y₂ y₃ y₄ q t) =
      ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
          abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
          2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Even abc.1.2.1 ∧
            6 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 < 6 * k),
        q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
          t ^ (3 * abc.1.1 + abc.1.2.1 + (abc.1.2.2 + 2) / 3) *
          y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2 := by
  rw [genSeriesFour23_def, PowerSeries.coeff_mk]

/-- Sub-series $H_{31}$ corresponding to $2a + b < 2k$, $b$ odd, and $6k \le 2a + 3b + 2c + 1$. -/
noncomputable def genSeriesFour31 (y₂ y₃ y₄ q t : R) : PowerSeries R :=
  PowerSeries.mk fun k ↦ ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
      abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
      2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Odd abc.1.2.1 ∧
        6 * k ≤ 2 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 + 1),
    q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
      t ^ (4 * abc.1.1 + 2 * abc.1.2.1 + abc.1.2.2 + 1 - 2 * k) *
      y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2
/-- Definitional formula for `genSeriesFour31`. -/
theorem genSeriesFour31_def (y₂ y₃ y₄ q t : R) : genSeriesFour31 y₂ y₃ y₄ q t =
    PowerSeries.mk fun k ↦ ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
        abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
        2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Odd abc.1.2.1 ∧
          6 * k ≤ 2 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 + 1),
      q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
        t ^ (4 * abc.1.1 + 2 * abc.1.2.1 + abc.1.2.2 + 1 - 2 * k) *
        y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2 := rfl
/-- Coefficient of $x^k$ in `genSeriesFour31`. -/
@[simp, grind =] theorem coeff_genSeriesFour31 (y₂ y₃ y₄ q t : R) (k : ℕ) :
    PowerSeries.coeff k (genSeriesFour31 y₂ y₃ y₄ q t) =
      ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
          abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
          2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Odd abc.1.2.1 ∧
            6 * k ≤ 2 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 + 1),
        q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
          t ^ (4 * abc.1.1 + 2 * abc.1.2.1 + abc.1.2.2 + 1 - 2 * k) *
          y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2 := by
  rw [genSeriesFour31_def, PowerSeries.coeff_mk]

/-- Sub-series $H_{32}$ corresponding to $2a + b < 2k$, $b$ odd, and
$6k - 6a - 3b \le 2c + 1 < 6k - 2a - 3b$. -/
noncomputable def genSeriesFour32 (y₂ y₃ y₄ q t : R) : PowerSeries R :=
  PowerSeries.mk fun k ↦ ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
      abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
      2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Odd abc.1.2.1 ∧
        6 * k ≤ 6 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 + 1 ∧
        2 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 + 1 < 6 * k),
    q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
      t ^ (2 * abc.1.1 + (abc.1.2.1 + 1) / 2 + k +
        (3 * abc.1.1 + 3 * ((abc.1.2.1 + 1) / 2) + abc.1.2.2 - 3 * k) / 2) *
      y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2
/-- Definitional formula for `genSeriesFour32`. -/
theorem genSeriesFour32_def (y₂ y₃ y₄ q t : R) : genSeriesFour32 y₂ y₃ y₄ q t =
    PowerSeries.mk fun k ↦ ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
        abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
        2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Odd abc.1.2.1 ∧
          6 * k ≤ 6 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 + 1 ∧
          2 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 + 1 < 6 * k),
      q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
        t ^ (2 * abc.1.1 + (abc.1.2.1 + 1) / 2 + k +
          (3 * abc.1.1 + 3 * ((abc.1.2.1 + 1) / 2) + abc.1.2.2 - 3 * k) / 2) *
        y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2 := rfl
/-- Coefficient of $x^k$ in `genSeriesFour32`. -/
@[simp, grind =] theorem coeff_genSeriesFour32 (y₂ y₃ y₄ q t : R) (k : ℕ) :
    PowerSeries.coeff k (genSeriesFour32 y₂ y₃ y₄ q t) =
      ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
          abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
          2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Odd abc.1.2.1 ∧
            6 * k ≤ 6 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 + 1 ∧
            2 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 + 1 < 6 * k),
        q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
          t ^ (2 * abc.1.1 + (abc.1.2.1 + 1) / 2 + k +
            (3 * abc.1.1 + 3 * ((abc.1.2.1 + 1) / 2) + abc.1.2.2 - 3 * k) / 2) *
          y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2 := by
  rw [genSeriesFour32_def, PowerSeries.coeff_mk]

/-- Sub-series $H_{33}$ corresponding to $2a + b < 2k$, $b$ odd, and $6a + 3b + 2c + 1 < 6k$. -/
noncomputable def genSeriesFour33 (y₂ y₃ y₄ q t : R) : PowerSeries R :=
  PowerSeries.mk fun k ↦ ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
      abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
      2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Odd abc.1.2.1 ∧
        6 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 + 1 < 6 * k),
    q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
      t ^ (3 * abc.1.1 + abc.1.2.1 + 1 + (abc.1.2.2 + 1) / 3) *
      y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2
/-- Definitional formula for `genSeriesFour33`. -/
theorem genSeriesFour33_def (y₂ y₃ y₄ q t : R) : genSeriesFour33 y₂ y₃ y₄ q t =
    PowerSeries.mk fun k ↦ ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
        abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
        2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Odd abc.1.2.1 ∧
          6 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 + 1 < 6 * k),
      q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
        t ^ (3 * abc.1.1 + abc.1.2.1 + 1 + (abc.1.2.2 + 1) / 3) *
        y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2 := rfl
/-- Coefficient of $x^k$ in `genSeriesFour33`. -/
@[simp, grind =] theorem coeff_genSeriesFour33 (y₂ y₃ y₄ q t : R) (k : ℕ) :
    PowerSeries.coeff k (genSeriesFour33 y₂ y₃ y₄ q t) =
      ∑ abc ∈ Finset.univ.filter (fun abc : { abc : ℕ × ℕ × ℕ //
          abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
          2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Odd abc.1.2.1 ∧
            6 * abc.1.1 + 3 * abc.1.2.1 + 2 * abc.1.2.2 + 1 < 6 * k),
        q ^ (6 * k - 3 * abc.1.1 - 2 * abc.1.2.1 - abc.1.2.2) *
          t ^ (3 * abc.1.1 + abc.1.2.1 + 1 + (abc.1.2.2 + 1) / 3) *
          y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2 := by
  rw [genSeriesFour33_def, PowerSeries.coeff_mk]

/-- Decomposition $H = H_{11} + H_{12} + H_{21} + H_{22} + H_{23} + H_{31} + H_{32} + H_{33}$ of
`genSeriesFour` into the eight piecewise-linear sub-series. -/
theorem genSeriesFour_eq_sum_parts (y₂ y₃ y₄ q t : R) :
    genSeriesFour y₂ y₃ y₄ q t =
      genSeriesFour11 y₂ y₃ y₄ q t + genSeriesFour12 y₂ y₃ y₄ q t +
        genSeriesFour21 y₂ y₃ y₄ q t + genSeriesFour22 y₂ y₃ y₄ q t +
        genSeriesFour23 y₂ y₃ y₄ q t + genSeriesFour31 y₂ y₃ y₄ q t +
        genSeriesFour32 y₂ y₃ y₄ q t + genSeriesFour33 y₂ y₃ y₄ q t := by
  ext k
  simp only [map_add, coeff_genSeriesFour, coeff_genSeriesFour11, coeff_genSeriesFour12,
    coeff_genSeriesFour21, coeff_genSeriesFour22, coeff_genSeriesFour23,
    coeff_genSeriesFour31, coeff_genSeriesFour32, coeff_genSeriesFour33]
  simp_rw [Finset.sum_filter]
  have hsum :
      (∑ D : KDyckPath ![k, k, k, k],
          q ^ D.area * t ^ D.bounce * y₂ ^ D.blueSteps 0 * y₃ ^ D.blueSteps 1 *
            y₄ ^ D.blueSteps 2) =
        ∑ abc : { abc : ℕ × ℕ × ℕ //
            abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 },
          q ^ ((blueStepsEquiv4 k).symm abc).area *
            t ^ ((blueStepsEquiv4 k).symm abc).bounce *
            y₂ ^ abc.1.1 * y₃ ^ abc.1.2.1 * y₄ ^ abc.1.2.2 := by
    refine Fintype.sum_equiv (blueStepsEquiv4 k) _ _ fun D ↦ ?_
    have hD : (blueStepsEquiv4 k).symm (blueStepsEquiv4 k D) = D :=
      (blueStepsEquiv4 k).symm_apply_apply D
    have happ := blueStepsEquiv4_apply k D
    rw [hD, congrArg Prod.fst happ, congrArg (fun p ↦ p.2.1) happ,
      congrArg (fun p ↦ p.2.2) happ]
  rw [hsum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  rintro ⟨⟨a, b, c⟩, ha, hb_le, hc_le⟩ _
  let D := (blueStepsEquiv4 k).symm ⟨(a, b, c), ha, hb_le, hc_le⟩
  have hb_vec := blueStepsEquiv4_symm_apply k ⟨(a, b, c), ha, hb_le, hc_le⟩
  have hb0 : D.blueSteps 0 = a := congr_fun hb_vec 0
  have hb1 : D.blueSteps 1 = b := congr_fun hb_vec 1
  have hb2 : D.blueSteps 2 = c := congr_fun hb_vec 2
  have hareaZ := area_four_eq k D; rw [hb0, hb1, hb2] at hareaZ
  have harea : D.area = 6 * k - 3 * a - 2 * b - c := by omega
  have hbounceZ := bounce_four_eq k D; rw [hb0, hb1, hb2] at hbounceZ
  change q ^ D.area * t ^ D.bounce * y₂ ^ a * y₃ ^ b * y₄ ^ c = _
  rw [harea]
  by_cases hb : 2 * k ≤ 2 * a + b
  · have hb_not : ¬ (2 * a + b < 2 * k) := by omega
    simp only [hb, hb_not, true_and, false_and, ite_false, add_zero]
    by_cases hc : 4 * k ≤ 2 * a + 2 * b + c
    · rw [ite_eq_left hc, ite_eq_right (by omega), add_zero]
      rw [bounce4Formula_11 (by omega) (by omega)] at hbounceZ
      rw [show D.bounce = 6 * a + 3 * b + c - 4 * k by omega]
    · rw [ite_eq_right hc, ite_eq_left (by omega), zero_add]
      rw [bounce4Formula_12 (by omega) (by omega), ceil_intCast_nat_div_two c] at hbounceZ
      rw [show D.bounce = 5 * a + 2 * b + (c + 1) / 2 - 2 * k by omega]
  · have hb_lt : 2 * a + b < 2 * k := by omega
    simp only [hb, hb_lt, false_and, true_and, ite_false, zero_add]
    rcases Nat.even_or_odd b with he | ho
    · have ho_not : ¬ Odd b := Nat.not_odd_iff_even.mpr he
      simp only [he, ho_not, true_and, false_and, ite_false, add_zero]
      have heZ : Even (b : ℤ) := by obtain ⟨s, hs⟩ := he; exact ⟨s, by omega⟩
      by_cases hc1 : 6 * k ≤ 2 * a + 3 * b + 2 * c
      · have hc1_not : ¬ (2 * a + 3 * b + 2 * c < 6 * k) := by omega
        have hc2_not : ¬ (6 * a + 3 * b + 2 * c < 6 * k) := by omega
        simp only [hc1, hc1_not, hc2_not, and_false, ite_true, ite_false, add_zero]
        have hc1Q := (even_rat_thresh_iff (m := k) (a := a) (c := c) he).mpr hc1
        rw [bounce4Formula_21 (by omega) heZ hc1Q] at hbounceZ
        rw [show D.bounce = 4 * a + 2 * b + c - 2 * k by omega]
      · have hc1_lt : 2 * a + 3 * b + 2 * c < 6 * k := by omega
        have hc1Q := lt_of_not_ge <| mt (even_rat_thresh_iff (m := k) (a := a) (c := c) he).mp hc1
        by_cases hc2 : 6 * k ≤ 6 * a + 3 * b + 2 * c
        · have hc2_not : ¬ (6 * a + 3 * b + 2 * c < 6 * k) := by omega
          simp only [hc1, hc1_lt, hc2, hc2_not, and_true, ite_true, ite_false, zero_add, add_zero]
          have hc2Q := (even_three_mul_rat_thresh_iff (m := k) (a := a) (c := c) he).mpr hc2
          rw [bounce4Formula_22 (by omega) heZ hc2Q hc1Q] at hbounceZ
          obtain ⟨s, hs⟩ := he
          have hb2s : b = 2 * s := by omega
          have hbs : b / 2 = s := by omega
          have hsub : ((3 * a + 3 * s + c - 3 * k : ℕ) : ℤ) =
              3 * (a : ℤ) + 3 * s + c - 3 * k := by
            dsimp only at ha hb_le hc_le; omega
          have harg :
              ((3 * ((a : ℤ) : ℚ) + ((c : ℤ) : ℚ) - 3 * ((k : ℤ) : ℚ)) +
                  3 * ((b : ℤ) : ℚ) / 2) / 2 =
                (((3 * a + 3 * s + c - 3 * k : ℕ) : ℤ) : ℚ) / 2 := by
            rw [hsub, hb2s]; push_cast; ring
          rw [harg, ceil_intCast_nat_div_two] at hbounceZ
          rw [hbs, show D.bounce =
            2 * a + s + k + (3 * a + 3 * s + c + 1 - 3 * k) / 2 by omega]
        · have hc2_lt : 6 * a + 3 * b + 2 * c < 6 * k := by omega
          simp only [hc1, hc2, hc2_lt, false_and, ite_true, ite_false, zero_add]
          have hc2Q := lt_of_not_ge <|
            mt (even_three_mul_rat_thresh_iff (m := k) (a := a) (c := c) he).mp hc2
          rw [bounce4Formula_23 (Nat.cast_nonneg a) (by omega) heZ hc2Q,
            ceil_intCast_nat_div_three c] at hbounceZ
          rw [show D.bounce = 3 * a + b + (c + 2) / 3 by omega]
    · have he_not : ¬ Even b := Nat.not_even_iff_odd.mpr ho
      simp only [he_not, ho, false_and, true_and, ite_false, zero_add]
      have hoZ : Odd (b : ℤ) := by obtain ⟨s, hs⟩ := ho; exact ⟨s, by omega⟩
      by_cases hc1 : 6 * k ≤ 2 * a + 3 * b + 2 * c + 1
      · have hc1_not : ¬ (2 * a + 3 * b + 2 * c + 1 < 6 * k) := by omega
        have hc2_not : ¬ (6 * a + 3 * b + 2 * c + 1 < 6 * k) := by omega
        simp only [hc1, hc1_not, hc2_not, and_false, ite_true, ite_false, add_zero]
        have hc1Q := (odd_rat_thresh_iff (m := k) (a := a) (c := c) ho).mpr hc1
        rw [bounce4Formula_31 (by omega) hoZ hc1Q] at hbounceZ
        rw [show D.bounce = 4 * a + 2 * b + c + 1 - 2 * k by omega]
      · have hc1_lt : 2 * a + 3 * b + 2 * c + 1 < 6 * k := by omega
        have hc1Q := lt_of_not_ge <| mt (odd_rat_thresh_iff (m := k) (a := a) (c := c) ho).mp hc1
        by_cases hc2 : 6 * k ≤ 6 * a + 3 * b + 2 * c + 1
        · have hc2_not : ¬ (6 * a + 3 * b + 2 * c + 1 < 6 * k) := by omega
          simp only [hc1, hc1_lt, hc2, hc2_not, and_true, ite_true, ite_false, zero_add, add_zero]
          have hc2Q := (odd_three_mul_rat_thresh_iff (m := k) (a := a) (c := c) ho).mpr hc2
          rw [bounce4Formula_32 (by omega) hoZ hc2Q hc1Q] at hbounceZ
          obtain ⟨s, hs⟩ := ho
          have hbs : (b + 1) / 2 = s + 1 := by omega
          have hsub : ((3 * a + 3 * (s + 1) + c - 3 * k - 1 : ℕ) : ℤ) =
              3 * (a : ℤ) + 3 * (s + 1) + c - 3 * k - 1 := by
            dsimp only at ha hb_le hc_le; omega
          have harg :
              ((3 * ((a : ℤ) : ℚ) + ((c : ℤ) : ℚ) - 3 * ((k : ℤ) : ℚ) - 1) +
                  3 * (((b : ℤ) + 1 : ℤ) : ℚ) / 2) / 2 =
                (((3 * a + 3 * (s + 1) + c - 3 * k - 1 : ℕ) : ℤ) : ℚ) / 2 := by
            rw [hsub, hs]; push_cast; ring
          rw [harg, ceil_intCast_nat_div_two] at hbounceZ
          rw [hbs, show D.bounce =
            2 * a + (s + 1) + k + (3 * a + 3 * (s + 1) + c - 3 * k) / 2 by omega]
        · have hc2_lt : 6 * a + 3 * b + 2 * c + 1 < 6 * k := by omega
          simp only [hc1, hc2, hc2_lt, false_and, ite_true, ite_false, zero_add]
          have hc2Q := lt_of_not_ge <|
            mt (odd_three_mul_rat_thresh_iff (m := k) (a := a) (c := c) ho).mp hc2
          rw [bounce4Formula_33 (Nat.cast_nonneg a) (by omega) hoZ hc2Q,
            ceil_nat_sub_one_div_three c] at hbounceZ
          rw [show D.bounce = 3 * a + b + 1 + (c + 1) / 3 by omega]

end GenSeriesFour

/-! ### MacMahon $\Omega_{\ge}$ and $\Omega_{\ge}\Omega_{\mu=}$ Representations (Section 4.1) -/

/-- Five-variable integer exponent vector `(e₁, e₂, e₃, e₄, e₅) ∈ Fin 5 →₀ ℤ` for MacMahon
elimination of $(\lambda_1, \lambda_2, \lambda_3, \lambda_4, \lambda_5)$. -/
noncomputable def exp5Z (e₁ e₂ e₃ e₄ e₅ : ℤ) : Fin 5 →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm ![e₁, e₂, e₃, e₄, e₅]
/-- Definitional formula for `exp5Z`. -/
theorem exp5Z_def (e₁ e₂ e₃ e₄ e₅ : ℤ) :
    exp5Z e₁ e₂ e₃ e₄ e₅ = Finsupp.equivFunOnFinite.symm ![e₁, e₂, e₃, e₄, e₅] := rfl
/-- Coordinatewise nonnegativity of `exp5Z e₁ e₂ e₃ e₄ e₅`. -/
@[simp] theorem forall_nonneg_exp5Z_iff (e₁ e₂ e₃ e₄ e₅ : ℤ) :
    (∀ i : Fin 5, 0 ≤ exp5Z e₁ e₂ e₃ e₄ e₅ i) ↔
      0 ≤ e₁ ∧ 0 ≤ e₂ ∧ 0 ≤ e₃ ∧ 0 ≤ e₄ ∧ 0 ≤ e₅ :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩, fun ⟨h1, h2, h3, h4, h5⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Six-variable integer exponent vector `(e₁, e₂, e₃, e₄, e₅, e₆) ∈ Fin 6 →₀ ℤ` for MacMahon
elimination of $(\lambda_1, \lambda_2, \lambda_3, \lambda_4, \lambda_5, \lambda_6)$. -/
noncomputable def exp6Z (e₁ e₂ e₃ e₄ e₅ e₆ : ℤ) : Fin 6 →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm ![e₁, e₂, e₃, e₄, e₅, e₆]
/-- Definitional formula for `exp6Z`. -/
theorem exp6Z_def (e₁ e₂ e₃ e₄ e₅ e₆ : ℤ) :
    exp6Z e₁ e₂ e₃ e₄ e₅ e₆ = Finsupp.equivFunOnFinite.symm ![e₁, e₂, e₃, e₄, e₅, e₆] := rfl
/-- Coordinatewise nonnegativity of `exp6Z e₁ e₂ e₃ e₄ e₅ e₆`. -/
@[simp] theorem forall_nonneg_exp6Z_iff (e₁ e₂ e₃ e₄ e₅ e₆ : ℤ) :
    (∀ i : Fin 6, 0 ≤ exp6Z e₁ e₂ e₃ e₄ e₅ e₆ i) ↔
      0 ≤ e₁ ∧ 0 ≤ e₂ ∧ 0 ≤ e₃ ∧ 0 ≤ e₄ ∧ 0 ≤ e₅ ∧ 0 ≤ e₆ :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ i ↦ by fin_cases i <;> assumption⟩

section MacMahonFour

variable {R : Type*} [CommRing R]

private lemma ite_eq_classical_ite {P Q : Prop} [Decidable P] (hiff : P ↔ Q) {w₁ w₂ : R}
    (hw : P → w₁ = w₂) :
    (if P then w₁ else 0) = @ite _ Q (Classical.propDecidable Q) w₂ 0 := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), hw h]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

private lemma omegaGe_omegaEq_sum_laurentMonomial1_mul {m : ℕ} {z : ℤ} (hz : 2 ≤ z)
    (A p : ℤ) (e : Fin m →₀ ℤ) (w : R) :
    omegaGe (omegaEq
      ((∑ i ∈ Finset.Icc (0 : ℤ) (z - 1),
          laurentMonomial1 i (1 : AddMonoidAlgebra R (Fin m →₀ ℤ))) *
        laurentMonomial1 (A - z * p) (laurentMonomial e w))) =
      if p = ⌈(A : ℚ) / z⌉ then
        @ite _ (∀ j, 0 ≤ e j) (Classical.propDecidable _) w 0
      else 0 := by
  let L := AddMonoidAlgebra R (Fin m →₀ ℤ)
  have hsmul :
      (∑ i ∈ Finset.Icc (0 : ℤ) (z - 1), laurentMonomial1 i (1 : L)) *
          laurentMonomial1 (A - z * p) (laurentMonomial e w) =
        laurentMonomial e w •
          ((∑ i ∈ Finset.Icc (0 : ℤ) (z - 1), laurentMonomial1 i (1 : L)) *
            laurentMonomial1 (A - z * p) (1 : L)) := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [laurentMonomial1_mul, laurentMonomial1_mul, smul_laurentMonomial1,
      one_mul, mul_one, smul_eq_mul, mul_one]
  rw [hsmul, LinearMap.map_smul, omegaEq_sum_laurentMonomial1_mul_eq_ite_ceil hz]
  by_cases hp : p = ⌈(A : ℚ) / z⌉
  · rw [ite_eq_left hp, ite_eq_left hp, smul_eq_mul, mul_one, omegaGe_laurentMonomial]
  · rw [ite_eq_right hp, ite_eq_right hp, smul_zero, map_zero]

private lemma sum_Iic_omegaGe_omegaEq {m : ℕ} {z : ℤ} (hz : 2 ≤ z) (A : ℤ) (P : ℕ)
    (e : Fin m →₀ ℤ) (f : ℕ → R)
    (hA : (∀ j, 0 ≤ e j) → 0 ≤ ⌈(A : ℚ) / z⌉ ∧ ⌈(A : ℚ) / z⌉ ≤ (P : ℤ)) :
    (∑ p ∈ Finset.Iic P,
      omegaGe (omegaEq
        ((∑ i ∈ Finset.Icc (0 : ℤ) (z - 1),
            laurentMonomial1 i (1 : AddMonoidAlgebra R (Fin m →₀ ℤ))) *
          laurentMonomial1 (A - z * (p : ℤ)) (laurentMonomial e (f p))))) =
      @ite _ (∀ j, 0 ≤ e j) (Classical.propDecidable _) (f ⌈(A : ℚ) / z⌉.toNat) 0 := by
  by_cases he : ∀ j, 0 ≤ e j
  · obtain ⟨h0, hle⟩ := hA he
    let p₀ : ℕ := ⌈(A : ℚ) / z⌉.toNat
    have hp₀_eq : (p₀ : ℤ) = ⌈(A : ℚ) / z⌉ := Int.toNat_of_nonneg h0
    have hp₀_mem : p₀ ∈ Finset.Iic P := Finset.mem_Iic.mpr (by omega)
    have hcongr :
        (∑ p ∈ Finset.Iic P,
          omegaGe (omegaEq
            ((∑ i ∈ Finset.Icc (0 : ℤ) (z - 1),
                laurentMonomial1 i (1 : AddMonoidAlgebra R (Fin m →₀ ℤ))) *
              laurentMonomial1 (A - z * (p : ℤ)) (laurentMonomial e (f p))))) =
          ∑ p ∈ Finset.Iic P, if p = p₀ then f p else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [omegaGe_omegaEq_sum_laurentMonomial1_mul hz, ite_eq_left he]
      have hiff : ((p : ℤ) = ⌈(A : ℚ) / z⌉) ↔ p = p₀ := by omega
      by_cases hp : p = p₀
      · rw [ite_eq_left hp, ite_eq_left (hiff.mpr hp)]
      · rw [ite_eq_right hp, ite_eq_right (mt hiff.mp hp)]
    rw [hcongr, Finset.sum_ite_eq', ite_eq_left hp₀_mem, ite_eq_left he]
  · rw [ite_eq_right he]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [omegaGe_omegaEq_sum_laurentMonomial1_mul hz, ite_eq_right he, ite_self]

private lemma sum_Iic_omegaGe_omegaEq_two {m : ℕ} (A : ℤ) (P : ℕ) (e : Fin m →₀ ℤ) (f : ℕ → R)
    (hA : (∀ j, 0 ≤ e j) → 0 ≤ ⌈(A : ℚ) / 2⌉ ∧ ⌈(A : ℚ) / 2⌉ ≤ (P : ℤ)) :
    (∑ p ∈ Finset.Iic P,
      omegaGe (omegaEq
        ((∑ i ∈ Finset.Icc (0 : ℤ) 1,
            laurentMonomial1 i (1 : AddMonoidAlgebra R (Fin m →₀ ℤ))) *
          laurentMonomial1 (A - 2 * (p : ℤ)) (laurentMonomial e (f p))))) =
      @ite _ (∀ j, 0 ≤ e j) (Classical.propDecidable _) (f ⌈(A : ℚ) / 2⌉.toNat) 0 :=
  sum_Iic_omegaGe_omegaEq (z := 2) (by decide) A P e f hA

private lemma sum_Iic_omegaGe_omegaEq_three {m : ℕ} (A : ℤ) (P : ℕ) (e : Fin m →₀ ℤ) (f : ℕ → R)
    (hA : (∀ j, 0 ≤ e j) → 0 ≤ ⌈(A : ℚ) / 3⌉ ∧ ⌈(A : ℚ) / 3⌉ ≤ (P : ℤ)) :
    (∑ p ∈ Finset.Iic P,
      omegaGe (omegaEq
        ((∑ i ∈ Finset.Icc (0 : ℤ) 2,
            laurentMonomial1 i (1 : AddMonoidAlgebra R (Fin m →₀ ℤ))) *
          laurentMonomial1 (A - 3 * (p : ℤ)) (laurentMonomial e (f p))))) =
      @ite _ (∀ j, 0 ≤ e j) (Classical.propDecidable _) (f ⌈(A : ℚ) / 3⌉.toNat) 0 :=
  sum_Iic_omegaGe_omegaEq (z := 3) (by decide) A P e f hA

private lemma sum_filter_abc_eq_sum_Iic (k : ℕ) (P : ℕ → ℕ → ℕ → Prop)
    [∀ a b c, Decidable (P a b c)] (g : ℕ → ℕ → ℕ → R) :
    (∑ abc ∈ Finset.univ.filter
      (fun abc : { abc : ℕ × ℕ × ℕ //
          abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
        P abc.1.1 abc.1.2.1 abc.1.2.2),
      g abc.1.1 abc.1.2.1 abc.1.2.2) =
      ∑ a ∈ Finset.Iic k, ∑ b ∈ Finset.Iic (2 * k), ∑ c ∈ Finset.Iic (3 * k),
        if a ≤ k ∧ b ≤ 2 * k - a ∧ c ≤ 3 * k - a - b ∧ P a b c then g a b c else 0 := by
  let box : Finset ((ℕ × ℕ) × ℕ) :=
    (Finset.Iic k ×ˢ Finset.Iic (2 * k)) ×ˢ Finset.Iic (3 * k)
  have hrhs :
      (∑ a ∈ Finset.Iic k, ∑ b ∈ Finset.Iic (2 * k), ∑ c ∈ Finset.Iic (3 * k),
        if a ≤ k ∧ b ≤ 2 * k - a ∧ c ≤ 3 * k - a - b ∧ P a b c then g a b c else 0) =
        ∑ x ∈ box.filter (fun x ↦ x.1.1 ≤ k ∧ x.1.2 ≤ 2 * k - x.1.1 ∧
          x.2 ≤ 3 * k - x.1.1 - x.1.2 ∧ P x.1.1 x.1.2 x.2), g x.1.1 x.1.2 x.2 := by
    rw [Finset.sum_filter, ← Finset.sum_product', ← Finset.sum_product']
  rw [hrhs]
  refine Finset.sum_bij (fun abc _ ↦ ((abc.1.1, abc.1.2.1), abc.1.2.2)) ?_ ?_ ?_
    (fun _ _ ↦ rfl)
  · rintro ⟨⟨a, b, c⟩, ha, hb, hc⟩ habc
    have hP : P a b c := (Finset.mem_filter.mp habc).2
    dsimp only at ha hb hc
    have hb2k : b ≤ 2 * k := by omega
    have hc3k : c ≤ 3 * k := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Iic.mpr ha, Finset.mem_Iic.mpr hb2k⟩,
      Finset.mem_Iic.mpr hc3k⟩, ha, hb, hc, hP⟩
  · rintro ⟨⟨a₁, b₁, c₁⟩, _⟩ _ ⟨⟨a₂, b₂, c₂⟩, _⟩ _ huv
    simp only [Prod.mk.injEq] at huv
    exact Subtype.ext (by simp [huv.1.1, huv.1.2, huv.2])
  · rintro ⟨⟨a, b⟩, c⟩ hx
    obtain ⟨_, ha, hb, hc, hP⟩ := Finset.mem_filter.mp hx
    exact ⟨⟨(a, b, c), ha, hb, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, rfl⟩

private lemma sum_filter_abc_even_eq_sum_Iic (k : ℕ) (P : ℕ → ℕ → ℕ → Prop)
    [∀ a b c, Decidable (P a b c)] (g : ℕ → ℕ → ℕ → R) :
    (∑ abc ∈ Finset.univ.filter
      (fun abc : { abc : ℕ × ℕ × ℕ //
          abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
        2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Even abc.1.2.1 ∧ P abc.1.1 abc.1.2.1 abc.1.2.2),
      g abc.1.1 abc.1.2.1 abc.1.2.2) =
      ∑ a ∈ Finset.Iic k, ∑ s ∈ Finset.Iic k, ∑ c ∈ Finset.Iic (3 * k),
        if a ≤ k ∧ 2 * s ≤ 2 * k - a ∧ c ≤ 3 * k - a - 2 * s ∧
          2 * a + 2 * s < 2 * k ∧ P a (2 * s) c then g a (2 * s) c else 0 := by
  refine (sum_filter_abc_eq_sum_Iic k (fun a b c ↦ 2 * a + b < 2 * k ∧ Even b ∧ P a b c) g).trans
    (Finset.sum_congr rfl fun a _ ↦ ?_)
  have hfilt :
      (∑ b ∈ Finset.Iic (2 * k), ∑ c ∈ Finset.Iic (3 * k),
        if a ≤ k ∧ b ≤ 2 * k - a ∧ c ≤ 3 * k - a - b ∧
          (2 * a + b < 2 * k ∧ Even b ∧ P a b c) then g a b c else 0) =
        ∑ b ∈ (Finset.Iic (2 * k)).filter Even, ∑ c ∈ Finset.Iic (3 * k),
          if a ≤ k ∧ b ≤ 2 * k - a ∧ c ≤ 3 * k - a - b ∧ 2 * a + b < 2 * k ∧ P a b c then
            g a b c
          else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases he : Even b <;> simp [he]
  rw [hfilt]
  refine Finset.sum_bij (fun s _ ↦ 2 * s) ?_ ?_ ?_ (fun _ _ ↦ rfl) |> Eq.symm
  · intro s hs
    have hsk : s ≤ k := Finset.mem_Iic.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), ⟨s, by omega⟩⟩
  · intro s₁ _ s₂ _ h; omega
  · intro b hb
    obtain ⟨hbk, s, hs⟩ := Finset.mem_filter.mp hb
    have hbk' : b ≤ 2 * k := Finset.mem_Iic.mp hbk
    exact ⟨s, Finset.mem_Iic.mpr (by omega), by omega⟩

private lemma sum_filter_abc_odd_eq_sum_Iic (k : ℕ) (P : ℕ → ℕ → ℕ → Prop)
    [∀ a b c, Decidable (P a b c)] (g : ℕ → ℕ → ℕ → R) :
    (∑ abc ∈ Finset.univ.filter
      (fun abc : { abc : ℕ × ℕ × ℕ //
          abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 } ↦
        2 * abc.1.1 + abc.1.2.1 < 2 * k ∧ Odd abc.1.2.1 ∧ P abc.1.1 abc.1.2.1 abc.1.2.2),
      g abc.1.1 abc.1.2.1 abc.1.2.2) =
      ∑ a ∈ Finset.Iic k, ∑ s ∈ Finset.Iic k, ∑ c ∈ Finset.Iic (3 * k),
        if a ≤ k ∧ 2 * s + 1 ≤ 2 * k - a ∧ c ≤ 3 * k - a - (2 * s + 1) ∧
          2 * a + (2 * s + 1) < 2 * k ∧ P a (2 * s + 1) c then g a (2 * s + 1) c else 0 := by
  refine (sum_filter_abc_eq_sum_Iic k (fun a b c ↦ 2 * a + b < 2 * k ∧ Odd b ∧ P a b c) g).trans
    (Finset.sum_congr rfl fun a _ ↦ ?_)
  have hfiltL :
      (∑ b ∈ Finset.Iic (2 * k), ∑ c ∈ Finset.Iic (3 * k),
        if a ≤ k ∧ b ≤ 2 * k - a ∧ c ≤ 3 * k - a - b ∧
          (2 * a + b < 2 * k ∧ Odd b ∧ P a b c) then g a b c else 0) =
        ∑ b ∈ (Finset.Iic (2 * k)).filter Odd, ∑ c ∈ Finset.Iic (3 * k),
          if a ≤ k ∧ b ≤ 2 * k - a ∧ c ≤ 3 * k - a - b ∧ 2 * a + b < 2 * k ∧ P a b c then
            g a b c
          else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases ho : Odd b <;> simp [ho]
  have hfiltR :
      (∑ s ∈ Finset.Iic k, ∑ c ∈ Finset.Iic (3 * k),
        if a ≤ k ∧ 2 * s + 1 ≤ 2 * k - a ∧ c ≤ 3 * k - a - (2 * s + 1) ∧
          2 * a + (2 * s + 1) < 2 * k ∧ P a (2 * s + 1) c then g a (2 * s + 1) c else 0) =
        ∑ s ∈ (Finset.Iic k).filter (fun s ↦ 2 * s + 1 ≤ 2 * k), ∑ c ∈ Finset.Iic (3 * k),
          if a ≤ k ∧ 2 * s + 1 ≤ 2 * k - a ∧ c ≤ 3 * k - a - (2 * s + 1) ∧
            2 * a + (2 * s + 1) < 2 * k ∧ P a (2 * s + 1) c then g a (2 * s + 1) c else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : 2 * s + 1 ≤ 2 * k
    · simp [hs]
    · rw [ite_eq_right hs]; exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right (by omega)
  rw [hfiltL, hfiltR]
  refine Finset.sum_bij (fun s _ ↦ 2 * s + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl) |> Eq.symm
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Finset.mem_filter.mp hs).2, ⟨s, rfl⟩⟩
  · intro s₁ _ s₂ _ h; omega
  · intro b hb
    obtain ⟨hbk, s, rfl⟩ := Finset.mem_filter.mp hb
    have hbk' : 2 * s + 1 ≤ 2 * k := Finset.mem_Iic.mp hbk
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), hbk'⟩, rfl⟩

/-- MacMahon $\Omega_{\ge}$ representation for the $x^k$ coefficient of $H_{11}$. -/
theorem coeff_genSeriesFour11_eq_omegaGe (y₂ y₃ y₄ q t : R) (k : ℕ) :
    PowerSeries.coeff k (genSeriesFour11 y₂ y₃ y₄ q t) =
      ∑ a ∈ Finset.Iic k, ∑ b ∈ Finset.Iic (2 * k), ∑ c ∈ Finset.Iic (3 * k),
        omegaGe (laurentMonomial
          (exp5Z ((k : ℤ) - a) (2 * k - a - b) (3 * k - a - b - c)
            (2 * a + b - 2 * k) (2 * a + 2 * b + c - 4 * k))
          (q ^ (6 * k - 3 * a - 2 * b - c) * t ^ (6 * a + 3 * b + c - 4 * k) *
            y₂ ^ a * y₃ ^ b * y₄ ^ c)) := by
  rw [coeff_genSeriesFour11]
  refine (sum_filter_abc_eq_sum_Iic k
    (fun a b c ↦ 2 * k ≤ 2 * a + b ∧ 4 * k ≤ 2 * a + 2 * b + c)
    (fun a b c ↦ q ^ (6 * k - 3 * a - 2 * b - c) * t ^ (6 * a + 3 * b + c - 4 * k) *
      y₂ ^ a * y₃ ^ b * y₄ ^ c)).trans
    (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [omegaGe_laurentMonomial]
  exact ite_eq_classical_ite (by rw [forall_nonneg_exp5Z_iff]; omega) (fun _ ↦ rfl)

/-- MacMahon $\Omega_{\ge}\Omega_{\mu=}$ representation for the $x^k$ coefficient of $H_{12}$. -/
theorem coeff_genSeriesFour12_eq_omegaGe_omegaEq (y₂ y₃ y₄ q t : R) (k : ℕ) :
    PowerSeries.coeff k (genSeriesFour12 y₂ y₃ y₄ q t) =
      ∑ a ∈ Finset.Iic k, ∑ b ∈ Finset.Iic (2 * k), ∑ c ∈ Finset.Iic (3 * k),
        ∑ p ∈ Finset.Iic (2 * k),
          omegaGe (omegaEq
            ((∑ i ∈ Finset.Icc (0 : ℤ) 1,
                laurentMonomial1 i (1 : AddMonoidAlgebra R (Fin 5 →₀ ℤ))) *
              laurentMonomial1 ((c : ℤ) - 2 * p)
                (laurentMonomial
                  (exp5Z ((k : ℤ) - a) (2 * k - a - b) (3 * k - a - b - c)
                    (2 * a + b - 2 * k) (4 * k - 2 * a - 2 * b - c - 1))
                  (q ^ (6 * k - 3 * a - 2 * b - c) * t ^ (5 * a + 2 * b + p - 2 * k) *
                    y₂ ^ a * y₃ ^ b * y₄ ^ c)))) := by
  rw [coeff_genSeriesFour12]
  refine (sum_filter_abc_eq_sum_Iic k
    (fun a b c ↦ 2 * k ≤ 2 * a + b ∧ 2 * a + 2 * b + c < 4 * k)
    (fun a b c ↦ q ^ (6 * k - 3 * a - 2 * b - c) * t ^ (5 * a + 2 * b + (c + 1) / 2 - 2 * k) *
      y₂ ^ a * y₃ ^ b * y₄ ^ c)).trans
    (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [sum_Iic_omegaGe_omegaEq_two (c : ℤ) (2 * k) _ _
      (by rw [forall_nonneg_exp5Z_iff, ceil_intCast_nat_div_two c]; intro _; omega),
    ceil_intCast_nat_div_two c]
  exact ite_eq_classical_ite (by rw [forall_nonneg_exp5Z_iff]; omega) (fun _ ↦ by
    rw [show (((c + 1) / 2 : ℕ) : ℤ).toNat = (c + 1) / 2 by omega])

/-- MacMahon $\Omega_{\ge}$ representation for the $x^k$ coefficient of $H_{21}$. -/
theorem coeff_genSeriesFour21_eq_omegaGe (y₂ y₃ y₄ q t : R) (k : ℕ) :
    PowerSeries.coeff k (genSeriesFour21 y₂ y₃ y₄ q t) =
      ∑ a ∈ Finset.Iic k, ∑ s ∈ Finset.Iic k, ∑ c ∈ Finset.Iic (3 * k),
        omegaGe (laurentMonomial
          (exp5Z ((k : ℤ) - a) (2 * k - a - 2 * s) (3 * k - a - 2 * s - c)
            (2 * k - 2 * a - 2 * s - 1) (a + 3 * s + c - 3 * k))
          (q ^ (6 * k - 3 * a - 4 * s - c) * t ^ (4 * a + 4 * s + c - 2 * k) *
            y₂ ^ a * y₃ ^ (2 * s) * y₄ ^ c)) := by
  rw [coeff_genSeriesFour21]
  refine (sum_filter_abc_even_eq_sum_Iic k
    (fun a b c ↦ 6 * k ≤ 2 * a + 3 * b + 2 * c)
    (fun a b c ↦ q ^ (6 * k - 3 * a - 2 * b - c) * t ^ (4 * a + 2 * b + c - 2 * k) *
      y₂ ^ a * y₃ ^ b * y₄ ^ c)).trans
    (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [omegaGe_laurentMonomial]
  exact ite_eq_classical_ite (by rw [forall_nonneg_exp5Z_iff]; omega) (fun _ ↦ by
    rw [show 6 * k - 3 * a - 2 * (2 * s) - c = 6 * k - 3 * a - 4 * s - c by omega,
      show 4 * a + 2 * (2 * s) + c - 2 * k = 4 * a + 4 * s + c - 2 * k by omega])

/-- MacMahon $\Omega_{\ge}\Omega_{\mu=}$ representation for the $x^k$ coefficient of $H_{22}$. -/
theorem coeff_genSeriesFour22_eq_omegaGe_omegaEq (y₂ y₃ y₄ q t : R) (k : ℕ) :
    PowerSeries.coeff k (genSeriesFour22 y₂ y₃ y₄ q t) =
      ∑ a ∈ Finset.Iic k, ∑ s ∈ Finset.Iic k, ∑ c ∈ Finset.Iic (3 * k),
        ∑ p ∈ Finset.Iic (2 * k),
          omegaGe (omegaEq
            ((∑ i ∈ Finset.Icc (0 : ℤ) 1,
                laurentMonomial1 i (1 : AddMonoidAlgebra R (Fin 6 →₀ ℤ))) *
              laurentMonomial1 ((3 * a + 3 * s + c - 3 * k : ℤ) - 2 * p)
                (laurentMonomial
                  (exp6Z ((k : ℤ) - a) (2 * k - a - 2 * s) (3 * k - a - 2 * s - c)
                    (2 * k - 2 * a - 2 * s - 1) (3 * a + 3 * s + c - 3 * k)
                    (3 * k - a - 3 * s - c - 1))
                  (q ^ (6 * k - 3 * a - 4 * s - c) * t ^ (2 * a + s + k + p) *
                    y₂ ^ a * y₃ ^ (2 * s) * y₄ ^ c)))) := by
  rw [coeff_genSeriesFour22]
  refine (sum_filter_abc_even_eq_sum_Iic k
    (fun a b c ↦ 6 * k ≤ 6 * a + 3 * b + 2 * c ∧ 2 * a + 3 * b + 2 * c < 6 * k)
    (fun a b c ↦ q ^ (6 * k - 3 * a - 2 * b - c) *
      t ^ (2 * a + b / 2 + k + (3 * a + 3 * (b / 2) + c + 1 - 3 * k) / 2) *
      y₂ ^ a * y₃ ^ b * y₄ ^ c)).trans
    (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [sum_Iic_omegaGe_omegaEq_two (3 * (a : ℤ) + 3 * s + c - 3 * k) (2 * k) _ _
    (by
      rw [forall_nonneg_exp6Z_iff]; intro _
      have hcast : ((3 * a + 3 * s + c - 3 * k : ℕ) : ℤ) =
          3 * (a : ℤ) + 3 * s + c - 3 * k := by omega
      rw [← hcast, show (((3 * a + 3 * s + c - 3 * k : ℕ) : ℤ) : ℚ) =
        ((3 * a + 3 * s + c - 3 * k : ℕ) : ℚ) from rfl, ceil_nat_div_two]; omega)]
  refine ite_eq_classical_ite (by rw [forall_nonneg_exp6Z_iff]; omega) fun _ ↦ ?_
  have hcast : ((3 * a + 3 * s + c - 3 * k : ℕ) : ℤ) =
      3 * (a : ℤ) + 3 * s + c - 3 * k := by omega
  have hceil : ⌈((3 * (a : ℤ) + 3 * s + c - 3 * k : ℤ) : ℚ) / 2⌉.toNat =
      (3 * a + 3 * s + c + 1 - 3 * k) / 2 := by
    rw [← hcast, show (((3 * a + 3 * s + c - 3 * k : ℕ) : ℤ) : ℚ) =
      ((3 * a + 3 * s + c - 3 * k : ℕ) : ℚ) from rfl, ceil_nat_div_two]; omega
  rw [hceil, show 6 * k - 3 * a - 2 * (2 * s) - c = 6 * k - 3 * a - 4 * s - c by omega,
    show 2 * s / 2 = s by omega]

/-- MacMahon $\Omega_{\ge}\Omega_{\mu=}$ representation for the $x^k$ coefficient of $H_{23}$. -/
theorem coeff_genSeriesFour23_eq_omegaGe_omegaEq (y₂ y₃ y₄ q t : R) (k : ℕ) :
    PowerSeries.coeff k (genSeriesFour23 y₂ y₃ y₄ q t) =
      ∑ a ∈ Finset.Iic k, ∑ s ∈ Finset.Iic k, ∑ c ∈ Finset.Iic (3 * k),
        ∑ p ∈ Finset.Iic k,
          omegaGe (omegaEq
            ((∑ i ∈ Finset.Icc (0 : ℤ) 2,
                laurentMonomial1 i (1 : AddMonoidAlgebra R (Fin 5 →₀ ℤ))) *
              laurentMonomial1 ((c : ℤ) - 3 * p)
                (laurentMonomial
                  (exp5Z ((k : ℤ) - a) (2 * k - a - 2 * s) (3 * k - a - 2 * s - c)
                    (2 * k - 2 * a - 2 * s - 1) (3 * k - 3 * a - 3 * s - c - 1))
                  (q ^ (6 * k - 3 * a - 4 * s - c) * t ^ (3 * a + 2 * s + p) *
                    y₂ ^ a * y₃ ^ (2 * s) * y₄ ^ c)))) := by
  rw [coeff_genSeriesFour23]
  refine (sum_filter_abc_even_eq_sum_Iic k
    (fun a b c ↦ 6 * a + 3 * b + 2 * c < 6 * k)
    (fun a b c ↦ q ^ (6 * k - 3 * a - 2 * b - c) * t ^ (3 * a + b + (c + 2) / 3) *
      y₂ ^ a * y₃ ^ b * y₄ ^ c)).trans
    (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [sum_Iic_omegaGe_omegaEq_three (c : ℤ) k _ _
      (by rw [forall_nonneg_exp5Z_iff, ceil_intCast_nat_div_three c]; intro _; omega),
    ceil_intCast_nat_div_three c]
  exact ite_eq_classical_ite (by rw [forall_nonneg_exp5Z_iff]; omega) (fun _ ↦ by
    rw [show 6 * k - 3 * a - 2 * (2 * s) - c = 6 * k - 3 * a - 4 * s - c by omega,
      show (((c + 2) / 3 : ℕ) : ℤ).toNat = (c + 2) / 3 by omega])

/-- MacMahon $\Omega_{\ge}$ representation for the $x^k$ coefficient of $H_{31}$. -/
theorem coeff_genSeriesFour31_eq_omegaGe (y₂ y₃ y₄ q t : R) (k : ℕ) :
    PowerSeries.coeff k (genSeriesFour31 y₂ y₃ y₄ q t) =
      ∑ a ∈ Finset.Iic k, ∑ s ∈ Finset.Iic k, ∑ c ∈ Finset.Iic (3 * k),
        omegaGe (laurentMonomial
          (exp5Z ((k : ℤ) - a) (2 * k - a - 2 * s - 1) (3 * k - a - 2 * s - c - 1)
            (2 * k - 2 * a - 2 * s - 2) (a + 3 * s + c - 3 * k + 2))
          (q ^ (6 * k - 3 * a - 4 * s - c - 2) * t ^ (4 * a + 4 * s + c + 3 - 2 * k) *
            y₂ ^ a * y₃ ^ (2 * s + 1) * y₄ ^ c)) := by
  rw [coeff_genSeriesFour31]
  refine (sum_filter_abc_odd_eq_sum_Iic k
    (fun a b c ↦ 6 * k ≤ 2 * a + 3 * b + 2 * c + 1)
    (fun a b c ↦ q ^ (6 * k - 3 * a - 2 * b - c) * t ^ (4 * a + 2 * b + c + 1 - 2 * k) *
      y₂ ^ a * y₃ ^ b * y₄ ^ c)).trans
    (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [omegaGe_laurentMonomial]
  exact ite_eq_classical_ite (by rw [forall_nonneg_exp5Z_iff]; omega) (fun _ ↦ by
    rw [show 6 * k - 3 * a - 2 * (2 * s + 1) - c = 6 * k - 3 * a - 4 * s - c - 2 by omega,
      show 4 * a + 2 * (2 * s + 1) + c + 1 - 2 * k = 4 * a + 4 * s + c + 3 - 2 * k by omega])

/-- MacMahon $\Omega_{\ge}\Omega_{\mu=}$ representation for the $x^k$ coefficient of $H_{32}$. -/
theorem coeff_genSeriesFour32_eq_omegaGe_omegaEq (y₂ y₃ y₄ q t : R) (k : ℕ) :
    PowerSeries.coeff k (genSeriesFour32 y₂ y₃ y₄ q t) =
      ∑ a ∈ Finset.Iic k, ∑ s ∈ Finset.Iic k, ∑ c ∈ Finset.Iic (3 * k),
        ∑ p ∈ Finset.Iic (2 * k),
          omegaGe (omegaEq
            ((∑ i ∈ Finset.Icc (0 : ℤ) 1,
                laurentMonomial1 i (1 : AddMonoidAlgebra R (Fin 6 →₀ ℤ))) *
              laurentMonomial1 ((3 * a + 3 * s + c - 3 * k + 2 : ℤ) - 2 * p)
                (laurentMonomial
                  (exp6Z ((k : ℤ) - a) (2 * k - a - 2 * s - 1) (3 * k - a - 2 * s - c - 1)
                    (2 * k - 2 * a - 2 * s - 2) (3 * a + 3 * s + c - 3 * k + 2)
                    (3 * k - a - 3 * s - c - 3))
                  (q ^ (6 * k - 3 * a - 4 * s - c - 2) * t ^ (2 * a + s + 1 + k + p) *
                    y₂ ^ a * y₃ ^ (2 * s + 1) * y₄ ^ c)))) := by
  rw [coeff_genSeriesFour32]
  refine (sum_filter_abc_odd_eq_sum_Iic k
    (fun a b c ↦ 6 * k ≤ 6 * a + 3 * b + 2 * c + 1 ∧ 2 * a + 3 * b + 2 * c + 1 < 6 * k)
    (fun a b c ↦ q ^ (6 * k - 3 * a - 2 * b - c) *
      t ^ (2 * a + (b + 1) / 2 + k + (3 * a + 3 * ((b + 1) / 2) + c - 3 * k) / 2) *
      y₂ ^ a * y₃ ^ b * y₄ ^ c)).trans
    (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [sum_Iic_omegaGe_omegaEq_two (3 * (a : ℤ) + 3 * s + c - 3 * k + 2) (2 * k) _ _
    (by
      rw [forall_nonneg_exp6Z_iff]; intro _
      have hcast : ((3 * a + 3 * s + c + 2 - 3 * k : ℕ) : ℤ) =
          3 * (a : ℤ) + 3 * s + c - 3 * k + 2 := by omega
      rw [← hcast, show (((3 * a + 3 * s + c + 2 - 3 * k : ℕ) : ℤ) : ℚ) =
        ((3 * a + 3 * s + c + 2 - 3 * k : ℕ) : ℚ) from rfl, ceil_nat_div_two]; omega)]
  refine ite_eq_classical_ite (by rw [forall_nonneg_exp6Z_iff]; omega) fun _ ↦ ?_
  have hcast : ((3 * a + 3 * s + c + 2 - 3 * k : ℕ) : ℤ) =
      3 * (a : ℤ) + 3 * s + c - 3 * k + 2 := by omega
  have hceil : ⌈((3 * (a : ℤ) + 3 * s + c - 3 * k + 2 : ℤ) : ℚ) / 2⌉.toNat =
      (3 * a + 3 * ((2 * s + 1 + 1) / 2) + c - 3 * k) / 2 := by
    rw [← hcast, show (((3 * a + 3 * s + c + 2 - 3 * k : ℕ) : ℤ) : ℚ) =
      ((3 * a + 3 * s + c + 2 - 3 * k : ℕ) : ℚ) from rfl, ceil_nat_div_two]; omega
  rw [hceil, show 6 * k - 3 * a - 2 * (2 * s + 1) - c = 6 * k - 3 * a - 4 * s - c - 2 by omega,
    show 2 * a + (2 * s + 1 + 1) / 2 + k = 2 * a + s + 1 + k by omega]

/-- MacMahon $\Omega_{\ge}\Omega_{\mu=}$ representation for the $x^k$ coefficient of $H_{33}$. -/
theorem coeff_genSeriesFour33_eq_omegaGe_omegaEq (y₂ y₃ y₄ q t : R) (k : ℕ) :
    PowerSeries.coeff k (genSeriesFour33 y₂ y₃ y₄ q t) =
      ∑ a ∈ Finset.Iic k, ∑ s ∈ Finset.Iic k, ∑ c ∈ Finset.Iic (3 * k),
        ∑ p ∈ Finset.Iic k,
          omegaGe (omegaEq
            ((∑ i ∈ Finset.Icc (0 : ℤ) 2,
                laurentMonomial1 i (1 : AddMonoidAlgebra R (Fin 5 →₀ ℤ))) *
              laurentMonomial1 (((c : ℤ) - 1) - 3 * p)
                (laurentMonomial
                  (exp5Z ((k : ℤ) - a) (2 * k - a - 2 * s - 1) (3 * k - a - 2 * s - c - 1)
                    (2 * k - 2 * a - 2 * s - 2) (3 * k - 3 * a - 3 * s - c - 3))
                  (q ^ (6 * k - 3 * a - 4 * s - c - 2) * t ^ (3 * a + 2 * s + 2 + p) *
                    y₂ ^ a * y₃ ^ (2 * s + 1) * y₄ ^ c)))) := by
  rw [coeff_genSeriesFour33]
  refine (sum_filter_abc_odd_eq_sum_Iic k
    (fun a b c ↦ 6 * a + 3 * b + 2 * c + 1 < 6 * k)
    (fun a b c ↦ q ^ (6 * k - 3 * a - 2 * b - c) * t ^ (3 * a + b + 1 + (c + 1) / 3) *
      y₂ ^ a * y₃ ^ b * y₄ ^ c)).trans
    (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [sum_Iic_omegaGe_omegaEq_three ((c : ℤ) - 1) k _ _
      (by rw [forall_nonneg_exp5Z_iff, ceil_nat_sub_one_div_three c]; intro _; omega),
    ceil_nat_sub_one_div_three c]
  exact ite_eq_classical_ite (by rw [forall_nonneg_exp5Z_iff]; omega) (fun _ ↦ by
    rw [show 6 * k - 3 * a - 2 * (2 * s + 1) - c = 6 * k - 3 * a - 4 * s - c - 2 by omega,
      show 3 * a + (2 * s + 1) + 1 + ((c + 1) / 3 : ℕ) =
        3 * a + 2 * s + 2 + (((c + 1) / 3 : ℕ) : ℤ).toNat by omega])

end MacMahonFour

end Papers.arxiv_2104_04338
