module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad El-Hindi, Therrar Kadri, "On The
   Generalized Multiplicative Euler Phi Function", arXiv:2111.13474,
   https://arxiv.org/abs/2111.13474. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_13474.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Totient Product Formulas and Iterated-Totient Inequalities

This module formalizes the rational product identity for Euler's totient function, the paper's
multi-factor totient product formulas (Lemma `\label{powerof2}`, Theorem `\label{pro}`, and the
six-term numerical example in Section 4 of `arXiv:2111.13474`), compiling counterexamples to the
two source discrepancies in those statements, and reusable totient / iterated-totient
inequalities used in
the classification of $\varphi^k(n) = \Phi^k(n)$ for $k = 2, 3$.

## Main declarations

- `gcdTotientRatio`: the rational ratio $\gcd(a, b) / \varphi(\gcd(a, b))$.
- `totient_mul_eq_mul_gcdTotientRatio`: $\varphi(ab) = \varphi(a)\varphi(b) \cdot
  \gcd(a, b)/\varphi(\gcd(a, b))$ in $\mathbb{Q}$ for $a, b > 0$.
- `totient_prod_two_pow`: repaired Lemma `\label{powerof2}` with `2 ^ (k + 1) ∣ i - 1` for
  $k \ge 1$, together with `powerof2_literal_filter_counterexample`.
- `totient_prod_blocks`, `totient_prod_two_pow_mul`: block form and repaired expanded form of
  Theorem `\label{pro}` for $r \ge 1, m \ge 1$, together with `pro_r_zero_counterexample`.
- `totient_example_six_terms`: $\varphi(5 \cdot 8 \cdot 9 \cdot 13 \cdot 18 \cdot 22) = 414720$.
- `totient_mul_le_right`, `totient_mul_prime_sub_one_le`, `totient_mul_ge_mul`,
  `totient_mul_gt_mul_of_one_lt_gcd`, `totient_mul_eq_mul_iff`, `totient_prod_ge_prod`,
  `totient_two_pow_mul_of_even`, `iterTotient_two_mul_le`,
  `iterTotient_three_mul_le_of_coprime`, `iterTotient_three_mul_lt_of_coprime_odd`:
  reusable totient and iterated-totient inequalities.

## Source correspondence

- `main.tex` (`arXiv:2111.13474`), Section 4 (`main.tex:478-657`):
  - Lemma `\label{powerof2}` (`main.tex:482-500`): `totient_prod_two_pow`,
    `powerof2_literal_filter_counterexample`.
  - Theorem `\label{pro}` (`main.tex:502-643`): `totient_prod_blocks`,
    `totient_prod_two_pow_mul`, `pro_r_zero_counterexample`.
  - Six-term example (`main.tex:645-657`): `totient_example_six_terms_factorization`,
    `totient_example_six_terms`.
-/

public section

namespace Papers.arxiv_2111_13474

open scoped BigOperators

section GcdTotientRatio

/-- The rational correction factor $\gcd(a, b) / \varphi(\gcd(a, b))$. -/
noncomputable def gcdTotientRatio (a b : ℕ) : ℚ :=
  (Nat.gcd a b : ℚ) / (Nat.totient (Nat.gcd a b) : ℚ)

/-- Definitional equation for `gcdTotientRatio`. -/
theorem gcdTotientRatio_def (a b : ℕ) :
    gcdTotientRatio a b = (Nat.gcd a b : ℚ) / (Nat.totient (Nat.gcd a b) : ℚ) := by rfl

/-- When at least one of `a, b` is positive, `1 ≤ gcdTotientRatio a b`. -/
theorem one_le_gcdTotientRatio {a b : ℕ} (h : 0 < a ∨ 0 < b) : 1 ≤ gcdTotientRatio a b := by
  have hd : 0 < Nat.gcd a b := by
    rcases h with ha | hb
    · exact Nat.gcd_pos_of_pos_left b ha
    · exact Nat.gcd_pos_of_pos_right a hb
  have hφpos : (0 : ℚ) < (Nat.totient (Nat.gcd a b) : ℚ) := by
    exact_mod_cast Nat.totient_pos.mpr hd
  have hle : (Nat.totient (Nat.gcd a b) : ℚ) ≤ (Nat.gcd a b : ℚ) := by
    exact_mod_cast Nat.totient_le (Nat.gcd a b)
  rw [gcdTotientRatio_def]
  exact (le_div_iff₀ hφpos).mpr (by simpa using hle)

/-- Symmetry of `gcdTotientRatio`. -/
theorem gcdTotientRatio_comm (a b : ℕ) : gcdTotientRatio a b = gcdTotientRatio b a := by
  simp only [gcdTotientRatio_def, Nat.gcd_comm]

/-- `gcdTotientRatio 1 b = 1` for every `b : ℕ`. -/
@[simp]
theorem gcdTotientRatio_one_left (b : ℕ) : gcdTotientRatio 1 b = 1 := by
  simp [gcdTotientRatio_def]

/-- `gcdTotientRatio a 1 = 1` for every `a : ℕ`. -/
@[simp]
theorem gcdTotientRatio_one_right (a : ℕ) : gcdTotientRatio a 1 = 1 := by
  simp [gcdTotientRatio_def]

/-- Fundamental rational two-factor totient identity:
$\varphi(a b) = \varphi(a) \varphi(b) \cdot \gcd(a, b) / \varphi(\gcd(a, b))$ for $a, b > 0$. -/
theorem totient_mul_eq_mul_gcdTotientRatio {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (Nat.totient (a * b) : ℚ) =
      (Nat.totient a : ℚ) * (Nat.totient b : ℚ) * gcdTotientRatio a b := by
  have hφa : (Nat.totient a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr ha).ne'
  have hφb : (Nat.totient b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hb).ne'
  have hφab : (Nat.totient a : ℚ) * (Nat.totient b : ℚ) ≠ 0 := mul_ne_zero hφa hφb
  have hd : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hφd : (Nat.totient (Nat.gcd a b) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd).ne'
  have hnat : (Nat.totient (Nat.gcd a b) : ℚ) * (Nat.totient (a * b) : ℚ) =
      (Nat.totient a : ℚ) * (Nat.totient b : ℚ) * (Nat.gcd a b : ℚ) := by
    exact_mod_cast Nat.totient_gcd_mul_totient_mul a b
  have hdiv : (Nat.totient (a * b) : ℚ) / ((Nat.totient a : ℚ) * (Nat.totient b : ℚ)) =
      gcdTotientRatio a b := by
    rw [gcdTotientRatio_def, div_eq_div_iff hφab hφd]
    linarith
  have hres := (div_eq_iff hφab).mp hdiv
  rw [mul_comm (gcdTotientRatio a b)] at hres
  exact hres

/-- For positive `a, b`, `gcdTotientRatio a b = 1` if and only if `a` and `b` are coprime. -/
theorem gcdTotientRatio_eq_one_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    gcdTotientRatio a b = 1 ↔ Nat.Coprime a b := by
  have hφa : 0 < Nat.totient a := Nat.totient_pos.mpr ha
  have hφb : 0 < Nat.totient b := Nat.totient_pos.mpr hb
  have hφab_pos : 0 < Nat.totient a * Nat.totient b := Nat.mul_pos hφa hφb
  have hφab : (Nat.totient a : ℚ) * (Nat.totient b : ℚ) ≠ 0 := by
    exact_mod_cast hφab_pos.ne'
  rw [← mul_right_inj' hφab, mul_one, ← totient_mul_eq_mul_gcdTotientRatio ha hb,
    ← Nat.cast_mul, Nat.cast_inj]
  constructor
  · intro heq
    by_contra hnot
    have hd : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
    have hgt : 1 < Nat.gcd a b := lt_of_le_of_ne hd (Ne.symm hnot)
    have hlt : Nat.totient (Nat.gcd a b) * (Nat.totient a * Nat.totient b) <
        Nat.gcd a b * (Nat.totient a * Nat.totient b) :=
      Nat.mul_lt_mul_of_pos_right (Nat.totient_lt _ hgt) hφab_pos
    rw [mul_comm (Nat.gcd a b) _, ← Nat.totient_gcd_mul_totient_mul a b, heq] at hlt
    exact lt_irrefl _ hlt
  · intro hcop
    exact Nat.totient_mul hcop

end GcdTotientRatio

section ProductFormulas

private lemma prod_Icc_add_shift {M : Type*} [CommMonoid M] (a b s : ℕ) (f : ℕ → M) :
    ∏ i ∈ Finset.Icc (a + s) (b + s), f i = ∏ i ∈ Finset.Icc a b, f (i + s) :=
  Finset.prod_nbij' (· - s) (· + s)
    (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
    (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
    (fun i hi ↦ by simp only [Finset.mem_Icc] at hi; omega)
    (fun i _ ↦ by omega)
    (fun i hi ↦ by simp only [Finset.mem_Icc] at hi; congr 1; omega)

private lemma prod_Icc_one_add {M : Type*} [CommMonoid M] (A B : ℕ) (f : ℕ → M) :
    ∏ i ∈ Finset.Icc 1 (A + B), f i =
      (∏ i ∈ Finset.Icc 1 A, f i) * ∏ i ∈ Finset.Icc 1 B, f (i + A) := by
  have hunion : Finset.Icc 1 (A + B) = Finset.Icc 1 A ∪ Finset.Icc (1 + A) (B + A) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Icc (1 + A) (B + A)) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hunion, Finset.prod_union hdisj, prod_Icc_add_shift]

private lemma prod_filter_Ioo_double {M : Type*} [CommMonoid M] (N : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (hPN : ¬ P N) (f : ℕ → M) :
    ∏ i ∈ (Finset.Ioo 0 (2 * N)).filter P, f i =
      (∏ i ∈ (Finset.Ioo 0 N).filter P, f i) *
        ∏ i ∈ (Finset.Ioo 0 N).filter (fun i ↦ P (i + N)), f (i + N) := by
  have hunion : (Finset.Ioo 0 (2 * N)).filter P =
      (Finset.Ioo 0 N).filter P ∪ (Finset.Ioo N (2 * N)).filter P := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨h0, h2⟩, hx⟩
      rcases lt_trichotomy x N with hlt | rfl | hgt
      · exact Or.inl ⟨⟨h0, hlt⟩, hx⟩
      · exact absurd hx hPN
      · exact Or.inr ⟨⟨hgt, h2⟩, hx⟩
    · rintro (⟨⟨h0, hlt⟩, hx⟩ | ⟨⟨hgt, h2⟩, hx⟩)
      · exact ⟨⟨h0, by omega⟩, hx⟩
      · exact ⟨⟨by omega, h2⟩, hx⟩
  have hdisj : Disjoint ((Finset.Ioo 0 N).filter P) ((Finset.Ioo N (2 * N)).filter P) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ioo] at h1 h2; omega
  rw [hunion, Finset.prod_union hdisj]
  congr 1
  refine Finset.prod_nbij' (· - N) (· + N) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, by rw [Nat.sub_add_cancel (by omega)]; exact hi.2⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, hi.2⟩
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_Ioo] at hi; omega
  · intro i _; omega
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_Ioo] at hi; congr 1; omega

private lemma prod_filter_Ioo_shift {M : Type*} [CommMonoid M] (N t : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (f : ℕ → M) :
    ∏ i ∈ (Finset.Ioo (t * N) ((1 + t) * N)).filter P, f i =
      ∏ i ∈ (Finset.Ioo 0 N).filter (fun i ↦ P (i + t * N)), f (i + t * N) := by
  refine Finset.prod_nbij' (· - t * N) (· + t * N) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hi ⊢
    have hmul : (1 + t) * N = N + t * N := by ring
    exact ⟨⟨by omega, by omega⟩, by rw [Nat.sub_add_cancel (by omega)]; exact hi.2⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hi ⊢
    have hmul : (1 + t) * N = N + t * N := by ring
    exact ⟨⟨by omega, by omega⟩, hi.2⟩
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_Ioo] at hi; omega
  · intro i _; omega
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_Ioo] at hi; congr 1; omega

/-- Repaired Lemma (`\label{powerof2}`, `main.tex:482-500`): for $r \ge 1$ and positive values
$a_1, \ldots, a_{2^r}$, $\varphi(\prod_{i=1}^{2^r} a_i)$ decomposes into pairwise blocks and
dyadic-level `gcdTotientRatio` corrections with `2 ^ (k + 1) ∣ i - 1` for $k \ge 1$. -/
theorem totient_prod_two_pow (r : ℕ) (hr : 1 ≤ r) (a : ℕ → ℕ)
    (ha : ∀ i ∈ Finset.Icc 1 (2 ^ r), 0 < a i) :
    (Nat.totient (∏ i ∈ Finset.Icc 1 (2 ^ r), a i) : ℚ) =
      (∏ i ∈ (Finset.Ioo 0 (2 ^ r)).filter (fun i ↦ 2 ∣ i + 1),
        (Nat.totient (a i) : ℚ) * (Nat.totient (a (i + 1)) : ℚ) *
          gcdTotientRatio (a i) (a (i + 1))) *
      ∏ k ∈ Finset.Icc 1 (r - 1),
        ∏ i ∈ (Finset.Ioo 0 (2 ^ r)).filter (fun i ↦ 2 ^ (k + 1) ∣ i - 1),
          gcdTotientRatio
            (∏ j ∈ Finset.range (2 ^ k), a (i + j))
            (∏ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), a (i + j)) := by
  classical
  induction r, hr using Nat.le_induction generalizing a with
  | base =>
      have hIcc : Finset.Icc 1 (2 ^ 1) = {1, 2} := by decide
      have hfil : (Finset.Ioo 0 (2 ^ 1)).filter (fun i ↦ 2 ∣ i + 1) = {1} := by decide
      have hmt : Finset.Icc 1 (1 - 1) = ∅ := by decide
      rw [hIcc, hfil, hmt, Finset.prod_empty, mul_one, Finset.prod_singleton]
      rw [Finset.prod_pair (by decide)]
      exact totient_mul_eq_mul_gcdTotientRatio
        (ha 1 (by simp)) (ha 2 (by simp))
  | succ r hr ih =>
      set N := 2 ^ r
      have hN_even : 2 ∣ N := dvd_pow_self 2 (by omega : r ≠ 0)
      have h2N : 2 ^ (r + 1) = N + N := by simp [N, pow_succ', two_mul]
      have h2N_mul : 2 ^ (r + 1) = 2 * N := by simp [N, pow_succ']
      let b : ℕ → ℕ := fun i ↦ a (i + N)
      have ha_left : ∀ i ∈ Finset.Icc 1 N, 0 < a i := fun i hi ↦
        ha i (Finset.Icc_subset_Icc_right (by omega) hi)
      have hb_right : ∀ i ∈ Finset.Icc 1 N, 0 < b i := by
        intro i hi
        simp only [Finset.mem_Icc] at hi
        exact ha (i + N) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hpos_left : 0 < ∏ i ∈ Finset.Icc 1 N, a i :=
        Finset.prod_pos ha_left
      have hpos_right : 0 < ∏ i ∈ Finset.Icc 1 N, b i :=
        Finset.prod_pos hb_right
      have hsplit_prod : ∏ i ∈ Finset.Icc 1 (2 ^ (r + 1)), a i =
          (∏ i ∈ Finset.Icc 1 N, a i) * ∏ i ∈ Finset.Icc 1 N, b i := by
        rw [h2N, prod_Icc_one_add]
      rw [hsplit_prod, totient_mul_eq_mul_gcdTotientRatio hpos_left hpos_right]
      rw [ih a ha_left, ih b hb_right]
      -- First block: `2 ∣ i + 1`
      have hnot_even : ¬ (2 ∣ N + 1) := by
        rcases hN_even with ⟨t, ht⟩
        omega
      have hpart1 :
          ∏ i ∈ (Finset.Ioo 0 (2 ^ (r + 1))).filter (fun i ↦ 2 ∣ i + 1),
            (Nat.totient (a i) : ℚ) * (Nat.totient (a (i + 1)) : ℚ) *
              gcdTotientRatio (a i) (a (i + 1)) =
          (∏ i ∈ (Finset.Ioo 0 N).filter (fun i ↦ 2 ∣ i + 1),
            (Nat.totient (a i) : ℚ) * (Nat.totient (a (i + 1)) : ℚ) *
              gcdTotientRatio (a i) (a (i + 1))) *
          ∏ i ∈ (Finset.Ioo 0 N).filter (fun i ↦ 2 ∣ i + 1),
            (Nat.totient (b i) : ℚ) * (Nat.totient (b (i + 1)) : ℚ) *
              gcdTotientRatio (b i) (b (i + 1)) := by
        rw [h2N_mul, prod_filter_Ioo_double N (fun i ↦ 2 ∣ i + 1) hnot_even]
        congr 1
        refine Finset.prod_congr ?_ ?_
        · ext i
          simp only [Finset.mem_filter, Finset.mem_Ioo]
          refine and_congr_right fun _ ↦ ?_
          rw [show i + N + 1 = (i + 1) + N by omega]
          exact Nat.dvd_add_self_right.mpr hN_even |> fun h ↦ by
            constructor <;> intro hd
            · exact (Nat.dvd_add_left hN_even).mp hd
            · exact Nat.dvd_add hd hN_even
        · intro i _
          simp only [b, add_assoc, add_comm 1 N]
      -- Second block: split `k ∈ Icc 1 r` into `Icc 1 (r - 1)` and `{r}`
      have hIcc_k : Finset.Icc 1 ((r + 1) - 1) = insert r (Finset.Icc 1 (r - 1)) := by
        ext k
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hr_not_mem : r ∉ Finset.Icc 1 (r - 1) := by
        simp only [Finset.mem_Icc]
        omega
      have hpart2_k : ∀ k ∈ Finset.Icc 1 (r - 1),
          ∏ i ∈ (Finset.Ioo 0 (2 ^ (r + 1))).filter (fun i ↦ 2 ^ (k + 1) ∣ i - 1),
            gcdTotientRatio
              (∏ j ∈ Finset.range (2 ^ k), a (i + j))
              (∏ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), a (i + j)) =
          (∏ i ∈ (Finset.Ioo 0 N).filter (fun i ↦ 2 ^ (k + 1) ∣ i - 1),
            gcdTotientRatio
              (∏ j ∈ Finset.range (2 ^ k), a (i + j))
              (∏ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), a (i + j))) *
          ∏ i ∈ (Finset.Ioo 0 N).filter (fun i ↦ 2 ^ (k + 1) ∣ i - 1),
            gcdTotientRatio
              (∏ j ∈ Finset.range (2 ^ k), b (i + j))
              (∏ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), b (i + j)) := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        have hd_dvd_N : 2 ^ (k + 1) ∣ N := Nat.pow_dvd_pow 2 (by omega)
        have hnot_sub : ¬ (2 ^ (k + 1) ∣ N - 1) := by
          intro h
          have hN_pos : 0 < N := pow_pos (by decide) r
          have h2d : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
          have h2sub : 2 ∣ N - 1 := dvd_trans h2d h
          rcases hN_even with ⟨t, ht⟩
          omega
        rw [h2N_mul, prod_filter_Ioo_double N (fun i ↦ 2 ^ (k + 1) ∣ i - 1) hnot_sub]
        congr 1
        refine Finset.prod_congr ?_ ?_
        · ext i
          simp only [Finset.mem_filter, Finset.mem_Ioo]
          refine and_congr_right fun hi ↦ ?_
          rw [show i + N - 1 = (i - 1) + N by omega]
          exact ⟨fun h ↦ (Nat.dvd_add_left hd_dvd_N).mp h,
            fun h ↦ Nat.dvd_add h hd_dvd_N⟩
        · intro i _
          congr 1 <;> refine Finset.prod_congr rfl fun j _ ↦ ?_
          · simp [b, add_assoc, add_comm j N]
          · simp [b, add_assoc, add_comm j N]
      have hfil_top :
          (Finset.Ioo 0 (2 ^ (r + 1))).filter (fun i ↦ 2 ^ (r + 1) ∣ i - 1) = {1} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h0, hlt⟩, hd⟩
          by_contra hne
          have hpos : 0 < i - 1 := by omega
          have hle := Nat.le_of_dvd hpos hd
          omega
        · rintro rfl
          have hgt : 1 < 2 ^ (r + 1) := by
            calc
              1 < 2 ^ 2 := by decide
              _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          exact ⟨⟨by decide, hgt⟩, by simp⟩
      have htop_left : ∏ j ∈ Finset.range N, a (1 + j) = ∏ i ∈ Finset.Icc 1 N, a i := by
        refine Finset.prod_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
        · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
        · intro j _; omega
        · intro i hi; simp only [Finset.mem_Icc] at hi; omega
        · intro j _; congr 1; omega
      have htop_right :
          ∏ j ∈ Finset.Ico N (2 ^ (r + 1)), a (1 + j) = ∏ i ∈ Finset.Icc 1 N, b i := by
        refine Finset.prod_nbij' (fun j ↦ j + 1 - N) (fun i ↦ i + N - 1) ?_ ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega
        · intro i hi; simp only [Finset.mem_Ico, Finset.mem_Icc] at hi ⊢; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj; omega
        · intro i hi; simp only [Finset.mem_Icc] at hi; omega
        · intro j hj
          simp only [Finset.mem_Ico] at hj
          simp only [b]
          congr 1
          omega
      have hpart2 :
          ∏ k ∈ Finset.Icc 1 ((r + 1) - 1),
            ∏ i ∈ (Finset.Ioo 0 (2 ^ (r + 1))).filter (fun i ↦ 2 ^ (k + 1) ∣ i - 1),
              gcdTotientRatio
                (∏ j ∈ Finset.range (2 ^ k), a (i + j))
                (∏ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), a (i + j)) =
          gcdTotientRatio (∏ i ∈ Finset.Icc 1 N, a i) (∏ i ∈ Finset.Icc 1 N, b i) *
          ((∏ k ∈ Finset.Icc 1 (r - 1),
              ∏ i ∈ (Finset.Ioo 0 N).filter (fun i ↦ 2 ^ (k + 1) ∣ i - 1),
                gcdTotientRatio
                  (∏ j ∈ Finset.range (2 ^ k), a (i + j))
                  (∏ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), a (i + j))) *
            ∏ k ∈ Finset.Icc 1 (r - 1),
              ∏ i ∈ (Finset.Ioo 0 N).filter (fun i ↦ 2 ^ (k + 1) ∣ i - 1),
                gcdTotientRatio
                  (∏ j ∈ Finset.range (2 ^ k), b (i + j))
                  (∏ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), b (i + j))) := by
        rw [hIcc_k, Finset.prod_insert hr_not_mem]
        congr 1
        · rw [hfil_top, Finset.prod_singleton, htop_left, htop_right]
        · rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl hpart2_k
      rw [hpart1, hpart2]
      ring

/-- Erratum counterexample for Lemma `\label{powerof2}` (`main.tex:482-496`): with the literal
filter `2 ^ (k + 1) ∣ i + 1` at $r = 2, k = 1$, the filter on `Ioo 0 4` is `{3}`, which
accesses out-of-range indices $5, 6 > 4$ and yields a strict inequality for
`a i = if i ≤ 4 then 2 else 1` (`8 ≠ 4`). -/
theorem powerof2_literal_filter_counterexample :
    (Finset.Ioo 0 (2 ^ 2)).filter (fun i ↦ 2 ^ (1 + 1) ∣ i + 1) = {3} ∧
    ¬ ∀ (r : ℕ), 1 ≤ r → ∀ (a : ℕ → ℕ), (∀ i ∈ Finset.Icc 1 (2 ^ r), 0 < a i) →
      (Nat.totient (∏ i ∈ Finset.Icc 1 (2 ^ r), a i) : ℚ) =
        (∏ i ∈ (Finset.Ioo 0 (2 ^ r)).filter (fun i ↦ 2 ∣ i + 1),
          (Nat.totient (a i) : ℚ) * (Nat.totient (a (i + 1)) : ℚ) *
            gcdTotientRatio (a i) (a (i + 1))) *
        ∏ k ∈ Finset.Icc 1 (r - 1),
          ∏ i ∈ (Finset.Ioo 0 (2 ^ r)).filter (fun i ↦ 2 ^ (k + 1) ∣ i + 1),
            gcdTotientRatio
              (∏ j ∈ Finset.range (2 ^ k), a (i + j))
              (∏ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), a (i + j)) := by
  refine ⟨by decide, fun h ↦ ?_⟩
  let a : ℕ → ℕ := fun i ↦ if i ≤ 4 then 2 else 1
  have ha : ∀ i ∈ Finset.Icc 1 (2 ^ 2), 0 < a i := fun i _ ↦ by
    dsimp [a]
    split_ifs <;> omega
  have heq := h 2 (by decide) a ha
  have hL : (Nat.totient (∏ i ∈ Finset.Icc 1 (2 ^ 2), a i) : ℚ) = 8 := by
    have hprod : ∏ i ∈ Finset.Icc 1 (2 ^ 2), a i = 16 := by decide
    rw [hprod]
    norm_num [show Nat.totient 16 = 8 by decide]
  have h1 : (Finset.Ioo 0 (2 ^ 2)).filter (fun i ↦ 2 ∣ i + 1) = {1, 3} := by decide
  have h2 : Finset.Icc 1 (2 - 1) = {1} := by decide
  have h3 : (Finset.Ioo 0 (2 ^ 2)).filter (fun i ↦ 2 ^ (1 + 1) ∣ i + 1) = {3} := by decide
  rw [hL, h1, h2, Finset.prod_singleton, h3, Finset.prod_singleton,
    Finset.prod_pair (by decide)] at heq
  simp only [gcdTotientRatio_def] at heq
  have ha1 : a 1 = 2 := rfl
  have ha2 : a 2 = 2 := rfl
  have ha3 : a 3 = 2 := rfl
  have ha4 : a 4 = 2 := rfl
  have hp1 : ∏ j ∈ Finset.range (2 ^ 1), a (3 + j) = 4 := by decide
  have hp2 : ∏ j ∈ Finset.Ico (2 ^ 1) (2 ^ (1 + 1)), a (3 + j) = 1 := by decide
  rw [ha1, ha2, ha3, ha4, hp1, hp2] at heq
  norm_num [show Nat.totient 2 = 1 by decide] at heq

/-- General block form of Theorem `\label{pro}` (`main.tex:526-624`), valid for all $r \ge 0$
and $m \ge 1$. -/
theorem totient_prod_blocks (r m : ℕ) (hm : 1 ≤ m) (a : ℕ → ℕ)
    (ha : ∀ i ∈ Finset.Icc 1 (2 ^ r * m), 0 < a i) :
    (Nat.totient (∏ i ∈ Finset.Icc 1 (2 ^ r * m), a i) : ℚ) =
      ∏ t ∈ Finset.range m,
        ((Nat.totient (∏ i ∈ Finset.Icc 1 (2 ^ r), a (i + t * 2 ^ r)) : ℚ) *
          gcdTotientRatio
            (∏ i ∈ Finset.Icc 1 (2 ^ r), a (i + t * 2 ^ r))
            (∏ i ∈ Finset.Icc (2 ^ r + 1) (2 ^ r * (m - t)), a (i + t * 2 ^ r))) := by
  induction m, hm using Nat.le_induction generalizing a with
  | base =>
      simp only [mul_one, Finset.range_one, Finset.prod_singleton, zero_mul, add_zero, tsub_zero]
      have hmt : Finset.Icc (2 ^ r + 1) (2 ^ r) = ∅ := by
        ext i
        simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [hmt, Finset.prod_empty, gcdTotientRatio_def, Nat.gcd_one_right, Nat.totient_one]
      norm_num
  | succ m hm ih =>
      set N := 2 ^ r
      let b : ℕ → ℕ := fun i ↦ a (i + N)
      have ha_left : ∀ i ∈ Finset.Icc 1 N, 0 < a i := fun i hi ↦
        ha i (Finset.Icc_subset_Icc_right (Nat.le_mul_of_pos_right N (by omega)) hi)
      have hb_right : ∀ i ∈ Finset.Icc 1 (N * m), 0 < b i := by
        intro i hi
        simp only [Finset.mem_Icc] at hi
        have hbd : i + N ≤ N * (m + 1) := by
          calc
            i + N ≤ N * m + N := Nat.add_le_add_right hi.2 N
            _ = N * (m + 1) := by ring
        exact ha (i + N) (Finset.mem_Icc.mpr ⟨Nat.le_add_right_of_le hi.1, hbd⟩)
      have hsplit : ∏ i ∈ Finset.Icc 1 (N * (m + 1)), a i =
          (∏ i ∈ Finset.Icc 1 N, a i) * ∏ i ∈ Finset.Icc 1 (N * m), b i := by
        rw [show N * (m + 1) = N + N * m by ring]
        exact prod_Icc_one_add N (N * m) a
      have htail :
          ∏ i ∈ Finset.Icc (N + 1) (N * (m + 1)), a (i + 0 * N) =
            ∏ i ∈ Finset.Icc 1 (N * m), b i := by
        simp only [zero_mul, add_zero]
        rw [show N * (m + 1) = N * m + N by ring, show N + 1 = 1 + N by ring]
        exact prod_Icc_add_shift 1 (N * m) N a
      have hposL : 0 < ∏ i ∈ Finset.Icc 1 N, a i := Finset.prod_pos ha_left
      have hposR : 0 < ∏ i ∈ Finset.Icc 1 (N * m), b i := Finset.prod_pos hb_right
      rw [hsplit, totient_mul_eq_mul_gcdTotientRatio hposL hposR, ih b hb_right]
      rw [Finset.prod_range_succ']
      have hzero :
          (Nat.totient (∏ i ∈ Finset.Icc 1 N, a (i + 0 * N)) : ℚ) *
            gcdTotientRatio
              (∏ i ∈ Finset.Icc 1 N, a (i + 0 * N))
              (∏ i ∈ Finset.Icc (N + 1) (N * (m + 1 - 0)), a (i + 0 * N)) =
          (Nat.totient (∏ i ∈ Finset.Icc 1 N, a i) : ℚ) *
            gcdTotientRatio (∏ i ∈ Finset.Icc 1 N, a i) (∏ i ∈ Finset.Icc 1 (N * m), b i) := by
        simp only [zero_mul, add_zero, tsub_zero]
        congr 2
        simpa only [zero_mul, add_zero] using htail
      have hshift :
          ∏ t ∈ Finset.range m,
            ((Nat.totient (∏ i ∈ Finset.Icc 1 N, a (i + (t + 1) * N)) : ℚ) *
              gcdTotientRatio
                (∏ i ∈ Finset.Icc 1 N, a (i + (t + 1) * N))
                (∏ i ∈ Finset.Icc (N + 1) (N * (m + 1 - (t + 1))), a (i + (t + 1) * N))) =
          ∏ t ∈ Finset.range m,
            ((Nat.totient (∏ i ∈ Finset.Icc 1 N, b (i + t * N)) : ℚ) *
              gcdTotientRatio
                (∏ i ∈ Finset.Icc 1 N, b (i + t * N))
                (∏ i ∈ Finset.Icc (N + 1) (N * (m - t)), b (i + t * N))) := by
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        have hsub : m + 1 - (t + 1) = m - t := by omega
        have hidx : ∀ i : ℕ, a (i + (t + 1) * N) = b (i + t * N) := fun i ↦ by
          simp only [b]
          congr 1
          ring
        simp only [hsub, hidx]
      rw [hzero, hshift]
      ring

/-- Repaired full expanded form of Theorem `\label{pro}` (`main.tex:502-643`): for $r \ge 1$
and $m \ge 1$, substituting `totient_prod_two_pow` into each block of `totient_prod_blocks`
with the repaired filter `2 ^ (k + 1) ∣ i - 1` for $k \ge 1$. -/
theorem totient_prod_two_pow_mul (r m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m) (a : ℕ → ℕ)
    (ha : ∀ i ∈ Finset.Icc 1 (2 ^ r * m), 0 < a i) :
    (Nat.totient (∏ i ∈ Finset.Icc 1 (2 ^ r * m), a i) : ℚ) =
      ∏ t ∈ Finset.range m,
        ((∏ i ∈ (Finset.Ioo (t * 2 ^ r) ((1 + t) * 2 ^ r)).filter (fun i ↦ 2 ∣ i + 1),
          (Nat.totient (a i) : ℚ) * (Nat.totient (a (i + 1)) : ℚ) *
            gcdTotientRatio (a i) (a (i + 1))) *
        (∏ k ∈ Finset.Icc 1 (r - 1),
          ∏ i ∈ (Finset.Ioo (t * 2 ^ r) ((1 + t) * 2 ^ r)).filter
              (fun i ↦ 2 ^ (k + 1) ∣ i - 1),
            gcdTotientRatio
              (∏ j ∈ Finset.range (2 ^ k), a (i + j))
              (∏ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), a (i + j))) *
        gcdTotientRatio
          (∏ i ∈ Finset.Icc 1 (2 ^ r), a (i + t * 2 ^ r))
          (∏ i ∈ Finset.Icc (2 ^ r + 1) (2 ^ r * (m - t)), a (i + t * 2 ^ r))) := by
  classical
  rw [totient_prod_blocks r m hm a ha]
  refine Finset.prod_congr rfl fun t ht ↦ ?_
  simp only [Finset.mem_range] at ht
  set N := 2 ^ r
  have hN_even : 2 ∣ N := dvd_pow_self 2 (by omega : r ≠ 0)
  let b : ℕ → ℕ := fun i ↦ a (i + t * N)
  have hb : ∀ i ∈ Finset.Icc 1 N, 0 < b i := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    refine ha (i + t * N) (Finset.mem_Icc.mpr ⟨by omega, ?_⟩)
    calc
      i + t * N ≤ N + t * N := by omega
      _ = N * (t + 1) := by ring
      _ ≤ N * m := Nat.mul_le_mul_left N (by omega)
  rw [totient_prod_two_pow r hr b hb]
  congr 1
  congr 1
  · rw [prod_filter_Ioo_shift N t (fun i ↦ 2 ∣ i + 1)]
    refine Finset.prod_congr ?_ ?_
    · ext i
      simp only [Finset.mem_filter, Finset.mem_Ioo]
      refine and_congr_right fun _ ↦ ?_
      rw [show i + t * N + 1 = (i + 1) + t * N by omega]
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hN_even t)).symm
    · intro i _
      simp only [b, add_assoc, add_comm 1 (t * N)]
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    rw [prod_filter_Ioo_shift N t (fun i ↦ 2 ^ (k + 1) ∣ i - 1)]
    refine Finset.prod_congr ?_ ?_
    · ext i
      simp only [Finset.mem_filter, Finset.mem_Ioo]
      refine and_congr_right fun hi ↦ ?_
      rw [show i + t * N - 1 = (i - 1) + t * N by omega]
      exact (Nat.dvd_add_left
        (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (show k + 1 ≤ r by omega)) t)).symm
    · intro i _
      congr 1 <;> refine Finset.prod_congr rfl fun j _ ↦ ?_
      · simp [b, add_assoc, add_comm j (t * N)]
      · simp [b, add_assoc, add_comm j (t * N)]

/-- Erratum counterexample for `r = 0` in Theorem `\label{pro}` (`main.tex:502-524`): for
$r = 0$, $m = 3$ (odd and $\ne 1$), and $a = (2, 3, 5)$, every block interval
`Ioo (t * 2 ^ 0) ((1 + t) * 2 ^ 0)` is empty so the literal RHS evaluates to `1`, whereas
`φ(2 * 3 * 5) = 8 ≠ 1`. -/
theorem pro_r_zero_counterexample :
    (∀ t : ℕ, Finset.Ioo (t * 2 ^ 0) ((1 + t) * 2 ^ 0) = ∅) ∧
    ¬ ∀ (r m : ℕ), Odd m → m ≠ 1 → ∀ (a : ℕ → ℕ),
      (∀ i ∈ Finset.Icc 1 (2 ^ r * m), 0 < a i) →
      (Nat.totient (∏ i ∈ Finset.Icc 1 (2 ^ r * m), a i) : ℚ) =
        ∏ t ∈ Finset.range m,
          ((∏ i ∈ (Finset.Ioo (t * 2 ^ r) ((1 + t) * 2 ^ r)).filter (fun i ↦ 2 ∣ i + 1),
            (Nat.totient (a i) : ℚ) * (Nat.totient (a (i + 1)) : ℚ) *
              gcdTotientRatio (a i) (a (i + 1))) *
          (∏ k ∈ Finset.Icc 1 (r - 1),
            ∏ i ∈ (Finset.Ioo (t * 2 ^ r) ((1 + t) * 2 ^ r)).filter
                (fun i ↦ 2 ^ (k + 1) ∣ i - 1),
              gcdTotientRatio
                (∏ j ∈ Finset.range (2 ^ k), a (i + j))
                (∏ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), a (i + j))) *
          gcdTotientRatio
            (∏ i ∈ Finset.Icc 1 (2 ^ r), a (i + t * 2 ^ r))
            (∏ i ∈ Finset.Icc (2 ^ r + 1) (2 ^ r * (m - t)), a (i + t * 2 ^ r))) := by
  have hempty : ∀ t : ℕ, Finset.Ioo (t * 2 ^ 0) ((1 + t) * 2 ^ 0) = ∅ := by
    intro t
    ext x
    simp only [pow_zero, mul_one, Finset.mem_Ioo, Finset.notMem_empty, iff_false]
    omega
  refine ⟨hempty, fun h ↦ ?_⟩
  let a : ℕ → ℕ := fun i ↦ match i with | 1 => 2 | 2 => 3 | 3 => 5 | _ => 1
  have ha : ∀ i ∈ Finset.Icc 1 (2 ^ 0 * 3), 0 < a i := by
    intro i hi
    simp only [pow_zero, one_mul, Finset.mem_Icc] at hi
    rcases hi with ⟨h1, h3⟩
    interval_cases i <;> decide
  have heq := h 0 3 (by decide) (by decide) a ha
  have hL : (Nat.totient (∏ i ∈ Finset.Icc 1 (2 ^ 0 * 3), a i) : ℚ) = 8 := by
    have hprod : ∏ i ∈ Finset.Icc 1 (2 ^ 0 * 3), a i = 30 := by decide
    rw [hprod]
    norm_num [show Nat.totient 30 = 8 by decide]
  have hR : ∀ t ∈ Finset.range 3,
      (∏ i ∈ (Finset.Ioo (t * 2 ^ 0) ((1 + t) * 2 ^ 0)).filter (fun i ↦ 2 ∣ i + 1),
        (Nat.totient (a i) : ℚ) * (Nat.totient (a (i + 1)) : ℚ) *
          gcdTotientRatio (a i) (a (i + 1))) *
      (∏ k ∈ Finset.Icc 1 (0 - 1),
        ∏ i ∈ (Finset.Ioo (t * 2 ^ 0) ((1 + t) * 2 ^ 0)).filter
            (fun i ↦ 2 ^ (k + 1) ∣ i - 1),
          gcdTotientRatio
            (∏ j ∈ Finset.range (2 ^ k), a (i + j))
            (∏ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), a (i + j))) *
      gcdTotientRatio
        (∏ i ∈ Finset.Icc 1 (2 ^ 0), a (i + t * 2 ^ 0))
        (∏ i ∈ Finset.Icc (2 ^ 0 + 1) (2 ^ 0 * (3 - t)), a (i + t * 2 ^ 0)) = 1 := by
    intro t ht
    rw [hempty t, Finset.filter_empty, Finset.prod_empty,
      show Finset.Icc 1 (0 - 1) = ∅ by decide, Finset.prod_empty, one_mul, one_mul]
    simp only [Finset.mem_range] at ht
    interval_cases t <;> simp only [gcdTotientRatio_def]
    · have hg : (∏ i ∈ Finset.Icc 1 (2 ^ 0), a (i + 0 * 2 ^ 0)).gcd
          (∏ i ∈ Finset.Icc (2 ^ 0 + 1) (2 ^ 0 * (3 - 0)), a (i + 0 * 2 ^ 0)) = 1 := by decide
      rw [hg]; norm_num
    · have hg : (∏ i ∈ Finset.Icc 1 (2 ^ 0), a (i + 1 * 2 ^ 0)).gcd
          (∏ i ∈ Finset.Icc (2 ^ 0 + 1) (2 ^ 0 * (3 - 1)), a (i + 1 * 2 ^ 0)) = 1 := by decide
      rw [hg]; norm_num
    · have hg : (∏ i ∈ Finset.Icc 1 (2 ^ 0), a (i + 2 * 2 ^ 0)).gcd
          (∏ i ∈ Finset.Icc (2 ^ 0 + 1) (2 ^ 0 * (3 - 2)), a (i + 2 * 2 ^ 0)) = 1 := by decide
      rw [hg]; norm_num
  rw [hL, Finset.prod_congr rfl hR, Finset.prod_const_one] at heq
  norm_num at heq

/-- Exact factorization of the six-term numerical example (`main.tex:645-657`) obtained from
`totient_prod_two_pow_mul` at $r = 1, m = 3$. -/
theorem totient_example_six_terms_factorization :
    (Nat.totient (5 * 8 * 9 * 13 * 18 * 22) : ℚ) =
      (Nat.totient 5 : ℚ) * Nat.totient 8 * Nat.totient 9 * Nat.totient 13 *
        Nat.totient 18 * Nat.totient 22 *
        gcdTotientRatio 5 8 * gcdTotientRatio 9 13 * gcdTotientRatio 18 22 *
        gcdTotientRatio (5 * 8) (9 * 13 * 18 * 22) * gcdTotientRatio (9 * 13) (18 * 22) := by
  let a : ℕ → ℕ := fun i ↦
    match i with | 1 => 5 | 2 => 8 | 3 => 9 | 4 => 13 | 5 => 18 | 6 => 22 | _ => 1
  have ha : ∀ i ∈ Finset.Icc 1 (2 ^ 1 * 3), 0 < a i := by
    intro i hi
    rw [show 2 ^ 1 * 3 = 6 by decide, Finset.mem_Icc] at hi
    rcases hi with ⟨h1, h6⟩
    interval_cases i <;> decide
  have hmain := totient_prod_two_pow_mul 1 3 (by decide) (by decide) a ha
  have hprod : ∏ i ∈ Finset.Icc 1 (2 ^ 1 * 3), a i = 5 * 8 * 9 * 13 * 18 * 22 := by decide
  rw [hprod] at hmain
  rw [hmain, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  have hm : Finset.Icc 1 (1 - 1) = ∅ := by decide
  have hf0 : (Finset.Ioo (0 * 2 ^ 1) ((1 + 0) * 2 ^ 1)).filter (fun i ↦ 2 ∣ i + 1) =
      {1} := by decide
  have hf1 : (Finset.Ioo (1 * 2 ^ 1) ((1 + 1) * 2 ^ 1)).filter (fun i ↦ 2 ∣ i + 1) =
      {3} := by decide
  have hf2 : (Finset.Ioo (2 * 2 ^ 1) ((1 + 2) * 2 ^ 1)).filter (fun i ↦ 2 ∣ i + 1) =
      {5} := by decide
  rw [hm, hf0, hf1, hf2]
  simp only [Finset.prod_empty, Finset.prod_singleton, mul_one]
  have hp01 : ∏ i ∈ Finset.Icc 1 (2 ^ 1), a (i + 0 * 2 ^ 1) = 5 * 8 := by decide
  have hp02 : ∏ i ∈ Finset.Icc (2 ^ 1 + 1) (2 ^ 1 * (3 - 0)), a (i + 0 * 2 ^ 1) =
      9 * 13 * 18 * 22 := by decide
  have hp11 : ∏ i ∈ Finset.Icc 1 (2 ^ 1), a (i + 1 * 2 ^ 1) = 9 * 13 := by decide
  have hp12 : ∏ i ∈ Finset.Icc (2 ^ 1 + 1) (2 ^ 1 * (3 - 1)), a (i + 1 * 2 ^ 1) =
      18 * 22 := by decide
  have hp21 : ∏ i ∈ Finset.Icc 1 (2 ^ 1), a (i + 2 * 2 ^ 1) = 18 * 22 := by decide
  have hp22 : ∏ i ∈ Finset.Icc (2 ^ 1 + 1) (2 ^ 1 * (3 - 2)), a (i + 2 * 2 ^ 1) = 1 := by
    decide
  rw [hp01, hp02, hp11, hp12, hp21, hp22, gcdTotientRatio_one_right]
  have h1 : a 1 = 5 := rfl
  have h2 : a 2 = 8 := rfl
  have h3 : a 3 = 9 := rfl
  have h4 : a 4 = 13 := rfl
  have h5 : a 5 = 18 := rfl
  have h6 : a 6 = 22 := rfl
  rw [h1, h2, h3, h4, h5, h6]
  ring

/-- Six-term numerical example (`main.tex:645-657`) verified via
`totient_example_six_terms_factorization`. -/
theorem totient_example_six_terms : Nat.totient (5 * 8 * 9 * 13 * 18 * 22) = 414720 := by
  have h := totient_example_six_terms_factorization
  simp only [gcdTotientRatio_def] at h
  have hg1 : (5 : ℕ).gcd 8 = 1 := by decide
  have hg2 : (9 : ℕ).gcd 13 = 1 := by decide
  have hg3 : (18 : ℕ).gcd 22 = 2 := by decide
  have hg4 : (5 * 8 : ℕ).gcd (9 * 13 * 18 * 22) = 4 := by decide
  have hg5 : (9 * 13 : ℕ).gcd (18 * 22) = 9 := by decide
  rw [hg1, hg2, hg3, hg4, hg5] at h
  rw [show Nat.totient 5 = 4 by decide, show Nat.totient 8 = 4 by decide,
    show Nat.totient 9 = 6 by decide, show Nat.totient 13 = 12 by decide,
    show Nat.totient 18 = 6 by decide, show Nat.totient 22 = 10 by decide,
    show Nat.totient 1 = 1 by decide, show Nat.totient 2 = 1 by decide,
    show Nat.totient 4 = 2 by decide] at h
  have hcalc : ((4 : ℕ) : ℚ) * (4 : ℕ) * (6 : ℕ) * (12 : ℕ) * (6 : ℕ) * (10 : ℕ) *
      ((1 : ℕ) / (1 : ℕ)) * ((1 : ℕ) / (1 : ℕ)) * ((2 : ℕ) / (1 : ℕ)) *
      ((4 : ℕ) / (2 : ℕ)) * ((9 : ℕ) / (6 : ℕ)) = ((414720 : ℕ) : ℚ) := by
    norm_num
  rw [hcalc] at h
  exact_mod_cast h

end ProductFormulas

section Inequalities

/-- For all `x y : ℕ`, `φ (x * y) ≤ y * φ x`. -/
theorem totient_mul_le_right (x y : ℕ) : Nat.totient (x * y) ≤ y * Nat.totient x := by
  induction y using Nat.strong_induction_on with
  | ind y ih =>
      rcases lt_or_ge y 2 with hy | hy
      · interval_cases y
        · simp
        · simp
      · have hy_pos : 0 < y := by omega
        set p := y.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hpy : p ∣ y := Nat.minFac_dvd y
        set k := y / p
        have hyk : p * k = y := Nat.mul_div_cancel' hpy
        have hk_lt : k < y := Nat.div_lt_self hy_pos hp.one_lt
        have ihk : Nat.totient (x * k) ≤ k * Nat.totient x := ih k hk_lt
        rw [← hyk, ← mul_assoc, mul_comm x p, mul_assoc p x k]
        by_cases hdiv : p ∣ x * k
        · rw [Nat.totient_mul_of_dvd hdiv]
          calc
            p * Nat.totient (x * k) ≤ p * (k * Nat.totient x) := Nat.mul_le_mul_left p ihk
            _ = p * k * Nat.totient x := (mul_assoc p k _).symm
        · rw [Nat.totient_mul_of_prime_of_not_dvd hp hdiv]
          calc
            (p - 1) * Nat.totient (x * k) ≤ p * Nat.totient (x * k) :=
              Nat.mul_le_mul_right _ (Nat.sub_le p 1)
            _ ≤ p * (k * Nat.totient x) := Nat.mul_le_mul_left p ihk
            _ = p * k * Nat.totient x := (mul_assoc p k _).symm

/-- For every prime `p` and `x : ℕ`, `φ (x * (p - 1)) ≤ φ (x * p)`. -/
theorem totient_mul_prime_sub_one_le {p : ℕ} (hp : p.Prime) (x : ℕ) :
    Nat.totient (x * (p - 1)) ≤ Nat.totient (x * p) := by
  have hle : Nat.totient (x * (p - 1)) ≤ (p - 1) * Nat.totient x :=
    totient_mul_le_right x (p - 1)
  rw [mul_comm x p]
  by_cases hdiv : p ∣ x
  · rw [Nat.totient_mul_of_dvd hdiv]
    exact hle.trans (Nat.mul_le_mul_right _ (Nat.sub_le p 1))
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp hdiv]
    exact hle

/-- Super-multiplicativity of `Nat.totient`: `φ a * φ b ≤ φ (a * b)`. -/
theorem totient_mul_ge_mul (a b : ℕ) : Nat.totient a * Nat.totient b ≤ Nat.totient (a * b) :=
  Nat.totient_super_multiplicative a b

/-- Strict super-multiplicativity of `Nat.totient` when `1 < gcd a b` for `a, b > 0`. -/
theorem totient_mul_gt_mul_of_one_lt_gcd {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hg : 1 < Nat.gcd a b) : Nat.totient a * Nat.totient b < Nat.totient (a * b) := by
  have hφa : 0 < Nat.totient a := Nat.totient_pos.mpr ha
  have hφb : 0 < Nat.totient b := Nat.totient_pos.mpr hb
  have hmul : 0 < Nat.totient a * Nat.totient b := Nat.mul_pos hφa hφb
  have hlt : Nat.totient (Nat.gcd a b) < Nat.gcd a b := Nat.totient_lt (Nat.gcd a b) hg
  have h1 : Nat.totient (Nat.gcd a b) * (Nat.totient a * Nat.totient b) <
      Nat.gcd a b * (Nat.totient a * Nat.totient b) :=
    Nat.mul_lt_mul_of_pos_right hlt hmul
  rw [mul_comm (Nat.gcd a b) _, ← Nat.totient_gcd_mul_totient_mul a b] at h1
  exact Nat.lt_of_mul_lt_mul_left h1

/-- For positive `a, b`, `φ (a * b) = φ a * φ b` if and only if `a` and `b` are coprime. -/
theorem totient_mul_eq_mul_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Nat.totient (a * b) = Nat.totient a * Nat.totient b ↔ Nat.Coprime a b := by
  constructor
  · intro heq
    have hd_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
    by_contra hnot
    have hg : 1 < Nat.gcd a b := lt_of_le_of_ne hd_pos (Ne.symm hnot)
    exact (totient_mul_gt_mul_of_one_lt_gcd ha hb hg).ne' heq
  · exact Nat.totient_mul

/-- Finite-product super-multiplicativity of `Nat.totient`. -/
theorem totient_prod_ge_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, Nat.totient (f i) ≤ Nat.totient (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has]
      calc
        Nat.totient (f a) * ∏ i ∈ s, Nat.totient (f i)
            ≤ Nat.totient (f a) * Nat.totient (∏ i ∈ s, f i) := Nat.mul_le_mul_left _ ih
        _ ≤ Nat.totient (f a * ∏ i ∈ s, f i) := totient_mul_ge_mul _ _

/-- For `m` even, `φ (2 ^ k * m) = 2 ^ k * φ m`. -/
theorem totient_two_pow_mul_of_even {m : ℕ} (k : ℕ) (hm : 2 ∣ m) :
    Nat.totient (2 ^ k * m) = 2 ^ k * Nat.totient m := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_assoc, Nat.totient_mul_of_dvd
        (dvd_mul_of_dvd_right hm (2 ^ k)), ih, mul_assoc]

private lemma totient_mul_prod_prime_sub_one_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∀ C : ℕ, Nat.totient (C * ∏ p ∈ s, (p - 1)) ≤ Nat.totient (C * ∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro C
      simp
  | @insert p s hps ih =>
      intro C
      have hp : p.Prime := hs p (Finset.mem_insert_self p s)
      have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hps, Finset.prod_insert hps]
      calc
        Nat.totient (C * ((p - 1) * ∏ q ∈ s, (q - 1)))
            = Nat.totient ((C * ∏ q ∈ s, (q - 1)) * (p - 1)) := by ring_nf
        _ ≤ Nat.totient ((C * ∏ q ∈ s, (q - 1)) * p) :=
            totient_mul_prime_sub_one_le hp _
        _ = Nat.totient ((C * p) * ∏ q ∈ s, (q - 1)) := by ring_nf
        _ ≤ Nat.totient ((C * p) * ∏ q ∈ s, q) := ih hs' (C * p)
        _ = Nat.totient (C * (p * ∏ q ∈ s, q)) := by ring_nf

/-- Super-multiplicativity of `iterTotient 2`: `Φ^2(a) * Φ^2(b) ≤ Φ^2(a * b)`. -/
theorem iterTotient_two_mul_le (a b : ℕ) :
    iterTotient 2 a * iterTotient 2 b ≤ iterTotient 2 (a * b) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  set g := Nat.gcd a b
  have hg0 : g ≠ 0 := (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)).ne'
  set P := ∏ p ∈ g.primeFactors, p
  set Q := ∏ p ∈ g.primeFactors, (p - 1)
  have hPg : P ∣ g := Nat.prod_primeFactors_dvd g
  have hdivmul : (g / P) * P = g := Nat.div_mul_cancel hPg
  have hφg_eq : Nat.totient g = (g / P) * Q := Nat.totient_eq_div_primeFactors_mul g
  have hφg_dvd : Nat.totient g ∣ Nat.totient a := Nat.totient_dvd_of_dvd (Nat.gcd_dvd_left a b)
  rcases hφg_dvd with ⟨u, hu⟩
  set C := u * (g / P) * Nat.totient b
  have hprod_eq : Nat.totient a * Nat.totient b = C * Q := by
    rw [hu, hφg_eq]
    ring
  have hmul_eq : Nat.totient (a * b) = C * P := by
    have hgcd := Nat.totient_gcd_mul_totient_mul a b
    have hφg_pos : 0 < Nat.totient g := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hg0)
    apply Nat.eq_of_mul_eq_mul_left hφg_pos
    calc
      Nat.totient g * Nat.totient (a * b) = Nat.totient a * Nat.totient b * g := hgcd
      _ = (Nat.totient g * u) * Nat.totient b * ((g / P) * P) := by rw [hu, hdivmul]
      _ = Nat.totient g * (C * P) := by dsimp [C]; ring
  have hs : ∀ p ∈ g.primeFactors, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  simp only [iterTotient_succ, iterTotient_zero]
  calc
    Nat.totient (Nat.totient a) * Nat.totient (Nat.totient b)
        ≤ Nat.totient (Nat.totient a * Nat.totient b) := totient_mul_ge_mul _ _
    _ = Nat.totient (C * Q) := by rw [hprod_eq]
    _ ≤ Nat.totient (C * P) := totient_mul_prod_prime_sub_one_le g.primeFactors hs C
    _ = Nat.totient (Nat.totient (a * b)) := by rw [hmul_eq]

/-- Super-multiplicativity of `iterTotient 3` for coprime factors:
`Φ^3(a) * Φ^3(b) ≤ Φ^3(a * b)`. -/
theorem iterTotient_three_mul_le_of_coprime {a b : ℕ} (h : a.Coprime b) :
    iterTotient 3 a * iterTotient 3 b ≤ iterTotient 3 (a * b) := by
  rw [iterTotient_succ_eq 2, iterTotient_succ_eq 2, iterTotient_succ_eq 2, Nat.totient_mul h]
  exact iterTotient_two_mul_le (Nat.totient a) (Nat.totient b)

private lemma two_lt_totient_of_odd_of_three_lt {m : ℕ} (hm : Odd m) (h3 : 3 < m) :
    2 < Nat.totient m := by
  by_contra hnot
  have hle : Nat.totient m ≤ 2 := by omega
  have hm_pos : 0 < m := by omega
  have hφ_pos : 0 < Nat.totient m := Nat.totient_pos.mpr hm_pos
  set p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hp_odd : p ≠ 2 := by
    intro heq
    have : 2 ∣ m := heq ▸ hpm
    exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr this)) hm
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rcases lt_or_eq_of_le hp3 with hp_gt | hp_eq
  · have hdvd : Nat.totient p ∣ Nat.totient m := Nat.totient_dvd_of_dvd hpm
    have hle' := Nat.le_of_dvd hφ_pos hdvd
    rw [Nat.totient_prime hp] at hle'
    omega
  · rw [← hp_eq] at hpm
    rcases hpm with ⟨k, rfl⟩
    have hk_odd : Odd k := (Nat.odd_mul.mp hm).2
    have hk3 : 3 ≤ k := by
      have hk2 : 2 ≤ k := by omega
      rcases eq_or_lt_of_le hk2 with rfl | hgt
      · exact absurd hk_odd (by decide)
      · exact hgt
    set q := k.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqk : q ∣ k := Nat.minFac_dvd k
    have hqm : q ∣ 3 * k := dvd_mul_of_dvd_right hqk 3
    have hq_odd : q ≠ 2 := by
      intro heq
      have : 2 ∣ k := heq ▸ hqk
      exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr this)) hk_odd
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    rcases lt_or_eq_of_le hq3 with hq_gt | hq_eq
    · have hdvd : Nat.totient q ∣ Nat.totient (3 * k) := Nat.totient_dvd_of_dvd hqm
      have hle' := Nat.le_of_dvd hφ_pos hdvd
      rw [Nat.totient_prime hq] at hle'
      omega
    · rw [← hq_eq] at hqk
      have h9 : 9 ∣ 3 * k := by
        rcases hqk with ⟨t, rfl⟩
        exact ⟨t, by ring⟩
      have hdvd : Nat.totient 9 ∣ Nat.totient (3 * k) := Nat.totient_dvd_of_dvd h9
      have hle' := Nat.le_of_dvd hφ_pos hdvd
      rw [show Nat.totient 9 = 6 by decide] at hle'
      omega

private lemma iterTotient_three_mul_lt_of_coprime_odd_right {m₁ m₂ : ℕ}
    (h1 : Odd m₁) (h1gt : 1 < m₁) (h2 : Odd m₂) (h2gt : 3 < m₂) (hcop : m₁.Coprime m₂) :
    iterTotient 3 m₁ * iterTotient 3 m₂ < iterTotient 3 (m₁ * m₂) := by
  set X := Nat.totient m₁
  set Y := Nat.totient m₂
  have hm1_two : 2 < m₁ := by
    have : m₁ ≠ 2 := fun h2' ↦ absurd (h2' ▸ h1) (by decide)
    omega
  have hm2_two : 2 < m₂ := by omega
  have hX_even : 2 ∣ X := (Nat.totient_even hm1_two).two_dvd
  have hY_even : 2 ∣ Y := (Nat.totient_even hm2_two).two_dvd
  have hY_gt2 : 2 < Y := two_lt_totient_of_odd_of_three_lt h2 h2gt
  have hφY_even : 2 ∣ Nat.totient Y := (Nat.totient_even hY_gt2).two_dvd
  have hX_pos : 0 < X := Nat.totient_pos.mpr (by omega)
  have hY_pos : 0 < Y := Nat.totient_pos.mpr (by omega)
  set g := Nat.gcd X Y
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left Y hX_pos
  have h2g : 2 ∣ g := Nat.dvd_gcd hX_even hY_even
  have h2mem : 2 ∈ g.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2g, hg_pos.ne'⟩
  set s' := g.primeFactors.erase 2
  have hP_split : ∏ p ∈ g.primeFactors, p = 2 * ∏ p ∈ s', p :=
    (Finset.mul_prod_erase g.primeFactors (fun p ↦ p) h2mem).symm
  have hQ_split : ∏ p ∈ g.primeFactors, (p - 1) = ∏ p ∈ s', (p - 1) := by
    have h := Finset.mul_prod_erase g.primeFactors (fun p ↦ p - 1) h2mem
    simpa using h.symm
  set P := ∏ p ∈ g.primeFactors, p
  set Q := ∏ p ∈ g.primeFactors, (p - 1)
  have hPg : P ∣ g := Nat.prod_primeFactors_dvd g
  have hdivmul : (g / P) * P = g := Nat.div_mul_cancel hPg
  have hφg_eq : Nat.totient g = (g / P) * Q := Nat.totient_eq_div_primeFactors_mul g
  have hφg_dvd : Nat.totient g ∣ Nat.totient X := Nat.totient_dvd_of_dvd (Nat.gcd_dvd_left X Y)
  rcases hφg_dvd with ⟨u, hu⟩
  set C := u * (g / P) * Nat.totient Y
  have hprod_eq : Nat.totient X * Nat.totient Y = C * ∏ p ∈ s', (p - 1) := by
    rw [← hQ_split, hu, hφg_eq]
    dsimp [C]
    ring
  set Z := C * ∏ p ∈ s', p
  have hmul_eq : Nat.totient (X * Y) = 2 * Z := by
    have hgcd := Nat.totient_gcd_mul_totient_mul X Y
    have hφg_pos : 0 < Nat.totient g := Nat.totient_pos.mpr hg_pos
    apply Nat.eq_of_mul_eq_mul_left hφg_pos
    calc
      Nat.totient g * Nat.totient (X * Y) = Nat.totient X * Nat.totient Y * g := hgcd
      _ = (Nat.totient g * u) * Nat.totient Y * ((g / P) * P) := by rw [hu, hdivmul]
      _ = Nat.totient g * (C * P) := by dsimp [C]; ring
      _ = Nat.totient g * (2 * Z) := by dsimp [Z]; rw [hP_split]; ring
  have hZ_pos : 0 < Z := by
    have hpos : 0 < Nat.totient (X * Y) := Nat.totient_pos.mpr (Nat.mul_pos hX_pos hY_pos)
    omega
  have h2Z : 2 ∣ Z := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hφY_even _) _
  have hs' : ∀ p ∈ s', p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hφZ_pos : 0 < Nat.totient Z := Nat.totient_pos.mpr hZ_pos
  rw [iterTotient_succ_eq 2, iterTotient_succ_eq 2, iterTotient_succ_eq 2, Nat.totient_mul hcop]
  simp only [iterTotient_succ, iterTotient_zero]
  calc
    Nat.totient (Nat.totient X) * Nat.totient (Nat.totient Y)
        ≤ Nat.totient (Nat.totient X * Nat.totient Y) := totient_mul_ge_mul _ _
    _ = Nat.totient (C * ∏ p ∈ s', (p - 1)) := by rw [hprod_eq]
    _ ≤ Nat.totient Z := totient_mul_prod_prime_sub_one_le s' hs' C
    _ < 2 * Nat.totient Z := by omega
    _ = Nat.totient (2 * Z) := (Nat.totient_two_mul_of_even (even_iff_two_dvd.mpr h2Z)).symm
    _ = Nat.totient (Nat.totient (X * Y)) := by rw [hmul_eq]

/-- Strict super-multiplicativity of `iterTotient 3` for coprime odd integers $> 1$:
`Φ^3(m₁) * Φ^3(m₂) < Φ^3(m₁ * m₂)`. -/
theorem iterTotient_three_mul_lt_of_coprime_odd {m₁ m₂ : ℕ}
    (h1 : Odd m₁) (h1gt : 1 < m₁) (h2 : Odd m₂) (h2gt : 1 < m₂) (hcop : m₁.Coprime m₂) :
    iterTotient 3 m₁ * iterTotient 3 m₂ < iterTotient 3 (m₁ * m₂) := by
  by_cases h32 : 3 < m₂
  · exact iterTotient_three_mul_lt_of_coprime_odd_right h1 h1gt h2 h32 hcop
  · have hm2_eq : m₂ = 3 := by
      have : m₂ = 2 ∨ m₂ = 3 := by omega
      rcases this with rfl | rfl
      · exact absurd h2 (by decide)
      · rfl
    have hm1_ne : m₁ ≠ 3 := by
      intro heq
      rw [heq, hm2_eq] at hcop
      exact absurd hcop (by decide)
    have hm1_gt3 : 3 < m₁ := by
      have : m₁ = 2 ∨ 3 < m₁ := by omega
      rcases this with rfl | hgt
      · exact absurd h1 (by decide)
      · exact hgt
    rw [mul_comm (iterTotient 3 m₁), mul_comm m₁ m₂]
    exact iterTotient_three_mul_lt_of_coprime_odd_right h2 h2gt h1 hm1_gt3 hcop.symm

end Inequalities

end Papers.arxiv_2111_13474
