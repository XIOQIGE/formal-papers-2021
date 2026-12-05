module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel B. Branco, Isabel Colaço, Ignacio
   Ojeda, "The Frobenius Problem for Generalized Repunit Numerical Semigroups",
   arXiv:2112.01106, https://arxiv.org/abs/2112.01106, DOI:
   https://doi.org/10.1007/s00009-022-02233-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01106.Apery

import all TauCeti.NumberTheory.NumericalSemigroup.Basic

/-!
# Genus and Apéry Sums of Generalized Repunit Numerical Semigroups

This module formalizes Section 5 (`\label{Sect5}`) and the genus formula from Section 1
(`\label{Sect1}`, line 70) of Branco, Colaço, and Ojeda, *The Frobenius problem for generalized
repunit numerical semigroups* (`arXiv:2112.01106`).

## Main declarations

- `Papers.arxiv_2112_01106.two_mul_sum_aperyCoeffs_sum`,
  `Papers.arxiv_2112_01106.sum_aperyCoeffs_sum`, `Papers.arxiv_2112_01106.sum_aperyCoeffs_sum_rat`:
  sum of all entries over `R(b, i)` (Lemma 23).
- `Papers.arxiv_2112_01106.two_mul_sum_aperyEval_aperyCoeffs`,
  `Papers.arxiv_2112_01106.sum_aperyEval_aperyCoeffs`,
  `Papers.arxiv_2112_01106.sum_aperyEval_aperyCoeffs_rat`: weighted sum of `aperyEval b i a` over
  `R(b, i)` (Proposition 24).
- `Papers.arxiv_2112_01106.sum_aperySet_grepunitSemigroup`,
  `Papers.arxiv_2112_01106.sum_aperySet_grepunitSemigroup_rat`,
  `Papers.arxiv_2112_01106.erratum_cor25_two_three_three`: sum over `Ap(S_a(b, i))` under the
  repaired coprimality assumption `gcd(r_b(i), a) = 1` (Corollary 25), together with the
  counterexample `(b, n, a) = (2, 3, 3)` at `i = 2`.
- `Papers.arxiv_2112_01106.numericalGenus_grepunitSemigroup_eq_sum`,
  `Papers.arxiv_2112_01106.two_mul_numericalGenus_grepunitSemigroup`,
  `Papers.arxiv_2112_01106.two_dvd_genus_numerator`,
  `Papers.arxiv_2112_01106.numericalGenus_grepunitSemigroup`,
  `Papers.arxiv_2112_01106.numericalGenus_grepunitSemigroup_rat`,
  `Papers.arxiv_2112_01106.numericalGenus_grepunitSemigroup_sum_form`,
  `Papers.arxiv_2112_01106.numericalGenus_grepunitSemigroup_sum_form_rat`: Selmer-type and closed
  formulas for `g(S_a(b, n))` (Equation (5), Corollary 26, and Section 1 line 70).
- `Papers.arxiv_2112_01106.example_genus_three_three_four`: concrete computation for
  `(b, n, a) = (3, 4, 3)` witnessing joint satisfiability of the standing hypotheses,
  generators, Apéry sum `7980`, and genus `180` (Example 27).

## Source correspondence

- `arXiv:2112.01106`, Section 5 (`\label{Sect5}`) and Section 1 (`\label{Sect1}`, line 70):
  - `\label{lema23}`: `Papers.arxiv_2112_01106.two_mul_sum_aperyCoeffs_sum`,
    `Papers.arxiv_2112_01106.sum_aperyCoeffs_sum`,
    `Papers.arxiv_2112_01106.sum_aperyCoeffs_sum_rat`.
  - `\label{prop24}`: `Papers.arxiv_2112_01106.two_mul_sum_aperyEval_aperyCoeffs`,
    `Papers.arxiv_2112_01106.sum_aperyEval_aperyCoeffs`,
    `Papers.arxiv_2112_01106.sum_aperyEval_aperyCoeffs_rat`.
  - `\label{cor25}`: `Papers.arxiv_2112_01106.sum_aperySet_grepunitSemigroup`,
    `Papers.arxiv_2112_01106.sum_aperySet_grepunitSemigroup_rat` (with explicit hypothesis
    `Nat.Coprime (Nat.baseRepunit b i) a`).
  - `\label{ecu5}`: `Papers.arxiv_2112_01106.numericalGenus_grepunitSemigroup_eq_sum`.
  - `\label{cor26}`: `Papers.arxiv_2112_01106.two_mul_numericalGenus_grepunitSemigroup`,
    `Papers.arxiv_2112_01106.two_dvd_genus_numerator`,
    `Papers.arxiv_2112_01106.numericalGenus_grepunitSemigroup`,
    `Papers.arxiv_2112_01106.numericalGenus_grepunitSemigroup_rat`.
  - `\label{Sect1}` (line 70): `Papers.arxiv_2112_01106.numericalGenus_grepunitSemigroup_sum_form`,
    `Papers.arxiv_2112_01106.numericalGenus_grepunitSemigroup_sum_form_rat`.
  - `\label{exa27}`: `Papers.arxiv_2112_01106.example_genus_three_three_four`.

## Formalization notes

- Corollary 25 (`arXiv:2112.01106`, Section 5, line 415) states the Apéry-set sum formula for
  every `i ∈ {2, …, n}` without assuming `gcd(r_b(i), a) = 1`. Even under all standing assumptions
  of the paper (`1 < b`, `1 < n`, `0 < a`, `gcd(r_b(n), a) = 1`), the parameters
  `(b, n, a) = (2, 3, 3)` with `i = 2` satisfy `gcd(r_2(3), 3) = gcd(7, 3) = 1`, whereas
  `gcd(r_2(2), 3) = gcd(3, 3) = 3 ≠ 1`, so `S_3(2, 2) = 3ℕ` is not a numerical semigroup,
  `Ap(S_3(2, 2), m(S_3(2, 2))) = {0}`, and the Apéry sum `0` differs from the formula value `18`
  (`erratum_cor25_two_three_three`).
-/

@[expose] public section

namespace Papers.arxiv_2112_01106

section AperySums

private lemma two_dvd_pow_add_pow (b : ℕ) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    2 ∣ b ^ k + b ^ m := by
  rcases Nat.even_or_odd b with hb | hb
  · exact even_iff_two_dvd.mp ((hb.pow_of_ne_zero (by omega)).add (hb.pow_of_ne_zero (by omega)))
  · exact even_iff_two_dvd.mp ((hb.pow (n := k)).add_odd (hb.pow (n := m)))

private lemma two_mul_add_baseRepunit_mul_pred (b i : ℕ) :
    2 * b + Nat.baseRepunit b i * (b * (b - 1)) = b ^ (i + 1) + b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have hsub := sub_one_mul_baseRepunit hb i
    have hp : 1 ≤ b ^ i := Nat.one_le_pow i b hb
    have hmul : Nat.baseRepunit b i * (b * (b - 1)) = b * (b ^ i - 1) := by
      rw [← hsub]
      ring
    have hle : b ≤ b * b ^ i := Nat.le_mul_of_pos_right b hp
    rw [hmul, Nat.mul_sub_left_distrib, mul_one, pow_succ']
    omega

private lemma sum_aperyCoeffs_two (b : ℕ) (f : (Fin 1 → ℕ) → ℕ) :
    ∑ u ∈ (finite_aperyCoeffs b 2).toFinset, f u =
      ∑ k ∈ Finset.range (b + 1), f (fun _ ↦ k) := by
  refine Finset.sum_bij (fun u _ ↦ u 0) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Set.Finite.mem_toFinset, mem_aperyCoeffs_iff] at hu
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (hu.1 0)
  · intro u₁ _ u₂ _ heq
    ext j
    have hj : j = 0 := Fin.ext (by omega)
    simp [hj, heq]
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨fun _ ↦ k, (finite_aperyCoeffs b 2).mem_toFinset.mpr ?_, rfl⟩
    exact mem_aperyCoeffs_iff.mpr ⟨fun _ ↦ by omega, fun j m hmj _ ↦ by omega⟩
  · intro u _
    congr 1
    ext j
    have hj : j = 0 := Fin.ext (by omega)
    simp [hj]

private lemma sum_aperyCoeffs_succ (b : ℕ) {i : ℕ} (hi : 2 ≤ i)
    (f : (Fin (i + 1 - 1) → ℕ) → ℕ) :
    ∑ u ∈ (finite_aperyCoeffs b (i + 1)).toFinset, f u =
      f (aperyBasisLast b (i + 1)) +
        ∑ v ∈ (finite_aperyCoeffs b i).toFinset,
          ∑ t ∈ Finset.range b, f (aperyCoeffsSplitEquiv (by omega : 3 ≤ i + 1) (v, t)) := by
  have h3 : 3 ≤ i + 1 := by omega
  have hfin_prod : (aperyCoeffs b i ×ˢ Set.Iio b).Finite :=
    (finite_aperyCoeffs b i).prod (Set.finite_lt_nat b)
  have him : aperyCoeffs b (i + 1) =
      insert (aperyBasisLast b (i + 1))
        (aperyCoeffsSplitEquiv h3 '' (aperyCoeffs b i ×ˢ Set.Iio b)) :=
    aperyCoeffs_eq_insert_image b h3
  have hfin_eq : (finite_aperyCoeffs b (i + 1)).toFinset =
      insert (aperyBasisLast b (i + 1))
        (hfin_prod.toFinset.image (aperyCoeffsSplitEquiv h3)) := by
    ext u
    simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_image, Set.mem_prod,
      Set.mem_Iio, Prod.exists]
    rw [him, Set.mem_insert_iff, Set.mem_image]
    simp only [Set.mem_prod, Set.mem_Iio, Prod.exists]
  have hnot : aperyBasisLast b (i + 1) ∉
      hfin_prod.toFinset.image (aperyCoeffsSplitEquiv h3) := by
    intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨p, hp, heq⟩ := hmem
    rw [Set.Finite.mem_toFinset] at hp
    exact aperyBasisLast_notMem_image h3 ⟨p, hp, heq⟩
  have hprod_eq : hfin_prod.toFinset = (finite_aperyCoeffs b i).toFinset ×ˢ Finset.range b := by
    ext ⟨v, t⟩
    simp
  rw [hfin_eq, Finset.sum_insert hnot,
    Finset.sum_image (fun p₁ _ p₂ _ h ↦ (aperyCoeffsSplitEquiv h3).injective h), hprod_eq]
  exact congrArg (f (aperyBasisLast b (i + 1)) + ·)
    (Finset.sum_product (s := (finite_aperyCoeffs b i).toFinset) (t := Finset.range b)
      (f := fun p : (Fin (i - 1) → ℕ) × ℕ ↦ f (aperyCoeffsSplitEquiv h3 p)))

private lemma sum_aperyBasisLast (b : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    ∑ j : Fin (k - 1), aperyBasisLast b k j = b := by
  rw [Finset.sum_eq_single (⟨k - 2, by omega⟩ : Fin (k - 1))]
  · simp
  · intro j _ hj
    have hj_ne : j.1 ≠ k - 2 := fun h ↦ hj (Fin.ext h)
    simp [hj_ne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma sum_aperyCoeffsSplitEquiv {k : ℕ} (hk : 3 ≤ k) (v : Fin (k - 2) → ℕ) (t : ℕ) :
    ∑ j : Fin (k - 1), aperyCoeffsSplitEquiv hk (v, t) j = (∑ m : Fin (k - 2), v m) + t := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨k - 2, by omega⟩ : Fin (k - 1)))]
  rw [aperyCoeffsSplitEquiv_apply_last hk (v, t) rfl]
  congr 1
  refine Finset.sum_bij (fun x hx ↦ ⟨x.1, by
      have hne : x ≠ ⟨k - 2, by omega⟩ := (Finset.mem_erase.mp hx).1
      have hval : x.1 ≠ k - 2 := fun h ↦ hne (Fin.ext h)
      omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun m _ ↦ ⟨⟨m.1, by omega⟩, Finset.mem_erase.mpr
      ⟨fun h ↦ by have := Fin.mk.inj h; omega, Finset.mem_univ _⟩, rfl⟩)
    fun x hx ↦ ?_
  have hx_lt : x.1 < k - 2 := by
    have hne : x ≠ ⟨k - 2, by omega⟩ := (Finset.mem_erase.mp hx).1
    have hval : x.1 ≠ k - 2 := fun h ↦ hne (Fin.ext h)
    omega
  exact aperyCoeffsSplitEquiv_apply_lt hk (v, t) hx_lt

/-- Twice the total coordinate sum over `R(b, i)` equals `∑ j ∈ Icc 2 i, (b^i + b^(i - (j - 1)))`
for every `b : ℕ` and `2 ≤ i`. -/
theorem two_mul_sum_aperyCoeffs_sum (b : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    2 * ∑ u ∈ (finite_aperyCoeffs b i).toFinset, ∑ j : Fin (i - 1), u j =
      ∑ j ∈ Finset.Icc 2 i, (b ^ i + b ^ (i - (j - 1))) := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [sum_aperyCoeffs_two]
    have h1 : ∀ k : ℕ, ∑ j : Fin (2 - 1), (fun _ : Fin (2 - 1) ↦ k) j = k := fun k ↦
      Fin.sum_univ_one _
    simp only [h1]
    rw [mul_comm 2 _, Finset.sum_range_id_mul_two, Nat.add_sub_cancel,
      Finset.Icc_self, Finset.sum_singleton, show 2 - (2 - 1) = 1 by decide, pow_one]
    ring
  | succ i hi ih =>
    have h3 : 3 ≤ i + 1 := by omega
    rw [sum_aperyCoeffs_succ b hi, sum_aperyBasisLast b h3]
    have hinner : ∀ v : Fin (i - 1) → ℕ,
        (∑ t ∈ Finset.range b,
          ∑ j : Fin (i + 1 - 1), aperyCoeffsSplitEquiv (by omega : 3 ≤ i + 1) (v, t) j) =
          b * (∑ m : Fin (i - 1), v m) + ∑ t ∈ Finset.range b, t := fun v ↦ by
      simp_rw [sum_aperyCoeffsSplitEquiv]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      rfl
    have hsplit :
        (∑ v ∈ (finite_aperyCoeffs b i).toFinset,
          ∑ t ∈ Finset.range b, ∑ j : Fin (i + 1 - 1),
            aperyCoeffsSplitEquiv (by omega : 3 ≤ i + 1) (v, t) j) =
          b * (∑ v ∈ (finite_aperyCoeffs b i).toFinset, ∑ m : Fin (i - 1), v m) +
            Nat.baseRepunit b i * ∑ t ∈ Finset.range b, t := by
      rw [Finset.sum_congr rfl fun v _ ↦ hinner v, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, smul_eq_mul,
        ← Set.ncard_eq_toFinset_card _ (finite_aperyCoeffs b i), ncard_aperyCoeffs b hi]
    rw [hsplit]
    have hmul_two :
        2 * (b + (b * ∑ v ∈ (finite_aperyCoeffs b i).toFinset, ∑ m : Fin (i - 1), v m +
            Nat.baseRepunit b i * ∑ t ∈ Finset.range b, t)) =
          b * (2 * ∑ v ∈ (finite_aperyCoeffs b i).toFinset, ∑ m : Fin (i - 1), v m) +
            (2 * b + Nat.baseRepunit b i * (2 * ∑ t ∈ Finset.range b, t)) := by
      ring
    rw [hmul_two, ih, mul_comm 2 (∑ t ∈ Finset.range b, t), Finset.sum_range_id_mul_two,
      two_mul_add_baseRepunit_mul_pred b i, Finset.sum_Icc_succ_top (by omega : 2 ≤ i + 1),
      Nat.add_sub_cancel, Nat.add_sub_cancel_left, pow_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hexp : i + 1 - (j - 1) = i - (j - 1) + 1 := by omega
    rw [hexp, pow_succ', pow_succ']
    ring

/-- The total coordinate sum over `R(b, i)` equals `∑ j ∈ Icc 2 i, (b^i + b^(i - (j - 1))) / 2`
in `ℕ` (where every numerator is even) for all `b : ℕ` and `2 ≤ i`. -/
theorem sum_aperyCoeffs_sum (b : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    ∑ u ∈ (finite_aperyCoeffs b i).toFinset, ∑ j : Fin (i - 1), u j =
      ∑ j ∈ Finset.Icc 2 i, (b ^ i + b ^ (i - (j - 1))) / 2 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [two_mul_sum_aperyCoeffs_sum b hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  exact (Nat.mul_div_cancel' (two_dvd_pow_add_pow b (by omega) (by omega))).symm

/-- Rational form of the total coordinate sum over `R(b, i)` for all `b : ℕ` and `2 ≤ i`. -/
theorem sum_aperyCoeffs_sum_rat (b : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    ∑ u ∈ (finite_aperyCoeffs b i).toFinset, ∑ j : Fin (i - 1), (u j : ℚ) =
      ∑ j ∈ Finset.Icc 2 i, ((b : ℚ) ^ i + (b : ℚ) ^ (i - (j - 1))) / 2 := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_sum_aperyCoeffs_sum b hi)
  have h2 :
      2 * ∑ u ∈ (finite_aperyCoeffs b i).toFinset, ∑ j : Fin (i - 1), (u j : ℚ) =
        2 * ∑ j ∈ Finset.Icc 2 i, ((b : ℚ) ^ i + (b : ℚ) ^ (i - (j - 1))) / 2 := by
    push_cast at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- Twice the sum of `aperyEval b i a` over `R(b, i)` equals
`∑ j ∈ Icc 2 i, (b^i + b^(i - (j - 1))) * a^{(i)}_j` for all `b, a : ℕ` and `2 ≤ i`. -/
theorem two_mul_sum_aperyEval_aperyCoeffs (b a : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    2 * ∑ u ∈ (finite_aperyCoeffs b i).toFinset, aperyEval b i a u =
      ∑ j ∈ Finset.Icc 2 i, (b ^ i + b ^ (i - (j - 1))) * grepunitGen b i a j := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [sum_aperyCoeffs_two]
    have hev : ∀ k : ℕ, aperyEval b 2 a (fun _ ↦ k) = k * grepunitGen b 2 a 2 := fun k ↦ by
      rw [aperyEval_def, Fin.sum_univ_one]
      simp
    simp_rw [hev]
    rw [← Finset.sum_mul, ← mul_assoc, mul_comm 2 _, Finset.sum_range_id_mul_two,
      Nat.add_sub_cancel, Finset.Icc_self, Finset.sum_singleton,
      show 2 - (2 - 1) = 1 by decide, pow_one]
    ring
  | succ i hi ih =>
    have h3 : 3 ≤ i + 1 := by omega
    rw [sum_aperyCoeffs_succ b hi, aperyEval_aperyBasisLast b a h3]
    have hsplit_eval :
        ∀ (v : Fin (i - 1) → ℕ) (t : ℕ),
          aperyEval b (i + 1) a (aperyCoeffsSplitEquiv h3 (v, t)) =
            aperyEval b i a v + b ^ i * (∑ j : Fin (i - 1), v j) +
              t * grepunitGen b (i + 1) a (i + 1) :=
      fun v t ↦ aperyEval_split b a h3 v t
    have hsplit :
        (∑ v ∈ (finite_aperyCoeffs b i).toFinset,
          ∑ t ∈ Finset.range b,
            aperyEval b (i + 1) a (aperyCoeffsSplitEquiv h3 (v, t))) =
          b * (∑ v ∈ (finite_aperyCoeffs b i).toFinset, aperyEval b i a v) +
            b ^ i * (b * ∑ v ∈ (finite_aperyCoeffs b i).toFinset, ∑ j : Fin (i - 1), v j) +
            Nat.baseRepunit b i * (∑ t ∈ Finset.range b, t) * grepunitGen b (i + 1) a (i + 1) := by
      simp_rw [hsplit_eval]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← Finset.sum_mul]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Set.ncard_eq_toFinset_card _ (finite_aperyCoeffs b i), ncard_aperyCoeffs b hi]
      ring
    rw [hsplit]
    have hmul_two :
        2 * (b * grepunitGen b (i + 1) a (i + 1) +
            (b * (∑ v ∈ (finite_aperyCoeffs b i).toFinset, aperyEval b i a v) +
              b ^ i * (b * ∑ v ∈ (finite_aperyCoeffs b i).toFinset, ∑ j : Fin (i - 1), v j) +
              Nat.baseRepunit b i * (∑ t ∈ Finset.range b, t) * grepunitGen b (i + 1) a (i + 1))) =
          b * (2 * ∑ v ∈ (finite_aperyCoeffs b i).toFinset, aperyEval b i a v) +
            b ^ i * (b * (2 * ∑ v ∈ (finite_aperyCoeffs b i).toFinset, ∑ j : Fin (i - 1), v j)) +
            (2 * b + Nat.baseRepunit b i * (2 * ∑ t ∈ Finset.range b, t)) *
              grepunitGen b (i + 1) a (i + 1) := by
      ring
    rw [hmul_two, ih, two_mul_sum_aperyCoeffs_sum b hi,
      mul_comm 2 (∑ t ∈ Finset.range b, t), Finset.sum_range_id_mul_two,
      two_mul_add_baseRepunit_mul_pred b i, Finset.sum_Icc_succ_top (by omega : 2 ≤ i + 1),
      Nat.add_sub_cancel, Nat.add_sub_cancel_left, pow_one]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hexp : i + 1 - (j - 1) = i - (j - 1) + 1 := by omega
    rw [hexp, grepunitGen_step_eq b a j (by omega : 1 ≤ i + 1), Nat.add_sub_cancel,
      pow_succ', pow_succ']
    ring

/-- The weighted sum of `aperyEval b i a` over `R(b, i)` equals
`∑ j ∈ Icc 2 i, ((b^i + b^(i - (j - 1))) / 2) * a^{(i)}_j` for all `b, a : ℕ` and `2 ≤ i`. -/
theorem sum_aperyEval_aperyCoeffs (b a : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    ∑ u ∈ (finite_aperyCoeffs b i).toFinset, aperyEval b i a u =
      ∑ j ∈ Finset.Icc 2 i, ((b ^ i + b ^ (i - (j - 1))) / 2) * grepunitGen b i a j := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [two_mul_sum_aperyEval_aperyCoeffs b a hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [← mul_assoc, Nat.mul_div_cancel' (two_dvd_pow_add_pow b (by omega) (by omega))]

/-- Rational form of the weighted sum of `aperyEval b i a` over `R(b, i)` for all `b, a : ℕ`
and `2 ≤ i`. -/
theorem sum_aperyEval_aperyCoeffs_rat (b a : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    ∑ u ∈ (finite_aperyCoeffs b i).toFinset, (aperyEval b i a u : ℚ) =
      ∑ j ∈ Finset.Icc 2 i,
        (((b : ℚ) ^ i + (b : ℚ) ^ (i - (j - 1))) / 2) * (grepunitGen b i a j : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_sum_aperyEval_aperyCoeffs b a hi)
  have h2 :
      2 * ∑ u ∈ (finite_aperyCoeffs b i).toFinset, (aperyEval b i a u : ℚ) =
        2 * ∑ j ∈ Finset.Icc 2 i,
          (((b : ℚ) ^ i + (b : ℚ) ^ (i - (j - 1))) / 2) * (grepunitGen b i a j : ℚ) := by
    push_cast at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

end AperySums

section AperySetSumAndErratum

/-- Sum of the Apéry set of `S_a(b, i)` with respect to its multiplicity when `1 < b`, `2 ≤ i`,
`0 < a`, and `gcd(r_b(i), a) = 1`. -/
theorem sum_aperySet_grepunitSemigroup {b i a : ℕ} (hb : 1 < b) (hi : 2 ≤ i) (ha : 0 < a)
    (hcop : Nat.Coprime (Nat.baseRepunit b i) a) :
    ∑ ω ∈ ((isNumericalSemigroup_grepunitSemigroup hcop).finite_aperySet
        (grepunitSemigroup b i a).numericalMultiplicity).toFinset, ω =
      ∑ j ∈ Finset.Icc 2 i, ((b ^ i + b ^ (i - (j - 1))) / 2) * grepunitGen b i a j := by
  have hS := isNumericalSemigroup_grepunitSemigroup hcop
  have hap := aperySet_grepunitSemigroup hb (by omega : 1 < i) ha hcop
  have hfin_eq :
      (hS.finite_aperySet (grepunitSemigroup b i a).numericalMultiplicity).toFinset =
        (finite_aperyCoeffs b i).toFinset.image (aperyEval b i a) := by
    ext ω
    simp [hap]
  rw [hfin_eq, Finset.sum_image]
  · exact sum_aperyEval_aperyCoeffs b a hi
  · intro u₁ hu₁ u₂ hu₂ heq
    exact injOn_aperyEval_aperyCoeffs hb (by omega : 1 < i) hcop
      ((finite_aperyCoeffs b i).mem_toFinset.mp hu₁)
      ((finite_aperyCoeffs b i).mem_toFinset.mp hu₂) heq

/-- Rational form of the sum of the Apéry set of `S_a(b, i)` with respect to its multiplicity
when `1 < b`, `2 ≤ i`, `0 < a`, and `gcd(r_b(i), a) = 1`. -/
theorem sum_aperySet_grepunitSemigroup_rat {b i a : ℕ} (hb : 1 < b) (hi : 2 ≤ i) (ha : 0 < a)
    (hcop : Nat.Coprime (Nat.baseRepunit b i) a) :
    ∑ ω ∈ ((isNumericalSemigroup_grepunitSemigroup hcop).finite_aperySet
        (grepunitSemigroup b i a).numericalMultiplicity).toFinset, (ω : ℚ) =
      ∑ j ∈ Finset.Icc 2 i,
        (((b : ℚ) ^ i + (b : ℚ) ^ (i - (j - 1))) / 2) * (grepunitGen b i a j : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (sum_aperySet_grepunitSemigroup hb hi ha hcop)
  have hrat := sum_aperyEval_aperyCoeffs_rat b a hi
  have hnat := congrArg (Nat.cast (R := ℚ)) (sum_aperyEval_aperyCoeffs b a hi)
  push_cast at h hnat
  linarith

private lemma numericalMultiplicity_eq_sInf (S : AddSubmonoid ℕ) :
    S.numericalMultiplicity = sInf {n : ℕ | n ∈ S ∧ 0 < n} := rfl

private lemma mem_grepunitSemigroup_two_two_three_iff (s : ℕ) :
    s ∈ grepunitSemigroup 2 2 3 ↔ 3 ∣ s := by
  constructor
  · intro hs
    have h := gcd_dvd_of_mem_grepunitSemigroup hs
    simpa [show Nat.gcd (Nat.baseRepunit 2 2) 3 = 3 by decide] using h
  · rintro ⟨k, rfl⟩
    have h1 : (3 : ℕ) ∈ grepunitSemigroup 2 2 3 := by
      simpa [show grepunitGen 2 2 3 1 = 3 by decide] using
        grepunitGen_mem_grepunitSemigroup le_rfl 2 2 3
    simpa [smul_eq_mul, mul_comm k 3] using (grepunitSemigroup 2 2 3).nsmul_mem h1 k

/-- Counterexample for omitting `gcd(r_b(i), a) = 1`: under the standing assumptions `b = 2`,
`n = 3`, `a = 3` (where `gcd(r_2(3), 3) = gcd(7, 3) = 1`), the intermediate submonoid
`S_3(2, 2) = 3ℕ` at `i = 2` is not a numerical semigroup, has Apéry set `{0}` with respect to its
multiplicity `3`, and its Apéry sum `0` differs from the formula value `18`. -/
theorem erratum_cor25_two_three_three :
    1 < 2 ∧ 1 < 3 ∧ 0 < 3 ∧ Nat.Coprime (Nat.baseRepunit 2 3) 3 ∧ 2 ≤ 2 ∧ 2 ≤ 3 ∧
      ¬ (grepunitSemigroup 2 2 3).IsNumericalSemigroup ∧
      (grepunitSemigroup 2 2 3).aperySet (grepunitSemigroup 2 2 3).numericalMultiplicity =
        ({0} : Set ℕ) ∧
      (∑ ω ∈ ({0} : Finset ℕ), ω) ≠
        ∑ j ∈ Finset.Icc 2 2, ((2 ^ 2 + 2 ^ (2 - (j - 1))) / 2) * grepunitGen 2 2 3 j := by
  have hnot : ¬ (grepunitSemigroup 2 2 3).IsNumericalSemigroup := by
    rw [isNumericalSemigroup_grepunitSemigroup_iff]
    decide
  have hmult : (grepunitSemigroup 2 2 3).numericalMultiplicity = 3 := by
    apply le_antisymm
    · exact AddSubmonoid.numericalMultiplicity_le
        ((mem_grepunitSemigroup_two_two_three_iff 3).mpr dvd_rfl) (by decide)
    · rw [numericalMultiplicity_eq_sInf]
      refine le_csInf ⟨3, (mem_grepunitSemigroup_two_two_three_iff 3).mpr dvd_rfl, by decide⟩ ?_
      rintro n ⟨hn, hpos⟩
      rw [mem_grepunitSemigroup_two_two_three_iff] at hn
      exact Nat.le_of_dvd hpos hn
  have hap : (grepunitSemigroup 2 2 3).aperySet 3 = ({0} : Set ℕ) := by
    ext ω
    rw [AddSubmonoid.mem_aperySet_iff_sub, mem_grepunitSemigroup_two_two_three_iff,
      mem_grepunitSemigroup_two_two_three_iff, Set.mem_singleton_iff]
    omega
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, hnot, ?_, by decide⟩
  rw [hmult, hap]

end AperySetSumAndErratum

section GenusFormulas

private lemma sum_Ico_one_pow (b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Ico 1 n, b ^ j = Nat.baseRepunit b n - 1 := by
  rw [baseRepunit_eq_sum_range, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot hn, pow_zero, zero_add]
  omega

private lemma sum_Icc_two_pow_sub (b : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Icc 2 n, b ^ (n - (j - 1)) = Nat.baseRepunit b n - 1 := by
  rw [← sum_Ico_one_pow b (by omega)]
  refine Finset.sum_bij (fun j _ ↦ n - (j - 1)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_Ico]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro k hk
    rw [Finset.mem_Ico] at hk
    refine ⟨n + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

private lemma sum_Icc_two_pow_add_mul_baseRepunit {b n : ℕ} (hb : 1 < b) (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Icc 2 n, (b ^ n + b ^ (n - (j - 1))) * Nat.baseRepunit b (j - 1) =
      Nat.baseRepunit b n * (Nat.baseRepunit b n - 1) := by
  have hb1 : (b : ℤ) - 1 ≠ 0 := by omega
  have hrep_ge1 : 1 ≤ Nat.baseRepunit b n := baseRepunit_pos (by omega) b
  have h1 :
      ∑ j ∈ Finset.Icc 2 n, b ^ (j - 1) = Nat.baseRepunit b n - 1 := by
    rw [← sum_Ico_one_pow b (by omega)]
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_Ico]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  have h1_int :
      ∑ j ∈ Finset.Icc 2 n, (b : ℤ) ^ (j - 1) = (Nat.baseRepunit b n : ℤ) - 1 := by
    have h := congrArg (Nat.cast (R := ℤ)) h1
    push_cast [hrep_ge1] at h
    exact h
  have h2_int :
      ∑ j ∈ Finset.Icc 2 n, (b : ℤ) ^ (n - (j - 1)) = (Nat.baseRepunit b n : ℤ) - 1 := by
    have h := congrArg (Nat.cast (R := ℤ)) (sum_Icc_two_pow_sub b hn)
    push_cast [hrep_ge1] at h
    exact h
  have hmul_int :
      ((b : ℤ) - 1) *
          ∑ j ∈ Finset.Icc 2 n,
            ((b : ℤ) ^ n + (b : ℤ) ^ (n - (j - 1))) * (Nat.baseRepunit b (j - 1) : ℤ) =
        ((b : ℤ) - 1) * ((Nat.baseRepunit b n : ℤ) * ((Nat.baseRepunit b n : ℤ) - 1)) := by
    rw [Finset.mul_sum]
    have hterm :
        ∑ j ∈ Finset.Icc 2 n,
            ((b : ℤ) - 1) *
              (((b : ℤ) ^ n + (b : ℤ) ^ (n - (j - 1))) * (Nat.baseRepunit b (j - 1) : ℤ)) =
          ∑ j ∈ Finset.Icc 2 n, ((b : ℤ) ^ n * (b : ℤ) ^ (j - 1) - (b : ℤ) ^ (n - (j - 1))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hsub := intCast_sub_one_mul_baseRepunit b (j - 1)
      have hpow : (b : ℤ) ^ (n - (j - 1)) * (b : ℤ) ^ (j - 1) = (b : ℤ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      linear_combination ((b : ℤ) ^ n + (b : ℤ) ^ (n - (j - 1))) * hsub + hpow
    rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, h1_int, h2_int]
    have hsub_n := intCast_sub_one_mul_baseRepunit b n
    linear_combination -((Nat.baseRepunit b n : ℤ) - 1) * hsub_n
  have hcancel := mul_left_cancel₀ hb1 hmul_int
  zify [hrep_ge1]
  exact hcancel

private lemma baseRepunit_mod_two_of_even {b : ℕ} (hb : b % 2 = 0) {n : ℕ} (hn : 1 ≤ n) :
    Nat.baseRepunit b n % 2 = 1 := by
  have heq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  rw [heq, Nat.baseRepunit_succ, Nat.add_mod, Nat.mul_mod, hb]
  simp

private lemma baseRepunit_mod_two_of_odd {b : ℕ} (hb : b % 2 = 1) (n : ℕ) :
    Nat.baseRepunit b n % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.baseRepunit_succ, Nat.add_mod, Nat.mul_mod, hb, ih]
    omega

/-- Selmer-type rational formula for the genus of `S_a(b, n)` under `1 < b`, `1 < n`, `0 < a`,
and `gcd(r_b(n), a) = 1`. -/
theorem numericalGenus_grepunitSemigroup_eq_sum {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    ((grepunitSemigroup b n a).numericalGenus : ℚ) =
      (∑ j ∈ Finset.Icc 2 n,
        (((b : ℚ) ^ n + (b : ℚ) ^ (n - (j - 1))) / 2) * (grepunitGen b n a j : ℚ)) /
          (grepunitGen b n a 1 : ℚ) -
        ((grepunitGen b n a 1 : ℚ) - 1) / 2 := by
  have hS := isNumericalSemigroup_grepunitSemigroup hcop
  have hm := numericalMultiplicity_grepunitSemigroup hb hn ha hS
  have hm_mem := AddSubmonoid.numericalMultiplicity_mem hS
  have hm_pos := AddSubmonoid.numericalMultiplicity_pos hS
  have hsel := AddSubmonoid.numericalGenus_cast_rat_eq hS hm_mem hm_pos
  rw [hsel, sum_aperySet_grepunitSemigroup_rat hb (by omega : 2 ≤ n) ha hcop, hm,
    ← grepunitGen_one b n a]

/-- Natural-number doubled genus identity
`2 * g(S_a(b, n)) = (n - 1) * b^n + (a_1 - 1) * a` for `1 < b`, `1 < n`, `0 < a`, and
`gcd(r_b(n), a) = 1`. -/
theorem two_mul_numericalGenus_grepunitSemigroup {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    2 * (grepunitSemigroup b n a).numericalGenus =
      (n - 1) * b ^ n + (grepunitGen b n a 1 - 1) * a := by
  have hS := isNumericalSemigroup_grepunitSemigroup hcop
  have hm := numericalMultiplicity_grepunitSemigroup hb hn ha hS
  have hm_mem := AddSubmonoid.numericalMultiplicity_mem hS
  have hm_pos := AddSubmonoid.numericalMultiplicity_pos hS
  have hsel := AddSubmonoid.two_mul_mul_numericalGenus_add hS hm_mem hm_pos
  have hsum_ap := congrArg (2 * ·)
    (sum_aperySet_grepunitSemigroup hb (by omega : 2 ≤ n) ha hcop)
  have htwo_sum :
      2 * ∑ j ∈ Finset.Icc 2 n, ((b ^ n + b ^ (n - (j - 1))) / 2) * grepunitGen b n a j =
        ∑ j ∈ Finset.Icc 2 n, (b ^ n + b ^ (n - (j - 1))) * grepunitGen b n a j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [← mul_assoc, Nat.mul_div_cancel' (two_dvd_pow_add_pow b (by omega) (by omega))]
  rw [htwo_sum] at hsum_ap
  set a1 := grepunitGen b n a 1
  have ha1_eq : a1 = Nat.baseRepunit b n := grepunitGen_one b n a
  have ha1_pos : 0 < a1 := grepunitGen_pos (by omega) b a 1
  have hexpand :
      ∑ j ∈ Finset.Icc 2 n, (b ^ n + b ^ (n - (j - 1))) * grepunitGen b n a j =
        ((n - 1) * b ^ n + (a1 - 1)) * a1 + a * (a1 * (a1 - 1)) := by
    have hgen_sum :
        ∑ j ∈ Finset.Icc 2 n, (b ^ n + b ^ (n - (j - 1))) * grepunitGen b n a j =
          (∑ j ∈ Finset.Icc 2 n, (b ^ n + b ^ (n - (j - 1)))) * a1 +
            a * ∑ j ∈ Finset.Icc 2 n, (b ^ n + b ^ (n - (j - 1))) * Nat.baseRepunit b (j - 1) := by
      have hterm :
          ∑ j ∈ Finset.Icc 2 n, (b ^ n + b ^ (n - (j - 1))) * grepunitGen b n a j =
            ∑ j ∈ Finset.Icc 2 n,
              ((b ^ n + b ^ (n - (j - 1))) * a1 +
                a * ((b ^ n + b ^ (n - (j - 1))) * Nat.baseRepunit b (j - 1))) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [grepunitGen_def, ← ha1_eq]
        ring
      rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hcard : (Finset.Icc 2 n).card = n - 1 := by
      rw [Nat.card_Icc]
      omega
    have hcoeff1 :
        ∑ j ∈ Finset.Icc 2 n, (b ^ n + b ^ (n - (j - 1))) = (n - 1) * b ^ n + (a1 - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, hcard, smul_eq_mul,
        sum_Icc_two_pow_sub b (by omega), ← ha1_eq]
    have hcoeff2 := sum_Icc_two_pow_add_mul_baseRepunit hb (by omega : 2 ≤ n)
    rw [← ha1_eq] at hcoeff2
    rw [hgen_sum, hcoeff1, hcoeff2]
  rw [hm, ← ha1_eq] at hsel
  rw [hm, ← ha1_eq] at hsum_ap
  rw [hsum_ap, hexpand] at hsel
  have hcancel1 : a1 * (2 * (grepunitSemigroup b n a).numericalGenus) + a1 * (a1 - 1) =
      a1 * ((n - 1) * b ^ n + (a1 - 1) * a) + a1 * (a1 - 1) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left ha1_pos (Nat.add_right_cancel hcancel1)

/-- Parity of the closed genus numerator: `2 ∣ (n - 1) * b^n + (a_1 - 1) * a` whenever
`gcd(r_b(n), a) = 1`. -/
theorem two_dvd_genus_numerator {b n a : ℕ} (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    2 ∣ (n - 1) * b ^ n + (grepunitGen b n a 1 - 1) * a := by
  rw [grepunitGen_one, Nat.dvd_iff_mod_eq_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · have hpow : b ^ n % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_pow (Nat.dvd_of_mod_eq_zero hb0) hn.ne')
      have hrep := baseRepunit_mod_two_of_even hb0 hn
      rw [Nat.add_mod, Nat.mul_mod, hpow, Nat.mul_mod (Nat.baseRepunit b n - 1)]
      have hsub : (Nat.baseRepunit b n - 1) % 2 = 0 := by omega
      rw [hsub]
      simp
    · have hpow : b ^ n % 2 = 1 := by
        rw [Nat.pow_mod, hb1, one_pow]
        simp
      have hrep := baseRepunit_mod_two_of_odd hb1 n
      have hrep_ge1 : 1 ≤ Nat.baseRepunit b n := baseRepunit_pos hn b
      rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
      · have hdvd_rep : 2 ∣ Nat.baseRepunit b n := Nat.dvd_of_mod_eq_zero (by omega)
        have ha_odd : a % 2 = 1 := by
          by_contra ha0
          have hdvd_a : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
          have hgcd := Nat.dvd_gcd hdvd_rep hdvd_a
          rw [hcop.gcd_eq_one] at hgcd
          exact absurd (Nat.dvd_one.mp hgcd) (by decide)
        have hn_sub : (n - 1) % 2 = 1 := by omega
        have hrep_sub : (Nat.baseRepunit b n - 1) % 2 = 1 := by omega
        rw [Nat.add_mod, Nat.mul_mod, hn_sub, hpow,
          Nat.mul_mod (Nat.baseRepunit b n - 1), hrep_sub, ha_odd]
      · have hn_sub : (n - 1) % 2 = 0 := by omega
        have hrep_sub : (Nat.baseRepunit b n - 1) % 2 = 0 := by omega
        rw [Nat.add_mod, Nat.mul_mod, hn_sub, hpow,
          Nat.mul_mod (Nat.baseRepunit b n - 1), hrep_sub]
        simp

/-- Closed natural-number formula for the genus of `S_a(b, n)`:
`g(S_a(b, n)) = ((n - 1) * b^n + (a_1 - 1) * a) / 2` when `1 < b`, `1 < n`, `0 < a`, and
`gcd(r_b(n), a) = 1`. -/
theorem numericalGenus_grepunitSemigroup {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    (grepunitSemigroup b n a).numericalGenus =
      ((n - 1) * b ^ n + (grepunitGen b n a 1 - 1) * a) / 2 := by
  rw [← two_mul_numericalGenus_grepunitSemigroup hb hn ha hcop, Nat.mul_div_right _ (by decide)]

/-- Closed rational formula for the genus of `S_a(b, n)` when `1 < b`, `1 < n`, `0 < a`, and
`gcd(r_b(n), a) = 1`. -/
theorem numericalGenus_grepunitSemigroup_rat {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    ((grepunitSemigroup b n a).numericalGenus : ℚ) =
      (((n : ℚ) - 1) * (b : ℚ) ^ n + ((grepunitGen b n a 1 : ℚ) - 1) * (a : ℚ)) / 2 := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_numericalGenus_grepunitSemigroup hb hn ha hcop)
  have ha1_le : 1 ≤ grepunitGen b n a 1 := grepunitGen_pos (by omega) b a 1
  push_cast [show 1 ≤ n by omega, ha1_le] at h
  linarith

/-- Geometric-sum form of the closed natural-number genus formula:
`g(S_a(b, n)) = ((n - 1) * b^n + a * ∑ j ∈ Ico 1 n, b^j) / 2` when `1 < b`, `1 < n`, `0 < a`,
and `gcd(r_b(n), a) = 1`. -/
theorem numericalGenus_grepunitSemigroup_sum_form {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    (grepunitSemigroup b n a).numericalGenus =
      ((n - 1) * b ^ n + a * ∑ j ∈ Finset.Ico 1 n, b ^ j) / 2 := by
  rw [numericalGenus_grepunitSemigroup hb hn ha hcop, grepunitGen_one,
    sum_Ico_one_pow b (by omega), mul_comm _ a]

/-- Rational geometric-sum form of the closed genus formula when `1 < b`, `1 < n`, `0 < a`, and
`gcd(r_b(n), a) = 1`. -/
theorem numericalGenus_grepunitSemigroup_sum_form_rat {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    ((grepunitSemigroup b n a).numericalGenus : ℚ) =
      (((n : ℚ) - 1) * (b : ℚ) ^ n + (a : ℚ) * ∑ j ∈ Finset.Ico 1 n, (b : ℚ) ^ j) / 2 := by
  have hsum :
      ∑ j ∈ Finset.Ico 1 n, (b : ℚ) ^ j = (Nat.baseRepunit b n : ℚ) - 1 := by
    have h := congrArg (Nat.cast (R := ℚ)) (sum_Ico_one_pow b (by omega : 1 ≤ n))
    push_cast [baseRepunit_pos (by omega : 0 < n) b] at h
    exact h
  rw [numericalGenus_grepunitSemigroup_rat hb hn ha hcop, grepunitGen_one, hsum]
  ring

/-- Joint satisfiability witness and concrete calculation for `(b, n, a) = (3, 4, 3)`:
`gcd(40, 3) = 1`, minimal generators `[40, 43, 52, 79]`, Apéry sum `7980`, and genus `180`. -/
theorem example_genus_three_three_four :
    1 < 3 ∧ 1 < 4 ∧ 0 < 3 ∧ Nat.Coprime (Nat.baseRepunit 3 4) 3 ∧
      [1, 2, 3, 4].map (grepunitGen 3 4 3) = [40, 43, 52, 79] ∧
      ∑ ω ∈ ((isNumericalSemigroup_grepunitSemigroup
          (by decide : Nat.Coprime (Nat.baseRepunit 3 4) 3)).finite_aperySet
            (grepunitSemigroup 3 4 3).numericalMultiplicity).toFinset, ω = 7980 ∧
      (grepunitSemigroup 3 4 3).numericalGenus = 180 := by
  have hb : 1 < 3 := by decide
  have hn : 1 < 4 := by decide
  have ha : 0 < 3 := by decide
  have hcop : Nat.Coprime (Nat.baseRepunit 3 4) 3 := by decide
  have hgens : [1, 2, 3, 4].map (grepunitGen 3 4 3) = [40, 43, 52, 79] := by decide
  have hsum :
      ∑ ω ∈ ((isNumericalSemigroup_grepunitSemigroup hcop).finite_aperySet
          (grepunitSemigroup 3 4 3).numericalMultiplicity).toFinset, ω = 7980 := by
    rw [sum_aperySet_grepunitSemigroup hb (by decide) ha hcop]
    decide
  have hgen : (grepunitSemigroup 3 4 3).numericalGenus = 180 := by
    rw [numericalGenus_grepunitSemigroup hb hn ha hcop]
    decide
  exact ⟨hb, hn, ha, hcop, hgens, hsum, hgen⟩

end GenusFormulas

end Papers.arxiv_2112_01106
