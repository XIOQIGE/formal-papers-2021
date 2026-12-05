module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hajime Kaneko and Thomas Stoll, "Products of integers with few nonzero digits", arXiv:2112.03077,
https://arxiv.org/abs/2112.03077. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_03077.DyadicBlocks

/-!
# Upper Bound for Odd Binary Products of Hamming Weight Three (`arXiv:2112.03077`)

Formalization of Section 4, Theorem 2, and the Section 2
`k = 3, ℓ = m = 2` infinite family (`L148`) from Hajime Kaneko and Thomas Stoll, *Products of
integers with few nonzero digits* (`main.tex`, `arXiv:2112.03077`).

## Main declarations

* Dyadic modular subset-sum helpers:
  `NumberTheory.FewNonzeroDigits.exists_subset_sum_two_pow_eq_two_pow`,
  `NumberTheory.FewNonzeroDigits.exists_subset_sum_two_pow_modEq`.
* The `k = 3, ℓ = m = 2` infinite family (`L148`) and boundary counterexample at `c = 1`:
  `NumberTheory.FewNonzeroDigits.popcount_two_pow_add_one_sq`,
  `NumberTheory.FewNonzeroDigits.popcount_two_pow_add_one_sq_iff`,
  `NumberTheory.FewNonzeroDigits.three_mul_three_popcount_eq_two`,
  `NumberTheory.FewNonzeroDigits.exists_ge_one_two_pow_add_one_sq_popcount_ne_three`,
  `NumberTheory.FewNonzeroDigits.infinite_popcount_mul_eq_three_two_two`.
* Theorem 2 and non-vacuity witnesses:
  `NumberTheory.FewNonzeroDigits.popcount_mul_eq_three_lt`,
  `NumberTheory.FewNonzeroDigits.popcount_mul_eq_three_witness_five_seven`,
  `NumberTheory.FewNonzeroDigits.popcount_mul_eq_three_witness_seven_seven`.

## Source correspondence

* `main.tex` (`arXiv:2112.03077`):
  * Section 2, `k = 3, ℓ = m = 2` infinite family (`L148`) —
    `popcount_two_pow_add_one_sq`, `popcount_two_pow_add_one_sq_iff`,
    `three_mul_three_popcount_eq_two`,
    `exists_ge_one_two_pow_add_one_sq_popcount_ne_three`,
    `infinite_popcount_mul_eq_three_two_two`
  * Section 2, Theorem (L150–156) & Section 4 (L243–438) —
    `popcount_mul_eq_three_lt`

## Formalization Notes

* Section 2 (`L148`) states that $a = b = 2^c + 1$ for $c \ge 1$ is an infinite solution set for
  $k = 3$ and $\ell = m = 2$. At $c = 1$, $a = b = 3$ satisfies $(3 \cdot 3).\mathrm{popcount} = 2$
  (`three_mul_three_popcount_eq_two`, `exists_ge_one_two_pow_add_one_sq_popcount_ne_three`), while
  the exact range for Hamming weight `3` is $c \ge 2$ (`popcount_two_pow_add_one_sq_iff`).
-/

public section

namespace NumberTheory.FewNonzeroDigits

/-! ### Dyadic subset-sum helpers -/

/-- Decreasing-greedy dyadic subset-sum lemma: if every exponent in `s` is at most `y` and
`2 ^ y ≤ ∑ u ∈ s, 2 ^ c u`, then some subset `B ⊆ s` sums to `2 ^ y`. -/
theorem exists_subset_sum_two_pow_eq_two_pow {ι : Type*}
    (s : Finset ι) (c : ι → ℕ) (y : ℕ) (hle : ∀ u ∈ s, c u ≤ y)
    (hsum : 2 ^ y ≤ ∑ u ∈ s, 2 ^ c u) :
    ∃ B ⊆ s, ∑ u ∈ B, 2 ^ c u = 2 ^ y := by
  classical
  let P := s.powerset.filter fun B ↦
    ∑ u ∈ B, 2 ^ c u ≤ 2 ^ y ∧ ∀ u ∈ B, ∀ v ∈ s \ B, c v ≤ c u
  have hP_ne : P.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset s), ?_, ?_⟩⟩
    · simp
    · intro u hu
      simp at hu
  obtain ⟨B, hBP, hBmax⟩ := Finset.exists_max_image P Finset.card hP_ne
  have hBmem := Finset.mem_filter.mp hBP
  have hBsub : B ⊆ s := Finset.mem_powerset.mp hBmem.1
  have hBsum : ∑ u ∈ B, 2 ^ c u ≤ 2 ^ y := hBmem.2.1
  have hBmono : ∀ u ∈ B, ∀ v ∈ s \ B, c v ≤ c u := hBmem.2.2
  rcases eq_or_lt_of_le hBsum with heq | hlt
  · exact ⟨B, hBsub, heq⟩
  · exfalso
    have hsdiff_ne : (s \ B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hs_eq : s = B := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hBsub
      rw [hs_eq] at hsum
      omega
    obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image (s \ B) c hsdiff_ne
    have hvs : v ∈ s := (Finset.mem_sdiff.mp hv_mem).1
    have hvB : v ∉ B := (Finset.mem_sdiff.mp hv_mem).2
    have hcv_dvd_B : 2 ^ c v ∣ ∑ u ∈ B, 2 ^ c u :=
      Finset.dvd_sum fun u hu ↦ Nat.pow_dvd_pow 2 (hBmono u hu v hv_mem)
    have hcv_dvd_y : 2 ^ c v ∣ 2 ^ y := Nat.pow_dvd_pow 2 (hle v hvs)
    obtain ⟨q₁, hq₁⟩ := hcv_dvd_B
    obtain ⟨q₂, hq₂⟩ := hcv_dvd_y
    have hq_lt : q₁ < q₂ := by
      by_contra hge
      have hle_q : q₂ ≤ q₁ := Nat.le_of_not_gt hge
      have hle_mul := Nat.mul_le_mul_left (2 ^ c v) hle_q
      omega
    have hsum_le : ∑ u ∈ insert v B, 2 ^ c u ≤ 2 ^ y := by
      rw [Finset.sum_insert hvB, hq₁, hq₂]
      have hstep : 1 + q₁ ≤ q₂ := by omega
      have hmul := Nat.mul_le_mul_left (2 ^ c v) hstep
      rw [Nat.mul_add, mul_one] at hmul
      omega
    have hmono' : ∀ u ∈ insert v B, ∀ w ∈ s \ insert v B, c w ≤ c u := by
      intro u hu w hw
      have hw_sdiff : w ∈ s \ B :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1, fun hwB ↦
          (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem hwB)⟩
      rcases Finset.mem_insert.mp hu with rfl | huB
      · exact hv_max w hw_sdiff
      · exact hBmono u huB w hw_sdiff
    have hmem' : insert v B ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hvs, hBsub⟩), hsum_le, hmono'⟩
    have hle_card := hBmax (insert v B) hmem'
    rw [Finset.card_insert_of_notMem hvB] at hle_card
    omega

/-- Modular dyadic subset-sum lemma: if every exponent in `s` is `< y`, `T < 2 ^ y`, and
`∑ u ∈ s, 2 ^ c u ≡ T [MOD 2 ^ y]`, then some subset `A ⊆ s` sums to `T`. -/
theorem exists_subset_sum_two_pow_modEq {ι : Type*}
    (y : ℕ) : ∀ (s : Finset ι) (c : ι → ℕ) (T : ℕ),
      (∀ u ∈ s, c u < y) → T < 2 ^ y → (∑ u ∈ s, 2 ^ c u) % 2 ^ y = T →
        ∃ A ⊆ s, ∑ u ∈ A, 2 ^ c u = T := by
  classical
  induction y with
  | zero =>
    intro s c T _ hT _
    have hT0 : T = 0 := by omega
    subst hT0
    exact ⟨∅, Finset.empty_subset s, by simp⟩
  | succ y ih =>
    intro s c T hlt hT hmod
    let sLt := s.filter fun u ↦ c u < y
    let sEq := s.filter fun u ↦ c u = y
    have hpart : s = sLt ∪ sEq := by
      ext u
      simp only [sLt, sEq, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hus
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (hlt u hus)) with h | h
        · exact Or.inl ⟨hus, h⟩
        · exact Or.inr ⟨hus, h⟩
      · rintro (⟨hus, _⟩ | ⟨hus, _⟩) <;> exact hus
    have hdisj : Disjoint sLt sEq := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [sLt, sEq, Finset.mem_filter] at hu1 hu2
      omega
    have hsum_split : ∑ u ∈ s, 2 ^ c u = ∑ u ∈ sLt, 2 ^ c u + ∑ u ∈ sEq, 2 ^ c u := by
      conv_lhs => rw [hpart]
      exact Finset.sum_union hdisj
    have hdvd_sEq : 2 ^ y ∣ ∑ u ∈ sEq, 2 ^ c u := by
      refine Finset.dvd_sum fun u hu ↦ ?_
      have hcu := (Finset.mem_filter.mp hu).2
      rw [hcu]
    have hmod_y : (∑ u ∈ sLt, 2 ^ c u) % 2 ^ y = T % 2 ^ y := by
      have hdvd_succ : 2 ^ y ∣ 2 ^ (y + 1) := Nat.pow_dvd_pow 2 (Nat.le_succ y)
      obtain ⟨r, hr⟩ := hdvd_sEq
      have h1 : (∑ u ∈ s, 2 ^ c u) % 2 ^ y = T % 2 ^ y := by
        rw [← hmod]
        exact (Nat.mod_mod_of_dvd _ hdvd_succ).symm
      rw [hsum_split, hr, Nat.add_mul_mod_self_left] at h1
      exact h1
    have hT0_lt : T % 2 ^ y < 2 ^ y := Nat.mod_lt T (Nat.two_pow_pos y)
    obtain ⟨A₀, hA₀_sub, hA₀_sum⟩ :=
      ih sLt c (T % 2 ^ y) (fun u hu ↦ (Finset.mem_filter.mp hu).2) hT0_lt hmod_y
    by_cases hT_small : T < 2 ^ y
    · rw [Nat.mod_eq_of_lt hT_small] at hA₀_sum
      exact ⟨A₀, hA₀_sub.trans (Finset.filter_subset _ _), hA₀_sum⟩
    · have h2y_le_T : 2 ^ y ≤ T := Nat.le_of_not_gt hT_small
      have hT_eq : T = T % 2 ^ y + 2 ^ y := by
        have h2y1 : 2 ^ (y + 1) = 2 * 2 ^ y := by rw [pow_succ']
        have hdiv : T / 2 ^ y = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        have hdm := Nat.div_add_mod T (2 ^ y)
        rw [hdiv, mul_one, add_comm] at hdm
        exact hdm.symm
      by_cases hsEq_ne : sEq.Nonempty
      · obtain ⟨u₀, hu₀⟩ := hsEq_ne
        have hu₀s : u₀ ∈ s := (Finset.mem_filter.mp hu₀).1
        have hu₀_eq : c u₀ = y := (Finset.mem_filter.mp hu₀).2
        have hu₀_not : u₀ ∉ A₀ := fun hmem ↦
          (Finset.mem_filter.mp (hA₀_sub hmem)).2.ne hu₀_eq
        refine ⟨insert u₀ A₀, Finset.insert_subset_iff.mpr
          ⟨hu₀s, hA₀_sub.trans (Finset.filter_subset _ _)⟩, ?_⟩
        rw [Finset.sum_insert hu₀_not, hu₀_eq, hA₀_sum, add_comm, ← hT_eq]
      · have hsEq_empty : sEq = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsEq_ne
        have hs_eq_sLt : s = sLt := by rw [hpart, hsEq_empty, Finset.union_empty]
        have hT_le_s : T ≤ ∑ u ∈ sLt, 2 ^ c u := by
          rw [← hs_eq_sLt, ← hmod]
          exact Nat.mod_le _ _
        have hrem_ge : 2 ^ y ≤ ∑ u ∈ sLt \ A₀, 2 ^ c u := by
          have hsdiff := Finset.sum_sdiff hA₀_sub (f := fun u ↦ 2 ^ c u)
          omega
        obtain ⟨B, hB_sub, hB_sum⟩ := exists_subset_sum_two_pow_eq_two_pow (sLt \ A₀) c y
          (fun u hu ↦ (Finset.mem_filter.mp (Finset.sdiff_subset hu)).2.le) hrem_ge
        have hdisj_AB : Disjoint A₀ B := by
          rw [Finset.disjoint_left]
          intro u huA huB
          exact (Finset.mem_sdiff.mp (hB_sub huB)).2 huA
        refine ⟨A₀ ∪ B, Finset.union_subset (hA₀_sub.trans (Finset.filter_subset _ _))
          (hB_sub.trans (Finset.sdiff_subset.trans (Finset.filter_subset _ _))), ?_⟩
        rw [Finset.sum_union hdisj_AB, hA₀_sum, hB_sum, ← hT_eq]

/-! ### The `k = 3, ℓ = m = 2` infinite family (`L148`) -/

/-- For `2 ≤ c`, `(2 ^ c + 1) ^ 2` has binary Hamming weight `3`. -/
theorem popcount_two_pow_add_one_sq {c : ℕ} (hc : 2 ≤ c) :
    ((2 ^ c + 1) * (2 ^ c + 1)).popcount = 3 := by
  have hsq : (2 ^ c + 1) * (2 ^ c + 1) = 1 + 2 ^ (c + 1) * (1 + 2 ^ (c - 1) * 1) := by
    have hpow : 2 ^ (c + 1) * 2 ^ (c - 1) = 2 ^ (2 * c) := by
      rw [← pow_add, show c + 1 + (c - 1) = 2 * c by omega]
    have h2c : 2 ^ (2 * c) = 2 ^ c * 2 ^ c := by rw [two_mul, pow_add]
    have hc1 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [pow_succ']
    calc
      (2 ^ c + 1) * (2 ^ c + 1) = 2 ^ c * 2 ^ c + 2 * 2 ^ c + 1 := by ring
      _ = 1 + (2 ^ (c + 1) + 2 ^ (2 * c)) := by rw [h2c, hc1]; ring
      _ = 1 + (2 ^ (c + 1) + 2 ^ (c + 1) * 2 ^ (c - 1)) := by rw [hpow]
      _ = 1 + 2 ^ (c + 1) * (1 + 2 ^ (c - 1) * 1) := by ring
  have h1 : (1 : ℕ) < 2 ^ (c + 1) := Nat.one_lt_pow (by omega) (by omega)
  have h2 : (1 : ℕ) < 2 ^ (c - 1) := Nat.one_lt_pow (by omega) (by omega)
  rw [hsq, popcount_add_mul_two_pow_eq h1, popcount_add_mul_two_pow_eq h2,
    Nat.popcount_one]

/-- Explicit `c = 1` counterexample showing `(2 ^ c + 1) ^ 2` need not have binary Hamming weight
`3`: `(3 * 3).popcount` equals `2`, not `3`. -/
theorem three_mul_three_popcount_eq_two : (3 * 3).popcount = 2 := by
  rw [show (3 : ℕ) * 3 = 1 + 2 ^ 3 * 1 by norm_num, popcount_add_mul_two_pow_eq (by norm_num),
    Nat.popcount_one]

/-- Quantified `c = 1` witness: `c = 1` satisfies `1 ≤ c`, `Odd (2 ^ c + 1)`, and
`(2 ^ c + 1).popcount = 2`, while `((2 ^ c + 1) ^ 2).popcount ≠ 3`. -/
theorem exists_ge_one_two_pow_add_one_sq_popcount_ne_three :
    ∃ c : ℕ, 1 ≤ c ∧ Odd (2 ^ c + 1) ∧ (2 ^ c + 1).popcount = 2 ∧
      ((2 ^ c + 1) * (2 ^ c + 1)).popcount ≠ 3 := by
  refine ⟨1, le_rfl, ⟨1, rfl⟩, ?_, ?_⟩
  · rw [show (2 ^ 1 + 1 : ℕ) = 1 + 2 ^ 1 * 1 by norm_num,
      popcount_add_mul_two_pow_eq (by norm_num), Nat.popcount_one]
  · rw [show (2 ^ 1 + 1 : ℕ) * (2 ^ 1 + 1) = 3 * 3 by norm_num, three_mul_three_popcount_eq_two]
    decide

/-- Exact characterization of `c ≥ 1` for which `(2 ^ c + 1) * (2 ^ c + 1)` has binary Hamming
weight `3`: this holds if and only if `2 ≤ c`. -/
theorem popcount_two_pow_add_one_sq_iff {c : ℕ} (hc : 1 ≤ c) :
    ((2 ^ c + 1) * (2 ^ c + 1)).popcount = 3 ↔ 2 ≤ c := by
  constructor
  · intro hpop
    by_contra hlt
    have hc1 : c = 1 := by omega
    subst hc1
    norm_num at hpop
    rw [three_mul_three_popcount_eq_two] at hpop
    omega
  · exact popcount_two_pow_add_one_sq

/-- Infinite solution family for `k = 3, ℓ = m = 2` via `(2 ^ c + 1, 2 ^ c + 1)` for `c ≥ 2`. -/
theorem infinite_popcount_mul_eq_three_two_two :
    {p : ℕ × ℕ | Odd p.1 ∧ Odd p.2 ∧ p.1.popcount = 2 ∧ p.2.popcount = 2 ∧
      (p.1 * p.2).popcount = 3}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ (2 ^ (k + 2) + 1, 2 ^ (k + 2) + 1)) ?_ ?_
  · intro k₁ k₂ hk
    have hfst : 2 ^ (k₁ + 2) + 1 = 2 ^ (k₂ + 2) + 1 := congrArg Prod.fst hk
    have hpow : 2 ^ (k₁ + 2) = 2 ^ (k₂ + 2) := by omega
    have hinj := Nat.pow_right_injective (by omega : 1 < 2) hpow
    omega
  · intro k
    have hodd : Odd (2 ^ (k + 2) + 1) :=
      (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
    have hpop2 : (2 ^ (k + 2) + 1).popcount = 2 := by
      rw [add_comm, show 2 ^ (k + 2) = 2 ^ (k + 2) * 1 by ring,
        popcount_add_mul_two_pow_eq (by exact Nat.one_lt_pow (by omega) (by omega)),
        Nat.popcount_one]
    exact ⟨hodd, hodd, hpop2, hpop2, popcount_two_pow_add_one_sq (by omega)⟩

/-! ### Auxiliary lemmas for Theorem 2 -/

private lemma exists_two_pow_add_two_pow_of_odd_popcount_eq_three {n : ℕ}
    (hn : Odd n) (hpop : n.popcount = 3) :
    ∃ y x : ℕ, 0 < y ∧ y < x ∧ n = 1 + 2 ^ y + 2 ^ x := by
  refine ⟨aExp n 1, aExp n 2, aExp_pos_of_odd hn (by omega) (by omega),
    aExp_lt (by omega) (by omega), ?_⟩
  have hsum := sum_range_two_pow_aExp n
  rw [hpop, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    aExp_zero_of_odd hn, pow_zero] at hsum
  omega

private lemma eq_add_two_pow_of_lt_pow {y x c₀ q : ℕ} (hyx : y < x)
    (heq : 2 ^ y + 2 ^ x = 2 ^ c₀ + 2 ^ (c₀ + 1) * q) :
    y = c₀ ∧ 2 ^ x = 2 ^ (c₀ + 1) * q := by
  have h1 : 2 ^ y * (1 + 2 ^ (x - y)) = 2 ^ c₀ * (1 + 2 * q) := by
    have hpow : 2 ^ y * 2 ^ (x - y) = 2 ^ x := by
      rw [← pow_add, Nat.add_sub_of_le hyx.le]
    have hc1 : 2 ^ (c₀ + 1) = 2 ^ c₀ * 2 := by rw [pow_succ]
    calc
      2 ^ y * (1 + 2 ^ (x - y)) = 2 ^ y + 2 ^ x := by rw [mul_add, mul_one, hpow]
      _ = 2 ^ c₀ + 2 ^ (c₀ + 1) * q := heq
      _ = 2 ^ c₀ * (1 + 2 * q) := by rw [hc1]; ring
  have hodd1 : Odd (1 + 2 ^ (x - y)) := by
    rw [add_comm]
    exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
  have hodd2 : Odd (1 + 2 * q) := ⟨q, by omega⟩
  have hyc₀ : y = c₀ := by
    rcases lt_trichotomy y c₀ with hlt | heq_c | hgt
    · have hdvd1 : 2 ^ (y + 1) ∣ 2 ^ c₀ * (1 + 2 * q) :=
        dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hlt) _
      rw [← h1, pow_succ] at hdvd1
      have hdvd_odd : 2 ∣ 1 + 2 ^ (x - y) :=
        (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos y)).mp hdvd1
      exact absurd hdvd_odd ((Nat.not_even_iff_odd.mpr hodd1).imp even_iff_two_dvd.mpr)
    · exact heq_c
    · have hdvd2 : 2 ^ (c₀ + 1) ∣ 2 ^ y * (1 + 2 ^ (x - y)) :=
        dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hgt) _
      rw [h1, pow_succ] at hdvd2
      have hdvd_odd : 2 ∣ 1 + 2 * q :=
        (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos c₀)).mp hdvd2
      exact absurd hdvd_odd ((Nat.not_even_iff_odd.mpr hodd2).imp even_iff_two_dvd.mpr)
  subst hyc₀
  omega

private lemma mul_lt_two_pow_four_mul_sub_thirteen {ℓ m a b : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hlm : 6 ≤ ℓ * m) (ha : a.popcount = ℓ) (hb : b.popcount = m)
    (hsum : aExp a (ℓ - 1) + aExp b (m - 1) ≤ 4 * (ℓ * m) - 15) :
    a * b < 2 ^ (4 * ℓ * m - 13) := by
  have ha_lt : a < 2 ^ (1 + aExp a (ℓ - 1)) := by
    rw [← ha]
    exact lt_two_pow_one_add_aExp_last (by omega)
  have hb_lt : b < 2 ^ (1 + aExp b (m - 1)) := by
    rw [← hb]
    exact lt_two_pow_one_add_aExp_last (by omega)
  calc
    a * b < 2 ^ (1 + aExp a (ℓ - 1)) * 2 ^ (1 + aExp b (m - 1)) :=
      Nat.mul_lt_mul_of_lt_of_lt ha_lt hb_lt
    _ = 2 ^ (2 + aExp a (ℓ - 1) + aExp b (m - 1)) := by
      rw [← pow_add, show 1 + aExp a (ℓ - 1) + (1 + aExp b (m - 1)) =
        2 + aExp a (ℓ - 1) + aExp b (m - 1) by omega]
    _ ≤ 2 ^ (4 * ℓ * m - 13) := by
      refine Nat.pow_le_pow_right (by omega) ?_
      have hmul4 : 4 * ℓ * m = 4 * (ℓ * m) := mul_assoc 4 ℓ m
      omega

private lemma six_le_mul_of_le_max {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m)
    (hmax : 3 ≤ max ℓ m) : 6 ≤ ℓ * m := by
  rcases le_max_iff.mp hmax with hℓ3 | hm3
  · exact le_trans (by omega) (Nat.mul_le_mul hℓ3 hm)
  · exact le_trans (by omega) (Nat.mul_le_mul hℓ hm3)

private lemma popcount_mul_eq_three_lt_of_aExp_one_lt {ℓ m a b : ℕ}
    (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) (hmax : 3 ≤ max ℓ m)
    (ha_odd : Odd a) (hb_odd : Odd b) (ha : a.popcount = ℓ) (hb : b.popcount = m)
    (hab : (a * b).popcount = 3) (h1 : aExp a 1 < aExp b 1) :
    a * b < 2 ^ (4 * ℓ * m - 13) := by
  have hlm6 : 6 ≤ ℓ * m := six_le_mul_of_le_max hℓ hm hmax
  obtain ⟨y, x, -, hyx, hab_eq⟩ :=
    exists_two_pow_add_two_pow_of_odd_popcount_eq_three (ha_odd.mul hb_odd) hab
  have hmul_off := mul_eq_one_add_sum_offOrigin ha_odd hb_odd
  rw [ha, hb] at hmul_off
  let Λ := (offOrigin ℓ m).erase (1, 0)
  have hp10_mem : (1, 0) ∈ offOrigin ℓ m := by
    rw [mem_offOrigin]
    exact ⟨by omega, by omega, by simp⟩
  have hsplit : 2 ^ y + 2 ^ x =
      2 ^ aExp a 1 + ∑ u ∈ Λ, 2 ^ (aExp a u.1 + aExp b u.2) := by
    have hsum_er := Finset.add_sum_erase (offOrigin ℓ m)
      (fun u : ℕ × ℕ ↦ 2 ^ (aExp a u.1 + aExp b u.2)) hp10_mem
    have h0 : aExp a 1 + aExp b 0 = aExp a 1 := by rw [aExp_zero_of_odd hb_odd, add_zero]
    rw [h0] at hsum_er
    change 2 ^ aExp a 1 + ∑ u ∈ Λ, 2 ^ (aExp a u.1 + aExp b u.2) =
      ∑ u ∈ offOrigin ℓ m, 2 ^ (aExp a u.1 + aExp b u.2) at hsum_er
    omega
  have hexp_ge : ∀ u ∈ Λ, aExp a 1 + 1 ≤ aExp a u.1 + aExp b u.2 := by
    intro ⟨i, j⟩ hu
    have hu' := Finset.mem_erase.mp hu
    have hne : (i, j) ≠ (1, 0) := hu'.1
    have hmem := (mem_offOrigin.mp hu'.2)
    dsimp only at hmem ⊢
    by_cases hj : j = 0
    · have hi0 : i ≠ 0 := by
        intro hi
        subst hi; subst hj
        exact hmem.2.2 rfl
      have hi1 : i ≠ 1 := by
        intro hi
        subst hi; subst hj
        exact hne rfl
      have h2i : 2 ≤ i := by omega
      have hlt_a : aExp a 1 < aExp a i := aExp_lt (by omega) (by rw [ha]; exact hmem.1)
      omega
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
      have hle_b : aExp b 1 ≤ aExp b j := aExp_le hj1 (by rw [hb]; exact hmem.2.1)
      omega
  have hdvd_rem : 2 ^ (aExp a 1 + 1) ∣ ∑ u ∈ Λ, 2 ^ (aExp a u.1 + aExp b u.2) :=
    Finset.dvd_sum fun u hu ↦ Nat.pow_dvd_pow 2 (hexp_ge u hu)
  obtain ⟨q, hq⟩ := hdvd_rem
  have h2x_eq : 2 ^ x = ∑ u ∈ Λ, 2 ^ (aExp a u.1 + aExp b u.2) := by
    rw [hq] at hsplit ⊢
    exact (eq_add_two_pow_of_lt_pow hyx hsplit).2
  have hℓ3 : 3 ≤ ℓ := by
    by_contra hlt_ℓ
    have hℓ2 : ℓ = 2 := by omega
    have hΛ_eq : Λ = Finset.range 2 ×ˢ Finset.Ico 1 m := by
      ext ⟨i, j⟩
      simp only [Λ, Finset.mem_erase, mem_offOrigin, Finset.mem_product, Finset.mem_range,
        Finset.mem_Ico, ne_eq, Prod.mk.injEq]
      omega
    have hprod_eq : 2 ^ x = (2 ^ aExp a 0 + 2 ^ aExp a 1) *
        ∑ j ∈ Finset.Ico 1 m, 2 ^ aExp b j := by
      rw [h2x_eq, hΛ_eq, Finset.sum_product]
      have hsum2 : ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.Ico 1 m, 2 ^ (aExp a i + aExp b j) =
          (∑ i ∈ Finset.range 2, 2 ^ aExp a i) * ∑ j ∈ Finset.Ico 1 m, 2 ^ aExp b j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add]
      rw [hsum2, Finset.sum_range_succ, Finset.sum_range_one]
    have hodd_fac : Odd (2 ^ aExp a 0 + 2 ^ aExp a 1) := by
      rw [aExp_zero_of_odd ha_odd, pow_zero, add_comm]
      have ha1_pos : 0 < aExp a 1 := aExp_pos_of_odd ha_odd (by omega) (by rw [ha]; omega)
      exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
    have hdvd_fac : 2 ^ aExp a 0 + 2 ^ aExp a 1 ∣ 2 ^ x := ⟨_, hprod_eq⟩
    have heq1 := (odd_dvd_two_pow_iff hodd_fac).mp hdvd_fac
    have ha1_pos : 0 < 2 ^ aExp a 1 := Nat.two_pow_pos _
    rw [aExp_zero_of_odd ha_odd, pow_zero] at heq1
    omega
  have hΛ_card : Λ.card = ℓ * m - 2 := by
    rw [Finset.card_erase_of_mem hp10_mem, card_offOrigin]
    omega
  have hpop_Λ : (∑ u ∈ Λ, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1 := by
    rw [← h2x_eq, Nat.popcount_two_pow]
  have htop_mem : (ℓ - 1, m - 1) ∈ Λ := by
    rw [Finset.mem_erase, mem_offOrigin]
    exact ⟨fun h ↦ by have := congrArg Prod.fst h; omega,
      by omega, by omega, fun h ↦ by have := congrArg Prod.fst h; omega⟩
  have h20_mem : (2, 0) ∈ Λ := by
    rw [Finset.mem_erase, mem_offOrigin]
    exact ⟨by simp, by omega, by omega, by simp⟩
  have h01_mem : (0, 1) ∈ Λ := by
    rw [Finset.mem_erase, mem_offOrigin]
    exact ⟨by simp, by omega, by omega, by simp⟩
  have hΛ_ne : Λ.Nonempty := ⟨(2, 0), h20_mem⟩
  let c : ℕ × ℕ → ℕ := fun u ↦ aExp a u.1 + aExp b u.2
  have hkey20 := (abs_le.mp (keylemma hΛ_ne c hpop_Λ htop_mem h20_mem)).2
  have hkey01 := (abs_le.mp (keylemma hΛ_ne c hpop_Λ htop_mem h01_mem)).2
  have hmax_Λ : max (0 : ℤ) (-2 + (Λ.card : ℤ)) = (ℓ * m : ℤ) - 4 := by
    rw [hΛ_card]
    omega
  rw [hmax_Λ] at hkey20 hkey01
  dsimp only [c] at hkey20 hkey01
  rw [aExp_zero_of_odd hb_odd, add_zero] at hkey20
  rw [aExp_zero_of_odd ha_odd, zero_add] at hkey01
  have ha2_top : aExp a 2 ≤ aExp a (ℓ - 1) := aExp_le (by omega) (by rw [ha]; omega)
  have hb1_top : aExp b 1 ≤ aExp b (m - 1) := aExp_le (by omega) (by rw [hb]; omega)
  have h_top_20 : aExp a (ℓ - 1) + aExp b (m - 1) ≤ aExp a 2 + (ℓ * m - 4) := by omega
  have h_top_01 : aExp a (ℓ - 1) + aExp b (m - 1) ≤ aExp b 1 + (ℓ * m - 4) := by omega
  have hmin_le : min (aExp a 2) (aExp b 1) ≤ ℓ * m - 4 := by
    rcases le_total (aExp a 2) (aExp b 1) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  have htop_le : aExp a (ℓ - 1) + aExp b (m - 1) ≤ 2 * (ℓ * m) - 8 := by omega
  exact mul_lt_two_pow_four_mul_sub_thirteen (by omega) (by omega) hlm6 ha hb (by omega)

private lemma aExp_succ_sub_le_of_popcount_mul_eq_three {ℓ m a b τ : ℕ}
    (hm : 2 ≤ m) (hlm : 6 ≤ ℓ * m) (ha : a.popcount = ℓ) (hb : b.popcount = m)
    (hab : (a * b).popcount = 3) (hτ1_lt : τ + 1 < ℓ) (hb_lt_bd : b < 2 ^ (ℓ * m - 3)) :
    aExp a (τ + 1) - aExp a τ ≤ ℓ * m - 3 := by
  by_contra hgt
  have hgap : aExp a τ + (ℓ * m - 2) ≤ aExp a (τ + 1) := by omega
  let a' := ∑ i ∈ Finset.range (τ + 1), 2 ^ aExp a i
  let a'' := ∑ i ∈ Finset.Ico (τ + 1) ℓ, 2 ^ (aExp a i - aExp a (τ + 1))
  have ha_split : a = a' + 2 ^ aExp a (τ + 1) * a'' := by
    have hrange : a = ∑ i ∈ Finset.range ℓ, 2 ^ aExp a i := by
      rw [← ha, sum_range_two_pow_aExp]
    have hsum_part : ∑ i ∈ Finset.range ℓ, 2 ^ aExp a i =
        ∑ i ∈ Finset.range (τ + 1), 2 ^ aExp a i +
          ∑ i ∈ Finset.Ico (τ + 1) ℓ, 2 ^ aExp a i := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : τ + 1 ≤ ℓ)]
    have hmul_tail : 2 ^ aExp a (τ + 1) * a'' =
        ∑ i ∈ Finset.Ico (τ + 1) ℓ, 2 ^ aExp a i := by
      dsimp only [a'']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_ico := Finset.mem_Ico.mp hi
      have hle_exp : aExp a (τ + 1) ≤ aExp a i :=
        aExp_le hi_ico.1 (by rw [ha]; exact hi_ico.2)
      rw [← pow_add, Nat.add_sub_of_le hle_exp]
    conv_lhs => rw [hrange, hsum_part, ← hmul_tail]
  have ha'_lt : a' < 2 ^ (1 + aExp a τ) := by
    dsimp only [a']
    have hinj : ∀ i ∈ Finset.range (τ + 1), ∀ j ∈ Finset.range (τ + 1),
        aExp a i = aExp a j → i = j := fun i hi j hj heq ↦
      (aExp_strictMonoOn a).injOn
        (by rw [ha]; exact lt_of_lt_of_le (Finset.mem_range.mp hi) (by omega))
        (by rw [ha]; exact lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega)) heq
    rw [← Finset.sum_image hinj]
    refine Nat.geomSum_lt (by decide) fun k hk ↦ ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have hi_lt := Finset.mem_range.mp hi
    have hle_exp : aExp a i ≤ aExp a τ := aExp_le (by omega) (by rw [ha]; omega)
    omega
  have ha'b_lt : a' * b < 2 ^ aExp a (τ + 1) := by
    calc
      a' * b < 2 ^ (1 + aExp a τ) * 2 ^ (ℓ * m - 3) :=
        Nat.mul_lt_mul_of_lt_of_lt ha'_lt hb_lt_bd
      _ = 2 ^ (aExp a τ + (ℓ * m - 2)) := by
        rw [← pow_add, show 1 + aExp a τ + (ℓ * m - 3) = aExp a τ + (ℓ * m - 2) by omega]
      _ ≤ 2 ^ aExp a (τ + 1) := Nat.pow_le_pow_right (by omega) hgap
  have hpop_split : (a * b).popcount = (a' * b).popcount + (a'' * b).popcount := by
    rw [ha_split, Nat.add_mul, mul_assoc]
    exact popcount_add_mul_two_pow_eq ha'b_lt
  have ha'_pos : 0 < a' := by
    have h0 : 2 ^ aExp a 0 ≤ a' :=
      Finset.single_le_sum (f := fun i ↦ 2 ^ aExp a i) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    exact lt_of_lt_of_le (Nat.two_pow_pos _) h0
  have ha''_pos : 0 < a'' := by
    have h0 : 2 ^ (aExp a (τ + 1) - aExp a (τ + 1)) ≤ a'' :=
      Finset.single_le_sum (f := fun i ↦ 2 ^ (aExp a i - aExp a (τ + 1)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Ico.mpr ⟨le_rfl, hτ1_lt⟩)
    exact lt_of_lt_of_le (Nat.two_pow_pos _) h0
  have hpop_a'b : 2 ≤ (a' * b).popcount := popcount_mul_ge_two ha'_pos (by rw [hb]; exact hm)
  have hpop_a''b : 2 ≤ (a'' * b).popcount := popcount_mul_ge_two ha''_pos (by rw [hb]; exact hm)
  omega

private lemma popcount_mul_eq_three_lt_of_case1 {ℓ m a b y x : ℕ}
    (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) (hmax : 3 ≤ max ℓ m)
    (hb_odd : Odd b) (ha : a.popcount = ℓ) (hb : b.popcount = m)
    (hab : (a * b).popcount = 3) (h1eq : aExp a 1 = aExp b 1)
    {Ξ₁ Ξ₂ : Finset (ℕ × ℕ)} (h₁ : Ξ₁ ⊆ offOrigin ℓ m) (h₂ : Ξ₂ ⊆ offOrigin ℓ m)
    (hdisj : Disjoint Ξ₁ Ξ₂) (hunion : Ξ₁ ∪ Ξ₂ = offOrigin ℓ m)
    (hsum₁ : ∑ u ∈ Ξ₁, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ y)
    (hsum₂ : ∑ u ∈ Ξ₂, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ x)
    (h10 : (1, 0) ∈ Ξ₁) (htop : (ℓ - 1, m - 1) ∈ Ξ₂)
    {i₀ : ℕ} (hi₀ℓ : i₀ < ℓ) (hi₀ : (i₀, 0) ∈ Ξ₂) :
    a * b < 2 ^ (4 * ℓ * m - 13) := by
  have hlm6 : 6 ≤ ℓ * m := six_le_mul_of_le_max hℓ hm hmax
  have hcard_le : ∀ Ξ : Finset (ℕ × ℕ), Ξ ⊆ offOrigin ℓ m → Ξ.Nonempty →
      (∃ u, u ∈ offOrigin ℓ m ∧ u ∉ Ξ) →
      (∑ u ∈ Ξ, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1 →
      ∀ u ∈ Ξ, ∀ v ∈ Ξ,
        (aExp a u.1 + aExp b u.2 : ℤ) - (aExp a v.1 + aExp b v.2 : ℤ) ≤ (ℓ * m : ℤ) - 4 := by
    intro Ξ hΞ hne ⟨w, hw_off, hw_not⟩ hpop u hu v hv
    have hsub : Ξ ⊆ (offOrigin ℓ m).erase w := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hw_not (heq ▸ hz), hΞ hz⟩
    have hcard : Ξ.card ≤ ℓ * m - 2 := by
      calc
        Ξ.card ≤ ((offOrigin ℓ m).erase w).card := Finset.card_le_card hsub
        _ = (offOrigin ℓ m).card - 1 := Finset.card_erase_of_mem hw_off
        _ = ℓ * m - 2 := by rw [card_offOrigin]; omega
    have hkey := keylemma hne (fun z : ℕ × ℕ ↦ aExp a z.1 + aExp b z.2) hpop hu hv
    have hle := (abs_le.mp hkey).2
    omega
  have hpop₁ : (∑ u ∈ Ξ₁, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1 := by
    rw [hsum₁, Nat.popcount_two_pow]
  have hpop₂ : (∑ u ∈ Ξ₂, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1 := by
    rw [hsum₂, Nat.popcount_two_pow]
  have hnot₁ : ∃ w, w ∈ offOrigin ℓ m ∧ w ∉ Ξ₁ :=
    ⟨(ℓ - 1, m - 1), h₂ htop, fun hm_mem ↦ Finset.disjoint_left.mp hdisj hm_mem htop⟩
  have hnot₂ : ∃ w, w ∈ offOrigin ℓ m ∧ w ∉ Ξ₂ :=
    ⟨(1, 0), h₁ h10, fun hm_mem ↦ Finset.disjoint_left.mp hdisj h10 hm_mem⟩
  have hbd₁ := hcard_le Ξ₁ h₁ ⟨(1, 0), h10⟩ hnot₁ hpop₁
  have hbd₂ := hcard_le Ξ₂ h₂ ⟨(ℓ - 1, m - 1), htop⟩ hnot₂ hpop₂
  have h35_raw := hbd₂ (ℓ - 1, m - 1) htop (i₀, 0) hi₀
  dsimp only at h35_raw
  rw [aExp_zero_of_odd hb_odd, Nat.cast_zero, add_zero] at h35_raw
  have hai₀_top : aExp a i₀ ≤ aExp a (ℓ - 1) := aExp_le (by omega) (by rw [ha]; omega)
  have hbm1_le : aExp b (m - 1) ≤ ℓ * m - 4 := by omega
  have ha1_le_bm1 : aExp a 1 ≤ aExp b (m - 1) := by
    rw [h1eq]
    exact aExp_le (by omega) (by rw [hb]; omega)
  have ha1_le : aExp a 1 ≤ ℓ * m - 4 := ha1_le_bm1.trans hbm1_le
  have hb_lt_bd : b < 2 ^ (ℓ * m - 3) := by
    have hb_lt : b < 2 ^ (1 + aExp b (m - 1)) := by
      rw [← hb]
      exact lt_two_pow_one_add_aExp_last (by omega)
    have hpow : 2 ^ (1 + aExp b (m - 1)) ≤ 2 ^ (ℓ * m - 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact hb_lt.trans_le hpow
  let A₁ := (Finset.Ico 1 ℓ).filter fun i ↦ aExp a i ≤ aExp a 1 + (ℓ * m - 4)
  have hA₁_ne : A₁.Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, by omega⟩⟩
  set τ := A₁.max' hA₁_ne
  have hτ_mem := Finset.mem_filter.mp (Finset.max'_mem A₁ hA₁_ne)
  have hτ_ico := Finset.mem_Ico.mp hτ_mem.1
  have hτ_1 : 1 ≤ τ := hτ_ico.1
  have hτ_lt : τ < ℓ := hτ_ico.2
  have hτ_le : aExp a τ ≤ aExp a 1 + (ℓ * m - 4) := hτ_mem.2
  have h36 : aExp a τ - aExp a 1 ≤ ℓ * m - 4 := by omega
  by_cases hτ_last : τ = ℓ - 1
  · have ha_last_le : aExp a (ℓ - 1) ≤ aExp a 1 + (ℓ * m - 4) := by
      rw [← hτ_last]
      exact hτ_mem.2
    have ha_lt : a < 2 ^ (2 * ℓ * m - 7) := by
      have ha0 : a < 2 ^ (1 + aExp a (ℓ - 1)) := by
        rw [← ha]
        exact lt_two_pow_one_add_aExp_last (by omega)
      have hpow : 2 ^ (1 + aExp a (ℓ - 1)) ≤ 2 ^ (2 * ℓ * m - 7) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have hmul2 : 2 * ℓ * m = 2 * (ℓ * m) := mul_assoc 2 ℓ m
        omega
      exact ha0.trans_le hpow
    calc
      a * b < 2 ^ (2 * ℓ * m - 7) * 2 ^ (ℓ * m - 3) :=
        Nat.mul_lt_mul_of_lt_of_lt ha_lt hb_lt_bd
      _ = 2 ^ ((2 * ℓ * m - 7) + (ℓ * m - 3)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (4 * ℓ * m - 13) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have hmul2 : 2 * ℓ * m = 2 * (ℓ * m) := mul_assoc 2 ℓ m
        have hmul4 : 4 * ℓ * m = 4 * (ℓ * m) := mul_assoc 4 ℓ m
        omega
  · have hτ1_lt : τ + 1 < ℓ := by omega
    have hτ1_not : τ + 1 ∉ A₁ := fun hmem ↦ by
      have hle := Finset.le_max' A₁ (τ + 1) hmem
      omega
    have hτ1_gt : aExp a 1 + (ℓ * m - 4) < aExp a (τ + 1) := by
      by_contra hle
      exact hτ1_not (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, hτ1_lt⟩, Nat.le_of_not_gt hle⟩)
    have hτ1_not_Ξ₁ : (τ + 1, 0) ∉ Ξ₁ := by
      intro hmem
      have hbd := hbd₁ (τ + 1, 0) hmem (1, 0) h10
      dsimp only at hbd
      rw [aExp_zero_of_odd hb_odd, Nat.cast_zero, add_zero, add_zero] at hbd
      omega
    have hτ1_Ξ₂ : (τ + 1, 0) ∈ Ξ₂ := by
      have hmem_off : (τ + 1, 0) ∈ offOrigin ℓ m := by
        rw [mem_offOrigin]
        exact ⟨hτ1_lt, by omega, by simp⟩
      rw [← hunion] at hmem_off
      rcases Finset.mem_union.mp hmem_off with h | h
      · exact absurd h hτ1_not_Ξ₁
      · exact h
    have h37_raw := hbd₂ (ℓ - 1, m - 1) htop (τ + 1, 0) hτ1_Ξ₂
    dsimp only at h37_raw
    rw [aExp_zero_of_odd hb_odd, Nat.cast_zero, add_zero] at h37_raw
    have h37 : aExp a (ℓ - 1) + aExp b (m - 1) - aExp a (τ + 1) ≤ ℓ * m - 4 := by omega
    have h38 := aExp_succ_sub_le_of_popcount_mul_eq_three hm hlm6 ha hb hab hτ1_lt hb_lt_bd
    have hsum_top : aExp a (ℓ - 1) + aExp b (m - 1) ≤ 4 * (ℓ * m) - 15 := by
      have ha1_le_τ : aExp a 1 ≤ aExp a τ := aExp_le hτ_1 (by rw [ha]; exact hτ_lt)
      have hτ_le_τ1 : aExp a τ ≤ aExp a (τ + 1) :=
        aExp_le (Nat.le_succ τ) (by rw [ha]; exact hτ1_lt)
      have hτ1_le_last : aExp a (τ + 1) ≤ aExp a (ℓ - 1) + aExp b (m - 1) := by
        have h1 := aExp_le (by omega : τ + 1 ≤ ℓ - 1) (by rw [ha]; omega)
        omega
      omega
    exact mul_lt_two_pow_four_mul_sub_thirteen (by omega) (by omega) hlm6 ha hb hsum_top

private lemma greedy_split_of_le_two_bitExp_one {ℓ m a b y x : ℕ}
    (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) (ha_odd : Odd a) (hb_odd : Odd b)
    (ha : a.popcount = ℓ) (hb : b.popcount = m) (h1eq : aExp a 1 = aExp b 1)
    (hyx : y < x) (hy_ge : aExp a 1 + 1 ≤ y)
    (hsum_off : ∑ u ∈ offOrigin ℓ m, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ y + 2 ^ x) :
    ∃ Ξ₁ Ξ₂ : Finset (ℕ × ℕ),
      Ξ₁ ⊆ offOrigin ℓ m ∧ Ξ₂ ⊆ offOrigin ℓ m ∧
      Disjoint Ξ₁ Ξ₂ ∧ Ξ₁ ∪ Ξ₂ = offOrigin ℓ m ∧
      ∑ u ∈ Ξ₁, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ y ∧
      ∑ u ∈ Ξ₂, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ x ∧
      (1, 0) ∈ Ξ₁ ∧ (0, 1) ∈ Ξ₁ := by
  have hp10_mem : (1, 0) ∈ offOrigin ℓ m := by
    rw [mem_offOrigin]; exact ⟨by omega, by omega, by simp⟩
  have hp01_mem : (0, 1) ∈ offOrigin ℓ m := by
    rw [mem_offOrigin]; exact ⟨by omega, by omega, by simp⟩
  have hexp_gt_a1 : ∀ u ∈ offOrigin ℓ m, u ≠ (1, 0) → u ≠ (0, 1) →
      aExp a 1 + 1 ≤ aExp a u.1 + aExp b u.2 := by
    intro ⟨i, j⟩ hu h10 h01
    have hmem := mem_offOrigin.mp hu
    dsimp only at hmem ⊢
    rcases eq_or_ne i 0 with rfl | hi0
    · have hj0 : j ≠ 0 := fun h ↦ hmem.2.2 (by simp [h])
      have hj1 : j ≠ 1 := fun h ↦ h01 (by simp [h])
      have hlt_b : aExp b 1 < aExp b j := aExp_lt (by omega) (by rw [hb]; exact hmem.2.1)
      omega
    · rcases eq_or_ne j 0 with rfl | hj0
      · have hi1 : i ≠ 1 := fun h ↦ h10 (by simp [h])
        have hlt_a : aExp a 1 < aExp a i := aExp_lt (by omega) (by rw [ha]; exact hmem.1)
        omega
      · have hle_a : aExp a 1 ≤ aExp a i :=
          aExp_le (Nat.pos_of_ne_zero hi0) (by rw [ha]; exact hmem.1)
        have hb1_pos : 0 < aExp b 1 := aExp_pos_of_odd hb_odd (by omega) (by rw [hb]; omega)
        have hle_b : aExp b 1 ≤ aExp b j :=
          aExp_le (Nat.pos_of_ne_zero hj0) (by rw [hb]; exact hmem.2.1)
        omega
  obtain ⟨Ξ₁, hΞ₁_sub, -, -, hsum₁, hsum₂, hmono⟩ :=
    exists_greedy_dyadic_split (fun u : ℕ × ℕ ↦ aExp a u.1 + aExp b u.2)
      (Nat.two_pow_pos x) (Nat.pow_dvd_pow 2 hyx) hsum_off
  have h10_in : (1, 0) ∈ Ξ₁ ∧ (0, 1) ∈ Ξ₁ := by
    have ha10 : aExp a 1 + aExp b 0 = aExp a 1 := by rw [aExp_zero_of_odd hb_odd, add_zero]
    have ha01 : aExp a 0 + aExp b 1 = aExp a 1 := by
      rw [aExp_zero_of_odd ha_odd, zero_add, h1eq]
    by_contra hnot
    have hnot_or : (1, 0) ∈ offOrigin ℓ m \ Ξ₁ ∨ (0, 1) ∈ offOrigin ℓ m \ Ξ₁ := by
      by_cases h10' : (1, 0) ∈ Ξ₁
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hp01_mem, fun h01' ↦ hnot ⟨h10', h01'⟩⟩)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hp10_mem, h10'⟩)
    have hle_Ξ₁ : ∀ u ∈ Ξ₁, aExp a u.1 + aExp b u.2 ≤ aExp a 1 := by
      intro u hu
      rcases hnot_or with h10s | h01s
      · have hm := hmono u hu (1, 0) h10s
        dsimp only at hm
        omega
      · have hm := hmono u hu (0, 1) h01s
        dsimp only at hm
        omega
    have hsub_pair : Ξ₁ ⊆ {(1, 0), (0, 1)} := by
      intro u hu
      have hle_u := hle_Ξ₁ u hu
      by_cases hu10 : u = (1, 0)
      · simp [hu10]
      · by_cases hu01 : u = (0, 1)
        · simp [hu01]
        · have hgt := hexp_gt_a1 u (hΞ₁_sub hu) hu10 hu01
          omega
    have hsum_le : ∑ u ∈ Ξ₁, 2 ^ (aExp a u.1 + aExp b u.2) ≤
        ∑ u ∈ ({(1, 0), (0, 1)} : Finset (ℕ × ℕ)), 2 ^ (aExp a u.1 + aExp b u.2) :=
      Finset.sum_le_sum_of_subset hsub_pair
    have hpair_sum :
        ∑ u ∈ ({(1, 0), (0, 1)} : Finset (ℕ × ℕ)), 2 ^ (aExp a u.1 + aExp b u.2) =
          2 ^ (aExp a 1 + 1) := by
      rw [Finset.sum_pair (by simp), ha10, ha01, pow_succ', two_mul]
    rw [hsum₁, hpair_sum] at hsum_le
    have hpow_le : 2 ^ (aExp a 1 + 1) ≤ 2 ^ y := Nat.pow_le_pow_right (by omega) hy_ge
    have heq_pow : 2 ^ y = 2 ^ (aExp a 1 + 1) := le_antisymm hsum_le hpow_le
    have hΞ₁_eq : Ξ₁ = {(1, 0), (0, 1)} := by
      ext u
      constructor
      · exact fun hu ↦ hsub_pair hu
      · intro hu
        by_contra hu_not
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · have hsub1 : Ξ₁ ⊆ {(0, 1)} := fun z hz ↦ by
            have := hsub_pair hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl
            · exact absurd hz hu_not
            · rfl
          have hs1 := Finset.sum_le_sum_of_subset
            (f := fun z : ℕ × ℕ ↦ 2 ^ (aExp a z.1 + aExp b z.2)) hsub1
          rw [hsum₁, Finset.sum_singleton, ha01, heq_pow, pow_succ'] at hs1
          have hpos : 0 < 2 ^ aExp a 1 := Nat.two_pow_pos _
          omega
        · have hsub1 : Ξ₁ ⊆ {(1, 0)} := fun z hz ↦ by
            have := hsub_pair hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl
            · rfl
            · exact absurd hz hu_not
          have hs1 := Finset.sum_le_sum_of_subset
            (f := fun z : ℕ × ℕ ↦ 2 ^ (aExp a z.1 + aExp b z.2)) hsub1
          rw [hsum₁, Finset.sum_singleton, ha10, heq_pow, pow_succ'] at hs1
          have hpos : 0 < 2 ^ aExp a 1 := Nat.two_pow_pos _
          omega
    rw [hΞ₁_eq] at hnot
    exact hnot ⟨by simp, by simp⟩
  exact ⟨Ξ₁, offOrigin ℓ m \ Ξ₁, hΞ₁_sub, Finset.sdiff_subset,
    Finset.disjoint_left.mpr (fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1),
    Finset.union_sdiff_of_subset hΞ₁_sub, hsum₁, hsum₂, h10_in.1, h10_in.2⟩

private lemma modEq_split_of_two_bitExp_one_lt {ℓ m a b y x : ℕ}
    (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) (ha_odd : Odd a) (hb_odd : Odd b)
    (ha : a.popcount = ℓ) (hb : b.popcount = m) (h1eq : aExp a 1 = aExp b 1)
    (hyx : y < x) (hy_gt : aExp a 1 + aExp b 1 < y)
    (hsum_off : ∑ u ∈ offOrigin ℓ m, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ y + 2 ^ x) :
    ∃ Ξ₁ Ξ₂ : Finset (ℕ × ℕ),
      Ξ₁ ⊆ offOrigin ℓ m ∧ Ξ₂ ⊆ offOrigin ℓ m ∧
      Disjoint Ξ₁ Ξ₂ ∧ Ξ₁ ∪ Ξ₂ = offOrigin ℓ m ∧
      ∑ u ∈ Ξ₁, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ y ∧
      ∑ u ∈ Ξ₂, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ x ∧
      (1, 0) ∈ Ξ₁ ∧ (0, 1) ∈ Ξ₁ ∧ (1, 1) ∈ Ξ₁ := by
  have hp10_mem : (1, 0) ∈ offOrigin ℓ m := by
    rw [mem_offOrigin]; exact ⟨by omega, by omega, by simp⟩
  have hp01_mem : (0, 1) ∈ offOrigin ℓ m := by
    rw [mem_offOrigin]; exact ⟨by omega, by omega, by simp⟩
  have hp11_mem : (1, 1) ∈ offOrigin ℓ m := by
    rw [mem_offOrigin]; exact ⟨by omega, by omega, by simp⟩
  let core : Finset (ℕ × ℕ) := {(1, 0), (0, 1), (1, 1)}
  have hcore_sub : core ⊆ offOrigin ℓ m := by
    intro u hu
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hp10_mem
    · exact hp01_mem
    · exact hp11_mem
  have hcore_sum : ∑ u ∈ core, 2 ^ (aExp a u.1 + aExp b u.2) =
      2 ^ (aExp a 1 + 1) + 2 ^ (aExp a 1 + aExp b 1) := by
    have h10_not : (1, 0) ∉ ({(0, 1), (1, 1)} : Finset (ℕ × ℕ)) := by simp
    have h01_not : (0, 1) ∉ ({(1, 1)} : Finset (ℕ × ℕ)) := by simp
    dsimp only [core]
    rw [Finset.sum_insert h10_not, Finset.sum_insert h01_not, Finset.sum_singleton]
    dsimp only
    rw [aExp_zero_of_odd hb_odd, aExp_zero_of_odd ha_odd, add_zero, zero_add, h1eq,
      ← add_assoc, ← two_mul, ← pow_succ']
  have hcore_le : ∑ u ∈ core, 2 ^ (aExp a u.1 + aExp b u.2) ≤ 2 ^ y := by
    rw [hcore_sum]
    have ha1_pos : 0 < aExp a 1 := aExp_pos_of_odd ha_odd (by omega) (by rw [ha]; omega)
    have h2a1 : aExp a 1 + 1 ≤ aExp a 1 + aExp b 1 := by rw [← h1eq]; omega
    have hpow1 : 2 ^ (aExp a 1 + 1) ≤ 2 ^ (aExp a 1 + aExp b 1) :=
      Nat.pow_le_pow_right (by omega) h2a1
    have hpow2 : 2 * 2 ^ (aExp a 1 + aExp b 1) ≤ 2 ^ y := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) hy_gt
    omega
  set T := 2 ^ y - ∑ u ∈ core, 2 ^ (aExp a u.1 + aExp b u.2)
  have hT_lt : T < 2 ^ y := by
    have hpos : 0 < ∑ u ∈ core, 2 ^ (aExp a u.1 + aExp b u.2) := by
      rw [hcore_sum]; positivity
    omega
  let S := offOrigin ℓ m \ core
  let S_lt := S.filter fun u ↦ aExp a u.1 + aExp b u.2 < y
  have hsum_S : ∑ u ∈ S, 2 ^ (aExp a u.1 + aExp b u.2) = T + 2 ^ x := by
    have hsdiff := Finset.sum_sdiff hcore_sub
      (f := fun u : ℕ × ℕ ↦ 2 ^ (aExp a u.1 + aExp b u.2))
    rw [hsum_off] at hsdiff
    change ∑ u ∈ S, 2 ^ (aExp a u.1 + aExp b u.2) +
      ∑ u ∈ core, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ y + 2 ^ x at hsdiff
    omega
  have hmod_S_lt : (∑ u ∈ S_lt, 2 ^ (aExp a u.1 + aExp b u.2)) % 2 ^ y = T := by
    let S_ge := S.filter fun u ↦ ¬ aExp a u.1 + aExp b u.2 < y
    have hpart_S : ∑ u ∈ S, 2 ^ (aExp a u.1 + aExp b u.2) =
        ∑ u ∈ S_lt, 2 ^ (aExp a u.1 + aExp b u.2) +
          ∑ u ∈ S_ge, 2 ^ (aExp a u.1 + aExp b u.2) :=
      (Finset.sum_filter_add_sum_filter_not S (fun u ↦ aExp a u.1 + aExp b u.2 < y)
        (fun u ↦ 2 ^ (aExp a u.1 + aExp b u.2))).symm
    have hdvd_ge : 2 ^ y ∣ ∑ u ∈ S_ge, 2 ^ (aExp a u.1 + aExp b u.2) := by
      refine Finset.dvd_sum fun u hu ↦ ?_
      have hge := (Finset.mem_filter.mp hu).2
      exact Nat.pow_dvd_pow 2 (Nat.le_of_not_gt hge)
    have hdvd_x : 2 ^ y ∣ 2 ^ x := Nat.pow_dvd_pow 2 hyx.le
    obtain ⟨q₁, hq₁⟩ := hdvd_ge
    obtain ⟨q₂, hq₂⟩ := hdvd_x
    have hmod1 : (∑ u ∈ S, 2 ^ (aExp a u.1 + aExp b u.2)) % 2 ^ y = T := by
      rw [hsum_S, hq₂, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hT_lt]
    rw [hpart_S, hq₁, Nat.add_mul_mod_self_left] at hmod1
    exact hmod1
  obtain ⟨A, hA_sub, hA_sum⟩ :=
    exists_subset_sum_two_pow_modEq y S_lt (fun u : ℕ × ℕ ↦ aExp a u.1 + aExp b u.2)
      T (fun u hu ↦ (Finset.mem_filter.mp hu).2) hT_lt hmod_S_lt
  have hA_sub_S : A ⊆ S := hA_sub.trans (Finset.filter_subset _ _)
  have hdisj_core_A : Disjoint core A := Finset.disjoint_left.mpr fun u hu1 hu2 ↦
    (Finset.mem_sdiff.mp (hA_sub_S hu2)).2 hu1
  let Ξ₁ := core ∪ A
  have hΞ₁_sub : Ξ₁ ⊆ offOrigin ℓ m :=
    Finset.union_subset hcore_sub (hA_sub_S.trans Finset.sdiff_subset)
  have hsum₁ : ∑ u ∈ Ξ₁, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ y := by
    rw [Finset.sum_union hdisj_core_A, hA_sum]
    omega
  have hsum₂ : ∑ u ∈ offOrigin ℓ m \ Ξ₁, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ x := by
    have hsdiff := Finset.sum_sdiff hΞ₁_sub
      (f := fun u : ℕ × ℕ ↦ 2 ^ (aExp a u.1 + aExp b u.2))
    rw [hsum_off, hsum₁] at hsdiff
    omega
  refine ⟨Ξ₁, offOrigin ℓ m \ Ξ₁, hΞ₁_sub, Finset.sdiff_subset,
    Finset.disjoint_left.mpr (fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1),
    Finset.union_sdiff_of_subset hΞ₁_sub, hsum₁, hsum₂, ?_, ?_, ?_⟩
  · exact Finset.mem_union_left _ (by simp [core])
  · exact Finset.mem_union_left _ (by simp [core])
  · exact Finset.mem_union_left _ (by simp [core])

private lemma swap_offOrigin_partition {ℓ m a b y x : ℕ}
    {Ξ₁ Ξ₂ : Finset (ℕ × ℕ)} (h₁ : Ξ₁ ⊆ offOrigin ℓ m) (h₂ : Ξ₂ ⊆ offOrigin ℓ m)
    (hdisj : Disjoint Ξ₁ Ξ₂) (hunion : Ξ₁ ∪ Ξ₂ = offOrigin ℓ m)
    (hsum₁ : ∑ u ∈ Ξ₁, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ y)
    (hsum₂ : ∑ u ∈ Ξ₂, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ x) :
    Ξ₁.image Prod.swap ⊆ offOrigin m ℓ ∧ Ξ₂.image Prod.swap ⊆ offOrigin m ℓ ∧
      Disjoint (Ξ₁.image Prod.swap) (Ξ₂.image Prod.swap) ∧
      Ξ₁.image Prod.swap ∪ Ξ₂.image Prod.swap = offOrigin m ℓ ∧
      ∑ u ∈ Ξ₁.image Prod.swap, 2 ^ (aExp b u.1 + aExp a u.2) = 2 ^ y ∧
      ∑ u ∈ Ξ₂.image Prod.swap, 2 ^ (aExp b u.1 + aExp a u.2) = 2 ^ x := by
  let Ξ₁' := Ξ₁.image Prod.swap
  let Ξ₂' := Ξ₂.image Prod.swap
  have h₁' : Ξ₁' ⊆ offOrigin m ℓ := by
    intro ⟨j, i⟩ hmem
    obtain ⟨⟨i', j'⟩, hmem', heq⟩ := Finset.mem_image.mp hmem
    simp only [Prod.swap, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hm0 := mem_offOrigin.mp (h₁ hmem')
    exact mem_offOrigin.mpr ⟨hm0.2.1, hm0.1, fun h ↦ hm0.2.2 (by simp_all)⟩
  have h₂' : Ξ₂' ⊆ offOrigin m ℓ := by
    intro ⟨j, i⟩ hmem
    obtain ⟨⟨i', j'⟩, hmem', heq⟩ := Finset.mem_image.mp hmem
    simp only [Prod.swap, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hm0 := mem_offOrigin.mp (h₂ hmem')
    exact mem_offOrigin.mpr ⟨hm0.2.1, hm0.1, fun h ↦ hm0.2.2 (by simp_all)⟩
  have hdisj' : Disjoint Ξ₁' Ξ₂' := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨u₂, hu₂, hu₂eq⟩ := Finset.mem_image.mp hu2
    have heq : u₁ = u₂ := Prod.swap_injective hu₂eq.symm
    subst heq
    exact Finset.disjoint_left.mp hdisj hu₁ hu₂
  have hunion' : Ξ₁' ∪ Ξ₂' = offOrigin m ℓ := by
    ext ⟨j, i⟩
    simp only [Ξ₁', Ξ₂', Finset.mem_union, Finset.mem_image, Prod.exists, mem_offOrigin]
    constructor
    · rintro (⟨a₁, b₁, ha₁, heq⟩ | ⟨a₁, b₁, ha₁, heq⟩)
      · simp only [Prod.swap, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        have hm0 := mem_offOrigin.mp (h₁ ha₁)
        exact ⟨hm0.2.1, hm0.1, fun h ↦ hm0.2.2 (by simp_all)⟩
      · simp only [Prod.swap, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        have hm0 := mem_offOrigin.mp (h₂ ha₁)
        exact ⟨hm0.2.1, hm0.1, fun h ↦ hm0.2.2 (by simp_all)⟩
    · rintro ⟨hj, hi, hne⟩
      have hm0 : (i, j) ∈ offOrigin ℓ m :=
        mem_offOrigin.mpr ⟨hi, hj, fun h ↦ hne (by simp_all)⟩
      rw [← hunion] at hm0
      rcases Finset.mem_union.mp hm0 with h | h
      · exact Or.inl ⟨i, j, h, rfl⟩
      · exact Or.inr ⟨i, j, h, rfl⟩
  have hsum₁' : ∑ u ∈ Ξ₁', 2 ^ (aExp b u.1 + aExp a u.2) = 2 ^ y := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h), ← hsum₁]
    refine Finset.sum_congr rfl ?_
    rintro ⟨i, j⟩ _
    dsimp only [Prod.swap]
    rw [add_comm]
  have hsum₂' : ∑ u ∈ Ξ₂', 2 ^ (aExp b u.1 + aExp a u.2) = 2 ^ x := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h), ← hsum₂]
    refine Finset.sum_congr rfl ?_
    rintro ⟨i, j⟩ _
    dsimp only [Prod.swap]
    rw [add_comm]
  exact ⟨h₁', h₂', hdisj', hunion', hsum₁', hsum₂'⟩

private lemma popcount_mul_eq_three_case3_of_le {ℓ m a b y x : ℕ}
    (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) (hmax : 3 ≤ max ℓ m)
    (ha_odd : Odd a) (hb_odd : Odd b) (ha : a.popcount = ℓ) (hb : b.popcount = m)
    {Ξ₁ Ξ₂ : Finset (ℕ × ℕ)} (h₂ : Ξ₂ ⊆ offOrigin ℓ m)
    (hdisj : Disjoint Ξ₁ Ξ₂) (hunion : Ξ₁ ∪ Ξ₂ = offOrigin ℓ m)
    (hsum₁ : ∑ u ∈ Ξ₁, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ y)
    (hsum₂ : ∑ u ∈ Ξ₂, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ x)
    (hall_i0 : ∀ i, 1 ≤ i → i < ℓ → (i, 0) ∈ Ξ₁)
    (hall_0j : ∀ j, 1 ≤ j → j < m → (0, j) ∈ Ξ₁)
    (hy_le : y ≤ aExp a 1 + aExp b 1) : False := by
  have hno_ij : ∀ i j, 1 ≤ i → i < ℓ → 1 ≤ j → j < m → (i, j) ∉ Ξ₁ := by
    intro i j hi1 hiℓ hj1 hjm hij_mem
    have hle_a : aExp a 1 ≤ aExp a i := aExp_le hi1 (by rw [ha]; exact hiℓ)
    have hle_b : aExp b 1 ≤ aExp b j := aExp_le hj1 (by rw [hb]; exact hjm)
    have hpow_ge : 2 ^ aExp a 1 + 2 ^ aExp b 1 + 2 ^ (aExp a i + aExp b j) ≤ 2 ^ y := by
      have hdisj_3 : (1, 0) ≠ (0, 1) ∧ (1, 0) ≠ (i, j) ∧ (0, 1) ≠ (i, j) := by
        refine ⟨by simp, ?_, ?_⟩ <;> intro heq <;>
          have := congrArg Prod.fst heq <;> have := congrArg Prod.snd heq <;> omega
      let T₃ : Finset (ℕ × ℕ) := {(1, 0), (0, 1), (i, j)}
      have hsub₃ : T₃ ⊆ Ξ₁ := by
        intro u hu
        simp only [T₃, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hall_i0 1 le_rfl (by omega)
        · exact hall_0j 1 le_rfl (by omega)
        · exact hij_mem
      have hsum₃ := Finset.sum_le_sum_of_subset
        (f := fun u : ℕ × ℕ ↦ 2 ^ (aExp a u.1 + aExp b u.2)) hsub₃
      rw [hsum₁] at hsum₃
      have h10_not : (1, 0) ∉ ({(0, 1), (i, j)} : Finset (ℕ × ℕ)) := by
        simp [hdisj_3.1, hdisj_3.2.1]
      have h01_not : (0, 1) ∉ ({(i, j)} : Finset (ℕ × ℕ)) := by simp [hdisj_3.2.2]
      dsimp only [T₃] at hsum₃
      rw [Finset.sum_insert h10_not, Finset.sum_insert h01_not,
        Finset.sum_singleton] at hsum₃
      dsimp only at hsum₃
      rw [aExp_zero_of_odd hb_odd, aExp_zero_of_odd ha_odd, add_zero, zero_add] at hsum₃
      omega
    have h1 : 2 ^ (aExp a 1 + aExp b 1) ≤ 2 ^ (aExp a i + aExp b j) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ y ≤ 2 ^ (aExp a 1 + aExp b 1) := Nat.pow_le_pow_right (by omega) hy_le
    have hpos1 : 0 < 2 ^ aExp a 1 := Nat.two_pow_pos _
    have hpos2 : 0 < 2 ^ aExp b 1 := Nat.two_pow_pos _
    omega
  have hΞ₂_eq : Ξ₂ = Finset.Ico 1 ℓ ×ˢ Finset.Ico 1 m := by
    ext ⟨i, j⟩
    simp only [Finset.mem_product, Finset.mem_Ico]
    constructor
    · intro hmem
      have hoff := mem_offOrigin.mp (h₂ hmem)
      have hi0 : i ≠ 0 := by
        rintro rfl
        have hj1 : 1 ≤ j := by
          by_contra hj0
          exact hoff.2.2 (by simp [show j = 0 by omega])
        exact Finset.disjoint_left.mp hdisj (hall_0j j hj1 hoff.2.1) hmem
      have hj0 : j ≠ 0 := by
        rintro rfl
        exact Finset.disjoint_left.mp hdisj (hall_i0 i (Nat.pos_of_ne_zero hi0) hoff.1) hmem
      exact ⟨⟨Nat.pos_of_ne_zero hi0, hoff.1⟩, ⟨Nat.pos_of_ne_zero hj0, hoff.2.1⟩⟩
    · rintro ⟨⟨hi1, hiℓ⟩, ⟨hj1, hjm⟩⟩
      have hoff : (i, j) ∈ offOrigin ℓ m :=
        mem_offOrigin.mpr ⟨hiℓ, hjm, fun h ↦ by have := congrArg Prod.fst h; omega⟩
      rw [← hunion] at hoff
      rcases Finset.mem_union.mp hoff with h | h
      · exact absurd h (hno_ij i j hi1 hiℓ hj1 hjm)
      · exact h
  have hprod : 2 ^ x = (∑ i ∈ Finset.Ico 1 ℓ, 2 ^ aExp a i) *
      (∑ j ∈ Finset.Ico 1 m, 2 ^ aExp b j) := by
    rw [← hsum₂, hΞ₂_eq, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]
  have hsum_a_pos : 0 < ∑ i ∈ Finset.Ico 1 ℓ, 2 ^ aExp a i :=
    Finset.sum_pos' (fun _ _ ↦ (Nat.two_pow_pos _).le)
      ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, Nat.two_pow_pos _⟩
  have hsum_b_pos : 0 < ∑ j ∈ Finset.Ico 1 m, 2 ^ aExp b j :=
    Finset.sum_pos' (fun _ _ ↦ (Nat.two_pow_pos _).le)
      ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, Nat.two_pow_pos _⟩
  have hpop_ge2 : 2 ≤ (2 ^ x).popcount := by
    rcases le_max_iff.mp hmax with hℓ3 | hm3
    · have hpop_a : 2 ≤ (∑ i ∈ Finset.Ico 1 ℓ, 2 ^ aExp a i).popcount := by
        have ha_tail : a = 1 + ∑ i ∈ Finset.Ico 1 ℓ, 2 ^ aExp a i := by
          rw [← ha]
          exact eq_one_add_sum_Ico_two_pow_aExp ha_odd
        have ha_pop := popcount_one_add_sum_two_pow_of_pos (c := fun i ↦ aExp a i)
          (s := Finset.Ico 1 ℓ) fun i hi ↦ aExp_pos_of_odd ha_odd (Finset.mem_Ico.mp hi).1
          (by rw [ha]; exact (Finset.mem_Ico.mp hi).2)
        rw [← ha_tail, ha] at ha_pop
        omega
      rw [hprod, mul_comm]
      exact popcount_mul_ge_two hsum_b_pos hpop_a
    · have hpop_b : 2 ≤ (∑ j ∈ Finset.Ico 1 m, 2 ^ aExp b j).popcount := by
        have hb_tail : b = 1 + ∑ j ∈ Finset.Ico 1 m, 2 ^ aExp b j := by
          rw [← hb]
          exact eq_one_add_sum_Ico_two_pow_aExp hb_odd
        have hb_pop := popcount_one_add_sum_two_pow_of_pos (c := fun j ↦ aExp b j)
          (s := Finset.Ico 1 m) fun j hj ↦ aExp_pos_of_odd hb_odd (Finset.mem_Ico.mp hj).1
          (by rw [hb]; exact (Finset.mem_Ico.mp hj).2)
        rw [← hb_tail, hb] at hb_pop
        omega
      rw [hprod]
      exact popcount_mul_ge_two hsum_a_pos hpop_b
  rw [Nat.popcount_two_pow] at hpop_ge2
  omega

private lemma aExp_one_add_one_le_of_sum_offOrigin_eq {ℓ m a b y x : ℕ}
    (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) (ha_odd : Odd a) (hb_odd : Odd b)
    (ha : a.popcount = ℓ) (hb : b.popcount = m) (h1eq : aExp a 1 = aExp b 1)
    (hyx : y < x)
    (hsum_off : ∑ u ∈ offOrigin ℓ m, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ y + 2 ^ x) :
    aExp a 1 + 1 ≤ y := by
  have hp10_mem : (1, 0) ∈ offOrigin ℓ m := by
    rw [mem_offOrigin]; exact ⟨by omega, by omega, by simp⟩
  have hp01_mem : (0, 1) ∈ offOrigin ℓ m := by
    rw [mem_offOrigin]; exact ⟨by omega, by omega, by simp⟩
  have hexp_gt_a1 : ∀ u ∈ offOrigin ℓ m, u ≠ (1, 0) → u ≠ (0, 1) →
      aExp a 1 + 1 ≤ aExp a u.1 + aExp b u.2 := by
    intro ⟨i, j⟩ hu h10 h01
    have hmem := mem_offOrigin.mp hu
    dsimp only at hmem ⊢
    rcases eq_or_ne i 0 with rfl | hi0
    · have hj0 : j ≠ 0 := fun h ↦ hmem.2.2 (by simp [h])
      have hj1 : j ≠ 1 := fun h ↦ h01 (by simp [h])
      have hlt_b : aExp b 1 < aExp b j := aExp_lt (by omega) (by rw [hb]; exact hmem.2.1)
      omega
    · rcases eq_or_ne j 0 with rfl | hj0
      · have hi1 : i ≠ 1 := fun h ↦ h10 (by simp [h])
        have hlt_a : aExp a 1 < aExp a i := aExp_lt (by omega) (by rw [ha]; exact hmem.1)
        omega
      · have hle_a : aExp a 1 ≤ aExp a i :=
          aExp_le (Nat.pos_of_ne_zero hi0) (by rw [ha]; exact hmem.1)
        have hb1_pos : 0 < aExp b 1 := aExp_pos_of_odd hb_odd (by omega) (by rw [hb]; omega)
        have hle_b : aExp b 1 ≤ aExp b j :=
          aExp_le (Nat.pos_of_ne_zero hj0) (by rw [hb]; exact hmem.2.1)
        omega
  let rest := (offOrigin ℓ m).erase (1, 0) |>.erase (0, 1)
  have h01_er : (0, 1) ∈ (offOrigin ℓ m).erase (1, 0) :=
    Finset.mem_erase.mpr ⟨by simp, hp01_mem⟩
  have hsum_split : ∑ u ∈ offOrigin ℓ m, 2 ^ (aExp a u.1 + aExp b u.2) =
      2 ^ (aExp a 1 + 1) + ∑ u ∈ rest, 2 ^ (aExp a u.1 + aExp b u.2) := by
    have h1 := Finset.add_sum_erase (offOrigin ℓ m)
      (fun u : ℕ × ℕ ↦ 2 ^ (aExp a u.1 + aExp b u.2)) hp10_mem
    have h2 := Finset.add_sum_erase ((offOrigin ℓ m).erase (1, 0))
      (fun u : ℕ × ℕ ↦ 2 ^ (aExp a u.1 + aExp b u.2)) h01_er
    have ha10 : aExp a 1 + aExp b 0 = aExp a 1 := by rw [aExp_zero_of_odd hb_odd, add_zero]
    have ha01 : aExp a 0 + aExp b 1 = aExp a 1 := by
      rw [aExp_zero_of_odd ha_odd, zero_add, h1eq]
    have h2pow : 2 ^ aExp a 1 + 2 ^ aExp a 1 = 2 ^ (aExp a 1 + 1) := by
      rw [pow_succ', two_mul]
    rw [← h2, ha01] at h1
    rw [← h1, ha10]
    change 2 ^ aExp a 1 + (2 ^ aExp a 1 + ∑ u ∈ rest, 2 ^ (aExp a u.1 + aExp b u.2)) = _
    rw [← add_assoc, h2pow]
  have hdvd_rest : 2 ^ (aExp a 1 + 1) ∣ ∑ u ∈ rest, 2 ^ (aExp a u.1 + aExp b u.2) := by
    refine Finset.dvd_sum fun u hu ↦ ?_
    have hu1 := Finset.mem_erase.mp hu
    have hu2 := Finset.mem_erase.mp hu1.2
    exact Nat.pow_dvd_pow 2 (hexp_gt_a1 u hu2.2 hu2.1 hu1.1)
  have hdvd_lhs : 2 ^ (aExp a 1 + 1) ∣ 2 ^ y + 2 ^ x := by
    rw [← hsum_off, hsum_split]
    exact Nat.dvd_add (dvd_refl _) hdvd_rest
  by_contra hlt_y
  have hy_le : y + 1 ≤ aExp a 1 + 1 := by omega
  have hdvd_y1 : 2 ^ (y + 1) ∣ 2 ^ y + 2 ^ x := (Nat.pow_dvd_pow 2 hy_le).trans hdvd_lhs
  have hdvd_y : 2 ^ (y + 1) ∣ 2 ^ y :=
    (Nat.dvd_add_left (Nat.pow_dvd_pow 2 hyx)).mp hdvd_y1
  have hle_y := (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp hdvd_y
  omega

private lemma popcount_mul_eq_three_lt_of_aExp_one_eq {ℓ m a b : ℕ}
    (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) (hmax : 3 ≤ max ℓ m)
    (ha_odd : Odd a) (hb_odd : Odd b) (ha : a.popcount = ℓ) (hb : b.popcount = m)
    (hab : (a * b).popcount = 3) (h1eq : aExp a 1 = aExp b 1) :
    a * b < 2 ^ (4 * ℓ * m - 13) := by
  have hlm6 : 6 ≤ ℓ * m := six_le_mul_of_le_max hℓ hm hmax
  by_cases hsmall : aExp a (ℓ - 1) + aExp b (m - 1) + 4 ≤ aExp a 1 + ℓ * m
  · have ha1_top : aExp a 1 ≤ aExp a (ℓ - 1) := aExp_le (by omega) (by rw [ha]; omega)
    have hb1_top : aExp b 1 ≤ aExp b (m - 1) := aExp_le (by omega) (by rw [hb]; omega)
    have ha1_le : aExp a 1 ≤ ℓ * m - 4 := by omega
    have htop_le : aExp a (ℓ - 1) + aExp b (m - 1) ≤ 2 * (ℓ * m) - 8 := by omega
    exact mul_lt_two_pow_four_mul_sub_thirteen (by omega) (by omega) hlm6 ha hb (by omega)
  · have h31 : aExp a 1 + ℓ * m ≤ aExp a (ℓ - 1) + aExp b (m - 1) + 3 := by omega
    obtain ⟨y, x, -, hyx, hab_eq⟩ :=
      exists_two_pow_add_two_pow_of_odd_popcount_eq_three (ha_odd.mul hb_odd) hab
    have hmul_off := mul_eq_one_add_sum_offOrigin ha_odd hb_odd
    rw [ha, hb] at hmul_off
    have hsum_off : ∑ u ∈ offOrigin ℓ m, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ y + 2 ^ x := by
      omega
    have htop_mem : (ℓ - 1, m - 1) ∈ offOrigin ℓ m := by
      rw [mem_offOrigin]; exact ⟨by omega, by omega, fun h ↦ by have := congrArg Prod.fst h; omega⟩
    have hy_ge : aExp a 1 + 1 ≤ y :=
      aExp_one_add_one_le_of_sum_offOrigin_eq hℓ hm ha_odd hb_odd ha hb h1eq hyx hsum_off
    have hsplit_ex : ∃ Ξ₁ Ξ₂ : Finset (ℕ × ℕ),
        Ξ₁ ⊆ offOrigin ℓ m ∧ Ξ₂ ⊆ offOrigin ℓ m ∧
        Disjoint Ξ₁ Ξ₂ ∧ Ξ₁ ∪ Ξ₂ = offOrigin ℓ m ∧
        ∑ u ∈ Ξ₁, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ y ∧
        ∑ u ∈ Ξ₂, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ x ∧
        (1, 0) ∈ Ξ₁ ∧ (0, 1) ∈ Ξ₁ ∧
        (y ≤ aExp a 1 + aExp b 1 ∨ (1, 1) ∈ Ξ₁) := by
      by_cases hy_le : y ≤ aExp a 1 + aExp b 1
      · obtain ⟨Ξ₁, Ξ₂, h₁, h₂, hdisj, hunion, hsum₁, hsum₂, h10, h01⟩ :=
          greedy_split_of_le_two_bitExp_one hℓ hm ha_odd hb_odd ha hb h1eq hyx hy_ge hsum_off
        exact ⟨Ξ₁, Ξ₂, h₁, h₂, hdisj, hunion, hsum₁, hsum₂, h10, h01, Or.inl hy_le⟩
      · obtain ⟨Ξ₁, Ξ₂, h₁, h₂, hdisj, hunion, hsum₁, hsum₂, h10, h01, h11⟩ :=
          modEq_split_of_two_bitExp_one_lt hℓ hm ha_odd hb_odd ha hb h1eq hyx
            (Nat.lt_of_not_ge hy_le) hsum_off
        exact ⟨Ξ₁, Ξ₂, h₁, h₂, hdisj, hunion, hsum₁, hsum₂, h10, h01, Or.inr h11⟩
    obtain ⟨Ξ₁, Ξ₂, h₁, h₂, hdisj, hunion, hsum₁, hsum₂, h10, h01, h34⟩ := hsplit_ex
    have hpop₁ : (∑ u ∈ Ξ₁, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1 := by
      rw [hsum₁, Nat.popcount_two_pow]
    have hΞ₂_ne : Ξ₂.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hsum₂
      have hpos := Nat.two_pow_pos x
      omega
    have hΞ₁_card : Ξ₁.card ≤ ℓ * m - 2 := by
      obtain ⟨w, hw⟩ := hΞ₂_ne
      have hw_off : w ∈ offOrigin ℓ m := h₂ hw
      have hw_not : w ∉ Ξ₁ := fun hm_mem ↦ Finset.disjoint_left.mp hdisj hm_mem hw
      have hsub : Ξ₁ ⊆ (offOrigin ℓ m).erase w := fun z hz ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hw_not (heq ▸ hz), h₁ hz⟩
      calc
        Ξ₁.card ≤ ((offOrigin ℓ m).erase w).card := Finset.card_le_card hsub
        _ = (offOrigin ℓ m).card - 1 := Finset.card_erase_of_mem hw_off
        _ = ℓ * m - 2 := by rw [card_offOrigin]; omega
    have hkey₁ : ∀ u ∈ Ξ₁, ∀ v ∈ Ξ₁,
        (aExp a u.1 + aExp b u.2 : ℤ) - (aExp a v.1 + aExp b v.2 : ℤ) ≤ (ℓ * m : ℤ) - 4 := by
      intro u hu v hv
      have hk := keylemma ⟨(1, 0), h10⟩ (fun z : ℕ × ℕ ↦ aExp a z.1 + aExp b z.2) hpop₁ hu hv
      have hle := (abs_le.mp hk).2
      omega
    have htop_Ξ₂ : (ℓ - 1, m - 1) ∈ Ξ₂ := by
      have htop_not_Ξ₁ : (ℓ - 1, m - 1) ∉ Ξ₁ := by
        intro hmem
        have hk := hkey₁ (ℓ - 1, m - 1) hmem (1, 0) h10
        dsimp only at hk
        rw [aExp_zero_of_odd hb_odd, Nat.cast_zero, add_zero] at hk
        omega
      have hmem := htop_mem
      rw [← hunion] at hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact absurd h htop_not_Ξ₁
      · exact h
    by_cases hcase1 : ∃ i₀, 2 ≤ i₀ ∧ i₀ < ℓ ∧ (i₀, 0) ∈ Ξ₂
    · obtain ⟨i₀, _, hi₀ℓ, hi₀⟩ := hcase1
      exact popcount_mul_eq_three_lt_of_case1 hℓ hm hmax hb_odd ha hb hab h1eq
        h₁ h₂ hdisj hunion hsum₁ hsum₂ h10 htop_Ξ₂ hi₀ℓ hi₀
    · by_cases hcase2 : ∃ j₀, 2 ≤ j₀ ∧ j₀ < m ∧ (0, j₀) ∈ Ξ₂
      · obtain ⟨j₀, _, hj₀m, hj₀⟩ := hcase2
        have hmax' : 3 ≤ max m ℓ := by rwa [max_comm]
        have hab' : (b * a).popcount = 3 := by rwa [mul_comm]
        obtain ⟨h₁', h₂', hdisj', hunion', hsum₁', hsum₂'⟩ :=
          swap_offOrigin_partition h₁ h₂ hdisj hunion hsum₁ hsum₂
        have hlt_swap := popcount_mul_eq_three_lt_of_case1 hm hℓ hmax' ha_odd hb ha hab'
          h1eq.symm h₁' h₂' hdisj' hunion' hsum₁' hsum₂'
          (Finset.mem_image.mpr ⟨(0, 1), h01, rfl⟩)
          (Finset.mem_image.mpr ⟨(ℓ - 1, m - 1), htop_Ξ₂, rfl⟩)
          hj₀m (Finset.mem_image.mpr ⟨(0, j₀), hj₀, rfl⟩)
        rwa [mul_comm b a, mul_right_comm 4 m ℓ] at hlt_swap
      · push Not at hcase1 hcase2
        have hall_i0 : ∀ i, 1 ≤ i → i < ℓ → (i, 0) ∈ Ξ₁ := by
          intro i hi1 hiℓ
          rcases eq_or_lt_of_le hi1 with rfl | hi2
          · exact h10
          · have hmem : (i, 0) ∈ offOrigin ℓ m :=
              mem_offOrigin.mpr ⟨hiℓ, by omega, fun h ↦ by have := congrArg Prod.fst h; omega⟩
            rw [← hunion] at hmem
            rcases Finset.mem_union.mp hmem with h | h
            · exact h
            · exact absurd h (hcase1 i hi2 hiℓ)
        have hall_0j : ∀ j, 1 ≤ j → j < m → (0, j) ∈ Ξ₁ := by
          intro j hj1 hjm
          rcases eq_or_lt_of_le hj1 with rfl | hj2
          · exact h01
          · have hmem : (0, j) ∈ offOrigin ℓ m :=
              mem_offOrigin.mpr ⟨by omega, hjm, fun h ↦ by have := congrArg Prod.snd h; omega⟩
            rw [← hunion] at hmem
            rcases Finset.mem_union.mp hmem with h | h
            · exact h
            · exact absurd h (hcase2 j hj2 hjm)
        rcases h34 with hy_le | h11
        · exact False.elim (popcount_mul_eq_three_case3_of_le hℓ hm hmax ha_odd hb_odd ha hb h₂
            hdisj hunion hsum₁ hsum₂ hall_i0 hall_0j hy_le)
        · have ha1_bd := hkey₁ (1, 1) h11 (1, 0) h10
          dsimp only at ha1_bd
          rw [aExp_zero_of_odd hb_odd, Nat.cast_zero, add_zero, ← h1eq] at ha1_bd
          have ha_last_bd := hkey₁ (ℓ - 1, 0) (hall_i0 (ℓ - 1) (by omega) (by omega)) (1, 0) h10
          dsimp only at ha_last_bd
          rw [aExp_zero_of_odd hb_odd, Nat.cast_zero, add_zero, add_zero] at ha_last_bd
          have hb_last_bd := hkey₁ (0, m - 1) (hall_0j (m - 1) (by omega) (by omega)) (1, 0) h10
          dsimp only at hb_last_bd
          rw [aExp_zero_of_odd ha_odd, aExp_zero_of_odd hb_odd, Nat.cast_zero,
            zero_add, add_zero] at hb_last_bd
          exact mul_lt_two_pow_four_mul_sub_thirteen (by omega) (by omega) hlm6 ha hb (by omega)

/-! ### Main weight-three bound and non-vacuity witnesses -/

/-- If `ℓ, m ≥ 2` with `3 ≤ max ℓ m`, and `a, b` are odd natural numbers with `a.popcount = ℓ`,
`b.popcount = m`, and `(a * b).popcount = 3`, then `a * b < 2 ^ (4 * ℓ * m - 13)`. -/
theorem popcount_mul_eq_three_lt {ℓ m a b : ℕ} (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m)
    (hmax : 3 ≤ max ℓ m) (ha_odd : Odd a) (hb_odd : Odd b)
    (ha : a.popcount = ℓ) (hb : b.popcount = m) (hab : (a * b).popcount = 3) :
    a * b < 2 ^ (4 * ℓ * m - 13) := by
  rcases lt_trichotomy (aExp a 1) (aExp b 1) with hlt | heq | hgt
  · exact popcount_mul_eq_three_lt_of_aExp_one_lt hℓ hm hmax ha_odd hb_odd ha hb hab hlt
  · exact popcount_mul_eq_three_lt_of_aExp_one_eq hℓ hm hmax ha_odd hb_odd ha hb hab heq
  · have hmax' : 3 ≤ max m ℓ := by rwa [max_comm]
    have hab' : (b * a).popcount = 3 := by rwa [mul_comm]
    have hswap := popcount_mul_eq_three_lt_of_aExp_one_lt hm hℓ hmax' hb_odd ha_odd hb ha hab' hgt
    rwa [mul_comm b a, mul_right_comm 4 m ℓ] at hswap

/-- Non-vacuity witness in the `aExp a 1 ≠ aExp b 1` branch: `a = 5, b = 7` (`ℓ = 2, m = 3`,
`35 = 32 + 2 + 1`, `(5 * 7).popcount = 3`, `5 * 7 < 2 ^ (4 * 2 * 3 - 13)`). -/
theorem popcount_mul_eq_three_witness_five_seven :
    Odd 5 ∧ Odd 7 ∧ (5 : ℕ).popcount = 2 ∧ (7 : ℕ).popcount = 3 ∧
      (5 * 7).popcount = 3 ∧ 5 * 7 < 2 ^ (4 * 2 * 3 - 13) := by
  have hodd5 : Odd 5 := ⟨2, rfl⟩
  have hodd7 : Odd 7 := ⟨3, rfl⟩
  have h3 : (3 : ℕ).popcount = 2 := by
    rw [show (3 : ℕ) = 1 + 2 ^ 1 * 1 by norm_num, popcount_add_mul_two_pow_eq (by norm_num),
      Nat.popcount_one]
  have h5 : (5 : ℕ).popcount = 2 := by
    rw [show (5 : ℕ) = 1 + 2 ^ 2 * 1 by norm_num, popcount_add_mul_two_pow_eq (by norm_num),
      Nat.popcount_one]
  have h7 : (7 : ℕ).popcount = 3 := by
    rw [show (7 : ℕ) = 1 + 2 ^ 1 * 3 by norm_num, popcount_add_mul_two_pow_eq (by norm_num), h3]
    simp [Nat.popcount_one]
  have h35 : (5 * 7).popcount = 3 := by
    rw [show (5 : ℕ) * 7 = 3 + 2 ^ 5 * 1 by norm_num, popcount_add_mul_two_pow_eq (by norm_num),
      h3, Nat.popcount_one]
  have hlt := popcount_mul_eq_three_lt (by omega) (by omega) (by omega) hodd5 hodd7 h5 h7 h35
  exact ⟨hodd5, hodd7, h5, h7, h35, hlt⟩

/-- Non-vacuity witness in the `aExp a 1 = aExp b 1` branch: `a = 7, b = 7` (`ℓ = 3, m = 3`,
`49 = 32 + 16 + 1`, `(7 * 7).popcount = 3`, `7 * 7 < 2 ^ (4 * 3 * 3 - 13)`). -/
theorem popcount_mul_eq_three_witness_seven_seven :
    Odd 7 ∧ (7 : ℕ).popcount = 3 ∧ (7 * 7).popcount = 3 ∧ 7 * 7 < 2 ^ (4 * 3 * 3 - 13) := by
  have hodd7 : Odd 7 := ⟨3, rfl⟩
  have h3 : (3 : ℕ).popcount = 2 := by
    rw [show (3 : ℕ) = 1 + 2 ^ 1 * 1 by norm_num, popcount_add_mul_two_pow_eq (by norm_num),
      Nat.popcount_one]
  have h7 : (7 : ℕ).popcount = 3 := popcount_mul_eq_three_witness_five_seven.2.2.2.1
  have h49 : (7 * 7).popcount = 3 := by
    rw [show (7 : ℕ) * 7 = 1 + 2 ^ 4 * 3 by norm_num, popcount_add_mul_two_pow_eq (by norm_num),
      h3]
    simp [Nat.popcount_one]
  have hlt := popcount_mul_eq_three_lt (by omega) (by omega) (by omega) hodd7 hodd7 h7 h7 h49
  exact ⟨hodd7, h7, h49, hlt⟩

end NumberTheory.FewNonzeroDigits
