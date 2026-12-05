module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khodabakhsh Hessami Pilehrood, Tatiana
   Hessami Pilehrood, Roberto Tauraso, "On $3-2-1$ values of finite multiple harmonic $q$-series
   at roots of unity", arXiv:2101.03576, https://arxiv.org/abs/2101.03576. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.QHarmonicSum
public import PaperLib.NumberTheory.MultipleZeta.MixedMonotoneSum

import PaperLib.NumberTheory.MultipleZeta.QBinomialDuality

/-!
# Duality and the $(1, \dots, 1, 2, 1, \dots, 1)$ Cyclotomic Identity (`arXiv:2101.03576`)

This module formalizes Section 3 and the $(1, \dots, 1, 2, 1, \dots, 1)$ cyclotomic $q$-harmonic
symmetry identity of Khodabakhsh Hessami Pilehrood, Tatiana Hessami Pilehrood, and Roberto
Tauraso, *On $3$-$2$-$1$ values of finite multiple harmonic $q$-series at roots of unity*
(`main.tex`, `arXiv:2101.03576`), over the reusable duality and
cyclotomic $q$-harmonic infrastructure in
`PaperLib.NumberTheory.MultipleZeta.{QHarmonicSum, MixedMonotoneSum, QBinomialDuality}`:

* the specialization of the multiple $q$-binomial duality identity under the $q^m \neq 1$
  condition (`Papers.arxiv_2101_03576.hpt_qBinom_duality_of_pow_ne_one`);
* the proper prefix-sum set and mixed monotonicity characterization for compositions of the form
  $(\{1\}^a, 2, \{1\}^b)$
  (`Papers.arxiv_2101_03576.prefixSumSet_replicate_one_two_replicate_one`,
  `Papers.arxiv_2101_03576.mixedMono_replicate_one_two_replicate_one_iff`);
* the cyclotomic symmetry identity
  $z_n(\{1\}^a, 2, \{1\}^b; \zeta) + z_n(\{1\}^b, 2, \{1\}^a; \zeta) =
  -\frac{1}{n} \binom{n+1}{a+b+3} (1 - \zeta)^{a+b+2}$ over any field $K$ with $(n : K) \neq 0$
  and over characteristic-zero fields
  (`Papers.arxiv_2101_03576.cyclotomicQHarmonic_one_two_one_add_symm`,
  `Papers.arxiv_2101_03576.cyclotomicQHarmonic_one_two_one_add_symm_of_pos`);
* concrete evaluation witnesses over $\mathbb{C}$ at $n = 4$ and $n = 2$
  (`Papers.arxiv_2101_03576.cyclotomicQHarmonic_one_two_one_four_witness`,
  `Papers.arxiv_2101_03576.cyclotomicQHarmonic_one_two_one_two_witness`).

## Main declarations

- `Papers.arxiv_2101_03576.hpt_qBinom_duality_of_pow_ne_one`: HPT $q$-binomial duality
  assuming $q^m \neq 1$ for $1 \le m \le n$
- `Papers.arxiv_2101_03576.prefixSumSet_replicate_one_two_replicate_one`,
  `Papers.arxiv_2101_03576.mixedMono_replicate_one_two_replicate_one_iff`: prefix-sum set and
  mixed monotonicity characterization for $(\{1\}^a, 2, \{1\}^b)$
- `Papers.arxiv_2101_03576.cyclotomicQHarmonic_one_two_one_add_symm`,
  `Papers.arxiv_2101_03576.cyclotomicQHarmonic_one_two_one_add_symm_of_pos`:
  $(1, \dots, 1, 2, 1, \dots, 1)$ cyclotomic $q$-harmonic symmetry identity
- `Papers.arxiv_2101_03576.cyclotomicQHarmonic_one_two_one_four_witness`,
  `Papers.arxiv_2101_03576.cyclotomicQHarmonic_one_two_one_two_witness`: concrete witnesses over
  $\mathbb{C}$

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.03576`, 2021-01-10):
- Section 3, ``: `MultipleZeta.qBinom_cyclotomic_sub_one_eq`
  (`PaperLib.NumberTheory.MultipleZeta.QBinomialDuality`)
- Section 3, Theorem A: `MultipleZeta.hpt_qBinom_duality`
  (`PaperLib.NumberTheory.MultipleZeta.QBinomialDuality`) and
  `Papers.arxiv_2101_03576.hpt_qBinom_duality_of_pow_ne_one`
- Section 3, ``: `MultipleZeta.cyclotomicQHarmonic_eq_mixedMono`
  (`PaperLib.NumberTheory.MultipleZeta.QBinomialDuality`)
- Section 1 & Section 3, ``:
  `Papers.arxiv_2101_03576.prefixSumSet_replicate_one_two_replicate_one`,
  `Papers.arxiv_2101_03576.mixedMono_replicate_one_two_replicate_one_iff`,
  `Papers.arxiv_2101_03576.cyclotomicQHarmonic_one_two_one_add_symm`,
  `Papers.arxiv_2101_03576.cyclotomicQHarmonic_one_two_one_add_symm_of_pos`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_03576

open MultipleZeta Finset

section SectionThreeSpecialization

/-- Multiple $q$-binomial duality over a field `K` under the explicit power-nonvanishing
hypothesis $q^m \neq 1$ for $1 \le m \le n$, for any nonempty positive integer list `s`. -/
theorem hpt_qBinom_duality_of_pow_ne_one {K : Type*} [Field K] {n : ℕ} {q : K}
    (hq : ∀ m, 1 ≤ m → m ≤ n → q ^ m ≠ 1) {s : List ℕ} (hs_ne : s ≠ [])
    (hs_pos : ∀ si ∈ s, 1 ≤ si) :
    ∑ k ∈ Finset.Icc 1 n, QAnalogue.qBinom q n k * (-1 : K) ^ k * q ^ (k * (k + 1) / 2) *
      ∑ u : {u : Fin s.length → Fin n // StrictMono u ∧
          (u ⟨s.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hs_ne) Nat.one_pos⟩ : ℕ) +
            1 = k},
        ∏ i : Fin s.length,
          q ^ (((u.1 i : ℕ) + 1) * (s[i] - 1)) / QAnalogue.qInt q ((u.1 i : ℕ) + 1) ^ s[i] =
    (-1 : K) ^ s.length *
      ∑ j : {j : Fin s.sum → Fin n // MixedMono (prefixSumSet s) j},
        ∏ i : Fin s.sum, q ^ ((j.1 i : ℕ) + 1) / QAnalogue.qInt q ((j.1 i : ℕ) + 1) := by
  have hq_ne : ∀ k ∈ Finset.Icc 1 n, QAnalogue.qInt q k ≠ 0 := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hq1 : q ≠ 1 := by simpa only [pow_one] using hq 1 le_rfl (hk.1.trans hk.2)
    have hq_div : QAnalogue.qInt q k = (1 - q ^ k) / (1 - q) :=
      eq_div_of_mul_eq (sub_ne_zero.mpr hq1.symm)
        (by rw [mul_comm, QAnalogue.one_sub_mul_qInt])
    rw [hq_div]
    exact div_ne_zero (sub_ne_zero.mpr (hq k hk.1 hk.2).symm) (sub_ne_zero.mpr hq1.symm)
  exact hpt_qBinom_duality hq_ne hs_ne hs_pos

private lemma take_sum_replicate_one_two_replicate_one (a b m : ℕ) :
    ((List.replicate a 1 ++ [2] ++ List.replicate b 1).take m).sum =
      min m a + (if m ≤ a then 0 else 2) + min (m - (a + 1)) b := by
  rw [List.take_append, List.sum_append, List.take_append, List.sum_append,
    List.take_replicate, List.sum_replicate, smul_eq_mul, mul_one,
    List.length_append, List.length_replicate, List.length_singleton,
    List.take_replicate, List.sum_replicate, smul_eq_mul, mul_one]
  congr 1
  congr 1
  by_cases hma : m ≤ a
  · have hm0 : m - a = 0 := Nat.sub_eq_zero_of_le hma
    simp [hma, hm0]
  · have hm1 : 1 ≤ m - a := by omega
    rw [ite_eq_right hma, List.take_of_length_le (by simp; omega), List.sum_singleton]

/-- Explicit characterization of the proper prefix-sum set of
`List.replicate a 1 ++ [2] ++ List.replicate b 1` as `Finset.Ico 1 (a + b + 2) \ {a + 1}`. -/
theorem prefixSumSet_replicate_one_two_replicate_one (a b : ℕ) :
    prefixSumSet (List.replicate a 1 ++ [2] ++ List.replicate b 1) =
      Finset.Ico 1 (a + b + 2) \ {a + 1} := by
  ext x
  rw [mem_prefixSumSet, Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton]
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  constructor
  · rintro ⟨m, hm1, hmlt, rfl⟩
    rw [take_sum_replicate_one_two_replicate_one]
    by_cases hma : m ≤ a
    · rw [ite_eq_left hma]
      omega
    · rw [ite_eq_right hma]
      omega
  · rintro ⟨⟨hx1, hxlt⟩, hxne⟩
    by_cases hxa : x ≤ a
    · refine ⟨x, hx1, by omega, ?_⟩
      rw [take_sum_replicate_one_two_replicate_one, ite_eq_left hxa]
      omega
    · refine ⟨x - 1, by omega, by omega, ?_⟩
      rw [take_sum_replicate_one_two_replicate_one, ite_eq_right (by omega)]
      omega

/-- Equivalence characterizing `MixedMono` on the proper prefix-sum set of
`List.replicate a 1 ++ [2] ++ List.replicate b 1` as monotonicity together with strict increase
at every step `i ↦ i + 1` except possibly `i = a`. -/
theorem mixedMono_replicate_one_two_replicate_one_iff (a b : ℕ) {α : Type*} [Preorder α]
    (j : Fin (a + b + 2) → α) :
    MixedMono (prefixSumSet (List.replicate a 1 ++ [2] ++ List.replicate b 1)) j ↔
      Monotone j ∧ ∀ (i : ℕ) (hi : i + 1 < a + b + 2), i ≠ a →
        j ⟨i, Nat.lt_of_succ_lt hi⟩ < j ⟨i + 1, hi⟩ := by
  rw [mixedMono_def, prefixSumSet_replicate_one_two_replicate_one]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h i hi hia
    exact h i hi (Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.succ_pos _, hi⟩,
      by simp [hia]⟩)
  · intro h i hi hmem
    rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton] at hmem
    exact h i hi (by omega)

end SectionThreeSpecialization

section TheoremOneTwo

private def reflectFinTuple {w n : ℕ} (hn : 2 ≤ n) (j : Fin w → Fin (n - 1)) :
    Fin w → Fin (n - 1) :=
  fun i ↦ ⟨n - 2 - (j i.rev : ℕ), by have hlt := (j i.rev).2; omega⟩

private lemma reflectFinTuple_involutive {w n : ℕ} (hn : 2 ≤ n) (j : Fin w → Fin (n - 1)) :
    reflectFinTuple hn (reflectFinTuple hn j) = j := by
  funext i
  ext
  have hlt := (j i).2
  simp only [reflectFinTuple, Fin.rev_rev]
  omega

private lemma zpow_sub_div_qInt_sub {K : Type*} [Field K] {n : ℕ} (hn : 1 < n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    ζ ^ (n - m) / QAnalogue.qInt ζ (n - m) = -(1 / QAnalogue.qInt ζ m) := by
  have hn0 : n ≠ 0 := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0
  have hζ1 : ζ ≠ 1 := hζ.ne_one hn
  have hqm : QAnalogue.qInt ζ m ≠ 0 := qInt_ne_zero_of_isPrimitiveRoot hζ hm1 hmn
  have hrefl : QAnalogue.qInt ζ (n - m) = -(ζ ^ (-(m : ℤ))) * QAnalogue.qInt ζ m :=
    qInt_sub_of_pow_eq_one hζ.pow_eq_one hζ1 hmn.le
  have hzpow : ζ ^ (n - m) = ζ ^ (-(m : ℤ)) := by
    rw [← zpow_natCast, Nat.cast_sub hmn.le, sub_eq_add_neg, zpow_add₀ hζ0,
      zpow_natCast, hζ.pow_eq_one, one_mul]
  have hz_ne : ζ ^ (-(m : ℤ)) ≠ 0 := zpow_ne_zero _ hζ0
  rw [hzpow, hrefl]
  field_simp [hz_ne, hqm]

private lemma prod_reflectFinTuple {K : Type*} [Field K] {n : ℕ} (hn : 1 < n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (w : ℕ) (j : Fin w → Fin (n - 1)) :
    ∏ i : Fin w, ζ ^ ((j i : ℕ) + 1) / QAnalogue.qInt ζ ((j i : ℕ) + 1) =
      (-1 : K) ^ w * ∏ i : Fin w,
        (1 / QAnalogue.qInt ζ ((reflectFinTuple (by omega : 2 ≤ n) j i : ℕ) + 1)) := by
  have hn2 : 2 ≤ n := by omega
  rw [Fintype.prod_equiv (Fin.revPerm (n := w)) _
    (fun i ↦ ζ ^ ((j i.rev : ℕ) + 1) / QAnalogue.qInt ζ ((j i.rev : ℕ) + 1))
    (fun _ ↦ by simp)]
  have hterm : ∀ i : Fin w,
      ζ ^ ((j i.rev : ℕ) + 1) / QAnalogue.qInt ζ ((j i.rev : ℕ) + 1) =
        -(1 / QAnalogue.qInt ζ ((reflectFinTuple hn2 j i : ℕ) + 1)) := fun i ↦ by
    let k := (reflectFinTuple hn2 j i : ℕ) + 1
    have hlt := (j i.rev).2
    have hji : (j i.rev : ℕ) + 1 = n - k := by dsimp [k, reflectFinTuple]; omega
    have hk1 : 1 ≤ k := by omega
    have hkn : k < n := by dsimp [k, reflectFinTuple]; omega
    rw [hji, zpow_sub_div_qInt_sub hn hζ hk1 hkn]
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_neg]
  simp

private lemma monotone_reflectFinTuple_iff {w n : ℕ} (hn : 2 ≤ n)
    (j : Fin w → Fin (n - 1)) :
    Monotone (reflectFinTuple hn j) ↔ Monotone j := by
  have hdir : ∀ f : Fin w → Fin (n - 1), Monotone f → Monotone (reflectFinTuple hn f) := by
    intro f hf i₁ i₂ hij
    have hle : f i₂.rev ≤ f i₁.rev := hf (Fin.rev_le_rev.mpr hij)
    have h1 := (f i₁.rev).2
    have h2 := (f i₂.rev).2
    change n - 2 - (f i₁.rev : ℕ) ≤ n - 2 - (f i₂.rev : ℕ)
    omega
  exact ⟨fun h ↦ by simpa only [reflectFinTuple_involutive] using hdir _ h, hdir j⟩

private lemma strictMono_reflectFinTuple_iff {w n : ℕ} (hn : 2 ≤ n)
    (j : Fin w → Fin (n - 1)) :
    StrictMono (reflectFinTuple hn j) ↔ StrictMono j := by
  have hdir : ∀ f : Fin w → Fin (n - 1), StrictMono f → StrictMono (reflectFinTuple hn f) := by
    intro f hf i₁ i₂ hij
    have hlt : f i₂.rev < f i₁.rev := hf (Fin.rev_lt_rev.mpr hij)
    have h1 := (f i₁.rev).2
    have h2 := (f i₂.rev).2
    change n - 2 - (f i₁.rev : ℕ) < n - 2 - (f i₂.rev : ℕ)
    omega
  exact ⟨fun h ↦ by simpa only [reflectFinTuple_involutive] using hdir _ h, hdir j⟩

private lemma sum_mixedMono_fin_cast {K : Type*} [CommSemiring K] (n : ℕ)
    {w₁ w₂ : ℕ} (hw : w₁ = w₂) {I₁ I₂ : Finset ℕ} (hI : I₁ = I₂) (f : Fin (n - 1) → K) :
    ∑ j : {j : Fin w₁ → Fin (n - 1) // MixedMono I₁ j}, ∏ i : Fin w₁, f (j.1 i) =
      ∑ j : {j : Fin w₂ → Fin (n - 1) // MixedMono I₂ j}, ∏ i : Fin w₂, f (j.1 i) := by
  subst hw; subst hI; rfl

private lemma cyclotomicQHarmonic_replicate_one_eq_sum_strictMono_inv {K : Type*} [Field K]
    {n : ℕ} (hn : 1 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (r : ℕ) :
    cyclotomicQHarmonic n (List.replicate r 1) ζ =
      ∑ k : {k : Fin r → Fin (n - 1) // StrictMono k},
        ∏ i : Fin r, (1 / QAnalogue.qInt ζ ((k.1 i : ℕ) + 1)) := by
  cases r with
  | zero =>
    rw [List.replicate_zero, cyclotomicQHarmonic_nil]
    let e : {k : Fin 0 → Fin (n - 1) // StrictMono k} ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0⟩,
        fun _ ↦ Subtype.ext (funext fun i ↦ i.elim0), fun _ ↦ rfl⟩
    rw [← e.symm.sum_comp]
    simp
  | succ r =>
    have hn2 : 2 ≤ n := by omega
    have hmix := cyclotomicQHarmonic_eq_mixedMono (by omega : 0 < n) hζ
      (s := List.replicate (r + 1) 1) (by simp) (fun _ h ↦ by simp at h; omega)
    have hsum_len : (List.replicate (r + 1) 1).sum = r + 1 := by simp
    have hlen : (List.replicate (r + 1) 1).length = r + 1 := List.length_replicate
    rw [hmix, hlen, sum_mixedMono_fin_cast n hsum_len rfl
      (fun x : Fin (n - 1) ↦ ζ ^ ((x : ℕ) + 1) / QAnalogue.qInt ζ ((x : ℕ) + 1))]
    let eStrict : {j : Fin (r + 1) → Fin (n - 1) //
        MixedMono (prefixSumSet (List.replicate (r + 1) 1)) j} ≃
        {k : Fin (r + 1) → Fin (n - 1) // StrictMono k} :=
      { toFun := fun j ↦ ⟨reflectFinTuple hn2 j.1,
          (strictMono_reflectFinTuple_iff hn2 j.1).mpr
            ((mixedMono_prefixSumSet_replicate_one_iff j.1).mp j.2)⟩
        invFun := fun k ↦ ⟨reflectFinTuple hn2 k.1,
          (mixedMono_prefixSumSet_replicate_one_iff _).mpr
            ((strictMono_reflectFinTuple_iff hn2 (reflectFinTuple hn2 k.1)).mp
              (by simpa only [reflectFinTuple_involutive] using k.2))⟩
        left_inv := fun j ↦ Subtype.ext (reflectFinTuple_involutive hn2 j.1)
        right_inv := fun k ↦ Subtype.ext (reflectFinTuple_involutive hn2 k.1) }
    rw [← eStrict.symm.sum_comp]
    have hterm : ∀ k : {k : Fin (r + 1) → Fin (n - 1) // StrictMono k},
        (∏ i : Fin (r + 1),
          ζ ^ (((eStrict.symm k).1 i : ℕ) + 1) /
            QAnalogue.qInt ζ (((eStrict.symm k).1 i : ℕ) + 1)) =
        (-1 : K) ^ (r + 1) * ∏ i : Fin (r + 1), (1 / QAnalogue.qInt ζ ((k.1 i : ℕ) + 1)) := by
      intro k
      have hp := prod_reflectFinTuple hn hζ (r + 1) (eStrict.symm k).1
      simpa only [eStrict, Equiv.coe_fn_symm_mk, reflectFinTuple_involutive] using hp
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum, ← mul_assoc, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_mul]

private lemma mixedMono_one_two_one_reflect_iff {a b n : ℕ} (hn : 2 ≤ n)
    (j : Fin (a + b + 2) → Fin (n - 1)) :
    (Monotone (reflectFinTuple hn j) ∧ ∀ (i : ℕ) (hi : i + 1 < a + b + 2), i ≠ b →
      reflectFinTuple hn j ⟨i, Nat.lt_of_succ_lt hi⟩ < reflectFinTuple hn j ⟨i + 1, hi⟩) ↔
    (Monotone j ∧ ∀ (i : ℕ) (hi : i + 1 < a + b + 2), i ≠ a →
      j ⟨i, Nat.lt_of_succ_lt hi⟩ < j ⟨i + 1, hi⟩) := by
  have hstep : ∀ (f : Fin (a + b + 2) → Fin (n - 1)) (c d : ℕ) (hcd : c + d = a + b),
      (∀ (i : ℕ) (hi : i + 1 < a + b + 2), i ≠ c → f ⟨i, Nat.lt_of_succ_lt hi⟩ < f ⟨i + 1, hi⟩) →
      (∀ (i : ℕ) (hi : i + 1 < a + b + 2), i ≠ d →
        reflectFinTuple hn f ⟨i, Nat.lt_of_succ_lt hi⟩ <
          reflectFinTuple hn f ⟨i + 1, hi⟩) := by
    intro f c d hcd hf i hi hid
    let i' : ℕ := a + b - i
    have hi'1 : i' + 1 < a + b + 2 := by dsimp [i']; omega
    have hi'c : i' ≠ c := by dsimp [i']; omega
    have hrev1 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin (a + b + 2)).rev = ⟨i' + 1, hi'1⟩ := by
      ext; simp [i', Fin.val_rev]; omega
    have hrev2 : (⟨i + 1, hi⟩ : Fin (a + b + 2)).rev = ⟨i', Nat.lt_of_succ_lt hi'1⟩ := by
      ext; simp [i', Fin.val_rev]
    have hlt := hf i' hi'1 hi'c
    have h1 := (f ⟨i' + 1, hi'1⟩).2
    have h2 := (f ⟨i', Nat.lt_of_succ_lt hi'1⟩).2
    change n - 2 - (f (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin (a + b + 2)).rev : ℕ) <
      n - 2 - (f (⟨i + 1, hi⟩ : Fin (a + b + 2)).rev : ℕ)
    rw [hrev1, hrev2]
    exact Nat.sub_lt_sub_left (by omega) hlt
  rw [monotone_reflectFinTuple_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, hstep j a b rfl⟩
  simpa only [reflectFinTuple_involutive] using hstep (reflectFinTuple hn j) b a (add_comm b a) h

private def skipAt (a b : ℕ) (i : Fin (a + b + 1)) : Fin (a + b + 2) :=
  (⟨b + 1, by omega⟩ : Fin (a + b + 2)).succAbove i

private lemma skipAt_val_of_le {a b : ℕ} {i : Fin (a + b + 1)} (hi : (i : ℕ) ≤ b) :
    (skipAt a b i : ℕ) = (i : ℕ) := by
  have hlt : i.castSucc < ⟨b + 1, by omega⟩ :=
    Fin.lt_def.mpr (by simpa using Nat.lt_succ_of_le hi)
  dsimp [skipAt]
  rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc]

private lemma skipAt_val_of_gt {a b : ℕ} {i : Fin (a + b + 1)} (hi : b < (i : ℕ)) :
    (skipAt a b i : ℕ) = (i : ℕ) + 1 := by
  have hle : ⟨b + 1, by omega⟩ ≤ i.castSucc := Fin.le_def.mpr (by simpa using hi)
  dsimp [skipAt]
  rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ]

private def dupAt (a b : ℕ) (i : Fin (a + b + 2)) : Fin (a + b + 1) :=
  ⟨if (i : ℕ) ≤ b then (i : ℕ) else (i : ℕ) - 1, by
    have hi := i.2
    split_ifs <;> omega⟩

private lemma dupAt_skipAt (a b : ℕ) (i : Fin (a + b + 1)) : dupAt a b (skipAt a b i) = i := by
  ext
  dsimp only [dupAt]
  rcases le_or_gt (i : ℕ) b with hi | hi
  · rw [skipAt_val_of_le hi, ite_eq_left hi]
  · rw [skipAt_val_of_gt hi, ite_eq_right (by omega)]
    omega

private lemma skipAt_dupAt_of_ne (a b : ℕ) {i : Fin (a + b + 2)} (hi : (i : ℕ) ≠ b + 1) :
    skipAt a b (dupAt a b i) = i := by
  ext
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : (i : ℕ) ≤ b := by omega
    have hdup : (dupAt a b i : ℕ) = (i : ℕ) := by simp [dupAt, hle]
    rw [skipAt_val_of_le (by omega), hdup]
  · have hnle : ¬ (i : ℕ) ≤ b := by omega
    have hdup : (dupAt a b i : ℕ) = (i : ℕ) - 1 := by simp [dupAt, hnle]
    rw [skipAt_val_of_gt (by omega), hdup]
    omega

private lemma dupAt_monotone (a b : ℕ) : Monotone (dupAt a b) := by
  intro i₁ i₂ hij
  have hle : (i₁ : ℕ) ≤ (i₂ : ℕ) := hij
  simp only [Fin.le_def, dupAt]
  split_ifs <;> omega

private lemma dupAt_b (a b : ℕ) :
    dupAt a b ⟨b, by omega⟩ = ⟨b, by omega⟩ ∧
      dupAt a b ⟨b + 1, by omega⟩ = ⟨b, by omega⟩ := by
  constructor <;> ext <;> simp [dupAt]

private lemma dupAt_lt_of_ne (a b : ℕ) {i : ℕ} (hi : i + 1 < a + b + 2) (hib : i ≠ b) :
    dupAt a b ⟨i, Nat.lt_of_succ_lt hi⟩ < dupAt a b ⟨i + 1, hi⟩ := by
  simp only [Fin.lt_def, dupAt]
  split_ifs <;> omega

private lemma strictMono_comp_skipAt {a b : ℕ} {α : Type*} [Preorder α]
    {k : Fin (a + b + 2) → α} (hk_strict : ∀ (i : ℕ) (hi : i + 1 < a + b + 2), i ≠ b →
      k ⟨i, Nat.lt_of_succ_lt hi⟩ < k ⟨i + 1, hi⟩)
    (hkb : k ⟨b, by omega⟩ = k ⟨b + 1, by omega⟩) :
    StrictMono (k ∘ skipAt a b) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have hib : (i : ℕ) < a + b := i.2
  rcases lt_trichotomy (i : ℕ) b with hlt | heq | hgt
  · have h1 : skipAt a b i.castSucc = ⟨(i : ℕ), by omega⟩ :=
      Fin.ext (skipAt_val_of_le (by simp; omega))
    have h2 : skipAt a b i.succ = ⟨(i : ℕ) + 1, by omega⟩ :=
      Fin.ext (skipAt_val_of_le (by simp; omega))
    simp only [Function.comp_apply, h1, h2]
    exact hk_strict i (by omega) hlt.ne
  · have h1 : skipAt a b i.castSucc = ⟨b, by omega⟩ :=
      Fin.ext (by rw [skipAt_val_of_le (by simp [heq])]; simp [heq])
    have h2 : skipAt a b i.succ = ⟨b + 2, by omega⟩ :=
      Fin.ext (by rw [skipAt_val_of_gt (by simp [heq])]; simp [heq])
    simp only [Function.comp_apply, h1, h2, hkb]
    exact hk_strict (b + 1) (by omega) (by omega)
  · have h1 : skipAt a b i.castSucc = ⟨(i : ℕ) + 1, by omega⟩ :=
      Fin.ext (skipAt_val_of_gt (by simp [hgt]))
    have h2 : skipAt a b i.succ = ⟨(i : ℕ) + 2, by omega⟩ :=
      Fin.ext (skipAt_val_of_gt (by simp; omega))
    simp only [Function.comp_apply, h1, h2]
    exact hk_strict ((i : ℕ) + 1) (by omega) (by omega)

private lemma cyclotomicQHarmonic_one_two_one_eq_sum {K : Type*} [Field K] (n : ℕ) (ζ : K)
    (a b : ℕ) :
    cyclotomicQHarmonic n (List.replicate b 1 ++ [2] ++ List.replicate a 1) ζ =
      ∑ m : {m : Fin (a + b + 1) → Fin (n - 1) // StrictMono m},
        ∏ i : Fin (a + b + 1),
          if (i : ℕ) = b then
            ζ ^ ((m.1 i : ℕ) + 1) / QAnalogue.qInt ζ ((m.1 i : ℕ) + 1) ^ 2
          else
            1 / QAnalogue.qInt ζ ((m.1 i : ℕ) + 1) := by
  let s := List.replicate b 1 ++ [2] ++ List.replicate a 1
  have hlen : a + b + 1 = s.length := by simp [s]; omega
  rw [cyclotomicQHarmonic_eq_sum_strictMono]
  let e : {m : Fin (a + b + 1) → Fin (n - 1) // StrictMono m} ≃
      {m : Fin s.length → Fin (n - 1) // StrictMono m} :=
    { toFun := fun m ↦ ⟨m.1 ∘ Fin.cast hlen.symm, m.2.comp (Fin.cast_strictMono hlen.symm)⟩
      invFun := fun m ↦ ⟨m.1 ∘ Fin.cast hlen, m.2.comp (Fin.cast_strictMono hlen)⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp) }
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let eIdx : Fin s.length ≃ Fin (a + b + 1) :=
    ⟨Fin.cast hlen.symm, Fin.cast hlen, fun _ ↦ by simp, fun _ ↦ by simp⟩
  refine Fintype.prod_equiv eIdx _ _ fun i ↦ ?_
  have hs_get : ∀ (k : ℕ) (hk : k < s.length), s[k]'hk = if k = b then 2 else 1 := by
    intro k hk
    have hs_eq : s = List.replicate b 1 ++ ([2] ++ List.replicate a 1) := by
      simp [s, List.append_assoc]
    rcases lt_trichotomy k b with hlt | heq | hgt
    · rw [ite_eq_right hlt.ne]
      simp [hs_eq, hlt]
    · rw [ite_eq_left heq]
      simp [hs_eq, heq]
    · rw [ite_eq_right hgt.ne']
      have hk_b : (List.replicate b 1).length ≤ k := by simp; omega
      have hka : k - b - 1 < a := by simp [s] at hk; omega
      have hsub : k - (List.replicate b 1).length = (k - b - 1) + 1 := by simp; omega
      simp only [hs_eq, List.getElem_append_right hk_b, hsub, List.singleton_append,
        List.getElem_cons_succ, List.getElem_replicate]
  have heIdx_val : ((eIdx i : Fin (a + b + 1)) : ℕ) = (i : ℕ) := rfl
  have hm_val : (m.1 i : ℕ) = ((e.symm m).1 (eIdx i) : ℕ) := by
    simp [e, eIdx]
  dsimp only [Fin.getElem_fin]
  rw [hs_get (i : ℕ) i.2, ← hm_val, heIdx_val]
  by_cases hib : (i : ℕ) = b
  · rw [ite_eq_left hib, ite_eq_left hib]
    simp only [Nat.cast_ofNat, Int.reduceSub, mul_one, zpow_natCast]
  · rw [ite_eq_right hib, ite_eq_right hib]
    simp

private lemma prod_one_two_one_split {K : Type*} [Field K] {n : ℕ} (hn : 1 < n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) {a b : ℕ} (m : Fin (a + b + 1) → Fin (n - 1)) :
    (∏ i : Fin (a + b + 2), (1 / QAnalogue.qInt ζ ((m (dupAt a b i) : ℕ) + 1))) =
      (1 - ζ) * (∏ i : Fin (a + b + 1), (1 / QAnalogue.qInt ζ ((m i : ℕ) + 1))) +
        ∏ i : Fin (a + b + 1),
          (if (i : ℕ) = b then
            ζ ^ ((m i : ℕ) + 1) / QAnalogue.qInt ζ ((m i : ℕ) + 1) ^ 2
          else
            1 / QAnalogue.qInt ζ ((m i : ℕ) + 1)) := by
  let g : Fin (a + b + 1) → K := fun i ↦ 1 / QAnalogue.qInt ζ ((m i : ℕ) + 1)
  let bFin : Fin (a + b + 1) := ⟨b, by omega⟩
  have hprod_left : ∏ i : Fin (a + b + 2), g (dupAt a b i) =
      g bFin * ∏ i : Fin (a + b + 1), g i := by
    rw [Fin.prod_univ_succAbove _ ⟨b + 1, by omega⟩]
    congr 1
    · rw [(dupAt_b a b).2]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      change g (dupAt a b (skipAt a b i)) = g i
      rw [dupAt_skipAt]
  have hrest := Finset.mul_prod_erase Finset.univ g (Finset.mem_univ bFin)
  set P := ∏ i ∈ Finset.univ.erase bFin, g i
  have hqb : QAnalogue.qInt ζ ((m bFin : ℕ) + 1) ≠ 0 := by
    have hlt := (m bFin).2
    exact qInt_ne_zero_of_isPrimitiveRoot hζ (Nat.succ_pos _) (by omega)
  have hqsplit : 1 / QAnalogue.qInt ζ ((m bFin : ℕ) + 1) ^ 2 =
      (1 - ζ) * g bFin + ζ ^ ((m bFin : ℕ) + 1) / QAnalogue.qInt ζ ((m bFin : ℕ) + 1) ^ 2 := by
    have hid := QAnalogue.one_sub_mul_qInt ζ ((m bFin : ℕ) + 1)
    have h1 : (1 : K) = QAnalogue.qInt ζ ((m bFin : ℕ) + 1) * (1 - ζ) +
        ζ ^ ((m bFin : ℕ) + 1) := by linear_combination -hid
    dsimp only [g]
    field_simp [hqb]
    exact h1
  have hprod_right : (∏ i : Fin (a + b + 1),
      if (i : ℕ) = b then
        ζ ^ ((m i : ℕ) + 1) / QAnalogue.qInt ζ ((m i : ℕ) + 1) ^ 2
      else
        g i) =
      (ζ ^ ((m bFin : ℕ) + 1) / QAnalogue.qInt ζ ((m bFin : ℕ) + 1) ^ 2) * P := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ bFin)]
    congr 1
    · simp [bFin]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hine : i ≠ bFin := (Finset.mem_erase.mp hi).1
      have hne : (i : ℕ) ≠ b := fun h ↦ hine (Fin.ext h)
      rw [ite_eq_right hne]
  rw [hprod_left, hprod_right, ← hrest]
  calc g bFin * (g bFin * P)
    _ = (1 / QAnalogue.qInt ζ ((m bFin : ℕ) + 1) ^ 2) * P := by
          dsimp only [g]; rw [sq]; ring
    _ = ((1 - ζ) * g bFin +
          ζ ^ ((m bFin : ℕ) + 1) / QAnalogue.qInt ζ ((m bFin : ℕ) + 1) ^ 2) * P := by
          rw [hqsplit]
    _ = (1 - ζ) * (g bFin * P) +
          (ζ ^ ((m bFin : ℕ) + 1) / QAnalogue.qInt ζ ((m bFin : ℕ) + 1) ^ 2) * P := by
          ring

private lemma neg_cyclotomicQHarmonic_one_two_one_eq {K : Type*} [Field K] {n : ℕ} (hn : 1 < n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (a b : ℕ) :
    -cyclotomicQHarmonic n (List.replicate a 1 ++ [2] ++ List.replicate b 1) ζ =
      (1 - ζ) * cyclotomicQHarmonic n (List.replicate (a + b + 1) 1) ζ +
        cyclotomicQHarmonic n (List.replicate b 1 ++ [2] ++ List.replicate a 1) ζ +
        cyclotomicQHarmonic n (List.replicate (a + b + 2) 1) ζ := by
  classical
  have hn2 : 2 ≤ n := by omega
  let s := List.replicate a 1 ++ [2] ++ List.replicate b 1
  have hs_ne : s ≠ [] := by simp [s]
  have hs_pos : ∀ si ∈ s, 1 ≤ si := fun si hsi ↦ by
    simp only [s, List.mem_append, List.mem_replicate, List.mem_singleton] at hsi
    rcases hsi with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega
  have hmix := cyclotomicQHarmonic_eq_mixedMono (by omega : 0 < n) hζ hs_ne hs_pos
  have hsum : s.sum = a + b + 2 := by simp [s]; omega
  have hlen : s.length = a + b + 1 := by simp [s]; omega
  rw [hmix, hlen, sum_mixedMono_fin_cast n hsum rfl
    (fun x : Fin (n - 1) ↦ ζ ^ ((x : ℕ) + 1) / QAnalogue.qInt ζ ((x : ℕ) + 1))]
  let WeakB := {k : Fin (a + b + 2) → Fin (n - 1) //
    Monotone k ∧ ∀ (i : ℕ) (hi : i + 1 < a + b + 2), i ≠ b →
      k ⟨i, Nat.lt_of_succ_lt hi⟩ < k ⟨i + 1, hi⟩}
  let eRefl : {j : Fin (a + b + 2) → Fin (n - 1) // MixedMono (prefixSumSet s) j} ≃ WeakB :=
    { toFun := fun j ↦ ⟨reflectFinTuple hn2 j.1,
        (mixedMono_one_two_one_reflect_iff hn2 j.1).mpr
          ((mixedMono_replicate_one_two_replicate_one_iff a b j.1).mp j.2)⟩
      invFun := fun k ↦ ⟨reflectFinTuple hn2 k.1,
        (mixedMono_replicate_one_two_replicate_one_iff a b _).mpr
          ((mixedMono_one_two_one_reflect_iff hn2 (reflectFinTuple hn2 k.1)).mp
            (by simpa only [reflectFinTuple_involutive] using k.2))⟩
      left_inv := fun j ↦ Subtype.ext (reflectFinTuple_involutive hn2 j.1)
      right_inv := fun k ↦ Subtype.ext (reflectFinTuple_involutive hn2 k.1) }
  rw [← eRefl.symm.sum_comp]
  have hterm_refl : ∀ k : WeakB,
      (∏ i : Fin (a + b + 2),
        ζ ^ (((eRefl.symm k).1 i : ℕ) + 1) /
          QAnalogue.qInt ζ (((eRefl.symm k).1 i : ℕ) + 1)) =
      (-1 : K) ^ (a + b + 2) *
        ∏ i : Fin (a + b + 2), (1 / QAnalogue.qInt ζ ((k.1 i : ℕ) + 1)) := fun k ↦ by
    have hp := prod_reflectFinTuple hn hζ (a + b + 2) (eRefl.symm k).1
    simpa only [eRefl, Equiv.coe_fn_symm_mk, reflectFinTuple_involutive] using hp
  rw [Finset.sum_congr rfl fun k _ ↦ hterm_refl k, ← Finset.mul_sum, ← mul_assoc, ← pow_add]
  have hpow_neg : (-1 : K) ^ (a + b + 1 + (a + b + 2)) = -1 := by
    rw [show a + b + 1 + (a + b + 2) = 2 * (a + b + 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  rw [hpow_neg, neg_one_mul, neg_neg]
  let p : WeakB → Prop := fun k ↦ k.1 ⟨b, by omega⟩ < k.1 ⟨b + 1, by omega⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  let eLt : {k : WeakB // p k} ≃ {k : Fin (a + b + 2) → Fin (n - 1) // StrictMono k} :=
    { toFun := fun k ↦ ⟨k.1.1, by
        rw [Fin.strictMono_iff_lt_succ]
        intro i
        by_cases hib : (i : ℕ) = b
        · have h1 : i.castSucc = ⟨b, by omega⟩ := Fin.ext (by simp [hib])
          have h2 : i.succ = ⟨b + 1, by omega⟩ := Fin.ext (by simp [hib])
          rw [h1, h2]
          exact k.2
        · exact k.1.2.2 i (Nat.succ_lt_succ i.2) hib⟩
      invFun := fun k ↦ ⟨⟨k.1, k.2.monotone, fun i hi _ ↦
        k.2 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))⟩, k.2 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self b))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eEq : {k : WeakB // ¬ p k} ≃ {m : Fin (a + b + 1) → Fin (n - 1) // StrictMono m} :=
    { toFun := fun k ↦ ⟨k.1.1 ∘ skipAt a b, strictMono_comp_skipAt k.1.2.2 (by
        have hle : k.1.1 ⟨b, by omega⟩ ≤ k.1.1 ⟨b + 1, by omega⟩ :=
          k.1.2.1 (Fin.mk_le_mk.mpr (Nat.le_succ b))
        exact le_antisymm hle (not_lt.mp k.2))⟩
      invFun := fun m ↦ ⟨⟨m.1 ∘ dupAt a b, m.2.monotone.comp (dupAt_monotone a b),
        fun i hi hib ↦ m.2 (dupAt_lt_of_ne a b hi hib)⟩, by
          simp only [p, Function.comp_apply, (dupAt_b a b).1, (dupAt_b a b).2, lt_self_iff_false,
            not_false_eq_true]⟩
      left_inv := fun k ↦ by
        have hkb : k.1.1 ⟨b, by omega⟩ = k.1.1 ⟨b + 1, by omega⟩ :=
          le_antisymm (k.1.2.1 (Fin.mk_le_mk.mpr (Nat.le_succ b))) (not_lt.mp k.2)
        refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
        by_cases hi : (i : ℕ) = b + 1
        · have hi1 : i = ⟨b + 1, by omega⟩ := Fin.ext hi
          have hdup : dupAt a b ⟨b + 1, by omega⟩ = ⟨b, by omega⟩ := (dupAt_b a b).2
          have hskip : skipAt a b ⟨b, by omega⟩ = ⟨b, by omega⟩ :=
            Fin.ext (skipAt_val_of_le (by simp))
          dsimp only [Function.comp_apply]
          rw [hi1, hdup, hskip, hkb]
        · exact congrArg k.1.1 (skipAt_dupAt_of_ne a b hi)
      right_inv := fun m ↦ Subtype.ext (funext fun i ↦ by simp [dupAt_skipAt]) }
  let eLtF : {k : WeakB // k ∈ Finset.univ.filter p} ≃
      {k : Fin (a + b + 2) → Fin (n - 1) // StrictMono k} :=
    (Equiv.subtypeEquivRight (by simp)).trans eLt
  let eEqF : {k : WeakB // k ∈ Finset.univ.filter (fun x ↦ ¬ p x)} ≃
      {m : Fin (a + b + 1) → Fin (n - 1) // StrictMono m} :=
    (Equiv.subtypeEquivRight (by simp)).trans eEq
  have hsum_lt : (∑ k ∈ Finset.univ.filter p,
      ∏ i : Fin (a + b + 2), (1 / QAnalogue.qInt ζ ((k.1 i : ℕ) + 1))) =
      cyclotomicQHarmonic n (List.replicate (a + b + 2) 1) ζ := by
    rw [cyclotomicQHarmonic_replicate_one_eq_sum_strictMono_inv hn hζ (a + b + 2),
      ← Finset.sum_coe_sort (Finset.univ.filter p)]
    exact Fintype.sum_equiv eLtF _ _ fun _ ↦ rfl
  have hsum_eq : (∑ k ∈ Finset.univ.filter (fun x ↦ ¬ p x),
      ∏ i : Fin (a + b + 2), (1 / QAnalogue.qInt ζ ((k.1 i : ℕ) + 1))) =
      (1 - ζ) * cyclotomicQHarmonic n (List.replicate (a + b + 1) 1) ζ +
        cyclotomicQHarmonic n (List.replicate b 1 ++ [2] ++ List.replicate a 1) ζ := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter (fun x ↦ ¬ p x))]
    have hbij : (∑ k : {k : WeakB // k ∈ Finset.univ.filter (fun x ↦ ¬ p x)},
        ∏ i : Fin (a + b + 2), (1 / QAnalogue.qInt ζ ((k.1.1 i : ℕ) + 1))) =
        ∑ m : {m : Fin (a + b + 1) → Fin (n - 1) // StrictMono m},
          ((1 - ζ) * (∏ i : Fin (a + b + 1), (1 / QAnalogue.qInt ζ ((m.1 i : ℕ) + 1))) +
            ∏ i : Fin (a + b + 1),
              (if (i : ℕ) = b then
                ζ ^ ((m.1 i : ℕ) + 1) / QAnalogue.qInt ζ ((m.1 i : ℕ) + 1) ^ 2
              else
                1 / QAnalogue.qInt ζ ((m.1 i : ℕ) + 1))) := by
      refine Fintype.sum_equiv eEqF _ _ fun k ↦ ?_
      have hsp := prod_one_two_one_split hn hζ (eEqF k).1
      rw [← hsp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hback : (eEqF k).1 (dupAt a b i) = k.1.1 i := by
        by_cases hi : (i : ℕ) = b + 1
        · have hi1 : i = ⟨b + 1, by omega⟩ := Fin.ext hi
          have hk_not : ¬ p k.1 := (Finset.mem_filter.mp k.2).2
          have hkb : k.1.1 ⟨b, by omega⟩ = k.1.1 ⟨b + 1, by omega⟩ :=
            le_antisymm (k.1.2.1 (Fin.mk_le_mk.mpr (Nat.le_succ b))) (not_lt.mp hk_not)
          have hskip : skipAt a b ⟨b, by omega⟩ = ⟨b, by omega⟩ :=
            Fin.ext (skipAt_val_of_le (by simp))
          dsimp only [eEqF, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
            eEq, Function.comp_apply]
          rw [hi1, (dupAt_b a b).2, hskip, hkb]
        · exact congrArg k.1.1 (skipAt_dupAt_of_ne a b hi)
      rw [hback]
    rw [hbij, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← cyclotomicQHarmonic_replicate_one_eq_sum_strictMono_inv hn hζ (a + b + 1),
      ← cyclotomicQHarmonic_one_two_one_eq_sum n ζ a b]
  rw [hsum_lt, hsum_eq]
  ring

/-- Cyclotomic $(1, \dots, 1, 2, 1, \dots, 1)$ symmetry identity over any field `K` with
`(n : K) ≠ 0`:
$z_n(\{1\}^a, 2, \{1\}^b; \zeta) + z_n(\{1\}^b, 2, \{1\}^a; \zeta) =
  -\frac{1}{n} \binom{n + 1}{a + b + 3} (1 - \zeta)^{a + b + 2}$. -/
theorem cyclotomicQHarmonic_one_two_one_add_symm {K : Type*} [Field K] {n : ℕ} (hn : (n : K) ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (a b : ℕ) :
    cyclotomicQHarmonic n (List.replicate a 1 ++ [2] ++ List.replicate b 1) ζ +
      cyclotomicQHarmonic n (List.replicate b 1 ++ [2] ++ List.replicate a 1) ζ =
      -(1 / (n : K)) * (((n + 1).choose (a + b + 3) : ℕ) : K) * (1 - ζ) ^ (a + b + 2) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn
  rcases (Nat.succ_le_of_lt hn0).eq_or_lt with hn1 | hn1
  · subst hn1
    have hch : Nat.choose 2 (a + b + 3) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [cyclotomicQHarmonic_one_of_ne_nil (by simp) ζ,
      cyclotomicQHarmonic_one_of_ne_nil (by simp) ζ, hch]
    simp
  · have hrel := neg_cyclotomicQHarmonic_one_two_one_eq hn1 hζ a b
    have hsum_symm :
        cyclotomicQHarmonic n (List.replicate a 1 ++ [2] ++ List.replicate b 1) ζ +
          cyclotomicQHarmonic n (List.replicate b 1 ++ [2] ++ List.replicate a 1) ζ =
        -((1 - ζ) * cyclotomicQHarmonic n (List.replicate (a + b + 1) 1) ζ +
          cyclotomicQHarmonic n (List.replicate (a + b + 2) 1) ζ) := by
      linear_combination -hrel
    rw [hsum_symm, cyclotomicQHarmonic_replicate_one hn hζ (a + b + 1),
      cyclotomicQHarmonic_replicate_one hn hζ (a + b + 2)]
    have hchooseNat : n.choose (a + b + 2) + n.choose (a + b + 3) =
        (n + 1).choose (a + b + 3) := (Nat.choose_succ_succ n (a + b + 2)).symm
    have hchoose : ((n.choose (a + b + 2) : ℕ) : K) + ((n.choose (a + b + 3) : ℕ) : K) =
        (((n + 1).choose (a + b + 3) : ℕ) : K) := by
      rw [← Nat.cast_add, hchooseNat]
    have hpow : (1 - ζ) * (1 - ζ) ^ (a + b + 1) = (1 - ζ) ^ (a + b + 2) := by
      rw [← pow_succ']
    calc -((1 - ζ) * ((1 / (n : K)) * ((n.choose (a + b + 2) : ℕ) : K) * (1 - ζ) ^ (a + b + 1)) +
          (1 / (n : K)) * ((n.choose (a + b + 3) : ℕ) : K) * (1 - ζ) ^ (a + b + 2))
      _ = -(1 / (n : K)) *
            (((n.choose (a + b + 2) : ℕ) : K) + ((n.choose (a + b + 3) : ℕ) : K)) *
            (1 - ζ) ^ (a + b + 2) := by
            rw [← hpow]; ring
      _ = -(1 / (n : K)) * (((n + 1).choose (a + b + 3) : ℕ) : K) * (1 - ζ) ^ (a + b + 2) := by
            rw [hchoose]

/-- Cyclotomic $(1, \dots, 1, 2, 1, \dots, 1)$ symmetry identity over any characteristic-zero
field `K` for `0 < n`. -/
theorem cyclotomicQHarmonic_one_two_one_add_symm_of_pos {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (a b : ℕ) :
    cyclotomicQHarmonic n (List.replicate a 1 ++ [2] ++ List.replicate b 1) ζ +
      cyclotomicQHarmonic n (List.replicate b 1 ++ [2] ++ List.replicate a 1) ζ =
      -(1 / (n : K)) * (((n + 1).choose (a + b + 3) : ℕ) : K) * (1 - ζ) ^ (a + b + 2) :=
  cyclotomicQHarmonic_one_two_one_add_symm (Nat.cast_ne_zero.mpr hn.ne') hζ a b

end TheoremOneTwo

section Witnesses

/-- Concrete $(1, \dots, 1, 2, 1, \dots, 1)$ cyclotomic symmetry witness at $n = 4$, $\zeta = i$,
$a = 1$, $b = 0$ over $\mathbb{C}$: $z_4([1, 2]; i) + z_4([2, 1]; i) = -\frac{5}{4} (1 - i)^3$. -/
theorem cyclotomicQHarmonic_one_two_one_four_witness :
    cyclotomicQHarmonic 4 (List.replicate 1 1 ++ [2] ++ List.replicate 0 1) Complex.I +
      cyclotomicQHarmonic 4 (List.replicate 0 1 ++ [2] ++ List.replicate 1 1) Complex.I =
      -(5 / 4 : ℂ) * (1 - Complex.I) ^ 3 := by
  have h := cyclotomicQHarmonic_one_two_one_add_symm_of_pos (by decide : 0 < 4)
    Complex.isPrimitiveRoot_I 1 0
  rw [h]
  norm_num [Nat.choose]

/-- Concrete $(1, \dots, 1, 2, 1, \dots, 1)$ cyclotomic symmetry witness at $n = 2$, $\zeta = -1$,
$a = 0$, $b = 0$ over $\mathbb{C}$: both $z_2([2]; -1) + z_2([2]; -1)$ and
$-\frac{1}{2} \binom{3}{3} (1 - (-1))^2$ equal $-2$. -/
theorem cyclotomicQHarmonic_one_two_one_two_witness :
    cyclotomicQHarmonic 2 (List.replicate 0 1 ++ [2] ++ List.replicate 0 1) (-1 : ℂ) +
      cyclotomicQHarmonic 2 (List.replicate 0 1 ++ [2] ++ List.replicate 0 1) (-1 : ℂ) =
      (-2 : ℂ) ∧
    -(1 / (2 : ℂ)) * (((2 + 1).choose (0 + 0 + 3) : ℕ) : ℂ) * (1 - (-1 : ℂ)) ^ (0 + 0 + 2) =
      (-2 : ℂ) := by
  have hζ : IsPrimitiveRoot (-1 : ℂ) 2 := by
    rw [show (-1 : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 2) by
      rw [show (2 : ℂ) * Real.pi * Complex.I / 2 = Real.pi * Complex.I by ring,
        Complex.exp_pi_mul_I]]
    exact Complex.isPrimitiveRoot_exp 2 (by decide)
  have h := cyclotomicQHarmonic_one_two_one_add_symm_of_pos (by decide : 0 < 2) hζ 0 0
  have hR : -(1 / (2 : ℂ)) * (((2 + 1).choose (0 + 0 + 3) : ℕ) : ℂ) *
      (1 - (-1 : ℂ)) ^ (0 + 0 + 2) = (-2 : ℂ) := by
    norm_num
  exact ⟨h.trans hR, hR⟩

end Witnesses

end Papers.arxiv_2101_03576
