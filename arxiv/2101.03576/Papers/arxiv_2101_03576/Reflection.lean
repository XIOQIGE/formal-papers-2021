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

import PaperLib.NumberTheory.MultipleZeta.HomogeneousQHarmonic

/-!
# Reflection Identities and the $3\text{-}2\text{-}1$ Sum for $(2^a, 3, 2^b)$

This module formalizes the reflection identities for finite multiple $q$-harmonic sums and star
sums at primitive roots of unity and the symmetric evaluation of cyclotomic multiple $q$-harmonic
sums on $(\{2\}^a, 3, \{2\}^b)$ and $(\{2\}^b, 3, \{2\}^a)$ from Section 2 of
Khodabakhsh Hessami Pilehrood, Tatiana Hessami Pilehrood, and Roberto Tauraso,
*On $3$-$2$-$1$ values of finite multiple harmonic $q$-series at roots of unity*
(`arXiv:2101.03576`, https://arxiv.org/abs/2101.03576).

## Main declarations

* **Reflection identities at roots of unity**:
  - `Papers.arxiv_2101_03576.qHarmonicSum_cyclotomic_reverse`,
    `Papers.arxiv_2101_03576.qHarmonicSum_cyclotomic_reverse_nat`: reflection formula
    $H_{n-1}(\mathbf{s}; \mathbf{t}; \zeta_n) = (-1)^{w(\mathbf{s})}
      H_{n-1}(\overline{\mathbf{s}}; \overline{\mathbf{s}} - \overline{\mathbf{t}}; \zeta_n)$
    for integer and natural-number shift lists.
  - `Papers.arxiv_2101_03576.qHarmonicStarSum_cyclotomic_reverse`,
    `Papers.arxiv_2101_03576.qHarmonicStarSum_cyclotomic_reverse_nat`: reflection formula for
    multiple $q$-harmonic star sums $H_{n-1}^\star(\mathbf{s}; \mathbf{t}; \zeta_n)$.
  - `Papers.arxiv_2101_03576.cyclotomicQHarmonic_eq_neg_one_pow_qHarmonicSum_reverse`,
    `Papers.arxiv_2101_03576.cyclotomicQHarmonicStar_eq_neg_one_pow_qHarmonicStarSum_reverse`:
    cyclotomic specializations $z_n(\mathbf{s}; \zeta_n) =
      (-1)^{w(\mathbf{s})} H_{n-1}(\overline{\mathbf{s}}; \{1\}^r; \zeta_n)$ and
    $z_n^\star(\mathbf{s}; \zeta_n) =
      (-1)^{w(\mathbf{s})} H_{n-1}^\star(\overline{\mathbf{s}}; \{1\}^r; \zeta_n)$.
* **Symmetric $(2^a, 3, 2^b)$ identity**:
  - `Papers.arxiv_2101_03576.cyclotomicQHarmonic_two_three_two_add_symm`: closed binomial
    evaluation of
    $z_n(\{2\}^a, 3, \{2\}^b; \zeta_n) + z_n(\{2\}^b, 3, \{2\}^a; \zeta_n)$.
* **Concrete witnesses over $\mathbb{C}$**:
  - `Papers.arxiv_2101_03576.qHarmonicSum_reverse_four_witness`: depth-$2$ reflection check at
    $n = 4$, $\zeta = i$, $\mathbf{s} = [2, 1]$, $\mathbf{t} = [1, 0]$.
  - `Papers.arxiv_2101_03576.cyclotomicQHarmonic_two_three_two_four_witness`: evaluation at
    $n = 4$, $\zeta = i$, $a = 1$, $b = 0$.
  - `Papers.arxiv_2101_03576.cyclotomicQHarmonic_two_three_two_two_witness`: evaluation at
    $n = 2$, $\zeta = -1$, $a = 0$, $b = 0$.

## Source correspondence

Corresponds to `main.tex` (Sections 1 and 2):
- Lemma 2.1 (``, Eq. (5) and star identity):
  `Papers.arxiv_2101_03576.qHarmonicSum_cyclotomic_reverse`,
  `Papers.arxiv_2101_03576.qHarmonicSum_cyclotomic_reverse_nat`,
  `Papers.arxiv_2101_03576.qHarmonicStarSum_cyclotomic_reverse`,
  `Papers.arxiv_2101_03576.qHarmonicStarSum_cyclotomic_reverse_nat`,
  `Papers.arxiv_2101_03576.cyclotomicQHarmonic_eq_neg_one_pow_qHarmonicSum_reverse`,
  `Papers.arxiv_2101_03576.cyclotomicQHarmonicStar_eq_neg_one_pow_qHarmonicStarSum_reverse`.
- Theorem 1.1 (``):
  `Papers.arxiv_2101_03576.cyclotomicQHarmonic_two_three_two_add_symm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_03576

open MultipleZeta Finset

section ReflectionIdentities

private def reflFin {n : ℕ} (hn1 : 1 < n) (a : Fin (n - 1)) : Fin (n - 1) :=
  ⟨n - 2 - (a : ℕ), by omega⟩

private lemma reflFin_reflFin {n : ℕ} (hn1 : 1 < n) (a : Fin (n - 1)) :
    reflFin hn1 (reflFin hn1 a) = a :=
  Fin.ext (by dsimp [reflFin]; omega)

private lemma reflFin_lt_iff {n : ℕ} (hn1 : 1 < n) {a b : Fin (n - 1)} :
    reflFin hn1 a < reflFin hn1 b ↔ b < a := by
  dsimp [reflFin]; simp only [Fin.lt_def]; omega

private lemma reflFin_le_iff {n : ℕ} (hn1 : 1 < n) {a b : Fin (n - 1)} :
    reflFin hn1 a ≤ reflFin hn1 b ↔ b ≤ a := by
  dsimp [reflFin]; simp only [Fin.le_def]; omega

private lemma sum_fin_getElem (s : List ℕ) : (∑ i : Fin s.length, s[i]) = s.sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp only [List.length_cons, List.sum_cons, Fin.sum_univ_succ, Fin.getElem_fin,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]; rw [← ih]; rfl

private lemma qHarmonic_term_reflect {K : Type*} [Field K] {n : ℕ} (hn1 : 1 < n) {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (si : ℕ) (ti : ℤ) :
    ζ ^ (((n - k : ℕ) : ℤ) * ((si : ℤ) - ti)) / QAnalogue.qInt ζ (n - k) ^ si =
      (-1 : K) ^ si * (ζ ^ ((k : ℤ) * ti) / QAnalogue.qInt ζ k ^ si) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have hqk : QAnalogue.qInt ζ k ≠ 0 := qInt_ne_zero_of_isPrimitiveRoot hζ hk1 hkn
  have hrefl : QAnalogue.qInt ζ (n - k) = -(ζ ^ (-(k : ℤ))) * QAnalogue.qInt ζ k :=
    qInt_sub_of_pow_eq_one hζ.pow_eq_one hζ1 hkn.le
  have hnum : ζ ^ (((n - k : ℕ) : ℤ) * ((si : ℤ) - ti)) =
      ζ ^ (-((k : ℤ) * (si : ℤ))) * ζ ^ ((k : ℤ) * ti) := by
    have hsub : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Int.ofNat_sub hkn.le
    have hexp : ((n : ℤ) - (k : ℤ)) * ((si : ℤ) - ti) =
        (n : ℤ) * ((si : ℤ) - ti) + (-((k : ℤ) * (si : ℤ)) + (k : ℤ) * ti) := by ring
    have hzn : ζ ^ ((n : ℤ) * ((si : ℤ) - ti)) = 1 := by
      rw [zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [hsub, hexp, zpow_add₀ hζ0, hzn, one_mul, zpow_add₀ hζ0]
  have hden : QAnalogue.qInt ζ (n - k) ^ si =
      (-1 : K) ^ si * ζ ^ (-((k : ℤ) * (si : ℤ))) * QAnalogue.qInt ζ k ^ si := by
    rw [hrefl, neg_eq_neg_one_mul, mul_assoc, mul_pow, mul_pow, ← zpow_natCast (ζ ^ (-(k : ℤ))),
      ← zpow_mul, neg_mul, mul_assoc]
  have hpow_neg : (-1 : K) ^ si ≠ 0 := pow_ne_zero si (by norm_num)
  have hzks : ζ ^ (-((k : ℤ) * (si : ℤ))) ≠ 0 := zpow_ne_zero _ hζ0
  have hqks : QAnalogue.qInt ζ k ^ si ≠ 0 := pow_ne_zero si hqk
  have hneg_sq : ((-1 : K) ^ si) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hnum, hden]
  field_simp [hpow_neg, hzks, hqks]
  rw [hneg_sq]

private lemma qHarmonic_prod_reflect {K : Type*} [Field K] {n : ℕ} (hn1 : 1 < n) {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (s : List ℕ) (t : List ℤ) (hlen : s.length = t.length)
    (hzip_len : s.reverse.length =
      (List.zipWith (fun (si : ℕ) (ti : ℤ) ↦ (si : ℤ) - ti) s.reverse t.reverse).length)
    (f : Fin s.length → Fin (n - 1)) :
    (-1 : K) ^ s.sum *
        ∏ j : Fin s.reverse.length,
          ζ ^ ((((reflFin hn1 (f (j.cast List.length_reverse).rev) : ℕ) + 1 : ℕ) : ℤ) *
              (List.zipWith (fun (si : ℕ) (ti : ℤ) ↦ (si : ℤ) - ti) s.reverse t.reverse)[j]) /
            QAnalogue.qInt ζ
              ((reflFin hn1 (f (j.cast List.length_reverse).rev) : ℕ) + 1) ^ s.reverse[j] =
      ∏ i : Fin s.length,
        ζ ^ ((((f i : ℕ) + 1 : ℕ) : ℤ) * t[i]) / QAnalogue.qInt ζ ((f i : ℕ) + 1) ^ s[i] := by
  have hrev : s.reverse.length = s.length := List.length_reverse
  let eIdx : Fin s.reverse.length ≃ Fin s.length :=
    ⟨fun j ↦ (j.cast hrev).rev, fun i ↦ i.rev.cast hrev.symm,
      fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hterm : ∀ j : Fin s.reverse.length,
      ζ ^ ((((reflFin hn1 (f (j.cast hrev).rev) : ℕ) + 1 : ℕ) : ℤ) *
          (List.zipWith (fun (si : ℕ) (ti : ℤ) ↦ (si : ℤ) - ti) s.reverse t.reverse)[j]) /
        QAnalogue.qInt ζ ((reflFin hn1 (f (j.cast hrev).rev) : ℕ) + 1) ^ s.reverse[j] =
      (-1 : K) ^ s[eIdx j] *
        (ζ ^ ((((f (eIdx j) : ℕ) + 1 : ℕ) : ℤ) * t[eIdx j]) /
          QAnalogue.qInt ζ ((f (eIdx j) : ℕ) + 1) ^ s[eIdx j]) := by
    intro j
    let i := eIdx j
    have hi_val : (i : ℕ) = s.length - 1 - (j : ℕ) := by simp [i, eIdx]; omega
    have hj_lt : (j : ℕ) < s.length := by have := j.2; omega
    have hsi : s.reverse[j] = s[i] := by
      simp only [Fin.getElem_fin]
      rw [List.getElem_reverse]; congr 1; exact hi_val.symm
    have hti_rev : t.reverse[(j : ℕ)]'(by simp [← hlen, hj_lt]) = t[i] := by
      simp only [Fin.getElem_fin]
      rw [List.getElem_reverse]; congr 1; omega
    have hti : (List.zipWith (fun (si : ℕ) (ti : ℤ) ↦ (si : ℤ) - ti) s.reverse t.reverse)[j] =
        (s[i] : ℤ) - t[i] := by
      simp only [Fin.getElem_fin, List.getElem_zipWith]
      rw [← Fin.getElem_fin s.reverse j, hsi, hti_rev]
      simp only [Fin.getElem_fin]
    have hk_eq : (reflFin hn1 (f (j.cast hrev).rev) : ℕ) + 1 = n - ((f i : ℕ) + 1) := by
      dsimp [reflFin, i, eIdx]; have := (f (j.cast hrev).rev).2; omega
    have hkn : (f i : ℕ) + 1 < n := by have := (f i).2; omega
    rw [hti, hsi, hk_eq]
    exact qHarmonic_term_reflect hn1 hζ (Nat.succ_pos _) hkn s[i] t[i]
  rw [Finset.prod_congr rfl fun j _ ↦ hterm j, Finset.prod_mul_distrib,
    Fintype.prod_equiv eIdx _ (fun i ↦ (-1 : K) ^ s[i]) (fun _ ↦ rfl),
    Fintype.prod_equiv eIdx _ (fun i ↦
      ζ ^ ((((f i : ℕ) + 1 : ℕ) : ℤ) * t[i]) / QAnalogue.qInt ζ ((f i : ℕ) + 1) ^ s[i])
      (fun _ ↦ rfl),
    Finset.prod_pow_eq_pow_sum]
  have hsum_eq : (∑ i : Fin s.length, s[i]) = s.sum := sum_fin_getElem s
  have hsq : (-1 : K) ^ s.sum * (-1 : K) ^ s.sum = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [show (∑ i ∈ Finset.univ, s[i]) = s.sum from hsum_eq, ← mul_assoc, hsq, one_mul]

/-- Reflection identity for finite multiple $q$-harmonic sums at a primitive $n$-th root of unity
$\zeta$ ($n > 0$) in any field $K$, with integer shift tuple `t` matching the length of `s`:
$H_{n-1}(\mathbf{s}; \mathbf{t}; \zeta) =
  (-1)^{w(\mathbf{s})} H_{n-1}(\overline{\mathbf{s}};
    \overline{\mathbf{s}} - \overline{\mathbf{t}}; \zeta)$. -/
theorem qHarmonicSum_cyclotomic_reverse {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (s : List ℕ) (t : List ℤ) (hlen : s.length = t.length) :
    qHarmonicSum ζ (n - 1) s t = (-1 : K) ^ s.sum * qHarmonicSum ζ (n - 1) s.reverse
      (List.zipWith (fun (si : ℕ) (ti : ℤ) ↦ (si : ℤ) - ti) s.reverse t.reverse) := by
  rcases (Nat.succ_le_of_lt hn).eq_or_lt with rfl | hn1
  · rcases eq_or_ne s [] with rfl | hs
    · have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      subst ht; simp
    · have ht : t ≠ [] := fun h ↦ hs (List.eq_nil_of_length_eq_zero (by simpa [h] using hlen))
      have hsr : s.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hs
      have hzip :
          List.zipWith (fun (si : ℕ) (ti : ℤ) ↦ (si : ℤ) - ti) s.reverse t.reverse ≠ [] :=
        List.ne_nil_of_length_pos (by have := List.length_pos_of_ne_nil hs; simp; omega)
      rw [Nat.sub_self, qHarmonicSum_zero_of_ne_nil ζ hs ht,
        qHarmonicSum_zero_of_ne_nil ζ hsr hzip, mul_zero]
  · have hzip_len : s.reverse.length =
        (List.zipWith (fun (si : ℕ) (ti : ℤ) ↦ (si : ℤ) - ti) s.reverse t.reverse).length := by
      simp [hlen]
    have hrev : s.reverse.length = s.length := List.length_reverse
    rw [qHarmonicSum_eq_sum_strictMono ζ (n - 1) hlen,
      qHarmonicSum_eq_sum_strictMono ζ (n - 1) hzip_len, Finset.mul_sum]
    let e : {k : Fin s.length → Fin (n - 1) // StrictMono k} ≃
        {m : Fin s.reverse.length → Fin (n - 1) // StrictMono m} :=
      { toFun := fun k ↦ ⟨fun j ↦ reflFin hn1 (k.1 (j.cast hrev).rev), fun _ _ hj ↦
          (reflFin_lt_iff hn1).mpr (k.2 (Fin.rev_lt_rev.mpr ((Fin.cast_lt_cast hrev).mpr hj)))⟩
        invFun := fun m ↦ ⟨fun i ↦ reflFin hn1 (m.1 (i.rev.cast hrev.symm)), fun _ _ hi ↦
          (reflFin_lt_iff hn1).mpr
            (m.2 ((Fin.cast_lt_cast hrev.symm).mpr (Fin.rev_lt_rev.mpr hi)))⟩
        left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp [reflFin_reflFin])
        right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp [reflFin_reflFin]) }
    exact Fintype.sum_equiv e _ _ fun k ↦
      (qHarmonic_prod_reflect hn1 hζ s t hlen hzip_len k.1).symm

/-- Reflection identity for finite multiple $q$-harmonic sums at a primitive $n$-th root of unity
$\zeta$ ($n > 0$) in any field $K$ with natural-number shift tuple `t`. -/
theorem qHarmonicSum_cyclotomic_reverse_nat {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (s t : List ℕ) (hlen : s.length = t.length) :
    qHarmonicSum ζ (n - 1) s (t.map Int.ofNat) =
      (-1 : K) ^ s.sum * qHarmonicSum ζ (n - 1) s.reverse
        (List.zipWith (fun (si ti : ℕ) ↦ (si : ℤ) - (ti : ℤ)) s.reverse t.reverse) := by
  have h := qHarmonicSum_cyclotomic_reverse hn hζ s (t.map Int.ofNat) (by simpa using hlen)
  rwa [← List.map_reverse, List.zipWith_map_right] at h

/-- Reflection identity for finite multiple $q$-harmonic star sums at a primitive $n$-th root of
unity $\zeta$ ($n > 0$) in any field $K$, with integer shift tuple `t` matching the length of `s`:
$H_{n-1}^\star(\mathbf{s}; \mathbf{t}; \zeta) =
  (-1)^{w(\mathbf{s})} H_{n-1}^\star(\overline{\mathbf{s}};
    \overline{\mathbf{s}} - \overline{\mathbf{t}}; \zeta)$. -/
theorem qHarmonicStarSum_cyclotomic_reverse {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (s : List ℕ) (t : List ℤ) (hlen : s.length = t.length) :
    qHarmonicStarSum ζ (n - 1) s t = (-1 : K) ^ s.sum * qHarmonicStarSum ζ (n - 1) s.reverse
      (List.zipWith (fun (si : ℕ) (ti : ℤ) ↦ (si : ℤ) - ti) s.reverse t.reverse) := by
  rcases (Nat.succ_le_of_lt hn).eq_or_lt with rfl | hn1
  · rcases eq_or_ne s [] with rfl | hs
    · have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      subst ht; simp
    · have ht : t ≠ [] := fun h ↦ hs (List.eq_nil_of_length_eq_zero (by simpa [h] using hlen))
      have hsr : s.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hs
      have hzip :
          List.zipWith (fun (si : ℕ) (ti : ℤ) ↦ (si : ℤ) - ti) s.reverse t.reverse ≠ [] :=
        List.ne_nil_of_length_pos (by have := List.length_pos_of_ne_nil hs; simp; omega)
      rw [Nat.sub_self, qHarmonicStarSum_zero_of_ne_nil ζ hs ht,
        qHarmonicStarSum_zero_of_ne_nil ζ hsr hzip, mul_zero]
  · have hzip_len : s.reverse.length =
        (List.zipWith (fun (si : ℕ) (ti : ℤ) ↦ (si : ℤ) - ti) s.reverse t.reverse).length := by
      simp [hlen]
    have hrev : s.reverse.length = s.length := List.length_reverse
    rw [qHarmonicStarSum_eq_sum_monotone ζ (n - 1) hlen,
      qHarmonicStarSum_eq_sum_monotone ζ (n - 1) hzip_len, Finset.mul_sum]
    let e : {k : Fin s.length → Fin (n - 1) // Monotone k} ≃
        {m : Fin s.reverse.length → Fin (n - 1) // Monotone m} :=
      { toFun := fun k ↦ ⟨fun j ↦ reflFin hn1 (k.1 (j.cast hrev).rev), fun _ _ hj ↦
          (reflFin_le_iff hn1).mpr (k.2 (Fin.rev_le_rev.mpr ((Fin.cast_le_cast hrev).mpr hj)))⟩
        invFun := fun m ↦ ⟨fun i ↦ reflFin hn1 (m.1 (i.rev.cast hrev.symm)), fun _ _ hi ↦
          (reflFin_le_iff hn1).mpr
            (m.2 ((Fin.cast_le_cast hrev.symm).mpr (Fin.rev_le_rev.mpr hi)))⟩
        left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp [reflFin_reflFin])
        right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp [reflFin_reflFin]) }
    exact Fintype.sum_equiv e _ _ fun k ↦
      (qHarmonic_prod_reflect hn1 hζ s t hlen hzip_len k.1).symm

/-- Reflection identity for finite multiple $q$-harmonic star sums at a primitive $n$-th root of
unity $\zeta$ ($n > 0$) in any field $K$ with natural-number shift tuple `t`. -/
theorem qHarmonicStarSum_cyclotomic_reverse_nat {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (s t : List ℕ) (hlen : s.length = t.length) :
    qHarmonicStarSum ζ (n - 1) s (t.map Int.ofNat) =
      (-1 : K) ^ s.sum * qHarmonicStarSum ζ (n - 1) s.reverse
        (List.zipWith (fun (si ti : ℕ) ↦ (si : ℤ) - (ti : ℤ)) s.reverse t.reverse) := by
  have h := qHarmonicStarSum_cyclotomic_reverse hn hζ s (t.map Int.ofNat) (by simpa using hlen)
  rwa [← List.map_reverse, List.zipWith_map_right] at h

private lemma zipWith_sub_map_sub_one (l : List ℕ) :
    List.zipWith (fun (si : ℕ) (ti : ℤ) ↦ (si : ℤ) - ti) l
        (l.map fun (si : ℕ) ↦ (si : ℤ) - 1) =
      List.replicate l.length (1 : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.zipWith_cons_cons, List.replicate_succ, ih]

/-- Cyclotomic specialization of the reflection identity for `cyclotomicQHarmonic`:
$z_n(\mathbf{s}; \zeta) = (-1)^{w(\mathbf{s})} H_{n-1}(\overline{\mathbf{s}}; \{1\}^r; \zeta)$
for any primitive $n$-th root of unity $\zeta$ ($n > 0$) in a field $K$. -/
theorem cyclotomicQHarmonic_eq_neg_one_pow_qHarmonicSum_reverse {K : Type*} [Field K] {n : ℕ}
    (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (s : List ℕ) :
    cyclotomicQHarmonic n s ζ =
      (-1 : K) ^ s.sum * qHarmonicSum ζ (n - 1) s.reverse (List.replicate s.length (1 : ℤ)) := by
  rw [cyclotomicQHarmonic_def, qHarmonicSum_cyclotomic_reverse hn hζ s _ (List.length_map _).symm,
    ← List.map_reverse, zipWith_sub_map_sub_one, List.length_reverse]

/-- Cyclotomic specialization of the reflection identity for `cyclotomicQHarmonicStar`:
$z_n^\star(\mathbf{s}; \zeta) =
  (-1)^{w(\mathbf{s})} H_{n-1}^\star(\overline{\mathbf{s}}; \{1\}^r; \zeta)$
for any primitive $n$-th root of unity $\zeta$ ($n > 0$) in a field $K$. -/
theorem cyclotomicQHarmonicStar_eq_neg_one_pow_qHarmonicStarSum_reverse {K : Type*} [Field K]
    {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (s : List ℕ) :
    cyclotomicQHarmonicStar n s ζ =
      (-1 : K) ^ s.sum *
        qHarmonicStarSum ζ (n - 1) s.reverse (List.replicate s.length (1 : ℤ)) := by
  rw [cyclotomicQHarmonicStar_def,
    qHarmonicStarSum_cyclotomic_reverse hn hζ s _ (List.length_map _).symm,
    ← List.map_reverse, zipWith_sub_map_sub_one, List.length_reverse]

end ReflectionIdentities

section SymmetricThreeTwoOne

private lemma qInt_two_three_add_step {K : Type*} [Field K] {ζ : K} {k : ℕ}
    (hq : QAnalogue.qInt ζ k ≠ 0) :
    ζ ^ (2 * (k : ℤ)) / QAnalogue.qInt ζ k ^ 3 +
        (1 - ζ) * (ζ ^ (k : ℤ) / QAnalogue.qInt ζ k ^ 2) =
      ζ ^ (k : ℤ) / QAnalogue.qInt ζ k ^ 3 := by
  have h1 := QAnalogue.one_sub_mul_qInt ζ k
  have hpow : ζ ^ (2 * (k : ℤ)) = ζ ^ k * ζ ^ k := by
    rw [show (2 : ℤ) * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, two_mul,
      pow_add]
  rw [hpow, zpow_natCast]
  field_simp [hq]
  linear_combination (ζ ^ k) * h1

private lemma getElem_replicate_two_three_two (a b i : ℕ) (hi : i < a + b + 1) :
    (List.replicate a 2 ++ [3] ++ List.replicate b 2)[i]'(by simp; omega) =
      if i = a then 3 else 2 := by
  have heq : List.replicate a 2 ++ [3] ++ List.replicate b 2 =
      List.replicate a 2 ++ (3 :: List.replicate b 2) := List.append_assoc _ _ _
  simp only [heq]
  rcases lt_trichotomy i a with hlt | rfl | hgt
  · rw [ite_eq_right (by omega), List.getElem_append_left (by simp [hlt]),
      List.getElem_replicate]
  · rw [ite_eq_left rfl, List.getElem_append_right (by simp)]
    simp
  · rw [ite_eq_right (by omega), List.getElem_append_right (by simp; omega)]
    have hidx : i - (List.replicate a 2).length = (i - a - 1) + 1 := by simp; omega
    simp only [hidx, List.getElem_cons_succ, List.getElem_replicate]

private lemma cyclotomicQHarmonic_two_three_two_add_mul {K : Type*} [Field K] {n : ℕ}
    (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (a b : ℕ) :
    cyclotomicQHarmonic n (List.replicate a 2 ++ [3] ++ List.replicate b 2) ζ +
        (1 - ζ) * cyclotomicQHarmonic n (List.replicate (a + b + 1) 2) ζ =
      qHarmonicSum ζ (n - 1) (List.replicate a 2 ++ [3] ++ List.replicate b 2)
        (List.replicate (a + b + 1) (1 : ℤ)) := by
  let s := List.replicate a 2 ++ [3] ++ List.replicate b 2
  let s₂ := List.replicate (a + b + 1) 2
  have hs_len : s.length = a + b + 1 := by simp [s]; omega
  have hs2_len : s₂.length = a + b + 1 := by simp [s₂]
  have hrep_len : s.length = (List.replicate (a + b + 1) (1 : ℤ)).length := by
    simp [hs_len]
  change cyclotomicQHarmonic n s ζ + (1 - ζ) * cyclotomicQHarmonic n s₂ ζ =
    qHarmonicSum ζ (n - 1) s (List.replicate (a + b + 1) (1 : ℤ))
  rw [cyclotomicQHarmonic_eq_sum_strictMono n s ζ, cyclotomicQHarmonic_eq_sum_strictMono n s₂ ζ,
    qHarmonicSum_eq_sum_strictMono ζ (n - 1) hrep_len]
  let castFun {m r : ℕ} (h : m = r) :
      {k : Fin m → Fin (n - 1) // StrictMono k} ≃
        {k : Fin r → Fin (n - 1) // StrictMono k} :=
    { toFun := fun k ↦ ⟨fun i ↦ k.1 (i.cast h.symm), fun _ _ hij ↦ k.2 (by simpa using hij)⟩
      invFun := fun k ↦ ⟨fun i ↦ k.1 (i.cast h), fun _ _ hij ↦ k.2 (by simpa using hij)⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  have heq1 :
      (∑ k : {k : Fin s.length → Fin (n - 1) // StrictMono k},
          ∏ i : Fin s.length, ζ ^ ((((k.1 i : ℕ) + 1 : ℕ) : ℤ) * ((s[i] : ℤ) - 1)) /
            QAnalogue.qInt ζ ((k.1 i : ℕ) + 1) ^ s[i]) =
        ∑ k : {k : Fin (a + b + 1) → Fin (n - 1) // StrictMono k},
          ∏ i : Fin (a + b + 1),
            ζ ^ ((((k.1 i : ℕ) + 1 : ℕ) : ℤ) * ((s[(i : ℕ)]'(by omega) : ℤ) - 1)) /
              QAnalogue.qInt ζ ((k.1 i : ℕ) + 1) ^ s[(i : ℕ)]'(by omega) := by
    refine Fintype.sum_equiv (castFun hs_len) _ _ fun k ↦ ?_
    let eI : Fin s.length ≃ Fin (a + b + 1) :=
      ⟨Fin.cast hs_len, Fin.cast hs_len.symm, fun _ ↦ by simp, fun _ ↦ by simp⟩
    exact Fintype.prod_equiv eI _ _ fun i ↦ rfl
  have heq2 :
      (∑ k : {k : Fin s₂.length → Fin (n - 1) // StrictMono k},
          ∏ i : Fin s₂.length, ζ ^ ((((k.1 i : ℕ) + 1 : ℕ) : ℤ) * ((s₂[i] : ℤ) - 1)) /
            QAnalogue.qInt ζ ((k.1 i : ℕ) + 1) ^ s₂[i]) =
        ∑ k : {k : Fin (a + b + 1) → Fin (n - 1) // StrictMono k},
          ∏ i : Fin (a + b + 1),
            ζ ^ (((k.1 i : ℕ) + 1 : ℕ) : ℤ) / QAnalogue.qInt ζ ((k.1 i : ℕ) + 1) ^ 2 := by
    refine Fintype.sum_equiv (castFun hs2_len) _ _ fun k ↦ ?_
    let eI : Fin s₂.length ≃ Fin (a + b + 1) :=
      ⟨Fin.cast hs2_len, Fin.cast hs2_len.symm, fun _ ↦ by simp, fun _ ↦ by simp⟩
    refine Fintype.prod_equiv eI _ _ fun i ↦ ?_
    have hs2i : s₂[(i : ℕ)] = 2 := by simp [s₂]
    simp [hs2i, castFun, eI]
  have heq3 :
      (∑ k : {k : Fin s.length → Fin (n - 1) // StrictMono k},
          ∏ i : Fin s.length,
            ζ ^ ((((k.1 i : ℕ) + 1 : ℕ) : ℤ) * (List.replicate (a + b + 1) (1 : ℤ))[i]) /
              QAnalogue.qInt ζ ((k.1 i : ℕ) + 1) ^ s[i]) =
        ∑ k : {k : Fin (a + b + 1) → Fin (n - 1) // StrictMono k},
          ∏ i : Fin (a + b + 1),
            ζ ^ (((k.1 i : ℕ) + 1 : ℕ) : ℤ) /
              QAnalogue.qInt ζ ((k.1 i : ℕ) + 1) ^ s[(i : ℕ)]'(by omega) := by
    refine Fintype.sum_equiv (castFun hs_len) _ _ fun k ↦ ?_
    let eI : Fin s.length ≃ Fin (a + b + 1) :=
      ⟨Fin.cast hs_len, Fin.cast hs_len.symm, fun _ ↦ by simp, fun _ ↦ by simp⟩
    refine Fintype.prod_equiv eI _ _ fun i ↦ ?_
    have hri : (List.replicate (a + b + 1) (1 : ℤ))[(i : ℕ)]'(by simp; omega) = 1 := by
      simp [List.getElem_replicate]
    simp [castFun, eI, hri]
  rw [heq1, heq2, heq3, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let i₀ : Fin (a + b + 1) := ⟨a, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hrest1 :
      (∏ i ∈ Finset.univ.erase i₀,
          ζ ^ ((((k.1 i : ℕ) + 1 : ℕ) : ℤ) * ((s[(i : ℕ)]'(by omega) : ℤ) - 1)) /
            QAnalogue.qInt ζ ((k.1 i : ℕ) + 1) ^ s[(i : ℕ)]'(by omega)) =
        ∏ i ∈ Finset.univ.erase i₀,
          ζ ^ (((k.1 i : ℕ) + 1 : ℕ) : ℤ) / QAnalogue.qInt ζ ((k.1 i : ℕ) + 1) ^ 2 := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : (i : ℕ) ≠ a := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hsi : s[(i : ℕ)]'(by omega) = 2 := by
      simpa [s, hne] using getElem_replicate_two_three_two a b i.1 i.2
    simp [hsi]
  have hrest3 :
      (∏ i ∈ Finset.univ.erase i₀,
          ζ ^ (((k.1 i : ℕ) + 1 : ℕ) : ℤ) /
            QAnalogue.qInt ζ ((k.1 i : ℕ) + 1) ^ s[(i : ℕ)]'(by omega)) =
        ∏ i ∈ Finset.univ.erase i₀,
          ζ ^ (((k.1 i : ℕ) + 1 : ℕ) : ℤ) / QAnalogue.qInt ζ ((k.1 i : ℕ) + 1) ^ 2 := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : (i : ℕ) ≠ a := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hsi : s[(i : ℕ)]'(by omega) = 2 := by
      simpa [s, hne] using getElem_replicate_two_three_two a b i.1 i.2
    simp [hsi]
  have hsi0 : s[(i₀ : ℕ)]'(by omega) = 3 := by simp [s, i₀]
  have hq0 : QAnalogue.qInt ζ ((k.1 i₀ : ℕ) + 1) ≠ 0 := by
    have hklt : (k.1 i₀ : ℕ) + 1 < n := by have := (k.1 i₀).2; omega
    exact qInt_ne_zero_of_isPrimitiveRoot hζ (Nat.succ_pos _) hklt
  rw [hrest1, hrest3, hsi0]
  have hstep := qInt_two_three_add_step hq0
  have hexp0 : ((((k.1 i₀ : ℕ) + 1 : ℕ) : ℤ) * (((3 : ℕ) : ℤ) - 1)) =
      2 * (((k.1 i₀ : ℕ) + 1 : ℕ) : ℤ) := by ring
  rw [hexp0]
  linear_combination
    (∏ i ∈ Finset.univ.erase i₀,
      ζ ^ (((k.1 i : ℕ) + 1 : ℕ) : ℤ) / QAnalogue.qInt ζ ((k.1 i : ℕ) + 1) ^ 2) * hstep

/-- Closed binomial evaluation of the symmetric pair
$z_n(\{2\}^a, 3, \{2\}^b; \zeta) + z_n(\{2\}^b, 3, \{2\}^a; \zeta)$ for all $a, b \in \mathbb{N}$
and any primitive $n$-th root of unity $\zeta$ ($n > 0$) in a characteristic-zero field $K$:
$z_n(\{2\}^a, 3, \{2\}^b; \zeta) + z_n(\{2\}^b, 3, \{2\}^a; \zeta) =
  \frac{(-1)^{a + b}}{n (a + b + 2)} \binom{n + a + b + 1}{2 (a + b) + 3}
    (1 - \zeta)^{2 (a + b) + 3}$. -/
theorem cyclotomicQHarmonic_two_three_two_add_symm {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (a b : ℕ) :
    cyclotomicQHarmonic n (List.replicate a 2 ++ [3] ++ List.replicate b 2) ζ +
        cyclotomicQHarmonic n (List.replicate b 2 ++ [3] ++ List.replicate a 2) ζ =
      ((-1 : K) ^ (a + b) / ((n : K) * ((a + b + 2 : ℕ) : K))) *
        (((n + a + b + 1).choose (2 * (a + b) + 3) : ℕ) : K) *
        (1 - ζ) ^ (2 * (a + b) + 3) := by
  let s := List.replicate a 2 ++ [3] ++ List.replicate b 2
  let sRev := List.replicate b 2 ++ [3] ++ List.replicate a 2
  have hs_rev : sRev.reverse = s := by simp [s, sRev, List.append_assoc]
  have hs_len : sRev.length = a + b + 1 := by simp [sRev]; omega
  have hs_sum : sRev.sum = 2 * (a + b + 1) + 1 := by simp [sRev]; ring
  have hneg_pow : (-1 : K) ^ sRev.sum = -1 := by
    rw [hs_sum, pow_add, pow_mul]; norm_num
  have hrefl : cyclotomicQHarmonic n sRev ζ =
      -qHarmonicSum ζ (n - 1) s (List.replicate (a + b + 1) (1 : ℤ)) := by
    rw [cyclotomicQHarmonic_eq_neg_one_pow_qHarmonicSum_reverse hn hζ sRev, hs_rev, hs_len,
      hneg_pow, neg_one_mul]
  have hadd := cyclotomicQHarmonic_two_three_two_add_mul hn hζ a b
  have hsymm : cyclotomicQHarmonic n s ζ + cyclotomicQHarmonic n sRev ζ =
      -(1 - ζ) * cyclotomicQHarmonic n (List.replicate (a + b + 1) 2) ζ := by
    linear_combination hadd + hrefl
  rw [hsymm, cyclotomicQHarmonic_replicate_two hn hζ (a + b + 1)]
  have hpow1 : -((-1 : K) ^ (a + b + 1)) = (-1 : K) ^ (a + b) := by
    rw [pow_succ]; ring
  have hpow2 : (1 - ζ) * (1 - ζ) ^ (2 * (a + b + 1)) = (1 - ζ) ^ (2 * (a + b) + 3) := by
    rw [← pow_succ', show 2 * (a + b + 1) + 1 = 2 * (a + b) + 3 by omega]
  have hchoose : n + (a + b + 1) = n + a + b + 1 := by omega
  have hbot : 2 * (a + b + 1) + 1 = 2 * (a + b) + 3 := by omega
  have hden : a + b + 1 + 1 = a + b + 2 := by omega
  rw [hchoose, hbot, hden]
  linear_combination
    (((n + a + b + 1).choose (2 * (a + b) + 3) : ℕ) : K) /
      ((n : K) * ((a + b + 2 : ℕ) : K)) * ((1 - ζ) ^ (2 * (a + b) + 3) * hpow1 +
        (-1 : K) ^ (a + b + 1) * hpow2)

end SymmetricThreeTwoOne

section Witnesses

/-- Concrete depth-$2$ reflection witness at $n = 4$, $\zeta = i$, $\mathbf{s} = [2, 1]$, and
$\mathbf{t} = [1, 0]$ over $\mathbb{C}$: both $H_3([2, 1]; [1, 0]; i)$ and
$(-1)^3 H_3([1, 2]; [1, 1]; i)$ equal $2 + \frac{i}{2}$. -/
theorem qHarmonicSum_reverse_four_witness :
    qHarmonicSum Complex.I (4 - 1) [2, 1] [(1 : ℤ), 0] = 2 + Complex.I / 2 ∧
      (-1 : ℂ) ^ ([2, 1] : List ℕ).sum *
          qHarmonicSum Complex.I (4 - 1) [1, 2] [(1 : ℤ), 1] =
        2 + Complex.I / 2 := by
  have hL : qHarmonicSum Complex.I (4 - 1) [2, 1] [(1 : ℤ), 0] = 2 + Complex.I / 2 := by
    rw [show (4 - 1 : ℕ) = 3 by rfl, show ([2, 1] : List ℕ) = [2] ++ [1] by rfl,
      show ([(1 : ℤ), 0] : List ℤ) = [(1 : ℤ)] ++ [(0 : ℤ)] by rfl,
      qHarmonicSum_append_singleton Complex.I 3 (by decide),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 3), Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]
    simp only [qHarmonicSum_singleton, Finset.Icc_eq_empty (by decide : ¬1 ≤ 0),
      Finset.sum_empty, Finset.Icc_self, Finset.sum_singleton,
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), QAnalogue.qInt_def,
      Finset.sum_range_succ, Finset.range_zero]
    have hne : (1 + Complex.I : ℂ) ≠ 0 := by norm_num [Complex.ext_iff]
    norm_num [Complex.I_sq]; field_simp [hne, Complex.I_ne_zero]
    simp [Complex.ext_iff, sq]; norm_num
  have hR := qHarmonicSum_cyclotomic_reverse (by decide : 0 < 4) Complex.isPrimitiveRoot_I
    [2, 1] [(1 : ℤ), 0] (by decide)
  have hR' : (-1 : ℂ) ^ ([2, 1] : List ℕ).sum *
      qHarmonicSum Complex.I (4 - 1) [1, 2] [(1 : ℤ), 1] = 2 + Complex.I / 2 := by
    simpa using hR.symm.trans hL
  exact ⟨hL, hR'⟩

/-- Concrete symmetric $(2^1, 3, 2^0)$ witness at $n = 4$ and $\zeta = i$ over $\mathbb{C}$:
$z_4([2, 3]; i) + z_4([3, 2]; i) = -\frac{1}{2}(1 - i)^5$. -/
theorem cyclotomicQHarmonic_two_three_two_four_witness :
    cyclotomicQHarmonic 4 (List.replicate 1 2 ++ [3] ++ List.replicate 0 2) Complex.I +
        cyclotomicQHarmonic 4 (List.replicate 0 2 ++ [3] ++ List.replicate 1 2) Complex.I =
      -(1 / 2 : ℂ) * (1 - Complex.I) ^ 5 := by
  rw [cyclotomicQHarmonic_two_three_two_add_symm (by decide : 0 < 4)
    Complex.isPrimitiveRoot_I 1 0]
  norm_num

/-- Concrete symmetric $(2^0, 3, 2^0)$ witness at $n = 2$ and $\zeta = -1$ over $\mathbb{C}$:
$z_2([3]; -1) + z_2([3]; -1) = 2$. -/
theorem cyclotomicQHarmonic_two_three_two_two_witness :
    cyclotomicQHarmonic 2 (List.replicate 0 2 ++ [3] ++ List.replicate 0 2) (-1 : ℂ) +
        cyclotomicQHarmonic 2 (List.replicate 0 2 ++ [3] ++ List.replicate 0 2) (-1 : ℂ) =
      2 := by
  rw [cyclotomicQHarmonic_two_three_two_add_symm (by decide : 0 < 2)
    (IsPrimitiveRoot.neg_one 0 two_ne_zero.symm) 0 0]
  norm_num

end Witnesses

end Papers.arxiv_2101_03576
