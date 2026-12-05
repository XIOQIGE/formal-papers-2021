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
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Ring

/-!
# Graves' Algorithm for the Minimal Euclidean Function on $\mathbb{Z}[i]$

This module formalizes Hester Graves' explicit algorithm for evaluating Motzkin's minimal
Euclidean function $\phi_{\mathbb{Z}[i]}$ on the Gaussian integers (`GaussianInt`) from
`main.tex`, proved under standard Lean axioms on top of
`PaperLib.RingTheory.EuclideanDomain.GaussianInt`:

- **Octagonal radius sequence $w_n$**: paper identities for `GaussianInt.wSeq` at even and odd
  indices (`wSeq_even_eq`, `wSeq_odd_eq`), doubling (`wSeq_add_two_eq`), and step differences
  (`wSeq_step_diff_eq`).
- **Main algorithmic theorem (`alg_theo`)**: exact characterization of
  $\phi_{\mathbb{Z}[i]}(z)$ in terms of the maximal exponent $j = v_2(z)$ with $2^j \mid z$
  (`GaussianInt.twoVal`, implicitly forcing $z \ne 0$), the minimal index $m$ with
  $\ell_\infty(z) / 2^j \le w_m - 2$, and the $\ell_1$-test $\ell_1(z) / 2^j \le w_{m+1} - 3$.
- **Binary algorithm (`binaryStepM`, `binaryPhi`)**: coordinate-symmetry reduction
  (`minimalEuclideanFunction_symm_coords`), level-set decomposition (`phi_preimage_singleton_eq`),
  verbatim implementation of Steps 1–4 using `Nat.log 2`, and soundness proofs
  (`binaryPhi_eq_minimalEuclideanFunction`, `binaryPhi_eq_minimalEuclideanFunction_all`), including
  analysis of the boundary case $p = 1, b = 2^j$ where `binaryStepM` produces $1$ rather than $0$
  while `binaryPhi` still evaluates to $2j + 1 = \phi_{\mathbb{Z}[i]}(z)$.
- **Worked example (`example_computation_90_add_44i`)**: step-by-step verification for
  $z = 90 + 44i$ giving $j = 1$, $m = 8$, and $\phi_{\mathbb{Z}[i]}(90 + 44i) = 11$.

## Main declarations

- `wSeq_even_eq`, `wSeq_odd_eq`, `wSeq_add_two_eq`, `wSeq_step_diff_eq`: identities for $w_n$.
- `alg_theo`: algorithmic evaluation formula for $\phi_{\mathbb{Z}[i]}(z)$.
- `phi_preimage_singleton_eq`: $\phi_{\mathbb{Z}[i]}^{-1}(\{n\})$ in terms of $B_n$.
- `minimalEuclideanFunction_symm_coords`: invariance under coordinate absolute values and swapping.
- `binaryStepM`, `binaryPhi`: Steps 3 and 4 of Graves' binary algorithm.
- `binaryStepM_spec`, `binaryStepM_eq_smallest_m`: minimality of `binaryStepM` away from the
  $p = 1, b = 2^j$ case.
- `binaryPhi_eq_minimalEuclideanFunction`, `binaryPhi_eq_minimalEuclideanFunction_all`:
  correctness of `binaryPhi` against `minimalEuclideanFunction GaussianInt`.
- `example_computation_90_add_44i`: verification of $90 + 44i$.

## Source correspondence

Cites `main.tex`:

- Section 1 (`Definition` and following identities, lines 166–175):
  `wSeq_even_eq`, `wSeq_odd_eq`, `wSeq_add_two_eq`, `wSeq_step_diff_eq`.
- Section 1 (`Theorem \ref{alg_theo}`, lines 177–186) and Section 3 (lines 1057–1064): `alg_theo`.
- Section 3 (lines 1048–1091): `phi_preimage_singleton_eq`,
  `minimalEuclideanFunction_symm_coords`, `binaryStepM`, `binaryPhi`, `binaryStepM_eq_smallest_m`,
  `binaryPhi_eq_minimalEuclideanFunction`, `binaryPhi_eq_minimalEuclideanFunction_all`.
- Section 3 (`Example \ref{computation}`, lines 1093–1095): `example_computation_90_add_44i`.

## Formalization Notes

None. In Step 3 of the binary algorithm (lines 1079–1083), when $p = 1$ and $b = 2^j$ (i.e.
$a = b = 2^j$, corresponding to $z = 2^j (\pm 1 \pm i)$), the algorithm assigns $M = 1$ whereas the
smallest $m$ satisfying $\max(|a|, |b|) / 2^j \le w_m - 2$ is $m = 0$; Step 4 nevertheless yields
$1 + 2j = 0 + 2j + 1 = \phi_{\mathbb{Z}[i]}(z)$, so the algorithm's output `binaryPhi z` remains
exact for all $z \in \mathbb{Z}[i]$.
-/

@[expose] public section

namespace Papers.arxiv_2110_13112

open GaussianInt EuclideanDomain Zsqrtd

/-! ### Octagonal radius sequence `wSeq` identities -/

/-- Even-index formula for the radius sequence: $w_{2k} = 2^{k+1} + 2^k$. -/
theorem wSeq_even_eq (k : ℕ) : wSeq (2 * k) = 2 ^ (k + 1) + 2 ^ k :=
  wSeq_two_mul k

/-- Odd-index formula for the radius sequence: $w_{2k+1} = 2^{k+2}$. -/
theorem wSeq_odd_eq (k : ℕ) : wSeq (2 * k + 1) = 2 ^ (k + 2) :=
  wSeq_two_mul_add_one k

/-- Doubling identity for the radius sequence: $w_{n+2} = 2 w_n$. -/
theorem wSeq_add_two_eq (n : ℕ) : wSeq (n + 2) = 2 * wSeq n :=
  wSeq_add_two n

/-- Half-step difference identities for $k \ge 1$:
$w_{2k+1} - w_{2k} = 2^k$ and $w_{2k} - w_{2k-1} = 2^k$. -/
theorem wSeq_step_diff_eq {k : ℕ} (hk : 1 ≤ k) :
    wSeq (2 * k + 1) - wSeq (2 * k) = 2 ^ k ∧ wSeq (2 * k) - wSeq (2 * k - 1) = 2 ^ k :=
  ⟨wSeq_two_mul_add_one_sub k, wSeq_two_mul_sub_pred hk⟩

/-! ### Main algorithmic theorem (`alg_theo`) -/

private lemma twoVal_eq_of_int_dvd {z : GaussianInt} (hz : z ≠ 0) {j : ℕ}
    (hj_dvd : (2 : ℤ) ^ j ∣ z.re ∧ (2 : ℤ) ^ j ∣ z.im)
    (hj_max : ¬ ((2 : ℤ) ^ (j + 1) ∣ z.re ∧ (2 : ℤ) ^ (j + 1) ∣ z.im)) :
    z.twoVal = j := by
  rw [twoVal_eq_iff hz j, two_pow_dvd_iff, two_pow_dvd_iff]
  exact ⟨hj_dvd, hj_max⟩

private lemma twoVal_two_pow_mul {k : ℕ} {t : GaussianInt} (ht0 : t ≠ 0) (ht_tv : t.twoVal = 0) :
    ((2 : GaussianInt) ^ k * t).twoVal = k := by
  have hne : (2 : GaussianInt) ^ k * t ≠ 0 := mul_ne_zero (pow_ne_zero k (by decide)) ht0
  rw [twoVal_eq_iff hne k]
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero k (by decide))]
  simpa using ((twoVal_eq_iff ht0 0).mp ht_tv).2

private lemma mem_baseOnePlusISet_iff_of_two_pow_mul {z s : GaussianInt} {j n : ℕ}
    (hs_ne : s ≠ 0) (hs_tv : s.twoVal = 0) (hz_eq : z = (2 : GaussianInt) ^ j * s) :
    z ∈ baseOnePlusISet n ↔ 2 * j ≤ n ∧ s ∈ snowflakeSet (n - 2 * j) := by
  have hz_ne : z ≠ 0 := hz_eq ▸ mul_ne_zero (pow_ne_zero j (by decide)) hs_ne
  constructor
  · intro hz_mem
    have hU := (baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet n).subset ⟨hz_mem, hz_ne⟩
    rw [Set.mem_iUnion₂] at hU
    rcases hU with ⟨j', hj', s', hs', heq⟩
    dsimp only at heq
    have hs'_info := (mem_snowflakeSet_iff _ _).mp hs'
    have htv1 : ((2 : GaussianInt) ^ j' * s').twoVal = j' :=
      twoVal_two_pow_mul hs'_info.1 hs'_info.2.1
    have htv2 : z.twoVal = j := by
      rw [hz_eq]
      exact twoVal_two_pow_mul hs_ne hs_tv
    have hj_eq : j' = j := by rw [← htv1, heq, htv2]
    subst hj_eq
    have hj_le : 2 * j' ≤ n := by
      rw [Finset.mem_range] at hj'
      omega
    have hs_eq' : s' = s := by
      apply mul_left_cancel₀ (pow_ne_zero j' (by decide : (2 : GaussianInt) ≠ 0))
      exact heq.trans hz_eq
    exact ⟨hj_le, hs_eq' ▸ hs'⟩
  · rintro ⟨h2j, hs⟩
    have hz_mem : z ∈ baseOnePlusISet n \ {0} := by
      rw [baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet n, Set.mem_iUnion₂]
      exact ⟨j, Finset.mem_range.mpr (by omega), s, hs, hz_eq.symm⟩
    exact hz_mem.1

private lemma linfNorm_div_two_pow_of_eq {z s : GaussianInt} {j : ℕ}
    (hz_eq : z = (2 : GaussianInt) ^ j * s) :
    linfNorm z / (2 : ℤ) ^ j = linfNorm s := by
  have hcast : (2 : GaussianInt) ^ j = (((2 : ℤ) ^ j : ℤ) : GaussianInt) := by push_cast; rfl
  have hp0 : (0 : ℤ) ≤ (2 : ℤ) ^ j := pow_nonneg (by decide) j
  have hpne : (2 : ℤ) ^ j ≠ 0 := pow_ne_zero j (by decide)
  rw [hz_eq, hcast, linfNorm_intCast_mul, abs_of_nonneg hp0, Int.mul_ediv_cancel_left _ hpne]

private lemma l1Norm_div_two_pow_of_eq {z s : GaussianInt} {j : ℕ}
    (hz_eq : z = (2 : GaussianInt) ^ j * s) :
    l1Norm z / (2 : ℤ) ^ j = l1Norm s := by
  have hcast : (2 : GaussianInt) ^ j = (((2 : ℤ) ^ j : ℤ) : GaussianInt) := by push_cast; rfl
  have hp0 : (0 : ℤ) ≤ (2 : ℤ) ^ j := pow_nonneg (by decide) j
  have hpne : (2 : ℤ) ^ j ≠ 0 := pow_ne_zero j (by decide)
  rw [hz_eq, hcast, l1Norm_intCast_mul, abs_of_nonneg hp0, Int.mul_ediv_cancel_left _ hpne]

/-- **Main Algorithmic Characterization** of Motzkin's minimal Euclidean function on
$\mathbb{Z}[i]$: if $z \in \mathbb{Z}[i]$ and $j \in \mathbb{N}$ is the largest exponent with
$2^j \mid z$ (forcing $z \ne 0$), while $m \in \mathbb{N}$ is the least natural number satisfying
$\ell_\infty(z) / 2^j \le w_m - 2$, then $\phi_{\mathbb{Z}[i]}(z) = m + 2j$ when
$\ell_1(z) / 2^j \le w_{m+1} - 3$, and $m + 2j + 1$ otherwise. -/
theorem alg_theo {z : GaussianInt} {j m : ℕ}
    (hj_dvd : (2 : ℤ) ^ j ∣ z.re ∧ (2 : ℤ) ^ j ∣ z.im)
    (hj_max : ¬ ((2 : ℤ) ^ (j + 1) ∣ z.re ∧ (2 : ℤ) ^ (j + 1) ∣ z.im))
    (hm_le : linfNorm z / (2 : ℤ) ^ j ≤ (wSeq m : ℤ) - 2)
    (hm_min : ∀ m' < m, ¬ (linfNorm z / (2 : ℤ) ^ j ≤ (wSeq m' : ℤ) - 2)) :
    minimalEuclideanFunction GaussianInt z =
      if l1Norm z / (2 : ℤ) ^ j ≤ (wSeq (m + 1) : ℤ) - 3 then
        m + 2 * j
      else
        m + 2 * j + 1 := by
  have hz : z ≠ 0 := by
    rintro rfl
    exact hj_max ⟨dvd_zero _, dvd_zero _⟩
  have hj_eq : z.twoVal = j := twoVal_eq_of_int_dvd hz hj_dvd hj_max
  obtain ⟨s, hs_eq⟩ := two_pow_twoVal_dvd z
  rw [hj_eq] at hs_eq
  have hs_ne : s ≠ 0 := by
    rintro rfl
    exact hz (by simp [hs_eq])
  have hs_tv : s.twoVal = 0 := by
    rw [twoVal_eq_iff hs_ne 0, pow_zero, pow_one]
    refine ⟨one_dvd _, fun h ↦ ?_⟩
    have hdvd : (2 : GaussianInt) ^ (j + 1) ∣ z := by
      rw [hs_eq, pow_succ]
      exact mul_dvd_mul_left _ h
    exact hj_max ((two_pow_dvd_iff (j + 1) z).mp hdvd)
  have hlinf_s : linfNorm z / (2 : ℤ) ^ j = linfNorm s := linfNorm_div_two_pow_of_eq hs_eq
  have hl1_s : l1Norm z / (2 : ℤ) ^ j = l1Norm s := l1Norm_div_two_pow_of_eq hs_eq
  split_ifs with hl1
  · have hupper : minimalEuclideanFunction GaussianInt z ≤ m + 2 * j := by
      rw [minimalEuclideanFunction_gaussianInt_le_iff,
        mem_baseOnePlusISet_iff_of_two_pow_mul hs_ne hs_tv hs_eq]
      refine ⟨by omega, ?_⟩
      have hm0 : m + 2 * j - 2 * j = m := by omega
      rw [hm0, mem_snowflakeSet_iff, mem_octagonalBound_iff]
      exact ⟨hs_ne, hs_tv, hlinf_s ▸ hm_le, hl1_s ▸ hl1⟩
    have hlower : m + 2 * j ≤ minimalEuclideanFunction GaussianInt z := by
      by_cases h0 : m + 2 * j = 0
      · omega
      · by_contra hlt
        have hle : minimalEuclideanFunction GaussianInt z ≤ m + 2 * j - 1 := by omega
        rw [minimalEuclideanFunction_gaussianInt_le_iff,
          mem_baseOnePlusISet_iff_of_two_pow_mul hs_ne hs_tv hs_eq] at hle
        rcases hle with ⟨h2j, hs_mem⟩
        have hm1 : 1 ≤ m := by omega
        have hs_o := ((mem_octagonalBound_iff _ s).mp ((mem_snowflakeSet_iff _ s).mp hs_mem).2.2).1
        have hidx : m + 2 * j - 1 - 2 * j = m - 1 := by omega
        rw [hidx] at hs_o
        exact hm_min (m - 1) (by omega) (hlinf_s ▸ hs_o)
    omega
  · have hupper : minimalEuclideanFunction GaussianInt z ≤ m + 2 * j + 1 := by
      rw [minimalEuclideanFunction_gaussianInt_le_iff,
        mem_baseOnePlusISet_iff_of_two_pow_mul hs_ne hs_tv hs_eq]
      refine ⟨by omega, ?_⟩
      have hm1 : m + 2 * j + 1 - 2 * j = m + 1 := by omega
      rw [hm1, mem_snowflakeSet_iff, mem_octagonalBound_iff]
      have hw_mono : (wSeq m : ℤ) ≤ wSeq (m + 1) := by
        exact_mod_cast wSeq_le_wSeq (Nat.le_succ m)
      have hw_add2 : (wSeq (m + 2) : ℤ) = 2 * (wSeq m : ℤ) := by
        exact_mod_cast wSeq_add_two m
      have hl1_bound : l1Norm s ≤ (wSeq (m + 1 + 1) : ℤ) - 3 := by
        have h2linf := l1Norm_le_two_mul_linfNorm s
        have hlinf_le : linfNorm s ≤ (wSeq m : ℤ) - 2 := hlinf_s ▸ hm_le
        have heq : m + 1 + 1 = m + 2 := rfl
        rw [heq]
        omega
      exact ⟨hs_ne, hs_tv, by omega, hl1_bound⟩
    have hlower : m + 2 * j + 1 ≤ minimalEuclideanFunction GaussianInt z := by
      by_contra hlt
      have hle : minimalEuclideanFunction GaussianInt z ≤ m + 2 * j := by omega
      rw [minimalEuclideanFunction_gaussianInt_le_iff,
        mem_baseOnePlusISet_iff_of_two_pow_mul hs_ne hs_tv hs_eq] at hle
      have hs_l1 : l1Norm s ≤ (wSeq (m + 1) : ℤ) - 3 := by
        have hs_mem := hle.2
        have hm0 : m + 2 * j - 2 * j = m := by omega
        rw [hm0, mem_snowflakeSet_iff, mem_octagonalBound_iff] at hs_mem
        exact hs_mem.2.2.2
      exact hl1 (hl1_s ▸ hs_l1)
    omega

/-! ### Section 3: Preimage characterization, coordinate symmetry, and binary algorithm -/

/-- Fiber characterization of $\phi_{\mathbb{Z}[i]}$ in terms of the base-$(1 + i)$ digit-ball sets
$B_n$: $\phi_{\mathbb{Z}[i]}^{-1}(\{0\}) = B_0$ and
$\phi_{\mathbb{Z}[i]}^{-1}(\{k + 1\}) = B_{k+1} \setminus B_k$. -/
theorem phi_preimage_singleton_eq (n : ℕ) :
    (minimalEuclideanFunction GaussianInt) ⁻¹' {n} =
      match n with
      | 0 => baseOnePlusISet 0
      | k + 1 => baseOnePlusISet (k + 1) \ baseOnePlusISet k := by
  ext z
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  match n with
  | 0 =>
    rw [← Nat.le_zero, minimalEuclideanFunction_gaussianInt_le_iff]
  | k + 1 =>
    rw [Set.mem_sdiff, ← minimalEuclideanFunction_gaussianInt_le_iff,
      ← minimalEuclideanFunction_gaussianInt_le_iff]
    omega

private lemma minimalEuclideanFunction_star (z : GaussianInt) :
    minimalEuclideanFunction GaussianInt (star z) = minimalEuclideanFunction GaussianInt z := by
  simp_rw [minimalEuclideanFunction_gaussianInt_eq_sInf, star_mem_baseOnePlusISet_iff]

/-- Coordinate symmetry of $\phi_{\mathbb{Z}[i]}$:
$\phi_{\mathbb{Z}[i]}(a + b i) = \phi_{\mathbb{Z}[i]}(\max(|a|, |b|) + \min(|a|, |b|) i)$. -/
theorem minimalEuclideanFunction_symm_coords (a b : ℤ) :
    minimalEuclideanFunction GaussianInt ⟨a, b⟩ =
      minimalEuclideanFunction GaussianInt ⟨max |a| |b|, min |a| |b|⟩ := by
  let z : GaussianInt := ⟨a, b⟩
  let w : GaussianInt := z.alignUnit * z
  have hw_phi : minimalEuclideanFunction GaussianInt w =
      minimalEuclideanFunction GaussianInt z :=
    minimalEuclideanFunction_unit_mul (isUnit_alignUnit z) z
  have hw_re : w.re = max |a| |b| := by
    simpa [w, z, linfNorm_def] using re_alignUnit_mul z
  have hw_im_abs : |w.im| = min |a| |b| := by
    simpa [w, z, minAbsCoord_def] using abs_im_alignUnit_mul z
  by_cases him : 0 ≤ w.im
  · have hw_eq : w = ⟨max |a| |b|, min |a| |b|⟩ := by
      ext
      · exact hw_re
      · rw [← abs_of_nonneg him, hw_im_abs]
    rw [← hw_eq, hw_phi]
  · have hneg : 0 ≤ -w.im := by omega
    have hw_eq : star w = ⟨max |a| |b|, min |a| |b|⟩ := by
      ext
      · simp [hw_re]
      · simp only [Zsqrtd.im_star]
        rw [← abs_of_nonneg hneg, abs_neg, hw_im_abs]
    rw [← hw_eq, minimalEuclideanFunction_star, hw_phi]

/-- Step 3 of Graves' binary algorithm computing the index parameter $m$ from
$a = \max(|\mathrm{Re}(z)|, |\mathrm{Im}(z)|)$, $b = \min(|\mathrm{Re}(z)|, |\mathrm{Im}(z)|)$,
$j = v_2(z)$, and $p = \lfloor \log_2(a / 2^j + 2) \rfloor$.

When $p = 1$ and $b = 2^j$ (so $z = 2^j(\pm 1 \pm i)$), this follows the paper verbatim and returns
$1$ rather than the minimal $m = 0$ of `alg_theo`; Step 4 (`binaryPhi`) still produces $2j + 1$. -/
def binaryStepM (z : GaussianInt) : ℕ :=
  let a := max z.re.natAbs z.im.natAbs
  let b := min z.re.natAbs z.im.natAbs
  let j := z.twoVal
  let x := a / 2 ^ j + 2
  let p := Nat.log 2 x
  if p = 1 then
    if b = 0 then 0 else 1
  else if x = 2 ^ p then
    2 * p - 3
  else if x ≤ 2 ^ p + 2 ^ (p - 1) then
    2 * p - 2
  else
    2 * p - 1

/-- Definitional formula for `binaryStepM`. -/
lemma binaryStepM_def (z : GaussianInt) :
    binaryStepM z =
      let a := max z.re.natAbs z.im.natAbs
      let b := min z.re.natAbs z.im.natAbs
      let j := z.twoVal
      let x := a / 2 ^ j + 2
      let p := Nat.log 2 x
      if p = 1 then
        if b = 0 then 0 else 1
      else if x = 2 ^ p then
        2 * p - 3
      else if x ≤ 2 ^ p + 2 ^ (p - 1) then
        2 * p - 2
      else
        2 * p - 1 :=
  rfl

/-- Step 4 of Graves' binary algorithm evaluating $\phi_{\mathbb{Z}[i]}(z)$ on $\mathbb{Z}[i]$
(returning $0$ at $z = 0$). -/
def binaryPhi (z : GaussianInt) : ℕ :=
  if z = 0 then 0
  else
    let m := binaryStepM z
    let j := z.twoVal
    if (z.re.natAbs + z.im.natAbs) / 2 ^ j + 3 ≤ wSeq (m + 1) then
      m + 2 * j
    else
      m + 2 * j + 1

/-- Definitional formula for `binaryPhi`. -/
lemma binaryPhi_def (z : GaussianInt) :
    binaryPhi z =
      if z = 0 then 0
      else
        let m := binaryStepM z
        let j := z.twoVal
        if (z.re.natAbs + z.im.natAbs) / 2 ^ j + 3 ≤ wSeq (m + 1) then
          m + 2 * j
        else
          m + 2 * j + 1 :=
  rfl

/-- Value of `binaryPhi` at $0 \in \mathbb{Z}[i]$. -/
@[simp, grind =]
theorem binaryPhi_zero : binaryPhi 0 = 0 := rfl

private lemma linfNorm_natCast_eq (z : GaussianInt) :
    linfNorm z = ((max z.re.natAbs z.im.natAbs : ℕ) : ℤ) := by
  simp [linfNorm_def, Nat.cast_max]

private lemma l1Norm_natCast_eq (z : GaussianInt) :
    l1Norm z = ((z.re.natAbs + z.im.natAbs : ℕ) : ℤ) := by
  simp [l1Norm_def]

private lemma two_pow_twoVal_dvd_max_natAbs (z : GaussianInt) :
    2 ^ z.twoVal ∣ max z.re.natAbs z.im.natAbs := by
  have hd : (2 : ℤ) ^ z.twoVal ∣ ((max z.re.natAbs z.im.natAbs : ℕ) : ℤ) := by
    rw [← linfNorm_natCast_eq]
    exact two_pow_twoVal_dvd_linfNorm z
  exact Int.ofNat_dvd.mp hd

private lemma two_pow_twoVal_dvd_min_natAbs (z : GaussianInt) :
    2 ^ z.twoVal ∣ min z.re.natAbs z.im.natAbs := by
  have hd : (2 : ℤ) ^ z.twoVal ∣ ((min z.re.natAbs z.im.natAbs : ℕ) : ℤ) := by
    simpa [minAbsCoord_def, Nat.cast_min] using two_pow_twoVal_dvd_minAbsCoord z
  exact Int.ofNat_dvd.mp hd

private lemma linfNorm_div_twoVal_eq_nat (z : GaussianInt) :
    linfNorm z / (2 : ℤ) ^ z.twoVal = ((max z.re.natAbs z.im.natAbs / 2 ^ z.twoVal : ℕ) : ℤ) := by
  rw [linfNorm_natCast_eq, Int.natCast_ediv]
  push_cast
  rfl

private lemma l1Norm_div_twoVal_eq_nat (z : GaussianInt) :
    l1Norm z / (2 : ℤ) ^ z.twoVal =
      (((z.re.natAbs + z.im.natAbs) / 2 ^ z.twoVal : ℕ) : ℤ) := by
  rw [l1Norm_natCast_eq, Int.natCast_ediv]
  push_cast
  rfl

private lemma linfNorm_div_le_wSeq_sub_two_iff (z : GaussianInt) (m : ℕ) :
    linfNorm z / (2 : ℤ) ^ z.twoVal ≤ (wSeq m : ℤ) - 2 ↔
      max z.re.natAbs z.im.natAbs / 2 ^ z.twoVal + 2 ≤ wSeq m := by
  rw [linfNorm_div_twoVal_eq_nat]
  omega

private lemma l1Norm_div_le_wSeq_sub_three_iff (z : GaussianInt) (m : ℕ) :
    l1Norm z / (2 : ℤ) ^ z.twoVal ≤ (wSeq (m + 1) : ℤ) - 3 ↔
      (z.re.natAbs + z.im.natAbs) / 2 ^ z.twoVal + 3 ≤ wSeq (m + 1) := by
  rw [l1Norm_div_twoVal_eq_nat]
  omega

/-- Minimality property of `binaryStepM z` for every nonzero $z \in \mathbb{Z}[i]$ outside the
boundary case $p = 1, b = 2^j$. -/
theorem binaryStepM_spec {z : GaussianInt} (hz : z ≠ 0)
    (hnot : ¬ (Nat.log 2 (max z.re.natAbs z.im.natAbs / 2 ^ z.twoVal + 2) = 1 ∧
      min z.re.natAbs z.im.natAbs = 2 ^ z.twoVal)) :
    linfNorm z / (2 : ℤ) ^ z.twoVal ≤ (wSeq (binaryStepM z) : ℤ) - 2 ∧
      ∀ m' < binaryStepM z, ¬ (linfNorm z / (2 : ℤ) ^ z.twoVal ≤ (wSeq m' : ℤ) - 2) := by
  simp only [linfNorm_div_le_wSeq_sub_two_iff]
  set a := max z.re.natAbs z.im.natAbs
  set b := min z.re.natAbs z.im.natAbs
  set j := z.twoVal
  set x := a / 2 ^ j + 2
  set p := Nat.log 2 x
  have ha_ge : 2 ^ j ≤ a := by
    have hle := two_pow_twoVal_le_linfNorm hz
    rw [linfNorm_natCast_eq] at hle
    exact_mod_cast hle
  have hdiv_pos : 1 ≤ a / 2 ^ j :=
    Nat.div_pos ha_ge (Nat.pos_of_ne_zero (pow_ne_zero j (by decide)))
  have hx_ge : 3 ≤ x := by dsimp only [x]; omega
  have hp_pos : 1 ≤ p := Nat.le_log_of_pow_le (by decide) (by omega)
  have hp_lo : 2 ^ p ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hp_hi : x < 2 ^ (p + 1) := Nat.lt_pow_succ_log_self (by decide) x
  have hdvd_a : 2 ^ j ∣ a := two_pow_twoVal_dvd_max_natAbs z
  have hdvd_b : 2 ^ j ∣ b := two_pow_twoVal_dvd_min_natAbs z
  rw [binaryStepM_def]
  dsimp only
  change x ≤ wSeq (if p = 1 then if b = 0 then 0 else 1
      else if x = 2 ^ p then 2 * p - 3
      else if x ≤ 2 ^ p + 2 ^ (p - 1) then 2 * p - 2 else 2 * p - 1) ∧
    ∀ m' < (if p = 1 then if b = 0 then 0 else 1
      else if x = 2 ^ p then 2 * p - 3
      else if x ≤ 2 ^ p + 2 ^ (p - 1) then 2 * p - 2 else 2 * p - 1), ¬ x ≤ wSeq m'
  split_ifs with hp1 hb0 hxeq hxle
  · rw [hp1] at hp_hi
    refine ⟨by rw [wSeq_zero]; omega, fun m' hm' ↦ by omega⟩
  · exfalso
    rw [hp1] at hp_hi
    have hq1 : a / 2 ^ j = 1 := by dsimp only [x] at hx_ge hp_hi; omega
    have ha_eq : a = 2 ^ j := by
      have hmul := Nat.mul_div_cancel' hdvd_a
      rw [hq1, mul_one] at hmul
      exact hmul.symm
    have hb_le : b ≤ 2 ^ j := by rw [← ha_eq]; exact min_le_max
    rcases hdvd_b with ⟨r, hr⟩
    have hr0 : r ≠ 0 := by rintro rfl; exact hb0 (by simp [hr])
    have hr1 : r = 1 := by
      have hpow_pos : 0 < 2 ^ j := pow_pos (by decide) j
      have hle : 2 ^ j * r ≤ 2 ^ j * 1 := by simpa [← hr] using hb_le
      have hrle : r ≤ 1 := Nat.le_of_mul_le_mul_left hle hpow_pos
      omega
    exact hnot ⟨hp1, by rw [hr, hr1, mul_one]⟩
  · have hp2 : 2 ≤ p := by omega
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' hp2
    rw [hq] at hxeq ⊢
    have hm_eq : 2 * (q + 2) - 3 = 2 * q + 1 := by omega
    rw [hm_eq]
    refine ⟨?_, fun m' hm' ↦ ?_⟩
    · rw [hxeq, wSeq_two_mul_add_one]
    · have hw_le : wSeq m' ≤ wSeq (2 * q) := wSeq_le_wSeq (by omega)
      rw [wSeq_two_mul] at hw_le
      have hpow_pos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      have h1 : 2 ^ (q + 2) = 2 ^ (q + 1) + 2 * 2 ^ q := by ring
      omega
  · have hp2 : 2 ≤ p := by omega
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' hp2
    rw [hq] at hp_lo hxeq hxle ⊢
    have hm_eq : 2 * (q + 2) - 2 = 2 * (q + 1) := by omega
    rw [hm_eq]
    refine ⟨?_, fun m' hm' ↦ ?_⟩
    · rw [wSeq_two_mul]
      have hsub : q + 2 - 1 = q + 1 := by omega
      rw [hsub] at hxle
      exact hxle
    · have hw_le : wSeq m' ≤ wSeq (2 * q + 1) := wSeq_le_wSeq (by omega)
      rw [wSeq_two_mul_add_one] at hw_le
      omega
  · have hp2 : 2 ≤ p := by omega
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' hp2
    rw [hq] at hxle hp_hi ⊢
    have hm_eq : 2 * (q + 2) - 1 = 2 * (q + 1) + 1 := by omega
    rw [hm_eq]
    refine ⟨?_, fun m' hm' ↦ ?_⟩
    · rw [wSeq_two_mul_add_one]
      have hpow_eq : q + 1 + 2 = q + 2 + 1 := by omega
      rw [hpow_eq]
      exact hp_hi.le
    · have hw_le : wSeq m' ≤ wSeq (2 * (q + 1)) := wSeq_le_wSeq (by omega)
      rw [wSeq_two_mul] at hw_le
      have hexp : q + 1 + 1 = q + 2 := by omega
      rw [hexp] at hw_le
      have hsub : q + 2 - 1 = q + 1 := by omega
      rw [hsub] at hxle
      omega

/-- Outside the boundary case $p = 1, b = 2^j$, `binaryStepM z` agrees with the unique minimal $m$
of `alg_theo`. -/
theorem binaryStepM_eq_smallest_m {z : GaussianInt} (hz : z ≠ 0)
    (hnot : ¬ (Nat.log 2 (max z.re.natAbs z.im.natAbs / 2 ^ z.twoVal + 2) = 1 ∧
      min z.re.natAbs z.im.natAbs = 2 ^ z.twoVal))
    {m : ℕ} (hm_le : linfNorm z / (2 : ℤ) ^ z.twoVal ≤ (wSeq m : ℤ) - 2)
    (hm_min : ∀ m' < m, ¬ (linfNorm z / (2 : ℤ) ^ z.twoVal ≤ (wSeq m' : ℤ) - 2)) :
    binaryStepM z = m := by
  obtain ⟨hbm_le, hbm_min⟩ := binaryStepM_spec hz hnot
  rcases lt_trichotomy (binaryStepM z) m with hlt | heq | hgt
  · exact absurd hbm_le (hm_min (binaryStepM z) hlt)
  · exact heq
  · exact absurd hm_le (hbm_min m hgt)

/-- Outside the boundary case $p = 1, b = 2^j$, `binaryStepM z` equals the least $m \in \mathbb{N}$
satisfying $\ell_\infty(z) / 2^{v_2(z)} \le w_m - 2$. -/
theorem binaryStepM_eq_sInf {z : GaussianInt} (hz : z ≠ 0)
    (hnot : ¬ (Nat.log 2 (max z.re.natAbs z.im.natAbs / 2 ^ z.twoVal + 2) = 1 ∧
      min z.re.natAbs z.im.natAbs = 2 ^ z.twoVal)) :
    binaryStepM z = sInf {m : ℕ | linfNorm z / (2 : ℤ) ^ z.twoVal ≤ (wSeq m : ℤ) - 2} := by
  obtain ⟨hbm_le, hbm_min⟩ := binaryStepM_spec hz hnot
  apply le_antisymm
  · by_contra hlt
    have hmem : linfNorm z / (2 : ℤ) ^ z.twoVal ≤
        (wSeq (sInf {m : ℕ | linfNorm z / (2 : ℤ) ^ z.twoVal ≤ (wSeq m : ℤ) - 2}) : ℤ) - 2 := by
      simpa using Nat.sInf_mem
        (s := {m : ℕ | linfNorm z / (2 : ℤ) ^ z.twoVal ≤ (wSeq m : ℤ) - 2})
        ⟨binaryStepM z, hbm_le⟩
    exact hbm_min _ (Nat.lt_of_not_ge hlt) hmem
  · exact Nat.sInf_le hbm_le

/-- Soundness of Graves' binary algorithm on nonzero Gaussian integers: for every $z \ne 0$,
`binaryPhi z = minimalEuclideanFunction GaussianInt z`. -/
theorem binaryPhi_eq_minimalEuclideanFunction (z : GaussianInt) (hz : z ≠ 0) :
    binaryPhi z = minimalEuclideanFunction GaussianInt z := by
  have hj_dvd : (2 : ℤ) ^ z.twoVal ∣ z.re ∧ (2 : ℤ) ^ z.twoVal ∣ z.im :=
    ⟨two_pow_twoVal_dvd_re z, two_pow_twoVal_dvd_im z⟩
  have hj_max : ¬ ((2 : ℤ) ^ (z.twoVal + 1) ∣ z.re ∧ (2 : ℤ) ^ (z.twoVal + 1) ∣ z.im) := by
    rw [← two_pow_dvd_iff]
    exact not_two_pow_twoVal_add_one_dvd hz
  by_cases hcase :
      Nat.log 2 (max z.re.natAbs z.im.natAbs / 2 ^ z.twoVal + 2) = 1 ∧
        min z.re.natAbs z.im.natAbs = 2 ^ z.twoVal
  · rcases hcase with ⟨hp1, hb_eq⟩
    set a := max z.re.natAbs z.im.natAbs
    set b := min z.re.natAbs z.im.natAbs
    set j := z.twoVal
    have ha_ge : 2 ^ j ≤ a := by
      have hle := two_pow_twoVal_le_linfNorm hz
      rw [linfNorm_natCast_eq] at hle
      exact_mod_cast hle
    have hdiv_pos : 1 ≤ a / 2 ^ j :=
      Nat.div_pos ha_ge (Nat.pos_of_ne_zero (pow_ne_zero j (by decide)))
    have hp_hi : a / 2 ^ j + 2 < 2 ^ (1 + 1) := by
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a / 2 ^ j + 2)
      rw [hp1] at hlt
      exact hlt
    have hq1 : a / 2 ^ j = 1 := by omega
    have ha_eq : a = 2 ^ j := by
      have hmul := Nat.mul_div_cancel' (two_pow_twoVal_dvd_max_natAbs z)
      rw [hq1, mul_one] at hmul
      exact hmul.symm
    have hb_ne0 : b ≠ 0 := by
      rw [hb_eq]
      exact pow_ne_zero j (by decide)
    have hm_eq : binaryStepM z = 1 := by
      rw [binaryStepM_def]
      dsimp only
      change (if Nat.log 2 (a / 2 ^ j + 2) = 1 then if b = 0 then 0 else 1
        else if a / 2 ^ j + 2 = 2 ^ Nat.log 2 (a / 2 ^ j + 2) then
          2 * Nat.log 2 (a / 2 ^ j + 2) - 3
        else if a / 2 ^ j + 2 ≤ 2 ^ Nat.log 2 (a / 2 ^ j + 2) +
            2 ^ (Nat.log 2 (a / 2 ^ j + 2) - 1) then
          2 * Nat.log 2 (a / 2 ^ j + 2) - 2
        else 2 * Nat.log 2 (a / 2 ^ j + 2) - 1) = 1
      rw [ite_eq_left hp1, ite_eq_right hb_ne0]
    have hsum_eq : z.re.natAbs + z.im.natAbs = 2 * 2 ^ j := by
      have hmax_min : z.re.natAbs + z.im.natAbs = a + b := by
        dsimp only [a, b]
        omega
      rw [hmax_min, ha_eq, hb_eq]
      ring
    have hdiv_l1 : (z.re.natAbs + z.im.natAbs) / 2 ^ j = 2 := by
      rw [hsum_eq, Nat.mul_div_left 2 (pow_pos (by decide) j)]
    have hphi_val : binaryPhi z = 2 * j + 1 := by
      rw [binaryPhi_def, ite_eq_right hz]
      dsimp only
      rw [hm_eq]
      change (if (z.re.natAbs + z.im.natAbs) / 2 ^ j + 3 ≤ wSeq (1 + 1) then
        1 + 2 * j else 1 + 2 * j + 1) = 2 * j + 1
      rw [hdiv_l1, wSeq_two, ite_eq_left (by decide : 2 + 3 ≤ 6)]
      omega
    have hm0_le : linfNorm z / (2 : ℤ) ^ j ≤ (wSeq 0 : ℤ) - 2 := by
      rw [linfNorm_div_twoVal_eq_nat]
      change ((a / 2 ^ j : ℕ) : ℤ) ≤ (wSeq 0 : ℤ) - 2
      rw [hq1, wSeq_zero]
      decide
    have hm0_min : ∀ m' < 0, ¬ (linfNorm z / (2 : ℤ) ^ j ≤ (wSeq m' : ℤ) - 2) :=
      fun m' hm' ↦ absurd hm' (Nat.not_lt_zero m')
    have halg := alg_theo hj_dvd hj_max hm0_le hm0_min
    have hl1_gt : ¬ (l1Norm z / (2 : ℤ) ^ j ≤ (wSeq (0 + 1) : ℤ) - 3) := by
      rw [l1Norm_div_twoVal_eq_nat]
      change ¬ (((z.re.natAbs + z.im.natAbs) / 2 ^ j : ℕ) : ℤ) ≤ (wSeq 1 : ℤ) - 3
      rw [hdiv_l1, wSeq_one]
      decide
    rw [ite_eq_right hl1_gt] at halg
    rw [hphi_val, halg]
    omega
  · obtain ⟨hm_le, hm_min⟩ := binaryStepM_spec hz hcase
    have halg := alg_theo hj_dvd hj_max hm_le hm_min
    rw [binaryPhi_def, ite_eq_right hz]
    dsimp only
    simp only [halg, l1Norm_div_le_wSeq_sub_three_iff]

/-- Total soundness of Graves' binary algorithm: for every $z \in \mathbb{Z}[i]$,
`binaryPhi z = minimalEuclideanFunction GaussianInt z`. -/
theorem binaryPhi_eq_minimalEuclideanFunction_all (z : GaussianInt) :
    binaryPhi z = minimalEuclideanFunction GaussianInt z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exact binaryPhi_eq_minimalEuclideanFunction z hz

/-! ### Worked example (`Example \ref{computation}`) -/

/-- Verification of Graves' worked example $z = 90 + 44i$:
$v_2(90 + 44i) = 1$, $m = 8$, and $\phi_{\mathbb{Z}[i]}(90 + 44i) = 11$. -/
theorem example_computation_90_add_44i :
    twoVal ⟨90, 44⟩ = 1 ∧
      binaryStepM ⟨90, 44⟩ = 8 ∧
      binaryPhi ⟨90, 44⟩ = 11 ∧
      minimalEuclideanFunction GaussianInt ⟨90, 44⟩ = 11 := by
  have hz : (⟨90, 44⟩ : GaussianInt) ≠ 0 := by decide
  have htv : twoVal ⟨90, 44⟩ = 1 := by
    rw [twoVal_eq_iff hz 1, two_pow_dvd_iff, two_pow_dvd_iff]
    refine ⟨⟨⟨45, by norm_num⟩, ⟨22, by norm_num⟩⟩, ?_⟩
    rintro ⟨h1, _⟩
    norm_num at h1
  have hlog : Nat.log 2 (max (90 : ℤ).natAbs (44 : ℤ).natAbs / 2 ^ 1 + 2) = 5 := by
    have heq : max (90 : ℤ).natAbs (44 : ℤ).natAbs / 2 ^ 1 + 2 = 47 := by norm_num
    rw [heq]
    exact Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have hm : binaryStepM ⟨90, 44⟩ = 8 := by
    rw [binaryStepM_def]
    dsimp only
    rw [htv, hlog]
    have hmax : max (90 : ℤ).natAbs (44 : ℤ).natAbs / 2 ^ 1 + 2 = 47 := by norm_num
    rw [hmax]
    norm_num
  have hphi : binaryPhi ⟨90, 44⟩ = 11 := by
    rw [binaryPhi_def, ite_eq_right hz]
    dsimp only
    have hsum : (90 : ℤ).natAbs + (44 : ℤ).natAbs = 134 := by norm_num
    have hdiv : 134 / 2 ^ 1 + 3 = 70 := by norm_num
    have hw9 : wSeq (8 + 1) = 64 := by
      have hidx : 8 + 1 = 2 * 4 + 1 := rfl
      rw [hidx, wSeq_two_mul_add_one]
      norm_num
    rw [hm, htv, hsum, hdiv, hw9]
    norm_num
  have hmin : minimalEuclideanFunction GaussianInt ⟨90, 44⟩ = 11 :=
    (binaryPhi_eq_minimalEuclideanFunction ⟨90, 44⟩ hz).symm.trans hphi
  exact ⟨htv, hm, hphi, hmin⟩

end Papers.arxiv_2110_13112
