module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan-Ping Wang, WeiGuo Zhang, Zhengbang Zha,
   "Low differentially uniform permutations from Dobbertin APN function over
   $\mathbb{F}_{2^n}$", arXiv:2103.10687, https://arxiv.org/abs/2103.10687. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10687.Defs

import Mathlib.FieldTheory.Finite.Basic

/-!
# Special Equation over `𝔽_{2^{5k}} \ 𝔽_{2^k}` (Lemma 3.1)

This module proves Lemma 3.1 of Yan-Ping Wang, WeiGuo Zhang, and Zhengbang Zha,
*"Low differentially uniform permutations from Dobbertin APN function over $\mathbb{F}_{2^n}$"*
(`arXiv:2103.10687`), together with degree-5 Frobenius orbit utilities reused in the proof of
Dobbertin's APN theorem.

## Main results

- `frob_iterate_five`: `(· ^ (2 ^ k))^[5] x = x` on `L ≃ 𝔽_{2^{5k}}`.
- `mem_range_of_frob_pow_eq`: prime-degree fixed-point descent on `L / K` of degree `5`.
- `dobbertin_special_eq_no_solution` (Lemma 3.1): for any `k ≥ 1`, `n = 5k`,
  and `b ∈ 𝔽_{2^k}*`, the equation `(x + 1)^d + x^d = b` has no solution in
  `𝔽_{2^n} \ 𝔽_{2^k}`.
-/

public section

namespace Papers.arxiv_2103_10687

/-! ### Degree-5 Relative Frobenius Utilities -/

/-- On `L ≃ 𝔽_{2^{5k}}`, applying `x ↦ x^(2^k)` five times is the identity. -/
theorem frob_five_pow {L : Type*} [Field L] [Fintype L] {k : ℕ}
    (hcardL : Fintype.card L = 2 ^ (5 * k)) (x : L) :
    ((((x ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) = x := by
  have h1 : ((((x ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) = x ^ 2 ^ (5 * k) := by
    simp only [← pow_mul]
    congr 1
    calc
      2 ^ k * 2 ^ k * 2 ^ k * 2 ^ k * 2 ^ k = (2 ^ k) ^ 5 := by ring
      _ = 2 ^ (5 * k) := by rw [← pow_mul, mul_comm]
  rw [h1, ← hcardL]
  exact FiniteField.pow_card x

/-- If `x^(2^(2k)) = x` in `L ≃ 𝔽_{2^{5k}}`, then `x ∈ 𝔽_{2^k}` (since `gcd(2, 5) = 1`). -/
theorem mem_range_of_pow_two_k_eq {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] {k : ℕ} (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    {x : L} (hx : (x ^ (2 ^ k)) ^ (2 ^ k) = x) :
    x ∈ Set.range (algebraMap K L) := by
  rw [mem_range_algebraMap_iff_pow_eq hcardK]
  have h4 : (((x ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) = x := by rw [hx, hx]
  have h5 := frob_five_pow hcardL x
  rw [h4] at h5
  exact h5

/-- If `x^(2^(3k)) = x` in `L ≃ 𝔽_{2^{5k}}`, then `x ∈ 𝔽_{2^k}` (since `gcd(3, 5) = 1`). -/
theorem mem_range_of_pow_three_k_eq {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] {k : ℕ} (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    {x : L} (hx : ((x ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) = x) :
    x ∈ Set.range (algebraMap K L) := by
  apply mem_range_of_pow_two_k_eq hcardK hcardL
  have h5 := frob_five_pow hcardL x
  rw [hx] at h5
  exact h5

/-- If `x^(2^(4k)) = x` in `L ≃ 𝔽_{2^{5k}}`, then `x ∈ 𝔽_{2^k}` (since `gcd(4, 5) = 1`). -/
theorem mem_range_of_pow_four_k_eq {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] {k : ℕ} (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    {x : L} (hx : (((x ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) = x) :
    x ∈ Set.range (algebraMap K L) := by
  rw [mem_range_algebraMap_iff_pow_eq hcardK]
  have h5 := frob_five_pow hcardL x
  rw [hx] at h5
  exact h5

/-- `K`-Frobenius preserves non-membership in `K`. -/
theorem pow_two_k_notMem_range {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] {k : ℕ} (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    {x : L} (hx : x ∉ Set.range (algebraMap K L)) :
    x ^ (2 ^ k) ∉ Set.range (algebraMap K L) := by
  intro hmem
  have hp : (x ^ (2 ^ k)) ^ (2 ^ k) = x ^ (2 ^ k) :=
    (mem_range_algebraMap_iff_pow_eq hcardK _).mp hmem
  have h5 := frob_five_pow hcardL x
  rw [hp, hp, hp, hp] at h5
  exact hx ((mem_range_algebraMap_iff_pow_eq hcardK x).mpr h5)

/-! ### Algebraic Elimination Identities for Lemma 3.1 -/

private lemma charTwo_elim_lin_quad {L : Type*} [CommRing L] [CharP L 2]
    {a b c2 c1 c0 v : L} (h1 : a * v + b = 0) (h2 : c2 * v ^ 2 + c1 * v + c0 = 0) :
    c2 * b ^ 2 + c1 * a * b + c0 * a ^ 2 = 0 := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  grind

private lemma elim_v_e1_e4 {L : Type*} [CommRing L] [CharP L 2]
    {x y z u v b : L}
    (he1 : y * z * u * v * (x + 1) + x * (y + 1) * (z + 1) * (u + 1) * (v + 1) +
      b * x * (x + 1) = 0)
    (he4 : v * x * y * z * (u + 1) + u * (v + 1) * (x + 1) * (y + 1) * (z + 1) +
      b * u * (u + 1) = 0) :
    (x + u) ^ 2 * (b * x * y * z + b * x * y * u + b * x * z * u + b * x * u +
      y ^ 2 * z ^ 2 + y ^ 2 * z + y * z ^ 2 + b * y * z * u + b * y * z + y * z) = 0 := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  set a1 : L := y * z * u * (x + 1) + x * (y + 1) * (z + 1) * (u + 1)
  set b1 : L := x * (y + 1) * (z + 1) * (u + 1) + b * x * (x + 1)
  set a4 : L := x * y * z * (u + 1) + u * (x + 1) * (y + 1) * (z + 1)
  set b4 : L := u * (x + 1) * (y + 1) * (z + 1) + b * u * (u + 1)
  have hlin1 : a1 * v + b1 = 0 := by grind
  have hlin4 : a4 * v + b4 = 0 := by grind
  have hres : a1 * b4 + a4 * b1 = 0 := by grind
  have hfac : a1 * b4 + a4 * b1 =
      (x + u) ^ 2 * (b * x * y * z + b * x * y * u + b * x * z * u + b * x * u +
        y ^ 2 * z ^ 2 + y ^ 2 * z + y * z ^ 2 + b * y * z * u + b * y * z + y * z) := by
    grind
  rw [← hfac]
  exact hres

private lemma elim_v_e4_e5 {L : Type*} [CommRing L] [CharP L 2]
    {x y z u v b : L}
    (he4 : v * x * y * z * (u + 1) + u * (v + 1) * (x + 1) * (y + 1) * (z + 1) +
      b * u * (u + 1) = 0)
    (he5 : x * y * z * u * (v + 1) + v * (x + 1) * (y + 1) * (z + 1) * (u + 1) +
      b * v * (v + 1) = 0) :
    u * (u + 1) * (x * y + x * z + y * z + x + y + z + b + 1) ^ 2 *
      (x * y * z + x * y * u + x * z * u + y * z * u + x * u + y * u + z * u +
        b * u ^ 2 + b * u + u) = 0 := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  set a4 : L := x * y * z * (u + 1) + u * (x + 1) * (y + 1) * (z + 1)
  set b4 : L := u * (x + 1) * (y + 1) * (z + 1) + b * u * (u + 1)
  set c1 : L := x * y * z * u + (x + 1) * (y + 1) * (z + 1) * (u + 1) + b
  set c0 : L := x * y * z * u
  have hlin4 : a4 * v + b4 = 0 := by grind
  have hquad5 : b * v ^ 2 + c1 * v + c0 = 0 := by grind
  have hres := charTwo_elim_lin_quad hlin4 hquad5
  have hfac : b * b4 ^ 2 + c1 * a4 * b4 + c0 * a4 ^ 2 =
      u * (u + 1) * (x * y + x * z + y * z + x + y + z + b + 1) ^ 2 *
        (x * y * z + x * y * u + x * z * u + y * z * u + x * u + y * u + z * u +
          b * u ^ 2 + b * u + u) := by
    grind
  rw [← hfac]
  exact hres

private lemma elim_u_eq {L : Type*} [CommRing L] [CharP L 2]
    {x y z u b : L}
    (hp1 : b * x * y * z + b * x * y * u + b * x * z * u + b * x * u +
      y ^ 2 * z ^ 2 + y ^ 2 * z + y * z ^ 2 + b * y * z * u + b * y * z + y * z = 0)
    (hp2 : x * y * z + x * y * u + x * z * u + y * z * u + x * u + y * u + z * u +
      b * u ^ 2 + b * u + u = 0) :
    b * x * y * z * (x + 1) * (y + 1) * (z + 1) * (y + z + b + 1) ^ 2 = 0 := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  set au : L := b * x * y + b * x * z + b * x + b * y * z
  set bu : L := b * x * y * z + y ^ 2 * z ^ 2 + y ^ 2 * z + y * z ^ 2 + b * y * z + y * z
  set d1 : L := x * y + x * z + y * z + x + y + z + b + 1
  set d0 : L := x * y * z
  have hlin : au * u + bu = 0 := by grind
  have hquad : b * u ^ 2 + d1 * u + d0 = 0 := by grind
  have hres := charTwo_elim_lin_quad hlin hquad
  have hfac : b * bu ^ 2 + d1 * au * bu + d0 * au ^ 2 =
      b * x * y * z * (x + 1) * (y + 1) * (z + 1) * (y + z + b + 1) ^ 2 := by
    grind
  rw [← hfac]
  exact hres

private lemma elim_z_eq {L : Type*} [CommRing L] [CharP L 2]
    {x y z u b : L}
    (h1 : x * y + x * z + y * z + x + y + z + b + 1 = 0)
    (h2 : y * z + y * u + z * u + y + z + u + b + 1 = 0) :
    (x + u) * (y ^ 2 + y + b) = 0 := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  grind

/-! ### Lemma 3.1 -/

/-- **Lemma 3.1**: Let `k ≥ 1` and `n = 5k`. For any `b ∈ 𝔽_{2^k}*`, the
equation `(x + 1)^(2^(4k) + 2^(3k) + 2^(2k) + 2^k - 1) + x^(2^(4k) + 2^(3k) + 2^(2k) + 2^k - 1) = b`
has no solution `x ∈ 𝔽_{2^n} \ 𝔽_{2^k}`. -/
theorem dobbertin_special_eq_no_solution {K L : Type*} [Field K] [Fintype K] [Field L]
    [Fintype L] [Algebra K L] [CharP L 2] {k : ℕ}
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    {b : K} (hb : b ≠ 0) {x : L} (hx : x ∉ Set.range (algebraMap K L)) :
    (x + 1) ^ dobbertinExp k + x ^ dobbertinExp k ≠ algebraMap K L b := by
  intro heq
  -- Define the 5 relative Frobenius conjugates x, y, z, u, v of x over K.
  set bL : L := algebraMap K L b
  set y : L := x ^ (2 ^ k)
  set z : L := y ^ (2 ^ k)
  set u : L := z ^ (2 ^ k)
  set v : L := u ^ (2 ^ k)
  have hv_pow : v ^ (2 ^ k) = x := frob_five_pow hcardL x
  have hbL_ne : bL ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hb
  have hbL_pow : bL ^ (2 ^ k) = bL := (mem_range_algebraMap_iff_pow_eq hcardK bL).mp ⟨b, rfl⟩
  -- None of x, y, z, u, v lies in K (hence none is 0 or 1).
  have hy_notMem : y ∉ Set.range (algebraMap K L) := pow_two_k_notMem_range hcardK hcardL hx
  have hz_notMem : z ∉ Set.range (algebraMap K L) := pow_two_k_notMem_range hcardK hcardL hy_notMem
  have hu_notMem : u ∉ Set.range (algebraMap K L) := pow_two_k_notMem_range hcardK hcardL hz_notMem
  have hnot01 : ∀ t : L, t ∉ Set.range (algebraMap K L) → t ≠ 0 ∧ t + 1 ≠ 0 := fun t ht ↦
    ⟨fun h0 ↦ ht (h0 ▸ ⟨0, map_zero _⟩), fun h1 ↦
      ht (by
        have ht1 : t = 1 := eq_of_add_eq_zero_charTwo h1
        exact ht1 ▸ ⟨1, map_one _⟩)⟩
  have ⟨hx0, hx1⟩ := hnot01 x hx
  have ⟨hy0, hy1⟩ := hnot01 y hy_notMem
  have ⟨hz0, hz1⟩ := hnot01 z hz_notMem
  have ⟨hu0, hu1⟩ := hnot01 u hu_notMem
  -- Pairwise distinctness needed: x ≠ u and y ≠ u.
  have hxu : x ≠ u := by
    intro h
    exact hx (mem_range_of_pow_three_k_eq hcardK hcardL h.symm)
  have hyu : y ≠ u := by
    intro h
    exact hy_notMem (mem_range_of_pow_two_k_eq hcardK hcardL h.symm)
  -- Step 1: Clear denominators in (x + 1)^d + x^d = bL to obtain Equation (3.2a).
  have hpow_prod : ∀ t : L, t ≠ 0 →
      t ^ dobbertinExp k * t =
        t ^ (2 ^ k) * (t ^ (2 ^ k)) ^ (2 ^ k) * ((t ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) *
          (((t ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) := by
    intro t _
    have hd := dobbertinExp_add_one k
    have h2k : (t ^ (2 ^ k)) ^ (2 ^ k) = t ^ (2 ^ (2 * k)) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have h3k : ((t ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) = t ^ (2 ^ (3 * k)) := by
      rw [h2k, ← pow_mul, ← pow_add]; congr 1; ring
    have h4k : (((t ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) = t ^ (2 ^ (4 * k)) := by
      rw [h3k, ← pow_mul, ← pow_add]; congr 1; ring
    rw [h4k, h3k, h2k, ← pow_succ, hd]
    simp only [pow_add]
    ring
  have hxd : x ^ dobbertinExp k * x = y * z * u * v := hpow_prod x hx0
  have hx1d : (x + 1) ^ dobbertinExp k * (x + 1) = (y + 1) * (z + 1) * (u + 1) * (v + 1) := by
    have h := hpow_prod (x + 1) hx1
    have h1 : (x + 1) ^ (2 ^ k) = y + 1 := by rw [add_pow_two_pow, one_pow]
    have h2 : (y + 1) ^ (2 ^ k) = z + 1 := by rw [add_pow_two_pow, one_pow]
    have h3 : (z + 1) ^ (2 ^ k) = u + 1 := by rw [add_pow_two_pow, one_pow]
    have h4 : (u + 1) ^ (2 ^ k) = v + 1 := by rw [add_pow_two_pow, one_pow]
    rwa [h1, h2, h3, h4] at h
  have he1 : y * z * u * v * (x + 1) + x * (y + 1) * (z + 1) * (u + 1) * (v + 1) +
      bL * x * (x + 1) = 0 := by
    have hmul := congrArg (fun t : L ↦ t * (x * (x + 1))) heq
    have hadd : ((x + 1) ^ dobbertinExp k + x ^ dobbertinExp k) * (x * (x + 1)) =
        x * ((x + 1) ^ dobbertinExp k * (x + 1)) + (x ^ dobbertinExp k * x) * (x + 1) := by ring
    rw [hadd, hx1d, hxd] at hmul
    have h0 : x * ((y + 1) * (z + 1) * (u + 1) * (v + 1)) + y * z * u * v * (x + 1) +
        bL * (x * (x + 1)) = 0 := by
      rw [hmul, add_self_eq_zero_charTwo]
    linear_combination h0
  -- Raise Equation (3.2a) repeatedly to the 2^k-th power to obtain (3.2b)-(3.2e).
  have hstep : ∀ (a0 a1 a2 a3 a4 : L),
      a1 * a2 * a3 * a4 * (a0 + 1) + a0 * (a1 + 1) * (a2 + 1) * (a3 + 1) * (a4 + 1) +
        bL * a0 * (a0 + 1) = 0 →
      a1 ^ (2 ^ k) * a2 ^ (2 ^ k) * a3 ^ (2 ^ k) * a4 ^ (2 ^ k) * (a0 ^ (2 ^ k) + 1) +
        a0 ^ (2 ^ k) * (a1 ^ (2 ^ k) + 1) * (a2 ^ (2 ^ k) + 1) * (a3 ^ (2 ^ k) + 1) *
          (a4 ^ (2 ^ k) + 1) + bL * a0 ^ (2 ^ k) * (a0 ^ (2 ^ k) + 1) = 0 := by
    intro a0 a1 a2 a3 a4 h
    have hp := congrArg (· ^ (2 ^ k)) h
    rw [zero_pow (by positivity)] at hp
    simp only [add_pow_two_pow, mul_pow, one_pow, hbL_pow] at hp
    exact hp
  have he2 : z * u * v * x * (y + 1) + y * (z + 1) * (u + 1) * (v + 1) * (x + 1) +
      bL * y * (y + 1) = 0 := by
    simpa [y, z, u, v, hv_pow] using hstep x y z u v he1
  have he3 : u * v * x * y * (z + 1) + z * (u + 1) * (v + 1) * (x + 1) * (y + 1) +
      bL * z * (z + 1) = 0 := by
    simpa [y, z, u, v, hv_pow] using hstep y z u v x he2
  have he4 : v * x * y * z * (u + 1) + u * (v + 1) * (x + 1) * (y + 1) * (z + 1) +
      bL * u * (u + 1) = 0 := by
    simpa [y, z, u, v, hv_pow] using hstep z u v x y he3
  have he5 : x * y * z * u * (v + 1) + v * (x + 1) * (y + 1) * (z + 1) * (u + 1) +
      bL * v * (v + 1) = 0 := by
    simpa [y, z, u, v, hv_pow] using hstep u v x y z he4
  -- Step 2: Eliminate v between (3.2a), (3.2d), and (3.2e) to obtain (3.3a) and (3.3d).
  have h33a_raw := elim_v_e1_e4 he1 he4
  have hxu0 : x + u ≠ 0 := fun h ↦ hxu (eq_of_add_eq_zero_charTwo h)
  have h33a : bL * x * y * z + bL * x * y * u + bL * x * z * u + bL * x * u +
      y ^ 2 * z ^ 2 + y ^ 2 * z + y * z ^ 2 + bL * y * z * u + bL * y * z + y * z = 0 :=
    (mul_eq_zero.mp h33a_raw).resolve_left (pow_ne_zero 2 hxu0)
  have h33d_raw := elim_v_e4_e5 he4 he5
  -- Step 3: Deduce xy + xz + yz + x + y + z + bL + 1 = 0 (Equation (3.5)).
  have h35 : x * y + x * z + y * z + x + y + z + bL + 1 = 0 := by
    rcases mul_eq_zero.mp h33d_raw with hleft | hq
    · rcases mul_eq_zero.mp hleft with hu01 | hS2
      · exfalso
        rcases mul_eq_zero.mp hu01 with h | h
        · exact hu0 h
        · exact hu1 h
      · exact eq_zero_of_pow_eq_zero hS2
    · -- Otherwise eliminate u between (3.3a) and the quadratic factor of (3.3d) to get (3.4a).
      exfalso
      have h34a := elim_u_eq h33a hq
      have hne_pre : bL * x * y * z * (x + 1) * (y + 1) * (z + 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          hbL_ne hx0) hy0) hz0) hx1) hy1) hz1
      have hyzb : y + z + bL + 1 = 0 :=
        eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h34a).resolve_left hne_pre)
      have hyz_eq : y + z = bL + 1 := by
        have h : (y + z) + (bL + 1) = 0 := by linear_combination hyzb
        exact eq_of_add_eq_zero_charTwo h
      have hyz_pow : (y + z) ^ (2 ^ k) = y + z := by
        rw [hyz_eq, add_pow_two_pow, hbL_pow, one_pow]
      rw [add_pow_two_pow] at hyz_pow
      have hzu : z + u = y + z := hyz_pow
      have : y = u := by
        have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
        grind
      exact hyu this
  -- Step 4: Raise (3.5) to the 2^k-th power to get (3.6) and eliminate z.
  have h36 : y * z + y * u + z * u + y + z + u + bL + 1 = 0 := by
    have hp := congrArg (· ^ (2 ^ k)) h35
    rw [zero_pow (by positivity)] at hp
    simp only [add_pow_two_pow, mul_pow, one_pow, hbL_pow] at hp
    exact hp
  have h37 := elim_z_eq h35 h36
  have hy2 : y ^ 2 + y + bL = 0 := (mul_eq_zero.mp h37).resolve_left hxu0
  -- Step 5: Deduce y + y^(2^k) ∈ 𝔽_2 ⊂ K, hence y = y^(2^(2k)), contradiction.
  have hy2_pow : (y ^ 2 + y) ^ (2 ^ k) = y ^ 2 + y := by
    have heq_b : y ^ 2 + y = bL := eq_of_add_eq_zero_charTwo hy2
    rw [heq_b, hbL_pow]
  have hyz_f2 : (y + z) ^ 2 + (y + z) = 0 := by
    have hy2k : (y ^ 2) ^ (2 ^ k) = z ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
    rw [add_pow_two_pow, hy2k] at hy2_pow
    have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
    grind
  have hyz_memK : (y + z) ^ (2 ^ k) = y + z := by
    have hfac : (y + z) * (y + z + 1) = 0 := by linear_combination hyz_f2
    rcases mul_eq_zero.mp hfac with h0 | h1
    · rw [h0, zero_pow (by positivity)]
    · have : y + z = 1 := eq_of_add_eq_zero_charTwo h1
      rw [this, one_pow]
  rw [add_pow_two_pow] at hyz_memK
  have : y = u := by
    have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
    grind
  exact hyu this

end Papers.arxiv_2103_10687
