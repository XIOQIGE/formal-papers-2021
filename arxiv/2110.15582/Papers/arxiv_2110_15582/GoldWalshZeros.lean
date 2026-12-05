module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Chase, Petr Lisonek, "Construction
   of APN permutations via Walsh zero spaces", arXiv:2110.15582 (v1),
   https://arxiv.org/abs/2110.15582. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15582.Defs

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.ModEq
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Ring

/-!
# Walsh Zeros of Gold Functions and `i`-Compatible Subspaces

This module formalizes Section 3 of Benjamin Chase and Petr Lisoněk,
*Construction of APN permutations via Walsh zero spaces* (`arXiv:2110.15582v1`), working over any
finite field `F` of characteristic `2` with `[Algebra (ZMod 2) F]`:

* `isAPN_goldFunction_of_odd_coprime`: Gold monomials $x \mapsto x^{2^i+1}$ are APN permutations
  when $n = [F : \mathbb{F}_2]$ is odd and $\gcd(i, n) = 1$.
* `goldLinearMap`, `trace_goldLinearMap`, `ker_goldLinearMap_eq`,
  `range_goldLinearMap_eq_ker_trace`: the linearized map $L(c) = c^{2^i} + c^{2^{-i}}$ with
  $\ker L = \mathbb{F}_2$ and $\mathrm{im}\, L = \ker \mathrm{Tr}$.
* `walshTransform_gold_one_shift`, `walshTransform_gold_one_one_sq`,
  `walshTransform_gold_one_eq_zero_iff`, `prop_wz_test`, `prop_wz_test_of_ne_zero`: the Walsh
  transform shift identity, $\mathcal{W}_f(1,1)^2 = 2^{n+1}$, and **Proposition 3.1** (the Walsh
  zero test for Gold APN permutations).
* `ex_triv_compa_bot`, `ex_triv_compa_f2`, `ex_triv_compa_top`, `smulSubmodule`,
  `ex_triv_compa_mul`: **Example 3.3** on trivial $i$-compatible subspaces and scalar scaling.
* `goldInvPow_mem_frobeniusPow`, `prop_subfield_compatible`: **Proposition 3.4** showing every
  subfield $\mathbb{F}_{2^m} \subseteq \mathbb{F}_{2^n}$ is $i$-compatible.
* `lemma_f8_linear`, `cor_f8_compatible`: **Lemma 3.5** and **Corollary 3.6** showing that
  $x \mapsto x^{-1/(2^i+1)}$ agrees with $x \mapsto x^{2^i}$ on $\mathbb{F}_{2^3}$, so every
  additive subspace of $\mathbb{F}_{2^3}$ is $i$-compatible.
* `not_dvd_two_pow_mul_gold_add_one`, `not_goldInvPow_eq_frobPow_of_three_lt`: the non-extension
  remark showing that $x \mapsto x^{-1/(2^i+1)}$ is never a Frobenius power $x \mapsto x^{2^k}$
  when $n > 3$.
-/

public section

namespace Papers.arxiv_2110_15582

section GoldAPN

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

/-- When `[F : 𝔽₂]` is odd and `Nat.Coprime i (Module.finrank (ZMod 2) F)`, the Gold function
$x \mapsto x^{2^i + 1}$ is APN on `F`. -/
theorem isAPN_goldFunction_of_odd_coprime {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F)) :
    Function.IsAPN (FiniteField.goldFunction (F := F) i) := by
  have : CharP F 2 := charP_two_of_algebra F
  have hcrooked : FiniteField.IsCrooked (FiniteField.goldFunction (F := F) i) :=
    FiniteField.isCrooked_goldFunction hn hi
  have hapn : FiniteField.IsAPN (FiniteField.goldFunction (F := F) i) := hcrooked.isAPN
  rw [FiniteField.isAPN_iff_forall_ne] at hapn
  rw [Function.isAPN_iff_addDeriv_eq_iff add_self_eq_zero_of_algebra add_self_eq_zero_of_algebra]
  intro a ha x y
  simp only [Function.addDeriv_eq_add_charTwo]
  constructor
  · exact hapn a ha x y
  · rintro (rfl | rfl)
    · rfl
    · rw [add_assoc, add_self_eq_zero_of_algebra, add_zero, add_comm]

end GoldAPN

/-! ### 1. The Linearized Map $L(c) = c^{2^i} + c^{2^{-i}}$ -/

section GoldLinearMap

/-- The `𝔽₂`-linear map $L(c) = c^{2^i} + c^{2^{-i}}$ on `F`. -/
noncomputable def goldLinearMap (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] (i : ℕ) :
    F →ₗ[ZMod 2] F :=
  (frobPow F (i : ℤ)).toLinearMap + (frobPow F (-(i : ℤ))).toLinearMap

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

/-- Definitional unfolding of `goldLinearMap`. -/
theorem goldLinearMap_def (i : ℕ) :
    goldLinearMap F i =
      (frobPow F (i : ℤ)).toLinearMap + (frobPow F (-(i : ℤ))).toLinearMap := by rfl

/-- Evaluation of `goldLinearMap`. -/
@[simp]
theorem goldLinearMap_apply (i : ℕ) (c : F) :
    goldLinearMap F i c = frobPow F (i : ℤ) c + frobPow F (-(i : ℤ)) c := by rfl

/-- Every value of `goldLinearMap` has absolute trace `0`. -/
theorem trace_goldLinearMap (i : ℕ) (c : F) :
    Algebra.trace (ZMod 2) F (goldLinearMap F i c) = 0 := by
  rw [goldLinearMap_apply, map_add, trace_frobPow, trace_frobPow]
  exact CharTwo.add_self_eq_zero _

omit [Finite F] in
private lemma add_eq_zero_iff_eq_of_algebra (a b : F) : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg, neg_eq_self_of_algebra]

/-- When `[F : 𝔽₂]` is odd and `Nat.Coprime i (Module.finrank (ZMod 2) F)`, the kernel of
`goldLinearMap F i` is `{0, 1}`. -/
theorem ker_goldLinearMap_eq {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F)) (c : F) :
    goldLinearMap F i c = 0 ↔ c = 0 ∨ c = 1 := by
  rw [goldLinearMap_apply, add_eq_zero_iff_eq_of_algebra]
  have hinj : Function.Injective (frobPow F (i : ℤ)) := (frobPow F (i : ℤ)).injective
  rw [← hinj.eq_iff, frobPow_apply_neg, ← frobPow_add]
  have h2i : (i : ℤ) + (i : ℤ) = ((2 * i : ℕ) : ℤ) := by push_cast; ring
  rw [h2i, frobPow_natCast]
  have hmem : c ^ 2 ^ (2 * i) = c ↔ c ∈ IntermediateField.frobeniusPow (ZMod 2) F (2 * i) := by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]
  rw [hmem, IntermediateField.frobeniusPow_eq_gcd]
  have hcop2 : Nat.Coprime 2 (Module.finrank (ZMod 2) F) := by
    rcases hn with ⟨m, hm⟩
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hgcd : Nat.gcd (2 * i) (Module.finrank (ZMod 2) F) = 1 :=
    (hcop2.mul_left hi).gcd_eq_one
  rw [hgcd, IntermediateField.frobeniusPow_one, IntermediateField.mem_bot]
  constructor
  · rintro ⟨r, rfl⟩
    rcases zmod_two_eq_zero_or_one r with rfl | rfl
    · exact Or.inl (map_zero _)
    · exact Or.inr (map_one _)
  · rintro (rfl | rfl)
    · exact ⟨0, map_zero _⟩
    · exact ⟨1, map_one _⟩

/-- When `[F : 𝔽₂]` is odd and `Nat.Coprime i (Module.finrank (ZMod 2) F)`, the image of
`goldLinearMap F i` is precisely `LinearMap.ker (Algebra.trace (ZMod 2) F)`. -/
theorem range_goldLinearMap_eq_ker_trace {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F)) :
    LinearMap.range (goldLinearMap F i) = LinearMap.ker (Algebra.trace (ZMod 2) F) := by
  have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  have hle : LinearMap.range (goldLinearMap F i) ≤ LinearMap.ker (Algebra.trace (ZMod 2) F) := by
    rintro _ ⟨c, rfl⟩
    exact trace_goldLinearMap i c
  have hker : LinearMap.ker (goldLinearMap F i) = Submodule.span (ZMod 2) {(1 : F)} := by
    ext c
    rw [LinearMap.mem_ker, ker_goldLinearMap_eq hn hi, Submodule.mem_span_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, zero_smul _ _⟩
      · exact ⟨1, one_smul _ _⟩
    · rintro ⟨r, rfl⟩
      rcases zmod_two_eq_zero_or_one r with rfl | rfl
      · exact Or.inl (zero_smul _ _)
      · exact Or.inr (one_smul _ _)
  have hfk : Module.finrank (ZMod 2) (LinearMap.ker (goldLinearMap F i)) = 1 := by
    rw [hker]
    exact finrank_span_singleton (one_ne_zero : (1 : F) ≠ 0)
  have hft :
      Module.finrank (ZMod 2) (LinearMap.ker (Algebra.trace (ZMod 2) F)) =
        Module.finrank (ZMod 2) F - 1 :=
    FiniteField.finrank_ker_trace (K := ZMod 2) (L := F)
  have hrn := LinearMap.finrank_range_add_finrank_ker (goldLinearMap F i)
  have hpos := finrank_pos_of_algebra F
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

end GoldLinearMap

/-! ### 2. Gold Walsh Spectrum and Proposition 3.1 (Walsh Zero Test) -/

section GoldWalshSpectrum

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

private lemma walshChar_mul_pow_two_pow (i : ℕ) (c z : F) :
    walshChar (c * z ^ 2 ^ i) = walshChar (frobPow F (-(i : ℤ)) c * z) := by
  rw [walshChar_def, walshChar_def, ← trace_frobPow (-(i : ℤ)) (c * z ^ 2 ^ i),
    map_mul, ← frobPow_natCast i z, frobPow_neg_apply]

private lemma trace_one_eq_one_of_odd (hn : Odd (Module.finrank (ZMod 2) F)) :
    Algebra.trace (ZMod 2) F (1 : F) = 1 := by
  have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  have h1 : (1 : F) = algebraMap (ZMod 2) F 1 := (map_one _).symm
  rw [h1, Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]
  rcases hn with ⟨m, hm⟩
  rw [hm]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_mul, zero_add]

/-- Shift identity for the Walsh transform of a Gold function at `b = 1`:
$\mathcal{W}_f(A, 1) = \chi(Ac + c^{2^i+1})\,\mathcal{W}_f(L(c) + A, 1)$. -/
theorem walshTransform_gold_one_shift (i : ℕ) (A c : F) :
    walshTransform (FiniteField.goldFunction (F := F) i) A 1 =
      walshChar (A * c + c ^ (2 ^ i + 1)) *
        walshTransform (FiniteField.goldFunction (F := F) i) (goldLinearMap F i c + A) 1 := by
  let _ := Fintype.ofFinite F
  rw [walshTransform_eq_sum, walshTransform_eq_sum, Finset.mul_sum]
  have hshift :
      ∑ y : F, walshChar (A * y + 1 * FiniteField.goldFunction i y) =
        ∑ z : F, walshChar (A * (z + c) + 1 * FiniteField.goldFunction i (z + c)) :=
    (Fintype.sum_equiv (Equiv.addRight c)
      (fun z ↦ walshChar (A * (z + c) + 1 * FiniteField.goldFunction i (z + c)))
      (fun y ↦ walshChar (A * y + 1 * FiniteField.goldFunction i y)) (fun _ ↦ rfl)).symm
  rw [hshift]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [FiniteField.goldFunction_apply, one_mul]
  have hexp :
      A * (z + c) + (z + c) ^ (2 ^ i + 1) =
        (A * c + c ^ (2 ^ i + 1)) + (c * z ^ 2 ^ i) +
          (c ^ 2 ^ i * z + A * z + z ^ (2 ^ i + 1)) := by
    rw [pow_succ, pow_succ, pow_succ, add_pow_two_pow_of_algebra]
    ring
  rw [hexp, walshChar_add, walshChar_add, walshChar_mul_pow_two_pow i c z,
    mul_assoc, ← walshChar_add]
  congr 2
  rw [goldLinearMap_apply, frobPow_natCast]
  ring

/-- For odd `[F : 𝔽₂]` and `Nat.Coprime i (Module.finrank (ZMod 2) F)`,
$\mathcal{W}_f(1, 1)^2 = 2^{n+1}$. -/
theorem walshTransform_gold_one_one_sq {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F)) :
    (walshTransform (FiniteField.goldFunction (F := F) i) 1 1) ^ 2 =
      2 ^ (Module.finrank (ZMod 2) F + 1) := by
  classical
  let _ := Fintype.ofFinite F
  have : CharP F 2 := charP_two_of_algebra F
  rw [walshTransform_eq_sum, sq, Fintype.sum_mul_sum]
  have h1 :
      ∑ x : F, ∑ y : F,
        walshChar (1 * x + 1 * FiniteField.goldFunction i x) *
          walshChar (1 * y + 1 * FiniteField.goldFunction i y) =
        ∑ x : F, ∑ d : F,
          walshChar (d + d ^ (2 ^ i + 1)) * walshChar (goldLinearMap F i d * x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hshift :=
      (Fintype.sum_equiv (Equiv.addLeft x)
        (fun d ↦
          walshChar (1 * x + 1 * FiniteField.goldFunction i x) *
            walshChar (1 * (x + d) + 1 * FiniteField.goldFunction i (x + d)))
        (fun y ↦
          walshChar (1 * x + 1 * FiniteField.goldFunction i x) *
            walshChar (1 * y + 1 * FiniteField.goldFunction i y)) (fun _ ↦ rfl)).symm
    rw [hshift]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [FiniteField.goldFunction_apply, one_mul]
    rw [← walshChar_add]
    have halg :
        (x + x ^ (2 ^ i + 1)) + ((x + d) + (x + d) ^ (2 ^ i + 1)) =
          (d + d ^ (2 ^ i + 1)) + (d ^ 2 ^ i * x) + (d * x ^ 2 ^ i) := by
      rw [pow_succ, pow_succ, pow_succ, add_pow_two_pow_of_algebra]
      have h2x : x + x = 0 := add_self_eq_zero_of_algebra x
      have h2xp : x ^ 2 ^ i * x + x ^ 2 ^ i * x = 0 := add_self_eq_zero_of_algebra _
      calc
        x + x ^ 2 ^ i * x + (x + d + (x ^ 2 ^ i + d ^ 2 ^ i) * (x + d))
            = (x + x) + (x ^ 2 ^ i * x + x ^ 2 ^ i * x) +
                (d + d ^ 2 ^ i * d + d ^ 2 ^ i * x + d * x ^ 2 ^ i) := by ring
        _ = d + d ^ 2 ^ i * d + d ^ 2 ^ i * x + d * x ^ 2 ^ i := by
          rw [h2x, h2xp, zero_add, zero_add]
    rw [halg, walshChar_add, walshChar_add, walshChar_mul_pow_two_pow i d x,
      mul_assoc, ← walshChar_add]
    congr 2
    rw [goldLinearMap_apply, frobPow_natCast]
    ring
  rw [h1, Finset.sum_comm]
  have h2 :
      ∑ d : F, ∑ x : F,
        walshChar (d + d ^ (2 ^ i + 1)) * walshChar (goldLinearMap F i d * x) =
        ∑ d : F,
          walshChar (d + d ^ (2 ^ i + 1)) *
            if goldLinearMap F i d = 0 then (Fintype.card F : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.mul_sum, sum_walshChar_mul]
  rw [h2]
  have hsub :
      ∑ d : F,
        walshChar (d + d ^ (2 ^ i + 1)) *
          (if goldLinearMap F i d = 0 then (Fintype.card F : ℤ) else 0) =
        ∑ d ∈ ({0, 1} : Finset F),
          walshChar (d + d ^ (2 ^ i + 1)) *
            (if goldLinearMap F i d = 0 then (Fintype.card F : ℤ) else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun d _ hd ↦ ?_
    have hne : goldLinearMap F i d ≠ 0 := by
      intro h0
      rw [ker_goldLinearMap_eq hn hi] at h0
      exact hd (by simpa using h0)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
  rw [hsub, Finset.sum_pair (zero_ne_one : (0 : F) ≠ 1)]
  have h0 : goldLinearMap F i 0 = 0 := map_zero _
  have h1' : goldLinearMap F i 1 = 0 := (ker_goldLinearMap_eq hn hi 1).mpr (Or.inr rfl)
  simp only [h0, h1', ↓reduceIte, zero_pow (Nat.succ_ne_zero _), one_pow,
    add_self_eq_zero_of_algebra, walshChar_zero, one_mul]
  rw [← Nat.card_eq_fintype_card, natCard_eq_two_pow_finrank F]
  push_cast
  ring

/-- `walshTransform (goldFunction i) 1 1 ≠ 0` when `[F : 𝔽₂]` is odd and `gcd(i, n) = 1`. -/
theorem walshTransform_gold_one_one_ne_zero {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F)) :
    walshTransform (FiniteField.goldFunction (F := F) i) 1 1 ≠ 0 := by
  intro h
  have hsq := walshTransform_gold_one_one_sq (F := F) hn hi
  rw [h, zero_pow two_ne_zero] at hsq
  have hpos : (0 : ℤ) < 2 ^ (Module.finrank (ZMod 2) F + 1) := by positivity
  omega

/-- For `b = 1`, `(A, 1)` is a Walsh zero of the Gold APN function `x ↦ x^(2^i+1)` iff
`Algebra.trace (ZMod 2) F A = 0`. -/
theorem walshTransform_gold_one_eq_zero_iff {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F)) (A : F) :
    IsWalshZero (FiniteField.goldFunction (F := F) i) A 1 ↔
      Algebra.trace (ZMod 2) F A = 0 := by
  rw [isWalshZero_iff]
  constructor
  · intro hW
    by_contra htr
    have htr1 : Algebra.trace (ZMod 2) F A = 1 :=
      (zmod_two_eq_zero_or_one _).resolve_left htr
    have htrA1 : Algebra.trace (ZMod 2) F (A + 1) = 0 := by
      rw [map_add, htr1, trace_one_eq_one_of_odd hn]
      decide
    have hmem : A + 1 ∈ LinearMap.range (goldLinearMap F i) := by
      rw [range_goldLinearMap_eq_ker_trace hn hi]
      exact htrA1
    rcases hmem with ⟨c, hc⟩
    have hshift := walshTransform_gold_one_shift i A c
    have hcA : goldLinearMap F i c + A = 1 := by
      rw [hc, add_comm A 1, add_assoc, add_self_eq_zero_of_algebra, add_zero]
    rw [hcA, hW] at hshift
    have hne := mul_ne_zero (walshChar_ne_zero (A * c + c ^ (2 ^ i + 1)))
      (walshTransform_gold_one_one_ne_zero (F := F) hn hi)
    exact hne hshift.symm
  · intro htr
    have hmem : A ∈ LinearMap.range (goldLinearMap F i) := by
      rw [range_goldLinearMap_eq_ker_trace hn hi]
      exact htr
    rcases hmem with ⟨c, hc⟩
    rw [walshTransform_gold_one_shift i A c, hc, add_self_eq_zero_of_algebra,
      walshTransform_zero_left_of_bijective (bijective_goldFunction_of_odd hn i) one_ne_zero,
      mul_zero]

/-- Change-of-variables reduction for the Walsh transform of a Gold function when `b ≠ 0`:
$\mathcal{W}_f(a, b) = \mathcal{W}_f(a b^{-1/(2^i+1)}, 1)$. -/
theorem walshTransform_gold_eq_one {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F)) {a b : F} (hb : b ≠ 0) :
    walshTransform (FiniteField.goldFunction (F := F) i) a b =
      walshTransform (FiniteField.goldFunction (F := F) i) (a * goldInvPow i b) 1 := by
  let _ := Fintype.ofFinite F
  rw [walshTransform_eq_sum, walshTransform_eq_sum]
  set u : F := goldInvPow i b
  have hu : u ≠ 0 := by
    intro h0
    exact hb ((goldInvPow_eq_zero_iff hn i).mp h0)
  have hbu : b * u ^ (2 ^ i + 1) = 1 := by
    rw [goldInvPow_pow_gold hn i b, mul_inv_cancel₀ hb]
  refine (Fintype.sum_equiv (Equiv.mulLeft₀ u hu)
    (fun z ↦ walshChar (a * (u * z) + b * FiniteField.goldFunction i (u * z)))
    (fun x ↦ walshChar (a * x + b * FiniteField.goldFunction i x))
    (fun _ ↦ rfl)).symm.trans ?_
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [FiniteField.goldFunction_apply, mul_pow, one_mul]
  congr 1
  rw [← mul_assoc a u z, ← mul_assoc b (u ^ (2 ^ i + 1)), hbu, one_mul]

/-- **Proposition 3.1** (Walsh zero test, ``): for odd $n = [F : \mathbb{F}_2]$ and
$\gcd(i, n) = 1$, a pair $(a, b) \in F \times F$ is a Walsh zero of the Gold APN permutation
$f(x) = x^{2^i + 1}$ if and only if either $b \ne 0$ and $\mathrm{Tr}(a b^{-1/(2^i+1)}) = 0$,
or $a \ne 0$ and $b = 0$. -/
theorem prop_wz_test {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F))
    (a b : F) :
    IsWalshZero (FiniteField.goldFunction (F := F) i) a b ↔
      (b ≠ 0 ∧ Algebra.trace (ZMod 2) F (a * goldInvPow i b) = 0) ∨ (a ≠ 0 ∧ b = 0) := by
  rcases eq_or_ne b 0 with rfl | hb
  · rcases eq_or_ne a 0 with rfl | ha
    · exact iff_of_false (not_isWalshZero_zero_zero _) (by simp)
    · simp [isWalshZero_iff, walshTransform_zero_right, ha]
  · rw [isWalshZero_iff, walshTransform_gold_eq_one hn hb, ← isWalshZero_iff,
      walshTransform_gold_one_eq_zero_iff hn hi]
    simp [hb]

/-- Nonzero-pair Walsh zero test: with the convention $0^{-1/(2^i+1)} = 0$, a nonzero pair
$(a, b) \ne (0, 0)$ is a Walsh zero of $x \mapsto x^{2^i+1}$ if and only if
$\mathrm{Tr}(a b^{-1/(2^i+1)}) = 0$. -/
theorem prop_wz_test_of_ne_zero {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F))
    {a b : F} (hab : (a, b) ≠ (0, 0)) :
    IsWalshZero (FiniteField.goldFunction (F := F) i) a b ↔
      Algebra.trace (ZMod 2) F (a * goldInvPow i b) = 0 := by
  rw [prop_wz_test hn hi a b]
  rcases eq_or_ne b 0 with rfl | hb
  · have ha : a ≠ 0 := fun ha0 ↦ hab (Prod.ext ha0 rfl)
    simp [ha, goldInvPow_zero hn i]
  · simp [hb]

end GoldWalshSpectrum

/-! ### 3. `i`-Compatible Subspaces (Example 3.3, Proposition 3.4, Lemma 3.5, Corollary 3.6) -/

section ICompatibleSubspaces

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- The scalar-multiple subspace $\mu S = \{\mu s : s \in S\}$ of an `𝔽₂`-linear subspace
`S ≤ F`. -/
def smulSubmodule (μ : F) (S : Submodule (ZMod 2) F) : Submodule (ZMod 2) F :=
  S.map (LinearMap.mulLeft (ZMod 2) μ)

/-- Definitional unfolding of `smulSubmodule`. -/
theorem smulSubmodule_def (μ : F) (S : Submodule (ZMod 2) F) :
    smulSubmodule μ S = S.map (LinearMap.mulLeft (ZMod 2) μ) := by rfl

/-- Elementwise membership in `smulSubmodule μ S`. -/
@[simp]
theorem mem_smulSubmodule {μ : F} {S : Submodule (ZMod 2) F} {x : F} :
    x ∈ smulSubmodule μ S ↔ ∃ s ∈ S, μ * s = x := by
  simp [smulSubmodule_def]

variable [Finite F]

/-- **Example 3.3(i)** (``): the zero subspace `{0}` is `i`-compatible. -/
theorem ex_triv_compa_bot (hn : Odd (Module.finrank (ZMod 2) F)) (i : ℕ) :
    IsICompatible i (⊥ : Submodule (ZMod 2) F) := by
  rw [isICompatible_iff]
  refine ⟨⊥, ?_⟩
  ext x
  simp [goldInvPow_zero hn i]

/-- **Example 3.3(i)** (``): the prime subfield `𝔽₂ = span {1}` is
`i`-compatible. -/
theorem ex_triv_compa_f2 (hn : Odd (Module.finrank (ZMod 2) F)) (i : ℕ) :
    IsICompatible i (Submodule.span (ZMod 2) {(1 : F)}) := by
  rw [isICompatible_iff]
  refine ⟨Submodule.span (ZMod 2) {(1 : F)}, ?_⟩
  ext x
  simp only [SetLike.mem_coe, Set.mem_image, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨r • (1 : F), ⟨r, rfl⟩, ?_⟩
    rcases zmod_two_eq_zero_or_one r with rfl | rfl
    · simp [goldInvPow_zero hn i]
    · simp [goldInvPow_one hn i]
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    rcases zmod_two_eq_zero_or_one r with rfl | rfl
    · exact ⟨0, by simp [goldInvPow_zero hn i]⟩
    · exact ⟨1, by simp [goldInvPow_one hn i]⟩

/-- **Example 3.3(i)** (``): the prime subfield `(⊥ : IntermediateField)` is
`i`-compatible. -/
theorem ex_triv_compa_bot_intermediateField (hn : Odd (Module.finrank (ZMod 2) F)) (i : ℕ) :
    IsICompatible i (⊥ : IntermediateField (ZMod 2) F).toSubmodule := by
  have heq :
      (⊥ : IntermediateField (ZMod 2) F).toSubmodule = Submodule.span (ZMod 2) {(1 : F)} := by
    ext x
    change x ∈ (⊥ : IntermediateField (ZMod 2) F) ↔ x ∈ Submodule.span (ZMod 2) {(1 : F)}
    rw [IntermediateField.mem_bot, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r, by rw [Algebra.smul_def, mul_one]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r, by rw [Algebra.smul_def, mul_one]⟩
  rw [heq]
  exact ex_triv_compa_f2 hn i

/-- **Example 3.3(i)** (``): the whole field `F` is `i`-compatible. -/
theorem ex_triv_compa_top (hn : Odd (Module.finrank (ZMod 2) F)) (i : ℕ) :
    IsICompatible i (⊤ : Submodule (ZMod 2) F) := by
  rw [isICompatible_iff]
  refine ⟨⊤, ?_⟩
  simp [Set.image_univ, (bijective_goldInvPow (F := F) hn i).surjective.range_eq]

/-- **Example 3.3(ii)** (``): if `S` is `i`-compatible, then so is
`μ S = smulSubmodule μ S` for every `μ : F` (including `μ = 0`). -/
theorem ex_triv_compa_mul (hn : Odd (Module.finrank (ZMod 2) F))
    {i : ℕ} {S : Submodule (ZMod 2) F} (hS : IsICompatible i S) (μ : F) :
    IsICompatible i (smulSubmodule μ S) := by
  rw [isICompatible_iff] at hS ⊢
  rcases hS with ⟨T, hT⟩
  refine ⟨smulSubmodule (goldInvPow i μ) T, ?_⟩
  ext y
  simp only [SetLike.mem_coe, mem_smulSubmodule, Set.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ∈ goldInvPow i '' (S : Set F) := by rwa [← hT]
    rcases ht' with ⟨s, hs, rfl⟩
    exact ⟨μ * s, ⟨s, hs, rfl⟩, goldInvPow_mul hn i μ s⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have hmem : goldInvPow i s ∈ T := by
      rw [← SetLike.mem_coe, hT]
      exact ⟨s, hs, rfl⟩
    exact ⟨goldInvPow i s, hmem, (goldInvPow_mul hn i μ s).symm⟩

/-- `goldInvPow i` preserves every Frobenius-power subfield `IntermediateField.frobeniusPow`. -/
theorem goldInvPow_mem_frobeniusPow (hn : Odd (Module.finrank (ZMod 2) F))
    {i m : ℕ} {x : F} (hx : x ∈ IntermediateField.frobeniusPow (ZMod 2) F m) :
    goldInvPow i x ∈ IntermediateField.frobeniusPow (ZMod 2) F m := by
  rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod] at hx ⊢
  rw [← frobPow_natCast m, ← goldInvPow_frobPow hn i m x, frobPow_natCast, hx]

/-- `goldInvPow i` maps every Frobenius-power subfield onto itself. -/
theorem goldInvPow_image_frobeniusPow (hn : Odd (Module.finrank (ZMod 2) F)) (i m : ℕ) :
    goldInvPow i '' (IntermediateField.frobeniusPow (ZMod 2) F m : Set F) =
      (IntermediateField.frobeniusPow (ZMod 2) F m : Set F) := by
  have hsub :
      goldInvPow i '' (IntermediateField.frobeniusPow (ZMod 2) F m : Set F) ⊆
        (IntermediateField.frobeniusPow (ZMod 2) F m : Set F) := by
    rintro _ ⟨x, hx, rfl⟩
    exact goldInvPow_mem_frobeniusPow hn hx
  exact Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _) hsub
    (by rw [(bijective_goldInvPow (F := F) hn i).injective.injOn.encard_image])

/-- **Proposition 3.4** (``): for odd `[F : 𝔽₂]`, every
Frobenius-power subfield $\mathbb{F}_{2^m} \subseteq F$ is an `i`-compatible subspace of `F`. -/
theorem prop_subfield_compatible (hn : Odd (Module.finrank (ZMod 2) F)) (i m : ℕ) :
    IsICompatible i (IntermediateField.frobeniusPow (ZMod 2) F m).toSubmodule := by
  rw [isICompatible_iff]
  refine ⟨(IntermediateField.frobeniusPow (ZMod 2) F m).toSubmodule, ?_⟩
  exact (goldInvPow_image_frobeniusPow hn i m).symm

/-- Every intermediate field `E : IntermediateField (ZMod 2) F` is `i`-compatible when `[F : 𝔽₂]`
is odd. -/
theorem isICompatible_intermediateField (hn : Odd (Module.finrank (ZMod 2) F)) (i : ℕ)
    (E : IntermediateField (ZMod 2) F) :
    IsICompatible i E.toSubmodule := by
  have hE : IntermediateField.frobeniusPow (ZMod 2) F (Module.finrank (ZMod 2) E) = E :=
    IntermediateField.frobeniusPow_finrank E
  rw [← hE]
  exact prop_subfield_compatible hn i (Module.finrank (ZMod 2) E)

omit [Finite F] in
private lemma pow_two_pow_mod_three_of_mem_f8 {ξ : F}
    (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3) (k : ℕ) :
    ξ ^ 2 ^ k = ξ ^ 2 ^ (k % 3) := by
  have h8 : ξ ^ 8 = ξ := by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod] at hξ
    simpa using hξ
  have hstep : ∀ q r : ℕ, ξ ^ 2 ^ (3 * q + r) = ξ ^ 2 ^ r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have hexp : 2 ^ (3 * (q + 1) + r) = 8 * 2 ^ (3 * q + r) := by
        rw [show 3 * (q + 1) + r = 3 + (3 * q + r) by omega, pow_add]
        norm_num
      rw [hexp, pow_mul, h8, ih]
  have hdiv := hstep (k / 3) (k % 3)
  rwa [Nat.div_add_mod] at hdiv

/-- **Lemma 3.5** (``): if $n = [F : \mathbb{F}_2]$ is odd and divisible by $3$,
$\gcd(i, n) = 1$, and $\xi \in \mathbb{F}_{2^3} \subseteq F$, then
$\xi^{-1/(2^i + 1)} = \xi^{2^i}$. -/
theorem lemma_f8_linear {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F))
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3) :
    goldInvPow i ξ = ξ ^ 2 ^ i := by
  rcases eq_or_ne ξ 0 with rfl | hξ0
  · rw [goldInvPow_zero hn i, zero_pow (pow_ne_zero i two_ne_zero)]
  · apply (bijective_goldFunction_of_odd (F := F) hn i).injective
    simp only [FiniteField.goldFunction_apply, goldInvPow_pow_gold hn i ξ]
    have h8 : ξ ^ 8 = ξ := by
      rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod] at hξ
      simpa using hξ
    have h7 : ξ ^ 7 = 1 := by
      apply mul_right_cancel₀ hξ0
      rw [one_mul, ← pow_succ, h8]
    have hcop3 : Nat.Coprime i 3 := hi.coprime_dvd_right h3
    have hmod : i % 3 = 1 ∨ i % 3 = 2 := by
      have hne0 : i % 3 ≠ 0 := by
        intro h0
        have hdvd : 3 ∣ i := Nat.dvd_of_mod_eq_zero h0
        have h1 : 3 ∣ Nat.gcd i 3 := Nat.dvd_gcd hdvd (dvd_refl 3)
        rw [hcop3.gcd_eq_one] at h1
        omega
      omega
    have hmul : (ξ ^ 2 ^ i) ^ (2 ^ i + 1) * ξ = 1 := by
      have hlhs : (ξ ^ 2 ^ i) ^ (2 ^ i + 1) * ξ = ξ ^ 2 ^ (2 * i) * ξ ^ 2 ^ i * ξ := by
        rw [pow_succ, ← pow_mul, ← pow_add 2 i i, ← two_mul]
      rw [hlhs, pow_two_pow_mod_three_of_mem_f8 hξ (2 * i),
        pow_two_pow_mod_three_of_mem_f8 hξ i]
      rcases hmod with hm | hm
      · have hm2 : (2 * i) % 3 = 2 := by omega
        rw [hm, hm2]
        calc
          ξ ^ 2 ^ 2 * ξ ^ 2 ^ 1 * ξ = ξ ^ 7 := by ring
          _ = 1 := h7
      · have hm2 : (2 * i) % 3 = 1 := by omega
        rw [hm, hm2]
        calc
          ξ ^ 2 ^ 1 * ξ ^ 2 ^ 2 * ξ = ξ ^ 7 := by ring
          _ = 1 := h7
    exact (eq_inv_of_mul_eq_one_left hmul).symm

/-- **Corollary 3.6** (``): if $n = [F : \mathbb{F}_2]$ is odd and divisible by $3$ and
$\gcd(i, n) = 1$, then every additive (`𝔽₂`-linear) subspace of $\mathbb{F}_{2^3} \subseteq F$ is
`i`-compatible. -/
theorem cor_f8_compatible {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F))
    {S : Submodule (ZMod 2) F}
    (hS : S ≤ (IntermediateField.frobeniusPow (ZMod 2) F 3).toSubmodule) :
    IsICompatible i S := by
  rw [isICompatible_iff]
  refine ⟨S.map (frobPow F (i : ℤ)).toLinearMap, ?_⟩
  ext y
  simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [lemma_f8_linear hn h3 hi (hS hx)]
    exact (frobPow_natCast i x).symm
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [lemma_f8_linear hn h3 hi (hS hx)]
    exact frobPow_natCast i x

end ICompatibleSubspaces

/-! ### 4. Non-Extension of Lemma 3.5 to Dimension $n > 3$ -/

section NonExtension

private lemma two_pow_modEq_mod (n m : ℕ) :
    2 ^ m ≡ 2 ^ (m % n) [MOD 2 ^ n - 1] := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have h2n : 2 ^ n ≡ 1 [MOD 2 ^ n - 1] := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      have h0 : 2 ^ n - 1 + 1 ≡ 0 + 1 [MOD 2 ^ n - 1] :=
        (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (2 ^ n - 1))).add_right 1
      rwa [Nat.sub_add_cancel h1, zero_add] at h0
    have hpow : (2 ^ n) ^ (m / n) ≡ 1 [MOD 2 ^ n - 1] := by
      simpa using h2n.pow (m / n)
    have hmul := hpow.mul_right (2 ^ (m % n))
    rw [one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at hmul
    exact hmul

/-- Non-extension arithmetic remark: for $n > 3$ and any $i, k \in \mathbb{N}$,
$2^n - 1$ never divides $2^k(2^i + 1) + 1$. -/
theorem not_dvd_two_pow_mul_gold_add_one {n : ℕ} (hn : 3 < n) (i k : ℕ) :
    ¬ (2 ^ n - 1) ∣ (2 ^ k * (2 ^ i + 1) + 1) := by
  intro hdvd
  set a := (k + i) % n
  set b := k % n
  have ha : a < n := Nat.mod_lt _ (by omega)
  have hb : b < n := Nat.mod_lt _ (by omega)
  have hmod : 2 ^ k * (2 ^ i + 1) + 1 ≡ 2 ^ a + 2 ^ b + 1 [MOD 2 ^ n - 1] := by
    have hexp : 2 ^ k * (2 ^ i + 1) + 1 = 2 ^ (k + i) + 2 ^ k + 1 := by
      rw [mul_add, mul_one, ← pow_add]
    rw [hexp]
    exact ((two_pow_modEq_mod n (k + i)).add (two_pow_modEq_mod n k)).add_right 1
  have hdvd' : (2 ^ n - 1) ∣ (2 ^ a + 2 ^ b + 1) :=
    (hmod.dvd_iff (dvd_refl _)).mp hdvd
  rcases hdvd' with ⟨q, hq⟩
  have hpow_n : 16 ≤ 2 ^ n := by
    have : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hpow_a : 2 ^ a ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_b : 2 ^ b ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    exact Nat.succ_ne_zero _ hq
  have hq_lt2 : q < 2 := by
    by_contra h2
    have hge : 2 * (2 ^ n - 1) ≤ (2 ^ n - 1) * q := by nlinarith
    rw [← hq] at hge
    omega
  have hq1 : q = 1 := by omega
  rw [hq1, mul_one] at hq
  have heq : 2 ^ a + 2 ^ b + 2 = 2 ^ n := by omega
  have hpow_n2 : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have : n = n - 2 + 2 := by omega
    conv_lhs => rw [this]
    rw [pow_add]
    ring
  have hpow_n1 : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
    have : n - 1 = n - 3 + 2 := by omega
    conv_lhs => rw [this]
    rw [pow_add]
    ring
  have hcase : ∀ x y : ℕ, x < n → y < n → 2 ^ x + 2 ^ y + 2 = 2 ^ n → False := by
    intro x y hx hy hxy
    by_cases hx1 : x = n - 1
    · rw [hx1] at hxy
      have hy_eq : 2 ^ y + 2 = 2 ^ (n - 1) := by omega
      have hge8 : 8 ≤ 2 ^ (n - 1) := by
        have : 2 ^ 3 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      have hy2 : 2 ≤ y := by
        by_contra hlt
        interval_cases y <;> norm_num at hy_eq <;> omega
      have h2y : 2 ^ y = 4 * 2 ^ (y - 2) := by
        have : y = y - 2 + 2 := by omega
        conv_lhs => rw [this]
        rw [pow_add]
        ring
      omega
    · by_cases hy1 : y = n - 1
      · rw [hy1] at hxy
        have hx_eq : 2 ^ x + 2 = 2 ^ (n - 1) := by omega
        have hge8 : 8 ≤ 2 ^ (n - 1) := by
          have : 2 ^ 3 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          simpa using this
        have hx2 : 2 ≤ x := by
          by_contra hlt
          interval_cases x <;> norm_num at hx_eq <;> omega
        have h2x : 2 ^ x = 4 * 2 ^ (x - 2) := by
          have : x = x - 2 + 2 := by omega
          conv_lhs => rw [this]
          rw [pow_add]
          ring
        omega
      · have hxl : 2 ^ x ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have hyl : 2 ^ y ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have hge4 : 4 ≤ 2 ^ (n - 2) := by
          have : 2 ^ 2 ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
          simpa using this
        omega
  exact hcase a b ha hb heq

/-- Non-extension corollary: when `[F : 𝔽₂] > 3` is odd, the map `goldInvPow i` does not agree
with any Frobenius power $x \mapsto x^{2^k}$ on `F`. -/
theorem not_goldInvPow_eq_frobPow_of_three_lt {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 < Module.finrank (ZMod 2) F) (i k : ℕ) :
    ¬ ∀ x : F, goldInvPow i x = x ^ 2 ^ k := by
  intro h
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = 2 ^ Module.finrank (ZMod 2) F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, natCard_eq_two_pow_finrank F]
  have hval : (g : F) ^ (2 ^ k * (2 ^ i + 1) + 1) = 1 := by
    have hpow := goldInvPow_pow_gold hn i (g : F)
    rw [h (g : F), ← pow_mul] at hpow
    rw [pow_succ, hpow, inv_mul_cancel₀ g.ne_zero]
  have hunit : g ^ (2 ^ k * (2 ^ i + 1) + 1) = 1 := by
    apply Units.ext
    simpa using hval
  have hdvd : (2 ^ Module.finrank (ZMod 2) F - 1) ∣ (2 ^ k * (2 ^ i + 1) + 1) := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hunit
  exact not_dvd_two_pow_mul_gold_add_one h3 i k hdvd

end NonExtension

end Papers.arxiv_2110_15582
