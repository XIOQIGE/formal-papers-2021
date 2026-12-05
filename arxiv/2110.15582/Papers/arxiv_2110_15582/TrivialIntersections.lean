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

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2110_15582.CCZConstruction
public import Papers.arxiv_2110_15582.Defs
public import Papers.arxiv_2110_15582.GoldWalshZeros
public import Papers.arxiv_2110_15582.WZConstructions

import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Ring

/-!
# Trivially Intersecting Pairs of WZ Spaces for Gold APN Permutations

This module formalizes Section 5 (and the $\mathbb{F}_{2^3}$-subspace counting remark from
Section 3) of Benjamin Chase and Petr Lisoněk, *Construction of APN permutations via Walsh zero
spaces* (`arXiv:2110.15582v1`), working over any finite field `F` of characteristic `2` equipped
with `[Algebra (ZMod 2) F]`:

* `isPrimitiveRoot_seven_iff_mem_f8`, `exists_mem_f8_cube_add_add_one`: characterization of
  primitive elements of $\mathbb{F}_{2^3} \subseteq F$ and existence of roots of $X^3 + X + 1$.
* `prop_TI_0_n_n_2`: **Proposition 5.1** (``), proving that
  `{Z_{0b}, xiWZSpace i ξ μ}` is a trivially intersecting pair of WZ spaces.
* `prop_TI_hard_1`: **Proposition 5.2** (``), proving that
  `{xiWZSpace i ξ μ, traceFullWZSpace i ν}` is a trivially intersecting pair of WZ spaces when
  $\mathrm{Tr}((\xi + \xi^{2^i})(\mu\nu)^{-2^i}) = 0$.
* `prop_TI_hard_2`: **Proposition 5.3** (``), proving that
  `{traceFullWZSpace i ν, compWZSpace i (span {μ, ξ * μ})}` is a trivially intersecting pair of
  WZ spaces when $\mathrm{Tr}((\xi + \xi^{2^i})\mu^{2^i/(2^i+1)}\nu^{-2^i}) = 1$.
* `exists_apn_perm_of_prop_TI_0_n_n_2`, `exists_apn_perm_of_prop_TI_hard_1`,
  `exists_apn_perm_of_prop_TI_hard_2`: APN permutation corollaries combining Propositions 5.1–5.3
  with Proposition 2.2.
* `natCard_f8_two_dim_compatible`, `natCard_f8_three_dim_compatible`: the Section 3 counting
  remark yielding $2^n - 1$ two-dimensional and $(2^n - 1) / 7$ three-dimensional $i$-compatible
  subspaces when $3 \mid n$.
* `exists_witness_prop_TI_hard_1_galoisField_nine`,
  `exists_witness_prop_TI_hard_2_galoisField_nine`: concrete joint non-vacuity witnesses on
  `GaloisField 2 9`.
-/

public section

namespace Papers.arxiv_2110_15582

/-! ### 1. Algebraic Helpers for $\mathbb{F}_{2^3} \subseteq F$ and Frobenius Powers -/

section Helpers

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

omit [Finite F] in
/-- Every element of $\mathbb{F}_{2^3} \subseteq F$ is fixed by `x ↦ x ^ 2 ^ (3 * i)`. -/
theorem pow_two_pow_three_mul_of_mem_f8 {ξ : F}
    (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3) (i : ℕ) :
    ξ ^ 2 ^ (3 * i) = ξ := by
  have h8 : ξ ^ 8 = ξ := by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod] at hξ
    simpa using hξ
  induction i with
  | zero => simp
  | succ i ih =>
    rw [mul_add, mul_one, pow_add, pow_mul, ih]
    simpa using h8

/-- For $\xi \in \mathbb{F}_{2^3} \subseteq F$, `frobPow F (2 * i) (ξ ^ 2 ^ i) = ξ`. -/
theorem frobPow_two_mul_pow_of_mem_f8 {ξ : F}
    (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3) (i : ℕ) :
    frobPow F ((2 * i : ℕ) : ℤ) (ξ ^ 2 ^ i) = ξ := by
  rw [← frobPow_natCast i ξ, ← frobPow_add,
    show ((2 * i : ℕ) : ℤ) + (i : ℤ) = ((3 * i : ℕ) : ℤ) by push_cast; ring,
    frobPow_natCast]
  exact pow_two_pow_three_mul_of_mem_f8 hξ i

omit [Finite F] in
/-- An element of `F` is a primitive `7`-th root of unity (a primitive element of
$\mathbb{F}_{2^3}$) iff it belongs to $\mathbb{F}_{2^3} \setminus \{0, 1\}$. -/
theorem isPrimitiveRoot_seven_iff_mem_f8 {ξ : F} :
    IsPrimitiveRoot ξ 7 ↔
      ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3 ∧ ξ ≠ 0 ∧ ξ ≠ 1 := by
  rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]
  constructor
  · intro h
    have h7 : ξ ^ 7 = 1 := h.pow_eq_one
    have h8 : ξ ^ 2 ^ 3 = ξ := by
      calc
        ξ ^ 2 ^ 3 = ξ ^ 7 * ξ := by ring
        _ = 1 * ξ := by rw [h7]
        _ = ξ := one_mul ξ
    have h0 : ξ ≠ 0 := h.ne_zero (by decide)
    have h1 : ξ ≠ 1 := by
      intro heq
      have hdiv := h.dvd_of_pow_eq_one 1 (by simp [heq])
      omega
    exact ⟨h8, h0, h1⟩
  · rintro ⟨h8, h0, h1⟩
    have h7 : ξ ^ 7 = 1 := by
      apply mul_right_cancel₀ h0
      rw [one_mul, ← pow_succ]
      simpa using h8
    refine IsPrimitiveRoot.iff_def ξ 7 |>.mpr ⟨h7, fun l hl ↦ ?_⟩
    have hord_dvd : orderOf ξ ∣ 7 := orderOf_dvd_of_pow_eq_one h7
    have hord_ne1 : orderOf ξ ≠ 1 := by
      intro hord1
      exact h1 (orderOf_eq_one_iff.mp hord1)
    have hord : orderOf ξ = 7 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hord_dvd).resolve_left hord_ne1
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hl

/-- When $3 \mid [F : \mathbb{F}_2]$, there exists a primitive element $\xi \in \mathbb{F}_{2^3}$
satisfying $\xi^3 + \xi + 1 = 0$. -/
theorem exists_mem_f8_cube_add_add_one (h3 : 3 ∣ Module.finrank (ZMod 2) F) :
    ∃ ξ : F, ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3 ∧
      ξ ≠ 0 ∧ ξ ≠ 1 ∧ ξ ^ 3 + ξ + 1 = 0 := by
  classical
  have hcard : Nat.card (IntermediateField.frobeniusPow (ZMod 2) F 3) = 8 := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd h3, Nat.card_zmod]
    norm_num
  have hex : ∃ a : IntermediateField.frobeniusPow (ZMod 2) F 3, (a : F) ≠ 0 ∧ (a : F) ≠ 1 := by
    by_contra hall
    push Not at hall
    let f : IntermediateField.frobeniusPow (ZMod 2) F 3 → Bool :=
      fun a ↦ decide ((a : F) = 0)
    have hinj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      have hiff : (a : F) = 0 ↔ (b : F) = 0 := by
        simpa [f] using hab
      by_cases ha : (a : F) = 0
      · rw [ha, hiff.mp ha]
      · have hb : (b : F) ≠ 0 := fun hb0 ↦ ha (hiff.mpr hb0)
        rw [hall a ha, hall b hb]
    have hle := Nat.card_le_card_of_injective f hinj
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_bool] at hle
    omega
  rcases hex with ⟨⟨a, ha_mem⟩, ha0, ha1⟩
  have h8 : a ^ 8 = a := by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod] at ha_mem
    simpa using ha_mem
  have h7 : a ^ 7 = 1 := by
    apply mul_right_cancel₀ ha0
    rw [one_mul, ← pow_succ, h8]
  have hfactor : (a ^ 3 + a + 1) * (a ^ 3 + a ^ 2 + 1) = 0 := by
    have hmul : (a + 1) * ((a ^ 3 + a + 1) * (a ^ 3 + a ^ 2 + 1)) = 0 := by
      have : CharP F 2 := charP_two_of_algebra F
      calc
        (a + 1) * ((a ^ 3 + a + 1) * (a ^ 3 + a ^ 2 + 1))
            = (a ^ 7 + 1) +
                (2 : F) * (a ^ 6 + a ^ 5 + 2 * a ^ 4 + 2 * a ^ 3 + a ^ 2 + a) := by ring
        _ = (1 + 1) + 0 * (a ^ 6 + a ^ 5 + 2 * a ^ 4 + 2 * a ^ 3 + a ^ 2 + a) := by
          rw [h7, CharTwo.two_eq_zero]
        _ = 0 := by rw [zero_mul, add_zero, add_self_eq_zero_of_algebra]
    have ha1' : a + 1 ≠ 0 := by
      intro h
      rw [add_eq_zero_iff_eq_neg, neg_eq_self_of_algebra] at h
      exact ha1 h
    exact (mul_eq_zero.mp hmul).resolve_left ha1'
  rcases mul_eq_zero.mp hfactor with h | h
  · exact ⟨a, ha_mem, ha0, ha1, h⟩
  · refine ⟨a⁻¹, inv_mem ha_mem, inv_ne_zero ha0, ?_, ?_⟩
    · intro hinv
      exact ha1 (by simpa using congrArg Inv.inv hinv)
    · have hmul : a ^ 3 * ((a⁻¹) ^ 3 + a⁻¹ + 1) = 0 := by
        calc
          a ^ 3 * ((a⁻¹) ^ 3 + a⁻¹ + 1)
              = (a * a⁻¹) ^ 3 + a ^ 2 * (a * a⁻¹) + a ^ 3 := by ring
          _ = 1 + a ^ 2 + a ^ 3 := by rw [mul_inv_cancel₀ ha0, one_pow, mul_one]
          _ = a ^ 3 + a ^ 2 + 1 := by ring
          _ = 0 := h
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 ha0)

/-- If $\xi \in F \setminus \{0, 1\}$ and $\gcd(i, [F : \mathbb{F}_2]) = 1$, then
$\xi + \xi^{2^i} \ne 0$. -/
theorem add_pow_two_pow_ne_zero_of_coprime {i : ℕ}
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F))
    {ξ : F} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) :
    ξ + ξ ^ 2 ^ i ≠ 0 := by
  intro h
  rw [add_eq_zero_iff_eq_neg, neg_eq_self_of_algebra] at h
  have hmem : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F i := by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]
    exact h.symm
  rw [IntermediateField.frobeniusPow_eq_gcd, hi.gcd_eq_one, IntermediateField.frobeniusPow_one,
    IntermediateField.mem_bot] at hmem
  rcases hmem with ⟨c, rfl⟩
  rcases zmod_two_eq_zero_or_one c with rfl | rfl
  · exact hξ0 (map_zero _)
  · exact hξ1 (map_one _)

private lemma mul_frobPow_neg_inv_pow_gold {c : F} (hc : c ≠ 0) (i : ℕ) :
    c * frobPow F (-(i : ℤ)) (c ^ (2 ^ i + 1))⁻¹ = frobPow F (-(i : ℤ)) c⁻¹ := by
  apply (frobPow F (i : ℤ)).injective
  rw [map_mul, frobPow_apply_neg, frobPow_apply_neg, frobPow_natCast, pow_succ, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (2 ^ i) hc), one_mul]

private lemma frobPow_two_mul_goldInvPow_mul_frobPow_neg (hn : Odd (Module.finrank (ZMod 2) F))
    (i : ℕ) (μ : F) :
    frobPow F ((2 * i : ℕ) : ℤ) (goldInvPow i μ * frobPow F (-(i : ℤ)) μ) =
      goldFracPow i μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp [goldFracPow_def, goldInvPow_zero hn i]
  · apply (bijective_goldFunction_of_odd (F := F) hn i).injective
    simp only [FiniteField.goldFunction_apply, goldFracPow_pow_gold hn i μ]
    rw [← map_pow, mul_pow, goldInvPow_pow_gold hn i μ, ← map_pow, map_mul,
      ← frobPow_add, show ((2 * i : ℕ) : ℤ) + -(i : ℤ) = (i : ℤ) by push_cast; ring,
      frobPow_natCast, frobPow_natCast, inv_pow, pow_succ, mul_pow, ← pow_mul,
      show 2 ^ i * 2 ^ i = 2 ^ (2 * i) by rw [← pow_add, two_mul],
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hμ), one_mul]

private lemma trace_add_frobPow_two_mul (i : ℕ) (x y : F) :
    Algebra.trace (ZMod 2) F (x + y) =
      Algebra.trace (ZMod 2) F (x + frobPow F ((2 * i : ℕ) : ℤ) y) := by
  rw [map_add, map_add, trace_frobPow]

end Helpers

/-! ### 2. Proposition 5.1 (`prop-TI-0,n_n,2`) -/

section PropTI1

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

/-- **Proposition 5.1** (``): if $n = [F : \mathbb{F}_2]$ is odd and
divisible by $3$, $\gcd(i, n) = 1$, $\xi \in \mathbb{F}_{2^3} \subseteq F$, and $\mu \in F^\times$,
then `xiWZSpace i ξ μ` is a WZ space of $f(x) = x^{2^i + 1}$ that intersects the trivial WZ space
$Z_{0b}$ trivially. -/
theorem prop_TI_0_n_n_2 {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F))
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3)
    {μ : F} (hμ : μ ≠ 0) :
    IsWZSpace (FiniteField.goldFunction (F := F) i) (xiWZSpace i ξ μ) ∧
      IntersectTrivially (trivialWZSpaceRight F) (xiWZSpace i ξ μ) := by
  refine ⟨prop_xi hn h3 hi hξ hμ, ?_⟩
  rw [intersectTrivially_iff_forall]
  intro p hpR hpZ
  have hx : p.1 = 0 := mem_trivialWZSpaceRight.mp hpR
  have hy : p.2 = xiWZMap i ξ μ p.1 := mem_xiWZSpace.mp hpZ
  rw [hx, map_zero] at hy
  exact Prod.ext hx hy

/-- APN permutation corollary of Proposition 5.1 and Proposition 2.2. -/
theorem exists_apn_perm_of_prop_TI_0_n_n_2 {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F))
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3)
    {μ : F} (hμ : μ ≠ 0) :
    ∃ g : F → F,
      Function.IsAPN g ∧ Function.Bijective g ∧
        Function.IsCCZEquiv (FiniteField.goldFunction (F := F) i) g := by
  obtain ⟨hZ, hTI⟩ := prop_TI_0_n_n_2 hn h3 hi hξ hμ
  exact exists_apn_perm_cczEquiv_of_trivially_intersecting
    (isAPN_goldFunction_of_odd_coprime hn hi)
    (isWZSpace_trivialWZSpaceRight (bijective_goldFunction_of_odd hn i)) hZ hTI

end PropTI1

/-! ### 3. Proposition 5.2 (`TI-hard-1`) -/

section PropTIHard1

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

/-- **Proposition 5.2** (``): if $n = [F : \mathbb{F}_2]$ is odd and divisible by
$3$, $\gcd(i, n) = 1$, $\xi \in \mathbb{F}_{2^3} \subseteq F$, $\mu, \nu \in F^\times$, and
$\mathrm{Tr}((\xi + \xi^{2^i})(\mu\nu)^{-2^i}) = 0$, then $Y = \texttt{xiWZSpace}\ i\ \xi\ \mu$
and $Z = \texttt{traceFullWZSpace}\ i\ \nu$ are WZ spaces of $f(x) = x^{2^i + 1}$ that intersect
trivially. -/
theorem prop_TI_hard_1 {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F))
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3)
    {μ ν : F} (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (htr : Algebra.trace (ZMod 2) F ((ξ + ξ ^ 2 ^ i) * ((μ * ν) ^ 2 ^ i)⁻¹) = 0) :
    IsWZSpace (FiniteField.goldFunction (F := F) i) (xiWZSpace i ξ μ) ∧
      IsWZSpace (FiniteField.goldFunction (F := F) i) (traceFullWZSpace i ν) ∧
      IntersectTrivially (xiWZSpace i ξ μ) (traceFullWZSpace i ν) := by
  refine ⟨prop_xi hn h3 hi hξ hμ, isWZSpace_traceFullWZSpace hn hi hν, ?_⟩
  rw [intersectTrivially_iff_forall]
  intro p hpY hpZ
  by_contra hp0
  rcases mem_traceFullWZSpace.mp hpZ with ⟨b, rfl⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hp0
    simp
  have hpY' := mem_xiWZSpace.mp hpY
  dsimp only [xiWZMap_apply] at hpY'
  set c : F := μ * ν
  have hc0 : c ≠ 0 := mul_ne_zero hμ hν
  set s : F := b + frobPow F (-(i : ℤ)) b
  set t₁ : ZMod 2 := Algebra.trace (ZMod 2) F (c * s)
  set t₂ : ZMod 2 := Algebra.trace (ZMod 2) F (ξ ^ 2 ^ i * c * s)
  have hcomp :
      c ^ (2 ^ i + 1) * b =
        ξ * algebraMap (ZMod 2) F t₁ + algebraMap (ZMod 2) F t₂ := by
    have h1 := congrArg (fun u : F ↦ μ ^ (2 ^ i + 1) * u) hpY'
    rw [xiWZMap_apply, mul_inv_cancel_left₀ (pow_ne_zero _ hμ)] at h1
    have hmul_lhs : μ ^ (2 ^ i + 1) * (ν ^ (2 ^ i + 1) * b) = c ^ (2 ^ i + 1) * b := by
      rw [← mul_assoc, ← mul_pow]
    have harg1 : μ * (ν * s) = c * s := by ring
    have harg2 : ξ ^ 2 ^ i * μ * (ν * s) = ξ ^ 2 ^ i * c * s := by ring
    simpa only [hmul_lhs, harg1, harg2] using h1
  have hcb_ne : c ^ (2 ^ i + 1) * b ≠ 0 := mul_ne_zero (pow_ne_zero _ hc0) hb0
  have hcase_z : ∀ z : F,
      c ^ (2 ^ i + 1) * b = z →
      z = ξ ∨ z = ξ + 1 →
      t₁ = 0 := by
    intro z hzb hz
    have hb_eq : b = z * (c ^ (2 ^ i + 1))⁻¹ := by
      rw [← hzb, mul_comm (c ^ (2 ^ i + 1)) b, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hc0), mul_one]
    have hcb : c * b = z * (c ^ 2 ^ i)⁻¹ := by
      rw [hb_eq, pow_succ, mul_inv]
      calc
        c * (z * ((c ^ 2 ^ i)⁻¹ * c⁻¹)) = z * (c ^ 2 ^ i)⁻¹ * (c * c⁻¹) := by ring
        _ = z * (c ^ 2 ^ i)⁻¹ := by rw [mul_inv_cancel₀ hc0, mul_one]
    have hcbinv :
        c * frobPow F (-(i : ℤ)) b = frobPow F (-(i : ℤ)) z * frobPow F (-(i : ℤ)) c⁻¹ := by
      rw [hb_eq, map_mul, mul_left_comm, mul_frobPow_neg_inv_pow_gold hc0 i]
    have hcs :
        c * s = z * (c ^ 2 ^ i)⁻¹ + frobPow F (-(i : ℤ)) z * frobPow F (-(i : ℤ)) c⁻¹ := by
      rw [mul_add, hcb, hcbinv]
    have hfrob :
        frobPow F ((2 * i : ℕ) : ℤ) (frobPow F (-(i : ℤ)) z * frobPow F (-(i : ℤ)) c⁻¹) =
          z ^ 2 ^ i * (c ^ 2 ^ i)⁻¹ := by
      rw [map_mul, ← frobPow_add, ← frobPow_add,
        show ((2 * i : ℕ) : ℤ) + -(i : ℤ) = (i : ℤ) by push_cast; ring,
        frobPow_natCast, frobPow_natCast, inv_pow]
    have hzz : z + z ^ 2 ^ i = ξ + ξ ^ 2 ^ i := by
      rcases hz with rfl | rfl
      · rfl
      · rw [add_pow_two_pow_of_algebra, one_pow]
        calc
          ξ + 1 + (ξ ^ 2 ^ i + 1) = (ξ + ξ ^ 2 ^ i) + (1 + 1) := by ring
          _ = ξ + ξ ^ 2 ^ i := by rw [add_self_eq_zero_of_algebra, add_zero]
    change Algebra.trace (ZMod 2) F (c * s) = 0
    rw [hcs, trace_add_frobPow_two_mul i, hfrob, ← add_mul, hzz]
    exact htr
  rcases zmod_two_eq_zero_or_one t₁ with ht₁ | ht₁
  · rcases zmod_two_eq_zero_or_one t₂ with ht₂ | ht₂
    · rw [ht₁, ht₂, map_zero, mul_zero, add_zero] at hcomp
      exact hcb_ne hcomp
    · rw [ht₁, ht₂, map_zero, map_one, mul_zero, zero_add] at hcomp
      have hb_eq : b = (c ^ (2 ^ i + 1))⁻¹ := by
        rw [← one_mul (c ^ (2 ^ i + 1))⁻¹, ← hcomp, mul_comm (c ^ (2 ^ i + 1)) b, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hc0), mul_one]
      have hcb : c * b = (c ^ 2 ^ i)⁻¹ := by
        rw [hb_eq, pow_succ, mul_inv]
        calc
          c * ((c ^ 2 ^ i)⁻¹ * c⁻¹) = (c ^ 2 ^ i)⁻¹ * (c * c⁻¹) := by ring
          _ = (c ^ 2 ^ i)⁻¹ := by rw [mul_inv_cancel₀ hc0, mul_one]
      have hcbinv : c * frobPow F (-(i : ℤ)) b = frobPow F (-(i : ℤ)) c⁻¹ := by
        rw [hb_eq, mul_frobPow_neg_inv_pow_gold hc0 i]
      have hterm :
          ξ ^ 2 ^ i * c * s =
            ξ ^ 2 ^ i * (c ^ 2 ^ i)⁻¹ + ξ ^ 2 ^ i * frobPow F (-(i : ℤ)) c⁻¹ := by
        rw [mul_assoc, mul_add, hcb, hcbinv, mul_add]
      have hfrob :
          frobPow F ((2 * i : ℕ) : ℤ) (ξ ^ 2 ^ i * frobPow F (-(i : ℤ)) c⁻¹) =
            ξ * (c ^ 2 ^ i)⁻¹ := by
        rw [map_mul, frobPow_two_mul_pow_of_mem_f8 hξ i, ← frobPow_add,
          show ((2 * i : ℕ) : ℤ) + -(i : ℤ) = (i : ℤ) by push_cast; ring,
          frobPow_natCast, inv_pow]
      have ht₂0 : t₂ = 0 := by
        change Algebra.trace (ZMod 2) F (ξ ^ 2 ^ i * c * s) = 0
        rw [hterm, trace_add_frobPow_two_mul i, hfrob, ← add_mul, add_comm (ξ ^ 2 ^ i) ξ]
        exact htr
      rw [ht₂] at ht₂0
      exact one_ne_zero ht₂0
  · rcases zmod_two_eq_zero_or_one t₂ with ht₂ | ht₂
    · rw [ht₁, ht₂, map_one, map_zero, mul_one, add_zero] at hcomp
      have ht₁0 := hcase_z ξ hcomp (Or.inl rfl)
      rw [ht₁] at ht₁0
      exact one_ne_zero ht₁0
    · rw [ht₁, ht₂, map_one, mul_one] at hcomp
      have ht₁0 := hcase_z (ξ + 1) hcomp (Or.inr rfl)
      rw [ht₁] at ht₁0
      exact one_ne_zero ht₁0

/-- APN permutation corollary of Proposition 5.2 and Proposition 2.2. -/
theorem exists_apn_perm_of_prop_TI_hard_1 {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F))
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3)
    {μ ν : F} (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (htr : Algebra.trace (ZMod 2) F ((ξ + ξ ^ 2 ^ i) * ((μ * ν) ^ 2 ^ i)⁻¹) = 0) :
    ∃ g : F → F,
      Function.IsAPN g ∧ Function.Bijective g ∧
        Function.IsCCZEquiv (FiniteField.goldFunction (F := F) i) g := by
  obtain ⟨hY, hZ, hTI⟩ := prop_TI_hard_1 hn h3 hi hξ hμ hν htr
  exact exists_apn_perm_cczEquiv_of_trivially_intersecting
    (isAPN_goldFunction_of_odd_coprime hn hi) hY hZ hTI

end PropTIHard1

/-! ### 4. Proposition 5.3 (`TI-hard-2`) -/

section PropTIHard2

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

omit [Finite F] in
private lemma smulSubmodule_span_pair (μ ξ : F) :
    smulSubmodule μ (Submodule.span (ZMod 2) ({(1 : F), ξ} : Set F)) =
      Submodule.span (ZMod 2) ({μ, ξ * μ} : Set F) := by
  rw [smulSubmodule_def, Submodule.map_span]
  congr 1
  ext x
  simp [mul_comm]

private lemma isICompatible_span_mul_pair {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F))
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3) (μ : F) :
    IsICompatible i (Submodule.span (ZMod 2) ({μ, ξ * μ} : Set F)) := by
  rw [← smulSubmodule_span_pair]
  refine ex_triv_compa_mul hn ?_ μ
  refine cor_f8_compatible hn h3 hi ?_
  rw [Submodule.span_le]
  intro x hx
  rcases hx with rfl | rfl
  · exact (IntermediateField.frobeniusPow (ZMod 2) F 3).one_mem
  · exact hξ

/-- **Proposition 5.3** (``): if $n = [F : \mathbb{F}_2]$ is odd and divisible by
$3$, $\gcd(i, n) = 1$, $\xi \in \mathbb{F}_{2^3} \subseteq F$, $\mu \in F$, $\nu \in F^\times$,
and $\mathrm{Tr}((\xi + \xi^{2^i})\,\mu^{\frac{2^i}{2^i+1}}\,\nu^{-2^i}) = 1$ (which
automatically forces both $\mu \ne 0$ and $\xi \notin \{0, 1\}$, i.e., $\xi$ primitive in
$\mathbb{F}_{2^3}$), then $Y = \texttt{traceFullWZSpace}\ i\ \nu$ and
$Z = \texttt{compWZSpace}\ i\ (\mathrm{span}_{\mathbb{F}_2}\{\mu, \xi\mu\})$ are WZ spaces of
$f(x) = x^{2^i + 1}$ that intersect trivially. -/
theorem prop_TI_hard_2 {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F))
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3)
    {μ ν : F} (hν : ν ≠ 0)
    (htr : Algebra.trace (ZMod 2) F ((ξ + ξ ^ 2 ^ i) * goldFracPow i μ * (ν ^ 2 ^ i)⁻¹) = 1) :
    IsWZSpace (FiniteField.goldFunction (F := F) i) (traceFullWZSpace i ν) ∧
      IsWZSpace (FiniteField.goldFunction (F := F) i)
        (compWZSpace i (Submodule.span (ZMod 2) ({μ, ξ * μ} : Set F))) ∧
      IntersectTrivially (traceFullWZSpace i ν)
        (compWZSpace i (Submodule.span (ZMod 2) ({μ, ξ * μ} : Set F))) := by
  let S : Submodule (ZMod 2) F := Submodule.span (ZMod 2) ({μ, ξ * μ} : Set F)
  have hS_comp : IsICompatible i S := isICompatible_span_mul_pair hn h3 hi hξ μ
  refine ⟨isWZSpace_traceFullWZSpace hn hi hν, prop_comp hn hi hS_comp, ?_⟩
  rw [intersectTrivially_iff_forall]
  intro p hpY hpZ
  by_contra hp0
  rcases mem_traceFullWZSpace.mp hpY with ⟨b, rfl⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hp0
    simp
  have hpZ' := mem_compWZSpace.mp hpZ
  have hX : ∀ s ∈ S,
      Algebra.trace (ZMod 2) F (goldInvPow i s * (ν * (b + frobPow F (-(i : ℤ)) b))) = 0 :=
    mem_compWZLeft.mp hpZ'.1
  have hmemS : ν ^ (2 ^ i + 1) * b ∈ S := hpZ'.2
  have hmem_pair :
      ∃ c₀ c₁ : ZMod 2, ν ^ (2 ^ i + 1) * b = c₀ • μ + c₁ • (ξ * μ) := by
    rw [show S = Submodule.span (ZMod 2) {μ} ⊔ Submodule.span (ZMod 2) {ξ * μ} from
      Submodule.span_insert μ {ξ * μ}] at hmemS
    rcases Submodule.mem_sup.mp hmemS with ⟨u, hu, v, hv, huv⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c₀, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨c₁, rfl⟩
    exact ⟨c₀, c₁, huv.symm⟩
  have hμ_mem : μ ∈ S := Submodule.subset_span (by simp)
  have hξμ_mem : ξ * μ ∈ S := Submodule.subset_span (by simp)
  have hνb_ne : ν ^ (2 ^ i + 1) * b ≠ 0 := mul_ne_zero (pow_ne_zero _ hν) hb0
  have hcalc_z : ∀ z : F,
      ν ^ (2 ^ i + 1) * b = z * μ →
      z = ξ ∨ z = ξ + 1 →
      False := by
    intro z hzb hz
    have h0 := hX μ hμ_mem
    have hb_eq : b = z * μ * (ν ^ (2 ^ i + 1))⁻¹ := by
      rw [← hzb, mul_comm (ν ^ (2 ^ i + 1)) b, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hν), mul_one]
    have hνb : ν * b = z * μ * (ν ^ 2 ^ i)⁻¹ := by
      rw [hb_eq, pow_succ, mul_inv]
      calc
        ν * (z * μ * ((ν ^ 2 ^ i)⁻¹ * ν⁻¹)) = z * μ * (ν ^ 2 ^ i)⁻¹ * (ν * ν⁻¹) := by ring
        _ = z * μ * (ν ^ 2 ^ i)⁻¹ := by rw [mul_inv_cancel₀ hν, mul_one]
    have hνbinv :
        ν * frobPow F (-(i : ℤ)) b =
          frobPow F (-(i : ℤ)) z * frobPow F (-(i : ℤ)) μ * frobPow F (-(i : ℤ)) ν⁻¹ := by
      rw [hb_eq, map_mul, map_mul, mul_assoc (frobPow F (-(i : ℤ)) z),
        mul_left_comm ν, mul_left_comm ν, mul_frobPow_neg_inv_pow_gold hν i]
      ring
    have hexpand :
        goldInvPow i μ * (ν * (b + frobPow F (-(i : ℤ)) b)) =
          z * goldFracPow i μ * (ν ^ 2 ^ i)⁻¹ +
            frobPow F (-(i : ℤ)) z * (goldInvPow i μ * frobPow F (-(i : ℤ)) μ) *
              frobPow F (-(i : ℤ)) ν⁻¹ := by
      rw [mul_add, hνb, hνbinv, mul_add, goldFracPow_def]
      ring
    have hfrob :
        frobPow F ((2 * i : ℕ) : ℤ)
            (frobPow F (-(i : ℤ)) z * (goldInvPow i μ * frobPow F (-(i : ℤ)) μ) *
              frobPow F (-(i : ℤ)) ν⁻¹) =
          z ^ 2 ^ i * goldFracPow i μ * (ν ^ 2 ^ i)⁻¹ := by
      rw [map_mul, map_mul, frobPow_two_mul_goldInvPow_mul_frobPow_neg hn i μ,
        ← frobPow_add, ← frobPow_add,
        show ((2 * i : ℕ) : ℤ) + -(i : ℤ) = (i : ℤ) by push_cast; ring,
        frobPow_natCast, frobPow_natCast, inv_pow]
    have hzz : z + z ^ 2 ^ i = ξ + ξ ^ 2 ^ i := by
      rcases hz with rfl | rfl
      · rfl
      · rw [add_pow_two_pow_of_algebra, one_pow]
        calc
          ξ + 1 + (ξ ^ 2 ^ i + 1) = (ξ + ξ ^ 2 ^ i) + (1 + 1) := by ring
          _ = ξ + ξ ^ 2 ^ i := by rw [add_self_eq_zero_of_algebra, add_zero]
    rw [hexpand, trace_add_frobPow_two_mul i, hfrob] at h0
    have hcomb :
        z * goldFracPow i μ * (ν ^ 2 ^ i)⁻¹ + z ^ 2 ^ i * goldFracPow i μ * (ν ^ 2 ^ i)⁻¹ =
          (ξ + ξ ^ 2 ^ i) * goldFracPow i μ * (ν ^ 2 ^ i)⁻¹ := by
      rw [← hzz]
      ring
    rw [hcomb, htr] at h0
    exact one_ne_zero h0
  rcases hmem_pair with ⟨c₀, c₁, hcb⟩
  rcases zmod_two_eq_zero_or_one c₀ with rfl | rfl
  · rcases zmod_two_eq_zero_or_one c₁ with rfl | rfl
    · simp only [zero_smul, add_zero] at hcb
      exact hνb_ne hcb
    · simp only [zero_smul, one_smul, zero_add] at hcb
      exact hcalc_z ξ hcb (Or.inl rfl)
  · rcases zmod_two_eq_zero_or_one c₁ with rfl | rfl
    · simp only [one_smul, zero_smul, add_zero] at hcb
      have h0 := hX (ξ * μ) hξμ_mem
      have hα : goldInvPow i (ξ * μ) = ξ ^ 2 ^ i * goldInvPow i μ := by
        rw [goldInvPow_mul hn i, lemma_f8_linear hn h3 hi hξ]
      have hb_eq : b = μ * (ν ^ (2 ^ i + 1))⁻¹ := by
        rw [← hcb, mul_comm (ν ^ (2 ^ i + 1)) b, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hν), mul_one]
      have hνb : ν * b = μ * (ν ^ 2 ^ i)⁻¹ := by
        rw [hb_eq, pow_succ, mul_inv]
        calc
          ν * (μ * ((ν ^ 2 ^ i)⁻¹ * ν⁻¹)) = μ * (ν ^ 2 ^ i)⁻¹ * (ν * ν⁻¹) := by ring
          _ = μ * (ν ^ 2 ^ i)⁻¹ := by rw [mul_inv_cancel₀ hν, mul_one]
      have hνbinv :
          ν * frobPow F (-(i : ℤ)) b =
            frobPow F (-(i : ℤ)) μ * frobPow F (-(i : ℤ)) ν⁻¹ := by
        rw [hb_eq, map_mul, mul_left_comm ν, mul_frobPow_neg_inv_pow_gold hν i]
      have hexpand :
          goldInvPow i (ξ * μ) * (ν * (b + frobPow F (-(i : ℤ)) b)) =
            ξ ^ 2 ^ i * goldFracPow i μ * (ν ^ 2 ^ i)⁻¹ +
              ξ ^ 2 ^ i * (goldInvPow i μ * frobPow F (-(i : ℤ)) μ) *
                frobPow F (-(i : ℤ)) ν⁻¹ := by
        rw [hα, mul_add, hνb, hνbinv, mul_add, goldFracPow_def]
        ring
      have hfrob :
          frobPow F ((2 * i : ℕ) : ℤ)
              (ξ ^ 2 ^ i * (goldInvPow i μ * frobPow F (-(i : ℤ)) μ) *
                frobPow F (-(i : ℤ)) ν⁻¹) =
            ξ * goldFracPow i μ * (ν ^ 2 ^ i)⁻¹ := by
        rw [map_mul, map_mul, frobPow_two_mul_pow_of_mem_f8 hξ i,
          frobPow_two_mul_goldInvPow_mul_frobPow_neg hn i μ, ← frobPow_add,
          show ((2 * i : ℕ) : ℤ) + -(i : ℤ) = (i : ℤ) by push_cast; ring,
          frobPow_natCast, inv_pow]
      rw [hexpand, trace_add_frobPow_two_mul i, hfrob] at h0
      have hcomb :
          ξ ^ 2 ^ i * goldFracPow i μ * (ν ^ 2 ^ i)⁻¹ +
              ξ * goldFracPow i μ * (ν ^ 2 ^ i)⁻¹ =
            (ξ + ξ ^ 2 ^ i) * goldFracPow i μ * (ν ^ 2 ^ i)⁻¹ := by
        ring
      rw [hcomb, htr] at h0
      exact one_ne_zero h0
    · simp only [one_smul] at hcb
      have hcb' : ν ^ (2 ^ i + 1) * b = (ξ + 1) * μ := by
        rw [hcb]
        ring
      exact hcalc_z (ξ + 1) hcb' (Or.inr rfl)

/-- APN permutation corollary of Proposition 5.3 and Proposition 2.2. -/
theorem exists_apn_perm_of_prop_TI_hard_2 {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F))
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3)
    {μ ν : F} (hν : ν ≠ 0)
    (htr : Algebra.trace (ZMod 2) F ((ξ + ξ ^ 2 ^ i) * goldFracPow i μ * (ν ^ 2 ^ i)⁻¹) = 1) :
    ∃ g : F → F,
      Function.IsAPN g ∧ Function.Bijective g ∧
        Function.IsCCZEquiv (FiniteField.goldFunction (F := F) i) g := by
  obtain ⟨hY, hZ, hTI⟩ := prop_TI_hard_2 hn h3 hi hξ hν htr
  exact exists_apn_perm_cczEquiv_of_trivially_intersecting
    (isAPN_goldFunction_of_odd_coprime hn hi) hY hZ hTI

end PropTIHard2

/-! ### 5. Section 3 Counting Remark: $2^n - 1$ 2D and $(2^n - 1)/7$ 3D $i$-Compatible Subspaces -/

section SubspaceCounts

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

/-- When $3 \mid n = [F : \mathbb{F}_2]$ and $n$ is odd, scaling the trace-zero hyperplane
$H \subset \mathbb{F}_{2^3}$ by $\mu \in F^\times$ produces $2^n - 1$ distinct 2-dimensional
$i$-compatible subspaces of `F` (Section 3 remark, `main.tex:482-490`). -/
theorem natCard_f8_two_dim_compatible {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F)) :
    let E := IntermediateField.frobeniusPow (ZMod 2) F 3
    let H : Submodule (ZMod 2) F :=
      (LinearMap.ker (Algebra.trace (ZMod 2) E)).map E.toSubmodule.subtype
    (∀ μ : Fˣ, Module.finrank (ZMod 2) (smulSubmodule (μ : F) H) = 2 ∧
      IsICompatible i (smulSubmodule (μ : F) H)) ∧
    Nat.card (Set.range fun μ : Fˣ ↦ smulSubmodule (μ : F) H) =
      2 ^ Module.finrank (ZMod 2) F - 1 := by
  dsimp only
  let E := IntermediateField.frobeniusPow (ZMod 2) F 3
  let H : Submodule (ZMod 2) F :=
    (LinearMap.ker (Algebra.trace (ZMod 2) E)).map E.toSubmodule.subtype
  have hdimE : Module.finrank (ZMod 2) E = 3 :=
    IntermediateField.finrank_frobeniusPow_of_dvd h3
  have hkerE_dim :
      Module.finrank (ZMod 2) (LinearMap.ker (Algebra.trace (ZMod 2) E)) = 2 := by
    have h := FiniteField.finrank_ker_trace (K := ZMod 2) (L := E)
    rw [hdimE] at h
    exact h
  have hdimH : Module.finrank (ZMod 2) H = 2 := by
    have hinj : Function.Injective E.toSubmodule.subtype := Subtype.val_injective
    have heq := (Submodule.equivMapOfInjective E.toSubmodule.subtype hinj
      (LinearMap.ker (Algebra.trace (ZMod 2) E))).symm.finrank_eq
    exact heq.trans hkerE_dim
  have hHle : H ≤ E.toSubmodule := by
    rintro _ ⟨e, _, rfl⟩
    exact e.2
  have hH_comp : IsICompatible i H := cor_f8_compatible hn h3 hi hHle
  have hprops : ∀ μ : Fˣ, Module.finrank (ZMod 2) (smulSubmodule (μ : F) H) = 2 ∧
      IsICompatible i (smulSubmodule (μ : F) H) := by
    intro μ
    refine ⟨?_, ex_triv_compa_mul hn hH_comp (μ : F)⟩
    have hinj : Function.Injective (LinearMap.mulLeft (ZMod 2) (μ : F)) :=
      fun _ _ h ↦ mul_left_cancel₀ μ.ne_zero h
    rw [smulSubmodule_def, (Submodule.equivMapOfInjective _ hinj H).symm.finrank_eq, hdimH]
  refine ⟨hprops, ?_⟩
  have hinj_range : Function.Injective (fun μ : Fˣ ↦ smulSubmodule (μ : F) H) := by
    intro μ₁ μ₂ hEq
    dsimp only at hEq
    apply Units.ext
    set c : F := (μ₁ : F)⁻¹ * (μ₂ : F)
    have hc0 : c ≠ 0 := mul_ne_zero (inv_ne_zero μ₁.ne_zero) μ₂.ne_zero
    have hcH : ∀ x ∈ H, c * x ∈ H := by
      intro x hx
      have hmem : (μ₂ : F) * x ∈ smulSubmodule (μ₁ : F) H := by
        rw [hEq, mem_smulSubmodule]
        exact ⟨x, hx, rfl⟩
      rcases mem_smulSubmodule.mp hmem with ⟨y, hy, hyx⟩
      have hcy : c * x = y := by
        apply mul_left_cancel₀ μ₁.ne_zero
        calc
          (μ₁ : F) * (c * x) = ((μ₁ : F) * (μ₁ : F)⁻¹) * ((μ₂ : F) * x) := by ring
          _ = (μ₂ : F) * x := by rw [mul_inv_cancel₀ μ₁.ne_zero, one_mul]
          _ = (μ₁ : F) * y := hyx.symm
      rwa [hcy]
    have hH_nontriv : ∃ h ∈ H, h ≠ (0 : F) := by
      by_contra hbot
      push Not at hbot
      have hH0 : H = ⊥ := (Submodule.eq_bot_iff H).mpr hbot
      rw [hH0, finrank_bot] at hdimH
      omega
    rcases hH_nontriv with ⟨h, hh, hh0⟩
    have hcE : c ∈ E := by
      have hch : c * h ∈ E := hHle (hcH h hh)
      have hhE : h ∈ E := hHle hh
      have hmul : (c * h) * h⁻¹ ∈ E := mul_mem hch (inv_mem hhE)
      rwa [mul_assoc, mul_inv_cancel₀ hh0, mul_one] at hmul
    let cE : E := ⟨c, hcE⟩
    have htr_orth : ∀ e ∈ LinearMap.ker (Algebra.trace (ZMod 2) E),
        Algebra.trace (ZMod 2) E (cE * e) = 0 := by
      intro e he
      have heH : (e : F) ∈ H := ⟨e, he, rfl⟩
      rcases hcH (e : F) heH with ⟨e', he', hee'⟩
      have hce : cE * e = e' := Subtype.ext hee'.symm
      rw [hce]
      exact he'
    have htr_c_eq :
        LinearMap.ker (Algebra.trace (ZMod 2) E) ≤
          LinearMap.ker ((Algebra.trace (ZMod 2) E).comp (LinearMap.mulLeft (ZMod 2) cE)) := by
      intro e he
      exact htr_orth e he
    have hker_eq :
        LinearMap.ker ((Algebra.trace (ZMod 2) E).comp (LinearMap.mulLeft (ZMod 2) cE)) =
          LinearMap.ker (Algebra.trace (ZMod 2) E) := by
      have hsurj :
          Function.Surjective
            ((Algebra.trace (ZMod 2) E).comp (LinearMap.mulLeft (ZMod 2) cE)) := by
        intro r
        obtain ⟨e, he⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := E) r
        have hcE0 : cE ≠ 0 := fun h ↦ hc0 (congrArg Subtype.val h)
        refine ⟨cE⁻¹ * e, ?_⟩
        change Algebra.trace (ZMod 2) E (cE * (cE⁻¹ * e)) = r
        rw [← mul_assoc, mul_inv_cancel₀ hcE0, one_mul, he]
      have : Module.Finite (ZMod 2) E := Module.Finite.of_finite
      have hrn := LinearMap.finrank_range_add_finrank_ker
        ((Algebra.trace (ZMod 2) E).comp (LinearMap.mulLeft (ZMod 2) cE))
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hdimE] at hrn
      have hfk : Module.finrank (ZMod 2) (LinearMap.ker (Algebra.trace (ZMod 2) E)) = 2 :=
        hkerE_dim
      exact (Submodule.eq_of_le_of_finrank_eq htr_c_eq (by omega)).symm
    have htr_eq : ∀ e : E,
        Algebra.trace (ZMod 2) E ((cE + 1) * e) = 0 := by
      intro e
      rw [add_mul, one_mul, map_add]
      have hiff : Algebra.trace (ZMod 2) E (cE * e) = 0 ↔ Algebra.trace (ZMod 2) E e = 0 := by
        exact SetLike.ext_iff.mp hker_eq e
      rcases zmod_two_eq_zero_or_one (Algebra.trace (ZMod 2) E e) with h | h
      · rw [h, hiff.mpr h, add_zero]
      · have h1 : Algebra.trace (ZMod 2) E (cE * e) = 1 :=
          (zmod_two_eq_zero_or_one _).resolve_left fun h0 ↦ by
            have := hiff.mp h0
            rw [h] at this
            exact one_ne_zero this
        rw [h, h1]
        decide
    have hcE1 : cE = 1 := by
      by_contra hne
      have hc1 : cE + 1 ≠ 0 := by
        intro h0
        rw [add_eq_zero_iff_eq_neg, neg_eq_self_of_algebra] at h0
        exact hne h0
      obtain ⟨e, he⟩ := exists_trace_mul_ne_zero (F := E) hc1
      exact he (htr_eq e)
    have hc1 : c = 1 := congrArg Subtype.val hcE1
    calc
      (μ₁ : F) = (μ₁ : F) * 1 := (mul_one _).symm
      _ = (μ₁ : F) * c := by rw [hc1]
      _ = (μ₂ : F) := by simp [c]
  rw [Nat.card_range_of_injective hinj_range, Nat.card_units, natCard_eq_two_pow_finrank F]

/-- When $3 \mid n = [F : \mathbb{F}_2]$ and $n$ is odd, scaling $\mathbb{F}_{2^3} \subseteq F$ by
$\mu \in F^\times$ produces $(2^n - 1) / 7$ distinct 3-dimensional $i$-compatible subspaces of `F`
(Section 3 remark, `main.tex:482-490`). -/
theorem natCard_f8_three_dim_compatible {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F) :
    let E := IntermediateField.frobeniusPow (ZMod 2) F 3
    (∀ μ : Fˣ, Module.finrank (ZMod 2) (smulSubmodule (μ : F) E.toSubmodule) = 3 ∧
      IsICompatible i (smulSubmodule (μ : F) E.toSubmodule)) ∧
    Nat.card (Set.range fun μ : Fˣ ↦ smulSubmodule (μ : F) E.toSubmodule) * 7 =
      2 ^ Module.finrank (ZMod 2) F - 1 := by
  dsimp only
  let E := IntermediateField.frobeniusPow (ZMod 2) F 3
  have hdimE : Module.finrank (ZMod 2) E = 3 :=
    IntermediateField.finrank_frobeniusPow_of_dvd h3
  have hprops : ∀ μ : Fˣ, Module.finrank (ZMod 2) (smulSubmodule (μ : F) E.toSubmodule) = 3 ∧
      IsICompatible i (smulSubmodule (μ : F) E.toSubmodule) := by
    intro μ
    refine ⟨?_, ex_triv_compa_mul hn (prop_subfield_compatible hn i 3) (μ : F)⟩
    have hinj : Function.Injective (LinearMap.mulLeft (ZMod 2) (μ : F)) :=
      fun _ _ h ↦ mul_left_cancel₀ μ.ne_zero h
    rw [smulSubmodule_def, (Submodule.equivMapOfInjective _ hinj E.toSubmodule).symm.finrank_eq]
    exact hdimE
  refine ⟨hprops, ?_⟩
  classical
  let _ := Fintype.ofFinite F
  let f : Fˣ → Submodule (ZMod 2) F := fun μ ↦ smulSubmodule (μ : F) E.toSubmodule
  have hcardE : Nat.card Eˣ = 7 := by
    rw [Nat.card_units, IntermediateField.natCard_frobeniusPow_of_dvd h3, Nat.card_zmod]
    norm_num
  have hfib : ∀ μ : Fˣ, Nat.card {ν : Fˣ // f ν = f μ} = 7 := by
    intro μ
    rw [← hcardE]
    refine Nat.card_congr
      { toFun := fun ν ↦
          let c : F := (μ : F)⁻¹ * (ν.1 : F)
          have hcE : c ∈ E := by
            have hνeq : smulSubmodule (ν.1 : F) E.toSubmodule =
                smulSubmodule (μ : F) E.toSubmodule := ν.2
            have h1 : (ν.1 : F) * 1 ∈ smulSubmodule (μ : F) E.toSubmodule := by
              rw [← hνeq, mem_smulSubmodule]
              exact ⟨1, E.one_mem, rfl⟩
            rcases mem_smulSubmodule.mp h1 with ⟨e, he, hμe⟩
            have hce : c = e := by
              apply mul_left_cancel₀ μ.ne_zero
              calc
                (μ : F) * c = (μ : F) * (μ : F)⁻¹ * (ν.1 : F) := by ring
                _ = (ν.1 : F) := by rw [mul_inv_cancel₀ μ.ne_zero, one_mul]
                _ = (μ : F) * e := by simpa using hμe.symm
            rwa [hce]
          Units.mk0 ⟨c, hcE⟩ (fun h ↦ mul_ne_zero (inv_ne_zero μ.ne_zero) ν.1.ne_zero
            (congrArg Subtype.val h))
        invFun := fun e ↦
          ⟨μ * Units.mk0 (e.1 : F) (fun h ↦ e.ne_zero (Subtype.ext h)), by
            ext x
            simp only [f, mem_smulSubmodule, Units.val_mul, Units.val_mk0]
            constructor
            · rintro ⟨y, hy, rfl⟩
              exact ⟨(e.1 : F) * y, E.mul_mem e.1.2 hy, by ring⟩
            · rintro ⟨y, hy, rfl⟩
              exact ⟨(e.1 : F)⁻¹ * y, E.mul_mem (E.inv_mem e.1.2) hy, by
                have he0 : (e.1 : F) ≠ 0 := fun h ↦ e.ne_zero (Subtype.ext h)
                calc
                  (μ : F) * (e.1 : F) * ((e.1 : F)⁻¹ * y)
                      = (μ : F) * (((e.1 : F) * (e.1 : F)⁻¹) * y) := by ring
                  _ = (μ : F) * y := by rw [mul_inv_cancel₀ he0, one_mul]⟩⟩
        left_inv := fun ν ↦ by
          apply Subtype.ext
          apply Units.ext
          simp
        right_inv := fun e ↦ by
          apply Units.ext
          apply Subtype.ext
          simp }
  let S := Finset.univ.image f
  have hsum : ∑ s ∈ S, (Finset.univ.filter fun ν : Fˣ ↦ f ν = s).card = Fintype.card Fˣ := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ν
      simp [S]
    · intro s₁ _ s₂ _ hne
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hconst : ∀ s ∈ S, (Finset.univ.filter fun ν : Fˣ ↦ f ν = s).card = 7 := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨μ, _, rfl⟩
    have h := hfib μ
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hsum
  have hset : Set.range f = (S : Set (Submodule (ZMod 2) F)) := by
    ext s
    simp [S]
  have hcardS : Nat.card (Set.range f) = S.card := by
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hcardS, hsum, ← Nat.card_eq_fintype_card, Nat.card_units, natCard_eq_two_pow_finrank F]

end SubspaceCounts

/-! ### 6. Joint Non-Vacuity Witnesses on `GaloisField 2 9` -/

section NonVacuity

/-- The `ZMod 2`-dimension of `GaloisField 2 n` is `n` for every `n ≠ 0`. -/
theorem finrank_galoisField_two (n : ℕ) (hn : n ≠ 0) :
    Module.finrank (ZMod 2) (GaloisField 2 n) = n := by
  have h1 := natCard_eq_two_pow_finrank (GaloisField 2 n)
  rw [GaloisField.card 2 n hn] at h1
  exact (Nat.pow_right_injective (by decide : 1 < 2) h1).symm

/-- Joint non-vacuity of Proposition 5.2 (`prop_TI_hard_1`) on `GaloisField 2 9` with `i = 1`:
there exist primitive $\xi \in \mathbb{F}_{2^3} \subset \mathbb{F}_{2^9}$ and
$\mu, \nu \in \mathbb{F}_{2^9}^\times$ satisfying all hypotheses of Proposition 5.2. -/
theorem exists_witness_prop_TI_hard_1_galoisField_nine :
    ∃ (ξ μ ν : GaloisField 2 9),
      IsPrimitiveRoot ξ 7 ∧ μ ≠ 0 ∧ ν ≠ 0 ∧
      Algebra.trace (ZMod 2) (GaloisField 2 9) ((ξ + ξ ^ 2 ^ 1) * ((μ * ν) ^ 2 ^ 1)⁻¹) = 0 := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 9) = 9 :=
    finrank_galoisField_two 9 (by decide)
  have h3 : 3 ∣ Module.finrank (ZMod 2) (GaloisField 2 9) := by rw [hfin]; decide
  have hi : Nat.Coprime 1 (Module.finrank (ZMod 2) (GaloisField 2 9)) := Nat.coprime_one_left _
  obtain ⟨ξ, hξ, hξ0, hξ1, _⟩ := exists_mem_f8_cube_add_add_one (F := GaloisField 2 9) h3
  have hξ_prim : IsPrimitiveRoot ξ 7 := isPrimitiveRoot_seven_iff_mem_f8.mpr ⟨hξ, hξ0, hξ1⟩
  have hsum_ne : ξ + ξ ^ 2 ^ 1 ≠ 0 := add_pow_two_pow_ne_zero_of_coprime hi hξ0 hξ1
  have hker_pos : 0 < Module.finrank (ZMod 2)
      (LinearMap.ker (Algebra.trace (ZMod 2) (GaloisField 2 9))) := by
    rw [FiniteField.finrank_ker_trace (K := ZMod 2) (L := GaloisField 2 9), hfin]
    decide
  have hker_ne : LinearMap.ker (Algebra.trace (ZMod 2) (GaloisField 2 9)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨a, ha_mem, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let ν : GaloisField 2 9 := frobPow (GaloisField 2 9) (-1) ((ξ + ξ ^ 2 ^ 1) * a⁻¹)
  have hν0 : ν ≠ 0 := by
    intro h0
    have h1 := congrArg (frobPow (GaloisField 2 9) 1) h0
    rw [map_zero, frobPow_apply_neg] at h1
    exact mul_ne_zero hsum_ne (inv_ne_zero ha0) h1
  refine ⟨ξ, 1, ν, hξ_prim, one_ne_zero, hν0, ?_⟩
  have hνsq : ν ^ 2 ^ 1 = (ξ + ξ ^ 2 ^ 1) * a⁻¹ := by
    rw [← frobPow_natCast 1 ν]
    exact frobPow_apply_neg 1 ((ξ + ξ ^ 2 ^ 1) * a⁻¹)
  rw [one_mul, hνsq, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hsum_ne, one_mul]
  exact ha_mem

/-- Joint non-vacuity of Proposition 5.3 (`prop_TI_hard_2`) on `GaloisField 2 9` with `i = 1`:
there exist primitive $\xi \in \mathbb{F}_{2^3} \subset \mathbb{F}_{2^9}$ and
$\mu, \nu \in \mathbb{F}_{2^9}^\times$ satisfying all hypotheses of Proposition 5.3. -/
theorem exists_witness_prop_TI_hard_2_galoisField_nine :
    ∃ (ξ μ ν : GaloisField 2 9),
      IsPrimitiveRoot ξ 7 ∧ μ ≠ 0 ∧ ν ≠ 0 ∧
      Algebra.trace (ZMod 2) (GaloisField 2 9)
        ((ξ + ξ ^ 2 ^ 1) * goldFracPow 1 μ * (ν ^ 2 ^ 1)⁻¹) = 1 := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 9) = 9 :=
    finrank_galoisField_two 9 (by decide)
  have hn : Odd (Module.finrank (ZMod 2) (GaloisField 2 9)) := by rw [hfin]; exact ⟨4, rfl⟩
  have h3 : 3 ∣ Module.finrank (ZMod 2) (GaloisField 2 9) := by rw [hfin]; decide
  have hi : Nat.Coprime 1 (Module.finrank (ZMod 2) (GaloisField 2 9)) := Nat.coprime_one_left _
  obtain ⟨ξ, hξ, hξ0, hξ1, _⟩ := exists_mem_f8_cube_add_add_one (F := GaloisField 2 9) h3
  have hξ_prim : IsPrimitiveRoot ξ 7 := isPrimitiveRoot_seven_iff_mem_f8.mpr ⟨hξ, hξ0, hξ1⟩
  have hsum_ne : ξ + ξ ^ 2 ^ 1 ≠ 0 := add_pow_two_pow_ne_zero_of_coprime hi hξ0 hξ1
  obtain ⟨a, ha_tr⟩ :=
    FiniteField.trace_surjective (K := ZMod 2) (L := GaloisField 2 9) (1 : ZMod 2)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha_tr
    exact zero_ne_one ha_tr
  let ν : GaloisField 2 9 := frobPow (GaloisField 2 9) (-1) ((ξ + ξ ^ 2 ^ 1) * a⁻¹)
  have hν0 : ν ≠ 0 := by
    intro h0
    have h1 := congrArg (frobPow (GaloisField 2 9) 1) h0
    rw [map_zero, frobPow_apply_neg] at h1
    exact mul_ne_zero hsum_ne (inv_ne_zero ha0) h1
  refine ⟨ξ, 1, ν, hξ_prim, one_ne_zero, hν0, ?_⟩
  have hfrac1 : goldFracPow 1 (1 : GaloisField 2 9) = 1 := by
    rw [goldFracPow_def, goldInvPow_one hn 1, mul_one]
  have hνsq : ν ^ 2 ^ 1 = (ξ + ξ ^ 2 ^ 1) * a⁻¹ := by
    rw [← frobPow_natCast 1 ν]
    exact frobPow_apply_neg 1 ((ξ + ξ ^ 2 ^ 1) * a⁻¹)
  rw [hfrac1, mul_one, hνsq, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hsum_ne, one_mul]
  exact ha_tr

end NonVacuity

end Papers.arxiv_2110_15582
