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
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Papers.arxiv_2103_10687.DobbertinAPN
import Papers.arxiv_2103_10687.SpecialEquation

/-!
# Theorem 3.2, Remark 3.3, and Corollaries 3.4–3.5 for arXiv:2103.10687

This module formalizes the main differential uniformity construction and its corollaries from
Section 3 of Yan-Ping Wang, WeiGuo Zhang, and Zhengbang Zha, *"Low differentially uniform
permutations from Dobbertin APN function over $\mathbb{F}_{2^n}$"* (`arXiv:2103.10687`).

## Main results

- `dobbertinModified_bijective_iff`, `dobbertinModified_bijective`: exact bijectivity
  characterization `Function.Bijective f ↔ Odd k ∧ Function.Bijective g` (Theorem 3.2 and
  Remark 3.3).
- `diffUniformity_le_dobbertinModified`, `diffUniformity_dobbertinModified_le_max`,
  `diffUniformity_dobbertinModified_eq_of_four_le`: sharp differential uniformity bounds
  `δ_g ≤ δ_f ≤ max δ_g 4` for all `k ≥ 1` and all `g : K → K`.
- `theorem_cons_apn`, `theorem_cons_four`, `theorem_cons_six`: Theorem 3.2,
  together with `theorem_cons_apn_exact_four_counterexample` showing that APN `g` can yield
  `δ_f = 2` (specifically `g(x) = x^3`).
- `remark_even_not_bijective`, `remark_not_bijective_of_not_bijective`: Remark 3.3.
- `corollary_power_apn_or_four`, `corollary_power_four`, `corollary_power_six`: Corollary 3.4,
  together with `corollary_power_m_zero_counterexample`.
- `pow_three_isAPN`, `pow_two_pow_half_succ_sub_one_isAPN`, `pow_two_pow_pred_sub_one_isAPN`:
  unconditional proofs of the three APN power families `x^(2^m - 1)` from Blondeau–Canteaut–Charpin
  (2011) used in Corollary 3.5.
- `corollary_diff4_k_sub_one`, `corollary_diff4_half_succ`, `corollary_diff4_two`: Corollary
  3.5, together with `corollary_diff4_k_one_counterexample`.
-/

public section

namespace Papers.arxiv_2103_10687

/-! ### Auxiliary Arithmetical and Subfield Lemmas -/

private lemma eq_of_sq_eq_charTwo' {F : Type*} [Field F] [CharP F 2] {a b : F}
    (h : a ^ 2 = b ^ 2) : a = b := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hsq : (a + b) ^ 2 = 0 := by
    calc
      (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h2, zero_mul, add_zero]
      _ = b ^ 2 + b ^ 2 := by rw [h]
      _ = 0 := add_self_eq_zero_charTwo _
  exact eq_of_add_eq_zero_charTwo (eq_zero_of_pow_eq_zero hsq)

private lemma ncard_le_two_of_quad_eq' {F : Type*} [Field F] [Finite F] [CharP F 2]
    {S : Set F} (h : ∀ x ∈ S, ∀ y ∈ S, x ^ 2 + x = y ^ 2 + y) :
    Set.ncard S ≤ 2 := by
  by_cases hne : S.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    have hsub : S ⊆ ({x₀, x₀ + 1} : Set F) := by
      intro x hx
      have heq := h x hx x₀ hx₀
      have h20 : (2 : F) = 0 := CharP.cast_eq_zero F 2
      have hfac : (x + x₀) * (x + x₀ + 1) = 0 := by
        linear_combination heq + (x * x₀ + x₀ ^ 2 + x₀) * h20
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl (eq_of_add_eq_zero_charTwo h0)
      · exact Or.inr (eq_of_add_eq_zero_charTwo (by linear_combination h1))
    calc
      Set.ncard S ≤ Set.ncard ({x₀, x₀ + 1} : Set F) := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    exact Nat.zero_le 2

private lemma coprime_three_two_pow_sub_one_of_odd {k : ℕ} (hk : Odd k) :
    Nat.Coprime 3 (2 ^ k - 1) := by
  rcases hk with ⟨m, rfl⟩
  have hmod : 2 ^ (2 * m + 1) % 3 = 2 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      have : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]; ring
      rw [this, Nat.mul_mod, ih]
  have hpos : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_two_pow
  have hsub : (2 ^ (2 * m + 1) - 1) % 3 = 1 := by omega
  rw [Nat.Coprime, Nat.gcd_rec, hsub]
  norm_num

private lemma gcd_two_pow_sub_one_aux :
    ∀ n a b : ℕ, a + b = n → Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ Nat.gcd a b - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hab
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hb : b = 0
      · subst hb; simp
      · have hstep : ∀ x y : ℕ, 0 < y → y ≤ x → x + y = n →
            Nat.gcd (2 ^ x - 1) (2 ^ y - 1) = 2 ^ Nat.gcd x y - 1 := by
          intro x y hy hle hxy
          have hde : 2 ^ x - 1 = 2 ^ y * (2 ^ (x - y) - 1) + (2 ^ y - 1) := by
            have h1 : 1 ≤ 2 ^ (x - y) := Nat.one_le_two_pow
            have h2 : 1 ≤ 2 ^ y := Nat.one_le_two_pow
            have hmul : 2 ^ y * 2 ^ (x - y) = 2 ^ x := by
              rw [← pow_add, Nat.add_sub_cancel' hle]
            zify [h1, h2, Nat.one_le_two_pow (n := x)]
            have hmulz : ((2 : ℤ) ^ y) * ((2 : ℤ) ^ (x - y)) = (2 : ℤ) ^ x := by
              exact_mod_cast hmul
            linarith
          have hcop : Nat.Coprime (2 ^ y) (2 ^ y - 1) := by
            have h2 : 1 ≤ 2 ^ y := Nat.one_le_two_pow
            conv_lhs => rw [← Nat.sub_add_cancel h2]
            exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
          have hgcd_eq : Nat.gcd (2 ^ x - 1) (2 ^ y - 1) =
              Nat.gcd (2 ^ (x - y) - 1) (2 ^ y - 1) := by
            rw [hde, Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_comm, hcop.gcd_mul_left_cancel]
          rw [hgcd_eq, ih ((x - y) + y) (by omega) (x - y) y rfl, Nat.gcd_sub_self_left hle]
        by_cases hle : b ≤ a
        · exact hstep a b (by omega) hle hab
        · rw [Nat.gcd_comm, hstep b a (by omega) (by omega) (by omega), Nat.gcd_comm]

/-- If `k` and `m` are coprime, then `2^m - 1` and `2^k - 1` are coprime. -/
theorem coprime_two_pow_sub_one_of_coprime {k m : ℕ} (h : Nat.Coprime k m) :
    Nat.Coprime (2 ^ m - 1) (2 ^ k - 1) := by
  rw [Nat.Coprime, gcd_two_pow_sub_one_aux (m + k) m k rfl, Nat.gcd_comm, h.gcd_eq_one]
  norm_num

/-- No element `x ∈ L \ K` satisfies `(x + a)^d + x^d = b` with `a ∈ K*` and `b ∈ K`
(covering both `b ≠ 0` via Lemma 3.1 and `b = 0` directly for all `k ≥ 1`). -/
theorem dobbertin_deriv_notMem_subfield {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] [CharP L 2] {k : ℕ} (hk : 1 ≤ k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    {a₀ : K} (ha₀ : a₀ ≠ 0) (b₀ : K) {x : L} (hx : x ∉ Set.range (algebraMap K L)) :
    (x + algebraMap K L a₀) ^ dobbertinExp k + x ^ dobbertinExp k ≠ algebraMap K L b₀ := by
  intro heq
  set a : L := algebraMap K L a₀
  have ha : a ≠ 0 := by
    intro h0; exact ha₀ ((algebraMap K L).injective (h0.trans (map_zero _).symm))
  set y : L := x / a
  have hyK : y ∉ Set.range (algebraMap K L) := by
    intro hy
    rcases hy with ⟨y₀, hy₀⟩
    exact hx ⟨y₀ * a₀, by rw [map_mul, hy₀, div_mul_cancel₀ x ha]⟩
  have hxa : x = a * y := (mul_div_cancel₀ x ha).symm
  have had_ne : a ^ dobbertinExp k ≠ 0 := pow_ne_zero _ ha
  have had_eq : a ^ dobbertinExp k = algebraMap K L (a₀ ^ 3) :=
    pow_dobbertinExp_eq_cube_of_mem hk hcardK a₀
  have hy_eq : (y + 1) ^ dobbertinExp k + y ^ dobbertinExp k = algebraMap K L (b₀ / a₀ ^ 3) := by
    apply mul_left_cancel₀ had_ne
    calc
      a ^ dobbertinExp k * ((y + 1) ^ dobbertinExp k + y ^ dobbertinExp k)
          = (a * (y + 1)) ^ dobbertinExp k + (a * y) ^ dobbertinExp k := by
            rw [mul_add, ← mul_pow, ← mul_pow]
      _ = (x + a) ^ dobbertinExp k + x ^ dobbertinExp k := by rw [mul_add, mul_one, ← hxa]
      _ = algebraMap K L b₀ := heq
      _ = algebraMap K L (a₀ ^ 3 * (b₀ / a₀ ^ 3)) := by
            rw [mul_div_cancel₀ _ (pow_ne_zero 3 ha₀)]
      _ = a ^ dobbertinExp k * algebraMap K L (b₀ / a₀ ^ 3) := by rw [map_mul, had_eq]
  by_cases hb₀ : b₀ = 0
  · subst hb₀
    rw [zero_div, map_zero] at hy_eq
    have hy0 : y ≠ 0 := fun h0 ↦ hyK ⟨0, by rw [map_zero, h0]⟩
    have hy1 : y ≠ 1 := fun h1 ↦ hyK ⟨1, by rw [map_one, h1]⟩
    have hyd : (y + 1) ^ dobbertinExp k = y ^ dobbertinExp k := eq_of_add_eq_zero_charTwo hy_eq
    set t : L := (y + 1) / y
    have htd : t ^ dobbertinExp k = 1 := by
      rw [div_pow, hyd, div_self (pow_ne_zero _ hy0)]
    -- Arithmetic identity: d * (2^k - 1) + 2 * 2^k = 2^(5k) + 1.
    have hexp : dobbertinExp k * (2 ^ k - 1) + 2 * 2 ^ k = 2 ^ (5 * k) + 1 := by
      have hq : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hd1 := dobbertinExp_add_one k
      have hq2 : 2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [mul_comm, pow_mul]
      have hq3 : 2 ^ (3 * k) = (2 ^ k) ^ 3 := by rw [mul_comm, pow_mul]
      have hq4 : 2 ^ (4 * k) = (2 ^ k) ^ 4 := by rw [mul_comm, pow_mul]
      have hq5 : 2 ^ (5 * k) = (2 ^ k) ^ 5 := by rw [mul_comm, pow_mul]
      zify [hq]
      have hd1z : ((dobbertinExp k : ℤ) + 1) =
          ((2 ^ k : ℕ) : ℤ) ^ 4 + ((2 ^ k : ℕ) : ℤ) ^ 3 +
          ((2 ^ k : ℕ) : ℤ) ^ 2 + ((2 ^ k : ℕ) : ℤ) := by
        have := congrArg (Nat.cast (R := ℤ)) hd1
        push_cast [hq2, hq3, hq4] at this
        exact this
      have hq5z : ((2 ^ (5 * k) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) ^ 5 := by
        exact_mod_cast hq5
      nlinarith
    have ht_sq : (t ^ (2 ^ k)) ^ 2 = t ^ 2 := by
      calc
        (t ^ (2 ^ k)) ^ 2 = t ^ (2 * 2 ^ k) := by rw [← pow_mul, mul_comm]
        _ = (t ^ dobbertinExp k) ^ (2 ^ k - 1) * t ^ (2 * 2 ^ k) := by
            rw [htd, one_pow, one_mul]
        _ = t ^ (dobbertinExp k * (2 ^ k - 1) + 2 * 2 ^ k) := by rw [← pow_mul, ← pow_add]
        _ = t ^ (2 ^ (5 * k) + 1) := by rw [hexp]
        _ = t ^ (2 ^ (5 * k)) * t := pow_succ t _
        _ = t * t := by rw [← hcardL, FiniteField.pow_card]
        _ = t ^ 2 := (sq t).symm
    have ht_pow : t ^ (2 ^ k) = t := eq_of_sq_eq_charTwo' ht_sq
    rcases (mem_range_algebraMap_iff_pow_eq hcardK t).mpr ht_pow with ⟨t₀, ht₀⟩
    have hy_inv : t + 1 = y⁻¹ := by
      have ht_eq : t = 1 + y⁻¹ := by
        rw [show t = (y + 1) / y from rfl, add_div, div_self hy0, one_div]
      rw [ht_eq, add_comm (1 : L), add_assoc, add_self_eq_zero_charTwo, add_zero]
    exact hyK ⟨(t₀ + 1)⁻¹, by rw [map_inv₀, map_add, map_one, ht₀, hy_inv, inv_inv]⟩
  · exact dobbertin_special_eq_no_solution hcardK hcardL
      (div_ne_zero hb₀ (pow_ne_zero 3 ha₀)) hyK hy_eq

/-- For every `k ≥ 1`, `x ^ dobbertinExp k` lies in the subfield `K` if and only if `x` does. -/
theorem pow_dobbertinExp_mem_range_iff {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] [CharP L 2] {k : ℕ} (hk : 1 ≤ k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k)) (x : L) :
    x ^ dobbertinExp k ∈ Set.range (algebraMap K L) ↔ x ∈ Set.range (algebraMap K L) := by
  constructor
  · intro hxd
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨0, map_zero _⟩
    · have hxd_pow : (x ^ dobbertinExp k) ^ (2 ^ k) = x ^ dobbertinExp k :=
        (mem_range_algebraMap_iff_pow_eq hcardK _).mp hxd
      -- (d + 2) * (2^k - 1) = 2^(5k) - 1.
      have hexp : (dobbertinExp k + 2) * (2 ^ k - 1) = 2 ^ (5 * k) - 1 := by
        have hq : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hd2 := dobbertinExp_add_two k
        have hq2 : 2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [mul_comm, pow_mul]
        have hq3 : 2 ^ (3 * k) = (2 ^ k) ^ 3 := by rw [mul_comm, pow_mul]
        have hq4 : 2 ^ (4 * k) = (2 ^ k) ^ 4 := by rw [mul_comm, pow_mul]
        have hq5 : 2 ^ (5 * k) = (2 ^ k) ^ 5 := by rw [mul_comm, pow_mul]
        zify [hq, Nat.one_le_two_pow (n := 5 * k)]
        have hd2z : ((dobbertinExp k : ℤ) + 2) =
            ((2 ^ k : ℕ) : ℤ) ^ 4 + ((2 ^ k : ℕ) : ℤ) ^ 3 +
            ((2 ^ k : ℕ) : ℤ) ^ 2 + ((2 ^ k : ℕ) : ℤ) + 1 := by
          have := congrArg (Nat.cast (R := ℤ)) hd2
          push_cast [hq2, hq3, hq4] at this
          exact this
        have hq5z : ((2 ^ (5 * k) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) ^ 5 := by
          exact_mod_cast hq5
        nlinarith
      have hnorm_pow : (x ^ (dobbertinExp k + 2)) ^ (2 ^ k) = x ^ (dobbertinExp k + 2) := by
        have h1 : (x ^ (dobbertinExp k + 2)) ^ (2 ^ k - 1) = 1 := by
          rw [← pow_mul, hexp, ← hcardL]
          exact FiniteField.pow_card_sub_one_eq_one x hx0
        have hq : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        calc
          (x ^ (dobbertinExp k + 2)) ^ (2 ^ k)
              = (x ^ (dobbertinExp k + 2)) ^ (2 ^ k - 1 + 1) := by rw [Nat.sub_add_cancel hq]
          _ = (x ^ (dobbertinExp k + 2)) ^ (2 ^ k - 1) * x ^ (dobbertinExp k + 2) := pow_succ _ _
          _ = x ^ (dobbertinExp k + 2) := by rw [h1, one_mul]
      rw [pow_add, mul_pow, hxd_pow] at hnorm_pow
      have hsq : (x ^ (2 ^ k)) ^ 2 = x ^ 2 := by
        have h2 := mul_left_cancel₀ (pow_ne_zero (dobbertinExp k) hx0) hnorm_pow
        rwa [← pow_mul, mul_comm 2, pow_mul] at h2
      exact (mem_range_algebraMap_iff_pow_eq hcardK x).mpr (eq_of_sq_eq_charTwo' hsq)
  · rintro ⟨y, rfl⟩
    exact ⟨y ^ 3, (pow_dobbertinExp_eq_cube_of_mem hk hcardK y).symm⟩

/-! ### Bijectivity of the Subfield-Modified Dobbertin Construction -/

/-- Exact bijectivity characterization of `dobbertinModified K L k g`: it is a permutation of
`L ≃ 𝔽_{2^{5k}}` if and only if `k` is odd and `g` is a permutation of `K ≃ 𝔽_{2^k}`
(Theorem 3.2 and Remark 3.3). -/
theorem dobbertinModified_bijective_iff {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] [CharP L 2] {k : ℕ} (hk : 1 ≤ k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    (g : K → K) :
    Function.Bijective (dobbertinModified K L k g) ↔ Odd k ∧ Function.Bijective g := by
  set f := dobbertinModified K L k g
  constructor
  · intro hbij
    have hg_bij : Function.Bijective g := by
      rw [← Finite.injective_iff_bijective]
      intro y₁ y₂ hy
      have hf_eq : f (algebraMap K L y₁) = f (algebraMap K L y₂) := by
        dsimp only [f]
        rw [dobbertinModified_algebraMap hk hcardK, dobbertinModified_algebraMap hk hcardK, hy]
      exact (algebraMap K L).injective (hbij.injective hf_eq)
    have hk_odd : Odd k := by
      by_contra hnot
      have hk_even : Even k := Nat.not_odd_iff_even.mp hnot
      -- Since k is even, 3 ∣ 2^k - 1, so there is a nontrivial cube root of unity ω ∈ K*.
      have h3_dvd_k : 3 ∣ 2 ^ k - 1 := by
        rcases hk_even with ⟨m, rfl⟩
        have hmod : ∀ t : ℕ, 2 ^ (2 * t) % 3 = 1 := by
          intro t
          induction t with
          | zero => norm_num
          | succ t ih =>
            have : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by
              rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add]; ring
            rw [this, Nat.mul_mod, ih]
        have hm := hmod m
        rw [show m + m = 2 * m by omega]
        have hpos : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
        omega
      rcases IsCyclic.exists_generator (α := Kˣ) with ⟨u, hu⟩
      have hcardU : Nat.card Kˣ = 2 ^ k - 1 := by
        classical
        rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardK]
      have hord : orderOf u = 2 ^ k - 1 := by
        rw [← hcardU, orderOf_eq_card_of_forall_mem_zpowers hu]
      set q := (2 ^ k - 1) / 3
      have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by
        have : 4 ≤ 2 ^ k := by
          rcases hk_even with ⟨m, rfl⟩
          have hm : 1 ≤ m := by omega
          calc
            4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (m + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega) h3_dvd_k) (by norm_num)
      have hq_lt : q < orderOf u := by
        rw [hord]
        exact Nat.div_lt_self (by
          have : 3 ≤ 2 ^ k - 1 := Nat.le_of_dvd (by
            have : 2 ≤ 2 ^ k := by
              calc
                2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
            omega) h3_dvd_k
          omega) (by norm_num)
      set ω₀ : K := ((u ^ q : Kˣ) : K)
      have hω₀_ne1 : ω₀ ≠ 1 := fun h1 ↦
        pow_ne_one_of_lt_orderOf hq_pos.ne' hq_lt (Units.ext h1)
      have hω₀_ne0 : ω₀ ≠ 0 := Units.ne_zero _
      have hω₀_cube : ω₀ ^ 3 = 1 := by
        rw [show ω₀ ^ 3 = (((u ^ q) ^ 3 : Kˣ) : K) by simp [ω₀], ← pow_mul,
          Nat.div_mul_cancel h3_dvd_k, ← hord, pow_orderOf_eq_one, Units.val_one]
      -- Pick any x ∈ L \ K; then ω * x ∈ L \ K, ω * x ≠ x, and f(ω * x) = f(x).
      have hex_notK : ∃ x : L, x ∉ Set.range (algebraMap K L) := by
        by_contra hall
        push Not at hall
        have hsurj : Function.Surjective (algebraMap K L) := hall
        have hcard_eq : Fintype.card K = Fintype.card L :=
          Fintype.card_of_bijective ⟨(algebraMap K L).injective, hsurj⟩
        rw [hcardK, hcardL] at hcard_eq
        have hlt : 2 ^ k < 2 ^ (5 * k) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      rcases hex_notK with ⟨x, hx⟩
      have hx0 : x ≠ 0 := fun h0 ↦ hx ⟨0, by rw [map_zero, h0]⟩
      set ω : L := algebraMap K L ω₀
      have hωx_notK : ω * x ∉ Set.range (algebraMap K L) := by
        rintro ⟨y, hy⟩
        exact hx ⟨ω₀⁻¹ * y, by rw [map_mul, map_inv₀, hy, inv_mul_cancel_left₀ (by
          intro h0; exact hω₀_ne0 ((algebraMap K L).injective (h0.trans (map_zero _).symm)))]⟩
      have hωx_ne : ω * x ≠ x := by
        intro h
        have hω1 : ω = 1 := mul_right_cancel₀ hx0 (by simpa using h)
        exact hω₀_ne1 ((algebraMap K L).injective (hω1.trans (map_one _).symm))
      have hf_eq : f (ω * x) = f x := by
        dsimp only [f]
        rw [dobbertinModified_of_notMem hcardK hcardL g hωx_notK,
          dobbertinModified_of_notMem hcardK hcardL g hx, mul_pow,
          pow_dobbertinExp_eq_cube_of_mem hk hcardK ω₀, hω₀_cube, map_one, one_mul]
      exact hωx_ne (hbij.injective hf_eq)
    exact ⟨hk_odd, hg_bij⟩
  · rintro ⟨hk_odd, hg_bij⟩
    rw [← Finite.injective_iff_bijective]
    have hd_bij : Function.Bijective (fun x : L ↦ x ^ dobbertinExp k) :=
      (dobbertin_bijective_iff hk hcardL).mpr hk_odd
    intro x₁ x₂ hfx
    dsimp only [f] at hfx
    by_cases hx₁ : x₁ ∈ Set.range (algebraMap K L)
    · rcases hx₁ with ⟨y₁, rfl⟩
      by_cases hx₂ : x₂ ∈ Set.range (algebraMap K L)
      · rcases hx₂ with ⟨y₂, rfl⟩
        rw [dobbertinModified_algebraMap hk hcardK, dobbertinModified_algebraMap hk hcardK] at hfx
        exact congrArg (algebraMap K L) (hg_bij.injective ((algebraMap K L).injective hfx))
      · rw [dobbertinModified_algebraMap hk hcardK,
          dobbertinModified_of_notMem hcardK hcardL g hx₂] at hfx
        have hmem : x₂ ^ dobbertinExp k ∈ Set.range (algebraMap K L) := ⟨g y₁, hfx⟩
        exact (hx₂ ((pow_dobbertinExp_mem_range_iff hk hcardK hcardL x₂).mp hmem)).elim
    · by_cases hx₂ : x₂ ∈ Set.range (algebraMap K L)
      · rcases hx₂ with ⟨y₂, rfl⟩
        rw [dobbertinModified_of_notMem hcardK hcardL g hx₁,
          dobbertinModified_algebraMap hk hcardK] at hfx
        have hmem : x₁ ^ dobbertinExp k ∈ Set.range (algebraMap K L) := ⟨g y₂, hfx.symm⟩
        exact (hx₁ ((pow_dobbertinExp_mem_range_iff hk hcardK hcardL x₁).mp hmem)).elim
      · rw [dobbertinModified_of_notMem hcardK hcardL g hx₁,
          dobbertinModified_of_notMem hcardK hcardL g hx₂] at hfx
        exact hd_bij.injective hfx

/-- Permutation property in Theorem 3.2: if `k` is odd and `g` is a permutation of `K ≃ 𝔽_{2^k}`,
then `dobbertinModified K L k g` is a permutation of `L ≃ 𝔽_{2^{5k}}`. -/
theorem dobbertinModified_bijective {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] [CharP L 2] {k : ℕ} (hk : Odd k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    {g : K → K} (hg : Function.Bijective g) :
    Function.Bijective (dobbertinModified K L k g) :=
  (dobbertinModified_bijective_iff hk.pos hcardK hcardL g).mpr ⟨hk, hg⟩

/-! ### Differential Uniformity Bounds (Theorem 3.2 and Remark 3.3) -/

/-- Case I of Theorem 3.2: for `a ∈ K*` and `b ∈ K`, the differential count of
`dobbertinModified K L k g` at `(a, b)` equals the differential count of `g` at `(a, b)`. -/
theorem diffCount_dobbertinModified_of_mem_of_mem {K L : Type*} [Field K] [Fintype K]
    [Field L] [Fintype L] [Algebra K L] [CharP L 2] {k : ℕ} (hk : 1 ≤ k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    (g : K → K) {a₀ : K} (ha₀ : a₀ ≠ 0) (b₀ : K) :
    diffCount (dobbertinModified K L k g) (algebraMap K L a₀) (algebraMap K L b₀) =
      diffCount g a₀ b₀ := by
  rw [diffCount_eq_ncard, diffCount_eq_ncard]
  have hset : {x : L | dobbertinModified K L k g (x + algebraMap K L a₀) +
        dobbertinModified K L k g x = algebraMap K L b₀} =
      algebraMap K L '' {y : K | g (y + a₀) + g y = b₀} := by
    ext x
    constructor
    · intro hx
      change dobbertinModified K L k g (x + algebraMap K L a₀) +
        dobbertinModified K L k g x = algebraMap K L b₀ at hx
      by_cases hxK : x ∈ Set.range (algebraMap K L)
      · rcases hxK with ⟨y, rfl⟩
        rw [← map_add, dobbertinModified_algebraMap hk hcardK,
          dobbertinModified_algebraMap hk hcardK, ← map_add] at hx
        exact ⟨y, (algebraMap K L).injective hx, rfl⟩
      · have hxa : x + algebraMap K L a₀ ∉ Set.range (algebraMap K L) := by
          rintro ⟨z, hz⟩
          exact hxK ⟨z + a₀, by rw [map_add, hz, add_assoc, add_self_eq_zero_charTwo, add_zero]⟩
        rw [dobbertinModified_of_notMem hcardK hcardL g hxa,
          dobbertinModified_of_notMem hcardK hcardL g hxK] at hx
        exact (dobbertin_deriv_notMem_subfield hk hcardK hcardL ha₀ b₀ hxK hx).elim
    · rintro ⟨y, hy, rfl⟩
      change g (y + a₀) + g y = b₀ at hy
      change dobbertinModified K L k g (algebraMap K L y + algebraMap K L a₀) +
        dobbertinModified K L k g (algebraMap K L y) = algebraMap K L b₀
      rw [← map_add, dobbertinModified_algebraMap hk hcardK,
        dobbertinModified_algebraMap hk hcardK, ← map_add, hy]
  rw [hset, Set.ncard_image_of_injective _ (algebraMap K L).injective]

/-- Case II of Theorem 3.2: for `a ∉ K` and any `b ∈ L`, the differential count of
`dobbertinModified K L k g` at `(a, b)` is at most `4`. -/
theorem diffCount_dobbertinModified_le_four_of_notMem {K L : Type*} [Field K] [Fintype K]
    [Field L] [Fintype L] [Algebra K L] [CharP L 2] {k : ℕ} (hk : 1 ≤ k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    (g : K → K) {a : L} (ha : a ∉ Set.range (algebraMap K L)) (b : L) :
    diffCount (dobbertinModified K L k g) a b ≤ 4 := by
  set f := dobbertinModified K L k g
  set K_img := Set.range (algebraMap K L)
  set S := {x : L | f (x + a) + f x = b}
  set S_out := {x : L | x ∈ S ∧ x ∉ K_img ∧ x + a ∉ K_img}
  set S_in_out := {x : L | x ∈ S ∧ x ∉ K_img ∧ x + a ∈ K_img}
  set S_out_in := {x : L | x ∈ S ∧ x ∈ K_img ∧ x + a ∉ K_img}
  have hcov : S ⊆ S_out ∪ (S_in_out ∪ S_out_in) := by
    intro x hx
    by_cases hxK : x ∈ K_img
    · by_cases hxaK : x + a ∈ K_img
      · rcases hxK with ⟨y₁, rfl⟩
        rcases hxaK with ⟨y₂, hy₂⟩
        exfalso
        apply ha
        refine ⟨y₁ + y₂, ?_⟩
        rw [map_add, hy₂, ← add_assoc, add_self_eq_zero_charTwo, zero_add]
      · exact Or.inr (Or.inr ⟨hx, hxK, hxaK⟩)
    · by_cases hxaK : x + a ∈ K_img
      · exact Or.inr (Or.inl ⟨hx, hxK, hxaK⟩)
      · exact Or.inl ⟨hx, hxK, hxaK⟩
  -- Part 1: |S_out| ≤ 2 by Dobbertin's APN theorem.
  have h1 : Set.ncard S_out ≤ 2 := by
    have ha0 : a ≠ 0 := fun h0 ↦ ha ⟨0, by rw [map_zero, h0]⟩
    have hsub : S_out ⊆ {x : L | (x + a) ^ dobbertinExp k + x ^ dobbertinExp k = b} := by
      rintro x ⟨hx, hxK, hxaK⟩
      change f (x + a) + f x = b at hx
      dsimp only [f] at hx
      change (x + a) ^ dobbertinExp k + x ^ dobbertinExp k = b
      rw [dobbertinModified_of_notMem hcardK hcardL g hxaK,
        dobbertinModified_of_notMem hcardK hcardL g hxK] at hx
      exact hx
    have hapn := (isAPN_iff_forall_diffCount_le_two _).mp (dobbertin_isAPN hk hcardK hcardL) a ha0 b
    rw [diffCount_eq_ncard] at hapn
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hapn
  -- Part 2: |S_in_out| ≤ 1 via Lemma 3.1 (dobbertin_deriv_notMem_subfield).
  have h2 : Set.ncard S_in_out ≤ 1 := by
    rw [Set.ncard_le_one_iff (Set.toFinite _)]
    rintro x₁ x₂ ⟨hx₁, hx₁K, hxa₁K⟩ ⟨hx₂, _, hxa₂K⟩
    by_contra hne
    rcases hxa₁K with ⟨v₁, hv₁⟩
    rcases hxa₂K with ⟨v₂, hv₂⟩
    have hv_ne : v₁ + v₂ ≠ 0 := by
      intro h0
      have h2K : (2 : K) = 0 :=
        (algebraMap K L).injective (by rw [map_ofNat, map_zero]; exact CharP.cast_eq_zero L 2)
      have hv_eq : v₁ = v₂ := by linear_combination h0 - v₂ * h2K
      have hadd_eq : x₁ + a = x₂ + a := by rw [← hv₁, ← hv₂, hv_eq]
      exact hne (add_right_cancel hadd_eq)
    have hx₂_eq : x₂ = x₁ + algebraMap K L (v₁ + v₂) := by
      rw [map_add, hv₁, hv₂]
      calc
        x₂ = x₂ + (x₁ + x₁) + (a + a) := by
            rw [add_self_eq_zero_charTwo, add_self_eq_zero_charTwo, add_zero, add_zero]
        _ = x₁ + ((x₁ + a) + (x₂ + a)) := by ring
    change f (x₁ + a) + f x₁ = b at hx₁
    change f (x₂ + a) + f x₂ = b at hx₂
    dsimp only [f] at hx₁ hx₂
    rw [← hv₁, dobbertinModified_algebraMap hk hcardK,
      dobbertinModified_of_notMem hcardK hcardL g hx₁K] at hx₁
    have hx₂K : x₂ ∉ K_img := by
      rintro ⟨w, hw⟩
      exact hx₁K ⟨w + (v₁ + v₂), by
        rw [map_add, hw, hx₂_eq, add_assoc, add_self_eq_zero_charTwo, add_zero]⟩
    rw [← hv₂, dobbertinModified_algebraMap hk hcardK,
      dobbertinModified_of_notMem hcardK hcardL g hx₂K] at hx₂
    have hsum : (x₁ + algebraMap K L (v₁ + v₂)) ^ dobbertinExp k + x₁ ^ dobbertinExp k =
        algebraMap K L (g v₁ + g v₂) := by
      rw [← hx₂_eq, map_add]
      have h1' : x₁ ^ dobbertinExp k = algebraMap K L (g v₁) + b :=
        add_eq_iff_eq_add_charTwo.mp (by rw [add_comm]; exact hx₁)
      have h2' : x₂ ^ dobbertinExp k = algebraMap K L (g v₂) + b :=
        add_eq_iff_eq_add_charTwo.mp (by rw [add_comm]; exact hx₂)
      rw [h1', h2']
      calc
        algebraMap K L (g v₂) + b + (algebraMap K L (g v₁) + b)
            = algebraMap K L (g v₁) + algebraMap K L (g v₂) + (b + b) := by ring
        _ = algebraMap K L (g v₁) + algebraMap K L (g v₂) := by
            rw [add_self_eq_zero_charTwo, add_zero]
    exact dobbertin_deriv_notMem_subfield hk hcardK hcardL hv_ne (g v₁ + g v₂) hx₁K hsum
  -- Part 3: |S_out_in| ≤ 1 by translation x ↦ x + a sending S_out_in into S_in_out.
  have h3 : Set.ncard S_out_in ≤ 1 := by
    have hsub : (fun x : L ↦ x + a) '' S_out_in ⊆ S_in_out := by
      rintro _ ⟨x, ⟨hx, hxK, hxaK⟩, rfl⟩
      refine ⟨?_, hxaK, ?_⟩
      · change f (x + a + a) + f (x + a) = b
        rw [add_assoc, add_self_eq_zero_charTwo, add_zero, add_comm]
        exact hx
      · rw [add_assoc, add_self_eq_zero_charTwo, add_zero]
        exact hxK
    have hinj : Function.Injective (fun x : L ↦ x + a) := add_left_injective a
    calc
      Set.ncard S_out_in = Set.ncard ((fun x : L ↦ x + a) '' S_out_in) :=
        (Set.ncard_image_of_injective _ hinj).symm
      _ ≤ Set.ncard S_in_out := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 1 := h2
  rw [diffCount_eq_ncard]
  calc
    Set.ncard S ≤ Set.ncard (S_out ∪ (S_in_out ∪ S_out_in)) :=
      Set.ncard_le_ncard hcov (Set.toFinite _)
    _ ≤ Set.ncard S_out + Set.ncard (S_in_out ∪ S_out_in) := Set.ncard_union_le _ _
    _ ≤ Set.ncard S_out + (Set.ncard S_in_out + Set.ncard S_out_in) :=
      Nat.add_le_add_left (Set.ncard_union_le _ _) _
    _ ≤ 2 + (1 + 1) := by omega

/-- Lower bound: for all `k ≥ 1` and all `g : K → K`, `δ_g ≤ δ_f`. -/
theorem diffUniformity_le_dobbertinModified {K L : Type*} [Field K] [Fintype K]
    [Field L] [Fintype L] [Algebra K L] [CharP L 2] {k : ℕ} (hk : 1 ≤ k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k)) (g : K → K) :
    diffUniformity g ≤ diffUniformity (dobbertinModified K L k g) := by
  rcases exists_diffCount_eq_diffUniformity g with ⟨a₀, ha₀, b₀, hcount⟩
  have ha : algebraMap K L a₀ ≠ 0 := fun h0 ↦
    ha₀ ((algebraMap K L).injective (h0.trans (map_zero _).symm))
  rw [← hcount, ← diffCount_dobbertinModified_of_mem_of_mem hk hcardK hcardL g ha₀ b₀]
  exact diffCount_le_diffUniformity _ ha (algebraMap K L b₀)

/-- Upper bound: for all `k ≥ 1` and all `g : K → K`, `δ_f ≤ max δ_g 4`. -/
theorem diffUniformity_dobbertinModified_le_max {K L : Type*} [Field K] [Fintype K]
    [Field L] [Fintype L] [Algebra K L] [CharP L 2] {k : ℕ} (hk : 1 ≤ k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k)) (g : K → K) :
    diffUniformity (dobbertinModified K L k g) ≤ max (diffUniformity g) 4 := by
  rw [diffUniformity_le_iff]
  intro a ha b
  by_cases haK : a ∈ Set.range (algebraMap K L)
  · rcases haK with ⟨a₀, rfl⟩
    have ha₀ : a₀ ≠ 0 := fun h0 ↦ ha (by rw [h0, map_zero])
    by_cases hbK : b ∈ Set.range (algebraMap K L)
    · rcases hbK with ⟨b₀, rfl⟩
      rw [diffCount_dobbertinModified_of_mem_of_mem hk hcardK hcardL g ha₀ b₀]
      exact (diffCount_le_diffUniformity g ha₀ b₀).trans (le_max_left _ _)
    · -- When a ∈ K* and b ∉ K, no x ∈ K solves f(x + a) + f(x) = b, so solutions lie in L \ K.
      rw [diffCount_eq_ncard]
      have hsub : {x : L | dobbertinModified K L k g (x + algebraMap K L a₀) +
            dobbertinModified K L k g x = b} ⊆
          {x : L | (x + algebraMap K L a₀) ^ dobbertinExp k + x ^ dobbertinExp k = b} := by
        intro x hx
        change dobbertinModified K L k g (x + algebraMap K L a₀) +
          dobbertinModified K L k g x = b at hx
        change (x + algebraMap K L a₀) ^ dobbertinExp k + x ^ dobbertinExp k = b
        by_cases hxK : x ∈ Set.range (algebraMap K L)
        · rcases hxK with ⟨y, rfl⟩
          rw [← map_add, dobbertinModified_algebraMap hk hcardK,
            dobbertinModified_algebraMap hk hcardK, ← map_add] at hx
          exact (hbK ⟨g (y + a₀) + g y, hx⟩).elim
        · have hxaK : x + algebraMap K L a₀ ∉ Set.range (algebraMap K L) := by
            rintro ⟨z, hz⟩
            exact hxK ⟨z + a₀, by rw [map_add, hz, add_assoc, add_self_eq_zero_charTwo, add_zero]⟩
          rw [dobbertinModified_of_notMem hcardK hcardL g hxaK,
            dobbertinModified_of_notMem hcardK hcardL g hxK] at hx
          exact hx
      have hapn := (isAPN_iff_forall_diffCount_le_two _).mp (dobbertin_isAPN hk hcardK hcardL)
        (algebraMap K L a₀) ha b
      rw [diffCount_eq_ncard] at hapn
      have hle2 : Set.ncard {x : L | dobbertinModified K L k g (x + algebraMap K L a₀) +
          dobbertinModified K L k g x = b} ≤ 2 :=
        (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hapn
      exact hle2.trans (by omega)
  · exact (diffCount_dobbertinModified_le_four_of_notMem hk hcardK hcardL g haK b).trans
      (le_max_right _ _)

/-- Exact equality `δ_f = δ_g` whenever `δ_g ≥ 4` (for all `k ≥ 1` and all `g : K → K`). -/
theorem diffUniformity_dobbertinModified_eq_of_four_le {K L : Type*} [Field K] [Fintype K]
    [Field L] [Fintype L] [Algebra K L] [CharP L 2] {k : ℕ} (hk : 1 ≤ k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    {g : K → K} (h4 : 4 ≤ diffUniformity g) :
    diffUniformity (dobbertinModified K L k g) = diffUniformity g := by
  apply le_antisymm
  · exact (diffUniformity_dobbertinModified_le_max hk hcardK hcardL g).trans (max_le le_rfl h4)
  · exact diffUniformity_le_dobbertinModified hk hcardK hcardL g

/-- **Theorem 3.2(i), APN case**: If `k` is odd and `g` is an APN permutation
over `K ≃ 𝔽_{2^k}`, then `f = dobbertinModified K L k g` is a permutation over `L ≃ 𝔽_{2^{5k}}`
with differential uniformity at most `4`. -/
theorem theorem_cons_apn {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] [CharP L 2] {k : ℕ} (hk : Odd k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    {g : K → K} (hg_bij : Function.Bijective g) (hg_apn : IsAPN g) :
    Function.Bijective (dobbertinModified K L k g) ∧
      diffUniformity (dobbertinModified K L k g) ≤ 4 := by
  refine ⟨dobbertinModified_bijective hk hcardK hcardL hg_bij, ?_⟩
  have hle := diffUniformity_dobbertinModified_le_max hk.pos hcardK hcardL g
  have hapn : diffUniformity g = 2 := (isAPN_iff g).mp hg_apn
  rw [hapn] at hle
  exact hle.trans (by norm_num)

/-- **Theorem 3.2(i), 4-uniform case**: If `k` is odd and `g` is a
differentially `4`-uniform permutation over `K ≃ 𝔽_{2^k}`, then `f = dobbertinModified K L k g` is
a differentially `4`-uniform permutation over `L ≃ 𝔽_{2^{5k}}`. -/
theorem theorem_cons_four {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] [CharP L 2] {k : ℕ} (hk : Odd k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    {g : K → K} (hg_bij : Function.Bijective g) (hg4 : diffUniformity g = 4) :
    Function.Bijective (dobbertinModified K L k g) ∧
      diffUniformity (dobbertinModified K L k g) = 4 :=
  ⟨dobbertinModified_bijective hk hcardK hcardL hg_bij,
    (diffUniformity_dobbertinModified_eq_of_four_le hk.pos hcardK hcardL (le_of_eq hg4.symm)).trans
      hg4⟩

/-- **Theorem 3.2(ii)**: If `k` is odd and `g` is a differentially `6`-uniform
permutation over `K ≃ 𝔽_{2^k}`, then `f = dobbertinModified K L k g` is a differentially
`6`-uniform permutation over `L ≃ 𝔽_{2^{5k}}`. -/
theorem theorem_cons_six {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] [CharP L 2] {k : ℕ} (hk : Odd k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    {g : K → K} (hg_bij : Function.Bijective g) (hg6 : diffUniformity g = 6) :
    Function.Bijective (dobbertinModified K L k g) ∧
      diffUniformity (dobbertinModified K L k g) = 6 :=
  ⟨dobbertinModified_bijective hk hcardK hcardL hg_bij,
    (diffUniformity_dobbertinModified_eq_of_four_le hk.pos hcardK hcardL (by omega)).trans hg6⟩

/-- **Remark 3.3 (even `k`)**: If `k ≥ 2` is even, then `dobbertinModified K L k g` is never a
permutation of `L ≃ 𝔽_{2^{5k}}`, while the differential uniformity bounds (`δ_f ≤ 4` for APN `g`,
and `δ_f = δ_g` whenever `δ_g ≥ 4`) continue to hold. -/
theorem remark_even_not_bijective {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] [CharP L 2] {k : ℕ} (hk : 1 ≤ k) (heven : Even k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k)) (g : K → K) :
    ¬ Function.Bijective (dobbertinModified K L k g) ∧
      diffUniformity (dobbertinModified K L k g) ≤ max (diffUniformity g) 4 ∧
      (4 ≤ diffUniformity g → diffUniformity (dobbertinModified K L k g) = diffUniformity g) := by
  refine ⟨fun hbij ↦ ?_, diffUniformity_dobbertinModified_le_max hk hcardK hcardL g,
    diffUniformity_dobbertinModified_eq_of_four_le hk hcardK hcardL⟩
  exact Nat.not_odd_iff_even.mpr heven
    ((dobbertinModified_bijective_iff hk hcardK hcardL g).mp hbij).1

/-- **Remark 3.3 (non-permutation `g`)**: If `g` is not a permutation of `K`, then
`dobbertinModified K L k g` is not a permutation of `L`, while the differential uniformity bounds
remain invariant. -/
theorem remark_not_bijective_of_not_bijective {K L : Type*} [Field K] [Fintype K]
    [Field L] [Fintype L] [Algebra K L] [CharP L 2] {k : ℕ} (hk : 1 ≤ k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    {g : K → K} (hg : ¬ Function.Bijective g) :
    ¬ Function.Bijective (dobbertinModified K L k g) ∧
      diffUniformity (dobbertinModified K L k g) ≤ max (diffUniformity g) 4 ∧
      (4 ≤ diffUniformity g → diffUniformity (dobbertinModified K L k g) = diffUniformity g) :=
  ⟨fun hbij ↦ hg ((dobbertinModified_bijective_iff hk hcardK hcardL g).mp hbij).2,
    diffUniformity_dobbertinModified_le_max hk hcardK hcardL g,
    diffUniformity_dobbertinModified_eq_of_four_le hk hcardK hcardL⟩

/-! ### Corollaries 3.4 and 3.5 (Blondeau–Canteaut–Charpin APN Power Families) -/

private lemma bijective_pow_two_pow_sub_one {K : Type*} [Field K] [Fintype K]
    {k m : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime k m) (hcardK : Fintype.card K = 2 ^ k) :
    Function.Bijective (fun x : K ↦ x ^ (2 ^ m - 1)) := by
  have he_pos : 1 ≤ 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  rw [bijective_pow_iff_coprime he_pos, hcardK]
  exact coprime_two_pow_sub_one_of_coprime hcop

/-- **Corollary 3.4(i), combined case**: For odd `k`, positive `m` with
`gcd(k, m) = 1`, and affine permutations `L₁, L₂` over `K`, if `x ↦ x^(2^m - 1)` is APN or
differentially `4`-uniform, then `dobbertinModified K L k (L₁ ∘ (·^(2^m - 1)) ∘ L₂)` is a
permutation of `L` with differential uniformity at most `4`. -/
theorem corollary_power_apn_or_four {K L : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [Field L] [Fintype L] [Algebra K L] [CharP L 2] {k m : ℕ}
    (hk : Odd k) (hm : 1 ≤ m) (hcop : Nat.Coprime k m)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    (L₁ L₂ : K ≃ᵃ[ZMod 2] K)
    (hdiff : IsAPN (fun x : K ↦ x ^ (2 ^ m - 1)) ∨
      diffUniformity (fun x : K ↦ x ^ (2 ^ m - 1)) = 4) :
    let g := fun x : K ↦ L₁ ((L₂ x) ^ (2 ^ m - 1))
    Function.Bijective (dobbertinModified K L k g) ∧
      diffUniformity (dobbertinModified K L k g) ≤ 4 := by
  intro g
  have hpow_bij := bijective_pow_two_pow_sub_one (K := K) hm hcop hcardK
  have hg_bij : Function.Bijective g :=
    L₁.bijective.comp (hpow_bij.comp L₂.bijective)
  have haff : AffineEquivFn (fun x : K ↦ x ^ (2 ^ m - 1)) g :=
    (affineEquivFn_iff _ _).mpr ⟨L₁, L₂, fun _ ↦ rfl⟩
  have hdu : diffUniformity g = diffUniformity (fun x : K ↦ x ^ (2 ^ m - 1)) :=
    diffUniformity_eq_of_affineEquiv haff
  rcases hdiff with hapn | h4
  · exact theorem_cons_apn hk hcardK hcardL hg_bij
      ((isAPN_iff g).mpr (hdu.trans ((isAPN_iff _).mp hapn)))
  · have hres := theorem_cons_four hk hcardK hcardL hg_bij (hdu.trans h4)
    exact ⟨hres.1, le_of_eq hres.2⟩

/-- **Corollary 3.4(i), exact 4-uniform case**: When `x ↦ x^(2^m - 1)` is
differentially `4`-uniform (`m ≥ 1`, `gcd(k, m) = 1`, `k` odd), the modified Dobbertin function
has differential uniformity strictly equal to `4`. -/
theorem corollary_power_four {K L : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [Field L] [Fintype L] [Algebra K L] [CharP L 2] {k m : ℕ}
    (hk : Odd k) (hm : 1 ≤ m) (hcop : Nat.Coprime k m)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    (L₁ L₂ : K ≃ᵃ[ZMod 2] K)
    (hdiff : diffUniformity (fun x : K ↦ x ^ (2 ^ m - 1)) = 4) :
    let g := fun x : K ↦ L₁ ((L₂ x) ^ (2 ^ m - 1))
    Function.Bijective (dobbertinModified K L k g) ∧
      diffUniformity (dobbertinModified K L k g) = 4 := by
  intro g
  have hpow_bij := bijective_pow_two_pow_sub_one (K := K) hm hcop hcardK
  have hg_bij : Function.Bijective g := L₁.bijective.comp (hpow_bij.comp L₂.bijective)
  have hdu : diffUniformity g = 4 :=
    (diffUniformity_eq_of_affineEquiv ((affineEquivFn_iff _ _).mpr ⟨L₁, L₂, fun _ ↦ rfl⟩)).trans
      hdiff
  exact theorem_cons_four hk hcardK hcardL hg_bij hdu

/-- **Corollary 3.4(ii)**: For odd `k`, positive `m` with `gcd(k, m) = 1`,
and affine permutations `L₁, L₂` over `K`, if `x ↦ x^(2^m - 1)` is differentially `6`-uniform,
then `dobbertinModified K L k (L₁ ∘ (·^(2^m - 1)) ∘ L₂)` is a differentially `6`-uniform
permutation over `L ≃ 𝔽_{2^{5k}}`. -/
theorem corollary_power_six {K L : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [Field L] [Fintype L] [Algebra K L] [CharP L 2] {k m : ℕ}
    (hk : Odd k) (hm : 1 ≤ m) (hcop : Nat.Coprime k m)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    (L₁ L₂ : K ≃ᵃ[ZMod 2] K)
    (hdiff : diffUniformity (fun x : K ↦ x ^ (2 ^ m - 1)) = 6) :
    let g := fun x : K ↦ L₁ ((L₂ x) ^ (2 ^ m - 1))
    Function.Bijective (dobbertinModified K L k g) ∧
      diffUniformity (dobbertinModified K L k g) = 6 := by
  intro g
  have hpow_bij := bijective_pow_two_pow_sub_one (K := K) hm hcop hcardK
  have hg_bij : Function.Bijective g := L₁.bijective.comp (hpow_bij.comp L₂.bijective)
  have hdu : diffUniformity g = 6 :=
    (diffUniformity_eq_of_affineEquiv ((affineEquivFn_iff _ _).mpr ⟨L₁, L₂, fun _ ↦ rfl⟩)).trans
      hdiff
  exact theorem_cons_six hk hcardK hcardL hg_bij hdu

/-- The Gold cube `x ↦ x^3` is APN over every finite field of characteristic `2`. -/
theorem pow_three_isAPN {K : Type*} [Field K] [Finite K] [CharP K 2] :
    IsAPN (fun x : K ↦ x ^ 3) := by
  have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rw [isAPN_pow_iff]
  intro b
  rw [diffCount_eq_ncard]
  apply ncard_le_two_of_quad_eq'
  intro x hx y hy
  change (x + 1) ^ 3 + x ^ 3 = b at hx
  change (y + 1) ^ 3 + y ^ 3 = b at hy
  have h1 : ∀ z : K, (z + 1) ^ 3 + z ^ 3 = z ^ 2 + z + 1 := fun z ↦ by
    linear_combination (z ^ 3 + z ^ 2 + z) * h20
  rw [h1 x] at hx
  rw [h1 y] at hy
  linear_combination hx - hy

/-- **Gold APN power functions**: whenever `Nat.Coprime m k`, the power map `x ↦ x^(2^m + 1)` is
APN over `K ≃ 𝔽_{2^k}`. -/
theorem pow_two_pow_add_one_isAPN {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {k m : ℕ} (hcop : Nat.Coprime m k) (hcardK : Fintype.card K = 2 ^ k) :
    IsAPN (fun x : K ↦ x ^ (2 ^ m + 1)) := by
  rw [isAPN_pow_iff]
  intro b
  rw [diffCount_eq_ncard]
  by_cases hne : {x : K | (x + 1) ^ (2 ^ m + 1) + x ^ (2 ^ m + 1) = b}.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    have hsub : {x : K | (x + 1) ^ (2 ^ m + 1) + x ^ (2 ^ m + 1) = b} ⊆ ({x₀, x₀ + 1} : Set K) := by
      intro x hx
      change (x + 1) ^ (2 ^ m + 1) + x ^ (2 ^ m + 1) = b at hx
      change (x₀ + 1) ^ (2 ^ m + 1) + x₀ ^ (2 ^ m + 1) = b at hx₀
      have hlin : ∀ z : K, (z + 1) ^ (2 ^ m + 1) + z ^ (2 ^ m + 1) = z ^ (2 ^ m) + z + 1 := by
        intro z
        rw [pow_succ, add_pow_two_pow, one_pow]
        have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
        linear_combination z ^ (2 ^ m) * z * h20
      rw [hlin x] at hx
      rw [hlin x₀] at hx₀
      set z : K := x + x₀
      have hzm : z ^ (2 ^ m) = z := by
        rw [show z = x + x₀ from rfl, add_pow_two_pow]
        have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
        linear_combination hx - hx₀ + (x₀ ^ (2 ^ m) - x) * h20
      by_cases hz0 : z = 0
      · exact Or.inl (eq_of_add_eq_zero_charTwo hz0)
      · have hord_m : orderOf z ∣ 2 ^ m - 1 := by
          apply orderOf_dvd_of_pow_eq_one
          apply mul_right_cancel₀ hz0
          rw [one_mul, ← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, hzm]
        have hord_k : orderOf z ∣ 2 ^ k - 1 := by
          apply orderOf_dvd_of_pow_eq_one
          rw [← hcardK]
          exact FiniteField.pow_card_sub_one_eq_one z hz0
        have hdvd : orderOf z ∣ Nat.gcd (2 ^ m - 1) (2 ^ k - 1) := Nat.dvd_gcd hord_m hord_k
        rw [gcd_two_pow_sub_one_aux (m + k) m k rfl, hcop.gcd_eq_one] at hdvd
        norm_num at hdvd
        have hxx0 : x + x₀ = 1 := hdvd
        exact Or.inr (add_eq_iff_eq_add_charTwo.mp hxx0)
    calc
      Set.ncard {x : K | (x + 1) ^ (2 ^ m + 1) + x ^ (2 ^ m + 1) = b}
          ≤ Set.ncard ({x₀, x₀ + 1} : Set K) := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    exact Nat.zero_le 2

/-- **Blondeau–Canteaut–Charpin (2011), `m = (k + 1) / 2`**: For every odd `k`, the power map
`x ↦ x^(2^((k + 1)/2) - 1)` is the exact inverse of the Gold APN permutation
`x ↦ x^(2^((k + 1)/2) + 1)` over `K ≃ 𝔽_{2^k}`, hence is APN. -/
theorem pow_two_pow_half_succ_sub_one_isAPN {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {k : ℕ} (hk : Odd k) (hcardK : Fintype.card K = 2 ^ k) :
    IsAPN (fun x : K ↦ x ^ (2 ^ ((k + 1) / 2) - 1)) := by
  set m := (k + 1) / 2
  have h2m : 2 * m = k + 1 := by
    rcases hk with ⟨t, rfl⟩
    omega
  have hcop_mk : Nat.Coprime m k := by
    rw [Nat.Coprime]
    have hd1 : Nat.gcd m k ∣ 2 * m := (Nat.gcd_dvd_left m k).mul_left 2
    have hd2 : Nat.gcd m k ∣ k := Nat.gcd_dvd_right m k
    have hd3 : Nat.gcd m k ∣ 2 * m - k := Nat.dvd_sub hd1 hd2
    rw [h2m, Nat.add_sub_cancel_left] at hd3
    exact Nat.dvd_one.mp hd3
  have hprod : (2 ^ m + 1) * (2 ^ m - 1) = 2 * (2 ^ k - 1) + 1 := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hsq : 2 ^ m * 2 ^ m = 2 * 2 ^ k := by
      rw [← pow_add, ← two_mul, h2m, pow_succ']
    zify [h1, hk1]
    have hsqz : ((2 : ℤ) ^ m) * ((2 : ℤ) ^ m) = 2 * ((2 : ℤ) ^ k) := by exact_mod_cast hsq
    nlinarith
  have hinv_eq : ∀ x : K, (x ^ (2 ^ m + 1)) ^ (2 ^ m - 1) = x := by
    intro x
    rw [← pow_mul, hprod, pow_succ, mul_comm 2, pow_mul]
    by_cases hx : x = 0
    · subst hx; rw [mul_zero]
    · rw [← hcardK, FiniteField.pow_card_sub_one_eq_one x hx, one_pow, one_mul]
  have hinv_eq' : ∀ x : K, (x ^ (2 ^ m - 1)) ^ (2 ^ m + 1) = x := by
    intro x
    rw [← pow_mul, mul_comm, hprod, pow_succ, mul_comm 2, pow_mul]
    by_cases hx : x = 0
    · subst hx; rw [mul_zero]
    · rw [← hcardK, FiniteField.pow_card_sub_one_eq_one x hx, one_pow, one_mul]
  let e : K ≃ K :=
    { toFun := fun x ↦ x ^ (2 ^ m + 1)
      invFun := fun x ↦ x ^ (2 ^ m - 1)
      left_inv := hinv_eq
      right_inv := hinv_eq' }
  have hdu := diffUniformity_symm_equiv e
  change diffUniformity (fun x : K ↦ x ^ (2 ^ m - 1)) =
    diffUniformity (fun x : K ↦ x ^ (2 ^ m + 1)) at hdu
  rw [isAPN_iff, hdu]
  exact (isAPN_iff _).mp (pow_two_pow_add_one_isAPN hcop_mk hcardK)

/-- **Blondeau–Canteaut–Charpin (2011), `m = k - 1`**: For every odd `k ≥ 3`, the power map
`x ↦ x^(2^(k - 1) - 1)` is affine-equivalent (via Frobenius `y ↦ y^2`) to the inverse function
`x ↦ x^(2^k - 2)` over `K ≃ 𝔽_{2^k}`, hence is APN. -/
theorem pow_two_pow_pred_sub_one_isAPN {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) (hcardK : Fintype.card K = 2 ^ k) :
    IsAPN (fun x : K ↦ x ^ (2 ^ (k - 1) - 1)) := by
  have : CharP K 2 := charP_two_of_algebra_zmod
  have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  -- Frobenius squaring is an 𝔽₂-linear permutation of K.
  let frobLin : K →ₗ[ZMod 2] K :=
    { toFun := fun x ↦ x ^ 2
      map_add' := fun x y ↦ by
        calc
          (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
          _ = x ^ 2 + y ^ 2 := by rw [h20, zero_mul, add_zero]
      map_smul' := fun c x ↦ by
        fin_cases c
        · change (0 • x) ^ 2 = (0 : ZMod 2) • x ^ 2; simp
        · change (1 • x) ^ 2 = (1 : ZMod 2) • x ^ 2; simp }
  have hfrob_bij : Function.Bijective frobLin := by
    rw [← Finite.injective_iff_bijective]
    intro x y hxy
    exact eq_of_sq_eq_charTwo' hxy
  let L₁ : K ≃ᵃ[ZMod 2] K := (LinearEquiv.ofBijective frobLin hfrob_bij).toAffineEquiv
  have hexp : (2 ^ (k - 1) - 1) * 2 = 2 ^ k - 2 := by
    have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    have h2 : 2 ^ (k - 1) * 2 = 2 ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  have haff : AffineEquivFn (fun x : K ↦ x ^ (2 ^ (k - 1) - 1)) (fun x : K ↦ x ^ (2 ^ k - 2)) := by
    rw [affineEquivFn_iff]
    refine ⟨L₁, AffineEquiv.refl (ZMod 2) K, fun x ↦ ?_⟩
    change x ^ (2 ^ k - 2) = (x ^ (2 ^ (k - 1) - 1)) ^ 2
    rw [← pow_mul, hexp]
  have hdu := diffUniformity_eq_of_affineEquiv haff
  rw [isAPN_iff, ← hdu, ← isAPN_iff]
  -- Prove that the inverse power function x^(2^k - 2) is APN over 𝔽_{2^k} for odd k ≥ 3.
  rw [isAPN_pow_iff]
  have hpow_inv : ∀ x : K, x ≠ 0 → x ^ (2 ^ k - 2) = x⁻¹ := by
    intro x hx
    apply mul_right_cancel₀ hx
    rw [inv_mul_cancel₀ hx, ← pow_succ]
    have hpos : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [show 2 ^ k - 2 + 1 = 2 ^ k - 1 by omega, ← hcardK]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  have hpow_pos : 0 < 2 ^ k - 2 := by
    have : 8 ≤ 2 ^ k := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
    omega
  intro b
  rw [diffCount_eq_ncard]
  by_cases hb1 : b = 1
  · subst hb1
    -- For b = 1, the only solutions are 0 and 1, since x^2 + x = 1 has trace 0 ≠ k mod 2 = 1.
    have hsub : {x : K | (x + 1) ^ (2 ^ k - 2) + x ^ (2 ^ k - 2) = 1} ⊆ ({0, 1} : Set K) := by
      intro x hx
      change (x + 1) ^ (2 ^ k - 2) + x ^ (2 ^ k - 2) = 1 at hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · by_cases hx1 : x = 1
        · exact Or.inr hx1
        · exfalso
          have hx1_ne : x + 1 ≠ 0 := fun h0 ↦ hx1 (eq_of_add_eq_zero_charTwo h0)
          rw [hpow_inv (x + 1) hx1_ne, hpow_inv x hx0] at hx
          have hquad : x ^ 2 + x = 1 := by
            have hmul := congrArg (fun z : K ↦ x * (x + 1) * z) hx
            rw [mul_one, mul_add] at hmul
            have hl1 : x * (x + 1) * (x + 1)⁻¹ = x := by
              rw [mul_assoc, mul_inv_cancel₀ hx1_ne, mul_one]
            have hl2 : x * (x + 1) * x⁻¹ = x + 1 := by
              rw [mul_comm x (x + 1), mul_assoc, mul_inv_cancel₀ hx0, mul_one]
            rw [hl1, hl2] at hmul
            have h1eq : x + (x + 1) = 1 := by
              rw [← add_assoc, add_self_eq_zero_charTwo, zero_add]
            rw [h1eq] at hmul
            linear_combination -hmul
          -- Compute absTrace K (x^2 + x) = 0 vs absTrace K 1 = (k : ZMod 2) = 1.
          have htr_zero : absTrace K (x ^ 2 + x) = 0 := by
            have htr_sq : absTrace K (x ^ 2) = absTrace K x := by
              apply (algebraMap (ZMod 2) K).injective
              rw [algebraMap_relTrace_eq_sum_pow, algebraMap_relTrace_eq_sum_pow]
              have hfin : Module.finrank (ZMod 2) K = k := by
                have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
                rw [ZMod.card, hcardK] at hc
                exact Nat.pow_right_injective (by norm_num) hc.symm
              rw [hfin]
              simp only [Nat.card_eq_fintype_card, ZMod.card]
              -- ∑_{i=0}^{k-1} (x^2)^(2^i) = ∑_{i=0}^{k-1} x^(2^(i+1)) = ∑_{i=0}^{k-1} x^(2^i).
              have hshift :
                  ∑ i ∈ Finset.range k, (x ^ 2) ^ (2 ^ i) =
                  ∑ i ∈ Finset.range k, x ^ (2 ^ (i + 1)) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← pow_mul, pow_succ']
              rw [hshift, ← Nat.sub_add_cancel (by omega : 1 ≤ k), Finset.sum_range_succ,
                Finset.sum_range_succ', Nat.sub_add_cancel (by omega : 1 ≤ k), pow_zero, pow_one,
                ← hcardK, FiniteField.pow_card x]
            rw [map_add, htr_sq]
            have h2z : (2 : ZMod 2) = 0 := rfl
            calc
              absTrace K x + absTrace K x = 2 * absTrace K x := by ring
              _ = 0 := by rw [h2z, zero_mul]
          have htr_one : absTrace K 1 = 1 := by
            have hfin : Module.finrank (ZMod 2) K = k := by
              have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
              rw [ZMod.card, hcardK] at hc
              exact Nat.pow_right_injective (by norm_num) hc.symm
            apply (algebraMap (ZMod 2) K).injective
            rw [algebraMap_relTrace_eq_sum_pow, hfin, map_one]
            simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            rcases hk with ⟨m, rfl⟩
            push_cast
            rw [h20, zero_mul, zero_add]
          rw [hquad, htr_one] at htr_zero
          exact one_ne_zero htr_zero
    calc
      Set.ncard {x : K | (x + 1) ^ (2 ^ k - 2) + x ^ (2 ^ k - 2) = 1}
          ≤ Set.ncard ({0, 1} : Set K) := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
  · -- For b ≠ 1, neither 0 nor 1 is a solution, and x ≠ 0, 1 yields x^2 + x = b⁻¹.
    apply ncard_le_two_of_quad_eq'
    intro x hx y hy
    change (x + 1) ^ (2 ^ k - 2) + x ^ (2 ^ k - 2) = b at hx
    change (y + 1) ^ (2 ^ k - 2) + y ^ (2 ^ k - 2) = b at hy
    have hquad_of : ∀ z : K, (z + 1) ^ (2 ^ k - 2) + z ^ (2 ^ k - 2) = b →
        b * (z ^ 2 + z) = 1 := by
      intro z hz
      have hz0 : z ≠ 0 := by
        intro h0; subst h0
        rw [zero_add, one_pow, zero_pow hpow_pos.ne', add_zero] at hz
        exact hb1 hz.symm
      have hz1 : z + 1 ≠ 0 := by
        intro h0
        have h1 : z = 1 := eq_of_add_eq_zero_charTwo h0
        subst h1
        rw [add_self_eq_zero_charTwo, zero_pow hpow_pos.ne', one_pow, zero_add] at hz
        exact hb1 hz.symm
      rw [hpow_inv (z + 1) hz1, hpow_inv z hz0] at hz
      have hmul := congrArg (fun w : K ↦ z * (z + 1) * w) hz
      rw [mul_add] at hmul
      have hl1 : z * (z + 1) * (z + 1)⁻¹ = z := by
        rw [mul_assoc, mul_inv_cancel₀ hz1, mul_one]
      have hl2 : z * (z + 1) * z⁻¹ = z + 1 := by
        rw [mul_comm z (z + 1), mul_assoc, mul_inv_cancel₀ hz0, mul_one]
      rw [hl1, hl2] at hmul
      have h1eq : z + (z + 1) = 1 := by
        rw [← add_assoc, add_self_eq_zero_charTwo, zero_add]
      rw [h1eq] at hmul
      linear_combination -hmul
    have hqx := hquad_of x hx
    have hqy := hquad_of y hy
    have hb0 : b ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hqx; exact zero_ne_one hqx
    exact mul_left_cancel₀ hb0 (hqx.trans hqy.symm)

/-- **Corollary 3.5 (`m = k - 1`)**: For odd `k ≥ 3` and affine permutations
`L₁, L₂` over `K ≃ 𝔽_{2^k}`, the modified Dobbertin function with
`g = L₁ ∘ (·^(2^(k - 1) - 1)) ∘ L₂` is a permutation over `L ≃ 𝔽_{2^{5k}}` with differential
uniformity at most `4`. -/
theorem corollary_diff4_k_sub_one {K L : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [Field L] [Fintype L] [Algebra K L] [CharP L 2] {k : ℕ}
    (hk : Odd k) (hk3 : 3 ≤ k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    (L₁ L₂ : K ≃ᵃ[ZMod 2] K) :
    let g := fun x : K ↦ L₁ ((L₂ x) ^ (2 ^ (k - 1) - 1))
    Function.Bijective (dobbertinModified K L k g) ∧
      diffUniformity (dobbertinModified K L k g) ≤ 4 := by
  have hcop : Nat.Coprime k (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  exact corollary_power_apn_or_four hk (by omega) hcop hcardK hcardL L₁ L₂
    (Or.inl (pow_two_pow_pred_sub_one_isAPN hk hk3 hcardK))

/-- **Corollary 3.5 (`m = (k + 1) / 2`)**: For odd `k ≥ 1` and affine
permutations `L₁, L₂` over `K ≃ 𝔽_{2^k}`, the modified Dobbertin function with
`g = L₁ ∘ (·^(2^((k + 1) / 2) - 1)) ∘ L₂` is a permutation over `L ≃ 𝔽_{2^{5k}}` with
differential uniformity at most `4`. -/
theorem corollary_diff4_half_succ {K L : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [Field L] [Fintype L] [Algebra K L] [CharP L 2] {k : ℕ} (hk : Odd k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    (L₁ L₂ : K ≃ᵃ[ZMod 2] K) :
    let g := fun x : K ↦ L₁ ((L₂ x) ^ (2 ^ ((k + 1) / 2) - 1))
    Function.Bijective (dobbertinModified K L k g) ∧
      diffUniformity (dobbertinModified K L k g) ≤ 4 := by
  have : CharP K 2 := charP_two_of_algebra_zmod
  have h2m : 2 * ((k + 1) / 2) = k + 1 := by rcases hk with ⟨t, rfl⟩; omega
  have hcop : Nat.Coprime k ((k + 1) / 2) := by
    rw [Nat.Coprime]
    have hd1 : Nat.gcd k ((k + 1) / 2) ∣ 2 * ((k + 1) / 2) := (Nat.gcd_dvd_right _ _).mul_left 2
    have hd2 : Nat.gcd k ((k + 1) / 2) ∣ k := Nat.gcd_dvd_left _ _
    have hd3 := Nat.dvd_sub hd1 hd2
    rw [h2m, Nat.add_sub_cancel_left] at hd3
    exact Nat.dvd_one.mp hd3
  have hm_pos : 1 ≤ (k + 1) / 2 := by rcases hk with ⟨t, rfl⟩; omega
  exact corollary_power_apn_or_four hk hm_pos hcop hcardK hcardL L₁ L₂
    (Or.inl (pow_two_pow_half_succ_sub_one_isAPN hk hcardK))

/-- **Corollary 3.5 (`m = 2`)**: For odd `k ≥ 1` and affine permutations
`L₁, L₂` over `K ≃ 𝔽_{2^k}`, the modified Dobbertin function with `g = L₁ ∘ (·^3) ∘ L₂` is a
permutation over `L ≃ 𝔽_{2^{5k}}` with differential uniformity at most `4`. -/
theorem corollary_diff4_two {K L : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [Field L] [Fintype L] [Algebra K L] [CharP L 2] {k : ℕ} (hk : Odd k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    (L₁ L₂ : K ≃ᵃ[ZMod 2] K) :
    let g := fun x : K ↦ L₁ ((L₂ x) ^ (2 ^ 2 - 1))
    Function.Bijective (dobbertinModified K L k g) ∧
      diffUniformity (dobbertinModified K L k g) ≤ 4 := by
  have : CharP K 2 := charP_two_of_algebra_zmod
  have hcop : Nat.Coprime k 2 := by
    rcases hk with ⟨t, rfl⟩
    rw [Nat.Coprime, Nat.gcd_comm]
    have hmod : (2 * t + 1) % 2 = 1 := by omega
    rw [Nat.gcd_rec, hmod]
    norm_num
  exact corollary_power_apn_or_four hk (by norm_num) hcop hcardK hcardL L₁ L₂
    (Or.inl pow_three_isAPN)

/-! ### Boundary Clarifications (Counterexamples for Formalization Notes) -/

/-- Counterexample showing that in Theorem 3.2(i) (and Corollaries 3.4(i) and 3.5), an APN
permutation `g` over `K ≃ 𝔽_{2^k}` need not produce strict `diffUniformity f = 4`: taking the APN
permutation `g(x) = x^3` yields `f(x) = x^d`, which is APN (`diffUniformity f = 2 ≠ 4`). -/
theorem theorem_cons_apn_exact_four_counterexample {K L : Type*} [Field K] [Fintype K]
    [CharP K 2] [Field L] [Fintype L] [Algebra K L] [CharP L 2] {k : ℕ} (hk : Odd k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k)) :
    let g : K → K := fun x ↦ x ^ 3
    Function.Bijective g ∧ IsAPN g ∧
      diffUniformity (dobbertinModified K L k g) = 2 ∧
      diffUniformity (dobbertinModified K L k g) ≠ 4 := by
  intro g
  have hg_bij : Function.Bijective g := by
    rw [bijective_pow_iff_coprime (by norm_num : 1 ≤ 3), hcardK]
    exact coprime_three_two_pow_sub_one_of_odd hk
  have hg_apn : IsAPN g := pow_three_isAPN
  have hf_eq : dobbertinModified K L k g = fun x : L ↦ x ^ dobbertinExp k := by
    ext x
    by_cases hx : x ∈ Set.range (algebraMap K L)
    · rcases hx with ⟨y, rfl⟩
      rw [dobbertinModified_algebraMap hk.pos hcardK,
        pow_dobbertinExp_eq_cube_of_mem hk.pos hcardK y]
    · exact dobbertinModified_of_notMem hcardK hcardL g hx
  have hf_apn : diffUniformity (dobbertinModified K L k g) = 2 := by
    rw [hf_eq]
    exact (isAPN_iff _).mp (dobbertin_isAPN hk.pos hcardK hcardL)
  exact ⟨hg_bij, hg_apn, hf_apn, by omega⟩

/-- Counterexample showing that Corollary 3.4 requires `m ≥ 1` (positive integer): at `k = 1`,
`m = 0`, we have `Odd 1`, `Nat.Coprime 1 0`, and `IsAPN (fun x : K ↦ x ^ (2 ^ 0 - 1))`, yet
`dobbertinModified K L 1 (fun x ↦ x ^ (2 ^ 0 - 1))` is not bijective because `x^0 ≡ 1`. -/
theorem corollary_power_m_zero_counterexample {K L : Type*} [Field K] [Fintype K] [CharP K 2]
    [Field L] [Fintype L] [Algebra K L] [CharP L 2]
    (hcardK : Fintype.card K = 2 ^ 1) (hcardL : Fintype.card L = 2 ^ (5 * 1)) :
    Odd 1 ∧ Nat.Coprime 1 0 ∧
      IsAPN (fun x : K ↦ x ^ (2 ^ 0 - 1)) ∧
      ¬ Function.Bijective (dobbertinModified K L 1 (fun x : K ↦ x ^ (2 ^ 0 - 1))) := by
  have hapn : IsAPN (fun x : K ↦ x ^ (2 ^ 0 - 1)) := by
    rw [isAPN_iff_forall_diffCount_le_two]
    intro a _ b
    rw [diffCount_eq_ncard]
    calc
      Set.ncard {x : K | (x + a) ^ (2 ^ 0 - 1) + x ^ (2 ^ 0 - 1) = b}
          ≤ Set.ncard (Set.univ : Set K) := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = 2 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcardK]; norm_num
  have hnbij : ¬ Function.Bijective (fun x : K ↦ x ^ (2 ^ 0 - 1)) := by
    intro hbij
    have h01 : (0 : K) ^ (2 ^ 0 - 1) = (1 : K) ^ (2 ^ 0 - 1) := by simp
    exact zero_ne_one (hbij.injective h01)
  refine ⟨by decide, by decide, hapn, ?_⟩
  exact (remark_not_bijective_of_not_bijective (by norm_num) hcardK hcardL hnbij).1

/-- Counterexample showing that Corollary 3.5 for `m = k - 1` requires odd `k ≥ 3`: at `k = 1`,
`m = 1 - 1 = 0`, `dobbertinModified K L 1 (fun x ↦ x ^ (2 ^ (1 - 1) - 1))` is not bijective. -/
theorem corollary_diff4_k_one_counterexample {K L : Type*} [Field K] [Fintype K] [CharP K 2]
    [Field L] [Fintype L] [Algebra K L] [CharP L 2]
    (hcardK : Fintype.card K = 2 ^ 1) (hcardL : Fintype.card L = 2 ^ (5 * 1)) :
    Odd 1 ∧
      ¬ Function.Bijective (dobbertinModified K L 1 (fun x : K ↦ x ^ (2 ^ (1 - 1) - 1))) := by
  have h := corollary_power_m_zero_counterexample (K := K) (L := L) hcardK hcardL
  exact ⟨h.1, h.2.2.2⟩

end Papers.arxiv_2103_10687
