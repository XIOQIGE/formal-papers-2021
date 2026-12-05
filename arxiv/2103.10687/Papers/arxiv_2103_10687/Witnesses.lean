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
public import Papers.arxiv_2103_10687.DiffUniformity
public import Papers.arxiv_2103_10687.AlgebraicDegree
public import Papers.arxiv_2103_10687.Nonlinearity

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.SplittingField.Construction
import Papers.arxiv_2103_10687.DobbertinAPN
import Papers.arxiv_2103_10687.SpecialEquation

/-!
# Non-Vacuity Witnesses for arXiv:2103.10687

This module constructs concrete, non-degenerate finite-field towers `𝔽_{2^k} ⊂ 𝔽_{2^{5k}}`
(instantiated via Mathlib's `GaloisField 2 k` and `FiniteField.Extension`) and explicit
cryptographic functions witnessing the joint satisfiability of the hypotheses of every headline
theorem, corollary, proposition, and boundary counterexample in `Papers.arxiv_2103_10687`.

## Main results

- `witness_dobbertin_special_eq_and_apn`: non-vacuity on `𝔽_{2^3} ⊂ 𝔽_{2^{15}}` for Lemma 3.1 and
  Dobbertin's APN theorem.
- `witness_theorem_cons_four`: explicit differentially `4`-uniform permutation
  `g = Equiv.swap 0 1 ∘ (·^3)` over `𝔽_{2^3}` witnessing Theorem 3.2(i) (`δ_g = δ_f = 4`).
- `witness_theorem_cons_six_and_cor_power_six`: explicit differentially `6`-uniform power
  permutation `x ↦ x^7` over `𝔽_{2^7}` witnessing Theorem 3.2(ii) and Corollary 3.4(ii)
  (`δ_g = δ_f = 6`).
- `witness_corollary_diff4`, `witness_prop_deg`, `witness_prop_nonlinearity_odd_and_even`:
  non-vacuity witnesses for Corollary 3.5, Proposition 3.7(i)–(iii), Lemma 3.8, and
  Proposition 3.9 (both odd and even `k`).
- `witness_boundary_counterexamples`: concrete instantiations of all four boundary counterexamples
  documented in `README.md`.
-/

public section

namespace Papers.arxiv_2103_10687

open Polynomial

/-! ### Finite-Field Tower Construction Helper -/

private lemma exists_tower (k : ℕ) (hk : 1 ≤ k) :
    ∃ (K L : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K)
      (_ : Field L) (_ : Fintype L) (_ : Algebra (ZMod 2) L) (_ : Algebra K L),
      Fintype.card K = 2 ^ k ∧ Fintype.card L = 2 ^ (5 * k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero (5 : ℕ) := ⟨by norm_num⟩
  let K : Type := GaloisField 2 k
  let L : Type := FiniteField.Extension K 2 5
  let : Fintype K := Fintype.ofFinite K
  let : Fintype L := Fintype.ofFinite L
  have hcardK : Fintype.card K = 2 ^ k := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 k (by omega)
  have hcardL : Fintype.card L = 2 ^ (5 * k) := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension,
      GaloisField.card 2 k (by omega), ← pow_mul, mul_comm]
  exact ⟨K, L, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hcardK, hcardL⟩

/-! ### Explicit 4-Uniform Permutation `Equiv.swap 0 1 ∘ (·^3)` on `𝔽_{2^k}` (`k ≥ 3` odd) -/

private lemma diffUniformity_swap_cube_eq_four {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k)
    (hcardK : Fintype.card K = 2 ^ k) :
    let g : K → K := fun x ↦ Equiv.swap (0 : K) 1 (x ^ 3)
    Function.Bijective g ∧ diffUniformity g = 4 := by
  have : CharP K 2 := charP_two_of_algebra_zmod
  have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  intro g
  have hcop3 : Nat.Coprime 3 (2 ^ k - 1) := by
    rcases hk with ⟨m, rfl⟩
    have hmod : ∀ t : ℕ, 2 ^ (2 * t + 1) % 3 = 2 := by
      intro t
      induction t with
      | zero => norm_num
      | succ t ih =>
        have : 2 ^ (2 * (t + 1) + 1) = 4 * 2 ^ (2 * t + 1) := by
          rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, pow_add]; ring
        rw [this, Nat.mul_mod, ih]
    have hm := hmod m
    have hpos : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_two_pow
    have hsub : (2 ^ (2 * m + 1) - 1) % 3 = 1 := by omega
    rw [Nat.Coprime, Nat.gcd_rec, hsub]
    norm_num
  have hcube_bij : Function.Bijective (fun x : K ↦ x ^ 3) :=
    (bijective_pow_iff_coprime (by norm_num : 1 ≤ 3)).mpr (hcardK.symm ▸ hcop3)
  have hg_bij : Function.Bijective g := (Equiv.swap (0 : K) 1).bijective.comp hcube_bij
  refine ⟨hg_bij, ?_⟩
  have hg_zero : g 0 = 1 := by simp [g]
  have hg_one : g 1 = 0 := by simp [g]
  have hg_other : ∀ x : K, x ≠ 0 → x ≠ 1 → g x = x ^ 3 := by
    intro x hx0 hx1
    have h0 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0
    have h1 : x ^ 3 ≠ 1 := fun h ↦ hx1 (hcube_bij.injective (by simpa using h))
    exact Equiv.swap_apply_of_ne_of_ne h0 h1
  have hg_diff : ∀ x : K, g x = x ^ 3 ∨ g x = x ^ 3 + 1 := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0; right; simp [g]
    · by_cases hx1 : x = 1
      · subst hx1; right; simp [g, add_self_eq_zero_charTwo]
      · left; exact hg_other x hx0 hx1
  -- Upper bound: diffUniformity g ≤ 4.
  have hle4 : diffUniformity g ≤ 4 := by
    rw [diffUniformity_le_iff]
    intro a ha b
    rw [diffCount_eq_ncard]
    have hsub : {x : K | g (x + a) + g x = b} ⊆
        {x : K | (x + a) ^ 3 + x ^ 3 = b} ∪ {x : K | (x + a) ^ 3 + x ^ 3 = b + 1} := by
      intro x hx
      change g (x + a) + g x = b at hx
      rcases hg_diff (x + a) with h1 | h1 <;> rcases hg_diff x with h2 | h2
      · left; change (x + a) ^ 3 + x ^ 3 = b; rw [← h1, ← h2]; exact hx
      · right; change (x + a) ^ 3 + x ^ 3 = b + 1
        rw [h1, h2] at hx; linear_combination hx - h20
      · right; change (x + a) ^ 3 + x ^ 3 = b + 1
        rw [h1, h2] at hx; linear_combination hx - h20
      · left; change (x + a) ^ 3 + x ^ 3 = b
        rw [h1, h2] at hx; linear_combination hx - h20
    have hapn := (isAPN_iff_forall_diffCount_le_two (fun x : K ↦ x ^ 3)).mp pow_three_isAPN
    have hb1 := hapn a ha b
    have hb2 := hapn a ha (b + 1)
    rw [diffCount_eq_ncard] at hb1 hb2
    calc
      Set.ncard {x : K | g (x + a) + g x = b}
          ≤ Set.ncard ({x : K | (x + a) ^ 3 + x ^ 3 = b} ∪
              {x : K | (x + a) ^ 3 + x ^ 3 = b + 1}) := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ Set.ncard {x : K | (x + a) ^ 3 + x ^ 3 = b} +
            Set.ncard {x : K | (x + a) ^ 3 + x ^ 3 = b + 1} := Set.ncard_union_le _ _
      _ ≤ 2 + 2 := Nat.add_le_add hb1 hb2
  -- Lower bound: construct 4 distinct solutions {0, a, a*y, a*(y+1)} to g(x + a) + g(x) = a^3 + 1.
  have hge4 : 4 ≤ diffUniformity g := by
    -- In odd-degree 𝔽_{2^k}, z^2 + z ≠ 1 for every z : K (since Tr(1) = 1 ≠ 0 = Tr(z^2 + z)).
    have hno_quad1 : ∀ z : K, z ^ 2 + z ≠ 1 := by
      intro z hz
      have hfin : Module.finrank (ZMod 2) K = k := by
        have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
        rw [ZMod.card, hcardK] at hc
        exact Nat.pow_right_injective (by norm_num) hc.symm
      have htr_sq : absTrace K (z ^ 2) = absTrace K z := by
        apply (algebraMap (ZMod 2) K).injective
        rw [algebraMap_relTrace_eq_sum_pow, algebraMap_relTrace_eq_sum_pow, hfin]
        simp only [Nat.card_eq_fintype_card, ZMod.card]
        have hshift : ∑ i ∈ Finset.range k, (z ^ 2) ^ (2 ^ i) =
            ∑ i ∈ Finset.range k, z ^ (2 ^ (i + 1)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, pow_succ']
        rw [hshift, ← Nat.sub_add_cancel hk.pos, Finset.sum_range_succ, Finset.sum_range_succ',
          Nat.sub_add_cancel hk.pos, pow_zero, pow_one, ← hcardK, FiniteField.pow_card z]
      have htr0 : absTrace K (z ^ 2 + z) = 0 := by
        rw [map_add, htr_sq]
        have h2z : (2 : ZMod 2) = 0 := rfl
        calc absTrace K z + absTrace K z = 2 * absTrace K z := by ring
          _ = 0 := by rw [h2z, zero_mul]
      have htr1 : absTrace K 1 = 1 := by
        apply (algebraMap (ZMod 2) K).injective
        rw [algebraMap_relTrace_eq_sum_pow, hfin, map_one]
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rcases hk with ⟨m, rfl⟩
        push_cast
        rw [h20, zero_mul, zero_add]
      rw [hz, htr1] at htr0
      exact one_ne_zero htr0
    have hex_y : ∃ y : K, y ≠ 0 ∧ y ≠ 1 := by
      by_contra h
      push Not at h
      have hsub : (Finset.univ : Finset K) ⊆ ({0, 1} : Finset K) := by
        intro x _; by_cases hx0 : x = 0 <;> simp [hx0, h]
      have hle : Fintype.card K ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      have : 8 ≤ 2 ^ k := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
      omega
    rcases hex_y with ⟨y, hy0, hy1⟩
    have hy2_ne : y ^ 2 + y ≠ 0 := by
      intro h0
      have hfac : y * (y + 1) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfac with h | h
      · exact hy0 h
      · exact hy1 (eq_of_add_eq_zero_charTwo h)
    rcases hcube_bij.surjective (y ^ 2 + y)⁻¹ with ⟨a, ha_cube⟩
    dsimp only at ha_cube
    have ha0 : a ≠ 0 := by
      intro h0; subst h0
      rw [zero_pow (by norm_num)] at ha_cube
      exact inv_ne_zero hy2_ne ha_cube.symm
    have ha1 : a ≠ 1 := by
      intro h1; subst h1
      rw [one_pow] at ha_cube
      have : y ^ 2 + y = 1 := by
        have := congrArg Inv.inv ha_cube; simpa using this.symm
      exact hno_quad1 y this
    set x₁ : K := a * y
    set x₂ : K := a * (y + 1)
    have hx₁0 : x₁ ≠ 0 := mul_ne_zero ha0 hy0
    have hx₂0 : x₂ ≠ 0 := mul_ne_zero ha0 (fun h0 ↦ hy1 (eq_of_add_eq_zero_charTwo h0))
    have hx₁a : x₁ ≠ a := fun h ↦ hy1 (mul_left_cancel₀ ha0 (by simpa [x₁] using h))
    have hx₂a : x₂ ≠ a := fun h ↦ by
      have hy1' : y + 1 = 1 := mul_left_cancel₀ ha0 (by simpa [x₂] using h)
      exact hy0 (by linear_combination hy1')
    have hx₁1 : x₁ ≠ 1 := by
      intro h1
      have hy_inv : y = a⁻¹ := by
        apply mul_left_cancel₀ ha0
        rw [show a * y = x₁ from rfl, h1, mul_inv_cancel₀ ha0]
      have hq : a ^ 2 + a = 1 := by
        have h1' : a ^ 3 * (y ^ 2 + y) = 1 := by rw [ha_cube, inv_mul_cancel₀ hy2_ne]
        rw [hy_inv] at h1'
        have hsim : a ^ 3 * ((a⁻¹) ^ 2 + a⁻¹) = a ^ 2 + a := by field_simp [ha0]; ring
        rw [hsim] at h1'
        exact h1'
      exact hno_quad1 a hq
    have hx₂1 : x₂ ≠ 1 := by
      intro h1
      have hy_inv : y + 1 = a⁻¹ := by
        apply mul_left_cancel₀ ha0
        rw [show a * (y + 1) = x₂ from rfl, h1, mul_inv_cancel₀ ha0]
      have hy2_eq : (y + 1) ^ 2 + (y + 1) = y ^ 2 + y := by
        linear_combination (y + 1) * h20
      have h1' : a ^ 3 * ((y + 1) ^ 2 + (y + 1)) = 1 := by
        rw [hy2_eq, ha_cube, inv_mul_cancel₀ hy2_ne]
      rw [hy_inv] at h1'
      have hsim : a ^ 3 * ((a⁻¹) ^ 2 + a⁻¹) = a ^ 2 + a := by field_simp [ha0]; ring
      rw [hsim] at h1'
      exact hno_quad1 a h1'
    have hx₁₂ : x₁ ≠ x₂ := fun h ↦ by
      have : y = y + 1 := mul_left_cancel₀ ha0 h
      have : (1 : K) = 0 := by linear_combination -this
      exact one_ne_zero this
    have hx₁_add : x₁ + a = x₂ := by
      simp only [x₁, x₂]; ring
    have hx₂_add : x₂ + a = x₁ := by
      rw [← hx₁_add, add_assoc, add_self_eq_zero_charTwo, add_zero]
    set b : K := a ^ 3 + 1
    have hsol0 : g (0 + a) + g 0 = b := by
      rw [zero_add, hg_other a ha0 ha1, hg_zero]
    have hsola : g (a + a) + g a = b := by
      rw [add_self_eq_zero_charTwo, hg_zero, hg_other a ha0 ha1, add_comm]
    have hsol1 : g (x₁ + a) + g x₁ = b := by
      rw [hx₁_add, hg_other x₂ hx₂0 hx₂1, hg_other x₁ hx₁0 hx₁1]
      have hcube_diff : x₂ ^ 3 + x₁ ^ 3 = a ^ 3 * (y ^ 2 + y) + a ^ 3 := by
        simp only [x₁, x₂]
        linear_combination a ^ 3 * (y ^ 3 + y ^ 2 + y) * h20
      calc
        x₂ ^ 3 + x₁ ^ 3 = a ^ 3 * (y ^ 2 + y) + a ^ 3 := hcube_diff
        _ = (y ^ 2 + y)⁻¹ * (y ^ 2 + y) + a ^ 3 := by rw [ha_cube]
        _ = 1 + a ^ 3 := by rw [inv_mul_cancel₀ hy2_ne]
        _ = b := add_comm 1 (a ^ 3)
    have hsol2 : g (x₂ + a) + g x₂ = b := by
      rw [hx₂_add, add_comm, ← hx₁_add]; exact hsol1
    have hsub : ({0, a, x₁, x₂} : Set K) ⊆ {x : K | g (x + a) + g x = b} := by
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hsol0
      · exact hsola
      · exact hsol1
      · exact hsol2
    have hcard4 : Set.ncard ({0, a, x₁, x₂} : Set K) = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [ha0.symm, hx₁0.symm, hx₂0.symm]),
        Set.ncard_insert_of_notMem (by simp [hx₁a.symm, hx₂a.symm]),
        Set.ncard_pair hx₁₂]
    have hcnt : 4 ≤ diffCount g a b := by
      rw [diffCount_eq_ncard, ← hcard4]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    exact hcnt.trans (diffCount_le_diffUniformity g ha0 b)
  exact le_antisymm hle4 hge4

/-! ### Helper: Explicit 6-Uniform Power Permutation `x ↦ x^7` on `𝔽_{2^7}` -/

private lemma diffUniformity_pow_seven_eq_six {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] (hcardK : Fintype.card K = 2 ^ 7) :
    Function.Bijective (fun x : K ↦ x ^ 7) ∧ diffUniformity (fun x : K ↦ x ^ 7) = 6 := by
  classical
  have : CharP K 2 := charP_two_of_algebra_zmod
  have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hbij : Function.Bijective (fun x : K ↦ x ^ 7) := by
    rw [bijective_pow_iff_coprime (by norm_num : 1 ≤ 7), hcardK]
    decide
  refine ⟨hbij, ?_⟩
  -- Upper bound: (X + 1)^7 + X^7 + C b has degree 6, hence at most 6 roots for every b.
  have hle6 : diffUniformity (fun x : K ↦ x ^ 7) ≤ 6 := by
    rw [diffUniformity_le_iff]
    intro a ha b
    rw [diffCount_pow_eq_one 7 ha b, diffCount_eq_ncard]
    set P : K[X] := X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + C (1 + b / a ^ 7)
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc6 := congrArg (fun Q : K[X] ↦ Q.coeff 6) h0
      simp only [P, coeff_add, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc6
      norm_num at hc6
    have hdegP : P.natDegree ≤ 6 := by
      have hadd := fun {p q : K[X]} (hp : p.natDegree ≤ 6) (hq : q.natDegree ≤ 6) ↦
        (Polynomial.natDegree_add_le p q).trans (max_le hp hq)
      exact hadd (hadd (hadd (hadd (hadd (hadd (by simp) (by simp)) (by simp)) (by simp))
        (by simp)) (by simp)) (by simp)
    have hsub : {x : K | (x + 1) ^ 7 + x ^ 7 = b / a ^ 7}.toFinset ⊆ P.roots.toFinset := by
      intro x hx
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Multiset.mem_toFinset,
        Polynomial.mem_roots hP_ne, Polynomial.IsRoot] at hx ⊢
      have h7 : (x + 1) ^ 7 + x ^ 7 = x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by
        linear_combination
          (x ^ 7 + 3 * x ^ 6 + 10 * x ^ 5 + 17 * x ^ 4 + 17 * x ^ 3 + 10 * x ^ 2 + 3 * x) * h20
      simp only [P, eval_add, eval_pow, eval_X, eval_C]
      rw [h7] at hx
      linear_combination hx + (b / a ^ 7) * h20
    rw [Set.ncard_eq_toFinset_card' _]
    calc
      {x : K | (x + 1) ^ 7 + x ^ 7 = b / a ^ 7}.toFinset.card
          ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 6 := hdegP
  -- Lower bound: find a root α ∈ K of X^7 + X + 1 and exhibit 6 distinct solutions.
  have hge6 : 6 ≤ diffUniformity (fun x : K ↦ x ^ 7) := by
    set p : (ZMod 2)[X] := X ^ 7 + X + 1
    have h2p : (2 : (ZMod 2)[X]) = 0 := by
      rw [← map_ofNat (C (R := ZMod 2)) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
    -- Prove p ∣ X^128 - X in (ZMod 2)[X] by repeated squaring modulo p.
    have hdvd : p ∣ (X ^ 128 - X : (ZMod 2)[X]) := by
      have hsq_mod : ∀ u v : (ZMod 2)[X], p ∣ (u - v) → p ∣ (u ^ 2 - v ^ 2) := by
        intro u v h
        rcases h with ⟨q, hq⟩
        refine ⟨q * (u + v), ?_⟩
        linear_combination (u + v) * hq
      have h7 : p ∣ (X ^ 7 - (X + 1) : (ZMod 2)[X]) :=
        ⟨1, by dsimp only [p]; linear_combination -(X + 1) * h2p⟩
      have h8 : p ∣ (X ^ 8 - (X ^ 2 + X) : (ZMod 2)[X]) := by
        rcases h7 with ⟨q, hq⟩
        refine ⟨X * q, ?_⟩
        linear_combination X * hq
      have h16 : p ∣ (X ^ 16 - (X ^ 4 + X ^ 2) : (ZMod 2)[X]) := by
        have h := hsq_mod _ _ h8
        rcases h with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        linear_combination hq + X ^ 3 * h2p
      have h32 : p ∣ (X ^ 32 - (X ^ 4 + X ^ 2 + X) : (ZMod 2)[X]) := by
        have h := hsq_mod _ _ h16
        rcases h with ⟨q₁, hq₁⟩
        rcases h8 with ⟨q₂, hq₂⟩
        refine ⟨q₁ + q₂, ?_⟩
        linear_combination hq₁ + hq₂ + X ^ 6 * h2p
      have h64 : p ∣ (X ^ 64 - (X ^ 4 + X) : (ZMod 2)[X]) := by
        have h := hsq_mod _ _ h32
        rcases h with ⟨q₁, hq₁⟩
        rcases h8 with ⟨q₂, hq₂⟩
        refine ⟨q₁ + q₂, ?_⟩
        linear_combination hq₁ + hq₂ +
          (X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2) * h2p
      have h128 : p ∣ (X ^ 128 - X : (ZMod 2)[X]) := by
        have h := hsq_mod _ _ h64
        rcases h with ⟨q₁, hq₁⟩
        rcases h8 with ⟨q₂, hq₂⟩
        refine ⟨q₁ + q₂, ?_⟩
        linear_combination hq₁ + hq₂ + (X ^ 5 + X ^ 2) * h2p
      exact h128
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hsplits_big : Splits (map (algebraMap (ZMod 2) K) (X ^ 128 - X : (ZMod 2)[X])) := by
      have h := FiniteField.splits_X_pow_card_sub_X (p := 2) (K := K)
      rw [hcardK] at h
      simpa using h
    have hbig_ne : map (algebraMap (ZMod 2) K) (X ^ 128 - X : (ZMod 2)[X]) ≠ 0 := by
      intro h0
      have hc1 := congrArg (fun Q : K[X] ↦ Q.coeff 1) h0
      simp at hc1
    have hsplits_p : Splits (map (algebraMap (ZMod 2) K) p) :=
      hsplits_big.of_dvd hbig_ne (Polynomial.map_dvd (algebraMap (ZMod 2) K) hdvd)
    have hdeg_p : (map (algebraMap (ZMod 2) K) p).degree ≠ 0 := by
      have hnat : (map (algebraMap (ZMod 2) K) p).natDegree = 7 := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) K).injective]
        dsimp only [p]
        compute_degree!
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    rcases hsplits_p.exists_eval_eq_zero hdeg_p with ⟨α, hα_root⟩
    have hα : α ^ 7 + α + 1 = 0 := by
      simpa [p] using hα_root
    -- Prove α generates 6 pairwise distinct roots of (x + 1)^7 + x^7 = b.
    have hα0 : α ≠ 0 := by intro h; rw [h] at hα; norm_num at hα
    have hα1 : α ≠ 1 := by
      intro h; rw [h] at hα
      have : (1 : K) = 0 := by linear_combination hα - h20
      exact one_ne_zero this
    have hα2 : α ^ 2 + α + 1 ≠ 0 := by
      intro h
      have h3 : α ^ 3 = 1 := by
        have hfac : (α + 1) * (α ^ 2 + α + 1) = α ^ 3 + 1 := by linear_combination (α ^ 2 + α) * h20
        rw [h, mul_zero] at hfac
        exact (eq_of_add_eq_zero_charTwo hfac.symm)
      have h7 : α ^ 7 = α := by
        calc α ^ 7 = (α ^ 3) ^ 2 * α := by ring
          _ = α := by rw [h3]; ring
      rw [h7] at hα
      have : (1 : K) = 0 := by linear_combination hα - α * h20
      exact one_ne_zero this
    have hα3 : α ^ 3 + α + 1 ≠ 0 := by
      intro h
      have h6 : α ^ 6 = α ^ 2 + 1 := by
        have hsq : (α ^ 3) ^ 2 = (α + 1) ^ 2 := congrArg (· ^ 2) (eq_of_add_eq_zero_charTwo
          (by linear_combination h))
        linear_combination hsq + α * h20
      have h7 : α ^ 7 = 1 := by
        have hmul : α ^ 7 = α * α ^ 6 := by ring
        rw [hmul, h6]
        linear_combination h - h20
      rw [h7] at hα
      have : α = 0 := by linear_combination hα - h20
      exact hα0 this
    have hα3_ne1 : α ^ 3 + 1 ≠ 0 := by
      have hfac : α ^ 3 + 1 = (α + 1) * (α ^ 2 + α + 1) := by linear_combination -(α ^ 2 + α) * h20
      rw [hfac]
      exact mul_ne_zero (fun h ↦ hα1 (eq_of_add_eq_zero_charTwo h)) hα2
    have hα3_ne_α : α ^ 3 + α ≠ 0 := by
      have hfac : α ^ 3 + α = α * (α + 1) ^ 2 := by linear_combination -α ^ 2 * h20
      rw [hfac]
      exact mul_ne_zero hα0 (pow_ne_zero 2 fun h ↦ hα1 (eq_of_add_eq_zero_charTwo h))
    set x₁ : K := α
    set x₂ : K := α + 1
    set x₃ : K := α ^ 3
    set x₄ : K := α ^ 3 + 1
    set x₅ : K := α ^ 3 + α
    set x₆ : K := α ^ 3 + α + 1
    set b : K := α ^ 6 + α ^ 5 + α ^ 4 + α ^ 3 + α ^ 2 + α + 1
    have h7_form : ∀ x : K, (x + 1) ^ 7 + x ^ 7 = x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 :=
      fun x ↦ by
        linear_combination
          (x ^ 7 + 3 * x ^ 6 + 10 * x ^ 5 + 17 * x ^ 4 + 17 * x ^ 3 + 10 * x ^ 2 + 3 * x) * h20
    have hpair_sol : ∀ x : K, (x + 1) ^ 7 + x ^ 7 = b → ((x + 1) + 1) ^ 7 + (x + 1) ^ 7 = b := by
      intro x hx
      rw [add_assoc, add_self_eq_zero_charTwo, add_zero, add_comm]
      exact hx
    have hs1 : (x₁ + 1) ^ 7 + x₁ ^ 7 = b := h7_form α
    have hs2 : (x₂ + 1) ^ 7 + x₂ ^ 7 = b := hpair_sol x₁ hs1
    have hs3 : (x₃ + 1) ^ 7 + x₃ ^ 7 = b := by
      rw [h7_form]
      change (α ^ 3) ^ 6 + (α ^ 3) ^ 5 + (α ^ 3) ^ 4 + (α ^ 3) ^ 3 + (α ^ 3) ^ 2 + α ^ 3 + 1 = b
      have hα7 : α ^ 7 = α + 1 := eq_of_add_eq_zero_charTwo (by linear_combination hα)
      have h9 : α ^ 9 = α ^ 3 + α ^ 2 := by
        calc α ^ 9 = α ^ 2 * α ^ 7 := by ring
          _ = α ^ 2 * (α + 1) := by rw [hα7]
          _ = α ^ 3 + α ^ 2 := by ring
      have h12 : α ^ 12 = α ^ 6 + α ^ 5 := by
        calc α ^ 12 = α ^ 5 * α ^ 7 := by ring
          _ = α ^ 5 * (α + 1) := by rw [hα7]
          _ = α ^ 6 + α ^ 5 := by ring
      have h15 : α ^ 15 = α ^ 3 + α := by
        calc α ^ 15 = α * (α ^ 7) ^ 2 := by ring
          _ = α * (α + 1) ^ 2 := by rw [hα7]
          _ = α ^ 3 + α := by linear_combination α ^ 2 * h20
      have h18 : α ^ 18 = α ^ 6 + α ^ 4 := by
        calc α ^ 18 = α ^ 4 * (α ^ 7) ^ 2 := by ring
          _ = α ^ 4 * (α + 1) ^ 2 := by rw [hα7]
          _ = α ^ 6 + α ^ 4 := by linear_combination α ^ 5 * h20
      have hpow : (α ^ 3) ^ 6 + (α ^ 3) ^ 5 + (α ^ 3) ^ 4 + (α ^ 3) ^ 3 + (α ^ 3) ^ 2 + α ^ 3 + 1 =
          α ^ 18 + α ^ 15 + α ^ 12 + α ^ 9 + α ^ 6 + α ^ 3 + 1 := by ring
      rw [hpow, h18, h15, h12, h9]
      linear_combination (α ^ 6 + α ^ 3) * h20
    have hs4 : (x₄ + 1) ^ 7 + x₄ ^ 7 = b := hpair_sol x₃ hs3
    have hs5 : (x₅ + 1) ^ 7 + x₅ ^ 7 = b := by
      rw [h7_form]
      have hα7 : α ^ 7 = α + 1 := eq_of_add_eq_zero_charTwo (by linear_combination hα)
      have h8 : α ^ 8 = α ^ 2 + α := by
        calc α ^ 8 = α * α ^ 7 := by ring
          _ = α * (α + 1) := by rw [hα7]
          _ = α ^ 2 + α := by ring
      have h9 : α ^ 9 = α ^ 3 + α ^ 2 := by
        calc α ^ 9 = α ^ 2 * α ^ 7 := by ring
          _ = α ^ 2 * (α + 1) := by rw [hα7]
          _ = α ^ 3 + α ^ 2 := by ring
      have h10 : α ^ 10 = α ^ 4 + α ^ 3 := by
        calc α ^ 10 = α ^ 3 * α ^ 7 := by ring
          _ = α ^ 3 * (α + 1) := by rw [hα7]
          _ = α ^ 4 + α ^ 3 := by ring
      have h12 : α ^ 12 = α ^ 6 + α ^ 5 := by
        calc α ^ 12 = α ^ 5 * α ^ 7 := by ring
          _ = α ^ 5 * (α + 1) := by rw [hα7]
          _ = α ^ 6 + α ^ 5 := by ring
      have hx2 : x₅ ^ 2 = α ^ 6 + α ^ 2 := by
        change (α ^ 3 + α) ^ 2 = α ^ 6 + α ^ 2
        linear_combination α ^ 4 * h20
      have hx3 : x₅ ^ 3 = α ^ 5 + α ^ 2 + α + 1 := by
        have h1 : x₅ ^ 3 = α ^ 9 + α ^ 7 + α ^ 5 + α ^ 3 := by
          calc x₅ ^ 3 = x₅ * x₅ ^ 2 := by ring
            _ = (α ^ 3 + α) * (α ^ 6 + α ^ 2) := by rw [hx2]
            _ = α ^ 9 + α ^ 7 + α ^ 5 + α ^ 3 := by ring
        rw [h1, h9, hα7]
        linear_combination α ^ 3 * h20
      have hx4 : x₅ ^ 4 = α ^ 6 + α ^ 5 + α ^ 4 := by
        calc x₅ ^ 4 = (x₅ ^ 2) ^ 2 := by ring
          _ = (α ^ 6 + α ^ 2) ^ 2 := by rw [hx2]
          _ = α ^ 12 + α ^ 4 := by linear_combination α ^ 8 * h20
          _ = α ^ 6 + α ^ 5 + α ^ 4 := by rw [h12]
      have hx5 : x₅ ^ 5 = α ^ 6 + α ^ 5 + α ^ 3 + α := by
        have h1 : x₅ ^ 5 = α ^ 9 + α ^ 8 + 2 * α ^ 7 + α ^ 6 + α ^ 5 := by
          calc x₅ ^ 5 = x₅ * x₅ ^ 4 := by ring
            _ = (α ^ 3 + α) * (α ^ 6 + α ^ 5 + α ^ 4) := by rw [hx4]
            _ = α ^ 9 + α ^ 8 + 2 * α ^ 7 + α ^ 6 + α ^ 5 := by ring
        rw [h1, h9, h8]
        linear_combination (α ^ 7 + α ^ 2) * h20
      have hx6 : x₅ ^ 6 = α ^ 3 + α ^ 2 + 1 := by
        calc x₅ ^ 6 = (x₅ ^ 3) ^ 2 := by ring
          _ = (α ^ 5 + α ^ 2 + α + 1) ^ 2 := by rw [hx3]
          _ = α ^ 10 + α ^ 4 + α ^ 2 + 1 := by
            linear_combination (α ^ 7 + α ^ 6 + α ^ 5 + α ^ 3 + α ^ 2 + α) * h20
          _ = α ^ 3 + α ^ 2 + 1 := by rw [h10]; linear_combination α ^ 4 * h20
      rw [hx6, hx5, hx4, hx3, hx2]
      change α ^ 3 + α ^ 2 + 1 + (α ^ 6 + α ^ 5 + α ^ 3 + α) + (α ^ 6 + α ^ 5 + α ^ 4) +
        (α ^ 5 + α ^ 2 + α + 1) + (α ^ 6 + α ^ 2) + (α ^ 3 + α) + 1 = b
      linear_combination (α ^ 6 + α ^ 5 + α ^ 3 + α ^ 2 + α + 1) * h20
    have hs6 : (x₆ + 1) ^ 7 + x₆ ^ 7 = b := hpair_sol x₅ hs5
    -- Pairwise distinctness of x₁..x₆.
    have hne : ∀ u v : K, u + v ≠ 0 → u ≠ v := fun u v h hEq ↦
      h (by rw [hEq, add_self_eq_zero_charTwo])
    have h12 : x₁ ≠ x₂ := hne _ _ (by
      change α + (α + 1) ≠ 0
      rw [← add_assoc, add_self_eq_zero_charTwo, zero_add]; exact one_ne_zero)
    have h13 : x₁ ≠ x₃ := hne _ _ (by change α + α ^ 3 ≠ 0; rw [add_comm]; exact hα3_ne_α)
    have h14 : x₁ ≠ x₄ := hne _ _ (by
      change α + (α ^ 3 + 1) ≠ 0
      have : α + (α ^ 3 + 1) = α ^ 3 + α + 1 := by ring
      rw [this]; exact hα3)
    have h15 : x₁ ≠ x₅ := hne _ _ (by
      change α + (α ^ 3 + α) ≠ 0
      have : α + (α ^ 3 + α) = α ^ 3 := by linear_combination α * h20
      rw [this]; exact pow_ne_zero 3 hα0)
    have h16 : x₁ ≠ x₆ := hne _ _ (by
      change α + (α ^ 3 + α + 1) ≠ 0
      have : α + (α ^ 3 + α + 1) = α ^ 3 + 1 := by linear_combination α * h20
      rw [this]; exact hα3_ne1)
    have h23 : x₂ ≠ x₃ := hne _ _ (by
      change α + 1 + α ^ 3 ≠ 0
      have : α + 1 + α ^ 3 = α ^ 3 + α + 1 := by ring
      rw [this]; exact hα3)
    have h24 : x₂ ≠ x₄ := hne _ _ (by
      change α + 1 + (α ^ 3 + 1) ≠ 0
      have : α + 1 + (α ^ 3 + 1) = α ^ 3 + α := by linear_combination h20
      rw [this]; exact hα3_ne_α)
    have h25 : x₂ ≠ x₅ := hne _ _ (by
      change α + 1 + (α ^ 3 + α) ≠ 0
      have : α + 1 + (α ^ 3 + α) = α ^ 3 + 1 := by linear_combination α * h20
      rw [this]; exact hα3_ne1)
    have h26 : x₂ ≠ x₆ := hne _ _ (by
      change α + 1 + (α ^ 3 + α + 1) ≠ 0
      have : α + 1 + (α ^ 3 + α + 1) = α ^ 3 := by linear_combination (α + 1) * h20
      rw [this]; exact pow_ne_zero 3 hα0)
    have h34 : x₃ ≠ x₄ := hne _ _ (by
      change α ^ 3 + (α ^ 3 + 1) ≠ 0
      rw [← add_assoc, add_self_eq_zero_charTwo, zero_add]; exact one_ne_zero)
    have h35 : x₃ ≠ x₅ := hne _ _ (by
      change α ^ 3 + (α ^ 3 + α) ≠ 0
      rw [← add_assoc, add_self_eq_zero_charTwo, zero_add]; exact hα0)
    have h36 : x₃ ≠ x₆ := hne _ _ (by
      change α ^ 3 + (α ^ 3 + α + 1) ≠ 0
      have : α ^ 3 + (α ^ 3 + α + 1) = α + 1 := by linear_combination α ^ 3 * h20
      rw [this]; exact fun h ↦ hα1 (eq_of_add_eq_zero_charTwo h))
    have h45 : x₄ ≠ x₅ := hne _ _ (by
      change α ^ 3 + 1 + (α ^ 3 + α) ≠ 0
      have : α ^ 3 + 1 + (α ^ 3 + α) = α + 1 := by linear_combination α ^ 3 * h20
      rw [this]; exact fun h ↦ hα1 (eq_of_add_eq_zero_charTwo h))
    have h46 : x₄ ≠ x₆ := hne _ _ (by
      change α ^ 3 + 1 + (α ^ 3 + α + 1) ≠ 0
      have : α ^ 3 + 1 + (α ^ 3 + α + 1) = α := by linear_combination (α ^ 3 + 1) * h20
      rw [this]; exact hα0)
    have h56 : x₅ ≠ x₆ := hne _ _ (by
      change α ^ 3 + α + (α ^ 3 + α + 1) ≠ 0
      rw [← add_assoc, add_self_eq_zero_charTwo, zero_add]; exact one_ne_zero)
    have hsub : ({x₁, x₂, x₃, x₄, x₅, x₆} : Set K) ⊆ {x : K | (x + 1) ^ 7 + x ^ 7 = b} := by
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hs1
      · exact hs2
      · exact hs3
      · exact hs4
      · exact hs5
      · exact hs6
    have hcard6 : Set.ncard ({x₁, x₂, x₃, x₄, x₅, x₆} : Set K) = 6 := by
      rw [Set.ncard_insert_of_notMem (by simp [h12, h13, h14, h15, h16]),
        Set.ncard_insert_of_notMem (by simp [h23, h24, h25, h26]),
        Set.ncard_insert_of_notMem (by simp [h34, h35, h36]),
        Set.ncard_insert_of_notMem (by simp [h45, h46]),
        Set.ncard_pair h56]
    have hcnt : 6 ≤ diffCount (fun x : K ↦ x ^ 7) 1 b := by
      rw [diffCount_eq_ncard, ← hcard6]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    exact hcnt.trans (diffCount_le_diffUniformity (fun x : K ↦ x ^ 7) one_ne_zero b)
  exact le_antisymm hle6 hge6

/-! ### Public Non-Vacuity Witnesses for Every Headline Theorem -/

/-- Joint non-vacuity witness for Lemma 3.1, Dobbertin's APN theorem, and
bijectivity on `𝔽_{2^3} ⊂ 𝔽_{2^{15}}`. -/
theorem witness_dobbertin_special_eq_and_apn :
    ∃ (K L : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K)
      (_ : Field L) (_ : Fintype L) (_ : Algebra (ZMod 2) L) (_ : Algebra K L),
      Fintype.card K = 2 ^ 3 ∧ Fintype.card L = 2 ^ (5 * 3) ∧
      (∃ x : L, x ∉ Set.range (algebraMap K L) ∧
        (x + 1) ^ dobbertinExp 3 + x ^ dobbertinExp 3 ≠ algebraMap K L 1) ∧
      Function.Bijective (fun x : L ↦ x ^ dobbertinExp 3) ∧
      IsAPN (fun x : L ↦ x ^ dobbertinExp 3) := by
  rcases exists_tower 3 (by norm_num) with
    ⟨K, L, hFK, hFinK, hAK, hFL, hFinL, hAL, hAKL, hcardK, hcardL⟩
  have : CharP L 2 := charP_two_of_algebra_zmod
  have hex : ∃ x : L, x ∉ Set.range (algebraMap K L) := by
    by_contra h
    push Not at h
    have hcard_eq : Fintype.card K = Fintype.card L :=
      Fintype.card_of_bijective ⟨(algebraMap K L).injective, h⟩
    rw [hcardK, hcardL] at hcard_eq
    norm_num at hcard_eq
  rcases hex with ⟨x, hx⟩
  exact ⟨K, L, hFK, hFinK, hAK, hFL, hFinL, hAL, hAKL, hcardK, hcardL,
    ⟨x, hx, dobbertin_special_eq_no_solution hcardK hcardL one_ne_zero hx⟩,
    (dobbertin_bijective_iff (by norm_num) hcardL).mpr (by decide),
    dobbertin_isAPN (by norm_num) hcardK hcardL⟩

/-- Joint non-vacuity witness for Theorem 3.2(i) (4-uniform case) on `𝔽_{2^3} ⊂ 𝔽_{2^{15}}`,
using the explicit differentially `4`-uniform permutation `g = Equiv.swap 0 1 ∘ (·^3)`. -/
theorem witness_theorem_cons_four :
    ∃ (K L : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K)
      (_ : Field L) (_ : Fintype L) (_ : Algebra (ZMod 2) L) (_ : Algebra K L)
      (g : K → K),
      Fintype.card K = 2 ^ 3 ∧ Fintype.card L = 2 ^ (5 * 3) ∧
      Function.Bijective g ∧ diffUniformity g = 4 ∧
      Function.Bijective (dobbertinModified K L 3 g) ∧
      diffUniformity (dobbertinModified K L 3 g) = 4 := by
  rcases exists_tower 3 (by norm_num) with
    ⟨K, L, hFK, hFinK, hAK, hFL, hFinL, hAL, hAKL, hcardK, hcardL⟩
  have : CharP L 2 := charP_two_of_algebra_zmod
  have hodd3 : Odd 3 := by decide
  classical
  have ⟨hg_bij, hg4⟩ := diffUniformity_swap_cube_eq_four (K := K) (k := 3)
    hodd3 (by norm_num) hcardK
  have ⟨hf_bij, hf4⟩ := theorem_cons_four (K := K) (L := L) hodd3 hcardK hcardL hg_bij hg4
  exact ⟨K, L, hFK, hFinK, hAK, hFL, hFinL, hAL, hAKL, _, hcardK, hcardL,
    hg_bij, hg4, hf_bij, hf4⟩

/-- Joint non-vacuity witness for Theorem 3.2(ii) and Corollary 3.4(ii) (`6`-uniform case) on
`𝔽_{2^7} ⊂ 𝔽_{2^{35}}`, using the explicit differentially `6`-uniform power permutation
`g(x) = x^7` (`m = 3`, `gcd(7, 3) = 1`). -/
theorem witness_theorem_cons_six_and_cor_power_six :
    ∃ (K L : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K)
      (_ : Field L) (_ : Fintype L) (_ : Algebra (ZMod 2) L) (_ : Algebra K L),
      Fintype.card K = 2 ^ 7 ∧ Fintype.card L = 2 ^ (5 * 7) ∧
      Function.Bijective (fun x : K ↦ x ^ (2 ^ 3 - 1)) ∧
      diffUniformity (fun x : K ↦ x ^ (2 ^ 3 - 1)) = 6 ∧
      Function.Bijective (dobbertinModified K L 7 (fun x : K ↦ x ^ (2 ^ 3 - 1))) ∧
      diffUniformity (dobbertinModified K L 7 (fun x : K ↦ x ^ (2 ^ 3 - 1))) = 6 := by
  rcases exists_tower 7 (by norm_num) with
    ⟨K, L, hFK, hFinK, hAK, hFL, hFinL, hAL, hAKL, hcardK, hcardL⟩
  have : CharP L 2 := charP_two_of_algebra_zmod
  have ⟨hg_bij, hg6⟩ := diffUniformity_pow_seven_eq_six (K := K) hcardK
  have ⟨hf_bij, hf6⟩ := corollary_power_six (K := K) (L := L) (k := 7) (m := 3)
    (by decide) (by norm_num) (by decide) hcardK hcardL
    (AffineEquiv.refl (ZMod 2) K) (AffineEquiv.refl (ZMod 2) K) hg6
  exact ⟨K, L, hFK, hFinK, hAK, hFL, hFinL, hAL, hAKL, hcardK, hcardL,
    hg_bij, hg6, hf_bij, hf6⟩

/-- Joint non-vacuity witness for Corollary 3.5 (all three APN families `m = k - 1, (k+1)/2, 2`)
and Proposition 3.7(i)–(iii) on `𝔽_{2^5} ⊂ 𝔽_{2^{25}}`. -/
theorem witness_corollary_diff4_and_prop_deg :
    ∃ (K L : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K)
      (_ : Field L) (_ : Fintype L) (_ : Algebra (ZMod 2) L) (_ : Algebra K L)
      (L₁ L₂ : K ≃ᵃ[ZMod 2] K),
      Fintype.card K = 2 ^ 5 ∧ Fintype.card L = 2 ^ (5 * 5) ∧
      (let g₁ := fun x : K ↦ L₁ ((L₂ x) ^ (2 ^ (5 - 1) - 1))
       Function.Bijective (dobbertinModified K L 5 g₁) ∧
       diffUniformity (dobbertinModified K L 5 g₁) ≤ 4 ∧
       algDeg (dobbertinModified K L 5 g₁) = 24) ∧
      (let g₂ := fun x : K ↦ L₁ ((L₂ x) ^ (2 ^ ((5 + 1) / 2) - 1))
       Function.Bijective (dobbertinModified K L 5 g₂) ∧
       diffUniformity (dobbertinModified K L 5 g₂) ≤ 4 ∧
       23 ≤ algDeg (dobbertinModified K L 5 g₂) ∧ algDeg (dobbertinModified K L 5 g₂) ≤ 24) ∧
      (let g₃ := fun x : K ↦ L₁ ((L₂ x) ^ (2 ^ 2 - 1))
       algDeg (fun x : K ↦ g₃ x + x ^ 3) = 2 ∧
       Function.Bijective (dobbertinModified K L 5 g₃) ∧
       diffUniformity (dobbertinModified K L 5 g₃) ≤ 4 ∧
       22 ≤ algDeg (dobbertinModified K L 5 g₃) ∧ algDeg (dobbertinModified K L 5 g₃) ≤ 24) := by
  rcases exists_tower 5 (by norm_num) with
    ⟨K, L, hFK, hFinK, hAK, hFL, hFinL, hAL, hAKL, hcardK, hcardL⟩
  have : CharP L 2 := charP_two_of_algebra_zmod
  rcases exists_affineEquiv_deg_add_cube_eq_two (K := K) (k := 5) (by norm_num) hcardK with
    ⟨L₁, L₂, hdeg3⟩
  have hc1 := corollary_diff4_k_sub_one (K := K) (L := L) (k := 5)
    (by decide) (by norm_num) hcardK hcardL L₁ L₂
  have hc2 := corollary_diff4_half_succ (K := K) (L := L) (k := 5)
    (by decide) hcardK hcardL L₁ L₂
  have hc3 := corollary_diff4_two (K := K) (L := L) (k := 5)
    (by decide) hcardK hcardL L₁ L₂
  have hd1 := prop_deg_k_sub_one (K := K) (L := L) (k := 5)
    (by decide) (by norm_num) hcardK hcardL L₁ L₂
  have hd2 := prop_deg_half_succ (K := K) (L := L) (k := 5)
    (by decide) (by norm_num) hcardK hcardL L₁ L₂
  have hd3 := prop_deg_two (K := K) (L := L) (k := 5)
    (by decide) (by norm_num) hcardK hcardL L₁ L₂ hdeg3
  exact ⟨K, L, hFK, hFinK, hAK, hFL, hFinL, hAL, hAKL, L₁, L₂, hcardK, hcardL,
    ⟨hc1.1, hc1.2, hd1⟩, ⟨hc2.1, hc2.2, hd2.1, hd2.2⟩, ⟨hdeg3, hc3.1, hc3.2, hd3.1, hd3.2⟩⟩

/-- Joint non-vacuity witness for Lemma 3.8 and Proposition 3.9 in both the odd case
(`k = 3`, `𝔽_{2^3} ⊂ 𝔽_{2^{15}}`) and the even case (`k = 2`, `𝔽_{2^2} ⊂ 𝔽_{2^{10}}`). -/
theorem witness_prop_nonlinearity_odd_and_even :
    (∃ (K L : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K)
      (_ : Field L) (_ : Fintype L) (_ : Algebra (ZMod 2) L) (_ : Algebra K L),
      Fintype.card K = 2 ^ 3 ∧ Fintype.card L = 2 ^ (5 * 3) ∧
      (2 : ℝ) ^ (15 - 1) - (2 : ℝ) ^ (((3 * 15 - 3 : ℕ) : ℝ) / 4) -
        (2 : ℝ) ^ (((3 - 1 : ℕ) : ℝ) / 2) - (2 : ℝ) ^ (3 - 1) ≤
        nonlinearity (dobbertinModified K L 3 (fun x : K ↦ x ^ 3 + 1))) ∧
    (∃ (K L : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K)
      (_ : Field L) (_ : Fintype L) (_ : Algebra (ZMod 2) L) (_ : Algebra K L),
      Fintype.card K = 2 ^ 2 ∧ Fintype.card L = 2 ^ (5 * 2) ∧
      (2 : ℝ) ^ (10 - 1) - (2 : ℝ) ^ (((3 * 10 - 2 : ℕ) : ℝ) / 4) -
        (2 : ℝ) ^ ((2 : ℝ) / 2) - (2 : ℝ) ^ (2 - 1) ≤
        nonlinearity (dobbertinModified K L 2 (fun x : K ↦ x ^ 3 + 1))) := by
  constructor
  · rcases exists_tower 3 (by norm_num) with
      ⟨K, L, hFK, hFinK, hAK, hFL, hFinL, hAL, hAKL, hcardK, hcardL⟩
    exact ⟨K, L, hFK, hFinK, hAK, hFL, hFinL, hAL, hAKL, hcardK, hcardL,
      prop_nonlinearity_odd (K := K) (L := L) (k := 3) (by decide) hcardK hcardL _⟩
  · rcases exists_tower 2 (by norm_num) with
      ⟨K, L, hFK, hFinK, hAK, hFL, hFinL, hAL, hAKL, hcardK, hcardL⟩
    exact ⟨K, L, hFK, hFinK, hAK, hFL, hFinL, hAL, hAKL, hcardK, hcardL,
      prop_nonlinearity_even (K := K) (L := L) (k := 2) (by norm_num) (by decide) hcardK hcardL _⟩

/-- Joint non-vacuity witness for all four boundary counterexamples documented in
`Papers/arxiv_2103_10687/README.md`. -/
theorem witness_boundary_counterexamples :
    (∃ (K L : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2)
      (_ : Field L) (_ : Fintype L) (_ : Algebra K L) (_ : CharP L 2),
      Function.Bijective (fun x : K ↦ x ^ 3) ∧ IsAPN (fun x : K ↦ x ^ 3) ∧
      diffUniformity (dobbertinModified K L 3 (fun x : K ↦ x ^ 3)) = 2 ∧
      diffUniformity (dobbertinModified K L 3 (fun x : K ↦ x ^ 3)) ≠ 4) ∧
    (∃ (K L : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2)
      (_ : Field L) (_ : Fintype L) (_ : Algebra K L) (_ : CharP L 2),
      IsAPN (fun x : K ↦ x ^ (2 ^ 0 - 1)) ∧
      ¬ Function.Bijective (dobbertinModified K L 1 (fun x : K ↦ x ^ (2 ^ 0 - 1)))) ∧
    (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2),
      hasTermOfAlgDeg (fun x : F ↦ 1 + x ^ (2 ^ 3 - 1)) (3 - 3) ∧
      ∀ s : ℕ, twoWeight s = 3 → ∑ x : F, (1 + x ^ (2 ^ 3 - 1)) * x ^ s = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases exists_tower 3 (by norm_num) with
      ⟨K, L, hFK, hFinK, hAK, hFL, hFinL, hAL, hAKL, hcardK, hcardL⟩
    have : CharP K 2 := charP_two_of_algebra_zmod
    have : CharP L 2 := charP_two_of_algebra_zmod
    have h := theorem_cons_apn_exact_four_counterexample (K := K) (L := L) (k := 3)
      (by decide) hcardK hcardL
    exact ⟨K, L, hFK, hFinK, inferInstance, hFL, hFinL, hAKL, inferInstance, h⟩
  · rcases exists_tower 1 (by norm_num) with
      ⟨K, L, hFK, hFinK, hAK, hFL, hFinL, hAL, hAKL, hcardK, hcardL⟩
    have : CharP K 2 := charP_two_of_algebra_zmod
    have : CharP L 2 := charP_two_of_algebra_zmod
    have h := corollary_power_m_zero_counterexample (K := K) (L := L) hcardK hcardL
    exact ⟨K, L, hFK, hFinK, inferInstance, hFL, hFinL, hAKL, inferInstance, h.2.2⟩
  · rcases exists_tower 3 (by norm_num) with
      ⟨K, _, hFK, hFinK, hAK, _, _, _, _, hcardK, _⟩
    have : CharP K 2 := charP_two_of_algebra_zmod
    have h := lemma_deg_boundary_counterexample (F := K) (n := 3) (by norm_num) hcardK
    exact ⟨K, hFK, hFinK, inferInstance, h⟩

end Papers.arxiv_2103_10687
