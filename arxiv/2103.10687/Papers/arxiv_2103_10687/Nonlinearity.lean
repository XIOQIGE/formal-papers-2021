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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2103_10687.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Papers.arxiv_2103_10687.DobbertinAPN

/-!
# Lemma 3.8 and Proposition 3.9 (Nonlinearity Bounds) for arXiv:2103.10687

This module formalizes the nonlinearity lower bounds from Section 3 of Yan-Ping Wang, WeiGuo Zhang,
and Zhengbang Zha, *"Low differentially uniform permutations from Dobbertin APN function over
$\mathbb{F}_{2^n}$"* (`arXiv:2103.10687`), proving Carlet's 2018 bound for APN power functions
unconditionally under standard Lean axioms.

## Main results

- `sum_walshTransformInt_pow_four_le_of_isAPN`: fourth Walsh moment bound
  `∑_{u, v ≠ 0} (f^𝒲(u, v))^4 ≤ 2 * |F|^3 * (|F| - 1)` for any APN function `f`.
- `walshTransformInt_cube_sq_le_odd`, `walshTransformInt_cube_sq_le_even`: Gold cubic Walsh
  transform bounds `|∑_{x ∈ 𝔽_{2^k}} (-1)^{Tr(ux + vx^3)}|^2 ≤ 2^(k + 1)` (`k` odd) and
  `≤ 2^(k + 2)` (`k` even) for all `v ≠ 0`.
- `apn_pow_nonlinearity_ge_odd`, `apn_pow_nonlinearity_ge_even`: **Lemma 3.8** (`\label{lem:NL}`,
  Carlet 2018), proved unconditionally.
- `prop_nonlinearity_odd`, `prop_nonlinearity_even`: **Proposition 3.9**,
  handling both `Tr_{L/K}(v) = 0` (exact cancellation of the two subfield sums) and
  `Tr_{L/K}(v) ≠ 0` (Gold cubic bound + triangle inequality).
-/

public section

namespace Papers.arxiv_2103_10687

open Polynomial

/-! ### Additive Character Sums and Trace Identities over Characteristic-2 Finite Fields -/

private def charTwoSign (z : ZMod 2) : ℤ :=
  (-1 : ℤ) ^ z.val

private lemma charTwoSign_zero : charTwoSign 0 = 1 := by decide

private lemma charTwoSign_one : charTwoSign 1 = -1 := by decide

private lemma charTwoSign_add (a b : ZMod 2) :
    charTwoSign (a + b) = charTwoSign a * charTwoSign b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma abs_charTwoSign (a : ZMod 2) : |charTwoSign a| = 1 := by
  fin_cases a <;> decide

private lemma absTrace_surj_one {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = 2 ^ n) :
    ∃ y : F, absTrace F y = 1 := by
  have : CharP F 2 := charP_two_of_algebra_zmod
  have hfin : Module.finrank (ZMod 2) F = n := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [ZMod.card, hcard] at hc
    exact Nat.pow_right_injective (by norm_num) hc.symm
  by_contra h
  push Not at h
  have hall0 : ∀ y : F, absTrace F y = 0 := by
    intro y
    have hy := h y
    generalize absTrace F y = z at hy ⊢
    fin_cases z
    · rfl
    · exact (hy rfl).elim
  set P : F[X] := ∑ i ∈ Finset.range n, X ^ (2 ^ i)
  have hdeg : P.natDegree < Fintype.card F := by
    have hle : P.natDegree ≤ 2 ^ n - 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
      dsimp only [Function.comp_apply]
      rw [Polynomial.natDegree_X_pow]
      have hlt : 2 ^ i < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (Finset.mem_range.mp hi)
      omega
    rw [hcard]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  have heval : ∀ y : F, P.eval y = 0 := by
    intro y
    rw [← coe_evalRingHom, map_sum]
    have htr := algebraMap_relTrace_eq_sum_pow (K := ZMod 2) (L := F) y
    rw [hfin] at htr
    simp only [Nat.card_eq_fintype_card, ZMod.card] at htr
    have hsum : ∑ i ∈ Finset.range n, (evalRingHom y) (X ^ (2 ^ i)) =
        ∑ i ∈ Finset.range n, y ^ (2 ^ i) :=
      Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hsum, ← htr, hall0 y, map_zero]
  have hP0 : P = 0 := by
    have hpr := polyRepr_eq_of_eval (fun _ : F ↦ (0 : F)) P
      (fun i hi ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg hi)) heval
    have hpr0 : polyRepr (fun _ : F ↦ (0 : F)) = 0 := by
      simpa using polyRepr_monomial (F := F) (0 : F) (e := 0) Fintype.card_pos
    exact hpr.symm.trans hpr0
  have hc1 := congrArg (fun Q : F[X] ↦ Q.coeff 1) hP0
  rw [coeff_zero, ← lcoeff_apply, map_sum] at hc1
  have hsum1 : ∑ i ∈ Finset.range n, (lcoeff F 1) (X ^ (2 ^ i)) = (1 : F) := by
    rw [Finset.sum_eq_single 0]
    · simp [lcoeff_apply]
    · intro i _ hi0
      simp only [lcoeff_apply, coeff_X_pow]
      have hne : (1 : ℕ) ≠ 2 ^ i := by
        have hge : 2 ≤ 2 ^ i := by
          calc
            2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hi0)
        omega
      rw [ite_eq_right (fun h ↦ (hne h).elim)]
    · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
  rw [hsum1] at hc1
  exact one_ne_zero hc1

private lemma sum_charTwoSign_absTrace_mul {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    [DecidableEq F] {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = 2 ^ n) (a : F) :
    (∑ x : F, charTwoSign (absTrace F (a * x))) =
      if a = 0 then (Fintype.card F : ℤ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [charTwoSign_zero]
  · rw [ite_eq_right (fun h ↦ (ha h).elim)]
    rcases absTrace_surj_one hn hcard with ⟨y, hy⟩
    set z : F := y / a
    have haz : absTrace F (a * z) = 1 := by
      rw [show a * z = y by exact mul_div_cancel₀ y ha, hy]
    set S : ℤ := ∑ x : F, charTwoSign (absTrace F (a * x))
    have hshift : S = -S := by
      calc
        S = ∑ x : F, charTwoSign (absTrace F (a * (x + z))) :=
          (Fintype.sum_equiv (Equiv.addRight z) _ _ fun _ ↦ rfl).symm
        _ = ∑ x : F, charTwoSign (absTrace F (a * x)) * (-1) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [mul_add, map_add, charTwoSign_add, haz, charTwoSign_one]
        _ = -S := by rw [← Finset.sum_mul]; ring
    linarith

private lemma absTrace_sq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n : ℕ} (hcard : Fintype.card F = 2 ^ n) (x : F) :
    absTrace F (x ^ 2) = absTrace F x := by
  have hfin : Module.finrank (ZMod 2) F = n := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [ZMod.card, hcard] at hc
    exact Nat.pow_right_injective (by norm_num) hc.symm
  apply (algebraMap (ZMod 2) F).injective
  rw [algebraMap_relTrace_eq_sum_pow, algebraMap_relTrace_eq_sum_pow, hfin]
  simp only [Nat.card_eq_fintype_card, ZMod.card]
  have hshift : ∑ i ∈ Finset.range n, (x ^ 2) ^ (2 ^ i) =
      ∑ i ∈ Finset.range n, x ^ (2 ^ (i + 1)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, pow_succ']
  cases n with
  | zero => simp
  | succ m =>
    rw [hshift, Finset.sum_range_succ, Finset.sum_range_succ', pow_zero, pow_one,
      ← hcard, FiniteField.pow_card x]

private lemma absTrace_pow_two_pow {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n : ℕ} (hcard : Fintype.card F = 2 ^ n) (x : F) (m : ℕ) :
    absTrace F (x ^ (2 ^ m)) = absTrace F x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, absTrace_sq hcard, ih]

private lemma absTrace_eq_absTrace_relTrace {K L : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [Field L] [Fintype L] [Algebra (ZMod 2) L] [Algebra K L]
    {k : ℕ} (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k)) (x : L) :
    absTrace L x = absTrace K (relTrace K L x) := by
  have : CharP L 2 := charP_two_of_algebra_zmod
  have hcomp : (algebraMap K L).comp (algebraMap (ZMod 2) K) = algebraMap (ZMod 2) L := by
    ext c
    fin_cases c
    · change algebraMap K L (algebraMap (ZMod 2) K 0) = algebraMap (ZMod 2) L 0; simp
    · change algebraMap K L (algebraMap (ZMod 2) K 1) = algebraMap (ZMod 2) L 1; simp
  have hfinK : Module.finrank (ZMod 2) K = k := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [ZMod.card, hcardK] at hc
    exact Nat.pow_right_injective (by norm_num) hc.symm
  have hfinL : Module.finrank (ZMod 2) L = 5 * k := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := L)
    rw [ZMod.card, hcardL] at hc
    exact Nat.pow_right_injective (by norm_num) hc.symm
  have hfinKL : Module.finrank K L = 5 := by
    have hc := Module.card_eq_pow_finrank (K := K) (V := L)
    rw [hcardK, hcardL, ← pow_mul] at hc
    have hpow : k * Module.finrank K L = 5 * k := by
      have := Nat.pow_right_injective (by norm_num : 1 < 2) hc.symm
      omega
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      have := Fintype.one_lt_card (α := K)
      rw [hcardK] at this; norm_num at this
    nlinarith
  apply (algebraMap (ZMod 2) L).injective
  have hL := algebraMap_relTrace_eq_sum_pow (K := ZMod 2) (L := L) x
  have hK := algebraMap_relTrace_eq_sum_pow (K := ZMod 2) (L := K) (relTrace K L x)
  have hKL := algebraMap_relTrace_eq_sum_pow (K := K) (L := L) x
  rw [hfinL] at hL
  rw [hfinK] at hK
  rw [hfinKL] at hKL
  simp only [Nat.card_eq_fintype_card, ZMod.card, hcardK] at hL hK hKL
  have hmapK : algebraMap (ZMod 2) L (absTrace K (relTrace K L x)) =
      ∑ i ∈ Finset.range k, (algebraMap K L (relTrace K L x)) ^ (2 ^ i) := by
    calc
      algebraMap (ZMod 2) L (absTrace K (relTrace K L x))
          = algebraMap K L (algebraMap (ZMod 2) K (absTrace K (relTrace K L x))) := by
            rw [← hcomp]; rfl
      _ = algebraMap K L (∑ i ∈ Finset.range k, (relTrace K L x) ^ (2 ^ i)) := by rw [hK]
      _ = ∑ i ∈ Finset.range k, (algebraMap K L (relTrace K L x)) ^ (2 ^ i) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ map_pow _ _ _
  have hsum_pow_two : ∀ (s : Finset ℕ) (u : ℕ → L) (i : ℕ),
      (∑ r ∈ s, u r) ^ (2 ^ i) = ∑ r ∈ s, (u r) ^ (2 ^ i) := by
    intro s u i
    classical
    induction s using Finset.induction_on with
    | empty => simp [zero_pow (Nat.two_pow_pos i).ne']
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_two_pow, ih]
  rw [hL, hmapK, hKL]
  have hdouble :
      ∑ i ∈ Finset.range k, (∑ r ∈ Finset.range 5, x ^ ((2 ^ k) ^ r)) ^ (2 ^ i) =
      ∑ i ∈ Finset.range k, ∑ r ∈ Finset.range 5, x ^ (2 ^ (r * k + i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsum_pow_two]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm k r]
  rw [hdouble]
  -- Reindex Finset.range (5 * k) via j ↦ (j % k, j / k) ∈ range k ×ˢ range 5.
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (p : ℕ × ℕ) _ ↦ p.2 * k + p.1) ?_ ?_ ?_ ?_
  · rintro ⟨i, r⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    nlinarith
  · rintro ⟨i₁, r₁⟩ hp₁ ⟨i₂, r₂⟩ hp₂ hEq
    simp only [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    have hi : i₁ = i₂ := by
      have h1 : (r₁ * k + i₁) % k = i₁ := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp₁.1]
      have h2 : (r₂ * k + i₂) % k = i₂ := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp₂.1]
      rw [← h1, ← h2, hEq]
    have hr : r₁ = r₂ := by nlinarith
    exact Prod.ext hi hr
  · intro j hj
    have hjlt : j < 5 * k := Finset.mem_range.mp hj
    have hk_pos : 0 < k := by omega
    refine ⟨(j % k, j / k), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.mod_lt j hk_pos, Nat.div_lt_of_lt_mul (by linarith)⟩
    · dsimp only
      rw [mul_comm, Nat.div_add_mod]
  · intro _ _; rfl

/-! ### Fourth Walsh Moment Identity for APN Functions -/

/-- Fourth Walsh moment upper bound for any APN function `f : F → F` over `F ≃ 𝔽_{2^n}`:
`∑_{u ∈ F, v ∈ F*} (f^𝒲(u, v))^4 ≤ 2 * |F|^3 * (|F| - 1)`. -/
theorem sum_walshTransformInt_pow_four_le_of_isAPN {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = 2 ^ n)
    {f : F → F} (hf : IsAPN f) :
    (∑ u : F, ∑ v ∈ Finset.univ.erase (0 : F), (walshTransformInt f u v) ^ 4) ≤
      2 * (Fintype.card F : ℤ) ^ 3 * ((Fintype.card F : ℤ) - 1) := by
  have : CharP F 2 := charP_two_of_algebra_zmod
  -- Step 1: express total 4th moment over ALL (u, v) as |F|^2 * #{(x,y,z,w) | x+y+z+w=0, ...}.
  have hwalsh_eq : ∀ u v : F,
      walshTransformInt f u v = ∑ x : F, charTwoSign (absTrace F (u * x + v * f x)) :=
    fun u v ↦ walshTransformInt_eq_sum f u v
  have hpow4 : ∀ u v : F,
      (walshTransformInt f u v) ^ 4 =
        ∑ x : F, ∑ y : F, ∑ z : F, ∑ w : F,
          charTwoSign (absTrace F (u * (x + y + z + w))) *
          charTwoSign (absTrace F (v * (f x + f y + f z + f w))) := by
    intro u v
    rw [hwalsh_eq, show (4 : ℕ) = 2 + 2 by norm_num, pow_add, sq]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [mul_add, map_add, charTwoSign_add]
    ring
  have htotal :
      (∑ u : F, ∑ v : F, (walshTransformInt f u v) ^ 4) =
        (Fintype.card F : ℤ) ^ 2 *
          ∑ x : F, ∑ y : F, ∑ z : F, ∑ w : F,
            (if x + y + z + w = 0 ∧ f x + f y + f z + f w = 0 then (1 : ℤ) else 0) := by
    simp only [hpow4]
    -- Push ∑ u and ∑ v inside the 4-fold sum over x, y, z, w.
    have hswap :
        (∑ u : F, ∑ v : F, ∑ x : F, ∑ y : F, ∑ z : F, ∑ w : F,
          charTwoSign (absTrace F (u * (x + y + z + w))) *
          charTwoSign (absTrace F (v * (f x + f y + f z + f w)))) =
        ∑ x : F, ∑ y : F, ∑ z : F, ∑ w : F,
          (∑ u : F, charTwoSign (absTrace F ((x + y + z + w) * u))) *
          (∑ v : F, charTwoSign (absTrace F ((f x + f y + f z + f w) * v))) := by
      trans (∑ u : F, ∑ x : F, ∑ y : F, ∑ z : F, ∑ w : F, ∑ v : F,
          charTwoSign (absTrace F (u * (x + y + z + w))) *
          charTwoSign (absTrace F (v * (f x + f y + f z + f w))))
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [mul_comm u, mul_comm v]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [sum_charTwoSign_absTrace_mul hn hcard, sum_charTwoSign_absTrace_mul hn hcard]
    by_cases h1 : x + y + z + w = 0 <;> by_cases h2 : f x + f y + f z + f w = 0 <;>
      simp [h1, h2, sq]
  -- Step 2: bound the 4-tuple count by 3 * |F|^2 - 2 * |F| using APN-ness.
  have hcount :
      (∑ x : F, ∑ y : F, ∑ z : F, ∑ w : F,
          (if x + y + z + w = 0 ∧ f x + f y + f z + f w = 0 then (1 : ℤ) else 0)) ≤
        3 * (Fintype.card F : ℤ) ^ 2 - 2 * (Fintype.card F : ℤ) := by
    -- Reindex y = x + a; then x + y + z + w = 0 iff w = z + a.
    have hreidx :
        (∑ x : F, ∑ y : F, ∑ z : F, ∑ w : F,
          (if x + y + z + w = 0 ∧ f x + f y + f z + f w = 0 then (1 : ℤ) else 0)) =
        ∑ a : F, ∑ x : F, ∑ z : F,
          (if f (z + a) + f z = f (x + a) + f x then (1 : ℤ) else 0) := by
      have h1 :
          (∑ x : F, ∑ y : F, ∑ z : F, ∑ w : F,
            (if x + y + z + w = 0 ∧ f x + f y + f z + f w = 0 then (1 : ℤ) else 0)) =
          ∑ x : F, ∑ a : F, ∑ z : F,
            (if f (z + a) + f z = f (x + a) + f x then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun a ↦ ?_).symm
        change (∑ z : F, if f (z + a) + f z = f (x + a) + f x then (1 : ℤ) else 0) =
          ∑ z : F, ∑ w : F,
            if x + (x + a) + z + w = 0 ∧ f x + f (x + a) + f z + f w = 0 then (1 : ℤ) else 0
        symm
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_eq_single (z + a)]
        · have hzero : x + (x + a) + z + (z + a) = 0 := by
            calc
              x + (x + a) + z + (z + a) = (x + x) + (z + z) + (a + a) := by ring
              _ = 0 := by simp only [add_self_eq_zero_charTwo]
          have hiff : (f x + f (x + a) + f z + f (z + a) = 0) ↔
              (f (z + a) + f z = f (x + a) + f x) := by
            constructor
            · intro h0
              have : (f (z + a) + f z) + (f (x + a) + f x) = 0 := by linear_combination h0
              exact eq_of_add_eq_zero_charTwo this
            · intro heq
              calc
                f x + f (x + a) + f z + f (z + a)
                    = (f (z + a) + f z) + (f (x + a) + f x) := by ring
                _ = (f (x + a) + f x) + (f (x + a) + f x) := by rw [heq]
                _ = 0 := add_self_eq_zero_charTwo _
          simp [hzero, hiff]
        · intro w _ hw
          have hne : x + (x + a) + z + w ≠ 0 := by
            intro h0
            apply hw
            have h20 : (2 : F) = 0 := CharP.cast_eq_zero F 2
            have h1' : w + (z + a) = 0 := by linear_combination h0 - x * h20
            exact eq_of_add_eq_zero_charTwo h1'
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, Finset.sum_comm]
    rw [hreidx]
    -- Split a = 0 vs a ≠ 0.
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
    have ha0 :
        (∑ x : F, ∑ z : F, (if f (z + 0) + f z = f (x + 0) + f x then (1 : ℤ) else 0)) =
          (Fintype.card F : ℤ) ^ 2 := by
      simp [add_self_eq_zero_charTwo, sq]
    have hane :
        (∑ a ∈ Finset.univ.erase (0 : F), ∑ x : F, ∑ z : F,
          (if f (z + a) + f z = f (x + a) + f x then (1 : ℤ) else 0)) ≤
        ((Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) * 2) := by
      have hterm : ∀ a ∈ Finset.univ.erase (0 : F),
          (∑ x : F, ∑ z : F, (if f (z + a) + f z = f (x + a) + f x then (1 : ℤ) else 0)) ≤
            (Fintype.card F : ℤ) * 2 := by
        intro a ha
        have ha_ne : a ≠ 0 := Finset.ne_of_mem_erase ha
        have hinner : ∀ x : F,
            (∑ z : F, (if f (z + a) + f z = f (x + a) + f x then (1 : ℤ) else 0)) ≤ 2 := by
          intro x
          have hapn := (isAPN_iff_forall_diffCount_le_two f).mp hf a ha_ne (f (x + a) + f x)
          rw [diffCount_eq_ncard, Set.ncard_eq_toFinset_card' _] at hapn
          have hcard_eq :
              (∑ z : F, (if f (z + a) + f z = f (x + a) + f x then (1 : ℤ) else 0)) =
                (({z : F | f (z + a) + f z = f (x + a) + f x}.toFinset).card : ℤ) := by
            rw [Finset.sum_boole]
            exact_mod_cast congrArg Finset.card (by ext z; simp)
          rw [hcard_eq]
          exact_mod_cast hapn
        calc
          (∑ x : F, ∑ z : F, (if f (z + a) + f z = f (x + a) + f x then (1 : ℤ) else 0))
              ≤ ∑ _x : F, (2 : ℤ) := Finset.sum_le_sum fun x _ ↦ hinner x
          _ = (Fintype.card F : ℤ) * 2 := by simp
      calc
        (∑ a ∈ Finset.univ.erase (0 : F), ∑ x : F, ∑ z : F,
            (if f (z + a) + f z = f (x + a) + f x then (1 : ℤ) else 0))
            ≤ ∑ _a ∈ Finset.univ.erase (0 : F), ((Fintype.card F : ℤ) * 2) :=
          Finset.sum_le_sum hterm
        _ = ((Finset.univ.erase (0 : F)).card : ℤ) * ((Fintype.card F : ℤ) * 2) := by
          simp
        _ = ((Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) * 2) := by
          have hcard_er : (Finset.univ.erase (0 : F)).card = Fintype.card F - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
          have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
          rw [hcard_er, Nat.cast_sub h1, Nat.cast_one]
    linarith
  -- Step 3: subtract the v = 0 contribution (= |F|^4).
  have hv0 : (∑ u : F, (walshTransformInt f u 0) ^ 4) = (Fintype.card F : ℤ) ^ 4 := by
    rw [Finset.sum_eq_single (0 : F)]
    · have h00 : walshTransformInt f 0 0 = (Fintype.card F : ℤ) := by
        rw [walshTransformInt_eq_sum]; simp
      rw [h00]
    · intro u _ hu
      have hu0 : walshTransformInt f u 0 = 0 := by
        have h := sum_charTwoSign_absTrace_mul hn hcard u
        rw [ite_eq_right (fun h0 ↦ (hu h0).elim)] at h
        rw [walshTransformInt_eq_sum]
        simpa [charTwoSign] using h
      rw [hu0]; norm_num
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsplit :
      (∑ u : F, ∑ v : F, (walshTransformInt f u v) ^ 4) =
        (∑ u : F, (walshTransformInt f u 0) ^ 4) +
        (∑ u : F, ∑ v ∈ Finset.univ.erase (0 : F), (walshTransformInt f u v) ^ 4) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))).symm
  have htotal_le : (∑ u : F, ∑ v : F, (walshTransformInt f u v) ^ 4) ≤
      (Fintype.card F : ℤ) ^ 2 * (3 * (Fintype.card F : ℤ) ^ 2 - 2 * (Fintype.card F : ℤ)) := by
    rw [htotal]
    exact mul_le_mul_of_nonneg_left hcount (sq_nonneg _)
  linarith

/-! ### Gold Cubic Walsh Transform Bound -/

/-- Squaring bound for the Gold cubic Walsh sum `W(u, v) = ∑_{x ∈ F} (-1)^{Tr(ux + vx^3)}`:
for `v ≠ 0`, `W(u, v)^2 ≤ 2^(k + 1)` when `k` is odd, and `W(u, v)^2 ≤ 2^(k + 2)` for all `k`. -/
private lemma walshTransformInt_cube_sq_le_aux {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card F = 2 ^ k)
    (u : F) {v : F} (hv : v ≠ 0) :
    (walshTransformInt (fun x : F ↦ x ^ 3) u v) ^ 2 ≤
      (Fintype.card F : ℤ) * (Set.ncard {a : F | a * (1 + v * a ^ 3) = 0} : ℤ) := by
  classical
  have : CharP F 2 := charP_two_of_algebra_zmod
  have h20 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hsq_sum :
      (walshTransformInt (fun x : F ↦ x ^ 3) u v) ^ 2 =
        ∑ a : F, charTwoSign (absTrace F (u * a + v * a ^ 3)) *
          ∑ x : F, charTwoSign (absTrace F (((v * a) ^ (2 ^ (k - 1)) + v * a ^ 2) * x)) := by
    have hreidx :
        (∑ x : F, ∑ y : F,
          charTwoSign (absTrace F (u * x + v * x ^ 3)) *
          charTwoSign (absTrace F (u * y + v * y ^ 3))) =
        ∑ a : F, ∑ x : F,
          charTwoSign (absTrace F (u * a + v * a ^ 3)) *
          charTwoSign (absTrace F (((v * a) ^ (2 ^ (k - 1)) + v * a ^ 2) * x)) := by
      have h1 :
          (∑ x : F, ∑ y : F,
            charTwoSign (absTrace F (u * x + v * x ^ 3)) *
            charTwoSign (absTrace F (u * y + v * y ^ 3))) =
          ∑ x : F, ∑ a : F,
            charTwoSign (absTrace F (u * a + v * a ^ 3)) *
            charTwoSign (absTrace F (((v * a) ^ (2 ^ (k - 1)) + v * a ^ 2) * x)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun a ↦ ?_).symm
        change charTwoSign (absTrace F (u * a + v * a ^ 3)) *
            charTwoSign (absTrace F (((v * a) ^ (2 ^ (k - 1)) + v * a ^ 2) * x)) =
          charTwoSign (absTrace F (u * x + v * x ^ 3)) *
            charTwoSign (absTrace F (u * (x + a) + v * (x + a) ^ 3))
        symm
        rw [← charTwoSign_add, ← map_add, ← charTwoSign_add, ← map_add]
        congr 1
        have hcube : (x + a) ^ 3 + x ^ 3 = a * x ^ 2 + a ^ 2 * x + a ^ 3 := by
          linear_combination (x ^ 3 + a * x ^ 2 + a ^ 2 * x) * h20
        have htr_lin :
            absTrace F (v * a * x ^ 2) = absTrace F ((v * a) ^ (2 ^ (k - 1)) * x) := by
          rw [← absTrace_pow_two_pow hcard (v * a * x ^ 2) (k - 1), mul_pow, ← pow_mul]
          have hexp : 2 * 2 ^ (k - 1) = 2 ^ k := by
            rw [← pow_succ', Nat.sub_add_cancel hk]
          rw [hexp, ← hcard, FiniteField.pow_card]
        have hlin : u * x + v * x ^ 3 + (u * (x + a) + v * (x + a) ^ 3) =
            (u * a + v * a ^ 3) + v * a * x ^ 2 + v * a ^ 2 * x := by
          have hxx : u * x + u * (x + a) = u * a := by linear_combination u * x * h20
          have hv3 : v * x ^ 3 + v * (x + a) ^ 3 = v * a * x ^ 2 + v * a ^ 2 * x + v * a ^ 3 := by
            calc
              v * x ^ 3 + v * (x + a) ^ 3 = v * ((x + a) ^ 3 + x ^ 3) := by ring
              _ = v * (a * x ^ 2 + a ^ 2 * x + a ^ 3) := by rw [hcube]
              _ = v * a * x ^ 2 + v * a ^ 2 * x + v * a ^ 3 := by ring
          linear_combination hxx + hv3
        rw [hlin, map_add, map_add, htr_lin, ← map_add, ← map_add, add_assoc, ← add_mul]
      rw [h1, Finset.sum_comm]
    calc
      (walshTransformInt (fun x : F ↦ x ^ 3) u v) ^ 2
          = (∑ x : F, charTwoSign (absTrace F (u * x + v * x ^ 3))) *
            (∑ y : F, charTwoSign (absTrace F (u * y + v * y ^ 3))) := by
              rw [sq, walshTransformInt_eq_sum]; rfl
      _ = ∑ x : F, ∑ y : F,
            charTwoSign (absTrace F (u * x + v * x ^ 3)) *
            charTwoSign (absTrace F (u * y + v * y ^ 3)) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
      _ = ∑ a : F, ∑ x : F,
            charTwoSign (absTrace F (u * a + v * a ^ 3)) *
            charTwoSign (absTrace F (((v * a) ^ (2 ^ (k - 1)) + v * a ^ 2) * x)) := hreidx
      _ = ∑ a : F, charTwoSign (absTrace F (u * a + v * a ^ 3)) *
            ∑ x : F, charTwoSign (absTrace F (((v * a) ^ (2 ^ (k - 1)) + v * a ^ 2) * x)) :=
          Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsq_sum]
  have hzero_iff : ∀ a : F,
      ((v * a) ^ (2 ^ (k - 1)) + v * a ^ 2 = 0) ↔ a * (1 + v * a ^ 3) = 0 := by
    intro a
    have hsq_eq : ((v * a) ^ (2 ^ (k - 1)) + v * a ^ 2) ^ 2 = v * (a * (1 + v * a ^ 3)) := by
      have hexp : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
      have hpow : ((v * a) ^ (2 ^ (k - 1))) ^ 2 = v * a := by
        rw [← pow_mul, hexp, ← hcard, FiniteField.pow_card]
      calc
        ((v * a) ^ (2 ^ (k - 1)) + v * a ^ 2) ^ 2
            = ((v * a) ^ (2 ^ (k - 1))) ^ 2 + (v * a ^ 2) ^ 2 := by
              linear_combination ((v * a) ^ (2 ^ (k - 1)) * (v * a ^ 2)) * h20
        _ = v * a + (v * a ^ 2) ^ 2 := by rw [hpow]
        _ = v * (a * (1 + v * a ^ 3)) := by ring
    constructor
    · intro h0
      have h1 : v * (a * (1 + v * a ^ 3)) = 0 := by rw [← hsq_eq, h0]; ring
      exact (mul_eq_zero.mp h1).resolve_left hv
    · intro h0
      have h1 : ((v * a) ^ (2 ^ (k - 1)) + v * a ^ 2) ^ 2 = 0 := by rw [hsq_eq, h0, mul_zero]
      exact eq_zero_of_pow_eq_zero h1
  have hterm_le : ∀ a : F,
      charTwoSign (absTrace F (u * a + v * a ^ 3)) *
        (∑ x : F, charTwoSign (absTrace F (((v * a) ^ (2 ^ (k - 1)) + v * a ^ 2) * x))) ≤
        if a * (1 + v * a ^ 3) = 0 then (Fintype.card F : ℤ) else 0 := by
    intro a
    rw [sum_charTwoSign_absTrace_mul hk hcard]
    by_cases ha : a * (1 + v * a ^ 3) = 0
    · simp only [ha, (hzero_iff a).mpr ha, ↓reduceIte]
      have hle1 : charTwoSign (absTrace F (u * a + v * a ^ 3)) ≤ 1 := by
        have := abs_charTwoSign (absTrace F (u * a + v * a ^ 3))
        linarith [le_abs_self (charTwoSign (absTrace F (u * a + v * a ^ 3)))]
      nlinarith
    · rw [ite_eq_right (fun h ↦ (ha h).elim),
        ite_eq_right (fun h ↦ (ha ((hzero_iff a).mp h)).elim), mul_zero]
  calc
    (∑ a : F, charTwoSign (absTrace F (u * a + v * a ^ 3)) *
        ∑ x : F, charTwoSign (absTrace F (((v * a) ^ (2 ^ (k - 1)) + v * a ^ 2) * x)))
        ≤ ∑ a : F, (if a * (1 + v * a ^ 3) = 0 then (Fintype.card F : ℤ) else 0) :=
      Finset.sum_le_sum fun a _ ↦ hterm_le a
    _ = (Fintype.card F : ℤ) * (Set.ncard {a : F | a * (1 + v * a ^ 3) = 0} : ℤ) := by
      rw [Set.ncard_eq_toFinset_card' _, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      exact_mod_cast congrArg Finset.card (by ext a; simp)

/-- Gold cubic Walsh bound for odd `k`: `|∑_{x ∈ F} (-1)^{Tr(ux + vx^3)}|^2 ≤ 2^(k + 1)`
for all `v ≠ 0`. -/
theorem walshTransformInt_cube_sq_le_odd {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {k : ℕ} (hk : Odd k) (hcard : Fintype.card F = 2 ^ k)
    (u : F) {v : F} (hv : v ≠ 0) :
    (walshTransformInt (fun x : F ↦ x ^ 3) u v) ^ 2 ≤ (2 : ℤ) ^ (k + 1) := by
  have : CharP F 2 := charP_two_of_algebra_zmod
  have hcop : Nat.Coprime 3 (Fintype.card F - 1) := by
    rw [hcard]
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
  have hbij : Function.Bijective (fun x : F ↦ x ^ 3) :=
    (bijective_pow_iff_coprime (by norm_num : 1 ≤ 3)).mpr hcop
  have hcard_sol : Set.ncard {a : F | a * (1 + v * a ^ 3) = 0} ≤ 2 := by
    rcases hbij.surjective v⁻¹ with ⟨a₁, ha₁⟩
    dsimp only at ha₁
    have hsub : {a : F | a * (1 + v * a ^ 3) = 0} ⊆ ({0, a₁} : Set F) := by
      intro a ha
      change a * (1 + v * a ^ 3) = 0 at ha
      rcases mul_eq_zero.mp ha with h0 | h1
      · exact Or.inl h0
      · have hva : v * a ^ 3 = 1 := (eq_of_add_eq_zero_charTwo h1).symm
        have ha3 : a ^ 3 = a₁ ^ 3 := by
          rw [ha₁]; apply mul_left_cancel₀ hv; rw [hva, mul_inv_cancel₀ hv]
        exact Or.inr (hbij.injective ha3)
    calc
      Set.ncard {a : F | a * (1 + v * a ^ 3) = 0}
          ≤ Set.ncard ({0, a₁} : Set F) := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
  have hle := walshTransformInt_cube_sq_le_aux hk.pos hcard u hv
  rw [hcard] at hle
  have hcard_z : (Set.ncard {a : F | a * (1 + v * a ^ 3) = 0} : ℤ) ≤ 2 := by
    exact_mod_cast hcard_sol
  have hpow : ((2 ^ k : ℕ) : ℤ) * 2 = (2 : ℤ) ^ (k + 1) := by push_cast; rw [pow_succ]
  calc
    (walshTransformInt (fun x : F ↦ x ^ 3) u v) ^ 2
        ≤ ((2 ^ k : ℕ) : ℤ) * (Set.ncard {a : F | a * (1 + v * a ^ 3) = 0} : ℤ) := hle
    _ ≤ ((2 ^ k : ℕ) : ℤ) * 2 := mul_le_mul_of_nonneg_left hcard_z (by positivity)
    _ = (2 : ℤ) ^ (k + 1) := hpow

/-- Gold cubic Walsh bound for all `k ≥ 1` (in particular even `k`):
`|∑_{x ∈ F} (-1)^{Tr(ux + vx^3)}|^2 ≤ 2^(k + 2)` for all `v ≠ 0`. -/
theorem walshTransformInt_cube_sq_le_even {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card F = 2 ^ k)
    (u : F) {v : F} (hv : v ≠ 0) :
    (walshTransformInt (fun x : F ↦ x ^ 3) u v) ^ 2 ≤ (2 : ℤ) ^ (k + 2) := by
  have : CharP F 2 := charP_two_of_algebra_zmod
  -- {a : F | a * (1 + v * a^3) = 0} is the root set of the degree-4 polynomial X * (1 + C v * X^3).
  have hcard_sol : Set.ncard {a : F | a * (1 + v * a ^ 3) = 0} ≤ 4 := by
    classical
    set P : F[X] := X * (1 + C v * X ^ 3)
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc4 := congrArg (fun Q : F[X] ↦ Q.coeff 4) h0
      have hP_eq : P = X + C v * X ^ 4 := by ring
      rw [hP_eq, coeff_add, coeff_X, coeff_C_mul, coeff_X_pow_self, coeff_zero] at hc4
      norm_num at hc4
      exact hv hc4
    have hdegP : P.natDegree ≤ 4 := by
      have hP_eq : P = X + C v * X ^ 4 := by ring
      rw [hP_eq]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
    have hsub : {a : F | a * (1 + v * a ^ 3) = 0}.toFinset ⊆ P.roots.toFinset := by
      intro a ha
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Multiset.mem_toFinset,
        Polynomial.mem_roots hP_ne, Polynomial.IsRoot] at ha ⊢
      simpa [P] using ha
    rw [Set.ncard_eq_toFinset_card' _]
    calc
      {a : F | a * (1 + v * a ^ 3) = 0}.toFinset.card
          ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 4 := hdegP
  have hle := walshTransformInt_cube_sq_le_aux hk hcard u hv
  rw [hcard] at hle
  have hcard_z : (Set.ncard {a : F | a * (1 + v * a ^ 3) = 0} : ℤ) ≤ 4 := by
    exact_mod_cast hcard_sol
  have hpow : ((2 ^ k : ℕ) : ℤ) * 4 = (2 : ℤ) ^ (k + 2) := by
    push_cast; rw [pow_add]; norm_num
  calc
    (walshTransformInt (fun x : F ↦ x ^ 3) u v) ^ 2
        ≤ ((2 ^ k : ℕ) : ℤ) * (Set.ncard {a : F | a * (1 + v * a ^ 3) = 0} : ℤ) := hle
    _ ≤ ((2 ^ k : ℕ) : ℤ) * 4 := mul_le_mul_of_nonneg_left hcard_z (by positivity)
    _ = (2 : ℤ) ^ (k + 2) := hpow

/-! ### Lemma 3.8 (Carlet 2018): Nonlinearity of APN Power Functions -/

private lemma walshTransformInt_pow_scale {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (d : ℕ) (u v : F) {c : F} (hc : c ≠ 0) :
    walshTransformInt (fun x : F ↦ x ^ d) (u * c) (v * c ^ d) =
      walshTransformInt (fun x : F ↦ x ^ d) u v := by
  rw [walshTransformInt_eq_sum, walshTransformInt_eq_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ fun x ↦ ?_
  change (-1 : ℤ) ^ (absTrace F (u * c * x + v * c ^ d * x ^ d)).val =
    (-1 : ℤ) ^ (absTrace F (u * (c * x) + v * (c * x) ^ d)).val
  congr 3
  rw [mul_pow]
  ring

private lemma walshTransformInt_pow_four_le_of_ne_zero {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {n d : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = 2 ^ n)
    (hf : IsAPN (fun x : F ↦ x ^ d)) {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    (walshTransformInt (fun x : F ↦ x ^ d) u v) ^ 4 ≤ (2 : ℤ) ^ (3 * n + 1) := by
  classical
  have h4 := sum_walshTransformInt_pow_four_le_of_isAPN hn hcard hf
  set S : Finset (F × F) := Finset.univ ×ˢ Finset.univ.erase (0 : F)
  set img : Finset (F × F) := (Finset.univ.erase (0 : F)).image fun c : F ↦ (u * c, v * c ^ d)
  have hsub : img ⊆ S := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩
    have hc0 : c ≠ 0 := Finset.ne_of_mem_erase hc
    simp only [S, Finset.mem_product, Finset.mem_univ, Finset.mem_erase, true_and]
    exact ⟨mul_ne_zero hv (pow_ne_zero d hc0), trivial⟩
  have hinj : Set.InjOn (fun c : F ↦ (u * c, v * c ^ d)) (Finset.univ.erase (0 : F) : Set F) := by
    intro c₁ _ c₂ _ hEq
    exact mul_left_cancel₀ hu (Prod.mk.inj hEq).1
  have hsum_img :
      (∑ p ∈ img, (walshTransformInt (fun x : F ↦ x ^ d) p.1 p.2) ^ 4) =
        ((Fintype.card F : ℤ) - 1) * (walshTransformInt (fun x : F ↦ x ^ d) u v) ^ 4 := by
    rw [Finset.sum_image (fun c₁ hc₁ c₂ hc₂ h ↦ hinj hc₁ hc₂ h)]
    have hconst : ∀ c ∈ Finset.univ.erase (0 : F),
        (walshTransformInt (fun x : F ↦ x ^ d) (u * c) (v * c ^ d)) ^ 4 =
          (walshTransformInt (fun x : F ↦ x ^ d) u v) ^ 4 := fun c hc ↦ by
      rw [walshTransformInt_pow_scale d u v (Finset.ne_of_mem_erase hc)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_er : (Finset.univ.erase (0 : F)).card = Fintype.card F - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [hcard_er, Nat.cast_sub h1, Nat.cast_one]
  have hle_sum :
      (∑ p ∈ img, (walshTransformInt (fun x : F ↦ x ^ d) p.1 p.2) ^ 4) ≤
        ∑ u' : F, ∑ v' ∈ Finset.univ.erase (0 : F),
          (walshTransformInt (fun x : F ↦ x ^ d) u' v') ^ 4 := by
    rw [← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hmul_le :
      ((Fintype.card F : ℤ) - 1) * (walshTransformInt (fun x : F ↦ x ^ d) u v) ^ 4 ≤
        ((Fintype.card F : ℤ) - 1) * (2 * (Fintype.card F : ℤ) ^ 3) := by
    linarith [hsum_img, hle_sum, h4]
  have hpos : (0 : ℤ) < (Fintype.card F : ℤ) - 1 := by
    have : 2 ≤ Fintype.card F := Fintype.one_lt_card
    omega
  have hle : (walshTransformInt (fun x : F ↦ x ^ d) u v) ^ 4 ≤ 2 * (Fintype.card F : ℤ) ^ 3 :=
    le_of_mul_le_mul_left hmul_le hpos
  rw [hcard] at hle
  have hpow : 2 * ((2 ^ n : ℕ) : ℤ) ^ 3 = (2 : ℤ) ^ (3 * n + 1) := by
    push_cast
    rw [← pow_mul, mul_comm n 3, pow_succ']
  linarith

private lemma gcd_apn_pow_eq_one_or_three {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hcard : Fintype.card F = 2 ^ n)
    (hf : IsAPN (fun x : F ↦ x ^ d)) :
    Nat.gcd d (2 ^ n - 1) = 1 ∨ Nat.gcd d (2 ^ n - 1) = 3 := by
  set r := Nat.gcd d (2 ^ n - 1)
  have hr_dvd_d : r ∣ d := Nat.gcd_dvd_left _ _
  have hr_dvd_q : r ∣ 2 ^ n - 1 := Nat.gcd_dvd_right _ _
  have hr_pos : 0 < r := Nat.gcd_pos_of_pos_left _ (by omega)
  have hq_pos : 0 < 2 ^ n - 1 := by
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hr_odd : Odd r := by
    have hq_odd : Odd (2 ^ n - 1) := by
      have hev : Even (2 ^ n) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
      rcases hev with ⟨m, hm⟩
      refine ⟨m - 1, ?_⟩
      omega
    exact hq_odd.of_dvd_nat hr_dvd_q
  -- Construct r - 1 distinct solutions to (x + 1)^d + x^d = 0 from r-th roots of unity ≠ 1.
  rcases IsCyclic.exists_generator (α := Fˣ) with ⟨g, hg⟩
  have hcardU : Nat.card Fˣ = 2 ^ n - 1 := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  have hord : orderOf g = 2 ^ n - 1 := by
    rw [← hcardU, orderOf_eq_card_of_forall_mem_zpowers hg]
  set step := (2 ^ n - 1) / r
  let φ : Fin (r - 1) → F := fun j ↦ ((((g ^ ((j.val + 1) * step) : Fˣ) : F) + 1))⁻¹
  have hφ_mem : ∀ j : Fin (r - 1), φ j ∈ {x : F | (x + 1) ^ d + x ^ d = 0} := by
    intro j
    set t : F := ((g ^ ((j.val + 1) * step) : Fˣ) : F)
    have ht_ne1 : t ≠ 1 := by
      intro h1
      have hpow1 : g ^ ((j.val + 1) * step) = 1 := Units.ext h1
      have hdvd := orderOf_dvd_of_pow_eq_one hpow1
      rw [hord] at hdvd
      have hlt : (j.val + 1) * step < 2 ^ n - 1 := by
        calc
          (j.val + 1) * step < r * step := by
            apply Nat.mul_lt_mul_of_pos_right (by omega)
            exact Nat.div_pos (Nat.le_of_dvd hq_pos hr_dvd_q) hr_pos
          _ = 2 ^ n - 1 := Nat.mul_div_cancel' hr_dvd_q
      have hpos_m : 0 < (j.val + 1) * step :=
        Nat.mul_pos (by omega) (Nat.div_pos (Nat.le_of_dvd hq_pos hr_dvd_q) hr_pos)
      exact Nat.not_dvd_of_pos_of_lt hpos_m hlt hdvd
    have ht1_ne0 : t + 1 ≠ 0 := fun h0 ↦ ht_ne1 (eq_of_add_eq_zero_charTwo h0)
    have htr : t ^ r = 1 := by
      rw [show t ^ r = (((g ^ ((j.val + 1) * step)) ^ r : Fˣ) : F) by simp [t], ← pow_mul,
        mul_assoc, Nat.div_mul_cancel hr_dvd_q, mul_comm, pow_mul, ← hord,
        pow_orderOf_eq_one, one_pow, Units.val_one]
    have htd : t ^ d = 1 := by
      rcases hr_dvd_d with ⟨c, hc⟩
      rw [hc, pow_mul, htr, one_pow]
    change ((t + 1)⁻¹ + 1) ^ d + ((t + 1)⁻¹) ^ d = 0
    have hratio : (t + 1)⁻¹ + 1 = t * (t + 1)⁻¹ := by
      apply mul_right_cancel₀ ht1_ne0
      rw [add_mul, inv_mul_cancel₀ ht1_ne0, one_mul, mul_assoc, inv_mul_cancel₀ ht1_ne0, mul_one,
        add_comm (1 : F) (t + 1), add_assoc, add_self_eq_zero_charTwo, add_zero]
    rw [hratio, mul_pow, htd, one_mul, add_self_eq_zero_charTwo]
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ hEq
    have hinv := inv_injective hEq
    have ht_eq : ((g ^ ((j₁.val + 1) * step) : Fˣ) : F) = ((g ^ ((j₂.val + 1) * step) : Fˣ) : F) :=
      add_right_cancel hinv
    have hpow_eq : g ^ ((j₁.val + 1) * step) = g ^ ((j₂.val + 1) * step) := Units.ext ht_eq
    have hmod_eq := pow_inj_mod.mp hpow_eq
    rw [hord] at hmod_eq
    have hstep_pos : 0 < step := Nat.div_pos (Nat.le_of_dvd hq_pos hr_dvd_q) hr_pos
    have hlt1 : (j₁.val + 1) * step < 2 ^ n - 1 := by
      calc (j₁.val + 1) * step < r * step := Nat.mul_lt_mul_of_pos_right (by omega) hstep_pos
        _ = 2 ^ n - 1 := Nat.mul_div_cancel' hr_dvd_q
    have hlt2 : (j₂.val + 1) * step < 2 ^ n - 1 := by
      calc (j₂.val + 1) * step < r * step := Nat.mul_lt_mul_of_pos_right (by omega) hstep_pos
        _ = 2 ^ n - 1 := Nat.mul_div_cancel' hr_dvd_q
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod_eq
    exact Fin.ext (by have := Nat.eq_of_mul_eq_mul_right hstep_pos hmod_eq; omega)
  have hle2 : r - 1 ≤ 2 := by
    have hapn := (isAPN_iff_forall_diffCount_le_two _).mp hf 1 one_ne_zero 0
    rw [diffCount_eq_ncard] at hapn
    have hsub : Set.range φ ⊆ {x : F | (x + 1) ^ d + x ^ d = 0} := by
      rintro _ ⟨j, rfl⟩; exact hφ_mem j
    calc
      r - 1 = Set.ncard (Set.univ : Set (Fin (r - 1))) := by simp
      _ = Set.ncard (φ '' Set.univ) := (Set.ncard_image_of_injective _ hφ_inj).symm
      _ = Set.ncard (Set.range φ) := by rw [Set.image_univ]
      _ ≤ Set.ncard {x : F | (x + 1) ^ d + x ^ d = 0} := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := hapn
  rcases hr_odd with ⟨m, hm⟩
  omega

private lemma walshTransformInt_pow_zero_u_bound {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hcard : Fintype.card F = 2 ^ n)
    (hf : IsAPN (fun x : F ↦ x ^ d)) {v : F} (hv : v ≠ 0) :
    (Odd n → walshTransformInt (fun x : F ↦ x ^ d) 0 v = 0) ∧
    (walshTransformInt (fun x : F ↦ x ^ d) 0 v) ^ 2 ≤ (2 : ℤ) ^ (n + 2) := by
  classical
  have : CharP F 2 := charP_two_of_algebra_zmod
  rcases gcd_apn_pow_eq_one_or_three hn hd hcard hf with hgcd1 | hgcd3
  · have hbij : Function.Bijective (fun x : F ↦ x ^ d) :=
      (bijective_pow_iff_coprime hd).mpr (hcard.symm ▸ hgcd1)
    have h0 : walshTransformInt (fun x : F ↦ x ^ d) 0 v = 0 := by
      rw [walshTransformInt_eq_sum]
      simp only [zero_mul, zero_add]
      have hreidx :
          (∑ x : F, (-1 : ℤ) ^ (absTrace F (v * x ^ d)).val) =
          ∑ y : F, charTwoSign (absTrace F (v * y)) :=
        Fintype.sum_bijective (fun x : F ↦ x ^ d) hbij _ _ fun _ ↦ rfl
      rw [hreidx, sum_charTwoSign_absTrace_mul hn hcard v, ite_eq_right (fun h ↦ (hv h).elim)]
    exact ⟨fun _ ↦ h0, by rw [h0]; positivity⟩
  · -- When gcd(d, 2^n - 1) = 3, n must be even and x^d has the same image multiplicities as x^3.
    have hnot_odd : ¬ Odd n := by
      intro hodd
      have hcop3 : Nat.Coprime 3 (2 ^ n - 1) := by
        rcases hodd with ⟨m, rfl⟩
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
        rw [Nat.Coprime, Nat.gcd_rec, hsub]; norm_num
      have h3dvd : 3 ∣ 2 ^ n - 1 := hgcd3 ▸ Nat.gcd_dvd_right d (2 ^ n - 1)
      have := Nat.dvd_gcd (dvd_refl 3) h3dvd
      rw [hcop3.gcd_eq_one] at this
      omega
    refine ⟨fun hodd ↦ (hnot_odd hodd).elim, ?_⟩
    set a := d / 3
    set M := (2 ^ n - 1) / 3
    have hd_eq : 3 * a = d := Nat.mul_div_cancel' (hgcd3 ▸ Nat.gcd_dvd_left d (2 ^ n - 1))
    have hq_eq : 3 * M = 2 ^ n - 1 := Nat.mul_div_cancel' (hgcd3 ▸ Nat.gcd_dvd_right d (2 ^ n - 1))
    have hcop_aM : Nat.Coprime a M := by
      rw [Nat.Coprime]
      have hmul : 3 * Nat.gcd a M = Nat.gcd (3 * a) (3 * M) := (Nat.gcd_mul_left 3 a M).symm
      rw [hd_eq, hq_eq, hgcd3] at hmul
      omega
    set m := if 3 ∣ a then a + M else a
    have hm_pos : 1 ≤ m := by
      have ha_pos : 1 ≤ a := by omega
      dsimp only [m]; split_ifs <;> omega
    have hm_cop : Nat.Coprime m (2 ^ n - 1) := by
      rw [← hq_eq]
      have hm_copM : Nat.Coprime m M := by
        dsimp only [m]
        split_ifs
        · rw [add_comm]; exact Nat.coprime_self_add_left.mpr hcop_aM
        · exact hcop_aM
      have hm_cop3 : Nat.Coprime m 3 := by
        dsimp only [m]
        split_ifs with h3a
        · have h3M : ¬ 3 ∣ M := fun h3M ↦ by
            have := Nat.dvd_gcd h3a h3M
            rw [hcop_aM.gcd_eq_one] at this
            omega
          have hnd : ¬ 3 ∣ (a + M) := fun h ↦ h3M ((Nat.dvd_add_right h3a).mp h)
          exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd |>.symm
        · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3a |>.symm
      exact hm_cop3.mul_right hm_copM
    have hbij_m : Function.Bijective (fun x : F ↦ x ^ m) :=
      (bijective_pow_iff_coprime hm_pos).mpr (hcard.symm ▸ hm_cop)
    have hpow_eq : ∀ x : F, (x ^ m) ^ 3 = x ^ d := by
      intro x
      rw [← pow_mul, mul_comm m 3]
      dsimp only [m]
      split_ifs
      · rw [mul_add, hd_eq, hq_eq, pow_add]
        by_cases hx : x = 0
        · subst hx; rw [zero_pow (by omega), zero_mul]
        · rw [← hcard, FiniteField.pow_card_sub_one_eq_one x hx, mul_one]
      · rw [hd_eq]
    have hweq : walshTransformInt (fun x : F ↦ x ^ d) 0 v =
        walshTransformInt (fun x : F ↦ x ^ 3) 0 v := by
      rw [walshTransformInt_eq_sum, walshTransformInt_eq_sum]
      simp only [zero_mul, zero_add]
      have h1 : (∑ x : F, (-1 : ℤ) ^ (absTrace F (v * x ^ d)).val) =
          ∑ x : F, (-1 : ℤ) ^ (absTrace F (v * (x ^ m) ^ 3)).val :=
        Finset.sum_congr rfl fun x _ ↦ by rw [hpow_eq x]
      rw [h1]
      exact Fintype.sum_bijective (fun x : F ↦ x ^ m) hbij_m _ _ fun _ ↦ rfl
    rw [hweq]
    exact walshTransformInt_cube_sq_le_even hn hcard 0 hv

private lemma abs_rpow_le_of_pow_four_le {w : ℤ} {a : ℝ} (h : (w : ℝ) ^ 4 ≤ (2 : ℝ) ^ a) :
    |(w : ℝ)| ≤ (2 : ℝ) ^ (a / 4) := by
  have h1 : |(w : ℝ)| ^ (4 : ℝ) ≤ ((2 : ℝ) ^ (a / 4)) ^ (4 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_mul_cancel₀ _ (by norm_num)]
    have h4 : |(w : ℝ)| ^ (4 : ℝ) = (w : ℝ) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
    rw [h4]
    exact h
  exact (Real.rpow_le_rpow_iff (abs_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    (by norm_num : (0 : ℝ) < 4)).mp h1

private lemma abs_rpow_le_of_sq_le {w : ℤ} {a : ℝ} (h : (w : ℝ) ^ 2 ≤ (2 : ℝ) ^ a) :
    |(w : ℝ)| ≤ (2 : ℝ) ^ (a / 2) := by
  have h1 : |(w : ℝ)| ^ (2 : ℝ) ≤ ((2 : ℝ) ^ (a / 2)) ^ (2 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_mul_cancel₀ _ (by norm_num)]
    have h2 : |(w : ℝ)| ^ (2 : ℝ) = (w : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [h2]
    exact h
  exact (Real.rpow_le_rpow_iff (abs_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    (by norm_num : (0 : ℝ) < 2)).mp h1

/-- Walsh-transform form of **Lemma 3.8** (odd `n`): every APN power function `x ↦ x^d` over
`F ≃ 𝔽_{2^n}` (`n` odd) satisfies `|f^𝒲(u, v)| ≤ 2^((3n + 1)/4)` for all `u ∈ F`, `v ≠ 0`. -/
theorem apn_pow_abs_walsh_le_odd {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n d : ℕ} (hn : Odd n) (hcard : Fintype.card F = 2 ^ n)
    (hf : IsAPN (fun x : F ↦ x ^ d)) (u : F) {v : F} (hv : v ≠ 0) :
    |(walshTransformInt (fun x : F ↦ x ^ d) u v : ℝ)| ≤
      (2 : ℝ) ^ (((3 * n + 1 : ℕ) : ℝ) / 4) := by
  by_cases hu : u = 0
  · subst hu
    by_cases hd0 : d = 0
    · subst hd0
      have hn1 : n = 1 := by
        by_contra hne
        have hn2 : 2 ≤ n := by have := hn.pos; omega
        have : CharP F 2 := charP_two_of_algebra_zmod
        have hapn := (isAPN_iff_forall_diffCount_le_two _).mp hf 1 one_ne_zero 0
        rw [diffCount_eq_ncard] at hapn
        have hall : {x : F | (x + 1) ^ 0 + x ^ 0 = 0} = Set.univ := by
          ext x; simp [add_self_eq_zero_charTwo]
        rw [hall, Set.ncard_univ, Nat.card_eq_fintype_card, hcard] at hapn
        have : 4 ≤ 2 ^ n := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
        omega
      subst hn1
      have hle : |(walshTransformInt (fun x : F ↦ x ^ 0) 0 v : ℝ)| ≤ 2 := by
        have htri : |walshTransformInt (fun x : F ↦ x ^ 0) 0 v| ≤ (Fintype.card F : ℤ) := by
          rw [walshTransformInt_eq_sum]
          calc
            |∑ x : F, (-1 : ℤ) ^ (absTrace F (0 * x + v * x ^ 0)).val|
                ≤ ∑ x : F, |charTwoSign (absTrace F (0 * x + v * x ^ 0))| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ = (Fintype.card F : ℤ) := by simp [abs_charTwoSign]
        rw [hcard] at htri
        have h2 : ((2 ^ 1 : ℕ) : ℝ) = 2 := by norm_num
        calc
          |(walshTransformInt (fun x : F ↦ x ^ 0) 0 v : ℝ)|
              = ((|walshTransformInt (fun x : F ↦ x ^ 0) 0 v| : ℤ) : ℝ) := by push_cast; rfl
          _ ≤ ((2 ^ 1 : ℕ) : ℝ) := by exact_mod_cast htri
          _ = 2 := h2
      have hpow : (2 : ℝ) ^ (((3 * 1 + 1 : ℕ) : ℝ) / 4) = 2 := by norm_num
      linarith
    · have h0 :=
        (walshTransformInt_pow_zero_u_bound hn.pos (Nat.pos_of_ne_zero hd0) hcard hf hv).1 hn
      rw [h0, Int.cast_zero, abs_zero]
      exact Real.rpow_nonneg (by norm_num) _
  · have h4 := walshTransformInt_pow_four_le_of_ne_zero hn.pos hcard hf hu hv
    have h4r : (walshTransformInt (fun x : F ↦ x ^ d) u v : ℝ) ^ 4 ≤
        (2 : ℝ) ^ ((3 * n + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast h4
    exact abs_rpow_le_of_pow_four_le h4r

/-- Walsh-transform form of **Lemma 3.8** (even `n ≥ 2`): every APN power function `x ↦ x^d` over
`F ≃ 𝔽_{2^n}` (`n ≥ 2` even) satisfies `|f^𝒲(u, v)| ≤ 2^((3n + 2)/4)` for all `u ∈ F`, `v ≠ 0`. -/
theorem apn_pow_abs_walsh_le_even {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n d : ℕ} (hn : 2 ≤ n) (hcard : Fintype.card F = 2 ^ n)
    (hf : IsAPN (fun x : F ↦ x ^ d)) (u : F) {v : F} (hv : v ≠ 0) :
    |(walshTransformInt (fun x : F ↦ x ^ d) u v : ℝ)| ≤
      (2 : ℝ) ^ (((3 * n + 2 : ℕ) : ℝ) / 4) := by
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have : CharP F 2 := charP_two_of_algebra_zmod
    have hapn := (isAPN_iff_forall_diffCount_le_two _).mp hf 1 one_ne_zero 0
    rw [diffCount_eq_ncard] at hapn
    have hall : {x : F | (x + 1) ^ 0 + x ^ 0 = 0} = Set.univ := by
      ext x; simp [add_self_eq_zero_charTwo]
    rw [hall, Set.ncard_univ, Nat.card_eq_fintype_card, hcard] at hapn
    have : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  by_cases hu : u = 0
  · subst hu
    have h2 := (walshTransformInt_pow_zero_u_bound (by omega) hd_pos hcard hf hv).2
    have h4 : (walshTransformInt (fun x : F ↦ x ^ d) 0 v : ℝ) ^ 4 ≤
        (2 : ℝ) ^ ((3 * n + 2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      have h2r : (walshTransformInt (fun x : F ↦ x ^ d) 0 v : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n + 2) := by
        exact_mod_cast h2
      calc
        (walshTransformInt (fun x : F ↦ x ^ d) 0 v : ℝ) ^ 4
            = ((walshTransformInt (fun x : F ↦ x ^ d) 0 v : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ (n + 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2r 2
        _ = (2 : ℝ) ^ (2 * n + 4) := by rw [← pow_mul]; congr 1; omega
        _ ≤ (2 : ℝ) ^ (3 * n + 2) := by
          exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    exact abs_rpow_le_of_pow_four_le h4
  · have h4 := walshTransformInt_pow_four_le_of_ne_zero (by omega) hcard hf hu hv
    have h4r : (walshTransformInt (fun x : F ↦ x ^ d) u v : ℝ) ^ 4 ≤
        (2 : ℝ) ^ ((3 * n + 2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      have h4r' : (walshTransformInt (fun x : F ↦ x ^ d) u v : ℝ) ^ 4 ≤ (2 : ℝ) ^ (3 * n + 1) := by
        exact_mod_cast h4
      exact h4r'.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
    exact abs_rpow_le_of_pow_four_le h4r

/-- **Lemma 3.8 (odd `n`)** (`\label{lem:NL}`, Carlet 2018): Every APN power function `x ↦ x^d`
over `F ≃ 𝔽_{2^n}` (`n` odd) has nonlinearity `𝒩ℒ(f) ≥ 2^(n - 1) - 2^((3n - 3)/4)`. -/
theorem apn_pow_nonlinearity_ge_odd {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n d : ℕ} (hn : Odd n) (hcard : Fintype.card F = 2 ^ n)
    (hf : IsAPN (fun x : F ↦ x ^ d)) :
    (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (((3 * n - 3 : ℕ) : ℝ) / 4) ≤
      nonlinearity (fun x : F ↦ x ^ d) := by
  have hn_pos : 1 ≤ n := hn.pos
  have hge := nonlinearity_ge_of_forall_abs_le (fun x : F ↦ x ^ d)
    (M := (2 : ℝ) ^ (((3 * n + 1 : ℕ) : ℝ) / 4))
    (fun u v hv ↦ apn_pow_abs_walsh_le_odd hn hcard hf u hv)
  have hcard_half : (Fintype.card F : ℝ) / 2 = (2 : ℝ) ^ (n - 1) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
    have : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hn_pos]
    rw [this]; ring
  have hhalf_pow :
      (1 / 2 : ℝ) * (2 : ℝ) ^ (((3 * n + 1 : ℕ) : ℝ) / 4) =
        (2 : ℝ) ^ (((3 * n - 3 : ℕ) : ℝ) / 4) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    have h3n : 3 ≤ 3 * n := by omega
    rw [Nat.cast_sub h3n]
    push_cast
    ring
  rw [hcard_half, hhalf_pow] at hge
  exact hge

/-- **Lemma 3.8 (even `n`)** (`\label{lem:NL}`, Carlet 2018): Every APN power function `x ↦ x^d`
over `F ≃ 𝔽_{2^n}` (`n ≥ 1` even) has nonlinearity `𝒩ℒ(f) ≥ 2^(n - 1) - 2^((3n - 2)/4)`. -/
theorem apn_pow_nonlinearity_ge_even {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n d : ℕ} (hn : 1 ≤ n) (heven : Even n) (hcard : Fintype.card F = 2 ^ n)
    (hf : IsAPN (fun x : F ↦ x ^ d)) :
    (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (((3 * n - 2 : ℕ) : ℝ) / 4) ≤
      nonlinearity (fun x : F ↦ x ^ d) := by
  have hn2 : 2 ≤ n := by rcases heven with ⟨m, rfl⟩; omega
  have hge := nonlinearity_ge_of_forall_abs_le (fun x : F ↦ x ^ d)
    (M := (2 : ℝ) ^ (((3 * n + 2 : ℕ) : ℝ) / 4))
    (fun u v hv ↦ apn_pow_abs_walsh_le_even hn2 hcard hf u hv)
  have hcard_half : (Fintype.card F : ℝ) / 2 = (2 : ℝ) ^ (n - 1) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
    have : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [this]; ring
  have hhalf_pow :
      (1 / 2 : ℝ) * (2 : ℝ) ^ (((3 * n + 2 : ℕ) : ℝ) / 4) =
        (2 : ℝ) ^ (((3 * n - 2 : ℕ) : ℝ) / 4) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    have h3n : 2 ≤ 3 * n := by omega
    rw [Nat.cast_sub h3n]
    push_cast
    ring
  rw [hcard_half, hhalf_pow] at hge
  exact hge

/-! ### Proposition 3.9: Nonlinearity Lower Bound for the Modified Dobbertin Function -/

private lemma walshTransformInt_dobbertinModified_decomp {K L : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] [Field L] [Fintype L] [Algebra (ZMod 2) L] [Algebra K L]
    {k : ℕ} (hk : 1 ≤ k) (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    (g : K → K) (u v : L) :
    walshTransformInt (dobbertinModified K L k g) u v =
      walshTransformInt (fun x : L ↦ x ^ dobbertinExp k) u v -
        walshTransformInt (fun y : K ↦ y ^ 3) (relTrace K L u) (relTrace K L v) +
        walshTransformInt g (relTrace K L u) (relTrace K L v) := by
  classical
  have : CharP L 2 := charP_two_of_algebra_zmod
  set K_fin : Finset L := Finset.univ.image (algebraMap K L)
  have hmem_K : ∀ x : L, x ∈ K_fin ↔ x ∈ Set.range (algebraMap K L) := fun x ↦ by simp [K_fin]
  have htr_pair : ∀ (y z : K),
      absTrace L (u * algebraMap K L y + v * algebraMap K L z) =
        absTrace K (relTrace K L u * y + relTrace K L v * z) := by
    intro y z
    rw [absTrace_eq_absTrace_relTrace hcardK hcardL, map_add]
    have hsmul : ∀ (w : L) (c : K), relTrace K L (w * algebraMap K L c) = relTrace K L w * c := by
      intro w c
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rw [hsmul u y, hsmul v z]
  rw [walshTransformInt_eq_sum, walshTransformInt_eq_sum,
    walshTransformInt_eq_sum, walshTransformInt_eq_sum]
  have hsplit_f :
      (∑ x : L, (-1 : ℤ) ^ (absTrace L (u * x + v * dobbertinModified K L k g x)).val) =
      (∑ x ∈ K_fin, (-1 : ℤ) ^ (absTrace L (u * x + v * dobbertinModified K L k g x)).val) +
      (∑ x ∈ K_finᶜ, (-1 : ℤ) ^ (absTrace L (u * x + v * dobbertinModified K L k g x)).val) :=
    (Finset.sum_add_sum_compl K_fin _).symm
  have hsplit_d :
      (∑ x : L, (-1 : ℤ) ^ (absTrace L (u * x + v * x ^ dobbertinExp k)).val) =
      (∑ x ∈ K_fin, (-1 : ℤ) ^ (absTrace L (u * x + v * x ^ dobbertinExp k)).val) +
      (∑ x ∈ K_finᶜ, (-1 : ℤ) ^ (absTrace L (u * x + v * x ^ dobbertinExp k)).val) :=
    (Finset.sum_add_sum_compl K_fin _).symm
  have hcompl_eq :
      (∑ x ∈ K_finᶜ, (-1 : ℤ) ^ (absTrace L (u * x + v * dobbertinModified K L k g x)).val) =
      (∑ x ∈ K_finᶜ, (-1 : ℤ) ^ (absTrace L (u * x + v * x ^ dobbertinExp k)).val) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hnotK : x ∉ Set.range (algebraMap K L) := by
      rw [← hmem_K]; exact Finset.mem_compl.mp hx
    rw [dobbertinModified_of_notMem hcardK hcardL g hnotK]
  have hK_f :
      (∑ x ∈ K_fin, (-1 : ℤ) ^ (absTrace L (u * x + v * dobbertinModified K L k g x)).val) =
      ∑ y : K, (-1 : ℤ) ^ (absTrace K (relTrace K L u * y + relTrace K L v * g y)).val := by
    rw [Finset.sum_image (fun a _ b _ h ↦ (algebraMap K L).injective h)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [dobbertinModified_algebraMap hk hcardK, htr_pair]
  have hK_d :
      (∑ x ∈ K_fin, (-1 : ℤ) ^ (absTrace L (u * x + v * x ^ dobbertinExp k)).val) =
      ∑ y : K, (-1 : ℤ) ^ (absTrace K (relTrace K L u * y + relTrace K L v * y ^ 3)).val := by
    rw [Finset.sum_image (fun a _ b _ h ↦ (algebraMap K L).injective h)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [pow_dobbertinExp_eq_cube_of_mem hk hcardK y, htr_pair]
  linarith

/-- **Proposition 3.9 (odd `k`)**: For odd `k ≥ 1`, `n = 5k`, and any
`g : K → K`, the modified Dobbertin function `f = dobbertinModified K L k g` satisfies
`𝒩ℒ(f) ≥ 2^(n - 1) - 2^((3n - 3)/4) - 2^((k - 1)/2) - 2^(k - 1)`. -/
theorem prop_nonlinearity_odd {K L : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [Field L] [Fintype L] [Algebra (ZMod 2) L] [Algebra K L]
    {k : ℕ} (hk : Odd k) (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    (g : K → K) :
    let n := 5 * k
    (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (((3 * n - 3 : ℕ) : ℝ) / 4) -
      (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2) - (2 : ℝ) ^ (k - 1) ≤
      nonlinearity (dobbertinModified K L k g) := by
  have : CharP L 2 := charP_two_of_algebra_zmod
  intro n
  have hk_pos : 1 ≤ k := hk.pos
  have hn_odd : Odd n := by rcases hk with ⟨m, rfl⟩; exact ⟨5 * m + 2, by omega⟩
  have hd_apn : IsAPN (fun x : L ↦ x ^ dobbertinExp k) := dobbertin_isAPN hk_pos hcardK hcardL
  set M : ℝ := (2 : ℝ) ^ (((3 * n + 1 : ℕ) : ℝ) / 4) +
    (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) + (2 : ℝ) ^ k
  have hbound : ∀ u v : L, v ≠ 0 →
      |(walshTransformInt (dobbertinModified K L k g) u v : ℝ)| ≤ M := by
    intro u v hv
    have hdec := walshTransformInt_dobbertinModified_decomp hk_pos hcardK hcardL g u v
    have hdob := apn_pow_abs_walsh_le_odd hn_odd hcardL hd_apn u hv
    by_cases hv' : relTrace K L v = 0
    · -- Exact cancellation of the two subfield sums when Tr_{L/K}(v) = 0!
      have hcancel :
          walshTransformInt (fun y : K ↦ y ^ 3) (relTrace K L u) (relTrace K L v) =
          walshTransformInt g (relTrace K L u) (relTrace K L v) := by
        rw [walshTransformInt_eq_sum, walshTransformInt_eq_sum, hv']; simp
      rw [hdec, hcancel, sub_add_cancel]
      have hpos1 : (0 : ℝ) ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
      have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      linarith
    · have hcube_z := walshTransformInt_cube_sq_le_odd hk hcardK (relTrace K L u) hv'
      have hcube_r :
          (walshTransformInt (fun y : K ↦ y ^ 3) (relTrace K L u) (relTrace K L v) : ℝ) ^ 2 ≤
            (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast hcube_z
      have hcube_abs :
          |(walshTransformInt (fun y : K ↦ y ^ 3) (relTrace K L u) (relTrace K L v) : ℝ)| ≤
            (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := abs_rpow_le_of_sq_le hcube_r
      have hg_abs :
          |(walshTransformInt g (relTrace K L u) (relTrace K L v) : ℝ)| ≤ (2 : ℝ) ^ k := by
        have htri :
            |walshTransformInt g (relTrace K L u) (relTrace K L v)| ≤ (Fintype.card K : ℤ) := by
          rw [walshTransformInt_eq_sum]
          calc
            |∑ y : K, (-1 : ℤ) ^ (absTrace K (relTrace K L u * y + relTrace K L v * g y)).val|
                ≤ ∑ y : K, |charTwoSign (absTrace K (relTrace K L u * y + relTrace K L v * g y))| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ = (Fintype.card K : ℤ) := by simp [abs_charTwoSign]
        rw [hcardK] at htri
        have htrir : (|walshTransformInt g (relTrace K L u) (relTrace K L v)| : ℝ) ≤
            ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast htri
        simpa using htrir
      have hdec_r : (walshTransformInt (dobbertinModified K L k g) u v : ℝ) =
          (walshTransformInt (fun x : L ↦ x ^ dobbertinExp k) u v : ℝ) -
            (walshTransformInt (fun y : K ↦ y ^ 3) (relTrace K L u) (relTrace K L v) : ℝ) +
            (walshTransformInt g (relTrace K L u) (relTrace K L v) : ℝ) := by
        exact_mod_cast hdec
      rw [hdec_r]
      have htri1 := abs_add_le
        ((walshTransformInt (fun x : L ↦ x ^ dobbertinExp k) u v : ℝ) -
          (walshTransformInt (fun y : K ↦ y ^ 3) (relTrace K L u) (relTrace K L v) : ℝ))
        (walshTransformInt g (relTrace K L u) (relTrace K L v) : ℝ)
      have htri2 := abs_sub
        (walshTransformInt (fun x : L ↦ x ^ dobbertinExp k) u v : ℝ)
        (walshTransformInt (fun y : K ↦ y ^ 3) (relTrace K L u) (relTrace K L v) : ℝ)
      linarith
  have hge := nonlinearity_ge_of_forall_abs_le (dobbertinModified K L k g) M hbound
  have hcard_half : (Fintype.card L : ℝ) / 2 = (2 : ℝ) ^ (n - 1) := by
    rw [hcardL, Nat.cast_pow, Nat.cast_ofNat]
    have : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [this]; ring
  have hp1 : (1 / 2 : ℝ) * (2 : ℝ) ^ (((3 * n + 1 : ℕ) : ℝ) / 4) =
      (2 : ℝ) ^ (((3 * n - 3 : ℕ) : ℝ) / 4) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; rw [Nat.cast_sub (by omega : 3 ≤ 3 * n)]; push_cast; ring
  have hp2 : (1 / 2 : ℝ) * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) =
      (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; rw [Nat.cast_sub hk_pos]; push_cast; ring
  have hp3 : (1 / 2 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) := by
    have : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk_pos]
    rw [this]; ring
  have hM : (1 / 2 : ℝ) * M = (2 : ℝ) ^ (((3 * n - 3 : ℕ) : ℝ) / 4) +
      (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2) + (2 : ℝ) ^ (k - 1) := by
    dsimp only [M]; linarith [hp1, hp2, hp3]
  rw [hcard_half, hM] at hge
  linarith

/-- **Proposition 3.9 (even `k`)**: For even `k ≥ 2`, `n = 5k`, and any
`g : K → K`, the modified Dobbertin function `f = dobbertinModified K L k g` satisfies
`𝒩ℒ(f) ≥ 2^(n - 1) - 2^((3n - 2)/4) - 2^(k/2) - 2^(k - 1)`. -/
theorem prop_nonlinearity_even {K L : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [Field L] [Fintype L] [Algebra (ZMod 2) L] [Algebra K L]
    {k : ℕ} (hk_pos : 1 ≤ k) (heven : Even k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    (g : K → K) :
    let n := 5 * k
    (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (((3 * n - 2 : ℕ) : ℝ) / 4) -
      (2 : ℝ) ^ ((k : ℝ) / 2) - (2 : ℝ) ^ (k - 1) ≤
      nonlinearity (dobbertinModified K L k g) := by
  have : CharP L 2 := charP_two_of_algebra_zmod
  intro n
  have hk2 : 2 ≤ k := by rcases heven with ⟨m, rfl⟩; omega
  have hd_apn : IsAPN (fun x : L ↦ x ^ dobbertinExp k) := dobbertin_isAPN hk_pos hcardK hcardL
  set M : ℝ := (2 : ℝ) ^ (((3 * n + 2 : ℕ) : ℝ) / 4) +
    (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) + (2 : ℝ) ^ k
  have hbound : ∀ u v : L, v ≠ 0 →
      |(walshTransformInt (dobbertinModified K L k g) u v : ℝ)| ≤ M := by
    intro u v hv
    have hdec := walshTransformInt_dobbertinModified_decomp hk_pos hcardK hcardL g u v
    have hdob := apn_pow_abs_walsh_le_even (by omega) hcardL hd_apn u hv
    by_cases hv' : relTrace K L v = 0
    · have hcancel :
          walshTransformInt (fun y : K ↦ y ^ 3) (relTrace K L u) (relTrace K L v) =
          walshTransformInt g (relTrace K L u) (relTrace K L v) := by
        rw [walshTransformInt_eq_sum, walshTransformInt_eq_sum, hv']; simp
      rw [hdec, hcancel, sub_add_cancel]
      have hpos1 : (0 : ℝ) ≤ (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
      have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      linarith
    · have hcube_z := walshTransformInt_cube_sq_le_even hk_pos hcardK (relTrace K L u) hv'
      have hcube_r :
          (walshTransformInt (fun y : K ↦ y ^ 3) (relTrace K L u) (relTrace K L v) : ℝ) ^ 2 ≤
            (2 : ℝ) ^ ((k + 2 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast hcube_z
      have hcube_abs :
          |(walshTransformInt (fun y : K ↦ y ^ 3) (relTrace K L u) (relTrace K L v) : ℝ)| ≤
            (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) := abs_rpow_le_of_sq_le hcube_r
      have hg_abs :
          |(walshTransformInt g (relTrace K L u) (relTrace K L v) : ℝ)| ≤ (2 : ℝ) ^ k := by
        have htri :
            |walshTransformInt g (relTrace K L u) (relTrace K L v)| ≤ (Fintype.card K : ℤ) := by
          rw [walshTransformInt_eq_sum]
          calc
            |∑ y : K, (-1 : ℤ) ^ (absTrace K (relTrace K L u * y + relTrace K L v * g y)).val|
                ≤ ∑ y : K, |charTwoSign (absTrace K (relTrace K L u * y + relTrace K L v * g y))| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ = (Fintype.card K : ℤ) := by simp [abs_charTwoSign]
        rw [hcardK] at htri
        have htrir : (|walshTransformInt g (relTrace K L u) (relTrace K L v)| : ℝ) ≤
            ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast htri
        simpa using htrir
      have hdec_r : (walshTransformInt (dobbertinModified K L k g) u v : ℝ) =
          (walshTransformInt (fun x : L ↦ x ^ dobbertinExp k) u v : ℝ) -
            (walshTransformInt (fun y : K ↦ y ^ 3) (relTrace K L u) (relTrace K L v) : ℝ) +
            (walshTransformInt g (relTrace K L u) (relTrace K L v) : ℝ) := by
        exact_mod_cast hdec
      rw [hdec_r]
      have htri1 := abs_add_le
        ((walshTransformInt (fun x : L ↦ x ^ dobbertinExp k) u v : ℝ) -
          (walshTransformInt (fun y : K ↦ y ^ 3) (relTrace K L u) (relTrace K L v) : ℝ))
        (walshTransformInt g (relTrace K L u) (relTrace K L v) : ℝ)
      have htri2 := abs_sub
        (walshTransformInt (fun x : L ↦ x ^ dobbertinExp k) u v : ℝ)
        (walshTransformInt (fun y : K ↦ y ^ 3) (relTrace K L u) (relTrace K L v) : ℝ)
      linarith
  have hge := nonlinearity_ge_of_forall_abs_le (dobbertinModified K L k g) M hbound
  have hcard_half : (Fintype.card L : ℝ) / 2 = (2 : ℝ) ^ (n - 1) := by
    rw [hcardL, Nat.cast_pow, Nat.cast_ofNat]
    have : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [this]; ring
  have hp1 : (1 / 2 : ℝ) * (2 : ℝ) ^ (((3 * n + 2 : ℕ) : ℝ) / 4) =
      (2 : ℝ) ^ (((3 * n - 2 : ℕ) : ℝ) / 4) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; rw [Nat.cast_sub (by omega : 2 ≤ 3 * n)]; push_cast; ring
  have hp2 : (1 / 2 : ℝ) * (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) =
      (2 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  have hp3 : (1 / 2 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) := by
    have : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk_pos]
    rw [this]; ring
  have hM : (1 / 2 : ℝ) * M = (2 : ℝ) ^ (((3 * n - 2 : ℕ) : ℝ) / 4) +
      (2 : ℝ) ^ ((k : ℝ) / 2) + (2 : ℝ) ^ (k - 1) := by
    dsimp only [M]; linarith [hp1, hp2, hp3]
  rw [hcard_half, hM] at hge
  linarith

end Papers.arxiv_2103_10687
