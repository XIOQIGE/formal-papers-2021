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
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-!
# Algebraic Degree Bounds, EA-Invariance, and Higher-Order Derivatives

This module provides the finite-field algebraic degree toolkit supporting Section 6.2 of Benjamin
Chase and Petr Lisoněk, *Construction of APN permutations via Walsh zero spaces*
(`arXiv:2110.15582v1`), working over any finite field `F` of characteristic `2` equipped with
`[Algebra (ZMod 2) F]`:

* `binaryWeight_add_le`: subadditivity of binary weight `binaryWeight (a + b) ≤ binaryWeight a +
  binaryWeight b`.
* `algebraicDegree_sum_le`, `algebraicDegree_pow_le`, `algebraicDegree_mul_le`: degree bounds
  for sums, arbitrary powers, and pointwise products on `F`.
* `linearMap_eq_sum_frob`, `algebraicDegree_affine_le_one`, `algebraicDegree_comp_affine_le`,
  `algebraicDegree_affine_comp_le`: linearized polynomial representation of `𝔽₂`-linear maps and
  stability of algebraic degree under affine pre- and post-composition.
* `algebraicDegree_eq_of_isEAEquiv`: invariance of `FiniteField.algebraicDegree` under EA
  equivalence for functions of algebraic degree `≥ 2`.
* `sum_powerset_eq_zero_of_algebraicDegree_lt`: vanishing of $d$-th order derivatives
  $\sum_{S \subseteq \mathrm{Fin}\, d} f(\sum_{j \in S} v_j) = 0$ whenever `algebraicDegree f < d`.
-/

public section

namespace Papers.arxiv_2110_15582

/-! ### 1. Binary Weight and Algebraic Degree Bounds -/

section AlgebraicDegreeAPI

/-- Subadditivity of binary weight: `binaryWeight (a + b) ≤ binaryWeight a + binaryWeight b`. -/
theorem binaryWeight_add_le (a b : ℕ) :
    FiniteField.binaryWeight (a + b) ≤
      FiniteField.binaryWeight a + FiniteField.binaryWeight b := by
  induction hn : a + b using Nat.strong_induction_on generalizing a b with
  | ind s ih =>
    rcases eq_or_ne s 0 with rfl | hs0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      simp [ha, hb, FiniteField.binaryWeight_zero]
    · set q₁ := a / 2
      set r₁ := a % 2
      set q₂ := b / 2
      set r₂ := b % 2
      have ha_eq : a = 2 * q₁ + r₁ := (Nat.div_add_mod a 2).symm
      have hb_eq : b = 2 * q₂ + r₂ := (Nat.div_add_mod b 2).symm
      have hr₁ : r₁ = 0 ∨ r₁ = 1 := by omega
      have hr₂ : r₂ = 0 ∨ r₂ = 1 := by omega
      rw [← hn]
      rcases hr₁ with h1 | h1 <;> rcases hr₂ with h2 | h2
      · rw [ha_eq, hb_eq, h1, h2, add_zero, add_zero, ← mul_add,
          FiniteField.binaryWeight_two_mul, FiniteField.binaryWeight_two_mul,
          FiniteField.binaryWeight_two_mul]
        exact ih (q₁ + q₂) (by omega) q₁ q₂ rfl
      · rw [ha_eq, hb_eq, h1, h2, add_zero,
          show 2 * q₁ + (2 * q₂ + 1) = 2 * (q₁ + q₂) + 1 by omega,
          FiniteField.binaryWeight_two_mul_add_one, FiniteField.binaryWeight_two_mul,
          FiniteField.binaryWeight_two_mul_add_one]
        have := ih (q₁ + q₂) (by omega) q₁ q₂ rfl
        omega
      · rw [ha_eq, hb_eq, h1, h2, add_zero,
          show 2 * q₁ + 1 + 2 * q₂ = 2 * (q₁ + q₂) + 1 by omega,
          FiniteField.binaryWeight_two_mul_add_one, FiniteField.binaryWeight_two_mul_add_one,
          FiniteField.binaryWeight_two_mul]
        have := ih (q₁ + q₂) (by omega) q₁ q₂ rfl
        omega
      · rw [ha_eq, hb_eq, h1, h2,
          show 2 * q₁ + 1 + (2 * q₂ + 1) = 2 * (q₁ + q₂ + 1) by omega,
          FiniteField.binaryWeight_two_mul, FiniteField.binaryWeight_two_mul_add_one,
          FiniteField.binaryWeight_two_mul_add_one]
        have hstep1 := ih (q₁ + q₂ + 1) (by omega) (q₁ + q₂) 1 rfl
        have hstep2 := ih (q₁ + q₂) (by omega) q₁ q₂ rfl
        rw [FiniteField.binaryWeight_one] at hstep1
        omega

private lemma binaryWeight_mul_two_pow_add_of_lt (q r n : ℕ) (hr : r < 2 ^ n) :
    FiniteField.binaryWeight (q * 2 ^ n + r) =
      FiniteField.binaryWeight q + FiniteField.binaryWeight r := by
  induction n generalizing r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    simp [hr0, FiniteField.binaryWeight_zero]
  | succ n ih =>
    have h2n : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hr_div : r / 2 < 2 ^ n := by omega
    have hq2 : q * 2 ^ (n + 1) = 2 * (q * 2 ^ n) := by ring
    have hrm : 2 * (r / 2) + r % 2 = r := Nat.div_add_mod r 2
    have hsplit : q * 2 ^ (n + 1) + r = 2 * (q * 2 ^ n + r / 2) + r % 2 := by omega
    have hrm_cases : r % 2 = 0 ∨ r % 2 = 1 := by omega
    rcases hrm_cases with h0 | h1
    · rw [hsplit, h0, add_zero, FiniteField.binaryWeight_two_mul, ih (r / 2) hr_div]
      conv_rhs => rw [← Nat.div_add_mod r 2, h0, add_zero, FiniteField.binaryWeight_two_mul]
    · rw [hsplit, h1, FiniteField.binaryWeight_two_mul_add_one, ih (r / 2) hr_div]
      conv_rhs => rw [← Nat.div_add_mod r 2, h1, FiniteField.binaryWeight_two_mul_add_one]
      omega

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

omit [Algebra (ZMod 2) F] in
/-- Algebraic degree of a finite sum of functions is at most the supremum of their degrees. -/
theorem algebraicDegree_sum_le {ι : Type*} (s : Finset ι) (g : ι → F → F) :
    FiniteField.algebraicDegree (fun x ↦ ∑ i ∈ s, g i x) ≤
      s.sup (fun i ↦ FiniteField.algebraicDegree (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.sup_empty]
    change FiniteField.algebraicDegree (fun _ : F ↦ (0 : F)) ≤ 0
    rw [FiniteField.algebraicDegree_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.sup_insert]
    have hadd := FiniteField.algebraicDegree_add_le (g a) (fun x ↦ ∑ i ∈ s, g i x)
    exact hadd.trans (max_le_max_left _ ih)

/-- For any exponent `k : ℕ`, `algebraicDegree (fun x : F ↦ x ^ k) ≤ binaryWeight k`. -/
theorem algebraicDegree_pow_le (k : ℕ) :
    FiniteField.algebraicDegree (fun x : F ↦ x ^ k) ≤ FiniteField.binaryWeight k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    set n := Module.finrank (ZMod 2) F
    have hcard : Nat.card F = 2 ^ n := natCard_eq_two_pow_finrank F
    by_cases hk : k < 2 ^ n
    · have hk' : k < Nat.card F := by rw [hcard]; exact hk
      have h := FiniteField.algebraicDegree_monomial_le (1 : F) hk'
      simpa using h
    · push Not at hk
      set q := k / 2 ^ n
      set r := k % 2 ^ n
      have h2n_ge : 2 ≤ 2 ^ n := by
        have hpos : 1 ≤ n := finrank_pos_of_algebra F
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpos
      have hq_pos : 1 ≤ q := Nat.div_pos hk (by omega)
      have hr_lt : r < 2 ^ n := Nat.mod_lt k (by omega)
      have hk_eq : k = q * 2 ^ n + r := by
        have := Nat.div_add_mod k (2 ^ n)
        rw [mul_comm] at this
        exact this.symm
      have hfun : (fun x : F ↦ x ^ k) = fun x : F ↦ x ^ (q + r) := by
        funext x
        rw [hk_eq, pow_add, mul_comm q (2 ^ n), pow_mul, pow_two_pow_finrank x, ← pow_add]
      have hlt : q + r < k := by
        have : 2 * q ≤ q * 2 ^ n := by nlinarith
        omega
      rw [hfun]
      have hbw : FiniteField.binaryWeight (q + r) ≤ FiniteField.binaryWeight k := by
        rw [hk_eq, binaryWeight_mul_two_pow_add_of_lt q r n hr_lt]
        exact binaryWeight_add_le q r
      exact (ih (q + r) hlt).trans hbw

/-- Pointwise product of two functions has algebraic degree at most the sum of their degrees. -/
theorem algebraicDegree_mul_le (f g : F → F) :
    FiniteField.algebraicDegree (fun x ↦ f x * g x) ≤
      FiniteField.algebraicDegree f + FiniteField.algebraicDegree g := by
  let pf := FiniteField.univariatePoly f
  let pg := FiniteField.univariatePoly g
  have hfun :
      (fun x : F ↦ f x * g x) =
        fun x ↦ ∑ i ∈ pf.support, ∑ j ∈ pg.support,
          (pf.coeff i * pg.coeff j) * x ^ (i + j) := by
    funext x
    have hf : f x = ∑ i ∈ pf.support, pf.coeff i * x ^ i := by
      rw [← FiniteField.eval_univariatePoly f x]
      conv_lhs => rw [(FiniteField.univariatePoly f).as_sum_support_C_mul_X_pow]
      simp [Polynomial.eval_finsetSum, pf]
    have hg : g x = ∑ j ∈ pg.support, pg.coeff j * x ^ j := by
      rw [← FiniteField.eval_univariatePoly g x]
      conv_lhs => rw [(FiniteField.univariatePoly g).as_sum_support_C_mul_X_pow]
      simp [Polynomial.eval_finsetSum, pg]
    rw [hf, hg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]
    ring
  rw [hfun]
  refine (algebraicDegree_sum_le pf.support _).trans (Finset.sup_le fun i hi ↦ ?_)
  refine (algebraicDegree_sum_le pg.support _).trans (Finset.sup_le fun j hj ↦ ?_)
  have hsmul :
      FiniteField.algebraicDegree (fun x : F ↦ (pf.coeff i * pg.coeff j) * x ^ (i + j)) ≤
        FiniteField.algebraicDegree (fun x : F ↦ x ^ (i + j)) :=
    FiniteField.algebraicDegree_smul_le (pf.coeff i * pg.coeff j) (fun x : F ↦ x ^ (i + j))
  have hle_i : FiniteField.binaryWeight i ≤ FiniteField.algebraicDegree f :=
    Finset.le_sup (f := FiniteField.binaryWeight) hi
  have hle_j : FiniteField.binaryWeight j ≤ FiniteField.algebraicDegree g :=
    Finset.le_sup (f := FiniteField.binaryWeight) hj
  exact hsmul.trans ((algebraicDegree_pow_le (i + j)).trans
    ((binaryWeight_add_le i j).trans (Nat.add_le_add hle_i hle_j)))

/-- Every `ZMod 2`-linear map `L : F →ₗ[ZMod 2] F` is a linearized polynomial
`L x = ∑ k : Fin n, c k * x ^ 2 ^ k`. -/
theorem linearMap_eq_sum_frob (L : F →ₗ[ZMod 2] F) :
    ∃ c : Fin (Module.finrank (ZMod 2) F) → F,
      ∀ x : F, L x = ∑ k : Fin (Module.finrank (ZMod 2) F), c k * x ^ 2 ^ (k : ℕ) := by
  set n := Module.finrank (ZMod 2) F
  have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  let Φ : (Fin n → F) →ₗ[ZMod 2] (F →ₗ[ZMod 2] F) :=
    { toFun := fun c ↦
        { toFun := fun x ↦ ∑ k : Fin n, c k * x ^ 2 ^ (k : ℕ)
          map_add' := fun x y ↦ by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [add_pow_two_pow_of_algebra, mul_add]
          map_smul' := fun r x ↦ by
            rw [RingHom.id_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rcases zmod_two_eq_zero_or_one r with rfl | rfl
            · rw [zero_smul, zero_smul, zero_pow (pow_ne_zero _ two_ne_zero), mul_zero]
            · rw [one_smul, one_smul] }
      map_add' := fun c₁ c₂ ↦ by
        ext x
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext x
        simp [Finset.smul_sum] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    let p : Polynomial F := ∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (2 ^ (k : ℕ))
    have hp_deg : p.natDegree < Nat.card F := by
      have hcard : Nat.card F = 2 ^ n := natCard_eq_two_pow_finrank F
      rw [hcard]
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      have hle : p.natDegree ≤ 2 ^ n - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ by
          refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
          exact Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) k.isLt)
      omega
    have hp_eval : ∀ x : F, p.eval x = 0 := by
      intro x
      have hx : Φ c x = 0 := by rw [hc]; rfl
      change ∑ k : Fin n, c k * x ^ 2 ^ (k : ℕ) = 0 at hx
      simpa [p, Polynomial.eval_finsetSum] using hx
    have hp0 : p = 0 := by
      have h1 := FiniteField.eq_univariatePoly_of_natDegree_lt hp_deg hp_eval
      have h2 : FiniteField.univariatePoly (fun _ : F ↦ (0 : F)) = 0 := by
        rw [FiniteField.univariatePoly_const, map_zero]
      exact h1.trans h2
    funext k
    have hcoeff : p.coeff (2 ^ (k : ℕ)) = c k := by
      simp only [p, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        have hne : 2 ^ (j : ℕ) ≠ 2 ^ (k : ℕ) := fun h ↦
          hjk (Fin.ext (Nat.pow_right_injective (by decide : 1 < 2) h))
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right fun h ↦ absurd h.symm hne]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    change c k = 0
    rw [← hcoeff, hp0, Polynomial.coeff_zero]
  have hfin : Module.finrank (ZMod 2) (Fin n → F) = Module.finrank (ZMod 2) (F →ₗ[ZMod 2] F) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_linearMap]
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  obtain ⟨c, hc⟩ := hsurj L
  exact ⟨c, fun x ↦ by rw [← hc]; rfl⟩

/-- Every `ZMod 2`-affine map `A : F →ᵃ[ZMod 2] F` has algebraic degree at most `1`. -/
theorem algebraicDegree_affine_le_one (A : F →ᵃ[ZMod 2] F) :
    FiniteField.algebraicDegree A ≤ 1 := by
  obtain ⟨c, hc⟩ := linearMap_eq_sum_frob A.linear
  have hfun : (A : F → F) = (fun _ : F ↦ A 0) +
      fun x : F ↦ ∑ k : Fin (Module.finrank (ZMod 2) F), c k * x ^ 2 ^ (k : ℕ) := by
    funext x
    have hx : A x = A.linear x + A 0 := by
      simpa using A.map_vadd (0 : F) x
    rw [hx, hc x, add_comm]
    rfl
  rw [hfun]
  refine (FiniteField.algebraicDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [FiniteField.algebraicDegree_const]
    exact Nat.zero_le 1
  · refine (algebraicDegree_sum_le Finset.univ _).trans (Finset.sup_le fun k _ ↦ ?_)
    have h1 := FiniteField.algebraicDegree_smul_le (c k) (fun x : F ↦ x ^ 2 ^ (k : ℕ))
    have h2 := algebraicDegree_pow_le (F := F) (2 ^ (k : ℕ))
    rw [FiniteField.binaryWeight_two_pow] at h2
    exact h1.trans h2

/-- Precomposing with a `ZMod 2`-affine map does not increase algebraic degree. -/
theorem algebraicDegree_comp_affine_le (f : F → F) (A : F →ᵃ[ZMod 2] F) :
    FiniteField.algebraicDegree (f ∘ A) ≤ FiniteField.algebraicDegree f := by
  have : CharP F 2 := charP_two_of_algebra F
  have hpow : ∀ m : ℕ,
      FiniteField.algebraicDegree (fun x : F ↦ (A x) ^ m) ≤ FiniteField.binaryWeight m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [FiniteField.binaryWeight_zero]
      · set q := m / 2
        set r := m % 2
        have hm_eq : m = 2 * q + r := (Nat.div_add_mod m 2).symm
        have hr : r = 0 ∨ r = 1 := by omega
        rcases hr with h0 | h1
        · rw [hm_eq, h0, add_zero, FiniteField.binaryWeight_two_mul]
          have hfun : (fun x : F ↦ (A x) ^ (2 * q)) = fun x : F ↦ ((A x) ^ q) ^ 2 := by
            funext x; rw [mul_comm 2 q, pow_mul]
          rw [hfun, FiniteField.algebraicDegree_pow_two_comp]
          exact ih q (by omega)
        · rw [hm_eq, h1, FiniteField.binaryWeight_two_mul_add_one]
          have hfun : (fun x : F ↦ (A x) ^ (2 * q + 1)) =
              fun x : F ↦ ((A x) ^ q) ^ 2 * A x := by
            funext x; rw [pow_succ, mul_comm 2 q, pow_mul]
          rw [hfun]
          refine (algebraicDegree_mul_le (fun x : F ↦ ((A x) ^ q) ^ 2) A).trans ?_
          rw [FiniteField.algebraicDegree_pow_two_comp]
          exact Nat.add_le_add (ih q (by omega)) (algebraicDegree_affine_le_one A)
  let p := FiniteField.univariatePoly f
  have hfun : (f ∘ A) = fun x : F ↦ ∑ i ∈ p.support, p.coeff i * (A x) ^ i := by
    funext x
    change f (A x) = _
    rw [← FiniteField.eval_univariatePoly f (A x)]
    conv_lhs => rw [(FiniteField.univariatePoly f).as_sum_support_C_mul_X_pow]
    simp [Polynomial.eval_finsetSum, p]
  rw [hfun]
  refine (algebraicDegree_sum_le p.support _).trans (Finset.sup_le fun i hi ↦ ?_)
  have h1 := FiniteField.algebraicDegree_smul_le (p.coeff i) (fun x : F ↦ (A x) ^ i)
  have hle : FiniteField.binaryWeight i ≤ FiniteField.algebraicDegree f :=
    Finset.le_sup (f := FiniteField.binaryWeight) hi
  exact h1.trans ((hpow i).trans hle)

/-- Postcomposing with a `ZMod 2`-affine map does not increase algebraic degree. -/
theorem algebraicDegree_affine_comp_le (A : F →ᵃ[ZMod 2] F) (f : F → F) :
    FiniteField.algebraicDegree (A ∘ f) ≤ FiniteField.algebraicDegree f := by
  have : CharP F 2 := charP_two_of_algebra F
  obtain ⟨c, hc⟩ := linearMap_eq_sum_frob A.linear
  have hfun : (A ∘ f) = (fun _ : F ↦ A 0) +
      fun x : F ↦ ∑ k : Fin (Module.finrank (ZMod 2) F), c k * (f x) ^ 2 ^ (k : ℕ) := by
    funext x
    change A (f x) = _
    have hx : A (f x) = A.linear (f x) + A 0 := by simpa using A.map_vadd (0 : F) (f x)
    rw [hx, hc (f x), add_comm]
    rfl
  rw [hfun]
  refine (FiniteField.algebraicDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [FiniteField.algebraicDegree_const]
    exact Nat.zero_le _
  · refine (algebraicDegree_sum_le Finset.univ _).trans (Finset.sup_le fun k _ ↦ ?_)
    have h1 := FiniteField.algebraicDegree_smul_le (c k) (fun x : F ↦ (f x) ^ 2 ^ (k : ℕ))
    have hpow : ∀ m : ℕ,
        FiniteField.algebraicDegree (fun x : F ↦ (f x) ^ 2 ^ m) =
          FiniteField.algebraicDegree f := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hsq : (fun x : F ↦ (f x) ^ 2 ^ (m + 1)) = fun x : F ↦ ((f x) ^ 2 ^ m) ^ 2 := by
          funext x; rw [pow_succ, pow_mul]
        rw [hsq, FiniteField.algebraicDegree_pow_two_comp, ih]
    rw [hpow (k : ℕ)] at h1
    exact h1

/-- **EA-invariance of algebraic degree**: if `f` and `g` are EA-equivalent over `ZMod 2` and
`2 ≤ FiniteField.algebraicDegree f`, then `FiniteField.algebraicDegree f =
FiniteField.algebraicDegree g`. -/
theorem algebraicDegree_eq_of_isEAEquiv {f g : F → F}
    (h : Function.IsEAEquiv f g) (hf : 2 ≤ FiniteField.algebraicDegree f) :
    FiniteField.algebraicDegree f = FiniteField.algebraicDegree g := by
  rcases (Function.isEAEquivOver_iff (k := ZMod 2)).mp h with ⟨L₁, L₂, A, hfg⟩
  have hle1 : FiniteField.algebraicDegree f ≤ max (FiniteField.algebraicDegree g) 1 := by
    have hfun : f = (L₂.toAffineMap ∘ (g ∘ L₁.toAffineMap)) + (A ∘ L₁.toAffineMap) := by
      funext x; exact hfg x
    rw [hfun]
    refine (FiniteField.algebraicDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact ((algebraicDegree_affine_comp_le L₂.toAffineMap _).trans
        (algebraicDegree_comp_affine_le g L₁.toAffineMap)).trans (le_max_left _ _)
    · exact ((algebraicDegree_comp_affine_le A L₁.toAffineMap).trans
        (algebraicDegree_affine_le_one A)).trans (le_max_right _ _)
  have hle2 : FiniteField.algebraicDegree g ≤ max (FiniteField.algebraicDegree f) 1 := by
    have hfun : g = (L₂.symm.toAffineMap ∘ ((f ∘ L₁.symm.toAffineMap) + (A : F → F))) := by
      funext y
      change g y = L₂.symm (f (L₁.symm y) + A y)
      have hx := hfg (L₁.symm y)
      rw [L₁.apply_symm_apply] at hx
      rw [hx, add_assoc, add_self_eq_zero_of_algebra, add_zero, L₂.symm_apply_apply]
    rw [hfun]
    refine (algebraicDegree_affine_comp_le L₂.symm.toAffineMap _).trans ?_
    refine (FiniteField.algebraicDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (algebraicDegree_comp_affine_le f L₁.symm.toAffineMap).trans (le_max_left _ _)
    · exact (algebraicDegree_affine_le_one A).trans (le_max_right _ _)
  omega

end AlgebraicDegreeAPI

/-! ### 2. Vanishing of Higher-Order Derivatives Below the Algebraic Degree -/

section HigherOrderDerivative

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

omit [Finite F] in
private lemma sum_pow_two_pow {ι : Type*} (s : Finset ι) (v : ι → F) (e : ℕ) :
    (∑ j ∈ s, v j) ^ 2 ^ e = ∑ j ∈ s, (v j) ^ 2 ^ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero e two_ne_zero)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_two_pow_of_algebra, ih, Finset.sum_insert ha]

omit [Finite F] [Algebra (ZMod 2) F] in
private lemma exists_pow_eq_prod_two_pow (m : ℕ) :
    ∃ e : Fin (FiniteField.binaryWeight m) → ℕ,
      ∀ x : F, x ^ m = ∏ r : Fin (FiniteField.binaryWeight m), x ^ 2 ^ (e r) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · refine ⟨fun r ↦ absurd r.isLt (by simp [FiniteField.binaryWeight_zero]), fun x ↦ ?_⟩
      simp [FiniteField.binaryWeight_zero]
    · set q := m / 2
      set r := m % 2
      have hm_eq : m = 2 * q + r := (Nat.div_add_mod m 2).symm
      have hr : r = 0 ∨ r = 1 := by omega
      rcases hr with h0 | h1
      · obtain ⟨e, he⟩ := ih q (by omega)
        have hbw : FiniteField.binaryWeight m = FiniteField.binaryWeight q := by
          rw [hm_eq, h0, add_zero, FiniteField.binaryWeight_two_mul]
        refine ⟨fun i ↦ e (Fin.cast hbw i) + 1, fun x ↦ ?_⟩
        conv_lhs => rw [hm_eq, h0, add_zero, mul_comm 2 q, pow_mul, he x, ← Finset.prod_pow]
        refine (Finset.prod_equiv (Fin.castOrderIso hbw).toEquiv (by simp) fun i _ ↦ ?_).symm
        simp [pow_succ, pow_mul]
      · obtain ⟨e, he⟩ := ih q (by omega)
        have hbw : FiniteField.binaryWeight m = FiniteField.binaryWeight q + 1 := by
          rw [hm_eq, h1, FiniteField.binaryWeight_two_mul_add_one]
        let e' : Fin (FiniteField.binaryWeight q + 1) → ℕ :=
          Fin.snoc (fun i ↦ e i + 1) 0
        refine ⟨fun i ↦ e' (Fin.cast hbw i), fun x ↦ ?_⟩
        conv_lhs => rw [hm_eq, h1, pow_succ, mul_comm 2 q, pow_mul, he x, ← Finset.prod_pow]
        have hcast :
            ∏ i : Fin (FiniteField.binaryWeight m), x ^ 2 ^ e' (Fin.cast hbw i) =
              ∏ j : Fin (FiniteField.binaryWeight q + 1), x ^ 2 ^ e' j :=
          Finset.prod_equiv (Fin.castOrderIso hbw).toEquiv (by simp) fun _ _ ↦ rfl
        rw [hcast, Fin.prod_univ_castSucc]
        simp only [e', Fin.snoc_castSucc, Fin.snoc_last, pow_zero, pow_one]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [pow_succ, pow_mul]

/-- If `algebraicDegree f < d`, then the `d`-th order derivative
$\sum_{S \subseteq \mathrm{Fin}\, d} f(\sum_{j \in S} v_j)$ vanishes for every `v : Fin d → F`. -/
theorem sum_powerset_eq_zero_of_algebraicDegree_lt {d : ℕ} {f : F → F}
    (hf : FiniteField.algebraicDegree f < d) (v : Fin d → F) :
    ∑ s : Finset (Fin d), f (∑ j ∈ s, v j) = 0 := by
  classical
  have hprod_sum :
      ∀ (k : ℕ) (hk : k < d) (w : Fin k → Fin d → F),
        ∑ s : Finset (Fin d), ∏ r : Fin k, (∑ j ∈ s, w r j) = 0 := by
    intro k hk w
    have hexpand : ∀ s : Finset (Fin d),
        ∏ r : Fin k, (∑ j ∈ s, w r j) =
          ∑ φ : Fin k → Fin d, if ∀ r, φ r ∈ s then ∏ r, w r (φ r) else 0 := by
      intro s
      have h1 : ∀ r : Fin k,
          ∑ j ∈ s, w r j = ∑ j : Fin d, if j ∈ s then w r j else 0 := fun r ↦ by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      simp_rw [h1]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      by_cases hφ : ∀ r, φ r ∈ s
      · simp [hφ]
      · rw [ite_eq_right fun h ↦ absurd h hφ]
        push Not at hφ
        rcases hφ with ⟨r₀, hr₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right fun h ↦ absurd h hr₀)
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    have hex_miss : ∃ j₀ : Fin d, ∀ r : Fin k, φ r ≠ j₀ := by
      by_contra hsurj
      push Not at hsurj
      have hcard : Fintype.card (Fin d) ≤ Fintype.card (Fin k) :=
        Fintype.card_le_of_surjective φ fun j ↦ by
          obtain ⟨r, hr⟩ := hsurj j
          exact ⟨r, hr⟩
      simp only [Fintype.card_fin] at hcard
      omega
    rcases hex_miss with ⟨j₀, hj₀⟩
    let g : Finset (Fin d) → F := fun s ↦ if ∀ r, φ r ∈ s then ∏ r, w r (φ r) else 0
    have hsplit :
        ∑ s : Finset (Fin d), g s =
          (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin d) ↦ j₀ ∈ s), g s) +
            ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin d) ↦ j₀ ∉ s), g s :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Finset (Fin d) ↦ j₀ ∈ s) g).symm
    have hbij :
        ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin d) ↦ j₀ ∈ s), g s =
          ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin d) ↦ j₀ ∉ s), g s := by
      refine Finset.sum_bij (fun s _ ↦ s.erase j₀) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter] at hs ⊢
        exact ⟨Finset.mem_univ _, Finset.notMem_erase j₀ s⟩
      · intro s₁ hs₁ s₂ hs₂ hEq
        rw [Finset.mem_filter] at hs₁ hs₂
        rw [← Finset.insert_erase hs₁.2, ← Finset.insert_erase hs₂.2, hEq]
      · intro t ht
        rw [Finset.mem_filter] at ht
        exact ⟨insert j₀ t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
          Finset.erase_insert ht.2⟩
      · intro s _
        dsimp only [g]
        have hiff : (∀ r, φ r ∈ s) ↔ (∀ r, φ r ∈ s.erase j₀) := by
          constructor
          · intro h r
            exact Finset.mem_erase.mpr ⟨hj₀ r, h r⟩
          · intro h r
            exact Finset.mem_of_mem_erase (h r)
        simp only [hiff]
    rw [hsplit, hbij, add_self_eq_zero_of_algebra]
  let p := FiniteField.univariatePoly f
  have hfun : ∀ x : F, f x = ∑ m ∈ p.support, p.coeff m * x ^ m := fun x ↦ by
    rw [← FiniteField.eval_univariatePoly f x]
    conv_lhs => rw [(FiniteField.univariatePoly f).as_sum_support_C_mul_X_pow]
    simp [Polynomial.eval_finsetSum, p]
  simp_rw [hfun]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [← Finset.mul_sum]
  have hbw : FiniteField.binaryWeight m < d :=
    (Finset.le_sup (f := FiniteField.binaryWeight) hm).trans_lt hf
  obtain ⟨e, he⟩ := exists_pow_eq_prod_two_pow (F := F) m
  have hmono : ∑ s : Finset (Fin d), (∑ j ∈ s, v j) ^ m = 0 := by
    simp_rw [he, sum_pow_two_pow]
    exact hprod_sum (FiniteField.binaryWeight m) hbw (fun r j ↦ (v j) ^ 2 ^ e r)
  rw [hmono, mul_zero]

end HigherOrderDerivative

end Papers.arxiv_2110_15582
