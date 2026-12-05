module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Elia, "On the Fiber Characters of
   $\mathbb F^*_{p^m}$ and related Polynomial Algebras", arXiv:2102.07411,
   https://arxiv.org/abs/2102.07411. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07411.PerronPrimeField
public import Papers.arxiv_2102_07411.Subalgebra
public import Papers.arxiv_2102_07411.ExampleGF9

import Mathlib.Algebra.CharP.Algebra
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Quadratic Character Specialization and Repaired Perron Congruences

This module formalizes Section 3.3 ("A new proof of Perron's original observations") of Michele
Elia, *On the Fiber Characters of $\mathbb F^*_{p^m}$ and related Polynomial Algebras*
(`arXiv:2102.07411v1`): the quadratic-character bridge for $n = 2$
(`fiberMulChar_two_eq_quadraticChar`, `fiberCharPoly_two_zero_eq_sum_quadraticChar`,
`fiberCharPoly_two_one_eq_sum_quadraticChar`), repaired quotient congruences
(`qR_mul_qR_of_odd_quot` .. `qN_mul_qN_of_even_quot`), general odd-characteristic finite-field
Perron constants (`fieldPerronConst`, `fiberStructConst_two_zero_zero`,
`fiberStructConst_two_one_one`, `fiberStructConst_two_zero_one`,
`perron_quotient_products_of_odd_quot`, `perron_quotient_products_of_even_quot`), prime-field
Perron recovery (`zmod_charFiber_two_zero_toFinset` ..
`zmod_perron_quotient_products_of_even_quot`), evaluations at $\pm \mathbf u_o$, and disproofs of
both the $(p - 1) / 2$ constant-term typo for $m \ge 2$ (`main.tex`, lines 600, 607, 609) and the
$\{\pm 1\}^m \setminus \{\mathbf u_o\}$ quotient-ideal evaluation claim (`main.tex`, line 621;
`eval_pm_one_ne_one_mem_charPolyIdeal_ne_zero`).
-/

public section

namespace Papers.arxiv_2102_07411

open scoped Papers.arxiv_2102_07411

/-! ### Quadratic character $\chi_2$, squares $\mathcal R$, and non-squares $\mathcal N$ -/

/-- The canonical complex square root of unity `primitiveRootUnity 2` equals `-1`. -/
@[simp, grind =]
theorem primitiveRootUnity_two : primitiveRootUnity 2 = -1 := by
  rw [primitiveRootUnity_def]
  have h : (2 * Real.pi * Complex.I / (2 : ℕ) : ℂ) = Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

private lemma charP_of_algebraZMod (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] : CharP F p :=
  (Algebra.charP_iff (ZMod p) F p).mp (ZMod.charP p)

section QuadraticFibers

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]

/-- Over any finite field `F` over `ZMod p` for an odd prime `p`, `2` divides `Nat.card F - 1`. -/
theorem two_dvd_natCard_sub_one_of_odd_prime (hp : Odd p) : 2 ∣ Nat.card F - 1 := by
  have hcard : Odd (Nat.card F) := by rw [natCard_eq_pow_of_finrank p (F := F) rfl]; exact hp.pow
  have hpos : 1 ≤ Nat.card F - 1 := one_le_natCard_sub_one F
  obtain ⟨t, ht⟩ := hcard
  exact ⟨t, by omega⟩

/-- For `n = 2` over `F` of odd characteristic, `charFiber γ hγ ... 0` (`\mathcal R`) is the set of
nonzero squares in `F`. -/
theorem mem_charFiber_two_zero_iff_isSquare (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (hp : Odd p)
    {β : F} :
    β ∈ charFiber γ hγ (two_dvd_natCard_sub_one_of_odd_prime hp) 0 ↔ β ≠ 0 ∧ IsSquare β := by
  rw [mem_charFiber_zero_iff]; simp only [Units.mem_nthPowerSubgroup_iff]
  constructor
  · rintro ⟨u, ⟨v, rfl⟩, rfl⟩; exact ⟨Units.ne_zero _, ⟨(v : F), by push_cast; ring⟩⟩
  · rintro ⟨hβ, x, rfl⟩
    have hx : x ≠ 0 := fun hx0 ↦ hβ (by simp [hx0])
    exact ⟨Units.mk0 (x * x) hβ, ⟨Units.mk0 x hx, Units.ext (sq x)⟩, rfl⟩

/-- For `n = 2` over `F` of odd characteristic, `charFiber γ hγ ... 1` (`\mathcal N`) is the set of
non-squares in `F`. -/
theorem mem_charFiber_two_one_iff_not_isSquare (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (hp : Odd p)
    {β : F} :
    β ∈ charFiber γ hγ (two_dvd_natCard_sub_one_of_odd_prime hp) 1 ↔ ¬ IsSquare β := by
  let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := F) hp
  by_cases hβ : β = 0
  · subst hβ; exact ⟨fun h0 ↦ absurd h0 (zero_notMem_charFiber γ hγ hn2 1),
      fun hnsq ↦ absurd IsSquare.zero hnsq⟩
  · constructor
    · intro h1 hsq
      exact Set.disjoint_left.mp
        (pairwise_disjoint_charFiber γ hγ hn2 (by decide : (1 : Fin 2) ≠ 0)) h1
        ((mem_charFiber_two_zero_iff_isSquare γ hγ hp).mpr ⟨hβ, hsq⟩)
    · intro hnsq
      obtain ⟨k, hk, _⟩ := existsUnique_mem_charFiber γ hγ hn2 hβ
      fin_cases k
      · exact absurd ((mem_charFiber_two_zero_iff_isSquare γ hγ hp).mp hk).2 hnsq
      · exact hk

/-- A cyclic generator `γ` of `Fˣ` over a finite field `F` of odd characteristic is never a
square in `F`. -/
theorem not_isSquare_gen_of_odd_prime (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (hp : Odd p) :
    ¬ IsSquare (γ : F) := by
  rw [← mem_charFiber_two_one_iff_not_isSquare γ hγ hp, ← pow_one (γ : F)]
  exact pow_gen_mem_charFiber γ hγ (two_dvd_natCard_sub_one_of_odd_prime hp) (1 : Fin 2)

end QuadraticFibers

section QuadraticCharBridge

section FintypeCharacter

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod p) F]

/-- Characterization of the square fiber `\mathcal R` as `(quadraticChar F)⁻¹(1)`. -/
theorem mem_charFiber_two_zero_iff_quadraticChar (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤)
    (hp : Odd p) {β : F} :
    β ∈ charFiber γ hγ (two_dvd_natCard_sub_one_of_odd_prime hp) 0 ↔ quadraticChar F β = 1 := by
  rw [mem_charFiber_two_zero_iff_isSquare γ hγ hp]
  by_cases hβ : β = 0
  · subst hβ; simp
  · exact ⟨fun ⟨_, hsq⟩ ↦ (quadraticChar_one_iff_isSquare hβ).mpr hsq,
      fun h ↦ ⟨hβ, (quadraticChar_one_iff_isSquare hβ).mp h⟩⟩

/-- Characterization of the non-square fiber `\mathcal N` as `(quadraticChar F)⁻¹(-1)`. -/
theorem mem_charFiber_two_one_iff_quadraticChar (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤)
    (hp : Odd p) {β : F} :
    β ∈ charFiber γ hγ (two_dvd_natCard_sub_one_of_odd_prime hp) 1 ↔ quadraticChar F β = -1 := by
  rw [mem_charFiber_two_one_iff_not_isSquare γ hγ hp, quadraticChar_neg_one_iff_not_isSquare]

/-- Over `F` of odd characteristic `p`, `fiberMulChar γ hγ 2 ...` agrees pointwise with
`quadraticChar F` cast to `ℂ`. -/
theorem fiberMulChar_two_eq_quadraticChar (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (hp : Odd p)
    (β : F) :
    fiberMulChar γ hγ 2 (two_dvd_natCard_sub_one_of_odd_prime hp) β = (quadraticChar F β : ℂ) := by
  let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := F) hp
  by_cases hβ : β = 0
  · subst hβ; simp
  · obtain ⟨k, hk, _⟩ := existsUnique_mem_charFiber γ hγ hn2 hβ
    fin_cases k
    · have hq := (mem_charFiber_two_zero_iff_quadraticChar γ hγ hp).mp hk
      simp [((mem_charFiber_iff γ hγ hn2 0).mp hk).2, hq]
    · have hq := (mem_charFiber_two_one_iff_quadraticChar γ hγ hp).mp hk
      simp [((mem_charFiber_iff γ hγ hn2 1).mp hk).2, hq]

end FintypeCharacter

section CharacterProjectionPolynomials

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod p) F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤)
  {m : ℕ} (hm : Module.finrank (ZMod p) F = m)

private lemma fiberCharPoly_two_eq_sum_quadraticChar_aux (hp : Odd p) (k : Fin 2) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1)
    (hk_iff : ∀ β : F, β ∈ charFiber γ hγ (two_dvd_natCard_sub_one_of_odd_prime hp) k ↔
      quadraticChar F β = ε) :
    fiberCharPoly p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) k =
      ∑ β ∈ Finset.univ.erase (0 : F),
        (((1 + ε * (quadraticChar F β : ℚ)) / 2) • elemMonomial p γ hγ hm β) := by
  let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := F) hp
  rw [fiberCharPoly_eq_sum_toFinset]
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
  have hfinset : (charFiber γ hγ hn2 k).toFinite.toFinset =
      (Finset.univ.erase (0 : F)).filter (fun β : F ↦ quadraticChar F β = ε) := by
    ext β; simp only [Set.Finite.mem_toFinset, hk_iff, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact ⟨fun h ↦ ⟨by rintro rfl; simp [hε0.symm] at h, h⟩, fun ⟨_, h⟩ ↦ h⟩
  have hterm : ∀ β ∈ Finset.univ.erase (0 : F),
      (((1 + ε * (quadraticChar F β : ℚ)) / 2) • elemMonomial p γ hγ hm β) =
        if quadraticChar F β = ε then elemMonomial p γ hγ hm β else 0 := fun β hβ ↦ by
    rcases hε with rfl | rfl <;>
      rcases quadraticChar_dichotomy (Finset.mem_erase.mp hβ).1 with hq | hq <;> simp [hq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, hfinset]

/-- Character-projection formula $q_{\mathcal R}(\mathbf x) =
\sum_{\beta \in F^\times} \frac{1 + \chi_2(\beta)}{2} \prod_{i=1}^m x_i^{b_i}$. -/
theorem fiberCharPoly_two_zero_eq_sum_quadraticChar (hp : Odd p) :
    fiberCharPoly p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 0 =
      ∑ β ∈ Finset.univ.erase (0 : F),
        (((1 + (quadraticChar F β : ℚ)) / 2) • elemMonomial p γ hγ hm β) := by
  simpa using fiberCharPoly_two_eq_sum_quadraticChar_aux p γ hγ hm hp 0 1 (Or.inl rfl)
    (fun β ↦ mem_charFiber_two_zero_iff_quadraticChar γ hγ hp)

/-- Character-projection formula $q_{\mathcal N}(\mathbf x) =
\sum_{\beta \in F^\times} \frac{1 - \chi_2(\beta)}{2} \prod_{i=1}^m x_i^{b_i}$. -/
theorem fiberCharPoly_two_one_eq_sum_quadraticChar (hp : Odd p) :
    fiberCharPoly p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 1 =
      ∑ β ∈ Finset.univ.erase (0 : F),
        (((1 - (quadraticChar F β : ℚ)) / 2) • elemMonomial p γ hγ hm β) := by
  simpa [sub_eq_add_neg, neg_mul] using fiberCharPoly_two_eq_sum_quadraticChar_aux p γ hγ hm hp 1
    (-1) (Or.inr rfl) (fun β ↦ mem_charFiber_two_one_iff_quadraticChar γ hγ hp)

end CharacterProjectionPolynomials

end QuadraticCharBridge

/-! ### Repaired quadratic quotient congruences and general finite-field Perron formulas -/

private lemma intCast_div_eq_natCast_pow_sub_one {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] {m n : ℕ} (hm : Module.finrank (ZMod p) F = m) :
    ((Nat.card F - 1) / n : ℤ) = (((p ^ m - 1) / n : ℕ) : ℤ) := by
  rw [← natCard_eq_pow_of_finrank p hm, Int.natCast_ediv,
    Int.ofNat_sub Finite.one_lt_card.le, Nat.cast_one]

private lemma ratCast_div_eq_natCast_pow_sub_one {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] {m n : ℕ} (hm : Module.finrank (ZMod p) F = m)
    (hn : n ∣ Nat.card F - 1) :
    ((Nat.card F - 1) / n : ℚ) = (((p ^ m - 1) / n : ℕ) : ℚ) := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_dvd_natCard_sub_one hn).ne'
  rw [← natCard_eq_pow_of_finrank p hm, Nat.cast_div hn hn0,
    Nat.cast_sub Finite.one_lt_card.le, Nat.cast_one]

private lemma fiberConstZero_self_odd {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (hp : Odd p)
    (hs : Odd ((Nat.card F - 1) / 2)) (i : Fin 2) :
    fiberConstZero γ hγ (two_dvd_natCard_sub_one_of_odd_prime hp) i i = 0 := by
  have _ := charP_of_algebraZMod p F
  exact fiberConstZero_self_of_odd_prime_odd_quot γ hγ _ hp hs i

private lemma fiberConstZero_self_even {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (hp : Odd p)
    (hs : Even ((Nat.card F - 1) / 2)) (i : Fin 2) :
    fiberConstZero γ hγ (two_dvd_natCard_sub_one_of_odd_prime hp) i i =
      ((Nat.card F - 1) / (2 : ℕ) : ℤ) := by
  have _ := charP_of_algebraZMod p F
  exact fiberConstZero_self_of_odd_prime_even_quot γ hγ _ hp hs i

private lemma fiberConstZero_two_zero_one_of_odd_quot {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (hp : Odd p)
    (hs : Odd ((Nat.card F - 1) / 2)) :
    fiberConstZero γ hγ (two_dvd_natCard_sub_one_of_odd_prime hp) 0 1 =
      ((Nat.card F - 1) / (2 : ℕ) : ℤ) := by
  have _ : CharP F p := charP_of_algebraZMod p F
  obtain ⟨j, ⟨hj_ne, hj_eq⟩, _⟩ := existsUnique_ne_fiberConstZero_eq_of_odd_prime_odd_quot γ hγ
    (two_dvd_natCard_sub_one_of_odd_prime hp) hp hs 0
  fin_cases j
  · exact absurd rfl hj_ne
  · exact hj_eq

private lemma fiberBasisQuot_two_mul_of_zero (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {hn2 : 2 ∣ Nat.card F - 1} (i j : Fin 2)
    (hc0 : fiberConstZero γ hγ hn2 i j = 0) :
    fiberBasisQuot p γ hγ hm hn2 i.succ * fiberBasisQuot p γ hγ hm hn2 j.succ =
      (fiberStructConst γ hγ hn2 i j 0 : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn2 1 +
        (fiberStructConst γ hγ hn2 i j 1 : CharPolyQuotient p m) *
          fiberBasisQuot p γ hγ hm hn2 2 := by
  have hmul := fiberBasisQuot_succ_mul p γ hγ hm hn2 i j
  rwa [hc0, Int.cast_zero, zero_add, Fin.sum_univ_two] at hmul

private lemma fiberBasisQuot_two_mul_of_half (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {hn2 : 2 ∣ Nat.card F - 1} (i j : Fin 2)
    (hc0 : fiberConstZero γ hγ hn2 i j = ((Nat.card F - 1) / (2 : ℕ) : ℤ)) :
    fiberBasisQuot p γ hγ hm hn2 i.succ * fiberBasisQuot p γ hγ hm hn2 j.succ =
      (((p ^ m - 1) / 2 : ℕ) : CharPolyQuotient p m) +
        (fiberStructConst γ hγ hn2 i j 0 : CharPolyQuotient p m) *
          fiberBasisQuot p γ hγ hm hn2 1 +
        (fiberStructConst γ hγ hn2 i j 1 : CharPolyQuotient p m) *
          fiberBasisQuot p γ hγ hm hn2 2 := by
  have hmul := fiberBasisQuot_succ_mul p γ hγ hm hn2 i j
  rwa [hc0, intCast_div_eq_natCast_pow_sub_one hm, Int.cast_natCast, Fin.sum_univ_two,
    ← add_assoc] at hmul

section QuadraticSubalgebraProducts

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ} (hm : Module.finrank (ZMod p) F = m)

/-- When `(Nat.card F - 1) / 2` is odd, $q_{\mathcal R}^2 \equiv a_{11} q_{\mathcal R} + b_{11}
q_{\mathcal N}$ in `CharPolyQuotient p m`. -/
theorem qR_mul_qR_of_odd_quot (hp : Odd p) (hs : Odd ((Nat.card F - 1) / 2)) :
    let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := F) hp
    fiberBasisQuot p γ hγ hm hn2 1 * fiberBasisQuot p γ hγ hm hn2 1 =
      (fiberStructConst γ hγ hn2 0 0 0 : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn2 1 +
        (fiberStructConst γ hγ hn2 0 0 1 : CharPolyQuotient p m) *
          fiberBasisQuot p γ hγ hm hn2 2 :=
  fiberBasisQuot_two_mul_of_zero p γ hγ hm 0 0 (fiberConstZero_self_odd γ hγ hp hs 0)

/-- When `(Nat.card F - 1) / 2` is odd, $q_{\mathcal R} q_{\mathcal N} \equiv \frac{p^m - 1}{2} +
a_{12} q_{\mathcal R} + b_{12} q_{\mathcal N}$ in `CharPolyQuotient p m`. -/
theorem qR_mul_qN_of_odd_quot (hp : Odd p) (hs : Odd ((Nat.card F - 1) / 2)) :
    let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := F) hp
    fiberBasisQuot p γ hγ hm hn2 1 * fiberBasisQuot p γ hγ hm hn2 2 =
      (((p ^ m - 1) / 2 : ℕ) : CharPolyQuotient p m) +
        (fiberStructConst γ hγ hn2 0 1 0 : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn2 1 +
        (fiberStructConst γ hγ hn2 0 1 1 : CharPolyQuotient p m) *
          fiberBasisQuot p γ hγ hm hn2 2 :=
  fiberBasisQuot_two_mul_of_half p γ hγ hm 0 1 (fiberConstZero_two_zero_one_of_odd_quot γ hγ hp hs)

/-- When `(Nat.card F - 1) / 2` is odd, $q_{\mathcal N}^2 \equiv a_{22} q_{\mathcal R} + b_{22}
q_{\mathcal N}$ in `CharPolyQuotient p m`. -/
theorem qN_mul_qN_of_odd_quot (hp : Odd p) (hs : Odd ((Nat.card F - 1) / 2)) :
    let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := F) hp
    fiberBasisQuot p γ hγ hm hn2 2 * fiberBasisQuot p γ hγ hm hn2 2 =
      (fiberStructConst γ hγ hn2 1 1 0 : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn2 1 +
        (fiberStructConst γ hγ hn2 1 1 1 : CharPolyQuotient p m) *
          fiberBasisQuot p γ hγ hm hn2 2 :=
  fiberBasisQuot_two_mul_of_zero p γ hγ hm 1 1 (fiberConstZero_self_odd γ hγ hp hs 1)

/-- When `(Nat.card F - 1) / 2` is even, $q_{\mathcal R}^2 \equiv \frac{p^m - 1}{2} +
a_{11} q_{\mathcal R} + b_{11} q_{\mathcal N}$ in `CharPolyQuotient p m`. -/
theorem qR_mul_qR_of_even_quot (hp : Odd p) (hs : Even ((Nat.card F - 1) / 2)) :
    let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := F) hp
    fiberBasisQuot p γ hγ hm hn2 1 * fiberBasisQuot p γ hγ hm hn2 1 =
      (((p ^ m - 1) / 2 : ℕ) : CharPolyQuotient p m) +
        (fiberStructConst γ hγ hn2 0 0 0 : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn2 1 +
        (fiberStructConst γ hγ hn2 0 0 1 : CharPolyQuotient p m) *
          fiberBasisQuot p γ hγ hm hn2 2 :=
  fiberBasisQuot_two_mul_of_half p γ hγ hm 0 0 (fiberConstZero_self_even γ hγ hp hs 0)

/-- When `(Nat.card F - 1) / 2` is even, $q_{\mathcal R} q_{\mathcal N} \equiv a_{12}
q_{\mathcal R} + b_{12} q_{\mathcal N}$ in `CharPolyQuotient p m`. -/
theorem qR_mul_qN_of_even_quot (hp : Odd p) (hs : Even ((Nat.card F - 1) / 2)) :
    let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := F) hp
    fiberBasisQuot p γ hγ hm hn2 1 * fiberBasisQuot p γ hγ hm hn2 2 =
      (fiberStructConst γ hγ hn2 0 1 0 : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn2 1 +
        (fiberStructConst γ hγ hn2 0 1 1 : CharPolyQuotient p m) *
          fiberBasisQuot p γ hγ hm hn2 2 :=
  fiberBasisQuot_two_mul_of_zero p γ hγ hm 0 1 (by
    have _ := charP_of_algebraZMod p F
    exact fiberConstZero_of_ne_of_odd_prime_even_quot γ hγ _ hp hs (by decide : (1 : Fin 2) ≠ 0))

/-- When `(Nat.card F - 1) / 2` is even, $q_{\mathcal N}^2 \equiv \frac{p^m - 1}{2} +
a_{22} q_{\mathcal R} + b_{22} q_{\mathcal N}$ in `CharPolyQuotient p m`. -/
theorem qN_mul_qN_of_even_quot (hp : Odd p) (hs : Even ((Nat.card F - 1) / 2)) :
    let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := F) hp
    fiberBasisQuot p γ hγ hm hn2 2 * fiberBasisQuot p γ hγ hm hn2 2 =
      (((p ^ m - 1) / 2 : ℕ) : CharPolyQuotient p m) +
        (fiberStructConst γ hγ hn2 1 1 0 : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn2 1 +
        (fiberStructConst γ hγ hn2 1 1 1 : CharPolyQuotient p m) *
          fiberBasisQuot p γ hγ hm hn2 2 :=
  fiberBasisQuot_two_mul_of_half p γ hγ hm 1 1 (fiberConstZero_self_even γ hγ hp hs 1)

end QuadraticSubalgebraProducts

section GeneralFiniteFieldPerron

/-- Generalized Perron constant $d_q$ for cardinality $q = p^m$: $(q - 1) / 4$ when
$q \equiv 1 \pmod 4$, and $(q + 1) / 4$ otherwise. -/
def fieldPerronConst (q : ℕ) : ℕ :=
  if q % 4 = 1 then (q - 1) / 4 else (q + 1) / 4

/-- Defining conditional expression for `Papers.arxiv_2102_07411.fieldPerronConst`. -/
theorem fieldPerronConst_def (q : ℕ) :
    fieldPerronConst q = if q % 4 = 1 then (q - 1) / 4 else (q + 1) / 4 := by
  rfl

/-- Over `ZMod p`, `fieldPerronConst (Nat.card (ZMod p))` reduces to `perronConst p`. -/
theorem fieldPerronConst_zmod (p : ℕ) :
    fieldPerronConst (Nat.card (ZMod p)) = perronConst p := by
  rw [Nat.card_zmod, fieldPerronConst_def, perronConst_def]

/-- For every `q ≥ 3`, `1 ≤ fieldPerronConst q`, preventing `ℕ` underflow in
`fieldPerronConst q - 1`. -/
theorem one_le_fieldPerronConst {q : ℕ} (hq : 3 ≤ q) : 1 ≤ fieldPerronConst q := by
  rw [fieldPerronConst_def]; split_ifs <;> omega

private lemma ringChar_ne_two_of_odd {p : ℕ} [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (hp : Odd p) : ringChar F ≠ 2 := by
  have _ : CharP F p := charP_of_algebraZMod p F
  rw [ringChar.eq F p]; rintro rfl; exact absurd hp (by decide)

private lemma three_le_natCard_of_odd_prime {p : ℕ} [Fact p.Prime] (F : Type*) [Field F]
    [Finite F] [Algebra (ZMod p) F] (hp : Odd p) : 3 ≤ Nat.card F := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp hp
  have hm_pos : 1 ≤ Module.finrank (ZMod p) F := finrank_zmod_pos p F
  rw [natCard_eq_pow_of_finrank p (F := F) rfl]
  calc 3 ≤ p := by omega
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ Module.finrank (ZMod p) F := Nat.pow_le_pow_right (by omega) hm_pos

/-- Unified integer identity for `fieldPerronConst (Nat.card F)` over any finite field `F` of odd
characteristic: $4 d_F = |F| - \chi_2(-1)$. -/
theorem four_mul_fieldPerronConst_eq_sub_quadraticChar_neg_one
    {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] (hp : Odd p) :
    4 * (fieldPerronConst (Nat.card F) : ℤ) = (Nat.card F : ℤ) - quadraticChar F (-1) := by
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_odd F hp
  have hcard_odd : Odd (Nat.card F) := by
    rw [natCard_eq_pow_of_finrank p (F := F) rfl]; exact hp.pow
  have hmod : Nat.card F % 2 = 1 := Nat.odd_iff.mp hcard_odd
  have h3 : 3 ≤ Nat.card F := three_le_natCard_of_odd_prime F hp
  rw [quadraticChar_neg_one hchar, ← Nat.card_eq_fintype_card, ZMod.χ₄_nat_eq_if_mod_four,
    fieldPerronConst_def]
  rcases (by omega : Nat.card F % 4 = 1 ∨ Nat.card F % 4 = 3) with h1 | h3'
  · simp only [h1, ↓reduceIte, hmod, one_ne_zero]; omega
  · simp only [h3', Nat.reduceEqDiff, ↓reduceIte, hmod, one_ne_zero]; omega

private lemma four_mul_card_filter_quadraticChar_field {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {ε₁ ε₂ : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hε₂ : ε₂ = 1 ∨ ε₂ = -1) {c : F} (hc : c ≠ 0) :
    4 * ((Finset.univ.filter fun x : F ↦
          quadraticChar F x = ε₁ ∧ quadraticChar F (c - x) = ε₂).card : ℤ) =
      (Nat.card F : ℤ) - 2 - (ε₁ + ε₂) * quadraticChar F c -
        ε₁ * ε₂ * quadraticChar F (-1) := by
  let χ := quadraticChar F
  let S : Finset F := Finset.univ.filter fun x : F ↦ χ x = ε₁ ∧ χ (c - x) = ε₂
  let g : F → ℤ := fun x ↦ (1 + ε₁ * χ x) * (1 + ε₂ * χ (c - x))
  have hg_split : ∀ x : F, g x = (if x ∈ S then 4 else 0) +
      (if x = 0 then 1 + ε₂ * χ c else 0) + (if x = c then 1 + ε₁ * χ c else 0) := by
    intro x
    have hmem : x ∈ S ↔ χ x = ε₁ ∧ χ (c - x) = ε₂ := by simp [S]
    by_cases hx0 : x = 0
    · subst hx0; rcases hε₁ with rfl | rfl <;> simp [g, χ, hc.symm, hmem]
    · by_cases hxc : x = c
      · subst hxc; rcases hε₂ with rfl | rfl <;> simp [g, χ, hx0, hmem]
      · have hcx : c - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxc)
        simp only [hx0, ↓reduceIte, add_zero, hxc, hmem]; dsimp [g]
        rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;>
          rcases quadraticChar_dichotomy hx0 with hx' | hx' <;>
          rcases quadraticChar_dichotomy hcx with hcx' | hcx' <;> simp [χ, hx', hcx']
  have hsum_split : ∑ x : F, g x = 4 * (S.card : ℤ) + (1 + ε₂ * χ c) + (1 + ε₁ * χ c) := by
    simp_rw [hg_split, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_comm _ (4 : ℤ), Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
  have hg_expand : ∀ x : F,
      g x = 1 + ε₁ * χ x + ε₂ * χ (c - x) + ε₁ * ε₂ * χ (x * (c - x)) := fun x ↦ by
    dsimp [g, χ]; rw [map_mul]; ring
  have hsum_sub : ∑ x : F, χ (c - x) = 0 :=
    (Equiv.subLeft c).sum_comp χ |>.trans (quadraticChar_sum_zero hF)
  have hsum_univ : ∑ x : F, g x = (Nat.card F : ℤ) - ε₁ * ε₂ * χ (-1) := by
    simp_rw [hg_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one,
      quadraticChar_sum_zero hF, hsum_sub, TauCeti.sum_quadraticChar_mul_sub hF c,
      ite_eq_right_iff.mpr fun h ↦ (hc h).elim]
    ring
  linarith

private lemma four_mul_fiberStructConst_two {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F]
    (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (hp : Odd p) (i j k : Fin 2) :
    let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := F) hp
    let ε : Fin 2 → ℤ := ![1, -1]
    let sgn : ℤ := if Even ((Nat.card F - 1) / 2) then 1 else -1
    4 * fiberStructConst γ hγ hn2 i j k = 4 * (fieldPerronConst (Nat.card F) : ℤ) + sgn - 2 -
      (ε i + ε j) * (if k = 0 then 1 else -1) - ε i * ε j * sgn := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  intro hn2 ε sgn
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_odd F hp
  have h4d := four_mul_fieldPerronConst_eq_sub_quadraticChar_neg_one (F := F) hp
  have hmem_fib : ∀ (r : Fin 2) (x : F),
      x ∈ (charFiber γ hγ hn2 r).toFinite.toFinset ↔ quadraticChar F x = ε r := fun r x ↦ by
    fin_cases r
    · simp [ε, mem_charFiber_two_zero_iff_quadraticChar γ hγ hp]
    · simp [ε, mem_charFiber_two_one_iff_quadraticChar γ hγ hp]
  have hcard_eq : (fiberStructConst γ hγ hn2 i j k : ℤ) =
      ((Finset.univ.filter fun x : F ↦
        quadraticChar F x = ε i ∧ quadraticChar F ((γ : F) ^ (k : ℕ) - x) = ε j).card : ℤ) := by
    rw [fiberStructConst_def, cyclotomicPairCount_eq_card_toFinset_filter]
    congr 1
    refine Finset.card_bij (fun xy _ ↦ xy.1) ?_ ?_ ?_
    · intro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        hmem_fib] at hxy ⊢
      exact ⟨hxy.1.1, by
        rw [show (γ : F) ^ (k : ℕ) - x = y by linear_combination hxy.2.symm]
        exact hxy.1.2⟩
    · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ (hx : x₁ = x₂)
      simp only [Finset.mem_filter, Finset.mem_product] at h₁ h₂
      subst hx; exact Prod.ext rfl (by linear_combination h₁.2 - h₂.2)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨(x, (γ : F) ^ (k : ℕ) - x), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, hmem_fib]
      exact ⟨hx, add_sub_cancel x _⟩
  have hεi : ε i = 1 ∨ ε i = -1 := by fin_cases i <;> simp [ε]
  have hεj : ε j = 1 ∨ ε j = -1 := by fin_cases j <;> simp [ε]
  have h4 := four_mul_card_filter_quadraticChar_field hchar hεi hεj (pow_ne_zero (k : ℕ) γ.ne_zero)
  have hχk : quadraticChar F ((γ : F) ^ (k : ℕ)) = if k = 0 then 1 else -1 := by
    fin_cases k
    · simp
    · simp [quadraticChar_neg_one_iff_not_isSquare.mpr (not_isSquare_gen_of_odd_prime γ hγ hp)]
  have hcard_odd : Odd (Nat.card F) := by
    rw [natCard_eq_pow_of_finrank p (F := F) rfl]; exact hp.pow
  have hmod : Nat.card F % 2 = 1 := Nat.odd_iff.mp hcard_odd
  have h3 : 3 ≤ Nat.card F := three_le_natCard_of_odd_prime F hp
  rw [hcard_eq, h4, hχk]
  by_cases hev : Even ((Nat.card F - 1) / 2)
  · rcases hev with ⟨t, ht⟩
    have h1 : Nat.card F % 4 = 1 := by omega
    have hsgn : sgn = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨t, ht⟩ h
    have hd1 : fieldPerronConst (Nat.card F) = (Nat.card F - 1) / 4 := by
      rw [fieldPerronConst_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd h1 h
    have hneg1 : quadraticChar F (-1) = 1 := by omega
    rw [hneg1, hsgn, hd1]; omega
  · rcases Nat.not_even_iff_odd.mp hev with ⟨t, ht⟩
    have h3' : Nat.card F % 4 = 3 := by omega
    have hsgn : sgn = -1 := ite_eq_right_iff.mpr fun h ↦ absurd h hev
    have hd3 : fieldPerronConst (Nat.card F) = (Nat.card F + 1) / 4 := by
      rw [fieldPerronConst_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    have hneg1 : quadraticChar F (-1) = -1 := by omega
    rw [hneg1, hsgn, hd3]; omega

/-- Closed-form structure constants $(a_{11}, b_{11}) = (d_F - 1, d_F)$ of $q_{\mathcal R}^2$ over
any finite field `F` of odd characteristic `p`. -/
theorem fiberStructConst_two_zero_zero {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (hp : Odd p) :
    let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := F) hp
    fiberStructConst γ hγ hn2 0 0 =
      ![((fieldPerronConst (Nat.card F) - 1 : ℕ) : ℤ), (fieldPerronConst (Nat.card F) : ℤ)] := by
  have h1le := one_le_fieldPerronConst (three_le_natCard_of_odd_prime F hp)
  ext k; have h4 := four_mul_fiberStructConst_two γ hγ hp 0 0 k
  fin_cases k <;> simp at h4 ⊢ <;> omega

/-- Closed-form structure constants $(a_{22}, b_{22}) = (d_F, d_F - 1)$ of $q_{\mathcal N}^2$ over
any finite field `F` of odd characteristic `p`. -/
theorem fiberStructConst_two_one_one {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (hp : Odd p) :
    let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := F) hp
    fiberStructConst γ hγ hn2 1 1 =
      ![(fieldPerronConst (Nat.card F) : ℤ), ((fieldPerronConst (Nat.card F) - 1 : ℕ) : ℤ)] := by
  have h1le := one_le_fieldPerronConst (three_le_natCard_of_odd_prime F hp)
  ext k; have h4 := four_mul_fiberStructConst_two γ hγ hp 1 1 k
  fin_cases k <;> simp at h4 ⊢ <;> omega

/-- Closed-form mixed structure constants $(a_{12}, b_{12})$ of $q_{\mathcal R} q_{\mathcal N}$
over any finite field `F` of odd characteristic `p`. -/
theorem fiberStructConst_two_zero_one {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (hp : Odd p) :
    let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := F) hp
    fiberStructConst γ hγ hn2 0 1 =
      if Even ((Nat.card F - 1) / 2) then
        ![(fieldPerronConst (Nat.card F) : ℤ), (fieldPerronConst (Nat.card F) : ℤ)]
      else
        ![((fieldPerronConst (Nat.card F) - 1 : ℕ) : ℤ),
          ((fieldPerronConst (Nat.card F) - 1 : ℕ) : ℤ)] := by
  have h1le := one_le_fieldPerronConst (three_le_natCard_of_odd_prime F hp)
  ext k; have h4 := four_mul_fiberStructConst_two γ hγ hp 0 1 k
  by_cases hev : Even ((Nat.card F - 1) / 2)
  · simp only [hev, ↓reduceIte] at h4 ⊢; fin_cases k <;> simp at h4 ⊢ <;> omega
  · simp only [hev, ↓reduceIte] at h4 ⊢; fin_cases k <;> simp at h4 ⊢ <;> omega

/-- General finite-field Perron congruences in `CharPolyQuotient p m` when `(Nat.card F - 1) / 2`
is odd ($|F| \equiv 3 \pmod 4$), with `d = fieldPerronConst (Nat.card F)`. -/
theorem perron_quotient_products_of_odd_quot (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) (hp : Odd p) (hs : Odd ((Nat.card F - 1) / 2)) :
    let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := F) hp
    let qR := fiberBasisQuot p γ hγ hm hn2 1
    let qN := fiberBasisQuot p γ hγ hm hn2 2
    let d := fieldPerronConst (Nat.card F)
    qR * qR = ((d - 1 : ℕ) : CharPolyQuotient p m) * qR + (d : CharPolyQuotient p m) * qN ∧
      qR * qN = (((p ^ m - 1) / 2 : ℕ) : CharPolyQuotient p m) +
        ((d - 1 : ℕ) : CharPolyQuotient p m) * qR + ((d - 1 : ℕ) : CharPolyQuotient p m) * qN ∧
      qN * qN = (d : CharPolyQuotient p m) * qR + ((d - 1 : ℕ) : CharPolyQuotient p m) * qN := by
  dsimp only
  have hc00 := fiberStructConst_two_zero_zero γ hγ hp
  have hc11 := fiberStructConst_two_one_one γ hγ hp
  have hc01 := fiberStructConst_two_zero_one γ hγ hp
  simp only [Nat.not_even_iff_odd.mpr hs, ↓reduceIte] at hc01
  refine ⟨?_, ?_, ?_⟩
  · rw [qR_mul_qR_of_odd_quot p γ hγ hm hp hs, hc00]; simp
  · rw [qR_mul_qN_of_odd_quot p γ hγ hm hp hs, hc01]; simp
  · rw [qN_mul_qN_of_odd_quot p γ hγ hm hp hs, hc11]; simp

/-- General finite-field Perron congruences in `CharPolyQuotient p m` when `(Nat.card F - 1) / 2`
is even ($|F| \equiv 1 \pmod 4$), with `d = fieldPerronConst (Nat.card F)`. -/
theorem perron_quotient_products_of_even_quot (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) (hp : Odd p) (hs : Even ((Nat.card F - 1) / 2)) :
    let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := F) hp
    let qR := fiberBasisQuot p γ hγ hm hn2 1
    let qN := fiberBasisQuot p γ hγ hm hn2 2
    let d := fieldPerronConst (Nat.card F)
    qR * qR = (((p ^ m - 1) / 2 : ℕ) : CharPolyQuotient p m) +
        ((d - 1 : ℕ) : CharPolyQuotient p m) * qR + (d : CharPolyQuotient p m) * qN ∧
      qR * qN = (d : CharPolyQuotient p m) * qR + (d : CharPolyQuotient p m) * qN ∧
      qN * qN = (((p ^ m - 1) / 2 : ℕ) : CharPolyQuotient p m) +
        (d : CharPolyQuotient p m) * qR + ((d - 1 : ℕ) : CharPolyQuotient p m) * qN := by
  dsimp only
  have hc00 := fiberStructConst_two_zero_zero γ hγ hp
  have hc11 := fiberStructConst_two_one_one γ hγ hp
  have hc01 := fiberStructConst_two_zero_one γ hγ hp
  simp only [hs, ↓reduceIte] at hc01
  refine ⟨?_, ?_, ?_⟩
  · rw [qR_mul_qR_of_even_quot p γ hγ hm hp hs, hc00]; simp
  · rw [qR_mul_qN_of_even_quot p γ hγ hm hp hs, hc01]; simp
  · rw [qN_mul_qN_of_even_quot p γ hγ hm hp hs, hc11]; simp

end GeneralFiniteFieldPerron

section PrimeFieldPerronRecovery

variable {p : ℕ} [Fact p.Prime]

/-- Over `ZMod p` for odd `p`, the first order-`2` fiber equals
`FiniteField.quadraticResidues (ZMod p)`. -/
theorem zmod_charFiber_two_zero_toFinset (γ : (ZMod p)ˣ) (hγ : Subgroup.zpowers γ = ⊤)
    (hp : Odd p) :
    (charFiber γ hγ (two_dvd_natCard_sub_one_of_odd_prime hp) 0).toFinite.toFinset =
      FiniteField.quadraticResidues (ZMod p) := by
  ext x; rw [Set.Finite.mem_toFinset, mem_charFiber_two_zero_iff_isSquare γ hγ hp,
    FiniteField.mem_quadraticResidues_iff]

/-- Over `ZMod p` for odd `p`, the second order-`2` fiber equals
`FiniteField.quadraticNonResidues (ZMod p)`. -/
theorem zmod_charFiber_two_one_toFinset (γ : (ZMod p)ˣ) (hγ : Subgroup.zpowers γ = ⊤)
    (hp : Odd p) :
    (charFiber γ hγ (two_dvd_natCard_sub_one_of_odd_prime hp) 1).toFinite.toFinset =
      FiniteField.quadraticNonResidues (ZMod p) := by
  ext x; rw [Set.Finite.mem_toFinset, mem_charFiber_two_one_iff_not_isSquare γ hγ hp,
    FiniteField.mem_quadraticNonResidues_iff]
  exact ⟨fun hx ↦ ⟨fun h0 ↦ hx (h0 ▸ IsSquare.zero), hx⟩, fun ⟨_, hx⟩ ↦ hx⟩

/-- Over `ZMod p` for odd `p`, the structure constant `fiberStructConst γ hγ ... i j k` equals
the additive convolution `Finset.addConvolution` of the corresponding residue/non-residue finsets
from `![FiniteField.quadraticResidues (ZMod p), FiniteField.quadraticNonResidues (ZMod p)]` at
`((γ : ZMod p) ^ (k : ℕ))`. -/
theorem zmod_fiberStructConst_eq_addConvolution (γ : (ZMod p)ˣ) (hγ : Subgroup.zpowers γ = ⊤)
    (hp : Odd p) (i j k : Fin 2) :
    let fibFinset : Fin 2 → Finset (ZMod p) :=
      ![FiniteField.quadraticResidues (ZMod p), FiniteField.quadraticNonResidues (ZMod p)]
    fiberStructConst γ hγ (two_dvd_natCard_sub_one_of_odd_prime hp) i j k =
      ((fibFinset i).addConvolution (fibFinset j) ((γ : ZMod p) ^ (k : ℕ)) : ℤ) := by
  classical
  dsimp only
  let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := ZMod p) hp
  let fibFinset : Fin 2 → Finset (ZMod p) :=
    ![FiniteField.quadraticResidues (ZMod p), FiniteField.quadraticNonResidues (ZMod p)]
  have hfib : ∀ r : Fin 2, (charFiber γ hγ hn2 r).toFinite.toFinset = fibFinset r := by
    intro r; fin_cases r
    · exact zmod_charFiber_two_zero_toFinset γ hγ hp
    · exact zmod_charFiber_two_one_toFinset γ hγ hp
  rw [fiberStructConst_def, cyclotomicPairCount_eq_card_toFinset_filter, hfib i, hfib j,
    Finset.card_add_eq]

/-- Over `ZMod p` (`m = 1`), the structure constants of $q_{\mathcal R}^2$ equal
`((perronConst p - 1 : ℕ), perronConst p)`. -/
theorem zmod_fiberStructConst_zero_zero (γ : (ZMod p)ˣ) (hγ : Subgroup.zpowers γ = ⊤)
    (hp : Odd p) :
    fiberStructConst γ hγ (two_dvd_natCard_sub_one_of_odd_prime hp) 0 0 =
      ![((perronConst p - 1 : ℕ) : ℤ), (perronConst p : ℤ)] := by
  have hc := fiberStructConst_two_zero_zero γ hγ hp; rwa [fieldPerronConst_zmod] at hc

/-- Over `ZMod p` (`m = 1`), the structure constants of $q_{\mathcal N}^2$ equal
`(perronConst p, (perronConst p - 1 : ℕ))`. -/
theorem zmod_fiberStructConst_one_one (γ : (ZMod p)ˣ) (hγ : Subgroup.zpowers γ = ⊤)
    (hp : Odd p) :
    fiberStructConst γ hγ (two_dvd_natCard_sub_one_of_odd_prime hp) 1 1 =
      ![(perronConst p : ℤ), ((perronConst p - 1 : ℕ) : ℤ)] := by
  have hc := fiberStructConst_two_one_one γ hγ hp; rwa [fieldPerronConst_zmod] at hc

/-- Over `ZMod p` (`m = 1`), the mixed structure constants of $q_{\mathcal R} q_{\mathcal N}$
equal `perronConst p` if $p \equiv 1 \pmod 4$ and `(perronConst p - 1 : ℕ)` otherwise. -/
theorem zmod_fiberStructConst_zero_one (γ : (ZMod p)ˣ) (hγ : Subgroup.zpowers γ = ⊤)
    (hp : Odd p) :
    fiberStructConst γ hγ (two_dvd_natCard_sub_one_of_odd_prime hp) 0 1 =
      if p % 4 = 1 then ![(perronConst p : ℤ), (perronConst p : ℤ)]
      else ![((perronConst p - 1 : ℕ) : ℤ), ((perronConst p - 1 : ℕ) : ℤ)] := by
  have hc := fiberStructConst_two_zero_one γ hγ hp
  dsimp only at hc; rw [fieldPerronConst_zmod] at hc
  have hodd : p % 2 = 1 := Nat.odd_iff.mp hp
  have hev : Even ((Nat.card (ZMod p) - 1) / 2) ↔ p % 4 = 1 := by
    rw [Nat.card_zmod]; exact ⟨fun ⟨t, ht⟩ ↦ by omega, fun h1 ↦ ⟨(p - 1) / 4, by omega⟩⟩
  simpa only [hev] using hc

/-- Over `ZMod p` (`m = 1`) with `(p - 1) / 2` odd ($p \equiv 3 \pmod 4$), `(p ^ 1 - 1) / 2 =
(p - 1) / 2` and the quadratic fiber basis satisfies Perron's congruences with `perronConst p`. -/
theorem zmod_perron_quotient_products_of_odd_quot (γ : (ZMod p)ˣ) (hγ : Subgroup.zpowers γ = ⊤)
    (hp : Odd p) (hs : Odd ((p - 1) / 2)) :
    let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := ZMod p) hp
    let qR := fiberBasisQuot p γ hγ
      (finrank_zmod_eq_of_natCard p (by rw [Nat.card_zmod, pow_one])) hn2 1
    let qN := fiberBasisQuot p γ hγ
      (finrank_zmod_eq_of_natCard p (by rw [Nat.card_zmod, pow_one])) hn2 2
    let d := perronConst p
    (p ^ 1 - 1) / 2 = (p - 1) / 2 ∧
      qR * qR = ((d - 1 : ℕ) : CharPolyQuotient p 1) * qR + (d : CharPolyQuotient p 1) * qN ∧
      qR * qN = (((p - 1) / 2 : ℕ) : CharPolyQuotient p 1) +
        ((d - 1 : ℕ) : CharPolyQuotient p 1) * qR + ((d - 1 : ℕ) : CharPolyQuotient p 1) * qN ∧
      qN * qN = (d : CharPolyQuotient p 1) * qR + ((d - 1 : ℕ) : CharPolyQuotient p 1) * qN := by
  dsimp only
  have hcard1 : Nat.card (ZMod p) = p ^ 1 := by rw [Nat.card_zmod, pow_one]
  have hprod := perron_quotient_products_of_odd_quot p γ hγ
    (finrank_zmod_eq_of_natCard p hcard1) hp ((Nat.card_zmod p).symm ▸ hs)
  rw [fieldPerronConst_zmod, pow_one] at hprod; exact ⟨by rw [pow_one], hprod⟩

/-- Over `ZMod p` (`m = 1`) with `(p - 1) / 2` even ($p \equiv 1 \pmod 4$), `(p ^ 1 - 1) / 2 =
(p - 1) / 2` and the quadratic fiber basis satisfies Perron's congruences with `perronConst p`. -/
theorem zmod_perron_quotient_products_of_even_quot (γ : (ZMod p)ˣ) (hγ : Subgroup.zpowers γ = ⊤)
    (hp : Odd p) (hs : Even ((p - 1) / 2)) :
    let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := ZMod p) hp
    let qR := fiberBasisQuot p γ hγ
      (finrank_zmod_eq_of_natCard p (by rw [Nat.card_zmod, pow_one])) hn2 1
    let qN := fiberBasisQuot p γ hγ
      (finrank_zmod_eq_of_natCard p (by rw [Nat.card_zmod, pow_one])) hn2 2
    let d := perronConst p
    (p ^ 1 - 1) / 2 = (p - 1) / 2 ∧
      qR * qR = (((p - 1) / 2 : ℕ) : CharPolyQuotient p 1) +
        ((d - 1 : ℕ) : CharPolyQuotient p 1) * qR + (d : CharPolyQuotient p 1) * qN ∧
      qR * qN = (d : CharPolyQuotient p 1) * qR + (d : CharPolyQuotient p 1) * qN ∧
      qN * qN = (((p - 1) / 2 : ℕ) : CharPolyQuotient p 1) +
        (d : CharPolyQuotient p 1) * qR + ((d - 1 : ℕ) : CharPolyQuotient p 1) * qN := by
  dsimp only
  have hcard1 : Nat.card (ZMod p) = p ^ 1 := by rw [Nat.card_zmod, pow_one]
  have hprod := perron_quotient_products_of_even_quot p γ hγ
    (finrank_zmod_eq_of_natCard p hcard1) hp ((Nat.card_zmod p).symm ▸ hs)
  rw [fieldPerronConst_zmod, pow_one] at hprod; exact ⟨by rw [pow_one], hprod⟩

end PrimeFieldPerronRecovery

/-! ### Evaluations at $\mathbf u_o = (1, \ldots, 1)$ and $-\mathbf u_o = (-1, \ldots, -1)$ -/

private lemma sum_range_neg_one_pow_of_odd {k : ℕ} (hk : Odd k) :
    ∑ b ∈ Finset.range k, (-1 : ℚ) ^ b = 1 := by
  obtain ⟨t, rfl⟩ := hk
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : (-1 : ℚ) ^ (2 * t + 1) = -1 := Odd.neg_one_pow ⟨t, rfl⟩
    have h2 : (-1 : ℚ) ^ (2 * t + 1 + 1) = 1 := Even.neg_one_pow ⟨t + 1, by omega⟩
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, h1, h2]
    ring

section AllOnesAndMinusOnesEval

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ} (hm : Module.finrank (ZMod p) F = m)

/-- Evaluating $q_{\mathcal R}$ at $\mathbf u_o = (1, \ldots, 1)$ gives $(p^m - 1) / 2$. -/
theorem eval_one_fiberCharPoly_two_zero (hp : Odd p) :
    MvPolynomial.eval (fun _ : Fin m ↦ (1 : ℚ))
      (fiberCharPoly p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 0) =
      (((p ^ m - 1) / 2 : ℕ) : ℚ) := by
  rw [eval_one_fiberCharPoly,
    ratCast_div_eq_natCast_pow_sub_one hm (two_dvd_natCard_sub_one_of_odd_prime hp)]

/-- Evaluating $q_{\mathcal N}$ at $\mathbf u_o = (1, \ldots, 1)$ gives $(p^m - 1) / 2$. -/
theorem eval_one_fiberCharPoly_two_one (hp : Odd p) :
    MvPolynomial.eval (fun _ : Fin m ↦ (1 : ℚ))
      (fiberCharPoly p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 1) =
      (((p ^ m - 1) / 2 : ℕ) : ℚ) := by
  rw [eval_one_fiberCharPoly,
    ratCast_div_eq_natCast_pow_sub_one hm (two_dvd_natCard_sub_one_of_odd_prime hp)]

/-- Evaluating `elemMonomial p γ hγ hm β` at $-\mathbf u_o = (-1, \ldots, -1)$ gives
$(-1)^{\sum_i b_i}$. -/
theorem eval_neg_one_elemMonomial (β : F) :
    MvPolynomial.eval (fun _ : Fin m ↦ (-1 : ℚ)) (elemMonomial p γ hγ hm β) =
      (-1 : ℚ) ^ (∑ i : Fin m, (powerCoords p γ hγ hm β i).val) := by
  rw [elemMonomial_eq_prod, map_prod]; simp_rw [MvPolynomial.eval_pow, MvPolynomial.eval_X]
  exact Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ (powerCoords p γ hγ hm β i).val) (-1 : ℚ)

/-- For odd `p`, $q_{\mathcal N}(-\mathbf u_o) = -q_{\mathcal R}(-\mathbf u_o)$. -/
theorem eval_neg_one_fiberCharPoly_two_one_eq_neg (hp : Odd p) :
    MvPolynomial.eval (fun _ : Fin m ↦ (-1 : ℚ))
      (fiberCharPoly p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 1) =
    -MvPolynomial.eval (fun _ : Fin m ↦ (-1 : ℚ))
      (fiberCharPoly p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 0) := by
  let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := F) hp
  have hpart := congrArg (MvPolynomial.eval (fun _ : Fin m ↦ (-1 : ℚ)))
    (sum_fiberBasisPoly p γ hγ hm hn2)
  rw [Fin.sum_univ_three, fiberBasisPoly_zero, show (1 : Fin 3) = (0 : Fin 2).succ by rfl,
    show (2 : Fin 3) = (1 : Fin 2).succ by rfl, fiberBasisPoly_succ, fiberBasisPoly_succ,
    map_add, map_add, map_one, map_prod] at hpart
  have hrhs : (∏ i : Fin m, MvPolynomial.eval (fun _ : Fin m ↦ (-1 : ℚ))
      (∑ b ∈ Finset.range p, (MvPolynomial.X i : MvPolynomial (Fin m) ℚ) ^ b)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      rw [map_sum]; simp_rw [MvPolynomial.eval_pow, MvPolynomial.eval_X]
      exact sum_range_neg_one_pow_of_odd hp
  rw [hrhs] at hpart; linarith

end AllOnesAndMinusOnesEval

section MinusOnesCharacterSums

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod p) F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤)
  {m : ℕ} (hm : Module.finrank (ZMod p) F = m)

/-- Character-sum expansion of $q_{\mathcal R}(-\mathbf u_o)$. -/
theorem eval_neg_one_fiberCharPoly_two_zero_eq_sum_quadraticChar (hp : Odd p) :
    MvPolynomial.eval (fun _ : Fin m ↦ (-1 : ℚ))
      (fiberCharPoly p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 0) =
      ∑ β ∈ Finset.univ.erase (0 : F), ((1 + (quadraticChar F β : ℚ)) / 2) *
        (-1 : ℚ) ^ (∑ i : Fin m, (powerCoords p γ hγ hm β i).val) := by
  rw [fiberCharPoly_two_zero_eq_sum_quadraticChar p γ hγ hm hp, map_sum]
  exact Finset.sum_congr rfl fun β _ ↦ by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
      eval_neg_one_elemMonomial]

/-- Character-sum expansion of $q_{\mathcal N}(-\mathbf u_o)$. -/
theorem eval_neg_one_fiberCharPoly_two_one_eq_sum_quadraticChar (hp : Odd p) :
    MvPolynomial.eval (fun _ : Fin m ↦ (-1 : ℚ))
      (fiberCharPoly p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 1) =
      ∑ β ∈ Finset.univ.erase (0 : F), ((1 - (quadraticChar F β : ℚ)) / 2) *
        (-1 : ℚ) ^ (∑ i : Fin m, (powerCoords p γ hγ hm β i).val) := by
  rw [fiberCharPoly_two_one_eq_sum_quadraticChar p γ hγ hm hp, map_sum]
  exact Finset.sum_congr rfl fun β _ ↦ by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
      eval_neg_one_elemMonomial]

end MinusOnesCharacterSums

/-! ### Counterexamples for $(p - 1) / 2$ vs. $(p^m - 1) / 2$ and $\pm 1$ non-invariance -/

private lemma prime_sub_one_div_two_lt_pow {p m : ℕ} (hp : 2 ≤ p) (hm2 : 2 ≤ m) :
    (p - 1) / 2 < (p ^ m - 1) / 2 := by
  have hp_sq : p * p ≤ p ^ m := (sq p).symm.trans_le (Nat.pow_le_pow_right (by omega) hm2)
  have h2p : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp
  omega

private lemma ne_prime_half_of_fiberBasisQuot_mul_eq {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) (hm2 : 2 ≤ m) {hn2 : 2 ∣ Nat.card F - 1}
    (i j : Fin 2) (hc0 : fiberConstZero γ hγ hn2 i j = ((Nat.card F - 1) / (2 : ℕ) : ℤ)) :
    ¬ ∃ a b : ℚ,
      fiberBasisQuot p γ hγ hm hn2 i.succ * fiberBasisQuot p γ hγ hm hn2 j.succ =
        (((p - 1) / 2 : ℕ) : CharPolyQuotient p m) +
          a • fiberBasisQuot p γ hγ hm hn2 1 + b • fiberBasisQuot p γ hγ hm hn2 2 := by
  rintro ⟨a, b, h⟩
  have hsmul : fiberBasisQuot p γ hγ hm hn2 i.succ * fiberBasisQuot p γ hγ hm hn2 j.succ =
      (((p - 1) / 2 : ℕ) : ℚ) • (1 : CharPolyQuotient p m) +
        ∑ k : Fin 2, (![a, b] k) • fiberBasisQuot p γ hγ hm hn2 k.succ := by
    rw [Fin.sum_univ_two, Nat.cast_smul_eq_nsmul, nsmul_one, ← add_assoc]; exact h
  have hconst := (eq_fiberConstZero_and_fiberStructConst_of_smul_eq p γ hγ hm hn2 hsmul).1
  rw [hc0, intCast_div_eq_natCast_pow_sub_one hm, Int.cast_natCast] at hconst
  exact (prime_sub_one_div_two_lt_pow (Fact.out : p.Prime).two_le hm2).ne
    (Nat.cast_injective hconst)

section GeneralDisproofs

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ} (hm : Module.finrank (ZMod p) F = m)

/-- For odd `p` and `m ≥ 2` with `(Nat.card F - 1) / 2` even, no `a, b : ℚ` satisfy
$q_{\mathcal R}^2 = (p - 1) / 2 + a q_{\mathcal R} + b q_{\mathcal N}$ in `CharPolyQuotient p m`.
-/
theorem not_exists_qR_mul_qR_eq_prime_half_of_even_quot (hp : Odd p) (hm2 : 2 ≤ m)
    (hs : Even ((Nat.card F - 1) / 2)) :
    ¬ ∃ a b : ℚ,
      fiberBasisQuot p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 1 *
          fiberBasisQuot p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 1 =
        (((p - 1) / 2 : ℕ) : CharPolyQuotient p m) +
          a • fiberBasisQuot p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 1 +
          b • fiberBasisQuot p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 2 :=
  ne_prime_half_of_fiberBasisQuot_mul_eq γ hγ hm hm2 0 0 (fiberConstZero_self_even γ hγ hp hs 0)

/-- For odd `p` and `m ≥ 2` with `(Nat.card F - 1) / 2` even, no `a, b : ℚ` satisfy
$q_{\mathcal N}^2 = (p - 1) / 2 + a q_{\mathcal R} + b q_{\mathcal N}$ in `CharPolyQuotient p m`.
-/
theorem not_exists_qN_mul_qN_eq_prime_half_of_even_quot (hp : Odd p) (hm2 : 2 ≤ m)
    (hs : Even ((Nat.card F - 1) / 2)) :
    ¬ ∃ a b : ℚ,
      fiberBasisQuot p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 2 *
          fiberBasisQuot p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 2 =
        (((p - 1) / 2 : ℕ) : CharPolyQuotient p m) +
          a • fiberBasisQuot p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 1 +
          b • fiberBasisQuot p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 2 :=
  ne_prime_half_of_fiberBasisQuot_mul_eq γ hγ hm hm2 1 1 (fiberConstZero_self_even γ hγ hp hs 1)

/-- For odd `p` and `m ≥ 2` with `(Nat.card F - 1) / 2` odd, no `a, b : ℚ` satisfy
$q_{\mathcal R} q_{\mathcal N} = (p - 1) / 2 + a q_{\mathcal R} + b q_{\mathcal N}$ in
`CharPolyQuotient p m`. -/
theorem not_exists_qR_mul_qN_eq_prime_half_of_odd_quot (hp : Odd p) (hm2 : 2 ≤ m)
    (hs : Odd ((Nat.card F - 1) / 2)) :
    ¬ ∃ a b : ℚ,
      fiberBasisQuot p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 1 *
          fiberBasisQuot p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 2 =
        (((p - 1) / 2 : ℕ) : CharPolyQuotient p m) +
          a • fiberBasisQuot p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 1 +
          b • fiberBasisQuot p γ hγ hm (two_dvd_natCard_sub_one_of_odd_prime hp) 2 :=
  ne_prime_half_of_fiberBasisQuot_mul_eq γ hγ hm hm2 0 1
    (fiberConstZero_two_zero_one_of_odd_quot γ hγ hp hs)

end GeneralDisproofs

section ConcreteDisproofWitnesses

/-- Concrete witness on $\mathbb F_9$ ($p = 3, m = 2$) disproving the $(3 - 1) / 2$ constant term
for $q_{\mathcal R}^2$. -/
theorem gf9_not_exists_qR_mul_qR_eq_prime_half :
    ¬ ∃ a b : ℚ,
      fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 1 *
          fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 1 =
        (((3 - 1) / 2 : ℕ) : CharPolyQuotient 3 2) +
          a • fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 1 +
          b • fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 2 :=
  not_exists_qR_mul_qR_eq_prime_half_of_even_quot 3 gf9Gen gf9Gen_zpowers gf9_finrank
    (by decide) (by decide) (by rw [natCard_gf9]; decide)

/-- Concrete witness on $\mathbb F_9$ ($p = 3, m = 2$) disproving the $(3 - 1) / 2$ constant term
for $q_{\mathcal N}^2$. -/
theorem gf9_not_exists_qN_mul_qN_eq_prime_half :
    ¬ ∃ a b : ℚ,
      fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 2 *
          fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 2 =
        (((3 - 1) / 2 : ℕ) : CharPolyQuotient 3 2) +
          a • fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 1 +
          b • fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 2 :=
  not_exists_qN_mul_qN_eq_prime_half_of_even_quot 3 gf9Gen gf9Gen_zpowers gf9_finrank
    (by decide) (by decide) (by rw [natCard_gf9]; decide)

/-- Concrete witness on `GaloisField 3 3` ($\mathbb F_{27}$, $p = 3, m = 3$) disproving the
$(3 - 1) / 2$ constant term for $q_{\mathcal R} q_{\mathcal N}$. -/
theorem gf27_exists_gen_not_qR_mul_qN_eq_prime_half :
    ∃ (γ : (GaloisField 3 3)ˣ) (hγ : Subgroup.zpowers γ = ⊤)
      (hn2 : 2 ∣ Nat.card (GaloisField 3 3) - 1),
      Odd ((Nat.card (GaloisField 3 3) - 1) / 2) ∧
        ¬ ∃ a b : ℚ,
          fiberBasisQuot 3 γ hγ (GaloisField.finrank 3 (by decide)) hn2 1 *
            fiberBasisQuot 3 γ hγ (GaloisField.finrank 3 (by decide)) hn2 2 =
          (((3 - 1) / 2 : ℕ) : CharPolyQuotient 3 3) +
            a • fiberBasisQuot 3 γ hγ (GaloisField.finrank 3 (by decide)) hn2 1 +
            b • fiberBasisQuot 3 γ hγ (GaloisField.finrank 3 (by decide)) hn2 2 := by
  obtain ⟨γ, hγ⟩ := exists_zpowers_eq_top (GaloisField 3 3)
  have hcard : Nat.card (GaloisField 3 3) = 3 ^ 3 := GaloisField.card 3 3 (by decide)
  have hp : Odd 3 := by decide
  let hn2 := two_dvd_natCard_sub_one_of_odd_prime (F := GaloisField 3 3) hp
  have hs : Odd ((Nat.card (GaloisField 3 3) - 1) / 2) := by rw [hcard]; decide
  exact ⟨γ, hγ, hn2, hs, not_exists_qR_mul_qN_eq_prime_half_of_odd_quot 3 γ hγ
    (GaloisField.finrank 3 (by decide)) hp (by decide) hs⟩

/-- For any odd `p` and `i : Fin m`, `X i ^ p - 1 ∈ charPolyIdeal p m` evaluates at
$-\mathbf u_o = (-1, \ldots, -1)$ to `-2 ≠ 0`. -/
theorem eval_neg_one_mem_charPolyIdeal_ne_zero {p m : ℕ} (hp : Odd p) (i : Fin m) :
    MvPolynomial.X i ^ p - 1 ∈ charPolyIdeal p m ∧
      MvPolynomial.eval (fun _ : Fin m ↦ (-1 : ℚ)) (MvPolynomial.X i ^ p - 1) = -2 ∧
      MvPolynomial.eval (fun _ : Fin m ↦ (-1 : ℚ)) (MvPolynomial.X i ^ p - 1) ≠ 0 := by
  have heval : MvPolynomial.eval (fun _ : Fin m ↦ (-1 : ℚ)) (MvPolynomial.X i ^ p - 1) = -2 := by
    rw [map_sub, map_pow, MvPolynomial.eval_X, map_one, hp.neg_one_pow]; norm_num
  exact ⟨X_pow_sub_one_mem_charPolyIdeal p i, heval, heval ▸ by norm_num⟩

/-- For any odd `p` and any sign vector `u : Fin m → ℚ` with `u ≠ (1, ..., 1)`, there exists
`i : Fin m` where `u i = -1`, so `X i ^ p - 1 ∈ charPolyIdeal p m` evaluates at `u` to `-2 ≠ 0`.
-/
theorem eval_pm_one_ne_one_mem_charPolyIdeal_ne_zero {p m : ℕ} (hp : Odd p)
    {u : Fin m → ℚ} (hu : ∀ i : Fin m, u i = 1 ∨ u i = -1) (hne : u ≠ fun _ ↦ 1) :
    ∃ i : Fin m,
      MvPolynomial.X i ^ p - 1 ∈ charPolyIdeal p m ∧
        MvPolynomial.eval u (MvPolynomial.X i ^ p - 1) = -2 ∧
        MvPolynomial.eval u (MvPolynomial.X i ^ p - 1) ≠ 0 := by
  have hex : ∃ i : Fin m, u i ≠ 1 := by by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi1⟩ := hex
  have him1 : u i = -1 := (hu i).resolve_left hi1
  have heval : MvPolynomial.eval u (MvPolynomial.X i ^ p - 1) = -2 := by
    rw [map_sub, map_pow, MvPolynomial.eval_X, map_one, him1, hp.neg_one_pow]; norm_num
  exact ⟨i, X_pow_sub_one_mem_charPolyIdeal p i, heval, heval ▸ by norm_num⟩

/-- On $\mathbb F_9$ ($p = 3, m = 2$, $n = 2$), $q_1(-1, -1) = -2$ (in particular nonzero). -/
theorem eval_neg_one_gf9_case1_q1 :
    MvPolynomial.eval (fun _ : Fin 2 ↦ (-1 : ℚ))
      (fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 0) = -2 := by
  rw [gf9_case1_q1]; simp only [map_add, map_mul, map_pow, MvPolynomial.eval_X]; norm_num

/-- On $\mathbb F_9$ ($p = 3, m = 2$, $n = 2$), $q_2(-1, -1) = 2$. -/
theorem eval_neg_one_gf9_case1_q2 :
    MvPolynomial.eval (fun _ : Fin 2 ↦ (-1 : ℚ))
      (fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 1) = 2 := by
  rw [gf9_case1_q2]; simp only [map_add, map_mul, map_pow, MvPolynomial.eval_X]; norm_num

/-- Non-invariance witness for evaluation at $-\mathbf u_o = (-1, -1)$ on $\mathbb F_9$ ($n = 2$):
$q_1^2 \equiv 4 + q_1 + 2 q_2$ in `CharPolyQuotient 3 2` yet $q_1(-1, -1)^2 = 4 \neq 6$. -/
theorem eval_neg_one_gf9_case1_q1_sq_ne :
    let q₁ := fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 0
    let q₂ := fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 1
    MvPolynomial.eval (fun _ : Fin 2 ↦ (-1 : ℚ)) (q₁ ^ 2) ≠
      4 + MvPolynomial.eval (fun _ : Fin 2 ↦ (-1 : ℚ)) q₁ +
        2 * MvPolynomial.eval (fun _ : Fin 2 ↦ (-1 : ℚ)) q₂ := by
  dsimp only; rw [map_pow, eval_neg_one_gf9_case1_q1, eval_neg_one_gf9_case1_q2]; norm_num

end ConcreteDisproofWitnesses

end Papers.arxiv_2102_07411
