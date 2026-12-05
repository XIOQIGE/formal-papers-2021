module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P Vanchinathan, Krithika M, "An Infinite,
   Two-parameter Family of Polynomials with Factorization Similar to $X^m-1$", arXiv:2111.14389,
   https://arxiv.org/abs/2111.14389, DOI: https://doi.org/10.1080/00927872.2022.2100898.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2111_14389.Defs
public import Papers.arxiv_2111_14389.LinearDisjointness
public import Papers.arxiv_2111_14389.RelativeCyclotomic
public import Papers.arxiv_2111_14389.UniformDegree

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Realizations and the Quadratic Conductor-8 Example `1 + √2`

This module formalizes the realization discussion at the end of Section 3 of
M. Krithika and P. Vanchinathan, *An Infinite, Two-parameter Family of Polynomials with
Factorization Similar to $X^m - 1$* (`arXiv:2111.14389`), proved under standard Lean axioms:

- **Simultaneous realization for all `m ≥ 1`**: combining Lemma 1 (integer shifts of uniform
  degree) with Lemma 3 (the $A_5$ Galois extension `a5NumberField` of $X^5 + 20X + 16$) yields
  an explicit algebraic integer $\alpha \in \mathbb{C}$ of uniform degree $5$ whose field
  $\mathbb{Q}(\alpha)$ is linearly disjoint from every cyclotomic field $\mathbb{Q}(\zeta_m)$,
  so the Main Theorem factorization holds for all positive integers $m$.
- **The quadratic example $\alpha = 1 + \sqrt{2}$**: $\alpha$ is an algebraic integer of uniform
  degree $2$, and $\sqrt{2} \in \mathbb{Q}(\zeta_m)$ if and only if $8 \mid m$ (proved via
  ramification indices at the prime $(2)$ in cyclotomic fields). Consequently:
  - $\mathbb{Q}(1 + \sqrt{2})$ and $\mathbb{Q}(\zeta_m)$ are linearly disjoint over $\mathbb{Q}$
    if and only if $8 \nmid m$;
  - whenever $8 \nmid m$, $F_m(X)$ factors into irreducible relative cyclotomic factors of degrees
    $2 \varphi(d)$ ($d \mid m$);
  - whenever $8 \mid m$, every root of $F_m(X)$ already lies in $\mathbb{Q}(\zeta_m)$, so every
    irreducible factor of $F_m(X)$ has degree at most $\varphi(m) < 2 \varphi(m)$ and the
    classical-style factorization fails;
  - at $m = 8$, $F_8(X) = X^{16} - 1154 X^8 + 1$ splits explicitly into five irreducible factors
    over $\mathbb{Q}$, illustrating the excess factor beyond the four divisors of $8$.

## Main declarations

- `Papers.arxiv_2111_14389.exists_algebraic_integer_mainTheorem_all_m`
- `Papers.arxiv_2111_14389.oneAddSqrtTwo`
- `Papers.arxiv_2111_14389.oneAddSqrtTwo_def`
- `Papers.arxiv_2111_14389.hasUniformDegreeOf_oneAddSqrtTwo`
- `Papers.arxiv_2111_14389.isIntegral_int_oneAddSqrtTwo`
- `Papers.arxiv_2111_14389.minpoly_oneAddSqrtTwo`
- `Papers.arxiv_2111_14389.adjoin_oneAddSqrtTwo_eq_adjoin_sqrtTwo`
- `Papers.arxiv_2111_14389.sqrtTwo_mem_cyclotomic_iff_eight_dvd`
- `Papers.arxiv_2111_14389.linearDisjoint_oneAddSqrtTwo_cyclotomic_iff`
- `Papers.arxiv_2111_14389.oneAddSqrtTwo_factorization_of_not_eight_dvd`
- `Papers.arxiv_2111_14389.oneAddSqrtTwo_factorization_fails_of_eight_dvd`
- `Papers.arxiv_2111_14389.oneAddSqrtTwo_relativePowerPoly_eight`

## Source correspondence

- `main.tex` (`arXiv:2111.14389`), Section 3, lines 297–312.

## Formalization Notes

None for this portion of Section 3.
-/

public section

namespace Papers.arxiv_2111_14389

open Polynomial IntermediateField NumberField

section AllMRealization

private lemma isCyclotomicExtension_adjoin_exp {m : ℕ} (hm : 0 < m) :
    IsCyclotomicExtension {m} ℚ
      (ℚ⟮Complex.exp (2 * Real.pi * Complex.I / m)⟯ : IntermediateField ℚ ℂ) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m :=
    Complex.isPrimitiveRoot_exp m hm.ne'
  exact (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin m ℚ ℂ
    (ℚ⟮Complex.exp (2 * Real.pi * Complex.I / m)⟯ : IntermediateField ℚ ℂ) hζ).mpr rfl

/-- There exists an algebraic integer `α : ℂ` of uniform degree `5` over `ℚ` whose simple
extension `ℚ⟮α⟯` is linearly disjoint over `ℚ` from every cyclotomic field
`ℚ⟮exp (2 * π * i / m)⟯` (`m > 0`), so that the relative cyclotomic factorization holds
simultaneously for all positive integers `m`. -/
theorem exists_algebraic_integer_mainTheorem_all_m :
    ∃ α : ℂ,
      IsIntegral ℤ α ∧
      HasUniformDegreeOf α 5 ∧
      ∀ m : ℕ, 0 < m →
        let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
        (ℚ⟮α⟯ : IntermediateField ℚ ℂ).LinearDisjoint ℚ⟮ζ⟯ ∧
        relativePowerPoly α m =
          ∏ d ∈ m.divisors, relativeCyclotomic α (ζ ^ (m / d)) ∧
        ∀ d ∈ m.divisors,
          Irreducible (relativeCyclotomic α (ζ ^ (m / d))) ∧
          (relativeCyclotomic α (ζ ^ (m / d))).natDegree = 5 * d.totient := by
  let φ : quinticA5.SplittingField →ₐ[ℚ] ℂ :=
    IsAlgClosed.lift (R := ℚ) (S := quinticA5.SplittingField) (M := ℂ)
  have hdeg5 : quinticA5.natDegree = 5 := by
    rw [quinticA5_def]
    compute_degree!
  have hmon_int : quinticA5Int.Monic := by
    rw [quinticA5Int_def]
    have hdeg_lt : (20 * X + 16 : ℤ[X]).degree < (X ^ 5 : ℤ[X]).degree := by
      compute_degree!
    simpa [add_assoc] using (monic_X_pow 5).add_of_left hdeg_lt
  have hmap_rat : quinticA5Int.map (Int.castRingHom ℚ) = quinticA5 := by
    rw [quinticA5Int_def, quinticA5_def]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  have hmon_rat : quinticA5.Monic := by
    rw [← hmap_rat]
    exact hmon_int.map _
  have hsplits : (quinticA5.map (algebraMap ℚ quinticA5.SplittingField)).Splits :=
    Polynomial.SplittingField.splits quinticA5
  have hne : (quinticA5.map (algebraMap ℚ quinticA5.SplittingField)).roots ≠ 0 := by
    intro h0
    have hdeg := Polynomial.Splits.natDegree_eq_card_roots hsplits
    rw [Polynomial.natDegree_map, h0, Multiset.card_zero] at hdeg
    omega
  obtain ⟨β, hβ_mem⟩ := Multiset.exists_mem_of_ne_zero hne
  have hβ_root : aeval β quinticA5 = 0 := by
    have hm := (Polynomial.mem_roots (Polynomial.map_ne_zero quinticA5_irreducible.ne_zero)).mp
      hβ_mem
    rwa [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def] at hm
  let α₀ : ℂ := φ β
  have hα₀_mem : α₀ ∈ a5NumberField := by
    rw [a5NumberField_def]
    exact ⟨β, rfl⟩
  have hα₀_root : aeval α₀ quinticA5 = 0 := by
    simpa [α₀, Polynomial.aeval_algHom_apply] using congrArg φ hβ_root
  have hα₀_int : IsIntegral ℤ α₀ := by
    refine ⟨quinticA5Int, hmon_int, ?_⟩
    have h := congrArg (aeval α₀) hmap_rat
    rw [Polynomial.aeval_def, Polynomial.eval₂_map] at h
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ :=
      RingHom.ext_int _ _
    rw [hcomp] at h
    exact h.trans hα₀_root
  have hα₀_rat : IsIntegral ℚ α₀ := hα₀_int.tower_top
  have hmin_α₀ : minpoly ℚ α₀ = quinticA5 :=
    (minpoly.eq_of_irreducible_of_monic quinticA5_irreducible hα₀_root hmon_rat).symm
  obtain ⟨k, hk_unif⟩ := lemma1_exists_add_int_hasUniformDegreeOf hα₀_rat
  rw [hmin_α₀, hdeg5] at hk_unif
  let α : ℂ := α₀ + (k : ℂ)
  have hα_int : IsIntegral ℤ α := hα₀_int.add (isIntegral_intCast k)
  have hα_rat : IsIntegral ℚ α := hα_int.tower_top
  have hα_le : (ℚ⟮α⟯ : IntermediateField ℚ ℂ) ≤ a5NumberField :=
    adjoin_simple_le_iff.mpr (add_mem hα₀_mem (intCast_mem a5NumberField k))
  refine ⟨α, hα_int, hk_unif, fun m hm ↦ ?_⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have : IsCyclotomicExtension {m} ℚ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) :=
    isCyclotomicExtension_adjoin_exp hm
  have hdisj : (ℚ⟮α⟯ : IntermediateField ℚ ℂ).LinearDisjoint ℚ⟮ζ⟯ :=
    (a5NumberField_linearDisjoint_cyclotomic (S := {m}) ℚ⟮ζ⟯).of_le_left hα_le
  have hmain := mainTheorem_complex hm hα_rat hk_unif.hasUniformDegree.ne_zero hdisj
    (hk_unif.hasUniformDegree.natDegree_minpoly_pow hm.ne')
  refine ⟨hdisj, hmain.1, fun d hd ↦ ?_⟩
  have hd_res := hmain.2.1 d hd
  rw [hk_unif.natDegree_minpoly] at hd_res
  exact hd_res

end AllMRealization

section OneAddSqrtTwo

/-- The quadratic algebraic integer `1 + √2 ∈ ℂ`. -/
noncomputable def oneAddSqrtTwo : ℂ :=
  1 + (Real.sqrt 2 : ℂ)

/-- Definitional unfolding lemma for `oneAddSqrtTwo`. -/
theorem oneAddSqrtTwo_def : oneAddSqrtTwo = 1 + (Real.sqrt 2 : ℂ) := by
  unfold oneAddSqrtTwo
  rfl

private lemma sqrtTwo_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- `1 + √2` has uniform degree `2` over `ℚ`. -/
theorem hasUniformDegreeOf_oneAddSqrtTwo : HasUniformDegreeOf oneAddSqrtTwo 2 := by
  have h2p : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
  have hsf : Squarefree (2 : ℤ) := h2p.squarefree
  have h := hasUniformDegreeOf_one_add_complex_sqrt hsf (by norm_num : (1 : ℤ) < 2)
  simpa [oneAddSqrtTwo_def] using h

/-- `1 + √2` is an algebraic integer (a root of `X ^ 2 - 2 * X - 1 ∈ ℤ[X]`). -/
theorem isIntegral_int_oneAddSqrtTwo : IsIntegral ℤ oneAddSqrtTwo := by
  refine ⟨X ^ 2 - 2 * X - 1, ?_, ?_⟩
  · have hdeg : (-(2 * X) - 1 : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
      compute_degree!
    have hEq : (X ^ 2 - 2 * X - 1 : ℤ[X]) = X ^ 2 + (-(2 * X) - 1) := by ring
    rw [hEq]
    exact (monic_X_pow 2).add_of_left hdeg
  · rw [← aeval_def]
    simp only [oneAddSqrtTwo_def, map_sub, map_pow, map_mul, map_ofNat, map_one, aeval_X]
    linear_combination sqrtTwo_sq

/-- The minimal polynomial of `1 + √2` over `ℚ` is `X ^ 2 - 2 * X - 1`. -/
theorem minpoly_oneAddSqrtTwo : minpoly ℚ oneAddSqrtTwo = X ^ 2 - 2 * X - 1 := by
  have hmon : (X ^ 2 - 2 * X - 1 : ℚ[X]).Monic := by
    have hdeg : (-(2 * X) - 1 : ℚ[X]).degree < (X ^ 2 : ℚ[X]).degree := by
      compute_degree!
    have hEq : (X ^ 2 - 2 * X - 1 : ℚ[X]) = X ^ 2 + (-(2 * X) - 1) := by ring
    rw [hEq]
    exact (monic_X_pow 2).add_of_left hdeg
  have hroot : aeval oneAddSqrtTwo (X ^ 2 - 2 * X - 1 : ℚ[X]) = 0 := by
    simp only [oneAddSqrtTwo_def, map_sub, map_pow, map_mul, map_ofNat, map_one, aeval_X]
    linear_combination sqrtTwo_sq
  have hdvd : minpoly ℚ oneAddSqrtTwo ∣ X ^ 2 - 2 * X - 1 := minpoly.dvd ℚ _ hroot
  have hdeg : (X ^ 2 - 2 * X - 1 : ℚ[X]).natDegree ≤ (minpoly ℚ oneAddSqrtTwo).natDegree := by
    rw [hasUniformDegreeOf_oneAddSqrtTwo.natDegree_minpoly]
    compute_degree!
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic hasUniformDegreeOf_oneAddSqrtTwo.hasUniformDegree.isIntegral)
    hmon hdvd hdeg).symm

/-- The simple extensions `ℚ⟮1 + √2⟯` and `ℚ⟮√2⟯` in `ℂ` coincide. -/
theorem adjoin_oneAddSqrtTwo_eq_adjoin_sqrtTwo :
    (ℚ⟮oneAddSqrtTwo⟯ : IntermediateField ℚ ℂ) = ℚ⟮(Real.sqrt 2 : ℂ)⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff, oneAddSqrtTwo_def]
    exact add_mem (one_mem _) (mem_adjoin_simple_self ℚ _)
  · rw [adjoin_simple_le_iff]
    have h := sub_mem (mem_adjoin_simple_self ℚ oneAddSqrtTwo) (one_mem ℚ⟮oneAddSqrtTwo⟯)
    simpa [oneAddSqrtTwo_def] using h

private lemma isPrimitiveRoot_one_add_I_div_sqrtTwo :
    IsPrimitiveRoot (((1 : ℂ) + Complex.I) / (Real.sqrt 2 : ℂ)) 8 := by
  let w : ℂ := ((1 : ℂ) + Complex.I) / (Real.sqrt 2 : ℂ)
  have hw2 : w ^ 2 = Complex.I := by
    dsimp only [w]
    rw [div_pow, sqrtTwo_sq]
    have hnum : ((1 : ℂ) + Complex.I) ^ 2 = 2 * Complex.I := by
      linear_combination Complex.I_sq
    rw [hnum]
    ring
  have hw4 : w ^ 4 = -1 := by
    have : w ^ 4 = (w ^ 2) ^ 2 := by ring
    rw [this, hw2, Complex.I_sq]
  have hw8 : w ^ 8 = 1 := by
    have : w ^ 8 = (w ^ 4) ^ 2 := by ring
    rw [this, hw4]
    norm_num
  have hord_dvd : orderOf w ∣ 8 := orderOf_dvd_of_pow_eq_one hw8
  have hord_ndvd4 : ¬ orderOf w ∣ 4 := by
    intro h
    have h1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hw4] at h1
    norm_num at h1
  have hord_eq : orderOf w = 8 := by
    obtain ⟨k, hk⟩ := hord_dvd
    have hk1 : k = 1 := by
      by_contra hk_ne
      have hk2 : 2 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hk
        · omega
      have hle4 : orderOf w ≤ 4 := by nlinarith
      have hcases : orderOf w = 0 ∨ orderOf w = 1 ∨ orderOf w = 2 ∨ orderOf w = 3 ∨
          orderOf w = 4 := by omega
      rcases hcases with h | h | h | h | h
      · rw [h] at hk; simp at hk
      · exact hord_ndvd4 (by rw [h]; decide)
      · exact hord_ndvd4 (by rw [h]; decide)
      · rw [h] at hk; omega
      · exact hord_ndvd4 (by rw [h])
    rw [hk1, mul_one] at hk
    exact hk.symm
  rw [IsPrimitiveRoot.iff_def]
  exact ⟨hw8, fun l hl ↦ hord_eq ▸ orderOf_dvd_of_pow_eq_one hl⟩

/-- Conductor-`8` characterization: `√2` belongs to the `m`-th cyclotomic field
`ℚ⟮exp (2 * π * i / m)⟯` (`m > 0`) if and only if `8 ∣ m`. -/
theorem sqrtTwo_mem_cyclotomic_iff_eight_dvd {m : ℕ} (hm : 0 < m) :
    (Real.sqrt 2 : ℂ) ∈
      (ℚ⟮Complex.exp (2 * Real.pi * Complex.I / m)⟯ : IntermediateField ℚ ℂ) ↔ 8 ∣ m := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  constructor
  · intro hsqrt
    by_contra hnot8
    obtain ⟨a, m', hm'_odd, hm_eq⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
    have hm'_ndvd2 : ¬ 2 ∣ m' := by
      rcases hm'_odd with ⟨r, rfl⟩
      omega
    have hm'_pos : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with rfl | hpos
      · simp at hm_eq
        omega
      · exact hpos
    have ha_le : a ≤ 2 := by
      by_contra hgt
      apply hnot8
      have h3 : 3 ≤ a := by omega
      have h8pow : 8 ∣ 2 ^ a := by
        simpa using (Nat.pow_dvd_pow 2 h3)
      exact hm_eq ▸ dvd_mul_of_dvd_left h8pow m'
    have hm_dvd_n : m ∣ 4 * m' := by
      rw [hm_eq]
      have hpow : 2 ^ a ∣ 4 := by
        simpa using (Nat.pow_dvd_pow 2 ha_le)
      exact Nat.mul_dvd_mul_right hpow m'
    let n : ℕ := 4 * m'
    have hn_pos : 0 < n := by omega
    have : NeZero n := ⟨hn_pos.ne'⟩
    let ζₙ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    have hζₙ : IsPrimitiveRoot ζₙ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
    let K : IntermediateField ℚ ℂ := ℚ⟮ζₙ⟯
    have hζ_eq : ζ = ζₙ ^ (n / m) := by
      dsimp only [ζ, ζₙ]
      rw [← Complex.exp_nat_mul]
      congr 1
      have hmul : ((n / m : ℕ) : ℂ) * (m : ℂ) = (n : ℂ) := by
        exact_mod_cast Nat.div_mul_cancel hm_dvd_n
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hnm_ne : ((n / m : ℕ) : ℂ) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hmul
        exact Nat.cast_ne_zero.mpr hn_pos.ne' hmul.symm
      rw [← hmul]
      field_simp [hmC, hnm_ne]
    have hle_K : (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) ≤ K := by
      rw [adjoin_simple_le_iff, hζ_eq]
      exact pow_mem (mem_adjoin_simple_self ℚ ζₙ) (n / m)
    have hsqrt_K : (Real.sqrt 2 : ℂ) ∈ K := hle_K hsqrt
    have hI_K : Complex.I ∈ K := by
      let η₄ : ℂ := ζₙ ^ m'
      have hη₄_mem : η₄ ∈ K := pow_mem (mem_adjoin_simple_self ℚ ζₙ) m'
      have hη₄_prim : IsPrimitiveRoot η₄ 4 := by
        simpa [η₄, n, Nat.mul_div_cancel _ hm'_pos] using
          hζₙ.pow_of_dvd hm'_pos.ne' (dvd_mul_left m' 4)
      have hη₄_sq : η₄ ^ 2 = -1 := by
        have hsq1 : (η₄ ^ 2) ^ 2 = 1 := by
          have : (η₄ ^ 2) ^ 2 = η₄ ^ 4 := by ring
          rw [this, hη₄_prim.pow_eq_one]
        have hne1 : η₄ ^ 2 ≠ 1 := hη₄_prim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
        exact (sq_eq_one_iff.mp hsq1).resolve_left hne1
      have hsq : η₄ ^ 2 = Complex.I ^ 2 := by rw [hη₄_sq, Complex.I_sq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · exact hpos ▸ hη₄_mem
      · have hIeq : Complex.I = -η₄ := by rw [hneg, neg_neg]
        exact hIeq ▸ neg_mem hη₄_mem
    let wC : ℂ := ((1 : ℂ) + Complex.I) / (Real.sqrt 2 : ℂ)
    have hw_mem : wC ∈ K := div_mem (add_mem (one_mem K) hI_K) hsqrt_K
    let w : K := ⟨wC, hw_mem⟩
    have hw_prim : IsPrimitiveRoot w 8 := by
      have hwC := isPrimitiveRoot_one_add_I_div_sqrtTwo
      rw [IsPrimitiveRoot.iff_def] at hwC ⊢
      refine ⟨Subtype.ext (by simpa [w] using hwC.1), fun l hl ↦ ?_⟩
      exact hwC.2 l (congr_arg Subtype.val hl)
    let F₈ : IntermediateField ℚ K := ℚ⟮w⟯
    have hcyc_K : IsCyclotomicExtension {n} ℚ K := isCyclotomicExtension_adjoin_exp hn_pos
    have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {n} ℚ K
    have : NumberField K := ⟨⟩
    have hcyc_F8 : IsCyclotomicExtension {2 ^ (2 + 1)} ℚ F₈ :=
      (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin (2 ^ (2 + 1)) ℚ K F₈
        hw_prim).mpr rfl
    have : FiniteDimensional ℚ F₈ := IsCyclotomicExtension.finiteDimensional {2 ^ (2 + 1)} ℚ F₈
    have : NumberField F₈ := ⟨⟩
    have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
    have : IsGalois ℚ F₈ := IsCyclotomicExtension.isGalois {2 ^ (2 + 1)} ℚ F₈
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let p₂ : Ideal ℤ := Ideal.span {(2 : ℤ)}
    have h2p : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
    have hp₂_max : p₂.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible h2p.irreducible
    obtain ⟨P₈, _, _⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral p₂ (S := 𝓞 F₈)
    have hram_F8 : p₂.ramificationIdxIn (𝓞 F₈) = 4 := by
      simpa using IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_prime_pow 2 2 F₈
    have hram_K : p₂.ramificationIdxIn (𝓞 K) = 2 := by
      have hn_eq : n = 2 ^ (1 + 1) * m' := by omega
      simpa using IsCyclotomicExtension.Rat.ramificationIdxIn_eq n K hn_eq hm'_ndvd2
    have hmul :=
      Ideal.ramificationIdxIn_mul_ramificationIdxIn (p := p₂) P₈ Gal(F₈/ℚ) (𝓞 K)
        Gal(K/ℚ) Gal(K/F₈)
    rw [hram_F8, hram_K] at hmul
    omega
  · rintro ⟨k, hk⟩
    have hk_pos : 0 < k := by omega
    let ζ₈ : ℂ := ζ ^ k
    have hζ₈_mem : ζ₈ ∈ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) :=
      pow_mem (mem_adjoin_simple_self ℚ ζ) k
    have hζ₈_prim : IsPrimitiveRoot ζ₈ 8 := by
      have hdvd : k ∣ m := ⟨8, by omega⟩
      have hdiv : m / k = 8 := by
        rw [hk, Nat.mul_div_cancel _ hk_pos]
      simpa [ζ₈, hdiv] using hζ.pow_of_dvd hk_pos.ne' hdvd
    have hζ₈_ne : ζ₈ ≠ 0 := hζ₈_prim.ne_zero (by norm_num)
    have hζ₈_4 : ζ₈ ^ 4 = -1 := by
      have hsq1 : (ζ₈ ^ 4) ^ 2 = 1 := by
        have : (ζ₈ ^ 4) ^ 2 = ζ₈ ^ 8 := by ring
        rw [this, hζ₈_prim.pow_eq_one]
      have hne1 : ζ₈ ^ 4 ≠ 1 := hζ₈_prim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
      exact (sq_eq_one_iff.mp hsq1).resolve_left hne1
    have hsum_sq : (ζ₈ + ζ₈⁻¹) ^ 2 = (Real.sqrt 2 : ℂ) ^ 2 := by
      rw [sqrtTwo_sq]
      have h1 : (ζ₈ + ζ₈⁻¹) ^ 2 = 2 + ζ₈⁻¹ ^ 2 * (ζ₈ ^ 4 + 1) := by
        field_simp [hζ₈_ne]
        ring
      rw [h1, hζ₈_4]
      ring
    have hsum_mem : ζ₈ + ζ₈⁻¹ ∈ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) :=
      add_mem hζ₈_mem (inv_mem hζ₈_mem)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsum_sq with hpos | hneg
    · exact hpos ▸ hsum_mem
    · have hEq : (Real.sqrt 2 : ℂ) = -(ζ₈ + ζ₈⁻¹) := by rw [hneg, neg_neg]
      exact hEq ▸ neg_mem hsum_mem

/-- `ℚ⟮1 + √2⟯` and the `m`-th cyclotomic field `ℚ⟮exp (2 * π * i / m)⟯` (`m > 0`) are
linearly disjoint over `ℚ` if and only if `¬ 8 ∣ m`. -/
theorem linearDisjoint_oneAddSqrtTwo_cyclotomic_iff {m : ℕ} (hm : 0 < m) :
    (ℚ⟮oneAddSqrtTwo⟯ : IntermediateField ℚ ℂ).LinearDisjoint
      ℚ⟮Complex.exp (2 * Real.pi * Complex.I / m)⟯ ↔ ¬ (8 ∣ m) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hcyc : IsCyclotomicExtension {m} ℚ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) :=
    isCyclotomicExtension_adjoin_exp hm
  have : NeZero m := ⟨hm.ne'⟩
  have : FiniteDimensional ℚ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) :=
    IsCyclotomicExtension.finiteDimensional {m} ℚ ℚ⟮ζ⟯
  have : IsGalois ℚ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) :=
    IsCyclotomicExtension.isGalois {m} ℚ ℚ⟮ζ⟯
  have hα_int : IsIntegral ℚ oneAddSqrtTwo :=
    hasUniformDegreeOf_oneAddSqrtTwo.hasUniformDegree.isIntegral
  have : FiniteDimensional ℚ (ℚ⟮oneAddSqrtTwo⟯ : IntermediateField ℚ ℂ) :=
    IntermediateField.adjoin.finiteDimensional hα_int
  have hfin2 : Module.finrank ℚ (ℚ⟮(Real.sqrt 2 : ℂ)⟯ : IntermediateField ℚ ℂ) = 2 := by
    rw [← adjoin_oneAddSqrtTwo_eq_adjoin_sqrtTwo, IntermediateField.adjoin.finrank hα_int,
      hasUniformDegreeOf_oneAddSqrtTwo.natDegree_minpoly]
  have hsymm :
      (ℚ⟮oneAddSqrtTwo⟯ : IntermediateField ℚ ℂ).LinearDisjoint ℚ⟮ζ⟯ ↔
        (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ).LinearDisjoint ℚ⟮oneAddSqrtTwo⟯ :=
    ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  change (ℚ⟮oneAddSqrtTwo⟯ : IntermediateField ℚ ℂ).LinearDisjoint ℚ⟮ζ⟯ ↔ ¬ (8 ∣ m)
  rw [hsymm, lemma2_linearDisjoint_iff_inf_eq_bot, inf_comm,
    adjoin_oneAddSqrtTwo_eq_adjoin_sqrtTwo, ← sqrtTwo_mem_cyclotomic_iff_eight_dvd hm]
  constructor
  · intro hinf hmem
    have hbot : (Real.sqrt 2 : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := by
      rw [← hinf]
      exact ⟨mem_adjoin_simple_self ℚ _, hmem⟩
    have hle : (ℚ⟮(Real.sqrt 2 : ℂ)⟯ : IntermediateField ℚ ℂ) = ⊥ :=
      le_antisymm (adjoin_simple_le_iff.mpr hbot) bot_le
    rw [hle, IntermediateField.finrank_bot] at hfin2
    omega
  · intro hnotmem
    set M : IntermediateField ℚ ℂ := ℚ⟮(Real.sqrt 2 : ℂ)⟯ ⊓ ℚ⟮ζ⟯
    have hM_le : M ≤ ℚ⟮(Real.sqrt 2 : ℂ)⟯ := inf_le_left
    have hM_ne : M ≠ ℚ⟮(Real.sqrt 2 : ℂ)⟯ := by
      intro heq
      have hmem : (Real.sqrt 2 : ℂ) ∈ M := heq.symm ▸ mem_adjoin_simple_self ℚ _
      exact hnotmem hmem.2
    have hdiv : Module.finrank ℚ M ∣ 2 := by
      rw [← hfin2]
      let ι : M →ₐ[ℚ] (ℚ⟮(Real.sqrt 2 : ℂ)⟯ : IntermediateField ℚ ℂ) :=
        IntermediateField.inclusion hM_le
      let : Algebra M (ℚ⟮(Real.sqrt 2 : ℂ)⟯ : IntermediateField ℚ ℂ) := ι.toAlgebra
      have : IsScalarTower ℚ M (ℚ⟮(Real.sqrt 2 : ℂ)⟯ : IntermediateField ℚ ℂ) :=
        IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
      exact ⟨Module.finrank M (ℚ⟮(Real.sqrt 2 : ℂ)⟯ : IntermediateField ℚ ℂ),
        (Module.finrank_mul_finrank ℚ M _).symm⟩
    have hpos : 0 < Module.finrank ℚ M := Module.finrank_pos
    have hne2 : Module.finrank ℚ M ≠ 2 := by
      intro h2
      apply hM_ne
      have : FiniteDimensional ℚ (ℚ⟮(Real.sqrt 2 : ℂ)⟯ : IntermediateField ℚ ℂ) := by
        rw [← adjoin_oneAddSqrtTwo_eq_adjoin_sqrtTwo]
        infer_instance
      have hsub : M.toSubmodule = (ℚ⟮(Real.sqrt 2 : ℂ)⟯ : IntermediateField ℚ ℂ).toSubmodule :=
        Submodule.eq_of_le_of_finrank_eq hM_le (h2.trans hfin2.symm)
      ext x
      exact SetLike.ext_iff.mp hsub x
    have h1 : Module.finrank ℚ M = 1 := by
      have hle : Module.finrank ℚ M ≤ 2 := Nat.le_of_dvd (by norm_num) hdiv
      omega
    exact IntermediateField.finrank_eq_one_iff.mp h1

/-- Whenever `0 < m` and `¬ 8 ∣ m`, the relative power polynomial `relativePowerPoly (1 + √2) m`
factors into irreducible relative cyclotomic factors of degree `2 * d.totient` over all `d ∣ m`. -/
theorem oneAddSqrtTwo_factorization_of_not_eight_dvd {m : ℕ} (hm : 0 < m) (h8 : ¬ 8 ∣ m) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    relativePowerPoly oneAddSqrtTwo m =
      ∏ d ∈ m.divisors, relativeCyclotomic oneAddSqrtTwo (ζ ^ (m / d)) ∧
    (∀ d ∈ m.divisors,
      Irreducible (relativeCyclotomic oneAddSqrtTwo (ζ ^ (m / d))) ∧
      (relativeCyclotomic oneAddSqrtTwo (ζ ^ (m / d))).natDegree = 2 * d.totient) ∧
    Squarefree (relativePowerPoly oneAddSqrtTwo m) := by
  have hmain := mainTheorem_complex hm
    hasUniformDegreeOf_oneAddSqrtTwo.hasUniformDegree.isIntegral
    hasUniformDegreeOf_oneAddSqrtTwo.hasUniformDegree.ne_zero
    ((linearDisjoint_oneAddSqrtTwo_cyclotomic_iff hm).mpr h8)
    (hasUniformDegreeOf_oneAddSqrtTwo.hasUniformDegree.natDegree_minpoly_pow hm.ne')
  refine ⟨hmain.1, fun d hd ↦ ?_, hmain.2.2⟩
  have hd_res := hmain.2.1 d hd
  rw [hasUniformDegreeOf_oneAddSqrtTwo.natDegree_minpoly] at hd_res
  exact hd_res

private lemma oneAddSqrtTwo_pow_pair (m : ℕ) :
    ∃ a b : ℤ,
      oneAddSqrtTwo ^ m = (a : ℂ) + (b : ℂ) * (Real.sqrt 2 : ℂ) ∧
      ((1 : ℂ) - (Real.sqrt 2 : ℂ)) ^ m = (a : ℂ) - (b : ℂ) * (Real.sqrt 2 : ℂ) := by
  induction m with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ n ih =>
    rcases ih with ⟨a, b, h1, h2⟩
    refine ⟨a + 2 * b, a + b, ?_, ?_⟩
    · rw [pow_succ, h1, oneAddSqrtTwo_def]
      push_cast
      linear_combination (b : ℂ) * sqrtTwo_sq
    · rw [pow_succ, h2]
      push_cast
      linear_combination (b : ℂ) * sqrtTwo_sq

/-- Whenever `0 < m` and `8 ∣ m`, the classical-style factorization fails for `1 + √2`:
every root of `relativePowerPoly (1 + √2) m` lies in the `m`-th cyclotomic field, so no
irreducible factor can have degree `2 * m.totient`. -/
theorem oneAddSqrtTwo_factorization_fails_of_eight_dvd {m : ℕ} (hm : 0 < m) (h8 : 8 ∣ m) :
    ¬ ∃ p : ℚ[X], Irreducible p ∧ p ∣ relativePowerPoly oneAddSqrtTwo m ∧
      p.natDegree = 2 * m.totient := by
  rintro ⟨p, hp_irr, hp_dvd, hp_deg⟩
  have : NeZero m := ⟨hm.ne'⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  have htot_pos : 0 < m.totient := Nat.totient_pos.mpr hm
  have hp_deg_pos : 0 < (p.map (algebraMap ℚ ℂ)).degree := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
      Polynomial.degree_eq_natDegree hp_irr.ne_zero]
    exact_mod_cast (show 0 < p.natDegree by omega)
  obtain ⟨β, hβ_eval⟩ := IsAlgClosed.exists_root (p.map (algebraMap ℚ ℂ)) hp_deg_pos.ne'
  have hβ_p : aeval β p = 0 := by
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hβ_F : aeval β (relativePowerPoly oneAddSqrtTwo m) = 0 := by
    obtain ⟨q, hq⟩ := hp_dvd
    rw [hq, map_mul, hβ_p, zero_mul]
  have hβ_pow : aeval (β ^ m) (minpoly ℚ (oneAddSqrtTwo ^ m)) = 0 := by
    rw [← powerMinpoly_def, ← aeval_relativePowerPoly]
    exact hβ_F
  obtain ⟨a, b, hpow1, hpow2⟩ := oneAddSqrtTwo_pow_pair m
  let g : ℚ[X] := X ^ 2 - C (2 * (a : ℚ)) * X + C ((a : ℚ) ^ 2 - 2 * (b : ℚ) ^ 2)
  have hg_root : aeval (oneAddSqrtTwo ^ m) g = 0 := by
    simp only [g, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast, hpow1]
    push_cast
    linear_combination ((b : ℂ) ^ 2) * sqrtTwo_sq
  have hg_dvd : minpoly ℚ (oneAddSqrtTwo ^ m) ∣ g := minpoly.dvd ℚ _ hg_root
  have hβ_g : aeval (β ^ m) g = 0 := by
    obtain ⟨q, hq⟩ := hg_dvd
    rw [hq, map_mul, hβ_pow, zero_mul]
  have hfac : (β ^ m - oneAddSqrtTwo ^ m) * (β ^ m - ((1 : ℂ) - (Real.sqrt 2 : ℂ)) ^ m) = 0 := by
    simp only [g, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast] at hβ_g
    rw [hpow1, hpow2]
    push_cast at hβ_g ⊢
    linear_combination hβ_g - ((b : ℂ) ^ 2) * sqrtTwo_sq
  have hsqrt_mem : (Real.sqrt 2 : ℂ) ∈ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) :=
    (sqrtTwo_mem_cyclotomic_iff_eight_dvd hm).mpr h8
  have h1ps_ne : oneAddSqrtTwo ≠ 0 := hasUniformDegreeOf_oneAddSqrtTwo.hasUniformDegree.ne_zero
  have h1ms_ne : (1 : ℂ) - (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h0
    have hsq := sqrtTwo_sq
    have h1 : (Real.sqrt 2 : ℂ) = 1 := by linear_combination -h0
    rw [h1] at hsq
    norm_num at hsq
  have hβ_mem : β ∈ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hpow_eq : β ^ m = oneAddSqrtTwo ^ m := sub_eq_zero.mp h1
      have hdiv_pow : (β / oneAddSqrtTwo) ^ m = 1 := by
        rw [div_pow, hpow_eq, div_self (pow_ne_zero m h1ps_ne)]
      obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hdiv_pow
      have hβ_eq : β = oneAddSqrtTwo * ζ ^ k := by
        rw [hk, mul_div_cancel₀ _ h1ps_ne]
      rw [hβ_eq, oneAddSqrtTwo_def]
      exact mul_mem (add_mem (one_mem _) hsqrt_mem) (pow_mem (mem_adjoin_simple_self ℚ ζ) k)
    · have hpow_eq : β ^ m = ((1 : ℂ) - (Real.sqrt 2 : ℂ)) ^ m := sub_eq_zero.mp h2
      have hdiv_pow : (β / ((1 : ℂ) - (Real.sqrt 2 : ℂ))) ^ m = 1 := by
        rw [div_pow, hpow_eq, div_self (pow_ne_zero m h1ms_ne)]
      obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hdiv_pow
      have hβ_eq : β = ((1 : ℂ) - (Real.sqrt 2 : ℂ)) * ζ ^ k := by
        rw [hk, mul_div_cancel₀ _ h1ms_ne]
      rw [hβ_eq]
      exact mul_mem (sub_mem (one_mem _) hsqrt_mem) (pow_mem (mem_adjoin_simple_self ℚ ζ) k)
  have hβ_int : IsIntegral ℚ β := by
    refine ⟨p * C p.leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv hp_irr.ne_zero, ?_⟩
    rw [eval₂_mul, eval₂_C, ← aeval_def, hβ_p, zero_mul]
  have hmin_eq : minpoly ℚ β = p * C p.leadingCoeff⁻¹ := by
    symm
    apply minpoly.eq_of_irreducible_of_monic
    · exact (associated_mul_unit_right p _
        (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hp_irr.ne_zero)).isUnit)).irreducible
        hp_irr
    · simp [hβ_p]
    · exact Polynomial.monic_mul_leadingCoeff_inv hp_irr.ne_zero
  have hp_fin : p.natDegree = Module.finrank ℚ (ℚ⟮β⟯ : IntermediateField ℚ ℂ) := by
    rw [IntermediateField.adjoin.finrank hβ_int, hmin_eq,
      Polynomial.natDegree_mul hp_irr.ne_zero
        (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hp_irr.ne_zero))),
      Polynomial.natDegree_C, add_zero]
  have hcyc : IsCyclotomicExtension {m} ℚ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) :=
    isCyclotomicExtension_adjoin_exp hm
  have : FiniteDimensional ℚ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) :=
    IsCyclotomicExtension.finiteDimensional {m} ℚ ℚ⟮ζ⟯
  have hfin_ζ : Module.finrank ℚ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) = m.totient := by
    have hζ_int : IsIntegral ℚ ζ :=
      (show IsIntegral ℤ ζ from ⟨X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm.ne',
        by simp [hζ.pow_eq_one]⟩).tower_top
    have : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
    have : NeZero (m : ℂ) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
    rw [IntermediateField.adjoin.finrank hζ_int,
      ← hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hm),
      Polynomial.natDegree_cyclotomic]
  have hle_fin : Module.finrank ℚ (ℚ⟮β⟯ : IntermediateField ℚ ℂ) ≤
      Module.finrank ℚ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) := by
    change Module.finrank ℚ (ℚ⟮β⟯ : IntermediateField ℚ ℂ).toSubmodule ≤
      Module.finrank ℚ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ).toSubmodule
    exact Submodule.finrank_mono (adjoin_simple_le_iff.mpr hβ_mem)
  omega

private lemma irreducible_quartic_of_root_in_cyclotomic8 {q : ℚ[X]} {x : ℂ}
    (hq_mon : q.Monic) (hq_deg : q.natDegree = 4) (hq_root : aeval x q = 0)
    (hsqrt : (Real.sqrt 2 : ℂ) ∈ (ℚ⟮x⟯ : IntermediateField ℚ ℂ))
    (hI : Complex.I ∈ (ℚ⟮x⟯ : IntermediateField ℚ ℂ)) :
    Irreducible q := by
  have hx_int : IsIntegral ℚ x := ⟨q, hq_mon, by rwa [← aeval_def]⟩
  let w : ℂ := ((1 : ℂ) + Complex.I) / (Real.sqrt 2 : ℂ)
  have hw_prim : IsPrimitiveRoot w 8 := isPrimitiveRoot_one_add_I_div_sqrtTwo
  have hw_mem : w ∈ (ℚ⟮x⟯ : IntermediateField ℚ ℂ) := div_mem (add_mem (one_mem _) hI) hsqrt
  have hw_int : IsIntegral ℚ w :=
    (show IsIntegral ℤ w from ⟨X ^ 8 - 1, Polynomial.monic_X_pow_sub_C 1 (by norm_num),
      by simp [hw_prim.pow_eq_one]⟩).tower_top
  have : NeZero (8 : ℚ) := ⟨by norm_num⟩
  have : NeZero (8 : ℂ) := ⟨by norm_num⟩
  have hfin_w : Module.finrank ℚ (ℚ⟮w⟯ : IntermediateField ℚ ℂ) = 4 := by
    rw [IntermediateField.adjoin.finrank hw_int,
      ← hw_prim.minpoly_eq_cyclotomic_of_irreducible
        (Polynomial.cyclotomic.irreducible_rat (by norm_num)),
      Polynomial.natDegree_cyclotomic]
    decide
  have : FiniteDimensional ℚ (ℚ⟮x⟯ : IntermediateField ℚ ℂ) :=
    IntermediateField.adjoin.finiteDimensional hx_int
  have h4_le : 4 ≤ (minpoly ℚ x).natDegree := by
    rw [← IntermediateField.adjoin.finrank hx_int, ← hfin_w]
    change Module.finrank ℚ (ℚ⟮w⟯ : IntermediateField ℚ ℂ).toSubmodule ≤
      Module.finrank ℚ (ℚ⟮x⟯ : IntermediateField ℚ ℂ).toSubmodule
    exact Submodule.finrank_mono (adjoin_simple_le_iff.mpr hw_mem)
  have hmin_eq : minpoly ℚ x = q :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hx_int) hq_mon
      (minpoly.dvd ℚ x hq_root) (by omega)).symm
  rw [← hmin_eq]
  exact minpoly.irreducible hx_int

/-- Explicit factorization at `m = 8`: `F_8(X) = X ^ 16 - 1154 * X ^ 8 + 1` splits into five
irreducible factors over `ℚ` (rather than four corresponding to the divisors of `8`). -/
theorem oneAddSqrtTwo_relativePowerPoly_eight :
    relativePowerPoly oneAddSqrtTwo 8 = X ^ 16 - 1154 * X ^ 8 + 1 ∧
    (X ^ 16 - 1154 * X ^ 8 + 1 : ℚ[X]) =
      (X ^ 2 - 2 * X - 1) * (X ^ 2 + 2 * X - 1) * (X ^ 4 + 6 * X ^ 2 + 1) *
        (X ^ 4 - 4 * X ^ 3 + 8 * X ^ 2 - 4 * X + 1) *
        (X ^ 4 + 4 * X ^ 3 + 8 * X ^ 2 + 4 * X + 1) ∧
    Irreducible (X ^ 2 - 2 * X - 1 : ℚ[X]) ∧
    Irreducible (X ^ 2 + 2 * X - 1 : ℚ[X]) ∧
    Irreducible (X ^ 4 + 6 * X ^ 2 + 1 : ℚ[X]) ∧
    Irreducible (X ^ 4 - 4 * X ^ 3 + 8 * X ^ 2 - 4 * X + 1 : ℚ[X]) ∧
    Irreducible (X ^ 4 + 4 * X ^ 3 + 8 * X ^ 2 + 4 * X + 1 : ℚ[X]) := by
  have hα_int : IsIntegral ℚ oneAddSqrtTwo :=
    hasUniformDegreeOf_oneAddSqrtTwo.hasUniformDegree.isIntegral
  have hpow8 : oneAddSqrtTwo ^ 8 = 577 + 408 * (Real.sqrt 2 : ℂ) := by
    rw [oneAddSqrtTwo_def]
    have h2 : (1 + (Real.sqrt 2 : ℂ)) ^ 2 = 3 + 2 * (Real.sqrt 2 : ℂ) := by
      linear_combination sqrtTwo_sq
    have h4 : (1 + (Real.sqrt 2 : ℂ)) ^ 4 = 17 + 12 * (Real.sqrt 2 : ℂ) := by
      have : (1 + (Real.sqrt 2 : ℂ)) ^ 4 = ((1 + (Real.sqrt 2 : ℂ)) ^ 2) ^ 2 := by ring
      rw [this, h2]
      linear_combination 4 * sqrtTwo_sq
    have : (1 + (Real.sqrt 2 : ℂ)) ^ 8 = ((1 + (Real.sqrt 2 : ℂ)) ^ 4) ^ 2 := by ring
    rw [this, h4]
    linear_combination 144 * sqrtTwo_sq
  have hmin8 : powerMinpoly oneAddSqrtTwo 8 = X ^ 2 - 1154 * X + 1 := by
    rw [powerMinpoly_def]
    have hmon : (X ^ 2 - 1154 * X + 1 : ℚ[X]).Monic := by
      have hdeg : (-(1154 * X) + 1 : ℚ[X]).degree < (X ^ 2 : ℚ[X]).degree := by compute_degree!
      have hEq : (X ^ 2 - 1154 * X + 1 : ℚ[X]) = X ^ 2 + (-(1154 * X) + 1) := by ring
      rw [hEq]
      exact (monic_X_pow 2).add_of_left hdeg
    have hroot : aeval (oneAddSqrtTwo ^ 8) (X ^ 2 - 1154 * X + 1 : ℚ[X]) = 0 := by
      simp only [hpow8, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, aeval_X]
      linear_combination 166464 * sqrtTwo_sq
    have hdeg_le : (X ^ 2 - 1154 * X + 1 : ℚ[X]).natDegree ≤
        (minpoly ℚ (oneAddSqrtTwo ^ 8)).natDegree := by
      rw [hasUniformDegreeOf_oneAddSqrtTwo.hasUniformDegree.natDegree_minpoly_pow (by norm_num),
        hasUniformDegreeOf_oneAddSqrtTwo.natDegree_minpoly]
      compute_degree!
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (hα_int.pow 8)) hmon (minpoly.dvd ℚ _ hroot) hdeg_le).symm
  have hF8 : relativePowerPoly oneAddSqrtTwo 8 = X ^ 16 - 1154 * X ^ 8 + 1 := by
    rw [relativePowerPoly_def, hmin8]
    simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp, one_comp]
    ring
  have hfac : (X ^ 16 - 1154 * X ^ 8 + 1 : ℚ[X]) =
      (X ^ 2 - 2 * X - 1) * (X ^ 2 + 2 * X - 1) * (X ^ 4 + 6 * X ^ 2 + 1) *
        (X ^ 4 - 4 * X ^ 3 + 8 * X ^ 2 - 4 * X + 1) *
        (X ^ 4 + 4 * X ^ 3 + 8 * X ^ 2 + 4 * X + 1) := by ring
  have hirr1 : Irreducible (X ^ 2 - 2 * X - 1 : ℚ[X]) := by
    rw [← minpoly_oneAddSqrtTwo]
    exact minpoly.irreducible hα_int
  have hirr2 : Irreducible (X ^ 2 + 2 * X - 1 : ℚ[X]) := by
    have hmin_neg : minpoly ℚ (-oneAddSqrtTwo) = X ^ 2 + 2 * X - 1 := by
      have hmon : (X ^ 2 + 2 * X - 1 : ℚ[X]).Monic := by
        have hdeg : (2 * X - 1 : ℚ[X]).degree < (X ^ 2 : ℚ[X]).degree := by compute_degree!
        have hEq : (X ^ 2 + 2 * X - 1 : ℚ[X]) = X ^ 2 + (2 * X - 1) := by ring
        rw [hEq]
        exact (monic_X_pow 2).add_of_left hdeg
      have hroot : aeval (-oneAddSqrtTwo) (X ^ 2 + 2 * X - 1 : ℚ[X]) = 0 := by
        simp only [oneAddSqrtTwo_def, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one,
          aeval_X]
        linear_combination sqrtTwo_sq
      have heq_f : (ℚ⟮-oneAddSqrtTwo⟯ : IntermediateField ℚ ℂ) = ℚ⟮oneAddSqrtTwo⟯ := by
        apply le_antisymm
        · exact adjoin_simple_le_iff.mpr (neg_mem (mem_adjoin_simple_self ℚ oneAddSqrtTwo))
        · rw [adjoin_simple_le_iff]
          simpa using neg_mem (mem_adjoin_simple_self ℚ (-oneAddSqrtTwo))
      have hdeg2 : (minpoly ℚ (-oneAddSqrtTwo)).natDegree = 2 := by
        rw [← IntermediateField.adjoin.finrank hα_int.neg, heq_f,
          IntermediateField.adjoin.finrank hα_int,
          hasUniformDegreeOf_oneAddSqrtTwo.natDegree_minpoly]
      have hdeg_le : (X ^ 2 + 2 * X - 1 : ℚ[X]).natDegree ≤
          (minpoly ℚ (-oneAddSqrtTwo)).natDegree := by
        rw [hdeg2]
        compute_degree!
      exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (minpoly.monic hα_int.neg) hmon (minpoly.dvd ℚ _ hroot) hdeg_le).symm
    rw [← hmin_neg]
    exact minpoly.irreducible hα_int.neg
  have hirr3 : Irreducible (X ^ 4 + 6 * X ^ 2 + 1 : ℚ[X]) := by
    let v : ℂ := oneAddSqrtTwo * Complex.I
    have hv_sq : v ^ 2 = -(3 + 2 * (Real.sqrt 2 : ℂ)) := by
      dsimp only [v]
      rw [mul_pow, Complex.I_sq, oneAddSqrtTwo_def]
      linear_combination -sqrtTwo_sq
    have hsqrt_v : (Real.sqrt 2 : ℂ) ∈ (ℚ⟮v⟯ : IntermediateField ℚ ℂ) := by
      have hEq : (Real.sqrt 2 : ℂ) = (-(v ^ 2) - 3) / 2 := by rw [hv_sq]; ring
      rw [hEq]
      exact div_mem (sub_mem (neg_mem (pow_mem (mem_adjoin_simple_self ℚ v) 2))
        (ofNat_mem ℚ⟮v⟯ 3)) (ofNat_mem ℚ⟮v⟯ 2)
    have hI_v : Complex.I ∈ (ℚ⟮v⟯ : IntermediateField ℚ ℂ) := by
      have hEq : Complex.I = v / oneAddSqrtTwo :=
        (eq_div_iff hasUniformDegreeOf_oneAddSqrtTwo.hasUniformDegree.ne_zero).mpr
          (mul_comm Complex.I oneAddSqrtTwo)
      rw [hEq, oneAddSqrtTwo_def]
      exact div_mem (mem_adjoin_simple_self ℚ v) (add_mem (one_mem _) hsqrt_v)
    refine irreducible_quartic_of_root_in_cyclotomic8 (x := v) ?_ (by compute_degree!) ?_
      hsqrt_v hI_v
    · have hdeg : (6 * X ^ 2 + 1 : ℚ[X]).degree < (X ^ 4 : ℚ[X]).degree := by compute_degree!
      have hEq : (X ^ 4 + 6 * X ^ 2 + 1 : ℚ[X]) = X ^ 4 + (6 * X ^ 2 + 1) := by ring
      rw [hEq]
      exact (monic_X_pow 4).add_of_left hdeg
    · simp only [map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X]
      have h4 : v ^ 4 = (v ^ 2) ^ 2 := by ring
      rw [h4, hv_sq]
      linear_combination 4 * sqrtTwo_sq
  let u : ℂ := oneAddSqrtTwo * (((1 : ℂ) + Complex.I) / (Real.sqrt 2 : ℂ))
  have hs_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h0
    have hsq := sqrtTwo_sq
    rw [h0] at hsq
    norm_num at hsq
  have hu2 : u ^ 2 = (3 + 2 * (Real.sqrt 2 : ℂ)) * Complex.I := by
    dsimp only [u]
    rw [mul_pow, div_pow, sqrtTwo_sq, oneAddSqrtTwo_def]
    have h1 : ((1 : ℂ) + Complex.I) ^ 2 = 2 * Complex.I := by linear_combination Complex.I_sq
    have h2 : (1 + (Real.sqrt 2 : ℂ)) ^ 2 = 3 + 2 * (Real.sqrt 2 : ℂ) := by
      linear_combination sqrtTwo_sq
    rw [h1, h2]
    ring
  have hu4 : u ^ 4 = -(17 + 12 * (Real.sqrt 2 : ℂ)) := by
    have : u ^ 4 = (u ^ 2) ^ 2 := by ring
    rw [this, hu2, mul_pow, Complex.I_sq]
    linear_combination -4 * sqrtTwo_sq
  have hsqrt_u : (Real.sqrt 2 : ℂ) ∈ (ℚ⟮u⟯ : IntermediateField ℚ ℂ) := by
    have hEq : (Real.sqrt 2 : ℂ) = (-(u ^ 4) - 17) / 12 := by rw [hu4]; ring
    rw [hEq]
    exact div_mem (sub_mem (neg_mem (pow_mem (mem_adjoin_simple_self ℚ u) 4))
      (ofNat_mem ℚ⟮u⟯ 17)) (ofNat_mem ℚ⟮u⟯ 12)
  have h3p2s_ne : (3 : ℂ) + 2 * (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h0
    have hreal : (3 : ℝ) + 2 * Real.sqrt 2 = 0 := by
      have := congrArg Complex.re h0
      simpa using this
    have hpos : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    linarith
  have hI_u : Complex.I ∈ (ℚ⟮u⟯ : IntermediateField ℚ ℂ) := by
    have hEq : Complex.I = u ^ 2 / (3 + 2 * (Real.sqrt 2 : ℂ)) :=
      (eq_div_iff h3p2s_ne).mpr (by rw [mul_comm, hu2])
    rw [hEq]
    exact div_mem (pow_mem (mem_adjoin_simple_self ℚ u) 2)
      (add_mem (ofNat_mem ℚ⟮u⟯ 3) (mul_mem (ofNat_mem ℚ⟮u⟯ 2) hsqrt_u))
  have hu_root : u ^ 4 - 4 * u ^ 3 + 8 * u ^ 2 - 4 * u + 1 = 0 := by
    have hsu : (Real.sqrt 2 : ℂ) * u = (1 + (Real.sqrt 2 : ℂ)) * (1 + Complex.I) := by
      dsimp only [u]
      rw [oneAddSqrtTwo_def]
      field_simp [hs_ne]
    have h1 : (Real.sqrt 2 : ℂ) * (u ^ 4 + 8 * u ^ 2 + 1) =
        (-24 - 16 * (Real.sqrt 2 : ℂ)) + (32 + 24 * (Real.sqrt 2 : ℂ)) * Complex.I := by
      rw [hu4, hu2]
      linear_combination (-12 + 16 * Complex.I) * sqrtTwo_sq
    have h2 : (Real.sqrt 2 : ℂ) * (4 * u ^ 3 + 4 * u) =
        (-24 - 16 * (Real.sqrt 2 : ℂ)) + (32 + 24 * (Real.sqrt 2 : ℂ)) * Complex.I := by
      have hfac_u : (Real.sqrt 2 : ℂ) * (4 * u ^ 3 + 4 * u) =
          4 * ((Real.sqrt 2 : ℂ) * u) * (u ^ 2 + 1) := by ring
      rw [hfac_u, hsu, hu2]
      linear_combination
        (4 * (1 + (Real.sqrt 2 : ℂ)) * (3 + 2 * (Real.sqrt 2 : ℂ))) * Complex.I_sq +
          (-8 + 8 * Complex.I) * sqrtTwo_sq
    have hscaled : (Real.sqrt 2 : ℂ) * (u ^ 4 - 4 * u ^ 3 + 8 * u ^ 2 - 4 * u + 1) = 0 := by
      linear_combination h1 - h2
    exact (mul_eq_zero.mp hscaled).resolve_left hs_ne
  have hirr4 : Irreducible (X ^ 4 - 4 * X ^ 3 + 8 * X ^ 2 - 4 * X + 1 : ℚ[X]) := by
    refine irreducible_quartic_of_root_in_cyclotomic8 (x := u) ?_ (by compute_degree!) ?_
      hsqrt_u hI_u
    · have hdeg : (-(4 * X ^ 3) + 8 * X ^ 2 - 4 * X + 1 : ℚ[X]).degree <
          (X ^ 4 : ℚ[X]).degree := by compute_degree!
      have hEq : (X ^ 4 - 4 * X ^ 3 + 8 * X ^ 2 - 4 * X + 1 : ℚ[X]) =
          X ^ 4 + (-(4 * X ^ 3) + 8 * X ^ 2 - 4 * X + 1) := by ring
      rw [hEq]
      exact (monic_X_pow 4).add_of_left hdeg
    · simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, aeval_X]
      exact hu_root
  have hirr5 : Irreducible (X ^ 4 + 4 * X ^ 3 + 8 * X ^ 2 + 4 * X + 1 : ℚ[X]) := by
    have heq_neg : (ℚ⟮-u⟯ : IntermediateField ℚ ℂ) = ℚ⟮u⟯ := by
      apply le_antisymm
      · exact adjoin_simple_le_iff.mpr (neg_mem (mem_adjoin_simple_self ℚ u))
      · rw [adjoin_simple_le_iff]
        simpa using neg_mem (mem_adjoin_simple_self ℚ (-u))
    refine irreducible_quartic_of_root_in_cyclotomic8 (x := -u) ?_ (by compute_degree!) ?_
      (heq_neg ▸ hsqrt_u) (heq_neg ▸ hI_u)
    · have hdeg : (4 * X ^ 3 + 8 * X ^ 2 + 4 * X + 1 : ℚ[X]).degree <
          (X ^ 4 : ℚ[X]).degree := by compute_degree!
      have hEq : (X ^ 4 + 4 * X ^ 3 + 8 * X ^ 2 + 4 * X + 1 : ℚ[X]) =
          X ^ 4 + (4 * X ^ 3 + 8 * X ^ 2 + 4 * X + 1) := by ring
      rw [hEq]
      exact (monic_X_pow 4).add_of_left hdeg
    · simp only [map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X]
      linear_combination hu_root
  exact ⟨hF8, hfac, hirr1, hirr2, hirr3, hirr4, hirr5⟩

end OneAddSqrtTwo

end Papers.arxiv_2111_14389
