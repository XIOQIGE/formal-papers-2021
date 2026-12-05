module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Minimally Intersective
   Polynomials with Arbitrarily Many Quadratic Factors", arXiv:2102.09129,
   https://arxiv.org/abs/2102.09129. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09129.PadicSquareDensity

import Mathlib.Data.Finset.SymmDiff

/-!
# Exact Characterization and Positive Asymptotic Density for Theorem 1

Building on the local congruence and $p$-adic square density machinery in
`LocalSolvability` and `PadicSquareDensity`, this module proves the exact, unweakened positive
asymptotic density statement of Theorem 1 in Bhawesh Mishra, *"Minimally Intersective Polynomials
with Arbitrarily Many Quadratic Factors"* (`arXiv:2102.09129`). Given an admissible prefix
$a_1, \dots, a_{n-1}$ ($n \ge 4$), it removes the zero-density square-free core exception set $E$
of integers $a_n$ whose square-free core matches a subproduct $\prod_{j \in S} a_j$, characterizes
minimal intersectivity of $f_n(X) = \prod_{i=1}^n (X^2 - a_i)$ off $E$ via local $p$-adic square
conditions at a finite set of primes, and proves that the full set of minimally intersective
extensions $a_n$ has strictly positive asymptotic natural density.

## Main declarations

* `theorem_one_positive_asymptotic_density`,
  `theorem_one_exists_prefix_pos_asymptotic_density`: unweakened Theorem 1 on the full set
  $\{a_n \in \mathbb{N} \mid f_n(X) \text{ is minimally intersective}\}$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_09129

open PaperLib

/-! ### Exact Characterization off $E$ and Unweakened Theorem 1 -/

private lemma sqfreeCore_eq_of_isSquare_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hsq : IsSquare (x * y)) : Nat.sqfreeCore x = Nat.sqfreeCore y := by
  rcases hsq with ⟨z, hz⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp [hx, hy] at hz
  have hmul_eq : (Nat.sqfreeRoot x * Nat.sqfreeRoot y) ^ 2 *
      (Nat.sqfreeCore x * Nat.sqfreeCore y) = z * z := by
    calc (Nat.sqfreeRoot x * Nat.sqfreeRoot y) ^ 2 * (Nat.sqfreeCore x * Nat.sqfreeCore y)
      _ = (Nat.sqfreeRoot x ^ 2 * Nat.sqfreeCore x) *
          (Nat.sqfreeRoot y ^ 2 * Nat.sqfreeCore y) := by ring
      _ = x * y := by rw [Nat.sqfreeRoot_sq_mul_sqfreeCore, Nat.sqfreeRoot_sq_mul_sqfreeCore]
      _ = z * z := hz
  have hroot_ne0 : Nat.sqfreeRoot x * Nat.sqfreeRoot y ≠ 0 :=
    mul_ne_zero (Nat.sqfreeRoot_pos (Nat.pos_of_ne_zero hx)).ne'
      (Nat.sqfreeRoot_pos (Nat.pos_of_ne_zero hy)).ne'
  have hcore_ne0 : Nat.sqfreeCore x * Nat.sqfreeCore y ≠ 0 :=
    mul_ne_zero (Nat.sqfreeCore_ne_zero x) (Nat.sqfreeCore_ne_zero y)
  apply Nat.eq_of_factorization_eq (Nat.sqfreeCore_ne_zero x) (Nat.sqfreeCore_ne_zero y)
  intro p
  have hfac := congrArg (fun n : ℕ ↦ n.factorization p) hmul_eq
  simp only [Nat.factorization_mul (pow_ne_zero 2 hroot_ne0) hcore_ne0,
    Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Nat.factorization_mul (Nat.sqfreeCore_ne_zero x) (Nat.sqfreeCore_ne_zero y),
    Nat.factorization_mul hz0 hz0, Finsupp.coe_add, Pi.add_apply] at hfac
  have hx1 := (Nat.squarefree_sqfreeCore x).natFactorization_le_one p
  have hy1 := (Nat.squarefree_sqfreeCore y).natFactorization_le_one p
  omega

private lemma not_isIntersective_erase_of_not_mem_E {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ}
    {a : ℕ → ℕ} (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) {aₙ : ℕ}
    (haₙ0 : aₙ ≠ 0)
    (haₙE : Nat.sqfreeCore aₙ ∉
      (Finset.Icc 1 (n - 1)).powerset.image (fun S ↦ Nat.sqfreeCore (∏ j ∈ S, a j)))
    {r : ℕ} (hr : r ∈ Finset.Icc 1 (n - 1)) (hcase : Even n ∨ r ≠ n - 2) :
    ¬ (∏ i ∈ (Finset.Icc 1 n).erase r,
        (Polynomial.X ^ 2 - Polynomial.C ((Function.update a n aₙ i : ℕ) : ℤ))).IsIntersective := by
  have hn : 4 ≤ n := hpre.1
  have hr_b := Finset.mem_Icc.mp hr
  have hr_Icc : r ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hr_b.1, by omega⟩
  let a' : ℕ → ℕ := Function.update a n aₙ
  let s : Finset ℕ := (Finset.Icc 1 n).erase r
  have hs_ne : s.Nonempty := by
    refine Finset.card_pos.mp ?_
    dsimp only [s]
    rw [Finset.card_erase_of_mem hr_Icc, Nat.card_Icc]
    omega
  have ha'_ne0 : ∀ i ∈ s, (a' i : ℤ) ≠ 0 := by
    intro i hi
    have hi_b := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)
    dsimp only [a']
    rcases eq_or_ne i n with rfl | hin
    · rw [Function.update_self]
      exact Nat.cast_ne_zero.mpr haₙ0
    · rw [Function.update_of_ne hin]
      have h2 := hpre.two_le_of_mem_Icc (Finset.mem_Icc.mpr ⟨hi_b.1, by omega⟩)
      omega
  refine not_isIntersective_prod_X_sq_sub_of_no_odd_square s hs_ne (fun i ↦ (a' i : ℤ))
    ha'_ne0 ?_
  intro T hTs hTodd hTsq_int
  have hT_ne : T.Nonempty := Finset.card_pos.mp hTodd.pos
  have hT_sq : IsSquare (∏ j ∈ T, a' j) := by
    rcases hTsq_int with ⟨z, hz⟩
    refine ⟨z.natAbs, ?_⟩
    have habs := congrArg Int.natAbs hz
    rw [Int.natAbs_mul] at habs
    have hprod_abs : (∏ j ∈ T, (a' j : ℤ)).natAbs = ∏ j ∈ T, a' j := by
      rw [← Nat.cast_prod, Int.natAbs_natCast]
    rwa [hprod_abs] at habs
  have hT_Icc : T ⊆ Finset.Icc 1 n := hTs.trans (Finset.erase_subset r _)
  by_cases hnT : n ∈ T
  · let S : Finset ℕ := T.erase n
    have hS_sub : S ⊆ Finset.Icc 1 (n - 1) := by
      intro j hj
      have hj_ne := (Finset.mem_erase.mp hj).1
      have hj_b := Finset.mem_Icc.mp (hT_Icc (Finset.mem_of_mem_erase hj))
      exact Finset.mem_Icc.mpr ⟨hj_b.1, by omega⟩
    have hprod_split : (∏ j ∈ T, a' j) = aₙ * ∏ j ∈ S, a j := by
      dsimp only [S]
      rw [← Finset.mul_prod_erase T a' hnT]
      congr 1
      · simp [a']
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        exact Function.update_of_ne (Finset.mem_erase.mp hj).1 aₙ a
    have hP_ne0 : (∏ j ∈ S, a j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
      (hpre.squarefree_of_mem_Icc (hS_sub hj)).ne_zero
    rw [hprod_split] at hT_sq
    have hcore_eq : Nat.sqfreeCore aₙ = Nat.sqfreeCore (∏ j ∈ S, a j) :=
      sqfreeCore_eq_of_isSquare_mul haₙ0 hP_ne0 hT_sq
    exact haₙE (Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr hS_sub, hcore_eq.symm⟩)
  · have hprod_a : (∏ j ∈ T, a' j) = ∏ j ∈ T, a j := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      exact Function.update_of_ne (ne_of_mem_of_not_mem hj hnT) aₙ a
    rw [hprod_a] at hT_sq
    have hT_pred : T ⊆ Finset.Icc 1 (n - 1) := by
      intro j hj
      have hj_b := Finset.mem_Icc.mp (hT_Icc hj)
      have hjn : j ≠ n := ne_of_mem_of_not_mem hj hnT
      exact Finset.mem_Icc.mpr ⟨hj_b.1, by omega⟩
    by_cases hn1_T : n - 1 ∈ T
    · have hr_ne_n1 : r ≠ n - 1 := fun h ↦
        (Finset.mem_erase.mp (hTs hn1_T)).1 h.symm
      let T' : Finset ℕ := T.erase (n - 1)
      have hT'_sub : T' ⊆ Finset.Icc 1 (n - 2) := by
        intro j hj
        have hj_ne := (Finset.mem_erase.mp hj).1
        have hj_b := Finset.mem_Icc.mp (hT_pred (Finset.mem_of_mem_erase hj))
        exact Finset.mem_Icc.mpr ⟨hj_b.1, by omega⟩
      let U : Finset ℕ := if Even n then Finset.Icc 1 (n - 2) else Finset.Icc 1 (n - 3)
      have hU_sub : U ⊆ Finset.Icc 1 (n - 2) := by
        dsimp only [U]
        split_ifs
        · exact Finset.Subset.refl _
        · exact Finset.Icc_subset_Icc_right (by omega)
      have hrU : r ∈ U := by
        dsimp only [U]
        split_ifs with hev
        · exact Finset.mem_Icc.mpr ⟨hr_b.1, by omega⟩
        · have hr_ne_n2 : r ≠ n - 2 := hcase.resolve_left hev
          exact Finset.mem_Icc.mpr ⟨hr_b.1, by omega⟩
      have hr_not_T' : r ∉ T' := fun hr' ↦
        (Finset.mem_erase.mp (hTs (Finset.mem_of_mem_erase hr'))).1 rfl
      have hall := (prod_isSquare_iff_forall_eq_sqfreeCore T a
        (fun i hi ↦ hpre.squarefree_of_mem_Icc (hT_pred hi))).mp hT_sq
      have hU_eq : a (n - 1) = Nat.sqfreeCore (∏ j ∈ U, a j) := by
        have hpen := hpre.2.2.2.2.2
        dsimp only [U]
        split_ifs at hpen ⊢ <;> exact hpen
      have hcore_eq : Nat.sqfreeCore (∏ j ∈ T', a j) = Nat.sqfreeCore (∏ j ∈ U, a j) :=
        (hall (n - 1) hn1_T).symm.trans hU_eq
      have hsymm_sq : IsSquare (∏ j ∈ symmDiff T' U, a j) := by
        refine isSquare_symmDiff_prod_of_sqfreeCore_eq (fun j hj ↦ ?_) hcore_eq
        have hj_Icc : j ∈ Finset.Icc 1 (n - 1) := by
          rcases Finset.mem_union.mp hj with hjT | hjU
          · exact Finset.Icc_subset_Icc_right (by omega) (hT'_sub hjT)
          · exact Finset.Icc_subset_Icc_right (by omega) (hU_sub hjU)
        exact Nat.pos_of_ne_zero (hpre.squarefree_of_mem_Icc hj_Icc).ne_zero
      have hsymm_sub : symmDiff T' U ⊆ Finset.Icc 1 (n - 2) := by
        intro j hj
        rcases Finset.mem_symmDiff.mp hj with ⟨hjT, _⟩ | ⟨hjU, _⟩
        · exact hT'_sub hjT
        · exact hU_sub hjU
      have hsymm_ne : (symmDiff T' U).Nonempty :=
        ⟨r, Finset.mem_symmDiff.mpr (Or.inr ⟨hrU, hr_not_T'⟩)⟩
      exact hpre.not_isSquare_subprod hsymm_sub hsymm_ne hsymm_sq
    · have hT_sub2 : T ⊆ Finset.Icc 1 (n - 2) := by
        intro j hj
        have hj_b := Finset.mem_Icc.mp (hT_pred hj)
        have hj_ne : j ≠ n - 1 := fun h ↦ hn1_T (h ▸ hj)
        exact Finset.mem_Icc.mpr ⟨hj_b.1, by omega⟩
      exact hpre.not_isSquare_subprod hT_sub2 hT_ne hT_sq

private lemma modSolvableAt_prefix_of_not_mem_Qall {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ}
    {a : ℕ → ℕ} (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a)
    {p : ℕ} (hp : p.Prime)
    (hpQ : p ∉ insert 2 (∏ i ∈ Finset.Icc 1 (n - 1), a i).primeFactors) :
    ModSolvableAt (quadFactorNatPoly (n - 1) a) p ∧
      (¬ Even n →
        ModSolvableAt (∏ i ∈ (Finset.Icc 1 (n - 1)).erase (n - 2),
          (Polynomial.X ^ 2 - Polynomial.C (a i : ℤ))) p) := by
  have hn : 4 ≤ n := hpre.1
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := fun h ↦ hpQ (by rw [h]; exact Finset.mem_insert_self 2 _)
  have hP0 : (∏ i ∈ Finset.Icc 1 (n - 1), a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hpre.squarefree_of_mem_Icc hi).ne_zero
  have hp_ndvd : ∀ j ∈ Finset.Icc 1 (n - 1), ¬ p ∣ a j := by
    intro j hj hpd
    apply hpQ
    refine Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hp, ?_, hP0⟩)
    exact dvd_trans hpd (Finset.dvd_prod_of_mem a hj)
  let T : Finset ℕ := oddIndexSubset n
  have hT_sub : T ⊆ Finset.Icc 1 (n - 1) := oddIndexSubset_subset_Icc_pred hn
  have hT_odd : Odd T.card := odd_card_oddIndexSubset hn
  obtain ⟨r, hr⟩ := hpre.isSquare_prod_oddIndexSubset_nat
  have hT_ndvd : ∀ j ∈ T, ¬ ((p : ℤ) ∣ (a j : ℤ)) := fun j hj hdvd ↦
    hp_ndvd j (hT_sub hj) (Int.natCast_dvd.mp hdvd)
  have hex_leg1 : ∃ j ∈ T, @legendreSym p ⟨hp⟩ (a j : ℤ) = 1 := by
    by_contra hno
    push Not at hno
    have hT_neg1 : ∀ j ∈ T, legendreSym p (a j : ℤ) = -1 := by
      intro j hj
      have ha0 : ((a j : ℤ) : ZMod p) ≠ 0 := by
        rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hT_ndvd j hj
      rcases legendreSym.eq_one_or_neg_one p ha0 with h1 | hm1
      · exact (hno j hj h1).elim
      · exact hm1
    have hprod_leg : legendreSym p (∏ j ∈ T, (a j : ℤ)) = -1 := by
      have hhom : legendreSym p (∏ j ∈ T, (a j : ℤ)) = ∏ j ∈ T, legendreSym p (a j : ℤ) :=
        map_prod (legendreSym.hom p) (fun j ↦ (a j : ℤ)) T
      rw [hhom, Finset.prod_congr rfl hT_neg1, Finset.prod_const, hT_odd.neg_one_pow]
    have hprod_sq : legendreSym p (∏ j ∈ T, (a j : ℤ)) = (legendreSym p (r : ℤ)) ^ 2 := by
      have hcast : (∏ j ∈ T, (a j : ℤ)) = (r : ℤ) * (r : ℤ) := by
        exact_mod_cast hr
      rw [hcast, legendreSym.mul, sq]
    rw [hprod_sq] at hprod_leg
    nlinarith [sq_nonneg (legendreSym p (r : ℤ))]
  obtain ⟨j, hjT, hj_leg⟩ := hex_leg1
  have hmod_j : ModSolvableAt (Polynomial.X ^ 2 - Polynomial.C (a j : ℤ)) p := by
    intro k hk
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    exact exists_dvd_sq_sub_prime_pow_of_legendreSym_eq_one hp2 hk hj_leg
  refine ⟨?_, fun hev ↦ ?_⟩
  · rw [quadFactorNatPoly_def, quadFactorPoly_def]
    exact modSolvableAt_of_dvd (Finset.dvd_prod_of_mem _ (hT_sub hjT)) hmod_j
  · have hj_erase : j ∈ (Finset.Icc 1 (n - 1)).erase (n - 2) := by
      rw [Finset.mem_erase]
      refine ⟨?_, hT_sub hjT⟩
      have hj_odd := hjT
      dsimp only [T] at hj_odd
      rw [oddIndexSubset_def] at hj_odd
      rw [ite_eq_right_iff.mpr (fun h ↦ (hev h).elim)] at hj_odd
      simp only [Finset.mem_insert, Finset.mem_Icc] at hj_odd
      omega
    exact modSolvableAt_of_dvd (Finset.dvd_prod_of_mem _ hj_erase) hmod_j

private lemma p₁_mem_Pavoid_of_not_even {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) (hev : ¬ Even n) :
    p₁ ∈ insert 2 (∏ i ∈ Finset.Icc 1 (n - 1), a i).primeFactors ∧
      ModSolvableAt (quadFactorNatPoly (n - 1) a) p₁ ∧
      ¬ ModSolvableAt (∏ i ∈ (Finset.Icc 1 (n - 1)).erase (n - 2),
        (Polynomial.X ^ 2 - Polynomial.C (a i : ℤ))) p₁ := by
  have hn : 4 ≤ n := hpre.1
  obtain ⟨hp₁, hp₁2, _, _, _, _, hb₁_leg, _, _, _, _⟩ := hpre.2.1
  have : Fact p₁.Prime := ⟨hp₁⟩
  have hP0 : (∏ i ∈ Finset.Icc 1 (n - 1), a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hpre.squarefree_of_mem_Icc hi).ne_zero
  have hp₁_Q : p₁ ∈ insert 2 (∏ i ∈ Finset.Icc 1 (n - 1), a i).primeFactors := by
    refine Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hp₁, ?_, hP0⟩)
    exact dvd_trans hpre.p₁_dvd_one
      (Finset.dvd_prod_of_mem a (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hmod_g : ModSolvableAt (quadFactorNatPoly (n - 1) a) p₁ := by
    have hleg := hpre.legendreSym_p₁_penult_sub_one_of_not_even hev
    have hmod_n2 : ModSolvableAt (Polynomial.X ^ 2 - Polynomial.C (a (n - 2) : ℤ)) p₁ := by
      intro k hk
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      exact exists_dvd_sq_sub_prime_pow_of_legendreSym_eq_one hp₁2 hk hleg
    rw [quadFactorNatPoly_def, quadFactorPoly_def]
    exact modSolvableAt_of_dvd
      (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hmod_n2
  have hnot_h : ¬ ModSolvableAt (∏ i ∈ (Finset.Icc 1 (n - 1)).erase (n - 2),
      (Polynomial.X ^ 2 - Polynomial.C (a i : ℤ))) p₁ := by
    let s : Finset ℕ := (Finset.Icc 1 (n - 1)).erase (n - 2)
    have hs_ne : s.Nonempty :=
      ⟨1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
    intro hmod
    obtain ⟨x, hx⟩ := hmod (2 * s.card) (by have := hs_ne.card_pos; omega)
    rw [Polynomial.eval_prod] at hx
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      at hx
    have hnot2 : ∀ i ∈ s, ∀ y : ℤ, ¬ (((p₁ ^ 2 : ℕ) : ℤ) ∣ y ^ 2 - (a i : ℤ)) := by
      intro i hi y
      refine not_dvd_sq_sub_sq_of_legendreSym_ne_one
        (squarefree_natCast_of_squarefree (hpre.squarefree_of_mem_Icc (Finset.mem_of_mem_erase hi)))
        ?_ y
      have hi_ne := (Finset.mem_erase.mp hi).1
      have hi_b := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)
      rcases eq_or_lt_of_le hi_b.1 with hi1 | hi2
      · rw [← hi1, legendreSym_eq_zero_of_dvd hp₁ hpre.p₁_dvd_one]
        norm_num
      · rcases lt_or_eq_of_le hi_b.2 with hi_lt_pen | hi_eq_pen
        · have hdvd : (p₁ : ℤ) ∣ (a i : ℤ) - b₁ :=
            (hpre.2.2.2.1 i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.1
          rw [legendreSym_congr_dvd_sub hp₁ hdvd]
          exact hb₁_leg hp₁
        · rw [hi_eq_pen, legendreSym_eq_zero_of_dvd hp₁ hpre.p₁_dvd_penult]
          norm_num
    exact not_dvd_prod_sq_sub_pow s hs_ne hp₁ (fun i ↦ (a i : ℤ)) hnot2 x hx
  exact ⟨hp₁_Q, hmod_g, hnot_h⟩

/-- **Theorem 1 (positive asymptotic density)**: given any admissible prefix $a_1, \dots, a_{n-1}$,
the set of natural numbers $a_n$ for which $f_n(X) = \prod_{i=1}^n (X^2 - a_i)$ is minimally
intersective has strictly positive asymptotic natural density. -/
theorem theorem_one_positive_asymptotic_density {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) :
    ∃ δ > 0, ProbabilityTheory.HasAsymptoticDensity
      {aₙ : ℕ | (quadFactorNatPoly n (Function.update a n aₙ)).IsMinimallyIntersective} δ := by
  classical
  have hn : 4 ≤ n := hpre.1
  let F : Finset ℕ :=
    (Finset.Icc 1 (n - 1)).powerset.image (fun S ↦ Nat.sqfreeCore (∏ j ∈ S, a j))
  let E : Set ℕ := {m : ℕ | m = 0 ∨ Nat.sqfreeCore m ∈ F}
  have hP0 : (∏ i ∈ Finset.Icc 1 (n - 1), a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hpre.squarefree_of_mem_Icc hi).ne_zero
  let Q_all : Finset ℕ := insert 2 (∏ i ∈ Finset.Icc 1 (n - 1), a i).primeFactors
  have hQ_prime : ∀ p ∈ Q_all, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors hp'
  let g : Polynomial ℤ := quadFactorNatPoly (n - 1) a
  let h : Polynomial ℤ :=
    ∏ i ∈ (Finset.Icc 1 (n - 1)).erase (n - 2), (Polynomial.X ^ 2 - Polynomial.C (a i : ℤ))
  have hg_eq : g = (Polynomial.X ^ 2 - Polynomial.C (a (n - 2) : ℤ)) * h := by
    dsimp only [g, h]
    rw [quadFactorNatPoly_def, quadFactorPoly_def]
    exact (Finset.mul_prod_erase (Finset.Icc 1 (n - 1))
      (fun i ↦ Polynomial.X ^ 2 - Polynomial.C (a i : ℤ))
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).symm
  have hh_dvd_g : h ∣ g := ⟨_, by rw [hg_eq, mul_comm]⟩
  let P_need : Finset ℕ := Q_all.filter (fun p ↦ ¬ ModSolvableAt g p)
  let P_avoid : Finset ℕ := Q_all.filter (fun p ↦ ModSolvableAt g p ∧ ¬ ModSolvableAt h p)
  have hP_need_prime : ∀ p ∈ P_need, p.Prime := fun p hp ↦
    hQ_prime p (Finset.mem_of_mem_filter p hp)
  have hP_avoid_prime : ∀ p ∈ P_avoid, p.Prime := fun p hp ↦
    hQ_prime p (Finset.mem_of_mem_filter p hp)
  have hdisj_P : Disjoint P_need P_avoid := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    exact hp1.2 hp2.2.1
  have hfn_eq : ∀ aₙ : ℕ,
      quadFactorNatPoly n (Function.update a n aₙ) =
        g * (Polynomial.X ^ 2 - Polynomial.C (aₙ : ℤ)) := by
    intro aₙ
    have herase : (Finset.Icc 1 n).erase n = Finset.Icc 1 (n - 1) := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    rw [quadFactorNatPoly_def, quadFactorPoly_def,
      ← Finset.mul_prod_erase (Finset.Icc 1 n) _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩),
      Function.update_self, herase, mul_comm]
    congr 1
    dsimp only [g]
    rw [quadFactorNatPoly_def, quadFactorPoly_def]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_le := (Finset.mem_Icc.mp hi).2
    rw [Function.update_of_ne (by omega)]
  have hhn_eq : ∀ aₙ : ℕ,
      (∏ i ∈ (Finset.Icc 1 n).erase (n - 2),
          (Polynomial.X ^ 2 - Polynomial.C ((Function.update a n aₙ i : ℕ) : ℤ))) =
        h * (Polynomial.X ^ 2 - Polynomial.C (aₙ : ℤ)) := by
    intro aₙ
    have hn_mem : n ∈ (Finset.Icc 1 n).erase (n - 2) :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
    have herase : ((Finset.Icc 1 n).erase (n - 2)).erase n =
        (Finset.Icc 1 (n - 1)).erase (n - 2) := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    rw [← Finset.mul_prod_erase _ _ hn_mem, Function.update_self, herase, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_le := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)).2
    rw [Function.update_of_ne (by omega)]
  have hfn_int_iff : ∀ aₙ : ℕ,
      (quadFactorNatPoly n (Function.update a n aₙ)).IsIntersective ↔
        ∀ p ∈ P_need, IsPadicSquare p aₙ := by
    intro aₙ
    have hdeg : 1 ≤ (quadFactorNatPoly n (Function.update a n aₙ)).natDegree := by
      rw [quadFactorNatPoly_def, quadFactorPoly_def,
        Polynomial.natDegree_prod_of_monic
          (h := fun i _ ↦ Polynomial.monic_X_pow_sub_C _ two_ne_zero)]
      simp only [Polynomial.natDegree_X_pow_sub_C, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      omega
    rw [Polynomial.isIntersective_iff_isEverywhereModSolvable hdeg,
      Polynomial.isEverywhereModSolvable_iff_forall_prime_pow]
    have hmod_iff : (∀ p k : ℕ, p.Prime → 1 ≤ k →
        ∃ x : ℤ, ((p ^ k : ℕ) : ℤ) ∣
          (quadFactorNatPoly n (Function.update a n aₙ)).eval x) ↔
        ∀ p : ℕ, p.Prime → ModSolvableAt (quadFactorNatPoly n (Function.update a n aₙ)) p :=
      ⟨fun H p hp k hk ↦ H p k hp hk, fun H p k hp hk ↦ H p hp k hk⟩
    rw [hmod_iff]
    constructor
    · intro hall p hp
      have hpQ : p ∈ Q_all := Finset.mem_of_mem_filter p hp
      have hnot_g : ¬ ModSolvableAt g p := (Finset.mem_filter.mp hp).2
      have hmod_fg := hall p (hQ_prime p hpQ)
      rw [hfn_eq aₙ, modSolvableAt_mul_iff (hQ_prime p hpQ)] at hmod_fg
      exact hmod_fg.resolve_left hnot_g
    · intro hneed p hp
      rw [hfn_eq aₙ, modSolvableAt_mul_iff hp]
      by_cases hpQ : p ∈ Q_all
      · by_cases hg_p : ModSolvableAt g p
        · exact Or.inl hg_p
        · exact Or.inr (hneed p (Finset.mem_filter.mpr ⟨hpQ, hg_p⟩))
      · exact Or.inl (modSolvableAt_prefix_of_not_mem_Qall hpre hp hpQ).1
  have hhn_int_iff : ¬ Even n → ∀ aₙ : ℕ,
      (∏ i ∈ (Finset.Icc 1 n).erase (n - 2),
          (Polynomial.X ^ 2 - Polynomial.C ((Function.update a n aₙ i : ℕ) : ℤ))).IsIntersective ↔
        (∀ p ∈ P_need, IsPadicSquare p aₙ) ∧ (∀ p ∈ P_avoid, IsPadicSquare p aₙ) := by
    intro hev aₙ
    have hdeg : 1 ≤ (∏ i ∈ (Finset.Icc 1 n).erase (n - 2),
        (Polynomial.X ^ 2 - Polynomial.C ((Function.update a n aₙ i : ℕ) : ℤ))).natDegree := by
      rw [Polynomial.natDegree_prod_of_monic
        (h := fun i _ ↦ Polynomial.monic_X_pow_sub_C _ two_ne_zero)]
      simp only [Polynomial.natDegree_X_pow_sub_C, Finset.sum_const, smul_eq_mul]
      rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Nat.card_Icc]
      omega
    rw [Polynomial.isIntersective_iff_isEverywhereModSolvable hdeg,
      Polynomial.isEverywhereModSolvable_iff_forall_prime_pow]
    have hmod_iff : (∀ p k : ℕ, p.Prime → 1 ≤ k →
        ∃ x : ℤ, ((p ^ k : ℕ) : ℤ) ∣
          (∏ i ∈ (Finset.Icc 1 n).erase (n - 2),
            (Polynomial.X ^ 2 - Polynomial.C ((Function.update a n aₙ i : ℕ) : ℤ))).eval x) ↔
        ∀ p : ℕ, p.Prime →
          ModSolvableAt (∏ i ∈ (Finset.Icc 1 n).erase (n - 2),
            (Polynomial.X ^ 2 - Polynomial.C ((Function.update a n aₙ i : ℕ) : ℤ))) p :=
      ⟨fun H p hp k hk ↦ H p k hp hk, fun H p k hp hk ↦ H p hp k hk⟩
    rw [hmod_iff]
    constructor
    · intro hall
      refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
      · have hpQ : p ∈ Q_all := Finset.mem_of_mem_filter p hp
        have hnot_g : ¬ ModSolvableAt g p := (Finset.mem_filter.mp hp).2
        have hnot_h : ¬ ModSolvableAt h p := fun hh ↦ hnot_g (modSolvableAt_of_dvd hh_dvd_g hh)
        have hmod_fh := hall p (hQ_prime p hpQ)
        rw [hhn_eq aₙ, modSolvableAt_mul_iff (hQ_prime p hpQ)] at hmod_fh
        exact hmod_fh.resolve_left hnot_h
      · have hpQ : p ∈ Q_all := Finset.mem_of_mem_filter p hp
        have hnot_h : ¬ ModSolvableAt h p := (Finset.mem_filter.mp hp).2.2
        have hmod_fh := hall p (hQ_prime p hpQ)
        rw [hhn_eq aₙ, modSolvableAt_mul_iff (hQ_prime p hpQ)] at hmod_fh
        exact hmod_fh.resolve_left hnot_h
    · rintro ⟨hneed, havoid⟩ p hp
      rw [hhn_eq aₙ, modSolvableAt_mul_iff hp]
      by_cases hpQ : p ∈ Q_all
      · by_cases hh_p : ModSolvableAt h p
        · exact Or.inl hh_p
        · by_cases hg_p : ModSolvableAt g p
          · exact Or.inr (havoid p (Finset.mem_filter.mpr ⟨hpQ, hg_p, hh_p⟩))
          · exact Or.inr (hneed p (Finset.mem_filter.mpr ⟨hpQ, hg_p⟩))
      · exact Or.inl ((modSolvableAt_prefix_of_not_mem_Qall hpre hp hpQ).2 hev)
  have hchar_off_E : ∀ aₙ ∉ E,
      (quadFactorNatPoly n (Function.update a n aₙ)).IsMinimallyIntersective ↔
        if Even n then (∀ p ∈ P_need, IsPadicSquare p aₙ)
        else (∀ p ∈ P_need, IsPadicSquare p aₙ) ∧ ∃ p ∈ P_avoid, ¬ IsPadicSquare p aₙ := by
    intro aₙ haₙ
    simp only [E, Set.mem_ofPred_eq, not_or] at haₙ
    obtain ⟨haₙ0, haₙF⟩ := haₙ
    let a' : ℕ → ℕ := Function.update a n aₙ
    let s : Finset ℕ := Finset.Icc 1 n
    let G : ℕ → Polynomial ℤ := fun i ↦ Polynomial.X ^ 2 - Polynomial.C (a' i : ℤ)
    have hmonic : ∀ i ∈ s, (G i).Monic := fun i _ ↦ Polynomial.monic_X_pow_sub_C _ two_ne_zero
    have hprim : (∏ i ∈ s, G i).IsPrimitive :=
      (Polynomial.monic_prod_of_monic s G hmonic).isPrimitive
    have hno_rat_i : ∀ i ∈ s, ¬ (G i).HasRationalRoot := by
      intro i hi
      dsimp only [G]
      rw [Polynomial.hasRationalRoot_X_sq_sub_iff]
      rintro ⟨z, hz⟩
      have hsq_nat : IsSquare (a' i) := by
        refine ⟨z.natAbs, ?_⟩
        have habs := congrArg Int.natAbs hz
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at habs
      have hi_b := Finset.mem_Icc.mp hi
      rcases eq_or_ne i n with rfl | hin
      · simp only [a', Function.update_self] at hsq_nat
        rcases hsq_nat with ⟨r, hr⟩
        have hr0 : r ≠ 0 := by rintro rfl; simp [haₙ0] at hr
        have hcore1 : Nat.sqfreeCore aₙ = 1 := by
          rw [hr, ← sq, ← mul_one (r ^ 2)]
          exact Nat.sqfreeCore_sq_mul_of_squarefree squarefree_one (Nat.pos_of_ne_zero hr0)
        exact haₙF (Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _),
          by simp [hcore1]⟩)
      · have hi_pred : i ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hi_b.1, by omega⟩
        simp only [a', Function.update_of_ne hin] at hsq_nat
        rcases hsq_nat with ⟨r, hr⟩
        have hr1 : r = 1 :=
          Nat.isUnit_iff.mp (hpre.squarefree_of_mem_Icc hi_pred r (dvd_of_eq hr.symm))
        have h2 := hpre.two_le_of_mem_Icc hi_pred
        rw [hr, hr1, mul_one] at h2
        omega
    have hirr : ∀ i ∈ s, Irreducible ((G i).map (Int.castRingHom ℚ)) := by
      intro i hi
      have hdeg2 : (G i).natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (a := (a' i : ℤ))
      exact Polynomial.irreducible_map_rat_of_natDegree_le_three_of_not_hasRationalRoot
        (by omega) (by omega) (hno_rat_i i hi)
    change (∏ i ∈ s, G i).IsMinimallyIntersective ↔ _
    rw [Polynomial.isMinimallyIntersective_prod_iff s G hprim hirr]
    change ((quadFactorNatPoly n a').IsIntersective ∧
        ¬ (∏ i ∈ s, G i).HasRationalRoot ∧
        ∀ r ∈ s, ¬ (∏ i ∈ s.erase r, G i).IsIntersective) ↔ _
    split_ifs with hev
    · constructor
      · rintro ⟨hint, _, _⟩
        exact (hfn_int_iff aₙ).mp hint
      · intro hneed
        refine ⟨(hfn_int_iff aₙ).mpr hneed, not_hasRationalRoot_prod_X_sq_sub hno_rat_i,
          fun r hr ↦ ?_⟩
        have hr_b := Finset.mem_Icc.mp hr
        by_cases hrn : r = n
        · subst r
          have herase : s.erase n = Finset.Icc 1 (n - 1) := by
            ext i
            simp only [s, Finset.mem_erase, Finset.mem_Icc]
            omega
          have hprod_eq : (∏ i ∈ s.erase n, G i) = g := by
            rw [herase]
            dsimp only [g]
            rw [quadFactorNatPoly_def, quadFactorPoly_def]
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hi_le := (Finset.mem_Icc.mp hi).2
            simp [G, a', Function.update_of_ne (show i ≠ n by omega)]
          rw [hprod_eq]
          exact hpre.not_isIntersective_prefix
        · exact not_isIntersective_erase_of_not_mem_E hpre haₙ0 haₙF
            (Finset.mem_Icc.mpr ⟨hr_b.1, by omega⟩) (Or.inl hev)
    · constructor
      · rintro ⟨hint, _, herase_all⟩
        have hneed := (hfn_int_iff aₙ).mp hint
        refine ⟨hneed, ?_⟩
        have hnot_h := herase_all (n - 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [hhn_int_iff hev aₙ, not_and_or] at hnot_h
        rcases hnot_h with h1 | h2
        · exact (h1 hneed).elim
        · simpa using h2
      · rintro ⟨hneed, p, hp_av, hp_nsq⟩
        refine ⟨(hfn_int_iff aₙ).mpr hneed, not_hasRationalRoot_prod_X_sq_sub hno_rat_i,
          fun r hr ↦ ?_⟩
        have hr_b := Finset.mem_Icc.mp hr
        by_cases hrn : r = n
        · subst r
          have herase : s.erase n = Finset.Icc 1 (n - 1) := by
            ext i
            simp only [s, Finset.mem_erase, Finset.mem_Icc]
            omega
          have hprod_eq : (∏ i ∈ s.erase n, G i) = g := by
            rw [herase]
            dsimp only [g]
            rw [quadFactorNatPoly_def, quadFactorPoly_def]
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hi_le := (Finset.mem_Icc.mp hi).2
            simp [G, a', Function.update_of_ne (show i ≠ n by omega)]
          rw [hprod_eq]
          exact hpre.not_isIntersective_prefix
        · by_cases hrn2 : r = n - 2
          · subst hrn2
            rw [hhn_int_iff hev aₙ, not_and_or]
            right
            push Not
            exact ⟨p, hp_av, hp_nsq⟩
          · exact not_isIntersective_erase_of_not_mem_E hpre haₙ0 haₙF
              (Finset.mem_Icc.mpr ⟨hr_b.1, by omega⟩) (Or.inr hrn2)
  let S_full : Set ℕ :=
    {aₙ : ℕ | (quadFactorNatPoly n (Function.update a n aₙ)).IsMinimallyIntersective}
  let A_need : Set ℕ := {m : ℕ | ∀ p ∈ P_need, IsPadicSquare p m}
  let A_all : Set ℕ := {m : ℕ | ∀ p ∈ P_need ∪ P_avoid, IsPadicSquare p m}
  have hdens_need :
      ProbabilityTheory.HasAsymptoticDensity A_need (∏ p ∈ P_need, padicSquareDensity p) :=
    hasAsymptoticDensity_forall_isPadicSquare hP_need_prime
  have hneed_pos : 0 < ∏ p ∈ P_need, padicSquareDensity p :=
    Finset.prod_pos fun p hp ↦ padicSquareDensity_pos (hP_need_prime p hp)
  have hE_zero : ProbabilityTheory.HasAsymptoticDensity E 0 :=
    hasAsymptoticDensity_zero_or_sqfreeCore_mem_zero F
  by_cases hev : Even n
  · refine ⟨∏ p ∈ P_need, padicSquareDensity p, hneed_pos, ?_⟩
    have hdiff1 : A_need \ S_full ⊆ E := by
      intro aₙ ⟨ha1, ha2⟩
      by_contra haE
      have hiff := hchar_off_E aₙ haE
      simp only [hev, ↓reduceIte] at hiff
      exact ha2 (hiff.mpr ha1)
    have hdiff2 : S_full \ A_need ⊆ E := by
      intro aₙ ⟨ha1, ha2⟩
      by_contra haE
      have hiff := hchar_off_E aₙ haE
      simp only [hev, ↓reduceIte] at hiff
      exact ha2 (hiff.mp ha1)
    exact hasAsymptoticDensity_congr_density_zero
      (hasAsymptoticDensity_zero_of_subset hdiff1 hE_zero)
      (hasAsymptoticDensity_zero_of_subset hdiff2 hE_zero) hdens_need
  · have hP_all_prime : ∀ p ∈ P_need ∪ P_avoid, p.Prime := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · exact hP_need_prime p hp1
      · exact hP_avoid_prime p hp2
    have hdens_all :
        ProbabilityTheory.HasAsymptoticDensity A_all
          (∏ p ∈ P_need ∪ P_avoid, padicSquareDensity p) :=
      hasAsymptoticDensity_forall_isPadicSquare hP_all_prime
    have hA_sub : A_all ⊆ A_need := fun m hm p hp ↦ hm p (Finset.mem_union_left P_avoid hp)
    have hdens_diff := hasAsymptoticDensity_diff_of_subset hA_sub hdens_need hdens_all
    have hprod_union : (∏ p ∈ P_need ∪ P_avoid, padicSquareDensity p) =
        (∏ p ∈ P_need, padicSquareDensity p) * (∏ p ∈ P_avoid, padicSquareDensity p) :=
      Finset.prod_union hdisj_P
    rw [hprod_union] at hdens_diff
    have hp₁_mem : p₁ ∈ P_avoid := by
      obtain ⟨h1, h2, h3⟩ := p₁_mem_Pavoid_of_not_even hpre hev
      exact Finset.mem_filter.mpr ⟨h1, h2, h3⟩
    have havoid_lt1 : (∏ p ∈ P_avoid, padicSquareDensity p) < 1 := by
      have herase : P_avoid = insert p₁ (P_avoid.erase p₁) := (Finset.insert_erase hp₁_mem).symm
      rw [herase, Finset.prod_insert (Finset.notMem_erase p₁ P_avoid)]
      have hp₁_lt : padicSquareDensity p₁ < 1 :=
        padicSquareDensity_lt_one (hP_avoid_prime p₁ hp₁_mem)
      have hp₁_nonneg : 0 ≤ padicSquareDensity p₁ :=
        (padicSquareDensity_pos (hP_avoid_prime p₁ hp₁_mem)).le
      have hrest_le : (∏ p ∈ P_avoid.erase p₁, padicSquareDensity p) ≤ 1 := by
        have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
            (∏ p ∈ S, padicSquareDensity p) ≤ 1 := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; simp
          | insert q S' hq ih =>
            intro hS
            rw [Finset.prod_insert hq]
            have hq_pos := (padicSquareDensity_pos (hS q (Finset.mem_insert_self q S'))).le
            have hq_le := (padicSquareDensity_lt_one (hS q (Finset.mem_insert_self q S'))).le
            have hS'_le := ih (fun r hr ↦ hS r (Finset.mem_insert_of_mem hr))
            have hS'_nonneg : 0 ≤ ∏ r ∈ S', padicSquareDensity r :=
              Finset.prod_nonneg fun r hr ↦
                (padicSquareDensity_pos (hS r (Finset.mem_insert_of_mem hr))).le
            nlinarith
        exact haux _ fun p hp ↦ hP_avoid_prime p (Finset.mem_of_mem_erase hp)
      have hrest_nonneg : 0 ≤ ∏ p ∈ P_avoid.erase p₁, padicSquareDensity p :=
        Finset.prod_nonneg fun p hp ↦
          (padicSquareDensity_pos (hP_avoid_prime p (Finset.mem_of_mem_erase hp))).le
      calc padicSquareDensity p₁ * ∏ p ∈ P_avoid.erase p₁, padicSquareDensity p
        _ ≤ padicSquareDensity p₁ * 1 := mul_le_mul_of_nonneg_left hrest_le hp₁_nonneg
        _ = padicSquareDensity p₁ := mul_one _
        _ < 1 := hp₁_lt
    let δ : ℝ := (∏ p ∈ P_need, padicSquareDensity p) -
      (∏ p ∈ P_need, padicSquareDensity p) * (∏ p ∈ P_avoid, padicSquareDensity p)
    have hδ_pos : 0 < δ := by
      have h1 : 0 < 1 - ∏ p ∈ P_avoid, padicSquareDensity p := sub_pos.mpr havoid_lt1
      have h2 : δ = (∏ p ∈ P_need, padicSquareDensity p) *
          (1 - ∏ p ∈ P_avoid, padicSquareDensity p) := by dsimp [δ]; ring
      rw [h2]
      exact mul_pos hneed_pos h1
    refine ⟨δ, hδ_pos, ?_⟩
    have hmem_diff_iff : ∀ aₙ : ℕ,
        aₙ ∈ A_need \ A_all ↔
          (∀ p ∈ P_need, IsPadicSquare p aₙ) ∧ ∃ p ∈ P_avoid, ¬ IsPadicSquare p aₙ := by
      intro aₙ
      simp only [A_need, A_all, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        push Not at h2
        rcases h2 with ⟨p, hp1 | hp2, hp_nsq⟩
        · exact (hp_nsq (h1 p hp1)).elim
        · exact ⟨h1, p, hp2, hp_nsq⟩
      · rintro ⟨h1, p, hp2, hp_nsq⟩
        refine ⟨h1, fun hall ↦ hp_nsq (hall p (Or.inr hp2))⟩
    have hdiff1 : (A_need \ A_all) \ S_full ⊆ E := by
      intro aₙ ⟨ha1, ha2⟩
      by_contra haE
      have hiff := hchar_off_E aₙ haE
      simp only [hev, ↓reduceIte] at hiff
      exact ha2 (hiff.mpr ((hmem_diff_iff aₙ).mp ha1))
    have hdiff2 : S_full \ (A_need \ A_all) ⊆ E := by
      intro aₙ ⟨ha1, ha2⟩
      by_contra haE
      have hiff := hchar_off_E aₙ haE
      simp only [hev, ↓reduceIte] at hiff
      exact ha2 ((hmem_diff_iff aₙ).mpr (hiff.mp ha1))
    exact hasAsymptoticDensity_congr_density_zero
      (hasAsymptoticDensity_zero_of_subset hdiff1 hE_zero)
      (hasAsymptoticDensity_zero_of_subset hdiff2 hE_zero) hdens_diff

/-- **Theorem 1 (prefix-free positive asymptotic density)**: for every $n \ge 4$, there exist
pairwise distinct square-free natural numbers $a_1, \dots, a_{n-1} \ge 2$ such that the set of
natural numbers $a_n$ for which $f_n(X) = \prod_{i=1}^n (X^2 - a_i)$ is minimally intersective
has strictly positive asymptotic natural density. -/
theorem theorem_one_exists_prefix_pos_asymptotic_density {n : ℕ} (hn : 4 ≤ n) :
    ∃ a : ℕ → ℕ,
      (∀ i ∈ Finset.Icc 1 (n - 1), Squarefree (a i) ∧ 2 ≤ a i) ∧
      Set.InjOn a (Finset.Icc 1 (n - 1)) ∧
      ∃ δ > 0, ProbabilityTheory.HasAsymptoticDensity
        {aₙ : ℕ | (quadFactorNatPoly n (Function.update a n aₙ)).IsMinimallyIntersective} δ := by
  obtain ⟨p₁, p₂, b₁, c₁, b₂, c₂, hbase⟩ := exists_admissibleBaseParams
  obtain ⟨a, hpre⟩ := exists_admissiblePrefix hn hbase
  exact ⟨a, fun i hi ↦ ⟨hpre.squarefree_of_mem_Icc hi, hpre.two_le_of_mem_Icc hi⟩,
    hpre.injOn_Icc, theorem_one_positive_asymptotic_density hpre⟩

end Papers.arxiv_2102_09129
