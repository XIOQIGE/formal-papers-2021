module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dandan Chen, Rong Chen, "Congruence modulo
   4 for Andrews' integer partition with even parts below odd parts", arXiv:2110.12682,
   https://arxiv.org/abs/2110.12682. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticForm.GaussComposition
public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Genus Factorization and Class-Number Congruences Modulo 8

This module formalizes the class-number results of Section 2 of Chen–Chen (`arXiv:2110.12682`).

## Main declarations

* `principalGenus`: the subgroup of squares in `TauCeti.BinaryQuadraticForm.PosDefProperClass D`.
* `gauss_genus_class_number_factorization`: Gauss's genus factorization
  `#(TauCeti.primitiveReducedForms D) = 2 ^ (#D.primeFactors - 1) * Nat.card (principalGenus D)`
  for every negative fundamental discriminant `-D`, together with divisibility by `8` for
  `12 * (2 * ∏ p ∈ P, p)` when `#P ≥ 2` and `p ≥ 5`.
* `card_primitiveReducedForms_six_mul_prime_mod_eight` and
  `card_primitiveReducedForms_six_mul_prime_mod_eight_of_mod_three_eq_one`: the exact congruence
  `#(TauCeti.primitiveReducedForms (24 * p)) % 8 = 4` iff `p % 24 ∈ {5, 7, 13, 17}` (and `0`
  otherwise), specializing to `p % 8 ∈ {5, 7}` when `p % 3 = 1`.
* `erratum_theh_counterexample_five`, `erratum_h6p_counterexample_seventeen`, and
  `erratum_h6p_counterexample_twentyThree`: verified counterexamples to the unstated
  congruence hypotheses in Theorem 2.2 and Eq. (6).

## Source correspondence

* Section 2, Theorem 2.2 (`\label{theh}`, `main.tex` lines 253–269) and Eq. (`\eqref{h6p}`,
  `main.tex` lines 273–284).
-/

@[expose] public section

namespace Papers.arxiv_2110_12682

open Finset MulAction TauCeti TauCeti.BinaryQuadraticForm
open scoped MatrixGroups NumberTheorySymbols

/-! ### Principal genus and Gauss's genus factorization -/

section GenusFactorization

/-- The principal genus of negative discriminant `-D`: the subgroup of squares in
`PosDefProperClass D`. -/
noncomputable def principalGenus (D : ℕ) [NeZero D]
    [Fact ((-D : ℤ) % 4 = 0 ∨ (-D : ℤ) % 4 = 1)] :
    Subgroup (PosDefProperClass D) :=
  MonoidHom.range (powMonoidHom 2)

/-- Defining formula for `principalGenus`. -/
theorem principalGenus_def (D : ℕ) [NeZero D]
    [Fact ((-D : ℤ) % 4 = 0 ∨ (-D : ℤ) % 4 = 1)] :
    principalGenus D = MonoidHom.range (powMonoidHom 2) := rfl

/-- A proper class lies in `principalGenus D` if and only if it is a square in
`PosDefProperClass D`. -/
@[simp] theorem mem_principalGenus_iff (D : ℕ) [NeZero D]
    [Fact ((-D : ℤ) % 4 = 0 ∨ (-D : ℤ) % 4 = 1)] {c : PosDefProperClass D} :
    c ∈ principalGenus D ↔ ∃ x : PosDefProperClass D, x ^ 2 = c :=
  Iff.rfl

/-- **Gauss's genus factorization** (`main.tex` `\label{theh}`, Theorem 2.2): for every negative
fundamental discriminant `-D` (`D ≠ 0`), the class number `#(TauCeti.primitiveReducedForms D)`
factors as `2 ^ (#D.primeFactors - 1) * Nat.card (principalGenus D)`. -/
theorem gauss_genus_class_number_factorization {D : ℕ} [NeZero D]
    (hfund : Int.IsFundamentalDiscr (-D)) :
    have : Fact ((-D : ℤ) % 4 = 0 ∨ (-D : ℤ) % 4 = 1) := isFundamentalDiscr_neg_fact hfund
    #(TauCeti.primitiveReducedForms D) =
      2 ^ (#D.primeFactors - 1) * Nat.card (principalGenus D) := by
  let _ : Fact ((-D : ℤ) % 4 = 0 ∨ (-D : ℤ) % 4 = 1) := isFundamentalDiscr_neg_fact hfund
  let φ : PosDefProperClass D →* PosDefProperClass D := powMonoidHom 2
  have hker : Nat.card φ.ker = 2 ^ (#D.primeFactors - 1) := by
    rw [Nat.card_congr (posDefProperClassTwoTorsionMulEquiv hfund).toEquiv,
      Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_fin]
  have hrange : φ.ker.index = Nat.card (principalGenus D) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have hlagrange := Subgroup.card_mul_index φ.ker
  rw [nat_card_posDefProperClass, hker, hrange] at hlagrange
  exact hlagrange.symm

/-- For every negative fundamental discriminant `-D`, `2 ^ (#D.primeFactors - 1)` divides the
class number `#(TauCeti.primitiveReducedForms D)`. -/
theorem two_pow_primeFactors_sub_one_dvd_card_primitiveReducedForms {D : ℕ} [NeZero D]
    (hfund : Int.IsFundamentalDiscr (-D)) :
    2 ^ (#D.primeFactors - 1) ∣ #(TauCeti.primitiveReducedForms D) :=
  ⟨_, gauss_genus_class_number_factorization hfund⟩

private lemma primeFactors_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, p).primeFactors = P := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have haP := hP a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    have hs0 : ∏ p ∈ s, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hsP p hp).ne_zero
    rw [Finset.prod_insert ha, Nat.primeFactors_mul haP.ne_zero hs0,
      Nat.Prime.primeFactors haP, Finset.singleton_union, ih hsP]

private lemma odd_prod_primes_ge_five {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) :
    Odd (∏ p ∈ P, p) := by
  rw [Nat.odd_iff, Finset.prod_nat_mod, Finset.prod_eq_one]
  · decide
  · intro p hp
    have hp2 : p ≠ 2 := by have := (hP p hp).2; omega
    exact Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two hp2)

private lemma neg_natCast_emod_four_eq_two {m : ℕ} (hm : m % 4 = 2) : (-(m : ℤ)) % 4 = 2 := by
  obtain ⟨k, hk⟩ : ∃ k, m = 4 * k + 2 := ⟨m / 4, by omega⟩
  subst hk; push_cast; omega

private lemma neg_natCast_emod_four_eq_three {m : ℕ} (hm : m % 4 = 1) : (-(m : ℤ)) % 4 = 3 := by
  obtain ⟨k, hk⟩ : ∃ k, m = 4 * k + 1 := ⟨m / 4, by omega⟩
  subst hk; push_cast; omega

/-- For `n = 2 * ∏ p ∈ P, p` where `P` is a set of at least `2` distinct primes `p ≥ 5`,
`#(4 * (3 * n)).primeFactors = P.card + 2 ≥ 4`, and `8` divides the class number
`#(TauCeti.primitiveReducedForms (4 * (3 * n)))` of `ℚ(√(-3n))`. -/
theorem eight_dvd_card_primitiveReducedForms_twelve_mul_prod {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hcard : 2 ≤ P.card) :
    #(4 * (3 * (2 * ∏ p ∈ P, p))).primeFactors = P.card + 2 ∧
      8 ∣ #(TauCeti.primitiveReducedForms (4 * (3 * (2 * ∏ p ∈ P, p)))) := by
  have h2notP : 2 ∉ P := fun h ↦ by have := (hP 2 h).2; omega
  have h3notP : 3 ∉ P := fun h ↦ by have := (hP 3 h).2; omega
  have hQ_not_dvd3 : ¬ 3 ∣ ∏ p ∈ P, p := by
    clear hcard
    induction P using Finset.induction_on with
    | empty => decide
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      refine Nat.prime_three.not_dvd_mul (fun h3a ↦ h3notP ?_) ?_
      · rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP a (mem_insert_self a s)).1).mp h3a]
        exact mem_insert_self _ _
      · exact ih (fun p hp ↦ hP p (mem_insert_of_mem hp))
          (fun h ↦ h2notP (mem_insert_of_mem h)) (fun h ↦ h3notP (mem_insert_of_mem h))
  set Q := ∏ p ∈ P, p
  set n := 2 * Q
  have hQ_sf : Squarefree Q :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq ↦
        (Irreducible.isRelPrime_iff_not_dvd (Prime.irreducible (hP p hp).1.prime)).mpr
          fun hdvd ↦ hpq ((Nat.prime_dvd_prime_iff_eq (hP p hp).1 (hP q hq).1).mp hdvd))
      fun p hp ↦ (hP p hp).1.squarefree
  have hQ_odd : Odd Q := odd_prod_primes_ge_five hP
  have h3n_sf : Squarefree (3 * n) := by
    rw [show 3 * n = 6 * Q by ring]
    refine Nat.squarefree_mul_iff.mpr ⟨?_,
      Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩,
      hQ_sf⟩
    change Nat.Coprime (2 * 3) Q
    exact Nat.Coprime.mul_left
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
        (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp hQ_odd)))
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr hQ_not_dvd3)
  have h3n_mod4 : (3 * n) % 4 = 2 := by
    have := Nat.odd_iff.mp hQ_odd; dsimp [n]; omega
  have hfund : Int.IsFundamentalDiscr (-((4 * (3 * n) : ℕ) : ℤ)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, neg_mul_eq_mul_neg]
    exact Int.isFundamentalDiscr_four_mul.mpr
      ⟨Int.squarefree_natAbs.mp (by rw [Int.natAbs_neg, Int.natAbs_natCast]; exact h3n_sf),
        Or.inl (neg_natCast_emod_four_eq_two h3n_mod4)⟩
  have hpf : (4 * (3 * n)).primeFactors = insert 3 (insert 2 P) := by
    rw [show 4 * (3 * n) = (2 ^ 3 * 3) * Q by dsimp [n]; ring,
      Nat.primeFactors_mul (by decide) hQ_sf.ne_zero,
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow_succ, Nat.Prime.primeFactors Nat.prime_two,
      Nat.Prime.primeFactors Nat.prime_three,
      primeFactors_prod_primes fun p hp ↦ (hP p hp).1]
    ext q; simp only [mem_union, mem_singleton, mem_insert]; tauto
  have hpf_card : #(4 * (3 * n)).primeFactors = P.card + 2 := by
    rw [hpf, card_insert_of_notMem, card_insert_of_notMem h2notP]; simp [h3notP]
  refine ⟨hpf_card, ?_⟩
  have : NeZero (4 * (3 * n)) := ⟨by dsimp [n]; have := hQ_sf.ne_zero; omega⟩
  have hdvd := two_pow_primeFactors_sub_one_dvd_card_primitiveReducedForms hfund
  rw [hpf_card] at hdvd
  exact dvd_trans (pow_dvd_pow 2 (by omega : 3 ≤ P.card + 2 - 1)) hdvd

/-- At `D = 3 * n` for `n = 2 * ∏ p ∈ P, p` (`p ≥ 5` prime, `2 ≤ P.card`),
`#(3 * n).primeFactors = P.card + 2 ≥ 4` and `8 ∣ #(TauCeti.primitiveReducedForms (3 * n))`. -/
theorem eight_dvd_card_primitiveReducedForms_three_mul_prod {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hcard : 2 ≤ P.card) :
    #(3 * (2 * ∏ p ∈ P, p)).primeFactors = P.card + 2 ∧
      8 ∣ #(TauCeti.primitiveReducedForms (3 * (2 * ∏ p ∈ P, p))) := by
  have h12 := eight_dvd_card_primitiveReducedForms_twelve_mul_prod hP hcard
  have hne0 : 3 * (2 * ∏ p ∈ P, p) ≠ 0 := by
    have := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hP p hp).1.ne_zero; omega
  have hpf_eq : (4 * (3 * (2 * ∏ p ∈ P, p))).primeFactors =
      (3 * (2 * ∏ p ∈ P, p)).primeFactors := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.primeFactors_mul (by decide) hne0,
      Nat.primeFactors_pow_succ, Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
    exact Finset.insert_eq_of_mem
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_right (dvd_mul_right 2 _) 3, hne0⟩)
  refine ⟨hpf_eq ▸ h12.1, ?_⟩
  have hmod2 : (3 * (2 * ∏ p ∈ P, p)) % 4 = 2 := by
    have := Nat.odd_iff.mp (odd_prod_primes_ge_five hP); omega
  have hneg2 := neg_natCast_emod_four_eq_two hmod2
  have hemp : TauCeti.primitiveReducedForms (3 * (2 * ∏ p ∈ P, p)) = ∅ := by
    ext f
    simp only [mem_primitiveReducedForms hne0, Finset.notMem_empty, iff_false, not_and]
    intro hd _ _
    have hd' : f.b ^ 2 - 4 * f.a * f.c = -((3 * (2 * ∏ p ∈ P, p) : ℕ) : ℤ) := by
      simpa [discrim_def, discrim] using hd
    have hb2_eq : f.b ^ 2 = 4 * (f.a * f.c) - ((3 * (2 * ∏ p ∈ P, p) : ℕ) : ℤ) := by
      linear_combination hd'
    have hb4 : f.b % 4 = 0 ∨ f.b % 4 = 1 ∨ f.b % 4 = 2 ∨ f.b % 4 = 3 := by omega
    have hsq4 : (f.b ^ 2) % 4 = 0 ∨ (f.b ^ 2) % 4 = 1 := by
      rw [sq, Int.mul_emod]; rcases hb4 with h | h | h | h <;> simp [h]
    omega
  rw [hemp, Finset.card_empty]
  exact dvd_zero 8

/-- **Squarefree specialization (`n ≡ 3 (mod 4)`)**: `-n` is a fundamental discriminant, so
`#(TauCeti.primitiveReducedForms n) = 2 ^ (#n.primeFactors - 1) * Nat.card (principalGenus n)`. -/
theorem card_primitiveReducedForms_of_squarefree_mod_four_eq_three {n : ℕ}
    (hsf : Squarefree n) (hn3 : n % 4 = 3) :
    have : NeZero n := ⟨by omega⟩
    have : Fact ((-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) := ⟨Or.inr (by omega)⟩
    #(TauCeti.primitiveReducedForms n) =
      2 ^ (#n.primeFactors - 1) * Nat.card (principalGenus n) := by
  have : NeZero n := ⟨by omega⟩
  have hsfZ : Squarefree (-n : ℤ) :=
    Int.squarefree_natAbs.mp (by rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hsf)
  exact gauss_genus_class_number_factorization
    (Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨by omega, hsfZ⟩))

/-- **Squarefree specialization (`n ≡ 2 (mod 4)`)**: `-4 * n` is a fundamental discriminant with
`#(4 * n).primeFactors = #n.primeFactors`, so
`#(TauCeti.primitiveReducedForms (4 * n)) =
  2 ^ (#n.primeFactors - 1) * Nat.card (principalGenus (4 * n))`. -/
theorem card_primitiveReducedForms_of_squarefree_mod_four_eq_two {n : ℕ}
    (hsf : Squarefree n) (hn2 : n % 4 = 2) :
    have : NeZero (4 * n) := ⟨by omega⟩
    have : Fact ((-((4 * n : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * n : ℕ) : ℤ)) % 4 = 1) :=
      ⟨Or.inl (by omega)⟩
    #(TauCeti.primitiveReducedForms (4 * n)) =
      2 ^ (#n.primeFactors - 1) * Nat.card (principalGenus (4 * n)) := by
  have : NeZero (4 * n) := ⟨by omega⟩
  have hfund : Int.IsFundamentalDiscr (-((4 * n : ℕ) : ℤ)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, neg_mul_eq_mul_neg]
    exact Int.isFundamentalDiscr_four_mul.mpr
      ⟨Int.squarefree_natAbs.mp (by rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hsf),
        Or.inl (neg_natCast_emod_four_eq_two hn2)⟩
  have hpf : (4 * n).primeFactors = n.primeFactors := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.primeFactors_mul (by decide) (by omega),
      Nat.primeFactors_pow_succ, Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
    exact Finset.insert_eq_of_mem (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, by omega⟩)
  have hfac := gauss_genus_class_number_factorization hfund
  rwa [hpf] at hfac

/-- **Squarefree specialization (`n ≡ 1 (mod 4)`, `n ≠ 0`)**: `-4 * n` is a fundamental discriminant
with `#(4 * n).primeFactors = #n.primeFactors + 1`, so
`#(TauCeti.primitiveReducedForms (4 * n)) =
  2 ^ #n.primeFactors * Nat.card (principalGenus (4 * n))`. -/
theorem card_primitiveReducedForms_of_squarefree_mod_four_eq_one {n : ℕ}
    (hsf : Squarefree n) (hn1 : n % 4 = 1) :
    have : NeZero (4 * n) := ⟨by omega⟩
    have : Fact ((-((4 * n : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * n : ℕ) : ℤ)) % 4 = 1) :=
      ⟨Or.inl (by omega)⟩
    #(TauCeti.primitiveReducedForms (4 * n)) =
      2 ^ #n.primeFactors * Nat.card (principalGenus (4 * n)) := by
  have : NeZero (4 * n) := ⟨by omega⟩
  have hfund : Int.IsFundamentalDiscr (-((4 * n : ℕ) : ℤ)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, neg_mul_eq_mul_neg]
    exact Int.isFundamentalDiscr_four_mul.mpr
      ⟨Int.squarefree_natAbs.mp (by rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hsf),
        Or.inr (neg_natCast_emod_four_eq_three hn1)⟩
  have h2notmem : 2 ∉ n.primeFactors := fun h ↦
    (by omega : ¬ 2 ∣ n) (Nat.dvd_of_mem_primeFactors h)
  have hpf : #(4 * n).primeFactors = #n.primeFactors + 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.primeFactors_mul (by decide) (by omega),
      Nat.primeFactors_pow_succ, Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union,
      Finset.card_insert_of_notMem h2notmem]
  have hfac := gauss_genus_class_number_factorization hfund
  rw [hpf, Nat.add_sub_cancel] at hfac
  exact hfac

private lemma primRed_four_mul_bounds {m : ℕ} (hm : m ≠ 0) {a b c : ℤ}
    (hf : (⟨a, b, c⟩ : BinaryQuadraticForm ℤ) ∈ TauCeti.primitiveReducedForms (4 * m)) :
    1 ≤ a ∧ 3 * a ^ 2 ≤ 4 * (m : ℤ) ∧ -a < b ∧ b ≤ a ∧
      ∃ k : ℤ, b = 2 * k ∧ a * c = (m : ℤ) + k ^ 2 := by
  obtain ⟨hdisc, hred, _⟩ := (mem_primitiveReducedForms (by omega : 4 * m ≠ 0)).mp hf
  rw [discrim_def, discrim] at hdisc
  obtain ⟨hb, hac, hbd⟩ := isReducedForm_iff.mp hred
  dsimp only at hdisc hb hac hbd
  have hba : -a ≤ b ∧ b ≤ a := abs_le.mp hb
  have ha_pos : 1 ≤ a := by
    by_contra h
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    rw [ha0, hb0] at hdisc; push_cast at hdisc; omega
  have h3a : 3 * a ^ 2 ≤ 4 * (m : ℤ) := by push_cast at hdisc; nlinarith
  have hlt_b : -a < b := by
    by_contra h
    have heq_b : b = -a := by omega
    have := hbd (Or.inl (by rw [heq_b, abs_neg, abs_of_nonneg (by omega)]))
    omega
  have hb2 : b % 2 = 0 := by
    have h4 : b ^ 2 % 4 = 0 := by
      rw [show b ^ 2 = 4 * (a * c - (m : ℤ)) by push_cast at hdisc; linarith]; omega
    have := Int.emod_nonneg b (by decide : (4 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos b (by decide : (0 : ℤ) < 4)
    have hsq : (b % 4) * (b % 4) % 4 = 0 := by rw [← Int.mul_emod, ← sq]; exact h4
    interval_cases h : b % 4 <;> omega
  refine ⟨ha_pos, h3a, hlt_b, hba.2, b / 2, by omega, ?_⟩
  push_cast at hdisc; nlinarith [show b = 2 * (b / 2) by omega]

private lemma mem_primRed_of_witness {D : ℕ} (hD : D ≠ 0) {a b c u v w : ℤ}
    (hdisc : b ^ 2 - 4 * a * c = -(D : ℤ)) (hred : IsReducedForm ⟨a, b, c⟩)
    (hprim : u * a + v * b + w * c = 1) :
    (⟨a, b, c⟩ : BinaryQuadraticForm ℤ) ∈ TauCeti.primitiveReducedForms D :=
  (mem_primitiveReducedForms hD).mpr
    ⟨by simpa [discrim_def, discrim] using hdisc, hred,
      isPrimitive_of_linearCombination_eq_one _ u v w (by simpa using hprim)⟩

/-- **Compiling counterexample to the unconditioned formula in Theorem 2.2 at
`n = 5`**: `5` is squarefree with `5 % 4 = 1` and `#(5 : ℕ).primeFactors = 1`, the fundamental
discriminant of `ℚ(√(-5))` is `-20 = -4 * 5`, `Nat.card (principalGenus 20) = 1`, and
`#(TauCeti.primitiveReducedForms 20) = 2 ≠ 2 ^ (#(5 : ℕ).primeFactors - 1) * 1`. -/
theorem erratum_theh_counterexample_five :
    have : NeZero (4 * 5) := ⟨by decide⟩
    have : Fact ((-((4 * 5 : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * 5 : ℕ) : ℤ)) % 4 = 1) :=
      ⟨Or.inl (by decide)⟩
    Squarefree (5 : ℕ) ∧ #(5 : ℕ).primeFactors = 1 ∧
      Nat.card (principalGenus (4 * 5)) = 1 ∧
      #(TauCeti.primitiveReducedForms (4 * 5)) = 2 ∧
      #(TauCeti.primitiveReducedForms (4 * 5)) ≠
        2 ^ (#(5 : ℕ).primeFactors - 1) * Nat.card (principalGenus (4 * 5)) := by
  have : NeZero (4 * 5) := ⟨by decide⟩
  have : Fact ((-((4 * 5 : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * 5 : ℕ) : ℤ)) % 4 = 1) :=
    ⟨Or.inl (by decide)⟩
  have hsf5 : Squarefree (5 : ℕ) := Nat.prime_five.squarefree
  have hpf5 : #(5 : ℕ).primeFactors = 1 := by
    rw [Nat.Prime.primeFactors Nat.prime_five, Finset.card_singleton]
  have hcard20 : #(TauCeti.primitiveReducedForms (4 * 5)) = 2 := by
    have heq : TauCeti.primitiveReducedForms (4 * 5) = {⟨1, 0, 5⟩, ⟨2, 2, 3⟩} := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, BinaryQuadraticForm.mk.injEq]
      constructor
      · intro hf
        obtain ⟨ha1, h3a, hlt, hle, k, hbk, hfac⟩ := primRed_four_mul_bounds (by decide : 5 ≠ 0) hf
        norm_num at h3a hfac
        have ha_le : a ≤ 2 := by nlinarith
        have hk_lo : -1 ≤ k := by omega
        have hk_hi : k ≤ 1 := by omega
        interval_cases a <;> interval_cases k <;> omega
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact mem_primRed_of_witness (by decide) (by norm_num)
            (isReducedForm_iff.mpr ⟨by simp, by decide, fun _ ↦ by decide⟩) (u := 1) (v := 0)
            (w := 0) (by norm_num)
        · exact mem_primRed_of_witness (by decide) (by norm_num)
            (isReducedForm_iff.mpr ⟨by simp, by decide, fun _ ↦ by decide⟩) (u := -1) (v := 0)
            (w := 1) (by norm_num)
    rw [heq]; simp
  have hspec := card_primitiveReducedForms_of_squarefree_mod_four_eq_one hsf5 (by decide)
  rw [hcard20, hpf5, pow_one] at hspec
  have hpg : Nat.card (principalGenus (4 * 5)) = 1 := by omega
  refine ⟨hsf5, hpf5, hpg, hcard20, ?_⟩
  rw [hcard20, hpf5, hpg]; decide

end GenusFactorization

/-! ### Class number modulo 8 for `ℚ(√(-6p))` (`\eqref{h6p}`) -/

section ClassNumberSixPrime

private lemma prime_coprime_six_props {p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime 6 p) :
    5 ≤ p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧
      (p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨
        p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hp1 : p ≠ 1 := hp.ne_one
  have hp2 : p ≠ 2 := fun h ↦ by subst h; revert hcop; decide
  have hp3 : p ≠ 3 := fun h ↦ by subst h; revert hcop; decide
  have hp4 : p ≠ 4 := fun h ↦ by subst h; revert hp; decide
  have hp5 : 5 ≤ p := by omega
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hp_mod3 : p % 3 ≠ 0 := fun h ↦
    hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have hp24_lt : p % 24 < 24 := Nat.mod_lt p (by decide)
  refine ⟨hp5, hp_odd, hp_mod3, ?_⟩
  interval_cases h24 : p % 24 <;> omega

private lemma isFundamentalDiscr_neg_twentyFour_mul {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime 6 p) :
    Int.IsFundamentalDiscr (-((24 * p : ℕ) : ℤ)) := by
  obtain ⟨_, hp_odd, _, _⟩ := prime_coprime_six_props hp hcop
  have h6_sf : Squarefree 6 :=
    Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  have hsf6p : Squarefree (6 * p) := Nat.squarefree_mul_iff.mpr ⟨hcop, h6_sf, hp.squarefree⟩
  rw [show (-((24 * p : ℕ) : ℤ)) = 4 * (-((6 * p : ℕ) : ℤ)) by push_cast; ring]
  exact Int.isFundamentalDiscr_four_mul.mpr
    ⟨Int.squarefree_natAbs.mp (by rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hsf6p),
      Or.inl (neg_natCast_emod_four_eq_two (by omega : (6 * p) % 4 = 2))⟩

private lemma card_primeFactors_twentyFour_mul {p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime 6 p) :
    #(24 * p).primeFactors = 3 := by
  obtain ⟨hp5, _, _, _⟩ := prime_coprime_six_props hp hcop
  have hpf : (24 * p).primeFactors = {2, 3, p} := by
    rw [show (24 : ℕ) = 2 ^ 3 * 3 from rfl,
      Nat.primeFactors_mul (by decide) hp.ne_zero,
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow_succ, Nat.Prime.primeFactors Nat.prime_two,
      Nat.Prime.primeFactors Nat.prime_three, Nat.Prime.primeFactors hp]
    ext q; simp only [mem_union, mem_singleton, mem_insert]; tauto
  rw [hpf, Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]

/-- For every prime `p` with `Nat.Coprime 6 p`, `4` divides the class number
`#(TauCeti.primitiveReducedForms (24 * p))` of `ℚ(√(-6p))`. -/
theorem four_dvd_card_primitiveReducedForms_six_mul_prime {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime 6 p) :
    4 ∣ #(TauCeti.primitiveReducedForms (24 * p)) := by
  have : NeZero (24 * p) := ⟨by have := hp.ne_zero; omega⟩
  have hdvd := two_pow_primeFactors_sub_one_dvd_card_primitiveReducedForms
    (isFundamentalDiscr_neg_twentyFour_mul hp hcop)
  rw [card_primeFactors_twentyFour_mul hp hcop] at hdvd
  simpa using hdvd

/-! #### The four ambiguous reduced forms of discriminant `-24 * p` -/

private def ambForm (p : ℕ) : Fin 4 → BinaryQuadraticForm ℤ
  | 0 => ⟨1, 0, 6 * p⟩
  | 1 => ⟨2, 0, 3 * p⟩
  | 2 => ⟨3, 0, 2 * p⟩
  | 3 => ⟨min 6 p, 0, max 6 p⟩

private lemma ambForm_mem_ambiguousReducedForms {p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime 6 p)
    (i : Fin 4) : ambForm p i ∈ ambiguousReducedForms (24 * p) := by
  obtain ⟨hp5, hp_odd, hp_mod3, _⟩ := prime_coprime_six_props hp hcop
  have h24p0 : 24 * p ≠ 0 := by omega
  have mk_mem : ∀ {a c : ℕ}, (a : ℤ) * (c : ℤ) = 6 * (p : ℤ) → a ≤ c → Nat.Coprime a c →
      (⟨(a : ℤ), 0, (c : ℤ)⟩ : BinaryQuadraticForm ℤ) ∈ ambiguousReducedForms (24 * p) := by
    intro a c hmul hle hcop_ac
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop_ac
    refine mem_ambiguousReducedForms_iff.mpr ⟨(mem_primitiveReducedForms h24p0).mpr ?_,
      isAmbiguousBoundary_iff.mpr (Or.inl rfl)⟩
    refine ⟨?_, isReducedForm_iff.mpr ⟨by simp, by dsimp; exact_mod_cast hle, fun _ ↦ le_rfl⟩,
      isPrimitive_of_linearCombination_eq_one _ u 0 v (by simpa using huv)⟩
    simp only [discrim_def, discrim, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_sub]
    push_cast; linear_combination -4 * hmul
  fin_cases i
  · dsimp [ambForm]
    exact mk_mem (by push_cast; ring) (by linarith) (Nat.coprime_one_left _)
  · dsimp [ambForm]
    exact mk_mem (by push_cast; ring) (by linarith)
      (Nat.Coprime.mul_right (by decide : Nat.Coprime 2 3)
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
          fun h ↦ by have := Nat.mod_eq_zero_of_dvd h; omega))
  · dsimp [ambForm]
    exact mk_mem (by push_cast; ring) (by linarith)
      (Nat.Coprime.mul_right (by decide : Nat.Coprime 3 2)
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
          fun h ↦ by have := Nat.mod_eq_zero_of_dvd h; omega))
  · dsimp [ambForm]
    rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, ← Nat.cast_min, ← Nat.cast_max]
    have hmul : ((min 6 p : ℕ) : ℤ) * ((max 6 p : ℕ) : ℤ) = 6 * (p : ℤ) := by
      rcases le_total 6 p with h | h
      · rw [min_eq_left h, max_eq_right h]; push_cast; ring
      · rw [min_eq_right h, max_eq_left h]; push_cast; ring
    have hcop_mm : Nat.Coprime (min 6 p) (max 6 p) := by
      rcases le_total 6 p with h | h
      · rw [min_eq_left h, max_eq_right h]; exact hcop
      · rw [min_eq_right h, max_eq_left h]; exact hcop.symm
    exact mk_mem hmul min_le_max hcop_mm

private lemma ambiguousReducedForms_twentyFour_mul_eq {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime 6 p) :
    ambiguousReducedForms (24 * p) = Finset.univ.image (ambForm p) := by
  have : NeZero (24 * p) := ⟨by have := hp.ne_zero; omega⟩
  obtain ⟨hp5, _, _, _⟩ := prime_coprime_six_props hp hcop
  have hsub : Finset.univ.image (ambForm p) ⊆ ambiguousReducedForms (24 * p) := by
    intro f hf; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
    exact ambForm_mem_ambiguousReducedForms hp hcop i
  have hinj : Function.Injective (ambForm p) := by
    intro i j hij
    have ha := congrArg BinaryQuadraticForm.a hij
    fin_cases i <;> fin_cases j <;> simp only [ambForm] at ha ⊢ <;> omega
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin,
    card_ambiguousReducedForms (isFundamentalDiscr_neg_twentyFour_mul hp hcop),
    card_primeFactors_twentyFour_mul hp hcop]
  decide

/-! #### Explicit genus characters `χ_{-3}` and `χ_{±8}` on `PosDefProperClass (24 * p)` -/

private def chiNegThree (m : ℤ) : ZMod 2 := if m % 3 = 1 then 0 else 1

private def chiEven (p : ℕ) (m : ℤ) : ZMod 2 :=
  if p % 4 = 1 then
    if m % 8 = 1 ∨ m % 8 = 7 then 0 else 1
  else
    if m % 8 = 1 ∨ m % 8 = 3 then 0 else 1

private lemma chiNegThree_one : chiNegThree 1 = 0 := by simp [chiNegThree]

private lemma chiEven_one (p : ℕ) : chiEven p 1 = 0 := by simp [chiEven]

private lemma chiNegThree_mul {m₁ m₂ : ℤ} (h1 : m₁ % 3 ≠ 0) (h2 : m₂ % 3 ≠ 0) :
    chiNegThree (m₁ * m₂) = chiNegThree m₁ + chiNegThree m₂ := by
  have := Int.emod_nonneg m₁ (by decide : (3 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos m₁ (by decide : (0 : ℤ) < 3)
  have := Int.emod_nonneg m₂ (by decide : (3 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos m₂ (by decide : (0 : ℤ) < 3)
  have hmul : (m₁ * m₂) % 3 = ((m₁ % 3) * (m₂ % 3)) % 3 := Int.mul_emod m₁ m₂ 3
  simp only [chiNegThree, hmul]
  interval_cases h1' : m₁ % 3 <;> interval_cases h2' : m₂ % 3
  all_goals simp only [ne_eq, not_true_eq_false] at h1 h2
  all_goals decide

private lemma chiEven_mul (p : ℕ) {m₁ m₂ : ℤ} (h1 : m₁ % 2 = 1) (h2 : m₂ % 2 = 1) :
    chiEven p (m₁ * m₂) = chiEven p m₁ + chiEven p m₂ := by
  have := Int.emod_nonneg m₁ (by decide : (8 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos m₁ (by decide : (0 : ℤ) < 8)
  have := Int.emod_nonneg m₂ (by decide : (8 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos m₂ (by decide : (0 : ℤ) < 8)
  have h1' : m₁ % 8 = 1 ∨ m₁ % 8 = 3 ∨ m₁ % 8 = 5 ∨ m₁ % 8 = 7 := by omega
  have h2' : m₂ % 8 = 1 ∨ m₂ % 8 = 3 ∨ m₂ % 8 = 5 ∨ m₂ % 8 = 7 := by omega
  have hmul : (m₁ * m₂) % 8 = ((m₁ % 8) * (m₂ % 8)) % 8 := Int.mul_emod m₁ m₂ 8
  simp only [chiEven, hmul]
  by_cases hp4 : p % 4 = 1 <;> simp only [hp4, ↓reduceIte] <;>
    rcases h1' with h1' | h1' | h1' | h1' <;> rcases h2' with h2' | h2' | h2' | h2' <;>
    (simp only [h1', h2']; decide)

private lemma chiNegThree_sq_add_twentyFour_mul {p : ℕ} {u v : ℤ} (hu : u % 3 ≠ 0) :
    chiNegThree (u ^ 2 + 24 * (p : ℤ) * v ^ 2) = 0 := by
  have := Int.emod_nonneg u (by decide : (3 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos u (by decide : (0 : ℤ) < 3)
  have hmod : (u ^ 2 + 24 * (p : ℤ) * v ^ 2) % 3 = ((u % 3) ^ 2) % 3 := by
    rw [Int.add_emod, Int.mul_emod (24 * (p : ℤ)), Int.mul_emod 24]
    norm_num [sq, Int.mul_emod]
  simp only [chiNegThree, hmod]
  interval_cases hu' : u % 3
  · simp only [ne_eq, not_true_eq_false] at hu
  · decide
  · decide

private lemma chiEven_sq_add_six_mul {p : ℕ} (hp_odd : p % 2 = 1) {w v : ℤ} (hw : w % 2 = 1) :
    chiEven p (w ^ 2 + 6 * (p : ℤ) * v ^ 2) = 0 := by
  have := Int.emod_nonneg w (by decide : (8 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos w (by decide : (0 : ℤ) < 8)
  have := Int.emod_nonneg v (by decide : (8 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos v (by decide : (0 : ℤ) < 8)
  have hw' : w % 8 = 1 ∨ w % 8 = 3 ∨ w % 8 = 5 ∨ w % 8 = 7 := by omega
  have hv' : v % 8 = 0 ∨ v % 8 = 1 ∨ v % 8 = 2 ∨ v % 8 = 3 ∨
      v % 8 = 4 ∨ v % 8 = 5 ∨ v % 8 = 6 ∨ v % 8 = 7 := by omega
  have hp8_cases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have hmod : (w ^ 2 + 6 * (p : ℤ) * v ^ 2) % 8 =
      ((w % 8) ^ 2 + 6 * ((p % 8 : ℕ) : ℤ) * (v % 8) ^ 2) % 8 := by
    refine Int.ModEq.add (Int.ModEq.pow 2 (Int.mod_modEq w 8).symm) ?_
    exact Int.ModEq.mul (Int.ModEq.mul rfl (by exact_mod_cast (Nat.mod_modEq p 8).symm))
      (Int.ModEq.pow 2 (Int.mod_modEq v 8).symm)
  simp only [chiEven, hmod]
  rcases hp8_cases with hp8 | hp8 | hp8 | hp8
  all_goals
    have hp4 : p % 4 = (p % 8) % 4 := by omega
    rw [hp8] at hp4
    simp only [hp8, hp4]
    rcases hw' with hw' | hw' | hw' | hw' <;>
      rcases hv' with hv' | hv' | hv' | hv' | hv' | hv' | hv' | hv' <;>
      (simp only [hw', hv']; decide)

private lemma exists_eval_not_dvd_prime {f : BinaryQuadraticForm ℤ} (hf : f.IsPrimitive)
    {q : ℕ} (hq : q.Prime) :
    ∃ xy : ℤ × ℤ, ¬ ((q : ℤ) ∣ f.eval xy.1 xy.2) := by
  rw [isPrimitive_iff, content_def] at hf
  by_cases ha : (q : ℤ) ∣ f.a
  · by_cases hc : (q : ℤ) ∣ f.c
    · refine ⟨(1, 1), fun h ↦ ?_⟩
      have hb : (q : ℤ) ∣ f.b := by
        have : f.b = f.eval 1 1 - f.a - f.c := by simp [eval_def]; ring
        rw [this]; exact dvd_sub (dvd_sub h ha) hc
      have hdvd_g : q ∣ Int.gcd f.a (Int.gcd f.b f.c) :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp ha)
          (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hb) (Int.ofNat_dvd_left.mp hc))
      rw [hf] at hdvd_g
      exact hq.not_dvd_one hdvd_g
    · exact ⟨(0, 1), by simpa [eval_def] using hc⟩
  · exact ⟨(1, 0), by simpa [eval_def] using ha⟩

private lemma exists_eval_coprime_of_isPrimitive {f : BinaryQuadraticForm ℤ}
    (hf : f.IsPrimitive) {M : ℕ} (hM : M ≠ 0) :
    ∃ xy : ℤ × ℤ, Int.gcd (f.eval xy.1 xy.2) M = 1 := by
  classical
  have hex : ∀ q : ℕ, ∃ xy : ℤ × ℤ, q ∈ M.primeFactors → ¬ ((q : ℤ) ∣ f.eval xy.1 xy.2) :=
    fun q ↦ if hq : q ∈ M.primeFactors then
      let ⟨xy, h⟩ := exists_eval_not_dvd_prime hf (Nat.prime_of_mem_primeFactors hq)
      ⟨xy, fun _ ↦ h⟩
    else ⟨(0, 0), fun hq' ↦ absurd hq' hq⟩
  choose rxy hxy using hex
  let cof (q : ℕ) : ℕ := ∏ r ∈ M.primeFactors.erase q, r
  have hcop_cof : ∀ q ∈ M.primeFactors, Nat.Coprime (cof q) q := fun q hq ↦
    Nat.Coprime.prod_left fun r hr ↦
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2)
        (Nat.prime_of_mem_primeFactors hq)).mpr (Finset.mem_erase.mp hr).1
  let e (q : ℕ) : ℤ := (cof q : ℤ) * Nat.gcdA (cof q) q
  have he_self : ∀ q ∈ M.primeFactors, (q : ℤ) ∣ 1 - e q := fun q hq ↦ by
    have hab := Nat.gcd_eq_gcd_ab (cof q) q
    rw [(hcop_cof q hq).gcd_eq_one, Nat.cast_one] at hab
    exact ⟨Nat.gcdB (cof q) q, by dsimp [e]; linear_combination hab⟩
  have he_other : ∀ q ∈ M.primeFactors, ∀ r ∈ M.primeFactors, r ≠ q → (q : ℤ) ∣ e r :=
    fun q hq r _ hrq ↦ dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr
      (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hrq.symm, hq⟩))) _
  let x : ℤ := ∑ q ∈ M.primeFactors, e q * (rxy q).1
  let y : ℤ := ∑ q ∈ M.primeFactors, e q * (rxy q).2
  refine ⟨(x, y), ?_⟩
  by_contra hne
  obtain ⟨q, hq_pr, hq_gcd⟩ := Nat.exists_prime_and_dvd hne
  have hqM : q ∈ M.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq_pr, hq_gcd.trans (Nat.gcd_dvd_right _ _), hM⟩
  have hqx : (q : ℤ) ∣ x - (rxy q).1 := by
    have hsplit : x - (rxy q).1 = (e q * (rxy q).1 - (rxy q).1) +
        ∑ r ∈ M.primeFactors.erase q, e r * (rxy r).1 := by
      dsimp only [x]
      rw [← Finset.add_sum_erase M.primeFactors (fun r ↦ e r * (rxy r).1) hqM]; ring
    rw [hsplit]
    exact dvd_add (by convert dvd_mul_of_dvd_left (he_self q hqM) (-(rxy q).1) using 1; ring)
      (Finset.dvd_sum fun r hr ↦ dvd_mul_of_dvd_left
        (he_other q hqM r (Finset.mem_erase.mp hr).2 (Finset.mem_erase.mp hr).1) _)
  have hqy : (q : ℤ) ∣ y - (rxy q).2 := by
    have hsplit : y - (rxy q).2 = (e q * (rxy q).2 - (rxy q).2) +
        ∑ r ∈ M.primeFactors.erase q, e r * (rxy r).2 := by
      dsimp only [y]
      rw [← Finset.add_sum_erase M.primeFactors (fun r ↦ e r * (rxy r).2) hqM]; ring
    rw [hsplit]
    exact dvd_add (by convert dvd_mul_of_dvd_left (he_self q hqM) (-(rxy q).2) using 1; ring)
      (Finset.dvd_sum fun r hr ↦ dvd_mul_of_dvd_left
        (he_other q hqM r (Finset.mem_erase.mp hr).2 (Finset.mem_erase.mp hr).1) _)
  have heval_diff : (q : ℤ) ∣ f.eval x y - f.eval (rxy q).1 (rxy q).2 := by
    obtain ⟨dx, hdx⟩ := hqx
    obtain ⟨dy, hdy⟩ := hqy
    refine ⟨f.a * dx * (x + (rxy q).1) + f.b * (dx * y + (rxy q).1 * dy) +
      f.c * dy * (y + (rxy q).2), ?_⟩
    simp only [eval_def]
    linear_combination (f.a * (x + (rxy q).1) + f.b * y) * hdx +
      (f.b * (rxy q).1 + f.c * (y + (rxy q).2)) * hdy
  have hq_eval : (q : ℤ) ∣ f.eval x y :=
    Int.ofNat_dvd_left.mpr (hq_gcd.trans (Nat.gcd_dvd_left _ _))
  exact hxy q hqM (by convert dvd_sub hq_eval heval_diff using 1; ring)

private lemma smul_eval (γ : SL(2, ℤ)) (f : BinaryQuadraticForm ℤ) (u v : ℤ) :
    (γ • f).eval u v = f.eval (γ 1 1 * u - γ 0 1 * v) (-γ 1 0 * u + γ 0 0 * v) := by
  simp only [eval_def, BinaryQuadraticForm.smul_a, BinaryQuadraticForm.smul_b,
    BinaryQuadraticForm.smul_c]
  ring

private lemma exists_smul_a_coprime_of_isPrimitive {f : BinaryQuadraticForm ℤ}
    (hf : f.IsPrimitive) {M : ℕ} (hM : M ≠ 0) :
    ∃ γ : SL(2, ℤ), Int.gcd (γ • f).a M = 1 := by
  obtain ⟨⟨x, y⟩, hxy⟩ := exists_eval_coprime_of_isPrimitive hf hM
  by_cases hzero : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hzero
    simp only [eval_def, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
      Int.gcd_zero_left] at hxy
    have hM1 : M = 1 := by simpa using hxy
    exact ⟨1, by simp [hM1]⟩
  · have hg_pos : 0 < Int.gcd x y := Int.gcd_pos_iff.mpr (not_and_or.mp hzero)
    set g : ℕ := Int.gcd x y
    obtain ⟨x', hx'⟩ := Int.gcd_dvd_left (a := x) (b := y)
    obtain ⟨y', hy'⟩ := Int.gcd_dvd_right (a := x) (b := y)
    have hx_eq : x = (g : ℤ) * x' := hx'
    have hy_eq : y = (g : ℤ) * y' := hy'
    have hcop' : Int.gcd x' y' = 1 := by
      have h := Int.gcd_div_gcd_div_gcd hg_pos
      have hx_div : x / (g : ℤ) = x' := by
        rw [hx_eq]; exact Int.mul_ediv_cancel_left x' (Int.natCast_ne_zero.mpr hg_pos.ne')
      have hy_div : y / (g : ℤ) = y' := by
        rw [hy_eq]; exact Int.mul_ediv_cancel_left y' (Int.natCast_ne_zero.mpr hg_pos.ne')
      change Int.gcd (x / (g : ℤ)) (y / (g : ℤ)) = 1 at h
      rwa [hx_div, hy_div] at h
    have heval_eq : f.eval x y = (g : ℤ) ^ 2 * f.eval x' y' := by
      simp only [eval_def]
      rw [hx_eq, hy_eq]
      ring
    have hcop_eval' : Int.gcd (f.eval x' y') M = 1 := by
      rw [heval_eq] at hxy
      exact Nat.eq_one_of_dvd_one
        (hxy ▸ Nat.gcd_dvd_gcd_of_dvd_left _
          (Int.natAbs_dvd_natAbs.mpr ⟨(g : ℤ) ^ 2, mul_comm _ _⟩))
    have hbez := Int.gcd_eq_gcd_ab x' y'
    rw [hcop', Nat.cast_one] at hbez
    let γ : SL(2, ℤ) := ⟨!![Int.gcdA x' y', Int.gcdB x' y'; -y', x'], by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one]
      linear_combination -hbez⟩
    refine ⟨γ, ?_⟩
    have ha_eq : (γ • f).a = f.eval x' y' := by
      have h1 : (γ • f).a = (γ • f).eval 1 0 := by simp [eval_def]
      rw [h1, smul_eval]
      simp [γ]
    rwa [ha_eq]

private lemma four_mul_a_mul_eval_eq {f : BinaryQuadraticForm ℤ} {p : ℕ}
    (hd : f.discrim = -((24 * p : ℕ) : ℤ)) (x y : ℤ) :
    4 * f.a * f.eval x y = (2 * f.a * x + f.b * y) ^ 2 + 24 * (p : ℤ) * y ^ 2 := by
  have hd' : f.b ^ 2 - 4 * f.a * f.c = -(24 * (p : ℤ)) := by
    simpa [discrim_def, discrim] using hd
  simp only [eval_def]
  linear_combination -y ^ 2 * hd'

private lemma chi_eq_of_four_mul_a_mul_eval {f : BinaryQuadraticForm ℤ} {p : ℕ}
    (hp_odd : p % 2 = 1) (hd : f.discrim = -((24 * p : ℕ) : ℤ))
    (ha_cop : Int.gcd f.a (6 * p) = 1) {x y : ℤ}
    (hm_cop : Int.gcd (f.eval x y) (6 * p) = 1) :
    chiNegThree (f.eval x y) = chiNegThree f.a ∧
      chiEven p (f.eval x y) = chiEven p f.a := by
  set m := f.eval x y
  set U := 2 * f.a * x + f.b * y
  have hid := four_mul_a_mul_eval_eq hd x y
  change 4 * f.a * m = U ^ 2 + 24 * (p : ℤ) * y ^ 2 at hid
  have ha3 : f.a % 3 ≠ 0 := fun h ↦ by
    have : 3 ∣ Int.gcd f.a (6 * p) :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero h))
        ⟨2 * p, by rw [Int.natAbs_mul, Int.natAbs_natCast]; change 6 * p = 3 * (2 * p); ring⟩
    omega
  have hm3 : m % 3 ≠ 0 := fun h ↦ by
    have : 3 ∣ Int.gcd m (6 * p) :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero h))
        ⟨2 * p, by rw [Int.natAbs_mul, Int.natAbs_natCast]; change 6 * p = 3 * (2 * p); ring⟩
    omega
  have ha2 : f.a % 2 = 1 := by
    by_contra h
    have : 2 ∣ Int.gcd f.a (6 * p) :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp (by omega))
        ⟨3 * p, by rw [Int.natAbs_mul, Int.natAbs_natCast]; change 6 * p = 2 * (3 * p); ring⟩
    omega
  have hm2 : m % 2 = 1 := by
    by_contra h
    have : 2 ∣ Int.gcd m (6 * p) :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp (by omega))
        ⟨3 * p, by rw [Int.natAbs_mul, Int.natAbs_natCast]; change 6 * p = 2 * (3 * p); ring⟩
    omega
  have hU3 : U % 3 ≠ 0 := fun h ↦ by
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    have : (3 : ℤ) ∣ 4 * f.a * m :=
      ⟨3 * k ^ 2 + 8 * (p : ℤ) * y ^ 2, by linear_combination hid + (U + 3 * k) * hk⟩
    have h4am3 : (4 * f.a * m) % 3 = 0 := Int.emod_eq_zero_of_dvd this
    have hprod3 : ((f.a % 3) * (m % 3)) % 3 = 0 := by
      have : (4 * f.a * m) % 3 = (4 % 3 * ((f.a % 3) * (m % 3) % 3)) % 3 := by
        rw [mul_assoc, Int.mul_emod 4, Int.mul_emod f.a m]
      norm_num at this; omega
    have := Int.emod_nonneg f.a (by decide : (3 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos f.a (by decide : (0 : ℤ) < 3)
    have := Int.emod_nonneg m (by decide : (3 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 3)
    interval_cases h1 : f.a % 3 <;> interval_cases h2 : m % 3
    all_goals simp only [ne_eq, not_true_eq_false] at ha3 hm3
    all_goals revert hprod3; decide
  have hU2 : (2 : ℤ) ∣ U := by
    have h4U : (4 : ℤ) ∣ U ^ 2 := ⟨f.a * m - 6 * (p : ℤ) * y ^ 2, by linarith⟩
    exact Int.prime_two.dvd_of_dvd_pow (n := 2) (dvd_trans (by decide : (2 : ℤ) ∣ 4) h4U)
  obtain ⟨W, hW⟩ := hU2
  have hid2 : f.a * m = W ^ 2 + 6 * (p : ℤ) * y ^ 2 := by
    rw [hW] at hid; linarith
  have hW2 : W % 2 = 1 := by
    have ham2 : (f.a * m) % 2 = 1 := by rw [Int.mul_emod, ha2, hm2]; decide
    have h6py : (6 * (p : ℤ) * y ^ 2) % 2 = 0 :=
      Int.emod_eq_zero_of_dvd ⟨3 * (p : ℤ) * y ^ 2, by ring⟩
    rw [hid2] at ham2
    rcases Int.emod_two_eq_zero_or_one W with hW0 | hW1
    · rw [sq, Int.add_emod, Int.mul_emod W W, hW0, h6py] at ham2; norm_num at ham2
    · exact hW1
  have hchi3_4 : chiNegThree 4 = 0 := by simp [chiNegThree]
  have h4a3 : (4 * f.a) % 3 ≠ 0 := by omega
  have hchi3 := chiNegThree_mul h4a3 hm3
  rw [chiNegThree_mul (by decide : (4 : ℤ) % 3 ≠ 0) ha3, hchi3_4, zero_add] at hchi3
  have hzero3 : chiNegThree (4 * f.a * m) = 0 := by
    rw [hid]; exact chiNegThree_sq_add_twentyFour_mul hU3
  have hchi8 := chiEven_mul p ha2 hm2
  have hzero8 : chiEven p (f.a * m) = 0 := by
    rw [hid2]; exact chiEven_sq_add_six_mul hp_odd hW2
  refine ⟨?_, ?_⟩
  · have : chiNegThree f.a + chiNegThree m = 0 := hchi3.symm.trans hzero3
    exact (CharTwo.add_eq_zero.mp this).symm
  · have : chiEven p f.a + chiEven p m = 0 := hchi8.symm.trans hzero8
    exact (CharTwo.add_eq_zero.mp this).symm

private noncomputable def formGenusChar (p : ℕ) (f : BinaryQuadraticForm ℤ) :
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := by
  classical
  exact if h : f.IsPrimitive ∧ 6 * p ≠ 0 then
    let xy := Classical.choose (exists_eval_coprime_of_isPrimitive h.1 h.2)
    (Multiplicative.ofAdd (chiNegThree (f.eval xy.1 xy.2)),
      Multiplicative.ofAdd (chiEven p (f.eval xy.1 xy.2)))
  else 1

private lemma formGenusChar_eq_of_eval_coprime {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime 6 p) {f : BinaryQuadraticForm ℤ}
    (hd : f.discrim = -((24 * p : ℕ) : ℤ)) (hf : f.IsPrimitive) {x y : ℤ}
    (hm : Int.gcd (f.eval x y) (6 * p) = 1) :
    formGenusChar p f =
      (Multiplicative.ofAdd (chiNegThree (f.eval x y)),
        Multiplicative.ofAdd (chiEven p (f.eval x y))) := by
  obtain ⟨_, hp_odd, _, _⟩ := prime_coprime_six_props hp hcop
  have h6p0 : 6 * p ≠ 0 := by have := hp.ne_zero; omega
  have hcond : f.IsPrimitive ∧ 6 * p ≠ 0 := ⟨hf, h6p0⟩
  unfold formGenusChar
  rw [dite_eq_left hcond]
  set xy₀ := Classical.choose (exists_eval_coprime_of_isPrimitive hf h6p0)
  have hxy₀ : Int.gcd (f.eval xy₀.1 xy₀.2) (6 * p) = 1 :=
    Classical.choose_spec (exists_eval_coprime_of_isPrimitive hf h6p0)
  obtain ⟨γ, hγ⟩ := exists_smul_a_coprime_of_isPrimitive hf h6p0
  have hdγ : (γ • f).discrim = -((24 * p : ℕ) : ℤ) := (discrim_smul γ f).trans hd
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
  have heval_eq : ∀ u v : ℤ, ∃ u' v' : ℤ, (γ • f).eval u' v' = f.eval u v := fun u v ↦ by
    refine ⟨γ 0 0 * u + γ 0 1 * v, γ 1 0 * u + γ 1 1 * v, ?_⟩
    rw [smul_eval]
    congr 1
    · linear_combination u * hdet
    · linear_combination v * hdet
  obtain ⟨u₀, v₀, hu₀⟩ := heval_eq xy₀.1 xy₀.2
  obtain ⟨u, v, hu⟩ := heval_eq x y
  have h0 := chi_eq_of_four_mul_a_mul_eval hp_odd hdγ hγ (hu₀.symm ▸ hxy₀)
  have h1 := chi_eq_of_four_mul_a_mul_eval hp_odd hdγ hγ (hu.symm ▸ hm)
  rw [hu₀] at h0; rw [hu] at h1
  ext <;> simp [h0.1, h1.1, h0.2, h1.2]

private lemma formGenusChar_eq_of_a_coprime {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime 6 p) {f : BinaryQuadraticForm ℤ}
    (hd : f.discrim = -((24 * p : ℕ) : ℤ)) (hf : f.IsPrimitive)
    (ha : Int.gcd f.a (6 * p) = 1) :
    formGenusChar p f =
      (Multiplicative.ofAdd (chiNegThree f.a), Multiplicative.ofAdd (chiEven p f.a)) := by
  have heval10 : f.eval 1 0 = f.a := by simp [eval_def]
  have h := formGenusChar_eq_of_eval_coprime hp hcop hd hf (by rw [heval10]; exact ha)
  rwa [heval10] at h

private lemma formGenusChar_smul {p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime 6 p)
    (γ : SL(2, ℤ)) {f : BinaryQuadraticForm ℤ}
    (hd : f.discrim = -((24 * p : ℕ) : ℤ)) (hf : f.IsPrimitive) :
    formGenusChar p (γ • f) = formGenusChar p f := by
  have h6p0 : 6 * p ≠ 0 := by have := hp.ne_zero; omega
  obtain ⟨⟨x, y⟩, hxy⟩ :=
    exists_eval_coprime_of_isPrimitive ((isPrimitive_smul_iff f γ).mpr hf) h6p0
  rw [formGenusChar_eq_of_eval_coprime hp hcop ((discrim_smul γ f).trans hd)
    ((isPrimitive_smul_iff f γ).mpr hf) hxy, smul_eval]
  rw [smul_eval] at hxy
  exact (formGenusChar_eq_of_eval_coprime hp hcop hd hf hxy).symm

private noncomputable def genusChar {p : ℕ} [NeZero (24 * p)]
    [Fact ((-((24 * p : ℕ) : ℤ)) % 4 = 0 ∨ (-((24 * p : ℕ) : ℤ)) % 4 = 1)]
    (hp : p.Prime) (hcop : Nat.Coprime 6 p) :
    PosDefProperClass (24 * p) →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := by
  have h6p0 : 6 * p ≠ 0 := by have := hp.ne_zero; omega
  obtain ⟨_, hp_odd, _, _⟩ := prime_coprime_six_props hp hcop
  refine
    { toFun := Quotient.lift (fun f ↦ formGenusChar p f.1) fun f₁ f₂ hrel ↦ ?_
      map_one' := ?_
      map_mul' := fun c₁ c₂ ↦ ?_ }
  · obtain ⟨γ, hγ⟩ := mem_orbit_iff.mp (orbitRel_apply.mp hrel)
    have hf₂ := (mem_posDef_inf_primitiveForms (24 * p)).mp f₂.2
    rw [← congrArg Subtype.val hγ]
    exact formGenusChar_smul hp hcop γ hf₂.1 hf₂.2.2
  · rw [one_posDefProperClass_eq, Quotient.lift_mk]
    have hpf := (mem_posDef_inf_primitiveForms (24 * p)).mp
      (principalForm_mem_posDef_inf_primitiveForms (24 * p) Fact.out)
    have ha1 : (principalForm (-((24 * p : ℕ) : ℤ))).a = 1 := principalForm_a _
    rw [formGenusChar_eq_of_a_coprime hp hcop hpf.1 hpf.2.2 (by simp),
      ha1, chiNegThree_one, chiEven_one]
    rfl
  · induction c₁ using Quotient.inductionOn with | h f₁ =>
    induction c₂ using Quotient.inductionOn with | h f₂ =>
    have hf₁ := (mem_posDef_inf_primitiveForms (24 * p)).mp f₁.2
    have hf₂ := (mem_posDef_inf_primitiveForms (24 * p)).mp f₂.2
    obtain ⟨γ₁, hγ₁⟩ := exists_smul_a_coprime_of_isPrimitive hf₁.2.2 h6p0
    set g₁ : ↥(posDef (24 * p) ⊓ primitiveForms (-((24 * p : ℕ) : ℤ))) := γ₁ • f₁
    have hg₁_cop : Int.gcd g₁.1.a (6 * p) = 1 := hγ₁
    have hg₁_pos : 0 < g₁.1.a := ((mem_posDef_inf_primitiveForms (24 * p)).mp g₁.2).2.1
    have hg₁_a_ne0 : g₁.1.a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hg₁_pos.ne'
    obtain ⟨γ₂, hγ₂⟩ := exists_smul_a_coprime_of_isPrimitive hf₂.2.2
      (mul_ne_zero h6p0 hg₁_a_ne0)
    set g₂ : ↥(posDef (24 * p) ⊓ primitiveForms (-((24 * p : ℕ) : ℤ))) := γ₂ • f₂
    have hq₁ : (Quotient.mk _ f₁ : PosDefProperClass (24 * p)) = Quotient.mk _ g₁ :=
      orbitRel.Quotient.quotient_smul_eq.symm
    have hq₂ : (Quotient.mk _ f₂ : PosDefProperClass (24 * p)) = Quotient.mk _ g₂ :=
      orbitRel.Quotient.quotient_smul_eq.symm
    have hg₂_cop6p : Int.gcd g₂.1.a (6 * p) = 1 := by
      refine Nat.eq_one_of_dvd_one ?_
      rw [← hγ₂]; exact Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_mul_right _ _)
    have hg₁₂_cop : Int.gcd g₁.1.a g₂.1.a = 1 := by
      have h : Int.gcd g₂.1.a g₁.1.a.natAbs = 1 := by
        refine Nat.eq_one_of_dvd_one ?_
        rw [← hγ₂]; exact Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_mul_left _ _)
      rw [Int.gcd_comm, Int.gcd_eq_natAbs_gcd_natAbs]
      simpa [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_abs] using h
    have hunited : IsDirichletUnited g₁.1 g₂.1 := by
      rw [isDirichletUnited_iff]
      exact ⟨hg₁_pos.ne', ((mem_posDef_inf_primitiveForms (24 * p)).mp g₂.2).2.1.ne',
        ((mem_posDef_inf_primitiveForms (24 * p)).mp g₁.2).1.trans
          ((mem_posDef_inf_primitiveForms (24 * p)).mp g₂.2).1.symm,
        by simp [hg₁₂_cop]⟩
    rw [hq₁, hq₂, mul_posDefProperClass_mk_eq_unitedComp (24 * p) g₁ g₂ hunited,
      Quotient.lift_mk, Quotient.lift_mk, Quotient.lift_mk]
    have hg₁_mem := (mem_posDef_inf_primitiveForms (24 * p)).mp g₁.2
    have hg₂_mem := (mem_posDef_inf_primitiveForms (24 * p)).mp g₂.2
    have hcomp_mem := (mem_posDef_inf_primitiveForms (24 * p)).mp
      (unitedComp_mem_posDef_inf_primitiveForms (24 * p) hunited)
    have hcomp_cop : Int.gcd (unitedComp g₁.1 g₂.1).a (6 * p) = 1 := by
      rw [unitedComp_a, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_mul]
      rw [Nat.Coprime.gcd_mul_left_cancel g₂.1.a.natAbs
        (show Nat.Coprime g₁.1.a.natAbs (6 * (p : ℤ)).natAbs from by
          simpa [Nat.Coprime, Int.gcd_eq_natAbs_gcd_natAbs] using hg₁_cop)]
      simpa [Int.gcd_eq_natAbs_gcd_natAbs] using hg₂_cop6p
    rw [formGenusChar_eq_of_a_coprime hp hcop hcomp_mem.1 hcomp_mem.2.2 hcomp_cop,
      formGenusChar_eq_of_a_coprime hp hcop hg₁_mem.1 hg₁_mem.2.2 hg₁_cop,
      formGenusChar_eq_of_a_coprime hp hcop hg₂_mem.1 hg₂_mem.2.2 hg₂_cop6p,
      unitedComp_a]
    have ha₁_3 : g₁.1.a % 3 ≠ 0 := fun h ↦ by
      have : 3 ∣ Int.gcd g₁.1.a (6 * p) :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero h))
          ⟨2 * p, by rw [Int.natAbs_mul, Int.natAbs_natCast]; change 6 * p = 3 * (2 * p); ring⟩
      omega
    have ha₂_3 : g₂.1.a % 3 ≠ 0 := fun h ↦ by
      have : 3 ∣ Int.gcd g₂.1.a (6 * p) :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero h))
          ⟨2 * p, by rw [Int.natAbs_mul, Int.natAbs_natCast]; change 6 * p = 3 * (2 * p); ring⟩
      omega
    have ha₁_2 : g₁.1.a % 2 = 1 := by
      by_contra h
      have : 2 ∣ Int.gcd g₁.1.a (6 * p) :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp (by omega))
          ⟨3 * p, by rw [Int.natAbs_mul, Int.natAbs_natCast]; change 6 * p = 2 * (3 * p); ring⟩
      omega
    have ha₂_2 : g₂.1.a % 2 = 1 := by
      by_contra h
      have : 2 ∣ Int.gcd g₂.1.a (6 * p) :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp (by omega))
          ⟨3 * p, by rw [Int.natAbs_mul, Int.natAbs_natCast]; change 6 * p = 2 * (3 * p); ring⟩
      omega
    ext
    · exact congrArg Multiplicative.ofAdd (chiNegThree_mul ha₁_3 ha₂_3)
    · exact congrArg Multiplicative.ofAdd (chiEven_mul p ha₁_2 ha₂_2)

/-! #### Surjectivity of `genusChar` via Dirichlet's theorem on primes in AP -/

private lemma exists_nonsquare_zmod_prime {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    ∃ r : (ZMod p)ˣ, ¬ IsSquare (r : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra! hall
  let sqHom : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom 2
  have hsurj : Function.Surjective sqHom := fun u ↦ by
    obtain ⟨x, hx⟩ := hall u
    have hx_ne0 : x ≠ 0 := fun h ↦ by subst h; simp at hx
    refine ⟨Units.mk0 x hx_ne0, Units.ext ?_⟩
    simpa [sqHom, sq] using hx.symm
  have hlagrange := Subgroup.card_mul_index sqHom.ker
  have hidx : sqHom.ker.index = Nat.card (ZMod p)ˣ :=
    (Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv).trans
      (by rw [MonoidHom.range_eq_top.mpr hsurj]
          exact Nat.card_congr (Equiv.Set.univ (ZMod p)ˣ))
  rw [hidx] at hlagrange
  have hpos : 0 < Nat.card (ZMod p)ˣ := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  have hker_eq1 : Nat.card sqHom.ker = 1 :=
    Nat.eq_of_mul_eq_mul_right hpos (hlagrange.trans (one_mul _).symm)
  have hneg1_mem : (-1 : (ZMod p)ˣ) ∈ sqHom.ker := by
    rw [MonoidHom.mem_ker, powMonoidHom_apply]; ext; simp
  have hneg1_eq1 : (-1 : (ZMod p)ˣ) = 1 := by
    have : Subsingleton sqHom.ker := Finite.card_le_one_iff_subsingleton.mp hker_eq1.le
    exact congrArg Subtype.val (Subsingleton.elim ⟨-1, hneg1_mem⟩ ⟨1, sqHom.ker.one_mem⟩)
  have h2eq0 : (2 : ZMod p) = 0 := by
    have := congrArg Units.val hneg1_eq1; simp at this; linear_combination -this
  have hp_le2 : p ≤ 2 :=
    Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2eq0))
  have hp2 : 2 ≤ p := hp.two_le
  omega

private lemma exists_form_genusChar_eq_zero_one {p : ℕ} [NeZero (24 * p)]
    [Fact ((-((24 * p : ℕ) : ℤ)) % 4 = 0 ∨ (-((24 * p : ℕ) : ℤ)) % 4 = 1)]
    (hp : p.Prime) (hcop : Nat.Coprime 6 p) :
    ∃ c : PosDefProperClass (24 * p),
      genusChar hp hcop c = (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hp5, hp_odd, _, _⟩ := prime_coprime_six_props hp hcop
  obtain ⟨r, hr_nsq⟩ := exists_nonsquare_zmod_prime hp hp_odd
  have hcop24p : Nat.Coprime 24 p := by
    rw [show (24 : ℕ) = 2 ^ 3 * 3 from rfl]
    refine Nat.Coprime.mul_left (Nat.Coprime.pow_left 3 ?_) ?_
    · exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)
    · exact Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr (by
        intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega)
  let eCRT := ZMod.chineseRemainder hcop24p
  let u24 : (ZMod 24)ˣ := Units.mkOfMulEqOne 13 13 (by decide)
  have ha_unit : IsUnit (eCRT.symm ((u24 : ZMod 24), (r : ZMod p))) :=
    ⟨⟨eCRT.symm ((u24 : ZMod 24), (r : ZMod p)),
      eCRT.symm (((u24⁻¹ : (ZMod 24)ˣ) : ZMod 24), ((r⁻¹ : (ZMod p)ˣ) : ZMod p)),
      by rw [← map_mul, Prod.mk_mul_mk, Units.mul_inv, Units.mul_inv]; exact map_one eCRT.symm,
      by
        rw [← map_mul, Prod.mk_mul_mk, Units.inv_mul, Units.inv_mul]
        exact map_one eCRT.symm⟩, rfl⟩
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ := Nat.forall_exists_prime_gt_and_eq_mod ha_unit (24 * p)
  have hq24_zmod : (q : ZMod 24) = (13 : ZMod 24) := by
    have := congrArg (fun x : ZMod (24 * p) ↦ (eCRT x).1) hq_mod
    simpa [u24, eCRT] using this
  have hqp_zmod : (q : ZMod p) = (r : ZMod p) := by
    have := congrArg (fun x : ZMod (24 * p) ↦ (eCRT x).2) hq_mod
    simpa [eCRT] using this
  have hq_mod24 : q % 24 = 13 := by
    have h13 : (13 : ZMod 24).val = 13 := rfl
    have := congrArg ZMod.val hq24_zmod
    simpa [ZMod.val_natCast, h13] using this
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  have hq_mod4 : q % 4 = 1 := by omega
  have hq_mod8 : q % 8 = 5 := by omega
  have hq_mod3 : q % 3 = 1 := by omega
  have hJ_qp : J((q : ℤ) | p) = -1 := by
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
    simpa [hqp_zmod] using hr_nsq
  have hJ_neg6_q : J((-6 : ℤ) | q) = -1 := by
    rw [show (-6 : ℤ) = (-1) * 2 * 3 by ring, jacobiSym.mul_left, jacobiSym.mul_left,
      jacobiSym.at_neg_one hq_odd, jacobiSym.at_two hq_odd,
      ZMod.χ₄_nat_one_mod_four hq_mod4, ZMod.χ₈_nat_eq_if_mod_eight,
      show J((3 : ℤ) | q) = J(((3 : ℕ) : ℤ) | q) from rfl,
      jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) hq_mod4]
    have hJ3 : J((q : ℤ) | 3) = 1 := by
      have hq_mod3Z : (q : ℤ) % ((3 : ℕ) : ℤ) = 1 := by exact_mod_cast hq_mod3
      rw [jacobiSym.mod_left, hq_mod3Z]; exact jacobiSym.one_left 3
    have hq_mod2 : q % 2 = 1 := by omega
    simp [hq_mod2, hq_mod8, hJ3]
  have hJ_neg6p_q : J((-((6 * p : ℕ) : ℤ)) | q) = 1 := by
    rw [Nat.cast_mul, Nat.cast_ofNat,
      show -((6 : ℤ) * (p : ℤ)) = (-6 : ℤ) * (p : ℤ) by ring, jacobiSym.mul_left,
      hJ_neg6_q, jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr hp_odd) hq_mod4,
      hJ_qp]
    ring
  have : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨β₀, hβ₀⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ_neg6p_q
  let β : ℤ := (β₀.val : ℤ)
  have hq_dvd : (q : ℤ) ∣ β ^ 2 + 6 * (p : ℤ) := by
    have hz : ((β ^ 2 + 6 * (p : ℤ) : ℤ) : ZMod q) = 0 := by
      push_cast
      have h1 : (β : ZMod q) = β₀ := by simp [β]
      rw [h1, sq, ← hβ₀]; push_cast; ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz
  set c_coeff : ℤ := (6 * (p : ℤ) + β ^ 2) / (q : ℤ)
  have hc_mul : (q : ℤ) * c_coeff = 6 * (p : ℤ) + β ^ 2 :=
    Int.mul_ediv_cancel' (by simpa [add_comm] using hq_dvd)
  let g : BinaryQuadraticForm ℤ := ⟨(q : ℤ), 2 * β, c_coeff⟩
  have hg_disc : g.discrim = -((24 * p : ℕ) : ℤ) := by
    simp only [g, discrim_def, discrim, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination -4 * hc_mul
  have hg_prim : g.IsPrimitive := by
    rw [isPrimitive_iff, content_def]
    dsimp [g]
    by_contra hne
    obtain ⟨r, hr_pr, hr_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hr_q : r = q := (Nat.prime_dvd_prime_iff_eq hr_pr hq_prime).mp
      (hr_dvd.trans (Nat.gcd_dvd_left _ _))
    subst r
    have hq_2b : (q : ℤ) ∣ 2 * β := Int.ofNat_dvd_left.mpr
      ((hr_dvd.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _))
    have hq_c : (q : ℤ) ∣ c_coeff := Int.ofNat_dvd_left.mpr
      ((hr_dvd.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_right _ _))
    have hq_b : (q : ℤ) ∣ β :=
      ((Int.prime_iff_natAbs_prime.mpr (by simpa using hq_prime)).dvd_mul.mp hq_2b).resolve_left
        (fun h ↦ by have := Int.le_of_dvd (by decide) h; omega)
    have hq_6p : (q : ℤ) ∣ 6 * (p : ℤ) := by
      obtain ⟨k₁, hk₁⟩ := hq_c
      obtain ⟨k₂, hk₂⟩ := hq_b
      refine ⟨k₁ * (q : ℤ) - (q : ℤ) * k₂ ^ 2, ?_⟩
      calc 6 * (p : ℤ) = (q : ℤ) * c_coeff - β ^ 2 := by linear_combination -hc_mul
        _ = (q : ℤ) * (k₁ * (q : ℤ) - (q : ℤ) * k₂ ^ 2) := by rw [hk₁, hk₂]; ring
    have h6p_nat : q ∣ 6 * p :=
      Int.ofNat_dvd.mp (by simpa [Nat.cast_mul] using hq_6p)
    have hle : q ≤ 6 * p := Nat.le_of_dvd (by linarith) h6p_nat
    linarith
  have hg_mem : g ∈ posDef (24 * p) ⊓ primitiveForms (-((24 * p : ℕ) : ℤ)) :=
    (mem_posDef_inf_primitiveForms (24 * p)).2
      ⟨hg_disc, Int.natCast_pos.mpr hq_prime.pos, hg_prim⟩
  refine ⟨Quotient.mk _ ⟨g, hg_mem⟩, ?_⟩
  change formGenusChar p g = _
  have ha_cop : Int.gcd g.a (6 * p) = 1 := by
    dsimp [g]
    rw [show (6 : ℤ) * (p : ℤ) = ((6 * p : ℕ) : ℤ) by push_cast; rfl, Int.gcd_natCast_natCast]
    exact hq_prime.coprime_iff_not_dvd.mpr fun hdvd ↦
      absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  rw [formGenusChar_eq_of_a_coprime hp hcop hg_disc hg_prim ha_cop]
  have hq_mod3Z : (q : ℤ) % 3 = 1 := by exact_mod_cast hq_mod3
  have hq_mod8Z : (q : ℤ) % 8 = 5 := by exact_mod_cast hq_mod8
  ext <;> simp [g, chiNegThree, chiEven, hq_mod3Z, hq_mod8Z]

/-! #### Character values on the ambiguous forms and main congruence modulo 8 -/

private lemma gcd_add_mul_prime_six_mul_eq_one {p a b : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime 6 p) (ha_dvd6 : a ∣ 6)
    (hcop6 : Nat.Coprime (a + b * p) 6) :
    Int.gcd ((a : ℤ) + (b : ℤ) * (p : ℤ)) (6 * p) = 1 := by
  obtain ⟨hp5, _, _, _⟩ := prime_coprime_six_props hp hcop
  by_contra hne
  obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hq1 : (q : ℤ) ∣ (a : ℤ) + (b : ℤ) * (p : ℤ) :=
    Int.ofNat_dvd_left.mpr (hq_dvd.trans (Nat.gcd_dvd_left _ _))
  rcases hq_pr.dvd_mul.mp (hq_dvd.trans (Nat.gcd_dvd_right _ _)) with hq6 | hqp
  · exact hq_pr.not_dvd_one
      (hcop6.gcd_eq_one ▸ Nat.dvd_gcd (hq_dvd.trans (Nat.gcd_dvd_left _ _)) hq6)
  · have hpq : q = p := (Nat.prime_dvd_prime_iff_eq hq_pr hp).mp hqp
    subst hpq
    have hdiv := Int.mul_ediv_cancel' hq1
    have hpa : (q : ℤ) ∣ (a : ℤ) :=
      ⟨((a : ℤ) + (b : ℤ) * (q : ℤ)) / (q : ℤ) - (b : ℤ), by
        have hsub : (q : ℤ) * (((a : ℤ) + (b : ℤ) * (q : ℤ)) / (q : ℤ) - (b : ℤ)) =
            (q : ℤ) * (((a : ℤ) + (b : ℤ) * (q : ℤ)) / (q : ℤ)) - (b : ℤ) * (q : ℤ) := by ring
        rw [hsub, hdiv]; ring⟩
    have hq_dvd6 : q ∣ 6 := dvd_trans (Int.natCast_dvd_natCast.mp hpa) ha_dvd6
    rw [show (6 : ℕ) = 2 * 3 from rfl] at hq_dvd6
    rcases hq_pr.dvd_mul.mp hq_dvd6 with h2 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp h2; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_three).mp h3; omega

private lemma coprime_six_of_not_dvd_two_three {m : ℕ} (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) :
    Nat.Coprime m 6 :=
  Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr h2).symm)
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr h3).symm)

private noncomputable def ambClass {p : ℕ} [NeZero (24 * p)]
    (hp : p.Prime) (hcop : Nat.Coprime 6 p) (i : Fin 4) : PosDefProperClass (24 * p) :=
  Quotient.mk'' ⟨ambForm p i, mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms
    (mem_ambiguousReducedForms_iff.mp (ambForm_mem_ambiguousReducedForms hp hcop i)).1⟩

private lemma ambClass_sq_eq_one {p : ℕ} [NeZero (24 * p)]
    [Fact ((-((24 * p : ℕ) : ℤ)) % 4 = 0 ∨ (-((24 * p : ℕ) : ℤ)) % 4 = 1)]
    (hp : p.Prime) (hcop : Nat.Coprime 6 p) (i : Fin 4) :
    ambClass hp hcop i ^ 2 = 1 :=
  (sq_posDefProperClass_mk_eq_one_iff_isAmbiguousBoundary (24 * p)
    ⟨ambForm p i, (mem_ambiguousReducedForms_iff.mp
      (ambForm_mem_ambiguousReducedForms hp hcop i)).1⟩).mpr
    (isAmbiguousBoundary_iff.mpr (Or.inl (by fin_cases i <;> rfl)))

private lemma genusChar_ambClass_one {p : ℕ} [NeZero (24 * p)]
    [Fact ((-((24 * p : ℕ) : ℤ)) % 4 = 0 ∨ (-((24 * p : ℕ) : ℤ)) % 4 = 1)]
    (hp : p.Prime) (hcop : Nat.Coprime 6 p) :
    genusChar hp hcop (ambClass hp hcop 1) =
      (Multiplicative.ofAdd 1, Multiplicative.ofAdd (chiEven p (2 + 3 * (p : ℤ)))) := by
  obtain ⟨hp5, hp_odd, _, _⟩ := prime_coprime_six_props hp hcop
  have hmem := (mem_ambiguousReducedForms_iff.mp (ambForm_mem_ambiguousReducedForms hp hcop 1)).1
  obtain ⟨hd, -, hprim⟩ := (mem_primitiveReducedForms (by omega)).mp hmem
  have heval : (ambForm p 1).eval 1 1 = 2 + 3 * (p : ℤ) := by simp [ambForm, eval_def]
  have hcop_eval : Int.gcd ((ambForm p 1).eval 1 1) (6 * p) = 1 := by
    rw [heval]
    exact gcd_add_mul_prime_six_mul_eq_one (a := 2) (b := 3) hp hcop (by decide)
      (coprime_six_of_not_dvd_two_three (by omega) (by omega))
  change formGenusChar p (ambForm p 1) = _
  rw [formGenusChar_eq_of_eval_coprime hp hcop hd hprim hcop_eval, heval]
  have hm3 : (2 + 3 * (p : ℤ)) % 3 = 2 := by omega
  ext
  · simp only [chiNegThree, hm3]; norm_num
  · rfl

private lemma genusChar_ambClass_two_iff {p : ℕ} [NeZero (24 * p)]
    [Fact ((-((24 * p : ℕ) : ℤ)) % 4 = 0 ∨ (-((24 * p : ℕ) : ℤ)) % 4 = 1)]
    (hp : p.Prime) (hcop : Nat.Coprime 6 p) :
    genusChar hp hcop (ambClass hp hcop 2) = 1 ↔ p % 24 = 11 ∨ p % 24 = 23 := by
  obtain ⟨hp5, hp_odd, hp_mod3, hp_cases⟩ := prime_coprime_six_props hp hcop
  have hmem := (mem_ambiguousReducedForms_iff.mp (ambForm_mem_ambiguousReducedForms hp hcop 2)).1
  obtain ⟨hd, -, hprim⟩ := (mem_primitiveReducedForms (by omega)).mp hmem
  have heval : (ambForm p 2).eval 1 1 = 3 + 2 * (p : ℤ) := by simp [ambForm, eval_def]
  have hcop_eval : Int.gcd ((ambForm p 2).eval 1 1) (6 * p) = 1 := by
    rw [heval]
    exact gcd_add_mul_prime_six_mul_eq_one (a := 3) (b := 2) hp hcop (by decide)
      (coprime_six_of_not_dvd_two_three (by omega) (by omega))
  change formGenusChar p (ambForm p 2) = 1 ↔ _
  rw [formGenusChar_eq_of_eval_coprime hp hcop hd hprim hcop_eval, heval, Prod.ext_iff]
  simp only [Prod.fst_one, Prod.snd_one, ofAdd_eq_one, chiNegThree, chiEven]
  have hm3 : (3 + 2 * (p : ℤ)) % 3 = (3 + 2 * ((p % 24 : ℕ) : ℤ)) % 3 := by omega
  have hm8 : (3 + 2 * (p : ℤ)) % 8 = (3 + 2 * ((p % 24 : ℕ) : ℤ)) % 8 := by omega
  obtain ⟨q24, r24, hqr24, hr24⟩ : ∃ q24 r24, 24 * q24 + r24 = p ∧ r24 < 24 :=
    ⟨p / 24, p % 24, Nat.div_add_mod p 24, Nat.mod_lt p (by decide)⟩
  have hp24 : p % 24 = r24 := by omega
  have hp4 : p % 4 = (p % 24) % 4 := by rw [hp24]; omega
  rcases hp_cases with h | h | h | h | h | h | h | h <;>
    (have hp4' := hp4; rw [h] at hp4'; simp only [hm3, hm8, h, hp4']; norm_num)

private lemma genusChar_ambClass_three_iff {p : ℕ} [NeZero (24 * p)]
    [Fact ((-((24 * p : ℕ) : ℤ)) % 4 = 0 ∨ (-((24 * p : ℕ) : ℤ)) % 4 = 1)]
    (hp : p.Prime) (hcop : Nat.Coprime 6 p) :
    genusChar hp hcop (ambClass hp hcop 3) = 1 ↔ p % 24 = 1 ∨ p % 24 = 19 := by
  obtain ⟨hp5, hp_odd, hp_mod3, hp_cases⟩ := prime_coprime_six_props hp hcop
  have hmem := (mem_ambiguousReducedForms_iff.mp (ambForm_mem_ambiguousReducedForms hp hcop 3)).1
  obtain ⟨hd, -, hprim⟩ := (mem_primitiveReducedForms (by omega)).mp hmem
  have heval : (ambForm p 3).eval 1 1 = 6 + (p : ℤ) := by
    simp only [ambForm, eval_def, one_pow, mul_one, add_zero]
    have hsum : min 6 p + max 6 p = 6 + p := by
      rcases le_total 6 p with h | h <;> simp [h, add_comm]
    exact_mod_cast hsum
  have hcop_eval : Int.gcd ((ambForm p 3).eval 1 1) (6 * p) = 1 := by
    rw [heval]
    simpa using gcd_add_mul_prime_six_mul_eq_one (a := 6) (b := 1) hp hcop (by decide)
      (coprime_six_of_not_dvd_two_three (by omega) (by omega))
  change formGenusChar p (ambForm p 3) = 1 ↔ _
  rw [formGenusChar_eq_of_eval_coprime hp hcop hd hprim hcop_eval, heval, Prod.ext_iff]
  simp only [Prod.fst_one, Prod.snd_one, ofAdd_eq_one, chiNegThree, chiEven]
  have hm3 : (6 + (p : ℤ)) % 3 = (6 + ((p % 24 : ℕ) : ℤ)) % 3 := by omega
  have hm8 : (6 + (p : ℤ)) % 8 = (6 + ((p % 24 : ℕ) : ℤ)) % 8 := by omega
  obtain ⟨q24, r24, hqr24, hr24⟩ : ∃ q24 r24, 24 * q24 + r24 = p ∧ r24 < 24 :=
    ⟨p / 24, p % 24, Nat.div_add_mod p 24, Nat.mod_lt p (by decide)⟩
  have hp24 : p % 24 = r24 := by omega
  have hp4 : p % 4 = (p % 24) % 4 := by rw [hp24]; omega
  rcases hp_cases with h | h | h | h | h | h | h | h <;>
    (have hp4' := hp4; rw [h] at hp4'; simp only [hm3, hm8, h, hp4']; norm_num)

private lemma principalGenus_eq_genusChar_ker {p : ℕ} [NeZero (24 * p)]
    [Fact ((-((24 * p : ℕ) : ℤ)) % 4 = 0 ∨ (-((24 * p : ℕ) : ℤ)) % 4 = 1)]
    (hp : p.Prime) (hcop : Nat.Coprime 6 p) :
    principalGenus (24 * p) = (genusChar hp hcop).ker := by
  set χ := genusChar hp hcop
  have hle : principalGenus (24 * p) ≤ χ.ker := by
    rintro _ ⟨x, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
    have hsq : ∀ a : Multiplicative (ZMod 2), a ^ 2 = 1 := fun a ↦ by
      rw [← ofAdd_toAdd a, ← ofAdd_nsmul, two_nsmul, CharTwo.add_self_eq_zero, ofAdd_zero]
    exact Prod.ext (hsq (χ x).1) (hsq (χ x).2)
  obtain ⟨c₀, hc₀⟩ := exists_form_genusChar_eq_zero_one hp hcop
  have h2 := genusChar_ambClass_one hp hcop
  set c₂ : PosDefProperClass (24 * p) := ambClass hp hcop 1
  let e01 : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
    (Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2))
  have hne10 : (1 : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≠ e01 := fun h ↦ by
    have := congrArg (fun z ↦ Multiplicative.toAdd z.2) h; simp [e01] at this
  have hne12 : (1 : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≠ χ c₂ := fun h ↦ by
    have := congrArg (fun z ↦ Multiplicative.toAdd z.1) h; rw [h2] at this; simp at this
  have hne02 : e01 ≠ χ c₂ := fun h ↦ by
    have := congrArg (fun z ↦ Multiplicative.toAdd z.1) h; rw [h2] at this; simp [e01] at this
  have : Fintype χ.range := Fintype.ofFinite _
  set nr := Nat.card χ.range
  have hrange_ge3 : 3 ≤ nr := by
    dsimp [nr]; rw [Nat.card_eq_fintype_card]
    have hnodup : ([⟨1, ⟨1, map_one χ⟩⟩, ⟨e01, ⟨c₀, hc₀⟩⟩, ⟨χ c₂, ⟨c₂, rfl⟩⟩] :
        List χ.range).Nodup := by
      simp [Subtype.ext_iff, hne10, hne12, hne02]
    simpa using hnodup.length_le_card
  have hrange_dvd4 : nr ∣ 4 := by
    have h := Subgroup.card_subgroup_dvd_card χ.range
    have htot : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by
      rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rwa [htot] at h
  have hrange_eq4 : nr = 4 := by
    obtain ⟨k, hk2, hnr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show nr ∣ 2 ^ 2 from hrange_dvd4)
    interval_cases k <;> rw [hnr] at hrange_ge3 ⊢
    all_goals omega
  have hidx_ker : χ.ker.index = 4 :=
    (Nat.card_congr (QuotientGroup.quotientKerEquivRange χ).toEquiv).trans hrange_eq4
  have hcard_eq : Nat.card (principalGenus (24 * p)) = Nat.card χ.ker := by
    have h1 :=
      gauss_genus_class_number_factorization (isFundamentalDiscr_neg_twentyFour_mul hp hcop)
    rw [card_primeFactors_twentyFour_mul hp hcop, ← nat_card_posDefProperClass] at h1
    have h2 := Subgroup.card_mul_index χ.ker
    rw [hidx_ker] at h2
    omega
  exact Subgroup.eq_of_le_of_card_ge hle hcard_eq.ge

private lemma odd_natCard_principalGenus_twentyFour_mul_iff {p : ℕ} [NeZero (24 * p)]
    [Fact ((-((24 * p : ℕ) : ℤ)) % 4 = 0 ∨ (-((24 * p : ℕ) : ℤ)) % 4 = 1)]
    (hp : p.Prime) (hcop : Nat.Coprime 6 p) :
    Odd (Nat.card (principalGenus (24 * p))) ↔
      p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 13 ∨ p % 24 = 17 := by
  obtain ⟨hp5, _, _, hp_cases⟩ := prime_coprime_six_props hp hcop
  have hker_eq := principalGenus_eq_genusChar_ker hp hcop
  have : Fintype (principalGenus (24 * p)) := Fintype.ofFinite _
  have hodd_iff_no2 : Odd (Nat.card (principalGenus (24 * p))) ↔
      ∀ x ∈ principalGenus (24 * p), x ^ 2 = 1 → x = 1 := by
    rw [Nat.card_eq_fintype_card]
    refine ⟨fun ⟨m, hm⟩ x hx hx2 ↦ ?_, fun hno2 ↦ ?_⟩
    · have hpow :
          (⟨x, hx⟩ : principalGenus (24 * p)) ^ Fintype.card (principalGenus (24 * p)) = 1 :=
        pow_card_eq_one
      have hx_sub2 : (⟨x, hx⟩ : principalGenus (24 * p)) ^ 2 = 1 := Subtype.ext hx2
      rw [hm, pow_add, pow_mul, pow_one, hx_sub2, one_pow, one_mul] at hpow
      exact congrArg Subtype.val hpow
    · by_contra hnot
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card 2
        (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot))
      have hy2 : y.1 ^ 2 = 1 := congrArg Subtype.val (hy ▸ pow_orderOf_eq_one y)
      have hy1 : y.1 ≠ 1 := fun h ↦ by
        have hy_eq1 : y = 1 := Subtype.ext h
        rw [hy_eq1, orderOf_one] at hy; omega
      exact hy1 (hno2 y.1 y.2 hy2)
  rw [hodd_iff_no2]
  have h1_eq : (1 : PosDefProperClass (24 * p)) = ambClass hp hcop 0 := by
    rw [one_posDefProperClass_eq, ambClass, Quotient.mk''_eq_mk]
    congr 1; ext
    · exact principalForm_a _
    · rw [principalForm_b]; simp [ambForm]; omega
    · rw [principalForm_c]; simp only [ambForm]; omega
  constructor
  · intro hno2
    by_contra hnot
    have h11_or_1 : (p % 24 = 11 ∨ p % 24 = 23) ∨ (p % 24 = 1 ∨ p % 24 = 19) := by omega
    let r0 : primitiveReducedForms (24 * p) := ⟨ambForm p 0,
      (mem_ambiguousReducedForms_iff.mp (ambForm_mem_ambiguousReducedForms hp hcop 0)).1⟩
    rcases h11_or_1 with h2 | h3
    · let r2 : primitiveReducedForms (24 * p) := ⟨ambForm p 2,
        (mem_ambiguousReducedForms_iff.mp (ambForm_mem_ambiguousReducedForms hp hcop 2)).1⟩
      have hc_eq1 : (Quotient.mk''
          ⟨r2.1, mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms r2.2⟩ :
            PosDefProperClass (24 * p)) = Quotient.mk''
          ⟨r0.1, mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms r0.2⟩ := by
        change ambClass hp hcop 2 = ambClass hp hcop 0
        rw [← h1_eq]
        exact hno2 (ambClass hp hcop 2)
          (hker_eq ▸ (genusChar_ambClass_two_iff hp hcop).mpr h2) (ambClass_sq_eq_one hp hcop 2)
      have ha_eq := congrArg (fun f : primitiveReducedForms (24 * p) ↦ f.1.a)
        (posDefProperClass_mk_primitiveReducedForms_bijective.1 hc_eq1)
      simp [r0, r2, ambForm] at ha_eq
    · let r3 : primitiveReducedForms (24 * p) := ⟨ambForm p 3,
        (mem_ambiguousReducedForms_iff.mp (ambForm_mem_ambiguousReducedForms hp hcop 3)).1⟩
      have hc_eq1 : (Quotient.mk''
          ⟨r3.1, mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms r3.2⟩ :
            PosDefProperClass (24 * p)) = Quotient.mk''
          ⟨r0.1, mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms r0.2⟩ := by
        change ambClass hp hcop 3 = ambClass hp hcop 0
        rw [← h1_eq]
        exact hno2 (ambClass hp hcop 3)
          (hker_eq ▸ (genusChar_ambClass_three_iff hp hcop).mpr h3) (ambClass_sq_eq_one hp hcop 3)
      have ha_eq := congrArg (fun f : primitiveReducedForms (24 * p) ↦ f.1.a)
        (posDefProperClass_mk_primitiveReducedForms_bijective.1 hc_eq1)
      simp only [r0, r3, ambForm] at ha_eq; omega
  · intro hp_mod x hx hx2
    obtain ⟨f, rfl⟩ := posDefProperClass_mk_primitiveReducedForms_bijective.2 x
    have hamb : f.1 ∈ ambiguousReducedForms (24 * p) :=
      mem_ambiguousReducedForms_iff.mpr
        ⟨f.2, (sq_posDefProperClass_mk_eq_one_iff_isAmbiguousBoundary (24 * p) f).mp hx2⟩
    rw [ambiguousReducedForms_twentyFour_mul_eq hp hcop, Finset.mem_image] at hamb
    obtain ⟨i, -, hfi⟩ := hamb
    have hf_eq : f = ⟨ambForm p i, (mem_ambiguousReducedForms_iff.mp
        (ambForm_mem_ambiguousReducedForms hp hcop i)).1⟩ := Subtype.ext hfi.symm
    rw [hf_eq] at hx ⊢
    rw [hker_eq, MonoidHom.mem_ker] at hx
    fin_cases i
    · exact h1_eq.symm
    · change (genusChar hp hcop) (ambClass hp hcop 1) = 1 at hx
      rw [genusChar_ambClass_one hp hcop] at hx
      have hfst := congrArg (fun z ↦ Multiplicative.toAdd z.1) hx; simp at hfst
    · change (genusChar hp hcop) (ambClass hp hcop 2) = 1 at hx
      rw [genusChar_ambClass_two_iff hp hcop] at hx; omega
    · change (genusChar hp hcop) (ambClass hp hcop 3) = 1 at hx
      rw [genusChar_ambClass_three_iff hp hcop] at hx; omega

/-- **Exact class-number congruence modulo 8 for `ℚ(√(-6p))`** (repaired form of `main.tex`
`\eqref{h6p}`): for every prime `p` with `Nat.Coprime 6 p`,
`#(TauCeti.primitiveReducedForms (24 * p)) % 8` is `4` when `p % 24 ∈ {5, 7, 13, 17}` and `0`
otherwise. -/
theorem card_primitiveReducedForms_six_mul_prime_mod_eight {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime 6 p) :
    #(TauCeti.primitiveReducedForms (24 * p)) % 8 =
      if p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 13 ∨ p % 24 = 17 then 4 else 0 := by
  have : NeZero (24 * p) := ⟨by have := hp.ne_zero; omega⟩
  have hfund := isFundamentalDiscr_neg_twentyFour_mul hp hcop
  let _ : Fact ((-((24 * p : ℕ) : ℤ)) % 4 = 0 ∨ (-((24 * p : ℕ) : ℤ)) % 4 = 1) :=
    isFundamentalDiscr_neg_fact hfund
  have hfac := gauss_genus_class_number_factorization hfund
  rw [card_primeFactors_twentyFour_mul hp hcop] at hfac
  have hodd := odd_natCard_principalGenus_twentyFour_mul_iff hp hcop
  split_ifs with hcond
  · obtain ⟨k, hk⟩ := hodd.mpr hcond; omega
  · obtain ⟨k, hk⟩ := even_iff_two_dvd.mp
      (Nat.not_odd_iff_even.mp fun ho ↦ hcond (hodd.mp ho)); omega

/-- **Paper's congruence under `p ≡ 1 (mod 3)`**: when `p` is prime with `Nat.Coprime 6 p` and
`p % 3 = 1` (which holds whenever `2 * p ≡ 2 (mod 12)`),
`#(TauCeti.primitiveReducedForms (24 * p)) % 8 = if p % 8 = 5 ∨ p % 8 = 7 then 4 else 0`. -/
theorem card_primitiveReducedForms_six_mul_prime_mod_eight_of_mod_three_eq_one {p : ℕ}
    (hp : p.Prime) (hcop : Nat.Coprime 6 p) (hp3 : p % 3 = 1) :
    #(TauCeti.primitiveReducedForms (24 * p)) % 8 =
      if p % 8 = 5 ∨ p % 8 = 7 then 4 else 0 := by
  rw [card_primitiveReducedForms_six_mul_prime_mod_eight hp hcop]
  have hiff : (p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 13 ∨ p % 24 = 17) ↔
      (p % 8 = 5 ∨ p % 8 = 7) := by omega
  by_cases h : p % 8 = 5 ∨ p % 8 = 7
  · simp only [hiff.mpr h, h, ↓reduceIte]
  · have h' : ¬ (p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 13 ∨ p % 24 = 17) := fun hp24 ↦ h (hiff.mp hp24)
    simp only [h', h, ↓reduceIte]

/-- **Compiling counterexample to unconditioned `\eqref{h6p}` at `p = 17`**: `17` is prime with
`Nat.Coprime 6 17` and `17 % 8 = 1`, yet `#(TauCeti.primitiveReducedForms (24 * 17)) = 4`. -/
theorem erratum_h6p_counterexample_seventeen :
    Nat.Prime 17 ∧ Nat.Coprime 6 17 ∧
      #(TauCeti.primitiveReducedForms (24 * 17)) = 4 ∧ 17 % 8 = 1 := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  have heq : TauCeti.primitiveReducedForms (24 * 17) =
      {⟨1, 0, 102⟩, ⟨2, 0, 51⟩, ⟨3, 0, 34⟩, ⟨6, 0, 17⟩} := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, BinaryQuadraticForm.mk.injEq]
    constructor
    · intro hf
      obtain ⟨ha1, h3a, hlt, hle, k, hbk, hfac⟩ := primRed_four_mul_bounds (by decide : 102 ≠ 0) hf
      norm_num at h3a hfac
      have ha_le : a ≤ 11 := by nlinarith
      have hk_lo : -5 ≤ k := by omega
      have hk_hi : k ≤ 5 := by omega
      interval_cases a <;> interval_cases k <;> omega
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact mem_primRed_of_witness (by decide) (by norm_num)
          (isReducedForm_iff.mpr ⟨by simp, by decide, fun _ ↦ by decide⟩) (u := 1) (v := 0)
          (w := 0) (by norm_num)
      · exact mem_primRed_of_witness (by decide) (by norm_num)
          (isReducedForm_iff.mpr ⟨by simp, by decide, fun _ ↦ by decide⟩) (u := -25) (v := 0)
          (w := 1) (by norm_num)
      · exact mem_primRed_of_witness (by decide) (by norm_num)
          (isReducedForm_iff.mpr ⟨by simp, by decide, fun _ ↦ by decide⟩) (u := -11) (v := 0)
          (w := 1) (by norm_num)
      · exact mem_primRed_of_witness (by decide) (by norm_num)
          (isReducedForm_iff.mpr ⟨by simp, by decide, fun _ ↦ by decide⟩) (u := 3) (v := 0)
          (w := -1) (by norm_num)
  rw [heq]; simp

/-- **Compiling counterexample to unconditioned `\eqref{h6p}` at `p = 23`**: `23` is prime with
`Nat.Coprime 6 23` and `23 % 8 = 7`, yet `#(TauCeti.primitiveReducedForms (24 * 23)) = 8`. -/
theorem erratum_h6p_counterexample_twentyThree :
    Nat.Prime 23 ∧ Nat.Coprime 6 23 ∧
      #(TauCeti.primitiveReducedForms (24 * 23)) = 8 ∧ 23 % 8 = 7 := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  have heq : TauCeti.primitiveReducedForms (24 * 23) =
      {⟨1, 0, 138⟩, ⟨2, 0, 69⟩, ⟨3, 0, 46⟩, ⟨6, 0, 23⟩,
       ⟨7, -6, 21⟩, ⟨7, 6, 21⟩, ⟨11, -8, 14⟩, ⟨11, 8, 14⟩} := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, BinaryQuadraticForm.mk.injEq]
    constructor
    · intro hf
      obtain ⟨ha1, h3a, hlt, hle, k, hbk, hfac⟩ := primRed_four_mul_bounds (by decide : 138 ≠ 0) hf
      norm_num at h3a hfac
      have ha_le : a ≤ 13 := by nlinarith
      have hk_lo : -6 ≤ k := by omega
      have hk_hi : k ≤ 6 := by omega
      interval_cases a <;> interval_cases k <;> omega
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact mem_primRed_of_witness (by decide) (by norm_num)
          (isReducedForm_iff.mpr ⟨by simp, by decide, fun _ ↦ by decide⟩) (u := 1) (v := 0)
          (w := 0) (by norm_num)
      · exact mem_primRed_of_witness (by decide) (by norm_num)
          (isReducedForm_iff.mpr ⟨by simp, by decide, fun _ ↦ by decide⟩) (u := -34) (v := 0)
          (w := 1) (by norm_num)
      · exact mem_primRed_of_witness (by decide) (by norm_num)
          (isReducedForm_iff.mpr ⟨by simp, by decide, fun _ ↦ by decide⟩) (u := -15) (v := 0)
          (w := 1) (by norm_num)
      · exact mem_primRed_of_witness (by decide) (by norm_num)
          (isReducedForm_iff.mpr ⟨by simp, by decide, fun _ ↦ by decide⟩) (u := 4) (v := 0)
          (w := -1) (by norm_num)
      · exact mem_primRed_of_witness (by decide) (by norm_num)
          (isReducedForm_iff.mpr ⟨by simp, by decide, fun h ↦ by simp at h⟩) (u := 1) (v := 1)
          (w := 0) (by norm_num)
      · exact mem_primRed_of_witness (by decide) (by norm_num)
          (isReducedForm_iff.mpr ⟨by simp, by decide, fun _ ↦ by decide⟩) (u := 1) (v := -1)
          (w := 0) (by norm_num)
      · exact mem_primRed_of_witness (by decide) (by norm_num)
          (isReducedForm_iff.mpr ⟨by simp, by decide, fun h ↦ by simp at h⟩) (u := -5) (v := 0)
          (w := 4) (by norm_num)
      · exact mem_primRed_of_witness (by decide) (by norm_num)
          (isReducedForm_iff.mpr ⟨by simp, by decide, fun _ ↦ by decide⟩) (u := -5) (v := 0)
          (w := 4) (by norm_num)
  rw [heq]; simp

end ClassNumberSixPrime

end Papers.arxiv_2110_12682
