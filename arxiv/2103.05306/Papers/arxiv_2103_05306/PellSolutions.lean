module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep M. Brunat, Joan-Carles Lario, "A
   problem on concatenated integers", arXiv:2103.05306 (v1), https://arxiv.org/abs/2103.05306v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05306.QuadraticArithmetic

import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Classification of Solutions to $a^2 - 10b^2 = -9$ and Recurrence for $\mathcal{S}$

This module formalizes the second part of Section 2 of Josep M. Brunat and Joan-Carles Lario,
*A problem on concatenated integers* (`arXiv:2103.05306v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.05306».span_mul_star_eq_span_nine_iff`: Lemma 2 (iv) (`\label{factor}`),
  characterizing elements $z \in \mathbb{Z}[\sqrt{10}]$ with
  $\langle z \rangle \cdot \langle \overline{z} \rangle = \langle 9 \rangle$.
- `Papers.«arxiv-2103.05306».pos_pell_neg_nine_iff` and
  `Papers.«arxiv-2103.05306».gt_one_pell_neg_nine_iff`: Proposition 1 (repaired sharp
  classification of positive integer solutions to $a^2 - 10b^2 = -9$, including $(1, 1)$ at
  $n = 0$, and the $1 < b < a$ specialization).
- `Papers.«arxiv-2103.05306».odd_pell_neg_nine_recurrence`: recurrence `\label{recurrence ab}`
  for the odd positive solutions $(a_n, b_n) = (2x_n + 1, 2y_n + 1)$ to $a^2 - 10b^2 = -9$.
- `Papers.«arxiv-2103.05306».solSeq_zsqrtd_mod_three`,
  `Papers.«arxiv-2103.05306».solSeq_mem_solSet`,
  `Papers.«arxiv-2103.05306».solX_strictMonoOn`, `Papers.«arxiv-2103.05306».solY_strictMonoOn`,
  `Papers.«arxiv-2103.05306».solSet_eq_range_solSeq`: Proposition 2 (`\label{recurrence}`),
  showing $\mathcal{S} = \{(x_n, y_n) : n \ge 1\}$ with strictly increasing coordinates.

## Source correspondence

- `main.tex`, Section 2 (`\label{factor}` (iv), Proposition 1,
  recurrence `\label{recurrence ab}`, Proposition 2 `\label{recurrence}`), lines 271–415.
-/

@[expose] public section

namespace Papers.arxiv_2103_05306

local instance instIsDedekindDomainZsqrtdTenPell : IsDedekindDomain (Zsqrtd 10) :=
  isDedekindDomain_zsqrtd_ten

private def modThreeHom2Aux : Zsqrtd 10 →+* ZMod 3 :=
  Zsqrtd.lift ⟨(1 : ZMod 3), by decide⟩

private lemma primeIdeal1_ne_bot : primeIdeal1 ≠ ⊥ := by
  intro h
  have h3 : (3 : Zsqrtd 10) ∈ (⊥ : Ideal (Zsqrtd 10)) := h ▸ Ideal.subset_span (Set.mem_insert _ _)
  rw [Ideal.mem_bot] at h3
  exact (by decide : (3 : Zsqrtd 10) ≠ 0) h3

private lemma primeIdeal2_ne_bot : primeIdeal2 ≠ ⊥ := by
  intro h
  have h3 : (3 : Zsqrtd 10) ∈ (⊥ : Ideal (Zsqrtd 10)) := h ▸ Ideal.subset_span (Set.mem_insert _ _)
  rw [Ideal.mem_bot] at h3
  exact (by decide : (3 : Zsqrtd 10) ≠ 0) h3

private lemma primeIdeal1_ne_primeIdeal2 : primeIdeal1 ≠ primeIdeal2 := by
  intro h
  have hp : (⟨1, 1⟩ : Zsqrtd 10) ∈ primeIdeal2 :=
    h ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hsub : primeIdeal2 ≤ RingHom.ker modThreeHom2Aux := by
    rw [primeIdeal2_def, Ideal.span_le]
    rintro _ (rfl | hx)
    · rw [SetLike.mem_coe, RingHom.mem_ker]; decide
    · rw [Set.mem_singleton_iff.mp hx, SetLike.mem_coe, RingHom.mem_ker]; decide
  exact (by decide : modThreeHom2Aux ⟨1, 1⟩ ≠ 0) (hsub hp)

private lemma map_star_primeIdeal1 :
    Ideal.map (starRingEnd (Zsqrtd 10)) primeIdeal1 = primeIdeal2 := by
  rw [primeIdeal1_def, Ideal.map_span]
  have himg : (starRingEnd (Zsqrtd 10)) '' {(3 : Zsqrtd 10), ⟨1, 1⟩} =
      {(3 : Zsqrtd 10), ⟨1, -1⟩} := by
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, starRingEnd_apply]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · exact Or.inl (by decide)
      · exact Or.inr (by decide)
    · rintro (rfl | rfl)
      · exact ⟨3, Or.inl rfl, by decide⟩
      · exact ⟨⟨1, 1⟩, Or.inr rfl, by decide⟩
  rw [himg, primeIdeal2_def]

private lemma map_star_primeIdeal2 :
    Ideal.map (starRingEnd (Zsqrtd 10)) primeIdeal2 = primeIdeal1 := by
  rw [← map_star_primeIdeal1, Ideal.map_map]
  have hcomp : (starRingEnd (Zsqrtd 10)).comp (starRingEnd (Zsqrtd 10)) = RingHom.id _ := by
    ext <;> simp
  rw [hcomp, Ideal.map_id]

private lemma span_singleton_eq_iff_exists_unit {x y : Zsqrtd 10} :
    Ideal.span {x} = Ideal.span {y} ↔ ∃ u : (Zsqrtd 10)ˣ, x = y * (u : Zsqrtd 10) := by
  rw [Ideal.span_singleton_eq_span_singleton, Associated]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u⁻¹, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u⁻¹, ?_⟩⟩
  · rw [← hu, mul_assoc, Units.mul_inv, mul_one]
  · rw [hu, mul_assoc, Units.mul_inv, mul_one]

/-- **Lemma 2 (iv)** (`\label{factor}`): $\langle z \rangle \cdot \langle \overline{z} \rangle
= \langle 9 \rangle$ in $\mathbb{Z}[\sqrt{10}]$ if and only if $z = w u$ for some unit
$u \in (\mathbb{Z}[\sqrt{10}])^\times$ and $w \in \{3, 1 - \sqrt{10}, 1 + \sqrt{10}\}$. -/
theorem span_mul_star_eq_span_nine_iff (z : Zsqrtd 10) :
    Ideal.span {z} * Ideal.span {star z} = Ideal.span {(9 : Zsqrtd 10)} ↔
      ∃ u : (Zsqrtd 10)ˣ,
        z = 3 * (u : Zsqrtd 10) ∨
        z = (⟨1, -1⟩ : Zsqrtd 10) * (u : Zsqrtd 10) ∨
        z = (⟨1, 1⟩ : Zsqrtd 10) * (u : Zsqrtd 10) := by
  refine ⟨fun hmul ↦ ?_, ?_⟩
  · have h9 : Ideal.span {(9 : Zsqrtd 10)} = primeIdeal1 ^ 2 * primeIdeal2 ^ 2 := by
      rw [show (9 : Zsqrtd 10) = 3 * 3 by decide, ← Ideal.span_singleton_mul_span_singleton,
        span_three_eq_primeIdeal1_mul_primeIdeal2]
      ring
    rw [h9] at hmul
    have h9_ne : Ideal.span {(9 : Zsqrtd 10)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; decide
    have hI_ne : Ideal.span {z} ≠ ⊥ := by
      intro h0
      rw [h0, ← Submodule.zero_eq_bot, zero_mul, Submodule.zero_eq_bot] at hmul
      exact h9_ne (h9.trans hmul.symm)
    have hJ_ne : Ideal.span {star z} ≠ ⊥ := by
      intro h0
      rw [h0, ← Submodule.zero_eq_bot, mul_zero, Submodule.zero_eq_bot] at hmul
      exact h9_ne (h9.trans hmul.symm)
    have hirr1 : Irreducible primeIdeal1 :=
      (Ideal.prime_of_isPrime primeIdeal1_ne_bot isPrime_primeIdeal1).irreducible
    have hirr2 : Irreducible primeIdeal2 :=
      (Ideal.prime_of_isPrime primeIdeal2_ne_bot isPrime_primeIdeal2).irreducible
    have hnf_prod : UniqueFactorizationMonoid.normalizedFactors
        (Ideal.span {z} * Ideal.span {star z}) =
        Multiset.replicate 2 primeIdeal1 + Multiset.replicate 2 primeIdeal2 := by
      rw [hmul, UniqueFactorizationMonoid.normalizedFactors_mul
        (pow_ne_zero 2 primeIdeal1_ne_bot) (pow_ne_zero 2 primeIdeal2_ne_bot),
        UniqueFactorizationMonoid.normalizedFactors_of_irreducible_pow hirr1,
        UniqueFactorizationMonoid.normalizedFactors_of_irreducible_pow hirr2,
        normalize_eq, normalize_eq]
    rw [UniqueFactorizationMonoid.normalizedFactors_mul hI_ne hJ_ne] at hnf_prod
    set nfI := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})
    set a := nfI.count primeIdeal1
    set b := nfI.count primeIdeal2
    have hne21 : primeIdeal2 ≠ primeIdeal1 := primeIdeal1_ne_primeIdeal2.symm
    have hmem_nfI : ∀ P ∈ nfI, P = primeIdeal1 ∨ P = primeIdeal2 := by
      intro P hP
      have hP' : P ∈ nfI + UniqueFactorizationMonoid.normalizedFactors (Ideal.span {star z}) :=
        Multiset.mem_add.mpr (Or.inl hP)
      rw [hnf_prod, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at hP'
      rcases hP' with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hnfI_eq : nfI = Multiset.replicate a primeIdeal1 + Multiset.replicate b primeIdeal2 := by
      ext P
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      by_cases h1 : P = primeIdeal1
      · subst h1
        simp [a, hne21]
      · by_cases h2 : P = primeIdeal2
        · subst h2
          simp [b, primeIdeal1_ne_primeIdeal2]
        · have h0 : nfI.count P = 0 := Multiset.count_eq_zero.mpr fun hP ↦
            (hmem_nfI P hP).elim h1 h2
          have h1' : primeIdeal1 ≠ P := Ne.symm h1
          have h2' : primeIdeal2 ≠ P := Ne.symm h2
          simp [h0, h1', h2']
    have hI_eq : Ideal.span {z} = primeIdeal1 ^ a * primeIdeal2 ^ b := by
      have hprod : nfI.prod = Ideal.span {z} := by
        have hp := UniqueFactorizationMonoid.prod_normalizedFactors hI_ne
        rwa [associated_iff_eq] at hp
      rw [← hprod, hnfI_eq, Multiset.prod_add, Multiset.prod_replicate, Multiset.prod_replicate]
    have hJ_eq : Ideal.span {star z} = primeIdeal1 ^ b * primeIdeal2 ^ a := by
      have hmap : Ideal.map (starRingEnd (Zsqrtd 10)) (Ideal.span {z}) = Ideal.span {star z} := by
        rw [Ideal.map_span, Set.image_singleton, starRingEnd_apply]
      rw [← hmap, hI_eq, Ideal.map_mul, Ideal.map_pow, Ideal.map_pow,
        map_star_primeIdeal1, map_star_primeIdeal2, mul_comm]
    have hab_prod : primeIdeal1 ^ (a + b) * primeIdeal2 ^ (a + b) =
        primeIdeal1 ^ 2 * primeIdeal2 ^ 2 := by
      calc primeIdeal1 ^ (a + b) * primeIdeal2 ^ (a + b)
          = (primeIdeal1 ^ a * primeIdeal2 ^ b) * (primeIdeal1 ^ b * primeIdeal2 ^ a) := by ring
        _ = Ideal.span {z} * Ideal.span {star z} := by rw [← hI_eq, ← hJ_eq]
        _ = primeIdeal1 ^ 2 * primeIdeal2 ^ 2 := hmul
    have hnf_ab := congrArg UniqueFactorizationMonoid.normalizedFactors hab_prod
    rw [UniqueFactorizationMonoid.normalizedFactors_mul
          (pow_ne_zero _ primeIdeal1_ne_bot) (pow_ne_zero _ primeIdeal2_ne_bot),
        UniqueFactorizationMonoid.normalizedFactors_mul
          (pow_ne_zero 2 primeIdeal1_ne_bot) (pow_ne_zero 2 primeIdeal2_ne_bot),
        UniqueFactorizationMonoid.normalizedFactors_of_irreducible_pow hirr1,
        UniqueFactorizationMonoid.normalizedFactors_of_irreducible_pow hirr2,
        UniqueFactorizationMonoid.normalizedFactors_of_irreducible_pow hirr1,
        UniqueFactorizationMonoid.normalizedFactors_of_irreducible_pow hirr2,
        normalize_eq, normalize_eq] at hnf_ab
    have hcount1 := congrArg (Multiset.count primeIdeal1) hnf_ab
    simp only [Multiset.count_add, Multiset.count_replicate, ↓reduceIte, hne21, add_zero] at hcount1
    have hab_cases : (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by omega
    rcases hab_cases with ⟨ha1, hb1⟩ | ⟨ha0, hb2⟩ | ⟨ha2, hb0⟩
    · rw [ha1, hb1, pow_one, pow_one, ← span_three_eq_primeIdeal1_mul_primeIdeal2] at hI_eq
      obtain ⟨u, hu⟩ := span_singleton_eq_iff_exists_unit.mp hI_eq
      exact ⟨u, Or.inl hu⟩
    · rw [ha0, hb2, pow_zero, one_mul, primeIdeal2_sq] at hI_eq
      obtain ⟨u, hu⟩ := span_singleton_eq_iff_exists_unit.mp hI_eq
      exact ⟨u, Or.inr (Or.inl hu)⟩
    · rw [ha2, hb0, pow_zero, mul_one, primeIdeal1_sq] at hI_eq
      obtain ⟨u, hu⟩ := span_singleton_eq_iff_exists_unit.mp hI_eq
      exact ⟨u, Or.inr (Or.inr hu)⟩
  · rintro ⟨u, hu | hu | hu⟩
    · have hI : Ideal.span {z} = Ideal.span {(3 : Zsqrtd 10)} :=
        span_singleton_eq_iff_exists_unit.mpr ⟨u, hu⟩
      have hJ : Ideal.span {star z} = Ideal.span {star (3 : Zsqrtd 10)} :=
        span_singleton_eq_iff_exists_unit.mpr
          ⟨Units.map (starRingEnd (Zsqrtd 10)).toMonoidHom u, by
            rw [hu, star_mul, mul_comm]; rfl⟩
      rw [hI, hJ, Ideal.span_singleton_mul_span_singleton,
        show (3 : Zsqrtd 10) * star (3 : Zsqrtd 10) = 9 by decide]
    · have hI : Ideal.span {z} = Ideal.span {(⟨1, -1⟩ : Zsqrtd 10)} :=
        span_singleton_eq_iff_exists_unit.mpr ⟨u, hu⟩
      have hJ : Ideal.span {star z} = Ideal.span {star (⟨1, -1⟩ : Zsqrtd 10)} :=
        span_singleton_eq_iff_exists_unit.mpr
          ⟨Units.map (starRingEnd (Zsqrtd 10)).toMonoidHom u, by
            rw [hu, star_mul, mul_comm]; rfl⟩
      rw [hI, hJ, Ideal.span_singleton_mul_span_singleton]
      exact span_singleton_eq_iff_exists_unit.mpr ⟨-1, by decide⟩
    · have hI : Ideal.span {z} = Ideal.span {(⟨1, 1⟩ : Zsqrtd 10)} :=
        span_singleton_eq_iff_exists_unit.mpr ⟨u, hu⟩
      have hJ : Ideal.span {star z} = Ideal.span {star (⟨1, 1⟩ : Zsqrtd 10)} :=
        span_singleton_eq_iff_exists_unit.mpr
          ⟨Units.map (starRingEnd (Zsqrtd 10)).toMonoidHom u, by
            rw [hu, star_mul, mul_comm]; rfl⟩
      rw [hI, hJ, Ideal.span_singleton_mul_span_singleton]
      exact span_singleton_eq_iff_exists_unit.mpr ⟨-1, by decide⟩

/-! ### Positive solutions of $a^2 - 10b^2 = -9$ (Proposition 1) -/

private noncomputable def realEmb : Zsqrtd 10 →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt 10, Real.mul_self_sqrt (by norm_num)⟩

private lemma realEmb_apply (z : Zsqrtd 10) :
    realEmb z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 10 := rfl

private lemma sqrt_ten_bounds : (3 : ℝ) < Real.sqrt 10 ∧ Real.sqrt 10 < 4 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma realEmb_eps_gt_six : (6 : ℝ) < realEmb eps := by
  rw [realEmb_apply, eps_def]
  have h := sqrt_ten_bounds.1
  push_cast; linarith

private lemma realEmb_eps_pos : 0 < realEmb eps := by
  linarith [realEmb_eps_gt_six]

private lemma realEmb_unit_eps_zpow (m : ℤ) :
    realEmb ((isUnit_eps.unit ^ m : (Zsqrtd 10)ˣ) : Zsqrtd 10) = realEmb eps ^ m := by
  have h : Units.map realEmb.toMonoidHom (isUnit_eps.unit ^ m) =
      (Units.map realEmb.toMonoidHom isUnit_eps.unit) ^ m := map_zpow _ _ _
  exact (congrArg Units.val h).trans (Units.val_zpow_eq_zpow_val _ m)

private lemma norm_zsqrtd_pow (z : Zsqrtd 10) : ∀ k : ℕ, (z ^ k).norm = z.norm ^ k
  | 0 => by simp [pow_zero]
  | k + 1 => by rw [pow_succ, Zsqrtd.norm_mul, norm_zsqrtd_pow z k, pow_succ]

private lemma norm_unit_one_zpow {u : (Zsqrtd 10)ˣ} (hu : (u : Zsqrtd 10).norm = 1) (k : ℤ) :
    ((u ^ k : (Zsqrtd 10)ˣ) : Zsqrtd 10).norm = 1 := by
  have hinv : ((u⁻¹ : (Zsqrtd 10)ˣ) : Zsqrtd 10).norm = 1 := by
    have h1 : ((u * u⁻¹ : (Zsqrtd 10)ˣ) : Zsqrtd 10).norm = 1 := by
      rw [mul_inv_cancel, Units.val_one]; decide
    rw [Units.val_mul, Zsqrtd.norm_mul, hu, one_mul] at h1
    exact h1
  rcases k with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, norm_zsqrtd_pow, hu, one_pow]
  · rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, norm_zsqrtd_pow, hinv, one_pow]

private lemma norm_unit_eps_zpow (n : ℤ) :
    ((isUnit_eps.unit ^ n : (Zsqrtd 10)ˣ) : Zsqrtd 10).norm = Int.negOnePow n := by
  have hsq : ((isUnit_eps.unit ^ (2 : ℤ) : (Zsqrtd 10)ˣ) : Zsqrtd 10).norm = 1 := by
    rw [zpow_two, Units.val_mul]; decide
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, zpow_mul, norm_unit_one_zpow hsq k, Int.negOnePow_two_mul, Units.val_one]
  · rw [zpow_add, zpow_one, Units.val_mul, Zsqrtd.norm_mul, zpow_mul,
      norm_unit_one_zpow hsq k, show (isUnit_eps.unit : Zsqrtd 10) = eps from rfl, eps_norm,
      Int.negOnePow_add, Int.negOnePow_two_mul, Int.negOnePow_one]
    decide

private lemma negOnePow_eq_neg_one_iff (n : ℤ) :
    Int.negOnePow n = -1 ↔ ∃ k : ℤ, n = 2 * k + 1 := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, Int.negOnePow_two_mul]
    refine ⟨fun h ↦ absurd h (by decide), ?_⟩
    rintro ⟨m, hm⟩
    omega
  · rw [Int.negOnePow_add, Int.negOnePow_two_mul, Int.negOnePow_one, one_mul]
    exact ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ rfl⟩

private lemma negOnePow_eq_one_iff (n : ℤ) :
    Int.negOnePow n = 1 ↔ ∃ k : ℤ, n = 2 * k := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, Int.negOnePow_two_mul]
    exact ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ rfl⟩
  · rw [Int.negOnePow_add, Int.negOnePow_two_mul, Int.negOnePow_one, one_mul]
    refine ⟨fun h ↦ absurd h (by decide), ?_⟩
    rintro ⟨m, hm⟩
    omega

private lemma mul_phi_gt_one_lt {w : Zsqrtd 10} (hw1 : 1 < w.im) (hw2 : w.im < w.re) :
    1 < (w * phi).im ∧ (w * phi).im < (w * phi).re := by
  rw [phi_def, Zsqrtd.re_mul, Zsqrtd.im_mul]
  dsimp only
  omega

private lemma pow_phi_gt_one_lt {w : Zsqrtd 10} (hw1 : 1 < w.im) (hw2 : w.im < w.re) :
    ∀ k : ℕ, 1 < (w * phi ^ k).im ∧ (w * phi ^ k).im < (w * phi ^ k).re
  | 0 => by simpa using ⟨hw1, hw2⟩
  | k + 1 => by
      rw [pow_succ, ← mul_assoc]
      exact mul_phi_gt_one_lt (pow_phi_gt_one_lt hw1 hw2 k).1 (pow_phi_gt_one_lt hw1 hw2 k).2

private lemma gt_one_of_family {a b : ℤ}
    (h : (∃ k : ℕ, (⟨a, b⟩ : Zsqrtd 10) = 3 * eps ^ (2 * k + 1)) ∨
      (∃ k : ℕ, (⟨a, b⟩ : Zsqrtd 10) = -(⟨1, -1⟩ : Zsqrtd 10) * eps ^ (2 * (k + 1))) ∨
      (∃ k : ℕ, (⟨a, b⟩ : Zsqrtd 10) = (⟨1, 1⟩ : Zsqrtd 10) * eps ^ (2 * (k + 1)))) :
    1 < b ∧ b < a := by
  rcases h with ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩
  · have hphi : (⟨a, b⟩ : Zsqrtd 10) = (3 * eps) * phi ^ k := by
      rw [h, pow_add, pow_one, pow_mul, eps_sq]; ring
    have hgt := pow_phi_gt_one_lt (w := 3 * eps) (by decide) (by decide) k
    rwa [← hphi] at hgt
  · have hphi : (⟨a, b⟩ : Zsqrtd 10) = (-(⟨1, -1⟩ : Zsqrtd 10) * phi) * phi ^ k := by
      rw [h, pow_mul, eps_sq, pow_succ', ← mul_assoc]
    have hgt := pow_phi_gt_one_lt (w := -(⟨1, -1⟩ : Zsqrtd 10) * phi) (by decide) (by decide) k
    rwa [← hphi] at hgt
  · have hphi : (⟨a, b⟩ : Zsqrtd 10) = ((⟨1, 1⟩ : Zsqrtd 10) * phi) * phi ^ k := by
      rw [h, pow_mul, eps_sq, pow_succ', ← mul_assoc]
    have hgt := pow_phi_gt_one_lt (w := (⟨1, 1⟩ : Zsqrtd 10) * phi) (by decide) (by decide) k
    rwa [← hphi] at hgt

/-- **Proposition 1** (sharp classification of all positive solutions to $a^2 - 10b^2 = -9$):
Integers $a, b$ satisfy $a > 0$, $b > 0$, and $a^2 - 10b^2 = -9$ if and only if $a + b\sqrt{10}$ is
equal to $3\varepsilon^{2k+1}$, $-(1 - \sqrt{10})\varepsilon^{2(k+1)}$, or
$(1 + \sqrt{10})\varepsilon^{2k}$ for some $k \in \mathbb{N}$ (where $k = 0$ in the third family
accounts for $(a, b) = (1, 1)$). -/
theorem pos_pell_neg_nine_iff (a b : ℤ) :
    (0 < a ∧ 0 < b ∧ a ^ 2 - 10 * b ^ 2 = -9) ↔
      (∃ k : ℕ, (⟨a, b⟩ : Zsqrtd 10) = 3 * eps ^ (2 * k + 1)) ∨
      (∃ k : ℕ, (⟨a, b⟩ : Zsqrtd 10) = -(⟨1, -1⟩ : Zsqrtd 10) * eps ^ (2 * (k + 1))) ∨
      (∃ k : ℕ, (⟨a, b⟩ : Zsqrtd 10) = (⟨1, 1⟩ : Zsqrtd 10) * eps ^ (2 * k)) := by
  refine ⟨fun ⟨ha, hb, heq⟩ ↦ ?_, ?_⟩
  · set z : Zsqrtd 10 := ⟨a, b⟩
    have hmul : Ideal.span {z} * Ideal.span {star z} = Ideal.span {(9 : Zsqrtd 10)} := by
      rw [Ideal.span_singleton_mul_span_singleton]
      have hzstar : z * star z = -9 := by
        ext <;> simp [z] <;> linarith
      rw [hzstar]
      exact span_singleton_eq_iff_exists_unit.mpr ⟨-1, by decide⟩
    obtain ⟨u, hu⟩ := (span_mul_star_eq_span_nine_iff z).mp hmul
    obtain ⟨s, n, hs, hu_eq⟩ := (isUnit_zsqrtd_ten_iff (u : Zsqrtd 10)).mp (Units.isUnit u)
    have hz_gt4 : (4 : ℝ) < realEmb z := by
      rw [realEmb_apply]
      have haR : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : (1 : ℤ) ≤ a)
      have hbR : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : (1 : ℤ) ≤ b)
      nlinarith [sqrt_ten_bounds.1]
    have hδn_pos : 0 < realEmb eps ^ n := zpow_pos realEmb_eps_pos n
    rcases hu with hz_eq | hz_eq | hz_eq
    · left
      have hnorm : z.norm = 9 * Int.negOnePow n := by
        rw [hz_eq, hu_eq, Zsqrtd.norm_mul, show (3 : Zsqrtd 10).norm = 9 by decide,
          zsmul_eq_mul, Zsqrtd.norm_mul, norm_unit_eps_zpow]
        rcases hs with rfl | rfl <;> simp [Zsqrtd.norm_def]
      have hzn : z.norm = -9 := (norm_mk_zsqrtd_ten_iff a b).mpr heq
      have hneg1 : (Int.negOnePow n : ℤ) = -1 := by linarith
      obtain ⟨m, rfl⟩ := (negOnePow_eq_neg_one_iff n).mp (Units.ext hneg1)
      have hs1 : s = 1 := by
        have hemb : realEmb z = 3 * (s : ℝ) * realEmb eps ^ (2 * m + 1) := by
          rw [hz_eq, hu_eq, map_mul, map_ofNat, zsmul_eq_mul, map_mul, map_intCast,
            realEmb_unit_eps_zpow, mul_assoc]
        rcases hs with rfl | rfl
        · rfl
        · rw [hemb] at hz_gt4
          push_cast at hz_gt4
          nlinarith
      have hm_nonneg : 0 ≤ m := by
        by_contra! hm_neg
        have hexp_le : 2 * m + 1 ≤ -1 := by omega
        have hpow_le : realEmb eps ^ (2 * m + 1) ≤ (realEmb eps)⁻¹ := by
          calc realEmb eps ^ (2 * m + 1) ≤ realEmb eps ^ (-1 : ℤ) :=
                zpow_le_zpow_right₀ (by linarith [realEmb_eps_gt_six]) hexp_le
            _ = (realEmb eps)⁻¹ := zpow_neg_one _
        have hinv_lt : (realEmb eps)⁻¹ < 1 / 6 := by
          rw [inv_lt_comm₀ realEmb_eps_pos (by norm_num)]
          linarith [realEmb_eps_gt_six]
        have hemb : realEmb z = 3 * realEmb eps ^ (2 * m + 1) := by
          rw [hz_eq, hu_eq, hs1, one_zsmul, map_mul, map_ofNat, realEmb_unit_eps_zpow]
        linarith
      lift m to ℕ using hm_nonneg
      refine ⟨m, ?_⟩
      have hpow_m : ((isUnit_eps.unit ^ (2 * (m : ℤ) + 1) : (Zsqrtd 10)ˣ) : Zsqrtd 10) =
          eps ^ (2 * m + 1) := by
        rw [show (2 * (m : ℤ) + 1 : ℤ) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, Units.val_pow_eq_pow_val]
        rfl
      rw [hz_eq, hu_eq, hs1, one_zsmul, hpow_m]
    · right; left
      have hnorm : z.norm = -9 * Int.negOnePow n := by
        rw [hz_eq, hu_eq, Zsqrtd.norm_mul, show (⟨1, -1⟩ : Zsqrtd 10).norm = -9 by decide,
          zsmul_eq_mul, Zsqrtd.norm_mul, norm_unit_eps_zpow]
        rcases hs with rfl | rfl <;> simp [Zsqrtd.norm_def]
      have hzn : z.norm = -9 := (norm_mk_zsqrtd_ten_iff a b).mpr heq
      have hone : (Int.negOnePow n : ℤ) = 1 := by linarith
      obtain ⟨m, rfl⟩ := (negOnePow_eq_one_iff n).mp (Units.ext hone)
      have h1m_neg : realEmb ⟨1, -1⟩ < 0 := by
        rw [realEmb_apply]; push_cast; linarith [sqrt_ten_bounds.1]
      have h1m_gt : -3 < realEmb ⟨1, -1⟩ := by
        rw [realEmb_apply]; push_cast; linarith [sqrt_ten_bounds.2]
      have hsm1 : s = -1 := by
        have hemb : realEmb z = realEmb ⟨1, -1⟩ * (s : ℝ) * realEmb eps ^ (2 * m) := by
          rw [hz_eq, hu_eq, map_mul, zsmul_eq_mul, map_mul, map_intCast,
            realEmb_unit_eps_zpow, mul_assoc]
        rcases hs with rfl | rfl
        · rw [hemb] at hz_gt4
          push_cast at hz_gt4
          nlinarith
        · rfl
      have hm_pos : 1 ≤ m := by
        by_contra! hm_le0
        have hexp_le : 2 * m ≤ 0 := by omega
        have hpow_le : realEmb eps ^ (2 * m) ≤ 1 := by
          calc realEmb eps ^ (2 * m) ≤ realEmb eps ^ (0 : ℤ) :=
                zpow_le_zpow_right₀ (by linarith [realEmb_eps_gt_six]) hexp_le
            _ = 1 := zpow_zero _
        have hemb : realEmb z = -realEmb ⟨1, -1⟩ * realEmb eps ^ (2 * m) := by
          rw [hz_eq, hu_eq, hsm1, neg_one_zsmul, mul_neg, ← neg_mul, map_mul, map_neg,
            realEmb_unit_eps_zpow]
        nlinarith
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k + 1 : ℕ) := ⟨(m - 1).toNat, by omega⟩
      refine ⟨k, ?_⟩
      have hpow_k : ((isUnit_eps.unit ^ (2 * ((k + 1 : ℕ) : ℤ)) : (Zsqrtd 10)ˣ) : Zsqrtd 10) =
          eps ^ (2 * (k + 1)) := by
        rw [show (2 * ((k + 1 : ℕ) : ℤ)) = ((2 * (k + 1) : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, Units.val_pow_eq_pow_val]
        rfl
      rw [hz_eq, hu_eq, hsm1, neg_one_zsmul, mul_neg, ← neg_mul, hpow_k]
    · right; right
      have hnorm : z.norm = -9 * Int.negOnePow n := by
        rw [hz_eq, hu_eq, Zsqrtd.norm_mul, show (⟨1, 1⟩ : Zsqrtd 10).norm = -9 by decide,
          zsmul_eq_mul, Zsqrtd.norm_mul, norm_unit_eps_zpow]
        rcases hs with rfl | rfl <;> simp [Zsqrtd.norm_def]
      have hzn : z.norm = -9 := (norm_mk_zsqrtd_ten_iff a b).mpr heq
      have hone : (Int.negOnePow n : ℤ) = 1 := by linarith
      obtain ⟨m, rfl⟩ := (negOnePow_eq_one_iff n).mp (Units.ext hone)
      have h1p_pos : 0 < realEmb ⟨1, 1⟩ := by
        rw [realEmb_apply]; push_cast; linarith [sqrt_ten_bounds.1]
      have h1p_lt : realEmb ⟨1, 1⟩ < 5 := by
        rw [realEmb_apply]; push_cast; linarith [sqrt_ten_bounds.2]
      have hs1 : s = 1 := by
        have hemb : realEmb z = realEmb ⟨1, 1⟩ * (s : ℝ) * realEmb eps ^ (2 * m) := by
          rw [hz_eq, hu_eq, map_mul, zsmul_eq_mul, map_mul, map_intCast,
            realEmb_unit_eps_zpow, mul_assoc]
        rcases hs with rfl | rfl
        · rfl
        · rw [hemb] at hz_gt4
          push_cast at hz_gt4
          nlinarith
      have hm_nonneg : 0 ≤ m := by
        by_contra! hm_neg
        have hexp_le : 2 * m ≤ -2 := by omega
        have hpow_le : realEmb eps ^ (2 * m) ≤ (realEmb eps ^ (2 : ℕ))⁻¹ := by
          calc realEmb eps ^ (2 * m) ≤ realEmb eps ^ (-2 : ℤ) :=
                zpow_le_zpow_right₀ (by linarith [realEmb_eps_gt_six]) hexp_le
            _ = (realEmb eps ^ (2 : ℕ))⁻¹ := zpow_neg _ 2
        have hsq_gt : (36 : ℝ) < realEmb eps ^ (2 : ℕ) := by nlinarith [realEmb_eps_gt_six]
        have hinv_lt : (realEmb eps ^ (2 : ℕ))⁻¹ < 1 / 36 := by
          rw [inv_lt_comm₀ (by linarith) (by norm_num)]
          linarith
        have hemb : realEmb z = realEmb ⟨1, 1⟩ * realEmb eps ^ (2 * m) := by
          rw [hz_eq, hu_eq, hs1, one_zsmul, map_mul, realEmb_unit_eps_zpow]
        nlinarith
      lift m to ℕ using hm_nonneg
      refine ⟨m, ?_⟩
      have hpow_m : ((isUnit_eps.unit ^ (2 * (m : ℤ)) : (Zsqrtd 10)ˣ) : Zsqrtd 10) =
          eps ^ (2 * m) := by
        rw [show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, Units.val_pow_eq_pow_val]
        rfl
      rw [hz_eq, hu_eq, hs1, one_zsmul, hpow_m]
  · rintro (⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩)
    · obtain ⟨hb, hba⟩ := gt_one_of_family (Or.inl ⟨k, h⟩)
      refine ⟨by omega, by omega, ?_⟩
      rw [← norm_mk_zsqrtd_ten_iff, h, Zsqrtd.norm_mul, norm_zsqrtd_pow,
        show (3 : Zsqrtd 10).norm = 9 by decide, eps_norm, Odd.neg_one_pow ⟨k, rfl⟩]
      norm_num
    · obtain ⟨hb, hba⟩ := gt_one_of_family (Or.inr (Or.inl ⟨k, h⟩))
      refine ⟨by omega, by omega, ?_⟩
      rw [← norm_mk_zsqrtd_ten_iff, h, Zsqrtd.norm_mul, norm_zsqrtd_pow,
        show (-(⟨1, -1⟩ : Zsqrtd 10)).norm = -9 by decide, eps_norm,
        Even.neg_one_pow ⟨k + 1, two_mul (k + 1)⟩]
      norm_num
    · rcases k with _ | k
      · have ha : a = 1 := by
          simpa only [mul_zero, pow_zero, mul_one] using congrArg Zsqrtd.re h
        have hb : b = 1 := by
          simpa only [mul_zero, pow_zero, mul_one] using congrArg Zsqrtd.im h
        rw [ha, hb]
        norm_num
      · obtain ⟨hb, hba⟩ := gt_one_of_family (Or.inr (Or.inr ⟨k, h⟩))
        refine ⟨by omega, by omega, ?_⟩
        rw [← norm_mk_zsqrtd_ten_iff, h, Zsqrtd.norm_mul, norm_zsqrtd_pow,
          show (⟨1, 1⟩ : Zsqrtd 10).norm = -9 by decide, eps_norm,
          Even.neg_one_pow ⟨k + 1, two_mul (k + 1)⟩]
        norm_num

/-- Specialization of `pos_pell_neg_nine_iff` to $1 < b < a$ (excluding $(a, b) = (1, 1)$). -/
theorem gt_one_pell_neg_nine_iff (a b : ℤ) :
    (1 < b ∧ b < a ∧ a ^ 2 - 10 * b ^ 2 = -9) ↔
      (∃ k : ℕ, (⟨a, b⟩ : Zsqrtd 10) = 3 * eps ^ (2 * k + 1)) ∨
      (∃ k : ℕ, (⟨a, b⟩ : Zsqrtd 10) = -(⟨1, -1⟩ : Zsqrtd 10) * eps ^ (2 * (k + 1))) ∨
      (∃ k : ℕ, (⟨a, b⟩ : Zsqrtd 10) = (⟨1, 1⟩ : Zsqrtd 10) * eps ^ (2 * (k + 1))) := by
  refine ⟨fun ⟨hb, hba, heq⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases (pos_pell_neg_nine_iff a b).mp ⟨by omega, by omega, heq⟩ with h1 | h2 | ⟨k, h3⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · rcases k with _ | k
      · have hb1 : b = 1 := by
          have him := congrArg Zsqrtd.im h3
          simpa only [mul_zero, pow_zero, mul_one] using him
        omega
      · exact Or.inr (Or.inr ⟨k, h3⟩)
  · obtain ⟨hb, hba⟩ := gt_one_of_family h
    have hpell : a ^ 2 - 10 * b ^ 2 = -9 := by
      refine ((pos_pell_neg_nine_iff a b).mpr ?_).2.2
      rcases h with h1 | h2 | ⟨k, h3⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨k + 1, h3⟩)
    exact ⟨hb, hba, hpell⟩

/-! ### Recurrence parameterization and monotonicity of `solSeq` (Proposition 2) -/

/-- Closed-form $\mathbb{Z}[\sqrt{10}]$ representation of
`(2 * solX (3 * k + r) + 1, 2 * solY (3 * k + r) + 1)` for $r \in \{1, 2, 3\}$ and
$k \in \mathbb{N}$. -/
theorem solSeq_zsqrtd_mod_three :
    ∀ k : ℕ,
      (⟨2 * solX (3 * k + 1) + 1, 2 * solY (3 * k + 1) + 1⟩ : Zsqrtd 10) =
        3 * eps * phi ^ k ∧
      (⟨2 * solX (3 * k + 2) + 1, 2 * solY (3 * k + 2) + 1⟩ : Zsqrtd 10) =
        -(⟨1, -1⟩ : Zsqrtd 10) * phi ^ (k + 1) ∧
      (⟨2 * solX (3 * k + 3) + 1, 2 * solY (3 * k + 3) + 1⟩ : Zsqrtd 10) =
        (⟨1, 1⟩ : Zsqrtd 10) * phi ^ (k + 1)
  | 0 => by
      refine ⟨?_, ?_, ?_⟩ <;> ext <;> decide
  | k + 1 => by
      obtain ⟨ih1, ih2, ih3⟩ := solSeq_zsqrtd_mod_three k
      have hstep {n : ℕ} (hn : 1 ≤ n) :
          (⟨2 * solX (n + 3) + 1, 2 * solY (n + 3) + 1⟩ : Zsqrtd 10) =
            (⟨2 * solX n + 1, 2 * solY n + 1⟩ : Zsqrtd 10) * phi := by
        rw [solX_add_three hn, solY_add_three hn, phi_def]
        ext <;> simp <;> ring
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by omega, hstep (by omega), ih1,
          mul_assoc, ← pow_succ]
      · rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by omega, hstep (by omega), ih2,
          mul_assoc, ← pow_succ]
      · rw [show 3 * (k + 1) + 3 = (3 * k + 3) + 3 by omega, hstep (by omega), ih3,
          mul_assoc, ← pow_succ]

/-- **Proposition 2 (membership)** (`\label{recurrence}`): Every term $(x_n, y_n)$ ($n \ge 1$) of
`solSeq` belongs to $\mathcal{S}$. -/
theorem solSeq_mem_solSet {n : ℕ} (hn : 1 ≤ n) : solSeq n ∈ solSet := by
  set k := (n - 1) / 3
  set r := (n - 1) % 3 + 1
  have hn_eq : n = 3 * k + r := by omega
  have hr : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  obtain ⟨h1, h2, h3⟩ := solSeq_zsqrtd_mod_three k
  have hmain : 1 < 2 * solY n + 1 ∧ 2 * solY n + 1 < 2 * solX n + 1 ∧
      (2 * solX n + 1) ^ 2 - 10 * (2 * solY n + 1) ^ 2 = -9 := by
    apply (gt_one_pell_neg_nine_iff (2 * solX n + 1) (2 * solY n + 1)).mpr
    rcases hr with hr1 | hr2 | hr3
    · rw [hr1] at hn_eq
      rw [← hn_eq] at h1
      left
      refine ⟨k, ?_⟩
      rw [h1, pow_add, pow_one, pow_mul, eps_sq]
      ring
    · rw [hr2] at hn_eq
      rw [← hn_eq] at h2
      right; left
      refine ⟨k, ?_⟩
      rw [h2, pow_mul, eps_sq]
    · rw [hr3] at hn_eq
      rw [← hn_eq] at h3
      right; right
      refine ⟨k, ?_⟩
      rw [h3, pow_mul, eps_sq]
  have hmem := (mem_solSet_iff_pell (solX n) (solY n)).mpr ⟨by omega, by omega, hmain.2.2⟩
  simpa [solX_def, solY_def] using hmem

private lemma solX_and_solY_lt_succ :
    ∀ n : ℕ, 1 ≤ n → solX n < solX (n + 1) ∧ solY n < solY (n + 1)
  | 0, h => by omega
  | 1, _ => ⟨by decide, by decide⟩
  | 2, _ => ⟨by decide, by decide⟩
  | 3, _ => ⟨by decide, by decide⟩
  | m + 4, _ => by
      obtain ⟨ihx, ihy⟩ := solX_and_solY_lt_succ (m + 1) (by omega)
      have h1 : m + 4 = (m + 1) + 3 := by omega
      have h2 : m + 4 + 1 = (m + 2) + 3 := by omega
      have hx_add : solX (m + 1 + 1) = solX (m + 2) := rfl
      have hy_add : solY (m + 1 + 1) = solY (m + 2) := rfl
      rw [h1, h2, solX_add_three (by omega), solX_add_three (by omega),
        solY_add_three (by omega), solY_add_three (by omega)]
      rw [hx_add] at ihx
      rw [hy_add] at ihy
      omega

/-- Strict monotonicity of $x_n = \mathrm{solX}(n)$ on $\{n \in \mathbb{N} \mid 1 \le n\}$. -/
theorem solX_strictMonoOn : StrictMonoOn solX {n | 1 ≤ n} := by
  intro a ha b hb hab
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  clear hab hb
  induction m with
  | zero => exact (solX_and_solY_lt_succ a ha).1
  | succ m ih =>
      have hstep : solX (a + 1 + m) < solX (a + 1 + m + 1) :=
        (solX_and_solY_lt_succ (a + 1 + m) (by omega)).1
      simpa [Nat.add_assoc] using ih.trans hstep

/-- Strict monotonicity of $y_n = \mathrm{solY}(n)$ on $\{n \in \mathbb{N} \mid 1 \le n\}$. -/
theorem solY_strictMonoOn : StrictMonoOn solY {n | 1 ≤ n} := by
  intro a ha b hb hab
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  clear hab hb
  induction m with
  | zero => exact (solX_and_solY_lt_succ a ha).2
  | succ m ih =>
      have hstep : solY (a + 1 + m) < solY (a + 1 + m + 1) :=
        (solX_and_solY_lt_succ (a + 1 + m) (by omega)).2
      simpa [Nat.add_assoc] using ih.trans hstep

/-- **Proposition 2** (`\label{recurrence}`): $\mathcal{S} = \{(x_n, y_n) : n \ge 1\}$. -/
theorem solSet_eq_range_solSeq : solSet = {p | ∃ n : ℕ, 1 ≤ n ∧ p = solSeq n} := by
  ext ⟨x, y⟩
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · obtain ⟨hy, hxy, hpell⟩ := (mem_solSet_iff_pell x y).mp hmem
    rcases (gt_one_pell_neg_nine_iff (2 * x + 1) (2 * y + 1)).mp
      ⟨by omega, by omega, hpell⟩ with ⟨k, h1⟩ | ⟨k, h2⟩ | ⟨k, h3⟩
    · obtain ⟨hz1, _, _⟩ := solSeq_zsqrtd_mod_three k
      have heq : (⟨2 * x + 1, 2 * y + 1⟩ : Zsqrtd 10) =
          ⟨2 * solX (3 * k + 1) + 1, 2 * solY (3 * k + 1) + 1⟩ := by
        rw [h1, hz1, pow_add, pow_one, pow_mul, eps_sq]; ring
      have hx : x = solX (3 * k + 1) := by
        have := congrArg Zsqrtd.re heq; dsimp only at this; omega
      have hy' : y = solY (3 * k + 1) := by
        have := congrArg Zsqrtd.im heq; dsimp only at this; omega
      exact ⟨3 * k + 1, by omega, Prod.ext (hx.trans (solX_def _)) (hy'.trans (solY_def _))⟩
    · obtain ⟨_, hz2, _⟩ := solSeq_zsqrtd_mod_three k
      have heq : (⟨2 * x + 1, 2 * y + 1⟩ : Zsqrtd 10) =
          ⟨2 * solX (3 * k + 2) + 1, 2 * solY (3 * k + 2) + 1⟩ := by
        rw [h2, hz2, pow_mul, eps_sq]
      have hx : x = solX (3 * k + 2) := by
        have := congrArg Zsqrtd.re heq; dsimp only at this; omega
      have hy' : y = solY (3 * k + 2) := by
        have := congrArg Zsqrtd.im heq; dsimp only at this; omega
      exact ⟨3 * k + 2, by omega, Prod.ext (hx.trans (solX_def _)) (hy'.trans (solY_def _))⟩
    · obtain ⟨_, _, hz3⟩ := solSeq_zsqrtd_mod_three k
      have heq : (⟨2 * x + 1, 2 * y + 1⟩ : Zsqrtd 10) =
          ⟨2 * solX (3 * k + 3) + 1, 2 * solY (3 * k + 3) + 1⟩ := by
        rw [h3, hz3, pow_mul, eps_sq]
      have hx : x = solX (3 * k + 3) := by
        have := congrArg Zsqrtd.re heq; dsimp only at this; omega
      have hy' : y = solY (3 * k + 3) := by
        have := congrArg Zsqrtd.im heq; dsimp only at this; omega
      exact ⟨3 * k + 3, by omega, Prod.ext (hx.trans (solX_def _)) (hy'.trans (solY_def _))⟩
  · rintro ⟨n, hn, hp⟩
    rw [hp]
    exact solSeq_mem_solSet hn

/-- Recurrence (`\label{recurrence ab}`) for the sequence $(a_n, b_n) = (2x_n + 1, 2y_n + 1)$
($n \ge 1$) of odd positive integer solutions to $a^2 - 10b^2 = -9$ with $1 < b < a$, having
initial values $(a_1, b_1) = (9, 3)$, $(a_2, b_2) = (41, 13)$, $(a_3, b_3) = (79, 25)$ and
step relation $a_{n+3} = 19a_n + 60b_n$, $b_{n+3} = 6a_n + 19b_n$. -/
theorem odd_pell_neg_nine_recurrence :
    let a : ℕ → ℤ := fun n ↦ 2 * solX n + 1
    let b : ℕ → ℤ := fun n ↦ 2 * solY n + 1
    (a 1 = 9 ∧ b 1 = 3) ∧
    (a 2 = 41 ∧ b 2 = 13) ∧
    (a 3 = 79 ∧ b 3 = 25) ∧
    (∀ n : ℕ, 1 ≤ n →
      a (n + 3) = 19 * a n + 60 * b n ∧ b (n + 3) = 6 * a n + 19 * b n) ∧
    (∀ n : ℕ, 1 ≤ n → Odd (a n) ∧ Odd (b n)) ∧
    {p : ℤ × ℤ | 1 < p.2 ∧ p.2 < p.1 ∧ p.1 ^ 2 - 10 * p.2 ^ 2 = -9} =
      {p : ℤ × ℤ | ∃ n : ℕ, 1 ≤ n ∧ p = (a n, b n)} := by
  dsimp only
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    fun n hn ↦ ?_, fun n _ ↦ ⟨⟨solX n, rfl⟩, ⟨solY n, rfl⟩⟩, ?_⟩
  · rw [solX_add_three hn, solY_add_three hn]
    constructor <;> ring
  · ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun ⟨n, hn, hp⟩ ↦ ?_⟩
    · rcases (gt_one_pell_neg_nine_iff u v).mp h with ⟨k, h1⟩ | ⟨k, h2⟩ | ⟨k, h3⟩
      · obtain ⟨hz1, _, _⟩ := solSeq_zsqrtd_mod_three k
        have heq : (⟨u, v⟩ : Zsqrtd 10) =
            ⟨2 * solX (3 * k + 1) + 1, 2 * solY (3 * k + 1) + 1⟩ := by
          rw [h1, hz1, pow_add, pow_one, pow_mul, eps_sq]; ring
        exact ⟨3 * k + 1, by omega,
          Prod.ext (congrArg Zsqrtd.re heq) (congrArg Zsqrtd.im heq)⟩
      · obtain ⟨_, hz2, _⟩ := solSeq_zsqrtd_mod_three k
        have heq : (⟨u, v⟩ : Zsqrtd 10) =
            ⟨2 * solX (3 * k + 2) + 1, 2 * solY (3 * k + 2) + 1⟩ := by
          rw [h2, hz2, pow_mul, eps_sq]
        exact ⟨3 * k + 2, by omega,
          Prod.ext (congrArg Zsqrtd.re heq) (congrArg Zsqrtd.im heq)⟩
      · obtain ⟨_, _, hz3⟩ := solSeq_zsqrtd_mod_three k
        have heq : (⟨u, v⟩ : Zsqrtd 10) =
            ⟨2 * solX (3 * k + 3) + 1, 2 * solY (3 * k + 3) + 1⟩ := by
          rw [h3, hz3, pow_mul, eps_sq]
        exact ⟨3 * k + 3, by omega,
          Prod.ext (congrArg Zsqrtd.re heq) (congrArg Zsqrtd.im heq)⟩
    · obtain ⟨hy, hyx, hpell⟩ := (mem_solSet_iff_pell (solX n) (solY n)).mp (solSeq_mem_solSet hn)
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      exact ⟨by omega, by omega, hpell⟩

end Papers.arxiv_2103_05306
