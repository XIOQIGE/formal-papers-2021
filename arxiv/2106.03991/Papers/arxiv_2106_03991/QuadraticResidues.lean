module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas G. Draper, "Quantum Computers Can
   Find Quadratic Nonresidues in Deterministic Polynomial Time", arXiv:2106.03991,
   https://arxiv.org/abs/2106.03991. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Interval
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic Residues, Legendre Symbol, and Parity Balance

Formalizes Section 2 (`main.tex`, lines 122–175) of
Thomas G. Draper, *Quantum Computers Can Find Quadratic Nonresidues in Deterministic Polynomial
Time* (`arXiv:2106.03991`):

## Main definitions

* `Papers.arxiv_2106_03991.IsQuadraticResidue`: Definition 1 (`main.tex:123-126`).
* `Papers.arxiv_2106_03991.IsQuadraticNonresidue`: Definition 1 (`main.tex:123-126`).
* `Papers.arxiv_2106_03991.qnrFinset`, `evenQnrFinset`, `oddQnrFinset`: the quadratic
  nonresidues in `{1, …, p - 1}` and their even/odd subsets.

## Main results

* `legendreSym_eq_one_iff_isQuadraticResidue`, `legendreSym_eq_neg_one_iff_isQuadraticNonresidue`,
  `legendreSym_eq_zero_iff_modEq_zero`: 3-case characterization of Mathlib's `legendreSym`
  matching Definition 2 (`main.tex:127-129`).
* `card_quadraticResidues_zmod`, `card_quadraticNonresidues_zmod`: Equations `\eqref{pos}` and
  `\eqref{neg}` (`main.tex:133-138`).
* `legendreSym_neg_one_eq_pow`, `legendreSym_neg_one_cases`: Equation `\eqref{qnr1}`
  (`main.tex:139-145`).
* `legendreSym_two_eq_pow`, `legendreSym_two_cases`: Equation `\eqref{qnr2}` (`main.tex:146-152`).
* `neg_one_or_two_isQuadraticNonresidue`: the reduction to `p ≡ 1 [MOD 8]` (`main.tex:154-155`).
* `card_evenQnrFinset_eq_card_oddQnrFinset`, `card_evenQnrFinset`, `card_oddQnrFinset`:
  Lemma 1 (`main.tex:157-175`), proving that for any prime `p ≡ 1 [MOD 4]`, exactly `(p - 1) / 4`
  of the quadratic nonresidues in `{1, …, p - 1}` are even and `(p - 1) / 4` are odd.
-/

public section

namespace Papers.arxiv_2106_03991

/-! ### Definition 1: Quadratic residues and nonresidues -/

/-- Definition 1 (`main.tex:123-126`): an integer `a` with `gcd(a, p) = 1` is a *quadratic residue*
modulo `p` if `x ^ 2 ≡ a [ZMOD p]` has an integer solution `x`. -/
def IsQuadraticResidue (a p : ℤ) : Prop :=
  Int.gcd a p = 1 ∧ ∃ x : ℤ, x ^ 2 ≡ a [ZMOD p]

/-- Definition 1 (`main.tex:123-126`): an integer `a` with `gcd(a, p) = 1` is a
*quadratic nonresidue* modulo `p` if `x ^ 2 ≡ a [ZMOD p]` has no integer solution `x`. -/
def IsQuadraticNonresidue (a p : ℤ) : Prop :=
  Int.gcd a p = 1 ∧ ¬ ∃ x : ℤ, x ^ 2 ≡ a [ZMOD p]

private theorem exists_sq_modEq_iff_isSquare_zmod (a : ℤ) (p : ℕ) :
    (∃ x : ℤ, x ^ 2 ≡ a [ZMOD (p : ℤ)]) ↔ IsSquare (a : ZMod p) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(x : ZMod p), ?_⟩
    have hcast : ((x ^ 2 : ℤ) : ZMod p) = (a : ZMod p) :=
      (ZMod.intCast_eq_intCast_iff (x ^ 2) a p).mpr hx
    simpa [sq] using hcast.symm
  · rintro ⟨r, hr⟩
    refine ⟨r.val, ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    cases p with
    | zero =>
      let r' : ℤ := r
      have hr' : a = r' * r' := hr
      have hsq : (r'.natAbs : ℤ) ^ 2 = r' ^ 2 := Int.natAbs_sq r'
      change (r'.natAbs : ℤ) ^ 2 = a
      rw [hsq, sq]
      exact hr'.symm
    | succ n =>
      push_cast
      rw [ZMod.natCast_zmod_val, sq, ← hr]

private theorem int_gcd_eq_one_iff_zmod_ne_zero {p : ℕ} [hp : Fact p.Prime] (a : ℤ) :
    Int.gcd a (p : ℤ) = 1 ↔ (a : ZMod p) ≠ 0 := by
  have h1 : (a : ZMod p) = 0 ↔ (p : ℤ) ∣ a := ZMod.intCast_zmod_eq_zero_iff_dvd a p
  have h2 : Int.gcd a (p : ℤ) = 1 ↔ ¬ ((p : ℤ) ∣ a) := by
    rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
    change p.Coprime a.natAbs ↔ ¬ ((p : ℤ) ∣ a)
    rw [hp.out.coprime_iff_not_dvd, Int.natCast_dvd]
  exact h2.trans (not_congr h1.symm)

/-! ### Definition 2: Legendre symbol characterization -/

/-- Definition 2, case 1 (`main.tex:127-129`): for an odd prime `p`, `legendreSym p a = 1` iff `a`
is a quadratic residue modulo `p`. -/
theorem legendreSym_eq_one_iff_isQuadraticResidue {p : ℕ} [hp : Fact p.Prime] (a : ℤ) :
    legendreSym p a = 1 ↔ IsQuadraticResidue a p := by
  constructor
  · intro h
    have ha0 : (a : ZMod p) ≠ 0 := by
      intro h0
      rw [← legendreSym.eq_zero_iff] at h0
      omega
    exact ⟨(int_gcd_eq_one_iff_zmod_ne_zero a).mpr ha0,
      (exists_sq_modEq_iff_isSquare_zmod a p).mpr ((legendreSym.eq_one_iff p ha0).mp h)⟩
  · rintro ⟨hgcd, hsq⟩
    have ha0 : (a : ZMod p) ≠ 0 := (int_gcd_eq_one_iff_zmod_ne_zero a).mp hgcd
    exact (legendreSym.eq_one_iff p ha0).mpr ((exists_sq_modEq_iff_isSquare_zmod a p).mp hsq)

/-- Definition 2, case 2 (`main.tex:127-129`): for an odd prime `p`, `legendreSym p a = -1` iff
`a` is a quadratic nonresidue modulo `p`. -/
theorem legendreSym_eq_neg_one_iff_isQuadraticNonresidue {p : ℕ} [hp : Fact p.Prime] (a : ℤ) :
    legendreSym p a = -1 ↔ IsQuadraticNonresidue a p := by
  constructor
  · intro h
    have ha0 : (a : ZMod p) ≠ 0 := by
      intro h0
      rw [← legendreSym.eq_zero_iff] at h0
      omega
    exact ⟨(int_gcd_eq_one_iff_zmod_ne_zero a).mpr ha0,
      mt (exists_sq_modEq_iff_isSquare_zmod a p).mp ((legendreSym.eq_neg_one_iff p).mp h)⟩
  · rintro ⟨hgcd, hnsq⟩
    exact (legendreSym.eq_neg_one_iff p).mpr (mt (exists_sq_modEq_iff_isSquare_zmod a p).mpr hnsq)

/-- Definition 2, case 3 (`main.tex:127-129`): for a prime `p`, `legendreSym p a = 0` iff
`a ≡ 0 [ZMOD p]`. -/
theorem legendreSym_eq_zero_iff_modEq_zero {p : ℕ} [Fact p.Prime] (a : ℤ) :
    legendreSym p a = 0 ↔ a ≡ 0 [ZMOD (p : ℤ)] := by
  rw [legendreSym.eq_zero_iff, ← ZMod.intCast_eq_intCast_iff]
  simp

/-! ### Equations (2)–(5): Counts and supplementary laws -/

private theorem card_isSquare_zmod_ne_zero {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2) :
    (Finset.univ.filter fun a : ZMod p ↦ a ≠ 0 ∧ IsSquare a).card = (p - 1) / 2 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hodd' : p % 2 = 1 := by
    have := hp.out.eq_two_or_odd
    omega
  -- Map `x ↦ x^2` on `ZMod p \ {0}` is 2-to-1 onto nonzero squares.
  let S := (Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p ↦ x ≠ 0)
  let Q := (Finset.univ : Finset (ZMod p)).filter (fun a : ZMod p ↦ a ≠ 0 ∧ IsSquare a)
  have himg : S.image (fun x : ZMod p ↦ x ^ 2) = Q := by
    ext a
    simp only [S, Q, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨pow_ne_zero 2 hx, ⟨x, by ring⟩⟩
    · rintro ⟨ha0, x, hx⟩
      refine ⟨x, ?_, by simpa [sq] using hx.symm⟩
      intro hx0
      rw [hx0, mul_zero] at hx
      exact ha0 hx
  have hfib : ∀ a ∈ Q, (S.filter fun x ↦ x ^ 2 = a).card = 2 := by
    intro a ha
    have ha' : a ≠ 0 ∧ IsSquare a := (Finset.mem_filter.mp ha).2
    rcases ha'.2 with ⟨x, hx⟩
    have hxsq : x ^ 2 = a := by simpa [sq] using hx.symm
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hxsq
      exact ha'.1 hxsq.symm
    have hne : x ≠ -x := by
      intro hneg
      have h2x : (2 : ZMod p) * x = 0 := by
        calc (2 : ZMod p) * x = x + x := two_mul x
          _ = x + (-(-x)) := by rw [neg_neg]
          _ = 0 := by rw [← hneg]; ring
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h2z
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
        have := Nat.le_of_dvd (by norm_num) hdvd
        omega
      exact (mul_ne_zero h2ne hx0) h2x
    have hset : S.filter (fun y ↦ y ^ 2 = a) = {x, -x} := by
      ext y
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hy⟩
        have hdiff : (y - x) * (y + x) = 0 := by
          calc (y - x) * (y + x) = y ^ 2 - x ^ 2 := by ring
            _ = a - a := by rw [hy, hxsq]
            _ = 0 := sub_self a
        rcases mul_eq_zero.mp hdiff with h1 | h2
        · left; exact sub_eq_zero.mp h1
        · right; exact eq_neg_of_add_eq_zero_left h2
      · rintro (rfl | rfl)
        · exact ⟨hx0, hxsq⟩
        · exact ⟨neg_ne_zero.mpr hx0, by rw [neg_sq, hxsq]⟩
    rw [hset, Finset.card_pair hne]
  have hsum := Finset.card_eq_sum_card_image (fun x : ZMod p ↦ x ^ 2) S
  rw [himg, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
  have hScard : S.card = p - 1 := by
    have hcompl : S = Finset.univ.erase (0 : ZMod p) := by
      ext x; simp [S]
    rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [hScard] at hsum
  dsimp only [Q] at hsum
  omega

/-- Equation `\eqref{pos}` (`main.tex:133-135`): for an odd prime `p`, exactly `(p - 1) / 2`
elements `a ∈ ZMod p` satisfy `legendreSym p a.val = 1`. -/
theorem card_quadraticResidues_zmod {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2) :
    (Finset.univ.filter fun a : ZMod p ↦ legendreSym p (a.val : ℤ) = 1).card = (p - 1) / 2 := by
  have heq : (Finset.univ.filter fun a : ZMod p ↦ legendreSym p (a.val : ℤ) = 1) =
      Finset.univ.filter fun a : ZMod p ↦ a ≠ 0 ∧ IsSquare a := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcast : ((a.val : ℤ) : ZMod p) = a := by simp
    constructor
    · intro h
      have ha0 : a ≠ 0 := by
        intro h0
        have hzero : legendreSym p (a.val : ℤ) = 0 :=
          (legendreSym.eq_zero_iff p _).mpr (by rw [hcast, h0])
        omega
      refine ⟨ha0, ?_⟩
      have ha0' : ((a.val : ℤ) : ZMod p) ≠ 0 := by rwa [hcast]
      have hsq := (legendreSym.eq_one_iff p ha0').mp h
      rwa [hcast] at hsq
    · rintro ⟨ha0, hsq⟩
      have ha0' : ((a.val : ℤ) : ZMod p) ≠ 0 := by rwa [hcast]
      exact (legendreSym.eq_one_iff p ha0').mpr (by rwa [hcast])
  rw [heq]
  exact card_isSquare_zmod_ne_zero hodd

/-- Equation `\eqref{neg}` (`main.tex:136-138`): for an odd prime `p`, exactly `(p - 1) / 2`
elements `a ∈ ZMod p` satisfy `legendreSym p a.val = -1`. -/
theorem card_quadraticNonresidues_zmod {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2) :
    (Finset.univ.filter fun a : ZMod p ↦ legendreSym p (a.val : ℤ) = -1).card = (p - 1) / 2 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hodd' : p % 2 = 1 := by
    have := hp.out.eq_two_or_odd
    omega
  let S := (Finset.univ : Finset (ZMod p)).filter (fun a : ZMod p ↦ a ≠ 0)
  let P := Finset.univ.filter (fun a : ZMod p ↦ legendreSym p (a.val : ℤ) = 1)
  let N := Finset.univ.filter (fun a : ZMod p ↦ legendreSym p (a.val : ℤ) = -1)
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro a haP haN
    have h1 := (Finset.mem_filter.mp haP).2
    have h2 := (Finset.mem_filter.mp haN).2
    omega
  have hunion : P ∪ N = S := by
    ext a
    simp only [P, N, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcast : ((a.val : ℤ) : ZMod p) = a := by simp
    constructor
    · rintro (h | h) <;> intro ha0
      · have := (legendreSym.eq_zero_iff p (a.val : ℤ)).mpr (by rw [hcast, ha0]); omega
      · have := (legendreSym.eq_zero_iff p (a.val : ℤ)).mpr (by rw [hcast, ha0]); omega
    · intro ha0
      exact legendreSym.eq_one_or_neg_one p (by rwa [hcast])
  have hScard : S.card = p - 1 := by
    have hcompl : S = Finset.univ.erase (0 : ZMod p) := by ext x; simp [S]
    rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hcard : P.card + N.card = p - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hScard]
  have hP : P.card = (p - 1) / 2 := card_quadraticResidues_zmod hodd (p := p)
  dsimp only [N] at hcard
  omega

/-- Equation `\eqref{qnr1}` (`main.tex:139-145`): first supplementary law
`legendreSym p (-1) = (-1) ^ ((p - 1) / 2)`. -/
theorem legendreSym_neg_one_eq_pow {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2) :
    legendreSym p (-1) = (-1 : ℤ) ^ ((p - 1) / 2) := by
  have hp_odd : p % 2 = 1 := by have := hp.out.eq_two_or_odd; omega
  rw [legendreSym.at_neg_one hodd, ZMod.χ₄_nat_mod_four]
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod with h1 | h3
  · have heven : Even ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
    rw [h1, Even.neg_one_pow heven]
    rfl
  · have hodd_exp : Odd ((p - 1) / 2) := ⟨(p - 3) / 4, by omega⟩
    rw [h3, Odd.neg_one_pow hodd_exp]
    rfl

/-- Equation `\eqref{qnr1}` (`main.tex:139-145`), piecewise form modulo `4`. -/
theorem legendreSym_neg_one_cases {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2) :
    (p % 4 = 1 → legendreSym p (-1) = 1) ∧ (p % 4 = 3 → legendreSym p (-1) = -1) := by
  constructor <;> intro h <;> rw [legendreSym.at_neg_one hodd, ZMod.χ₄_nat_mod_four, h] <;> rfl

/-- Equation `\eqref{qnr2}` (`main.tex:146-152`): second supplementary law
`legendreSym p 2 = (-1) ^ ((p ^ 2 - 1) / 8)`. -/
theorem legendreSym_two_eq_pow {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2) :
    legendreSym p 2 = (-1 : ℤ) ^ ((p ^ 2 - 1) / 8) := by
  have hp_odd : p % 2 = 1 := by have := hp.out.eq_two_or_odd; omega
  rw [legendreSym.at_two hodd, ZMod.χ₈_nat_mod_eight]
  obtain ⟨q, r, hr, hpq⟩ : ∃ q r, r < 8 ∧ p = 8 * q + r := ⟨p / 8, p % 8, by omega, by omega⟩
  have hrmod : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by omega
  rcases hrmod with rfl | rfl | rfl | rfl
  · have hmod8 : p % 8 = 1 := by omega
    have heven : Even ((p ^ 2 - 1) / 8) := ⟨4 * q ^ 2 + q, by
      have hsq : p ^ 2 - 1 = 8 * (8 * q ^ 2 + 2 * q) :=
        Nat.sub_eq_of_eq_add (by rw [hpq]; ring)
      rw [hsq, Nat.mul_div_cancel_left _ (by norm_num)]; ring⟩
    rw [hmod8, Even.neg_one_pow heven]; rfl
  · have hmod8 : p % 8 = 3 := by omega
    have hodd_e : Odd ((p ^ 2 - 1) / 8) := ⟨4 * q ^ 2 + 3 * q, by
      have hsq : p ^ 2 - 1 = 8 * (8 * q ^ 2 + 6 * q + 1) :=
        Nat.sub_eq_of_eq_add (by rw [hpq]; ring)
      rw [hsq, Nat.mul_div_cancel_left _ (by norm_num)]; ring⟩
    rw [hmod8, Odd.neg_one_pow hodd_e]; rfl
  · have hmod8 : p % 8 = 5 := by omega
    have hodd_e : Odd ((p ^ 2 - 1) / 8) := ⟨4 * q ^ 2 + 5 * q + 1, by
      have hsq : p ^ 2 - 1 = 8 * (8 * q ^ 2 + 10 * q + 3) :=
        Nat.sub_eq_of_eq_add (by rw [hpq]; ring)
      rw [hsq, Nat.mul_div_cancel_left _ (by norm_num)]; ring⟩
    rw [hmod8, Odd.neg_one_pow hodd_e]; rfl
  · have hmod8 : p % 8 = 7 := by omega
    have heven : Even ((p ^ 2 - 1) / 8) := ⟨4 * q ^ 2 + 7 * q + 3, by
      have hsq : p ^ 2 - 1 = 8 * (8 * q ^ 2 + 14 * q + 6) :=
        Nat.sub_eq_of_eq_add (by rw [hpq]; ring)
      rw [hsq, Nat.mul_div_cancel_left _ (by norm_num)]; ring⟩
    rw [hmod8, Even.neg_one_pow heven]; rfl

/-- Equation `\eqref{qnr2}` (`main.tex:146-152`), piecewise form modulo `8`. -/
theorem legendreSym_two_cases {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2) :
    ((p % 8 = 1 ∨ p % 8 = 7) → legendreSym p 2 = 1) ∧
      ((p % 8 = 3 ∨ p % 8 = 5) → legendreSym p 2 = -1) := by
  constructor
  · rintro (h | h) <;> rw [legendreSym.at_two hodd, ZMod.χ₈_nat_mod_eight, h] <;> rfl
  · rintro (h | h) <;> rw [legendreSym.at_two hodd, ZMod.χ₈_nat_mod_eight, h] <;> rfl

/-- Observation (`main.tex:154-155`): for any odd prime `p` with `p % 8 ≠ 1`, either `-1` or `2`
is a quadratic nonresidue modulo `p`. -/
theorem neg_one_or_two_isQuadraticNonresidue {p : ℕ} [hp : Fact p.Prime]
    (hodd : p ≠ 2) (h8 : p % 8 ≠ 1) :
    IsQuadraticNonresidue (-1) p ∨ IsQuadraticNonresidue 2 p := by
  have hp_odd : p % 2 = 1 := by have := hp.out.eq_two_or_odd; omega
  have hmod : p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hmod with h3 | h5 | h7
  · right
    exact (legendreSym_eq_neg_one_iff_isQuadraticNonresidue 2).mp
      ((legendreSym_two_cases hodd).2 (Or.inl h3))
  · right
    exact (legendreSym_eq_neg_one_iff_isQuadraticNonresidue 2).mp
      ((legendreSym_two_cases hodd).2 (Or.inr h5))
  · left
    exact (legendreSym_eq_neg_one_iff_isQuadraticNonresidue (-1)).mp
      ((legendreSym_neg_one_cases hodd).2 (by omega))

/-! ### Lemma 1: Parity balance of quadratic nonresidues for `p ≡ 1 [MOD 4]` -/

/-- The finite set of quadratic nonresidues of a prime `p` represented in `{1, …, p - 1}`. -/
def qnrFinset (p : ℕ) [Fact p.Prime] : Finset ℕ :=
  (Finset.Ico 1 p).filter fun x ↦ legendreSym p (x : ℤ) = -1

/-- The even quadratic nonresidues of a prime `p` in `{1, …, p - 1}`. -/
def evenQnrFinset (p : ℕ) [Fact p.Prime] : Finset ℕ :=
  (qnrFinset p).filter Even

/-- The odd quadratic nonresidues of a prime `p` in `{1, …, p - 1}`. -/
def oddQnrFinset (p : ℕ) [Fact p.Prime] : Finset ℕ :=
  (qnrFinset p).filter Odd

/-- Membership characterization for `qnrFinset`. -/
theorem mem_qnrFinset_iff {p : ℕ} [Fact p.Prime] {x : ℕ} :
    x ∈ qnrFinset p ↔ 1 ≤ x ∧ x < p ∧ legendreSym p (x : ℤ) = -1 := by
  simp [qnrFinset, and_assoc]

/-- Membership characterization for `evenQnrFinset`. -/
theorem mem_evenQnrFinset_iff {p : ℕ} [Fact p.Prime] {x : ℕ} :
    x ∈ evenQnrFinset p ↔ x ∈ qnrFinset p ∧ Even x := by
  simp [evenQnrFinset]

/-- Membership characterization for `oddQnrFinset`. -/
theorem mem_oddQnrFinset_iff {p : ℕ} [Fact p.Prime] {x : ℕ} :
    x ∈ oddQnrFinset p ↔ x ∈ qnrFinset p ∧ Odd x := by
  simp [oddQnrFinset]

/-- Every element of `qnrFinset p` is a quadratic nonresidue modulo `p`. -/
theorem isQuadraticNonresidue_of_mem_qnrFinset {p : ℕ} [Fact p.Prime] {x : ℕ}
    (hx : x ∈ qnrFinset p) : IsQuadraticNonresidue (x : ℤ) p :=
  (legendreSym_eq_neg_one_iff_isQuadraticNonresidue (x : ℤ)).mp (mem_qnrFinset_iff.mp hx).2.2

/-- Equation `\eqref{neg}` on the canonical representatives `{1, …, p - 1}`: for an odd prime `p`,
there are `(p - 1) / 2` quadratic nonresidues in `{1, …, p - 1}`. -/
theorem card_qnrFinset {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2) :
    (qnrFinset p).card = (p - 1) / 2 := by
  have hppos : 0 < p := hp.out.pos
  have hbij : (qnrFinset p).card =
      (Finset.univ.filter fun a : ZMod p ↦ legendreSym p (a.val : ℤ) = -1).card := by
    refine Finset.card_bij (fun x _ ↦ (x : ZMod p)) ?_ ?_ ?_
    · intro x hx
      rw [mem_qnrFinset_iff] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ZMod.val_natCast_of_lt hx.2.1]
      exact hx.2.2
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [mem_qnrFinset_iff] at hx₁ hx₂
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt hx₁.2.1, ZMod.val_natCast_of_lt hx₂.2.1] at hval
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨a.val, ?_, ZMod.natCast_zmod_val a⟩
      rw [mem_qnrFinset_iff]
      refine ⟨?_, ZMod.val_lt a, ha⟩
      by_contra h0
      have hav : a.val = 0 := by omega
      rw [hav, Nat.cast_zero, legendreSym.at_zero] at ha
      omega
  rw [hbij, card_quadraticNonresidues_zmod hodd]

/-- Complementing `x ↦ p - x` preserves `qnrFinset p` when `p ≡ 1 [MOD 4]`. -/
theorem sub_mem_qnrFinset {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    {x : ℕ} (hx : x ∈ qnrFinset p) : p - x ∈ qnrFinset p := by
  have hodd : p ≠ 2 := by omega
  rw [mem_qnrFinset_iff] at hx ⊢
  refine ⟨by omega, by omega, ?_⟩
  have hcast : ((p - x : ℕ) : ℤ) = (p : ℤ) - (x : ℤ) := by omega
  rw [hcast, show (p : ℤ) - (x : ℤ) = -(x : ℤ) + (p : ℤ) by ring, legendreSym.mod,
    Int.add_emod_right, ← legendreSym.mod, legendreSym.at_neg hodd, ZMod.χ₄_nat_mod_four, hp4]
  simpa using hx.2.2

/-- Lemma 1 (`main.tex:157-175`): for any prime `p ≡ 1 [MOD 4]`, the involution `x ↦ p - x`
establishes a bijection between the even and odd quadratic nonresidues in `{1, …, p - 1}`,
so both subsets have the same cardinality. -/
theorem card_evenQnrFinset_eq_card_oddQnrFinset {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    (evenQnrFinset p).card = (oddQnrFinset p).card := by
  have hp_odd : Odd p := ⟨p / 2, by omega⟩
  refine Finset.card_bij (fun x _ ↦ p - x) ?_ ?_ ?_
  · intro x hx
    rw [mem_evenQnrFinset_iff] at hx
    rw [mem_oddQnrFinset_iff]
    have hxlt : x < p := (mem_qnrFinset_iff.mp hx.1).2.1
    refine ⟨sub_mem_qnrFinset hp4 hx.1, ?_⟩
    rcases hx.2 with ⟨k, rfl⟩
    exact ⟨(p - 1) / 2 - k, by omega⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 := (mem_qnrFinset_iff.mp (mem_evenQnrFinset_iff.mp hx₁).1).2.1
    have h2 := (mem_qnrFinset_iff.mp (mem_evenQnrFinset_iff.mp hx₂).1).2.1
    omega
  · intro y hy
    rw [mem_oddQnrFinset_iff] at hy
    have hylt : y < p := (mem_qnrFinset_iff.mp hy.1).2.1
    refine ⟨p - y, ?_, by omega⟩
    rw [mem_evenQnrFinset_iff]
    refine ⟨sub_mem_qnrFinset hp4 hy.1, ?_⟩
    rcases hy.2 with ⟨k, rfl⟩
    exact ⟨(p - 1) / 2 - k, by omega⟩

/-- The even and odd quadratic nonresidues partition `qnrFinset p`. -/
theorem disjoint_evenQnrFinset_oddQnrFinset {p : ℕ} [Fact p.Prime] :
    Disjoint (evenQnrFinset p) (oddQnrFinset p) := by
  rw [Finset.disjoint_left]
  intro x he ho
  exact (Nat.not_even_iff_odd.mpr (mem_oddQnrFinset_iff.mp ho).2)
    (mem_evenQnrFinset_iff.mp he).2

/-- The union of `evenQnrFinset p` and `oddQnrFinset p` is `qnrFinset p`. -/
theorem union_evenQnrFinset_oddQnrFinset {p : ℕ} [Fact p.Prime] :
    evenQnrFinset p ∪ oddQnrFinset p = qnrFinset p := by
  ext x
  simp only [Finset.mem_union, mem_evenQnrFinset_iff, mem_oddQnrFinset_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases Nat.even_or_odd x with he | ho
    · exact Or.inl ⟨h, he⟩
    · exact Or.inr ⟨h, ho⟩

/-- Lemma 1 (`main.tex:157-175`): for any prime `p ≡ 1 [MOD 4]`, there are exactly `(p - 1) / 4`
even quadratic nonresidues in `{1, …, p - 1}`. -/
theorem card_evenQnrFinset {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    (evenQnrFinset p).card = (p - 1) / 4 := by
  have hodd : p ≠ 2 := by omega
  have hsum : (evenQnrFinset p).card + (oddQnrFinset p).card = (qnrFinset p).card := by
    rw [← Finset.card_union_of_disjoint disjoint_evenQnrFinset_oddQnrFinset,
      union_evenQnrFinset_oddQnrFinset]
  have htot := card_qnrFinset hodd (p := p)
  have heq := card_evenQnrFinset_eq_card_oddQnrFinset hp4 (p := p)
  omega

/-- Lemma 1 (`main.tex:157-175`): for any prime `p ≡ 1 [MOD 4]`, there are exactly `(p - 1) / 4`
odd quadratic nonresidues in `{1, …, p - 1}`. -/
theorem card_oddQnrFinset {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    (oddQnrFinset p).card = (p - 1) / 4 := by
  rw [← card_evenQnrFinset_eq_card_oddQnrFinset hp4, card_evenQnrFinset hp4]

end Papers.arxiv_2106_03991
