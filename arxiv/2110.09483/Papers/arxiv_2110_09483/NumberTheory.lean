module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas G. Draper, "Evaluating NISQ Devices
   with Quadratic Nonresidues", arXiv:2110.09483, https://arxiv.org/abs/2110.09483. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Quadratic Nonresidues and Fermat Primes (Sections 2 and 7)

This module formalizes the number-theoretic definitions and results from Sections 2 and 7 of
Thomas G. Draper, *Evaluating NISQ Devices with Quadratic Nonresidues* (`arXiv:2110.09483`).

## Main definitions

* `Papers.arxiv_2110_09483.IsQuadResidue`: Definition 1 (`main.tex:320-324`), quadratic residue
  modulo an integer `p` coprime to `a`.
* `Papers.arxiv_2110_09483.IsQuadNonresidue`: Definition 1 (`main.tex:320-324`), quadratic
  nonresidue modulo `p`.
* `Papers.arxiv_2110_09483.fermatNumber`: the `n`-th Fermat number `F_n = 2^(2^n) + 1`.

## Main results

* `legendreSym_trichotomy`, `legendreSym_eq_zero_iff_modEq`: Definition 2 (`main.tex:326-337`),
  three-way characterization of `legendreSym p a` via `IsQuadResidue`, `IsQuadNonresidue`, and
  divisibility.
* `card_quadResidues_zmod`, `card_quadNonresidues_zmod`: Equations `\ref{pos}` and `\ref{neg}`
  (`main.tex:370-375`), counting quadratic residues and nonresidues in `ZMod p`.
* `legendreSym_neg_one_eq_pow`, `legendreSym_two_eq_pow`: Equations `\ref{qnr1}` and `\ref{qnr2}`
  (`main.tex:376-389`), and `neg_one_or_two_isQuadNonresidue_of_mod_eight_ne_one` (`main.tex:391`).
* `card_even_qnr_Ico`, `card_odd_qnr_Ico`: Lemma 1 (`main.tex:394-412`), showing half of the
  quadratic nonresidues in `{1, ..., p - 1}` are even and half are odd when `p ≡ 1 (mod 4)`.
* `legendreSym_prime_eq_mod`: Lemma 2 (``, `main.tex:421-428`), quadratic
  reciprocity reduction `(q / p) = (p mod q / q)` for `p ≡ 1 (mod 4)` and odd prime `q < p`.
* `exists_eq_two_pow_of_prime_two_pow_add_one`, `fermat_qnr_lt_two_pow`, `card_fermat_qnr_range`:
  Section 7 (`main.tex:762-794`) divisibility, primality of `F_0..F_4`, and balanced QNR counts
  for Fermat primes.
-/

public section

namespace Papers.arxiv_2110_09483

/-! ### Definition 1 & Definition 2: Quadratic (Non)Residues and the Legendre Symbol -/

/-- Definition 1 (`main.tex:320-324`): an integer `a` coprime to `p` is a *quadratic residue*
modulo `p` if `x ^ 2 ≡ a [ZMOD p]` has an integer solution `x`. -/
def IsQuadResidue (a p : ℤ) : Prop :=
  Int.gcd a p = 1 ∧ ∃ x : ℤ, x ^ 2 ≡ a [ZMOD p]

/-- Definition 1 (`main.tex:320-324`): an integer `a` coprime to `p` is a *quadratic nonresidue*
modulo `p` if `x ^ 2 ≡ a [ZMOD p]` has no integer solution `x`. -/
def IsQuadNonresidue (a p : ℤ) : Prop :=
  Int.gcd a p = 1 ∧ ¬ ∃ x : ℤ, x ^ 2 ≡ a [ZMOD p]

/-- Characterization of `IsQuadResidue` in terms of `IsSquare` in `ZMod p`. -/
theorem isQuadResidue_iff_isSquare_zmod (a : ℤ) (p : ℕ) :
    IsQuadResidue a p ↔ Int.gcd a p = 1 ∧ IsSquare (a : ZMod p) := by
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(x : ZMod p), ?_⟩
    have h := (ZMod.intCast_eq_intCast_iff (x ^ 2) a p).2 hx
    simpa [sq] using h.symm
  · rintro ⟨y, hy⟩
    by_cases hp : p = 0
    · subst hp
      let y' : ℤ := y
      refine ⟨y', ?_⟩
      change y' ^ 2 ≡ a [ZMOD 0]
      rw [Int.modEq_zero_iff, sq]
      exact hy.symm
    · have : NeZero p := ⟨hp⟩
      refine ⟨y.val, ?_⟩
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, sq]
      exact hy.symm

/-- Characterization of `IsQuadNonresidue` in terms of `¬ IsSquare` in `ZMod p`. -/
theorem isQuadNonresidue_iff_not_isSquare_zmod (a : ℤ) (p : ℕ) :
    IsQuadNonresidue a p ↔ Int.gcd a p = 1 ∧ ¬ IsSquare (a : ZMod p) := by
  refine and_congr_right fun _ ↦ not_congr ?_
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(x : ZMod p), ?_⟩
    have h := (ZMod.intCast_eq_intCast_iff (x ^ 2) a p).2 hx
    simpa [sq] using h.symm
  · rintro ⟨y, hy⟩
    by_cases hp : p = 0
    · subst hp
      let y' : ℤ := y
      refine ⟨y', ?_⟩
      change y' ^ 2 ≡ a [ZMOD 0]
      rw [Int.modEq_zero_iff, sq]
      exact hy.symm
    · have : NeZero p := ⟨hp⟩
      refine ⟨y.val, ?_⟩
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, sq]
      exact hy.symm

/-- For a prime `p`, `Int.gcd a p = 1` iff `(a : ZMod p) ≠ 0`. -/
theorem int_gcd_eq_one_iff_zmod_ne_zero {p : ℕ} [Fact p.Prime] (a : ℤ) :
    Int.gcd a p = 1 ↔ (a : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hgcd hdvd
    have h1 : p ∣ Int.gcd a p := Nat.dvd_gcd (Int.natCast_dvd.mp hdvd) dvd_rfl
    rw [hgcd] at h1
    exact hp.not_dvd_one h1
  · intro hndvd
    rcases (hp.coprime_iff_not_dvd).2 (fun h ↦ hndvd (Int.natCast_dvd.mpr h)) with hcop
    simpa [Int.gcd, Nat.coprime_comm] using hcop

/-- Definition 2 (`main.tex:326-337`): `legendreSym p a = 1` iff `a` is a quadratic residue mod
prime `p`. -/
theorem legendreSym_eq_one_iff_isQuadResidue {p : ℕ} [Fact p.Prime] (a : ℤ) :
    legendreSym p a = 1 ↔ IsQuadResidue a p := by
  rw [isQuadResidue_iff_isSquare_zmod, int_gcd_eq_one_iff_zmod_ne_zero]
  constructor
  · intro h
    have ha : (a : ZMod p) ≠ 0 := by
      intro h0
      rw [← legendreSym.eq_zero_iff] at h0
      omega
    exact ⟨ha, (legendreSym.eq_one_iff p ha).1 h⟩
  · rintro ⟨ha, hsq⟩
    exact (legendreSym.eq_one_iff p ha).2 hsq

/-- Definition 2 (`main.tex:326-337`): `legendreSym p a = -1` iff `a` is a quadratic nonresidue mod
prime `p`. -/
theorem legendreSym_eq_neg_one_iff_isQuadNonresidue {p : ℕ} [Fact p.Prime] (a : ℤ) :
    legendreSym p a = -1 ↔ IsQuadNonresidue a p := by
  rw [isQuadNonresidue_iff_not_isSquare_zmod, int_gcd_eq_one_iff_zmod_ne_zero]
  constructor
  · intro h
    have ha : (a : ZMod p) ≠ 0 := by
      intro h0
      rw [← legendreSym.eq_zero_iff] at h0
      omega
    exact ⟨ha, (legendreSym.eq_neg_one_iff p).1 h⟩
  · rintro ⟨_, hnsq⟩
    exact (legendreSym.eq_neg_one_iff p).2 hnsq

/-- Definition 2 (`main.tex:326-337`): `legendreSym p a = 0` iff `a ≡ 0 [ZMOD p]`. -/
theorem legendreSym_eq_zero_iff_modEq {p : ℕ} [Fact p.Prime] (a : ℤ) :
    legendreSym p a = 0 ↔ a ≡ 0 [ZMOD p] := by
  rw [legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.modEq_zero_iff_dvd]

/-- Definition 2 (`main.tex:326-337`, Eq. 1): complete three-way characterization of the Legendre
symbol for a prime `p`. -/
theorem legendreSym_trichotomy {p : ℕ} [Fact p.Prime] (a : ℤ) :
    (IsQuadResidue a p → legendreSym p a = 1) ∧
    (IsQuadNonresidue a p → legendreSym p a = -1) ∧
    (a ≡ 0 [ZMOD p] → legendreSym p a = 0) :=
  ⟨(legendreSym_eq_one_iff_isQuadResidue a).2,
   (legendreSym_eq_neg_one_iff_isQuadNonresidue a).2,
   (legendreSym_eq_zero_iff_modEq a).2⟩

/-- Section 2.1 (`main.tex:352`): the Jacobi symbol agrees with the Legendre symbol at every
prime `p`. -/
theorem jacobiSym_eq_legendreSym {p : ℕ} [Fact p.Prime] (a : ℤ) :
    jacobiSym a p = legendreSym p a :=
  (jacobiSym.legendreSym.to_jacobiSym p a).symm

/-! ### Section 2.2: Basic Number Theory for Quadratic Residues -/

/-- Exact count of quadratic residues in `ZMod p` (Eq. `\ref{pos}`, `main.tex:370-372`). -/
theorem card_quadResidues_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (Finset.univ.filter fun a : ZMod p ↦ legendreSym p a.val = 1).card = (p - 1) / 2 := by
  have hprime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hprime.odd_of_ne_two hp |> Nat.odd_iff.mp
  let sqMap : (ZMod p)ˣ → ZMod p := fun u ↦ (u : ZMod p) ^ 2
  have himg : (Finset.univ.image sqMap) =
      Finset.univ.filter fun a : ZMod p ↦ legendreSym p a.val = 1 := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, sqMap]
    constructor
    · rintro ⟨u, rfl⟩
      have hne : ((u : ZMod p) ^ 2 : ZMod p) ≠ 0 := pow_ne_zero 2 u.ne_zero
      rw [legendreSym.eq_one_iff p (by simp)]
      exact ⟨u, by simp [sq]⟩
    · intro hleg
      have ha0 : (a : ZMod p) ≠ 0 := by
        intro h0
        have : legendreSym p a.val = 0 := (legendreSym.eq_zero_iff p a.val).2 (by simpa using h0)
        omega
      obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff p (by simpa using ha0)).1 hleg
      have hx0 : x ≠ 0 := by
        intro h0
        subst h0
        simp only [mul_zero, Int.cast_natCast, ZMod.natCast_zmod_val] at hx
        exact ha0 hx
      refine ⟨Units.mk0 x hx0, ?_⟩
      simpa [sq] using hx.symm
  rw [← himg]
  have hfiber : ∀ b ∈ Finset.univ.image sqMap,
      (Finset.univ.filter fun u : (ZMod p)ˣ ↦ sqMap u = b).card = 2 := by
    intro b hb
    rcases Finset.mem_image.1 hb with ⟨u, -, rfl⟩
    have hset : (Finset.univ.filter fun v : (ZMod p)ˣ ↦ sqMap v = sqMap u) = {u, -u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, sqMap]
      constructor
      · intro hv
        have hsq : ((v : ZMod p) - u) * ((v : ZMod p) + u) = 0 := by
          linear_combination hv
        rcases mul_eq_zero.1 hsq with h1 | h2
        · left
          exact Units.ext (sub_eq_zero.1 h1)
        · right
          exact Units.ext (eq_neg_of_add_eq_zero_left h2)
      · rintro (rfl | rfl) <;> simp
    rw [hset, Finset.card_pair]
    intro heq
    have h2u : (2 : ZMod p) * (u : ZMod p) = 0 := by
      have : (u : ZMod p) = -(u : ZMod p) := congrArg Units.val heq
      linear_combination this
    rcases mul_eq_zero.1 h2u with h2 | hu0
    · have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h2)
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have h2le : 2 ≤ p := hprime.two_le
      omega
    · exact u.ne_zero hu0
  have htotal : (Finset.univ : Finset (ZMod p)ˣ).card = (Finset.univ.image sqMap).card * 2 := by
    have := Finset.card_eq_sum_card_fiberwise (f := sqMap) (s := Finset.univ)
      (t := Finset.univ.image sqMap) (fun x _ ↦ Finset.mem_image_of_mem sqMap (Finset.mem_univ x))
    rw [this, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hcard_units : (Finset.univ : Finset (ZMod p)ˣ).card = p - 1 := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hprime]
  rw [hcard_units] at htotal
  omega

/-- Exact count of quadratic nonresidues in `ZMod p` (Eq. `\ref{neg}`, `main.tex:373-375`). -/
theorem card_quadNonresidues_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (Finset.univ.filter fun a : ZMod p ↦ legendreSym p a.val = -1).card = (p - 1) / 2 := by
  have hprime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hprime.odd_of_ne_two hp)
  have hqr := card_quadResidues_zmod (p := p) hp
  let s0 := Finset.univ.filter fun a : ZMod p ↦ a = 0
  let s1 := Finset.univ.filter fun a : ZMod p ↦ legendreSym p a.val = 1
  let sm := Finset.univ.filter fun a : ZMod p ↦ legendreSym p a.val = -1
  have hpart : s0 ∪ (s1 ∪ sm) = Finset.univ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, s0, s1,
      sm]
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have ha' : ((a.val : ℤ) : ZMod p) ≠ 0 := by simpa using ha
      exact legendreSym.eq_one_or_neg_one p ha'
  have hd1 : Disjoint s1 sm := by
    rw [Finset.disjoint_filter]
    intro a _ h1 h2
    omega
  have hd0 : Disjoint s0 (s1 ∪ sm) := by
    rw [Finset.disjoint_left]
    intro a ha0 ha12
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s0] at ha0
    subst ha0
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, s1, sm,
      ZMod.val_zero, Nat.cast_zero, legendreSym.at_zero] at ha12
    omega
  have hsum : s0.card + (s1.card + sm.card) = p := by
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd0, hpart,
      Finset.card_univ, ZMod.card]
  have hs0 : s0.card = 1 := by
    have : s0 = {0} := by
      ext a
      simp [s0]
    rw [this, Finset.card_singleton]
  have hs1 : s1.card = (p - 1) / 2 := hqr
  change sm.card = (p - 1) / 2
  omega

/-- Exact count of quadratic residues among `{1, ..., p - 1}` (Eq. `\ref{pos}`). -/
theorem card_quadResidues_Ico {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ((Finset.Ico 1 p).filter fun a : ℕ ↦ legendreSym p a = 1).card = (p - 1) / 2 := by
  have hprime : p.Prime := Fact.out
  rw [← card_quadResidues_zmod (p := p) hp]
  refine Finset.card_bij (fun a _ ↦ (a : ZMod p)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ZMod.val_natCast_of_lt ha.1.2]
    exact ha.2
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha₁ ha₂
    have := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt ha₁.1.2, ZMod.val_natCast_of_lt ha₂.1.2] at this
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have hb0 : b ≠ 0 := by
      intro h0
      subst h0
      simp [legendreSym.at_zero] at hb
    refine ⟨b.val, ?_, ZMod.natCast_zmod_val b⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have hpos : 0 < b.val := Nat.pos_of_ne_zero (fun hv ↦ hb0 ((ZMod.val_eq_zero b).1 hv))
    exact ⟨⟨hpos, b.val_lt⟩, hb⟩

/-- Exact count of quadratic nonresidues among `{1, ..., p - 1}` (Eq. `\ref{neg}`). -/
theorem card_quadNonresidues_Ico {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ((Finset.Ico 1 p).filter fun a : ℕ ↦ legendreSym p a = -1).card = (p - 1) / 2 := by
  have hprime : p.Prime := Fact.out
  rw [← card_quadNonresidues_zmod (p := p) hp]
  refine Finset.card_bij (fun a _ ↦ (a : ZMod p)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ZMod.val_natCast_of_lt ha.1.2]
    exact ha.2
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha₁ ha₂
    have := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt ha₁.1.2, ZMod.val_natCast_of_lt ha₂.1.2] at this
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have hb0 : b ≠ 0 := by
      intro h0
      subst h0
      simp [legendreSym.at_zero] at hb
    refine ⟨b.val, ?_, ZMod.natCast_zmod_val b⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have hpos : 0 < b.val := Nat.pos_of_ne_zero (fun hv ↦ hb0 ((ZMod.val_eq_zero b).1 hv))
    exact ⟨⟨hpos, b.val_lt⟩, hb⟩

/-- Exact count of quadratic nonresidues in `{0, ..., p - 1}` (identical to `{1, ..., p - 1}` since
`legendreSym p 0 = 0`). -/
theorem card_quadNonresidues_range {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ((Finset.range p).filter fun a : ℕ ↦ legendreSym p a = -1).card = (p - 1) / 2 := by
  rw [← card_quadNonresidues_Ico (p := p) hp]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hlt, hleg⟩
    refine ⟨⟨?_, hlt⟩, hleg⟩
    by_contra h0
    have ha : a = 0 := by omega
    subst ha
    simp [legendreSym.at_zero] at hleg
  · rintro ⟨⟨_, hlt⟩, hleg⟩
    exact ⟨hlt, hleg⟩

/-- First supplementary law of quadratic reciprocity (Eq. `\ref{qnr1}`, `main.tex:376-382`):
`(-1 / p) = (-1) ^ ((p - 1) / 2)`. -/
theorem legendreSym_neg_one_eq_pow {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (-1) = (-1 : ℤ) ^ ((p - 1) / 2) := by
  have hprime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hprime.odd_of_ne_two hp)
  rw [legendreSym.at_neg_one hp, ZMod.χ₄_nat_mod_four]
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod with h1 | h3
  · rw [h1]
    have heven : Even ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
    rw [heven.neg_one_pow]
    rfl
  · rw [h3]
    have hodd' : Odd ((p - 1) / 2) := ⟨(p - 3) / 4, by omega⟩
    rw [hodd'.neg_one_pow]
    rfl

/-- Case form of Eq. `\ref{qnr1}` (`main.tex:378-381`): `(-1 / p) = 1` if `p ≡ 1 (mod 4)` and
`-1` if `p ≡ 3 (mod 4)`. -/
theorem legendreSym_neg_one_cases {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (-1) = if p % 4 = 1 then 1 else -1 := by
  have hprime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hprime.odd_of_ne_two hp)
  rw [legendreSym.at_neg_one hp, ZMod.χ₄_nat_mod_four]
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod with h1 | h3
  · rw [h1]; rfl
  · rw [h3]; rfl

/-- Second supplementary law of quadratic reciprocity (Eq. `\ref{qnr2}`, `main.tex:383-389`):
`(2 / p) = (-1) ^ ((p^2 - 1) / 8)`. -/
theorem legendreSym_two_eq_pow {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p 2 = (-1 : ℤ) ^ ((p ^ 2 - 1) / 8) := by
  have hprime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hprime.odd_of_ne_two hp)
  rw [legendreSym.at_two hp, ZMod.χ₈_nat_mod_eight]
  have hmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  obtain ⟨k, hk⟩ : ∃ k, p = 8 * k + p % 8 := ⟨p / 8, (Nat.div_add_mod p 8).symm⟩
  rcases hmod with h1 | h3 | h5 | h7
  · rw [h1]
    have hcalc : (p ^ 2 - 1) / 8 = 8 * k ^ 2 + 2 * k := by
      have : p ^ 2 - 1 = 8 * (8 * k ^ 2 + 2 * k) := by rw [hk, h1]; ring_nf; omega
      omega
    rw [hcalc]
    have hev : Even (8 * k ^ 2 + 2 * k) := ⟨4 * k ^ 2 + k, by ring⟩
    rw [hev.neg_one_pow]; rfl
  · rw [h3]
    have hcalc : (p ^ 2 - 1) / 8 = 8 * k ^ 2 + 6 * k + 1 := by
      have : p ^ 2 - 1 = 8 * (8 * k ^ 2 + 6 * k + 1) := by rw [hk, h3]; ring_nf; omega
      omega
    rw [hcalc]
    have hod : Odd (8 * k ^ 2 + 6 * k + 1) := ⟨4 * k ^ 2 + 3 * k, by ring⟩
    rw [hod.neg_one_pow]; rfl
  · rw [h5]
    have hcalc : (p ^ 2 - 1) / 8 = 8 * k ^ 2 + 10 * k + 3 := by
      have : p ^ 2 - 1 = 8 * (8 * k ^ 2 + 10 * k + 3) := by rw [hk, h5]; ring_nf; omega
      omega
    rw [hcalc]
    have hod : Odd (8 * k ^ 2 + 10 * k + 3) := ⟨4 * k ^ 2 + 5 * k + 1, by ring⟩
    rw [hod.neg_one_pow]; rfl
  · rw [h7]
    have hcalc : (p ^ 2 - 1) / 8 = 8 * k ^ 2 + 14 * k + 6 := by
      have : p ^ 2 - 1 = 8 * (8 * k ^ 2 + 14 * k + 6) := by rw [hk, h7]; ring_nf; omega
      omega
    rw [hcalc]
    have hev : Even (8 * k ^ 2 + 14 * k + 6) := ⟨4 * k ^ 2 + 7 * k + 3, by ring⟩
    rw [hev.neg_one_pow]; rfl

/-- Case form of Eq. `\ref{qnr2}` (`main.tex:385-388`): `(2 / p) = 1` if `p ≡ 1, 7 (mod 8)` and
`-1` if `p ≡ 3, 5 (mod 8)`. -/
theorem legendreSym_two_cases {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p 2 = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
  have hprime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hprime.odd_of_ne_two hp)
  rw [legendreSym.at_two hp, ZMod.χ₈_nat_mod_eight]
  have hmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hmod with h1 | h3 | h5 | h7
  · rw [h1]; rfl
  · rw [h3]; rfl
  · rw [h5]; rfl
  · rw [h7]; rfl

/-- Consequence (`main.tex:391-392`): for an odd prime `p`, either `-1` or `2` is a quadratic
nonresidue modulo `p` unless `p ≡ 1 (mod 8)`. -/
theorem neg_one_or_two_isQuadNonresidue_of_mod_eight_ne_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (h8 : p % 8 ≠ 1) : IsQuadNonresidue (-1) p ∨ IsQuadNonresidue 2 p := by
  rw [← legendreSym_eq_neg_one_iff_isQuadNonresidue,
    ← legendreSym_eq_neg_one_iff_isQuadNonresidue, legendreSym_neg_one_cases hp,
    legendreSym_two_cases hp]
  have hprime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hprime.odd_of_ne_two hp)
  have hmod : p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hmod with h3 | h5 | h7
  · left; simp [show p % 4 = 3 by omega]
  · right; simp [h5]
  · left; simp [show p % 4 = 3 by omega]

/-! ### Lemma 1: Parity Balance of Quadratic Nonresidues for `p ≡ 1 (mod 4)` -/

/-- For prime `p ≡ 1 (mod 4)` and `x < p`, the pairing `x ↦ p - x` preserves the Legendre symbol. -/
theorem legendreSym_sub_eq_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {x : ℕ} (hx : x ≤ p) : legendreSym p (p - x : ℕ) = legendreSym p x := by
  have hp2 : p ≠ 2 := by omega
  have hcast : ((p - x : ℕ) : ℤ) = (p : ℤ) + (-x : ℤ) := by omega
  rw [hcast, legendreSym.mod, show ((p : ℤ) + (-x : ℤ)) % (p : ℤ) = (-x : ℤ) % (p : ℤ) by
    rw [Int.add_emod, Int.emod_self, zero_add, Int.emod_emod], ← legendreSym.mod,
    legendreSym.at_neg hp2, ZMod.χ₄_nat_mod_four, hp4]
  simp

/-- For prime `p ≡ 1 (mod 4)`, `p - 1` is a quadratic residue modulo `p`, so every quadratic
nonresidue `x < p` satisfies `x < p - 1`. -/
theorem lt_sub_one_of_qnr_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {x : ℕ} (hxp : x < p) (hqnr : legendreSym p x = -1) : x < p - 1 := by
  have hp2 : p ≠ 2 := by omega
  by_contra hge
  have hx : x = p - 1 := by omega
  subst hx
  have h1 : legendreSym p ((p - 1 : ℕ) : ℤ) = 1 := by
    rw [legendreSym_sub_eq_of_mod_four_eq_one hp4 (by omega)]
    simp [legendreSym.at_one]
  omega

/-- Lemma 1 (`main.tex:394-412`): for prime `p ≡ 1 (mod 4)`, the even and odd quadratic
nonresidues in `{1, ..., p - 1}` are in bijection via `x ↦ p - x`, so they have equal count. -/
theorem card_even_qnr_eq_card_odd_qnr_Ico {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    ((Finset.Ico 1 p).filter fun x : ℕ ↦ legendreSym p x = -1 ∧ Even x).card =
      ((Finset.Ico 1 p).filter fun x : ℕ ↦ legendreSym p x = -1 ∧ Odd x).card := by
  refine Finset.card_bij (fun x _ ↦ p - x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
    · rw [legendreSym_sub_eq_of_mod_four_eq_one hp4 (by omega)]
      exact hx.2.1
    · rcases hx.2.2 with ⟨k, rfl⟩
      exact ⟨(p - 1) / 2 - k, by omega⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
    omega
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_Ico] at hy
    refine ⟨p - y, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
    · rw [legendreSym_sub_eq_of_mod_four_eq_one hp4 (by omega)]
      exact hy.2.1
    · rcases hy.2.2 with ⟨k, rfl⟩
      exact ⟨(p - 1) / 2 - k, by omega⟩

/-- Lemma 1 (`main.tex:394-412`): for prime `p ≡ 1 (mod 4)`, the number of even quadratic
nonresidues in `{1, ..., p - 1}` is `(p - 1) / 4`. -/
theorem card_even_qnr_Ico {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    ((Finset.Ico 1 p).filter fun x : ℕ ↦ legendreSym p x = -1 ∧ Even x).card = (p - 1) / 4 := by
  have hp2 : p ≠ 2 := by omega
  have htot := card_quadNonresidues_Ico (p := p) hp2
  have heq := card_even_qnr_eq_card_odd_qnr_Ico (p := p) hp4
  let sE := (Finset.Ico 1 p).filter fun x : ℕ ↦ legendreSym p x = -1 ∧ Even x
  let sO := (Finset.Ico 1 p).filter fun x : ℕ ↦ legendreSym p x = -1 ∧ Odd x
  have hunion : sE ∪ sO = (Finset.Ico 1 p).filter fun x : ℕ ↦ legendreSym p x = -1 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, sE, sO]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases Nat.even_or_odd x with he | ho
      · exact Or.inl ⟨h1, h2, he⟩
      · exact Or.inr ⟨h1, h2, ho⟩
  have hdisj : Disjoint sE sO := by
    rw [Finset.disjoint_filter]
    intro x _ ⟨_, he⟩ ⟨_, ho⟩
    exact (Nat.not_even_iff_odd.2 ho) he
  have hsum : sE.card + sO.card = (p - 1) / 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, htot]
  change sE.card = (p - 1) / 4
  change sE.card = sO.card at heq
  omega

/-- Lemma 1 (`main.tex:394-412`): for prime `p ≡ 1 (mod 4)`, the number of odd quadratic
nonresidues in `{1, ..., p - 1}` is `(p - 1) / 4`. -/
theorem card_odd_qnr_Ico {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    ((Finset.Ico 1 p).filter fun x : ℕ ↦ legendreSym p x = -1 ∧ Odd x).card = (p - 1) / 4 := by
  rw [← card_even_qnr_eq_card_odd_qnr_Ico hp4, card_even_qnr_Ico hp4]

/-- Range version of Lemma 1 (even QNRs in `range p`). -/
theorem card_even_qnr_range {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    ((Finset.range p).filter fun x : ℕ ↦ legendreSym p x = -1 ∧ Even x).card = (p - 1) / 4 := by
  rw [← card_even_qnr_Ico (p := p) hp4]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hlt, hleg, hev⟩
    refine ⟨⟨?_, hlt⟩, hleg, hev⟩
    by_contra h0
    have hx : x = 0 := by omega
    subst hx
    simp [legendreSym.at_zero] at hleg
  · rintro ⟨⟨_, hlt⟩, hleg, hev⟩
    exact ⟨hlt, hleg, hev⟩

/-- Range version of Lemma 1 (odd QNRs in `range p`). -/
theorem card_odd_qnr_range {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    ((Finset.range p).filter fun x : ℕ ↦ legendreSym p x = -1 ∧ Odd x).card = (p - 1) / 4 := by
  rw [← card_odd_qnr_Ico (p := p) hp4]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hlt, hleg, hod⟩
    exact ⟨⟨by rcases hod with ⟨k, rfl⟩; omega, hlt⟩, hleg, hod⟩
  · rintro ⟨⟨_, hlt⟩, hleg, hod⟩
    exact ⟨hlt, hleg, hod⟩

/-! ### Lemma 2 (``): Quadratic Reciprocity Reduction -/

/-- Lemma 2 (``, `main.tex:421-428`): let `p ≡ 1 (mod 4)` be prime and let `q`
be an odd prime (strictly generalizing `q < p`). Then `(q / p) = (p mod q / q)`. -/
theorem legendreSym_prime_eq_mod {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq2 : q ≠ 2) :
    legendreSym p q = legendreSym q ((p % q : ℕ) : ℤ) := by
  rw [← legendreSym.quadratic_reciprocity_one_mod_four hp4 hq2, legendreSym.mod]
  norm_cast

/-- Consequence of Lemma 2 (`main.tex:430`): for prime `p ≡ 1 (mod 4)` and odd prime `q`, `q` is a
quadratic nonresidue modulo `p` iff `p mod q` is a quadratic nonresidue modulo `q`. -/
theorem isQuadNonresidue_prime_iff_mod {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq2 : q ≠ 2) :
    IsQuadNonresidue q p ↔ IsQuadNonresidue ((p % q : ℕ) : ℤ) q := by
  rw [← legendreSym_eq_neg_one_iff_isQuadNonresidue,
    ← legendreSym_eq_neg_one_iff_isQuadNonresidue, legendreSym_prime_eq_mod hp4 hq2]

/-- Example following Lemma 2 (`main.tex:431`): if `p` is prime with `p ≡ 1 (mod 4)` and
`p ≡ 2 (mod 3)`, then `3` is a quadratic nonresidue modulo `p`. -/
theorem three_isQuadNonresidue_of_mod_four_and_three {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) (hp3 : p % 3 = 2) : IsQuadNonresidue 3 p := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  change IsQuadNonresidue ((3 : ℕ) : ℤ) p
  rw [isQuadNonresidue_prime_iff_mod (p := p) (q := 3) hp4 (by decide), hp3]
  rw [← legendreSym_eq_neg_one_iff_isQuadNonresidue]
  rw [show ((2 : ℕ) : ℤ) = 2 by rfl, legendreSym.at_two (by decide)]
  rfl

/-! ### Section 7: Fermat Primes -/

/-- The `n`-th Fermat number `F_n = 2 ^ (2 ^ n) + 1` (`main.tex:762-769`). -/
def fermatNumber (n : ℕ) : ℕ :=
  2 ^ (2 ^ n) + 1

/-- Every Fermat number satisfies `F_n - 1 = 2 ^ (2 ^ n)`. -/
theorem fermatNumber_sub_one (n : ℕ) : fermatNumber n - 1 = 2 ^ (2 ^ n) :=
  Nat.add_sub_cancel _ 1

/-- Every Fermat number satisfies `1 < F_n`. -/
theorem one_lt_fermatNumber (n : ℕ) : 1 < fermatNumber n := by
  unfold fermatNumber
  have : 0 < 2 ^ (2 ^ n) := Nat.two_pow_pos _
  omega

/-- Every integer `< 2 ^ (2 ^ n)` is strictly smaller than `F_n`. -/
theorem lt_fermatNumber_of_lt_two_pow {n x : ℕ} (hx : x < 2 ^ (2 ^ n)) : x < fermatNumber n :=
  Nat.lt_succ_of_lt hx

/-- Section 7 (`main.tex:762`): if `a` is odd and `a ∣ m`, then `2 ^ (m / a) + 1 ∣ 2 ^ m + 1`. -/
theorem dvd_two_pow_add_one_of_odd_dvd {m a : ℕ} (ha : Odd a) (hdvd : a ∣ m) :
    2 ^ (m / a) + 1 ∣ 2 ^ m + 1 := by
  rcases hdvd with ⟨k, rfl⟩
  have ha0 : a ≠ 0 := by rcases ha with ⟨t, rfl⟩; omega
  rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero ha0), mul_comm, pow_mul]
  simpa using ha.nat_add_dvd_pow_add_pow (2 ^ k) 1

/-- Section 7 (`main.tex:762`): if `2 ^ m + 1` is prime and `m > 0`, then `m` is a power of `2`. -/
theorem exists_eq_two_pow_of_prime_two_pow_add_one {m : ℕ} (hm : 0 < m)
    (hp : (2 ^ m + 1).Prime) : ∃ n : ℕ, m = 2 ^ n := by
  have hm0 : m ≠ 0 := hm.ne'
  set k := m.factorization 2
  have h2k : 2 ^ k ∣ m := Nat.ordProj_dvd m 2
  set a := m / 2 ^ k
  have hma : m = 2 ^ k * a := (Nat.mul_div_cancel' h2k).symm
  have hnot2 : ¬ 2 ∣ a := by
    intro h2
    have hpow : 2 ^ (k + 1) ∣ m := by
      rw [hma, pow_succ]
      exact mul_dvd_mul_left (2 ^ k) h2
    have hle : k + 1 ≤ m.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm0).1 hpow
    omega
  have ha_odd : Odd a := Nat.not_even_iff_odd.1 (fun ⟨t, ht⟩ ↦ hnot2 ⟨t, by omega⟩)
  have hdvd : 2 ^ (m / a) + 1 ∣ 2 ^ m + 1 :=
    dvd_two_pow_add_one_of_odd_dvd ha_odd ⟨2 ^ k, by rw [hma, mul_comm]⟩
  have hdiv_eq : m / a = 2 ^ k := by
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hma; omega)
    rw [hma, Nat.mul_div_cancel _ ha0]
  rw [hdiv_eq] at hdvd
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hself
  · have hpos : 0 < 2 ^ (2 ^ k) := by positivity
    omega
  · have hpoweq : 2 ^ (2 ^ k) = 2 ^ m := by omega
    have hmeq : 2 ^ k = m := Nat.pow_right_injective (by norm_num) hpoweq
    exact ⟨k, hmeq.symm⟩

/-- Value of `F_0 = 3` (`main.tex:764`). -/
theorem fermatNumber_zero : fermatNumber 0 = 3 := by norm_num [fermatNumber]

/-- Value of `F_1 = 5` (`main.tex:765`). -/
theorem fermatNumber_one : fermatNumber 1 = 5 := by norm_num [fermatNumber]

/-- Value of `F_2 = 17` (`main.tex:766`). -/
theorem fermatNumber_two : fermatNumber 2 = 17 := by norm_num [fermatNumber]

/-- Value of `F_3 = 257` (`main.tex:767`). -/
theorem fermatNumber_three : fermatNumber 3 = 257 := by norm_num [fermatNumber]

/-- Value of `F_4 = 65537` (`main.tex:768`). -/
theorem fermatNumber_four : fermatNumber 4 = 65537 := by norm_num [fermatNumber]

/-- Primality of `F_0 = 3` (`main.tex:764`). -/
theorem fermatNumber_zero_prime : (fermatNumber 0).Prime := by norm_num [fermatNumber]

/-- Primality of `F_1 = 5` (`main.tex:765`). -/
theorem fermatNumber_one_prime : (fermatNumber 1).Prime := by norm_num [fermatNumber]

/-- Primality of `F_2 = 17` (`main.tex:766`). -/
theorem fermatNumber_two_prime : (fermatNumber 2).Prime := by norm_num [fermatNumber]

/-- Primality of `F_3 = 257` (`main.tex:767`). -/
theorem fermatNumber_three_prime : (fermatNumber 3).Prime := by norm_num [fermatNumber]

/-- Primality of `F_4 = 65537` (`main.tex:768`). -/
theorem fermatNumber_four_prime : (fermatNumber 4).Prime := by norm_num [fermatNumber]

/-- Section 7 (`main.tex:771-773`): `F_n ≡ 1 (mod 4)` for `n ≥ 1`, and `F_n ≡ 1 (mod 8)` for
`n ≥ 2` (while `F_0 ≡ 3 (mod 8)` and `F_1 ≡ 5 (mod 8)`). -/
theorem fermatNumber_mod_four_eq_one {n : ℕ} (hn : 1 ≤ n) : fermatNumber n % 4 = 1 := by
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h4 : 4 ∣ 2 ^ (2 ^ n) := by
    have : 2 ^ 2 ∣ 2 ^ (2 ^ n) := Nat.pow_dvd_pow 2 h2
    simpa using this
  rcases h4 with ⟨t, ht⟩
  rw [fermatNumber, ht]
  omega

/-- For `n ≥ 2`, `F_n ≡ 1 (mod 8)` (`main.tex:771-773`). -/
theorem fermatNumber_mod_eight_eq_one {n : ℕ} (hn : 2 ≤ n) : fermatNumber n % 8 = 1 := by
  have h3 : 3 ≤ 2 ^ n := by
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h8 : 8 ∣ 2 ^ (2 ^ n) := by
    have : 2 ^ 3 ∣ 2 ^ (2 ^ n) := Nat.pow_dvd_pow 2 h3
    simpa using this
  rcases h8 with ⟨t, ht⟩
  rw [fermatNumber, ht]
  omega

/-- Section 7 (`main.tex:787`): for a Fermat prime `F_n` (`n ≥ 1`), every quadratic nonresidue
`x < F_n` satisfies `x < 2 ^ (2 ^ n)` (since `2 ^ (2 ^ n) ≡ -1` is a quadratic residue). -/
theorem fermat_qnr_lt_two_pow {n : ℕ} (hn : 1 ≤ n) [Fact (fermatNumber n).Prime]
    {x : ℕ} (hx : x < fermatNumber n) (hqnr : legendreSym (fermatNumber n) x = -1) :
    x < 2 ^ (2 ^ n) := by
  have h := lt_sub_one_of_qnr_of_mod_four_eq_one (fermatNumber_mod_four_eq_one hn) hx hqnr
  simpa [fermatNumber] using h

/-- Section 7 (`main.tex:789-790`): for a Fermat prime `F_n` (`n ≥ 1`), exactly half of the
integers `0 ≤ x < 2 ^ (2 ^ n)` are quadratic nonresidues modulo `F_n`. -/
theorem card_fermat_qnr_range {n : ℕ} (hn : 1 ≤ n) [Fact (fermatNumber n).Prime] :
    ((Finset.range (2 ^ (2 ^ n))).filter fun x : ℕ ↦ legendreSym (fermatNumber n) x = -1).card =
      2 ^ (2 ^ n - 1) := by
  have hp4 := fermatNumber_mod_four_eq_one hn
  have hp2 : fermatNumber n ≠ 2 := by omega
  have hset :
      (Finset.range (2 ^ (2 ^ n))).filter (fun x : ℕ ↦ legendreSym (fermatNumber n) x = -1) =
      (Finset.range (fermatNumber n)).filter (fun x : ℕ ↦ legendreSym (fermatNumber n) x = -1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hleg⟩
      exact ⟨by unfold fermatNumber; omega, hleg⟩
    · rintro ⟨hlt, hleg⟩
      exact ⟨fermat_qnr_lt_two_pow hn hlt hleg, hleg⟩
  rw [hset, card_quadNonresidues_range hp2]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [fermatNumber, Nat.add_sub_cancel]
  conv_lhs => rw [show 2 ^ n = (2 ^ n - 1) + 1 by omega, pow_succ]
  omega

/-- Even/odd balance for Fermat prime QNRs in `0 ≤ x < 2 ^ (2 ^ n)` (`n ≥ 1`, `main.tex:789-792`):
exactly `2 ^ (2 ^ n - 2)` are even and `2 ^ (2 ^ n - 2)` are odd. -/
theorem card_fermat_even_qnr_range {n : ℕ} (hn : 1 ≤ n) [Fact (fermatNumber n).Prime] :
    ((Finset.range (2 ^ (2 ^ n))).filter
        fun x : ℕ ↦ legendreSym (fermatNumber n) x = -1 ∧ Even x).card =
      2 ^ (2 ^ n - 2) := by
  have hp4 := fermatNumber_mod_four_eq_one hn
  have hset : (Finset.range (2 ^ (2 ^ n))).filter
        (fun x : ℕ ↦ legendreSym (fermatNumber n) x = -1 ∧ Even x) =
      (Finset.range (fermatNumber n)).filter
        (fun x : ℕ ↦ legendreSym (fermatNumber n) x = -1 ∧ Even x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hleg, hev⟩
      exact ⟨by unfold fermatNumber; omega, hleg, hev⟩
    · rintro ⟨hlt, hleg, hev⟩
      exact ⟨fermat_qnr_lt_two_pow hn hlt hleg, hleg, hev⟩
  rw [hset, card_even_qnr_range hp4, fermatNumber, Nat.add_sub_cancel]
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  conv_lhs => rw [show 2 ^ n = (2 ^ n - 2) + 2 by omega, pow_add]
  norm_num

/-- Odd QNR count in `0 ≤ x < 2 ^ (2 ^ n)` for a Fermat prime `F_n` (`n ≥ 1`). -/
theorem card_fermat_odd_qnr_range {n : ℕ} (hn : 1 ≤ n) [Fact (fermatNumber n).Prime] :
    ((Finset.range (2 ^ (2 ^ n))).filter
        fun x : ℕ ↦ legendreSym (fermatNumber n) x = -1 ∧ Odd x).card =
      2 ^ (2 ^ n - 2) := by
  have hp4 := fermatNumber_mod_four_eq_one hn
  have hset : (Finset.range (2 ^ (2 ^ n))).filter
        (fun x : ℕ ↦ legendreSym (fermatNumber n) x = -1 ∧ Odd x) =
      (Finset.range (fermatNumber n)).filter
        (fun x : ℕ ↦ legendreSym (fermatNumber n) x = -1 ∧ Odd x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hleg, hod⟩
      exact ⟨by unfold fermatNumber; omega, hleg, hod⟩
    · rintro ⟨hlt, hleg, hod⟩
      exact ⟨fermat_qnr_lt_two_pow hn hlt hleg, hleg, hod⟩
  rw [hset, card_odd_qnr_range hp4, fermatNumber, Nat.add_sub_cancel]
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  conv_lhs => rw [show 2 ^ n = (2 ^ n - 2) + 2 by omega, pow_add]
  norm_num

end Papers.arxiv_2110_09483
