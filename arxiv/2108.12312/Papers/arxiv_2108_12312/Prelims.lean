module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Sarajlija, "Algebraic properties of
   the group inverse", arXiv:2108.12312, https://arxiv.org/abs/2108.12312. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent

import Mathlib.Tactic.Abel

/-!
# Peirce Block Decompositions and Group-Inverse Preliminaries

This module develops the idempotent Peirce matrix representation and foundational group-inverse and
Drazin-inverse lemmas in arbitrary unital rings $\mathcal{R}$ for Nikola Sarajlija, *Algebraic
properties of the group inverse* (`arXiv:2108.12312`, Sections 2 and 3, up to Lemma 3.2).

Given an idempotent $p \in \mathcal{R}$ and an element $q \in \mathcal{R}$, we define the four
Peirce blocks $q_1 = p q p$, $q_2 = p q (1 - p)$, $q_3 = (1 - p) q p$, and
$q_4 = (1 - p) q (1 - p)$, establish their corner absorption and annihilation rules, prove the
quadratic block identities when $q^2 = q$, and formalize negation invariance, Peirce corner
localization, block-diagonal and upper/lower triangular Drazin and group-inverse formulas, Cline's
formula for group inverses, and the anti-diagonal block criterion.

## Main declarations

* `Papers.arxiv_2108_12312.IsDrazinInverseOf.neg`,
  `Papers.arxiv_2108_12312.isGroupInvertible_neg_iff`,
  `Papers.arxiv_2108_12312.drazinInverse_neg`,
  `Papers.arxiv_2108_12312.drazinSpectralIdempotent_neg`,
  `Papers.arxiv_2108_12312.peirce_mul_drazinInverse`,
  `Papers.arxiv_2108_12312.drazinInverse_mul_peirce`,
  `Papers.arxiv_2108_12312.peirce_drazinInverse_eq`: negation laws and corner localization of
  Drazin and group inverses.
* `Papers.arxiv_2108_12312.peirce_diag_isDrazinInverseOf`,
  `Papers.arxiv_2108_12312.isGroupInvertible_peirce_diag_add`,
  `Papers.arxiv_2108_12312.drazinInverse_peirce_diag_add`,
  `Papers.arxiv_2108_12312.drazinSpectralIdempotent_peirce_diag_add`: block-diagonal Drazin and
  group-inverse decompositions along $p$ and $1 - p$.
* `Papers.arxiv_2108_12312.peirceBlock11`, `Papers.arxiv_2108_12312.peirceBlock12`,
  `Papers.arxiv_2108_12312.peirceBlock21`, `Papers.arxiv_2108_12312.peirceBlock22`,
  `Papers.arxiv_2108_12312.peirceBlock_sum`,
  `Papers.arxiv_2108_12312.peirceBlock12_mul_peirceBlock21`,
  `Papers.arxiv_2108_12312.peirceBlock21_mul_peirceBlock12`: Peirce block projections and
  idempotent block identities.
* `Papers.arxiv_2108_12312.isGroupInvertible_of_sq_mul_of_ann_sq_le`,
  `Papers.arxiv_2108_12312.peirce_diag_isGroupInvertible_of_upper`,
  `Papers.arxiv_2108_12312.drazinInverse_peirce_upper`,
  `Papers.arxiv_2108_12312.peirce_diag_isGroupInvertible_of_lower`,
  `Papers.arxiv_2108_12312.drazinInverse_peirce_lower`: annihilator-range criterion and
  triangular Peirce group-inverse characterizations.
* `Papers.arxiv_2108_12312.lemma2_1`, `Papers.arxiv_2108_12312.lemma2_1_commute`,
  `Papers.arxiv_2108_12312.cline_group_inverse`,
  `Papers.arxiv_2108_12312.lemma2_2_iff`,
  `Papers.arxiv_2108_12312.lemma2_2_drazinInverse`: commuting products, Cline's group-inverse
  formula, and anti-diagonal Peirce block group invertibility.

## Source correspondence

* Section 2: `peirceBlock11`, `peirceBlock12`,
  `peirceBlock21`, `peirceBlock22`, `peirceBlock_sum`, `sub_eq_peirceBlocks`,
  `one_sub_sub_eq_peirceBlocks`, `mul_peirce_eq`, `one_sub_mul_peirce_eq`,
  `mul_one_sub_peirce_eq`, `one_sub_mul_one_sub_peirce_eq`, `commutator_peirce_eq`,
  `peirceBlock11_sq_add_mul`, `peirceBlock11_mul_add_mul`, `peirceBlock21_mul_add_mul`,
  `peirceBlock21_mul_add_sq`, `peirceBlock12_mul_peirceBlock21`,
  `peirceBlock21_mul_peirceBlock12`, `peirceBlock12_mul_peirceBlock22`,
  `peirceBlock22_mul_peirceBlock21`, `peirceBlock11_mul_peirceBlock12`,
  `peirceBlock21_mul_peirceBlock11`.
* Section 3, Lemma 3.1: `lemma2_1`, `lemma2_1_commute`,
  `cline_group_inverse`, `drazinInverse_mul_left_eq_mul_drazinInverse`,
  `mul_drazinInverse_mul_eq_drazinInverse_mul`, `mul_drazinSpectralIdempotent_mul_eq`,
  `drazinSpectralIdempotent_mul_mul_eq`.
* Section 3, Lemma 3.2: `lemma2_2`, `lemma2_2_iff`, `lemma2_2_drazinInverse`,
  `lemma2_2_drazinInverse_left`, `lemma2_2_drazinInverse_right`.

## Formalization Notes

None in the results covered by this module.
-/

@[expose] public section

namespace Papers.arxiv_2108_12312

section NegAndCornerDrazin

variable {R : Type*} [Ring R]

/-- If $x$ is an algebraic Drazin inverse of $a \in R$ of index $k$, then $-x$ is an algebraic
Drazin inverse of $-a$ of index $k$. -/
theorem IsDrazinInverseOf.neg {a x : R} {k : ℕ} (h : IsDrazinInverseOf a x k) :
    IsDrazinInverseOf (-a) (-x) k := by
  rcases isDrazinInverseOf_iff.mp h with ⟨hc, hxax, hpow⟩
  refine isDrazinInverseOf_iff.mpr ⟨hc.neg_left.neg_right, ?_, ?_⟩
  · rw [neg_mul_neg, mul_neg, hxax]
  · have hneg : (-a) ^ k = (-1 : R) ^ k * a ^ k := by
      rw [neg_eq_neg_one_mul, (Commute.neg_one_left a).mul_pow]
    rw [mul_assoc ((-a) ^ k), neg_mul_neg, hneg, mul_assoc ((-1 : R) ^ k), ← mul_assoc (a ^ k),
      hpow]

@[simp, grind =] theorem isDrazinInverseOf_neg {a x : R} {k : ℕ} :
    IsDrazinInverseOf (-a) (-x) k ↔ IsDrazinInverseOf a x k :=
  ⟨fun h ↦ by simpa only [neg_neg] using IsDrazinInverseOf.neg h, IsDrazinInverseOf.neg⟩

/-- If $a \in R$ is Drazin invertible, then $-a$ is Drazin invertible. -/
theorem IsDrazinInvertible.neg {a : R} (ha : IsDrazinInvertible a) : IsDrazinInvertible (-a) := by
  rcases isDrazinInvertible_iff.mp ha with ⟨x, k, hx⟩
  exact isDrazinInvertible_iff.mpr ⟨-x, k, IsDrazinInverseOf.neg hx⟩

@[simp, grind =] theorem isDrazinInvertible_neg_iff {a : R} :
    IsDrazinInvertible (-a) ↔ IsDrazinInvertible a :=
  ⟨fun h ↦ by simpa only [neg_neg] using IsDrazinInvertible.neg h, IsDrazinInvertible.neg⟩

/-- If $a \in R$ is group invertible, then $-a$ is group invertible. -/
theorem IsGroupInvertible.neg {a : R} (ha : IsGroupInvertible a) : IsGroupInvertible (-a) := by
  rcases isGroupInvertible_iff.mp ha with ⟨x, hx⟩
  exact isGroupInvertible_iff.mpr ⟨-x, IsDrazinInverseOf.neg hx⟩

@[simp, grind =] theorem isGroupInvertible_neg_iff {a : R} :
    IsGroupInvertible (-a) ↔ IsGroupInvertible a :=
  ⟨fun h ↦ by simpa only [neg_neg] using IsGroupInvertible.neg h, IsGroupInvertible.neg⟩

@[simp, grind =] theorem drazinInverse_neg (a : R) : drazinInverse (-a) = -drazinInverse a := by
  by_cases ha : IsDrazinInvertible a
  · exact (IsDrazinInverseOf.neg ha.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm
  · have hna : ¬ IsDrazinInvertible (-a) := mt isDrazinInvertible_neg_iff.mp ha
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hna,
      drazinInverse_eq_zero_of_not_isDrazinInvertible ha, neg_zero]

@[simp, grind =] theorem drazinSpectralIdempotent_neg (a : R) :
    drazinSpectralIdempotent (-a) = drazinSpectralIdempotent a := by
  rw [drazinSpectralIdempotent_def, drazinInverse_neg, neg_mul_neg, ← drazinSpectralIdempotent_def]

/-- For a group-invertible element $a \in R$, `drazinInverse a` is an index-$1$ Drazin inverse of
$a$. -/
theorem IsGroupInvertible.isDrazinInverseOf_one {a : R} (ha : IsGroupInvertible a) :
    IsDrazinInverseOf a (drazinInverse a) 1 := by
  rcases isGroupInvertible_iff.mp ha with ⟨x, hx⟩
  rwa [← hx.eq_drazinInverse]

/-- For a group-invertible element $a \in R$, $a a^\# a = a$. -/
theorem IsGroupInvertible.mul_drazinInverse_mul {a : R} (ha : IsGroupInvertible a) :
    a * drazinInverse a * a = a := by
  simpa only [pow_one] using (IsGroupInvertible.isDrazinInverseOf_one ha).pow_mul_self

/-- For a group-invertible element $a \in R$, $a^2 a^\# = a$. -/
theorem IsGroupInvertible.sq_mul_drazinInverse {a : R} (ha : IsGroupInvertible a) :
    a ^ 2 * drazinInverse a = a := by
  simpa only [Nat.reduceAdd, pow_one] using
    (IsGroupInvertible.isDrazinInverseOf_one ha).pow_succ_mul_eq_pow le_rfl

/-- For a group-invertible element $a \in R$, $a^\# a^2 = a$. -/
theorem IsGroupInvertible.drazinInverse_mul_sq {a : R} (ha : IsGroupInvertible a) :
    drazinInverse a * a ^ 2 = a := by
  simpa only [Nat.reduceAdd, pow_one] using
    (IsGroupInvertible.isDrazinInverseOf_one ha).mul_pow_succ_eq_pow le_rfl

/-- For a group-invertible element $a \in R$, $(a^\#)^\# = a$. -/
theorem IsGroupInvertible.drazinInverse_drazinInverse {a : R} (ha : IsGroupInvertible a) :
    drazinInverse (drazinInverse a) = a := by
  rw [_root_.drazinInverse_drazinInverse, IsGroupInvertible.sq_mul_drazinInverse ha]

private lemma peirce_left_of_mul_mul {p a q : R} (hp : IsIdempotentElem p) (ha : p * a * q = a) :
    p * a = a := by
  calc p * a = p * (p * a * q) := by rw [ha]
    _ = (p * p) * a * q := by simp only [mul_assoc]
    _ = a := by rw [hp.eq, ha]

private lemma peirce_right_of_mul_mul {p a q : R} (hq : IsIdempotentElem q) (ha : p * a * q = a) :
    a * q = a := by
  calc a * q = (p * a * q) * q := by rw [ha]
    _ = p * a * (q * q) := by simp only [mul_assoc]
    _ = a := by rw [hq.eq, ha]

private lemma commute_of_peirce {p a : R} (hp : IsIdempotentElem p) (ha : p * a * p = a) :
    Commute a p :=
  (peirce_right_of_mul_mul hp ha).trans (peirce_left_of_mul_mul hp ha).symm

/-- If $p^2 = p$, $p a p = a$, and $z$ is an algebraic Drazin inverse of $a$, then $p z = z$. -/
theorem IsDrazinInverseOf.peirce_mul {p a z : R} {k : ℕ} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) (hz : IsDrazinInverseOf a z k) : p * z = z := by
  have hzp : Commute z p := hz.commute_of_commute (commute_of_peirce hp ha)
  have hpa : p * a = a := peirce_left_of_mul_mul hp ha
  calc p * z = p * (z * a * z) := by rw [hz.mul_self]
    _ = (p * z) * a * z := by simp only [mul_assoc]
    _ = z * (p * a) * z := by rw [← hzp.eq, mul_assoc z p a]
    _ = z := by rw [hpa, hz.mul_self]

/-- If $p^2 = p$, $p a p = a$, and $z$ is an algebraic Drazin inverse of $a$, then $z p = z$. -/
theorem IsDrazinInverseOf.mul_peirce {p a z : R} {k : ℕ} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) (hz : IsDrazinInverseOf a z k) : z * p = z :=
  (hz.commute_of_commute (commute_of_peirce hp ha)).eq.trans
    (IsDrazinInverseOf.peirce_mul hp ha hz)

/-- If $p^2 = p$, $p a p = a$, and $z$ is an algebraic Drazin inverse of $a$, then $p z p = z$. -/
theorem IsDrazinInverseOf.peirce_eq {p a z : R} {k : ℕ} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) (hz : IsDrazinInverseOf a z k) : p * z * p = z := by
  rw [IsDrazinInverseOf.peirce_mul hp ha hz, IsDrazinInverseOf.mul_peirce hp ha hz]

/-- If $p^2 = p$ and $p a p = a$, then $p a^d = a^d$ unconditionally. -/
theorem peirce_mul_drazinInverse {p a : R} (hp : IsIdempotentElem p) (ha : p * a * p = a) :
    p * drazinInverse a = drazinInverse a := by
  by_cases h : IsDrazinInvertible a
  · exact IsDrazinInverseOf.peirce_mul hp ha h.isDrazinInverseOf_drazinInverse
  · rw [drazinInverse_eq_zero_of_not_isDrazinInvertible h, mul_zero]

/-- If $p^2 = p$ and $p a p = a$, then $a^d p = a^d$ unconditionally. -/
theorem drazinInverse_mul_peirce {p a : R} (hp : IsIdempotentElem p) (ha : p * a * p = a) :
    drazinInverse a * p = drazinInverse a := by
  by_cases h : IsDrazinInvertible a
  · exact IsDrazinInverseOf.mul_peirce hp ha h.isDrazinInverseOf_drazinInverse
  · rw [drazinInverse_eq_zero_of_not_isDrazinInvertible h, zero_mul]

/-- If $p^2 = p$ and $p a p = a$, then $p a^d p = a^d$ unconditionally. -/
theorem peirce_drazinInverse_eq {p a : R} (hp : IsIdempotentElem p) (ha : p * a * p = a) :
    p * drazinInverse a * p = drazinInverse a := by
  rw [peirce_mul_drazinInverse hp ha, drazinInverse_mul_peirce hp ha]

/-- If $p^2 = p$ and $p a p = a$, then $(1 - p) a^d = 0$ unconditionally. -/
theorem one_sub_mul_drazinInverse_of_peirce {p a : R} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) : (1 - p) * drazinInverse a = 0 := by
  rw [sub_mul, one_mul, peirce_mul_drazinInverse hp ha, sub_self]

/-- If $p^2 = p$ and $p a p = a$, then $a^d (1 - p) = 0$ unconditionally. -/
theorem drazinInverse_mul_one_sub_of_peirce {p a : R} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) : drazinInverse a * (1 - p) = 0 := by
  rw [mul_sub, mul_one, drazinInverse_mul_peirce hp ha, sub_self]

end NegAndCornerDrazin

section BlockDiagonalDrazin

variable {R : Type*} [Ring R]

private lemma mul_zero_of_peirce_compl {p a b : R} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) (hb : (1 - p) * b * (1 - p) = b) : a * b = 0 := by
  calc a * b = (a * p) * ((1 - p) * b) := by
        rw [peirce_right_of_mul_mul hp ha, peirce_left_of_mul_mul hp.one_sub hb]
    _ = a * (p * (1 - p)) * b := by simp only [mul_assoc]
    _ = 0 := by rw [hp.mul_one_sub_self, mul_zero, zero_mul]

private lemma mul_zero_of_compl_peirce {p a b : R} (hp : IsIdempotentElem p)
    (hb : (1 - p) * b * (1 - p) = b) (ha : p * a * p = a) : b * a = 0 := by
  calc b * a = (b * (1 - p)) * (p * a) := by
        rw [peirce_right_of_mul_mul hp.one_sub hb, peirce_left_of_mul_mul hp ha]
    _ = b * ((1 - p) * p) * a := by simp only [mul_assoc]
    _ = 0 := by rw [hp.one_sub_mul_self, mul_zero, zero_mul]

private lemma add_pow_of_mul_eq_zero {a b : R} (hab : a * b = 0) (hba : b * a = 0) :
    ∀ {n : ℕ}, 1 ≤ n → (a + b) ^ n = a ^ n + b ^ n
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simp only [pow_one]
  | m + 2, _ => by
    rw [pow_succ (a + b) (m + 1), add_pow_of_mul_eq_zero hab hba (Nat.succ_pos m),
      add_mul, mul_add, mul_add, ← pow_succ, ← pow_succ]
    have h1 : a ^ (m + 1) * b = 0 := by rw [pow_succ, mul_assoc, hab, mul_zero]
    have h2 : b ^ (m + 1) * a = 0 := by rw [pow_succ, mul_assoc, hba, mul_zero]
    rw [h1, h2, add_zero, zero_add]

/-- Block-diagonal algebraic Drazin inverse along an idempotent $p$: if $p a p = a$,
$(1 - p) b (1 - p) = b$, $z_a$ is an index-$k$ Drazin inverse of $a$, and $z_b$ is an index-$m$
Drazin inverse of $b$, then $z_a + z_b$ is an index-$\max(k, m)$ Drazin inverse of $a + b$. -/
theorem peirce_diag_isDrazinInverseOf {p a b za zb : R} {k m : ℕ} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) (hb : (1 - p) * b * (1 - p) = b)
    (hza : IsDrazinInverseOf a za k) (hzb : IsDrazinInverseOf b zb m) :
    IsDrazinInverseOf (a + b) (za + zb) (max k m) := by
  have hzpa : p * za * p = za := IsDrazinInverseOf.peirce_eq hp ha hza
  have hzpb : (1 - p) * zb * (1 - p) = zb := IsDrazinInverseOf.peirce_eq hp.one_sub hb hzb
  have hab : a * b = 0 := mul_zero_of_peirce_compl hp ha hb
  have hba : b * a = 0 := mul_zero_of_compl_peirce hp hb ha
  have hazb : a * zb = 0 := mul_zero_of_peirce_compl hp ha hzpb
  have hbza : b * za = 0 := mul_zero_of_compl_peirce hp hb hzpa
  have hzab : za * b = 0 := mul_zero_of_peirce_compl hp hzpa hb
  have hzba : zb * a = 0 := mul_zero_of_compl_peirce hp hzpb ha
  have hprod1 : (a + b) * (za + zb) = a * za + b * zb := by
    rw [add_mul, mul_add, mul_add, hazb, hbza, add_zero, zero_add]
  have hprod2 : (za + zb) * (a + b) = za * a + zb * b := by
    rw [add_mul, mul_add, mul_add, hzab, hzba, add_zero, zero_add]
  have hcomm : Commute (a + b) (za + zb) := by
    rw [Commute, SemiconjBy, hprod1, hprod2, hza.commute.eq, hzb.commute.eq]
  have hmul : (za + zb) * (a + b) * (za + zb) = za + zb := by
    rw [mul_assoc, hprod1, add_mul, mul_add, mul_add, ← mul_assoc za a za, hza.mul_self,
      ← mul_assoc zb b zb, hzb.mul_self, ← mul_assoc za b zb, hzab, zero_mul,
      ← mul_assoc zb a za, hzba, zero_mul, add_zero, zero_add]
  refine isDrazinInverseOf_iff.mpr ⟨hcomm, hmul, ?_⟩
  rcases Nat.eq_zero_or_pos (max k m) with h0 | hpos
  · have hk0 : k = 0 := Nat.eq_zero_of_le_zero ((le_max_left k m).trans h0.le)
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero ((le_max_right k m).trans h0.le)
    have hza1 : za * a = 1 := by simpa only [hk0, pow_zero, one_mul] using hza.pow_mul_self
    have hzb1 : zb * b = 1 := by simpa only [hm0, pow_zero, one_mul] using hzb.pow_mul_self
    have hp1 : p = 1 := by
      calc p = 1 * p := (one_mul p).symm
        _ = za * (a * p) := by rw [← hza1, mul_assoc]
        _ = 1 := by rw [peirce_right_of_mul_mul hp ha, hza1]
    have hp0 : 1 - p = 1 := by
      calc 1 - p = 1 * (1 - p) := (one_mul (1 - p)).symm
        _ = zb * (b * (1 - p)) := by rw [← hzb1, mul_assoc]
        _ = 1 := by rw [peirce_right_of_mul_mul hp.one_sub hb, hzb1]
    have h10 : (1 : R) = 0 := by rw [← hp0, hp1, sub_self]
    rw [h0, pow_zero, one_mul, hprod2, hza1, hzb1, h10, add_zero]
  · have hza' := hza.mono (le_max_left k m)
    have hzb' := hzb.mono (le_max_right k m)
    set n := max k m
    have han_zb : a ^ n * zb = 0 := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      rw [hr, pow_succ, mul_assoc, hazb, mul_zero]
    have hbn_za : b ^ n * za = 0 := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      rw [hr, pow_succ, mul_assoc, hbza, mul_zero]
    rw [add_pow_of_mul_eq_zero hab hba hpos, mul_assoc, hprod2, mul_add, add_mul, add_mul,
      ← mul_assoc (a ^ n) za a, hza'.pow_mul_self, ← mul_assoc (b ^ n) zb b, hzb'.pow_mul_self,
      ← mul_assoc (a ^ n) zb b, han_zb, zero_mul, ← mul_assoc (b ^ n) za a, hbn_za, zero_mul,
      add_zero, zero_add]

private lemma isDrazinInverseOf_peirce_fst {p a b y : R} {k : ℕ} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) (hb : (1 - p) * b * (1 - p) = b)
    (hy : IsDrazinInverseOf (a + b) y k) : IsDrazinInverseOf a (p * y * p) (max k 1) := by
  have hy' := hy.mono (le_max_left k 1)
  have hpos : 1 ≤ max k 1 := le_max_right k 1
  have hab : a * b = 0 := mul_zero_of_peirce_compl hp ha hb
  have hba : b * a = 0 := mul_zero_of_compl_peirce hp hb ha
  have hp_ab : p * (a + b) = a := by
    rw [mul_add, peirce_left_of_mul_mul hp ha, ← peirce_left_of_mul_mul hp.one_sub hb,
      ← mul_assoc p (1 - p) b, hp.mul_one_sub_self, zero_mul, add_zero]
  have hab_p : (a + b) * p = a := by
    rw [add_mul, peirce_right_of_mul_mul hp ha, ← peirce_right_of_mul_mul hp.one_sub hb,
      mul_assoc b (1 - p) p, hp.one_sub_mul_self, mul_zero, add_zero]
  have hcp : Commute (a + b) p := hab_p.trans hp_ab.symm
  have hyp : Commute y p := hy.commute_of_commute hcp
  have hpyp : p * y * p = p * y := by rw [mul_assoc, hyp.eq, ← mul_assoc, hp.eq]
  have hay : a * (p * y * p) = p * ((a + b) * y) := by
    calc a * (p * y * p) = (a * p) * y := by rw [hpyp, mul_assoc]
      _ = ((a + b) * p) * y := by rw [hab_p, peirce_right_of_mul_mul hp ha]
      _ = p * ((a + b) * y) := by rw [hcp.eq, mul_assoc]
  have hya : (p * y * p) * a = p * (y * (a + b)) := by
    calc (p * y * p) * a = (p * y) * (p * (a + b)) := by rw [hpyp, hp_ab]
      _ = (p * p) * y * (a + b) := by
            rw [← mul_assoc (p * y) p, mul_assoc p y p, hyp.eq, ← mul_assoc p p y]
      _ = p * (y * (a + b)) := by rw [hp.eq, mul_assoc]
  refine isDrazinInverseOf_iff.mpr ⟨hay.trans (by rw [hy.commute.eq, hya]), ?_, ?_⟩
  · calc (p * y * p) * a * (p * y * p)
        = (p * (y * (a + b))) * (p * y) := by rw [hya, hpyp]
      _ = p * ((y * (a + b)) * p * y) := by simp only [mul_assoc]
      _ = p * (y * (p * (a + b)) * y) := by rw [mul_assoc y (a + b) p, hcp.eq, ← mul_assoc y p]
      _ = (p * p) * (y * (a + b) * y) := by
            rw [← mul_assoc y p, hyp.eq, mul_assoc p y, mul_assoc p (y * (a + b)), ← mul_assoc p p]
      _ = p * y * p := by rw [hp.eq, hy.mul_self, hpyp]
  · set n := max k 1
    have hpan : p * (a + b) ^ n = a ^ n := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      rw [add_pow_of_mul_eq_zero hab hba hpos, mul_add, hr, pow_succ' a r, ← mul_assoc p a,
        peirce_left_of_mul_mul hp ha, pow_succ' b r, ← mul_assoc p b,
        ← peirce_left_of_mul_mul hp.one_sub hb, ← mul_assoc p (1 - p) b, hp.mul_one_sub_self,
        zero_mul, zero_mul, add_zero]
    calc a ^ n * (p * y * p) * a
        = (p * (a + b) ^ n) * (p * (y * (a + b))) := by rw [mul_assoc, hya, hpan]
      _ = (p * ((a + b) ^ n * p)) * (y * (a + b)) := by simp only [mul_assoc]
      _ = ((p * p) * (a + b) ^ n) * (y * (a + b)) := by rw [(hcp.pow_left n).eq, ← mul_assoc p p]
      _ = p * ((a + b) ^ n * y * (a + b)) := by rw [hp.eq]; simp only [mul_assoc]
      _ = a ^ n := by rw [hy'.pow_mul_self, hpan]

/-- A Peirce block-diagonal sum $a + b$ (with $p a p = a$ and $(1 - p) b (1 - p) = b$) is Drazin
invertible if and only if both $a$ and $b$ are Drazin invertible. -/
theorem isDrazinInvertible_peirce_diag_add {p a b : R} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) (hb : (1 - p) * b * (1 - p) = b) :
    IsDrazinInvertible (a + b) ↔ IsDrazinInvertible a ∧ IsDrazinInvertible b := by
  refine ⟨fun hab ↦ ?_, fun ⟨ha', hb'⟩ ↦ ?_⟩
  · rcases isDrazinInvertible_iff.mp hab with ⟨y, k, hy⟩
    have hy_comm : IsDrazinInverseOf (b + a) y k := by rwa [add_comm]
    have ha_compl : (1 - (1 - p)) * a * (1 - (1 - p)) = a := by simpa only [sub_sub_cancel] using ha
    refine ⟨isDrazinInvertible_iff.mpr ⟨_, _, isDrazinInverseOf_peirce_fst hp ha hb hy⟩,
      isDrazinInvertible_iff.mpr
        ⟨_, _, isDrazinInverseOf_peirce_fst hp.one_sub hb ha_compl hy_comm⟩⟩
  · rcases isDrazinInvertible_iff.mp ha' with ⟨za, k, hza⟩
    rcases isDrazinInvertible_iff.mp hb' with ⟨zb, m, hzb⟩
    exact isDrazinInvertible_iff.mpr
      ⟨za + zb, max k m, peirce_diag_isDrazinInverseOf hp ha hb hza hzb⟩

/-- A Peirce block-diagonal sum $a + b$ (with $p a p = a$ and $(1 - p) b (1 - p) = b$) is group
invertible if and only if both $a$ and $b$ are group invertible. -/
theorem isGroupInvertible_peirce_diag_add {p a b : R} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) (hb : (1 - p) * b * (1 - p) = b) :
    IsGroupInvertible (a + b) ↔ IsGroupInvertible a ∧ IsGroupInvertible b := by
  refine ⟨fun hab ↦ ?_, fun ⟨ha', hb'⟩ ↦ ?_⟩
  · rcases isGroupInvertible_iff.mp hab with ⟨y, hy⟩
    have hy_comm : IsDrazinInverseOf (b + a) y 1 := by rwa [add_comm]
    have ha_compl : (1 - (1 - p)) * a * (1 - (1 - p)) = a := by simpa only [sub_sub_cancel] using ha
    exact ⟨isGroupInvertible_iff.mpr ⟨_, by simpa using isDrazinInverseOf_peirce_fst hp ha hb hy⟩,
      isGroupInvertible_iff.mpr
        ⟨_, by simpa using isDrazinInverseOf_peirce_fst hp.one_sub hb ha_compl hy_comm⟩⟩
  · rcases isGroupInvertible_iff.mp ha' with ⟨za, hza⟩
    rcases isGroupInvertible_iff.mp hb' with ⟨zb, hzb⟩
    exact isGroupInvertible_iff.mpr ⟨za + zb,
      by simpa using peirce_diag_isDrazinInverseOf hp ha hb hza hzb⟩

/-- For Drazin-invertible $a, b \in R$ in complementary Peirce corners $p R p$ and
$(1 - p) R (1 - p)$, $(a + b)^d = a^d + b^d$. -/
theorem drazinInverse_peirce_diag_add {p a b : R} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) (hb : (1 - p) * b * (1 - p) = b)
    (ha_inv : IsDrazinInvertible a) (hb_inv : IsDrazinInvertible b) :
    drazinInverse (a + b) = drazinInverse a + drazinInverse b :=
  (peirce_diag_isDrazinInverseOf hp ha hb ha_inv.isDrazinInverseOf_drazinInverse
    hb_inv.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm

/-- For Drazin-invertible $a, b \in R$ in complementary Peirce corners $p R p$ and
$(1 - p) R (1 - p)$, $(a + b)^\pi = p a^\pi + (1 - p) b^\pi$. -/
theorem drazinSpectralIdempotent_peirce_diag_add {p a b : R} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) (hb : (1 - p) * b * (1 - p) = b)
    (ha_inv : IsDrazinInvertible a) (hb_inv : IsDrazinInvertible b) :
    drazinSpectralIdempotent (a + b) =
      p * drazinSpectralIdempotent a + (1 - p) * drazinSpectralIdempotent b := by
  have hazb : a * drazinInverse b = 0 :=
    mul_zero_of_peirce_compl hp ha (peirce_drazinInverse_eq hp.one_sub hb)
  have hbza : b * drazinInverse a = 0 :=
    mul_zero_of_compl_peirce hp hb (peirce_drazinInverse_eq hp ha)
  rw [drazinSpectralIdempotent_def, drazinInverse_peirce_diag_add hp ha hb ha_inv hb_inv,
    add_mul, mul_add, mul_add, hazb, hbza, add_zero, zero_add, drazinSpectralIdempotent_def,
    drazinSpectralIdempotent_def, mul_sub, mul_one, mul_sub, mul_one,
    ← mul_assoc p a, peirce_left_of_mul_mul hp ha,
    ← mul_assoc (1 - p) b, peirce_left_of_mul_mul hp.one_sub hb]
  abel

/-- For Drazin-invertible $a, b \in R$ in complementary Peirce corners $p R p$ and
$(1 - p) R (1 - p)$, $(a + b)^\pi = a^\pi + b^\pi - 1$. -/
theorem drazinSpectralIdempotent_peirce_diag_add_eq_sub_one {p a b : R} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) (hb : (1 - p) * b * (1 - p) = b)
    (ha_inv : IsDrazinInvertible a) (hb_inv : IsDrazinInvertible b) :
    drazinSpectralIdempotent (a + b) =
      drazinSpectralIdempotent a + drazinSpectralIdempotent b - 1 := by
  rw [drazinSpectralIdempotent_peirce_diag_add hp ha hb ha_inv hb_inv,
    drazinSpectralIdempotent_def a, drazinSpectralIdempotent_def b, mul_sub, mul_one, mul_sub,
    mul_one, ← mul_assoc p a, peirce_left_of_mul_mul hp ha, ← mul_assoc (1 - p) b,
    peirce_left_of_mul_mul hp.one_sub hb]
  abel

end BlockDiagonalDrazin

section PeirceBlocks

variable {R : Type*} [Ring R]

/-- The $(1, 1)$ Peirce block $q_1 = p q p$ of $q \in R$ with respect to $p \in R$. -/
def peirceBlock11 (p q : R) : R := p * q * p

/-- The $(1, 2)$ Peirce block $q_2 = p q (1 - p)$ of $q \in R$ with respect to $p \in R$. -/
def peirceBlock12 (p q : R) : R := p * q * (1 - p)

/-- The $(2, 1)$ Peirce block $q_3 = (1 - p) q p$ of $q \in R$ with respect to $p \in R$. -/
def peirceBlock21 (p q : R) : R := (1 - p) * q * p

/-- The $(2, 2)$ Peirce block $q_4 = (1 - p) q (1 - p)$ of $q \in R$ with respect to $p \in R$. -/
def peirceBlock22 (p q : R) : R := (1 - p) * q * (1 - p)

/-- Definitional unfolding of `peirceBlock11`. -/
theorem peirceBlock11_def (p q : R) : peirceBlock11 p q = p * q * p := by rfl

/-- Definitional unfolding of `peirceBlock12`. -/
theorem peirceBlock12_def (p q : R) : peirceBlock12 p q = p * q * (1 - p) := by rfl

/-- Definitional unfolding of `peirceBlock21`. -/
theorem peirceBlock21_def (p q : R) : peirceBlock21 p q = (1 - p) * q * p := by rfl

/-- Definitional unfolding of `peirceBlock22`. -/
theorem peirceBlock22_def (p q : R) : peirceBlock22 p q = (1 - p) * q * (1 - p) := by rfl

/-- Full Peirce block decomposition $q_1 + q_2 + q_3 + q_4 = q$ in any unital ring $R$. -/
theorem peirceBlock_sum (p q : R) :
    peirceBlock11 p q + peirceBlock12 p q + peirceBlock21 p q + peirceBlock22 p q = q := by
  have h1 : peirceBlock11 p q + peirceBlock12 p q = p * q := by
    rw [peirceBlock11_def, peirceBlock12_def, ← mul_add, add_sub_cancel, mul_one]
  have h2 : peirceBlock21 p q + peirceBlock22 p q = (1 - p) * q := by
    rw [peirceBlock21_def, peirceBlock22_def, ← mul_add, add_sub_cancel, mul_one]
  rw [add_assoc (peirceBlock11 p q + peirceBlock12 p q), h1, h2, ← add_mul, add_sub_cancel,
    one_mul]

@[simp, grind =] theorem mul_peirceBlock11 {p : R} (hp : IsIdempotentElem p) (q : R) :
    p * peirceBlock11 p q = peirceBlock11 p q := by
  rw [peirceBlock11_def, ← mul_assoc, ← mul_assoc, hp.eq]

@[simp, grind =] theorem peirceBlock11_mul {p : R} (hp : IsIdempotentElem p) (q : R) :
    peirceBlock11 p q * p = peirceBlock11 p q := by
  rw [peirceBlock11_def, mul_assoc, hp.eq]

@[simp, grind =] theorem one_sub_mul_peirceBlock11 {p : R} (hp : IsIdempotentElem p) (q : R) :
    (1 - p) * peirceBlock11 p q = 0 := by
  rw [sub_mul, one_mul, mul_peirceBlock11 hp, sub_self]

@[simp, grind =] theorem peirceBlock11_mul_one_sub {p : R} (hp : IsIdempotentElem p) (q : R) :
    peirceBlock11 p q * (1 - p) = 0 := by
  rw [mul_sub, mul_one, peirceBlock11_mul hp, sub_self]

/-- Corner invariance $p q_1 p = q_1$ for an idempotent $p \in R$. -/
theorem mul_peirceBlock11_mul {p : R} (hp : IsIdempotentElem p) (q : R) :
    p * peirceBlock11 p q * p = peirceBlock11 p q := by
  rw [mul_peirceBlock11 hp, peirceBlock11_mul hp]

@[simp, grind =] theorem mul_peirceBlock12 {p : R} (hp : IsIdempotentElem p) (q : R) :
    p * peirceBlock12 p q = peirceBlock12 p q := by
  rw [peirceBlock12_def, ← mul_assoc, ← mul_assoc, hp.eq]

@[simp, grind =] theorem peirceBlock12_mul_one_sub {p : R} (hp : IsIdempotentElem p) (q : R) :
    peirceBlock12 p q * (1 - p) = peirceBlock12 p q := by
  rw [peirceBlock12_def, mul_assoc, hp.one_sub.eq]

@[simp, grind =] theorem one_sub_mul_peirceBlock12 {p : R} (hp : IsIdempotentElem p) (q : R) :
    (1 - p) * peirceBlock12 p q = 0 := by
  rw [sub_mul, one_mul, mul_peirceBlock12 hp, sub_self]

@[simp, grind =] theorem peirceBlock12_mul {p : R} (hp : IsIdempotentElem p) (q : R) :
    peirceBlock12 p q * p = 0 := by
  rw [← peirceBlock12_mul_one_sub hp q, mul_assoc, hp.one_sub_mul_self, mul_zero]

/-- Off-diagonal corner invariance $p q_2 (1 - p) = q_2$ for an idempotent $p \in R$. -/
theorem mul_peirceBlock12_mul_one_sub {p : R} (hp : IsIdempotentElem p) (q : R) :
    p * peirceBlock12 p q * (1 - p) = peirceBlock12 p q := by
  rw [mul_peirceBlock12 hp, peirceBlock12_mul_one_sub hp]

@[simp, grind =] theorem one_sub_mul_peirceBlock21 {p : R} (hp : IsIdempotentElem p) (q : R) :
    (1 - p) * peirceBlock21 p q = peirceBlock21 p q := by
  rw [peirceBlock21_def, ← mul_assoc, ← mul_assoc, hp.one_sub.eq]

@[simp, grind =] theorem peirceBlock21_mul {p : R} (hp : IsIdempotentElem p) (q : R) :
    peirceBlock21 p q * p = peirceBlock21 p q := by
  rw [peirceBlock21_def, mul_assoc, hp.eq]

@[simp, grind =] theorem mul_peirceBlock21 {p : R} (hp : IsIdempotentElem p) (q : R) :
    p * peirceBlock21 p q = 0 := by
  rw [← one_sub_mul_peirceBlock21 hp q, ← mul_assoc, hp.mul_one_sub_self, zero_mul]

@[simp, grind =] theorem peirceBlock21_mul_one_sub {p : R} (hp : IsIdempotentElem p) (q : R) :
    peirceBlock21 p q * (1 - p) = 0 := by
  rw [mul_sub, mul_one, peirceBlock21_mul hp, sub_self]

/-- Off-diagonal corner invariance $(1 - p) q_3 p = q_3$ for an idempotent $p \in R$. -/
theorem one_sub_mul_peirceBlock21_mul {p : R} (hp : IsIdempotentElem p) (q : R) :
    (1 - p) * peirceBlock21 p q * p = peirceBlock21 p q := by
  rw [one_sub_mul_peirceBlock21 hp, peirceBlock21_mul hp]

@[simp, grind =] theorem one_sub_mul_peirceBlock22 {p : R} (hp : IsIdempotentElem p) (q : R) :
    (1 - p) * peirceBlock22 p q = peirceBlock22 p q := by
  rw [peirceBlock22_def, ← mul_assoc, ← mul_assoc, hp.one_sub.eq]

@[simp, grind =] theorem peirceBlock22_mul_one_sub {p : R} (hp : IsIdempotentElem p) (q : R) :
    peirceBlock22 p q * (1 - p) = peirceBlock22 p q := by
  rw [peirceBlock22_def, mul_assoc, hp.one_sub.eq]

@[simp, grind =] theorem mul_peirceBlock22 {p : R} (hp : IsIdempotentElem p) (q : R) :
    p * peirceBlock22 p q = 0 := by
  rw [← one_sub_mul_peirceBlock22 hp q, ← mul_assoc, hp.mul_one_sub_self, zero_mul]

@[simp, grind =] theorem peirceBlock22_mul {p : R} (hp : IsIdempotentElem p) (q : R) :
    peirceBlock22 p q * p = 0 := by
  rw [← peirceBlock22_mul_one_sub hp q, mul_assoc, hp.one_sub_mul_self, mul_zero]

/-- Complementary corner invariance $(1 - p) q_4 (1 - p) = q_4$ for an idempotent $p \in R$. -/
theorem one_sub_mul_peirceBlock22_mul_one_sub {p : R} (hp : IsIdempotentElem p) (q : R) :
    (1 - p) * peirceBlock22 p q * (1 - p) = peirceBlock22 p q := by
  rw [one_sub_mul_peirceBlock22 hp, peirceBlock22_mul_one_sub hp]

/-- For an idempotent $p \in R$, the $(1, 1)$ Peirce block of $1 - q$ is $p - q_1$. -/
theorem peirceBlock11_one_sub {p : R} (hp : IsIdempotentElem p) (q : R) :
    peirceBlock11 p (1 - q) = p - peirceBlock11 p q := by
  rw [peirceBlock11_def, peirceBlock11_def, mul_sub p 1 q, mul_one, sub_mul, hp.eq]

/-- For an idempotent $p \in R$, the $(1, 2)$ Peirce block of $1 - q$ is $-q_2$. -/
theorem peirceBlock12_one_sub {p : R} (hp : IsIdempotentElem p) (q : R) :
    peirceBlock12 p (1 - q) = -peirceBlock12 p q := by
  rw [peirceBlock12_def, peirceBlock12_def, mul_sub p 1 q, mul_one, sub_mul,
    hp.mul_one_sub_self, zero_sub]

/-- For an idempotent $p \in R$, the $(2, 1)$ Peirce block of $1 - q$ is $-q_3$. -/
theorem peirceBlock21_one_sub {p : R} (hp : IsIdempotentElem p) (q : R) :
    peirceBlock21 p (1 - q) = -peirceBlock21 p q := by
  rw [peirceBlock21_def, peirceBlock21_def, mul_sub (1 - p) 1 q, mul_one, sub_mul,
    hp.one_sub_mul_self, zero_sub]

/-- For an idempotent $p \in R$, the $(2, 2)$ Peirce block of $1 - q$ is $(1 - p) - q_4$. -/
theorem peirceBlock22_one_sub {p : R} (hp : IsIdempotentElem p) (q : R) :
    peirceBlock22 p (1 - q) = (1 - p) - peirceBlock22 p q := by
  rw [peirceBlock22_def, peirceBlock22_def, mul_sub (1 - p) 1 q, mul_one, sub_mul,
    hp.one_sub.eq]

/-- Peirce block decomposition of $p - q$: $p - q = (p - q_1) - q_2 - q_3 - q_4$. -/
theorem sub_eq_peirceBlocks (p q : R) :
    p - q =
      (p - peirceBlock11 p q) - peirceBlock12 p q - peirceBlock21 p q - peirceBlock22 p q := by
  conv_lhs => rw [← peirceBlock_sum p q]
  abel

/-- Peirce block decomposition of $(1 - p) - q$:
$(1 - p) - q = -q_1 - q_2 - q_3 + ((1 - p) - q_4)$. -/
theorem one_sub_sub_eq_peirceBlocks (p q : R) :
    (1 - p) - q =
      -peirceBlock11 p q - peirceBlock12 p q - peirceBlock21 p q +
        ((1 - p) - peirceBlock22 p q) := by
  conv_lhs => rw [← peirceBlock_sum p q]
  abel

/-- Row Peirce decomposition $p q = q_1 + q_2$. -/
theorem mul_peirce_eq (p q : R) : p * q = peirceBlock11 p q + peirceBlock12 p q := by
  rw [peirceBlock11_def, peirceBlock12_def, ← mul_add, add_sub_cancel, mul_one]

/-- Complementary row Peirce decomposition $(1 - p) q = q_3 + q_4$. -/
theorem one_sub_mul_peirce_eq (p q : R) :
    (1 - p) * q = peirceBlock21 p q + peirceBlock22 p q := by
  rw [peirceBlock21_def, peirceBlock22_def, ← mul_add, add_sub_cancel, mul_one]

/-- Row Peirce decomposition $p (1 - q) = (p - q_1) - q_2$ for idempotent $p \in R$. -/
theorem mul_one_sub_peirce_eq {p : R} (hp : IsIdempotentElem p) (q : R) :
    p * (1 - q) = (p - peirceBlock11 p q) - peirceBlock12 p q := by
  rw [mul_peirce_eq p (1 - q), peirceBlock11_one_sub hp, peirceBlock12_one_sub hp, ← sub_eq_add_neg]

/-- Complementary row Peirce decomposition $(1 - p) (1 - q) = ((1 - p) - q_4) - q_3$ for idempotent
$p \in R$. -/
theorem one_sub_mul_one_sub_peirce_eq {p : R} (hp : IsIdempotentElem p) (q : R) :
    (1 - p) * (1 - q) = ((1 - p) - peirceBlock22 p q) - peirceBlock21 p q := by
  rw [one_sub_mul_peirce_eq p (1 - q), peirceBlock21_one_sub hp, peirceBlock22_one_sub hp]
  abel

/-- Commutator Peirce identity $p q - q p = q_2 - q_3$ in any unital ring $R$. -/
theorem commutator_peirce_eq (p q : R) :
    p * q - q * p = peirceBlock12 p q - peirceBlock21 p q := by
  rw [peirceBlock12_def, peirceBlock21_def, mul_sub (p * q) 1 p, mul_one, sub_mul 1 p q, one_mul,
    sub_mul]
  abel

private lemma mul_eq_mul_peirce_add (p a b : R) :
    a * b = a * p * b + a * (1 - p) * b := by
  rw [mul_sub a 1 p, mul_one, sub_mul, add_sub_cancel]

/-- Quadratic $(1, 1)$ Peirce block relation $q_1^2 + q_2 q_3 = q_1$ for idempotents
$p, q \in R$. -/
theorem peirceBlock11_sq_add_mul {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    peirceBlock11 p q ^ 2 + peirceBlock12 p q * peirceBlock21 p q = peirceBlock11 p q := by
  calc peirceBlock11 p q ^ 2 + peirceBlock12 p q * peirceBlock21 p q
      = (p * q) * p * (q * p) + (p * q) * (1 - p) * (q * p) := by
          rw [sq, peirceBlock11_def, peirceBlock12_def, peirceBlock21_def]
          simp only [mul_assoc]
          rw [← mul_assoc p p, hp.eq, ← mul_assoc (1 - p) (1 - p), hp.one_sub.eq]
    _ = p * (q * q) * p := by rw [← mul_eq_mul_peirce_add p (p * q) (q * p)]; simp only [mul_assoc]
    _ = peirceBlock11 p q := by rw [hq.eq, peirceBlock11_def]

/-- Quadratic $(1, 2)$ Peirce block relation $q_1 q_2 + q_2 q_4 = q_2$ for idempotents
$p, q \in R$. -/
theorem peirceBlock11_mul_add_mul {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    peirceBlock11 p q * peirceBlock12 p q + peirceBlock12 p q * peirceBlock22 p q =
      peirceBlock12 p q := by
  calc peirceBlock11 p q * peirceBlock12 p q + peirceBlock12 p q * peirceBlock22 p q
      = (p * q) * p * (q * (1 - p)) + (p * q) * (1 - p) * (q * (1 - p)) := by
          rw [peirceBlock11_def, peirceBlock12_def, peirceBlock22_def]
          simp only [mul_assoc]
          rw [← mul_assoc p p, hp.eq, ← mul_assoc (1 - p) (1 - p), hp.one_sub.eq]
    _ = p * (q * q) * (1 - p) := by
          rw [← mul_eq_mul_peirce_add p (p * q) (q * (1 - p))]; simp only [mul_assoc]
    _ = peirceBlock12 p q := by rw [hq.eq, peirceBlock12_def]

/-- Quadratic $(2, 1)$ Peirce block relation $q_3 q_1 + q_4 q_3 = q_3$ for idempotents
$p, q \in R$. -/
theorem peirceBlock21_mul_add_mul {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    peirceBlock21 p q * peirceBlock11 p q + peirceBlock22 p q * peirceBlock21 p q =
      peirceBlock21 p q := by
  calc peirceBlock21 p q * peirceBlock11 p q + peirceBlock22 p q * peirceBlock21 p q
      = ((1 - p) * q) * p * (q * p) + ((1 - p) * q) * (1 - p) * (q * p) := by
          rw [peirceBlock21_def, peirceBlock11_def, peirceBlock22_def]
          simp only [mul_assoc]
          rw [← mul_assoc p p, hp.eq, ← mul_assoc (1 - p) (1 - p), hp.one_sub.eq]
    _ = (1 - p) * (q * q) * p := by
          rw [← mul_eq_mul_peirce_add p ((1 - p) * q) (q * p)]; simp only [mul_assoc]
    _ = peirceBlock21 p q := by rw [hq.eq, peirceBlock21_def]

/-- Quadratic $(2, 2)$ Peirce block relation $q_3 q_2 + q_4^2 = q_4$ for idempotents
$p, q \in R$. -/
theorem peirceBlock21_mul_add_sq {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    peirceBlock21 p q * peirceBlock12 p q + peirceBlock22 p q ^ 2 = peirceBlock22 p q := by
  calc peirceBlock21 p q * peirceBlock12 p q + peirceBlock22 p q ^ 2
      = ((1 - p) * q) * p * (q * (1 - p)) + ((1 - p) * q) * (1 - p) * (q * (1 - p)) := by
          rw [sq, peirceBlock21_def, peirceBlock12_def, peirceBlock22_def]
          simp only [mul_assoc]
          rw [← mul_assoc p p, hp.eq, ← mul_assoc (1 - p) (1 - p), hp.one_sub.eq]
    _ = (1 - p) * (q * q) * (1 - p) := by
          rw [← mul_eq_mul_peirce_add p ((1 - p) * q) (q * (1 - p))]; simp only [mul_assoc]
    _ = peirceBlock22 p q := by rw [hq.eq, peirceBlock22_def]

/-- For an idempotent $p \in R$, $q_1$ and $p - q_1$ commute. -/
theorem commute_peirceBlock11_sub {p : R} (hp : IsIdempotentElem p) (q : R) :
    Commute (peirceBlock11 p q) (p - peirceBlock11 p q) := by
  rw [Commute, SemiconjBy, mul_sub, sub_mul, peirceBlock11_mul hp, mul_peirceBlock11 hp]

/-- For an idempotent $p \in R$, $q_4$ and $(1 - p) - q_4$ commute. -/
theorem commute_peirceBlock22_one_sub_sub {p : R} (hp : IsIdempotentElem p) (q : R) :
    Commute (peirceBlock22 p q) ((1 - p) - peirceBlock22 p q) := by
  rw [Commute, SemiconjBy, mul_sub, sub_mul, peirceBlock22_mul_one_sub hp,
    one_sub_mul_peirceBlock22 hp]

/-- Off-diagonal product identity $q_2 q_3 = q_1 (1 - q_1)$ for idempotents $p, q \in R$. -/
theorem peirceBlock12_mul_peirceBlock21 {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) :
    peirceBlock12 p q * peirceBlock21 p q = peirceBlock11 p q * (1 - peirceBlock11 p q) := by
  rw [mul_sub, mul_one, ← sq]
  exact eq_sub_of_add_eq' (peirceBlock11_sq_add_mul hp hq)

/-- Corner form $q_2 q_3 = (p - q_1) q_1$ of the $(1, 1)$ Peirce product for idempotents $p, q$. -/
theorem peirceBlock12_mul_peirceBlock21_eq_sub_mul {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) :
    peirceBlock12 p q * peirceBlock21 p q = (p - peirceBlock11 p q) * peirceBlock11 p q := by
  rw [peirceBlock12_mul_peirceBlock21 hp hq, mul_sub, mul_one, sub_mul, mul_peirceBlock11 hp]

/-- Off-diagonal product identity $q_3 q_2 = q_4 (1 - q_4)$ for idempotents $p, q \in R$. -/
theorem peirceBlock21_mul_peirceBlock12 {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) :
    peirceBlock21 p q * peirceBlock12 p q = peirceBlock22 p q * (1 - peirceBlock22 p q) := by
  rw [mul_sub, mul_one, ← sq]
  exact eq_sub_of_add_eq (peirceBlock21_mul_add_sq hp hq)

/-- Corner form $q_3 q_2 = ((1 - p) - q_4) q_4$ of the $(2, 2)$ Peirce product for idempotents
$p, q$. -/
theorem peirceBlock21_mul_peirceBlock12_eq_sub_mul {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) :
    peirceBlock21 p q * peirceBlock12 p q =
      ((1 - p) - peirceBlock22 p q) * peirceBlock22 p q := by
  rw [peirceBlock21_mul_peirceBlock12 hp hq, mul_sub, mul_one, sub_mul,
    one_sub_mul_peirceBlock22 hp]

/-- Intertwining identity $q_2 q_4 = (p - q_1) q_2$ for idempotents $p, q \in R$. -/
theorem peirceBlock12_mul_peirceBlock22 {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) :
    peirceBlock12 p q * peirceBlock22 p q = (p - peirceBlock11 p q) * peirceBlock12 p q := by
  rw [sub_mul, mul_peirceBlock12 hp]
  exact eq_sub_of_add_eq' (peirceBlock11_mul_add_mul hp hq)

/-- Intertwining identity $q_4 q_3 = q_3 (p - q_1)$ for idempotents $p, q \in R$. -/
theorem peirceBlock22_mul_peirceBlock21 {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) :
    peirceBlock22 p q * peirceBlock21 p q = peirceBlock21 p q * (p - peirceBlock11 p q) := by
  rw [mul_sub, peirceBlock21_mul hp]
  exact eq_sub_of_add_eq' (peirceBlock21_mul_add_mul hp hq)

/-- Intertwining identity $q_1 q_2 = q_2 ((1 - p) - q_4)$ for idempotents $p, q \in R$. -/
theorem peirceBlock11_mul_peirceBlock12 {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) :
    peirceBlock11 p q * peirceBlock12 p q =
      peirceBlock12 p q * ((1 - p) - peirceBlock22 p q) := by
  rw [mul_sub, peirceBlock12_mul_one_sub hp]
  exact eq_sub_of_add_eq (peirceBlock11_mul_add_mul hp hq)

/-- Intertwining identity $q_3 q_1 = ((1 - p) - q_4) q_3$ for idempotents $p, q \in R$. -/
theorem peirceBlock21_mul_peirceBlock11 {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) :
    peirceBlock21 p q * peirceBlock11 p q =
      ((1 - p) - peirceBlock22 p q) * peirceBlock21 p q := by
  rw [sub_mul, one_sub_mul_peirceBlock21 hp]
  exact eq_sub_of_add_eq (peirceBlock21_mul_add_mul hp hq)

end PeirceBlocks

section TriangularPeirce

variable {R : Type*} [Ring R]

/-- Right-range and right-annihilator criterion for group invertibility: if $a = a^2 u$ and
$\mathrm{rann}_R(a^2) \le \mathrm{rann}_R(a)$ in a unital ring $R$, then $a$ is group invertible. -/
theorem isGroupInvertible_of_sq_mul_of_ann_sq_le {a u : R} (hu : a = a ^ 2 * u)
    (hann : Ring.elemRightAnnihilator (a ^ 2) ≤ Ring.elemRightAnnihilator a) :
    IsGroupInvertible a := by
  have h1_ann : 1 - u * a ∈ Ring.elemRightAnnihilator (a ^ 2) := by
    rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, ← mul_assoc (a ^ 2) u a, ← hu, ← sq,
      sub_self]
  have haua : a * u * a = a := by
    have h := Ring.mem_rightAnnihilator_iff.mp (hann h1_ann)
    rw [mul_sub, mul_one, ← mul_assoc, sub_eq_zero] at h
    exact h.symm
  have h2_ann : 1 - u ^ 2 * a ^ 2 ∈ Ring.elemRightAnnihilator (a ^ 2) := by
    rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one]
    have heq : a ^ 2 * (u ^ 2 * a ^ 2) = a ^ 2 := by
      calc a ^ 2 * (u ^ 2 * a ^ 2) = ((a ^ 2 * u) * u) * (a * a) := by
            rw [sq u, sq a]; simp only [mul_assoc]
        _ = (a * u * a) * a := by rw [← hu]; simp only [mul_assoc]
        _ = a ^ 2 := by rw [haua, sq]
    rw [heq, sub_self]
  have hv : a = (a * u ^ 2) * a ^ 2 := by
    have h := Ring.mem_rightAnnihilator_iff.mp (hann h2_ann)
    rw [mul_sub, mul_one, ← mul_assoc a (u ^ 2) (a ^ 2), sub_eq_zero] at h
    exact h
  exact isGroupInvertible_iff_exists_sq_mul_and_mul_sq.mpr ⟨⟨u, hu⟩, ⟨a * u ^ 2, hv⟩⟩

private lemma isGroupInvertible_of_mul_sq_of_leftAnn_sq_le {a v : R} (hv : a = v * a ^ 2)
    (hann : Ring.elemLeftAnnihilator (a ^ 2) ≤ Ring.elemLeftAnnihilator a) :
    IsGroupInvertible a := by
  have h1_ann : 1 - a * v ∈ Ring.elemLeftAnnihilator (a ^ 2) := by
    rw [Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, mul_assoc a v (a ^ 2), ← hv, ← sq,
      sub_self]
  have hava : a * v * a = a := by
    have h := Ring.mem_leftAnnihilator_iff.mp (hann h1_ann)
    rw [sub_mul, one_mul, sub_eq_zero] at h
    exact h.symm
  have h2_ann : 1 - a ^ 2 * v ^ 2 ∈ Ring.elemLeftAnnihilator (a ^ 2) := by
    rw [Ring.mem_leftAnnihilator_iff, sub_mul, one_mul]
    have heq : (a ^ 2 * v ^ 2) * a ^ 2 = a ^ 2 := by
      calc (a ^ 2 * v ^ 2) * a ^ 2 = (a * a) * (v * (v * a ^ 2)) := by
            rw [sq a, sq v]; simp only [mul_assoc]
        _ = a * (a * v * a) := by rw [← hv]; simp only [mul_assoc]
        _ = a ^ 2 := by rw [hava, sq]
    rw [heq, sub_self]
  have hu : a = a ^ 2 * (v ^ 2 * a) := by
    have h := Ring.mem_leftAnnihilator_iff.mp (hann h2_ann)
    rw [sub_mul, one_mul, mul_assoc (a ^ 2) (v ^ 2) a, sub_eq_zero] at h
    exact h
  exact isGroupInvertible_iff_exists_sq_mul_and_mul_sq.mpr ⟨⟨v ^ 2 * a, hu⟩, ⟨v, hv⟩⟩

/-- Upper-triangular Peirce Drazin inverse: if $p^2 = p$, $p a p = a$, $p b (1 - p) = b$, and $z$
is the group inverse of $a$, then $z + z^2 b$ is an index-$2$ Drazin inverse of $a + b$. -/
theorem isDrazinInverseOf_of_upper {p a b z : R} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) (hb : p * b * (1 - p) = b) (hz : IsDrazinInverseOf a z 1) :
    IsDrazinInverseOf (a + b) (z + z ^ 2 * b) 2 := by
  have hpa : p * a = a := peirce_left_of_mul_mul hp ha
  have hpb : p * b = b := peirce_left_of_mul_mul hp hb
  have hbp : b * p = 0 := by
    rw [← peirce_right_of_mul_mul hp.one_sub hb, mul_assoc, hp.one_sub_mul_self, mul_zero]
  have hba : b * a = 0 := by rw [← hpa, ← mul_assoc, hbp, zero_mul]
  have hb2 : b * b = 0 := by
    calc b * b = b * (p * b) := by rw [hpb]
      _ = (b * p) * b := (mul_assoc b p b).symm
      _ = 0 := by rw [hbp, zero_mul]
  have hbz : b * z = 0 := by
    rw [← IsDrazinInverseOf.peirce_mul hp ha hz, ← mul_assoc, hbp, zero_mul]
  have haz2 : a * z ^ 2 = z := by
    calc a * z ^ 2 = (a * z) * z := by rw [sq, ← mul_assoc]
      _ = z := by rw [hz.commute.eq, hz.mul_self]
  have ha2z : a ^ 2 * z = a := by
    simpa only [Nat.reduceAdd, pow_one] using hz.pow_succ_mul_eq_pow le_rfl
  have hab_sq : (a + b) ^ 2 = a ^ 2 + a * b := by
    rw [sq, sq, add_mul, mul_add, mul_add, hba, hb2, add_zero, add_zero]
  have hprod1 : (a + b) * (z + z ^ 2 * b) = a * z + z * b := by
    have hbz2b : b * (z ^ 2 * b) = 0 := by
      rw [sq, ← mul_assoc b, ← mul_assoc b, hbz, zero_mul, zero_mul]
    rw [add_mul, mul_add, mul_add, ← mul_assoc a (z ^ 2) b, haz2, hbz, hbz2b, zero_add, add_zero]
  have hprod2 : (z + z ^ 2 * b) * (a + b) = z * a + z * b := by
    have hz2ba : (z ^ 2 * b) * a = 0 := by rw [mul_assoc, hba, mul_zero]
    have hz2bb : (z ^ 2 * b) * b = 0 := by rw [mul_assoc, hb2, mul_zero]
    rw [add_mul, mul_add, mul_add, hz2ba, hz2bb, add_zero, add_zero]
  refine isDrazinInverseOf_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy, hprod1, hprod2, hz.commute.eq]
  · have hzaz2b : (z * a) * (z ^ 2 * b) = z ^ 2 * b := by
      calc (z * a) * (z ^ 2 * b) = (z * a * z) * z * b := by rw [sq]; simp only [mul_assoc]
        _ = z ^ 2 * b := by rw [hz.mul_self, sq]
    have hzbz : (z * b) * z = 0 := by rw [mul_assoc, hbz, mul_zero]
    have hzbz2b : (z * b) * (z ^ 2 * b) = 0 := by
      rw [sq, mul_assoc z b, ← mul_assoc b, ← mul_assoc b, hbz, zero_mul, zero_mul, mul_zero]
    rw [hprod2, add_mul, mul_add, mul_add, hz.mul_self, hzaz2b, hzbz, hzbz2b, add_zero, add_zero]
  · rw [mul_assoc, hprod2, hab_sq, add_mul, mul_add, mul_add, ← mul_assoc (a ^ 2) z a, ha2z,
      ← sq, ← mul_assoc (a ^ 2) z b, ha2z, mul_assoc a b, ← mul_assoc b z a, hbz, zero_mul,
      mul_zero, mul_assoc a b, ← mul_assoc b z b, hbz, zero_mul, mul_zero, add_zero, add_zero]

/-- For an upper-triangular Peirce sum $a + b$ ($p a p = a$, $p b (1 - p) = b$) with $a$ group
invertible, $(a + b)^d = a^d + (a^d)^2 b$. -/
theorem drazinInverse_peirce_upper {p a b : R} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) (hb : p * b * (1 - p) = b) (ha_grp : IsGroupInvertible a) :
    drazinInverse (a + b) = drazinInverse a + drazinInverse a ^ 2 * b :=
  (isDrazinInverseOf_of_upper hp ha hb
    (IsGroupInvertible.isDrazinInverseOf_one ha_grp)).eq_drazinInverse.symm

/-- Group-invertibility criterion for an upper-triangular Peirce sum $a + b$ ($p a p = a$,
$p b (1 - p) = b$): $a + b$ is group invertible iff $a$ is group invertible and $a^\pi b = 0$. -/
theorem peirce_diag_isGroupInvertible_of_upper {p a b : R} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) (hb : p * b * (1 - p) = b) :
    IsGroupInvertible (a + b) ↔ IsGroupInvertible a ∧ drazinSpectralIdempotent a * b = 0 := by
  have hpa : p * a = a := peirce_left_of_mul_mul hp ha
  have hap : a * p = a := peirce_right_of_mul_mul hp ha
  have hpb : p * b = b := peirce_left_of_mul_mul hp hb
  have hbp : b * p = 0 := by
    rw [← peirce_right_of_mul_mul hp.one_sub hb, mul_assoc, hp.one_sub_mul_self, mul_zero]
  have hba : b * a = 0 := by rw [← hpa, ← mul_assoc, hbp, zero_mul]
  have hb2 : b * b = 0 := by
    calc b * b = b * (p * b) := by rw [hpb]
      _ = (b * p) * b := (mul_assoc b p b).symm
      _ = 0 := by rw [hbp, zero_mul]
  have hab_sq : (a + b) ^ 2 = a ^ 2 + a * b := by
    rw [sq, sq, add_mul, mul_add, mul_add, hba, hb2, add_zero, add_zero]
  have hupper_abs : ∀ {z : R}, IsDrazinInverseOf a z 1 →
      (a + b) * (z + z ^ 2 * b) * (a + b) = a + a * z * b := by
    intro z hz
    have hbz : b * z = 0 := by
      rw [← IsDrazinInverseOf.peirce_mul hp ha hz, ← mul_assoc, hbp, zero_mul]
    have haza : a * z * a = a := by simpa only [pow_one] using hz.pow_mul_self
    have hprod2 : (z + z ^ 2 * b) * (a + b) = z * a + z * b := by
      have hz2ba : (z ^ 2 * b) * a = 0 := by rw [mul_assoc, hba, mul_zero]
      have hz2bb : (z ^ 2 * b) * b = 0 := by rw [mul_assoc, hb2, mul_zero]
      rw [add_mul, mul_add, mul_add, hz2ba, hz2bb, add_zero, add_zero]
    rw [mul_assoc, hprod2, add_mul, mul_add, mul_add, ← mul_assoc a z a, haza, ← mul_assoc a z b,
      ← mul_assoc b z a, hbz, zero_mul, ← mul_assoc b z b, hbz, zero_mul, add_zero, add_zero]
  refine ⟨fun hab_grp ↦ ?_, fun ⟨ha_grp, hd⟩ ↦ ?_⟩
  · set y := drazinInverse (a + b)
    have hy : IsDrazinInverseOf (a + b) y 1 := IsGroupInvertible.isDrazinInverseOf_one hab_grp
    have hab_p : (a + b) * p = a := by rw [add_mul, hap, hbp, add_zero]
    have hab_cube : (a + b) ^ 3 = a ^ 2 * (a + b) := by
      calc (a + b) ^ 3 = (a + b) ^ 2 * (a + b) := pow_succ (a + b) 2
        _ = (a ^ 2 + a * b) * (a + b) := by rw [hab_sq]
        _ = a ^ 2 * a + a ^ 2 * b := by
              rw [add_mul, mul_add, mul_add, mul_assoc a b a, hba, mul_zero,
                mul_assoc a b b, hb2, mul_zero, add_zero, add_zero]
        _ = a ^ 2 * (a + b) := (mul_add (a ^ 2) a b).symm
    have hu : a = a ^ 2 * ((a + b) * (y ^ 2 * p)) := by
      have hpow : (a + b) ^ 3 * y ^ 2 = a + b := by simpa using hy.pow_add_mul_pow_eq 2
      calc a = ((a + b) ^ 3 * y ^ 2) * p := by rw [hpow, hab_p]
        _ = a ^ 2 * ((a + b) * (y ^ 2 * p)) := by rw [hab_cube]; simp only [mul_assoc]
    have hann : Ring.elemRightAnnihilator (a ^ 2) ≤ Ring.elemRightAnnihilator a := by
      intro x hx
      rw [Ring.mem_rightAnnihilator_iff] at hx ⊢
      have hpx0 : (a + b) ^ 2 * (p * x) = 0 := by
        rw [hab_sq, add_mul, ← mul_assoc (a ^ 2) p x, sq a, mul_assoc a a p, hap, ← sq, hx,
          mul_assoc a b (p * x), ← mul_assoc b p x, hbp, zero_mul, mul_zero, add_zero]
      calc a * x = (a + b) * (p * x) := by rw [← mul_assoc (a + b) p x, hab_p]
        _ = (y * (a + b) ^ 2) * (p * x) := by
              rw [IsGroupInvertible.drazinInverse_mul_sq hab_grp]
        _ = 0 := by rw [mul_assoc, hpx0, mul_zero]
    have ha_grp : IsGroupInvertible a := isGroupInvertible_of_sq_mul_of_ann_sq_le hu hann
    refine ⟨ha_grp, ?_⟩
    have hm_eq : (a + b) * y * (a + b) = a + a * drazinInverse a * b := by
      rw [show y = drazinInverse a + drazinInverse a ^ 2 * b from
        drazinInverse_peirce_upper hp ha hb ha_grp]
      exact hupper_abs (IsGroupInvertible.isDrazinInverseOf_one ha_grp)
    have hazb : a * drazinInverse a * b = b := add_left_cancel
      (hm_eq.symm.trans (IsGroupInvertible.mul_drazinInverse_mul hab_grp))
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, hazb, sub_self]
  · have hz : IsDrazinInverseOf a (drazinInverse a) 1 :=
      IsGroupInvertible.isDrazinInverseOf_one ha_grp
    rcases isDrazinInverseOf_iff.mp (isDrazinInverseOf_of_upper hp ha hb hz) with ⟨hcomm, hmul, _⟩
    have hazb : a * drazinInverse a * b = b := by
      rw [drazinSpectralIdempotent_def, sub_mul, one_mul, sub_eq_zero] at hd
      exact hd.symm
    refine isGroupInvertible_iff.mpr ⟨_, isDrazinInverseOf_iff.mpr ⟨hcomm, hmul, ?_⟩⟩
    rw [pow_one, hupper_abs hz, hazb]

/-- Lower-triangular Peirce Drazin inverse: if $p^2 = p$, $p a p = a$, $(1 - p) c p = c$, and $z$
is the group inverse of $a$, then $z + c z^2$ is an index-$2$ Drazin inverse of $a + c$. -/
theorem isDrazinInverseOf_of_lower {p a c z : R} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) (hc : (1 - p) * c * p = c) (hz : IsDrazinInverseOf a z 1) :
    IsDrazinInverseOf (a + c) (z + c * z ^ 2) 2 := by
  have hap : a * p = a := peirce_right_of_mul_mul hp ha
  have hcp : c * p = c := peirce_right_of_mul_mul hp hc
  have hpc : p * c = 0 := by
    rw [← peirce_left_of_mul_mul hp.one_sub hc, ← mul_assoc, hp.mul_one_sub_self, zero_mul]
  have hac : a * c = 0 := by rw [← hap, mul_assoc, hpc, mul_zero]
  have hc2 : c * c = 0 := by
    calc c * c = (c * p) * c := by rw [hcp]
      _ = c * (p * c) := mul_assoc c p c
      _ = 0 := by rw [hpc, mul_zero]
  have hzc : z * c = 0 := by
    rw [← IsDrazinInverseOf.mul_peirce hp ha hz, mul_assoc, hpc, mul_zero]
  have hz2a : z ^ 2 * a = z := by
    calc z ^ 2 * a = z * (z * a) := by rw [sq, mul_assoc]
      _ = z := by rw [← hz.commute.eq, ← mul_assoc, hz.mul_self]
  have hza2 : z * a ^ 2 = a := by
    simpa only [Nat.reduceAdd, pow_one] using hz.mul_pow_succ_eq_pow le_rfl
  have hac_sq : (a + c) ^ 2 = a ^ 2 + c * a := by
    rw [sq, sq, add_mul, mul_add, mul_add, hac, hc2, add_zero, add_zero]
  have hprod1 : (a + c) * (z + c * z ^ 2) = a * z + c * z := by
    have hacz2 : a * (c * z ^ 2) = 0 := by rw [← mul_assoc, hac, zero_mul]
    have hccz2 : c * (c * z ^ 2) = 0 := by rw [← mul_assoc, hc2, zero_mul]
    rw [add_mul, mul_add, mul_add, hacz2, hccz2, add_zero, add_zero]
  have hprod2 : (z + c * z ^ 2) * (a + c) = z * a + c * z := by
    have hcz2c : (c * z ^ 2) * c = 0 := by
      calc (c * z ^ 2) * c = c * z * (z * c) := by rw [sq]; simp only [mul_assoc]
        _ = 0 := by rw [hzc, mul_zero]
    rw [add_mul, mul_add, mul_add, mul_assoc c (z ^ 2) a, hz2a, hzc, hcz2c, add_zero, add_zero]
  refine isDrazinInverseOf_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy, hprod1, hprod2, hz.commute.eq]
  · have hcz2az : (c * z ^ 2) * (a * z) = c * z ^ 2 := by
      calc (c * z ^ 2) * (a * z) = c * (z * (z * a * z)) := by rw [sq]; simp only [mul_assoc]
        _ = c * z ^ 2 := by rw [hz.mul_self, sq]
    have hzcz : z * (c * z) = 0 := by rw [← mul_assoc, hzc, zero_mul]
    have hcz2cz : (c * z ^ 2) * (c * z) = 0 := by
      calc (c * z ^ 2) * (c * z) = c * z * (z * c) * z := by rw [sq]; simp only [mul_assoc]
        _ = 0 := by rw [hzc, mul_zero, zero_mul]
    rw [mul_assoc, hprod1, add_mul, mul_add, mul_add, ← mul_assoc z a z, hz.mul_self, hcz2az,
      hzcz, hcz2cz, add_zero, add_zero]
  · have ha2cz : a ^ 2 * (c * z) = 0 := by
      rw [sq, mul_assoc a a, ← mul_assoc a c z, hac, zero_mul, mul_zero]
    have hcacz : (c * a) * (c * z) = 0 := by
      rw [mul_assoc c a, ← mul_assoc a c z, hac, zero_mul, mul_zero]
    have haza : a * (z * a) = a := by
      simpa only [pow_one, mul_assoc] using hz.pow_mul_self
    have ha2za : a ^ 2 * (z * a) = a ^ 2 := by rw [sq, mul_assoc, haza]
    rw [mul_assoc, hprod2, hac_sq, add_mul, mul_add, mul_add, ha2za, mul_assoc c a, haza,
      ha2cz, hcacz, add_zero, add_zero]

/-- For a lower-triangular Peirce sum $a + c$ ($p a p = a$, $(1 - p) c p = c$) with $a$ group
invertible, $(a + c)^d = a^d + c (a^d)^2$. -/
theorem drazinInverse_peirce_lower {p a c : R} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) (hc : (1 - p) * c * p = c) (ha_grp : IsGroupInvertible a) :
    drazinInverse (a + c) = drazinInverse a + c * drazinInverse a ^ 2 :=
  (isDrazinInverseOf_of_lower hp ha hc
    (IsGroupInvertible.isDrazinInverseOf_one ha_grp)).eq_drazinInverse.symm

/-- Group-invertibility criterion for a lower-triangular Peirce sum $a + c$ ($p a p = a$,
$(1 - p) c p = c$): $a + c$ is group invertible iff $a$ is group invertible and $c a^\pi = 0$. -/
theorem peirce_diag_isGroupInvertible_of_lower {p a c : R} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) (hc : (1 - p) * c * p = c) :
    IsGroupInvertible (a + c) ↔ IsGroupInvertible a ∧ c * drazinSpectralIdempotent a = 0 := by
  have hpa : p * a = a := peirce_left_of_mul_mul hp ha
  have hap : a * p = a := peirce_right_of_mul_mul hp ha
  have hcp : c * p = c := peirce_right_of_mul_mul hp hc
  have hpc : p * c = 0 := by
    rw [← peirce_left_of_mul_mul hp.one_sub hc, ← mul_assoc, hp.mul_one_sub_self, zero_mul]
  have hac : a * c = 0 := by rw [← hap, mul_assoc, hpc, mul_zero]
  have hc2 : c * c = 0 := by
    calc c * c = (c * p) * c := by rw [hcp]
      _ = c * (p * c) := mul_assoc c p c
      _ = 0 := by rw [hpc, mul_zero]
  have hac_sq : (a + c) ^ 2 = a ^ 2 + c * a := by
    rw [sq, sq, add_mul, mul_add, mul_add, hac, hc2, add_zero, add_zero]
  have hlower_abs : ∀ {z : R}, IsDrazinInverseOf a z 1 →
      (a + c) * (z + c * z ^ 2) * (a + c) = a + c * (a * z) := by
    intro z hz
    have hzc : z * c = 0 := by
      rw [← IsDrazinInverseOf.mul_peirce hp ha hz, mul_assoc, hpc, mul_zero]
    have haza : a * z * a = a := by simpa only [pow_one] using hz.pow_mul_self
    have hprod1 : (a + c) * (z + c * z ^ 2) = a * z + c * z := by
      have hacz2 : a * (c * z ^ 2) = 0 := by rw [← mul_assoc, hac, zero_mul]
      have hccz2 : c * (c * z ^ 2) = 0 := by rw [← mul_assoc, hc2, zero_mul]
      rw [add_mul, mul_add, mul_add, hacz2, hccz2, add_zero, add_zero]
    rw [hprod1, add_mul, mul_add, mul_add, haza, mul_assoc c z a, ← hz.commute.eq,
      mul_assoc a z c, hzc, mul_zero, mul_assoc c z c, hzc, mul_zero, add_zero, add_zero]
  refine ⟨fun hac_grp ↦ ?_, fun ⟨ha_grp, hd⟩ ↦ ?_⟩
  · set y := drazinInverse (a + c)
    have hy : IsDrazinInverseOf (a + c) y 1 := IsGroupInvertible.isDrazinInverseOf_one hac_grp
    have hp_ac : p * (a + c) = a := by rw [mul_add, hpa, hpc, add_zero]
    have hac_cube : (a + c) ^ 3 = (a + c) * a ^ 2 := by
      calc (a + c) ^ 3 = (a + c) * (a + c) ^ 2 := pow_succ' (a + c) 2
        _ = (a + c) * (a ^ 2 + c * a) := by rw [hac_sq]
        _ = a * a ^ 2 + c * a ^ 2 := by
              rw [mul_add, add_mul, add_mul, ← mul_assoc a c a, hac, zero_mul,
                ← mul_assoc c c a, hc2, zero_mul, add_zero, add_zero]
        _ = (a + c) * a ^ 2 := (add_mul a c (a ^ 2)).symm
    have hv : a = ((p * y ^ 2) * (a + c)) * a ^ 2 := by
      have hpow : y ^ 2 * (a + c) ^ 3 = a + c := by simpa using hy.pow_mul_pow_add_eq 2
      calc a = p * (y ^ 2 * (a + c) ^ 3) := by rw [hpow, hp_ac]
        _ = ((p * y ^ 2) * (a + c)) * a ^ 2 := by rw [hac_cube]; simp only [mul_assoc]
    have hann : Ring.elemLeftAnnihilator (a ^ 2) ≤ Ring.elemLeftAnnihilator a := by
      intro x hx
      rw [Ring.mem_leftAnnihilator_iff] at hx ⊢
      have hxp0 : (x * p) * (a + c) ^ 2 = 0 := by
        rw [hac_sq, mul_add, mul_assoc x p (a ^ 2), sq a, ← mul_assoc p a a, hpa, ← sq, hx,
          mul_assoc x p (c * a), ← mul_assoc p c a, hpc, zero_mul, mul_zero, add_zero]
      calc x * a = (x * p) * (a + c) := by rw [mul_assoc x p (a + c), hp_ac]
        _ = (x * p) * ((a + c) ^ 2 * y) := by
              rw [IsGroupInvertible.sq_mul_drazinInverse hac_grp]
        _ = 0 := by rw [← mul_assoc, hxp0, zero_mul]
    have ha_grp : IsGroupInvertible a := isGroupInvertible_of_mul_sq_of_leftAnn_sq_le hv hann
    refine ⟨ha_grp, ?_⟩
    have hm_eq : (a + c) * y * (a + c) = a + c * (a * drazinInverse a) := by
      rw [show y = drazinInverse a + c * drazinInverse a ^ 2 from
        drazinInverse_peirce_lower hp ha hc ha_grp]
      exact hlower_abs (IsGroupInvertible.isDrazinInverseOf_one ha_grp)
    have hcza : c * (a * drazinInverse a) = c := add_left_cancel
      (hm_eq.symm.trans (IsGroupInvertible.mul_drazinInverse_mul hac_grp))
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, hcza, sub_self]
  · have hz : IsDrazinInverseOf a (drazinInverse a) 1 :=
      IsGroupInvertible.isDrazinInverseOf_one ha_grp
    rcases isDrazinInverseOf_iff.mp (isDrazinInverseOf_of_lower hp ha hc hz) with ⟨hcomm, hmul, _⟩
    have hcza : c * (a * drazinInverse a) = c := by
      rw [drazinSpectralIdempotent_def, mul_sub, mul_one, sub_eq_zero] at hd
      exact hd.symm
    refine isGroupInvertible_iff.mpr ⟨_, isDrazinInverseOf_iff.mpr ⟨hcomm, hmul, ?_⟩⟩
    rw [pow_one, hlower_abs hz, hcza]

end TriangularPeirce

section Lemma2_1AndCline

variable {R : Type*} [Ring R]

/-- Commuting-product laws for group inverses: if $a, b \in R$ are group invertible and commute,
then $a b$ is group invertible, $(a b)^\# = b^\# a^\# = a^\# b^\#$, $a^\# b = b a^\#$, and
$b^\# a = a b^\#$. -/
theorem lemma2_1_commute {a b : R} (ha : IsGroupInvertible a) (hb : IsGroupInvertible b)
    (hab : Commute a b) :
    IsGroupInvertible (a * b) ∧
      drazinInverse (a * b) = drazinInverse b * drazinInverse a ∧
      drazinInverse (a * b) = drazinInverse a * drazinInverse b ∧
      Commute (drazinInverse a) b ∧
      Commute (drazinInverse b) a := by
  have hcab : Commute (drazinInverse a) b :=
    ha.isDrazinInvertible.commute_drazinInverse_of_commute hab
  have hcba : Commute (drazinInverse b) a :=
    hb.isDrazinInvertible.commute_drazinInverse_of_commute hab.symm
  have hcd : Commute (drazinInverse a) (drazinInverse b) :=
    ha.isDrazinInvertible.commute_drazinInverse_of_commute hcba.symm
  have hd : drazinInverse (a * b) = drazinInverse a * drazinInverse b :=
    ha.isDrazinInvertible.drazinInverse_mul_of_commute hb.isDrazinInvertible hab
  exact ⟨ha.mul_of_commute hb hab, hd.trans hcd.eq, hd, hcab, hcba⟩

private lemma cline_isDrazinInverseOf_two {a b y : R} (hy : IsDrazinInverseOf (b * a) y 1) :
    IsDrazinInverseOf (a * b) (a * y ^ 2 * b) 2 := by
  have hbay2 : b * a * y ^ 2 = y := by
    calc b * a * y ^ 2 = (b * a * y) * y := by rw [sq, ← mul_assoc (b * a) y y]
      _ = y := by rw [hy.commute.eq, hy.mul_self]
  have hy2ba : y ^ 2 * (b * a) = y := by
    calc y ^ 2 * (b * a) = y * (y * (b * a)) := by rw [sq, mul_assoc]
      _ = y := by rw [← hy.commute.eq, ← mul_assoc, hy.mul_self]
  have hba2y : (b * a) ^ 2 * y = b * a := by
    simpa only [Nat.reduceAdd, pow_one] using hy.pow_succ_mul_eq_pow le_rfl
  have hprod1 : (a * b) * (a * y ^ 2 * b) = a * y * b := by
    calc (a * b) * (a * y ^ 2 * b) = a * (b * a * y ^ 2) * b := by simp only [mul_assoc]
      _ = a * y * b := by rw [hbay2]
  have hprod2 : (a * y ^ 2 * b) * (a * b) = a * y * b := by
    calc (a * y ^ 2 * b) * (a * b) = a * (y ^ 2 * (b * a)) * b := by simp only [mul_assoc]
      _ = a * y * b := by rw [hy2ba]
  refine isDrazinInverseOf_iff.mpr ⟨hprod1.trans hprod2.symm, ?_, ?_⟩
  · calc (a * y ^ 2 * b) * (a * b) * (a * y ^ 2 * b)
        = (a * y * b) * (a * y ^ 2 * b) := by rw [hprod2]
      _ = a * (y * (b * a * y ^ 2)) * b := by simp only [mul_assoc]
      _ = a * y ^ 2 * b := by rw [hbay2, ← sq]
  · calc (a * b) ^ 2 * (a * y ^ 2 * b) * (a * b)
        = (a * b * (a * b)) * (a * y * b) := by rw [mul_assoc, hprod2, sq]
      _ = a * ((b * a) ^ 2 * y) * b := by rw [sq (b * a)]; simp only [mul_assoc]
      _ = (a * b) ^ 2 := by rw [hba2y, sq]; simp only [mul_assoc]

/-- If both $a b$ and $b a$ are group invertible in $R$, then $a ((b a)^\#)^2 b$ is the index-$1$
group inverse of $a b$. -/
theorem cline_isDrazinInverseOf_one {a b : R} (hab : IsGroupInvertible (a * b))
    (hba : IsGroupInvertible (b * a)) :
    IsDrazinInverseOf (a * b) (a * drazinInverse (b * a) ^ 2 * b) 1 := by
  have h2 := cline_isDrazinInverseOf_two (IsGroupInvertible.isDrazinInverseOf_one hba)
  rcases isGroupInvertible_iff.mp hab with ⟨z, hz⟩
  rwa [← hz.unique h2]

/-- **Cline's formula for group inverses**: if $a b$ and $b a$ are group invertible in $R$, then
$(a b)^\# = a ((b a)^\#)^2 b$. -/
theorem cline_group_inverse {a b : R} (hab : IsGroupInvertible (a * b))
    (hba : IsGroupInvertible (b * a)) :
    drazinInverse (a * b) = a * drazinInverse (b * a) ^ 2 * b :=
  (cline_isDrazinInverseOf_one hab hba).eq_drazinInverse.symm

/-- Intertwining identity $(a b)^\# a = a (b a)^\#$ for group-invertible $a b$ and $b a$. -/
theorem drazinInverse_mul_left_eq_mul_drazinInverse {a b : R}
    (hab : IsGroupInvertible (a * b)) (hba : IsGroupInvertible (b * a)) :
    drazinInverse (a * b) * a = a * drazinInverse (b * a) := by
  have hy := IsGroupInvertible.isDrazinInverseOf_one hba
  calc drazinInverse (a * b) * a
      = a * (drazinInverse (b * a) ^ 2 * (b * a)) := by
          rw [cline_group_inverse hab hba]; simp only [mul_assoc]
    _ = a * (drazinInverse (b * a) * (drazinInverse (b * a) * (b * a))) := by
          rw [sq, mul_assoc (drazinInverse (b * a)) (drazinInverse (b * a)) (b * a)]
    _ = a * drazinInverse (b * a) := by
          rw [← hy.commute.eq, ← mul_assoc (drazinInverse (b * a)), hy.mul_self]

/-- Intertwining identity $b (a b)^\# = (b a)^\# b$ for group-invertible $a b$ and $b a$. -/
theorem mul_drazinInverse_mul_eq_drazinInverse_mul {a b : R}
    (hab : IsGroupInvertible (a * b)) (hba : IsGroupInvertible (b * a)) :
    b * drazinInverse (a * b) = drazinInverse (b * a) * b :=
  (drazinInverse_mul_left_eq_mul_drazinInverse hba hab).symm

/-- Spectral-idempotent intertwining $b (a b)^\pi = (b a)^\pi b$ for group-invertible $a b$ and
$b a$. -/
theorem mul_drazinSpectralIdempotent_mul_eq {a b : R}
    (hab : IsGroupInvertible (a * b)) (hba : IsGroupInvertible (b * a)) :
    b * drazinSpectralIdempotent (a * b) = drazinSpectralIdempotent (b * a) * b := by
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, mul_sub, mul_one, sub_mul,
    one_mul]
  have heq : b * ((a * b) * drazinInverse (a * b)) = b * a * drazinInverse (b * a) * b := by
    calc b * ((a * b) * drazinInverse (a * b))
        = (b * a) * (b * drazinInverse (a * b)) := by simp only [mul_assoc]
      _ = b * a * drazinInverse (b * a) * b := by
            rw [mul_drazinInverse_mul_eq_drazinInverse_mul hab hba]; simp only [mul_assoc]
  rw [heq]

/-- Spectral-idempotent intertwining $(a b)^\pi a = a (b a)^\pi$ for group-invertible $a b$ and
$b a$. -/
theorem drazinSpectralIdempotent_mul_mul_eq {a b : R}
    (hab : IsGroupInvertible (a * b)) (hba : IsGroupInvertible (b * a)) :
    drazinSpectralIdempotent (a * b) * a = a * drazinSpectralIdempotent (b * a) :=
  (mul_drazinSpectralIdempotent_mul_eq hba hab).symm

/-- Combined statement of idempotent self-inversion, commuting-product group invertibility, and
Cline's formula in any unital ring $R$. -/
theorem lemma2_1 :
    (∀ a : R, IsIdempotentElem a → IsGroupInvertible a ∧ drazinInverse a = a) ∧
    (∀ a b : R, IsGroupInvertible a → IsGroupInvertible b → Commute a b →
      IsGroupInvertible (a * b) ∧
        drazinInverse (a * b) = drazinInverse b * drazinInverse a ∧
        drazinInverse (a * b) = drazinInverse a * drazinInverse b ∧
        Commute (drazinInverse a) b ∧ Commute (drazinInverse b) a) ∧
    (∀ a b : R, IsGroupInvertible (a * b) → IsGroupInvertible (b * a) →
      drazinInverse (a * b) = a * drazinInverse (b * a) ^ 2 * b) :=
  ⟨fun _ ha ↦ ⟨ha.isGroupInvertible, ha.drazinInverse_eq_self⟩,
    fun _ _ ha hb hab ↦ lemma2_1_commute ha hb hab,
    fun _ _ hab hba ↦ cline_group_inverse hab hba⟩

end Lemma2_1AndCline

section Lemma2_2

variable {R : Type*} [Ring R]

private lemma antidiag_isDrazinInverseOf_one {p a b : R} (hp : IsIdempotentElem p)
    (ha : p * a * (1 - p) = a) (hb : (1 - p) * b * p = b)
    (hab : IsGroupInvertible (a * b)) (hba : IsGroupInvertible (b * a))
    (h1 : drazinSpectralIdempotent (a * b) * a = 0)
    (h2 : b * drazinSpectralIdempotent (a * b) = 0) :
    IsDrazinInverseOf (a + b) (drazinInverse (a * b) * a + b * drazinInverse (a * b)) 1 := by
  have hpa : p * a = a := peirce_left_of_mul_mul hp ha
  have hap : a * p = 0 := by
    rw [← peirce_right_of_mul_mul hp.one_sub ha, mul_assoc, hp.one_sub_mul_self, mul_zero]
  have hbp : b * p = b := peirce_right_of_mul_mul hp hb
  have hpb : p * b = 0 := by
    rw [← peirce_left_of_mul_mul hp.one_sub hb, ← mul_assoc, hp.mul_one_sub_self, zero_mul]
  have ha2 : a * a = 0 := by
    calc a * a = a * (p * a) := by rw [hpa]
      _ = (a * p) * a := (mul_assoc a p a).symm
      _ = 0 := by rw [hap, zero_mul]
  have hb2 : b * b = 0 := by
    calc b * b = (b * p) * b := by rw [hbp]
      _ = b * (p * b) := mul_assoc b p b
      _ = 0 := by rw [hpb, mul_zero]
  have hp_ab : p * (a * b) * p = a * b := by rw [← mul_assoc p a b, hpa, mul_assoc, hbp]
  set u := drazinInverse (a * b)
  set v := drazinInverse (b * a)
  have hu : IsDrazinInverseOf (a * b) u 1 := IsGroupInvertible.isDrazinInverseOf_one hab
  have hv : IsDrazinInverseOf (b * a) v 1 := IsGroupInvertible.isDrazinInverseOf_one hba
  have hpu : p * u = u := peirce_mul_drazinInverse hp hp_ab
  have hup : u * p = u := drazinInverse_mul_peirce hp hp_ab
  have hau : a * u = 0 := by rw [← hpu, ← mul_assoc, hap, zero_mul]
  have hub : u * b = 0 := by rw [← hup, mul_assoc, hpb, mul_zero]
  have hbu_eq : b * u = v * b := mul_drazinInverse_mul_eq_drazinInverse_mul hab hba
  have hbua_eq : b * u * a = v * (b * a) := by rw [hbu_eq, mul_assoc]
  have ha_abs : a * b * u * a = a := by
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, sub_eq_zero] at h1
    exact h1.symm
  have hb_abs : b * (a * b * u) = b := by
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, sub_eq_zero] at h2
    exact h2.symm
  have hprod1 : (a + b) * (u * a + b * u) = (a * b) * u + (b * a) * v := by
    rw [add_mul, mul_add, mul_add, ← mul_assoc a u a, hau, zero_mul, ← mul_assoc a b u,
      ← mul_assoc b u a, hbua_eq, ← hv.commute.eq, ← mul_assoc b b u, hb2, zero_mul,
      zero_add, add_zero]
  have hprod2 : (u * a + b * u) * (a + b) = (a * b) * u + (b * a) * v := by
    rw [add_mul, mul_add, mul_add, mul_assoc u a a, ha2, mul_zero, mul_assoc u a b,
      ← hu.commute.eq, hbua_eq, ← hv.commute.eq, mul_assoc b u b, hub, mul_zero,
      zero_add, add_zero]
  refine isDrazinInverseOf_iff.mpr ⟨hprod1.trans hprod2.symm, ?_, ?_⟩
  · have hubav : (b * a * v) * (u * a) = 0 := by
      rw [hv.commute.eq, ← hbua_eq, mul_assoc (b * u), ← mul_assoc a u a, hau, zero_mul, mul_zero]
    have habubu : (a * b * u) * (b * u) = 0 := by
      rw [mul_assoc (a * b), ← mul_assoc u b u, hub, zero_mul, mul_zero]
    have habuua : (a * b * u) * (u * a) = u * a := by
      rw [hu.commute.eq, ← mul_assoc (u * (a * b)) u a, hu.mul_self]
    have hbavbu : (b * a * v) * (b * u) = b * u := by
      rw [hbu_eq, hv.commute.eq, ← mul_assoc (v * (b * a)) v b, hv.mul_self]
    rw [hprod2, add_mul, mul_add, mul_add, habuua, habubu, hubav, hbavbu, add_zero, zero_add]
  · have habub : (a * b * u) * b = 0 := by rw [mul_assoc, hub, mul_zero]
    have hbava : (b * a * v) * a = 0 := by
      rw [hv.commute.eq, ← hbua_eq, mul_assoc, ha2, mul_zero]
    have hbavb : (b * a * v) * b = b := by
      rw [hv.commute.eq, ← hbua_eq, mul_assoc b u a, mul_assoc b (u * a) b, mul_assoc u a b,
        ← hu.commute.eq, hb_abs]
    rw [pow_one, hprod1, add_mul, mul_add, mul_add, ha_abs, habub, hbava, hbavb,
      add_zero, zero_add]

/-- Anti-diagonal Peirce block group-invertibility characterization: if $p^2 = p$,
$p a (1 - p) = a$, and $(1 - p) b p = b$, then $a + b$ is group invertible iff $a b$ and $b a$ are
group invertible, $(a b)^\pi a = 0$, and $b (a b)^\pi = 0$. -/
theorem lemma2_2_iff {p a b : R} (hp : IsIdempotentElem p)
    (ha : p * a * (1 - p) = a) (hb : (1 - p) * b * p = b) :
    IsGroupInvertible (a + b) ↔
      IsGroupInvertible (a * b) ∧ IsGroupInvertible (b * a) ∧
        drazinSpectralIdempotent (a * b) * a = 0 ∧
        b * drazinSpectralIdempotent (a * b) = 0 := by
  have hpa : p * a = a := peirce_left_of_mul_mul hp ha
  have hap1 : a * (1 - p) = a := peirce_right_of_mul_mul hp.one_sub ha
  have h1pb : (1 - p) * b = b := peirce_left_of_mul_mul hp.one_sub hb
  have hbp : b * p = b := peirce_right_of_mul_mul hp hb
  have hap : a * p = 0 := by rw [← hap1, mul_assoc, hp.one_sub_mul_self, mul_zero]
  have hpb : p * b = 0 := by rw [← h1pb, ← mul_assoc, hp.mul_one_sub_self, zero_mul]
  have ha2 : a * a = 0 := by
    calc a * a = a * (p * a) := by rw [hpa]
      _ = (a * p) * a := (mul_assoc a p a).symm
      _ = 0 := by rw [hap, zero_mul]
  have hb2 : b * b = 0 := by
    calc b * b = (b * p) * b := by rw [hbp]
      _ = b * (p * b) := mul_assoc b p b
      _ = 0 := by rw [hpb, mul_zero]
  have hp_ab : p * (a * b) * p = a * b := by rw [← mul_assoc p a b, hpa, mul_assoc, hbp]
  have hp_ba : (1 - p) * (b * a) * (1 - p) = b * a := by
    rw [← mul_assoc (1 - p) b a, h1pb, mul_assoc, hap1]
  have hsq : (a + b) ^ 2 = a * b + b * a := by
    rw [sq, add_mul, mul_add, mul_add, ha2, hb2, zero_add, add_zero]
  refine ⟨fun hm ↦ ?_, fun ⟨hab, hba, h1, h2⟩ ↦
    isGroupInvertible_iff.mpr ⟨_, antidiag_isDrazinInverseOf_one hp ha hb hab hba h1 h2⟩⟩
  have hm2 : IsGroupInvertible (a * b + b * a) := hsq ▸ hm.pow 2
  rcases (isGroupInvertible_peirce_diag_add hp hp_ab hp_ba).mp hm2 with ⟨hab, hba⟩
  set y := drazinInverse (a + b)
  have hy : IsDrazinInverseOf (a + b) y 1 := IsGroupInvertible.isDrazinInverseOf_one hm
  have hy2 : y ^ 2 = drazinInverse (a * b) + drazinInverse (b * a) := by
    rw [← drazinInverse_pow, hsq,
      drazinInverse_peirce_diag_add hp hp_ab hp_ba hab.isDrazinInvertible hba.isDrazinInvertible]
  have hy_eq : y = drazinInverse (a * b) * a + drazinInverse (b * a) * b := by
    have hub : drazinInverse (a * b) * b = 0 := by
      rw [← drazinInverse_mul_peirce hp hp_ab, mul_assoc, hpb, mul_zero]
    have hva : drazinInverse (b * a) * a = 0 := by
      rw [← drazinInverse_mul_peirce hp.one_sub hp_ba, ← hpa, mul_assoc, ← mul_assoc (1 - p) p a,
        hp.one_sub_mul_self, zero_mul, mul_zero]
    calc y = y ^ 2 * (a + b) := by
            simpa only [pow_one] using
              eq_pow_succ_mul_pow_of_commute_of_mul_self hy.commute hy.mul_self 1
      _ = (drazinInverse (a * b) + drazinInverse (b * a)) * (a + b) := by rw [hy2]
      _ = drazinInverse (a * b) * a + drazinInverse (b * a) * b := by
            rw [add_mul, mul_add, mul_add, hub, hva, add_zero, zero_add]
  have hmy : (a + b) * y = a * b * drazinInverse (a * b) + b * a * drazinInverse (b * a) := by
    have hau : a * drazinInverse (a * b) = 0 := by
      rw [← peirce_mul_drazinInverse hp hp_ab, ← mul_assoc, hap, zero_mul]
    have hbv : b * drazinInverse (b * a) = 0 := by
      rw [← peirce_mul_drazinInverse hp.one_sub hp_ba, ← hbp, mul_assoc b p,
        ← mul_assoc p (1 - p), hp.mul_one_sub_self, zero_mul, mul_zero]
    rw [hy_eq, add_mul, mul_add, mul_add, ← mul_assoc a (drazinInverse (a * b)) a, hau, zero_mul,
      ← mul_assoc b (drazinInverse (b * a)) b, hbv, zero_mul, zero_add, add_zero,
      ← mul_assoc a (drazinInverse (b * a)) b,
      ← drazinInverse_mul_left_eq_mul_drazinInverse hab hba,
      ← mul_assoc b (drazinInverse (a * b)) a,
      mul_drazinInverse_mul_eq_drazinInverse_mul hab hba, mul_assoc (drazinInverse (a * b)) a b,
      (commute_drazinInverse (a * b)).symm.eq, mul_assoc (drazinInverse (b * a)) b a,
      (commute_drazinInverse (b * a)).symm.eq]
  have hm_abs : (a + b) * y * (a + b) =
      a * b * drazinInverse (a * b) * a + b * a * drazinInverse (b * a) * b := by
    have habub : (a * b * drazinInverse (a * b)) * b = 0 := by
      rw [mul_assoc (a * b), ← drazinInverse_mul_peirce hp hp_ab, mul_assoc _ p b, hpb,
        mul_zero, mul_zero]
    have hbava : (b * a * drazinInverse (b * a)) * a = 0 := by
      rw [mul_assoc (b * a), ← drazinInverse_mul_peirce hp.one_sub hp_ba, ← hpa,
        mul_assoc _ (1 - p) (p * a), ← mul_assoc (1 - p) p a, hp.one_sub_mul_self, zero_mul,
        mul_zero, mul_zero]
    rw [hmy, add_mul, mul_add, mul_add, habub, hbava, add_zero, zero_add]
  have heq : a * b * drazinInverse (a * b) * a + b * a * drazinInverse (b * a) * b = a + b :=
    hm_abs.symm.trans (IsGroupInvertible.mul_drazinInverse_mul hm)
  have h1 : drazinSpectralIdempotent (a * b) * a = 0 := by
    have hp_lhs := congrArg (p * ·) heq
    have hp1 : p * (a * b * drazinInverse (a * b) * a) = a * b * drazinInverse (a * b) * a := by
      rw [← mul_assoc p, ← mul_assoc p, ← mul_assoc p, hpa]
    have hp2 : p * (b * a * drazinInverse (b * a) * b) = 0 := by
      rw [← mul_assoc p, ← mul_assoc p, ← mul_assoc p, hpb, zero_mul, zero_mul, zero_mul]
    rw [mul_add, mul_add, hp1, hp2, hpa, hpb, add_zero, add_zero] at hp_lhs
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, hp_lhs, sub_self]
  have h2 : b * drazinSpectralIdempotent (a * b) = 0 := by
    have hp_rhs := congrArg (· * p) heq
    have hr1 : (a * b * drazinInverse (a * b) * a) * p = 0 := by
      rw [mul_assoc, hap, mul_zero]
    have hr2 : (b * a * drazinInverse (b * a) * b) * p = b * a * drazinInverse (b * a) * b := by
      rw [mul_assoc, hbp]
    rw [add_mul, add_mul, hr1, hr2, hap, hbp, zero_add, zero_add] at hp_rhs
    rw [mul_drazinSpectralIdempotent_mul_eq hab hba, drazinSpectralIdempotent_def, sub_mul,
      one_mul, hp_rhs, sub_self]
  exact ⟨hab, hba, h1, h2⟩

/-- Explicit group-inverse formula $(a + b)^\# = (a b)^\# a + b (a b)^\#$ for a group-invertible
anti-diagonal Peirce block sum $a + b$. -/
theorem lemma2_2_drazinInverse_left {p a b : R} (hp : IsIdempotentElem p)
    (ha : p * a * (1 - p) = a) (hb : (1 - p) * b * p = b) (hm : IsGroupInvertible (a + b)) :
    drazinInverse (a + b) = drazinInverse (a * b) * a + b * drazinInverse (a * b) := by
  rcases (lemma2_2_iff hp ha hb).mp hm with ⟨hab, hba, h1, h2⟩
  exact (antidiag_isDrazinInverseOf_one hp ha hb hab hba h1 h2).eq_drazinInverse.symm

/-- Explicit group-inverse formula $(a + b)^\# = a (b a)^\# + (b a)^\# b$ for a group-invertible
anti-diagonal Peirce block sum $a + b$. -/
theorem lemma2_2_drazinInverse_right {p a b : R} (hp : IsIdempotentElem p)
    (ha : p * a * (1 - p) = a) (hb : (1 - p) * b * p = b) (hm : IsGroupInvertible (a + b)) :
    drazinInverse (a + b) = a * drazinInverse (b * a) + drazinInverse (b * a) * b := by
  rcases (lemma2_2_iff hp ha hb).mp hm with ⟨hab, hba, _, _⟩
  rw [lemma2_2_drazinInverse_left hp ha hb hm,
    drazinInverse_mul_left_eq_mul_drazinInverse hab hba,
    mul_drazinInverse_mul_eq_drazinInverse_mul hab hba]

/-- Both anti-diagonal group-inverse representations for a group-invertible Peirce anti-diagonal
sum $a + b$: $(a + b)^\# = (a b)^\# a + b (a b)^\# = a (b a)^\# + (b a)^\# b$. -/
theorem lemma2_2_drazinInverse {p a b : R} (hp : IsIdempotentElem p)
    (ha : p * a * (1 - p) = a) (hb : (1 - p) * b * p = b) (hm : IsGroupInvertible (a + b)) :
    drazinInverse (a + b) = drazinInverse (a * b) * a + b * drazinInverse (a * b) ∧
      drazinInverse (a + b) = a * drazinInverse (b * a) + drazinInverse (b * a) * b :=
  ⟨lemma2_2_drazinInverse_left hp ha hb hm, lemma2_2_drazinInverse_right hp ha hb hm⟩

/-- Combined statement of the anti-diagonal Peirce group-invertibility characterization and both
representations of $(a + b)^\#$. -/
theorem lemma2_2 {p a b : R} (hp : IsIdempotentElem p)
    (ha : p * a * (1 - p) = a) (hb : (1 - p) * b * p = b) :
    (IsGroupInvertible (a + b) ↔
      IsGroupInvertible (a * b) ∧ IsGroupInvertible (b * a) ∧
        drazinSpectralIdempotent (a * b) * a = 0 ∧
        b * drazinSpectralIdempotent (a * b) = 0) ∧
    (IsGroupInvertible (a + b) →
      drazinInverse (a + b) = drazinInverse (a * b) * a + b * drazinInverse (a * b) ∧
        drazinInverse (a + b) = a * drazinInverse (b * a) + drazinInverse (b * a) * b) :=
  ⟨lemma2_2_iff hp ha hb, lemma2_2_drazinInverse hp ha hb⟩

end Lemma2_2

end Papers.arxiv_2108_12312
