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

public import Papers.arxiv_2108_12312.Prelims
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Group Invertibility of Differences, Commutators, and Products of Idempotents

This module formalizes Section 3 of Nikola Sarajlija, *Algebraic properties of the group inverse*
(`arXiv:2108.12312`, from Theorem 2.1 through the end of Section 3). Working in an arbitrary
unital ring $\mathcal{R}$ with idempotents $p, q \in \mathcal{R}$ and Peirce decomposition
$q = q_1 + q_2 + q_3 + q_4$, we establish group-invertibility criteria, explicit group inverses,
and spectral-idempotent formulas for $p - q$, $(1 - p) - q$, $p q - q p$, $p q$, $p (1 - q)$,
$(1 - p) q$, $(1 - p)(1 - q)$, and $p q + q p$, together with concrete $2 \times 2$ rational
matrix counterexamples and repairs for the misstated complementary-idempotent items in Section 3.

## Main declarations

* `Papers.arxiv_2108_12312.theorem2_1_i`,
  `Papers.arxiv_2108_12312.theorem2_1_i_drazinInverse`,
  `Papers.arxiv_2108_12312.theorem2_1_ii`,
  `Papers.arxiv_2108_12312.theorem2_1_ii_drazinInverse`,
  `Papers.arxiv_2108_12312.theorem2_1_iii`: group-invertibility equivalences and formulas for
  $p - q$, $(1 - p) - q$, and $p q - q p$.
* `Papers.arxiv_2108_12312.corollary2_1_i`,
  `Papers.arxiv_2108_12312.corollary2_1_i_eq_sub_one`,
  `Papers.arxiv_2108_12312.corollary2_1_ii`,
  `Papers.arxiv_2108_12312.corollary2_1_iii`: spectral-idempotent decompositions for $p - q$,
  $(1 - p) - q$, and $p q - q p$.
* `Papers.arxiv_2108_12312.commute_peirceBlock12_eq_zero`,
  `Papers.arxiv_2108_12312.commute_peirceBlock21_eq_zero`,
  `Papers.arxiv_2108_12312.theorem2_2_i`,
  `Papers.arxiv_2108_12312.theorem2_2_iii`,
  `Papers.arxiv_2108_12312.theorem2_2_ii_repaired`,
  `Papers.arxiv_2108_12312.theorem2_2_iv_repaired`,
  `Papers.arxiv_2108_12312.counterexample_theorem2_2_ii`,
  `Papers.arxiv_2108_12312.theorem2_2_iv_collapse`,
  `Papers.arxiv_2108_12312.counterexample_theorem2_2_iv`: product group-invertibility criteria,
  repaired complementary-block theorems, collapse analysis, and counterexamples.
* `Papers.arxiv_2108_12312.theoremL488_collapse`,
  `Papers.arxiv_2108_12312.theoremL488_repaired`,
  `Papers.arxiv_2108_12312.counterexample_theoremL488`,
  `Papers.arxiv_2108_12312.counterexample_theoremL488_swap_order`: commutator block criterion,
  collapse under off-diagonal commutation, repaired theorem, and counterexamples.
* `Papers.arxiv_2108_12312.remark_L497_eq`,
  `Papers.arxiv_2108_12312.remark_L497_commute`,
  `Papers.arxiv_2108_12312.remark_L497`: anti-commutator factorization and group invertibility of
  $p q + q p$.

## Source correspondence

* Section 3, Theorem 2.1 (`\label{teorema2.1}`, `\label{sixth}`–`\label{ten}`):
  `theorem2_1_i`, `theorem2_1_i_drazinInverse`, `theorem2_1_ii`, `theorem2_1_ii_drazinInverse`,
  `theorem2_1_iii`.
* Section 3, Corollary 2.1:
  `corollary2_1_i`, `corollary2_1_i_eq_sub_one`, `corollary2_1_ii`, `corollary2_1_iii`.
* Section 3, Theorem 2.2:
  `commute_peirceBlock12_eq_zero`, `commute_peirceBlock21_eq_zero`, `theorem2_2_i`,
  `theorem2_2_iii`, `theorem2_2_ii_repaired`, `theorem2_2_iv_repaired`,
  `counterexample_theorem2_2_ii`, `theorem2_2_iv_collapse`, `counterexample_theorem2_2_iv`.
* Section 3, second unnumbered theorem after Theorem 2.2:
  `theoremL488_collapse`, `theoremL488_repaired`, `counterexample_theoremL488`,
  `counterexample_theoremL488_swap_order`.
* Section 3, concluding remark on $p q + q p$:
  `remark_L497_eq`, `remark_L497_commute`, `remark_L497`.

## Formalization Notes

* In `arXiv:2108.12312` Section 3, Theorem 2.2 assumes $p$ commutes with $q_2$ in (i–ii) and with
  $q_3$ in (iii–iv), which forces $q_2 = 0$ and $q_3 = 0$; items (i) and (iii) hold without that
  assumption, while the literal statements of (ii) and (iv) replace $(1 - p)$-corner blocks by
  $p q_4$ and $p q_3$ (which vanish identically) and are refuted by `counterexample_theorem2_2_ii`
  and `counterexample_theorem2_2_iv` (with collapse `theorem2_2_iv_collapse` when $p q_3 = q_3 p$).
  The repaired statements are `theorem2_2_ii_repaired` and `theorem2_2_iv_repaired`.
* In `arXiv:2108.12312` Section 3, the commutator theorem after Theorem 2.2 assumes $p$ commutes
  with $q_2, q_3$ (collapsing $p q - q p = 0$ by `theoremL488_collapse`), uses $p q_4 (1 - q_4) p$
  and $p q_3$ in place of $(1 - p) q_4 (1 - q_4) (1 - p)$ and $q_3$, and writes $q_3$ to the left
  of the spectral idempotent rather than the right; see `theoremL488_repaired`,
  `counterexample_theoremL488`, and `counterexample_theoremL488_swap_order`.
-/

@[expose] public section

namespace Papers.arxiv_2108_12312

section Helpers

variable {R : Type*} [Ring R]

private lemma mul_eq_zero_of_mul_peirce_compl {p x y : R} (hp : IsIdempotentElem p)
    (hx : x * p = x) (hy : (1 - p) * y = y) : x * y = 0 := by
  calc x * y = (x * p) * ((1 - p) * y) := by rw [hx, hy]
    _ = x * (p * (1 - p)) * y := by simp only [mul_assoc]
    _ = 0 := by rw [hp.mul_one_sub_self, mul_zero, zero_mul]

private lemma mul_eq_zero_of_mul_compl_peirce {p x y : R} (hp : IsIdempotentElem p)
    (hx : x * (1 - p) = x) (hy : p * y = y) : x * y = 0 :=
  mul_eq_zero_of_mul_peirce_compl hp.one_sub hx (by simpa only [sub_sub_cancel] using hy)

private lemma mul_peirceBlock11_sub_self_mul {p : R} (hp : IsIdempotentElem p) (q : R) :
    p * (p - peirceBlock11 p q) * p = p - peirceBlock11 p q := by
  rw [mul_sub, sub_mul, mul_assoc p p p, hp.eq, hp.eq, mul_peirceBlock11_mul hp]

private lemma peirce_mul_right_eq {p : R} (hp : IsIdempotentElem p) (q : R) :
    q * p = peirceBlock11 p q + peirceBlock21 p q := by
  conv_lhs => rw [← peirceBlock_sum p q]
  rw [add_mul, add_mul, add_mul, peirceBlock11_mul hp, peirceBlock12_mul hp,
    peirceBlock21_mul hp, peirceBlock22_mul hp, add_zero, add_zero]

private lemma peirce_sub_sq_eq {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    (p - q) ^ 2 = (p - peirceBlock11 p q) + peirceBlock22 p q := by
  have hq_sum : q = peirceBlock11 p q + peirceBlock12 p q + peirceBlock21 p q +
      peirceBlock22 p q := (peirceBlock_sum p q).symm
  calc (p - q) ^ 2 = p * p - p * q - q * p + q * q := by rw [sq, sub_mul, mul_sub, mul_sub]; abel
    _ = p - (peirceBlock11 p q + peirceBlock12 p q) -
          (peirceBlock11 p q + peirceBlock21 p q) +
          (peirceBlock11 p q + peirceBlock12 p q + peirceBlock21 p q + peirceBlock22 p q) := by
        rw [hp.eq, hq.eq, mul_peirce_eq p q, peirce_mul_right_eq hp q]
        conv_lhs => enter [2]; rw [hq_sum]
    _ = (p - peirceBlock11 p q) + peirceBlock22 p q := by abel

private lemma drazinInverse_eq_drazinInverse_sq_mul {a : R} (ha : IsGroupInvertible a) :
    drazinInverse a = drazinInverse (a ^ 2) * a := by
  have hy : IsDrazinInverseOf a (drazinInverse a) 1 := IsGroupInvertible.isDrazinInverseOf_one ha
  rw [drazinInverse_pow a 2, sq, mul_assoc, ← hy.commute.eq, ← mul_assoc, hy.mul_self]

private lemma drazinInverse_eq_mul_drazinInverse_sq {a : R} (ha : IsGroupInvertible a) :
    drazinInverse a = a * drazinInverse (a ^ 2) := by
  rw [drazinInverse_eq_drazinInverse_sq_mul ha, drazinInverse_pow a 2,
    (commute_drazinInverse a).pow_right 2 |>.symm.eq]

private lemma drazinSpectralIdempotent_sq_eq {a : R} (ha : IsGroupInvertible a) :
    drazinSpectralIdempotent (a ^ 2) = drazinSpectralIdempotent a := by
  conv_lhs =>
    rw [drazinSpectralIdempotent_def, sq, mul_assoc, ← sq,
      ← drazinInverse_eq_mul_drazinInverse_sq ha, ← drazinSpectralIdempotent_def]

private lemma not_isGroupInvertible_of_sq_eq_zero_of_ne_zero {a : R} (ha2 : a ^ 2 = 0)
    (hne : a ≠ 0) : ¬ IsGroupInvertible a := by
  intro ha
  have hsq := IsGroupInvertible.sq_mul_drazinInverse ha
  rw [ha2, zero_mul] at hsq
  exact hne hsq.symm

end Helpers

section Theorem2_1

variable {R : Type*} [Ring R]

private lemma theorem2_1_i_isDrazinInverseOf {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q)
    (h : IsGroupInvertible (p - peirceBlock11 p q) ∧
      IsGroupInvertible (peirceBlock22 p q) ∧
      drazinInverse (p - peirceBlock11 p q) * peirceBlock12 p q =
        peirceBlock12 p q * drazinInverse (peirceBlock22 p q) ∧
      peirceBlock12 p q * drazinSpectralIdempotent (peirceBlock22 p q) = 0 ∧
      drazinSpectralIdempotent (p - peirceBlock11 p q) * peirceBlock12 p q = 0 ∧
      peirceBlock21 p q * drazinInverse (p - peirceBlock11 p q) =
        drazinInverse (peirceBlock22 p q) * peirceBlock21 p q ∧
      drazinSpectralIdempotent (peirceBlock22 p q) * peirceBlock21 p q = 0 ∧
      peirceBlock21 p q * drazinSpectralIdempotent (p - peirceBlock11 p q) = 0) :
    IsDrazinInverseOf (p - q)
      (drazinInverse (p - peirceBlock11 p q) * (p - peirceBlock11 p q) -
        drazinInverse (p - peirceBlock11 p q) * peirceBlock12 p q -
        drazinInverse (peirceBlock22 p q) * peirceBlock21 p q -
        drazinInverse (peirceBlock22 p q) * peirceBlock22 p q) 1 := by
  rcases h with ⟨ha_grp, hb_grp, h2_comm, h2_r, h2_l, h3_comm, h3_l, h3_r⟩
  set q₁ := peirceBlock11 p q
  set q₂ := peirceBlock12 p q
  set q₃ := peirceBlock21 p q
  set q₄ := peirceBlock22 p q
  set a := p - q₁
  set u := drazinInverse a
  set v := drazinInverse q₄
  have hpa : p * a * p = a := mul_peirceBlock11_sub_self_mul hp q
  have hqb : (1 - p) * q₄ * (1 - p) = q₄ := one_sub_mul_peirceBlock22_mul_one_sub hp q
  have hpu : p * u = u := peirce_mul_drazinInverse hp hpa
  have hup : u * p = u := drazinInverse_mul_peirce hp hpa
  have h1pv : (1 - p) * v = v := peirce_mul_drazinInverse hp.one_sub hqb
  have hv1p : v * (1 - p) = v := drazinInverse_mul_peirce hp.one_sub hqb
  have hap : a * p = a := by rw [sub_mul, hp.eq, peirceBlock11_mul hp]
  have hpa_l : p * a = a := by rw [mul_sub, hp.eq, mul_peirceBlock11 hp]
  have h1pq4 : (1 - p) * q₄ = q₄ := one_sub_mul_peirceBlock22 hp q
  have hq41p : q₄ * (1 - p) = q₄ := peirceBlock22_mul_one_sub hp q
  have hq2_l : p * q₂ = q₂ := mul_peirceBlock12 hp q
  have hq2_r : q₂ * (1 - p) = q₂ := peirceBlock12_mul_one_sub hp q
  have hq3_l : (1 - p) * q₃ = q₃ := one_sub_mul_peirceBlock21 hp q
  have hq3_r : q₃ * p = q₃ := peirceBlock21_mul hp q
  have huq4 : u * q₄ = 0 := mul_eq_zero_of_mul_peirce_compl hp hup h1pq4
  have huq3 : u * q₃ = 0 := mul_eq_zero_of_mul_peirce_compl hp hup hq3_l
  have hvq1_a : v * a = 0 := mul_eq_zero_of_mul_compl_peirce hp hv1p hpa_l
  have hvq2 : v * q₂ = 0 := mul_eq_zero_of_mul_compl_peirce hp hv1p hq2_l
  have hav : a * v = 0 := mul_eq_zero_of_mul_peirce_compl hp hap h1pv
  have hq2u : q₂ * u = 0 := mul_eq_zero_of_mul_compl_peirce hp hq2_r hpu
  have hq4u : q₄ * u = 0 := mul_eq_zero_of_mul_compl_peirce hp hq41p hpu
  have hq3v : q₃ * v = 0 := mul_eq_zero_of_mul_peirce_compl hp hq3_r h1pv
  have hq2a : q₂ * a = 0 := mul_eq_zero_of_mul_compl_peirce hp hq2_r hpa_l
  have hq4a : q₄ * a = 0 := mul_eq_zero_of_mul_compl_peirce hp hq41p hpa_l
  have hq3q4 : q₃ * q₄ = 0 := mul_eq_zero_of_mul_peirce_compl hp hq3_r h1pq4
  have haq3 : a * q₃ = 0 := mul_eq_zero_of_mul_peirce_compl hp hap hq3_l
  have haq4 : a * q₄ = 0 := mul_eq_zero_of_mul_peirce_compl hp hap h1pq4
  have hq4q2 : q₄ * q₂ = 0 := mul_eq_zero_of_mul_compl_peirce hp hq41p hq2_l
  have hq2q2 : q₂ * q₂ = 0 := mul_eq_zero_of_mul_compl_peirce hp hq2_r hq2_l
  have hq3q3 : q₃ * q₃ = 0 := mul_eq_zero_of_mul_peirce_compl hp hq3_r hq3_l
  have hcu : Commute a u := commute_drazinInverse a
  have hcv : Commute q₄ v := commute_drazinInverse q₄
  have haua : a * u * a = a := IsGroupInvertible.mul_drazinInverse_mul ha_grp
  have hqvq : q₄ * v * q₄ = q₄ := IsGroupInvertible.mul_drazinInverse_mul hb_grp
  have hauq2 : a * u * q₂ = q₂ := by
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, sub_eq_zero] at h2_l
    exact h2_l.symm
  have hq2qv : q₂ * (q₄ * v) = q₂ := by
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, sub_eq_zero] at h2_r
    exact h2_r.symm
  have hqvq3 : q₄ * v * q₃ = q₃ := by
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, sub_eq_zero] at h3_l
    exact h3_l.symm
  have hq3au : q₃ * (a * u) = q₃ := by
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, sub_eq_zero] at h3_r
    exact h3_r.symm
  have hpq_dec : p - q = (a - q₂) - (q₃ + q₄) := by
    rw [sub_eq_peirceBlocks p q]
    change a - q₂ - q₃ - q₄ = (a - q₂) - (q₃ + q₄)
    abel
  set x := u * a - u * q₂ - v * q₃ - v * q₄
  have hx_dec : x = (u * a - u * q₂) - (v * q₃ + v * q₄) := by
    change u * a - u * q₂ - v * q₃ - v * q₄ = (u * a - u * q₂) - (v * q₃ + v * q₄)
    abel
  have hq2q3_eq : q₂ * q₃ = a * q₁ := peirceBlock12_mul_peirceBlock21_eq_sub_mul hp hq
  have ha_plus_q1 : a + q₁ = p := by rw [sub_add_cancel]
  have haq1 : a + u * (q₂ * q₃) = a * u := by
    calc a + u * (q₂ * q₃) = a * u * a + u * (a * q₁) := by rw [haua, hq2q3_eq]
      _ = (a * u) * a + (a * u) * q₁ := by rw [← mul_assoc u a q₁, ← hcu.eq]
      _ = (a * u) * (a + q₁) := (mul_add (a * u) a q₁).symm
      _ = a * u := by rw [ha_plus_q1, mul_assoc, hup]
  have hq4v_idem : q₄ + v * (q₃ * q₂) = q₄ * v := by
    have hsum : q₃ * q₂ + q₄ ^ 2 = q₄ := peirceBlock21_mul_add_sq hp hq
    have hq3q2 : q₃ * q₂ = q₄ - q₄ ^ 2 := eq_sub_of_add_eq hsum
    rw [hq3q2, mul_sub, sq, ← mul_assoc v q₄ q₄, hcv.symm.eq, hqvq, hcv.eq]
    abel
  have hpx_eq : (p - q) * x = a * u + q₄ * v := by
    have h11 : (a - q₂) * (u * a - u * q₂) = a - q₂ := by
      rw [sub_mul a q₂, mul_sub a (u * a) (u * q₂), mul_sub q₂ (u * a) (u * q₂),
        ← mul_assoc a u a, haua, ← mul_assoc a u q₂, hauq2, ← mul_assoc q₂ u a, hq2u, zero_mul,
        ← mul_assoc q₂ u q₂, hq2u, zero_mul, sub_zero, sub_zero]
    have h12 : (a - q₂) * (v * q₃ + v * q₄) = -(u * (q₂ * q₃)) - q₂ := by
      rw [sub_mul a q₂, mul_add a (v * q₃) (v * q₄), mul_add q₂ (v * q₃) (v * q₄),
        ← mul_assoc a v q₃, hav, zero_mul, ← mul_assoc a v q₄, hav, zero_mul, add_zero,
        ← mul_assoc q₂ v q₃, ← h2_comm, mul_assoc u q₂ q₃, ← hcv.eq, hq2qv]
      abel
    have h21 : (q₃ + q₄) * (u * a - u * q₂) = q₃ - v * (q₃ * q₂) := by
      rw [add_mul q₃ q₄, mul_sub q₃ (u * a) (u * q₂), mul_sub q₄ (u * a) (u * q₂),
        ← hcu.eq, hq3au, ← mul_assoc q₃ u q₂, h3_comm,
        mul_assoc v q₃ q₂, ← mul_assoc q₄ a u, hq4a, zero_mul, ← mul_assoc q₄ u q₂, hq4u,
        zero_mul, sub_zero, add_zero]
    have h22 : (q₃ + q₄) * (v * q₃ + v * q₄) = q₃ + q₄ := by
      rw [add_mul q₃ q₄, mul_add q₃ (v * q₃) (v * q₄), mul_add q₄ (v * q₃) (v * q₄),
        ← mul_assoc q₃ v q₃, hq3v, zero_mul, ← mul_assoc q₃ v q₄, hq3v, zero_mul, add_zero,
        ← mul_assoc q₄ v q₃, hqvq3, ← mul_assoc q₄ v q₄, hqvq, zero_add]
    rw [hpq_dec, hx_dec, sub_mul (a - q₂) (q₃ + q₄),
      mul_sub (a - q₂) (u * a - u * q₂) (v * q₃ + v * q₄),
      mul_sub (q₃ + q₄) (u * a - u * q₂) (v * q₃ + v * q₄), h11, h12, h21, h22]
    calc a - q₂ - (-(u * (q₂ * q₃)) - q₂) - (q₃ - v * (q₃ * q₂) - (q₃ + q₄))
        = (a + u * (q₂ * q₃)) + (q₄ + v * (q₃ * q₂)) := by abel
      _ = a * u + q₄ * v := by rw [haq1, hq4v_idem]
  have hxp_eq : x * (p - q) = a * u + q₄ * v := by
    have h11 : (u * a - u * q₂) * (a - q₂) = u * a ^ 2 - q₂ := by
      rw [sub_mul (u * a) (u * q₂), mul_sub (u * a) a q₂, mul_sub (u * q₂) a q₂,
        mul_assoc u a a, ← sq, ← hcu.eq, hauq2, mul_assoc u q₂ a, hq2a, mul_zero,
        mul_assoc u q₂ q₂, hq2q2, mul_zero, sub_zero, sub_zero]
    have h12 : (u * a - u * q₂) * (q₃ + q₄) = -(u * (q₂ * q₃)) - q₂ := by
      rw [sub_mul, mul_add (u * a), mul_add (u * q₂), mul_assoc u a q₃, haq3, mul_zero,
        mul_assoc u a q₄, haq4, mul_zero, add_zero, mul_assoc u q₂ q₃, h2_comm,
        mul_assoc q₂ v q₄, ← hcv.eq, hq2qv]
      abel
    have h21 : (v * q₃ + v * q₄) * (a - q₂) = v * (q₃ * a) - v * (q₃ * q₂) := by
      rw [add_mul, mul_sub _ a q₂, mul_sub _ a q₂, mul_assoc v q₃ a, mul_assoc v q₃ q₂,
        mul_assoc v q₄ a, hq4a, mul_zero, mul_assoc v q₄ q₂, hq4q2, mul_zero, sub_zero, add_zero]
    have h22 : (v * q₃ + v * q₄) * (q₃ + q₄) = v * (q₃ * a) + v * q₄ ^ 2 := by
      have hq4q3 : q₄ * q₃ = q₃ * a := peirceBlock22_mul_peirceBlock21 hp hq
      rw [add_mul, mul_add, mul_add, mul_assoc v q₃ q₃, hq3q3, mul_zero, mul_assoc v q₃ q₄,
        hq3q4, mul_zero, add_zero, mul_assoc v q₄ q₃, hq4q3, mul_assoc v q₄ q₄, ← sq, zero_add]
    have ha2_plus : a ^ 2 + q₂ * q₃ = a := by
      have ha2 : a ^ 2 = p - q₁ - q₁ + q₁ ^ 2 := by
        have hqp1 : q₁ * p = q₁ := peirceBlock11_mul hp q
        have hpq1 : p * q₁ = q₁ := mul_peirceBlock11 hp q
        rw [sq]
        change (p - q₁) * (p - q₁) = p - q₁ - q₁ + q₁ ^ 2
        rw [sub_mul p q₁ (p - q₁), mul_sub p p q₁, mul_sub q₁ p q₁, hp.eq, hqp1, hpq1, ← sq]
        change p - q₁ - (q₁ - q₁ ^ 2) = p - q₁ - q₁ + q₁ ^ 2
        abel
      have hsum : q₁ ^ 2 + q₂ * q₃ = q₁ := peirceBlock11_sq_add_mul hp hq
      rw [ha2, add_assoc (p - q₁ - q₁) (q₁ ^ 2) (q₂ * q₃), hsum]
      change p - q₁ - q₁ + q₁ = p - q₁
      abel
    rw [hpq_dec, hx_dec, sub_mul, mul_sub (u * a - u * q₂), mul_sub (v * q₃ + v * q₄),
      h11, h12, h21, h22]
    calc u * a ^ 2 - q₂ - (-(u * (q₂ * q₃)) - q₂) -
          (v * (q₃ * a) - v * (q₃ * q₂) - (v * (q₃ * a) + v * q₄ ^ 2))
        = u * (a ^ 2 + q₂ * q₃) + v * (q₃ * q₂ + q₄ ^ 2) := by rw [mul_add, mul_add]; abel
      _ = u * a + v * q₄ := by rw [ha2_plus, peirceBlock21_mul_add_sq hp hq]
      _ = a * u + q₄ * v := by rw [hcu.eq, hcv.eq]
  refine isDrazinInverseOf_iff.mpr ⟨hpx_eq.trans hxp_eq.symm, ?_, ?_⟩
  · have hux1 : (u * a) * (a * u) = u * a := by
      rw [hcu.eq, mul_assoc u a (u * a), ← mul_assoc a u a, haua]
    have hux2 : (u * a) * (q₄ * v) = 0 := by
      rw [mul_assoc, ← mul_assoc a q₄ v, haq4, zero_mul, mul_zero]
    have hux3 : (u * q₂) * (a * u) = 0 := by
      rw [mul_assoc, ← mul_assoc q₂ a u, hq2a, zero_mul, mul_zero]
    have hux4 : (u * q₂) * (q₄ * v) = u * q₂ := by
      rw [mul_assoc u q₂ (q₄ * v), hq2qv]
    have hvx1 : (v * q₃) * (a * u) = v * q₃ := by
      rw [mul_assoc v q₃ (a * u), hq3au]
    have hvx2 : (v * q₃) * (q₄ * v) = 0 := by
      rw [mul_assoc, ← mul_assoc q₃ q₄ v, hq3q4, zero_mul, mul_zero]
    have hvx3 : (v * q₄) * (a * u) = 0 := by
      rw [mul_assoc, ← mul_assoc q₄ a u, hq4a, zero_mul, mul_zero]
    have hvx4 : (v * q₄) * (q₄ * v) = v * q₄ := by
      rw [hcv.eq, mul_assoc v q₄ (v * q₄), ← mul_assoc q₄ v q₄, hqvq]
    rw [mul_assoc, hpx_eq, hx_dec, sub_mul, mul_add (u * a - u * q₂), mul_add (v * q₃ + v * q₄),
      sub_mul (u * a) (u * q₂) (a * u), sub_mul (u * a) (u * q₂) (q₄ * v),
      add_mul (v * q₃) (v * q₄) (a * u), add_mul (v * q₃) (v * q₄) (q₄ * v),
      hux1, hux2, hux3, hux4, hvx1, hvx2, hvx3, hvx4]
    abel
  · have hax1 : (a - q₂) * (a * u) = a := by
      rw [sub_mul, hcu.eq, ← mul_assoc a u a, haua, ← mul_assoc q₂ u a, hq2u, zero_mul, sub_zero]
    have hax2 : (a - q₂) * (q₄ * v) = -q₂ := by
      rw [sub_mul, ← mul_assoc a q₄ v, haq4, zero_mul, hq2qv, zero_sub]
    have hax3 : (q₃ + q₄) * (a * u) = q₃ := by
      rw [add_mul, hq3au, ← mul_assoc q₄ a u, hq4a, zero_mul, add_zero]
    have hax4 : (q₃ + q₄) * (q₄ * v) = q₄ := by
      rw [add_mul, ← mul_assoc q₃ q₄ v, hq3q4, zero_mul, hcv.eq, ← mul_assoc q₄ v q₄, hqvq,
        zero_add]
    rw [pow_one, mul_assoc, hxp_eq, hpq_dec, sub_mul, mul_add (a - q₂), mul_add (q₃ + q₄),
      hax1, hax2, hax3, hax4]
    abel

/-- Characterization of group invertibility of $p - q$ for idempotents $p, q \in R$ in terms of
the Peirce blocks of $q$ with respect to $p$. -/
theorem theorem2_1_i {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    IsGroupInvertible (p - q) ↔
      IsGroupInvertible (p - peirceBlock11 p q) ∧
        IsGroupInvertible (peirceBlock22 p q) ∧
        drazinInverse (p - peirceBlock11 p q) * peirceBlock12 p q =
          peirceBlock12 p q * drazinInverse (peirceBlock22 p q) ∧
        peirceBlock12 p q * drazinSpectralIdempotent (peirceBlock22 p q) = 0 ∧
        drazinSpectralIdempotent (p - peirceBlock11 p q) * peirceBlock12 p q = 0 ∧
        peirceBlock21 p q * drazinInverse (p - peirceBlock11 p q) =
          drazinInverse (peirceBlock22 p q) * peirceBlock21 p q ∧
        drazinSpectralIdempotent (peirceBlock22 p q) * peirceBlock21 p q = 0 ∧
        peirceBlock21 p q * drazinSpectralIdempotent (p - peirceBlock11 p q) = 0 := by
  refine ⟨fun hpq ↦ ?_, fun h ↦
    isGroupInvertible_iff.mpr ⟨_, theorem2_1_i_isDrazinInverseOf hp hq h⟩⟩
  set q₁ := peirceBlock11 p q
  set q₂ := peirceBlock12 p q
  set q₃ := peirceBlock21 p q
  set q₄ := peirceBlock22 p q
  set a := p - q₁
  have hpa : p * a * p = a := mul_peirceBlock11_sub_self_mul hp q
  have hqb : (1 - p) * q₄ * (1 - p) = q₄ := one_sub_mul_peirceBlock22_mul_one_sub hp q
  have hsq : (p - q) ^ 2 = a + q₄ := peirce_sub_sq_eq hp hq
  have hsq_grp : IsGroupInvertible (a + q₄) := hsq ▸ hpq.pow 2
  rcases (isGroupInvertible_peirce_diag_add hp hpa hqb).mp hsq_grp with ⟨ha_grp, hq4_grp⟩
  set u := drazinInverse a
  set v := drazinInverse q₄
  have hd_sq : drazinInverse ((p - q) ^ 2) = u + v := by
    rw [hsq]
    exact drazinInverse_peirce_diag_add hp hpa hqb ha_grp.isDrazinInvertible
      hq4_grp.isDrazinInvertible
  have hpu : p * u = u := peirce_mul_drazinInverse hp hpa
  have hup : u * p = u := drazinInverse_mul_peirce hp hpa
  have h1pv : (1 - p) * v = v := peirce_mul_drazinInverse hp.one_sub hqb
  have hv1p : v * (1 - p) = v := drazinInverse_mul_peirce hp.one_sub hqb
  have hap : a * p = a := by rw [sub_mul, hp.eq, peirceBlock11_mul hp]
  have hpa_l : p * a = a := by rw [mul_sub, hp.eq, mul_peirceBlock11 hp]
  have h1pq4 : (1 - p) * q₄ = q₄ := one_sub_mul_peirceBlock22 hp q
  have hq41p : q₄ * (1 - p) = q₄ := peirceBlock22_mul_one_sub hp q
  have hq2_l : p * q₂ = q₂ := mul_peirceBlock12 hp q
  have hq2_r : q₂ * (1 - p) = q₂ := peirceBlock12_mul_one_sub hp q
  have hq3_l : (1 - p) * q₃ = q₃ := one_sub_mul_peirceBlock21 hp q
  have hq3_r : q₃ * p = q₃ := peirceBlock21_mul hp q
  have huq4 : u * q₄ = 0 := mul_eq_zero_of_mul_peirce_compl hp hup h1pq4
  have huq3 : u * q₃ = 0 := mul_eq_zero_of_mul_peirce_compl hp hup hq3_l
  have hvq1_a : v * a = 0 := mul_eq_zero_of_mul_compl_peirce hp hv1p hpa_l
  have hvq2 : v * q₂ = 0 := mul_eq_zero_of_mul_compl_peirce hp hv1p hq2_l
  have hav : a * v = 0 := mul_eq_zero_of_mul_peirce_compl hp hap h1pv
  have hq2u : q₂ * u = 0 := mul_eq_zero_of_mul_compl_peirce hp hq2_r hpu
  have hq4u : q₄ * u = 0 := mul_eq_zero_of_mul_compl_peirce hp hq41p hpu
  have hq3v : q₃ * v = 0 := mul_eq_zero_of_mul_peirce_compl hp hq3_r h1pv
  have hpq_dec : p - q = a - q₂ - q₃ - q₄ := sub_eq_peirceBlocks p q
  have hy_left : drazinInverse (p - q) = u * a - u * q₂ - v * q₃ - v * q₄ := by
    have hu_part : u * (a - q₂ - q₃ - q₄) = u * a - u * q₂ := by
      rw [mul_sub, mul_sub, mul_sub, huq3, huq4, sub_zero, sub_zero]
    have hv_part : v * (a - q₂ - q₃ - q₄) = -(v * q₃) - v * q₄ := by
      rw [mul_sub, mul_sub, mul_sub, hvq1_a, hvq2, sub_zero, zero_sub]
    rw [drazinInverse_eq_drazinInverse_sq_mul hpq, hd_sq, hpq_dec, add_mul, hu_part, hv_part]
    abel
  have hy_right : drazinInverse (p - q) = a * u - q₂ * v - q₃ * u - q₄ * v := by
    have hp_u : (a - q₂ - q₃ - q₄) * u = a * u - q₃ * u := by
      rw [sub_mul, sub_mul, sub_mul, hq2u, hq4u, sub_zero, sub_zero]
    have hp_v : (a - q₂ - q₃ - q₄) * v = -(q₂ * v) - q₄ * v := by
      rw [sub_mul, sub_mul, sub_mul, hav, hq3v, zero_sub, sub_zero]
    rw [drazinInverse_eq_mul_drazinInverse_sq hpq, hd_sq, hpq_dec, mul_add, hp_u, hp_v]
    abel
  have hy_eq : u * a - u * q₂ - v * q₃ - v * q₄ = a * u - q₂ * v - q₃ * u - q₄ * v :=
    hy_left.symm.trans hy_right
  have ha_12 : a * (1 - p) = 0 := by
    rw [← hap, mul_assoc, hp.mul_one_sub_self, mul_zero]
  have hp_v : p * v = 0 := by
    rw [← h1pv, ← mul_assoc, hp.mul_one_sub_self, zero_mul]
  have hp_q4 : p * q₄ = 0 := mul_peirceBlock22 hp q
  have hp_q3 : p * q₃ = 0 := mul_peirceBlock21 hp q
  have hu_1p : u * (1 - p) = 0 := drazinInverse_mul_one_sub_of_peirce hp hpa
  have h2_comm : u * q₂ = q₂ * v := by
    have h12 := congrArg (fun t : R ↦ p * t * (1 - p)) hy_eq
    have hlhs : p * (u * a - u * q₂ - v * q₃ - v * q₄) * (1 - p) = -(u * q₂) := by
      rw [mul_sub p _ (v * q₄), mul_sub p _ (v * q₃), mul_sub p (u * a) (u * q₂),
        sub_mul _ _ (1 - p), sub_mul _ _ (1 - p), sub_mul _ _ (1 - p),
        mul_assoc p (u * a) (1 - p), mul_assoc u a (1 - p), ha_12, mul_zero, mul_zero,
        ← mul_assoc p u q₂, hpu, mul_assoc u q₂ (1 - p), hq2_r,
        ← mul_assoc p v q₃, hp_v, zero_mul, zero_mul,
        ← mul_assoc p v q₄, hp_v, zero_mul, zero_mul]
      abel
    have hrhs : p * (a * u - q₂ * v - q₃ * u - q₄ * v) * (1 - p) = -(q₂ * v) := by
      rw [mul_sub p _ (q₄ * v), mul_sub p _ (q₃ * u), mul_sub p (a * u) (q₂ * v),
        sub_mul _ _ (1 - p), sub_mul _ _ (1 - p), sub_mul _ _ (1 - p),
        mul_assoc p (a * u) (1 - p), mul_assoc a u (1 - p), hu_1p, mul_zero, mul_zero,
        ← mul_assoc p q₂ v, hq2_l, mul_assoc q₂ v (1 - p), hv1p,
        ← mul_assoc p q₃ u, hp_q3, zero_mul, zero_mul,
        ← mul_assoc p q₄ v, hp_q4, zero_mul, zero_mul]
      abel
    rw [hlhs, hrhs] at h12
    exact neg_inj.mp h12
  have h1p_a : (1 - p) * a = 0 := by
    rw [← hpa_l, ← mul_assoc, hp.one_sub_mul_self, zero_mul]
  have h1p_u : (1 - p) * u = 0 := one_sub_mul_drazinInverse_of_peirce hp hpa
  have h1p_q2 : (1 - p) * q₂ = 0 := one_sub_mul_peirceBlock12 hp q
  have hq4_p : q₄ * p = 0 := peirceBlock22_mul hp q
  have hv_p : v * p = 0 := by
    rw [← hv1p, mul_assoc, hp.one_sub_mul_self, mul_zero]
  have h3_comm : q₃ * u = v * q₃ := by
    have h21 := congrArg (fun t : R ↦ (1 - p) * t * p) hy_eq
    have hlhs : (1 - p) * (u * a - u * q₂ - v * q₃ - v * q₄) * p = -(v * q₃) := by
      rw [mul_sub (1 - p) _ (v * q₄), mul_sub (1 - p) _ (v * q₃),
        mul_sub (1 - p) (u * a) (u * q₂), sub_mul _ _ p, sub_mul _ _ p, sub_mul _ _ p,
        ← mul_assoc (1 - p) u a, h1p_u, zero_mul, zero_mul,
        ← mul_assoc (1 - p) u q₂, h1p_u, zero_mul, zero_mul,
        ← mul_assoc (1 - p) v q₃, h1pv, mul_assoc v q₃ p, hq3_r,
        mul_assoc (1 - p) (v * q₄) p, mul_assoc v q₄ p, hq4_p, mul_zero, mul_zero]
      abel
    have hrhs : (1 - p) * (a * u - q₂ * v - q₃ * u - q₄ * v) * p = -(q₃ * u) := by
      rw [mul_sub (1 - p) _ (q₄ * v), mul_sub (1 - p) _ (q₃ * u),
        mul_sub (1 - p) (a * u) (q₂ * v), sub_mul _ _ p, sub_mul _ _ p, sub_mul _ _ p,
        ← mul_assoc (1 - p) a u, h1p_a, zero_mul, zero_mul,
        ← mul_assoc (1 - p) q₂ v, h1p_q2, zero_mul, zero_mul,
        ← mul_assoc (1 - p) q₃ u, hq3_l, mul_assoc q₃ u p, hup,
        mul_assoc (1 - p) (q₄ * v) p, mul_assoc q₄ v p, hv_p, mul_zero, mul_zero]
      abel
    rw [hlhs, hrhs] at h21
    exact (neg_inj.mp h21).symm
  have hprod : (p - q) * drazinInverse (p - q) = a * u + q₄ * v := by
    rw [drazinInverse_eq_mul_drazinInverse_sq hpq, ← mul_assoc, ← sq, hd_sq, hsq,
      add_mul, mul_add, mul_add, hav, hq4u, add_zero, zero_add]
  have hmul_self : (a * u + q₄ * v) * (p - q) = p - q := by
    rw [← hprod, IsGroupInvertible.mul_drazinInverse_mul hpq]
  have hmul_exp : (a * u + q₄ * v) * (p - q) = a - a * u * q₂ - q₄ * v * q₃ - q₄ := by
    have hau_dec : (a * u) * (a - q₂ - q₃ - q₄) = a - a * u * q₂ := by
      rw [mul_sub, mul_sub, mul_sub, IsGroupInvertible.mul_drazinInverse_mul ha_grp,
        mul_assoc a u q₃, huq3, mul_zero, mul_assoc a u q₄, huq4, mul_zero, sub_zero, sub_zero]
    have hqv_dec : (q₄ * v) * (a - q₂ - q₃ - q₄) = -(q₄ * v * q₃) - q₄ := by
      rw [mul_sub, mul_sub, mul_sub, mul_assoc q₄ v a, hvq1_a, mul_zero,
        mul_assoc q₄ v q₂, hvq2, mul_zero, sub_zero, zero_sub,
        IsGroupInvertible.mul_drazinInverse_mul hq4_grp]
    rw [hpq_dec, add_mul, hau_dec, hqv_dec]
    abel
  have h_sum_eq : a * u * q₂ + q₄ * v * q₃ = q₂ + q₃ := by
    have h0 : a - a * u * q₂ - q₄ * v * q₃ - q₄ = a - q₂ - q₃ - q₄ := by
      rw [← hmul_exp, hmul_self, hpq_dec]
    calc a * u * q₂ + q₄ * v * q₃
        = (a - q₄) - (a - a * u * q₂ - q₄ * v * q₃ - q₄) := by abel
      _ = (a - q₄) - (a - q₂ - q₃ - q₄) := by rw [h0]
      _ = q₂ + q₃ := by abel
  have hauq2 : a * u * q₂ = q₂ := by
    have hp0 := congrArg (p * ·) h_sum_eq
    have hp_auq2 : p * (a * u * q₂) = a * u * q₂ := by
      rw [← mul_assoc p (a * u) q₂, ← mul_assoc p a u, hpa_l]
    have hp_q4v : p * (q₄ * v * q₃) = 0 := by
      rw [← mul_assoc p (q₄ * v) q₃, ← mul_assoc p q₄ v, hp_q4, zero_mul, zero_mul]
    rw [mul_add, mul_add, hp_auq2, hp_q4v, hq2_l, hp_q3, add_zero, add_zero] at hp0
    exact hp0
  have hqvq3 : q₄ * v * q₃ = q₃ := by
    have hp0 := congrArg ((1 - p) * ·) h_sum_eq
    have h1p_au : (1 - p) * (a * u * q₂) = 0 := by
      rw [← mul_assoc (1 - p) (a * u) q₂, ← mul_assoc (1 - p) a u, h1p_a, zero_mul, zero_mul]
    have h1p_qvq3 : (1 - p) * (q₄ * v * q₃) = q₄ * v * q₃ := by
      rw [← mul_assoc (1 - p) (q₄ * v) q₃, ← mul_assoc (1 - p) q₄ v, h1pq4]
    rw [mul_add, mul_add, h1p_au, h1p_qvq3, one_sub_mul_peirceBlock12 hp q, hq3_l, zero_add,
      zero_add] at hp0
    exact hp0
  have h2_l : drazinSpectralIdempotent a * q₂ = 0 := by
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, hauq2, sub_self]
  have h3_l : drazinSpectralIdempotent q₄ * q₃ = 0 := by
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, hqvq3, sub_self]
  have h2_r : q₂ * drazinSpectralIdempotent q₄ = 0 := by
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, ← mul_assoc q₂ q₄ v,
      peirceBlock12_mul_peirceBlock22 hp hq, mul_assoc a q₂ v, ← h2_comm, ← mul_assoc a u q₂,
      hauq2, sub_self]
  have h3_r : q₃ * drazinSpectralIdempotent a = 0 := by
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, ← mul_assoc q₃ a u,
      ← peirceBlock22_mul_peirceBlock21 hp hq, mul_assoc q₄ q₃ u, h3_comm,
      ← mul_assoc q₄ v q₃, hqvq3, sub_self]
  exact ⟨ha_grp, hq4_grp, h2_comm, h2_r, h2_l, h3_comm, h3_l, h3_r⟩

/-- Explicit Peirce block formula for the group inverse $(p - q)^\#$ when $p - q$ is group
invertible. -/
theorem theorem2_1_i_drazinInverse {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hpq : IsGroupInvertible (p - q)) :
    drazinInverse (p - q) =
      drazinInverse (p - peirceBlock11 p q) * (p - peirceBlock11 p q) -
        drazinInverse (p - peirceBlock11 p q) * peirceBlock12 p q -
        drazinInverse (peirceBlock22 p q) * peirceBlock21 p q -
        drazinInverse (peirceBlock22 p q) * peirceBlock22 p q :=
  (theorem2_1_i_isDrazinInverseOf hp hq ((theorem2_1_i hp hq).mp hpq)).eq_drazinInverse.symm

/-- Characterization of group invertibility of $(1 - p) - q$ for idempotents $p, q \in R$ in terms
of the Peirce blocks of $q$ with respect to $p$. -/
theorem theorem2_1_ii {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    IsGroupInvertible ((1 - p) - q) ↔
      IsGroupInvertible (peirceBlock11 p q) ∧
        IsGroupInvertible ((1 - p) - peirceBlock22 p q) ∧
        drazinInverse ((1 - p) - peirceBlock22 p q) * peirceBlock21 p q =
          peirceBlock21 p q * drazinInverse (peirceBlock11 p q) ∧
        peirceBlock21 p q * drazinSpectralIdempotent (peirceBlock11 p q) = 0 ∧
        drazinSpectralIdempotent ((1 - p) - peirceBlock22 p q) * peirceBlock21 p q = 0 ∧
        peirceBlock12 p q * drazinInverse ((1 - p) - peirceBlock22 p q) =
          drazinInverse (peirceBlock11 p q) * peirceBlock12 p q ∧
        drazinSpectralIdempotent (peirceBlock11 p q) * peirceBlock12 p q = 0 ∧
        peirceBlock12 p q * drazinSpectralIdempotent ((1 - p) - peirceBlock22 p q) = 0 := by
  have heq : (1 - p) - q = -(p - (1 - q)) := by abel
  rw [heq, isGroupInvertible_neg_iff, theorem2_1_i hp hq.one_sub,
    peirceBlock11_one_sub hp q, sub_sub_cancel, peirceBlock12_one_sub hp q,
    peirceBlock21_one_sub hp q, peirceBlock22_one_sub hp q]
  simp only [mul_neg, neg_mul, neg_eq_zero, neg_inj]
  exact ⟨fun ⟨a, b, c, d, e, f, g, i⟩ ↦ ⟨a, b, f.symm, i, g, c.symm, e, d⟩,
    fun ⟨a, b, c, d, e, f, g, i⟩ ↦ ⟨a, b, f.symm, i, g, c.symm, e, d⟩⟩

/-- Explicit Peirce block formula for the group inverse $((1 - p) - q)^\#$ when $(1 - p) - q$ is
group invertible. -/
theorem theorem2_1_ii_drazinInverse {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hpbq : IsGroupInvertible ((1 - p) - q)) :
    drazinInverse ((1 - p) - q) =
      -(drazinInverse (peirceBlock11 p q) * peirceBlock11 p q) -
        drazinInverse (peirceBlock11 p q) * peirceBlock12 p q -
        drazinInverse ((1 - p) - peirceBlock22 p q) * peirceBlock21 p q +
        drazinInverse ((1 - p) - peirceBlock22 p q) * ((1 - p) - peirceBlock22 p q) := by
  have heq : (1 - p) - q = -(p - (1 - q)) := by abel
  have hneg : IsGroupInvertible (p - (1 - q)) := by
    rwa [heq, isGroupInvertible_neg_iff] at hpbq
  rw [heq, drazinInverse_neg, theorem2_1_i_drazinInverse hp hq.one_sub hneg,
    peirceBlock11_one_sub hp q, sub_sub_cancel, peirceBlock12_one_sub hp q,
    peirceBlock21_one_sub hp q, peirceBlock22_one_sub hp q]
  simp only [mul_neg]
  abel

/-- If $p - q$ and $(1 - p) - q$ are group invertible for idempotents $p, q \in R$, then the
commutator $p q - q p$ is group invertible with explicit anti-diagonal Peirce formula. -/
theorem theorem2_1_iii {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) (hpbq : IsGroupInvertible ((1 - p) - q)) :
    IsGroupInvertible (p * q - q * p) ∧
      drazinInverse (p * q - q * p) =
        -(drazinInverse (peirceBlock11 p q) * drazinInverse (p - peirceBlock11 p q) *
          peirceBlock12 p q) +
        peirceBlock21 p q * drazinInverse (peirceBlock11 p q) *
          drazinInverse (p - peirceBlock11 p q) := by
  set q₁ := peirceBlock11 p q
  set q₂ := peirceBlock12 p q
  set q₃ := peirceBlock21 p q
  set q₄ := peirceBlock22 p q
  rcases (theorem2_1_i hp hq).mp hpq with
    ⟨h1a, h4, _, _, h2_a, _, _, h3_a⟩
  rcases (theorem2_1_ii hp hq).mp hpbq with
    ⟨h1, h4a, _, h3_1, _, _, h2_1, _⟩
  have hc1 : Commute (p - q₁) q₁ := (commute_peirceBlock11_sub hp q).symm
  have hc4 : Commute ((1 - p) - q₄) q₄ := (commute_peirceBlock22_one_sub_sub hp q).symm
  have h23_eq : q₂ * q₃ = (p - q₁) * q₁ := peirceBlock12_mul_peirceBlock21_eq_sub_mul hp hq
  have h32_eq : q₃ * q₂ = ((1 - p) - q₄) * q₄ := peirceBlock21_mul_peirceBlock12_eq_sub_mul hp hq
  rcases lemma2_1_commute h1a h1 hc1 with ⟨h23_grp, h23_inv1, h23_inv2, ha_q1, hq1_a⟩
  have h32_grp : IsGroupInvertible (q₃ * q₂) := by
    rw [h32_eq]; exact (lemma2_1_commute h4a h4 hc4).1
  have hq23_grp : IsGroupInvertible (q₂ * q₃) := by rwa [h23_eq]
  have h_inv_23 : drazinInverse (q₂ * q₃) = drazinInverse q₁ * drazinInverse (p - q₁) := by
    rw [h23_eq, h23_inv1]
  have h_inv_23' : drazinInverse (q₂ * q₃) = drazinInverse (p - q₁) * drazinInverse q₁ := by
    rw [h23_eq, h23_inv2]
  have ha_q2 : (p - q₁) * drazinInverse (p - q₁) * q₂ = q₂ := by
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, sub_eq_zero] at h2_a
    exact h2_a.symm
  have h1_q2 : q₁ * drazinInverse q₁ * q₂ = q₂ := by
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, sub_eq_zero] at h2_1
    exact h2_1.symm
  have hq3_a : q₃ * ((p - q₁) * drazinInverse (p - q₁)) = q₃ := by
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, sub_eq_zero] at h3_a
    exact h3_a.symm
  have hq3_1 : q₃ * (q₁ * drazinInverse q₁) = q₃ := by
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, sub_eq_zero] at h3_1
    exact h3_1.symm
  have h23_spec_q2 : drazinSpectralIdempotent (q₂ * q₃) * q₂ = 0 := by
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, sub_eq_zero]
    calc q₂ = (p - q₁) * drazinInverse (p - q₁) * (q₁ * drazinInverse q₁ * q₂) := by
          rw [h1_q2, ha_q2]
      _ = (p - q₁) * (drazinInverse (p - q₁) * q₁) * drazinInverse q₁ * q₂ := by
          simp only [mul_assoc]
      _ = (p - q₁) * (q₁ * drazinInverse (p - q₁)) * drazinInverse q₁ * q₂ := by
          rw [ha_q1.eq]
      _ = q₂ * q₃ * drazinInverse (q₂ * q₃) * q₂ := by
          rw [h_inv_23', h23_eq]; simp only [mul_assoc]
  have hq3_spec_23 : q₃ * drazinSpectralIdempotent (q₂ * q₃) = 0 := by
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, sub_eq_zero]
    calc q₃ = (q₃ * (q₁ * drazinInverse q₁)) * ((p - q₁) * drazinInverse (p - q₁)) := by
          rw [hq3_1, hq3_a]
      _ = q₃ * q₁ * (drazinInverse q₁ * (p - q₁)) * drazinInverse (p - q₁) := by
          simp only [mul_assoc]
      _ = q₃ * q₁ * ((p - q₁) * drazinInverse q₁) * drazinInverse (p - q₁) := by
          rw [hq1_a.eq]
      _ = q₃ * (q₂ * q₃ * drazinInverse (q₂ * q₃)) := by
          rw [h_inv_23, h23_eq, hc1.eq]; simp only [mul_assoc]
  have ha_peirce : p * q₂ * (1 - p) = q₂ := mul_peirceBlock12_mul_one_sub hp q
  have hb_peirce : (1 - p) * (-q₃) * p = -q₃ := by
    rw [mul_neg, neg_mul, one_sub_mul_peirceBlock21_mul hp q]
  have hcomm_eq : p * q - q * p = q₂ + (-q₃) := by
    rw [commutator_peirce_eq p q, sub_eq_add_neg]
  have hgrp : IsGroupInvertible (p * q - q * p) := by
    rw [hcomm_eq, lemma2_2_iff hp ha_peirce hb_peirce]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rwa [mul_neg, isGroupInvertible_neg_iff]
    · rwa [neg_mul, isGroupInvertible_neg_iff]
    · rwa [mul_neg, drazinSpectralIdempotent_neg]
    · rw [mul_neg, drazinSpectralIdempotent_neg, neg_mul, neg_eq_zero]
      exact hq3_spec_23
  refine ⟨hgrp, ?_⟩
  have hgrp' : IsGroupInvertible (q₂ + (-q₃)) := hcomm_eq ▸ hgrp
  rw [hcomm_eq, lemma2_2_drazinInverse_left hp ha_peirce hb_peirce hgrp', mul_neg, neg_mul,
    drazinInverse_neg, mul_neg, neg_neg, neg_mul, h_inv_23, ← mul_assoc q₃]

end Theorem2_1

section Corollary2_1

variable {R : Type*} [Ring R]

/-- Spectral-idempotent decomposition $(p - q)^\pi = p (p - q_1)^\pi + (1 - p) q_4^\pi$ when
$p - q$ is group invertible. -/
theorem corollary2_1_i {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    drazinSpectralIdempotent (p - q) =
      p * drazinSpectralIdempotent (p - peirceBlock11 p q) +
        (1 - p) * drazinSpectralIdempotent (peirceBlock22 p q) := by
  rcases (theorem2_1_i hp hq).mp hpq with ⟨h1, h4, _⟩
  rw [← drazinSpectralIdempotent_sq_eq hpq, peirce_sub_sq_eq hp hq]
  exact drazinSpectralIdempotent_peirce_diag_add hp (mul_peirceBlock11_sub_self_mul hp q)
    (one_sub_mul_peirceBlock22_mul_one_sub hp q) h1.isDrazinInvertible h4.isDrazinInvertible

/-- Alternate form $(p - q)^\pi = (p - q_1)^\pi + q_4^\pi - 1$ of the spectral-idempotent
decomposition when $p - q$ is group invertible. -/
theorem corollary2_1_i_eq_sub_one {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    drazinSpectralIdempotent (p - q) =
      drazinSpectralIdempotent (p - peirceBlock11 p q) +
        drazinSpectralIdempotent (peirceBlock22 p q) - 1 := by
  rcases (theorem2_1_i hp hq).mp hpq with ⟨h1, h4, _⟩
  rw [← drazinSpectralIdempotent_sq_eq hpq, peirce_sub_sq_eq hp hq]
  exact drazinSpectralIdempotent_peirce_diag_add_eq_sub_one hp
    (mul_peirceBlock11_sub_self_mul hp q) (one_sub_mul_peirceBlock22_mul_one_sub hp q)
    h1.isDrazinInvertible h4.isDrazinInvertible

/-- Spectral-idempotent decomposition $((1 - p) - q)^\pi = p q_1^\pi + (1 - p) ((1 - p) - q_4)^\pi$
when $(1 - p) - q$ is group invertible. -/
theorem corollary2_1_ii {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpbq : IsGroupInvertible ((1 - p) - q)) :
    drazinSpectralIdempotent ((1 - p) - q) =
      p * drazinSpectralIdempotent (peirceBlock11 p q) +
        (1 - p) * drazinSpectralIdempotent ((1 - p) - peirceBlock22 p q) := by
  have heq : (1 - p) - q = -(p - (1 - q)) := by abel
  have hneg : IsGroupInvertible (p - (1 - q)) := by
    rwa [heq, isGroupInvertible_neg_iff] at hpbq
  rw [heq, drazinSpectralIdempotent_neg, corollary2_1_i hp hq.one_sub hneg,
    peirceBlock11_one_sub hp q, sub_sub_cancel, peirceBlock22_one_sub hp q]

/-- Spectral-idempotent decomposition
$(p q - q p)^\pi = p (q_1^2 - q_1)^\pi + (1 - p) (q_4 - q_4^2)^\pi$ when both $p - q$ and
$(1 - p) - q$ are group invertible. -/
theorem corollary2_1_iii {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) (hpbq : IsGroupInvertible ((1 - p) - q)) :
    drazinSpectralIdempotent (p * q - q * p) =
      p * drazinSpectralIdempotent (peirceBlock11 p q ^ 2 - peirceBlock11 p q) +
        (1 - p) * drazinSpectralIdempotent (peirceBlock22 p q - peirceBlock22 p q ^ 2) := by
  set q₁ := peirceBlock11 p q
  set q₂ := peirceBlock12 p q
  set q₃ := peirceBlock21 p q
  set q₄ := peirceBlock22 p q
  have hcomm_grp : IsGroupInvertible (p * q - q * p) := (theorem2_1_iii hp hq hpq hpbq).1
  rcases (theorem2_1_i hp hq).mp hpq with ⟨h1a, h4, _⟩
  rcases (theorem2_1_ii hp hq).mp hpbq with ⟨h1, h4a, _⟩
  have hq2q2 : q₂ * q₂ = 0 :=
    mul_eq_zero_of_mul_compl_peirce hp (peirceBlock12_mul_one_sub hp q) (mul_peirceBlock12 hp q)
  have hq3q3 : q₃ * q₃ = 0 :=
    mul_eq_zero_of_mul_peirce_compl hp (peirceBlock21_mul hp q) (one_sub_mul_peirceBlock21 hp q)
  have hsq : (p * q - q * p) ^ 2 = (q₁ ^ 2 - q₁) + (-(q₄ - q₄ ^ 2)) := by
    have h23 : q₂ * q₃ = q₁ - q₁ ^ 2 := by
      rw [peirceBlock12_mul_peirceBlock21 hp hq, mul_sub, mul_one, sq]
    have h32 : q₃ * q₂ = q₄ - q₄ ^ 2 := by
      rw [peirceBlock21_mul_peirceBlock12 hp hq, mul_sub, mul_one, sq]
    rw [commutator_peirce_eq p q, sq, sub_mul, mul_sub, mul_sub, hq2q2, hq3q3, h23, h32]
    abel
  have h1_neg : IsGroupInvertible (q₁ ^ 2 - q₁) := by
    have hc1 : Commute (p - q₁) q₁ := (commute_peirceBlock11_sub hp q).symm
    have h23_grp : IsGroupInvertible (q₂ * q₃) := by
      rw [peirceBlock12_mul_peirceBlock21_eq_sub_mul hp hq]
      exact (lemma2_1_commute h1a h1 hc1).1
    have h_eq : q₁ ^ 2 - q₁ = -(q₂ * q₃) := by
      rw [peirceBlock12_mul_peirceBlock21 hp hq, mul_sub, mul_one, sq]; abel
    rwa [h_eq, isGroupInvertible_neg_iff]
  have h4_neg : IsGroupInvertible (-(q₄ - q₄ ^ 2)) := by
    have hc4 : Commute ((1 - p) - q₄) q₄ := (commute_peirceBlock22_one_sub_sub hp q).symm
    have h32_grp : IsGroupInvertible (q₃ * q₂) := by
      rw [peirceBlock21_mul_peirceBlock12_eq_sub_mul hp hq]
      exact (lemma2_1_commute h4a h4 hc4).1
    have h_eq : q₄ - q₄ ^ 2 = q₃ * q₂ := by
      rw [peirceBlock21_mul_peirceBlock12 hp hq, mul_sub, mul_one, sq]
    rwa [isGroupInvertible_neg_iff, h_eq]
  have hp_q1 : p * (q₁ ^ 2 - q₁) * p = q₁ ^ 2 - q₁ := by
    have hqp1 : q₁ * p = q₁ := peirceBlock11_mul hp q
    have hpq1 : p * q₁ = q₁ := mul_peirceBlock11 hp q
    rw [mul_sub p (q₁ ^ 2) q₁, sub_mul _ _ p, sq, ← mul_assoc p q₁ q₁, hpq1, mul_assoc q₁ q₁ p,
      hqp1, ← sq]
  have hp_q4 : (1 - p) * (-(q₄ - q₄ ^ 2)) * (1 - p) = -(q₄ - q₄ ^ 2) := by
    rw [mul_neg, neg_mul, mul_sub (1 - p) q₄ (q₄ ^ 2), sub_mul _ _ (1 - p),
      one_sub_mul_peirceBlock22_mul_one_sub hp, sq, ← mul_assoc (1 - p) q₄ q₄,
      one_sub_mul_peirceBlock22 hp, mul_assoc q₄ q₄ (1 - p), peirceBlock22_mul_one_sub hp, ← sq]
  rw [← drazinSpectralIdempotent_sq_eq hcomm_grp, hsq,
    drazinSpectralIdempotent_peirce_diag_add hp hp_q1 hp_q4 h1_neg.isDrazinInvertible
      h4_neg.isDrazinInvertible, drazinSpectralIdempotent_neg]

end Corollary2_1

section ConcreteMatrices

private def mat2 (a b c d : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

private lemma mat2_one : (1 : Matrix (Fin 2) (Fin 2) ℚ) = mat2 1 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma mat2_zero : (0 : Matrix (Fin 2) (Fin 2) ℚ) = mat2 0 0 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma mat2_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℚ) :
    mat2 a₁ b₁ c₁ d₁ - mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma mat2_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℚ) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_sq (a b c d : ℚ) :
    mat2 a b c d ^ 2 =
      mat2 (a * a + b * c) (a * b + b * d) (c * a + d * c) (c * b + d * d) := by
  rw [sq, mat2_mul]

private lemma mat2_ne_zero_of_21 {a b c d : ℚ} (hc : c ≠ 0) : mat2 a b c d ≠ 0 := by
  intro h
  have h10 := congrFun (congrFun h 1) 0
  simp only [mat2, Matrix.of_apply, Matrix.zero_apply] at h10
  exact hc h10

end ConcreteMatrices

section Theorem2_2

variable {R : Type*} [Ring R]

/-- If an idempotent $p \in R$ commutes with the $(1, 2)$ Peirce block $q_2 = p q (1 - p)$, then
$q_2 = 0$. -/
theorem commute_peirceBlock12_eq_zero {p q : R} (hp : IsIdempotentElem p)
    (hc : Commute p (peirceBlock12 p q)) : peirceBlock12 p q = 0 := by
  rw [← mul_peirceBlock12 hp q, hc.eq, peirceBlock12_mul hp q]

/-- If an idempotent $p \in R$ commutes with the $(2, 1)$ Peirce block $q_3 = (1 - p) q p$, then
$q_3 = 0$. -/
theorem commute_peirceBlock21_eq_zero {p q : R} (hp : IsIdempotentElem p)
    (hc : Commute p (peirceBlock21 p q)) : peirceBlock21 p q = 0 := by
  rw [← peirceBlock21_mul hp q, ← hc.eq, mul_peirceBlock21 hp q]

/-- Unconditional Peirce characterization of group invertibility of $p q$ (no commutation
hypotheses on $q_1, q_2$ or idempotency of $q$ are needed). -/
theorem theorem2_2_i {p q : R} (hp : IsIdempotentElem p) :
    IsGroupInvertible (p * q) ↔
      IsGroupInvertible (p * peirceBlock11 p q) ∧
        drazinSpectralIdempotent (p * peirceBlock11 p q) * (p * peirceBlock12 p q) = 0 := by
  have heq : p * q = p * peirceBlock11 p q + p * peirceBlock12 p q := by
    rw [mul_peirceBlock11 hp, mul_peirceBlock12 hp, mul_peirce_eq p q]
  have ha : p * (p * peirceBlock11 p q) * p = p * peirceBlock11 p q := by
    rw [mul_peirceBlock11 hp, mul_peirceBlock11_mul hp]
  have hb : p * (p * peirceBlock12 p q) * (1 - p) = p * peirceBlock12 p q := by
    rw [mul_peirceBlock12 hp, mul_peirceBlock12_mul_one_sub hp]
  rw [heq]
  exact peirce_diag_isGroupInvertible_of_upper hp ha hb

/-- Unconditional Peirce characterization of group invertibility of $p (1 - q)$ (no commutation
hypotheses on $q_3, q_4$ or idempotency of $q$ are needed). -/
theorem theorem2_2_iii {p q : R} (hp : IsIdempotentElem p) :
    IsGroupInvertible (p * (1 - q)) ↔
      IsGroupInvertible (p - p * peirceBlock11 p q) ∧
        drazinSpectralIdempotent (p - p * peirceBlock11 p q) * (p * peirceBlock12 p q) = 0 := by
  have heq : p * (1 - q) = (p - p * peirceBlock11 p q) + (-(p * peirceBlock12 p q)) := by
    rw [mul_peirceBlock11 hp, mul_peirceBlock12 hp, mul_one_sub_peirce_eq hp q, sub_eq_add_neg]
  have ha : p * (p - p * peirceBlock11 p q) * p = p - p * peirceBlock11 p q := by
    rw [mul_peirceBlock11 hp, mul_peirceBlock11_sub_self_mul hp]
  have hb : p * (-(p * peirceBlock12 p q)) * (1 - p) = -(p * peirceBlock12 p q) := by
    rw [mul_neg, neg_mul, mul_peirceBlock12 hp, mul_peirceBlock12_mul_one_sub hp]
  rw [heq, peirce_diag_isGroupInvertible_of_upper hp ha hb, mul_neg, neg_eq_zero]

/-- Repaired Peirce characterization of group invertibility of $(1 - p) q$ using the
$(1 - p)$-corner block $q_4$ and off-diagonal block $q_3$. -/
theorem theorem2_2_ii_repaired {p q : R} (hp : IsIdempotentElem p) :
    IsGroupInvertible ((1 - p) * q) ↔
      IsGroupInvertible (peirceBlock22 p q) ∧
        drazinSpectralIdempotent (peirceBlock22 p q) * peirceBlock21 p q = 0 := by
  have heq : (1 - p) * q = peirceBlock22 p q + peirceBlock21 p q := by
    rw [one_sub_mul_peirce_eq p q, add_comm]
  have ha : (1 - p) * peirceBlock22 p q * (1 - p) = peirceBlock22 p q :=
    one_sub_mul_peirceBlock22_mul_one_sub hp q
  have hb : (1 - p) * peirceBlock21 p q * (1 - (1 - p)) = peirceBlock21 p q := by
    rw [sub_sub_cancel, one_sub_mul_peirceBlock21_mul hp]
  rw [heq]
  exact peirce_diag_isGroupInvertible_of_upper hp.one_sub ha hb

/-- Repaired Peirce characterization of group invertibility of $(1 - p)(1 - q)$ using the
$(1 - p)$-corner block $(1 - p) - q_4$ and off-diagonal block $q_3$. -/
theorem theorem2_2_iv_repaired {p q : R} (hp : IsIdempotentElem p) :
    IsGroupInvertible ((1 - p) * (1 - q)) ↔
      IsGroupInvertible ((1 - p) - peirceBlock22 p q) ∧
        drazinSpectralIdempotent ((1 - p) - peirceBlock22 p q) * peirceBlock21 p q = 0 := by
  have heq : (1 - p) * (1 - q) = ((1 - p) - peirceBlock22 p q) + (-peirceBlock21 p q) := by
    rw [one_sub_mul_one_sub_peirce_eq hp q, sub_eq_add_neg]
  have ha : (1 - p) * ((1 - p) - peirceBlock22 p q) * (1 - p) =
      (1 - p) - peirceBlock22 p q := by
    rw [mul_sub (1 - p) (1 - p), sub_mul _ _ (1 - p), hp.one_sub.eq, hp.one_sub.eq,
      one_sub_mul_peirceBlock22_mul_one_sub hp]
  have hb : (1 - p) * (-peirceBlock21 p q) * (1 - (1 - p)) = -peirceBlock21 p q := by
    rw [sub_sub_cancel, mul_neg, neg_mul, one_sub_mul_peirceBlock21_mul hp]
  rw [heq, peirce_diag_isGroupInvertible_of_upper hp.one_sub ha hb, mul_neg, neg_eq_zero]

/-- Explicit $2 \times 2$ rational counterexample refuting the literal formulation of the
$(1 - p) q$ characterization, even when $p$ commutes with both $q_1$ and $q_2$. -/
theorem counterexample_theorem2_2_ii :
    ∃ p q : Matrix (Fin 2) (Fin 2) ℚ,
      IsIdempotentElem p ∧ IsIdempotentElem q ∧
        Commute p (peirceBlock11 p q) ∧ Commute p (peirceBlock12 p q) ∧
        ¬ (IsGroupInvertible ((1 - p) * q) ↔
          IsGroupInvertible (p * peirceBlock22 p q) ∧
            drazinSpectralIdempotent (p * peirceBlock22 p q) * (p * peirceBlock21 p q) = 0) := by
  let p : Matrix (Fin 2) (Fin 2) ℚ := mat2 1 0 0 0
  let q : Matrix (Fin 2) (Fin 2) ℚ := mat2 1 0 1 0
  have hp : IsIdempotentElem p := by
    rw [IsIdempotentElem]; dsimp only [p]; rw [mat2_mul]; norm_num
  have hq : IsIdempotentElem q := by
    rw [IsIdempotentElem]; dsimp only [q]; rw [mat2_mul]; norm_num
  have hq1 : peirceBlock11 p q = p := by
    rw [peirceBlock11_def]; dsimp only [p, q]; rw [mat2_mul, mat2_mul]; norm_num
  have hq2 : peirceBlock12 p q = 0 := by
    rw [peirceBlock12_def]; dsimp only [p, q]
    rw [mat2_one, mat2_sub, mat2_mul, mat2_mul, mat2_zero]; norm_num
  have h1pq : (1 - p) * q = mat2 0 0 1 0 := by
    dsimp only [p, q]; rw [mat2_one, mat2_sub, mat2_mul]; norm_num
  have h1pq_sq : ((1 - p) * q) ^ 2 = 0 := by
    rw [h1pq, mat2_sq, mat2_zero]; norm_num
  have h1pq_ne : (1 - p) * q ≠ 0 := by
    rw [h1pq]; exact mat2_ne_zero_of_21 one_ne_zero
  refine ⟨p, q, hp, hq, by rw [hq1], by rw [hq2]; exact Commute.zero_right p, fun hiff ↦ ?_⟩
  have hrhs : IsGroupInvertible (p * peirceBlock22 p q) ∧
      drazinSpectralIdempotent (p * peirceBlock22 p q) * (p * peirceBlock21 p q) = 0 := by
    rw [mul_peirceBlock22 hp q, mul_peirceBlock21 hp q, mul_zero]
    exact ⟨isGroupInvertible_zero, rfl⟩
  exact not_isGroupInvertible_of_sq_eq_zero_of_ne_zero h1pq_sq h1pq_ne (hiff.mpr hrhs)

/-- Under the additional hypothesis $p q_3 = q_3 p$, the $(2, 1)$ block $q_3$ vanishes,
$(1 - p)(1 - q)$ becomes idempotent (hence trivially group invertible), and the literal right-hand
side holds identically. -/
theorem theorem2_2_iv_collapse {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hc3 : Commute p (peirceBlock21 p q)) :
    peirceBlock21 p q = 0 ∧
      IsIdempotentElem ((1 - p) * (1 - q)) ∧
      IsGroupInvertible ((1 - p) * (1 - q)) ∧
      (IsGroupInvertible (p - p * peirceBlock22 p q) ∧
        drazinSpectralIdempotent (p - p * peirceBlock22 p q) *
          (p * peirceBlock21 p q) = 0) := by
  have hq3 : peirceBlock21 p q = 0 := commute_peirceBlock21_eq_zero hp hc3
  have hq4_idem : IsIdempotentElem (peirceBlock22 p q) := by
    have hsum := peirceBlock21_mul_add_sq hp hq
    rw [hq3, zero_mul, zero_add, sq] at hsum
    exact hsum
  have hprod_eq : (1 - p) * (1 - q) = (1 - p) - peirceBlock22 p q := by
    rw [one_sub_mul_one_sub_peirce_eq hp q, hq3, sub_zero]
  have hidem : IsIdempotentElem ((1 - p) * (1 - q)) := by
    rw [hprod_eq, IsIdempotentElem, mul_sub ((1 - p) - peirceBlock22 p q) (1 - p),
      sub_mul (1 - p) (peirceBlock22 p q) (1 - p),
      sub_mul (1 - p) (peirceBlock22 p q) (peirceBlock22 p q), hp.one_sub.eq,
      one_sub_mul_peirceBlock22 hp q, peirceBlock22_mul_one_sub hp q, hq4_idem.eq]
    abel
  refine ⟨hq3, hidem, hidem.isGroupInvertible, ?_⟩
  rw [mul_peirceBlock22 hp q, sub_zero, mul_peirceBlock21 hp q, mul_zero]
  exact ⟨hp.isGroupInvertible, rfl⟩

/-- Explicit $2 \times 2$ rational counterexample showing that once the collapsing commutation
hypothesis on $q_3$ is dropped (keeping $p q_4 = q_4 p$, which holds unconditionally), the literal
$(1 - p)(1 - q)$ equivalence fails. -/
theorem counterexample_theorem2_2_iv :
    ∃ p q : Matrix (Fin 2) (Fin 2) ℚ,
      IsIdempotentElem p ∧ IsIdempotentElem q ∧
        Commute p (peirceBlock22 p q) ∧
        ¬ (IsGroupInvertible ((1 - p) * (1 - q)) ↔
          IsGroupInvertible (p - p * peirceBlock22 p q) ∧
            drazinSpectralIdempotent (p - p * peirceBlock22 p q) *
              (p * peirceBlock21 p q) = 0) := by
  let p : Matrix (Fin 2) (Fin 2) ℚ := mat2 1 0 0 0
  let q : Matrix (Fin 2) (Fin 2) ℚ := mat2 0 0 1 1
  have hp : IsIdempotentElem p := by
    rw [IsIdempotentElem]; dsimp only [p]; rw [mat2_mul]; norm_num
  have hq : IsIdempotentElem q := by
    rw [IsIdempotentElem]; dsimp only [q]; rw [mat2_mul]; norm_num
  have hc4 : Commute p (peirceBlock22 p q) := by
    rw [Commute, SemiconjBy, mul_peirceBlock22 hp q, peirceBlock22_mul hp q]
  have hprod : (1 - p) * (1 - q) = mat2 0 0 (-1) 0 := by
    dsimp only [p, q]; rw [mat2_one, mat2_sub, mat2_sub, mat2_mul]; norm_num
  have hprod_sq : ((1 - p) * (1 - q)) ^ 2 = 0 := by
    rw [hprod, mat2_sq, mat2_zero]; norm_num
  have hprod_ne : (1 - p) * (1 - q) ≠ 0 := by
    rw [hprod]; exact mat2_ne_zero_of_21 (neg_ne_zero.mpr one_ne_zero)
  refine ⟨p, q, hp, hq, hc4, fun hiff ↦ ?_⟩
  have hrhs : IsGroupInvertible (p - p * peirceBlock22 p q) ∧
      drazinSpectralIdempotent (p - p * peirceBlock22 p q) * (p * peirceBlock21 p q) = 0 := by
    rw [mul_peirceBlock22 hp q, sub_zero, mul_peirceBlock21 hp q, mul_zero]
    exact ⟨hp.isGroupInvertible, rfl⟩
  exact not_isGroupInvertible_of_sq_eq_zero_of_ne_zero hprod_sq hprod_ne (hiff.mpr hrhs)

end Theorem2_2

section TheoremL488AndRemarkL497

variable {R : Type*} [Ring R]

/-- Under the hypothesis that an idempotent $p \in R$ commutes with $q_2$ and $q_3$, both
off-diagonal blocks vanish and the commutator $p q - q p = 0$ collapses to zero. -/
theorem theoremL488_collapse {p q : R} (hp : IsIdempotentElem p)
    (hc2 : Commute p (peirceBlock12 p q)) (hc3 : Commute p (peirceBlock21 p q)) :
    peirceBlock12 p q = 0 ∧ peirceBlock21 p q = 0 ∧ p * q - q * p = 0 ∧
      IsGroupInvertible (p * q - q * p) := by
  have hq2 : peirceBlock12 p q = 0 := commute_peirceBlock12_eq_zero hp hc2
  have hq3 : peirceBlock21 p q = 0 := commute_peirceBlock21_eq_zero hp hc3
  have hcomm : p * q - q * p = 0 := by
    rw [commutator_peirce_eq p q, hq2, hq3, sub_zero]
  exact ⟨hq2, hq3, hcomm, hcomm ▸ isGroupInvertible_zero⟩

/-- Repaired group-invertibility characterization of the commutator $p q - q p$ for idempotents
$p, q \in R$, replacing the misprinted $p$-corner terms by $(1 - p) q_4 (1 - q_4) (1 - p)$ and
$q_3$ on the right of the spectral idempotent. -/
theorem theoremL488_repaired {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    IsGroupInvertible (p * q - q * p) ↔
      IsGroupInvertible (p * peirceBlock11 p q * (1 - peirceBlock11 p q) * p) ∧
        IsGroupInvertible
          ((1 - p) * peirceBlock22 p q * (1 - peirceBlock22 p q) * (1 - p)) ∧
        drazinSpectralIdempotent (p * peirceBlock11 p q * (1 - peirceBlock11 p q) * p) *
          (p * peirceBlock12 p q) = 0 ∧
        drazinSpectralIdempotent
          ((1 - p) * peirceBlock22 p q * (1 - peirceBlock22 p q) * (1 - p)) *
          peirceBlock21 p q = 0 := by
  set q₁ := peirceBlock11 p q
  set q₂ := peirceBlock12 p q
  set q₃ := peirceBlock21 p q
  set q₄ := peirceBlock22 p q
  have h1_eq : p * q₁ * (1 - q₁) * p = q₂ * q₃ := by
    rw [mul_peirceBlock11 hp, mul_sub (peirceBlock11 p q) 1 q₁, mul_one, sub_mul _ _ p,
      peirceBlock11_mul hp, mul_assoc q₁ q₁ p, peirceBlock11_mul hp,
      peirceBlock12_mul_peirceBlock21 hp hq, mul_sub, mul_one]
  have h4_eq : (1 - p) * q₄ * (1 - q₄) * (1 - p) = q₃ * q₂ := by
    rw [one_sub_mul_peirceBlock22 hp, mul_sub (peirceBlock22 p q) 1 q₄, mul_one,
      sub_mul _ _ (1 - p), peirceBlock22_mul_one_sub hp, mul_assoc q₄ q₄ (1 - p),
      peirceBlock22_mul_one_sub hp, peirceBlock21_mul_peirceBlock12 hp hq, mul_sub, mul_one]
  have h2_eq : p * q₂ = q₂ := mul_peirceBlock12 hp q
  have ha_peirce : p * q₂ * (1 - p) = q₂ := mul_peirceBlock12_mul_one_sub hp q
  have hb_peirce : (1 - p) * (-q₃) * p = -q₃ := by
    rw [mul_neg, neg_mul, one_sub_mul_peirceBlock21_mul hp q]
  rw [commutator_peirce_eq p q, sub_eq_add_neg, lemma2_2_iff hp ha_peirce hb_peirce,
    h1_eq, h4_eq, h2_eq, mul_neg, neg_mul, isGroupInvertible_neg_iff, isGroupInvertible_neg_iff,
    drazinSpectralIdempotent_neg, neg_mul, neg_eq_zero]
  refine ⟨fun ⟨h23, h32, h_l, h_r⟩ ↦ ⟨h23, h32, h_l, ?_⟩,
    fun ⟨h23, h32, h_l, h_r⟩ ↦ ⟨h23, h32, h_l, ?_⟩⟩
  · rwa [← mul_drazinSpectralIdempotent_mul_eq h23 h32]
  · rwa [mul_drazinSpectralIdempotent_mul_eq h23 h32]

/-- Explicit $2 \times 2$ rational counterexample refuting the literal commutator theorem when
the collapsing commutation hypotheses on $q_2$ and $q_3$ are dropped (with $p q_1 = q_1 p$). -/
theorem counterexample_theoremL488 :
    ∃ p q : Matrix (Fin 2) (Fin 2) ℚ,
      IsIdempotentElem p ∧ IsIdempotentElem q ∧ Commute p (peirceBlock11 p q) ∧
        ¬ (IsGroupInvertible (p * q - q * p) ↔
          IsGroupInvertible (p * peirceBlock11 p q * (1 - peirceBlock11 p q) * p) ∧
            IsGroupInvertible (p * peirceBlock22 p q * (1 - peirceBlock22 p q) * p) ∧
            drazinSpectralIdempotent (p * peirceBlock11 p q * (1 - peirceBlock11 p q) * p) *
              (p * peirceBlock12 p q) = 0 ∧
            p * peirceBlock21 p q *
              drazinSpectralIdempotent (p * peirceBlock22 p q * (1 - peirceBlock22 p q) * p) =
              0) := by
  let p : Matrix (Fin 2) (Fin 2) ℚ := mat2 1 0 0 0
  let q : Matrix (Fin 2) (Fin 2) ℚ := mat2 0 0 1 1
  have hp : IsIdempotentElem p := by
    rw [IsIdempotentElem]; dsimp only [p]; rw [mat2_mul]; norm_num
  have hq : IsIdempotentElem q := by
    rw [IsIdempotentElem]; dsimp only [q]; rw [mat2_mul]; norm_num
  have hq1 : peirceBlock11 p q = 0 := by
    rw [peirceBlock11_def]; dsimp only [p, q]; rw [mat2_mul, mat2_mul, mat2_zero]; norm_num
  have hcomm_eq : p * q - q * p = mat2 0 0 (-1) 0 := by
    dsimp only [p, q]; rw [mat2_mul, mat2_mul, mat2_sub]; norm_num
  have hcomm_sq : (p * q - q * p) ^ 2 = 0 := by
    rw [hcomm_eq, mat2_sq, mat2_zero]; norm_num
  have hcomm_ne : p * q - q * p ≠ 0 := by
    rw [hcomm_eq]; exact mat2_ne_zero_of_21 (neg_ne_zero.mpr one_ne_zero)
  refine ⟨p, q, hp, hq, by rw [hq1]; exact Commute.zero_right p, fun hiff ↦ ?_⟩
  have hrhs : IsGroupInvertible (p * peirceBlock11 p q * (1 - peirceBlock11 p q) * p) ∧
      IsGroupInvertible (p * peirceBlock22 p q * (1 - peirceBlock22 p q) * p) ∧
      drazinSpectralIdempotent (p * peirceBlock11 p q * (1 - peirceBlock11 p q) * p) *
        (p * peirceBlock12 p q) = 0 ∧
      p * peirceBlock21 p q *
        drazinSpectralIdempotent (p * peirceBlock22 p q * (1 - peirceBlock22 p q) * p) = 0 := by
    have hq2 : peirceBlock12 p q = 0 := by
      rw [peirceBlock12_def]; dsimp only [p, q]
      rw [mat2_one, mat2_sub, mat2_mul, mat2_mul, mat2_zero]; norm_num
    rw [hq1, hq2, mul_peirceBlock22 hp q, mul_peirceBlock21 hp q]
    simp only [mul_zero, zero_mul, isGroupInvertible_zero, and_self]
  exact not_isGroupInvertible_of_sq_eq_zero_of_ne_zero hcomm_sq hcomm_ne (hiff.mpr hrhs)

private lemma peirceBlock21_mul_drazinSpectralIdempotent_corner {p : R}
    (hp : IsIdempotentElem p) (q : R) :
    peirceBlock21 p q *
        drazinSpectralIdempotent ((1 - p) * peirceBlock22 p q * (1 - peirceBlock22 p q) * (1 - p)) =
      peirceBlock21 p q := by
  set b := (1 - p) * peirceBlock22 p q * (1 - peirceBlock22 p q) * (1 - p)
  have hq3_b : peirceBlock21 p q * b = 0 := by
    have hb' : b = (1 - p) * (peirceBlock22 p q * (1 - peirceBlock22 p q) * (1 - p)) := by
      simp only [b, mul_assoc]
    rw [hb', ← mul_assoc, peirceBlock21_mul_one_sub hp q, zero_mul]
  rw [drazinSpectralIdempotent_def, mul_sub, mul_one, ← mul_assoc, hq3_b, zero_mul, sub_zero]

/-- Explicit $2 \times 2$ rational counterexample showing that even after replacing the $p$-corner
terms with the $(1 - p)$-corner block $(1 - p) q_4 (1 - q_4) (1 - p)$ and $q_3$, putting $q_3$
on the left of the spectral idempotent fails when $p q - q p$ is invertible. -/
theorem counterexample_theoremL488_swap_order :
    ∃ p q : Matrix (Fin 2) (Fin 2) ℚ,
      IsIdempotentElem p ∧ IsIdempotentElem q ∧
        ¬ (IsGroupInvertible (p * q - q * p) ↔
          IsGroupInvertible (p * peirceBlock11 p q * (1 - peirceBlock11 p q) * p) ∧
            IsGroupInvertible
              ((1 - p) * peirceBlock22 p q * (1 - peirceBlock22 p q) * (1 - p)) ∧
            drazinSpectralIdempotent (p * peirceBlock11 p q * (1 - peirceBlock11 p q) * p) *
              (p * peirceBlock12 p q) = 0 ∧
            peirceBlock21 p q *
              drazinSpectralIdempotent
                ((1 - p) * peirceBlock22 p q * (1 - peirceBlock22 p q) * (1 - p)) = 0) := by
  let p : Matrix (Fin 2) (Fin 2) ℚ := mat2 1 0 0 0
  let q : Matrix (Fin 2) (Fin 2) ℚ := mat2 (1 / 2) (1 / 2) (1 / 2) (1 / 2)
  have hp : IsIdempotentElem p := by
    rw [IsIdempotentElem]; dsimp only [p]; rw [mat2_mul]; norm_num
  have hq : IsIdempotentElem q := by
    rw [IsIdempotentElem]; dsimp only [q]; rw [mat2_mul]; norm_num
  have hcomm_eq : p * q - q * p = mat2 0 (1 / 2) (-(1 / 2)) 0 := by
    dsimp only [p, q]; rw [mat2_mul, mat2_mul, mat2_sub]; norm_num
  have hunit : IsUnit (p * q - q * p) := by
    refine ⟨⟨p * q - q * p, mat2 0 (-2) 2 0, ?_, ?_⟩, rfl⟩
    · rw [hcomm_eq, mat2_mul, mat2_one]; norm_num
    · rw [hcomm_eq, mat2_mul, mat2_one]; norm_num
  have hgrp : IsGroupInvertible (p * q - q * p) := hunit.isGroupInvertible
  have hq3_eq : peirceBlock21 p q = mat2 0 0 (1 / 2) 0 := by
    rw [peirceBlock21_def]; dsimp only [p, q]; rw [mat2_one, mat2_sub, mat2_mul, mat2_mul]; norm_num
  have hq3_ne : peirceBlock21 p q ≠ 0 := by
    rw [hq3_eq]; exact mat2_ne_zero_of_21 (by norm_num)
  refine ⟨p, q, hp, hq, fun hiff ↦ ?_⟩
  have h4 := (hiff.mp hgrp).2.2.2
  rw [peirceBlock21_mul_drazinSpectralIdempotent_corner hp q] at h4
  exact hq3_ne h4

/-- Anti-commutator factorization $p q + q p = -(p + q)((1 - p) - q) = -((1 - p) - q)(p + q)$
for idempotents $p, q \in R$. -/
theorem remark_L497_eq {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    p * q + q * p = -((p + q) * ((1 - p) - q)) ∧
      p * q + q * p = -(((1 - p) - q) * (p + q)) := by
  have h1 : (p + q) * ((1 - p) - q) = -(p * q + q * p) := by
    rw [add_mul, mul_sub p (1 - p) q, mul_sub q (1 - p) q, hp.mul_one_sub_self, zero_sub,
      mul_sub q 1 p, mul_one, hq.eq]
    abel
  have h2 : ((1 - p) - q) * (p + q) = -(p * q + q * p) := by
    rw [sub_mul, mul_add (1 - p) p q, mul_add q p q, hp.one_sub_mul_self, zero_add,
      sub_mul 1 p q, one_mul, hq.eq]
    abel
  exact ⟨by rw [h1, neg_neg], by rw [h2, neg_neg]⟩

/-- Commutation $p + q$ and $(1 - p) - q$ for idempotents $p, q \in R$. -/
theorem remark_L497_commute {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    Commute (p + q) ((1 - p) - q) := by
  rcases remark_L497_eq hp hq with ⟨h1, h2⟩
  exact neg_inj.mp (h1.symm.trans h2)

/-- If $p + q$ and $(1 - p) - q$ are group invertible for idempotents $p, q \in R$, then the
anti-commutator $p q + q p$ is group invertible with
$(p q + q p)^\# = -((p + q)^\# ((1 - p) - q)^\#)$. -/
theorem remark_L497 {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (h1 : IsGroupInvertible (p + q)) (h2 : IsGroupInvertible ((1 - p) - q)) :
    IsGroupInvertible (p * q + q * p) ∧
      drazinInverse (p * q + q * p) =
        -(drazinInverse (p + q) * drazinInverse ((1 - p) - q)) := by
  rcases lemma2_1_commute h1 h2 (remark_L497_commute hp hq) with ⟨hgrp, _, hinv, _⟩
  have hfact := (remark_L497_eq hp hq).1
  refine ⟨?_, ?_⟩
  · rwa [hfact, isGroupInvertible_neg_iff]
  · rw [hfact, drazinInverse_neg, hinv]

end TheoremL488AndRemarkL497

end Papers.arxiv_2108_12312
