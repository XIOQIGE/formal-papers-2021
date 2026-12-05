module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Zhang, "Three supercongruences for
   Apéry numbers or Franel numbers", arXiv:2103.05830, https://arxiv.org/abs/2103.05830. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2103_05830.NewtonSymmetricCongruence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2 Jacobsthal's Binomial Congruence

This module formalizes Lemma 2.2 (`\label{l2}`, `\label{tfangc14}`) from Section 2 of Yong Zhang,
*Three supercongruences for Apéry numbers or Franel numbers* (`arXiv:2103.05830`):

- **Jacobsthal--Gessel--Granville--Straub binomial quotient congruence**
  (`Papers.«arxiv-2103.05830».jacobsthal_ringChoose_div_modEq` on $\mathbb{Z}$ and
  `Papers.«arxiv-2103.05830».jacobsthal_choose_div_modEq` on $\mathbb{N}$):
  for any prime $p$, integers $a, b$ ($b \ge 0$ with $\binom{p^{r-1} a}{p^{s-1} b} \ne 0$), and
  positive integers $r, s \ge 1$,
  $$\binom{p^r a}{p^s b} / \binom{p^{r-1} a}{p^{s-1} b}
    \equiv (-1)^{(p-1) p^{s-1} b}
    \pmod{p^{r + s + \min\{r, s\} - \delta_{p,3} - 2\delta_{p,2}}}.$$

## Main declarations

- `Papers.«arxiv-2103.05830».jacobsthal_ringChoose_div_modEq`
- `Papers.«arxiv-2103.05830».jacobsthal_choose_div_modEq`

## Source correspondence

- `main.tex` (`arXiv:2103.05830`), Lemma 2.2 (`\label{l2}`,
  `\label{tfangc14}`, lines 162--166):
  `Papers.«arxiv-2103.05830».jacobsthal_ringChoose_div_modEq`,
  `Papers.«arxiv-2103.05830».jacobsthal_choose_div_modEq`.
-/

@[expose] public section

namespace Papers.arxiv_2103_05830

open NumberTheory

/-! ### 1. Exact Product Factorization of $\binom{pA}{pB} / \binom{A}{B}$ -/

private lemma prod_range_sub_eq_factorial_mul_ringChoose (x : ℤ) (k : ℕ) :
    ∏ i ∈ Finset.range k, ((x : ℚ) - (i : ℚ)) =
      (k.factorial : ℚ) * ((Ring.choose x k : ℤ) : ℚ) := by
  have hZ : ∏ i ∈ Finset.range k, (x - (i : ℤ)) = (descPochhammer ℤ k).smeval x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.smeval_sub, Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C,
        pow_one, pow_zero, zsmul_eq_mul, mul_one, Int.cast_natCast]
  have hCast := congrArg (Int.cast : ℤ → ℚ)
    (hZ.trans (Ring.descPochhammer_eq_factorial_smul_choose x k))
  simpa [Int.cast_prod, Int.cast_sub, Int.cast_natCast, nsmul_eq_mul, Int.cast_mul] using hCast

private lemma card_Icc_filter_not_dvd {p B : ℕ} [hp : Fact p.Prime] (hB : 1 ≤ B) :
    ((Finset.Icc 1 (p * B - 1)).filter (fun j ↦ ¬ p ∣ j)).card = (p - 1) * B := by
  have hPos : 1 ≤ p * B := Nat.mul_pos hp.out.pos hB
  have hUnion : (Finset.Icc 1 (p * B)).filter (fun j ↦ p ∣ j) ∪
      (Finset.Icc 1 (p * B)).filter (fun j ↦ ¬ p ∣ j) = Finset.Icc 1 (p * B) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hDisj : Disjoint ((Finset.Icc 1 (p * B)).filter (fun j ↦ p ∣ j))
      ((Finset.Icc 1 (p * B)).filter (fun j ↦ ¬ p ∣ j)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hSum := congrArg Finset.card hUnion
  rw [Finset.card_union_of_disjoint hDisj, Nat.card_Icc] at hSum
  have hDvdCard : ((Finset.Icc 1 (p * B)).filter (fun j ↦ p ∣ j)).card = B := by
    trans (Finset.Icc 1 B).card
    · refine Finset.card_bij (fun j _ ↦ j / p) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        rw [Finset.mem_Icc]
        obtain ⟨q, rfl⟩ := hj.2
        rw [Nat.mul_div_cancel_left q hp.out.pos]
        have hq1 : 1 ≤ q := by
          rcases eq_or_ne q 0 with rfl | _
          · simp at hj
          · omega
        exact ⟨hq1, Nat.le_of_mul_le_mul_left hj.1.2 hp.out.pos⟩
      · intro j₁ hj₁ j₂ hj₂ hEq
        rw [Finset.mem_filter] at hj₁ hj₂
        calc
          j₁ = p * (j₁ / p) := (Nat.mul_div_cancel' hj₁.2).symm
          _ = p * (j₂ / p) := by rw [hEq]
          _ = j₂ := Nat.mul_div_cancel' hj₂.2
      · intro q hq
        rw [Finset.mem_Icc] at hq
        refine ⟨p * q, ?_, Nat.mul_div_cancel_left q hp.out.pos⟩
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.mul_pos hp.out.pos hq.1, Nat.mul_le_mul_left p hq.2⟩, dvd_mul_right p q⟩
    · rw [Nat.card_Icc]; omega
  have hNotDvdEq : (Finset.Icc 1 (p * B)).filter (fun j ↦ ¬ p ∣ j) =
      (Finset.Icc 1 (p * B - 1)).filter (fun j ↦ ¬ p ∣ j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hj1, hj2⟩, hnd⟩ ↦ ?_, fun ⟨⟨hj1, hj2⟩, hnd⟩ ↦ ⟨⟨hj1, by omega⟩, hnd⟩⟩
    have hjNe : j ≠ p * B := fun hEq ↦ hnd (hEq ▸ dvd_mul_right p B)
    exact ⟨⟨hj1, by omega⟩, hnd⟩
  rw [← hNotDvdEq]
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hSub : (p - 1) * B = p * B - B := by simpa using Nat.sub_mul p 1 B
  omega

private lemma factorial_eq_prod_Ico (n : ℕ) :
    n.factorial = ∏ j ∈ Finset.Ico 1 (n + 1), j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, ih, Finset.prod_Ico_succ_top (Nat.succ_pos k), mul_comm]

private lemma ringChoose_mul_div_eq_prod {p r s b : ℕ} [hp : Fact p.Prime] (a : ℤ)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hb : 1 ≤ b)
    (hDen : Ring.choose ((p : ℤ) ^ (r - 1) * a) (p ^ (s - 1) * b) ≠ 0) :
    ((Ring.choose ((p : ℤ) ^ r * a) (p ^ s * b) : ℤ) : ℚ) /
      ((Ring.choose ((p : ℤ) ^ (r - 1) * a) (p ^ (s - 1) * b) : ℤ) : ℚ) =
      (-1 : ℚ) ^ ((p - 1) * (p ^ (s - 1) * b)) *
        ∏ j ∈ (Finset.Icc 1 (p * (p ^ (s - 1) * b) - 1)).filter (fun j ↦ ¬ p ∣ j),
          (1 + (p : ℚ) ^ r * (-(a : ℚ) * ((j : ℚ)⁻¹))) := by
  set A : ℤ := (p : ℤ) ^ (r - 1) * a
  set B : ℕ := p ^ (s - 1) * b
  have hA : (p : ℤ) ^ r * a = (p : ℤ) * A := by
    dsimp only [A]
    rw [show (p : ℤ) ^ r = (p : ℤ) * (p : ℤ) ^ (r - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hr]]
    ring
  have hB : p ^ s * b = p * B := by
    dsimp only [B]
    rw [show p ^ s = p * p ^ (s - 1) by rw [← pow_succ', Nat.sub_add_cancel hs]]
    ring
  have hPosB : 1 ≤ B := Nat.mul_pos (Nat.one_le_pow _ p hp.out.pos) hb
  have hPosPB : 1 ≤ p * B := Nat.mul_pos hp.out.pos hPosB
  rw [hA, hB]
  have hNum : ((Ring.choose ((p : ℤ) * A) (p * B) : ℤ) : ℚ) =
      (∏ i ∈ Finset.range (p * B), ((((p : ℤ) * A : ℤ) : ℚ) - (i : ℚ))) /
        ((p * B).factorial : ℚ) := by
    rw [prod_range_sub_eq_factorial_mul_ringChoose]
    have hFact0 : ((p * B).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hFact0]
  have hDenEq : ((Ring.choose A B : ℤ) : ℚ) =
      (∏ i ∈ Finset.range B, ((A : ℚ) - (i : ℚ))) / (B.factorial : ℚ) := by
    rw [prod_range_sub_eq_factorial_mul_ringChoose]
    have hFact0 : (B.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hFact0]
  have hNumSplit :
      ∏ i ∈ Finset.range (p * B), ((((p : ℤ) * A : ℤ) : ℚ) - (i : ℚ)) =
        ((p : ℚ) ^ B * ∏ j ∈ Finset.range B, ((A : ℚ) - (j : ℚ))) *
          ∏ j ∈ (Finset.Icc 1 (p * B - 1)).filter (fun j ↦ ¬ p ∣ j),
            ((((p : ℤ) * A : ℤ) : ℚ) - (j : ℚ)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (p * B)) (fun i ↦ p ∣ i)]
    congr 1
    · have hBij : ∏ i ∈ (Finset.range (p * B)).filter (fun i ↦ p ∣ i),
          ((((p : ℤ) * A : ℤ) : ℚ) - (i : ℚ)) =
          ∏ j ∈ Finset.range B, ((p : ℚ) * ((A : ℚ) - (j : ℚ))) := by
        refine (Finset.prod_nbij' (fun j ↦ p * j) (fun i ↦ i / p) ?_ ?_ ?_ ?_ ?_).symm
        · intro j hj
          rw [Finset.mem_range] at hj
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.mul_lt_mul_of_pos_left hj hp.out.pos, dvd_mul_right p j⟩
        · intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          rw [Finset.mem_range]
          obtain ⟨q, rfl⟩ := hi.2
          rw [Nat.mul_div_cancel_left q hp.out.pos]
          exact lt_of_mul_lt_mul_left hi.1 (Nat.zero_le p)
        · intro j _; exact Nat.mul_div_cancel_left j hp.out.pos
        · intro i hi
          rw [Finset.mem_filter] at hi
          exact Nat.mul_div_cancel' hi.2
        · intro j _
          push_cast
          ring
      rw [hBij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    · refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      refine ⟨fun ⟨hj, hnd⟩ ↦ ?_, fun ⟨⟨_, hj⟩, hnd⟩ ↦ ⟨by omega, hnd⟩⟩
      have hj0 : j ≠ 0 := fun h0 ↦ hnd (h0 ▸ dvd_zero p)
      exact ⟨⟨by omega, by omega⟩, hnd⟩
  have hFactSplit : ((p * B).factorial : ℚ) =
      ((p : ℚ) ^ B * (B.factorial : ℚ)) *
        ∏ j ∈ (Finset.Icc 1 (p * B - 1)).filter (fun j ↦ ¬ p ∣ j), (j : ℚ) := by
    have hNat : (p * B).factorial =
        (p ^ B * B.factorial) *
          ∏ j ∈ (Finset.Icc 1 (p * B - 1)).filter (fun j ↦ ¬ p ∣ j), j := by
      rw [factorial_eq_prod_Ico,
        ← Finset.prod_filter_mul_prod_filter_not (Finset.Ico 1 (p * B + 1)) (fun i ↦ p ∣ i)]
      congr 1
      · have hBij : ∏ i ∈ (Finset.Ico 1 (p * B + 1)).filter (fun i ↦ p ∣ i), i =
            ∏ j ∈ Finset.Ico 1 (B + 1), (p * j) := by
          refine (Finset.prod_nbij' (fun j ↦ p * j) (fun i ↦ i / p) ?_ ?_ ?_ ?_ ?_).symm
          · intro j hj
            rw [Finset.mem_Ico] at hj
            rw [Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨Nat.mul_pos hp.out.pos hj.1, by nlinarith [hp.out.pos]⟩, dvd_mul_right p j⟩
          · intro i hi
            rw [Finset.mem_filter, Finset.mem_Ico] at hi
            rw [Finset.mem_Ico]
            obtain ⟨q, rfl⟩ := hi.2
            rw [Nat.mul_div_cancel_left q hp.out.pos]
            have hq1 : 1 ≤ q := by
              rcases eq_or_ne q 0 with rfl | _
              · simp at hi
              · omega
            exact ⟨hq1, by nlinarith [hp.out.pos]⟩
          · intro j _; exact Nat.mul_div_cancel_left j hp.out.pos
          · intro i hi
            rw [Finset.mem_filter] at hi
            exact Nat.mul_div_cancel' hi.2
          · intro _ _; rfl
        rw [hBij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
          Nat.add_sub_cancel, factorial_eq_prod_Ico]
      · refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
        ext j
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
        refine ⟨fun ⟨⟨hj1, hj2⟩, hnd⟩ ↦ ?_, fun ⟨⟨hj1, hj2⟩, hnd⟩ ↦ ⟨⟨hj1, by omega⟩, hnd⟩⟩
        have hjNe : j ≠ p * B := fun hEq ↦ hnd (hEq ▸ dvd_mul_right p B)
        exact ⟨⟨hj1, by omega⟩, hnd⟩
    have hNatQ := congrArg (Nat.cast : ℕ → ℚ) hNat
    push_cast at hNatQ
    exact hNatQ
  have hDenQ0 : ((Ring.choose A B : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hDen
  have hFactB0 : (B.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B)
  have hpB0 : (p : ℚ) ^ B ≠ 0 := pow_ne_zero B (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hProdJ0 :
      ∏ j ∈ (Finset.Icc 1 (p * B - 1)).filter (fun j ↦ ¬ p ∣ j), (j : ℚ) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    exact Nat.cast_ne_zero.mpr (by omega)
  have hQuotProd :
      (∏ j ∈ (Finset.Icc 1 (p * B - 1)).filter (fun j ↦ ¬ p ∣ j),
          ((((p : ℤ) * A : ℤ) : ℚ) - (j : ℚ))) /
        (∏ j ∈ (Finset.Icc 1 (p * B - 1)).filter (fun j ↦ ¬ p ∣ j), (j : ℚ)) =
        (-1 : ℚ) ^ ((p - 1) * B) *
          ∏ j ∈ (Finset.Icc 1 (p * B - 1)).filter (fun j ↦ ¬ p ∣ j),
            (1 + (p : ℚ) ^ r * (-(a : ℚ) * ((j : ℚ)⁻¹))) := by
    rw [← Finset.prod_div_distrib, ← card_Icc_filter_not_dvd (p := p) hPosB,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [A]
    rw [show (p : ℤ) * ((p : ℤ) ^ (r - 1) * a) = (p : ℤ) ^ r * a by
      rw [show (p : ℤ) ^ r = (p : ℤ) * (p : ℤ) ^ (r - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hr]]
      ring]
    push_cast
    field_simp [hj0]
    ring
  rw [hNum, hDenEq, hNumSplit, hFactSplit]
  calc
    (((p : ℚ) ^ B * ∏ j ∈ Finset.range B, ((A : ℚ) - (j : ℚ))) *
        ∏ j ∈ (Finset.Icc 1 (p * B - 1)).filter (fun j ↦ ¬ p ∣ j),
          ((((p : ℤ) * A : ℤ) : ℚ) - (j : ℚ))) /
      (((p : ℚ) ^ B * (B.factorial : ℚ)) *
        ∏ j ∈ (Finset.Icc 1 (p * B - 1)).filter (fun j ↦ ¬ p ∣ j), (j : ℚ)) /
      ((∏ i ∈ Finset.range B, ((A : ℚ) - (i : ℚ))) / (B.factorial : ℚ)) =
      (∏ j ∈ (Finset.Icc 1 (p * B - 1)).filter (fun j ↦ ¬ p ∣ j),
          ((((p : ℤ) * A : ℤ) : ℚ) - (j : ℚ))) /
        (∏ j ∈ (Finset.Icc 1 (p * B - 1)).filter (fun j ↦ ¬ p ∣ j), (j : ℚ)) := by
      have hProdA0 : ∏ i ∈ Finset.range B, ((A : ℚ) - (i : ℚ)) ≠ 0 := by
        intro h0
        rw [h0, zero_div] at hDenEq
        exact hDenQ0 hDenEq
      field_simp [hpB0, hFactB0, hProdJ0, hProdA0]
    _ = (-1 : ℚ) ^ ((p - 1) * B) *
          ∏ j ∈ (Finset.Icc 1 (p * B - 1)).filter (fun j ↦ ¬ p ∣ j),
            (1 + (p : ℚ) ^ r * (-(a : ℚ) * ((j : ℚ)⁻¹))) := hQuotProd

/-! ### 2. Main Theorem: Jacobsthal's Binomial Quotient Congruence (Lemma 2.2) -/

/-- **Jacobsthal's binomial congruence** (Lemma 2.2 / `\label{l2}`, `\label{tfangc14}`):
for any prime $p$, integer $a \in \mathbb{Z}$, natural number $b \in \mathbb{N}$, and positive
integers $r, s \ge 1$ such that $\binom{p^{r-1} a}{p^{s-1} b} \ne 0$,
$$\binom{p^r a}{p^s b} / \binom{p^{r-1} a}{p^{s-1} b}
  \equiv (-1)^{(p-1) p^{s-1} b}
  \pmod{p^{r + s + \min\{r, s\} - \delta_{p,3} - 2\delta_{p,2}}}.$$ -/
theorem jacobsthal_ringChoose_div_modEq {p r s b : ℕ} [hp : Fact p.Prime] (a : ℤ)
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hDen : Ring.choose ((p : ℤ) ^ (r - 1) * a) (p ^ (s - 1) * b) ≠ 0) :
    Rat.QModEq (p ^ (r + s + min r s - kroneckerDelta p 3 - 2 * kroneckerDelta p 2))
      (((Ring.choose ((p : ℤ) ^ r * a) (p ^ s * b) : ℤ) : ℚ) /
        ((Ring.choose ((p : ℤ) ^ (r - 1) * a) (p ^ (s - 1) * b) : ℤ) : ℚ))
      ((-1 : ℚ) ^ ((p - 1) * (p ^ (s - 1) * b))) := by
  classical
  set E := r + s + min r s - kroneckerDelta p 3 - 2 * kroneckerDelta p 2
  rcases eq_or_ne b 0 with rfl | hb0
  · exact (Rat.QModEq.refl _ 1).congr (by simp) (by simp)
  · have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
    rw [ringChoose_mul_div_eq_prod a hr hs hb hDen]
    set B := p ^ (s - 1) * b
    set S := (Finset.Icc 1 (p * B - 1)).filter (fun j ↦ ¬ p ∣ j)
    have hpB : p * B = b * p ^ s := by
      dsimp only [B]
      rw [show p ^ s = p * p ^ (s - 1) by rw [← pow_succ', Nat.sub_add_cancel hs]]
      ring
    have hProdExpand :
        ∏ j ∈ S, (1 + (p : ℚ) ^ r * (-(a : ℚ) * ((j : ℚ)⁻¹))) =
          1 + (p : ℚ) ^ r * (∑ j ∈ S, (-(a : ℚ) * ((j : ℚ)⁻¹))) +
            (p : ℚ) ^ (2 * r) *
              (∑ t ∈ S.powerset.filter (fun t ↦ t.card = 2),
                ∏ j ∈ t, (-(a : ℚ) * ((j : ℚ)⁻¹))) +
            ∑ t ∈ S.powerset.filter (fun t ↦ 3 ≤ t.card),
              ∏ j ∈ t, ((p : ℚ) ^ r * (-(a : ℚ) * ((j : ℚ)⁻¹))) := by
      rw [Finset.prod_one_add]
      have hSplit : S.powerset =
          (S.powerset.filter (fun t ↦ t.card ≤ 2)) ∪
            (S.powerset.filter (fun t ↦ 3 ≤ t.card)) := by
        ext t
        by_cases ht : t ∈ S.powerset
        · simp only [Finset.mem_filter, Finset.mem_union, ht, true_and, true_iff]
          omega
        · simp [ht]
      have hDisj : Disjoint (S.powerset.filter (fun t ↦ t.card ≤ 2))
          (S.powerset.filter (fun t ↦ 3 ≤ t.card)) := by
        rw [Finset.disjoint_left]; intro t h1 h2; rw [Finset.mem_filter] at h1 h2; omega
      conv_lhs => rw [hSplit, Finset.sum_union hDisj]
      congr 1
      have hLe2 : S.powerset.filter (fun t ↦ t.card ≤ 2) =
          (S.powerset.filter (fun t ↦ t.card ≤ 1)) ∪
            (S.powerset.filter (fun t ↦ t.card = 2)) := by
        ext t
        by_cases ht : t ∈ S.powerset
        · simp only [Finset.mem_filter, Finset.mem_union, ht, true_and]
          omega
        · simp [ht]
      have hLe1 : S.powerset.filter (fun t ↦ t.card ≤ 1) =
          (S.powerset.filter (fun t ↦ t.card = 0)) ∪
            (S.powerset.filter (fun t ↦ t.card = 1)) := by
        ext t
        by_cases ht : t ∈ S.powerset
        · simp only [Finset.mem_filter, Finset.mem_union, ht, true_and]
          omega
        · simp [ht]
      have hD1 : Disjoint (S.powerset.filter (fun t ↦ t.card ≤ 1))
          (S.powerset.filter (fun t ↦ t.card = 2)) := by
        rw [Finset.disjoint_left]; intro t h1 h2; rw [Finset.mem_filter] at h1 h2; omega
      have hD0 : Disjoint (S.powerset.filter (fun t ↦ t.card = 0))
          (S.powerset.filter (fun t ↦ t.card = 1)) := by
        rw [Finset.disjoint_left]; intro t h1 h2; rw [Finset.mem_filter] at h1 h2; omega
      rw [hLe2, Finset.sum_union hD1, hLe1, Finset.sum_union hD0]
      have h0 : ∑ t ∈ S.powerset.filter (fun t ↦ t.card = 0),
          ∏ j ∈ t, (p : ℚ) ^ r * (-(a : ℚ) * ((j : ℚ)⁻¹)) = 1 := by
        have hEq : S.powerset.filter (fun t ↦ t.card = 0) = {∅} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
          exact ⟨fun ⟨_, h0⟩ ↦ Finset.card_eq_zero.mp h0,
            fun h ↦ h ▸ ⟨Finset.empty_subset S, Finset.card_empty⟩⟩
        rw [hEq, Finset.sum_singleton, Finset.prod_empty]
      have h1 : ∑ t ∈ S.powerset.filter (fun t ↦ t.card = 1),
          ∏ j ∈ t, (p : ℚ) ^ r * (-(a : ℚ) * ((j : ℚ)⁻¹)) =
          (p : ℚ) ^ r * ∑ j ∈ S, (-(a : ℚ) * ((j : ℚ)⁻¹)) := by
        have hEq : S.powerset.filter (fun t ↦ t.card = 1) =
            S.image (fun j ↦ ({j} : Finset ℕ)) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.card_eq_one]
          constructor
          · rintro ⟨htSub, y, rfl⟩; exact ⟨y, htSub (Finset.mem_singleton_self y), rfl⟩
          · rintro ⟨y, hyS, rfl⟩; exact ⟨Finset.singleton_subset_iff.mpr hyS, y, rfl⟩
        rw [hEq, Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.prod_singleton]
      have h2 : ∑ t ∈ S.powerset.filter (fun t ↦ t.card = 2),
          ∏ j ∈ t, (p : ℚ) ^ r * (-(a : ℚ) * ((j : ℚ)⁻¹)) =
          (p : ℚ) ^ (2 * r) *
            ∑ t ∈ S.powerset.filter (fun t ↦ t.card = 2),
              ∏ j ∈ t, (-(a : ℚ) * ((j : ℚ)⁻¹)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.mem_filter] at ht
        rw [Finset.prod_mul_distrib, Finset.prod_const, ht.2, ← pow_mul, Nat.mul_comm r 2]
      rw [h0, h1, h2]
    have hTailZero : Rat.QModEq (p ^ E)
        (∑ t ∈ S.powerset.filter (fun t ↦ 3 ≤ t.card),
          ∏ j ∈ t, ((p : ℚ) ^ r * (-(a : ℚ) * ((j : ℚ)⁻¹)))) 0 := by
      have hGroup :
          ∑ t ∈ S.powerset.filter (fun t ↦ 3 ≤ t.card),
            ∏ j ∈ t, ((p : ℚ) ^ r * (-(a : ℚ) * ((j : ℚ)⁻¹))) =
            ∑ k ∈ Finset.Icc 3 S.card,
              (-(a : ℚ)) ^ k *
                ((p : ℚ) ^ (k * r) * esymm S (fun j ↦ ((j : ℚ)⁻¹)) k) := by
        have hBiUnion : S.powerset.filter (fun t ↦ 3 ≤ t.card) =
            (Finset.Icc 3 S.card).biUnion
              (fun k ↦ S.powerset.filter (fun t ↦ t.card = k)) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc]
          constructor
          · rintro ⟨htS, ht3⟩
            exact ⟨t.card, ⟨ht3, Finset.card_le_card htS⟩, ⟨htS, rfl⟩⟩
          · rintro ⟨k, ⟨hk3, _⟩, ⟨htS, rfl⟩⟩
            exact ⟨htS, hk3⟩
        rw [hBiUnion, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [esymm_def, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Finset.mem_filter] at ht
          have hProdTerm : ∏ j ∈ t, ((p : ℚ) ^ r * (-(a : ℚ) * ((j : ℚ)⁻¹))) =
              ((p : ℚ) ^ r) ^ t.card * ((-(a : ℚ)) ^ t.card * ∏ j ∈ t, ((j : ℚ)⁻¹)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
              Finset.prod_const]
          rw [hProdTerm, ht.2, ← pow_mul, Nat.mul_comm r k]
          ring
        · intro k₁ _ k₂ _ hNe
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          rw [Finset.mem_filter] at ht1 ht2
          omega
      rw [hGroup, ← Finset.sum_const_zero]
      refine Rat.QModEq.sum _ fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hEs := prime_pow_mul_esymm_inv_modEq_zero (p := p) (r := r) (s := s) (b := b) hr hs hk.1
      rw [← hpB] at hEs
      have hAInt : Rat.IsModIntegral (p ^ E) ((-(a : ℚ)) ^ k) :=
        ((Rat.isModIntegral_intCast _ a).neg).pow k
      exact (hEs.mul_left hAInt).congr rfl (mul_zero _)
    have hLinInner : Rat.QModEq (p ^ E) ((p : ℚ) ^ r * ∑ j ∈ S, ((j : ℚ)⁻¹)) 0 := by
      rcases lt_trichotomy p 3 with hp2 | rfl | hp3Gt
      · have hpEq2 : p = 2 := by have := hp.out.two_le; omega
        subst hpEq2
        rcases eq_or_ne s 1 with rfl | hs2
        · have hELe : E ≤ r := by
            have hd23 : kroneckerDelta 2 3 = 0 := by decide
            have hd22 : kroneckerDelta 2 2 = 1 := by decide
            have hmr : min r 1 ≤ r := min_le_left r 1
            have hms : min r 1 ≤ 1 := min_le_right r 1
            dsimp only [E]
            rw [hd23, hd22]
            omega
          have hSumInt : Rat.IsModIntegral 2 (∑ j ∈ S, ((j : ℚ)⁻¹)) := by
            refine Rat.isModIntegral_sum _ _ fun j hj ↦ ?_
            rw [Finset.mem_filter, Finset.mem_Icc] at hj
            have hCop2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hj.2).symm
            simpa using (Rat.isModIntegral_one 2).div_natCast (by omega) hCop2
          exact Rat.qModEq_mul_prime_pow_zero hSumInt hELe
        · have hSumS := sum_Icc_mul_prime_pow_pred_inv_modEq_zero_of_two (s := s) (b := b)
            (by omega)
          rw [← hpB] at hSumS
          have hELe : E ≤ r + (2 * s - 2) := by
            have hms : min r s ≤ s := min_le_right r s
            have hd23 : kroneckerDelta 2 3 = 0 := by decide
            have hd22 : kroneckerDelta 2 2 = 1 := by decide
            dsimp only [E]
            rw [hd23, hd22]
            omega
          have hLift := hSumS.mul_prime_pow_modulus (p := 2) (k := r) (m := 2 * s - 2) (by omega)
          exact (hLift.congr rfl (mul_zero _)).of_dvd (pow_dvd_pow 2 hELe)
      · have hSumS := sum_Icc_mul_prime_pow_pred_inv_modEq_zero_of_three (s := s) (b := b) hs
        rw [← hpB] at hSumS
        have hELe : E ≤ r + (2 * s - 1) := by
          have hms : min r s ≤ s := min_le_right r s
          have hd33 : kroneckerDelta 3 3 = 1 := by decide
          have hd32 : kroneckerDelta 3 2 = 0 := by decide
          dsimp only [E]
          rw [hd33, hd32]
          omega
        have hLift := hSumS.mul_prime_pow_modulus (p := 3) (k := r) (m := 2 * s - 1) (by omega)
        exact (hLift.congr rfl (mul_zero _)).of_dvd (pow_dvd_pow 3 hELe)
      · have hp5 : 5 ≤ p := by
          rcases eq_or_ne p 4 with rfl | _
          · exact absurd hp.out (by decide)
          · omega
        have hSum2s : Rat.QModEq (p ^ (2 * s)) (∑ j ∈ S, ((j : ℚ)⁻¹)) 0 := by
          dsimp only [S]
          rw [hpB, sum_Icc_mul_prime_pow_pred_biUnion (p := p) (s := s) b, ← Finset.sum_const_zero]
          exact Rat.QModEq.sum _ fun l _ ↦ sum_Ico_coprime_inv_modEq_zero hp5 hs l
        have hELe : E ≤ r + 2 * s := by
          have hms : min r s ≤ s := min_le_right r s
          have hdp3 : kroneckerDelta p 3 = 0 := kroneckerDelta_of_ne (by omega)
          have hdp2 : kroneckerDelta p 2 = 0 := kroneckerDelta_of_ne (by omega)
          dsimp only [E]
          rw [hdp3, hdp2]
          omega
        have hLift := hSum2s.mul_prime_pow_modulus (p := p) (k := r) (m := 2 * s) (by omega)
        exact (hLift.congr rfl (mul_zero _)).of_dvd (pow_dvd_pow p hELe)
    have hLinZero : Rat.QModEq (p ^ E)
        ((p : ℚ) ^ r * ∑ j ∈ S, (-(a : ℚ) * ((j : ℚ)⁻¹))) 0 := by
      have hRewrite : (p : ℚ) ^ r * ∑ j ∈ S, (-(a : ℚ) * ((j : ℚ)⁻¹)) =
          -(a : ℚ) * ((p : ℚ) ^ r * ∑ j ∈ S, ((j : ℚ)⁻¹)) := by
        conv_lhs => rw [Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hRewrite]
      exact (hLinInner.mul_left (Rat.isModIntegral_intCast _ a).neg).congr rfl (mul_zero _)
    have hQuadZero : Rat.QModEq (p ^ E)
        ((p : ℚ) ^ (2 * r) *
          ∑ t ∈ S.powerset.filter (fun t ↦ t.card = 2),
            ∏ j ∈ t, (-(a : ℚ) * ((j : ℚ)⁻¹))) 0 := by
      have hTwoMul := two_mul_sum_card_two_eq S (fun j ↦ -(a : ℚ) * ((j : ℚ)⁻¹))
      have hRewrite :
          2 * ((p : ℚ) ^ (2 * r) *
            ∑ t ∈ S.powerset.filter (fun t ↦ t.card = 2),
              ∏ j ∈ t, (-(a : ℚ) * ((j : ℚ)⁻¹))) =
          (a : ℚ) ^ 2 *
            (((p : ℚ) ^ r * ∑ j ∈ S, ((j : ℚ)⁻¹)) ^ 2 -
              (p : ℚ) ^ (2 * r) * ∑ j ∈ S, (((j : ℚ) ^ 2)⁻¹)) := by
        have hSub :
            2 * ∑ t ∈ S.powerset.filter (fun t ↦ t.card = 2),
              ∏ j ∈ t, (-(a : ℚ) * ((j : ℚ)⁻¹)) =
            (a : ℚ) ^ 2 * ((∑ j ∈ S, ((j : ℚ)⁻¹)) ^ 2 - ∑ j ∈ S, (((j : ℚ) ^ 2)⁻¹)) := by
          rw [hTwoMul]
          have h1 : ∑ j ∈ S, (-(a : ℚ) * ((j : ℚ)⁻¹)) =
              -(a : ℚ) * ∑ j ∈ S, ((j : ℚ)⁻¹) := by rw [Finset.mul_sum]
          have h2 : ∑ j ∈ S, (-(a : ℚ) * ((j : ℚ)⁻¹)) ^ 2 =
              (a : ℚ) ^ 2 * ∑ j ∈ S, (((j : ℚ) ^ 2)⁻¹) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [h1, h2]
          ring
        have hPow : (p : ℚ) ^ (2 * r) = ((p : ℚ) ^ r) ^ 2 := by
          rw [← pow_mul, Nat.mul_comm r 2]
        calc
          2 * ((p : ℚ) ^ (2 * r) *
              ∑ t ∈ S.powerset.filter (fun t ↦ t.card = 2),
                ∏ j ∈ t, (-(a : ℚ) * ((j : ℚ)⁻¹))) =
            (p : ℚ) ^ (2 * r) *
              (2 * ∑ t ∈ S.powerset.filter (fun t ↦ t.card = 2),
                ∏ j ∈ t, (-(a : ℚ) * ((j : ℚ)⁻¹))) := by ring
          _ = (p : ℚ) ^ (2 * r) *
              ((a : ℚ) ^ 2 * ((∑ j ∈ S, ((j : ℚ)⁻¹)) ^ 2 - ∑ j ∈ S, (((j : ℚ) ^ 2)⁻¹))) := by
              rw [hSub]
          _ = (a : ℚ) ^ 2 *
              (((p : ℚ) ^ r * ∑ j ∈ S, ((j : ℚ)⁻¹)) ^ 2 -
                (p : ℚ) ^ (2 * r) * ∑ j ∈ S, (((j : ℚ) ^ 2)⁻¹)) := by
              rw [hPow]; ring
      rcases lt_trichotomy p 3 with hp2 | rfl | hp3Gt
      · have hpEq2 : p = 2 := by have := hp.out.two_le; omega
        subst hpEq2
        have hPart1 : Rat.QModEq (2 ^ (E + 1))
            (((2 : ℚ) ^ r * ∑ j ∈ S, ((j : ℚ)⁻¹)) ^ 2) 0 := by
          have hPowEq : ((2 : ℚ) ^ r * ∑ j ∈ S, ((j : ℚ)⁻¹)) ^ 2 =
              (2 : ℚ) ^ (2 * r) * (∑ j ∈ S, ((j : ℚ)⁻¹)) ^ 2 := by
            rw [mul_pow, ← pow_mul, Nat.mul_comm r 2]
          rw [hPowEq]
          rcases eq_or_ne s 1 with rfl | hs2
          · have hSumInt : Rat.IsModIntegral 2 ((∑ j ∈ S, ((j : ℚ)⁻¹)) ^ 2) := by
              refine (Rat.isModIntegral_sum _ _ fun j hj ↦ ?_).pow 2
              rw [Finset.mem_filter, Finset.mem_Icc] at hj
              have hCop2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hj.2).symm
              simpa using (Rat.isModIntegral_one 2).div_natCast (by omega) hCop2
            have hELe : E + 1 ≤ 2 * r := by
              have hd23 : kroneckerDelta 2 3 = 0 := by decide
              have hd22 : kroneckerDelta 2 2 = 1 := by decide
              have hmr : min r 1 ≤ r := min_le_left r 1
              have hms : min r 1 ≤ 1 := min_le_right r 1
              dsimp only [E]
              rw [hd23, hd22]
              omega
            exact Rat.qModEq_mul_prime_pow_zero hSumInt hELe
          · have hSumS := sum_Icc_mul_prime_pow_pred_inv_modEq_zero_of_two (s := s) (b := b)
              (by omega)
            rw [← hpB] at hSumS
            have hSqS := qModEq_prime_pow_mul_zero (by omega : 1 ≤ 2 * s - 2)
              (by omega : 1 ≤ 2 * s - 2) hSumS hSumS
            rw [← sq] at hSqS
            have hLift := hSqS.mul_prime_pow_modulus (p := 2) (k := 2 * r)
              (m := (2 * s - 2) + (2 * s - 2)) (by omega)
            have hELe : E + 1 ≤ 2 * r + ((2 * s - 2) + (2 * s - 2)) := by
              have hmr : min r s ≤ r := min_le_left r s
              have hd23 : kroneckerDelta 2 3 = 0 := by decide
              have hd22 : kroneckerDelta 2 2 = 1 := by decide
              dsimp only [E]
              rw [hd23, hd22]
              omega
            exact (hLift.congr rfl (mul_zero _)).of_dvd (pow_dvd_pow 2 hELe)
        have hPart2 : Rat.QModEq (2 ^ (E + 1))
            ((2 : ℚ) ^ (2 * r) * ∑ j ∈ S, (((j : ℚ) ^ 2)⁻¹)) 0 := by
          rcases eq_or_ne s 1 with rfl | hs2
          · have hSqInt : Rat.IsModIntegral 2 (∑ j ∈ S, (((j : ℚ) ^ 2)⁻¹)) := by
              refine Rat.isModIntegral_sum _ _ fun j hj ↦ ?_
              rw [Finset.mem_filter, Finset.mem_Icc] at hj
              have hCop2 :=
                ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hj.2).symm).pow_left 2
              simpa [Nat.cast_pow] using (Rat.isModIntegral_one 2).div_natCast
                (pow_ne_zero 2 (by omega)) hCop2
            have hELe : E + 1 ≤ 2 * r := by
              have hd23 : kroneckerDelta 2 3 = 0 := by decide
              have hd22 : kroneckerDelta 2 2 = 1 := by decide
              have hmr : min r 1 ≤ r := min_le_left r 1
              have hms : min r 1 ≤ 1 := min_le_right r 1
              dsimp only [E]
              rw [hd23, hd22]
              omega
            exact Rat.qModEq_mul_prime_pow_zero hSqInt hELe
          · have hSqSum := sum_Icc_mul_prime_pow_pred_pow_inv_modEq_zero_small (p := 2) (s := s)
              (b := b) (m := 2) hs
            rw [← hpB] at hSqSum
            have hELe : E + 1 ≤ 2 * r + (s - 1) := by
              have hmr : min r s ≤ r := min_le_left r s
              have hd23 : kroneckerDelta 2 3 = 0 := by decide
              have hd22 : kroneckerDelta 2 2 = 1 := by decide
              dsimp only [E]
              rw [hd23, hd22]
              omega
            have hLift := hSqSum.mul_prime_pow_modulus (p := 2) (k := 2 * r) (m := s - 1)
              (by omega)
            exact (hLift.congr rfl (mul_zero _)).of_dvd (pow_dvd_pow 2 hELe)
        have hDiff := (hPart1.sub hPart2).mul_left ((Rat.isModIntegral_intCast _ a).pow 2)
        have hDouble : Rat.QModEq (2 * 2 ^ E)
            (((2 : ℕ) : ℚ) * ((2 : ℚ) ^ (2 * r) *
              ∑ t ∈ S.powerset.filter (fun t ↦ t.card = 2),
                ∏ j ∈ t, (-(a : ℚ) * ((j : ℚ)⁻¹)))) (((2 : ℕ) : ℚ) * 0) := by
          rw [show 2 * 2 ^ E = 2 ^ (E + 1) by rw [pow_succ, mul_comm]]
          push_cast at hRewrite
          exact hDiff.congr (by simpa [Nat.cast_ofNat] using hRewrite.symm) (by ring)
        have hQuadInt : Rat.IsModIntegral (2 ^ E)
            ((2 : ℚ) ^ (2 * r) *
              ∑ t ∈ S.powerset.filter (fun t ↦ t.card = 2),
                ∏ j ∈ t, (-(a : ℚ) * ((j : ℚ)⁻¹))) := by
          have hSumInt : Rat.IsModIntegral (2 ^ E)
              (∑ t ∈ S.powerset.filter (fun t ↦ t.card = 2),
                ∏ j ∈ t, (-(a : ℚ) * ((j : ℚ)⁻¹))) := by
            refine Rat.isModIntegral_sum _ _ fun t ht ↦ ?_
            refine Rat.isModIntegral_prod _ _ fun j hj ↦ ?_
            rw [Finset.mem_filter, Finset.mem_powerset] at ht
            have hjS := ht.1 hj
            rw [Finset.mem_filter, Finset.mem_Icc] at hjS
            have hCop2 :=
              (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hjS.2).symm.pow_right E
            have hInv : Rat.IsModIntegral (2 ^ E) ((j : ℚ)⁻¹) := by
              simpa using (Rat.isModIntegral_one _).div_natCast (by omega) hCop2
            exact (Rat.isModIntegral_intCast _ a).neg.mul hInv
          exact ((Rat.isModIntegral_natCast (2 ^ E) 2).pow (2 * r)).mul hSumInt
        exact hDouble.cancel_natCast_modulus two_ne_zero hQuadInt (Rat.isModIntegral_zero _)
      · have hLinInt : Rat.IsModIntegral (3 ^ E) ((3 : ℚ) ^ r * ∑ j ∈ S, ((j : ℚ)⁻¹)) := by
          have hSumInt : Rat.IsModIntegral (3 ^ E) (∑ j ∈ S, ((j : ℚ)⁻¹)) := by
            refine Rat.isModIntegral_sum _ _ fun j hj ↦ ?_
            rw [Finset.mem_filter, Finset.mem_Icc] at hj
            have hCop3 := ((Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr hj.2).symm).pow_right E
            simpa using (Rat.isModIntegral_one _).div_natCast (by omega) hCop3
          exact ((Rat.isModIntegral_natCast (3 ^ E) 3).pow r).mul hSumInt
        have hPart1 : Rat.QModEq (3 ^ E)
            (((3 : ℚ) ^ r * ∑ j ∈ S, ((j : ℚ)⁻¹)) ^ 2) 0 :=
          (hLinInner.pow hLinInt 2).congr rfl (by ring)
        have hPart2 : Rat.QModEq (3 ^ E)
            ((3 : ℚ) ^ (2 * r) * ∑ j ∈ S, (((j : ℚ) ^ 2)⁻¹)) 0 := by
          rcases eq_or_ne s 1 with rfl | hs2
          · have hSqInt : Rat.IsModIntegral 3 (∑ j ∈ S, (((j : ℚ) ^ 2)⁻¹)) := by
              refine Rat.isModIntegral_sum _ _ fun j hj ↦ ?_
              rw [Finset.mem_filter, Finset.mem_Icc] at hj
              have hCop3 :=
                ((Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr hj.2).symm).pow_left 2
              simpa [Nat.cast_pow] using (Rat.isModIntegral_one 3).div_natCast
                (pow_ne_zero 2 (by omega)) hCop3
            have hELe : E ≤ 2 * r := by
              have hd33 : kroneckerDelta 3 3 = 1 := by decide
              have hd32 : kroneckerDelta 3 2 = 0 := by decide
              have hmr : min r 1 ≤ r := min_le_left r 1
              have hms : min r 1 ≤ 1 := min_le_right r 1
              dsimp only [E]
              rw [hd33, hd32]
              omega
            exact Rat.qModEq_mul_prime_pow_zero hSqInt hELe
          · have hSqSum := sum_Icc_mul_prime_pow_pred_pow_inv_modEq_zero_small (p := 3) (s := s)
              (b := b) (m := 2) hs
            rw [← hpB] at hSqSum
            have hELe : E ≤ 2 * r + (s - 1) := by
              have hmr : min r s ≤ r := min_le_left r s
              have hd33 : kroneckerDelta 3 3 = 1 := by decide
              have hd32 : kroneckerDelta 3 2 = 0 := by decide
              dsimp only [E]
              rw [hd33, hd32]
              omega
            have hLift := hSqSum.mul_prime_pow_modulus (p := 3) (k := 2 * r) (m := s - 1)
              (by omega)
            exact (hLift.congr rfl (mul_zero _)).of_dvd (pow_dvd_pow 3 hELe)
        have hDiff := (hPart1.sub hPart2).mul_left ((Rat.isModIntegral_intCast _ a).pow 2)
        have hHalf : Rat.IsModIntegral (3 ^ E) (1 / 2 : ℚ) :=
          (Rat.isModIntegral_div_two_pow (M := 3 ^ E) (k := 1) 1
            ((Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr (by decide)).symm.pow_right E)).congr
            (by norm_num)
        push_cast at hRewrite
        exact ((hDiff.congr (by rw [← hRewrite]) (by ring)).mul_left hHalf).congr
          (by ring) (mul_zero _)
      · have hp5 : 5 ≤ p := by
          rcases eq_or_ne p 4 with rfl | _
          · exact absurd hp.out (by decide)
          · omega
        have hLinInt : Rat.IsModIntegral (p ^ E) ((p : ℚ) ^ r * ∑ j ∈ S, ((j : ℚ)⁻¹)) := by
          have hSumInt : Rat.IsModIntegral (p ^ E) (∑ j ∈ S, ((j : ℚ)⁻¹)) := by
            refine Rat.isModIntegral_sum _ _ fun j hj ↦ ?_
            rw [Finset.mem_filter, Finset.mem_Icc] at hj
            have hCop := (hp.out.coprime_iff_not_dvd.mpr hj.2).symm.pow_right E
            simpa using (Rat.isModIntegral_one _).div_natCast (by omega) hCop
          exact ((Rat.isModIntegral_natCast (p ^ E) p).pow r).mul hSumInt
        have hPart1 : Rat.QModEq (p ^ E)
            (((p : ℚ) ^ r * ∑ j ∈ S, ((j : ℚ)⁻¹)) ^ 2) 0 :=
          (hLinInner.pow hLinInt 2).congr rfl (by ring)
        have hSqSum := sum_Icc_mul_prime_pow_pred_sq_inv_modEq_zero (p := p) (s := s) (b := b)
          hp5 hs
        rw [← hpB] at hSqSum
        have hPart2 : Rat.QModEq (p ^ E)
            ((p : ℚ) ^ (2 * r) * ∑ j ∈ S, (((j : ℚ) ^ 2)⁻¹)) 0 := by
          have hELe : E ≤ 2 * r + s := by
            have hmr : min r s ≤ r := min_le_left r s
            have hdp3 : kroneckerDelta p 3 = 0 := kroneckerDelta_of_ne (by omega)
            have hdp2 : kroneckerDelta p 2 = 0 := kroneckerDelta_of_ne (by omega)
            dsimp only [E]
            rw [hdp3, hdp2]
            omega
          have hLift := hSqSum.mul_prime_pow_modulus (p := p) (k := 2 * r) (m := s) (by omega)
          exact (hLift.congr rfl (mul_zero _)).of_dvd (pow_dvd_pow p hELe)
        have hDiff := (hPart1.sub hPart2).mul_left ((Rat.isModIntegral_intCast _ a).pow 2)
        have hCop2 : (2 : ℕ).Coprime (p ^ E) :=
          ((hp.out.coprime_iff_not_dvd.mpr
            (fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_right E
        have hHalf : Rat.IsModIntegral (p ^ E) (1 / 2 : ℚ) :=
          (Rat.isModIntegral_div_two_pow (M := p ^ E) (k := 1) 1 hCop2).congr (by norm_num)
        exact ((hDiff.congr (by rw [← hRewrite]) (by ring)).mul_left hHalf).congr
          (by ring) (mul_zero _)
    have hProdOne : Rat.QModEq (p ^ E)
        (∏ j ∈ S, (1 + (p : ℚ) ^ r * (-(a : ℚ) * ((j : ℚ)⁻¹)))) 1 := by
      have hSum0 := (((Rat.QModEq.refl (p ^ E) 1).add hLinZero).add hQuadZero).add hTailZero
      rw [hProdExpand]
      exact hSum0.congr rfl (by ring)
    have hSignInt : Rat.IsModIntegral (p ^ E) ((-1 : ℚ) ^ ((p - 1) * B)) :=
      ((Rat.isModIntegral_one _).neg).pow _
    exact (hProdOne.mul_left hSignInt).congr rfl (mul_one _)

/-- **Jacobsthal's binomial congruence on natural numbers** (Lemma 2.2 / `\label{l2}`,
`\label{tfangc14}`): for any prime $p$, natural numbers $a, b \in \mathbb{N}$, and positive
integers $r, s \ge 1$ with $p^{s-1} b \le p^{r-1} a$,
$$\binom{p^r a}{p^s b} / \binom{p^{r-1} a}{p^{s-1} b}
  \equiv (-1)^{(p-1) p^{s-1} b}
  \pmod{p^{r + s + \min\{r, s\} - \delta_{p,3} - 2\delta_{p,2}}}.$$ -/
theorem jacobsthal_choose_div_modEq {p r s a b : ℕ} [hp : Fact p.Prime]
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hab : p ^ (s - 1) * b ≤ p ^ (r - 1) * a) :
    Rat.QModEq (p ^ (r + s + min r s - kroneckerDelta p 3 - 2 * kroneckerDelta p 2))
      ((((p ^ r * a).choose (p ^ s * b) : ℕ) : ℚ) /
        (((p ^ (r - 1) * a).choose (p ^ (s - 1) * b) : ℕ) : ℚ))
      ((-1 : ℚ) ^ ((p - 1) * (p ^ (s - 1) * b))) := by
  have hDenPos : 0 < (p ^ (r - 1) * a).choose (p ^ (s - 1) * b) := Nat.choose_pos hab
  have hDenNe0 : Ring.choose ((p : ℤ) ^ (r - 1) * (a : ℤ)) (p ^ (s - 1) * b) ≠ 0 := by
    have hCast : ((p : ℤ) ^ (r - 1) * (a : ℤ)) = (((p ^ (r - 1) * a : ℕ) : ℤ)) := by push_cast; rfl
    rw [hCast, Ring.choose_natCast]
    exact Int.natCast_ne_zero.mpr (Nat.ne_of_gt hDenPos)
  have hRes := jacobsthal_ringChoose_div_modEq (p := p) (r := r) (s := s) (b := b) (a : ℤ)
    hr hs hDenNe0
  have hCastNum : ((Ring.choose ((p : ℤ) ^ r * (a : ℤ)) (p ^ s * b) : ℤ) : ℚ) =
      (((p ^ r * a).choose (p ^ s * b) : ℕ) : ℚ) := by
    have hC : ((p : ℤ) ^ r * (a : ℤ)) = (((p ^ r * a : ℕ) : ℤ)) := by push_cast; rfl
    rw [hC, Ring.choose_natCast, Int.cast_natCast]
  have hCastDen : ((Ring.choose ((p : ℤ) ^ (r - 1) * (a : ℤ)) (p ^ (s - 1) * b) : ℤ) : ℚ) =
      (((p ^ (r - 1) * a).choose (p ^ (s - 1) * b) : ℕ) : ℚ) := by
    have hC : ((p : ℤ) ^ (r - 1) * (a : ℤ)) = (((p ^ (r - 1) * a : ℕ) : ℤ)) := by push_cast; rfl
    rw [hC, Ring.choose_natCast, Int.cast_natCast]
  rwa [hCastNum, hCastDen] at hRes

end Papers.arxiv_2103_05830
