module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, "Des crit\`eres de
   transcendance inspir\'es par un texte de kolberg dat\'e de 1962. II", arXiv:2104.12196,
   https://arxiv.org/abs/2104.12196. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Associated Sequences and Formal Exponential Generating Function Substitution

This module formalizes the reciprocal triangular transforms between an original exponential
generating function (EGF) sequence $u : \mathbb{N} \to R$ and its associated sequence
$v : \mathbb{N} \to R$, together with the formal power series substitution identity
$H(X e^{-X}) = G(X)$, following Labib Haddad's `arXiv:2104.12196`
(`main.tex`, lines 195–213).

## Main declarations

* `Papers.arxiv_2104_12196.associatedToOrigSeq`,
  `Papers.arxiv_2104_12196.origToAssociatedSeq`: reciprocal triangular transforms recovering
  $u_n = \sum_{m=1}^{n} \binom{n-1}{m-1} n^{n-m} v_m$ and sending
  $v_n = \sum_{m=1}^{n} \binom{n}{m} (-m)^{n-m} u_m$ ($n \ge 1$, $u_0 = v_0$) over any commutative
  ring $R$.
* `Papers.arxiv_2104_12196.associatedToOrigSeq_origToAssociatedSeq`,
  `Papers.arxiv_2104_12196.origToAssociatedSeq_associatedToOrigSeq`,
  `Papers.arxiv_2104_12196.associatedToOrigSeq_eq_iff`,
  `Papers.arxiv_2104_12196.origAssociatedLinearEquiv`: exact mutual inversion and $R$-linear
  equivalence `(ℕ → R) ≃ₗ[R] (ℕ → R)`.
* `Papers.arxiv_2104_12196.associatedToOrigSeq_single_one`: specialization to the basis sequence
  $v_k = \delta_{k,1}$, producing $u_0 = 0$ and $u_n = n^{n-1}$ ($n \ge 1$).
* `Papers.arxiv_2104_12196.mulExpNegSeries`,
  `Papers.arxiv_2104_12196.subst_mulExpNegSeries_egf`,
  `Papers.arxiv_2104_12196.subst_mulExpNegSeries_egf_associated`: the substitution series
  $X e^{-X}$ and the formal identity $H(X e^{-X}) = G(X)$ on `PowerSeries.egf` over any
  $\mathbb{Q}$-algebra $R$.

## Source correspondence

* `main.tex`, Section *La notion de série associée*
  (lines 195–213):
  - Reciprocity formulas ($u_n$ in terms of $v_m$ and $v_n$ in terms of $u_m$ with factor
    $(-m)^{n-m}$): `associatedToOrigSeq`, `origToAssociatedSeq`,
    `associatedToOrigSeq_origToAssociatedSeq`, `origToAssociatedSeq_associatedToOrigSeq`,
    `associatedToOrigSeq_eq_iff`, `origAssociatedLinearEquiv`.
  - Formal EGF substitution $G(t) = H(t e^{-t})$: `mulExpNegSeries`,
    `subst_mulExpNegSeries_egf`, `subst_mulExpNegSeries_egf_associated`.

## Formalization Notes

None. (The reciprocity formula uses the corrected factor $(-m)^{n-m}$ noted on line 212 of
`main.tex`.)
-/

namespace Papers.arxiv_2104_12196

@[expose] public section

open Finset

section SequenceReciprocity

variable {R : Type*} [CommRing R]

/-- Recover the original EGF sequence $u$ from its associated sequence $v : \mathbb{N} \to R$
via $u_0 = v_0$ and $u_n = \sum_{m=1}^{n} \binom{n-1}{m-1} n^{n-m} v_m$ for $n \ge 1$. -/
def associatedToOrigSeq (v : ℕ → R) (n : ℕ) : R :=
  if n = 0 then v 0
  else ∑ m ∈ Icc 1 n, ((n - 1).choose (m - 1) : R) * (n : R) ^ (n - m) * v m

/-- Definitional unfolding of `associatedToOrigSeq`. -/
theorem associatedToOrigSeq_def (v : ℕ → R) (n : ℕ) :
    associatedToOrigSeq v n =
      if n = 0 then v 0
      else ∑ m ∈ Icc 1 n, ((n - 1).choose (m - 1) : R) * (n : R) ^ (n - m) * v m := by rfl

/-- Transform an EGF sequence $u : \mathbb{N} \to R$ into its associated sequence $v$ via
$v_0 = u_0$ and $v_n = \sum_{m=1}^{n} \binom{n}{m} (-m)^{n-m} u_m$ for $n \ge 1$. -/
def origToAssociatedSeq (u : ℕ → R) (n : ℕ) : R :=
  if n = 0 then u 0
  else ∑ m ∈ Icc 1 n, (n.choose m : R) * (-(m : R)) ^ (n - m) * u m

/-- Definitional unfolding of `origToAssociatedSeq`. -/
theorem origToAssociatedSeq_def (u : ℕ → R) (n : ℕ) :
    origToAssociatedSeq u n =
      if n = 0 then u 0
      else ∑ m ∈ Icc 1 n, (n.choose m : R) * (-(m : R)) ^ (n - m) * u m := by rfl

@[simp, grind =]
theorem associatedToOrigSeq_zero (v : ℕ → R) : associatedToOrigSeq v 0 = v 0 := by
  simp [associatedToOrigSeq_def]

theorem associatedToOrigSeq_of_ne_zero (v : ℕ → R) {n : ℕ} (hn : n ≠ 0) :
    associatedToOrigSeq v n =
      ∑ m ∈ Icc 1 n, ((n - 1).choose (m - 1) : R) * (n : R) ^ (n - m) * v m := by
  rw [associatedToOrigSeq_def, ite_eq_right hn]

theorem associatedToOrigSeq_succ (v : ℕ → R) (n : ℕ) :
    associatedToOrigSeq v (n + 1) =
      ∑ m ∈ Icc 1 (n + 1), (n.choose (m - 1) : R) * ((n : R) + 1) ^ (n + 1 - m) * v m := by
  rw [associatedToOrigSeq_of_ne_zero v (Nat.add_one_ne_zero n), Nat.add_sub_cancel]
  push_cast
  rfl

@[simp]
theorem associatedToOrigSeq_one (v : ℕ → R) : associatedToOrigSeq v 1 = v 1 := by
  rw [associatedToOrigSeq_of_ne_zero v one_ne_zero]
  simp

@[simp, grind =]
theorem origToAssociatedSeq_zero (u : ℕ → R) : origToAssociatedSeq u 0 = u 0 := by
  simp [origToAssociatedSeq_def]

theorem origToAssociatedSeq_of_ne_zero (u : ℕ → R) {n : ℕ} (hn : n ≠ 0) :
    origToAssociatedSeq u n =
      ∑ m ∈ Icc 1 n, (n.choose m : R) * (-(m : R)) ^ (n - m) * u m := by
  rw [origToAssociatedSeq_def, ite_eq_right hn]

theorem origToAssociatedSeq_succ (u : ℕ → R) (n : ℕ) :
    origToAssociatedSeq u (n + 1) =
      ∑ m ∈ Icc 1 (n + 1), ((n + 1).choose m : R) * (-(m : R)) ^ (n + 1 - m) * u m :=
  origToAssociatedSeq_of_ne_zero u (Nat.add_one_ne_zero n)

@[simp]
theorem origToAssociatedSeq_one (u : ℕ → R) : origToAssociatedSeq u 1 = u 1 := by
  rw [origToAssociatedSeq_of_ne_zero u one_ne_zero]
  simp

/-- `associatedToOrigSeq` preserves the zero sequence. -/
theorem associatedToOrigSeq_zero_seq : associatedToOrigSeq (0 : ℕ → R) = 0 := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · simp [associatedToOrigSeq_of_ne_zero _ hn]

/-- `associatedToOrigSeq` is additive. -/
theorem associatedToOrigSeq_add (v₁ v₂ : ℕ → R) :
    associatedToOrigSeq (v₁ + v₂) = associatedToOrigSeq v₁ + associatedToOrigSeq v₂ := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · simp only [Pi.add_apply, associatedToOrigSeq_of_ne_zero _ hn, mul_add, sum_add_distrib]

/-- `associatedToOrigSeq` commutes with negation. -/
theorem associatedToOrigSeq_neg (v : ℕ → R) :
    associatedToOrigSeq (-v) = -associatedToOrigSeq v := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · simp only [Pi.neg_apply, associatedToOrigSeq_of_ne_zero _ hn, mul_neg, sum_neg_distrib]

/-- `associatedToOrigSeq` commutes with subtraction. -/
theorem associatedToOrigSeq_sub (v₁ v₂ : ℕ → R) :
    associatedToOrigSeq (v₁ - v₂) = associatedToOrigSeq v₁ - associatedToOrigSeq v₂ := by
  rw [sub_eq_add_neg, associatedToOrigSeq_add, associatedToOrigSeq_neg, ← sub_eq_add_neg]

/-- `associatedToOrigSeq` is $R$-homogeneous. -/
theorem associatedToOrigSeq_smul (c : R) (v : ℕ → R) :
    associatedToOrigSeq (c • v) = c • associatedToOrigSeq v := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · simp only [Pi.smul_apply, smul_eq_mul, associatedToOrigSeq_of_ne_zero _ hn, mul_sum]
    refine sum_congr rfl fun m _ ↦ by ring

/-- `origToAssociatedSeq` preserves the zero sequence. -/
theorem origToAssociatedSeq_zero_seq : origToAssociatedSeq (0 : ℕ → R) = 0 := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · simp [origToAssociatedSeq_of_ne_zero _ hn]

/-- `origToAssociatedSeq` is additive. -/
theorem origToAssociatedSeq_add (u₁ u₂ : ℕ → R) :
    origToAssociatedSeq (u₁ + u₂) = origToAssociatedSeq u₁ + origToAssociatedSeq u₂ := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · simp only [Pi.add_apply, origToAssociatedSeq_of_ne_zero _ hn, mul_add, sum_add_distrib]

/-- `origToAssociatedSeq` commutes with negation. -/
theorem origToAssociatedSeq_neg (u : ℕ → R) :
    origToAssociatedSeq (-u) = -origToAssociatedSeq u := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · simp only [Pi.neg_apply, origToAssociatedSeq_of_ne_zero _ hn, mul_neg, sum_neg_distrib]

/-- `origToAssociatedSeq` commutes with subtraction. -/
theorem origToAssociatedSeq_sub (u₁ u₂ : ℕ → R) :
    origToAssociatedSeq (u₁ - u₂) = origToAssociatedSeq u₁ - origToAssociatedSeq u₂ := by
  rw [sub_eq_add_neg, origToAssociatedSeq_add, origToAssociatedSeq_neg, ← sub_eq_add_neg]

/-- `origToAssociatedSeq` is $R$-homogeneous. -/
theorem origToAssociatedSeq_smul (c : R) (u : ℕ → R) :
    origToAssociatedSeq (c • u) = c • origToAssociatedSeq u := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · simp only [Pi.smul_apply, smul_eq_mul, origToAssociatedSeq_of_ne_zero _ hn, mul_sum]
    refine sum_congr rfl fun m _ ↦ by ring

/-- Ring homomorphisms commute with `associatedToOrigSeq`. -/
theorem map_associatedToOrigSeq {S : Type*} [CommRing S] (f : R →+* S) (v : ℕ → R) (n : ℕ) :
    f (associatedToOrigSeq v n) = associatedToOrigSeq (f ∘ v) n := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [associatedToOrigSeq_of_ne_zero _ hn]

/-- Ring homomorphisms commute with `origToAssociatedSeq`. -/
theorem map_origToAssociatedSeq {S : Type*} [CommRing S] (f : R →+* S) (u : ℕ → R) (n : ℕ) :
    f (origToAssociatedSeq u n) = origToAssociatedSeq (f ∘ u) n := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [origToAssociatedSeq_of_ne_zero _ hn]

private lemma nat_mul_choose_mul_choose_eq {n k j : ℕ} (hk : 1 ≤ k) (hkj : k + j ≤ n) :
    n * (n - 1).choose (k + j - 1) * (k + j).choose k =
      (k + j) * n.choose k * (n - k).choose j := by
  have h1 : n * (n - 1).choose (k + j - 1) = (k + j) * n.choose (k + j) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (k + j - 1)
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
    linarith [h]
  have h2 : n.choose (k + j) * (k + j).choose k = n.choose k * (n - k).choose j := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul (n := n) (k := k + j) (s := k) (Nat.le_add_right k j)
  calc
    n * (n - 1).choose (k + j - 1) * (k + j).choose k
        = (k + j) * (n.choose (k + j) * (k + j).choose k) := by rw [h1, mul_assoc]
    _ = (k + j) * n.choose k * (n - k).choose j := by rw [h2, mul_assoc]

private lemma int_reciprocity_kernel {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ j ∈ range (n - k + 1),
      ((n - 1).choose (k + j - 1) : ℤ) * (n : ℤ) ^ (n - (k + j)) *
        ((k + j).choose k : ℤ) * (-(k : ℤ)) ^ j =
      if k = n then (1 : ℤ) else 0 := by
  have hn0 : (n : ℤ) ≠ 0 := by omega
  refine mul_left_cancel₀ hn0 ?_
  have hbinom : ∀ m : ℕ,
      ∑ j ∈ range (m + 1), (m.choose j : ℤ) * (n : ℤ) ^ (m - j) * (-(k : ℤ)) ^ j =
        ((n : ℤ) - (k : ℤ)) ^ m := fun m ↦ by
    have h := add_pow (-(k : ℤ)) (n : ℤ) m
    rw [show (-(k : ℤ)) + (n : ℤ) = (n : ℤ) - (k : ℤ) by ring] at h
    rw [h]
    refine sum_congr rfl fun j _ ↦ by ring
  have hmul :
      (n : ℤ) * ∑ j ∈ range (n - k + 1),
          ((n - 1).choose (k + j - 1) : ℤ) * (n : ℤ) ^ (n - (k + j)) *
            ((k + j).choose k : ℤ) * (-(k : ℤ)) ^ j =
        (n.choose k : ℤ) * ∑ j ∈ range (n - k + 1),
          ((k : ℤ) + (j : ℤ)) * ((n - k).choose j : ℤ) *
            (n : ℤ) ^ (n - k - j) * (-(k : ℤ)) ^ j := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n - k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hid : (n : ℤ) * ((n - 1).choose (k + j - 1) : ℤ) * ((k + j).choose k : ℤ) =
        ((k : ℤ) + (j : ℤ)) * (n.choose k : ℤ) * ((n - k).choose j : ℤ) := by
      exact_mod_cast nat_mul_choose_mul_choose_eq hk1 (by omega)
    rw [show n - (k + j) = n - k - j by omega]
    linear_combination ((n : ℤ) ^ (n - k - j) * (-(k : ℤ)) ^ j) * hid
  rw [hmul]
  rcases eq_or_lt_of_le hkn with rfl | hklt
  · simp
  · rw [ite_eq_right hklt.ne]
    set m : ℕ := n - k - 1
    have hnk : n - k = m + 1 := by omega
    have hsplit :
        ∑ j ∈ range (n - k + 1),
            ((k : ℤ) + (j : ℤ)) * ((n - k).choose j : ℤ) *
              (n : ℤ) ^ (n - k - j) * (-(k : ℤ)) ^ j =
          (k : ℤ) * ∑ j ∈ range (n - k + 1),
              ((n - k).choose j : ℤ) * (n : ℤ) ^ (n - k - j) * (-(k : ℤ)) ^ j +
            ∑ j ∈ range (n - k + 1),
              (j : ℤ) * ((n - k).choose j : ℤ) * (n : ℤ) ^ (n - k - j) * (-(k : ℤ)) ^ j := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ by ring
    have hpart2 :
        ∑ j ∈ range (n - k + 1),
            (j : ℤ) * ((n - k).choose j : ℤ) * (n : ℤ) ^ (n - k - j) * (-(k : ℤ)) ^ j =
          ((n - k : ℕ) : ℤ) * (-(k : ℤ)) *
            ∑ j ∈ range (m + 1), (m.choose j : ℤ) * (n : ℤ) ^ (m - j) * (-(k : ℤ)) ^ j := by
      rw [hnk, sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      have hch : ((j + 1 : ℕ) : ℤ) * ((m + 1).choose (j + 1) : ℤ) =
          ((m + 1 : ℕ) : ℤ) * (m.choose j : ℤ) := by
        exact_mod_cast (mul_comm (j + 1) _).trans (Nat.add_one_mul_choose_eq m j).symm
      rw [Nat.succ_sub_succ_eq_sub, pow_succ']
      linear_combination ((n : ℤ) ^ (m - j) * (-(k : ℤ)) * (-(k : ℤ)) ^ j) * hch
    rw [hsplit, hbinom (n - k), hpart2, hbinom m, hnk, pow_succ']
    have hcast : ((m + 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
    rw [hcast]
    ring

/-- Left inverse relation: `associatedToOrigSeq (origToAssociatedSeq u) = u` over any
commutative ring $R$. -/
@[simp]
theorem associatedToOrigSeq_origToAssociatedSeq (u : ℕ → R) :
    associatedToOrigSeq (origToAssociatedSeq u) = u := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · rw [associatedToOrigSeq_of_ne_zero _ hn]
    have hstep :
        ∑ m ∈ Icc 1 n, ((n - 1).choose (m - 1) : R) * (n : R) ^ (n - m) *
            origToAssociatedSeq u m =
          ∑ m ∈ Icc 1 n, ∑ k ∈ Icc 1 m,
            (((n - 1).choose (m - 1) : R) * (n : R) ^ (n - m) *
              ((m.choose k : R) * (-(k : R)) ^ (m - k))) * u k := by
      refine sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
      rw [origToAssociatedSeq_of_ne_zero u (by omega), mul_sum]
      refine sum_congr rfl fun k _ ↦ by ring
    let g : ℕ → ℕ → R := fun m k ↦
      (((n - 1).choose (m - 1) : R) * (n : R) ^ (n - m) *
        ((m.choose k : R) * (-(k : R)) ^ (m - k))) * u k
    have hswap :
        ∑ m ∈ Icc 1 n, ∑ k ∈ Icc 1 m, g m k =
          ∑ k ∈ Icc 1 n, ∑ j ∈ range (n - k + 1), g (k + j) k := by
      have h1 : ∀ m ∈ Icc 1 n, ∑ k ∈ Icc 1 m, g m k =
          ∑ k ∈ Icc 1 n, if k ≤ m then g m k else 0 := fun m hm ↦ by
        have hmn : m ≤ n := (mem_Icc.mp hm).2
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext k
        simp only [mem_Icc, mem_filter]
        omega
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hkn : k ≤ n := (mem_Icc.mp hk).2
      rw [← sum_filter, show (Icc 1 n).filter (k ≤ ·) = Ico k (n + 1) by
        ext m; simp only [mem_filter, mem_Icc, mem_Ico]; omega, sum_Ico_eq_sum_range,
        show n + 1 - k = n - k + 1 by omega]
    rw [hstep]
    change ∑ m ∈ Icc 1 n, ∑ k ∈ Icc 1 m, g m k = u n
    rw [hswap]
    have hcoeff : ∀ k ∈ Icc 1 n,
        ∑ j ∈ range (n - k + 1), g (k + j) k = (if k = n then (1 : R) else 0) * u k := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hkn : k ≤ n := (mem_Icc.mp hk).2
      simp only [g, ← sum_mul]
      congr 1
      have hker := congrArg (Int.castRingHom R) (int_reciprocity_kernel hk1 hkn)
      simpa [apply_ite, mul_assoc] using hker
    rw [sum_congr rfl hcoeff]
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_eq_single n (fun k _ hkn ↦ ite_eq_right hkn) fun hnin ↦
      absurd (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn, le_rfl⟩) hnin]
    simp

/-- Unitriangular injectivity of `associatedToOrigSeq` over any commutative ring. -/
theorem associatedToOrigSeq_injective :
    Function.Injective (associatedToOrigSeq (R := R)) := by
  intro v₁ v₂ h
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · simpa using congrFun h 0
    · have hk := congrFun h (k + 1)
      rw [associatedToOrigSeq_succ, associatedToOrigSeq_succ,
        show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
          ext m; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp), sum_insert (by simp)] at hk
      simp only [Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_self, pow_zero] at hk
      have hrest :
          ∑ m ∈ Icc 1 k, (k.choose (m - 1) : R) * ((k : R) + 1) ^ (k + 1 - m) * v₁ m =
            ∑ m ∈ Icc 1 k, (k.choose (m - 1) : R) * ((k : R) + 1) ^ (k + 1 - m) * v₂ m := by
        refine sum_congr rfl fun m hm ↦ ?_
        have hmle : m < k + 1 := Nat.lt_succ_of_le (mem_Icc.mp hm).2
        rw [ih m hmle]
      exact add_right_cancel (hk.trans (by rw [hrest]))

/-- Right inverse relation: `origToAssociatedSeq (associatedToOrigSeq v) = v` over any
commutative ring $R$. -/
@[simp]
theorem origToAssociatedSeq_associatedToOrigSeq (v : ℕ → R) :
    origToAssociatedSeq (associatedToOrigSeq v) = v :=
  associatedToOrigSeq_injective (associatedToOrigSeq_origToAssociatedSeq (associatedToOrigSeq v))

/-- Injectivity of `origToAssociatedSeq` over any commutative ring. -/
theorem origToAssociatedSeq_injective :
    Function.Injective (origToAssociatedSeq (R := R)) := by
  intro u₁ u₂ h
  simpa using congrArg associatedToOrigSeq h

/-- Equivalence characterizing associated sequence pairs over any commutative ring. -/
theorem associatedToOrigSeq_eq_iff {u v : ℕ → R} :
    u = associatedToOrigSeq v ↔ v = origToAssociatedSeq u := by
  constructor
  · rintro rfl
    exact (origToAssociatedSeq_associatedToOrigSeq v).symm
  · rintro rfl
    exact (associatedToOrigSeq_origToAssociatedSeq u).symm

/-- On the coordinate basis sequence $v_k = \delta_{k,1}$, `associatedToOrigSeq`
produces the Cayley tree coefficients $u_0 = 0$ and $u_n = n^{n-1}$ ($n \ge 1$). -/
theorem associatedToOrigSeq_single_one (n : ℕ) :
    associatedToOrigSeq (fun k ↦ if k = 1 then (1 : R) else 0) n =
      if n = 0 then 0 else (n : R) ^ (n - 1) := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [associatedToOrigSeq_of_ne_zero _ hn, ite_eq_right hn]
    rw [sum_eq_single 1]
    · simp
    · intro m _ hm
      simp [hm]
    · intro h1
      exact absurd (mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hn⟩) h1

end SequenceReciprocity

/-- The $R$-linear equivalence `(ℕ → R) ≃ₗ[R] (ℕ → R)` given forward by
`origToAssociatedSeq` and backward by `associatedToOrigSeq`. -/
def origAssociatedLinearEquiv (R : Type*) [CommRing R] : (ℕ → R) ≃ₗ[R] (ℕ → R) where
  toFun := origToAssociatedSeq
  invFun := associatedToOrigSeq
  map_add' := origToAssociatedSeq_add
  map_smul' := origToAssociatedSeq_smul
  left_inv := associatedToOrigSeq_origToAssociatedSeq
  right_inv := origToAssociatedSeq_associatedToOrigSeq

@[simp]
theorem origAssociatedLinearEquiv_apply {R : Type*} [CommRing R] (u : ℕ → R) :
    origAssociatedLinearEquiv R u = origToAssociatedSeq u := by rfl

@[simp]
theorem origAssociatedLinearEquiv_symm_apply {R : Type*} [CommRing R] (v : ℕ → R) :
    (origAssociatedLinearEquiv R).symm v = associatedToOrigSeq v := by rfl

section MulExpNegSeries

/-- The formal power series $X e^{-X} = \sum_{j=0}^{\infty} \frac{(-1)^j}{j!} X^{j+1}$
over a $\mathbb{Q}$-algebra $R$. -/
noncomputable def mulExpNegSeries (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  PowerSeries.X * PowerSeries.rescale (-1 : R) (PowerSeries.exp R)

/-- Definitional unfolding of `mulExpNegSeries`. -/
theorem mulExpNegSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    mulExpNegSeries R = PowerSeries.X * PowerSeries.rescale (-1 : R) (PowerSeries.exp R) := by
  rfl

@[simp]
theorem constantCoeff_mulExpNegSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.constantCoeff (mulExpNegSeries R) = 0 := by
  simp [mulExpNegSeries_def]

@[simp]
theorem coeff_mulExpNegSeries_succ {R : Type*} [CommRing R] [Algebra ℚ R] (j : ℕ) :
    PowerSeries.coeff (j + 1) (mulExpNegSeries R) =
      algebraMap ℚ R ((-1 : ℚ) ^ j / (j.factorial : ℚ)) := by
  rw [mulExpNegSeries_def, ← pow_one (PowerSeries.X : PowerSeries R),
    PowerSeries.coeff_X_pow_mul' _ 1 (j + 1), ite_eq_left (Nat.le_add_left 1 j),
    Nat.add_sub_cancel, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div]
  have hneg : (-1 : R) ^ j = algebraMap ℚ R ((-1 : ℚ) ^ j) := by simp
  rw [hneg, ← map_mul, div_eq_mul_inv]

/-- `mulExpNegSeries R` has zero constant term and therefore satisfies `PowerSeries.HasSubst`. -/
theorem hasSubst_mulExpNegSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.HasSubst (mulExpNegSeries R) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_mulExpNegSeries R)

/-- Exact power formula $(X e^{-X})^m = X^m e^{-m X}$ in $R\llbracket X\rrbracket$. -/
theorem pow_mulExpNegSeries {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ) :
    mulExpNegSeries R ^ m =
      PowerSeries.X ^ m * PowerSeries.rescale (-(m : R)) (PowerSeries.exp R) := by
  rw [mulExpNegSeries_def, mul_pow]
  congr 1
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ, ih, PowerSeries.exp_mul_exp_eq_exp_add, Nat.cast_add_one, neg_add]

/-- Formal substitution of $X e^{-X}$ into the exponential generating function of $u$ gives the
exponential generating function of `origToAssociatedSeq u`: $H(X e^{-X}) = G(X)$. -/
@[simp]
theorem subst_mulExpNegSeries_egf {R : Type*} [CommRing R] [Algebra ℚ R] (u : ℕ → R) :
    (PowerSeries.egf u).subst (mulExpNegSeries R) = PowerSeries.egf (origToAssociatedSeq u) := by
  ext n
  rw [PowerSeries.coeff_subst' (hasSubst_mulExpNegSeries R), PowerSeries.coeff_egf]
  have hvanish : ∀ m : ℕ, m ∉ range (n + 1) →
      PowerSeries.coeff m (PowerSeries.egf u) •
        PowerSeries.coeff n (mulExpNegSeries R ^ m) = 0 := by
    intro m hm
    have hgt : ¬ m ≤ n := by simpa [mem_range, Nat.lt_succ_iff] using hm
    rw [pow_mulExpNegSeries, PowerSeries.coeff_X_pow_mul', ite_eq_right hgt, smul_zero]
  have hsupp : Function.support
      (fun m : ℕ ↦ PowerSeries.coeff m (PowerSeries.egf u) •
        PowerSeries.coeff n (mulExpNegSeries R ^ m)) ⊆ ↑(range (n + 1)) := by
    intro m hm
    by_contra hnin
    exact hm (hvanish m hnin)
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  rcases n with _ | n
  · simp [PowerSeries.coeff_egf]
  · set N : ℕ := n + 1
    rw [sum_range_succ', pow_zero, show (1 : PowerSeries R) = PowerSeries.C 1 from rfl,
      PowerSeries.coeff_C, ite_eq_right (Nat.add_one_ne_zero n), smul_zero, add_zero]
    have hsum :
        ∑ x ∈ range N,
            PowerSeries.coeff (x + 1) (PowerSeries.egf u) •
              PowerSeries.coeff N (mulExpNegSeries R ^ (x + 1)) =
          ∑ m ∈ Icc 1 N,
            PowerSeries.coeff m (PowerSeries.egf u) * PowerSeries.coeff N (mulExpNegSeries R ^ m) :=
      sum_nbij' (· + 1) (· - 1)
        (fun x hx ↦ mem_Icc.mpr ⟨Nat.le_add_left 1 x, Nat.succ_le_of_lt (mem_range.mp hx)⟩)
        (fun m hm ↦ mem_range.mpr (by have := mem_Icc.mp hm; omega))
        (fun x _ ↦ Nat.add_sub_cancel x 1)
        (fun m hm ↦ Nat.sub_add_cancel (mem_Icc.mp hm).1)
        (fun x _ ↦ by rw [smul_eq_mul])
    rw [hsum, origToAssociatedSeq_of_ne_zero u (Nat.add_one_ne_zero n), mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hmle : m ≤ N := (mem_Icc.mp hm).2
    rw [pow_mulExpNegSeries, PowerSeries.coeff_X_pow_mul', ite_eq_left hmle,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_egf]
    simp only [one_div]
    have hq : ((m.factorial : ℚ)⁻¹) * (((N - m).factorial : ℚ)⁻¹) =
        ((N.factorial : ℚ)⁻¹) * (N.choose m : ℚ) := by
      have hfac := Nat.choose_mul_factorial_mul_factorial hmle
      have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hnm0 : ((N - m).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - m))
      have hN0 : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      have hq' : (N.choose m : ℚ) * (m.factorial : ℚ) * ((N - m).factorial : ℚ) =
          (N.factorial : ℚ) := by
        exact_mod_cast hfac
      field_simp [hm0, hnm0, hN0]
      linarith [hq']
    have hqR := congrArg (algebraMap ℚ R) hq
    simp only [map_mul, map_natCast] at hqR
    linear_combination (u m * (-(m : R)) ^ (N - m)) * hqR

/-- Reciprocal formal identity: substituting $X e^{-X}$ into the EGF of
`associatedToOrigSeq v` recovers the EGF of $v$. -/
theorem subst_mulExpNegSeries_egf_associated {R : Type*} [CommRing R] [Algebra ℚ R]
    (v : ℕ → R) :
    (PowerSeries.egf (associatedToOrigSeq v)).subst (mulExpNegSeries R) = PowerSeries.egf v := by
  rw [subst_mulExpNegSeries_egf, origToAssociatedSeq_associatedToOrigSeq]

end MulExpNegSeries

end

end Papers.arxiv_2104_12196
