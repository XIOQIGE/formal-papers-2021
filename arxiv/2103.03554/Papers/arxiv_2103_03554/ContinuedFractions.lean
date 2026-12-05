module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirali Kadyrov, Nurdaulet Shynarbek,
   Alibek Orynbassar, "On the solutions of second order difference equations with variable
   coefficients", arXiv:2103.03554v2, https://arxiv.org/abs/2103.03554. Original paper
   copyright (c) 2021-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2103_03554.ShiftFactorization

import PaperLib.Algebra.ContinuedFractions.Pincherle
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.ConvergentsEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Continued Fraction Factorization and Generalized Continued Fraction Approximants

Formalization of Lemma 1.4 (`\label{eqn:dandc}`), Section 2 Theorem 2.2 (`\label{thm:convergents}`)
on generalized continued fraction convergents and difference-equation continuants $A_n, B_n$, and
the Section 4 approximant recurrences from S. Kadyrov, N. Shynarbek, and A. Orynbassar, *On the
solutions of second order difference equations with variable coefficients*
(`arXiv:2103.03554v2`, 2024-02-01, `interacttfssample.tex`), using
Mathlib's canonical `GenContFract` carrier together with a tail-dominance criterion proving
coincidence of recursive (`GenContFract.convs`) and direct (`GenContFract.convs'`) convergents.

## Main declarations

* `Papers.«arxiv-2103.03554».revCFSeq`, `Papers.«arxiv-2103.03554».revCF`:
  reversed finite `GenContFract` representing
  `b_n + a_n / (b_{n-1} + ... + a_1 / d_1)`.
* `Papers.«arxiv-2103.03554».cfDenSeq`, `Papers.«arxiv-2103.03554».cfNumSeq`:
  the sequences `(d_n)` and `(c_n)` defined by `\eqref{eqn:dandc}`.
* `Papers.«arxiv-2103.03554».cfSeq_factorization`,
  `Papers.«arxiv-2103.03554».cfSeq_factorization_complex`:
  Lemma 1.4 (`\label{eqn:dandc}`) over any field `K` and over `ℂ`.
* `Papers.«arxiv-2103.03554».eq_cfSeq_of_factorization`,
  `Papers.«arxiv-2103.03554».ne_zero_of_factorization`:
  uniqueness of `(c_n), (d_n)` from `d_1` and non-vanishing when `a_n ≠ 0`.
* `Papers.«arxiv-2103.03554».genContFractOfSeq`,
  `Papers.«arxiv-2103.03554».approxNumSeq`, `Papers.«arxiv-2103.03554».approxDenSeq`:
  canonical `GenContFract K` associated to sequences `(a_n)` and `(b_n)` and its continuants
  `A_n, B_n` (`n ≥ -1`), satisfying the difference-equation recurrences `\eqref{eqn:difference}`.
* `Papers.«arxiv-2103.03554».eq_approxNumSeq_of_recurrence`,
  `Papers.«arxiv-2103.03554».eq_approxDenSeq_of_recurrence`,
  `Papers.«arxiv-2103.03554».approxDenSeq_ne_zero_of_ne_zero`,
  `Papers.«arxiv-2103.03554».genContFractOfSeq_convs_eq_convs'_of_ne_zero`,
  `Papers.«arxiv-2103.03554».convergents_eq_approxNum_div_approxDen`,
  `Papers.«arxiv-2103.03554».convergents_eq_approxNum_div_approxDen_forall`,
  `Papers.«arxiv-2103.03554».convergents_eq_approxNum_div_approxDen_intCast`:
  Section 2 Theorem 2.2 (`\label{thm:convergents}`), establishing uniqueness of `A_n, B_n`,
  denominator non-vanishing under nested non-vanishing of continued fraction denominators, and
  `A_n / B_n = (genContFractOfSeq a b).convs' n` over any field `K` (and for `ℤ` sequences cast to
  `ℝ`).
* `Papers.«arxiv-2103.03554».genContFractOfSeq_convs_eq_convs'`:
  equivalence of `convs` and `convs'` under the Pringsheim/Worpitzky-type bound
  `4 * |a (k + 2)| ≤ b (k + 1) * b (k + 2)` with `0 < b (k + 1)`.

## Source correspondence

From `interacttfssample.tex` (`arXiv:2103.03554v2`, 2024-02-01):

* Non-vanishing remark (line 114): `ne_zero_of_factorization`, `cfDenSeq_add_two`.
* Lemma 1.4 (`\label{eqn:dandc}`, lines 114–123): `revCFSeq`, `revCF`, `cfDenSeq`, `cfNumSeq`,
  `cfSeq_factorization`, `cfSeq_factorization_complex`.
* Section 2 Preliminaries & Theorem 2.2 (`\label{thm:convergents}`, lines 165–203):
  `eq_approxNumSeq_of_recurrence`, `eq_approxDenSeq_of_recurrence`,
  `approxDenSeq_ne_zero_of_ne_zero`, `genContFractOfSeq_convs_eq_convs'_of_ne_zero`,
  `convergents_eq_approxNum_div_approxDen`, `convergents_eq_approxNum_div_approxDen_forall`,
  `convergents_eq_approxNum_div_approxDen_intCast`.
* Section 4 approximants `A_n, B_n` (line 256): `genContFractOfSeq`, `approxNumSeq`,
  `approxDenSeq`, `approxNumSeq_recurrence`, `approxDenSeq_recurrence`.

## Source notes

None for the statements formalized here; note that line 114 writes `d_n ≠ 0 for n ≥ 0` where
`(d_n)` is indexed for `n ≥ 1`, and lines 171–176 introduce convergent notation `A_n / B_n` as a
fraction assumed in lowest terms whereas Theorem 2.2 (`\label{thm:convergents}`, lines 179–188)
defines `A_n, B_n` directly via `\eqref{eqn:difference}` (which agrees as a ratio `A_n / B_n`
even without coprimality). In addition, lines 198–202 substitute `b_n + a_{n+1}/b_{n+1}` directly
into the continuant recurrence; in Lean this step is justified rigorously via
`GenContFract.squashGCF` and `GenContFract.convs_eq_convs'_of_ne_zero`.
-/

public section

namespace Papers.arxiv_2103_03554

section SequenceDefs

variable {K : Type*}

/-! ### Finite continued fraction construction (Lemma 1.4) -/

/-- Reversed finite stream of partial numerator/denominator pairs for the nested fraction of depth
`n` in `\eqref{eqn:dandc}`:
`revCFSeq a b d₁ 1 = [(a 1, d₁)]`,
`revCFSeq a b d₁ (k + 2) = (a (k + 2), b (k + 1)) :: revCFSeq a b d₁ (k + 1)`. -/
def revCFSeq (a b : ℕ → K) (d₁ : K) : ℕ → Stream'.Seq (GenContFract.Pair K)
  | 0 => Stream'.Seq.nil
  | 1 => Stream'.Seq.cons ⟨a 1, d₁⟩ Stream'.Seq.nil
  | k + 2 => Stream'.Seq.cons ⟨a (k + 2), b (k + 1)⟩ (revCFSeq a b d₁ (k + 1))

/-- Defining equations for `Papers.«arxiv-2103.03554».revCFSeq`. -/
theorem revCFSeq_zero (a b : ℕ → K) (d₁ : K) :
    revCFSeq a b d₁ 0 = Stream'.Seq.nil := by
  unfold revCFSeq
  rfl

/-- First step of `revCFSeq`. -/
@[simp, grind =]
theorem revCFSeq_one (a b : ℕ → K) (d₁ : K) :
    revCFSeq a b d₁ 1 = Stream'.Seq.cons ⟨a 1, d₁⟩ Stream'.Seq.nil := by
  unfold revCFSeq
  rfl

/-- Recursive step of `revCFSeq`. -/
@[simp, grind =]
theorem revCFSeq_add_two (a b : ℕ → K) (d₁ : K) (k : ℕ) :
    revCFSeq a b d₁ (k + 2) =
      Stream'.Seq.cons ⟨a (k + 2), b (k + 1)⟩ (revCFSeq a b d₁ (k + 1)) := by
  conv_lhs => unfold revCFSeq

/-- The finite `GenContFract` representing
`b_n + a_n / (b_{n-1} + ... + a_1 / d_1)` for `n ≥ 1`. -/
def revCF (a b : ℕ → K) (d₁ : K) (n : ℕ) : GenContFract K :=
  ⟨b n, revCFSeq a b d₁ n⟩

/-- Defining formula for `Papers.«arxiv-2103.03554».revCF`. -/
theorem revCF_def (a b : ℕ → K) (d₁ : K) (n : ℕ) :
    revCF a b d₁ n = ⟨b n, revCFSeq a b d₁ n⟩ := by
  unfold revCF
  rfl

/-- Head projection of `revCF`. -/
@[simp, grind =]
theorem revCF_h (a b : ℕ → K) (d₁ : K) (n : ℕ) : (revCF a b d₁ n).h = b n := by
  rw [revCF_def]

/-- Stream projection of `revCF`. -/
@[simp, grind =]
theorem revCF_s (a b : ℕ → K) (d₁ : K) (n : ℕ) :
    (revCF a b d₁ n).s = revCFSeq a b d₁ n := by
  rw [revCF_def]

/-- Canonical `GenContFract K` representing `b_0 + a_1 / (b_1 + a_2 / (b_2 + ...))`. -/
def genContFractOfSeq (a b : ℕ → K) : GenContFract K :=
  ⟨b 0, Stream'.Seq.ofStream fun k ↦ ⟨a (k + 1), b (k + 1)⟩⟩

/-- Defining formula for `Papers.«arxiv-2103.03554».genContFractOfSeq`. -/
theorem genContFractOfSeq_def (a b : ℕ → K) :
    genContFractOfSeq a b = ⟨b 0, Stream'.Seq.ofStream fun k ↦ ⟨a (k + 1), b (k + 1)⟩⟩ := by
  unfold genContFractOfSeq
  rfl

/-- Head projection of `genContFractOfSeq`. -/
@[simp, grind =]
theorem genContFractOfSeq_h (a b : ℕ → K) : (genContFractOfSeq a b).h = b 0 := by
  rw [genContFractOfSeq_def]

/-- Stream entry of `genContFractOfSeq` at index `k`. -/
@[simp, grind =]
theorem genContFractOfSeq_s_get (a b : ℕ → K) (k : ℕ) :
    (genContFractOfSeq a b).s.get? k = some ⟨a (k + 1), b (k + 1)⟩ := by
  rw [genContFractOfSeq_def]
  rfl

end SequenceDefs

section FieldContinuedFraction

variable {K : Type*} [Field K]

/-- The sequence `(d_n)_{n ≥ 1}` defined in `\eqref{eqn:dandc}` by `d_1 = d₁` and
`d_{n+1} = (revCF a b d₁ n).convs' n = b_n + a_n / (b_{n-1} + ... + a_1 / d_1)`. -/
def cfDenSeq (a b : ℕ → K) (d₁ : K) : ℕ → K
  | 0 => 0
  | 1 => d₁
  | k + 2 => (revCF a b d₁ (k + 1)).convs' (k + 1)

/-- Defining formula for `Papers.«arxiv-2103.03554».cfDenSeq` at `k + 2`. -/
theorem cfDenSeq_def_add_two (a b : ℕ → K) (d₁ : K) (k : ℕ) :
    cfDenSeq a b d₁ (k + 2) = (revCF a b d₁ (k + 1)).convs' (k + 1) := by
  unfold cfDenSeq
  rfl

/-- Initial value `d_1 = d₁`. -/
@[simp, grind =]
theorem cfDenSeq_one (a b : ℕ → K) (d₁ : K) : cfDenSeq a b d₁ 1 = d₁ := by
  unfold cfDenSeq
  rfl

/-- The sequence `(c_n)_{n ≥ 1}` defined in `\eqref{eqn:dandc}` by
`c_n = - GenContFract.convs'Aux (revCFSeq a b d₁ n) n = -a_n / (b_{n-1} + ... + a_1 / d_1)`. -/
def cfNumSeq (a b : ℕ → K) (d₁ : K) : ℕ → K
  | 0 => 0
  | k + 1 => -GenContFract.convs'Aux (revCFSeq a b d₁ (k + 1)) (k + 1)

/-- Defining formula for `Papers.«arxiv-2103.03554».cfNumSeq` at `k + 1`. -/
theorem cfNumSeq_def_succ (a b : ℕ → K) (d₁ : K) (k : ℕ) :
    cfNumSeq a b d₁ (k + 1) = -GenContFract.convs'Aux (revCFSeq a b d₁ (k + 1)) (k + 1) := by
  unfold cfNumSeq
  rfl

private theorem convs'Aux_revCFSeq (a b : ℕ → K) (d₁ : K) (k : ℕ) :
    GenContFract.convs'Aux (revCFSeq a b d₁ (k + 1)) (k + 1) =
      a (k + 1) / cfDenSeq a b d₁ (k + 1) := by
  cases k with
  | zero =>
    simp [revCFSeq_one, GenContFract.convs'Aux, Stream'.Seq.head, cfDenSeq_one]
  | succ m =>
    rw [revCFSeq_add_two,
      GenContFract.convs'Aux_succ_some (p := ⟨a (m + 2), b (m + 1)⟩) (by simp)]
    simp only [Stream'.Seq.tail_cons, cfDenSeq_def_add_two, revCF_def, GenContFract.convs']

/-- Closed recursive evaluation `cfDenSeq a b d₁ (k + 2) = b (k + 1) + a (k + 1) / cfDenSeq ...`.
-/
theorem cfDenSeq_add_two (a b : ℕ → K) (d₁ : K) (k : ℕ) :
    cfDenSeq a b d₁ (k + 2) = b (k + 1) + a (k + 1) / cfDenSeq a b d₁ (k + 1) := by
  rw [cfDenSeq_def_add_two, GenContFract.convs', revCF_h, revCF_s, convs'Aux_revCFSeq]

/-- Closed recursive evaluation `cfNumSeq a b d₁ (k + 1) = - (a (k + 1) / cfDenSeq ...)`. -/
theorem cfNumSeq_succ (a b : ℕ → K) (d₁ : K) (k : ℕ) :
    cfNumSeq a b d₁ (k + 1) = -(a (k + 1) / cfDenSeq a b d₁ (k + 1)) := by
  rw [cfNumSeq_def_succ, convs'Aux_revCFSeq]

/-- **Lemma 1.4 (`\label{eqn:dandc}`)** over any field `K`: given `d₁ ≠ 0`, provided the continued
fraction sequence `(d_n)` defined by `cfDenSeq` is well-defined (`cfDenSeq a b d₁ n ≠ 0` for all
`n ≥ 2`), the sequences `c = cfNumSeq a b d₁` and `d = cfDenSeq a b d₁` satisfy
`c_n + d_{n+1} = b_n` and `c_n d_n = -a_n` for all `n ≥ 1`. -/
theorem cfSeq_factorization {a b : ℕ → K} {d₁ : K} (hd₁ : d₁ ≠ 0)
    (hwell : ∀ n : ℕ, 2 ≤ n → cfDenSeq a b d₁ n ≠ 0) :
    (∀ n : ℕ, 1 ≤ n → cfNumSeq a b d₁ n + cfDenSeq a b d₁ (n + 1) = b n) ∧
      (∀ n : ℕ, 1 ≤ n → cfNumSeq a b d₁ n * cfDenSeq a b d₁ n = -a n) := by
  have hd_ne : ∀ n : ℕ, 1 ≤ n → cfDenSeq a b d₁ n ≠ 0 := by
    intro n hn
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · obtain rfl : n = 1 := by omega
      simpa using hd₁
    · exact hwell n hge
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [cfNumSeq_succ, cfDenSeq_add_two]
    ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [cfNumSeq_succ, neg_mul, div_mul_cancel₀ _ (hd_ne (k + 1) (by omega))]

/-- Complex specialization of Lemma 1.4 (`\label{eqn:dandc}`). -/
theorem cfSeq_factorization_complex {a b : ℕ → ℂ} {d₁ : ℂ} (hd₁ : d₁ ≠ 0)
    (hwell : ∀ n : ℕ, 2 ≤ n → cfDenSeq a b d₁ n ≠ 0) :
    (∀ n : ℕ, 1 ≤ n → cfNumSeq a b d₁ n + cfDenSeq a b d₁ (n + 1) = b n) ∧
      (∀ n : ℕ, 1 ≤ n → cfNumSeq a b d₁ n * cfDenSeq a b d₁ n = -a n) :=
  cfSeq_factorization hd₁ hwell

/-- If `a_n ≠ 0` for all `n ≥ 1` and `(c_n), (d_n)` satisfy `\eqref{eqn:d+c}` and `\eqref{eqn:dc}`,
then `d_n ≠ 0` and `c_n ≠ 0` for all `n ≥ 1` (line 114 remark). -/
theorem ne_zero_of_factorization {a c d : ℕ → K}
    (ha : ∀ n : ℕ, 1 ≤ n → a n ≠ 0)
    (hcd_mul : ∀ n : ℕ, 1 ≤ n → c n * d n = -a n) :
    ∀ n : ℕ, 1 ≤ n → c n ≠ 0 ∧ d n ≠ 0 := by
  intro n hn
  have hprod : c n * d n ≠ 0 := by
    rw [hcd_mul n hn, neg_ne_zero]
    exact ha n hn
  exact mul_ne_zero_iff.mp hprod

/-- Uniqueness of continued fraction factorization: any `(c_n), (d_n)` satisfying
`\eqref{eqn:d+c}` and `\eqref{eqn:dc}` with `d_n ≠ 0` for all `n ≥ 1` coincides with
`(cfNumSeq a b (d 1), cfDenSeq a b (d 1))` for all `n ≥ 1`. -/
theorem eq_cfSeq_of_factorization {a b c d : ℕ → K}
    (hcd_add : ∀ n : ℕ, 1 ≤ n → c n + d (n + 1) = b n)
    (hcd_mul : ∀ n : ℕ, 1 ≤ n → c n * d n = -a n)
    (hd : ∀ n : ℕ, 1 ≤ n → d n ≠ 0) :
    ∀ n : ℕ, 1 ≤ n → d n = cfDenSeq a b (d 1) n ∧ c n = cfNumSeq a b (d 1) n := by
  have hd_eq : ∀ n : ℕ, 1 ≤ n → d n = cfDenSeq a b (d 1) n := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := ih (by omega)
      have hdk : d (k + 1) ≠ 0 := hd (k + 1) (by omega)
      have hmul := hcd_mul (k + 1) (by omega)
      have hadd := hcd_add (k + 1) (by omega)
      have hc : c (k + 1) = -a (k + 1) / d (k + 1) := eq_div_of_mul_eq hdk hmul
      have hd_next : d (k + 1 + 1) = b (k + 1) + a (k + 1) / d (k + 1) := by
        rw [← hadd, hc]
        ring
      rw [hd_next, hk, cfDenSeq_add_two]
  intro n hn
  refine ⟨hd_eq n hn, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hc : c (k + 1) = -a (k + 1) / d (k + 1) :=
    eq_div_of_mul_eq (hd (k + 1) (by omega)) (hcd_mul (k + 1) (by omega))
  rw [hc, hd_eq (k + 1) (by omega), cfNumSeq_succ, neg_div]

/-! ### Generalized continued fractions, Section 2 Theorem 2.2, and Section 4 approximants -/

/-- Numerator continuants `A_n` indexed on `ℤ` with `A_{-1} = 1`, `A_0 = b_0`, and
`A_n = (genContFractOfSeq a b).nums n` for `n : ℕ`. -/
def approxNumSeq (a b : ℕ → K) : ℤ → K
  | Int.ofNat n => (genContFractOfSeq a b).nums n
  | Int.negSucc 0 => 1
  | Int.negSucc (_ + 1) => 0

/-- Denominator continuants `B_n` indexed on `ℤ` with `B_{-1} = 0`, `B_0 = 1`, and
`B_n = (genContFractOfSeq a b).dens n` for `n : ℕ`. -/
def approxDenSeq (a b : ℕ → K) : ℤ → K
  | Int.ofNat n => (genContFractOfSeq a b).dens n
  | Int.negSucc _ => 0

/-- Defining formula for `Papers.«arxiv-2103.03554».approxNumSeq`. -/
theorem approxNumSeq_def (a b : ℕ → K) (k : ℤ) :
    approxNumSeq a b k = match k with
      | Int.ofNat n => (genContFractOfSeq a b).nums n
      | Int.negSucc 0 => 1
      | Int.negSucc (_ + 1) => 0 := by
  unfold approxNumSeq
  rfl

/-- Defining formula for `Papers.«arxiv-2103.03554».approxDenSeq`. -/
theorem approxDenSeq_def (a b : ℕ → K) (k : ℤ) :
    approxDenSeq a b k = match k with
      | Int.ofNat n => (genContFractOfSeq a b).dens n
      | Int.negSucc _ => 0 := by
  unfold approxDenSeq
  rfl

/-- Evaluation of `approxNumSeq` at `(n : ℤ)`. -/
@[simp, grind =]
theorem approxNumSeq_natCast (a b : ℕ → K) (n : ℕ) :
    approxNumSeq a b (n : ℤ) = (genContFractOfSeq a b).nums n := by
  rw [approxNumSeq_def]

/-- Evaluation of `approxDenSeq` at `(n : ℤ)`. -/
@[simp, grind =]
theorem approxDenSeq_natCast (a b : ℕ → K) (n : ℕ) :
    approxDenSeq a b (n : ℤ) = (genContFractOfSeq a b).dens n := by
  rw [approxDenSeq_def]

/-- Initial value `A_{-1} = 1`. -/
@[simp, grind =]
theorem approxNumSeq_neg_one (a b : ℕ → K) : approxNumSeq a b (-1) = 1 := by
  rw [approxNumSeq_def, show (-1 : ℤ) = Int.negSucc 0 from rfl]

/-- Initial value `A_0 = b_0`. -/
@[simp, grind =]
theorem approxNumSeq_zero (a b : ℕ → K) : approxNumSeq a b 0 = b 0 := by
  change approxNumSeq a b ((0 : ℕ) : ℤ) = b 0
  rw [approxNumSeq_natCast, ← genContFractOfSeq_h a b]
  rfl

/-- Initial value `B_{-1} = 0`. -/
@[simp, grind =]
theorem approxDenSeq_neg_one (a b : ℕ → K) : approxDenSeq a b (-1) = 0 := by
  rw [approxDenSeq_def, show (-1 : ℤ) = Int.negSucc 0 from rfl]

/-- Initial value `B_0 = 1`. -/
@[simp, grind =]
theorem approxDenSeq_zero (a b : ℕ → K) : approxDenSeq a b 0 = 1 := by
  change approxDenSeq a b ((0 : ℕ) : ℤ) = 1
  rw [approxDenSeq_natCast]
  rfl

/-- The `n`-th convergent `(genContFractOfSeq a b).convs n` equals `A_n / B_n`. -/
theorem genContFractOfSeq_convs_eq (a b : ℕ → K) (n : ℕ) :
    (genContFractOfSeq a b).convs n = approxNumSeq a b (n : ℤ) / approxDenSeq a b (n : ℤ) := by
  rw [approxNumSeq_natCast, approxDenSeq_natCast]
  rfl

/-- Continuant recurrence (`\eqref{eqn:difference}`, Section 2, lines 181–186; Section 4,
line 256) for numerator continuants `A_n`: `A_n - b_n A_{n-1} - a_n A_{n-2} = 0` for all `n ≥ 1`. -/
theorem approxNumSeq_recurrence (a b : ℕ → K) :
    ∀ n : ℕ, 1 ≤ n →
      approxNumSeq a b (n : ℤ) - b n * approxNumSeq a b ((n : ℤ) - 1) -
        a n * approxNumSeq a b ((n : ℤ) - 2) = 0 := by
  intro n hn
  rcases n with _ | _ | k
  · omega
  · have hsub1 : ((1 : ℕ) : ℤ) - 1 = 0 := by norm_num
    have hsub2 : ((1 : ℕ) : ℤ) - 2 = -1 := by norm_num
    rw [hsub1, hsub2, approxNumSeq_zero, approxNumSeq_neg_one, approxNumSeq_natCast]
    have h1 := GenContFract.first_num_eq (g := genContFractOfSeq a b)
      (gp := ⟨a 1, b 1⟩) (genContFractOfSeq_s_get a b 0)
    simp only [genContFractOfSeq_h] at h1
    rw [h1]
    ring
  · have hsub1 : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have hsub2 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by push_cast; ring
    rw [hsub1, hsub2, approxNumSeq_natCast, approxNumSeq_natCast, approxNumSeq_natCast]
    have hrec := GenContFract.nums_recurrence (g := genContFractOfSeq a b) (n := k)
      (gp := ⟨a (k + 2), b (k + 2)⟩) (genContFractOfSeq_s_get a b (k + 1)) rfl rfl
    rw [hrec]
    ring

/-- Continuant recurrence (`\eqref{eqn:difference}`, Section 2, lines 181–186; Section 4,
line 256) for denominator continuants `B_n`: `B_n - b_n B_{n-1} - a_n B_{n-2} = 0` for all `n ≥ 1`.
-/
theorem approxDenSeq_recurrence (a b : ℕ → K) :
    ∀ n : ℕ, 1 ≤ n →
      approxDenSeq a b (n : ℤ) - b n * approxDenSeq a b ((n : ℤ) - 1) -
        a n * approxDenSeq a b ((n : ℤ) - 2) = 0 := by
  intro n hn
  rcases n with _ | _ | k
  · omega
  · have hsub1 : ((1 : ℕ) : ℤ) - 1 = 0 := by norm_num
    have hsub2 : ((1 : ℕ) : ℤ) - 2 = -1 := by norm_num
    rw [hsub1, hsub2, approxDenSeq_zero, approxDenSeq_neg_one, approxDenSeq_natCast]
    have h1 := GenContFract.first_den_eq (g := genContFractOfSeq a b)
      (gp := ⟨a 1, b 1⟩) (genContFractOfSeq_s_get a b 0)
    rw [h1]
    ring
  · have hsub1 : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have hsub2 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by push_cast; ring
    rw [hsub1, hsub2, approxDenSeq_natCast, approxDenSeq_natCast, approxDenSeq_natCast]
    have hrec := GenContFract.dens_recurrence (g := genContFractOfSeq a b) (n := k)
      (gp := ⟨a (k + 2), b (k + 2)⟩) (genContFractOfSeq_s_get a b (k + 1)) rfl rfl
    rw [hrec]
    ring

/-- Uniqueness of numerator continuants (`\eqref{eqn:difference}`, lines 181–186): any sequence
`A : ℤ → K` with `A (-1) = 1`, `A 0 = b 0`, and `A_n = b_n A_{n-1} + a_n A_{n-2}` for `n ≥ 1`
coincides with `approxNumSeq a b` for all `n : ℕ`. -/
theorem eq_approxNumSeq_of_recurrence {a b : ℕ → K} {A : ℤ → K}
    (hA_neg1 : A (-1) = 1) (hA_0 : A 0 = b 0)
    (hA_rec : ∀ n : ℕ, 1 ≤ n → A (n : ℤ) = b n * A ((n : ℤ) - 1) + a n * A ((n : ℤ) - 2)) :
    ∀ n : ℕ, A (n : ℤ) = approxNumSeq a b (n : ℤ) := by
  refine eq_of_eq_init (f := 0) (fun n hn ↦ ?_) (approxNumSeq_recurrence a b)
    (by rw [approxNumSeq_neg_one]; exact hA_neg1) (by rw [approxNumSeq_zero]; exact hA_0)
  rw [hA_rec n hn, Pi.zero_apply]
  ring

/-- Uniqueness of denominator continuants (`\eqref{eqn:difference}`, lines 181–186): any sequence
`B : ℤ → K` with `B (-1) = 0`, `B 0 = 1`, and `B_n = b_n B_{n-1} + a_n B_{n-2}` for `n ≥ 1`
coincides with `approxDenSeq a b` for all `n : ℕ`. -/
theorem eq_approxDenSeq_of_recurrence {a b : ℕ → K} {B : ℤ → K}
    (hB_neg1 : B (-1) = 0) (hB_0 : B 0 = 1)
    (hB_rec : ∀ n : ℕ, 1 ≤ n → B (n : ℤ) = b n * B ((n : ℤ) - 1) + a n * B ((n : ℤ) - 2)) :
    ∀ n : ℕ, B (n : ℤ) = approxDenSeq a b (n : ℤ) := by
  refine eq_of_eq_init (f := 0) (fun n hn ↦ ?_) (approxDenSeq_recurrence a b)
    (by rw [approxDenSeq_neg_one]; exact hB_neg1) (by rw [approxDenSeq_zero]; exact hB_0)
  rw [hB_rec n hn, Pi.zero_apply]
  ring

private theorem squashSeq_drop (s : Stream'.Seq (GenContFract.Pair K)) :
    ∀ d m : ℕ, d ≤ m →
      (GenContFract.squashSeq s m).drop d = GenContFract.squashSeq (s.drop d) (m - d)
  | 0, _, _ => rfl
  | d + 1, m, hdm => by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    rw [← Stream'.Seq.dropn_tail, GenContFract.squashSeq_succ_n_tail_eq_squashSeq_tail_n,
      squashSeq_drop s.tail d r (by omega), Stream'.Seq.dropn_tail,
      show r + 1 - (d + 1) = r - d by omega]

private theorem dens_succ_eq_mul_squashGCF_dens (g : GenContFract K) (m : ℕ)
    {gp : GenContFract.Pair K} (hsm : g.s.get? m = some gp) (hb : gp.b ≠ 0) :
    g.dens (m + 1) = gp.b * (g.squashGCF m).dens m := by
  cases m with
  | zero =>
    rw [GenContFract.first_den_eq hsm, GenContFract.zeroth_den_eq_one, mul_one]
  | succ k =>
    obtain ⟨gp_k, hsk⟩ : ∃ gp_k, g.s.get? k = some gp_k := g.s.ge_stable k.le_succ hsm
    let g' := g.squashGCF (k + 1)
    have hsq : g'.s.get? k = some ⟨gp_k.a, gp_k.b + gp.a / gp.b⟩ :=
      GenContFract.squashSeq_nth_of_not_terminated hsk hsm
    have hk0 : g.contsAux k = g'.contsAux k :=
      GenContFract.contsAux_eq_contsAux_squashGCF_of_le k.le_succ
    have hk1 : g.contsAux (k + 1) = g'.contsAux (k + 1) :=
      GenContFract.contsAux_eq_contsAux_squashGCF_of_le le_rfl
    have hconts' := GenContFract.conts_recurrenceAux hsq hk0.symm hk1.symm
    have hconts2 := GenContFract.contsAux_recurrence hsk rfl rfl
    have hconts3 := GenContFract.conts_recurrenceAux hsm rfl hconts2
    change (g.conts (k + 2)).b = gp.b * (g'.conts (k + 1)).b
    rw [hconts3, hconts']
    dsimp only
    calc
      gp.b * (gp_k.b * (g.contsAux (k + 1)).b + gp_k.a * (g.contsAux k).b) +
          gp.a * (g.contsAux (k + 1)).b
        = gp.b * (gp_k.b * (g.contsAux (k + 1)).b + gp_k.a * (g.contsAux k).b) +
            gp.b * (gp.a / gp.b) * (g.contsAux (k + 1)).b := by
          rw [mul_div_cancel₀ _ hb]
      _ = gp.b * ((gp_k.b + gp.a / gp.b) * (g.contsAux (k + 1)).b +
            gp_k.a * (g.contsAux k).b) := by
          ring

private theorem dens_ne_zero_of_ne_zero (g : GenContFract K) (n : ℕ)
    (hden : ∀ k < n, ∀ gp : GenContFract.Pair K, g.s.get? k = some gp →
      gp.b + GenContFract.convs'Aux (g.s.drop (k + 1)) (n - k - 1) ≠ 0) :
    g.dens n ≠ 0 := by
  induction n generalizing g with
  | zero =>
    rw [GenContFract.zeroth_den_eq_one]
    exact one_ne_zero
  | succ n ih =>
    rcases Decidable.em (g.TerminatedAt n) with hterm | hnotterm
    · rw [GenContFract.dens_stable_of_terminated n.le_succ hterm]
      refine ih g fun k hk gp hgk ↦ ?_
      have hdrop_term : (g.s.drop (k + 1)).TerminatedAt (n - k - 1) := by
        change (g.s.drop (k + 1)).get? (n - k - 1) = none
        rw [Stream'.Seq.drop_get?]
        have hidx : k + 1 + (n - k - 1) = n := by omega
        rw [hidx]
        exact hterm
      have haux := GenContFract.convs'Aux_stable_step_of_terminated hdrop_term
      have hsub : n + 1 - k - 1 = n - k - 1 + 1 := by omega
      have h0 := hden k (Nat.lt_succ_of_lt hk) gp hgk
      rwa [hsub, haux] at h0
    · obtain ⟨gp_n, hsn⟩ : ∃ gp_n, g.s.get? n = some gp_n :=
        Option.ne_none_iff_exists'.mp hnotterm
      have hb_ne : gp_n.b ≠ 0 := by
        have h0 := hden n (Nat.lt_succ_self n) gp_n hsn
        have hsub : n + 1 - n - 1 = 0 := by omega
        rwa [hsub, GenContFract.zeroth_conv'Aux_eq_zero, add_zero] at h0
      rw [dens_succ_eq_mul_squashGCF_dens g n hsn hb_ne]
      refine mul_ne_zero hb_ne (ih (g.squashGCF n) fun k hk gp' hgk' ↦ ?_)
      rcases n with _ | m
      · exact (Nat.not_lt_zero k hk).elim
      · have hkm : k ≤ m := by omega
        rcases eq_or_lt_of_le hkm with rfl | hklt
        · obtain ⟨gp_k, hsk⟩ : ∃ gp_k, g.s.get? k = some gp_k :=
            g.s.ge_stable k.le_succ hsn
          have hsq : (g.squashGCF (k + 1)).s.get? k =
              some ⟨gp_k.a, gp_k.b + gp_n.a / gp_n.b⟩ :=
            GenContFract.squashSeq_nth_of_not_terminated hsk hsn
          rw [hsq, Option.some.injEq] at hgk'
          subst hgk'
          have h0 := hden k (by omega) gp_k hsk
          have hhead : (g.s.drop (k + 1)).head = some gp_n := by
            rw [Stream'.Seq.head_dropn]; exact hsn
          have hsub1 : k + 1 + 1 - k - 1 = 1 := by omega
          have hsub2 : k + 1 - k - 1 = 0 := by omega
          rw [hsub2, GenContFract.zeroth_conv'Aux_eq_zero, add_zero]
          rw [hsub1, GenContFract.convs'Aux_succ_some hhead 0,
            GenContFract.zeroth_conv'Aux_eq_zero, add_zero] at h0
          exact h0
        · have hgk : g.s.get? k = some gp' := by
            rwa [GenContFract.squashGCF_nth_of_lt hklt] at hgk'
          have hdrop : (g.squashGCF (m + 1)).s.drop (k + 1) =
              GenContFract.squashSeq (g.s.drop (k + 1)) (m - k - 1) :=
            squashSeq_drop g.s (k + 1) m (by omega)
          rw [hdrop]
          have hsub1 : m + 1 - k - 1 = (m - k - 1) + 1 := by omega
          have hsub2 : m + 1 + 1 - k - 1 = (m - k - 1) + 2 := by omega
          rw [hsub1, ← GenContFract.succ_succ_nth_conv'Aux_eq_succ_nth_conv'Aux_squashSeq,
            ← hsub2]
          exact hden k (by omega) gp' hgk

/-- Non-vanishing of denominator continuants `approxDenSeq a b (n : ℤ)` under the nested
continued-fraction denominator non-vanishing hypothesis at depth `n`. -/
theorem approxDenSeq_ne_zero_of_ne_zero {a b : ℕ → K} (n : ℕ)
    (hden : ∀ k < n, ∀ gp : GenContFract.Pair K,
      (genContFractOfSeq a b).s.get? k = some gp →
      gp.b + GenContFract.convs'Aux ((genContFractOfSeq a b).s.drop (k + 1)) (n - k - 1) ≠ 0) :
    approxDenSeq a b (n : ℤ) ≠ 0 := by
  rw [approxDenSeq_natCast]
  exact dens_ne_zero_of_ne_zero (genContFractOfSeq a b) n hden

/-- Coincidence of recursive convergents `(genContFractOfSeq a b).convs n` and direct finite
continued-fraction truncations `(genContFractOfSeq a b).convs' n` over any field `K`, whenever all
nested denominators up to depth `n` do not vanish. -/
theorem genContFractOfSeq_convs_eq_convs'_of_ne_zero {a b : ℕ → K} (n : ℕ)
    (hden : ∀ k < n, ∀ gp : GenContFract.Pair K,
      (genContFractOfSeq a b).s.get? k = some gp →
      gp.b + GenContFract.convs'Aux ((genContFractOfSeq a b).s.drop (k + 1)) (n - k - 1) ≠ 0) :
    (genContFractOfSeq a b).convs n = (genContFractOfSeq a b).convs' n :=
  GenContFract.convs_eq_convs'_of_ne_zero (genContFractOfSeq a b) n hden

/-- **Theorem 2.2 (`\label{thm:convergents}`)** (Section 2, `interacttfssample.tex:179-188`):
for arbitrary sequences `a, b : ℕ → K` and any sequences `A, B : ℤ → K` satisfying the difference
equations `\eqref{eqn:difference}` with `A (-1) = 1`, `A 0 = b 0`, `B (-1) = 0`, `B 0 = 1`, if the
`n`-th convergent is well-defined (all nested denominators up to depth `n` are nonzero), then
`B_n ≠ 0` and `A_n / B_n` equals the `n`-th continued fraction convergent
`(genContFractOfSeq a b).convs' n`. -/
theorem convergents_eq_approxNum_div_approxDen {a b : ℕ → K} {A B : ℤ → K}
    (hA_neg1 : A (-1) = 1) (hA_0 : A 0 = b 0)
    (hA_rec : ∀ m : ℕ, 1 ≤ m → A (m : ℤ) = b m * A ((m : ℤ) - 1) + a m * A ((m : ℤ) - 2))
    (hB_neg1 : B (-1) = 0) (hB_0 : B 0 = 1)
    (hB_rec : ∀ m : ℕ, 1 ≤ m → B (m : ℤ) = b m * B ((m : ℤ) - 1) + a m * B ((m : ℤ) - 2))
    (n : ℕ)
    (hden : ∀ k < n, ∀ gp : GenContFract.Pair K,
      (genContFractOfSeq a b).s.get? k = some gp →
      gp.b + GenContFract.convs'Aux ((genContFractOfSeq a b).s.drop (k + 1)) (n - k - 1) ≠ 0) :
    B (n : ℤ) ≠ 0 ∧ A (n : ℤ) / B (n : ℤ) = (genContFractOfSeq a b).convs' n := by
  have hAn : A (n : ℤ) = approxNumSeq a b (n : ℤ) :=
    eq_approxNumSeq_of_recurrence hA_neg1 hA_0 hA_rec n
  have hBn : B (n : ℤ) = approxDenSeq a b (n : ℤ) :=
    eq_approxDenSeq_of_recurrence hB_neg1 hB_0 hB_rec n
  refine ⟨?_, ?_⟩
  · rw [hBn]
    exact approxDenSeq_ne_zero_of_ne_zero n hden
  · rw [hAn, hBn, ← genContFractOfSeq_convs_eq,
      genContFractOfSeq_convs_eq_convs'_of_ne_zero n hden]

/-- Universal version of **Theorem 2.2 (`\label{thm:convergents}`)**: if all convergents of
`genContFractOfSeq a b` are well-defined for every `n : ℕ`, then `B_n ≠ 0` and
`A_n / B_n = (genContFractOfSeq a b).convs' n` for all `n : ℕ`. -/
theorem convergents_eq_approxNum_div_approxDen_forall {a b : ℕ → K} {A B : ℤ → K}
    (hA_neg1 : A (-1) = 1) (hA_0 : A 0 = b 0)
    (hA_rec : ∀ n : ℕ, 1 ≤ n → A (n : ℤ) = b n * A ((n : ℤ) - 1) + a n * A ((n : ℤ) - 2))
    (hB_neg1 : B (-1) = 0) (hB_0 : B 0 = 1)
    (hB_rec : ∀ n : ℕ, 1 ≤ n → B (n : ℤ) = b n * B ((n : ℤ) - 1) + a n * B ((n : ℤ) - 2))
    (hden : ∀ n : ℕ, ∀ k < n, ∀ gp : GenContFract.Pair K,
      (genContFractOfSeq a b).s.get? k = some gp →
      gp.b + GenContFract.convs'Aux ((genContFractOfSeq a b).s.drop (k + 1)) (n - k - 1) ≠ 0) :
    ∀ n : ℕ, B (n : ℤ) ≠ 0 ∧ A (n : ℤ) / B (n : ℤ) = (genContFractOfSeq a b).convs' n :=
  fun n ↦ convergents_eq_approxNum_div_approxDen hA_neg1 hA_0 hA_rec hB_neg1 hB_0 hB_rec n (hden n)

/-- Specialization of **Theorem 2.2 (`\label{thm:convergents}`)** for integer sequences
`a, b : ℕ → ℤ` and integer continuants `A, B : ℤ → ℤ` cast to `ℝ`
(`interacttfssample.tex:165-177`). -/
theorem convergents_eq_approxNum_div_approxDen_intCast
    {a b : ℕ → ℤ} {A B : ℤ → ℤ}
    (hA_neg1 : A (-1) = 1) (hA_0 : A 0 = b 0)
    (hA_rec : ∀ m : ℕ, 1 ≤ m → A (m : ℤ) = b m * A ((m : ℤ) - 1) + a m * A ((m : ℤ) - 2))
    (hB_neg1 : B (-1) = 0) (hB_0 : B 0 = 1)
    (hB_rec : ∀ m : ℕ, 1 ≤ m → B (m : ℤ) = b m * B ((m : ℤ) - 1) + a m * B ((m : ℤ) - 2))
    (n : ℕ)
    (hden : ∀ k < n, ∀ gp : GenContFract.Pair ℝ,
      (genContFractOfSeq (fun m ↦ (a m : ℝ)) (fun m ↦ (b m : ℝ))).s.get? k = some gp →
      gp.b + GenContFract.convs'Aux
        ((genContFractOfSeq (fun m ↦ (a m : ℝ)) (fun m ↦ (b m : ℝ))).s.drop (k + 1))
        (n - k - 1) ≠ 0) :
    B (n : ℤ) ≠ 0 ∧
      (A (n : ℤ) : ℝ) / (B (n : ℤ) : ℝ) =
        (genContFractOfSeq (fun m ↦ (a m : ℝ)) (fun m ↦ (b m : ℝ))).convs' n := by
  let aR : ℕ → ℝ := fun m ↦ (a m : ℝ)
  let bR : ℕ → ℝ := fun m ↦ (b m : ℝ)
  let AR : ℤ → ℝ := fun k ↦ (A k : ℝ)
  let BR : ℤ → ℝ := fun k ↦ (B k : ℝ)
  have hAR_neg1 : AR (-1) = 1 := by dsimp only [AR]; exact_mod_cast hA_neg1
  have hAR_0 : AR 0 = bR 0 := by dsimp only [AR, bR]; exact_mod_cast hA_0
  have hAR_rec : ∀ m : ℕ, 1 ≤ m → AR (m : ℤ) = bR m * AR ((m : ℤ) - 1) + aR m * AR ((m : ℤ) - 2) :=
    fun m hm ↦ by
      dsimp only [AR, aR, bR]
      exact_mod_cast hA_rec m hm
  have hBR_neg1 : BR (-1) = 0 := by dsimp only [BR]; exact_mod_cast hB_neg1
  have hBR_0 : BR 0 = 1 := by dsimp only [BR]; exact_mod_cast hB_0
  have hBR_rec : ∀ m : ℕ, 1 ≤ m → BR (m : ℤ) = bR m * BR ((m : ℤ) - 1) + aR m * BR ((m : ℤ) - 2) :=
    fun m hm ↦ by
      dsimp only [BR, aR, bR]
      exact_mod_cast hB_rec m hm
  have hmain := convergents_eq_approxNum_div_approxDen
    hAR_neg1 hAR_0 hAR_rec hBR_neg1 hBR_0 hBR_rec n hden
  exact ⟨Int.cast_ne_zero.mp hmain.1, hmain.2⟩

end FieldContinuedFraction

section OrderedFieldEquiv

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem convs_eq_convs'_of_tailBound (n : ℕ) (b0 : ℕ → K)
    (hb0 : ∀ k : ℕ, k < n → 0 < b0 k) :
    ∀ g : GenContFract K,
      (∀ k : ℕ, k + 1 < n → ∃ gp : GenContFract.Pair K,
        g.s.get? k = some gp ∧ b0 k ≤ gp.b ∧
          ∃ gp' : GenContFract.Pair K, g.s.get? (k + 1) = some gp' ∧
            4 * |gp'.a| ≤ b0 k * b0 (k + 1)) →
      (0 < n → ∃ gp : GenContFract.Pair K,
        g.s.get? (n - 1) = some gp ∧ b0 (n - 1) / 2 ≤ gp.b) →
      g.convs n = g.convs' n := by
  induction n with
  | zero =>
    intro g _ _
    simp
  | succ m ih =>
    intro g hmain htip
    let g' := GenContFract.squashGCF g m
    have h_not_term : ¬g.TerminatedAt m := by
      intro hterm
      obtain ⟨gp, hgp, _⟩ := htip (Nat.succ_pos m)
      change g.s.get? m = none at hterm
      simp only [Nat.succ_sub_one] at hgp
      rw [hterm] at hgp
      cases hgp
    have h_partDen_ne : ∀ {b : K}, g.partDens.get? m = some b → b ≠ 0 := by
      intro b hb
      obtain ⟨gp, hgp, rfl⟩ := GenContFract.exists_s_b_of_partDen hb
      obtain ⟨gp', hgp', hge⟩ := htip (Nat.succ_pos m)
      simp only [Nat.succ_sub_one] at hgp'
      rw [hgp] at hgp'
      cases hgp'
      have hpos : 0 < b0 m / 2 := div_pos (hb0 m (Nat.lt_succ_self m)) two_pos
      exact (hpos.trans_le hge).ne'
    have hconv_eq : g.convs (m + 1) = g'.convs m :=
      GenContFract.succ_nth_conv_eq_squashGCF_nth_conv h_partDen_ne
    have hconv'_eq : g.convs' (m + 1) = g'.convs' m :=
      GenContFract.succ_nth_conv'_eq_squashGCF_nth_conv'
    rw [hconv_eq, hconv'_eq]
    refine ih (fun k hk ↦ hb0 k (Nat.lt_succ_of_lt hk)) g' (fun k hk ↦ ?_) (fun _ ↦ ?_)
    · cases m with
      | zero => omega
      | succ m' =>
        have hk1 : k < m' := by omega
        have hk_m1 : k + 1 < m' + 2 := by omega
        obtain ⟨gp, hgp, hgb, gp', hgp', hbd⟩ := hmain k hk_m1
        have hs1 : g'.s.get? k = some gp :=
          (GenContFract.squashGCF_nth_of_lt hk1).trans hgp
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk1) with hlt | heq
        · have hs2 : g'.s.get? (k + 1) = some gp' :=
            (GenContFract.squashGCF_nth_of_lt hlt).trans hgp'
          exact ⟨gp, hs1, hgb, gp', hs2, hbd⟩
        · obtain ⟨gp_tip, hgp_tip, _⟩ := htip (Nat.succ_pos (m' + 1))
          simp only [Nat.succ_sub_one] at hgp_tip
          have hgp'm : g.s.get? m' = some gp' := by rwa [← heq]
          have heq' : k + 1 = m' := heq
          have hs_eq : g'.s.get? (k + 1) = some ⟨gp'.a, gp'.b + gp_tip.a / gp_tip.b⟩ := by
            rw [heq']
            dsimp only [g', GenContFract.squashGCF]
            exact GenContFract.squashSeq_nth_of_not_terminated hgp'm hgp_tip
          exact ⟨gp, hs1, hgb, ⟨gp'.a, gp'.b + gp_tip.a / gp_tip.b⟩, hs_eq, hbd⟩
    · cases m with
      | zero => omega
      | succ m' =>
        simp only [Nat.succ_sub_one]
        have hm_lt : m' + 1 < m' + 2 := Nat.lt_succ_self (m' + 1)
        obtain ⟨gp, hgp, hgb, gp', hgp', hbd⟩ := hmain m' hm_lt
        obtain ⟨gp_tip, hgp_tip, htip_ge⟩ := htip (Nat.succ_pos (m' + 1))
        simp only [Nat.succ_sub_one] at hgp_tip
        rw [hgp'] at hgp_tip
        cases hgp_tip
        have hs_eq : g'.s.get? m' = some ⟨gp.a, gp.b + gp'.a / gp'.b⟩ := by
          dsimp only [g', GenContFract.squashGCF]
          exact GenContFract.squashSeq_nth_of_not_terminated hgp hgp'
        refine ⟨⟨gp.a, gp.b + gp'.a / gp'.b⟩, hs_eq, ?_⟩
        have hb0_m' : 0 < b0 m' := hb0 m' (by omega)
        have hb0_s : 0 < b0 (m' + 1) := hb0 (m' + 1) (by omega)
        have hgp'_pos : 0 < gp'.b := (div_pos hb0_s two_pos).trans_le htip_ge
        have habs_div : |gp'.a / gp'.b| ≤ b0 m' / 2 := by
          rw [abs_div, abs_of_pos hgp'_pos, div_le_div_iff₀ hgp'_pos two_pos]
          have h1 : |gp'.a| * 2 ≤ (b0 m' * b0 (m' + 1)) / 2 := by
            linarith
          have h2 : (b0 m' * b0 (m' + 1)) / 2 ≤ b0 m' * gp'.b := by
            calc
              b0 m' * b0 (m' + 1) / 2 = b0 m' * (b0 (m' + 1) / 2) := by ring
              _ ≤ b0 m' * gp'.b := mul_le_mul_of_nonneg_left htip_ge hb0_m'.le
          exact h1.trans h2
        have hneg_le : -(b0 m' / 2) ≤ gp'.a / gp'.b := (abs_le.mp habs_div).1
        dsimp only
        linarith

/-- Coincidence of recursive convergents `(genContFractOfSeq a b).convs n = A_n / B_n` and direct
continued-fraction truncations `(genContFractOfSeq a b).convs' n` for every `n : ℕ`, whenever
`0 < b (k + 1)` and `4 * |a (k + 2)| ≤ b (k + 1) * b (k + 2)` for all `k : ℕ`. -/
theorem genContFractOfSeq_convs_eq_convs' {a b : ℕ → K}
    (hb : ∀ k : ℕ, 0 < b (k + 1))
    (hdom : ∀ k : ℕ, 4 * |a (k + 2)| ≤ b (k + 1) * b (k + 2))
    (n : ℕ) :
    (genContFractOfSeq a b).convs n = (genContFractOfSeq a b).convs' n := by
  refine convs_eq_convs'_of_tailBound n (fun k ↦ b (k + 1)) (fun k _ ↦ hb k)
    (genContFractOfSeq a b) (fun k _ ↦ ?_) (fun hn0 ↦ ?_)
  · refine ⟨⟨a (k + 1), b (k + 1)⟩, genContFractOfSeq_s_get a b k, le_rfl,
      ⟨a (k + 2), b (k + 2)⟩, genContFractOfSeq_s_get a b (k + 1), hdom k⟩
  · refine ⟨⟨a n, b n⟩, ?_, ?_⟩
    · rw [← Nat.sub_add_cancel hn0]
      exact genContFractOfSeq_s_get a b (n - 1)
    · have hpos : 0 < b n := by simpa [Nat.sub_add_cancel hn0] using hb (n - 1)
      dsimp only
      rw [Nat.sub_add_cancel hn0]
      linarith

end OrderedFieldEquiv

end Papers.arxiv_2103_03554
