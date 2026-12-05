module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Value distribution and
   uniqueness for q-difference of meromorphic functions Sharing Two Sets", arXiv:2103.03630,
   https://arxiv.org/abs/2103.03630. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MeromorphicDifference.Valiron
public import PaperLib.Analysis.Nevanlinna.QShiftLemma
public import PaperLib.Analysis.Nevanlinna.WeightedSharing
public import PaperLib.Analysis.Nevanlinna.ZeroExponent
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.Analysis.Nevanlinna.RamifiedSecondMain
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Definitions and Canonical Bridges for `arXiv:2103.03630`

Formalizes the paper's `q`-shift, `q`-difference, iterated `q`-difference, linear `q`-shift, and
linear `q`-difference operators `qShift`, `qDiff`, `iterQDiff`, `linearQShift`, `linearQDiff`, the
shared target sets `rootSet` (`S₁ = {b | b^n = a^n}`), `rootSetTop`, and `inftySet` (`S₂ = {⊤}`),
the logarithmic small-function predicate `IsLogSmallFunction` (bridged from
`ValueDistribution.IsSmallFunction`), and algebraic/Nevanlinna bridges connecting them to `Mathlib`
and `PaperLib` canonical carriers.

## Main declarations

* `Papers.arxiv_2103_03630.qShift`, `Papers.arxiv_2103_03630.qDiff`,
  `Papers.arxiv_2103_03630.iterQDiff`: `E_{q,c} f`, `Δ_{q,c} f`, and `Δ_{q,c}^k f`.
* `Papers.arxiv_2103_03630.linearQShift`, `Papers.arxiv_2103_03630.linearQDiff`,
  `Papers.arxiv_2103_03630.linearQDiff_eq_linearQShift_sub`,
  `Papers.arxiv_2103_03630.iterQDiff_zero_eq_linearQDiff`,
  `Papers.arxiv_2103_03630.linearQShift_iterQDiff_zero`,
  `Papers.arxiv_2103_03630.linearQDiff_iterQDiff_zero`: linear operators `L_k(f, E_q)` and
  `L_k(f, Δ)` (`e1.1a`, `e1.1`), their expansion identity, and the `c = 0` specializations to
  `iterQDiff`.
* `Papers.arxiv_2103_03630.rootSet`, `Papers.arxiv_2103_03630.inftySet`,
  `Papers.arxiv_2103_03630.rootSetTop`,
  `Papers.arxiv_2103_03630.rootSet_eq_image_primitiveRoot`,
  `Papers.arxiv_2103_03630.rootSetTop_eq_image_primitiveRoot`: shared target sets `S₁` and
  `S₂ = {⊤}` and their primitive-root characterizations.
* `Papers.arxiv_2103_03630.IsLogSmallFunction`,
  `Papers.arxiv_2103_03630.isLogSmallFunction_of_isSmallFunction`: logarithmic small-function
  predicate `T(r, α) = S_log(r, f)` and its bridge from `ValueDistribution.IsSmallFunction`.
* Meromorphicity, differentiability, order-zero preservation, polynomial zero-set bounds, and
  weighted-sharing bridges (`meromorphic_linearQShift`, `meromorphic_linearQDiff`,
  `nevanlinnaOrder_linearQShift_eq_zero`, `nevanlinnaOrder_linearQDiff_eq_zero`,
  `sharesSet_S1_iff`, `sharesSet_S2_iff`, `distinctZeroCount`,
  `exists_truncatedLogCounting_polynomial_comp_zero_le`).

## Source correspondence

Goutam Haldar, *Value distribution and uniqueness for q-difference of meromorphic functions
Sharing Two Sets*, `arXiv:2103.03630v1`, `main.tex`, Section 1
(Definitions 1.1–1.6, Equations `(e1.1a)`–`(e1.1)`).

## Source notes

In `arXiv:2103.03630v1` (`main.tex:90`), the specialization of
`L_k(f, Δ)` with `q_j = q^j`, `c_j = c`, and `a_j = (-1)^(k - j) * Nat.choose k j` reduces to
`Δ_{q,c}^k f` in the `c = 0` case (`linearQShift_iterQDiff_zero` for all `k : ℕ` and
`linearQDiff_iterQDiff_zero` for `1 ≤ k`); for `c ≠ 0` and `k = 1`, `L_1(f, Δ)` evaluates to
`f(q * z + c) - f(z + c)` rather than `f(q * z + c) - f(z)`.
-/

public section

open Complex Filter Function MeromorphicOn Polynomial Set ValueDistribution

namespace Papers.arxiv_2103_03630

/-! ### `q`-Shift and `q`-Difference Operators -/

section Operators

/-- The `q`-shift operator `E_{q,c} f(z) = f(q * z + c)`. -/
def qShift (q c : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (q * z + c)

theorem qShift_def (q c : ℂ) (f : ℂ → ℂ) :
    qShift q c f = fun z ↦ f (q * z + c) := by rfl

@[simp]
theorem qShift_apply (q c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    qShift q c f z = f (q * z + c) := by rfl

/-- The `q`-difference operator `Δ_{q,c} f(z) = f(q * z + c) - f(z)`. -/
def qDiff (q c : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (q * z + c) - f z

theorem qDiff_def (q c : ℂ) (f : ℂ → ℂ) :
    qDiff q c f = fun z ↦ f (q * z + c) - f z := by rfl

@[simp]
theorem qDiff_apply (q c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    qDiff q c f z = f (q * z + c) - f z := by rfl

theorem qDiff_eq_qShift_sub (q c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    qDiff q c f z = qShift q c f z - f z := by rfl

/-- The iterated `q`-difference operator `Δ_{q,c}^k f` for `k : ℕ`: `iterQDiff q c 0 f = f` and
`iterQDiff q c (k + 1) f = qDiff q c (iterQDiff q c k f)`. For `k ≥ 1` this matches the paper's
recursive definition `Δ_{q,c}^k f := Δ_{q,c}^{k-1}(Δ_{q,c} f)`. -/
def iterQDiff (q c : ℂ) : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | k + 1, f => qDiff q c (iterQDiff q c k f)

@[simp]
theorem iterQDiff_zero (q c : ℂ) (f : ℂ → ℂ) :
    iterQDiff q c 0 f = f := by rfl

@[simp]
theorem iterQDiff_succ (q c : ℂ) (k : ℕ) (f : ℂ → ℂ) :
    iterQDiff q c (k + 1) f = qDiff q c (iterQDiff q c k f) := by rfl

theorem iterQDiff_one (q c : ℂ) (f : ℂ → ℂ) :
    iterQDiff q c 1 f = qDiff q c f := by rfl

theorem iterQDiff_succ_right (q c : ℂ) (k : ℕ) (f : ℂ → ℂ) :
    iterQDiff q c (k + 1) f = iterQDiff q c k (qDiff q c f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [iterQDiff_succ, ih, ← iterQDiff_succ]

/-- The linear `q`-shift operator
`L_k(f, E_q)(z) = ∑ j ∈ Finset.range (k + 1), a j * f (q j * z + c j)` (`e1.1a`). -/
def linearQShift (k : ℕ) (a q c : ℕ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), a j * qShift (q j) (c j) f z

theorem linearQShift_def (k : ℕ) (a q c : ℕ → ℂ) (f : ℂ → ℂ) :
    linearQShift k a q c f =
      fun z ↦ ∑ j ∈ Finset.range (k + 1), a j * qShift (q j) (c j) f z := by rfl

@[simp]
theorem linearQShift_apply (k : ℕ) (a q c : ℕ → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    linearQShift k a q c f z =
      ∑ j ∈ Finset.range (k + 1), a j * qShift (q j) (c j) f z := by rfl

/-- The linear `q`-difference operator
`L_k(f, Δ)(z) = ∑ j ∈ Finset.range (k + 1), a j * Δ_{q_j, c_j} f(z)` (`e1.1`). -/
def linearQDiff (k : ℕ) (a q c : ℕ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), a j * qDiff (q j) (c j) f z

theorem linearQDiff_def (k : ℕ) (a q c : ℕ → ℂ) (f : ℂ → ℂ) :
    linearQDiff k a q c f =
      fun z ↦ ∑ j ∈ Finset.range (k + 1), a j * qDiff (q j) (c j) f z := by rfl

@[simp]
theorem linearQDiff_apply (k : ℕ) (a q c : ℕ → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    linearQDiff k a q c f z =
      ∑ j ∈ Finset.range (k + 1), a j * qDiff (q j) (c j) f z := by rfl

/-- Equation following `(e1.1)` in `main.tex`:
`L_k(f, Δ)(z) = L_k(f, E_q)(z) - (∑ j ∈ range (k + 1), a j) * f z`. -/
theorem linearQDiff_eq_linearQShift_sub (k : ℕ) (a q c : ℕ → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    linearQDiff k a q c f z =
      linearQShift k a q c f z - (∑ j ∈ Finset.range (k + 1), a j) * f z := by
  simp only [linearQDiff_apply, linearQShift_apply, qDiff_apply, qShift_apply, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_mul]

/-- Binomial expansion of the pure-scaling iterated `q`-difference `Δ_{q,0}^k f` at `c = 0`,
matching `linearQShift` for all `k : ℕ` (`linearQShift_iterQDiff_zero`) and `linearQDiff` for
`1 ≤ k` (`linearQDiff_iterQDiff_zero`) with `a j = (-1) ^ (k - j) * Nat.choose k j`,
`q j = q ^ j`, and `c _ = 0`. -/
theorem iterQDiff_zero_eq_linearQDiff (q : ℂ) (k : ℕ) (f : ℂ → ℂ) :
    iterQDiff q 0 k f =
      fun z ↦ ∑ j ∈ Finset.range (k + 1),
        (((-1 : ℂ) ^ (k - j)) * (Nat.choose k j : ℂ)) * f (q ^ j * z) := by
  induction k generalizing f with
  | zero =>
    ext z
    simp [iterQDiff_zero]
  | succ k ih =>
    ext z
    rw [iterQDiff_succ, qDiff_apply]
    have ihq := congrFun (ih f) (q * z)
    have ihz := congrFun (ih f) z
    simp only [add_zero] at ihq ihz ⊢
    rw [ihq, ihz]
    have hq_shift : ∀ j ∈ Finset.range (k + 1), f (q ^ j * (q * z)) = f (q ^ (j + 1) * z) := by
      intro j _
      rw [pow_succ, mul_assoc]
    have hsum1 :
        ∑ j ∈ Finset.range (k + 1),
            ((-1 : ℂ) ^ (k - j) * ↑(k.choose j)) * f (q ^ j * (q * z)) =
          ∑ j ∈ Finset.Ico 1 (k + 2),
            ((-1 : ℂ) ^ (k + 1 - j) * ↑(k.choose (j - 1))) * f (q ^ j * z) := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hq_shift j hj]]
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.reduceSubDiff]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_comm 1 j, Nat.add_sub_cancel]
      have : k + 1 - (j + 1) = k - j := by omega
      rw [this]
    rw [hsum1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    have hsplit1 :
        ∑ j ∈ Finset.Ico 1 (k + 2),
            ((-1 : ℂ) ^ (k + 1 - j) * ↑(k.choose (j - 1))) * f (q ^ j * z) =
          (∑ j ∈ Finset.Ico 1 (k + 1),
            ((-1 : ℂ) ^ (k + 1 - j) * ↑(k.choose (j - 1))) * f (q ^ j * z)) +
          f (q ^ (k + 1) * z) := by
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
      simp
    have hsplit2 :
        ∑ j ∈ Finset.range (k + 1),
            -(((-1 : ℂ) ^ (k - j) * ↑(k.choose j)) * f (q ^ j * z)) =
          ((-1 : ℂ) ^ (k + 1) * f (q ^ 0 * z)) +
          ∑ j ∈ Finset.Ico 1 (k + 1),
            ((-1 : ℂ) ^ (k + 1 - j) * ↑(k.choose j)) * f (q ^ j * z) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 1)]
      congr 1
      · simp [pow_succ']
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
        rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ']
        ring
    have hrhs_split :
        ∑ j ∈ Finset.range (k + 2),
            ((-1 : ℂ) ^ (k + 1 - j) * ↑((k + 1).choose j)) * f (q ^ j * z) =
          ((-1 : ℂ) ^ (k + 1) * f (q ^ 0 * z)) +
          (∑ j ∈ Finset.Ico 1 (k + 1),
            ((-1 : ℂ) ^ (k + 1 - j) * ↑((k + 1).choose j)) * f (q ^ j * z)) +
          f (q ^ (k + 1) * z) := by
      rw [Finset.sum_range_succ, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 1)]
      simp
    rw [hsplit1, hsplit2, hrhs_split]
    have hmid :
        (∑ j ∈ Finset.Ico 1 (k + 1),
            ((-1 : ℂ) ^ (k + 1 - j) * ↑(k.choose (j - 1))) * f (q ^ j * z)) +
          (∑ j ∈ Finset.Ico 1 (k + 1),
            ((-1 : ℂ) ^ (k + 1 - j) * ↑(k.choose j)) * f (q ^ j * z)) =
          ∑ j ∈ Finset.Ico 1 (k + 1),
            ((-1 : ℂ) ^ (k + 1 - j) * ↑((k + 1).choose j)) * f (q ^ j * z) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [Nat.succ_sub_one, Nat.choose_succ_succ', Nat.cast_add]
      ring
    linear_combination hmid

/-- For all `k : ℕ`, `linearQShift` with binomial weights `(-1) ^ (k - j) * Nat.choose k j`,
scales `q ^ j`, and shifts `0` equals `iterQDiff q 0 k f`. -/
theorem linearQShift_iterQDiff_zero (q : ℂ) (k : ℕ) (f : ℂ → ℂ) :
    linearQShift k (fun j ↦ (-1 : ℂ) ^ (k - j) * (Nat.choose k j : ℂ))
      (fun j ↦ q ^ j) (fun _ ↦ 0) f = iterQDiff q 0 k f := by
  ext z
  rw [iterQDiff_zero_eq_linearQDiff]
  dsimp only
  simp only [linearQShift_apply, qShift_apply, add_zero]

/-- For `1 ≤ k`, `linearQDiff` with binomial weights `(-1) ^ (k - j) * Nat.choose k j`,
scales `q ^ j`, and shifts `0` equals `iterQDiff q 0 k f`. -/
theorem linearQDiff_iterQDiff_zero (q : ℂ) {k : ℕ} (hk : 1 ≤ k) (f : ℂ → ℂ) :
    linearQDiff k (fun j ↦ (-1 : ℂ) ^ (k - j) * (Nat.choose k j : ℂ))
      (fun j ↦ q ^ j) (fun _ ↦ 0) f = iterQDiff q 0 k f := by
  have hsum : ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (Nat.choose k j : ℂ) = 0 := by
    have hpow := add_pow (1 : ℂ) (-1 : ℂ) k
    rw [show (1 : ℂ) + (-1 : ℂ) = 0 by ring, zero_pow (by omega)] at hpow
    simp only [one_pow, one_mul] at hpow
    exact hpow.symm
  rw [← linearQShift_iterQDiff_zero q k f]
  ext z
  rw [linearQDiff_eq_linearQShift_sub, hsum, zero_mul, sub_zero]

end Operators

/-! ### Meromorphicity, Differentiability, and Order Zero Preservation -/

section Regularity

theorem meromorphic_qShift {f : ℂ → ℂ} (hf : Meromorphic f) {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    Meromorphic (qShift q c f) := by
  rw [qShift_def]
  exact ValueDistribution.meromorphic_qShift hf hq c

theorem differentiable_qShift {f : ℂ → ℂ} (hf : Differentiable ℂ f) (q c : ℂ) :
    Differentiable ℂ (qShift q c f) := fun z ↦
  hf.comp (((differentiable_const q).mul differentiable_id).add_const c) z

theorem meromorphic_qDiff {f : ℂ → ℂ} (hf : Meromorphic f) {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    Meromorphic (qDiff q c f) := by
  rw [qDiff_def]
  exact (ValueDistribution.meromorphic_qShift hf hq c).sub hf

theorem differentiable_qDiff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (q c : ℂ) :
    Differentiable ℂ (qDiff q c f) :=
  (differentiable_qShift hf q c).sub hf

theorem meromorphic_iterQDiff {f : ℂ → ℂ} (hf : Meromorphic f) {q : ℂ} (hq : q ≠ 0) (c : ℂ)
    (k : ℕ) : Meromorphic (iterQDiff q c k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact meromorphic_qDiff ih hq c

theorem differentiable_iterQDiff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (q c : ℂ) (k : ℕ) :
    Differentiable ℂ (iterQDiff q c k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact differentiable_qDiff ih q c

theorem meromorphic_linearQShift {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ)
    (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0) :
    Meromorphic (linearQShift k a q c f) := by
  rw [linearQShift_def]
  exact Meromorphic.fun_sum fun j hj ↦
    (Meromorphic.const (a j)).mul (meromorphic_qShift hf (hq j (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hj))) (c j))

theorem differentiable_linearQShift {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ)
    (a q c : ℕ → ℂ) : Differentiable ℂ (linearQShift k a q c f) :=
  Differentiable.fun_sum fun j _ ↦
    (differentiable_const (a j)).mul (differentiable_qShift hf (q j) (c j))

theorem meromorphic_linearQDiff {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ)
    (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0) :
    Meromorphic (linearQDiff k a q c f) := by
  rw [linearQDiff_def]
  exact Meromorphic.fun_sum fun j hj ↦
    (Meromorphic.const (a j)).mul (meromorphic_qDiff hf (hq j (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hj))) (c j))

theorem differentiable_linearQDiff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ)
    (a q c : ℕ → ℂ) : Differentiable ℂ (linearQDiff k a q c f) :=
  Differentiable.fun_sum fun j _ ↦
    (differentiable_const (a j)).mul (differentiable_qDiff hf (q j) (c j))

theorem nevanlinnaOrder_const_mul_le (s : ℂ) {f : ℂ → ℂ} (hf : Meromorphic f) :
    nevanlinnaOrder (fun z ↦ s * f z) ≤ nevanlinnaOrder f := by
  by_cases hs : s = 0
  · subst hs
    have h0 : (fun z ↦ (0 : ℂ) * f z) = (Polynomial.C (0 : ℂ)).eval := by ext z; simp
    rw [h0, nevanlinnaOrder_polynomial_eval]
    exact bot_le
  · exact (nevanlinnaOrder_mul_le (Meromorphic.const s) hf).trans (by
      have hc : nevanlinnaOrder (fun _ : ℂ ↦ s) = 0 := by
        simpa using nevanlinnaOrder_polynomial_eval (Polynomial.C s)
      simp [hc])

theorem nevanlinnaOrder_qShift_eq_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    nevanlinnaOrder (qShift q c f) = 0 := by
  rw [qShift_def, ValueDistribution.nevanlinnaOrder_qShift hf hq c, hord]

theorem nevanlinnaOrder_qDiff_eq_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    nevanlinnaOrder (qDiff q c f) = 0 := by
  rw [← nonpos_iff_eq_zero, qDiff_def]
  exact (nevanlinnaOrder_sub_le (ValueDistribution.meromorphic_qShift hf hq c) hf).trans
    (by simp [ValueDistribution.nevanlinnaOrder_qShift hf hq c, hord])

theorem nevanlinnaOrder_linearQShift_eq_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0) :
    nevanlinnaOrder (linearQShift k a q c f) = 0 := by
  rw [← nonpos_iff_eq_zero]
  have hsum : ∀ n : ℕ, n ≤ k + 1 →
      nevanlinnaOrder (fun z ↦ ∑ j ∈ Finset.range n, a j * qShift (q j) (c j) f z) ≤ 0 := by
    intro n hn
    induction n with
    | zero =>
      have h0 : (fun z : ℂ ↦ ∑ j ∈ Finset.range 0, a j * qShift (q j) (c j) f z) =
          (Polynomial.C (0 : ℂ)).eval := by ext z; simp
      rw [h0, nevanlinnaOrder_polynomial_eval]
    | succ n ih =>
      have hmero_sum : Meromorphic (fun z ↦ ∑ j ∈ Finset.range n, a j * qShift (q j) (c j) f z) :=
        Meromorphic.fun_sum fun j hj ↦ (Meromorphic.const (a j)).mul
          (meromorphic_qShift hf (hq j (by have := Finset.mem_range.mp hj; omega)) (c j))
      have hqn : q n ≠ 0 := hq n (by omega)
      have hmero_term : Meromorphic (fun z ↦ a n * qShift (q n) (c n) f z) :=
        (Meromorphic.const (a n)).mul (meromorphic_qShift hf hqn (c n))
      have hord_term : nevanlinnaOrder (fun z ↦ a n * qShift (q n) (c n) f z) ≤ 0 :=
        (nevanlinnaOrder_const_mul_le (a n) (meromorphic_qShift hf hqn (c n))).trans
          (nevanlinnaOrder_qShift_eq_zero hf hord hqn (c n)).le
      have hfun : (fun z ↦ ∑ j ∈ Finset.range (n + 1), a j * qShift (q j) (c j) f z) =
          (fun z ↦ ∑ j ∈ Finset.range n, a j * qShift (q j) (c j) f z) +
            (fun z ↦ a n * qShift (q n) (c n) f z) := by
        ext z; simp [Finset.sum_range_succ]
      rw [hfun]
      exact (nevanlinnaOrder_add_le hmero_sum hmero_term).trans
        (max_le (ih (by omega)) hord_term)
  simpa [linearQShift_def] using hsum (k + 1) le_rfl

theorem nevanlinnaOrder_linearQDiff_eq_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0) :
    nevanlinnaOrder (linearQDiff k a q c f) = 0 := by
  have hfun : linearQDiff k a q c f =
      linearQShift k a q c f - fun z ↦ (∑ j ∈ Finset.range (k + 1), a j) * f z := by
    ext z; exact linearQDiff_eq_linearQShift_sub k a q c f z
  rw [← nonpos_iff_eq_zero, hfun]
  have hord1 := nevanlinnaOrder_linearQShift_eq_zero hf hord k a q c hq
  have hord2 : nevanlinnaOrder (fun z ↦ (∑ j ∈ Finset.range (k + 1), a j) * f z) ≤ 0 :=
    (nevanlinnaOrder_const_mul_le _ hf).trans hord.le
  exact (nevanlinnaOrder_sub_le (meromorphic_linearQShift hf k a q c hq)
    ((Meromorphic.const _).mul hf)).trans (max_le hord1.le hord2)

end Regularity

/-! ### Small Functions, Root Sets, and Sharing Bridges -/

section SmallFunctionsAndSets

/-- `α` is a logarithmic small function of `f` (`T(r, α) = S_log(r, f)`). -/
def IsLogSmallFunction (f α : ℂ → ℂ) : Prop :=
  IsLogSmallError f (characteristic α ⊤)

theorem isLogSmallFunction_def (f α : ℂ → ℂ) :
    IsLogSmallFunction f α ↔ IsLogSmallError f (characteristic α ⊤) := Iff.rfl

/-- Every small function in the canonical `ValueDistribution.IsSmallFunction` sense is a
logarithmic small function. -/
theorem isLogSmallFunction_of_isSmallFunction {f α : ℂ → ℂ}
    (h : ValueDistribution.IsSmallFunction f α) : IsLogSmallFunction f α :=
  h.isSmallError.isLogSmallError

theorem IsLogSmallFunction.isLogSmallError_characteristic_inv {f α : ℂ → ℂ}
    (hf : Meromorphic f) (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hα : Meromorphic α) (hsm : IsLogSmallFunction f α) :
    IsLogSmallError f (characteristic α⁻¹ ⊤) := by
  set K : ℝ := max |Real.log ‖α 0‖| |Real.log ‖meromorphicTrailingCoeffAt α 0‖|
  refine IsLogSmallError.of_abs_le ?_ (hsm.add (IsLogSmallError.of_const_of_not_const hf hne K))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have h1 := abs_le.mp (characteristic_sub_characteristic_inv_le hα (R := r))
  have hTα : 0 ≤ characteristic α ⊤ r := characteristic_nonneg hr1
  have hTαi : 0 ≤ characteristic α⁻¹ ⊤ r := characteristic_nonneg hr1
  have hK : 0 ≤ K := (abs_nonneg _).trans (le_max_left _ _)
  rw [abs_of_nonneg hTαi, abs_of_nonneg (add_nonneg hTα hK)]
  linarith

/-- The finite set `S₁ = {b ∈ ℂ | b^n = a^n}` of `n`-th roots of `a^n` for `a ≠ 0` and `n ≥ 1`. -/
noncomputable def rootSet (a : ℂ) (n : ℕ) : Finset ℂ :=
  ((Polynomial.X ^ n - Polynomial.C (a ^ n) : ℂ[X]).roots).toFinset

theorem mem_rootSet_iff (a : ℂ) {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    w ∈ rootSet a n ↔ w ^ n = a ^ n := by
  have hne : (Polynomial.X ^ n - Polynomial.C (a ^ n) : ℂ[X]) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C (a ^ n) (by omega)).ne_zero
  rw [rootSet, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
  simp [sub_eq_zero]

theorem card_rootSet {a : ℂ} (ha : a ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (rootSet a n).card = n := by
  classical
  let P : ℂ[X] := Polynomial.X ^ n - Polynomial.C (a ^ n)
  have hsep : P.Separable :=
    Polynomial.separable_X_pow_sub_C (a ^ n) (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero n ha)
  have hdeg : P.natDegree = n := Polynomial.natDegree_X_pow_sub_C (a ^ n)
  rw [rootSet, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
    IsAlgClosed.card_roots_eq_natDegree (k := ℂ) (p := P), hdeg]

/-- The finite set `S₁ = {b ∈ ℂ | b^n = a^n}` viewed in `WithTop ℂ`. -/
noncomputable def rootSetTop (a : ℂ) (n : ℕ) : Finset (WithTop ℂ) :=
  (rootSet a n).image WithTop.some

theorem rootSetTop_def (a : ℂ) (n : ℕ) :
    rootSetTop a n = (rootSet a n).image WithTop.some := by rfl

/-- Primitive-root enumeration of `rootSet a n`: for `1 ≤ n` and a primitive `n`-th root of unity
`ω`, `rootSet a n` is the image of `Finset.range n` under `j ↦ a * ω ^ j`. -/
theorem rootSet_eq_image_primitiveRoot (a : ℂ) {n : ℕ} (hn : 1 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    rootSet a n = (Finset.range n).image (fun j ↦ a * ω ^ j) := by
  ext w
  rw [mem_rootSet_iff a hn w, Finset.mem_image]
  constructor
  · intro hw
    by_cases ha : a = 0
    · subst ha
      rw [zero_pow (by omega)] at hw
      exact ⟨0, Finset.mem_range.mpr (by omega), by rw [eq_zero_of_pow_eq_zero hw, zero_mul]⟩
    · have : NeZero n := ⟨by omega⟩
      have hdiv : (w / a) ^ n = 1 := by
        rw [div_pow, hw, div_self (pow_ne_zero n ha)]
      obtain ⟨j, hj, hj_eq⟩ := hω.eq_pow_of_pow_eq_one hdiv
      refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
      calc
        a * ω ^ j = a * (w / a) := by rw [hj_eq]
        _ = w := mul_div_cancel₀ w ha
  · rintro ⟨j, _, rfl⟩
    rw [mul_pow, ← pow_mul, mul_comm j n, pow_mul, hω.pow_eq_one, one_pow, mul_one]

/-- Primitive-root enumeration of `rootSetTop a n`: for `1 ≤ n` and a primitive `n`-th root of
unity `ω`, `rootSetTop a n` is the image of `Finset.range n` under
`j ↦ ((a * ω ^ j : ℂ) : WithTop ℂ)`. -/
theorem rootSetTop_eq_image_primitiveRoot (a : ℂ) {n : ℕ} (hn : 1 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    rootSetTop a n = (Finset.range n).image (fun j ↦ ((a * ω ^ j : ℂ) : WithTop ℂ)) := by
  ext x
  simp only [rootSetTop_def, Finset.mem_image, rootSet_eq_image_primitiveRoot a hn hω]
  constructor
  · rintro ⟨w, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨a * ω ^ j, ⟨j, hj, rfl⟩, rfl⟩

/-- The target set `S₂ = {∞}` in `WithTop ℂ`. -/
def inftySet : Finset (WithTop ℂ) := {⊤}

@[simp]
theorem inftySet_def : inftySet = ({⊤} : Finset (WithTop ℂ)) := by rfl

theorem sharesSet_S1_iff {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hgnc : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    {a : ℂ} (ha : a ≠ 0) {n : ℕ} (hn : 1 ≤ n) (w : ℕ∞) :
    SharesSetWithWeight f g (rootSetTop a n) w ↔
      SharesValueWithWeight (fun z ↦ (f z / a) ^ n) (fun z ↦ (g z / a) ^ n) 1 w := by
  rw [rootSetTop,
    ← sharesValueWithWeight_pow_div_one_iff hf hg hfnc hgnc ha hn (rootSet a n)
      (mem_rootSet_iff a hn) w]

theorem sharesSet_S2_iff (f g : ℂ → ℂ) (w : ℕ∞) :
    SharesSetWithWeight f g inftySet w ↔ SharesValueWithWeight f g ⊤ w := by
  rw [inftySet_def, sharesSetWithWeight_singleton_iff]

/-- Number `m` of distinct zeros of a nonzero polynomial `P : ℂ[X]`, i.e., `P.roots.toFinset.card`.
-/
noncomputable def distinctZeroCount (P : ℂ[X]) : ℕ :=
  P.roots.toFinset.card

theorem distinctZeroCount_def (P : ℂ[X]) :
    distinctZeroCount P = P.roots.toFinset.card := by rfl

theorem distinctZeroCount_le_natDegree (P : ℂ[X]) :
    distinctZeroCount P ≤ P.natDegree := by
  classical
  exact (Multiset.toFinset_card_le _).trans
    (by rw [IsAlgClosed.card_roots_eq_natDegree (k := ℂ) (p := P)])

/-- Bound on `N̄(r, 0; P(f))`: every zero of `P(f)` is a `b`-point of `f` for some root
`b ∈ P.roots.toFinset`, so `N̄(r, 0; P(f)) ≤ ∑ b ∈ P.roots.toFinset, N̄(r, b; f)` and hence
`N̄(r, 0; P(f)) ≤ m * T(r, f) + C` where `m = distinctZeroCount P`. -/
theorem truncatedLogCounting_polynomial_comp_zero_le_sum {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ}
    (hf : Meromorphic f) (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting (fun z ↦ P.eval (f z)) 0 r ≤
      ∑ b ∈ P.roots.toFinset, truncatedLogCounting f b r := by
  classical
  have hsplit : P = C P.leadingCoeff * (P.roots.map fun b ↦ X - C b).prod :=
    (IsAlgClosed.splits P).eq_prod_roots
  have heval_eq : (fun z ↦ P.eval (f z)) =
      P.leadingCoeff • fun z ↦ (P.roots.map (fun b ↦ f z - b)).prod := by
    ext z
    conv_lhs => rw [hsplit]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map]
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hsub_mero : ∀ b : ℂ, Meromorphic (fun z ↦ f z - b) :=
    fun b ↦ hf.fun_sub (Meromorphic.const b)
  have hsub_ntop : ∀ b : ℂ, ∀ z : ℂ, meromorphicOrderAt (fun w ↦ f w - b) z ≠ ⊤ := by
    intro b z htop
    have hzero :=
      ((hsub_mero b).exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩
    exact hne ⟨b, hzero.mono fun _ hz ↦ sub_eq_zero.mp hz⟩
  have hprod_eq : (fun z ↦ (P.roots.map (fun b ↦ f z - b)).prod) =
      ∏ b ∈ P.roots.toFinset, (fun z ↦ (f z - b) ^ P.roots.count b) := by
    ext z
    simp [Finset.prod_multiset_map_count]
  have hpow_mero : ∀ b : ℂ, Meromorphic (fun z ↦ (f z - b) ^ P.roots.count b) :=
    fun b z ↦ (hsub_mero b z).pow (P.roots.count b)
  have hdiv_prod :
      divisor (fun z ↦ P.eval (f z)) Set.univ =
        ∑ b ∈ P.roots.toFinset, P.roots.count b • divisor (fun z ↦ f z - b) Set.univ := by
    rw [heval_eq, divisor_const_smul hlc, hprod_eq]
    have hdp := divisor_prod (s := P.roots.toFinset) (U := Set.univ)
      (f := fun b z ↦ (f z - b) ^ P.roots.count b)
      (fun b _ ↦ (hpow_mero b).meromorphicOn)
      (fun b _ z _ ↦ by
        change meromorphicOrderAt (fun w ↦ (f w - b) ^ P.roots.count b) z ≠ ⊤
        have hpow_fn : (fun w ↦ (f w - b) ^ P.roots.count b) =
            (fun w ↦ f w - b) ^ P.roots.count b := rfl
        rw [hpow_fn, meromorphicOrderAt_pow (hsub_mero b z)]
        exact WithTop.mul_ne_top WithTop.coe_ne_top (hsub_ntop b z))
    rw [hdp]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact divisor_fun_pow (hsub_mero b).meromorphicOn (P.roots.count b)
  rw [← logCounting_valueDivisor_truncate₁]
  simp_rw [← logCounting_valueDivisor_truncate₁]
  have hsum_map : ∑ b ∈ P.roots.toFinset, (valueDivisor f b).truncate₁.logCounting r =
      (∑ b ∈ P.roots.toFinset, (valueDivisor f b).truncate₁).logCounting r := by
    rw [map_sum, Finset.sum_apply]
  rw [hsum_map]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
  simp only [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply,
    Function.locallyFinsuppWithin.truncate_apply, valueDivisor_zero, valueDivisor_coe, hdiv_prod]
  have hpos_nn : ∀ b : ℂ, 0 ≤ (divisor (fun w ↦ f w - b) Set.univ)⁺ z := fun b ↦ by
    rw [Function.locallyFinsuppWithin.posPart_apply]
    exact le_max_right _ _
  by_cases hneg : ∃ b ∈ P.roots.toFinset, divisor (fun w ↦ f w - b) Set.univ z < 0
  · obtain ⟨b₀, _, hb₀⟩ := hneg
    have hpole : 0 < valueMultiplicity f ⊤ z := by
      have hm := (hsub_mero b₀).meromorphicOn.divisor_apply (mem_univ z)
      have hord_lt : meromorphicOrderAt (fun w ↦ f w - b₀) z < 0 := by
        cases h : meromorphicOrderAt (fun w ↦ f w - b₀) z with
        | top => exact absurd h (hsub_ntop b₀ z)
        | coe k =>
          rw [h, WithTop.untop₀_coe] at hm
          exact WithTop.coe_lt_coe.mpr (by omega)
      have hsub_eq : (fun w ↦ f w - b₀) = f + fun _ ↦ -b₀ := by
        ext w; simp [sub_eq_add_neg]
      rw [hsub_eq, meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-b₀) z) _] at hord_lt
      · rw [valueMultiplicity_top, hf.meromorphicOn.divisor_apply (mem_univ z)]
        cases hf_ord : meromorphicOrderAt f z with
        | top => simp [hf_ord] at hord_lt
        | coe m =>
          have hm_neg : m < 0 := WithTop.coe_lt_coe.mp (hf_ord ▸ hord_lt)
          simp [WithTop.untop₀_coe]; omega
      · by_contra hle; push Not at hle
        have hnonneg : (0 : WithTop ℤ) ≤ meromorphicOrderAt f z :=
          le_trans analyticAt_const.meromorphicOrderAt_nonneg hle
        have hord_nn : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ f w - b₀) z := by
          rw [hsub_eq]
          exact le_trans (le_min hnonneg analyticAt_const.meromorphicOrderAt_nonneg)
            (meromorphicOrderAt_add (hf z) (MeromorphicAt.const (-b₀) z))
        exact not_le_of_gt hord_lt hord_nn
    have hall_le : ∀ b : ℂ, divisor (fun w ↦ f w - b) Set.univ z ≤ 0 := fun b ↦ by
      rw [(hsub_mero b).meromorphicOn.divisor_apply (mem_univ z)]
      have hlt : meromorphicOrderAt f z < 0 := by
        rw [valueMultiplicity_top, hf.meromorphicOn.divisor_apply (mem_univ z)] at hpole
        cases hf_ord : meromorphicOrderAt f z with
        | top =>
          exfalso
          exact hne ⟨0, (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, hf_ord⟩⟩
        | coe m =>
          rw [hf_ord, WithTop.untop₀_coe] at hpole
          exact WithTop.coe_lt_coe.mpr (by omega)
      have hsub_eq : (fun w ↦ f w - b) = f + fun _ ↦ -b := by ext w; simp [sub_eq_add_neg]
      rw [hsub_eq, meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-b) z)
        (hlt.trans_le analyticAt_const.meromorphicOrderAt_nonneg)]
      cases hf_ord : meromorphicOrderAt f z with
      | top => simp [hf_ord] at hlt
      | coe m =>
        have hm_neg : m < 0 := WithTop.coe_lt_coe.mp (hf_ord ▸ hlt)
        simp [WithTop.untop₀_coe]; omega
    have hsum_le : (∑ b ∈ P.roots.toFinset,
        (P.roots.count b • divisor (fun w ↦ f w - b) Set.univ) z) ≤ 0 :=
      Finset.sum_nonpos fun b _ ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hall_le b)
    have hpos0 : ((∑ b ∈ P.roots.toFinset,
        P.roots.count b • divisor (fun w ↦ f w - b) Set.univ)⁺) z = 0 := by
      rw [Function.locallyFinsuppWithin.posPart_apply, Function.locallyFinsuppWithin.coe_sum,
        Finset.sum_apply]
      exact posPart_eq_zero.mpr hsum_le
    rw [hpos0, min_eq_left zero_le_one]
    exact Finset.sum_nonneg fun b _ ↦ le_min (hpos_nn b) zero_le_one
  · push Not at hneg
    by_cases hpos : ∃ b ∈ P.roots.toFinset, 0 < divisor (fun w ↦ f w - b) Set.univ z
    · obtain ⟨b₀, hb₀_mem, hb₀_pos⟩ := hpos
      have hterm_ge : 1 ≤ min ((divisor (fun w ↦ f w - b₀) Set.univ)⁺ z) 1 := by
        have hp : (divisor (fun w ↦ f w - b₀) Set.univ)⁺ z =
            divisor (fun w ↦ f w - b₀) Set.univ z := by
          rw [Function.locallyFinsuppWithin.posPart_apply]
          exact posPart_eq_self.mpr hb₀_pos.le
        rw [hp]
        exact le_min hb₀_pos le_rfl
      have hsum_ge : 1 ≤ ∑ b ∈ P.roots.toFinset,
          min ((divisor (fun w ↦ f w - b) Set.univ)⁺ z) 1 := by
        have hle := Finset.single_le_sum (f := fun b ↦
            min ((divisor (fun w ↦ f w - b) Set.univ)⁺ z) 1)
          (fun b _ ↦ le_min (hpos_nn b) zero_le_one)
          hb₀_mem
        exact hterm_ge.trans hle
      exact (min_le_right _ _).trans hsum_ge
    · push Not at hpos
      have hall0 : ∀ b ∈ P.roots.toFinset, divisor (fun w ↦ f w - b) Set.univ z = 0 := fun b hb ↦
        le_antisymm (hpos b hb) (hneg b hb)
      have hsum0 : (∑ b ∈ P.roots.toFinset,
          (P.roots.count b • divisor (fun w ↦ f w - b) Set.univ) z) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by simp [hall0 b hb]
      rw [Function.locallyFinsuppWithin.posPart_apply, Function.locallyFinsuppWithin.coe_sum,
        Finset.sum_apply, hsum0, posPart_zero, min_eq_left zero_le_one]
      exact Finset.sum_nonneg fun b _ ↦ le_min (hpos_nn b) zero_le_one

/-- Counting bound `N̄(r, 0; P(f)) ≤ m * T(r, f) + C` where `m = distinctZeroCount P`. -/
theorem exists_truncatedLogCounting_polynomial_comp_zero_le {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ}
    (hf : Meromorphic f) (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
      truncatedLogCounting (fun z ↦ P.eval (f z)) 0 r ≤
        (distinctZeroCount P : ℝ) * characteristic f ⊤ r + C := by
  let K : ℂ → ℝ := fun b ↦
    (Real.posLog ‖b‖ + Real.log 2) +
      max |Real.log ‖f 0 - b‖| |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ f z - b) 0‖|
  have hK_nn : ∀ b : ℂ, 0 ≤ K b := fun b ↦ by
    dsimp [K]
    have := Real.posLog_nonneg (x := ‖b‖)
    have := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
    have := le_max_left |Real.log ‖f 0 - b‖|
      |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ f z - b) 0‖|
    linarith [abs_nonneg (Real.log ‖f 0 - b‖)]
  refine ⟨∑ b ∈ P.roots.toFinset, K b, Finset.sum_nonneg fun b _ ↦ hK_nn b, fun r hr ↦ ?_⟩
  have hsum := truncatedLogCounting_polynomial_comp_zero_le_sum hP hf hne hr
  have hterm : ∀ b : ℂ, truncatedLogCounting f b r ≤ characteristic f ⊤ r + K b := fun b ↦ by
    have h1 := truncatedLogCounting_le (f := f) (a := b) hr
    have h2 : logCounting f b r ≤ characteristic (fun z ↦ f z - b)⁻¹ ⊤ r := by
      have hp0 : 0 ≤ proximity (fun z ↦ f z - b)⁻¹ ⊤ r :=
        proximity_nonneg (f := (fun z ↦ f z - b)⁻¹) (a := ⊤) r
      have hlog : logCounting (fun z ↦ f z - b)⁻¹ ⊤ r = logCounting f b r := by
        rw [logCounting_inv, logCounting_coe_eq_logCounting_sub_const_zero]
        rfl
      change logCounting f b r ≤ proximity (fun z ↦ f z - b)⁻¹ ⊤ r +
        logCounting (fun z ↦ f z - b)⁻¹ ⊤ r
      rw [hlog]; linarith
    have h3 :
        -max |Real.log ‖f 0 - b‖| |Real.log ‖meromorphicTrailingCoeffAt (fun i ↦ f i - b) 0‖| ≤
          characteristic (fun i ↦ f i - b) ⊤ r -
            characteristic (fun i ↦ f i - b)⁻¹ ⊤ r :=
      (abs_le.mp (characteristic_sub_characteristic_inv_le
        (hf.fun_sub (Meromorphic.const b)) (R := r))).1
    have h4 :
        -(Real.posLog ‖b‖ + Real.log 2) ≤
          characteristic f ⊤ r - characteristic (fun x ↦ f x - b) ⊤ r :=
      (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := b) (r := r)
        hf)).1
    dsimp only [K]
    linarith
  calc truncatedLogCounting (fun z ↦ P.eval (f z)) 0 r
      ≤ ∑ b ∈ P.roots.toFinset, truncatedLogCounting f b r := hsum
    _ ≤ ∑ b ∈ P.roots.toFinset, (characteristic f ⊤ r + K b) :=
        Finset.sum_le_sum fun b _ ↦ hterm b
    _ = (distinctZeroCount P : ℝ) * characteristic f ⊤ r + ∑ b ∈ P.roots.toFinset, K b := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, distinctZeroCount_def]

end SmallFunctionsAndSets

end Papers.arxiv_2103_03630
