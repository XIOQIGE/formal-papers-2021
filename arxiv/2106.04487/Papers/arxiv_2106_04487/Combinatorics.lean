module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Paul Ryan, Sebastian Ament, Carla P.
   Gomes, Anil Damle, "The Fast Kernel Transform", arXiv:2106.04487 (v1),
   https://arxiv.org/abs/2106.04487. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.Binomial
public import TauCeti.RingTheory.MvPolynomial.Harmonic

/-!
# Combinatorial Identities and Multipole Term Counts for the Fast Kernel Transform

Formalizes the Bernoulli-triangle recurrence, Jenson's combinatorial identity, the dimension formula
for degree-`k` hyperspherical harmonics, and the exact multipole expansion term count
`\sum_{k=0}^P |\mathcal{H}_k| \lfloor (P - k)/2 + 1 \rfloor = \binom{d+P}{P}`.

## Main declarations

* `Papers.arxiv_2106_04487.bernoulliTriangle`,
  `Papers.arxiv_2106_04487.bernoulliTriangle_zero_right`,
  `Papers.arxiv_2106_04487.bernoulliTriangle_self`,
  `Papers.arxiv_2106_04487.bernoulliTriangle_succ_succ`: Bernoulli's triangle partial sums and
  recurrence.
* `Papers.arxiv_2106_04487.jenson_rhs_identity`,
  `Papers.arxiv_2106_04487.sum_choose_succ_eq_sum_choose_double`,
  `Papers.arxiv_2106_04487.sum_choose_succ_eq_sum_choose_double_int`: Jenson's combinatorial
  identity and its Bernoulli-triangle corollary over `ℕ` and `ℤ`.
* `Papers.arxiv_2106_04487.harmonicDim`,
  `Papers.arxiv_2106_04487.finrank_harmonicSubmodule_eq_harmonicDim`: dimension of degree-`k`
  hyperspherical harmonics in `ℝ^d`.
* `Papers.arxiv_2106_04487.radialRankBound`, `Papers.arxiv_2106_04487.fktTermCount`,
  `Papers.arxiv_2106_04487.fktTermCount_eq_choose`: exact total expansion term count
  `\mathcal{P} = \binom{d+P}{P}`.

## Source correspondence

* Ryan, Ament, Gomes, and Damle, *The Fast Kernel Transform*, `arXiv:2106.04487v1`
  (`neurips_2021.tex`):
  - `\label{lm:jensen}` (lines 677–718): `bernoulliTriangle`, `jenson_rhs_identity`,
    `sum_choose_succ_eq_sum_choose_double_int`, `sum_choose_succ_eq_sum_choose_double`.
  - `\label{sec:complex}` & `\label{sec:numterms}`, Eq. (20) (`\label{eq:num_multipoles}`, lines
    389–422, 1072–1169): `harmonicDim`, `finrank_harmonicSubmodule_eq_harmonicDim`,
    `radialRankBound`, `fktTermCount`, `fktTermCount_eq_choose`.

## Source notes

In line 688 of `neurips_2021.tex`, the diagonal entry `b_{m,m} = \sum_{k=0}^m \binom{m+1}{k}`
equals `2^{m+1} - 1` (formalized in `bernoulliTriangle_self`), and `\label{lm:jensen}` holds
unconditionally for all `m : ℤ` via generalized binomial coefficients `Ring.choose`.
-/

public section

open Finset

namespace Papers.arxiv_2106_04487

section BernoulliAndJenson

/-- The `(m, n)` entry of Bernoulli's triangle, `b_{m,n} = \sum_{k=0}^n \binom{m+1}{k}`. -/
def bernoulliTriangle (m n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (m + 1).choose k

/-- Unfolding equation for `bernoulliTriangle`. -/
theorem bernoulliTriangle_def (m n : ℕ) :
    bernoulliTriangle m n = ∑ k ∈ Finset.range (n + 1), (m + 1).choose k := by
  rfl

@[simp]
theorem bernoulliTriangle_zero_right (m : ℕ) : bernoulliTriangle m 0 = 1 := by
  simp [bernoulliTriangle]

/-- Diagonal value `b_{m,m} = 2^{m+1} - 1` of Bernoulli's triangle. -/
theorem bernoulliTriangle_self (m : ℕ) : bernoulliTriangle m m = 2 ^ (m + 1) - 1 := by
  have hsum : ∑ k ∈ Finset.range (m + 2), (m + 1).choose k = 2 ^ (m + 1) :=
    Nat.sum_range_choose (m + 1)
  rw [Finset.sum_range_succ, Nat.choose_self] at hsum
  unfold bernoulliTriangle
  omega

/-- Pascal-type recurrence `b_{m+1,n+1} = b_{m,n+1} + b_{m,n}` for Bernoulli's triangle. -/
theorem bernoulliTriangle_succ_succ (m n : ℕ) :
    bernoulliTriangle (m + 1) (n + 1) = bernoulliTriangle m (n + 1) + bernoulliTriangle m n := by
  unfold bernoulliTriangle
  rw [Finset.sum_range_succ' (fun k ↦ (m + 2).choose k) (n + 1),
    Finset.sum_range_succ' (fun k ↦ (m + 1).choose k) (n + 1)]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Finset.sum_add_distrib]
  omega

private lemma alt_sum_choose_mul_choose_add (N c : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ (N - k) * (N.choose k : ℤ) * ((c + k).choose N : ℤ) = 1 := by
  induction N generalizing c with
  | zero => simp
  | succ N ih =>
    have hsplit_head :
        ∑ k ∈ Finset.range (N + 2),
          (-1 : ℤ) ^ (N + 1 - k) * ((N + 1).choose k : ℤ) * ((c + k).choose (N + 1) : ℤ) =
        (-1 : ℤ) ^ (N + 1) * ((c).choose (N + 1) : ℤ) +
        ∑ k ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ (N - k) * (((N.choose k : ℤ) + (N.choose (k + 1) : ℤ)) *
            ((c + (k + 1)).choose (N + 1) : ℤ)) := by
      rw [Finset.sum_range_succ'
        (fun k ↦ (-1 : ℤ) ^ (N + 1 - k) * ((N + 1).choose k : ℤ) *
          ((c + k).choose (N + 1) : ℤ)) (N + 1)]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub : N + 1 - (k + 1) = N - k := by omega
      rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
      ring
    have hsplit_two :
        (∑ k ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ (N - k) * (((N.choose k : ℤ) + (N.choose (k + 1) : ℤ)) *
            ((c + (k + 1)).choose (N + 1) : ℤ))) =
        (∑ k ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ (N - k) * (N.choose k : ℤ) * ((c + k + 1).choose (N + 1) : ℤ)) +
        ∑ k ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ (N - k) * (N.choose (k + 1) : ℤ) * ((c + (k + 1)).choose (N + 1) : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have harg : c + (k + 1) = c + k + 1 := by omega
      rw [harg]
      ring
    have hshift :
        (-1 : ℤ) ^ (N + 1) * ((c).choose (N + 1) : ℤ) +
          (∑ k ∈ Finset.range (N + 1),
            (-1 : ℤ) ^ (N - k) * (N.choose (k + 1) : ℤ) * ((c + (k + 1)).choose (N + 1) : ℤ)) =
        - ∑ k ∈ Finset.range (N + 1),
            (-1 : ℤ) ^ (N - k) * (N.choose k : ℤ) * ((c + k).choose (N + 1) : ℤ) := by
      rw [Finset.sum_range_succ'
        (fun k ↦ (-1 : ℤ) ^ (N - k) * (N.choose k : ℤ) * ((c + k).choose (N + 1) : ℤ)) N,
        Finset.sum_range_succ
        (fun k ↦ (-1 : ℤ) ^ (N - k) * (N.choose (k + 1) : ℤ) * ((c + (k + 1)).choose (N + 1) : ℤ))
          N]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero,
        Nat.choose_succ_self, Nat.cast_zero]
      have hterms :
          ∑ k ∈ Finset.range N,
            (-1 : ℤ) ^ (N - (k + 1)) * (N.choose (k + 1) : ℤ) *
              ((c + (k + 1)).choose (N + 1) : ℤ) =
          - ∑ k ∈ Finset.range N,
              (-1 : ℤ) ^ (N - k) * (N.choose (k + 1) : ℤ) *
                ((c + (k + 1)).choose (N + 1) : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k < N := Finset.mem_range.mp hk
        have hp : (-1 : ℤ) ^ (N - k) = -((-1 : ℤ) ^ (N - (k + 1))) := by
          rw [show N - k = (N - (k + 1)) + 1 by omega, pow_succ]
          ring
        rw [hp]
        ring
      rw [hterms]
      ring
    have hpas :
        (∑ k ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ (N - k) * (N.choose k : ℤ) * ((c + k + 1).choose (N + 1) : ℤ)) +
        (- ∑ k ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ (N - k) * (N.choose k : ℤ) * ((c + k).choose (N + 1) : ℤ)) =
        ∑ k ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ (N - k) * (N.choose k : ℤ) * ((c + k).choose N : ℤ) := by
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [hsplit_head, hsplit_two, ← add_assoc, add_comm ((-1 : ℤ) ^ (N + 1) * _), add_assoc,
      hshift, hpas, ih c]

private lemma choose_mul_choose_add_eq (N k : ℕ) (hk : k ≤ N) :
    (2 * k + 1).choose k * (N + k + 1).choose (N - k) =
      N.choose k * (N + k + 1).choose N := by
  have h1 : (2 * k + 1).choose k * k.factorial * (k + 1).factorial = (2 * k + 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + 1 by omega)
    rw [show 2 * k + 1 - k = k + 1 by omega] at h
    exact h
  have h2 : (N + k + 1).choose (N - k) * (N - k).factorial * (2 * k + 1).factorial =
      (N + k + 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show N - k ≤ N + k + 1 by omega)
    rw [show N + k + 1 - (N - k) = 2 * k + 1 by omega] at h
    exact h
  have h3 : N.choose k * k.factorial * (N - k).factorial = N.factorial :=
    Nat.choose_mul_factorial_mul_factorial hk
  have h4 : (N + k + 1).choose N * N.factorial * (k + 1).factorial = (N + k + 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show N ≤ N + k + 1 by omega)
    rw [show N + k + 1 - N = k + 1 by omega] at h
    exact h
  have hpos : 0 < k.factorial * (k + 1).factorial * (N - k).factorial * N.factorial := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (2 * k + 1).choose k * (N + k + 1).choose (N - k) *
        (k.factorial * (k + 1).factorial * (N - k).factorial * N.factorial)
      = ((2 * k + 1).choose k * k.factorial * (k + 1).factorial) *
          (N + k + 1).choose (N - k) * (N - k).factorial * N.factorial := by ring
    _ = (N + k + 1).choose (N - k) * (N - k).factorial * (2 * k + 1).factorial * N.factorial := by
          rw [h1]; ring
    _ = (N + k + 1).factorial * N.factorial := by rw [h2]
    _ = ((N + k + 1).choose N * N.factorial * (k + 1).factorial) *
          (N.choose k * k.factorial * (N - k).factorial) := by rw [← h4, ← h3]
    _ = N.choose k * (N + k + 1).choose N *
          (k.factorial * (k + 1).factorial * (N - k).factorial * N.factorial) := by ring

/-- Generalized binomial-sum identity over `ℤ` valid for all `m : ℤ` and `n : ℕ`:
`\sum_{k=0}^n \binom{m+1}{k} = \sum_{k=0}^n \binom{2k+1}{k} \binom{m-(2k+1)}{n-k}` via
`Ring.choose`. -/
theorem sum_choose_succ_eq_sum_choose_double_int (m : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Ring.choose (m + 1) k =
      ∑ k ∈ Finset.range (n + 1),
        ((2 * k + 1).choose k : ℤ) * Ring.choose (m - (2 * k + 1 : ℤ)) (n - k) := by
  have h1 : ∀ (x : ℤ) (r : ℕ),
      ∑ k ∈ Finset.range (r + 1), Ring.choose (x + 1) k =
        ∑ k ∈ Finset.range (r + 1), Ring.choose (x - (k : ℤ)) (r - k) * (2 : ℤ) ^ k := by
    intro x r
    induction r generalizing x with
    | zero => simp
    | succ r ih =>
      have hpas :
          ∑ k ∈ Finset.range (r + 2), Ring.choose (x + 1) k =
            (∑ k ∈ Finset.range (r + 2), Ring.choose x k) +
            ∑ k ∈ Finset.range (r + 1), Ring.choose x k := by
        rw [Finset.sum_range_succ' (fun k ↦ Ring.choose (x + 1) k) (r + 1),
          Finset.sum_range_succ' (fun k ↦ Ring.choose x k) (r + 1)]
        simp only [Ring.choose_zero_right, Ring.choose_succ_succ, Finset.sum_add_distrib]
        ring
      have hsplit_lhs :
          ∑ k ∈ Finset.range (r + 2), Ring.choose x k =
            (∑ k ∈ Finset.range (r + 1), Ring.choose x k) + Ring.choose x (r + 1) :=
        Finset.sum_range_succ (fun k ↦ Ring.choose x k) (r + 1)
      have hsplit_rhs :
          ∑ k ∈ Finset.range (r + 2), Ring.choose (x - (k : ℤ)) (r + 1 - k) * (2 : ℤ) ^ k =
            (∑ k ∈ Finset.range (r + 1), Ring.choose (x - 1 - (k : ℤ)) (r - k) * (2 : ℤ) ^ k) * 2 +
              Ring.choose x (r + 1) := by
        rw [Finset.sum_range_succ'
          (fun k ↦ Ring.choose (x - (k : ℤ)) (r + 1 - k) * (2 : ℤ) ^ k) (r + 1)]
        simp only [Nat.cast_zero, sub_zero, Nat.sub_zero, pow_zero, mul_one]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsub : r + 1 - (k + 1) = r - k := by omega
        have harg : x - ↑(k + 1) = x - 1 - (k : ℤ) := by push_cast; ring
        rw [hsub, harg, pow_succ, mul_assoc]
      have hih := ih (x - 1)
      rw [sub_add_cancel] at hih
      rw [hpas, hsplit_lhs, hih, hsplit_rhs]
      ring
  have h2 : ∀ (r : ℕ) (x : ℤ),
      ∑ k ∈ Finset.range (r + 1),
        ((2 * k + 1).choose k : ℤ) * Ring.choose (x - (2 * k + 1 : ℤ)) (r - k) =
      ∑ k ∈ Finset.range (r + 1), Ring.choose (x - (k : ℤ)) (r - k) * (2 : ℤ) ^ k := by
    intro r
    induction r with
    | zero => intro x; simp
    | succ r ih =>
      let diff : ℤ → ℤ := fun x ↦
        (∑ k ∈ Finset.range (r + 2),
          ((2 * k + 1).choose k : ℤ) * Ring.choose (x - (2 * k + 1 : ℤ)) (r + 1 - k)) -
        ∑ k ∈ Finset.range (r + 2), Ring.choose (x - (k : ℤ)) (r + 1 - k) * (2 : ℤ) ^ k
      have hstep : ∀ x : ℤ, diff (x + 1) = diff x := by
        intro x
        dsimp only [diff]
        have hsplit : ∀ k ∈ Finset.range (r + 2),
            ((2 * k + 1).choose k : ℤ) * Ring.choose (x + 1 - (2 * k + 1 : ℤ)) (r + 1 - k) =
            ((2 * k + 1).choose k : ℤ) * Ring.choose (x - (2 * k + 1 : ℤ)) (r + 1 - k) +
            if k = r + 1 then 0 else
              ((2 * k + 1).choose k : ℤ) * Ring.choose (x - (2 * k + 1 : ℤ)) (r - k) := by
          intro k hk
          have hk_lt : k < r + 2 := Finset.mem_range.mp hk
          by_cases hkr : k = r + 1
          · subst hkr; simp
          · simp only [hkr, ↓reduceIte]
            have hsub : r + 1 - k = (r - k) + 1 := by omega
            have harg : x + 1 - (2 * k + 1 : ℤ) = (x - (2 * k + 1 : ℤ)) + 1 := by ring
            rw [hsub, harg, Ring.choose_succ_succ, mul_add]
            ring
        have hsplit_r : ∀ k ∈ Finset.range (r + 2),
            Ring.choose (x + 1 - (k : ℤ)) (r + 1 - k) * (2 : ℤ) ^ k =
            Ring.choose (x - (k : ℤ)) (r + 1 - k) * (2 : ℤ) ^ k +
            if k = r + 1 then 0 else
              Ring.choose (x - (k : ℤ)) (r - k) * (2 : ℤ) ^ k := by
          intro k hk
          have hk_lt : k < r + 2 := Finset.mem_range.mp hk
          by_cases hkr : k = r + 1
          · subst hkr; simp
          · simp only [hkr, ↓reduceIte]
            have hsub : r + 1 - k = (r - k) + 1 := by omega
            have harg : x + 1 - (k : ℤ) = (x - (k : ℤ)) + 1 := by ring
            rw [hsub, harg, Ring.choose_succ_succ, add_mul]
            ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
          Finset.sum_congr rfl hsplit_r, Finset.sum_add_distrib,
          Finset.sum_range_succ (fun k ↦ if k = r + 1 then (0 : ℤ) else
            ((2 * k + 1).choose k : ℤ) * Ring.choose (x - (2 * k + 1 : ℤ)) (r - k)) (r + 1),
          Finset.sum_range_succ (fun k ↦ if k = r + 1 then (0 : ℤ) else
            Ring.choose (x - (k : ℤ)) (r - k) * (2 : ℤ) ^ k) (r + 1)]
        simp only [↓reduceIte, add_zero]
        have hif1 :
            ∑ k ∈ Finset.range (r + 1), (if k = r + 1 then (0 : ℤ) else
              ((2 * k + 1).choose k : ℤ) * Ring.choose (x - (2 * k + 1 : ℤ)) (r - k)) =
            ∑ k ∈ Finset.range (r + 1),
              ((2 * k + 1).choose k : ℤ) * Ring.choose (x - (2 * k + 1 : ℤ)) (r - k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hne : k ≠ r + 1 := by have := Finset.mem_range.mp hk; omega
          simp [hne]
        have hif2 :
            ∑ k ∈ Finset.range (r + 1), (if k = r + 1 then (0 : ℤ) else
              Ring.choose (x - (k : ℤ)) (r - k) * (2 : ℤ) ^ k) =
            ∑ k ∈ Finset.range (r + 1), Ring.choose (x - (k : ℤ)) (r - k) * (2 : ℤ) ^ k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hne : k ≠ r + 1 := by have := Finset.mem_range.mp hk; omega
          simp [hne]
        rw [hif1, hif2, ih x]
        ring
      have hconst : ∀ y : ℤ, diff y = diff 0 := by
        intro y
        obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg y
        · induction k with
          | zero => simp
          | succ k ihk =>
            rw [Nat.cast_succ, hstep, ihk]
        · induction k with
          | zero => simp
          | succ k ihk =>
            have hpred : (-(↑(k + 1) : ℤ)) + 1 = -(k : ℤ) := by push_cast; ring
            have h1 := hstep (-(↑(k + 1) : ℤ))
            rw [hpred] at h1
            rw [← h1, ihk]
      have hneg1 : diff (-1) = 0 := by
        dsimp only [diff]
        have hl :
            ∑ k ∈ Finset.range (r + 2),
              ((2 * k + 1).choose k : ℤ) *
                Ring.choose ((-1 : ℤ) - (2 * k + 1 : ℤ)) (r + 1 - k) = 1 := by
          have hterm : ∀ k ∈ Finset.range (r + 2),
              ((2 * k + 1).choose k : ℤ) *
                Ring.choose ((-1 : ℤ) - (2 * k + 1 : ℤ)) (r + 1 - k) =
              (-1 : ℤ) ^ (r + 1 - k) * (((r + 1).choose k : ℕ) : ℤ) *
                ((((r + 1) + 1 + k).choose (r + 1) : ℕ) : ℤ) := by
            intro k hk
            have hk_lt : k < r + 2 := Finset.mem_range.mp hk
            have harg : (-1 : ℤ) - (2 * k + 1 : ℤ) = -((2 * k + 2 : ℕ) : ℤ) := by
              push_cast; ring
            rw [harg, Ring.choose_neg]
            have harg2 : ((2 * k + 2 : ℕ) : ℤ) + ((r + 1 - k : ℕ) : ℤ) - 1 =
                (((r + 1) + k + 1 : ℕ) : ℤ) := by
              have hle : k ≤ r + 1 := by omega
              rw [Nat.cast_sub hle]
              push_cast
              ring
            rw [harg2, Ring.choose_natCast]
            simp only [Int.negOnePow_def]
            have hcomb :
                (((2 * k + 1).choose k * ((r + 1) + k + 1).choose (r + 1 - k) : ℕ) : ℤ) =
                ((((r + 1).choose k) * ((r + 1) + 1 + k).choose (r + 1) : ℕ) : ℤ) := by
              have h := choose_mul_choose_add_eq (r + 1) k (by omega)
              rw [show r + 1 + 1 + k = r + 1 + k + 1 by omega]
              exact_mod_cast h
            push_cast at hcomb
            calc
              ((2 * k + 1).choose k : ℤ) *
                  ((-1 : ℤ) ^ (r + 1 - k) * (((r + 1 + k + 1).choose (r + 1 - k) : ℕ) : ℤ))
                = (-1 : ℤ) ^ (r + 1 - k) *
                    (((2 * k + 1).choose k : ℤ) *
                      (((r + 1 + k + 1).choose (r + 1 - k) : ℕ) : ℤ)) := by ring
              _ = (-1 : ℤ) ^ (r + 1 - k) *
                    (((r + 1).choose k : ℤ) * (((r + 1 + 1 + k).choose (r + 1) : ℕ) : ℤ)) := by
                  rw [hcomb]
              _ = (-1 : ℤ) ^ (r + 1 - k) * (((r + 1).choose k : ℕ) : ℤ) *
                    ((((r + 1) + 1 + k).choose (r + 1) : ℕ) : ℤ) := by ring
          rw [Finset.sum_congr rfl hterm]
          exact alt_sum_choose_mul_choose_add (r + 1) (r + 2)
        have hr :
            ∑ k ∈ Finset.range (r + 2),
              Ring.choose ((-1 : ℤ) - (k : ℤ)) (r + 1 - k) * (2 : ℤ) ^ k = 1 := by
          have h1_neg1 := h1 (-1) (r + 1)
          rw [neg_add_cancel] at h1_neg1
          rw [← h1_neg1, Finset.sum_range_succ' (fun k ↦ Ring.choose (0 : ℤ) k) (r + 1)]
          simp
        rw [hl, hr, sub_self]
      intro x
      have hx0 : diff x = 0 := by rw [hconst x, ← hconst (-1), hneg1]
      exact sub_eq_zero.mp hx0
  rw [h1 m n, h2 n m]

/-- Jenson's combinatorial identity over `ℕ`: for `2 * n ≤ m`,
`\sum_{k=0}^n \binom{2k+1}{k} \binom{m-(2k+1)}{n-k} = \sum_{k=0}^n \binom{m-k}{n-k} 2^k`. -/
theorem jenson_rhs_identity (m n : ℕ) (hm : 2 * n ≤ m) :
    ∑ k ∈ Finset.range (n + 1), (2 * k + 1).choose k * (m - (2 * k + 1)).choose (n - k) =
      ∑ k ∈ Finset.range (n + 1), (m - k).choose (n - k) * 2 ^ k := by
  have hint := sum_choose_succ_eq_sum_choose_double_int (m : ℤ) n
  have h1 : ∀ (x : ℤ) (r : ℕ),
      ∑ k ∈ Finset.range (r + 1), Ring.choose (x + 1) k =
        ∑ k ∈ Finset.range (r + 1), Ring.choose (x - (k : ℤ)) (r - k) * (2 : ℤ) ^ k := by
    intro x r
    induction r generalizing x with
    | zero => simp
    | succ r ih =>
      have hpas :
          ∑ k ∈ Finset.range (r + 2), Ring.choose (x + 1) k =
            (∑ k ∈ Finset.range (r + 2), Ring.choose x k) +
            ∑ k ∈ Finset.range (r + 1), Ring.choose x k := by
        rw [Finset.sum_range_succ' (fun k ↦ Ring.choose (x + 1) k) (r + 1),
          Finset.sum_range_succ' (fun k ↦ Ring.choose x k) (r + 1)]
        simp only [Ring.choose_zero_right, Ring.choose_succ_succ, Finset.sum_add_distrib]
        ring
      have hsplit_lhs :
          ∑ k ∈ Finset.range (r + 2), Ring.choose x k =
            (∑ k ∈ Finset.range (r + 1), Ring.choose x k) + Ring.choose x (r + 1) :=
        Finset.sum_range_succ (fun k ↦ Ring.choose x k) (r + 1)
      have hsplit_rhs :
          ∑ k ∈ Finset.range (r + 2), Ring.choose (x - (k : ℤ)) (r + 1 - k) * (2 : ℤ) ^ k =
            (∑ k ∈ Finset.range (r + 1), Ring.choose (x - 1 - (k : ℤ)) (r - k) * (2 : ℤ) ^ k) * 2 +
              Ring.choose x (r + 1) := by
        rw [Finset.sum_range_succ'
          (fun k ↦ Ring.choose (x - (k : ℤ)) (r + 1 - k) * (2 : ℤ) ^ k) (r + 1)]
        simp only [Nat.cast_zero, sub_zero, Nat.sub_zero, pow_zero, mul_one]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsub : r + 1 - (k + 1) = r - k := by omega
        have harg : x - ↑(k + 1) = x - 1 - (k : ℤ) := by push_cast; ring
        rw [hsub, harg, pow_succ, mul_assoc]
      have hih := ih (x - 1)
      rw [sub_add_cancel] at hih
      rw [hpas, hsplit_lhs, hih, hsplit_rhs]
      ring
  rw [h1 (m : ℤ) n] at hint
  have hl :
      ∑ k ∈ Finset.range (n + 1),
        ((2 * k + 1).choose k : ℤ) * Ring.choose ((m : ℤ) - (2 * k + 1 : ℤ)) (n - k) =
      ((∑ k ∈ Finset.range (n + 1),
        (2 * k + 1).choose k * (m - (2 * k + 1)).choose (n - k) : ℕ) : ℤ) := by
    push_cast
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    by_cases hkn : k = n
    · subst hkn
      simp
    · have hle : 2 * k + 1 ≤ m := by omega
      have hcast : (m : ℤ) - (2 * k + 1 : ℤ) = ((m - (2 * k + 1) : ℕ) : ℤ) := by
        rw [Nat.cast_sub hle]
        push_cast
        ring
      rw [hcast, Ring.choose_natCast]
  have hr :
      ∑ k ∈ Finset.range (n + 1), Ring.choose ((m : ℤ) - (k : ℤ)) (n - k) * (2 : ℤ) ^ k =
      ((∑ k ∈ Finset.range (n + 1), (m - k).choose (n - k) * 2 ^ k : ℕ) : ℤ) := by
    push_cast
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    have hle : k ≤ m := by omega
    have hcast : (m : ℤ) - (k : ℤ) = ((m - k : ℕ) : ℤ) := by rw [Nat.cast_sub hle]
    rw [hcast, Ring.choose_natCast]
  rw [hl, hr] at hint
  exact Int.ofNat.inj hint.symm

/-- Natural-number binomial identity: for `2 * n + 1 ≤ m`,
`\sum_{k=0}^n \binom{m+1}{k} = \sum_{k=0}^n \binom{2k+1}{k} \binom{m-(2k+1)}{n-k}`. -/
theorem sum_choose_succ_eq_sum_choose_double (m n : ℕ) (hm : 2 * n + 1 ≤ m) :
    ∑ k ∈ Finset.range (n + 1), (m + 1).choose k =
      ∑ k ∈ Finset.range (n + 1), (2 * k + 1).choose k * (m - (2 * k + 1)).choose (n - k) := by
  have hint := sum_choose_succ_eq_sum_choose_double_int (m : ℤ) n
  have hl :
      ∑ k ∈ Finset.range (n + 1), Ring.choose ((m : ℤ) + 1) k =
        ((∑ k ∈ Finset.range (n + 1), (m + 1).choose k : ℕ) : ℤ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcast : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, Ring.choose_natCast]
  have hr :
      ∑ k ∈ Finset.range (n + 1),
        ((2 * k + 1).choose k : ℤ) * Ring.choose ((m : ℤ) - (2 * k + 1 : ℤ)) (n - k) =
      ((∑ k ∈ Finset.range (n + 1),
        (2 * k + 1).choose k * (m - (2 * k + 1)).choose (n - k) : ℕ) : ℤ) := by
    push_cast
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    have hle : 2 * k + 1 ≤ m := by omega
    have hcast : (m : ℤ) - (2 * k + 1 : ℤ) = ((m - (2 * k + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rw [hcast, Ring.choose_natCast]
  rw [hl, hr] at hint
  exact Int.ofNat.inj hint

end BernoulliAndJenson

section HarmonicDimensionAndTermCount

private lemma choose_le_choose_add_one (a b : ℕ) : a.choose b ≤ (a + 1).choose (b + 1) := by
  rw [Nat.choose_succ_succ]
  exact Nat.le_add_right _ _

/-- Number of linearly independent hyperspherical harmonics of degree `k` in `d` dimensions:
`|\mathcal{H}_k| = \binom{k+d-1}{k} - \binom{k+d-3}{k-2}` for `k ≥ 2`, `d` for `k = 1`, and `1`
for `k = 0`. -/
def harmonicDim (d k : ℕ) : ℕ :=
  if k < 2 then (k + d - 1).choose k
  else (k + d - 1).choose k - (k + d - 3).choose (k - 2)

/-- Unfolding equation for `harmonicDim`. -/
theorem harmonicDim_def (d k : ℕ) :
    harmonicDim d k =
      if k < 2 then (k + d - 1).choose k
      else (k + d - 1).choose k - (k + d - 3).choose (k - 2) := by
  rfl

@[simp]
theorem harmonicDim_zero (d : ℕ) : harmonicDim d 0 = 1 := by
  simp [harmonicDim]

@[simp]
theorem harmonicDim_one {d : ℕ} (hd : 1 ≤ d) : harmonicDim d 1 = d := by
  simp [harmonicDim, show 1 + d - 1 = d by omega]

/-- Explicit binomial difference formula for `harmonicDim d (e + 2)`. -/
theorem harmonicDim_add_two (d e : ℕ) :
    harmonicDim d (e + 2) = (e + d + 1).choose (e + 2) - (e + d - 1).choose e := by
  simp [harmonicDim, show ¬ (e + 2 < 2) by omega, show e + 2 + d - 1 = e + d + 1 by omega,
    show e + 2 + d - 3 = e + d - 1 by omega]

/-- Dimension of the space of homogeneous harmonic polynomials of degree `k` in `d ≥ 1` variables
equals `harmonicDim d k`. -/
theorem finrank_harmonicSubmodule_eq_harmonicDim {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ k) = harmonicDim d k := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rcases k with _ | _ | e
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega)]
    simp
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega)]
    simp [hd]
  · rw [MvPolynomial.finrank_harmonicSubmodule_add_two, harmonicDim_add_two,
      Fintype.card_fin, Nat.multichoose_eq, Nat.multichoose_eq]
    have h1 : d + (e + 2) - 1 = e + d + 1 := by omega
    have h2 : d + e - 1 = e + d - 1 := by omega
    rw [h1, h2]

/-- Positivity `0 < harmonicDim d k` in dimensions `d ≥ 2`. -/
theorem harmonicDim_pos {d : ℕ} (hd : 2 ≤ d) (k : ℕ) : 0 < harmonicDim d k := by
  rcases k with _ | _ | e
  · simp
  · rw [harmonicDim_one (by omega)]; omega
  · rw [harmonicDim_add_two]
    have h1 : (e + d - 1).choose e ≤ (e + d).choose (e + 1) := by
      rw [show e + d = (e + d - 1) + 1 by omega]
      exact choose_le_choose_add_one _ _
    have h2 : (e + d).choose (e + 1) < (e + d + 1).choose (e + 2) := by
      rw [Nat.choose_succ_succ]
      exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))
    exact Nat.sub_pos_of_lt (lt_of_le_of_lt h1 h2)

/-- Parity-based upper bound `\lfloor (p - k + 2) / 2 \rfloor` on the radial expansion rank at
angular degree `k` and truncation order `p`. -/
def radialRankBound (p k : ℕ) : ℕ :=
  (p - k + 2) / 2

/-- Unfolding equation for `radialRankBound`. -/
theorem radialRankBound_def (p k : ℕ) : radialRankBound p k = (p - k + 2) / 2 := by
  rfl

/-- Equivalence `\lfloor (p - k + 2) / 2 \rfloor = \lfloor (p - k) / 2 \rfloor + 1`. -/
theorem radialRankBound_eq_div_add_one (p k : ℕ) :
    radialRankBound p k = (p - k) / 2 + 1 := by
  unfold radialRankBound
  omega

/-- Total number of multipole terms
`\mathcal{P} = \sum_{k=0}^P |\mathcal{H}_k| (\lfloor (P - k)/2 \rfloor + 1)` in `d` dimensions at
truncation order `P`. -/
def fktTermCount (d P : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (P + 1), harmonicDim d k * ((P - k) / 2 + 1)

/-- Unfolding equation for `fktTermCount`. -/
theorem fktTermCount_def (d P : ℕ) :
    fktTermCount d P = ∑ k ∈ Finset.range (P + 1), harmonicDim d k * ((P - k) / 2 + 1) := by
  rfl

private lemma harmonicDim_cast_int {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    (harmonicDim d k : ℤ) =
      ((k + d - 1).choose k : ℤ) -
        (if k < 2 then 0 else ((k + d - 3).choose (k - 2) : ℤ)) := by
  unfold harmonicDim
  split_ifs with hk
  · simp
  · have h1 : (k + d - 3).choose (k - 2) ≤ (k + d - 2).choose (k - 1) := by
      rw [show k + d - 2 = (k + d - 3) + 1 by omega, show k - 1 = (k - 2) + 1 by omega]
      exact choose_le_choose_add_one _ _
    have h2 : (k + d - 2).choose (k - 1) ≤ (k + d - 1).choose k := by
      rw [show k + d - 1 = (k + d - 2) + 1 by omega, show k = (k - 1) + 1 by omega]
      exact choose_le_choose_add_one _ _
    rw [Nat.cast_sub (le_trans h1 h2)]

private lemma sum_choose_add_hockey {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (k + d - 1).choose k = (d + m).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + d - 1 = d + m by omega,
      show d + (m + 1) = (d + m) + 1 by omega, Nat.choose_succ_succ, add_comm]

private lemma sum_harmonicDim_linear_part {d : ℕ} (hd : 3 ≤ d) (P : ℕ) :
    (∑ k ∈ Finset.range (P + 1), (harmonicDim d k : ℤ) * ((P : ℤ) + 1 - (k : ℤ))) =
      2 * ((d + P).choose P : ℤ) - ((d + P - 1).choose P : ℤ) := by
  rcases P with _ | _ | Q
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, harmonicDim_zero, Nat.cast_one,
      Nat.cast_zero, zero_add, sub_zero, mul_one, Nat.choose_zero_right]
    ring
  · simp only [zero_add, Finset.sum_range_succ, Finset.sum_range_zero, harmonicDim_zero,
      Nat.cast_zero, Nat.cast_one, sub_zero]
    rw [harmonicDim_one (by omega), show d + 1 - 1 = d by omega, Nat.choose_one_right,
      Nat.choose_one_right]
    push_cast
    ring
  · have hsplit :
        (∑ k ∈ Finset.range (Q + 3),
          (harmonicDim d k : ℤ) * (((Q + 2 : ℕ) : ℤ) + 1 - (k : ℤ))) =
        (∑ k ∈ Finset.range (Q + 3),
          ((k + d - 1).choose k : ℤ) * (((Q + 2 : ℕ) : ℤ) + 1 - (k : ℤ))) -
        ∑ k ∈ Finset.range (Q + 3),
          (if k < 2 then (0 : ℤ) else ((k + d - 3).choose (k - 2) : ℤ)) *
            (((Q + 2 : ℕ) : ℤ) + 1 - (k : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [harmonicDim_cast_int (by omega) k, sub_mul]
    have htail :
        (∑ k ∈ Finset.range (Q + 3),
          (if k < 2 then (0 : ℤ) else ((k + d - 3).choose (k - 2) : ℤ)) *
            (((Q + 2 : ℕ) : ℤ) + 1 - (k : ℤ))) =
        ∑ j ∈ Finset.range (Q + 1),
          ((j + d - 1).choose j : ℤ) * ((Q : ℤ) + 1 - (j : ℤ)) := by
      rw [Finset.sum_range_succ' _ (Q + 2), Finset.sum_range_succ' _ (Q + 1)]
      simp only [Nat.lt_succ_self, ↓reduceIte, zero_mul, add_zero, Nat.ofNat_pos]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [show ¬ (j + 2 < 2) by omega, ↓reduceIte,
        show j + 2 + d - 3 = j + d - 1 by omega, show j + 2 - 2 = j by omega]
      push_cast
      ring
    have hhead :
        (∑ k ∈ Finset.range (Q + 3),
          ((k + d - 1).choose k : ℤ) * (((Q + 2 : ℕ) : ℤ) + 1 - (k : ℤ))) =
        (∑ j ∈ Finset.range (Q + 1),
          ((j + d - 1).choose j : ℤ) * (((Q + 2 : ℕ) : ℤ) + 1 - (j : ℤ))) +
        2 * ((Q + d).choose (Q + 1) : ℤ) + ((Q + 1 + d).choose (Q + 2) : ℤ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : Q + 1 + d - 1 = Q + d := by omega
      have h2 : Q + 2 + d - 1 = Q + 1 + d := by omega
      rw [h1, h2]
      push_cast
      ring
    have hdiff :
        (∑ j ∈ Finset.range (Q + 1),
          ((j + d - 1).choose j : ℤ) * (((Q + 2 : ℕ) : ℤ) + 1 - (j : ℤ))) -
        (∑ j ∈ Finset.range (Q + 1),
          ((j + d - 1).choose j : ℤ) * ((Q : ℤ) + 1 - (j : ℤ))) =
        2 * ((d + Q).choose Q : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j ∈ Finset.range (Q + 1),
          ((j + d - 1).choose j : ℤ) * (((Q + 2 : ℕ) : ℤ) + 1 - (j : ℤ)) -
          ((j + d - 1).choose j : ℤ) * ((Q : ℤ) + 1 - (j : ℤ)) =
          2 * ((j + d - 1).choose j : ℤ) := by
        intro j _; push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hh : (∑ j ∈ Finset.range (Q + 1), ((j + d - 1).choose j : ℤ)) =
          ((d + Q).choose Q : ℤ) := by
        exact_mod_cast sum_choose_add_hockey (by omega) Q
      rw [hh]
    rw [hsplit, htail, hhead]
    have hpas_top : ((d + (Q + 2)).choose (Q + 2) : ℤ) =
        ((d + Q + 1).choose (Q + 1) : ℤ) + ((d + Q + 1).choose (Q + 2) : ℤ) := by
      rw [show d + (Q + 2) = (d + Q + 1) + 1 by omega]
      exact_mod_cast Nat.choose_succ_succ (d + Q + 1) (Q + 1)
    have hpas_mid : ((d + (Q + 2)).choose (Q + 1) : ℤ) =
        ((d + Q + 1).choose Q : ℤ) + ((d + Q + 1).choose (Q + 1) : ℤ) := by
      rw [show d + (Q + 2) = (d + Q + 1) + 1 by omega]
      exact_mod_cast Nat.choose_succ_succ (d + Q + 1) Q
    have hpas_low : ((d + Q + 1).choose (Q + 1) : ℤ) =
        ((d + Q).choose Q : ℤ) + ((d + Q).choose (Q + 1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ (d + Q) Q
    have hcomm1 : Q + d = d + Q := by omega
    have hcomm2 : Q + 1 + d = d + Q + 1 := by omega
    have hsub : d + (Q + 2) - 1 = d + Q + 1 := by omega
    rw [hcomm1, hcomm2, hsub, hpas_top, hpas_mid, hpas_low] at *
    linarith

private lemma sum_harmonicDim_parity_part {d : ℕ} (hd : 3 ≤ d) (P : ℕ) :
    ∑ k ∈ Finset.range (P + 1), harmonicDim d k * ((P - k + 1) % 2) =
      (d + P - 1).choose P := by
  induction P using Nat.strong_induction_on with
  | _ P ih =>
    rcases P with _ | _ | Q
    · simp
    · simp only [zero_add, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero,
        Nat.sub_self, Nat.mod_self, mul_zero, add_zero]
      rw [harmonicDim_one (by omega), show d + 1 - 1 = d by omega, Nat.choose_one_right]
      omega
    · rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.sub_self, zero_add, Nat.mod_self,
        show Q + 2 - (Q + 1) + 1 = 2 by omega, mul_zero, add_zero, Nat.one_mod, mul_one]
      have hshift :
          ∑ k ∈ Finset.range (Q + 1), harmonicDim d k * ((Q + 2 - k + 1) % 2) =
            ∑ k ∈ Finset.range (Q + 1), harmonicDim d k * ((Q - k + 1) % 2) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hmod : (Q + 2 - k + 1) % 2 = (Q - k + 1) % 2 := by omega
        rw [hmod]
      rw [hshift, ih Q (by omega), harmonicDim_add_two]
      have h1 : Q + d - 1 = d + Q - 1 := by omega
      have h2 : Q + d + 1 = d + (Q + 2) - 1 := by omega
      rw [h1, h2]
      have hle : (d + Q - 1).choose Q ≤ (d + (Q + 2) - 1).choose (Q + 2) := by
        have hstep1 : (d + Q - 1).choose Q ≤ (d + Q).choose (Q + 1) := by
          rw [show d + Q = (d + Q - 1) + 1 by omega]
          exact choose_le_choose_add_one _ _
        have hstep2 : (d + Q).choose (Q + 1) ≤ (d + (Q + 2) - 1).choose (Q + 2) := by
          rw [show d + (Q + 2) - 1 = (d + Q) + 1 by omega]
          exact choose_le_choose_add_one _ _
        exact le_trans hstep1 hstep2
      exact Nat.add_sub_of_le hle

/-- Closed-form total multipole term count: for every dimension `d ≥ 3` and truncation order
`P : ℕ`, `\sum_{k=0}^P |\mathcal{H}_k| (\lfloor (P - k)/2 \rfloor + 1) = \binom{d+P}{P}`. -/
theorem fktTermCount_eq_choose {d : ℕ} (hd : 3 ≤ d) (P : ℕ) :
    fktTermCount d P = (d + P).choose P := by
  have htwo : ∀ k ∈ Finset.range (P + 1),
      2 * ((P - k) / 2 + 1) = (P + 1 - k) + (P - k + 1) % 2 := by
    intro k hk
    have hk_le : k ≤ P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    omega
  have hdouble : 2 * fktTermCount d P =
      (∑ k ∈ Finset.range (P + 1), harmonicDim d k * (P + 1 - k)) +
      ∑ k ∈ Finset.range (P + 1), harmonicDim d k * ((P - k + 1) % 2) := by
    unfold fktTermCount
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← mul_add, mul_left_comm, htwo k hk]
  have hdouble_int : (2 : ℤ) * (fktTermCount d P : ℤ) =
      (∑ k ∈ Finset.range (P + 1), (harmonicDim d k : ℤ) * ((P : ℤ) + 1 - (k : ℤ))) +
      ((∑ k ∈ Finset.range (P + 1), harmonicDim d k * ((P - k + 1) % 2) : ℕ) : ℤ) := by
    have hcast : ((2 * fktTermCount d P : ℕ) : ℤ) =
        ((∑ k ∈ Finset.range (P + 1), harmonicDim d k * (P + 1 - k) : ℕ) : ℤ) +
        ((∑ k ∈ Finset.range (P + 1), harmonicDim d k * ((P - k + 1) % 2) : ℕ) : ℤ) := by
      exact_mod_cast hdouble
    push_cast at hcast ⊢
    rw [hcast]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [sum_harmonicDim_linear_part hd P, sum_harmonicDim_parity_part hd P] at hdouble_int
  have hfin_int : (fktTermCount d P : ℤ) = ((d + P).choose P : ℤ) := by linarith
  exact Int.ofNat.inj hfin_int

end HarmonicDimensionAndTermCount

end Papers.arxiv_2106_04487
