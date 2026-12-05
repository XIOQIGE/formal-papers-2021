module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hyunseok Lee,
   Seongho Park, "Some new properties on degenerate Bell polynomials", arXiv:2108.06260,
   https://arxiv.org/abs/2108.06260. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06260.DegenerateBell

/-!
# Degenerate Bell Polynomials: Addition, Index-Addition, and Inversion Identities

Binomial addition theorem, finite-difference Stirling identity, index-addition formulas (both
unconditional division-free and fractional over a field), dual sum identity, and monomial
inversion in terms of degenerate Bell polynomials and degenerate Stirling numbers.

## Main declarations

- `Papers.arxiv_2108_06260.degBell_add`, `Papers.arxiv_2108_06260.degBellPoly_add`:
  Theorem 8 binomial addition formula
  $\mathrm{Bel}_{n, \lambda}(x + y) = \sum_{l=0}^n \binom{n}{l} \mathrm{Bel}_{l, \lambda}(x)
  \mathrm{Bel}_{n - l, \lambda}(y)$.
- `Papers.arxiv_2108_06260.sum_choose_neg_one_pow_mul_degDescFactorial`,
  `Papers.arxiv_2108_06260.inv_factorial_mul_sum_choose_neg_one_pow_mul_degDescFactorial`:
  Equation `(39)` finite-difference formula for $S_{2, \lambda}(n, k)$.
- `Papers.arxiv_2108_06260.degBell_add_index_divisionFree`,
  `Papers.arxiv_2108_06260.degBell_add_index`,
  `Papers.arxiv_2108_06260.degBellNumber_add_index`,
  `Papers.arxiv_2108_06260.exists_thm12_zero_denom_counterexample`: Theorem 12 index-addition
  identities and compiling counterexample when $(j)_{m, \lambda} = 0$.
- `Papers.arxiv_2108_06260.sum_degStirlingSecond_mul_degDescFactorial_mul_pow`: Theorem 13.
- `Papers.arxiv_2108_06260.X_pow_eq_sum_degBellPoly_mul_degStirlingFirst`,
  `Papers.arxiv_2108_06260.pow_eq_sum_degBell_mul_degStirlingFirst`,
  `Papers.arxiv_2108_06260.pow_eq_sum_degBell_mul_degAbsStirlingFirst`: Equation `(60)`
  monomial expansion in degenerate Bell polynomials.

## Source correspondence

Source file: `main.tex`:

- Theorem 8 (`main.tex:335--340`): `degBell_add`, `degBellPoly_add`.
- Equation `(39)` (`main.tex:367--372`): `sum_choose_neg_one_pow_mul_degDescFactorial`,
  `inv_factorial_mul_sum_choose_neg_one_pow_mul_degDescFactorial`.
- Equations `(48)`, `(50)`--`(51)`, Theorem 12 (`main.tex:452--473`):
  `degBell_add_index_divisionFree`, `degBell_add_index`, `degBellNumber_add_index`.
- Theorem 13 (`main.tex:499--504`): `sum_degStirlingSecond_mul_degDescFactorial_mul_pow`.
- Equation `(60)` (`main.tex:527--530`): `X_pow_eq_sum_degBellPoly_mul_degStirlingFirst`,
  `pow_eq_sum_degBell_mul_degStirlingFirst`, `pow_eq_sum_degBell_mul_degAbsStirlingFirst`.

## Formalization Notes

- Theorem 12 (`main.tex:464--469`) and Equation `(51)` (`main.tex:472`) rewrite
  $(j - m\lambda)_{n - k, \lambda}$ as $(j)_{m + n - k, \lambda} / (j)_{m, \lambda}$ without
  excluding parameters where $(j)_{m, \lambda} = 0$ (such as $j = 0$ for $m \ge 1$, or
  $m = 3, n = 1, \lambda = 2, j = 2$ where $(2)_{3, 2} = 0$ and $S_{2, 2}(3, 2) = -3 \ne 0$).
  Equation `(51)` also prints $S_{2, j}(m, j)$ for $S_{2, \lambda}(m, j)$. See
  `README.md#formalization-notes`.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2108_06260

section AlgebraicIdentities

variable {A : Type*} [CommRing A]

private theorem degBell_add_double_sum (lam u v : A) (n : ℕ) :
    v * ∑ m ∈ Finset.range (n + 1),
      ((n.choose m : A) * degenerateDescFactorial lam 1 (n - m + 1)) *
        ∑ l ∈ Finset.range (m + 1),
          (m.choose l : A) * degBell lam u l * degBell lam v (m - l) =
    ∑ l ∈ Finset.range (n + 1),
      (n.choose l : A) * degBell lam u l * degBell lam v (n + 1 - l) := by
  simp_rw [Finset.mul_sum]
  have hite : ∀ m ∈ Finset.range (n + 1),
      (∑ l ∈ Finset.range (m + 1),
        v * (((n.choose m : A) * degenerateDescFactorial lam 1 (n - m + 1)) *
          ((m.choose l : A) * degBell lam u l * degBell lam v (m - l)))) =
      ∑ l ∈ Finset.range (n + 1),
        if l ≤ m then
          v * (((n.choose m : A) * degenerateDescFactorial lam 1 (n - m + 1)) *
            ((m.choose l : A) * degBell lam u l * degBell lam v (m - l)))
        else 0 := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← Finset.sum_filter]
    congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [Finset.sum_congr rfl hite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hfilter :
      (∑ m ∈ Finset.range (n + 1),
        if l ≤ m then
          v * (((n.choose m : A) * degenerateDescFactorial lam 1 (n - m + 1)) *
            ((m.choose l : A) * degBell lam u l * degBell lam v (m - l)))
        else 0) =
      ∑ m ∈ Finset.Ico l (n + 1),
        v * (((n.choose m : A) * degenerateDescFactorial lam 1 (n - m + 1)) *
          ((m.choose l : A) * degBell lam u l * degBell lam v (m - l))) := by
    rw [← Finset.sum_filter]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfilter]
  have hbij :
      ∑ m ∈ Finset.Ico l (n + 1),
        v * (((n.choose m : A) * degenerateDescFactorial lam 1 (n - m + 1)) *
          ((m.choose l : A) * degBell lam u l * degBell lam v (m - l))) =
      ∑ r ∈ Finset.range (n - l + 1),
        (n.choose l : A) * degBell lam u l *
          (v * (((n - l).choose r : A) * degBell lam v r *
            degenerateDescFactorial lam 1 (n - l - r + 1))) := by
    refine Finset.sum_bij (fun m _ ↦ m - l) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Ico] at hm
      exact Finset.mem_range.mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_Ico] at hm₁ hm₂
      omega
    · intro r hr
      rw [Finset.mem_range] at hr
      exact ⟨l + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      rw [Finset.mem_Ico] at hm
      have hch : (n.choose m : A) * (m.choose l : A) =
          (n.choose l : A) * ((n - l).choose (m - l) : A) := by
        have hlm : l ≤ m := hm.1
        have hnat : n.choose m * m.choose l = n.choose l * (n - l).choose (m - l) :=
          Nat.choose_mul hlm
        simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → A) hnat
      have hidx : n - m + 1 = n - l - (m - l) + 1 := by omega
      rw [hidx]
      calc
        v * ((n.choose m : A) * degenerateDescFactorial lam 1 (n - l - (m - l) + 1) *
            ((m.choose l : A) * degBell lam u l * degBell lam v (m - l)))
            = ((n.choose m : A) * (m.choose l : A)) * degBell lam u l *
                (v * (degBell lam v (m - l) *
                  degenerateDescFactorial lam 1 (n - l - (m - l) + 1))) := by ring
        _ = (n.choose l : A) * degBell lam u l *
              (v * (((n - l).choose (m - l) : A) * degBell lam v (m - l) *
                degenerateDescFactorial lam 1 (n - l - (m - l) + 1))) := by
              rw [hch]; ring
  rw [hbij, ← Finset.mul_sum, ← Finset.mul_sum]
  have hbell := degBell_succ lam v (n - l)
  have hidx : n - l + 1 = n + 1 - l := by omega
  calc
    (n.choose l : A) * degBell lam u l *
        (v * ∑ r ∈ Finset.range (n - l + 1),
          ((n - l).choose r : A) * degBell lam v r *
            degenerateDescFactorial lam 1 (n - l - r + 1))
        = (n.choose l : A) * degBell lam u l * degBell lam v (n + 1 - l) := by
          rw [← hbell, hidx]

/-- **Theorem 8**: Binomial addition theorem
$\mathrm{Bel}_{n, \lambda}(x + y) = \sum_{l=0}^n \binom{n}{l} \mathrm{Bel}_{l, \lambda}(x)
\mathrm{Bel}_{n - l, \lambda}(y)$ over any commutative ring $A$. -/
theorem degBell_add (lam x y : A) (n : ℕ) :
    degBell lam (x + y) n =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : A) * degBell lam x l * degBell lam y (n - l) := by
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      let f : ℕ → A := fun m ↦ (n.choose m : A) * degenerateDescFactorial lam 1 (n - m + 1)
      have hdouble :
          y * ∑ m ∈ Finset.range (n + 1),
            f m * ∑ l ∈ Finset.range (m + 1),
              (m.choose l : A) * degBell lam x l * degBell lam y (m - l) =
          ∑ l ∈ Finset.range (n + 1),
            (n.choose l : A) * degBell lam x l * degBell lam y (n + 1 - l) :=
        degBell_add_double_sum lam x y n
      have hdouble_symm :
          x * ∑ m ∈ Finset.range (n + 1),
            f m * ∑ l ∈ Finset.range (m + 1),
              (m.choose l : A) * degBell lam x l * degBell lam y (m - l) =
          ∑ l ∈ Finset.range (n + 1),
            (n.choose l : A) * degBell lam y l * degBell lam x (n + 1 - l) := by
        have hswap : ∀ m ∈ Finset.range (n + 1),
            (∑ l ∈ Finset.range (m + 1),
              (m.choose l : A) * degBell lam x l * degBell lam y (m - l)) =
            ∑ l ∈ Finset.range (m + 1),
              (m.choose l : A) * degBell lam y l * degBell lam x (m - l) := fun m _ ↦ by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          simp only [Nat.add_sub_cancel]
          rw [Nat.sub_sub_self hlm, Nat.choose_symm hlm]
          ring
        have hsum_swap :
            (∑ m ∈ Finset.range (n + 1),
              f m * ∑ l ∈ Finset.range (m + 1),
                (m.choose l : A) * degBell lam x l * degBell lam y (m - l)) =
            ∑ m ∈ Finset.range (n + 1),
              f m * ∑ l ∈ Finset.range (m + 1),
                (m.choose l : A) * degBell lam y l * degBell lam x (m - l) :=
          Finset.sum_congr rfl fun m hm ↦ by rw [hswap m hm]
        rw [hsum_swap]
        exact degBell_add_double_sum lam y x n
      rw [degBell_succ]
      have hsplit :
          (x + y) * ∑ m ∈ Finset.range (n + 1),
            (n.choose m : A) * degBell lam (x + y) m * degenerateDescFactorial lam 1 (n - m + 1) =
          (∑ l ∈ Finset.range (n + 1),
            (n.choose l : A) * degBell lam y l * degBell lam x (n + 1 - l)) +
          ∑ l ∈ Finset.range (n + 1),
            (n.choose l : A) * degBell lam x l * degBell lam y (n + 1 - l) := by
        calc
          (x + y) * ∑ m ∈ Finset.range (n + 1),
              (n.choose m : A) * degBell lam (x + y) m * degenerateDescFactorial lam 1 (n - m + 1)
              = x * (∑ m ∈ Finset.range (n + 1),
                  f m * ∑ l ∈ Finset.range (m + 1),
                    (m.choose l : A) * degBell lam x l * degBell lam y (m - l)) +
                y * (∑ m ∈ Finset.range (n + 1),
                  f m * ∑ l ∈ Finset.range (m + 1),
                    (m.choose l : A) * degBell lam x l * degBell lam y (m - l)) := by
                rw [add_mul]
                congr 1 <;>
                · congr 1
                  refine Finset.sum_congr rfl fun m hm ↦ ?_
                  have hm_lt : m < n + 1 := Finset.mem_range.mp hm
                  rw [ih m hm_lt]; dsimp only [f]; ring
          _ = (∑ l ∈ Finset.range (n + 1),
                  (n.choose l : A) * degBell lam y l * degBell lam x (n + 1 - l)) +
                ∑ l ∈ Finset.range (n + 1),
                  (n.choose l : A) * degBell lam x l * degBell lam y (n + 1 - l) := by
                rw [hdouble_symm, hdouble]
      rw [hsplit]
      have hreflect :
          (∑ l ∈ Finset.range (n + 1),
            (n.choose l : A) * degBell lam y l * degBell lam x (n + 1 - l)) =
          ∑ l ∈ Finset.range (n + 1),
            (n.choose l : A) * degBell lam x (l + 1) * degBell lam y (n - l) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        simp only [Nat.add_sub_cancel]
        have hidx1 : n + 1 - (n - l) = l + 1 := by omega
        rw [hidx1, Nat.choose_symm hln]
        ring
      rw [hreflect]
      have hAL1 :
          (∑ l ∈ Finset.range (n + 1),
            (n.choose l : A) * degBell lam x (l + 1) * degBell lam y (n - l)) =
          (∑ l ∈ Finset.range n,
            (n.choose l : A) * degBell lam x (l + 1) * degBell lam y (n - l)) +
          degBell lam x (n + 1) := by
        rw [Finset.sum_range_succ]
        simp
      have hAL2 :
          (∑ l ∈ Finset.range (n + 1),
            (n.choose l : A) * degBell lam x l * degBell lam y (n + 1 - l)) =
          (∑ l ∈ Finset.range n,
            (n.choose (l + 1) : A) * degBell lam x (l + 1) * degBell lam y (n + 1 - (l + 1))) +
          degBell lam y (n + 1) := by
        rw [Finset.sum_range_succ']
        simp
      have hAR :
          (∑ l ∈ Finset.range (n + 1 + 1),
            ((n + 1).choose l : A) * degBell lam x l * degBell lam y (n + 1 - l)) =
          (∑ l ∈ Finset.range n,
            ((n + 1).choose (l + 1) : A) * degBell lam x (l + 1) *
              degBell lam y (n + 1 - (l + 1))) +
          degBell lam y (n + 1) + degBell lam x (n + 1) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        simp [add_left_comm, add_comm]
      have hmid :
          (∑ l ∈ Finset.range n,
            (n.choose l : A) * degBell lam x (l + 1) * degBell lam y (n - l)) +
          ∑ l ∈ Finset.range n,
            (n.choose (l + 1) : A) * degBell lam x (l + 1) * degBell lam y (n + 1 - (l + 1)) =
          ∑ l ∈ Finset.range n,
            ((n + 1).choose (l + 1) : A) * degBell lam x (l + 1) *
              degBell lam y (n + 1 - (l + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hidx : n + 1 - (l + 1) = n - l := by omega
        rw [hidx, Nat.choose_succ_succ, Nat.cast_add]
        ring
      rw [hAL1, hAL2, hAR]
      linear_combination hmid

/-- **Theorem 8 (polynomial form)**:
$\mathrm{Bel}_{n, \lambda}(X + C(y)) = \sum_{l=0}^n \binom{n}{l} \mathrm{Bel}_{l, \lambda}(X)
\mathrm{Bel}_{n - l, \lambda}(y)$ in $A[X]$. -/
theorem degBellPoly_add (lam y : A) (n : ℕ) :
    (degBellPoly A lam n).comp (X + C y) =
      ∑ l ∈ Finset.range (n + 1),
        C ((n.choose l : A) * degBell lam y (n - l)) * degBellPoly A lam l := by
  have h1 := degBell_add (C lam) X (C y) n
  have hcomp : degBell (C lam) (X + C y) n = (degBellPoly A lam n).comp (X + C y) := by
    rw [degBell_def, degBellPoly_def, Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comp, C_comp, X_pow_comp, degStirlingSecond_map]
  have hrhs :
      (∑ l ∈ Finset.range (n + 1),
        ((n.choose l : A[X]) * degBell (C lam) X l * degBell (C lam) (C y) (n - l))) =
      ∑ l ∈ Finset.range (n + 1),
        C ((n.choose l : A) * degBell lam y (n - l)) * degBellPoly A lam l := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hX : degBell (C lam) X l = degBellPoly A lam l := by
      simp [degBell_def, degBellPoly_def]
    have hCy : degBell (C lam) (C y) (n - l) = C (degBell lam y (n - l)) := by
      simp
    rw [hX, hCy, ← C_eq_natCast, map_mul]
    ring
  rw [← hcomp, h1, hrhs]

private theorem choose_succ_mul_succ_eq_nat (k j : ℕ) (hj : j ≤ k) :
    (k + 1).choose (j + 1) * (j + 1) = (k + 1) * k.choose j := by
  have h1 : (k + 1).choose (j + 1) * (j + 1).factorial * (k - j).factorial =
      (k + 1).factorial := by
    simpa [Nat.succ_sub_succ_eq_sub] using
      Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hj)
  have h2 : k.choose j * j.factorial * (k - j).factorial = k.factorial :=
    Nat.choose_mul_factorial_mul_factorial hj
  have hpos : 0 < j.factorial * (k - j).factorial :=
    Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (k - j))
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc
    (k + 1).choose (j + 1) * (j + 1) * (j.factorial * (k - j).factorial)
        = (k + 1).choose (j + 1) * ((j + 1) * j.factorial) * (k - j).factorial := by ring
    _ = (k + 1).choose (j + 1) * (j + 1).factorial * (k - j).factorial := by
          rw [Nat.factorial_succ]
    _ = (k + 1).factorial := h1
    _ = (k + 1) * (k.choose j * j.factorial * (k - j).factorial) := by
          rw [h2, Nat.factorial_succ]
    _ = (k + 1) * k.choose j * (j.factorial * (k - j).factorial) := by ring

private theorem sum_choose_neg_one_pow_mul_descPochhammer_eval (k r : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
      (k.choose j : A) * (-1 : A) ^ (k - j) * (descPochhammer A r).eval (j : A)) =
      if k = r then (k.factorial : A) else 0 := by
  induction k generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r => simp [descPochhammer_succ_left]
  | succ k ih =>
    cases r with
    | zero =>
      simp only [descPochhammer_zero, Polynomial.eval_one, mul_one, Nat.succ_ne_zero, ↓reduceIte]
      have h0 := add_pow (1 : A) (-1 : A) (k + 1)
      rw [add_neg_cancel, zero_pow (Nat.succ_ne_zero k)] at h0
      rw [h0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, one_mul, mul_comm]
    | succ r =>
      have hstep : ∀ j ∈ Finset.range (k + 2),
          ((k + 1).choose j : A) * (-1 : A) ^ (k + 1 - j) *
            (descPochhammer A (r + 1)).eval (j : A) =
          if j = 0 then 0 else
            ((k + 1 : ℕ) : A) *
              ((k.choose (j - 1) : A) * (-1 : A) ^ (k - (j - 1)) *
                (descPochhammer A r).eval ((j - 1 : ℕ) : A)) := by
        intro j hj
        have hjk : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        cases j with
        | zero => simp [descPochhammer_succ_left]
        | succ j =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_succ_eq_sub]
          have hch :
              ((k + 1).choose (j + 1) : A) * ((j + 1 : ℕ) : A) =
                ((k + 1 : ℕ) : A) * (k.choose j : A) := by
            simpa only [Nat.cast_mul] using
              congrArg (Nat.cast : ℕ → A)
                (choose_succ_mul_succ_eq_nat k j (Nat.succ_le_succ_iff.mp hjk))
          have heval : (descPochhammer A (r + 1)).eval ((j + 1 : ℕ) : A) =
              ((j + 1 : ℕ) : A) * (descPochhammer A r).eval (j : A) := by
            have h1 := congrArg (Polynomial.eval ((j + 1 : ℕ) : A))
              (descPochhammer_succ_left A r)
            simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
              Polynomial.eval_sub, Polynomial.eval_one] at h1
            have hsub : ((j + 1 : ℕ) : A) - 1 = (j : A) := by push_cast; ring
            rw [hsub] at h1
            exact h1
          rw [heval]
          calc
            ((k + 1).choose (j + 1) : A) * (-1 : A) ^ (k - j) *
                (((j + 1 : ℕ) : A) * (descPochhammer A r).eval (j : A))
                = (((k + 1).choose (j + 1) : A) * ((j + 1 : ℕ) : A)) *
                    (-1 : A) ^ (k - j) * (descPochhammer A r).eval (j : A) := by ring
            _ = ((k + 1 : ℕ) : A) *
                  ((k.choose j : A) * (-1 : A) ^ (k - j) *
                    (descPochhammer A r).eval (j : A)) := by rw [hch]; ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_range_succ' _ (k + 1)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero,
        Nat.add_sub_cancel, ← Finset.mul_sum, ih r]
      by_cases hkr : k = r
      · subst hkr
        simp only [↓reduceIte, Nat.factorial_succ, Nat.cast_mul]
      · simp [hkr]

/-- **Equation `(39)` (division-free form over any commutative ring)**:
$\sum_{j=0}^k \binom{k}{j} (-1)^{k - j} (j)_{n, \lambda} = k!\, S_{2, \lambda}(n, k)$. -/
theorem sum_choose_neg_one_pow_mul_degDescFactorial (lam : A) (n k : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
      (k.choose j : A) * (-1 : A) ^ (k - j) * degenerateDescFactorial lam (j : A) n) =
      (k.factorial : A) * degStirlingSecond lam n k := by
  simp_rw [degDescFactorial_eq_sum_degStirlingSecond lam _ n, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ r ∈ Finset.range (n + 1),
      (∑ j ∈ Finset.range (k + 1),
        (k.choose j : A) * (-1 : A) ^ (k - j) *
          (degStirlingSecond lam n r * (descPochhammer A r).eval (j : A))) =
      if k = r then degStirlingSecond lam n r * (k.factorial : A) else 0 := by
    intro r _
    have hfactor :
        (∑ j ∈ Finset.range (k + 1),
          (k.choose j : A) * (-1 : A) ^ (k - j) *
            (degStirlingSecond lam n r * (descPochhammer A r).eval (j : A))) =
        degStirlingSecond lam n r *
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : A) * (-1 : A) ^ (k - j) * (descPochhammer A r).eval (j : A) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor, sum_choose_neg_one_pow_mul_descPochhammer_eval]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs with hkn
  · ring
  · rw [degStirlingSecond_eq_zero_of_lt lam (by omega), mul_zero]

/-- **Equation `(39)` (divided form over a $\mathbb{Q}$-algebra)**:
$\frac{1}{k!} \sum_{j=0}^k \binom{k}{j} (-1)^{k - j} (j)_{n, \lambda} = S_{2, \lambda}(n, k)$. -/
theorem inv_factorial_mul_sum_choose_neg_one_pow_mul_degDescFactorial
    {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n k : ℕ) :
    (k.factorial : ℚ)⁻¹ •
      (∑ j ∈ Finset.range (k + 1),
        (k.choose j : R) * (-1 : R) ^ (k - j) * degenerateDescFactorial lam (j : R) n) =
      degStirlingSecond lam n k := by
  rw [sum_choose_neg_one_pow_mul_degDescFactorial, Algebra.smul_def]
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← mul_assoc, ← map_natCast (algebraMap ℚ R) k.factorial, ← map_mul,
    inv_mul_cancel₀ hk0, map_one, one_mul]

/-- **Theorem 12 (unconditional division-free form, Equation `(48)`)**:
For all $m, n \ge 0$ and all $\lambda, x$ in any commutative ring $A$,
$\mathrm{Bel}_{n + m, \lambda}(x) = \sum_{k=0}^n \sum_{j=0}^m \binom{n}{k} S_{2, \lambda}(m, j)
\mathrm{Bel}_{k, \lambda}(x) (j - m\lambda)_{n - k, \lambda} x^j$. -/
theorem degBell_add_index_divisionFree (lam x : A) (m n : ℕ) :
    degBell lam x (n + m) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        (n.choose k : A) * degStirlingSecond lam m j * degBell lam x k *
          degenerateDescFactorial lam ((j : A) - (m : A) * lam) (n - k) * x ^ j := by
  have hgen : ∀ (n : ℕ) {B : Type _} [CommRing B] (lamB xB : B),
      degBell lamB xB (n + m) =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
          (n.choose k : B) * degStirlingSecond lamB m j * degBell lamB xB k *
            degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) * xB ^ j := by
    intro n
    induction n with
    | zero =>
      intro B _ lamB xB
      simp [degBell_def]
    | succ n ih =>
      intro B _ lamB xB
      have hpoly : degBellPoly B lamB (n + m) =
          ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
            C ((n.choose k : B) * degStirlingSecond lamB m j *
                degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k)) *
              (degBellPoly B lamB k * X ^ j) := by
        have h1 := @ih B[X] _ (C lamB) X
        have hL : degBell (C lamB) X (n + m) = degBellPoly B lamB (n + m) := by
          simp [degBell_def, degBellPoly_def]
        rw [hL] at h1
        refine h1.trans (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
        have hB : degBell (C lamB) X k = degBellPoly B lamB k := by
          simp [degBell_def, degBellPoly_def]
        have hfac : degenerateDescFactorial (C lamB) ((j : B[X]) - (m : B[X]) * C lamB) (n - k) =
            C (degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k)) := by
          have harg : (j : B[X]) - (m : B[X]) * C lamB = C ((j : B) - (m : B) * lamB) := by
            rw [← C_eq_natCast, ← C_eq_natCast]
            simp [map_sub, map_mul]
          rw [harg]
          exact (RingHom.map_degenerateDescFactorial (C : B →+* B[X]) lamB
            ((j : B) - (m : B) * lamB) (n - k)).symm
        rw [← degStirlingSecond_map, hB, hfac, ← C_eq_natCast]
        simp only [map_mul]
        ring
      have hstep4 := degBellPoly_succ_eq_derivative_add lamB (n + m)
      rw [show n + m + 1 = (n + 1) + m by omega] at hstep4
      rw [hpoly, Polynomial.derivative_sum] at hstep4
      have hterm_deriv : ∀ k ∈ Finset.range (n + 1),
          Polynomial.derivative (∑ j ∈ Finset.range (m + 1),
            C ((n.choose k : B) * degStirlingSecond lamB m j *
                degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k)) *
              (degBellPoly B lamB k * X ^ j)) =
          ∑ j ∈ Finset.range (m + 1),
            C ((n.choose k : B) * degStirlingSecond lamB m j *
                degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k)) *
              (Polynomial.derivative (degBellPoly B lamB k) * X ^ j +
                degBellPoly B lamB k * (C (j : B) * X ^ (j - 1))) := by
        intro k _
        rw [Polynomial.derivative_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
      rw [Finset.sum_congr rfl hterm_deriv] at hstep4
      have heval := congrArg (Polynomial.eval xB) hstep4
      simp only [eval_degBellPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum,
        Polynomial.eval_pow] at heval
      rw [heval]
      have hcombine_term : ∀ k ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (m + 1),
          xB * ((n.choose k : B) * degStirlingSecond lamB m j *
                degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) *
                ((Polynomial.derivative (degBellPoly B lamB k)).eval xB * xB ^ j +
                  degBell lamB xB k * ((j : B) * xB ^ (j - 1))) +
              (n.choose k : B) * degStirlingSecond lamB m j *
                degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) *
                (degBell lamB xB k * xB ^ j)) -
          ((n + m : ℕ) : B) * lamB *
            ((n.choose k : B) * degStirlingSecond lamB m j *
              degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) *
              (degBell lamB xB k * xB ^ j)) =
          (n.choose k : B) * degStirlingSecond lamB m j * degBell lamB xB (k + 1) *
              degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) * xB ^ j +
            (n.choose k : B) * degStirlingSecond lamB m j * degBell lamB xB k *
              degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k + 1) * xB ^ j := by
        intro k hk j _
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hjx : xB * ((j : B) * xB ^ (j - 1)) = (j : B) * xB ^ j := by
          cases j with
          | zero => simp
          | succ j => rw [Nat.add_sub_cancel, pow_succ']; ring
        have h4k := degBell_succ_eq_deriv_add lamB xB k
        have hcast_nm : ((n + m : ℕ) : B) = (k : B) + ((n - k : ℕ) : B) + (m : B) := by
          push_cast [Nat.cast_sub hkn]; ring
        rw [degenerateDescFactorial_succ, h4k, hcast_nm]
        calc
          xB * ((n.choose k : B) * degStirlingSecond lamB m j *
                degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) *
                ((Polynomial.derivative (degBellPoly B lamB k)).eval xB * xB ^ j +
                  degBell lamB xB k * ((j : B) * xB ^ (j - 1))) +
              (n.choose k : B) * degStirlingSecond lamB m j *
                degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) *
                (degBell lamB xB k * xB ^ j)) -
          ((k : B) + ((n - k : ℕ) : B) + (m : B)) * lamB *
            ((n.choose k : B) * degStirlingSecond lamB m j *
              degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) *
              (degBell lamB xB k * xB ^ j))
              = (n.choose k : B) * degStirlingSecond lamB m j *
                  degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) *
                  (xB * ((Polynomial.derivative (degBellPoly B lamB k)).eval xB +
                    degBell lamB xB k) - (k : B) * lamB * degBell lamB xB k) * xB ^ j +
                (n.choose k : B) * degStirlingSecond lamB m j * degBell lamB xB k *
                  degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) *
                  (xB * ((j : B) * xB ^ (j - 1)) -
                    ((m : B) * lamB + ((n - k : ℕ) : B) * lamB) * xB ^ j) := by
                ring
          _ = (n.choose k : B) * degStirlingSecond lamB m j *
                (xB * ((Polynomial.derivative (degBellPoly B lamB k)).eval xB +
                  degBell lamB xB k) - (k : B) * lamB * degBell lamB xB k) *
                degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) * xB ^ j +
              (n.choose k : B) * degStirlingSecond lamB m j * degBell lamB xB k *
                (degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) *
                  ((j : B) - (m : B) * lamB - ((n - k : ℕ) : B) * lamB)) * xB ^ j := by
                rw [hjx]; ring
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      have houter_term : ∀ k ∈ Finset.range (n + 1),
          (xB * ∑ j ∈ Finset.range (m + 1),
              (n.choose k : B) * degStirlingSecond lamB m j *
                degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) *
                ((Polynomial.derivative (degBellPoly B lamB k)).eval xB * xB ^ j +
                  degBell lamB xB k * ((j : B) * xB ^ (j - 1))) +
            xB * ∑ j ∈ Finset.range (m + 1),
              (n.choose k : B) * degStirlingSecond lamB m j *
                degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) *
                (degBell lamB xB k * xB ^ j) -
            ((n + m : ℕ) : B) * lamB * ∑ j ∈ Finset.range (m + 1),
              (n.choose k : B) * degStirlingSecond lamB m j *
                degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) *
                (degBell lamB xB k * xB ^ j)) =
          ∑ j ∈ Finset.range (m + 1),
            ((n.choose k : B) * degStirlingSecond lamB m j * degBell lamB xB (k + 1) *
                degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) * xB ^ j +
              (n.choose k : B) * degStirlingSecond lamB m j * degBell lamB xB k *
                degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k + 1) * xB ^ j) := by
        intro k hk
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [← mul_add]
        exact hcombine_term k hk j hj
      rw [Finset.sum_congr rfl houter_term]
      simp_rw [Finset.sum_add_distrib]
      have hAL1 :
          (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
            (n.choose k : B) * degStirlingSecond lamB m j * degBell lamB xB (k + 1) *
              degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) * xB ^ j) =
          (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (m + 1),
            (n.choose k : B) * degStirlingSecond lamB m j * degBell lamB xB (k + 1) *
              degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) * xB ^ j) +
          ∑ j ∈ Finset.range (m + 1),
            degStirlingSecond lamB m j * degBell lamB xB (n + 1) * xB ^ j := by
        rw [Finset.sum_range_succ]
        simp [Nat.choose_self]
      have hAL2 :
          (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
            (n.choose k : B) * degStirlingSecond lamB m j * degBell lamB xB k *
              degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k + 1) * xB ^ j) =
          (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (m + 1),
            (n.choose (k + 1) : B) * degStirlingSecond lamB m j * degBell lamB xB (k + 1) *
              degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n + 1 - (k + 1)) * xB ^ j) +
          ∑ j ∈ Finset.range (m + 1),
            degStirlingSecond lamB m j *
              degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n + 1) * xB ^ j := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
          degBell_zero, Nat.sub_zero]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have hidx : n + 1 - (k + 1) = n - (k + 1) + 1 := by omega
        rw [hidx]
      have hAR :
          (∑ k ∈ Finset.range (n + 1 + 1), ∑ j ∈ Finset.range (m + 1),
            ((n + 1).choose k : B) * degStirlingSecond lamB m j * degBell lamB xB k *
              degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n + 1 - k) * xB ^ j) =
          (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (m + 1),
            ((n + 1).choose (k + 1) : B) * degStirlingSecond lamB m j * degBell lamB xB (k + 1) *
              degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n + 1 - (k + 1)) * xB ^ j) +
          (∑ j ∈ Finset.range (m + 1),
            degStirlingSecond lamB m j *
              degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n + 1) * xB ^ j) +
          ∑ j ∈ Finset.range (m + 1),
            degStirlingSecond lamB m j * degBell lamB xB (n + 1) * xB ^ j := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        simp [Nat.choose_self, add_left_comm, add_comm]
      have hmid :
          (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (m + 1),
            (n.choose k : B) * degStirlingSecond lamB m j * degBell lamB xB (k + 1) *
              degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n - k) * xB ^ j) +
          ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (m + 1),
            (n.choose (k + 1) : B) * degStirlingSecond lamB m j * degBell lamB xB (k + 1) *
              degenerateDescFactorial lamB ((j : B) - (m : B) * lamB) (n + 1 - (k + 1)) * xB ^ j =
          ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (m + 1),
            ((n + 1).choose (k + 1) : B) * degStirlingSecond lamB m j * degBell lamB xB (k + 1) *
              degenerateDescFactorial lamB ((j : B) - (m : B) * lamB)
                (n + 1 - (k + 1)) * xB ^ j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : n + 1 - (k + 1) = n - k := by omega
        rw [hidx, Nat.choose_succ_succ, Nat.cast_add]
        ring
      rw [hAL1, hAL2, hAR]
      linear_combination hmid
  exact hgen n lam x

private theorem degenerateDescFactorial_add_nat (lam x : A) (m r : ℕ) :
    degenerateDescFactorial lam x (m + r) =
      degenerateDescFactorial lam x m * degenerateDescFactorial lam (x - (m : A) * lam) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← add_assoc, degenerateDescFactorial_succ, degenerateDescFactorial_succ, ih]
    push_cast
    ring

/-- **Theorem 12 (fractional form over a field)**:
For $m, n \ge 0$ and any $\lambda$ in a field $K$ such that $(j)_{m, \lambda} \ne 0$ for all
$1 \le j \le m$,
$\mathrm{Bel}_{n + m, \lambda}(x) = \sum_{k=0}^n \sum_{j=0}^m \binom{n}{k} S_{2, \lambda}(m, j)
\mathrm{Bel}_{k, \lambda}(x) \frac{(j)_{m + n - k, \lambda}}{(j)_{m, \lambda}} x^j$. -/
theorem degBell_add_index {K : Type*} [Field K] (lam x : K) (m n : ℕ)
    (hdenom : ∀ j ∈ Finset.Icc 1 m, degenerateDescFactorial lam (j : K) m ≠ 0) :
    degBell lam x (n + m) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        (n.choose k : K) * degStirlingSecond lam m j * degBell lam x k *
          (degenerateDescFactorial lam (j : K) (m + n - k) /
            degenerateDescFactorial lam (j : K) m) * x ^ j := by
  rw [degBell_add_index_divisionFree]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  cases j with
  | zero =>
    cases m with
    | zero => simp
    | succ m => simp
  | succ j =>
    have hne : degenerateDescFactorial lam ((j + 1 : ℕ) : K) m ≠ 0 :=
      hdenom (j + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hjm⟩)
    have hidx : m + n - k = m + (n - k) := by omega
    rw [hidx, degenerateDescFactorial_add_nat, mul_div_cancel_left₀ _ hne]

/-- **Equation `(51)` (fractional form for degenerate Bell numbers over a field)**:
For $m, n \ge 0$ and $(j)_{m, \lambda} \ne 0$ for all $1 \le j \le m$,
$\mathrm{Bel}_{n + m, \lambda} = \sum_{k=0}^n \sum_{j=0}^m \binom{n}{k} S_{2, \lambda}(m, j)
\mathrm{Bel}_{k, \lambda} \frac{(j)_{n + m - k, \lambda}}{(j)_{m, \lambda}}$. -/
theorem degBellNumber_add_index {K : Type*} [Field K] (lam : K) (m n : ℕ)
    (hdenom : ∀ j ∈ Finset.Icc 1 m, degenerateDescFactorial lam (j : K) m ≠ 0) :
    degBellNumber lam (n + m) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        (n.choose k : K) * degStirlingSecond lam m j * degBellNumber lam k *
          (degenerateDescFactorial lam (j : K) (n + m - k) /
            degenerateDescFactorial lam (j : K) m) := by
  have h := degBell_add_index lam 1 m n hdenom
  simp only [degBellNumber_def, one_pow, mul_one] at h ⊢
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Nat.add_comm m n]

/-- Compiling counterexample showing that the literal fractional formula in Theorem 12
(`main.tex:467`) and Equation `(51)` (`main.tex:472`) fails when $(j)_{m, \lambda} = 0$ with
$S_{2, \lambda}(m, j) \ne 0$: at $m = 3, n = 1, \lambda = 2, x = 1$, we have
$(2)_{3, 2} = 0$, $S_{2, 2}(3, 2) = -3 \ne 0$, and the literal fractional sum evaluates to
$-14 \ne -5 = \mathrm{Bel}_{4, 2}(1)$. -/
theorem exists_thm12_zero_denom_counterexample :
    degenerateDescFactorial (2 : ℚ) 2 3 = 0 ∧
      degStirlingSecond (2 : ℚ) 3 2 = -3 ∧
      degBell (2 : ℚ) 1 4 = -5 ∧
      (∑ k ∈ Finset.range 2, ∑ j ∈ Finset.range 4,
        ((1 : ℕ).choose k : ℚ) * degStirlingSecond (2 : ℚ) 3 j * degBell (2 : ℚ) 1 k *
          (degenerateDescFactorial (2 : ℚ) (j : ℚ) (3 + 1 - k) /
            degenerateDescFactorial (2 : ℚ) (j : ℚ) 3) * (1 : ℚ) ^ j) = -14 := by
  have hf23 : degenerateDescFactorial (2 : ℚ) 2 3 = 0 := by
    norm_num [degenerateDescFactorial_def, Finset.prod_range_succ]
  have hs32 : degStirlingSecond (2 : ℚ) 3 2 = -3 := by
    rw [degStirlingSecond_succ_succ (2 : ℚ) 2 1, degStirlingSecond_succ_succ (2 : ℚ) 1 0]
    norm_num
  have hb4 : degBell (2 : ℚ) 1 4 = -5 := by
    rw [← degBellNumber_def (2 : ℚ) 4, degBellNumber_succ (2 : ℚ) 3,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    have hb2 : degBellNumber (2 : ℚ) 2 = 0 := by rw [degBellNumber_two]; norm_num
    have hb3 : degBellNumber (2 : ℚ) 3 = 1 := by rw [degBellNumber_three]; norm_num
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
      degBellNumber_zero, degBellNumber_one, hb2, hb3]
    norm_num [degenerateDescFactorial_def, Finset.prod_range_succ]
  refine ⟨hf23, hs32, hb4, ?_⟩
  have hs31 : degStirlingSecond (2 : ℚ) 3 1 = 3 := by
    rw [degStirlingSecond_succ_succ (2 : ℚ) 2 0, degStirlingSecond_succ_succ (2 : ℚ) 1 0]
    norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, degBell_zero, degBell_one,
    degStirlingSecond_succ_zero, degStirlingSecond_self, Nat.sub_zero, Nat.add_sub_cancel]
  rw [hs31, hs32]
  norm_num [degenerateDescFactorial_def, Finset.prod_range_succ]

/-- **Theorem 13**:
For all $m, n \ge 0$ and all $\lambda, x$ in any commutative ring $A$,
$\sum_{k=0}^m S_{2, \lambda}(m, k) (k)_{n, \lambda} x^k =
\sum_{k=0}^n \sum_{j=0}^{n - k} \binom{n}{k} \binom{n - k}{j}
\mathrm{Bel}_{m + k, \lambda}(x) \mathrm{Bel}_{n - k - j, \lambda}(-x) (m\lambda)_{j, \lambda}$. -/
theorem sum_degStirlingSecond_mul_degDescFactorial_mul_pow (lam x : A) (m n : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      degStirlingSecond lam m k * degenerateDescFactorial lam (k : A) n * x ^ k) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
        (n.choose k : A) * ((n - k).choose j : A) *
          degBell lam x (m + k) * degBell lam (-x) (n - k - j) *
          degenerateDescFactorial lam ((m : A) * lam) j := by
  have hgen : ∀ (n : ℕ) {B : Type _} [CommRing B] (lamB xB : B),
      (∑ k ∈ Finset.range (m + 1),
        degStirlingSecond lamB m k * degenerateDescFactorial lamB (k : B) n * xB ^ k) =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
          (n.choose k : B) * ((n - k).choose j : B) *
            degBell lamB xB (m + k) * degBell lamB (-xB) (n - k - j) *
            degenerateDescFactorial lamB ((m : B) * lamB) j := by
    intro n
    induction n with
    | zero =>
      intro B _ lamB xB
      simp [degBell_def]
    | succ n ih =>
      intro B _ lamB xB
      let Lpoly : B[X] := ∑ k ∈ Finset.range (m + 1),
        C (degStirlingSecond lamB m k * degenerateDescFactorial lamB (k : B) n) * X ^ k
      let Rpoly : B[X] := ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
        C ((n.choose k : B) * ((n - k).choose j : B) *
            degenerateDescFactorial lamB ((m : B) * lamB) j) *
          (degBellPoly B lamB (m + k) * (degBellPoly B lamB (n - k - j)).comp (-X))
      have hpoly : Lpoly = Rpoly := by
        have h1 := @ih B[X] _ (C lamB) X
        have hL : (∑ k ∈ Finset.range (m + 1),
            degStirlingSecond (C lamB) m k * degenerateDescFactorial (C lamB) (k : B[X]) n *
              X ^ k) = Lpoly := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hfac : degenerateDescFactorial (C lamB) (k : B[X]) n =
              C (degenerateDescFactorial lamB (k : B) n) := by
            rw [← C_eq_natCast]
            exact (RingHom.map_degenerateDescFactorial (C : B →+* B[X]) lamB (k : B) n).symm
          rw [← degStirlingSecond_map, hfac, map_mul]
        have hR : (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
            ((n.choose k : B[X]) * ((n - k).choose j : B[X]) *
              degBell (C lamB) X (m + k) * degBell (C lamB) (-X) (n - k - j) *
              degenerateDescFactorial (C lamB) ((m : B[X]) * C lamB) j)) = Rpoly := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hBX : degBell (C lamB) X (m + k) = degBellPoly B lamB (m + k) := by
            simp [degBell_def, degBellPoly_def]
          have hBnegX : degBell (C lamB) (-X) (n - k - j) =
              (degBellPoly B lamB (n - k - j)).comp (-X) := by
            rw [degBell_def, degBellPoly_def, Polynomial.sum_comp]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [mul_comp, C_comp, X_pow_comp, degStirlingSecond_map]
          have hfac : degenerateDescFactorial (C lamB) ((m : B[X]) * C lamB) j =
              C (degenerateDescFactorial lamB ((m : B) * lamB) j) := by
            rw [← C_eq_natCast, ← map_mul]
            exact (RingHom.map_degenerateDescFactorial (C : B →+* B[X]) lamB
              ((m : B) * lamB) j).symm
          rw [hBX, hBnegX, hfac, ← C_eq_natCast, ← C_eq_natCast]
          simp only [map_mul]
          ring
        rw [← hL, ← hR]
        exact h1
      have hop := congrArg (fun p : B[X] ↦
        (X * Polynomial.derivative p - C ((n : B) * lamB) * p).eval xB) hpoly
      have hL_eval : (X * Polynomial.derivative Lpoly - C ((n : B) * lamB) * Lpoly).eval xB =
          ∑ k ∈ Finset.range (m + 1),
            degStirlingSecond lamB m k * degenerateDescFactorial lamB (k : B) (n + 1) * xB ^ k := by
        dsimp only [Lpoly]
        rw [Polynomial.derivative_sum]
        simp_rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_finsetSum, Polynomial.eval_pow]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hkx : xB * ((k : B) * xB ^ (k - 1)) = (k : B) * xB ^ k := by
          cases k with
          | zero => simp
          | succ k => rw [Nat.add_sub_cancel, pow_succ']; ring
        rw [degenerateDescFactorial_succ]
        calc
          xB * (degStirlingSecond lamB m k * degenerateDescFactorial lamB (k : B) n *
                ((k : B) * xB ^ (k - 1))) -
              (n : B) * lamB *
                (degStirlingSecond lamB m k * degenerateDescFactorial lamB (k : B) n * xB ^ k)
              = degStirlingSecond lamB m k * degenerateDescFactorial lamB (k : B) n *
                  (xB * ((k : B) * xB ^ (k - 1)) - (n : B) * lamB * xB ^ k) := by ring
          _ = degStirlingSecond lamB m k *
                (degenerateDescFactorial lamB (k : B) n * ((k : B) - (n : B) * lamB)) * xB ^ k := by
                rw [hkx]; ring
      rw [hL_eval] at hop
      rw [hop]
      dsimp only [Rpoly]
      rw [Polynomial.derivative_sum]
      have hR_deriv : ∀ k ∈ Finset.range (n + 1),
          Polynomial.derivative (∑ j ∈ Finset.range (n - k + 1),
            C ((n.choose k : B) * ((n - k).choose j : B) *
                degenerateDescFactorial lamB ((m : B) * lamB) j) *
              (degBellPoly B lamB (m + k) * (degBellPoly B lamB (n - k - j)).comp (-X))) =
          ∑ j ∈ Finset.range (n - k + 1),
            C ((n.choose k : B) * ((n - k).choose j : B) *
                degenerateDescFactorial lamB ((m : B) * lamB) j) *
              (Polynomial.derivative (degBellPoly B lamB (m + k)) *
                  (degBellPoly B lamB (n - k - j)).comp (-X) +
                degBellPoly B lamB (m + k) *
                  ((Polynomial.derivative (degBellPoly B lamB (n - k - j))).comp (-X) * (-1))) := by
        intro k _
        rw [Polynomial.derivative_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_mul, Polynomial.derivative_comp,
          Polynomial.derivative_neg, Polynomial.derivative_X]
        ring
      rw [Finset.sum_congr rfl hR_deriv]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_comp, Polynomial.eval_neg,
        Polynomial.eval_one, eval_degBellPoly]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hsplit_term : ∀ k ∈ Finset.range (n + 1),
          (xB * ∑ j ∈ Finset.range (n - k + 1),
              (n.choose k : B) * ((n - k).choose j : B) *
                degenerateDescFactorial lamB ((m : B) * lamB) j *
                ((Polynomial.derivative (degBellPoly B lamB (m + k))).eval xB *
                    degBell lamB (-xB) (n - k - j) +
                  degBell lamB xB (m + k) *
                    ((Polynomial.derivative (degBellPoly B lamB (n - k - j))).eval (-xB) * (-1))) -
            (n : B) * lamB * ∑ j ∈ Finset.range (n - k + 1),
              (n.choose k : B) * ((n - k).choose j : B) *
                degenerateDescFactorial lamB ((m : B) * lamB) j *
                (degBell lamB xB (m + k) * degBell lamB (-xB) (n - k - j))) =
          (∑ j ∈ Finset.range (n - k + 1),
            (n.choose k : B) * ((n - k).choose j : B) *
              degBell lamB xB (m + (k + 1)) * degBell lamB (-xB) (n - k - j) *
              degenerateDescFactorial lamB ((m : B) * lamB) j) +
          (∑ j ∈ Finset.range (n - k + 1),
            (n.choose k : B) * ((n - k).choose j : B) *
              degBell lamB xB (m + k) * degBell lamB (-xB) (n - k - j + 1) *
              degenerateDescFactorial lamB ((m : B) * lamB) j) +
          (∑ j ∈ Finset.range (n - k + 1),
            (n.choose k : B) * ((n - k).choose j : B) *
              degBell lamB xB (m + k) * degBell lamB (-xB) (n - k - j) *
              degenerateDescFactorial lamB ((m : B) * lamB) (j + 1)) := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjnk : j ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h4_1 := degBell_succ_eq_deriv_add lamB xB (m + k)
        have h4_2 := degBell_succ_eq_deriv_add lamB (-xB) (n - k - j)
        have hcast_n : (n : B) = ((m + k : ℕ) : B) + ((n - k - j : ℕ) : B) +
            (j : B) - (m : B) := by
          push_cast [Nat.cast_sub hkn, Nat.cast_sub hjnk]; ring
        rw [degenerateDescFactorial_succ, ← add_assoc m k 1, h4_1, h4_2, hcast_n]
        ring
      rw [Finset.sum_congr rfl hsplit_term]
      simp_rw [Finset.sum_add_distrib]
      have hinner_collapse : ∀ k ∈ Finset.range (n + 1),
          (∑ j ∈ Finset.range (n - k + 1),
            (n.choose k : B) * ((n - k).choose j : B) *
              degBell lamB xB (m + k) * degBell lamB (-xB) (n - k - j + 1) *
              degenerateDescFactorial lamB ((m : B) * lamB) j) +
          (∑ j ∈ Finset.range (n - k + 1),
            (n.choose k : B) * ((n - k).choose j : B) *
              degBell lamB xB (m + k) * degBell lamB (-xB) (n - k - j) *
              degenerateDescFactorial lamB ((m : B) * lamB) (j + 1)) =
          ∑ j ∈ Finset.range (n + 1 - k + 1),
            (n.choose k : B) * ((n + 1 - k).choose j : B) *
              degBell lamB xB (m + k) * degBell lamB (-xB) (n + 1 - k - j) *
              degenerateDescFactorial lamB ((m : B) * lamB) j := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hidx_nk : n + 1 - k = (n - k) + 1 := by omega
        rw [hidx_nk]
        have hJL1 :
            (∑ j ∈ Finset.range (n - k + 1),
              (n.choose k : B) * ((n - k).choose j : B) *
                degBell lamB xB (m + k) * degBell lamB (-xB) (n - k - j + 1) *
                degenerateDescFactorial lamB ((m : B) * lamB) j) =
            (∑ j ∈ Finset.range (n - k),
              (n.choose k : B) * ((n - k).choose (j + 1) : B) *
                degBell lamB xB (m + k) * degBell lamB (-xB) (n - k - (j + 1) + 1) *
                degenerateDescFactorial lamB ((m : B) * lamB) (j + 1)) +
            (n.choose k : B) * degBell lamB xB (m + k) * degBell lamB (-xB) (n - k + 1) := by
          rw [Finset.sum_range_succ']
          simp
        have hJL2 :
            (∑ j ∈ Finset.range (n - k + 1),
              (n.choose k : B) * ((n - k).choose j : B) *
                degBell lamB xB (m + k) * degBell lamB (-xB) (n - k - j) *
                degenerateDescFactorial lamB ((m : B) * lamB) (j + 1)) =
            (∑ j ∈ Finset.range (n - k),
              (n.choose k : B) * ((n - k).choose j : B) *
                degBell lamB xB (m + k) * degBell lamB (-xB) (n - k - j) *
                degenerateDescFactorial lamB ((m : B) * lamB) (j + 1)) +
            (n.choose k : B) * degBell lamB xB (m + k) *
              degenerateDescFactorial lamB ((m : B) * lamB) (n - k + 1) := by
          rw [Finset.sum_range_succ]
          simp
        have hJR :
            (∑ j ∈ Finset.range (n - k + 1 + 1),
              (n.choose k : B) * (((n - k) + 1).choose j : B) *
                degBell lamB xB (m + k) * degBell lamB (-xB) ((n - k) + 1 - j) *
                degenerateDescFactorial lamB ((m : B) * lamB) j) =
            (∑ j ∈ Finset.range (n - k),
              (n.choose k : B) * (((n - k) + 1).choose (j + 1) : B) *
                degBell lamB xB (m + k) * degBell lamB (-xB) ((n - k) + 1 - (j + 1)) *
                degenerateDescFactorial lamB ((m : B) * lamB) (j + 1)) +
            (n.choose k : B) * degBell lamB xB (m + k) * degBell lamB (-xB) (n - k + 1) +
            (n.choose k : B) * degBell lamB xB (m + k) *
              degenerateDescFactorial lamB ((m : B) * lamB) (n - k + 1) := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ]
          simp [add_left_comm, add_comm]
        have hmid_j :
            (∑ j ∈ Finset.range (n - k),
              (n.choose k : B) * ((n - k).choose (j + 1) : B) *
                degBell lamB xB (m + k) * degBell lamB (-xB) (n - k - (j + 1) + 1) *
                degenerateDescFactorial lamB ((m : B) * lamB) (j + 1)) +
            ∑ j ∈ Finset.range (n - k),
              (n.choose k : B) * ((n - k).choose j : B) *
                degBell lamB xB (m + k) * degBell lamB (-xB) (n - k - j) *
                degenerateDescFactorial lamB ((m : B) * lamB) (j + 1) =
            ∑ j ∈ Finset.range (n - k),
              (n.choose k : B) * (((n - k) + 1).choose (j + 1) : B) *
                degBell lamB xB (m + k) * degBell lamB (-xB) ((n - k) + 1 - (j + 1)) *
                degenerateDescFactorial lamB ((m : B) * lamB) (j + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_lt : j < n - k := Finset.mem_range.mp hj
          have hidx1 : n - k - (j + 1) + 1 = n - k - j := by omega
          have hidx2 : (n - k) + 1 - (j + 1) = n - k - j := Nat.succ_sub_succ_eq_sub (n - k) j
          rw [hidx1, hidx2, Nat.choose_succ_succ, Nat.cast_add]
          ring
        rw [hJL1, hJL2, hJR]
        linear_combination hmid_j
      rw [add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl hinner_collapse]
      have hKL1 :
          (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
            (n.choose k : B) * ((n - k).choose j : B) *
              degBell lamB xB (m + (k + 1)) * degBell lamB (-xB) (n - k - j) *
              degenerateDescFactorial lamB ((m : B) * lamB) j) =
          (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (n - k + 1),
            (n.choose k : B) * ((n - k).choose j : B) *
              degBell lamB xB (m + (k + 1)) * degBell lamB (-xB) (n - k - j) *
              degenerateDescFactorial lamB ((m : B) * lamB) j) +
          degBell lamB xB (m + (n + 1)) := by
        rw [Finset.sum_range_succ]
        simp
      have hKL2 :
          (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - k + 1),
            (n.choose k : B) * ((n + 1 - k).choose j : B) *
              degBell lamB xB (m + k) * degBell lamB (-xB) (n + 1 - k - j) *
              degenerateDescFactorial lamB ((m : B) * lamB) j) =
          (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (n + 1 - (k + 1) + 1),
            (n.choose (k + 1) : B) * ((n + 1 - (k + 1)).choose j : B) *
              degBell lamB xB (m + (k + 1)) * degBell lamB (-xB) (n + 1 - (k + 1) - j) *
              degenerateDescFactorial lamB ((m : B) * lamB) j) +
          ∑ j ∈ Finset.range (n + 1 + 1),
            ((n + 1).choose j : B) * degBell lamB xB m * degBell lamB (-xB) (n + 1 - j) *
              degenerateDescFactorial lamB ((m : B) * lamB) j := by
        rw [Finset.sum_range_succ']
        simp
      have hKR :
          (∑ k ∈ Finset.range (n + 1 + 1), ∑ j ∈ Finset.range (n + 1 - k + 1),
            ((n + 1).choose k : B) * ((n + 1 - k).choose j : B) *
              degBell lamB xB (m + k) * degBell lamB (-xB) (n + 1 - k - j) *
              degenerateDescFactorial lamB ((m : B) * lamB) j) =
          (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (n + 1 - (k + 1) + 1),
            ((n + 1).choose (k + 1) : B) * ((n + 1 - (k + 1)).choose j : B) *
              degBell lamB xB (m + (k + 1)) * degBell lamB (-xB) (n + 1 - (k + 1) - j) *
              degenerateDescFactorial lamB ((m : B) * lamB) j) +
          (∑ j ∈ Finset.range (n + 1 + 1),
            ((n + 1).choose j : B) * degBell lamB xB m * degBell lamB (-xB) (n + 1 - j) *
              degenerateDescFactorial lamB ((m : B) * lamB) j) +
          degBell lamB xB (m + (n + 1)) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        simp [add_left_comm, add_comm]
      have houter :
          (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (n - k + 1),
            (n.choose k : B) * ((n - k).choose j : B) *
              degBell lamB xB (m + (k + 1)) * degBell lamB (-xB) (n - k - j) *
              degenerateDescFactorial lamB ((m : B) * lamB) j) +
          ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (n + 1 - (k + 1) + 1),
            (n.choose (k + 1) : B) * ((n + 1 - (k + 1)).choose j : B) *
              degBell lamB xB (m + (k + 1)) * degBell lamB (-xB) (n + 1 - (k + 1) - j) *
              degenerateDescFactorial lamB ((m : B) * lamB) j =
          ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (n + 1 - (k + 1) + 1),
            ((n + 1).choose (k + 1) : B) * ((n + 1 - (k + 1)).choose j : B) *
              degBell lamB xB (m + (k + 1)) * degBell lamB (-xB) (n + 1 - (k + 1) - j) *
              degenerateDescFactorial lamB ((m : B) * lamB) j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hidx : n + 1 - (k + 1) = n - k := by omega
        rw [hidx, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]
        ring
      rw [hKL1, hKL2, hKR]
      linear_combination houter
  exact hgen n lam x

/-- **Equation `(60)` (signed Stirling-first form)**:
$X^n = \sum_{k=0}^n \mathrm{Bel}_{k, \lambda}(X) S_{1, \lambda}(n, k)$ in $A[X]$ over any
commutative ring $A$. -/
theorem X_pow_eq_sum_degBellPoly_mul_degStirlingFirst (lam : A) (n : ℕ) :
    (X : A[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1), degBellPoly A lam k * C (degStirlingFirst lam n k) := by
  simp_rw [degBellPoly_def, Finset.sum_mul]
  have hext : ∀ k ∈ Finset.range (n + 1),
      (∑ j ∈ Finset.range (k + 1),
        C (degStirlingSecond lam k j) * (X : A[X]) ^ j * C (degStirlingFirst lam n k)) =
      ∑ j ∈ Finset.range (n + 1),
        C (degStirlingSecond lam k j) * (X : A[X]) ^ j * C (degStirlingFirst lam n k) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn)) fun j _ hjk ↦ ?_
    rw [Finset.mem_range, not_lt] at hjk
    rw [degStirlingSecond_eq_zero_of_lt lam (by omega), map_zero, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl hext, Finset.sum_comm]
  have hcol : ∀ j ∈ Finset.range (n + 1),
      (∑ k ∈ Finset.range (n + 1),
        C (degStirlingSecond lam k j) * (X : A[X]) ^ j * C (degStirlingFirst lam n k)) =
      if n = j then (X : A[X]) ^ j else 0 := by
    intro j _
    have hsub :
        (∑ k ∈ Finset.range (n + 1),
          C (degStirlingSecond lam k j) * (X : A[X]) ^ j * C (degStirlingFirst lam n k)) =
        C (∑ k ∈ Finset.range (n + 1),
          degStirlingFirst lam n k * degStirlingSecond lam k j) * (X : A[X]) ^ j := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [map_mul]
      ring
    rw [hsub, sum_degStirlingFirst_mul_degStirlingSecond]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq]
  simp

/-- **Equation `(60)` (evaluated signed Stirling-first form)**:
$x^n = \sum_{k=0}^n \mathrm{Bel}_{k, \lambda}(x) S_{1, \lambda}(n, k)$ over any commutative ring
$A$. -/
theorem pow_eq_sum_degBell_mul_degStirlingFirst (lam x : A) (n : ℕ) :
    x ^ n = ∑ k ∈ Finset.range (n + 1), degBell lam x k * degStirlingFirst lam n k := by
  have h := congrArg (Polynomial.eval x) (X_pow_eq_sum_degBellPoly_mul_degStirlingFirst lam n)
  simpa only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, eval_degBellPoly, Polynomial.eval_C] using h

/-- **Equation `(60)` (absolute Stirling-first form)**:
$x^n = \sum_{k=0}^n \mathrm{Bel}_{k, \lambda}(x) (-1)^{n - k} \genfrac{[}{]}{0pt}{}{n}{k}_\lambda$
over any commutative ring $A$. -/
theorem pow_eq_sum_degBell_mul_degAbsStirlingFirst (lam x : A) (n : ℕ) :
    x ^ n =
      ∑ k ∈ Finset.range (n + 1),
        degBell lam x k * (-1 : A) ^ (n - k) * degAbsStirlingFirst lam n k := by
  rw [pow_eq_sum_degBell_mul_degStirlingFirst lam x n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [degStirlingFirst_eq_neg_one_pow_mul_degAbsStirlingFirst]
  ring

end AlgebraicIdentities

end Papers.arxiv_2108_06260
