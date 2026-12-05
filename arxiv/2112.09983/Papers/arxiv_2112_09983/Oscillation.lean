module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erkan Taşdemir, Melih Göcen, and Yüksel Soykan, "Global Dynamical Behaviours and Periodicity of a
Certain Quadratic-Rational Difference Equation with Delay", arXiv:2112.09983,
https://arxiv.org/abs/2112.09983. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2112_09983.Basic

/-!
# Semicycles and Oscillation Behaviors (`arXiv:2112.09983`)

Semicycle length bounds and oscillation theory around the unique positive equilibrium
$\bar{y} = \frac{1 + \sqrt{1 + 4p}}{2}$ of $y_{n+1} = 1 + p \frac{y_{n-m}}{y_n^2}$ ($p > 0$,
$m \ge 1$) and its unscaled form $x_{n+1} = A + B \frac{x_{n-m}}{x_n^2}$ ($A, B > 0$):

1. **Semicycle and oscillation definitions (`IsPosSemicycleOn`, `IsNegSemicycleOn`,
   `OscillatesAbout`)**: maximal contiguous blocks of terms $\ge \bar{y}$ or $\le \bar{y}$ on
   $[-m, \infty)$, strict oscillation ($y_n > \bar{y}$ infinitely often and $y_n < \bar{y}$
   infinitely often), and invariance under positive rescaling $y_k = x_k / A$.
2. **Theorem 7 — Maximum semicycle length $m$ and universal oscillation**:
   - Every positive or negative semicycle starting at $N \ge 1 - m$ (preceded by a term on the
     opposite side of $\bar{y}$) has length at most $m$
     (`IsReducedRatDelaySol.posSemicycle_length_le`,
     `IsReducedRatDelaySol.negSemicycle_length_le`).
   - Contrary to Theorem 7(ii) in `main.tex`, non-oscillatory solutions exist for every $p > 0$ and
     $m \ge 1$ because $\lambda^{m+1} + \frac{2p}{\bar{y}^2}\lambda^m - \frac{p}{\bar{y}^2} = 0$
     has a positive real root in $(0, 1)$ (`exists_nonOscillating_isReducedRatDelaySol`,
     `exists_nonOscillating_isQuadRatDelaySol`).
3. **Theorem 8 — Length-one semicycles for odd delay $m$**:
   when `Odd m` and $y_{-m}, y_{-m+2}, \dots, y_{-1} \le \bar{y}$ while
   $y_{-m+1}, y_{-m+3}, \dots, y_0 > \bar{y}$, induction yields $y_{2n+1} < \bar{y}$ and
   $y_{2n} > \bar{y}$ for all $n \in \mathbb{N}$
   (`IsReducedRatDelaySol.odd_delay_alternating_bounds`), every semicycle on $[0, \infty)$ has
   length $1$ (`IsReducedRatDelaySol.odd_delay_posSemicycle_length_eq_one`,
   `IsReducedRatDelaySol.odd_delay_negSemicycle_length_eq_one`), and the solution oscillates
   about $\bar{y}$ (`IsReducedRatDelaySol.odd_delay_oscillates_about_eq`,
   `IsQuadRatDelaySol.odd_delay_alternating_and_oscillates`).

## Main declarations

- `IsPosSemicycleOn`, `IsNegSemicycleOn`, `OscillatesAbout`, `isPosSemicycleOn_div_iff`,
  `isNegSemicycleOn_div_iff`, `oscillatesAbout_div_iff`: semicycle and oscillation predicates.
- `IsReducedRatDelaySol.posSemicycle_step_lt`, `IsReducedRatDelaySol.negSemicycle_step_gt`,
  `IsReducedRatDelaySol.posSemicycle_length_le`, `IsReducedRatDelaySol.negSemicycle_length_le`,
  `exists_nonOscillating_isReducedRatDelaySol`, `exists_nonOscillating_isQuadRatDelaySol`:
  Theorem 7 and counterexample to Theorem 7(ii).
- `IsReducedRatDelaySol.odd_delay_alternating_bounds`,
  `IsReducedRatDelaySol.odd_delay_posSemicycle_length_eq_one`,
  `IsReducedRatDelaySol.odd_delay_negSemicycle_length_eq_one`,
  `IsReducedRatDelaySol.odd_delay_oscillates_about_eq`,
  `IsQuadRatDelaySol.odd_delay_alternating_and_oscillates`: Theorem 8.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09983v1`), Section 3
(lines 381–443):
- Theorem 7(i)–(ii) (lines 387–413): `IsReducedRatDelaySol.posSemicycle_length_le`,
  `IsReducedRatDelaySol.negSemicycle_length_le`, `exists_nonOscillating_isReducedRatDelaySol`,
  `exists_nonOscillating_isQuadRatDelaySol`.
- Theorem 8 (`\label{semicycle7gn6}`, lines 415–443):
  `IsReducedRatDelaySol.odd_delay_alternating_bounds`,
  `IsReducedRatDelaySol.odd_delay_posSemicycle_length_eq_one`,
  `IsReducedRatDelaySol.odd_delay_negSemicycle_length_eq_one`,
  `IsReducedRatDelaySol.odd_delay_oscillates_about_eq`,
  `IsQuadRatDelaySol.odd_delay_alternating_and_oscillates`.

## Formalization Notes

- Theorem 7(i) (`main.tex` line 391) states that every semicycle has at most $m$ terms without
  excluding the constant equilibrium solution $y_n \equiv \bar{y}$ or initial blocks starting at
  $N = -m$ (which can be infinite on monotone solutions).
- Theorem 7(ii) (`main.tex` line 393) claims that every solution oscillates about $\bar{y}$,
  which fails for non-equilibrium monotone solutions tangent to the positive root $\lambda_1 \in
  (0, 1)$ of $\lambda^{m+1} + \frac{2p}{\bar{y}^2}\lambda^m - \frac{p}{\bar{y}^2} = 0$ (witnessed
  explicitly at $m = 1, p = 4/9$ in `exists_nonOscillating_isReducedRatDelaySol`).
-/

@[expose] public section

namespace Papers.arxiv_2112_09983

/-! ### 1. Semicycle and oscillation definitions -/

section Definitions

/-- A positive semicycle of `y : ℤ → ℝ` relative to `c : ℝ` on `[-m, ∞)` starting at `N : ℤ` of
length `L : ℕ` consists of `L ≥ 1` consecutive terms $y_N, \dots, y_{N+L-1} \ge c$ followed by
$y_{N+L} < c$ and (whenever $N > -m$) preceded by $y_{N-1} < c$. -/
def IsPosSemicycleOn (y : ℤ → ℝ) (c : ℝ) (m : ℕ) (N : ℤ) (L : ℕ) : Prop :=
  -(m : ℤ) ≤ N ∧ 1 ≤ L ∧ (∀ j : ℕ, j < L → c ≤ y (N + (j : ℤ))) ∧
    (-(m : ℤ) < N → y (N - 1) < c) ∧ y (N + (L : ℤ)) < c

/-- Definitional unfolding of `IsPosSemicycleOn`. -/
theorem isPosSemicycleOn_def (y : ℤ → ℝ) (c : ℝ) (m : ℕ) (N : ℤ) (L : ℕ) :
    IsPosSemicycleOn y c m N L =
      (-(m : ℤ) ≤ N ∧ 1 ≤ L ∧ (∀ j : ℕ, j < L → c ≤ y (N + (j : ℤ))) ∧
        (-(m : ℤ) < N → y (N - 1) < c) ∧ y (N + (L : ℤ)) < c) := rfl

@[simp, grind =]
theorem isPosSemicycleOn_iff {y : ℤ → ℝ} {c : ℝ} {m : ℕ} {N : ℤ} {L : ℕ} :
    IsPosSemicycleOn y c m N L ↔
      -(m : ℤ) ≤ N ∧ 1 ≤ L ∧ (∀ j : ℕ, j < L → c ≤ y (N + (j : ℤ))) ∧
        (-(m : ℤ) < N → y (N - 1) < c) ∧ y (N + (L : ℤ)) < c := Iff.rfl

/-- A negative semicycle of `y : ℤ → ℝ` relative to `c : ℝ` on `[-m, ∞)` starting at `N : ℤ` of
length `L : ℕ` consists of `L ≥ 1` consecutive terms $y_N, \dots, y_{N+L-1} \le c$ followed by
$y_{N+L} > c$ and (whenever $N > -m$) preceded by $y_{N-1} > c$. -/
def IsNegSemicycleOn (y : ℤ → ℝ) (c : ℝ) (m : ℕ) (N : ℤ) (L : ℕ) : Prop :=
  -(m : ℤ) ≤ N ∧ 1 ≤ L ∧ (∀ j : ℕ, j < L → y (N + (j : ℤ)) ≤ c) ∧
    (-(m : ℤ) < N → c < y (N - 1)) ∧ c < y (N + (L : ℤ))

/-- Definitional unfolding of `IsNegSemicycleOn`. -/
theorem isNegSemicycleOn_def (y : ℤ → ℝ) (c : ℝ) (m : ℕ) (N : ℤ) (L : ℕ) :
    IsNegSemicycleOn y c m N L =
      (-(m : ℤ) ≤ N ∧ 1 ≤ L ∧ (∀ j : ℕ, j < L → y (N + (j : ℤ)) ≤ c) ∧
        (-(m : ℤ) < N → c < y (N - 1)) ∧ c < y (N + (L : ℤ))) := rfl

@[simp, grind =]
theorem isNegSemicycleOn_iff {y : ℤ → ℝ} {c : ℝ} {m : ℕ} {N : ℤ} {L : ℕ} :
    IsNegSemicycleOn y c m N L ↔
      -(m : ℤ) ≤ N ∧ 1 ≤ L ∧ (∀ j : ℕ, j < L → y (N + (j : ℤ)) ≤ c) ∧
        (-(m : ℤ) < N → c < y (N - 1)) ∧ c < y (N + (L : ℤ)) := Iff.rfl

/-- A sequence `y : ℤ → ℝ` oscillates strictly about `c : ℝ` if $y_n > c$ for infinitely many
$n \in \mathbb{N}$ and $y_n < c$ for infinitely many $n \in \mathbb{N}$. -/
def OscillatesAbout (y : ℤ → ℝ) (c : ℝ) : Prop :=
  (∃ᶠ n : ℕ in Filter.atTop, c < y (n : ℤ)) ∧ (∃ᶠ n : ℕ in Filter.atTop, y (n : ℤ) < c)

/-- Definitional unfolding of `OscillatesAbout`. -/
theorem oscillatesAbout_def (y : ℤ → ℝ) (c : ℝ) :
    OscillatesAbout y c =
      ((∃ᶠ n : ℕ in Filter.atTop, c < y (n : ℤ)) ∧
        (∃ᶠ n : ℕ in Filter.atTop, y (n : ℤ) < c)) := rfl

@[simp, grind =]
theorem oscillatesAbout_iff {y : ℤ → ℝ} {c : ℝ} :
    OscillatesAbout y c ↔
      (∃ᶠ n : ℕ in Filter.atTop, c < y (n : ℤ)) ∧
        (∃ᶠ n : ℕ in Filter.atTop, y (n : ℤ) < c) := Iff.rfl

/-- Positive rescaling by `A > 0` preserves `IsPosSemicycleOn`. -/
theorem isPosSemicycleOn_div_iff {A : ℝ} (hA : 0 < A) (x : ℤ → ℝ) (c : ℝ) (m : ℕ) (N : ℤ) (L : ℕ) :
    IsPosSemicycleOn (fun k ↦ x k / A) (c / A) m N L ↔ IsPosSemicycleOn x c m N L := by
  simp only [isPosSemicycleOn_iff, div_le_div_iff_of_pos_right hA, div_lt_div_iff_of_pos_right hA]

/-- Positive rescaling by `A > 0` preserves `IsNegSemicycleOn`. -/
theorem isNegSemicycleOn_div_iff {A : ℝ} (hA : 0 < A) (x : ℤ → ℝ) (c : ℝ) (m : ℕ) (N : ℤ) (L : ℕ) :
    IsNegSemicycleOn (fun k ↦ x k / A) (c / A) m N L ↔ IsNegSemicycleOn x c m N L := by
  simp only [isNegSemicycleOn_iff, div_le_div_iff_of_pos_right hA, div_lt_div_iff_of_pos_right hA]

/-- Positive rescaling by `A > 0` preserves `OscillatesAbout`. -/
theorem oscillatesAbout_div_iff {A : ℝ} (hA : 0 < A) (x : ℤ → ℝ) (c : ℝ) :
    OscillatesAbout (fun k ↦ x k / A) (c / A) ↔ OscillatesAbout x c := by
  simp only [oscillatesAbout_iff, div_lt_div_iff_of_pos_right hA]

end Definitions

/-! ### 2. Theorem 7 — Maximum semicycle length and universal oscillation -/

section TheoremSeven

/-- Core positive-semicycle exit step: if $p > 0$, $m \ge 1$, $N \ge 1 - m$, $y_{N-1} < \bar{y}$,
and $y_{N+m-1} \ge \bar{y}$, then $y_{N+m} < \bar{y}$. -/
theorem IsReducedRatDelaySol.posSemicycle_step_lt {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (_hm : 1 ≤ m) (hy : IsReducedRatDelaySol p m y) {N : ℤ}
    (hN : 1 - (m : ℤ) ≤ N) (hprev : y (N - 1) < reducedRatEq p)
    (hlast : reducedRatEq p ≤ y (N + ((m : ℤ) - 1))) :
    y (N + (m : ℤ)) < reducedRatEq p := by
  let k : ℤ := N + ((m : ℤ) - 1)
  have hk_nonneg : 0 ≤ k := by omega
  have hybar_pos : 0 < reducedRatEq p := reducedRatEq_pos hp
  have hybar_sq_pos : 0 < (reducedRatEq p) ^ 2 := sq_pos_of_pos hybar_pos
  have hprev_nn : 0 ≤ y (N - 1) := (hy.pos_of_ge hp (by omega)).le
  have hsq_le : (reducedRatEq p) ^ 2 ≤ (y k) ^ 2 :=
    pow_le_pow_left₀ hybar_pos.le hlast 2
  have hdiv₁ : y (N - 1) / (y k) ^ 2 ≤ y (N - 1) / (reducedRatEq p) ^ 2 :=
    div_le_div_of_nonneg_left hprev_nn hybar_sq_pos hsq_le
  have hdiv₂ : y (N - 1) / (reducedRatEq p) ^ 2 < reducedRatEq p / (reducedRatEq p) ^ 2 :=
    div_lt_div_of_pos_right hprev hybar_sq_pos
  have hstep := hy.step_int hk_nonneg
  rw [show k + 1 = N + (m : ℤ) by omega, show k - (m : ℤ) = N - 1 by omega] at hstep
  have heq := one_add_mul_div_sq_reducedRatEq hp
  linarith [mul_lt_mul_of_pos_left (hdiv₁.trans_lt hdiv₂) hp]

/-- Core negative-semicycle exit step: if $p > 0$, $m \ge 1$, $N \ge 1 - m$, $y_{N-1} > \bar{y}$,
and $y_{N+m-1} \le \bar{y}$, then $y_{N+m} > \bar{y}$. -/
theorem IsReducedRatDelaySol.negSemicycle_step_gt {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (_hm : 1 ≤ m) (hy : IsReducedRatDelaySol p m y) {N : ℤ}
    (hN : 1 - (m : ℤ) ≤ N) (hprev : reducedRatEq p < y (N - 1))
    (hlast : y (N + ((m : ℤ) - 1)) ≤ reducedRatEq p) :
    reducedRatEq p < y (N + (m : ℤ)) := by
  let k : ℤ := N + ((m : ℤ) - 1)
  have hk_nonneg : 0 ≤ k := by omega
  have hybar_pos : 0 < reducedRatEq p := reducedRatEq_pos hp
  have hybar_sq_pos : 0 < (reducedRatEq p) ^ 2 := sq_pos_of_pos hybar_pos
  have hk_pos : 0 < y k := hy.pos_of_ge hp (by omega)
  have hprev_pos : 0 < y (N - 1) := hybar_pos.trans hprev
  have hsq_le : (y k) ^ 2 ≤ (reducedRatEq p) ^ 2 :=
    pow_le_pow_left₀ hk_pos.le hlast 2
  have hdiv₁ : y (N - 1) / (reducedRatEq p) ^ 2 ≤ y (N - 1) / (y k) ^ 2 :=
    div_le_div_of_nonneg_left hprev_pos.le (sq_pos_of_pos hk_pos) hsq_le
  have hdiv₂ : reducedRatEq p / (reducedRatEq p) ^ 2 < y (N - 1) / (reducedRatEq p) ^ 2 :=
    div_lt_div_of_pos_right hprev hybar_sq_pos
  have hstep := hy.step_int hk_nonneg
  rw [show k + 1 = N + (m : ℤ) by omega, show k - (m : ℤ) = N - 1 by omega] at hstep
  have heq := one_add_mul_div_sq_reducedRatEq hp
  linarith [mul_lt_mul_of_pos_left (hdiv₂.trans_le hdiv₁) hp]

/-- **Theorem 7(i) (positive semicycles)**: for $p > 0$ and $m \ge 1$, every positive semicycle
starting at $N > -m$ (equivalently $N \ge 1 - m$) consists of at most $m$ terms. -/
theorem IsReducedRatDelaySol.posSemicycle_length_le {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hm : 1 ≤ m) (hy : IsReducedRatDelaySol p m y) {N : ℤ} {L : ℕ}
    (hN : -(m : ℤ) < N) (hsemi : IsPosSemicycleOn y (reducedRatEq p) m N L) :
    L ≤ m := by
  by_contra hlt
  have hm_lt : m < L := Nat.lt_of_not_ge hlt
  have hlast : reducedRatEq p ≤ y (N + ((m : ℤ) - 1)) := by
    have hidx : N + ((m : ℤ) - 1) = N + ((m - 1 : ℕ) : ℤ) := by omega
    rw [hidx]
    exact hsemi.2.2.1 (m - 1) (by omega)
  have hexit := hy.posSemicycle_step_lt hp hm (by omega) (hsemi.2.2.2.1 hN) hlast
  have hstay := hsemi.2.2.1 m hm_lt
  linarith

/-- **Theorem 7(i) (negative semicycles)**: for $p > 0$ and $m \ge 1$, every negative semicycle
starting at $N > -m$ (equivalently $N \ge 1 - m$) consists of at most $m$ terms. -/
theorem IsReducedRatDelaySol.negSemicycle_length_le {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hm : 1 ≤ m) (hy : IsReducedRatDelaySol p m y) {N : ℤ} {L : ℕ}
    (hN : -(m : ℤ) < N) (hsemi : IsNegSemicycleOn y (reducedRatEq p) m N L) :
    L ≤ m := by
  by_contra hlt
  have hm_lt : m < L := Nat.lt_of_not_ge hlt
  have hlast : y (N + ((m : ℤ) - 1)) ≤ reducedRatEq p := by
    have hidx : N + ((m : ℤ) - 1) = N + ((m - 1 : ℕ) : ℤ) := by omega
    rw [hidx]
    exact hsemi.2.2.1 (m - 1) (by omega)
  have hexit := hy.negSemicycle_step_gt hp hm (by omega) (hsemi.2.2.2.1 hN) hlast
  have hstay := hsemi.2.2.1 m hm_lt
  linarith

/-- **Counterexample to Theorem 7(ii)**: for $m = 1$ and $p = 4/9$ ($\bar{y} = 4/3$), choosing
$y_{-1} = \frac{4}{3} - \frac{1}{1000}$ and selecting $y_0 \in [\frac{4}{3} - \frac{1}{1000},
\frac{4}{3}]$ via nested compact intervals and the intermediate value theorem produces a positive
solution satisfying $1 \le y_k < \bar{y}$ for all $k \ge -1$, which therefore never oscillates
about $\bar{y}$. -/
theorem exists_nonOscillating_isReducedRatDelaySol :
    ∃ y : ℤ → ℝ, IsReducedRatDelaySol (4 / 9) 1 y ∧
      (∀ k : ℤ, -1 ≤ k → y k < reducedRatEq (4 / 9)) ∧
      ¬ OscillatesAbout y (reducedRatEq (4 / 9)) := by
  let a : ℝ := 4 / 3 - 1 / 1000
  let b : ℝ := 4 / 3
  let pair : ℝ → ℕ → ℝ × ℝ := fun t ↦ Nat.rec (a, t) fun _ prev ↦
    (prev.2, 1 + (4 / 9) * (prev.1 / max 1 (prev.2 ^ 2)))
  let f : ℝ → ℕ → ℝ := fun t n ↦ (pair t n).2
  have hf_zero : ∀ t, f t 0 = t := fun _ ↦ rfl
  have hf_one : ∀ t, f t 1 = 1 + (4 / 9) * (a / max 1 (t ^ 2)) := fun _ ↦ rfl
  have hf_succ2 : ∀ t k,
      f t (k + 2) = 1 + (4 / 9) * (f t k / max 1 (f t (k + 1) ^ 2)) := fun _ _ ↦ rfl
  have hpair_cont : ∀ n : ℕ, Continuous (fun t ↦ pair t n) := by
    intro n
    induction n with
    | zero => exact continuous_const.prodMk continuous_id
    | succ n ih =>
      refine ih.snd.prodMk (continuous_const.add (continuous_const.mul (ih.fst.div ?_ fun t ↦ ?_)))
      · exact continuous_const.max (ih.snd.pow 2)
      · exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
  have hf_cont : ∀ n : ℕ, Continuous (fun t ↦ f t n) := fun n ↦ (hpair_cont n).snd
  have hf_ge_one : ∀ t ∈ Set.Icc a b, ∀ n : ℕ, (∀ k ≤ n, f t k ≤ 4 / 3) → 1 ≤ f t n := by
    intro t ht n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hle
      rcases n with _ | m
      · have ha1 : (1 : ℝ) ≤ a := by dsimp [a]; norm_num
        rw [hf_zero t]
        linarith [ht.1]
      · have hfm_le : f t m ≤ 4 / 3 := hle m (Nat.le_succ m)
        have hfm_ge : 1 ≤ f t m :=
          ih m (Nat.lt_succ_self m) fun k hk ↦ hle k (hk.trans (Nat.le_succ m))
        have hsq_ge : 1 ≤ f t m ^ 2 := by nlinarith
        have hmax_eq : max 1 (f t m ^ 2) = f t m ^ 2 := max_eq_right hsq_ge
        have hsq_le : f t m ^ 2 ≤ (4 / 3 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hfm_le 2
        have hprev_ge : 1 ≤ (pair t m).1 := by
          cases m with
          | zero => dsimp [pair, a]; norm_num
          | succ r =>
            change 1 ≤ f t r
            exact ih r (by omega) fun j hj ↦ hle j (by omega)
        have hstep_eq : f t (m + 1) = 1 + (4 / 9) * ((pair t m).1 / f t m ^ 2) := by
          change 1 + (4 / 9) * ((pair t m).1 / max 1 (f t m ^ 2)) = _
          rw [hmax_eq]
        rw [hstep_eq]
        have hdiv_ge : (1 : ℝ) / (4 / 3) ^ 2 ≤ (pair t m).1 / f t m ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
  let InvProp : ℕ → ℝ × ℝ → Prop := fun N p ↦
    a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b ∧
    (∀ t ∈ Set.Icc p.1 p.2, ∀ k ≤ N, f t k ≤ 4 / 3) ∧
    (∃ w ∈ Set.Icc p.1 p.2, f w N = 4 / 3 ∧ f w (N + 1) < 4 / 3 ∧
      ∀ t ∈ Set.Icc p.1 p.2, t ≠ w → ∀ k ≤ N, f t k < 4 / 3) ∧
    (∃ z ∈ Set.Icc p.1 p.2, 4 / 3 < f z (N + 1))
  have hbase : InvProp 0 (a, b) := by
    refine ⟨le_rfl, by dsimp [a, b]; norm_num, le_rfl, ?_, ?_, ?_⟩
    · intro t ht k hk
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      exact ht.2
    · refine ⟨b, ⟨by dsimp [a, b]; norm_num, le_rfl⟩, rfl, ?_, ?_⟩
      · change f b 1 < 4 / 3
        rw [hf_one]
        have hb_sq : max 1 (b ^ 2) = (4 / 3 : ℝ) ^ 2 := by
          dsimp [b]; rw [max_eq_right (by norm_num)]
        rw [hb_sq]; dsimp [a]; norm_num
      · intro t ht hne k hk
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        exact lt_of_le_of_ne ht.2 hne
    · refine ⟨a, ⟨le_rfl, by dsimp [a, b]; norm_num⟩, ?_⟩
      change 4 / 3 < f a 1
      rw [hf_one]
      have ha_sq : max 1 (a ^ 2) = a ^ 2 := max_eq_right (by dsimp [a]; norm_num)
      rw [ha_sq]; dsimp [a]; norm_num
  have hstep : ∀ N p, InvProp N p → ∃ p', p.1 ≤ p'.1 ∧ p'.2 ≤ p.2 ∧ InvProp (N + 1) p' := by
    intro N p ⟨hau, huv, hvb, hle, ⟨w, hw_mem, hwN, hwN1, hlt_ne⟩, ⟨z, hz_mem, hzN1⟩⟩
    have hw_ne_z : w ≠ z := fun h ↦ by rw [h] at hwN1; linarith
    have hwN2 : 4 / 3 < f w (N + 2) := by
      have hw_ab : w ∈ Set.Icc a b := ⟨hau.trans hw_mem.1, hw_mem.2.trans hvb⟩
      have hw_all : ∀ k ≤ N + 1, f w k ≤ 4 / 3 := fun k hk ↦ by
        rcases Nat.of_le_succ hk with hkN | rfl
        · exact hle w hw_mem k hkN
        · exact hwN1.le
      have hw1_ge : 1 ≤ f w (N + 1) := hf_ge_one w hw_ab (N + 1) hw_all
      have hmax_w : max 1 (f w (N + 1) ^ 2) = f w (N + 1) ^ 2 := max_eq_right (by nlinarith)
      have hsq_lt : f w (N + 1) ^ 2 < (4 / 3 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hwN1 (by linarith) (by norm_num)
      have hstep_w : f w (N + 2) = 1 + (4 / 9) * (f w N / f w (N + 1) ^ 2) := by
        change 1 + (4 / 9) * (f w N / max 1 (f w (N + 1) ^ 2)) = _
        rw [hmax_w]
      rw [hstep_w, hwN]
      have hdiv_gt : (4 / 3 : ℝ) / (4 / 3) ^ 2 < (4 / 3) / f w (N + 1) ^ 2 :=
        div_lt_div_of_pos_left (by norm_num) (by positivity) hsq_lt
      linarith
    rcases lt_or_gt_of_ne hw_ne_z with hwz | hzw
    · -- Case 1: `w < z`
      let S₁ : Set ℝ := {t ∈ Set.Icc w z | f t (N + 1) = 4 / 3}
      have hS₁_cl : IsClosed S₁ :=
        isClosed_Icc.inter (isClosed_eq (hf_cont (N + 1)) continuous_const)
      have hS₁_ne : S₁.Nonempty := by
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hwz.le (hf_cont (N + 1)).continuousOn
          ⟨hwN1.le, hzN1.le⟩
        exact ⟨c, hc, hfc⟩
      let r₁ := sInf S₁
      have hr₁ : r₁ ∈ S₁ := hS₁_cl.csInf_mem hS₁_ne ⟨w, fun _ ht ↦ ht.1.1⟩
      have hwr₁ : w < r₁ := lt_of_le_of_ne hr₁.1.1 fun h ↦ by rw [← h] at hr₁; linarith [hr₁.2]
      have hr₁z : r₁ < z := lt_of_le_of_ne hr₁.1.2 fun h ↦ by rw [h] at hr₁; linarith [hr₁.2]
      have hr₁_mem_p : r₁ ∈ Set.Icc p.1 p.2 := ⟨hw_mem.1.trans hr₁.1.1, hr₁.1.2.trans hz_mem.2⟩
      have hr₁N : f r₁ N < 4 / 3 := hlt_ne r₁ hr₁_mem_p hwr₁.ne' N le_rfl
      have hr₁N2 : f r₁ (N + 2) < 4 / 3 := by
        have hmax_r : max 1 (f r₁ (N + 1) ^ 2) = (4 / 3 : ℝ) ^ 2 := by
          rw [hr₁.2, max_eq_right (by norm_num)]
        have hstep_r : f r₁ (N + 2) = 1 + (4 / 9) * (f r₁ N / (4 / 3) ^ 2) := by
          change 1 + (4 / 9) * (f r₁ N / max 1 (f r₁ (N + 1) ^ 2)) = _
          rw [hmax_r]
        rw [hstep_r]
        have hdiv_lt : f r₁ N / (4 / 3 : ℝ) ^ 2 < (4 / 3) / (4 / 3) ^ 2 :=
          div_lt_div_of_pos_right hr₁N (by positivity)
        linarith
      let S₂ : Set ℝ := {t ∈ Set.Icc w r₁ | f t (N + 2) = 4 / 3}
      have hS₂_cl : IsClosed S₂ :=
        isClosed_Icc.inter (isClosed_eq (hf_cont (N + 2)) continuous_const)
      have hS₂_ne : S₂.Nonempty := by
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hwr₁.le (hf_cont (N + 2)).continuousOn
          ⟨hr₁N2.le, hwN2.le⟩
        exact ⟨c, hc, hfc⟩
      let r₂ := sInf S₂
      have hr₂ : r₂ ∈ S₂ := hS₂_cl.csInf_mem hS₂_ne ⟨w, fun _ ht ↦ ht.1.1⟩
      have hwr₂ : w < r₂ := lt_of_le_of_ne hr₂.1.1 fun h ↦ by rw [← h] at hr₂; linarith [hr₂.2]
      have hr₂r₁ : r₂ < r₁ := lt_of_le_of_ne hr₂.1.2 fun h ↦ by rw [h] at hr₂; linarith [hr₂.2]
      have hgt_wr₂ : ∀ t ∈ Set.Ico w r₂, 4 / 3 < f t (N + 2) := by
        intro t ht
        by_contra! hle_t
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' ht.1 (hf_cont (N + 2)).continuousOn
          ⟨hle_t, hwN2.le⟩
        have hc_le : r₂ ≤ c := csInf_le ⟨w, fun _ hs ↦ hs.1.1⟩
          ⟨⟨hc.1, (hc.2.trans ht.2.le).trans hr₂.1.2⟩, hfc⟩
        linarith [ht.2, hc.2, hc_le]
      let S₃ : Set ℝ := {t ∈ Set.Icc w r₁ | f t (N + 1) = 4 / 3}
      have hS₃_cl : IsClosed S₃ :=
        isClosed_Icc.inter (isClosed_eq (hf_cont (N + 1)) continuous_const)
      have hS₃_ne : S₃.Nonempty := ⟨r₁, ⟨hwr₁.le, le_rfl⟩, hr₁.2⟩
      let v' := sInf S₃
      have hv' : v' ∈ S₃ := hS₃_cl.csInf_mem hS₃_ne ⟨w, fun _ ht ↦ ht.1.1⟩
      have hwv' : w < v' := lt_of_le_of_ne hv'.1.1 fun h ↦ by rw [← h] at hv'; linarith [hv'.2]
      have hlt_wv' : ∀ t ∈ Set.Ico w v', f t (N + 1) < 4 / 3 := by
        intro t ht
        by_contra! hge_t
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc ht.1 (hf_cont (N + 1)).continuousOn
          ⟨hwN1.le, hge_t⟩
        have hc_le : v' ≤ c := csInf_le ⟨w, fun _ hs ↦ hs.1.1⟩
          ⟨⟨hc.1, (hc.2.trans ht.2.le).trans hv'.1.2⟩, hfc⟩
        linarith [ht.2, hc.2, hc_le]
      have hv'_mem_p : v' ∈ Set.Icc p.1 p.2 := ⟨hw_mem.1.trans hv'.1.1, hv'.1.2.trans hr₁_mem_p.2⟩
      have hv'N2 : f v' (N + 2) < 4 / 3 := by
        have hv'N : f v' N < 4 / 3 := hlt_ne v' hv'_mem_p hwv'.ne' N le_rfl
        have hmax_v : max 1 (f v' (N + 1) ^ 2) = (4 / 3 : ℝ) ^ 2 := by
          rw [hv'.2, max_eq_right (by norm_num)]
        have hstep_v : f v' (N + 2) = 1 + (4 / 9) * (f v' N / (4 / 3) ^ 2) := by
          change 1 + (4 / 9) * (f v' N / max 1 (f v' (N + 1) ^ 2)) = _
          rw [hmax_v]
        rw [hstep_v]
        have hdiv_lt : f v' N / (4 / 3 : ℝ) ^ 2 < (4 / 3) / (4 / 3) ^ 2 :=
          div_lt_div_of_pos_right hv'N (by positivity)
        linarith
      have hr₂v' : r₂ < v' := by
        by_contra! hv'r₂
        rcases eq_or_lt_of_le hv'r₂ with heq | hlt_v'r₂
        · rw [heq] at hv'N2; linarith [hr₂.2, hv'N2]
        · linarith [hgt_wr₂ v' ⟨hwv'.le, hlt_v'r₂⟩]
      let u' := (w + r₂) / 2
      have hu' : w < u' ∧ u' < r₂ ∧ u' < v' :=
        ⟨by dsimp [u']; linarith, by dsimp [u']; linarith, by dsimp [u']; linarith⟩
      refine ⟨(u', v'), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hw_mem.1.trans hu'.1.le
      · exact hv'.1.2.trans hr₁_mem_p.2
      · exact hau.trans (hw_mem.1.trans hu'.1.le)
      · exact hu'.2.2
      · exact (hv'.1.2.trans hr₁_mem_p.2).trans hvb
      · intro t ht k hk
        have ht_p : t ∈ Set.Icc p.1 p.2 :=
          ⟨hw_mem.1.trans (hu'.1.le.trans ht.1), (ht.2.trans hv'.1.2).trans hr₁_mem_p.2⟩
        rcases Nat.of_le_succ hk with hkN | rfl
        · exact hle t ht_p k hkN
        · by_cases htv' : t = v'
          · rw [htv', hv'.2]
          · exact (hlt_wv' t ⟨hu'.1.le.trans ht.1, lt_of_le_of_ne ht.2 htv'⟩).le
      · refine ⟨v', ⟨hu'.2.2.le, le_rfl⟩, hv'.2, hv'N2, fun t ht hne k hk ↦ ?_⟩
        have ht_p : t ∈ Set.Icc p.1 p.2 :=
          ⟨hw_mem.1.trans (hu'.1.le.trans ht.1), (ht.2.trans hv'.1.2).trans hr₁_mem_p.2⟩
        rcases Nat.of_le_succ hk with hkN | rfl
        · exact hlt_ne t ht_p (by linarith [ht.1, hu'.1]) k hkN
        · exact hlt_wv' t ⟨hu'.1.le.trans ht.1, lt_of_le_of_ne ht.2 hne⟩
      · exact ⟨u', ⟨le_rfl, hu'.2.2.le⟩, hgt_wr₂ u' ⟨hu'.1.le, hu'.2.1⟩⟩
    · -- Case 2: `z < w`
      let S₁ : Set ℝ := {t ∈ Set.Icc z w | f t (N + 1) = 4 / 3}
      have hS₁_cl : IsClosed S₁ :=
        isClosed_Icc.inter (isClosed_eq (hf_cont (N + 1)) continuous_const)
      have hS₁_ne : S₁.Nonempty := by
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hzw.le (hf_cont (N + 1)).continuousOn
          ⟨hwN1.le, hzN1.le⟩
        exact ⟨c, hc, hfc⟩
      let r₁ := sSup S₁
      have hr₁ : r₁ ∈ S₁ := hS₁_cl.csSup_mem hS₁_ne ⟨w, fun _ ht ↦ ht.1.2⟩
      have hzr₁ : z < r₁ := lt_of_le_of_ne hr₁.1.1 fun h ↦ by rw [← h] at hr₁; linarith [hr₁.2]
      have hr₁w : r₁ < w := lt_of_le_of_ne hr₁.1.2 fun h ↦ by rw [h] at hr₁; linarith [hr₁.2]
      have hr₁_mem_p : r₁ ∈ Set.Icc p.1 p.2 := ⟨hz_mem.1.trans hr₁.1.1, hr₁.1.2.trans hw_mem.2⟩
      have hr₁N : f r₁ N < 4 / 3 := hlt_ne r₁ hr₁_mem_p hr₁w.ne N le_rfl
      have hr₁N2 : f r₁ (N + 2) < 4 / 3 := by
        have hmax_r : max 1 (f r₁ (N + 1) ^ 2) = (4 / 3 : ℝ) ^ 2 := by
          rw [hr₁.2, max_eq_right (by norm_num)]
        have hstep_r : f r₁ (N + 2) = 1 + (4 / 9) * (f r₁ N / (4 / 3) ^ 2) := by
          change 1 + (4 / 9) * (f r₁ N / max 1 (f r₁ (N + 1) ^ 2)) = _
          rw [hmax_r]
        rw [hstep_r]
        have hdiv_lt : f r₁ N / (4 / 3 : ℝ) ^ 2 < (4 / 3) / (4 / 3) ^ 2 :=
          div_lt_div_of_pos_right hr₁N (by positivity)
        linarith
      let S₂ : Set ℝ := {t ∈ Set.Icc r₁ w | f t (N + 2) = 4 / 3}
      have hS₂_cl : IsClosed S₂ :=
        isClosed_Icc.inter (isClosed_eq (hf_cont (N + 2)) continuous_const)
      have hS₂_ne : S₂.Nonempty := by
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hr₁w.le (hf_cont (N + 2)).continuousOn
          ⟨hr₁N2.le, hwN2.le⟩
        exact ⟨c, hc, hfc⟩
      let r₂ := sSup S₂
      have hr₂ : r₂ ∈ S₂ := hS₂_cl.csSup_mem hS₂_ne ⟨w, fun _ ht ↦ ht.1.2⟩
      have hr₁r₂ : r₁ < r₂ := lt_of_le_of_ne hr₂.1.1 fun h ↦ by rw [← h] at hr₂; linarith [hr₂.2]
      have hr₂w : r₂ < w := lt_of_le_of_ne hr₂.1.2 fun h ↦ by rw [h] at hr₂; linarith [hr₂.2]
      have hgt_r₂w : ∀ t ∈ Set.Ioc r₂ w, 4 / 3 < f t (N + 2) := by
        intro t ht
        by_contra! hle_t
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc ht.2 (hf_cont (N + 2)).continuousOn
          ⟨hle_t, hwN2.le⟩
        have hc_le : c ≤ r₂ := le_csSup ⟨w, fun _ hs ↦ hs.1.2⟩
          ⟨⟨hr₂.1.1.trans (ht.1.le.trans hc.1), hc.2⟩, hfc⟩
        linarith [ht.1, hc.1]
      let S₃ : Set ℝ := {t ∈ Set.Icc r₁ w | f t (N + 1) = 4 / 3}
      have hS₃_cl : IsClosed S₃ :=
        isClosed_Icc.inter (isClosed_eq (hf_cont (N + 1)) continuous_const)
      have hS₃_ne : S₃.Nonempty := ⟨r₁, ⟨le_rfl, hr₁w.le⟩, hr₁.2⟩
      let v' := sSup S₃
      have hv' : v' ∈ S₃ := hS₃_cl.csSup_mem hS₃_ne ⟨w, fun _ ht ↦ ht.1.2⟩
      have hv'w : v' < w := lt_of_le_of_ne hv'.1.2 fun h ↦ by rw [h] at hv'; linarith [hv'.2]
      have hlt_v'w : ∀ t ∈ Set.Ioc v' w, f t (N + 1) < 4 / 3 := by
        intro t ht
        by_contra! hge_t
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' ht.2 (hf_cont (N + 1)).continuousOn
          ⟨hwN1.le, hge_t⟩
        have hc_le : c ≤ v' := le_csSup ⟨w, fun _ hs ↦ hs.1.2⟩
          ⟨⟨hv'.1.1.trans (ht.1.le.trans hc.1), hc.2⟩, hfc⟩
        linarith [ht.1, hc.1]
      have hv'_mem_p : v' ∈ Set.Icc p.1 p.2 := ⟨hr₁_mem_p.1.trans hv'.1.1, hv'.1.2.trans hw_mem.2⟩
      have hv'N2 : f v' (N + 2) < 4 / 3 := by
        have hv'N : f v' N < 4 / 3 := hlt_ne v' hv'_mem_p hv'w.ne N le_rfl
        have hmax_v : max 1 (f v' (N + 1) ^ 2) = (4 / 3 : ℝ) ^ 2 := by
          rw [hv'.2, max_eq_right (by norm_num)]
        have hstep_v : f v' (N + 2) = 1 + (4 / 9) * (f v' N / (4 / 3) ^ 2) := by
          change 1 + (4 / 9) * (f v' N / max 1 (f v' (N + 1) ^ 2)) = _
          rw [hmax_v]
        rw [hstep_v]
        have hdiv_lt : f v' N / (4 / 3 : ℝ) ^ 2 < (4 / 3) / (4 / 3) ^ 2 :=
          div_lt_div_of_pos_right hv'N (by positivity)
        linarith
      have hv'r₂ : v' < r₂ := by
        by_contra! hr₂v'
        rcases eq_or_lt_of_le hr₂v' with heq | hlt_r₂v'
        · rw [← heq] at hv'N2; linarith [hr₂.2, hv'N2]
        · linarith [hgt_r₂w v' ⟨hlt_r₂v', hv'w.le⟩]
      let u' := (r₂ + w) / 2
      have hu' : v' < u' ∧ r₂ < u' ∧ u' < w :=
        ⟨by dsimp [u']; linarith, by dsimp [u']; linarith, by dsimp [u']; linarith⟩
      refine ⟨(v', u'), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hr₁_mem_p.1.trans hv'.1.1
      · exact hu'.2.2.le.trans hw_mem.2
      · exact hau.trans (hr₁_mem_p.1.trans hv'.1.1)
      · exact hu'.1
      · exact (hu'.2.2.le.trans hw_mem.2).trans hvb
      · intro t ht k hk
        have ht_p : t ∈ Set.Icc p.1 p.2 :=
          ⟨hr₁_mem_p.1.trans (hv'.1.1.trans ht.1), (ht.2.trans hu'.2.2.le).trans hw_mem.2⟩
        rcases Nat.of_le_succ hk with hkN | rfl
        · exact hle t ht_p k hkN
        · by_cases htv' : t = v'
          · rw [htv', hv'.2]
          · exact (hlt_v'w t ⟨lt_of_le_of_ne ht.1 (Ne.symm htv'), ht.2.trans hu'.2.2.le⟩).le
      · refine ⟨v', ⟨le_rfl, hu'.1.le⟩, hv'.2, hv'N2, fun t ht hne k hk ↦ ?_⟩
        have ht_p : t ∈ Set.Icc p.1 p.2 :=
          ⟨hr₁_mem_p.1.trans (hv'.1.1.trans ht.1), (ht.2.trans hu'.2.2.le).trans hw_mem.2⟩
        rcases Nat.of_le_succ hk with hkN | rfl
        · exact hlt_ne t ht_p (lt_of_le_of_lt ht.2 hu'.2.2).ne k hkN
        · exact hlt_v'w t ⟨lt_of_le_of_ne ht.1 hne.symm, ht.2.trans hu'.2.2.le⟩
      · exact ⟨u', ⟨hu'.1.le, le_rfl⟩, hgt_r₂w u' ⟨hu'.2.1, hu'.2.2.le⟩⟩
  let seq : (N : ℕ) → {p : ℝ × ℝ // InvProp N p} :=
    Nat.rec (motive := fun N ↦ {p : ℝ × ℝ // InvProp N p}) ⟨(a, b), hbase⟩ fun N prev ↦
      ⟨(hstep N prev.1 prev.2).choose, (hstep N prev.1 prev.2).choose_spec.2.2⟩
  let K : ℕ → Set ℝ := fun N ↦ Set.Icc (seq N).1.1 (seq N).1.2
  have hK_anti : Antitone K := by
    refine antitone_nat_of_succ_le fun N t ht ↦ ?_
    have hsub := (hstep N (seq N).1 (seq N).2).choose_spec
    exact ⟨hsub.1.trans ht.1, ht.2.trans hsub.2.1⟩
  have hK_cl : ∀ N, IsClosed (K N) := fun _ ↦ isClosed_Icc
  have hinter_ne : (Set.Icc a b ∩ ⋂ N : ℕ, K N).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subfamily_closed K hK_cl
      (Set.disjoint_iff_inter_eq_empty.mpr hempty)
    let M : ℕ := s.sup id
    have hxM : (seq M).1.1 ∈ K M := ⟨le_rfl, (seq M).2.2.1.le⟩
    have hx_inter : (seq M).1.1 ∈ ⋂ N ∈ s, K N :=
      Set.mem_iInter₂.mpr fun N hN ↦ hK_anti (Finset.le_sup (f := id) hN) hxM
    have hx_ab : (seq M).1.1 ∈ Set.Icc a b := ⟨(seq M).2.1, (seq M).2.2.1.le.trans (seq M).2.2.2.1⟩
    exact Set.disjoint_left.mp hs hx_ab hx_inter
  obtain ⟨tStar, _, htStar⟩ := hinter_ne
  rw [Set.mem_iInter] at htStar
  have htStar_ab : tStar ∈ Set.Icc a b :=
    ⟨(seq 0).2.1.trans (htStar 0).1, (htStar 0).2.trans (seq 0).2.2.2.1⟩
  have hf_le_all : ∀ n : ℕ, f tStar n ≤ 4 / 3 := fun n ↦ (seq n).2.2.2.2.1 tStar (htStar n) n le_rfl
  have hf_ge_all : ∀ n : ℕ, 1 ≤ f tStar n :=
    fun n ↦ hf_ge_one tStar htStar_ab n fun k _ ↦ hf_le_all k
  let init : Fin 2 → ℝ := fun i ↦ if i = 0 then a else tStar
  have hinit_pos : ∀ i : Fin 2, 0 < init i := by
    intro i; fin_cases i <;> dsimp [init, a] <;> linarith [hf_ge_all 0, hf_zero tStar]
  let y : ℤ → ℝ := reducedRatOrbit (4 / 9) 1 init
  have hy : IsReducedRatDelaySol (4 / 9) 1 y :=
    isReducedRatDelaySol_reducedRatOrbit hinit_pos
  have hybar : reducedRatEq (4 / 9) = 4 / 3 :=
    ((eq_reducedRatEq_iff (p := 4 / 9) (c := 4 / 3) (by norm_num) (by norm_num)).mp
      (by norm_num)).symm
  have hym1 : y (-1) = a := by
    simpa [y, init] using reducedRatOrbit_init (4 / 9) 1 init ⟨0, by omega⟩
  have hy_eq_f : ∀ n : ℕ, y (n : ℤ) = f tStar n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | k
      · simpa [y, init, hf_zero] using reducedRatOrbit_init (4 / 9) 1 init ⟨1, by omega⟩
      · have h0 : y ((0 : ℕ) : ℤ) = tStar := by
          simpa [y, init] using reducedRatOrbit_init (4 / 9) 1 init ⟨1, by omega⟩
        have hmax0 : max 1 (tStar ^ 2) = tStar ^ 2 := by
          rw [← hf_zero tStar]; exact max_eq_right (by nlinarith [hf_ge_all 0])
        have hstep0 := hy.step 0
        have hidx1 : ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) := rfl
        have hidx0 : ((0 : ℕ) : ℤ) - (1 : ℕ) = -1 := rfl
        rw [hidx1, hidx0, hym1, h0] at hstep0
        change y ((1 : ℕ) : ℤ) = f tStar 1
        rw [hf_one, hmax0, hstep0]
      · have hfk : y (k : ℤ) = f tStar k := ih k (by omega)
        have hfk1 : y ((k + 1 : ℕ) : ℤ) = f tStar (k + 1) := ih (k + 1) (by omega)
        have hmaxk : max 1 (f tStar (k + 1) ^ 2) = f tStar (k + 1) ^ 2 :=
          max_eq_right (by nlinarith [hf_ge_all (k + 1)])
        have hstepk := hy.step (k + 1)
        have hidx1 : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by omega
        have hidx0 : ((k + 1 : ℕ) : ℤ) - (1 : ℕ) = (k : ℤ) := by omega
        rw [hidx1, hidx0, hfk1, hfk] at hstepk
        rw [hf_succ2, hmaxk, hstepk]
  have hy_lt : ∀ k : ℤ, -1 ≤ k → y k < reducedRatEq (4 / 9) := by
    rw [hybar]
    intro k hk
    by_cases hk1 : k = -1
    · rw [hk1, hym1]; dsimp [a]; norm_num
    · have hk0 : 0 ≤ k := by omega
      suffices h_nat : ∀ n : ℕ, f tStar n < 4 / 3 by
        have h := h_nat k.toNat
        rw [← hy_eq_f, Int.toNat_of_nonneg hk0] at h
        exact h
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        refine lt_of_le_of_ne (hf_le_all n) fun h_eq ↦ ?_
        rcases n with _ | _ | k
        · have hf1_lt : f tStar 1 < 4 / 3 := by
            have hmax0 : max 1 (tStar ^ 2) = (4 / 3 : ℝ) ^ 2 := by
              rw [← hf_zero tStar, h_eq, max_eq_right (by norm_num)]
            rw [hf_one, hmax0]; dsimp [a]; norm_num
          have hmax1 : max 1 (f tStar 1 ^ 2) = f tStar 1 ^ 2 :=
            max_eq_right (by nlinarith [hf_ge_all 1])
          have hf2_gt : 4 / 3 < f tStar 2 := by
            have h2_eq : f tStar 2 = 1 + (4 / 9) * (f tStar 0 / max 1 (f tStar 1 ^ 2)) := rfl
            rw [h2_eq, hmax1, h_eq]
            have hsq1 : f tStar 1 ^ 2 < (4 / 3 : ℝ) ^ 2 :=
              pow_lt_pow_left₀ hf1_lt (by linarith [hf_ge_all 1]) (by norm_num)
            have hdiv1 : (4 / 3 : ℝ) / (4 / 3) ^ 2 < (4 / 3) / f tStar 1 ^ 2 := by
              have hpos1 : 0 < f tStar 1 ^ 2 := by have := hf_ge_all 1; positivity
              exact div_lt_div_of_pos_left (by norm_num) hpos1 hsq1
            linarith
          linarith [hf_le_all 2]
        · have hf0_lt : f tStar 0 < 4 / 3 := ih 0 (by omega)
          have hmax1 : max 1 (f tStar 1 ^ 2) = (4 / 3 : ℝ) ^ 2 := by
            change max 1 (f tStar (0 + 1) ^ 2) = (4 / 3 : ℝ) ^ 2
            rw [h_eq, max_eq_right (by norm_num)]
          have hf2_lt : f tStar 2 < 4 / 3 := by
            have h2_eq : f tStar 2 = 1 + (4 / 9) * (f tStar 0 / max 1 (f tStar 1 ^ 2)) := rfl
            rw [h2_eq, hmax1]
            have hdiv0 : f tStar 0 / (4 / 3 : ℝ) ^ 2 < (4 / 3) / (4 / 3) ^ 2 :=
              div_lt_div_of_pos_right hf0_lt (by positivity)
            linarith
          have hmax2 : max 1 (f tStar 2 ^ 2) = f tStar 2 ^ 2 :=
            max_eq_right (by nlinarith [hf_ge_all 2])
          have hf3_gt : 4 / 3 < f tStar 3 := by
            have h3_eq : f tStar 3 = 1 + (4 / 9) * (f tStar 1 / max 1 (f tStar 2 ^ 2)) := rfl
            rw [h3_eq, hmax2]
            change 4 / 3 < 1 + 4 / 9 * (f tStar (0 + 1) / f tStar 2 ^ 2)
            rw [h_eq]
            have hsq2 : f tStar 2 ^ 2 < (4 / 3 : ℝ) ^ 2 :=
              pow_lt_pow_left₀ hf2_lt (by linarith [hf_ge_all 2]) (by norm_num)
            have hdiv2 : (4 / 3 : ℝ) / (4 / 3) ^ 2 < (4 / 3) / f tStar 2 ^ 2 := by
              have hpos2 : 0 < f tStar 2 ^ 2 := by have := hf_ge_all 2; positivity
              exact div_lt_div_of_pos_left (by norm_num) hpos2 hsq2
            linarith
          linarith [hf_le_all 3]
        · have hfk1_lt : f tStar (k + 1) < 4 / 3 := ih (k + 1) (by omega)
          have hmax2 : max 1 (f tStar (k + 2) ^ 2) = (4 / 3 : ℝ) ^ 2 := by
            change max 1 (f tStar (k + 1 + 1) ^ 2) = (4 / 3 : ℝ) ^ 2
            rw [h_eq, max_eq_right (by norm_num)]
          have hf3_lt : f tStar (k + 3) < 4 / 3 := by
            change f tStar ((k + 1) + 2) < 4 / 3
            rw [hf_succ2 tStar (k + 1), hmax2]
            have hdivk1 : f tStar (k + 1) / (4 / 3 : ℝ) ^ 2 < (4 / 3) / (4 / 3) ^ 2 :=
              div_lt_div_of_pos_right hfk1_lt (by positivity)
            linarith
          have hmax3 : max 1 (f tStar (k + 3) ^ 2) = f tStar (k + 3) ^ 2 :=
            max_eq_right (by nlinarith [hf_ge_all (k + 3)])
          have hf4_gt : 4 / 3 < f tStar (k + 4) := by
            change 4 / 3 < f tStar ((k + 2) + 2)
            rw [hf_succ2 tStar (k + 2), hmax3, h_eq]
            have hsq3 : f tStar (k + 3) ^ 2 < (4 / 3 : ℝ) ^ 2 :=
              pow_lt_pow_left₀ hf3_lt (by linarith [hf_ge_all (k + 3)]) (by norm_num)
            have hdiv3 : (4 / 3 : ℝ) / (4 / 3) ^ 2 < (4 / 3) / f tStar (k + 3) ^ 2 := by
              have hpos3 : 0 < f tStar (k + 3) ^ 2 := by have := hf_ge_all (k + 3); positivity
              exact div_lt_div_of_pos_left (by norm_num) hpos3 hsq3
            linarith
          linarith [hf_le_all (k + 4)]
  refine ⟨y, hy, hy_lt, fun hosc ↦ ?_⟩
  rcases (Filter.frequently_atTop.mp hosc.1) 0 with ⟨n, _, hgt⟩
  linarith [hy_lt (n : ℤ) (by omega)]

/-- Unscaled version of `exists_nonOscillating_isReducedRatDelaySol` for $A > 0$,
$B = \frac{4}{9} A^2$, and $m = 1$. -/
theorem exists_nonOscillating_isQuadRatDelaySol {A : ℝ} (hA : 0 < A) :
    ∃ x : ℤ → ℝ, IsQuadRatDelaySol A ((4 / 9) * A ^ 2) 1 x ∧
      (∀ k : ℤ, -1 ≤ k → x k < quadRatEq A ((4 / 9) * A ^ 2)) ∧
      ¬ OscillatesAbout x (quadRatEq A ((4 / 9) * A ^ 2)) := by
  obtain ⟨y, hy, hlt, hnosc⟩ := exists_nonOscillating_isReducedRatDelaySol
  have hp_eq : ((4 / 9) * A ^ 2) / A ^ 2 = 4 / 9 := by field_simp [hA.ne']
  have hy' : IsReducedRatDelaySol (((4 / 9) * A ^ 2) / A ^ 2) 1 y := by rwa [hp_eq]
  have hx : IsQuadRatDelaySol A ((4 / 9) * A ^ 2) 1 (fun k ↦ A * y k) :=
    (isQuadRatDelaySol_mul_iff hA).mpr hy'
  have hxeq : quadRatEq A ((4 / 9) * A ^ 2) = A * reducedRatEq (4 / 9) := by
    rw [quadRatEq_eq_mul_reducedRatEq hA (by positivity), hp_eq]
  refine ⟨fun k ↦ A * y k, hx, fun k hk ↦ ?_, fun hosc ↦ hnosc ?_⟩
  · rw [hxeq]
    exact mul_lt_mul_of_pos_left (hlt k hk) hA
  · have hdiv : (fun k ↦ A * y k / A) = y := by ext k; exact mul_div_cancel_left₀ _ hA.ne'
    have hdiv_eq : quadRatEq A ((4 / 9) * A ^ 2) / A = reducedRatEq (4 / 9) := by
      rw [hxeq]; exact mul_div_cancel_left₀ _ hA.ne'
    have hosc' := (oscillatesAbout_div_iff hA (fun k ↦ A * y k)
      (quadRatEq A ((4 / 9) * A ^ 2))).mpr hosc
    rwa [hdiv, hdiv_eq] at hosc'

end TheoremSeven

/-! ### 3. Theorem 8 — Length-one semicycles for odd delay $m$ -/

section TheoremEight

/-- **Theorem 8 (alternating bounds)**: let $m$ be odd, $p > 0$, and let `y` satisfy
`IsReducedRatDelaySol p m y` with alternating initial conditions
$y_{-m}, y_{-m+2}, \dots, y_{-1} \le \bar{y}$ and $y_{-m+1}, y_{-m+3}, \dots, y_0 > \bar{y}$
(encoded via parity of $k + m$ on $[-m, 0]$). Then $y_{2n} > \bar{y}$ and $y_{2n+1} < \bar{y}$ for
every $n \in \mathbb{N}$. -/
theorem IsReducedRatDelaySol.odd_delay_alternating_bounds {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hm : Odd m) (hy : IsReducedRatDelaySol p m y)
    (hinit : ∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 →
      (Even (k + (m : ℤ)) → y k ≤ reducedRatEq p) ∧
      (Odd (k + (m : ℤ)) → reducedRatEq p < y k)) :
    ∀ n : ℕ, reducedRatEq p < y ((2 * n : ℕ) : ℤ) ∧ y ((2 * n + 1 : ℕ) : ℤ) < reducedRatEq p := by
  have hybar_pos : 0 < reducedRatEq p := reducedRatEq_pos hp
  have hybar_sq_pos : 0 < (reducedRatEq p) ^ 2 := sq_pos_of_pos hybar_pos
  have heq := one_add_mul_div_sq_reducedRatEq hp
  have hm_int : Odd (m : ℤ) := by
    obtain ⟨r, rfl⟩ := hm; exact ⟨(r : ℤ), by push_cast; ring⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have heven_n : reducedRatEq p < y ((2 * n : ℕ) : ℤ) := by
      rcases n with _ | j
      · have h0 := (hinit 0 (by omega) le_rfl).2 (by simpa using hm_int)
        simpa using h0
      · have hodd_prev := (ih j (Nat.lt_succ_self j)).2
        have hlag_gt : reducedRatEq p < y (((2 * j + 1 : ℕ) : ℤ) - (m : ℤ)) := by
          by_cases hle : 2 * j + 1 ≤ m
          · refine (hinit (((2 * j + 1 : ℕ) : ℤ) - (m : ℤ)) (by omega) (by omega)).2 ?_
            rw [show ((2 * j + 1 : ℕ) : ℤ) - (m : ℤ) + (m : ℤ) = ((2 * j + 1 : ℕ) : ℤ) by omega]
            exact ⟨(j : ℤ), by push_cast; ring⟩
          · obtain ⟨r, hr⟩ := hm
            let j' : ℕ := j - r
            have hid : ((2 * j + 1 : ℕ) : ℤ) - (m : ℤ) = ((2 * j' : ℕ) : ℤ) := by omega
            rw [hid]
            exact (ih j' (by omega)).1
        have hprev_pos : 0 < y ((2 * j + 1 : ℕ) : ℤ) := hy.pos_nat hp (2 * j + 1)
        have hsq_lt : (y ((2 * j + 1 : ℕ) : ℤ)) ^ 2 < (reducedRatEq p) ^ 2 :=
          sq_lt_sq.mpr (by
            rw [abs_of_pos hprev_pos, abs_of_pos hybar_pos]; exact hodd_prev)
        have hdiv : reducedRatEq p / (reducedRatEq p) ^ 2 <
            y (((2 * j + 1 : ℕ) : ℤ) - (m : ℤ)) / (y ((2 * j + 1 : ℕ) : ℤ)) ^ 2 :=
          (div_lt_div_iff₀ hybar_sq_pos (sq_pos_of_pos hprev_pos)).mpr
            (by nlinarith [hybar_pos, hprev_pos])
        have hstep := hy.step (2 * j + 1)
        have hidx : ((2 * (j + 1) : ℕ) : ℤ) = ((2 * j + 1 : ℕ) : ℤ) + 1 := by omega
        rw [hidx, hstep]
        linarith [mul_lt_mul_of_pos_left hdiv hp]
    have hodd_n : y ((2 * n + 1 : ℕ) : ℤ) < reducedRatEq p := by
      have hlag_le : y (((2 * n : ℕ) : ℤ) - (m : ℤ)) ≤ reducedRatEq p := by
        by_cases hle : 2 * n ≤ m
        · refine (hinit (((2 * n : ℕ) : ℤ) - (m : ℤ)) (by omega) (by omega)).1 ?_
          rw [show ((2 * n : ℕ) : ℤ) - (m : ℤ) + (m : ℤ) = ((2 * n : ℕ) : ℤ) by omega]
          exact ⟨(n : ℤ), by push_cast; ring⟩
        · obtain ⟨r, hr⟩ := hm
          let j : ℕ := n - r - 1
          have hid : ((2 * n : ℕ) : ℤ) - (m : ℤ) = ((2 * j + 1 : ℕ) : ℤ) := by omega
          rw [hid]
          exact (ih j (by omega)).2.le
      have hlag_nn : 0 ≤ y (((2 * n : ℕ) : ℤ) - (m : ℤ)) :=
        (hy.pos_of_ge hp (by omega)).le
      have hsq_le : (reducedRatEq p) ^ 2 ≤ (y ((2 * n : ℕ) : ℤ)) ^ 2 :=
        pow_le_pow_left₀ hybar_pos.le heven_n.le 2
      have hdiv₁ : y (((2 * n : ℕ) : ℤ) - (m : ℤ)) / (y ((2 * n : ℕ) : ℤ)) ^ 2 ≤
          y (((2 * n : ℕ) : ℤ) - (m : ℤ)) / (reducedRatEq p) ^ 2 :=
        div_le_div_of_nonneg_left hlag_nn hybar_sq_pos hsq_le
      have hdiv₂ : y (((2 * n : ℕ) : ℤ) - (m : ℤ)) / (reducedRatEq p) ^ 2 ≤
          reducedRatEq p / (reducedRatEq p) ^ 2 :=
        div_le_div_of_nonneg_right hlag_le hybar_sq_pos.le
      have hlt_or_eq :
          y (((2 * n : ℕ) : ℤ) - (m : ℤ)) / (y ((2 * n : ℕ) : ℤ)) ^ 2 <
            reducedRatEq p / (reducedRatEq p) ^ 2 := by
        by_cases hlag_zero : y (((2 * n : ℕ) : ℤ) - (m : ℤ)) = 0
        · rw [hlag_zero, zero_div]
          exact div_pos hybar_pos hybar_sq_pos
        · have hlag_pos : 0 < y (((2 * n : ℕ) : ℤ) - (m : ℤ)) :=
            lt_of_le_of_ne hlag_nn (Ne.symm hlag_zero)
          have hsq_lt : (reducedRatEq p) ^ 2 < (y ((2 * n : ℕ) : ℤ)) ^ 2 :=
            sq_lt_sq.mpr (by
              rw [abs_of_pos hybar_pos, abs_of_pos (hybar_pos.trans heven_n)]; exact heven_n)
          exact (div_lt_div_of_pos_left hlag_pos hybar_sq_pos hsq_lt).trans_le hdiv₂
      have hstep := hy.step (2 * n)
      rw [Nat.cast_add_one, hstep]
      linarith [mul_lt_mul_of_pos_left hlt_or_eq hp]
    exact ⟨heven_n, hodd_n⟩

/-- **Theorem 8 (positive semicycle length one)**: under the hypotheses of Theorem 8, every
positive semicycle starting at $N \ge 0$ has length $L = 1$. -/
theorem IsReducedRatDelaySol.odd_delay_posSemicycle_length_eq_one {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hm : Odd m) (hy : IsReducedRatDelaySol p m y)
    (hinit : ∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 →
      (Even (k + (m : ℤ)) → y k ≤ reducedRatEq p) ∧
      (Odd (k + (m : ℤ)) → reducedRatEq p < y k))
    {N : ℤ} {L : ℕ} (hN : 0 ≤ N) (hsemi : IsPosSemicycleOn y (reducedRatEq p) m N L) :
    L = 1 := by
  have halt := hy.odd_delay_alternating_bounds hp hm hinit
  have hN_even : Even N := by
    by_contra hodd
    have hN_odd : Odd N := Int.not_even_iff_odd.mp hodd
    obtain ⟨k, hk⟩ : ∃ k : ℕ, N = 2 * (k : ℤ) + 1 := by
      obtain ⟨k, hk⟩ := hN_odd; exact ⟨k.toNat, by omega⟩
    have hlt := (halt k).2
    have hidx : ((2 * k + 1 : ℕ) : ℤ) = N := by omega
    rw [hidx] at hlt
    have hge := hsemi.2.2.1 0 hsemi.2.1
    simp only [Nat.cast_zero, add_zero] at hge
    linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N = 2 * (k : ℤ) := by
    obtain ⟨k, hk⟩ := hN_even; exact ⟨k.toNat, by omega⟩
  have hexit : y (N + 1) < reducedRatEq p := by
    have hlt := (halt k).2
    have hidx : ((2 * k + 1 : ℕ) : ℤ) = N + 1 := by omega
    rwa [hidx] at hlt
  have hL1 : 1 ≤ L := hsemi.2.1
  by_contra hL
  have hL2 : 2 ≤ L := by omega
  have hstay := hsemi.2.2.1 1 (by omega)
  simp only [Nat.cast_one] at hstay
  linarith

/-- **Theorem 8 (negative semicycle length one)**: under the hypotheses of Theorem 8, every
negative semicycle starting at $N \ge 0$ has length $L = 1$. -/
theorem IsReducedRatDelaySol.odd_delay_negSemicycle_length_eq_one {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hm : Odd m) (hy : IsReducedRatDelaySol p m y)
    (hinit : ∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 →
      (Even (k + (m : ℤ)) → y k ≤ reducedRatEq p) ∧
      (Odd (k + (m : ℤ)) → reducedRatEq p < y k))
    {N : ℤ} {L : ℕ} (hN : 0 ≤ N) (hsemi : IsNegSemicycleOn y (reducedRatEq p) m N L) :
    L = 1 := by
  have halt := hy.odd_delay_alternating_bounds hp hm hinit
  have hN_odd : Odd N := by
    by_contra hev
    have hN_even : Even N := Int.not_odd_iff_even.mp hev
    obtain ⟨k, hk⟩ : ∃ k : ℕ, N = 2 * (k : ℤ) := by
      obtain ⟨k, hk⟩ := hN_even; exact ⟨k.toNat, by omega⟩
    have hgt := (halt k).1
    have hidx : ((2 * k : ℕ) : ℤ) = N := by omega
    rw [hidx] at hgt
    have hle := hsemi.2.2.1 0 hsemi.2.1
    simp only [Nat.cast_zero, add_zero] at hle
    linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N = 2 * (k : ℤ) + 1 := by
    obtain ⟨k, hk⟩ := hN_odd; exact ⟨k.toNat, by omega⟩
  have hexit : reducedRatEq p < y (N + 1) := by
    have hgt := (halt (k + 1)).1
    have hidx : ((2 * (k + 1) : ℕ) : ℤ) = N + 1 := by omega
    rwa [hidx] at hgt
  have hL1 : 1 ≤ L := hsemi.2.1
  by_contra hL
  have hL2 : 2 ≤ L := by omega
  have hstay := hsemi.2.2.1 1 (by omega)
  simp only [Nat.cast_one] at hstay
  linarith

/-- **Theorem 8 (oscillation)**: under the hypotheses of Theorem 8, `{y_n}` oscillates strictly
about $\bar{y}$. -/
theorem IsReducedRatDelaySol.odd_delay_oscillates_about_eq {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hm : Odd m) (hy : IsReducedRatDelaySol p m y)
    (hinit : ∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 →
      (Even (k + (m : ℤ)) → y k ≤ reducedRatEq p) ∧
      (Odd (k + (m : ℤ)) → reducedRatEq p < y k)) :
    OscillatesAbout y (reducedRatEq p) := by
  have halt := hy.odd_delay_alternating_bounds hp hm hinit
  refine ⟨Filter.frequently_atTop.mpr fun N ↦ ⟨2 * N, by omega, (halt N).1⟩,
    Filter.frequently_atTop.mpr fun N ↦ ⟨2 * N + 1, by omega, (halt N).2⟩⟩

/-- **Theorem 8 (general equation)**: for $A, B > 0$ and `Odd m`, alternating initial conditions
$x_{-m}, x_{-m+2}, \dots, x_{-1} \le \bar{x}$ and $x_{-m+1}, x_{-m+3}, \dots, x_0 > \bar{x}$ imply
strict alternation $x_{2n} > \bar{x}$, $x_{2n+1} < \bar{x}$ for all $n \in \mathbb{N}$, length-one
semicycles on $[0, \infty)$, and strict oscillation about $\bar{x}$. -/
theorem IsQuadRatDelaySol.odd_delay_alternating_and_oscillates {A B : ℝ} {m : ℕ} {x : ℤ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hm : Odd m) (hx : IsQuadRatDelaySol A B m x)
    (hinit : ∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 →
      (Even (k + (m : ℤ)) → x k ≤ quadRatEq A B) ∧
      (Odd (k + (m : ℤ)) → quadRatEq A B < x k)) :
    (∀ n : ℕ, quadRatEq A B < x ((2 * n : ℕ) : ℤ) ∧ x ((2 * n + 1 : ℕ) : ℤ) < quadRatEq A B) ∧
      (∀ {N : ℤ} {L : ℕ}, 0 ≤ N → IsPosSemicycleOn x (quadRatEq A B) m N L → L = 1) ∧
      (∀ {N : ℤ} {L : ℕ}, 0 ≤ N → IsNegSemicycleOn x (quadRatEq A B) m N L → L = 1) ∧
      OscillatesAbout x (quadRatEq A B) := by
  have hp : 0 < B / A ^ 2 := div_pos hB (pow_pos hA 2)
  have hy : IsReducedRatDelaySol (B / A ^ 2) m (fun k ↦ x k / A) :=
    (isReducedRatDelaySol_div_iff hA).mpr hx
  have hxeq := quadRatEq_eq_mul_reducedRatEq hA hB
  have hdiv_eq : quadRatEq A B / A = reducedRatEq (B / A ^ 2) := by
    rw [hxeq]; exact mul_div_cancel_left₀ _ hA.ne'
  have hinit' : ∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 →
      (Even (k + (m : ℤ)) → x k / A ≤ reducedRatEq (B / A ^ 2)) ∧
      (Odd (k + (m : ℤ)) → reducedRatEq (B / A ^ 2) < x k / A) := by
    intro k hk₁ hk₂
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · have hle := (hinit k hk₁ hk₂).1 hev
      rw [hxeq] at hle
      exact (div_le_iff₀ hA).mpr (by linarith)
    · have hlt := (hinit k hk₁ hk₂).2 hodd
      rw [hxeq] at hlt
      exact (lt_div_iff₀ hA).mpr (by linarith)
  have halt := hy.odd_delay_alternating_bounds hp hm hinit'
  refine ⟨fun n ↦ ?_, fun {N L} hN hsemi ↦ ?_, fun {N L} hN hsemi ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := halt n
    rw [hxeq]
    exact ⟨by linarith [(lt_div_iff₀ hA).mp h1], by linarith [(div_lt_iff₀ hA).mp h2]⟩
  · have hsemi' : IsPosSemicycleOn (fun k ↦ x k / A) (reducedRatEq (B / A ^ 2)) m N L := by
      rw [← hdiv_eq]
      exact (isPosSemicycleOn_div_iff hA x (quadRatEq A B) m N L).mpr hsemi
    exact hy.odd_delay_posSemicycle_length_eq_one hp hm hinit' hN hsemi'
  · have hsemi' : IsNegSemicycleOn (fun k ↦ x k / A) (reducedRatEq (B / A ^ 2)) m N L := by
      rw [← hdiv_eq]
      exact (isNegSemicycleOn_div_iff hA x (quadRatEq A B) m N L).mpr hsemi
    exact hy.odd_delay_negSemicycle_length_eq_one hp hm hinit' hN hsemi'
  · have hosc := hy.odd_delay_oscillates_about_eq hp hm hinit'
    rw [← hdiv_eq] at hosc
    exact (oscillatesAbout_div_iff hA x (quadRatEq A B)).mp hosc

end TheoremEight

end Papers.arxiv_2112_09983
