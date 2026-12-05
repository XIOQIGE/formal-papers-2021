module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Russelle Guadalupe, "On the $3$-adic
   valuation of the Narayana numbers", arXiv:2112.06187, https://arxiv.org/abs/2112.06187.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Real.SupergoldenRatio
import PaperLib.NumberTheory.Cyclotomic.LiftingExponent

/-!
# Preliminaries on the Narayana Sequence

This module formalizes Section 2 of Russelle Guadalupe's paper *On the $3$-adic valuation of the
Narayana numbers* (`arXiv:2112.06187`) under standard Lean axioms. It defines the Narayana
sequence $\{a_n\}_{n \ge 0}$ and establishes Legendre's bounds for the $p$-adic valuation of
factorials, Cardano's positive cube-root formula for the dominant characteristic root
$\alpha = \psi$ (`Real.supergoldenRatio`, the unique real root of $X^3 - X^2 - 1$, whose
irreducibility over $\mathbb{Q}$ is `Polynomial.irreducible_supergoldenPoly_rat`), the two-sided
exponential bounds $\alpha^{n - 3} \le a_n \le \alpha^{n - 1}$, and the shift-convolution
identities for $a_{m + n}$.

## Main declarations

* `Papers.arxiv_2112_06187.narayana`: the Narayana sequence $a_0 = 0$, $a_1 = a_2 = 1$,
  $a_n = a_{n - 1} + a_{n - 3}$ for $n \ge 3$, together with recurrence, positivity, monotonicity,
  and initial-value lemmas (`narayana_zero`, `narayana_one`, `narayana_two`, `narayana_add_three`,
  `narayana_three`, `narayana_four`, `narayana_five`, `narayana_six`, `narayana_seven`,
  `narayana_eight`, `narayana_rec`, `narayana_pos`, `narayana_eq_zero_iff`, `narayana_mono`,
  `narayana_strictMonoOn`).
* `Papers.arxiv_2112_06187.floor_log_div_log_eq_natLog`: agreement of
  $\lfloor \log m / \log p \rfloor$ with `Nat.log p m` for $m \ge 1$ and $p > 1$.
* `Papers.arxiv_2112_06187.padicValNat_factorial_bounds`: two-sided bounds on $\nu_p(m!)$ from
  Legendre's formula.
* `Papers.arxiv_2112_06187.supergoldenRatio_eq_rpow_radical`: Cardano's positive cube-root
  formula $\alpha = \frac{1}{3}\left(1 + \sqrt[3]{\frac{29 - 3\sqrt{93}}{2}} +
  \sqrt[3]{\frac{29 + 3\sqrt{93}}{2}}\right)$ for `Real.supergoldenRatio`.
* `Papers.arxiv_2112_06187.narayana_exp_bounds`: exponential growth bounds
  $\alpha^{n - 3} \le a_n \le \alpha^{n - 1}$ for $n \ge 1$, where $\alpha$ is
  `Real.supergoldenRatio`.
* `Papers.arxiv_2112_06187.narayana_add_eq` and
  `Papers.arxiv_2112_06187.narayana_add_eq_sub`: shift-convolution identities for $a_{m + n}$
  when $m \ge 3$.

## Source correspondence

* Abstract & Section 1 (recurrence definition): `narayana`, `narayana_rec`.
* : `padicValNat_factorial_bounds` (via `floor_log_div_log_eq_natLog`).
* : `narayana_exp_bounds`, `supergoldenRatio_eq_rpow_radical` (with dominant
  root `Real.supergoldenRatio`, root properties `Real.one_lt_supergoldenRatio`,
  `Real.supergoldenRatio_cube`, `Real.pow_three_eq_sq_add_one_iff`, and rational irreducibility
  `Polynomial.irreducible_supergoldenPoly_rat` for `Polynomial.supergoldenPoly`).
* : `narayana_add_eq`, `narayana_add_eq_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_06187

/-! ### 1. The Narayana sequence -/

/-- The Narayana sequence $\{a_n\}_{n \ge 0}$ defined by $a_0 = 0$, $a_1 = a_2 = 1$, and
$a_{n + 3} = a_{n + 2} + a_n$ for all $n \ge 0$. -/
@[expose] def narayana : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => narayana (n + 2) + narayana n

@[simp, grind =]
theorem narayana_zero : narayana 0 = 0 := by
  rfl

@[simp, grind =]
theorem narayana_one : narayana 1 = 1 := by
  rfl

@[simp, grind =]
theorem narayana_two : narayana 2 = 1 := by
  rfl

@[simp, grind =]
theorem narayana_add_three (n : ℕ) : narayana (n + 3) = narayana (n + 2) + narayana n := by
  rfl

/-- Evaluation $a_3 = 1$. -/
theorem narayana_three : narayana 3 = 1 := by
  rfl

/-- Evaluation $a_4 = 2$. -/
theorem narayana_four : narayana 4 = 2 := by
  rfl

/-- Evaluation $a_5 = 3$. -/
theorem narayana_five : narayana 5 = 3 := by
  rfl

/-- Evaluation $a_6 = 4$. -/
theorem narayana_six : narayana 6 = 4 := by
  rfl

/-- Evaluation $a_7 = 6$. -/
theorem narayana_seven : narayana 7 = 6 := by
  rfl

/-- Evaluation $a_8 = 9$. -/
theorem narayana_eight : narayana 8 = 9 := by
  rfl

/-- For every integer $n \ge 3$, the Narayana sequence satisfies
$a_n = a_{n - 1} + a_{n - 3}$. -/
theorem narayana_rec {n : ℕ} (hn : 3 ≤ n) :
    narayana n = narayana (n - 1) + narayana (n - 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

private lemma narayana_succ_pos : ∀ k : ℕ, 0 < narayana (k + 1)
  | 0 => Nat.zero_lt_one
  | 1 => Nat.zero_lt_one
  | k + 2 => by
    rw [narayana_add_three]
    exact Nat.add_pos_left (narayana_succ_pos (k + 1)) (narayana k)

/-- Every Narayana number $a_n$ with $n \ge 1$ is strictly positive. -/
theorem narayana_pos {n : ℕ} (hn : 1 ≤ n) : 0 < narayana n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact narayana_succ_pos k

/-- A Narayana number $a_n$ vanishes if and only if $n = 0$. -/
theorem narayana_eq_zero_iff {n : ℕ} : narayana n = 0 ↔ n = 0 := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · exact absurd h (narayana_pos hn).ne'
  · rintro rfl
    rfl

private lemma narayana_le_succ : ∀ k : ℕ, narayana k ≤ narayana (k + 1)
  | 0 => Nat.zero_le 1
  | 1 => le_rfl
  | 2 => le_rfl
  | k + 3 => by
    rw [show k + 3 + 1 = (k + 1) + 3 by ring, narayana_add_three]
    exact Nat.le_add_right (narayana (k + 3)) (narayana (k + 1))

/-- The Narayana sequence is weakly increasing on $\mathbb{N}$. -/
theorem narayana_mono {m n : ℕ} (hmn : m ≤ n) : narayana m ≤ narayana n := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (narayana_le_succ _)

private lemma narayana_lt_succ {k : ℕ} (hk : 3 ≤ k) : narayana k < narayana (k + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show j + 3 + 1 = (j + 1) + 3 by ring, narayana_add_three]
  exact Nat.lt_add_of_pos_right (narayana_pos (Nat.le_add_left 1 j))

/-- The Narayana sequence is strictly increasing for indices $m \ge 3$. -/
theorem narayana_strictMonoOn {m n : ℕ} (hm : 3 ≤ m) (hmn : m < n) :
    narayana m < narayana n :=
  (narayana_lt_succ hm).trans_le (narayana_mono hmn)

/-! ### 2. Legendre's bounds for the $p$-adic valuation of factorials -/

/-- For integers $m \ge 1$ and $p > 1$, the integer floor $\lfloor \frac{\log m}{\log p} \rfloor$
coincides with the base-$p$ natural logarithm `Nat.log p m`. -/
theorem floor_log_div_log_eq_natLog {m p : ℕ} (hm : 1 ≤ m) (hp : 1 < p) :
    ⌊Real.log (m : ℝ) / Real.log (p : ℝ)⌋ = (Nat.log p m : ℤ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  rw [Int.floor_eq_iff, Int.cast_natCast]
  constructor
  · rw [le_div_iff₀ hlogp, ← Real.log_pow]
    exact Real.log_le_log (pow_pos hp_pos _) (by exact_mod_cast Nat.pow_log_le_self p hm_ne)
  · rw [div_lt_iff₀ hlogp, ← Nat.cast_add_one, ← Real.log_pow]
    exact Real.log_lt_log hm_pos (by exact_mod_cast Nat.lt_pow_succ_log_self hp m)

private lemma list_sum_le_length_mul {l : List ℕ} {k : ℕ} (h : ∀ d ∈ l, d ≤ k) :
    l.sum ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.sum_cons, List.length_cons, Nat.add_comm tl.length 1, add_mul, one_mul]
    exact add_le_add (h a List.mem_cons_self) (ih fun d hd ↦ h d (List.mem_cons_of_mem a hd))

/-- For every integer $m \ge 1$ and prime $p$, the $p$-adic valuation of $m!$ satisfies
$\frac{m}{p - 1} - \lfloor \frac{\log m}{\log p} \rfloor - 1 \le \nu_p(m!) \le
\frac{m - 1}{p - 1}$. -/
theorem padicValNat_factorial_bounds {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime) :
    (m : ℝ) / ((p : ℝ) - 1) - (⌊Real.log (m : ℝ) / Real.log (p : ℝ)⌋ : ℝ) - 1 ≤
        (padicValNat p m.factorial : ℝ) ∧
      (padicValNat p m.factorial : ℝ) ≤ ((m : ℝ) - 1) / ((p : ℝ) - 1) := by
  have hp1 : 1 < p := hp.one_lt
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hp1)
  rw [floor_log_div_log_eq_natLog hm hp1, Int.cast_natCast]
  constructor
  · have hdig_le : (p.digits m).sum ≤ (Nat.log p m + 1) * (p - 1) := by
      calc
        (p.digits m).sum ≤ (p.digits m).length * (p - 1) :=
          list_sum_le_length_mul fun d hd ↦ Nat.le_sub_one_of_lt (Nat.digits_lt_base hp1 hd)
        _ = (Nat.log p m + 1) * (p - 1) := by rw [Nat.length_digits p m hp1 hm0]
    have hmul_eq : (p - 1) * padicValNat p m.factorial + (p.digits m).sum = m :=
      Nat.sub_one_mul_padicValNat_factorial_add_sum_digits hp m
    have hm_le : m ≤ (p - 1) * padicValNat p m.factorial + (Nat.log p m + 1) * (p - 1) :=
      calc
        m = (p - 1) * padicValNat p m.factorial + (p.digits m).sum := hmul_eq.symm
        _ ≤ (p - 1) * padicValNat p m.factorial + (Nat.log p m + 1) * (p - 1) :=
          Nat.add_le_add_left hdig_le _
    have hm_le_real :
        (m : ℝ) ≤
          ((p : ℝ) - 1) * (padicValNat p m.factorial : ℝ) +
            ((Nat.log p m : ℝ) + 1) * ((p : ℝ) - 1) := by
      have hcast :
          (m : ℝ) ≤
            (((p - 1) * padicValNat p m.factorial + (Nat.log p m + 1) * (p - 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hm_le
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp1.le] using hcast
    have hdiv :
        (m : ℝ) / ((p : ℝ) - 1) ≤ (padicValNat p m.factorial : ℝ) + (Nat.log p m : ℝ) + 1 := by
      rw [div_le_iff₀ hp_sub_pos]
      linarith
    linarith
  · have hlt : (p - 1) * padicValNat p m.factorial + 1 ≤ m :=
      Nat.sub_one_mul_padicValNat_factorial_lt hp hm
    have hlt_real : ((p : ℝ) - 1) * (padicValNat p m.factorial : ℝ) + 1 ≤ (m : ℝ) := by
      have hcast : ((((p - 1) * padicValNat p m.factorial + 1 : ℕ)) : ℝ) ≤ (m : ℝ) :=
        Nat.cast_le.mpr hlt
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp1.le] using hcast
    rw [le_div_iff₀ hp_sub_pos]
    linarith

/-! ### 3. Dominant characteristic root and exponential bounds -/

/-- Cardano's positive cube-root formula for the dominant characteristic root
`Real.supergoldenRatio` of the Narayana sequence:
$\alpha = \frac{1}{3}\left(1 + \sqrt[3]{\frac{29 - 3\sqrt{93}}{2}} +
\sqrt[3]{\frac{29 + 3\sqrt{93}}{2}}\right)$. -/
theorem supergoldenRatio_eq_rpow_radical :
    Real.supergoldenRatio =
      (1 + ((29 - 3 * Real.sqrt 93) / 2) ^ ((1 : ℝ) / 3) +
        ((29 + 3 * Real.sqrt 93) / 2) ^ ((1 : ℝ) / 3)) / 3 := by
  have hsq : Real.sqrt 93 ^ 2 = 93 := Real.sq_sqrt (by norm_num)
  have hnonneg_sub : 0 ≤ (29 - 3 * Real.sqrt 93) / 2 := by nlinarith [Real.sqrt_nonneg 93]
  have hnonneg_add : 0 ≤ (29 + 3 * Real.sqrt 93) / 2 := by linarith [Real.sqrt_nonneg 93]
  rw [Real.supergoldenRatio_eq_radical, Real.signedCbrt_of_nonneg hnonneg_add,
    Real.signedCbrt_of_nonneg hnonneg_sub]
  ring

private lemma supergoldenRatio_zpow_step (j : ℤ) :
    Real.supergoldenRatio ^ (j + 2) + Real.supergoldenRatio ^ j =
      Real.supergoldenRatio ^ (j + 3) := by
  have hne : Real.supergoldenRatio ≠ 0 := Real.supergoldenRatio_ne_zero
  calc
    Real.supergoldenRatio ^ (j + 2) + Real.supergoldenRatio ^ j =
        Real.supergoldenRatio ^ j * Real.supergoldenRatio ^ (2 : ℤ) +
          Real.supergoldenRatio ^ j * 1 := by
      rw [zpow_add₀ hne, mul_one]
    _ = Real.supergoldenRatio ^ j * (Real.supergoldenRatio ^ 2 + 1) := by
      rw [zpow_ofNat]
      ring
    _ = Real.supergoldenRatio ^ j * Real.supergoldenRatio ^ (3 : ℤ) := by
      rw [← Real.supergoldenRatio_cube, zpow_ofNat]
    _ = Real.supergoldenRatio ^ (j + 3) := (zpow_add₀ hne j 3).symm

private lemma narayana_exp_bounds_succ :
    ∀ k : ℕ,
      Real.supergoldenRatio ^ (((k + 1 : ℕ) : ℤ) - 3) ≤ (narayana (k + 1) : ℝ) ∧
        (narayana (k + 1) : ℝ) ≤ Real.supergoldenRatio ^ (((k + 1 : ℕ) : ℤ) - 1) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hα1 : (1 : ℝ) ≤ Real.supergoldenRatio := Real.one_lt_supergoldenRatio.le
    rcases k with _ | _ | _ | j
    · simp only [zero_add, Nat.cast_one, narayana_one, sub_self, zpow_zero, le_refl, and_true]
      simpa using zpow_le_zpow_right₀ hα1 (by decide : (-2 : ℤ) ≤ 0)
    · simp only [Nat.reduceAdd, Nat.cast_ofNat, narayana_two]
      constructor
      · simpa using zpow_le_zpow_right₀ hα1 (by decide : (-1 : ℤ) ≤ 0)
      · simpa using zpow_le_zpow_right₀ hα1 (by decide : (0 : ℤ) ≤ 1)
    · simp only [Nat.reduceAdd, Nat.cast_ofNat, narayana_three]
      constructor
      · simp
      · simpa using zpow_le_zpow_right₀ hα1 (by decide : (0 : ℤ) ≤ 2)
    · have ih_prev := ih (j + 2) (by omega)
      have ih_prev3 := ih j (by omega)
      change
        Real.supergoldenRatio ^ (((j + 3 + 1 : ℕ) : ℤ) - 3) ≤ (narayana (j + 3 + 1) : ℝ) ∧
          (narayana (j + 3 + 1) : ℝ) ≤ Real.supergoldenRatio ^ (((j + 3 + 1 : ℕ) : ℤ) - 1)
      have hrec : narayana (j + 3 + 1) = narayana (j + 2 + 1) + narayana (j + 1) :=
        narayana_add_three (j + 1)
      rw [hrec, Nat.cast_add (R := ℝ)]
      constructor
      · have hstep := supergoldenRatio_zpow_step ((j : ℤ) - 2)
        have he1 : (j : ℤ) - 2 + 2 = ((j + 2 + 1 : ℕ) : ℤ) - 3 := by push_cast; ring
        have he2 : (j : ℤ) - 2 = ((j + 1 : ℕ) : ℤ) - 3 := by push_cast; ring
        have he3 : (j : ℤ) - 2 + 3 = ((j + 3 + 1 : ℕ) : ℤ) - 3 := by push_cast; ring
        rw [he3, he1, he2] at hstep
        linarith [ih_prev.1, ih_prev3.1]
      · have hstep := supergoldenRatio_zpow_step (j : ℤ)
        have he1 : (j : ℤ) + 2 = ((j + 2 + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
        have he2 : (j : ℤ) = ((j + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
        have he3 : (j : ℤ) + 3 = ((j + 3 + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
        rw [he3, he1, he2] at hstep
        linarith [ih_prev.2, ih_prev3.2]

/-- For every integer $n \ge 1$, the Narayana number $a_n$ satisfies
$\alpha^{n - 3} \le a_n \le \alpha^{n - 1}$, where $\alpha$ is `Real.supergoldenRatio`. -/
theorem narayana_exp_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.supergoldenRatio ^ ((n : ℤ) - 3) ≤ (narayana n : ℝ) ∧
      (narayana n : ℝ) ≤ Real.supergoldenRatio ^ ((n : ℤ) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact narayana_exp_bounds_succ k

/-! ### 4. Shift-convolution identities -/

private lemma narayana_add_three_add (k : ℕ) :
    ∀ n : ℕ,
      narayana (k + 3 + n) =
        narayana (k + 2) * narayana (n + 2) +
          narayana k * narayana (n + 1) +
          narayana (k + 1) * narayana n := by
  induction k with
  | zero =>
    intro n
    rw [show 0 + 3 + n = n + 3 by ring]
    simp [narayana_two]
  | succ k ih =>
    intro n
    calc
      narayana (k + 1 + 3 + n) = narayana (k + 3 + (n + 1)) := by
        congr 1
        ring
      _ = narayana (k + 2) * narayana (n + 3) +
            narayana k * narayana (n + 2) +
            narayana (k + 1) * narayana (n + 1) := ih (n + 1)
      _ = (narayana (k + 2) + narayana k) * narayana (n + 2) +
            narayana (k + 1) * narayana (n + 1) +
            narayana (k + 2) * narayana n := by
        rw [narayana_add_three]
        ring
      _ = narayana (k + 1 + 2) * narayana (n + 2) +
            narayana (k + 1) * narayana (n + 1) +
            narayana (k + 1 + 1) * narayana n := by
        rw [show k + 1 + 2 = k + 3 by ring, narayana_add_three]

/-- For all integers $m \ge 3$ and $n \ge 0$, the Narayana sequence satisfies
$a_{m + n} = a_{m - 1} a_{n + 2} + a_{m - 3} a_{n + 1} + a_{m - 2} a_n$. -/
theorem narayana_add_eq {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    narayana (m + n) =
      narayana (m - 1) * narayana (n + 2) +
        narayana (m - 3) * narayana (n + 1) +
        narayana (m - 2) * narayana n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact narayana_add_three_add k n

/-- Over $\mathbb{Z}$, for all integers $m \ge 3$ and $n \ge 0$, the Narayana sequence satisfies
$a_{m + n} = a_{m - 1} a_{n + 2} + (a_m - a_{m - 1}) a_{n + 1} + a_{m - 2} a_n$. -/
theorem narayana_add_eq_sub {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    (narayana (m + n) : ℤ) =
      (narayana (m - 1) : ℤ) * narayana (n + 2) +
        ((narayana m : ℤ) - narayana (m - 1)) * narayana (n + 1) +
        (narayana (m - 2) : ℤ) * narayana n := by
  have hadd :
      (narayana (m + n) : ℤ) =
        (narayana (m - 1) : ℤ) * narayana (n + 2) +
          (narayana (m - 3) : ℤ) * narayana (n + 1) +
          (narayana (m - 2) : ℤ) * narayana n := by
    exact_mod_cast narayana_add_eq hm n
  have hrec : (narayana m : ℤ) = (narayana (m - 1) : ℤ) + narayana (m - 3) := by
    exact_mod_cast narayana_rec hm
  rw [hadd, hrec]
  ring

end Papers.arxiv_2112_06187
