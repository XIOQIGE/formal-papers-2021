module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Girstmair, "On the equality of
   Dedekind sums", arXiv:2102.06374v2, https://arxiv.org/abs/2102.06374. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GaussSum.RademacherCocycle
public import Mathlib.Basic.Real.Basic

/-!
# Definitions and Core API for Girstmair, "On the equality of Dedekind sums"

This module formalizes the basic objects and bridge lemmas for Kurt Girstmair's *On the equality
of Dedekind sums* (`arXiv:2102.06374`), under standard Lean axioms:

- `sawtooth`: the sawtooth function $((x))$ and its identification with
  `Real.periodicBernoulli 1`.
- `dedekindSum`: the classical real-valued Dedekind sum $s(c, b)$ over $1 \le k \le b$ and its
  bridge to the rational `GaussSum.dedekindSum`.
- `normalizedDedekindSum`: the normalized Dedekind sum $S(c, b) = 12\,s(c, b)$, its basic
  symmetries, Dieter's three-term relation (`twelve_mul_dedekindSum_three_term_real`), and
  Girstmair's integrality difference criterion (`normalizedDedekindSum_sub_mem_int_iff`).
- `IsSuitablePair`: suitable pairs $\{c, d\}$ for modulus $b$, with projections, symmetry,
  modulus lower bound $1 < b$, and modular-inverse characterization.
- `equalValueCount`: the equal-value count $N(c, b)$ and the square-free upper bound
  $N(c, b) \le 2^{\omega(b)}$.
- `dedekindRec`: a computable rational evaluator via Dedekind reciprocity, together with the
  explicit intended-domain witness `IsSuitablePair 77 16 60` and $S(16, 77) = 300 / 77$.

## Source correspondence

- `main.tex` (Section 1):
  - Sawtooth function $((x))$: `sawtooth`, `sawtooth_eq_periodicBernoulli`.
  - Classical Dedekind sum $s(c, b)$: `dedekindSum`, `dedekindSum_eq_gaussSum`.
  - Normalized Dedekind sum $S(c, b) = 12\,s(c, b)$: `normalizedDedekindSum`,
    `normalizedDedekindSum_sub_mem_int_iff`, `twelve_mul_dedekindSum_three_term_real`.
  - Suitable set $\{c, d\}$ for modulus $b$: `IsSuitablePair`, `isSuitablePair_iff_exists_inv`.
  - Equal-value count $N(c, b)$: `equalValueCount`, `equalValueCount_le_two_pow`.
  - Opening example $(b, c, d) = (77, 16, 60)$: `dedekindRec`, `isSuitablePair_77_16_60`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06374

open Finset

/-! ### 1. The sawtooth function `((x))` -/

section Sawtooth

/-- The classical sawtooth function $((x))$, equal to $0$ when $x \in \mathbb{Z}$ and
$x - \lfloor x \rfloor - 1/2$ otherwise. -/
noncomputable def sawtooth (x : ℝ) : ℝ :=
  if Int.fract x = 0 then 0 else x - (⌊x⌋ : ℝ) - 1 / 2

/-- Definitional unfolding of `sawtooth`. -/
theorem sawtooth_def (x : ℝ) :
    sawtooth x = if Int.fract x = 0 then 0 else x - (⌊x⌋ : ℝ) - 1 / 2 := rfl

/-- The sawtooth function vanishes at every integer. -/
theorem sawtooth_of_int {x : ℝ} {z : ℤ} (hx : x = (z : ℝ)) : sawtooth x = 0 := by
  subst hx
  simp [sawtooth_def]

/-- Away from $\mathbb{Z}$, the sawtooth function equals $x - \lfloor x \rfloor - 1/2$. -/
theorem sawtooth_of_not_int {x : ℝ} (hx : ∀ z : ℤ, x ≠ (z : ℝ)) :
    sawtooth x = x - (⌊x⌋ : ℝ) - 1 / 2 := by
  have hne : Int.fract x ≠ 0 := by
    intro h0
    have hfl : x = (⌊x⌋ : ℝ) := by linarith [Int.floor_add_fract x]
    exact hx ⌊x⌋ hfl
  rw [sawtooth_def, ite_eq_right hne]

/-- Identification of `sawtooth` with the midpoint-regularized first periodic Bernoulli function
`Real.periodicBernoulli 1`. -/
theorem sawtooth_eq_periodicBernoulli (x : ℝ) : sawtooth x = Real.periodicBernoulli 1 x := by
  rw [sawtooth_def, Real.periodicBernoulli_one]
  split_ifs with h
  · rfl
  · linarith [Int.floor_add_fract x]

/-- Vanishing of `sawtooth` at $0$. -/
@[simp, grind =]
theorem sawtooth_zero : sawtooth 0 = 0 :=
  sawtooth_of_int (z := 0) (by simp)

/-- Vanishing of `sawtooth` at any integer cast. -/
@[simp, grind =]
theorem sawtooth_intCast (z : ℤ) : sawtooth (z : ℝ) = 0 :=
  sawtooth_of_int rfl

/-- Vanishing of `sawtooth` at $1$. -/
@[simp, grind =]
theorem sawtooth_one : sawtooth 1 = 0 :=
  sawtooth_of_int (z := 1) (by simp)

/-- Integer translation invariance: $((x + z)) = ((x))$ for $z \in \mathbb{Z}$. -/
@[simp]
theorem sawtooth_add_intCast (x : ℝ) (z : ℤ) : sawtooth (x + (z : ℝ)) = sawtooth x := by
  rw [sawtooth_eq_periodicBernoulli, sawtooth_eq_periodicBernoulli,
    Real.periodicBernoulli_add_intCast]

/-- Oddness of the sawtooth function: $((-x)) = -((x))$. -/
@[simp, grind =]
theorem sawtooth_neg (x : ℝ) : sawtooth (-x) = -sawtooth x := by
  rw [sawtooth_eq_periodicBernoulli, sawtooth_eq_periodicBernoulli, Real.periodicBernoulli_neg]
  simp

end Sawtooth

/-! ### 2. Classical Dedekind sum `s(c, b)` and bridge to `GaussSum.dedekindSum` -/

section DedekindSum

/-- The classical real-valued Dedekind sum
$s(c, b) := \sum_{k=1}^{b} ((k / b))\,((c k / b))$ for $c \in \mathbb{Z}$ and $b \in \mathbb{N}$. -/
noncomputable def dedekindSum (c : ℤ) (b : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 b, sawtooth ((k : ℝ) / (b : ℝ)) * sawtooth (((c : ℝ) * (k : ℝ)) / (b : ℝ))

/-- Definitional unfolding of `dedekindSum`. -/
theorem dedekindSum_def (c : ℤ) (b : ℕ) :
    dedekindSum c b =
      ∑ k ∈ Icc 1 b, sawtooth ((k : ℝ) / (b : ℝ)) * sawtooth (((c : ℝ) * (k : ℝ)) / (b : ℝ)) :=
  rfl

/-- Bridge identifying the paper's `dedekindSum c b` with the cast of `GaussSum.dedekindSum`
from `PaperLib`. -/
theorem dedekindSum_eq_gaussSum (c : ℤ) (b : ℕ) :
    dedekindSum c b = (GaussSum.dedekindSum c (b : ℤ) : ℝ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [dedekindSum_def]
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hIcc : Icc 1 b = insert b (Ico 1 b) := by
    ext k
    simp only [mem_Icc, mem_insert, mem_Ico]
    omega
  have hrange : range b = insert 0 (Ico 1 b) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  have hb_nmem : b ∉ Ico 1 b := by simp
  have h0_nmem : 0 ∉ Ico 1 b := by simp
  rw [dedekindSum_def, hIcc, sum_insert hb_nmem,
    GaussSum.dedekindSum_def, Int.natAbs_natCast, hrange, sum_insert h0_nmem, Rat.cast_add]
  have htop : sawtooth ((b : ℝ) / (b : ℝ)) * sawtooth (((c : ℝ) * (b : ℝ)) / (b : ℝ)) = 0 := by
    rw [div_self hbR, sawtooth_one, zero_mul]
  have hbot : ((Rat.periodicBernoulli 1 ((0 : ℕ) / (b : ℚ)) *
      Rat.periodicBernoulli 1 ((c : ℚ) * ((0 : ℕ) : ℚ) / (b : ℚ)) : ℚ) : ℝ) = 0 := by
    simp [Rat.periodicBernoulli_one_of_fract_eq_zero]
  rw [htop, zero_add, hbot, zero_add, Rat.cast_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Rat.cast_mul, Real.periodicBernoulli_ratCast, Real.periodicBernoulli_ratCast,
    ← sawtooth_eq_periodicBernoulli, ← sawtooth_eq_periodicBernoulli]
  push_cast
  rfl

/-- At modulus $b = 0$, `dedekindSum c 0 = 0`. -/
@[simp, grind =]
theorem dedekindSum_zero_right (c : ℤ) : dedekindSum c 0 = 0 := by
  simp [dedekindSum_eq_gaussSum]

/-- At modulus $b = 1$, `dedekindSum c 1 = 0`. -/
@[simp, grind =]
theorem dedekindSum_one_right (c : ℤ) : dedekindSum c 1 = 0 := by
  simp [dedekindSum_eq_gaussSum]

/-- At numerator $c = 0$, `dedekindSum 0 b = 0`. -/
@[simp, grind =]
theorem dedekindSum_zero_left (b : ℕ) : dedekindSum 0 b = 0 := by
  simp [dedekindSum_eq_gaussSum]

/-- Oddness in the numerator: $s(-c, b) = -s(c, b)$. -/
@[simp, grind =]
theorem dedekindSum_neg_left (c : ℤ) (b : ℕ) : dedekindSum (-c) b = -dedekindSum c b := by
  simp [dedekindSum_eq_gaussSum]

/-- Periodicity in the numerator modulo $b$: $s(c + q b, b) = s(c, b)$. -/
@[simp, grind =]
theorem dedekindSum_add_mul (c q : ℤ) (b : ℕ) :
    dedekindSum (c + q * (b : ℤ)) b = dedekindSum c b := by
  simp [dedekindSum_eq_gaussSum]

/-- Self-modulus vanishing: $s(b, b) = 0$. -/
@[simp, grind =]
theorem dedekindSum_self (b : ℕ) : dedekindSum (b : ℤ) b = 0 := by
  simp [dedekindSum_eq_gaussSum]

/-- Congruence invariance of `dedekindSum`:
$c_1 \equiv c_2 \pmod b \implies s(c_1, b) = s(c_2, b)$. -/
theorem dedekindSum_congr {c₁ c₂ : ℤ} {b : ℕ} (h : c₁ ≡ c₂ [ZMOD (b : ℤ)]) :
    dedekindSum c₁ b = dedekindSum c₂ b := by
  rw [dedekindSum_eq_gaussSum, dedekindSum_eq_gaussSum, GaussSum.dedekindSum_congr h]

/-- Modular-inverse symmetry: if $c d \equiv 1 \pmod b$, then $s(c, b) = s(d, b)$. -/
theorem dedekindSum_eq_of_mul_modEq_one {b : ℕ} {c d : ℤ} (hcd : c * d ≡ 1 [ZMOD (b : ℤ)]) :
    dedekindSum c b = dedekindSum d b := by
  rw [dedekindSum_eq_gaussSum, dedekindSum_eq_gaussSum,
    GaussSum.dedekindSum_eq_of_mul_modEq_one hcd]

/-- Rademacher's vanishing lemma: if $c^2 \equiv -1 \pmod b$, then $s(c, b) = 0$. -/
theorem dedekindSum_eq_zero_of_sq_modEq_neg_one {b : ℕ} {c : ℤ}
    (hc : c ^ 2 ≡ -1 [ZMOD (b : ℤ)]) :
    dedekindSum c b = 0 := by
  rw [dedekindSum_eq_gaussSum, GaussSum.dedekindSum_eq_zero_of_sq_modEq_neg_one hc, Rat.cast_zero]

end DedekindSum

/-! ### 3. Normalized Dedekind sum `S(c, b) = 12 s(c, b)` -/

section NormalizedDedekindSum

/-- The normalized Dedekind sum $S(c, b) := 12\,s(c, b) \in \mathbb{R}$. -/
noncomputable def normalizedDedekindSum (c : ℤ) (b : ℕ) : ℝ :=
  12 * dedekindSum c b

/-- Definitional unfolding of `normalizedDedekindSum`. -/
theorem normalizedDedekindSum_def (c : ℤ) (b : ℕ) :
    normalizedDedekindSum c b = 12 * dedekindSum c b := rfl

/-- Bridge expressing `normalizedDedekindSum c b` in terms of `GaussSum.dedekindSum`. -/
theorem normalizedDedekindSum_eq_gaussSum (c : ℤ) (b : ℕ) :
    normalizedDedekindSum c b = 12 * (GaussSum.dedekindSum c (b : ℤ) : ℝ) := by
  rw [normalizedDedekindSum_def, dedekindSum_eq_gaussSum]

/-- At modulus $b = 0$, `normalizedDedekindSum c 0 = 0`. -/
@[simp, grind =]
theorem normalizedDedekindSum_zero_right (c : ℤ) : normalizedDedekindSum c 0 = 0 := by
  simp [normalizedDedekindSum_def]

/-- At modulus $b = 1$, `normalizedDedekindSum c 1 = 0`. -/
@[simp, grind =]
theorem normalizedDedekindSum_one_right (c : ℤ) : normalizedDedekindSum c 1 = 0 := by
  simp [normalizedDedekindSum_def]

/-- At numerator $c = 0$, `normalizedDedekindSum 0 b = 0`. -/
@[simp, grind =]
theorem normalizedDedekindSum_zero_left (b : ℕ) : normalizedDedekindSum 0 b = 0 := by
  simp [normalizedDedekindSum_def]

/-- Oddness in the numerator: $S(-c, b) = -S(c, b)$. -/
@[simp, grind =]
theorem normalizedDedekindSum_neg_left (c : ℤ) (b : ℕ) :
    normalizedDedekindSum (-c) b = -normalizedDedekindSum c b := by
  simp [normalizedDedekindSum_def]

/-- Periodicity in the numerator modulo $b$: $S(c + q b, b) = S(c, b)$. -/
@[simp, grind =]
theorem normalizedDedekindSum_add_mul (c q : ℤ) (b : ℕ) :
    normalizedDedekindSum (c + q * (b : ℤ)) b = normalizedDedekindSum c b := by
  simp [normalizedDedekindSum_def]

/-- Self-modulus vanishing: $S(b, b) = 0$. -/
@[simp, grind =]
theorem normalizedDedekindSum_self (b : ℕ) : normalizedDedekindSum (b : ℤ) b = 0 := by
  simp [normalizedDedekindSum_def]

/-- Congruence invariance of `normalizedDedekindSum`:
$c_1 \equiv c_2 \pmod b \implies S(c_1, b) = S(c_2, b)$. -/
theorem normalizedDedekindSum_congr {c₁ c₂ : ℤ} {b : ℕ} (h : c₁ ≡ c₂ [ZMOD (b : ℤ)]) :
    normalizedDedekindSum c₁ b = normalizedDedekindSum c₂ b := by
  rw [normalizedDedekindSum_def, normalizedDedekindSum_def, dedekindSum_congr h]

/-- Modular-inverse symmetry: if $c d \equiv 1 \pmod b$, then $S(c, b) = S(d, b)$. -/
theorem normalizedDedekindSum_eq_of_mul_modEq_one {b : ℕ} {c d : ℤ}
    (hcd : c * d ≡ 1 [ZMOD (b : ℤ)]) :
    normalizedDedekindSum c b = normalizedDedekindSum d b := by
  rw [normalizedDedekindSum_def, normalizedDedekindSum_def, dedekindSum_eq_of_mul_modEq_one hcd]

/-- Rademacher's vanishing lemma: if $c^2 \equiv -1 \pmod b$, then $S(c, b) = 0$. -/
theorem normalizedDedekindSum_eq_zero_of_sq_modEq_neg_one {b : ℕ} {c : ℤ}
    (hc : c ^ 2 ≡ -1 [ZMOD (b : ℤ)]) :
    normalizedDedekindSum c b = 0 := by
  rw [normalizedDedekindSum_def, dedekindSum_eq_zero_of_sq_modEq_neg_one hc, mul_zero]

/-- **Dieter's three-term relation** in `ℝ` for `normalizedDedekindSum`: let $B, D > 0$,
$\gcd(A, B) = 1$, $-C j + D k = 1$, and $Q = A D - B C > 0$. With $R = A j - B k$,
$S(A, B) = S(C, D) + S(R, Q) + \frac{B^2 + D^2 + Q^2}{B D Q} - 3$. -/
theorem twelve_mul_dedekindSum_three_term_real {B D : ℕ} (hB : 0 < B) (hD : 0 < D)
    {A C j k : ℤ} (hAB : IsCoprime A (B : ℤ)) (hjk : -C * j + (D : ℤ) * k = 1)
    (hQ : 0 < A * (D : ℤ) - (B : ℤ) * C) :
    normalizedDedekindSum A B =
      normalizedDedekindSum C D +
        normalizedDedekindSum (A * j - (B : ℤ) * k) (A * (D : ℤ) - (B : ℤ) * C).natAbs +
        ((B : ℝ) ^ 2 + (D : ℝ) ^ 2 + ((A * (D : ℤ) - (B : ℤ) * C : ℤ) : ℝ) ^ 2) /
          ((B : ℝ) * (D : ℝ) * ((A * (D : ℤ) - (B : ℤ) * C : ℤ) : ℝ)) - 3 := by
  have hQ_eq : (((A * (D : ℤ) - (B : ℤ) * C).natAbs : ℕ) : ℤ) = A * (D : ℤ) - (B : ℤ) * C :=
    Int.natAbs_of_nonneg hQ.le
  have hQ_rat := congrArg (Rat.cast : ℚ → ℝ)
    (GaussSum.twelve_mul_dedekindSum_three_term hB hD hAB hjk hQ)
  push_cast at hQ_rat
  rw [normalizedDedekindSum_eq_gaussSum, normalizedDedekindSum_eq_gaussSum,
    normalizedDedekindSum_eq_gaussSum, hQ_eq]
  push_cast
  exact hQ_rat

/-- **Dieter's three-term relation** in `ℝ` with an explicit natural-number modulus
$Q = A D - B C > 0$. -/
theorem normalizedDedekindSum_three_term {B D Q : ℕ} (hB : 0 < B) (hD : 0 < D) (hQ : 0 < Q)
    {A C j k : ℤ} (hAB : IsCoprime A (B : ℤ)) (hjk : -C * j + (D : ℤ) * k = 1)
    (hQ_eq : (Q : ℤ) = A * (D : ℤ) - (B : ℤ) * C) :
    normalizedDedekindSum A B =
      normalizedDedekindSum C D +
        normalizedDedekindSum (A * j - (B : ℤ) * k) Q +
        ((B : ℝ) ^ 2 + (D : ℝ) ^ 2 + (Q : ℝ) ^ 2) / ((B : ℝ) * (D : ℝ) * (Q : ℝ)) - 3 := by
  have hQ_pos : 0 < A * (D : ℤ) - (B : ℤ) * C := by omega
  have h3 := twelve_mul_dedekindSum_three_term_real hB hD hAB hjk hQ_pos
  have hnat : (A * (D : ℤ) - (B : ℤ) * C).natAbs = Q := by
    rw [← hQ_eq, Int.natAbs_natCast]
  have hcast : ((A * (D : ℤ) - (B : ℤ) * C : ℤ) : ℝ) = (Q : ℝ) := by
    rw [← hQ_eq]; push_cast; rfl
  rwa [hnat, hcast] at h3

/-- **Jabuka–Robins–Wang / Girstmair integrality criterion** in `ℝ`: for $b > 0$ and integers
$c, d$ coprime to $b$, $S(c, b) - S(d, b) \in \mathbb{Z}$ if and only if
$b \mid (c - d)(c d - 1)$. -/
theorem normalizedDedekindSum_sub_mem_int_iff {b : ℕ} (hb : 0 < b) {c d : ℤ}
    (hc : IsCoprime c (b : ℤ)) (hd : IsCoprime d (b : ℤ)) :
    (∃ m : ℤ, normalizedDedekindSum c b - normalizedDedekindSum d b = (m : ℝ)) ↔
      (b : ℤ) ∣ (c - d) * (c * d - 1) := by
  have hiff : (∃ m : ℤ, normalizedDedekindSum c b - normalizedDedekindSum d b = (m : ℝ)) ↔
      ∃ m : ℤ, 12 * GaussSum.dedekindSum c (b : ℤ) -
        12 * GaussSum.dedekindSum d (b : ℤ) = (m : ℚ) := by
    refine exists_congr fun m ↦ ?_
    rw [normalizedDedekindSum_eq_gaussSum, normalizedDedekindSum_eq_gaussSum]
    have hcast : ((12 * GaussSum.dedekindSum c (b : ℤ) -
        12 * GaussSum.dedekindSum d (b : ℤ) : ℚ) : ℝ) =
        12 * (GaussSum.dedekindSum c (b : ℤ) : ℝ) -
        12 * (GaussSum.dedekindSum d (b : ℤ) : ℝ) := by push_cast; ring
    have hm : ((m : ℤ) : ℝ) = ((m : ℚ) : ℝ) := by push_cast; rfl
    rw [← hcast, hm, Rat.cast_inj]
  exact hiff.trans (GaussSum.twelve_mul_dedekindSum_sub_mem_int_iff hb hc hd)

end NormalizedDedekindSum

/-! ### 4. Suitable pairs `{c, d}` for a modulus `b` -/

section SuitablePair

/-- A pair $(c, d) \in \mathbb{Z}^2$ is suitable for a modulus $b \in \mathbb{N}$ when $b > 0$,
$\gcd(c, b) = \gcd(d, b) = 1$, $c \not\equiv d \pmod b$, $c d \not\equiv 1 \pmod b$, and
$S(c, b) = S(d, b) \ne 0$. -/
def IsSuitablePair (b : ℕ) (c d : ℤ) : Prop :=
  0 < b ∧ IsCoprime c (b : ℤ) ∧ IsCoprime d (b : ℤ) ∧
    ¬ c ≡ d [ZMOD (b : ℤ)] ∧ ¬ c * d ≡ 1 [ZMOD (b : ℤ)] ∧
    normalizedDedekindSum c b = normalizedDedekindSum d b ∧
    normalizedDedekindSum c b ≠ 0

/-- Unfolding characterization of `IsSuitablePair`. -/
theorem isSuitablePair_iff (b : ℕ) (c d : ℤ) :
    IsSuitablePair b c d ↔
      0 < b ∧ IsCoprime c (b : ℤ) ∧ IsCoprime d (b : ℤ) ∧
        ¬ c ≡ d [ZMOD (b : ℤ)] ∧ ¬ c * d ≡ 1 [ZMOD (b : ℤ)] ∧
        normalizedDedekindSum c b = normalizedDedekindSum d b ∧
        normalizedDedekindSum c b ≠ 0 := Iff.rfl

namespace IsSuitablePair

/-- Positive modulus projection from `IsSuitablePair`. -/
theorem pos {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d) : 0 < b := h.1

/-- Left coprimality projection $\gcd(c, b) = 1$ from `IsSuitablePair`. -/
theorem coprime_left {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d) : IsCoprime c (b : ℤ) :=
  h.2.1

/-- Right coprimality projection $\gcd(d, b) = 1$ from `IsSuitablePair`. -/
theorem coprime_right {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d) : IsCoprime d (b : ℤ) :=
  h.2.2.1

/-- Non-congruence projection $c \not\equiv d \pmod b$ from `IsSuitablePair`. -/
theorem not_modEq {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d) : ¬ c ≡ d [ZMOD (b : ℤ)] :=
  h.2.2.2.1

/-- Non-inverse projection $c d \not\equiv 1 \pmod b$ from `IsSuitablePair`. -/
theorem not_mul_modEq_one {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d) :
    ¬ c * d ≡ 1 [ZMOD (b : ℤ)] := h.2.2.2.2.1

/-- Equality of normalized Dedekind sums $S(c, b) = S(d, b)$ from `IsSuitablePair`. -/
theorem eq_dedekind {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d) :
    normalizedDedekindSum c b = normalizedDedekindSum d b := h.2.2.2.2.2.1

/-- Non-vanishing $S(c, b) \ne 0$ from `IsSuitablePair`. -/
theorem ne_zero {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d) :
    normalizedDedekindSum c b ≠ 0 := h.2.2.2.2.2.2

/-- Symmetry of `IsSuitablePair` in its two arguments. -/
theorem symm {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d) : IsSuitablePair b d c :=
  ⟨h.pos, h.coprime_right, h.coprime_left, fun hdc ↦ h.not_modEq hdc.symm,
    fun hdc ↦ h.not_mul_modEq_one (by rwa [mul_comm]), h.eq_dedekind.symm,
    h.eq_dedekind ▸ h.ne_zero⟩

/-- Every modulus $b$ admitting a suitable pair satisfies $1 < b$. -/
theorem one_lt_mod {b : ℕ} {c d : ℤ} (h : IsSuitablePair b c d) : 1 < b := by
  by_contra hle
  have hb1 : b = 1 := by have := h.pos; omega
  apply h.ne_zero
  rw [hb1, normalizedDedekindSum_one_right]

/-- For any modular inverse $c^*$ of $c$ modulo $b$, a suitable pair satisfies
$d \not\equiv c^* \pmod b$. -/
theorem not_modEq_of_mul_modEq_one {b : ℕ} {c d cStar : ℤ} (h : IsSuitablePair b c d)
    (hcStar : c * cStar ≡ 1 [ZMOD (b : ℤ)]) : ¬ d ≡ cStar [ZMOD (b : ℤ)] := by
  intro hdc
  apply h.not_mul_modEq_one
  exact (Int.ModEq.mul_left c hdc).trans hcStar

end IsSuitablePair

/-- Equivalence between `IsSuitablePair b c d` and the formulation using an explicit modular
inverse $c^*$ of $c$ modulo $b$ with $d \not\equiv c^* \pmod b$. -/
theorem isSuitablePair_iff_exists_inv (b : ℕ) (c d : ℤ) :
    IsSuitablePair b c d ↔
      0 < b ∧ IsCoprime c (b : ℤ) ∧ IsCoprime d (b : ℤ) ∧ ¬ c ≡ d [ZMOD (b : ℤ)] ∧
        (∃ cStar : ℤ, c * cStar ≡ 1 [ZMOD (b : ℤ)] ∧ ¬ d ≡ cStar [ZMOD (b : ℤ)]) ∧
        normalizedDedekindSum c b = normalizedDedekindSum d b ∧
        normalizedDedekindSum c b ≠ 0 := by
  constructor
  · intro h
    obtain ⟨cStar, u, hcStar⟩ := h.coprime_left
    have hinv : c * cStar ≡ 1 [ZMOD (b : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨u, by linear_combination -hcStar⟩
    exact ⟨h.pos, h.coprime_left, h.coprime_right, h.not_modEq,
      ⟨cStar, hinv, h.not_modEq_of_mul_modEq_one hinv⟩, h.eq_dedekind, h.ne_zero⟩
  · rintro ⟨hb, hc, hd, hne, ⟨cStar, hinv, hnot⟩, heq, hnz⟩
    refine ⟨hb, hc, hd, hne, ?_, heq, hnz⟩
    intro hcd
    apply hnot
    calc d ≡ 1 * d [ZMOD (b : ℤ)] := by rw [one_mul]
      _ ≡ (c * cStar) * d [ZMOD (b : ℤ)] := Int.ModEq.mul_right d hinv.symm
      _ = cStar * (c * d) := by ring
      _ ≡ cStar * 1 [ZMOD (b : ℤ)] := Int.ModEq.mul_left cStar hcd
      _ = cStar := by rw [mul_one]

end SuitablePair

/-! ### 5. Equal-value count `N(c, b)` and square-free upper bound -/

section EqualValueCount

/-- The equal-value count
$N(c, b) := |\{d \in \{1, \dots, b - 1\} : \gcd(d, b) = 1,\ S(d, b) = S(c, b)\}|$. -/
noncomputable def equalValueCount (c : ℤ) (b : ℕ) : ℕ :=
  ((Icc 1 (b - 1)).filter fun d : ℕ ↦
    Nat.Coprime d b ∧ normalizedDedekindSum (d : ℤ) b = normalizedDedekindSum c b).card

/-- Definitional unfolding of `equalValueCount`. -/
theorem equalValueCount_def (c : ℤ) (b : ℕ) :
    equalValueCount c b =
      ((Icc 1 (b - 1)).filter fun d : ℕ ↦
        Nat.Coprime d b ∧ normalizedDedekindSum (d : ℤ) b = normalizedDedekindSum c b).card :=
  rfl

/-- Girstmair's square-free upper bound: if $b$ is square-free with $r = \omega(b)$ distinct prime
factors, then $N(c, b) \le 2^r$. -/
theorem equalValueCount_le_two_pow {b : ℕ} (hb : Squarefree b) (c : ℤ) :
    equalValueCount c b ≤ 2 ^ b.primeFactors.card := by
  have hfilt : (Icc 1 (b - 1)).filter (fun d : ℕ ↦ Nat.Coprime d b ∧
        normalizedDedekindSum (d : ℤ) b = normalizedDedekindSum c b) =
      (Icc 1 (b - 1)).filter (fun d : ℕ ↦ Nat.Coprime d b ∧
        GaussSum.dedekindSum (d : ℤ) (b : ℤ) = GaussSum.dedekindSum c (b : ℤ)) := by
    refine Finset.filter_congr fun d _ ↦ ?_
    simp only [normalizedDedekindSum_eq_gaussSum]
    have h12 : (12 : ℝ) ≠ 0 := by norm_num
    rw [mul_right_inj' h12, Rat.cast_inj]
  rw [equalValueCount_def, hfilt]
  exact GaussSum.card_dedekindSum_eq_le_two_pow hb c

end EqualValueCount

/-! ### 6. Computable Dedekind-sum evaluator and intended-domain witness `(77, 16, 60)` -/

section ComputableEvaluator

/-- Computable rational evaluator for $s(a, b)$ when $b > 0$ and $\gcd(a, b) = 1$, using Euclidean
reduction and Dedekind reciprocity. -/
def dedekindRec (a b : ℕ) : ℚ :=
  if b ≤ 1 then 0
  else
    let a' := a % b
    if a' = 0 then 0
    else ((a' : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1 - 3 * (a' : ℚ) * (b : ℚ)) /
        (12 * (a' : ℚ) * (b : ℚ)) -
      dedekindRec (b % a') a'
termination_by b
decreasing_by
  exact Nat.mod_lt a (by omega)

/-- Definitional unfolding equation for `dedekindRec`. -/
theorem dedekindRec_def (a b : ℕ) :
    dedekindRec a b =
      if b ≤ 1 then 0
      else
        let a' := a % b
        if a' = 0 then 0
        else ((a' : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1 - 3 * (a' : ℚ) * (b : ℚ)) /
            (12 * (a' : ℚ) * (b : ℚ)) -
          dedekindRec (b % a') a' := by
  conv_lhs => rw [dedekindRec]

private lemma coprime_mod_left_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    Nat.Coprime (a % b) b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  refine Nat.eq_one_of_dvd_one ?_
  have hd1 : Nat.gcd (a % b) b ∣ a % b := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (a % b) b ∣ b := Nat.gcd_dvd_right _ _
  have hda : Nat.gcd (a % b) b ∣ a := by
    have hsum : Nat.gcd (a % b) b ∣ b * (a / b) + a % b :=
      dvd_add (dvd_mul_of_dvd_left hd2 _) hd1
    rwa [Nat.div_add_mod a b] at hsum
  rw [← hcop.gcd_eq_one]
  exact Nat.dvd_gcd hda hd2

/-- Correctness of `dedekindRec`: for $b > 0$ and $\gcd(a, b) = 1$,
`dedekindRec a b = GaussSum.dedekindSum a b`. -/
theorem dedekindRec_eq_gaussSum (a b : ℕ) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    dedekindRec a b = GaussSum.dedekindSum (a : ℤ) (b : ℤ) := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rw [dedekindRec_def]
    split_ifs with hb1
    · have : b = 1 := by omega
      subst this
      simp
    · dsimp only
      split_ifs with ha'
      · have ha_eq : (a : ℤ) = 0 + ((a / b : ℕ) : ℤ) * (b : ℤ) := by
          have hdm := Nat.div_add_mod a b
          rw [ha', add_zero] at hdm
          have hz : (a : ℤ) = (b : ℤ) * ((a / b : ℕ) : ℤ) := by exact_mod_cast hdm.symm
          linarith
        rw [ha_eq, GaussSum.dedekindSum_add_mul, GaussSum.dedekindSum_zero_left]
      · set a' := a % b
        have ha'_pos : 0 < a' := Nat.pos_of_ne_zero ha'
        have ha'_lt : a' < b := Nat.mod_lt a hb
        have hcop' : Nat.Coprime a' b := coprime_mod_left_of_coprime hcop
        have hcop'' : Nat.Coprime (b % a') a' := coprime_mod_left_of_coprime hcop'.symm
        have hih := ih a' ha'_lt (b % a') ha'_pos hcop''
        have ha_eq : (a : ℤ) = (a' : ℤ) + ((a / b : ℕ) : ℤ) * (b : ℤ) := by
          have hdm := Nat.div_add_mod a b
          have hz : (a : ℤ) = (b : ℤ) * ((a / b : ℕ) : ℤ) + (a' : ℤ) := by
            exact_mod_cast hdm.symm
          linarith
        have hb_eq : (b : ℤ) = ((b % a' : ℕ) : ℤ) + ((b / a' : ℕ) : ℤ) * (a' : ℤ) := by
          have hdm := Nat.div_add_mod b a'
          have hz : (b : ℤ) = (a' : ℤ) * ((b / a' : ℕ) : ℤ) + ((b % a' : ℕ) : ℤ) := by
            exact_mod_cast hdm.symm
          linarith
        have hs_a : GaussSum.dedekindSum (a : ℤ) (b : ℤ) =
            GaussSum.dedekindSum (a' : ℤ) (b : ℤ) := by
          rw [ha_eq, GaussSum.dedekindSum_add_mul]
        have hs_b : GaussSum.dedekindSum (b : ℤ) (a' : ℤ) =
            GaussSum.dedekindSum ((b % a' : ℕ) : ℤ) (a' : ℤ) := by
          rw [hb_eq, GaussSum.dedekindSum_add_mul]
        have hrec := GaussSum.dedekindSum_reciprocity ha'_pos hb hcop'
        have ha'Q : (a' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha'_pos.ne'
        have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
        have hfrac : ((a' : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1 - 3 * (a' : ℚ) * (b : ℚ)) /
              (12 * (a' : ℚ) * (b : ℚ)) =
            -1 / 4 + ((a' : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1) / (12 * (a' : ℚ) * (b : ℚ)) := by
          field_simp
          ring
        rw [hih, ← hs_b, hs_a, hfrac, ← hrec]
        ring

/-- Real-valued normalized evaluation formula via `dedekindRec` for $b > 0$ and
$\gcd(a, b) = 1$. -/
theorem normalizedDedekindSum_natCast_eq_dedekindRec {a b : ℕ} (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    normalizedDedekindSum (a : ℤ) b = ((12 * dedekindRec a b : ℚ) : ℝ) := by
  rw [normalizedDedekindSum_eq_gaussSum, dedekindRec_eq_gaussSum a b hb hcop]
  push_cast
  rfl

/-- Intended-domain non-vacuity witness: $\{16, 60\}$ is a suitable pair for modulus $77$, with
common normalized Dedekind sum $S(16, 77) = S(60, 77) = 300 / 77$. -/
theorem isSuitablePair_77_16_60 :
    IsSuitablePair 77 16 60 ∧ normalizedDedekindSum 16 77 = 300 / 77 := by
  have hd16 : dedekindRec 16 77 = 25 / 77 := by
    rw [dedekindRec_def]; norm_num
    rw [dedekindRec_def]; norm_num
    rw [dedekindRec_def]; norm_num
    rw [dedekindRec_def]; norm_num
    rw [dedekindRec_def]; norm_num
  have hd60 : dedekindRec 60 77 = 25 / 77 := by
    rw [dedekindRec_def]; norm_num
    rw [dedekindRec_def]; norm_num
    rw [dedekindRec_def]; norm_num
    rw [dedekindRec_def]; norm_num
    rw [dedekindRec_def]; norm_num
    rw [dedekindRec_def]; norm_num
  have h16 : normalizedDedekindSum 16 77 = 300 / 77 := by
    have h := normalizedDedekindSum_natCast_eq_dedekindRec (a := 16) (b := 77)
      (by decide) (by decide)
    rw [hd16] at h
    norm_num at h
    exact h
  have h60 : normalizedDedekindSum 60 77 = 300 / 77 := by
    have h := normalizedDedekindSum_natCast_eq_dedekindRec (a := 60) (b := 77)
      (by decide) (by decide)
    rw [hd60] at h
    norm_num at h
    exact h
  refine ⟨⟨by decide, Int.isCoprime_iff_nat_coprime.mpr (by decide),
      Int.isCoprime_iff_nat_coprime.mpr (by decide), by decide, by decide,
      h16.trans h60.symm, by rw [h16]; norm_num⟩, h16⟩

end ComputableEvaluator

end Papers.arxiv_2102_06374
