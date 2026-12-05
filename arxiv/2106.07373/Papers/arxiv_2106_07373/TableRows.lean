module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Goldberg,
"Triangle Sides for Congruent Numbers less than 10,000", arXiv:2106.07373 (v1),
https://arxiv.org/abs/2106.07373. Original paper copyright (c) 2021 David Goldberg,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.NumberTheory.EllipticCurve.CongruentNumber.Basic
public import PaperLib.NumberTheory.EllipticCurve.CongruentNumber.CurveDuplication

import Mathlib.Tactic.NormNum.Prime

/-!
# Certified Entries and Joint Witnesses for Goldberg's Congruent-Number Table

Lean 4 formalization (under standard Lean axioms) of Section 6 ("First Rows of the Table") of
David Goldberg, *Triangle Sides for Congruent Numbers less than 10,000* (`arXiv:2106.07373v1`),
together with joint intended-domain witnesses connecting reduced triangle side representations,
Euclid $(P, Q)$ parameters, square-free factor compression, and non-$2$-torsion rational points on
the congruent-number elliptic curve $y^2 = x^3 - N^2 x$:

1. **Table entry carrier and certification predicate**:
   - `Papers.arxiv_2106_07373.CongruentTableRow`: twelve-column natural-number structure matching
     the Section 6 table schema $(n, P, Q, \alpha_1, \alpha_2, \beta_1, \beta_2, P_0, P_1, Q_0, Q_1,
     \mathrm{weight})$.
   - `Papers.arxiv_2106_07373.CongruentTableRow.IsCertified`: full arithmetic and Diophantine
     certification predicate verifying square-freeness of $n$, reduced right-triangle side
     representation of area $n$, strict leg ordering $\alpha_1 / \alpha_2 < \beta_1 / \beta_2$,
     validity of the Euclid parameters $(P, Q)$, recovery of the legs up to swap via
     `Nat.congruentPQToSide` (since $A = P^2 - Q^2$ places the odd-numerator leg first whereas the
     Section 6 table orders legs by $\alpha < \beta$, swapping $(\alpha_1, \alpha_2)$ and
     $(\beta_1, \beta_2)$ for $n \in \{13, 14, 15, 31, 37, 38, 47\}$), the square-free factor
     compression $P = P_0 P_1^2$, $Q = Q_0 Q_1^2$ with $P_0 Q_0 \mid n$, and equality of the
     twelfth column $\mathrm{weight}$ (called `"height"` in Sections 1–2 and labeled `"weight"` in
     the Section 6 table header) with both $\max(\alpha_1, \alpha_2, \beta_1, \beta_2)$ and
     $\max(\alpha_1, \beta_1)$.
2. **Certification of all nineteen published rows ($5 \le n \le 47$)**:
   - `Papers.arxiv_2106_07373.congruentPQToSide_eq_of_cert`: algebraic evaluation of
     `Nat.congruentPQToSide` avoiding large integer square-root computations.
   - `Papers.arxiv_2106_07373.tableFirstNineteenRows`,
     `Papers.arxiv_2106_07373.tableFirstNineteenRows_certified`, and
     `Papers.arxiv_2106_07373.tableFirstNineteenRows_all_isCongruentNumber`: machine-checked
     certification of all 19 rows displayed in Section 6, establishing that every listed $n$ is a
     square-free congruent number.
3. **Joint non-degenerate witnesses ($N = 5$ and $N = 47$)**:
   - `Papers.arxiv_2106_07373.joint_witness_congruent_5` and
     `Papers.arxiv_2106_07373.joint_witness_congruent_47`: simultaneous witnesses on $N = 5$
     (height $20$, non-unit core $P_0 = 5$) and on the high-height entry $N = 47$ (height
     $98{,}589{,}785$) verifying reduced side representations, odd-leg parity, Euclid parameters,
     forward and inverse `Nat.congruentOddSideEquivPQ` bijections, $P_0 Q_0 \mid N$ compression,
     and explicit non-$2$-torsion rational points on `WeierstrassCurve.congruentCurve ℚ N`
     recovering the rational triangle legs.

## Main declarations

- `Papers.arxiv_2106_07373.CongruentTableRow`,
  `Papers.arxiv_2106_07373.CongruentTableRow.IsCertified`,
  `Papers.arxiv_2106_07373.CongruentTableRow.isCertified_def`,
  `Papers.arxiv_2106_07373.CongruentTableRow.isCertified_iff`,
  `Papers.arxiv_2106_07373.CongruentTableRow.IsCertified.squarefree_n`,
  `Papers.arxiv_2106_07373.CongruentTableRow.IsCertified.isCongruentSideRep`,
  `Papers.arxiv_2106_07373.CongruentTableRow.IsCertified.isCongruentPQ`,
  `Papers.arxiv_2106_07373.CongruentTableRow.IsCertified.isCongruentNumber`,
  `Papers.arxiv_2106_07373.CongruentTableRow.not_isCertified_of_n_eq_sq`.
- `Papers.arxiv_2106_07373.congruentPQToSide_eq_of_cert`,
  `Papers.arxiv_2106_07373.tableFirstNineteenRows`,
  `Papers.arxiv_2106_07373.tableFirstNineteenRows_def`,
  `Papers.arxiv_2106_07373.tableFirstNineteenRows_certified`,
  `Papers.arxiv_2106_07373.tableFirstNineteenRows_all_isCongruentNumber`.
- `Papers.arxiv_2106_07373.joint_witness_congruent_5`,
  `Papers.arxiv_2106_07373.joint_witness_congruent_47`.

## Source correspondence

`congruent.tex` (`arXiv:2106.07373v1`):

- Section 6 ("First Rows of the Table", lines 355–385):
  `Papers.arxiv_2106_07373.CongruentTableRow`,
  `Papers.arxiv_2106_07373.CongruentTableRow.IsCertified`,
  `Papers.arxiv_2106_07373.congruentPQToSide_eq_of_cert`,
  `Papers.arxiv_2106_07373.tableFirstNineteenRows`,
  `Papers.arxiv_2106_07373.tableFirstNineteenRows_certified`,
  `Papers.arxiv_2106_07373.tableFirstNineteenRows_all_isCongruentNumber`.
- Section 1 (line 57) and Section 6 (row 1, line 364, and row 19, line 382):
  `Papers.arxiv_2106_07373.joint_witness_congruent_5`,
  `Papers.arxiv_2106_07373.joint_witness_congruent_47`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_07373

open PaperLib

/-! ### 1. Section 6 Table Entry Carrier and Certification Predicate -/

/-- Twelve-column entry `(n, pParam, qParam, α₁, α₂, β₁, β₂, p₀, p₁, q₀, q₁, weight)` of
a congruent-number table of rational right-triangle sides for square-free congruent numbers. -/
@[ext]
structure CongruentTableRow where
  /-- The square-free congruent number $n$ equal to the area of the rational right triangle. -/
  n : ℕ
  /-- First Euclid parameter $P$ of the associated primitive Pythagorean triple. -/
  pParam : ℕ
  /-- Second Euclid parameter $Q$ of the associated primitive Pythagorean triple. -/
  qParam : ℕ
  /-- Numerator $\alpha_1$ of the smaller reduced perpendicular leg $\alpha_1 / \alpha_2$. -/
  α₁ : ℕ
  /-- Denominator $\alpha_2$ of the smaller reduced perpendicular leg $\alpha_1 / \alpha_2$. -/
  α₂ : ℕ
  /-- Numerator $\beta_1$ of the larger reduced perpendicular leg $\beta_1 / \beta_2$. -/
  β₁ : ℕ
  /-- Denominator $\beta_2$ of the larger reduced perpendicular leg $\beta_1 / \beta_2$. -/
  β₂ : ℕ
  /-- Square-free factor $P_0$ in the compression $P = P_0 P_1^2$. -/
  p₀ : ℕ
  /-- Square-root factor $P_1$ in the compression $P = P_0 P_1^2$. -/
  p₁ : ℕ
  /-- Square-free factor $Q_0$ in the compression $Q = Q_0 Q_1^2$. -/
  q₀ : ℕ
  /-- Square-root factor $Q_1$ in the compression $Q = Q_0 Q_1^2$. -/
  q₁ : ℕ
  /-- Representation height (stored as `weight`) $\max(\alpha_1, \alpha_2, \beta_1, \beta_2)$. -/
  weight : ℕ

namespace CongruentTableRow

/-- Full Diophantine certification predicate for a congruent-number table row `r`: `r.n` is
square-free, `(r.α₁ / r.α₂, r.β₁ / r.β₂)` is a strictly ordered reduced perpendicular side
representation of area `r.n`, `(r.pParam, r.qParam)` is a valid Euclid parameter pair mapping via
`Nat.congruentPQToSide` to `(r.α₁, r.α₂, r.β₁, r.β₂)` up to leg swap, `(r.p₀, r.p₁, r.q₀, r.q₁)`
is a positive square-free compression with `r.p₀ * r.q₀ ∣ r.n`, and `r.weight` equals both
`max (max r.α₁ r.α₂) (max r.β₁ r.β₂)` and `max r.α₁ r.β₁`. -/
def IsCertified (r : CongruentTableRow) : Prop :=
  Squarefree r.n ∧
    Nat.IsCongruentSideRep r.n r.α₁ r.α₂ r.β₁ r.β₂ ∧
    (r.α₁ : ℚ) / r.α₂ < (r.β₁ : ℚ) / r.β₂ ∧
    Nat.IsCongruentPQ r.n r.pParam r.qParam ∧
    (Nat.congruentPQToSide r.n r.pParam r.qParam = (r.α₁, r.α₂, r.β₁, r.β₂) ∨
      Nat.congruentPQToSide r.n r.pParam r.qParam = (r.β₁, r.β₂, r.α₁, r.α₂)) ∧
    Squarefree r.p₀ ∧ Squarefree r.q₀ ∧ 0 < r.p₁ ∧ 0 < r.q₁ ∧
    r.pParam = r.p₀ * r.p₁ ^ 2 ∧ r.qParam = r.q₀ * r.q₁ ^ 2 ∧ r.p₀ * r.q₀ ∣ r.n ∧
    max (max r.α₁ r.α₂) (max r.β₁ r.β₂) = r.weight ∧ max r.α₁ r.β₁ = r.weight

/-- Defining formula for `CongruentTableRow.IsCertified`. -/
theorem isCertified_def (r : CongruentTableRow) :
    r.IsCertified =
      (Squarefree r.n ∧
        Nat.IsCongruentSideRep r.n r.α₁ r.α₂ r.β₁ r.β₂ ∧
        (r.α₁ : ℚ) / r.α₂ < (r.β₁ : ℚ) / r.β₂ ∧
        Nat.IsCongruentPQ r.n r.pParam r.qParam ∧
        (Nat.congruentPQToSide r.n r.pParam r.qParam = (r.α₁, r.α₂, r.β₁, r.β₂) ∨
          Nat.congruentPQToSide r.n r.pParam r.qParam = (r.β₁, r.β₂, r.α₁, r.α₂)) ∧
        Squarefree r.p₀ ∧ Squarefree r.q₀ ∧ 0 < r.p₁ ∧ 0 < r.q₁ ∧
        r.pParam = r.p₀ * r.p₁ ^ 2 ∧ r.qParam = r.q₀ * r.q₁ ^ 2 ∧ r.p₀ * r.q₀ ∣ r.n ∧
        max (max r.α₁ r.α₂) (max r.β₁ r.β₂) = r.weight ∧ max r.α₁ r.β₁ = r.weight) := by
  rfl

@[simp, grind =]
theorem isCertified_iff {r : CongruentTableRow} :
    r.IsCertified ↔
      Squarefree r.n ∧
        Nat.IsCongruentSideRep r.n r.α₁ r.α₂ r.β₁ r.β₂ ∧
        (r.α₁ : ℚ) / r.α₂ < (r.β₁ : ℚ) / r.β₂ ∧
        Nat.IsCongruentPQ r.n r.pParam r.qParam ∧
        (Nat.congruentPQToSide r.n r.pParam r.qParam = (r.α₁, r.α₂, r.β₁, r.β₂) ∨
          Nat.congruentPQToSide r.n r.pParam r.qParam = (r.β₁, r.β₂, r.α₁, r.α₂)) ∧
        Squarefree r.p₀ ∧ Squarefree r.q₀ ∧ 0 < r.p₁ ∧ 0 < r.q₁ ∧
        r.pParam = r.p₀ * r.p₁ ^ 2 ∧ r.qParam = r.q₀ * r.q₁ ^ 2 ∧ r.p₀ * r.q₀ ∣ r.n ∧
        max (max r.α₁ r.α₂) (max r.β₁ r.β₂) = r.weight ∧ max r.α₁ r.β₁ = r.weight :=
  Iff.rfl

/-- Every certified table row has a square-free congruent-number parameter `r.n`. -/
theorem IsCertified.squarefree_n {r : CongruentTableRow} (h : r.IsCertified) :
    Squarefree r.n := h.1

/-- Every certified table row carries a valid reduced perpendicular side representation. -/
theorem IsCertified.isCongruentSideRep {r : CongruentTableRow} (h : r.IsCertified) :
    Nat.IsCongruentSideRep r.n r.α₁ r.α₂ r.β₁ r.β₂ := h.2.1

/-- Every certified table row carries a valid Euclid parameter pair `(r.pParam, r.qParam)`. -/
theorem IsCertified.isCongruentPQ {r : CongruentTableRow} (h : r.IsCertified) :
    Nat.IsCongruentPQ r.n r.pParam r.qParam := h.2.2.2.1

/-- Every certified table row witnesses that `r.n` is a congruent number. -/
theorem IsCertified.isCongruentNumber {r : CongruentTableRow} (h : r.IsCertified) :
    Nat.IsCongruentNumber r.n :=
  h.isCongruentPQ.isCongruentNumber

/-- Negative benchmark: no table entry whose area parameter `r.n` is a perfect square $k^2$ can
satisfy `CongruentTableRow.IsCertified`. -/
theorem not_isCertified_of_n_eq_sq {r : CongruentTableRow} (k : ℕ) (hk : r.n = k ^ 2) :
    ¬ r.IsCertified := fun h ↦ by
  have hc := h.isCongruentNumber
  rw [hk] at hc
  exact Nat.not_isCongruentNumber_sq k hc

end CongruentTableRow

/-! ### 2. Algebraic Certification Engine and First Nineteen Table Rows -/

/-- Algebraic evaluation of `Nat.congruentPQToSide` from cross-multiplied Euclid identities,
avoiding explicit integer square-root evaluation on large entries. -/
theorem congruentPQToSide_eq_of_cert {n pParam qParam u₁ u₂ v₁ v₂ : ℕ}
    (hn : 0 < n) (hu₂ : 0 < u₂) (hv₂ : 0 < v₂)
    (hcop_u : Nat.Coprime u₁ u₂) (hcop_v : Nat.Coprime v₁ v₂)
    (hmul : u₁ * v₁ = 2 * n * u₂ * v₂)
    (hA : pParam ^ 2 - qParam ^ 2 = u₁ * v₂)
    (hB : 2 * pParam * qParam = u₂ * v₁) :
    Nat.congruentPQToSide n pParam qParam = (u₁, u₂, v₁, v₂) := by
  rw [Nat.congruentPQToSide_def]
  dsimp only
  rw [hA, hB]
  have hAB : u₁ * v₂ * (u₂ * v₁) = 2 * n * (u₂ * v₂) ^ 2 := by
    calc u₁ * v₂ * (u₂ * v₁) = (u₁ * v₁) * (u₂ * v₂) := by ring
      _ = (2 * n * u₂ * v₂) * (u₂ * v₂) := by rw [hmul]
      _ = 2 * n * (u₂ * v₂) ^ 2 := by ring
  have hD : Nat.sqrt (u₁ * v₂ * (u₂ * v₁) / (2 * n)) = u₂ * v₂ := by
    rw [hAB, Nat.mul_div_right _ (by positivity), Nat.sqrt_eq']
  rw [hD]
  have hd₁ : Nat.gcd (u₁ * v₂) (u₂ * v₂) = v₂ := by
    rw [Nat.gcd_mul_right, hcop_u.gcd_eq_one, one_mul]
  have hd₂ : Nat.gcd (u₂ * v₁) (u₂ * v₂) = u₂ := by
    rw [Nat.gcd_mul_left, hcop_v.gcd_eq_one, mul_one]
  rw [hd₁, hd₂, Nat.mul_div_cancel _ hv₂, Nat.mul_div_cancel _ hv₂,
    Nat.mul_div_cancel_left _ hu₂, Nat.mul_div_cancel_left _ hu₂]

private lemma sqfree_prime {p : ℕ} (hp : p.Prime) : Squarefree p :=
  hp.squarefree

private lemma squarefree_of_prime_mul {n p q : ℕ} (hn : n = p * q) (hp : p.Prime)
    (hq : q.Prime) (hne : p ≠ q) : Squarefree n := by
  rw [hn, Nat.squarefree_mul_iff]
  exact ⟨hp.coprime_iff_not_dvd.mpr fun h ↦
    hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h), hp.squarefree, hq.squarefree⟩

private lemma squarefree_thirty : Squarefree 30 := by
  rw [show (30 : ℕ) = 2 * 15 by norm_num, Nat.squarefree_mul_iff]
  exact ⟨by norm_num, sqfree_prime (by norm_num),
    squarefree_of_prime_mul (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

private lemma even_iff_odd_of_add_mod_two {P Q : ℕ} (h : (P + Q) % 2 = 1) :
    Even P ↔ Odd Q := by
  rcases Nat.even_or_odd P with hPe | hPo <;> rcases Nat.even_or_odd Q with hQe | hQo
  · obtain ⟨a, ha⟩ := hPe; obtain ⟨b, hb⟩ := hQe; omega
  · exact ⟨fun _ ↦ hQo, fun _ ↦ hPe⟩
  · exact ⟨fun h' ↦ absurd h' (Nat.not_even_iff_odd.mpr hPo),
      fun h' ↦ absurd h' (Nat.not_odd_iff_even.mpr hQe)⟩
  · obtain ⟨a, ha⟩ := hPo; obtain ⟨b, hb⟩ := hQo; omega

private lemma euclid_pythag_nat {P Q : ℕ} (hQP : Q ≤ P) :
    (P ^ 2 - Q ^ 2) ^ 2 + (2 * P * Q) ^ 2 = (P ^ 2 + Q ^ 2) ^ 2 := by
  have hQ2 : Q ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hQP 2
  have hz : (((P ^ 2 - Q ^ 2) ^ 2 + (2 * P * Q) ^ 2 : ℕ) : ℤ) =
      (((P ^ 2 + Q ^ 2) ^ 2 : ℕ) : ℤ) := by
    push_cast [Int.ofNat_sub hQ2]
    ring
  exact_mod_cast hz

private lemma isCertified_of_cert {r : CongruentTableRow}
    (hn_sq : Squarefree r.n) (hp₀_sq : Squarefree r.p₀) (hq₀_sq : Squarefree r.q₀)
    (hcert :
      0 < r.n ∧ 0 < r.α₁ ∧ 0 < r.α₂ ∧ 0 < r.β₁ ∧ 0 < r.β₂ ∧
        Nat.gcd r.α₁ r.α₂ = 1 ∧ Nat.gcd r.β₁ r.β₂ = 1 ∧
        r.α₁ * r.β₁ = 2 * r.n * r.α₂ * r.β₂ ∧
        r.α₁ * r.β₂ < r.β₁ * r.α₂ ∧
        0 < r.qParam ∧ r.qParam < r.pParam ∧ Nat.gcd r.pParam r.qParam = 1 ∧
        (r.pParam + r.qParam) % 2 = 1 ∧
        ((r.pParam ^ 2 - r.qParam ^ 2 = r.α₁ * r.β₂ ∧
            2 * r.pParam * r.qParam = r.α₂ * r.β₁) ∨
          (r.pParam ^ 2 - r.qParam ^ 2 = r.β₁ * r.α₂ ∧
            2 * r.pParam * r.qParam = r.β₂ * r.α₁)) ∧
        0 < r.p₁ ∧ 0 < r.q₁ ∧ r.pParam = r.p₀ * r.p₁ ^ 2 ∧ r.qParam = r.q₀ * r.q₁ ^ 2 ∧
        r.n % (r.p₀ * r.q₀) = 0 ∧ max r.α₁ r.β₁ = r.weight) :
    r.IsCertified := by
  obtain ⟨hn, hα₁, hα₂, hβ₁, hβ₂, hgα, hgβ, hmul, hlt_nat,
    hq, hqp, hgpq, hpar_mod, hcases, hp₁, hq₁, hp_eq, hq_eq, hdvd_mod, hmax_num⟩ := hcert
  have hcop_α : Nat.Coprime r.α₁ r.α₂ := Nat.coprime_iff_gcd_eq_one.mpr hgα
  have hcop_β : Nat.Coprime r.β₁ r.β₂ := Nat.coprime_iff_gcd_eq_one.mpr hgβ
  have hcop_pq : Nat.Coprime r.pParam r.qParam := Nat.coprime_iff_gcd_eq_one.mpr hgpq
  have hpyth := euclid_pythag_nat hqp.le
  have hsq_hyp : IsSquare ((r.α₁ * r.β₂) ^ 2 + (r.α₂ * r.β₁) ^ 2) := by
    refine ⟨r.pParam ^ 2 + r.qParam ^ 2, ?_⟩
    rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · rw [← hA, ← hB, hpyth, sq]
    · rw [mul_comm r.α₁ r.β₂, mul_comm r.α₂ r.β₁, ← hA, ← hB, add_comm, hpyth, sq]
  have hside : Nat.IsCongruentSideRep r.n r.α₁ r.α₂ r.β₁ r.β₂ :=
    Nat.isCongruentSideRep_iff.mpr ⟨hn, hα₁, hα₂, hβ₁, hβ₂, hcop_α, hcop_β, hmul, hsq_hyp⟩
  have hlt_rat : (r.α₁ : ℚ) / r.α₂ < (r.β₁ : ℚ) / r.β₂ := by
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hα₂) (Nat.cast_pos.mpr hβ₂)]
    exact_mod_cast hlt_nat
  have hPQ_D : r.pParam * r.qParam * (r.pParam ^ 2 - r.qParam ^ 2) =
      r.n * (r.α₂ * r.β₂) ^ 2 := by
    have h2 : 2 * (r.pParam * r.qParam * (r.pParam ^ 2 - r.qParam ^ 2)) =
        2 * (r.n * (r.α₂ * r.β₂) ^ 2) := by
      rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · calc 2 * (r.pParam * r.qParam * (r.pParam ^ 2 - r.qParam ^ 2))
            = (2 * r.pParam * r.qParam) * (r.pParam ^ 2 - r.qParam ^ 2) := by ring
          _ = (r.α₂ * r.β₁) * (r.α₁ * r.β₂) := by rw [hB, hA]
          _ = (r.α₁ * r.β₁) * (r.α₂ * r.β₂) := by ring
          _ = (2 * r.n * r.α₂ * r.β₂) * (r.α₂ * r.β₂) := by rw [hmul]
          _ = 2 * (r.n * (r.α₂ * r.β₂) ^ 2) := by ring
      · calc 2 * (r.pParam * r.qParam * (r.pParam ^ 2 - r.qParam ^ 2))
            = (2 * r.pParam * r.qParam) * (r.pParam ^ 2 - r.qParam ^ 2) := by ring
          _ = (r.β₂ * r.α₁) * (r.β₁ * r.α₂) := by rw [hB, hA]
          _ = (r.α₁ * r.β₁) * (r.α₂ * r.β₂) := by ring
          _ = (2 * r.n * r.α₂ * r.β₂) * (r.α₂ * r.β₂) := by rw [hmul]
          _ = 2 * (r.n * (r.α₂ * r.β₂) ^ 2) := by ring
    omega
  have hpq : Nat.IsCongruentPQ r.n r.pParam r.qParam :=
    Nat.isCongruentPQ_iff.mpr ⟨hn, hq, hqp, hcop_pq, even_iff_odd_of_add_mod_two hpar_mod,
      r.α₂ * r.β₂, Nat.mul_pos hα₂ hβ₂, hPQ_D⟩
  have htoSide : Nat.congruentPQToSide r.n r.pParam r.qParam = (r.α₁, r.α₂, r.β₁, r.β₂) ∨
      Nat.congruentPQToSide r.n r.pParam r.qParam = (r.β₁, r.β₂, r.α₁, r.α₂) := by
    rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact Or.inl (congruentPQToSide_eq_of_cert hn hα₂ hβ₂ hcop_α hcop_β hmul hA hB)
    · exact Or.inr (congruentPQToSide_eq_of_cert hn hβ₂ hα₂ hcop_β hcop_α
        (by linear_combination hmul) hA hB)
  have hmax_all : max (max r.α₁ r.α₂) (max r.β₁ r.β₂) = r.weight :=
    hside.max_all_eq_max_num.trans hmax_num
  exact CongruentTableRow.isCertified_iff.mpr
    ⟨hn_sq, hside, hlt_rat, hpq, htoSide, hp₀_sq, hq₀_sq, hp₁, hq₁, hp_eq, hq_eq,
      Nat.dvd_of_mod_eq_zero hdvd_mod, hmax_all, hmax_num⟩

/-- The first nineteen rows ($5 \le n \le 47$) of the congruent-number table. -/
def tableFirstNineteenRows : List CongruentTableRow :=
  [ ⟨5, 5, 4, 3, 2, 20, 3, 5, 1, 1, 2, 20⟩,
    ⟨6, 2, 1, 3, 1, 4, 1, 2, 1, 1, 1, 4⟩,
    ⟨7, 16, 9, 35, 12, 24, 5, 1, 4, 1, 3, 35⟩,
    ⟨13, 325, 36, 780, 323, 323, 30, 13, 5, 1, 6, 780⟩,
    ⟨14, 8, 1, 8, 3, 21, 2, 2, 2, 1, 1, 21⟩,
    ⟨15, 4, 1, 4, 1, 15, 2, 1, 2, 1, 1, 15⟩,
    ⟨21, 4, 3, 7, 2, 12, 1, 1, 2, 3, 1, 12⟩,
    ⟨22, 50, 49, 33, 35, 140, 3, 2, 5, 1, 7, 140⟩,
    ⟨23, 24336, 17689, 80155, 20748, 41496, 3485, 1, 156, 1, 133, 80155⟩,
    ⟨29, 4901, 4900, 99, 910, 52780, 99, 29, 13, 1, 70, 52780⟩,
    ⟨30, 3, 2, 5, 1, 12, 1, 3, 1, 2, 1, 12⟩,
    ⟨31, 1600, 81, 720, 287, 8897, 360, 1, 40, 1, 9, 8897⟩,
    ⟨34, 9, 8, 17, 6, 24, 1, 1, 3, 2, 2, 24⟩,
    ⟨37, 777925, 1764, 450660, 777923, 777923, 6090, 37, 145, 1, 42, 777923⟩,
    ⟨38, 1250, 289, 1700, 279, 5301, 425, 2, 25, 1, 17, 5301⟩,
    ⟨39, 13, 12, 5, 2, 156, 5, 13, 1, 3, 2, 156⟩,
    ⟨41, 25, 16, 123, 20, 40, 3, 1, 5, 1, 4, 123⟩,
    ⟨46, 72, 49, 253, 42, 168, 11, 2, 6, 1, 7, 253⟩,
    ⟨47, 14561856, 2289169, 11547216, 2097655, 98589785, 5773608,
      1, 3816, 1, 1513, 98589785⟩ ]

/-- Defining list formula for `tableFirstNineteenRows`. -/
theorem tableFirstNineteenRows_def :
    tableFirstNineteenRows =
      [ ⟨5, 5, 4, 3, 2, 20, 3, 5, 1, 1, 2, 20⟩,
        ⟨6, 2, 1, 3, 1, 4, 1, 2, 1, 1, 1, 4⟩,
        ⟨7, 16, 9, 35, 12, 24, 5, 1, 4, 1, 3, 35⟩,
        ⟨13, 325, 36, 780, 323, 323, 30, 13, 5, 1, 6, 780⟩,
        ⟨14, 8, 1, 8, 3, 21, 2, 2, 2, 1, 1, 21⟩,
        ⟨15, 4, 1, 4, 1, 15, 2, 1, 2, 1, 1, 15⟩,
        ⟨21, 4, 3, 7, 2, 12, 1, 1, 2, 3, 1, 12⟩,
        ⟨22, 50, 49, 33, 35, 140, 3, 2, 5, 1, 7, 140⟩,
        ⟨23, 24336, 17689, 80155, 20748, 41496, 3485, 1, 156, 1, 133, 80155⟩,
        ⟨29, 4901, 4900, 99, 910, 52780, 99, 29, 13, 1, 70, 52780⟩,
        ⟨30, 3, 2, 5, 1, 12, 1, 3, 1, 2, 1, 12⟩,
        ⟨31, 1600, 81, 720, 287, 8897, 360, 1, 40, 1, 9, 8897⟩,
        ⟨34, 9, 8, 17, 6, 24, 1, 1, 3, 2, 2, 24⟩,
        ⟨37, 777925, 1764, 450660, 777923, 777923, 6090, 37, 145, 1, 42, 777923⟩,
        ⟨38, 1250, 289, 1700, 279, 5301, 425, 2, 25, 1, 17, 5301⟩,
        ⟨39, 13, 12, 5, 2, 156, 5, 13, 1, 3, 2, 156⟩,
        ⟨41, 25, 16, 123, 20, 40, 3, 1, 5, 1, 4, 123⟩,
        ⟨46, 72, 49, 253, 42, 168, 11, 2, 6, 1, 7, 253⟩,
        ⟨47, 14561856, 2289169, 11547216, 2097655, 98589785, 5773608,
          1, 3816, 1, 1513, 98589785⟩ ] :=
  rfl

/-- Complete certification of all nineteen published rows in `tableFirstNineteenRows`: the list has
length $19$, covers the exact area sequence
$[5, 6, 7, 13, 14, 15, 21, 22, 23, 29, 30, 31, 34, 37, 38, 39, 41, 46, 47]$, and every entry
satisfies `CongruentTableRow.IsCertified`. -/
theorem tableFirstNineteenRows_certified :
    tableFirstNineteenRows.length = 19 ∧
      tableFirstNineteenRows.map CongruentTableRow.n =
        [5, 6, 7, 13, 14, 15, 21, 22, 23, 29, 30, 31, 34, 37, 38, 39, 41, 46, 47] ∧
      ∀ r ∈ tableFirstNineteenRows, r.IsCertified := by
  refine ⟨rfl, rfl, ?_⟩
  rw [tableFirstNineteenRows_def, List.forall_mem_cons]
  refine ⟨isCertified_of_cert (sqfree_prime (by norm_num))
      (sqfree_prime (by norm_num)) squarefree_one (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨isCertified_of_cert
      (squarefree_of_prime_mul (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
      (sqfree_prime (by norm_num)) squarefree_one (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨isCertified_of_cert (sqfree_prime (by norm_num))
      squarefree_one squarefree_one (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨isCertified_of_cert (sqfree_prime (by norm_num))
      (sqfree_prime (by norm_num)) squarefree_one (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨isCertified_of_cert
      (squarefree_of_prime_mul (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
      (sqfree_prime (by norm_num)) squarefree_one (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨isCertified_of_cert
      (squarefree_of_prime_mul (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
      squarefree_one squarefree_one (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨isCertified_of_cert
      (squarefree_of_prime_mul (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
      squarefree_one (sqfree_prime (by norm_num)) (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨isCertified_of_cert
      (squarefree_of_prime_mul (p := 2) (q := 11) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
      (sqfree_prime (by norm_num)) squarefree_one (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨isCertified_of_cert (sqfree_prime (by norm_num))
      squarefree_one squarefree_one (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨isCertified_of_cert (sqfree_prime (by norm_num))
      (sqfree_prime (by norm_num)) squarefree_one (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨isCertified_of_cert squarefree_thirty
      (sqfree_prime (by norm_num)) (sqfree_prime (by norm_num)) (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨isCertified_of_cert (sqfree_prime (by norm_num))
      squarefree_one squarefree_one (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨isCertified_of_cert
      (squarefree_of_prime_mul (p := 2) (q := 17) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
      squarefree_one (sqfree_prime (by norm_num)) (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨isCertified_of_cert (sqfree_prime (by norm_num))
      (sqfree_prime (by norm_num)) squarefree_one (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨isCertified_of_cert
      (squarefree_of_prime_mul (p := 2) (q := 19) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
      (sqfree_prime (by norm_num)) squarefree_one (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨isCertified_of_cert
      (squarefree_of_prime_mul (p := 3) (q := 13) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
      (sqfree_prime (by norm_num)) (sqfree_prime (by norm_num)) (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨isCertified_of_cert (sqfree_prime (by norm_num))
      squarefree_one squarefree_one (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨isCertified_of_cert
      (squarefree_of_prime_mul (p := 2) (q := 23) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
      (sqfree_prime (by norm_num)) squarefree_one (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  exact ⟨isCertified_of_cert (sqfree_prime (by norm_num))
      squarefree_one squarefree_one (by norm_num), List.forall_mem_nil _⟩

/-- Every integer $n$ in the first nineteen congruent-number table entries is square-free and
congruent. -/
theorem tableFirstNineteenRows_all_isCongruentNumber :
    ∀ n ∈ [5, 6, 7, 13, 14, 15, 21, 22, 23, 29, 30, 31, 34, 37, 38, 39, 41, 46, 47],
      Squarefree n ∧ Nat.IsCongruentNumber n := by
  obtain ⟨_, hmap, hcert⟩ := tableFirstNineteenRows_certified
  rw [← hmap]
  intro n hn
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
  exact ⟨(hcert r hr).squarefree_n, (hcert r hr).isCongruentNumber⟩

/-! ### 3. Joint Non-Degenerate Intended-Domain Witnesses ($N = 5$ and $N = 47$) -/

/-- Joint intended-domain witness for $N = 5$ (height $20$): verifies simultaneously that
$5$ is square-free, $(3 / 2, 20 / 3)$ is a reduced side representation with odd numerator $3$,
$(5, 4)$ is the corresponding Euclid parameter pair under both directions of
`Nat.congruentOddSideEquivPQ`, $P = 5 \cdot 1^2$ and $Q = 1 \cdot 2^2$ satisfy $5 \cdot 1 \mid 5$,
and $(-4, 6)$ is a non-$2$-torsion point on `WeierstrassCurve.congruentCurve ℚ 5` whose duplication
recovers $(3 / 2, 20 / 3, 41 / 6)$. -/
theorem joint_witness_congruent_5 :
    ∃ (hsq : Squarefree 5)
      (hpos : 0 < 5)
      (hside : Nat.IsCongruentSideRep 5 3 2 20 3)
      (hodd : Odd 3)
      (hpq : Nat.IsCongruentPQ 5 5 4),
      (Nat.congruentOddSideEquivPQ hsq hpos ⟨(3, 2, 20, 3), hside, hodd⟩).1 = (5, 4) ∧
      ((Nat.congruentOddSideEquivPQ hsq hpos).symm ⟨(5, 4), hpq⟩).1 = (3, 2, 20, 3) ∧
      (Squarefree 5 ∧ Squarefree 1 ∧ 5 = 5 * 1 ^ 2 ∧ 4 = 1 * 2 ^ 2 ∧ 5 * 1 ∣ 5) ∧
      ∃ hns : (WeierstrassCurve.congruentCurve ℚ 5).toAffine.Nonsingular (-4) 6,
        2 • WeierstrassCurve.Affine.Point.some (-4) 6 hns ≠ 0 ∧
        (WeierstrassCurve.congruentPointAlpha 5 (-4) 6,
          WeierstrassCurve.congruentPointBeta 5 (-4) 6,
          WeierstrassCurve.congruentPointGamma 5 (-4) 6) = (3 / 2, 20 / 3, 41 / 6) := by
  have hrow : (⟨5, 5, 4, 3, 2, 20, 3, 5, 1, 1, 2, 20⟩ : CongruentTableRow).IsCertified :=
    isCertified_of_cert (sqfree_prime (by norm_num))
      (sqfree_prime (by norm_num)) squarefree_one (by norm_num)
  have hsq : Squarefree 5 := hrow.squarefree_n
  have hpos : 0 < 5 := by norm_num
  have hside : Nat.IsCongruentSideRep 5 3 2 20 3 := hrow.isCongruentSideRep
  have hodd : Odd 3 := ⟨1, by norm_num⟩
  have hpq : Nat.IsCongruentPQ 5 5 4 := hrow.isCongruentPQ
  have htoSide : Nat.congruentPQToSide 5 5 4 = (3, 2, 20, 3) :=
    congruentPQToSide_eq_of_cert hpos (by norm_num) (by norm_num)
      hside.coprime_left hside.coprime_right hside.mul_num_eq (by norm_num) (by norm_num)
  have hsymm_sub :
      (Nat.congruentOddSideEquivPQ hsq hpos).symm ⟨(5, 4), hpq⟩ =
        ⟨(3, 2, 20, 3), hside, hodd⟩ := by
    apply Subtype.ext
    rw [Nat.congruentOddSideEquivPQ_symm_apply, htoSide]
  have hfwd_sub :
      Nat.congruentOddSideEquivPQ hsq hpos ⟨(3, 2, 20, 3), hside, hodd⟩ = ⟨(5, 4), hpq⟩ := by
    rw [← hsymm_sub, Equiv.apply_symm_apply]
  have hns := WeierstrassCurve.nonsingular_congruentCurve_five_neg_four_six
  have hne : 2 • WeierstrassCurve.Affine.Point.some (-4) 6 hns ≠ 0 := by
    rw [ne_eq, WeierstrassCurve.two_nsmul_congruentCurve_some_eq_zero_iff two_ne_zero hns]
    norm_num
  exact ⟨hsq, hpos, hside, hodd, hpq,
    congrArg Subtype.val hfwd_sub,
    congrArg Subtype.val hsymm_sub,
    ⟨hsq, squarefree_one, by norm_num, by norm_num, by norm_num⟩,
    hns, hne, WeierstrassCurve.congruentPointSides_five_neg_four_six⟩

/-- Joint high-height intended-domain witness for $N = 47$ (height $98{,}589{,}785$):
verifies simultaneously that $47$ is square-free,
$(98{,}589{,}785 / 5{,}773{,}608,\; 11{,}547{,}216 / 2{,}097{,}655)$ is a reduced side
representation of area $47$ with odd numerator $98{,}589{,}785$,
$(14{,}561{,}856,\; 2{,}289{,}169)$ is the Euclid parameter pair matched in both directions by
`Nat.congruentOddSideEquivPQ`, $P = 1 \cdot 3816^2$ and $Q = 1 \cdot 1513^2$ satisfy
$1 \cdot 1 \mid 47$, and $(16{,}851{,}025 / 261{,}121,\; 47{,}401{,}321{,}680 / 133{,}432{,}831)$
is a non-$2$-torsion rational point on `WeierstrassCurve.congruentCurve ℚ 47` whose duplication
recovers the ordered legs $(11{,}547{,}216 / 2{,}097{,}655,\; 98{,}589{,}785 / 5{,}773{,}608)$. -/
theorem joint_witness_congruent_47 :
    ∃ (hsq : Squarefree 47)
      (hpos : 0 < 47)
      (hside : Nat.IsCongruentSideRep 47 98589785 5773608 11547216 2097655)
      (hodd : Odd 98589785)
      (hpq : Nat.IsCongruentPQ 47 14561856 2289169),
      (Nat.congruentOddSideEquivPQ hsq hpos
          ⟨(98589785, 5773608, 11547216, 2097655), hside, hodd⟩).1 =
        (14561856, 2289169) ∧
      ((Nat.congruentOddSideEquivPQ hsq hpos).symm ⟨(14561856, 2289169), hpq⟩).1 =
        (98589785, 5773608, 11547216, 2097655) ∧
      (Squarefree 1 ∧ 14561856 = 1 * 3816 ^ 2 ∧ 2289169 = 1 * 1513 ^ 2 ∧ 1 * 1 ∣ 47) ∧
      ∃ hns : (WeierstrassCurve.congruentCurve ℚ 47).toAffine.Nonsingular
          (16851025 / 261121) (47401321680 / 133432831),
        2 • WeierstrassCurve.Affine.Point.some
            (16851025 / 261121) (47401321680 / 133432831) hns ≠ 0 ∧
        WeierstrassCurve.congruentPointAlpha 47
            (16851025 / 261121) (47401321680 / 133432831) = 11547216 / 2097655 ∧
        WeierstrassCurve.congruentPointBeta 47
            (16851025 / 261121) (47401321680 / 133432831) = 98589785 / 5773608 := by
  have hrow :
      (⟨47, 14561856, 2289169, 11547216, 2097655, 98589785, 5773608,
        1, 3816, 1, 1513, 98589785⟩ : CongruentTableRow).IsCertified :=
    isCertified_of_cert (sqfree_prime (by norm_num))
      squarefree_one squarefree_one (by norm_num)
  have hsq : Squarefree 47 := hrow.squarefree_n
  have hpos : 0 < 47 := by norm_num
  have hside : Nat.IsCongruentSideRep 47 98589785 5773608 11547216 2097655 :=
    hrow.isCongruentSideRep.symm
  have hodd : Odd 98589785 := ⟨49294892, by norm_num⟩
  have hpq : Nat.IsCongruentPQ 47 14561856 2289169 := hrow.isCongruentPQ
  have htoSide : Nat.congruentPQToSide 47 14561856 2289169 =
      (98589785, 5773608, 11547216, 2097655) :=
    congruentPQToSide_eq_of_cert hpos (by norm_num) (by norm_num)
      hside.coprime_left hside.coprime_right hside.mul_num_eq (by norm_num) (by norm_num)
  have hsymm_sub :
      (Nat.congruentOddSideEquivPQ hsq hpos).symm ⟨(14561856, 2289169), hpq⟩ =
        ⟨(98589785, 5773608, 11547216, 2097655), hside, hodd⟩ := by
    apply Subtype.ext
    rw [Nat.congruentOddSideEquivPQ_symm_apply, htoSide]
  have hfwd_sub :
      Nat.congruentOddSideEquivPQ hsq hpos
          ⟨(98589785, 5773608, 11547216, 2097655), hside, hodd⟩ =
        ⟨(14561856, 2289169), hpq⟩ := by
    rw [← hsymm_sub, Equiv.apply_symm_apply]
  have hns : (WeierstrassCurve.congruentCurve ℚ 47).toAffine.Nonsingular
      (16851025 / 261121) (47401321680 / 133432831) := by
    rw [WeierstrassCurve.congruentCurve_nonsingular_iff two_ne_zero (by norm_num)]
    norm_num
  have hne : 2 • WeierstrassCurve.Affine.Point.some
      (16851025 / 261121) (47401321680 / 133432831) hns ≠ 0 := by
    rw [ne_eq, WeierstrassCurve.two_nsmul_congruentCurve_some_eq_zero_iff two_ne_zero hns]
    norm_num
  have hα_pt : WeierstrassCurve.congruentPointAlpha 47
      (16851025 / 261121) (47401321680 / 133432831) = 11547216 / 2097655 := by
    rw [WeierstrassCurve.congruentPointAlpha_def]
    norm_num
  have hβ_pt : WeierstrassCurve.congruentPointBeta 47
      (16851025 / 261121) (47401321680 / 133432831) = 98589785 / 5773608 := by
    rw [WeierstrassCurve.congruentPointBeta_def]
    norm_num
  exact ⟨hsq, hpos, hside, hodd, hpq,
    congrArg Subtype.val hfwd_sub,
    congrArg Subtype.val hsymm_sub,
    ⟨squarefree_one, by norm_num, by norm_num, by norm_num⟩,
    hns, hne, hα_pt, hβ_pt⟩

end Papers.arxiv_2106_07373

end
