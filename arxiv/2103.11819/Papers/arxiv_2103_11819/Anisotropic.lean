module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Pomata, "Order, Disorder, and
   Transitions in Decorated AKLT States on Bethe Lattices", arXiv:2103.11819 (v1),
   https://arxiv.org/abs/2103.11819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11819.Interpolating
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.LinearCombination

/-!
# Anisotropic Decorated AKLT Recurrences and Basal-Plane Map

This module formalizes Section 5 of Nicholas Pomata, *Order, Disorder, and Transitions in
Decorated AKLT States on Bethe Lattices* (`arXiv:2103.11819v1`):

- Subgraph-pair sum representations (`anisoPairSumY`, `anisoPairSumZ`, `anisoPairSumXPlus`,
  `anisoPairSumXMinus`) over edge-configuration pairs `(e, e')` (`eq:norm-loops`) and their exact
  reduction to the binomial-factorial bare-vertex recurrences (`anisoBareY`, `anisoBareZ`,
  `anisoBareXPlus`, `anisoBareXMinus`).
- The deformed single-decoration edge step (`a^2 = 2 γ`), preservation of the `z`-reflection
  (`Y = Z`) and `y`-reflection (`X^+ = X^-`) invariant subspaces, and the exact composition
  taking `(anisoBareY, anisoBareZ, anisoBareXPlus, anisoBareXMinus)` to `(anisoY1, anisoX1)`.
- Derivation of the closed-form basal-plane (`x`-polarized) recurrence `g_{γ,z}(V)` (`eq:Vrecur`)
  from the combinatorial sums for `(Y^{(1)}, X^{(1)})` via Vandermonde's identity and the
  binomial theorem.

## Source correspondence

- `anisoEdgePairWeight`, `anisoPairSumY`, `anisoPairSumZ`, `anisoPairSumXPlus`,
  `anisoPairSumXMinus`, `anisoPairSumY_eq`, `anisoPairSumZ_eq`, `anisoPairSumXPlus_eq`,
  `anisoPairSumXMinus_eq`: Section 5, subgraph-pair sums (`eq:norm-loops`) and binomial-factorial
  sums for `(Y_{M+1}, Z_{M+1}, X^+_{M+1}, X^-_{M+1})`.
- `anisoBareY`, `anisoBareZ`, `anisoBareXPlus`, `anisoBareXMinus`, `anisoEdgeStep`,
  `anisoBareZ_eq_anisoBareY_of_symm`, `anisoBareXMinus_eq_anisoBareXPlus_of_symm`,
  `anisoEdge_preserves_symm`: Section 5, unnumbered displays for
  `(Y_{M+1}, Z_{M+1}, X^+_{M+1}, X^-_{M+1})` and `(Y_M^{(1)}, Z_M^{(1)}, X_M^{±(1)})`.
- `anisoBareY_symm_eq`, `anisoBareXMinus_symm_eq`, `anisoEdgeStep_comp_bare_eq`: Section 5,
  bridge from bare-vertex recurrences and single-decoration edge steps to `(Y_{M+1}^{(1)},
  X_{M+1}^{(1)})`.
- `anisoY1`, `anisoX1`, `basalRecurMap`, `aniso_quotient_eq_basalRecurMap`: Section 5,
  unnumbered reduced sums for `Y_{M+1}^{(1)}, X_{M+1}^{(1)}` and `eq:Vrecur`.

## Formalization notes

In Section 5 (unnumbered intermediate quotient for `V_{M+1}^{(1)}`), the numerator and denominator
are printed inverted with `(j + 3) / 2` in place of `(j + 1) / 2`; taking `X_{M+1}^{(1)} /
Y_{M+1}^{(1)}` directly from the preceding display yields `g_{γ,z}(V)` in `eq:Vrecur`.
Counterexamples for Section 4 and Section 5 discrepancies live in
`Papers/arxiv_2103_11819/Errata.lean` and `Papers/arxiv_2103_11819/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2103_11819

open Finset Matrix

/-- Bare-vertex anisotropic `Y_{M+1}` recurrence (Section 5). -/
def anisoBareY (z : ℕ) (Y Z XPlus XMinus : ℝ) : ℝ :=
  ∑ i ∈ range ((z - 1) / 2 + 1),
    ∑ m ∈ Icc i (z - i - 1),
      ((z - 1).choose m : ℝ) * (m.choose i : ℝ) * ((z - m - 1).choose i : ℝ) *
        ((m + 1).factorial : ℝ) * ((z - m - 1).factorial : ℝ) *
        Y ^ (m - i) * Z ^ (z - m - i - 1) * XPlus ^ i * XMinus ^ i

/-- Bare-vertex anisotropic `Z_{M+1}` recurrence (Section 5). -/
def anisoBareZ (z : ℕ) (Y Z XPlus XMinus : ℝ) : ℝ :=
  ∑ i ∈ range ((z - 1) / 2 + 1),
    ∑ m ∈ Icc i (z - i - 1),
      ((z - 1).choose m : ℝ) * (m.choose i : ℝ) * ((z - m - 1).choose i : ℝ) *
        (m.factorial : ℝ) * ((z - m).factorial : ℝ) *
        Y ^ (m - i) * Z ^ (z - m - i - 1) * XPlus ^ i * XMinus ^ i

/-- Bare-vertex anisotropic `X^+_{M+1}` recurrence (Section 5). -/
def anisoBareXPlus (z : ℕ) (Y Z XPlus XMinus : ℝ) : ℝ :=
  ∑ i ∈ range (z / 2),
    ∑ m ∈ Icc i (z - i - 2),
      ((z - 1).choose m : ℝ) * (m.choose i : ℝ) * ((z - m - 1).choose (i + 1) : ℝ) *
        ((m + 1).factorial : ℝ) * ((z - m - 1).factorial : ℝ) *
        Y ^ (m - i) * Z ^ (z - m - i - 2) * XPlus ^ i * XMinus ^ (i + 1)

/-- Bare-vertex anisotropic `X^-_{M+1}` recurrence (Section 5). -/
def anisoBareXMinus (z : ℕ) (Y Z XPlus XMinus : ℝ) : ℝ :=
  ∑ i ∈ range (z / 2),
    ∑ m ∈ Icc (i + 1) (z - i - 1),
      ((z - 1).choose m : ℝ) * (m.choose (i + 1) : ℝ) * ((z - m - 1).choose i : ℝ) *
        (m.factorial : ℝ) * ((z - m).factorial : ℝ) *
        Y ^ (m - i - 1) * Z ^ (z - m - i - 1) * XPlus ^ (i + 1) * XMinus ^ i

/-- Deformed single-decoration edge transformation (`a^2 = 2 γ`) on `(Y, Z, X^+, X^-)`
(Section 5). -/
def anisoEdgeStep (γ Y Z XPlus XMinus : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (2 * Y + 2 * γ * Z, 2 * γ * Y + 2 * Z, 2 * γ * XMinus, 2 * γ * XPlus)

/-- The deformed single-decoration edge step preserves `z`-reflection symmetry `Y = Z` and
`y`-reflection symmetry `X^+ = X^-` (Section 5). -/
theorem anisoEdge_preserves_symm (γ Y X : ℝ) :
    let step := anisoEdgeStep γ Y Y X X
    step.1 = step.2.1 ∧ step.2.2.1 = step.2.2.2 := by
  dsimp only [anisoEdgeStep]
  exact ⟨by ring, rfl⟩

/-- Bare-vertex anisotropic step preserves `Y = Z` when `Y = Z` and `X^+ = X^-` (Section 5). -/
theorem anisoBareZ_eq_anisoBareY_of_symm (z : ℕ) (Y X : ℝ) :
    anisoBareZ z Y Y X X = anisoBareY z Y Y X X := by
  unfold anisoBareZ anisoBareY
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ≤ z - i - 1
  · refine sum_bij (fun m _ ↦ z - i - 1 - (m - i)) ?_ ?_ ?_ ?_
    · intro m hm; rw [mem_Icc] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ h; rw [mem_Icc] at hm₁ hm₂; omega
    · intro m' hm'; rw [mem_Icc] at hm'
      exact ⟨z - i - 1 - (m' - i), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm; rw [mem_Icc] at hm
      have hfac : ((z - m - 1 + 1).factorial : ℝ) = ((z - m).factorial : ℝ) := by
        by_cases hmz : m < z
        · congr 2; omega
        · obtain ⟨rfl, rfl⟩ : z = 0 ∧ m = 0 := ⟨by omega, by omega⟩; norm_num
      have hch : (z - 1).choose (z - i - 1 - (m - i)) = (z - 1).choose m := by
        rw [show z - i - 1 - (m - i) = z - 1 - m by omega, Nat.choose_symm (by omega)]
      have hY : ∀ (a : ℝ) (b c : ℕ), a * Y ^ b * Y ^ c = a * Y ^ (b + c) :=
        fun a b c ↦ by rw [mul_assoc, ← pow_add]
      rw [hch, show z - i - 1 - (m - i) = z - m - 1 by omega, hfac,
        show z - (z - m - 1) - 1 = m by omega, hY, hY,
        show z - m - 1 - i + (z - (z - m - 1) - i - 1) = m - i + (z - m - i - 1) by omega]
      ring
  · simp [Icc_eq_empty (by omega : ¬i ≤ z - i - 1)]

/-- Bare-vertex anisotropic step preserves `X^+ = X^-` when `Y = Z` and `X^+ = X^-` (Section 5). -/
theorem anisoBareXMinus_eq_anisoBareXPlus_of_symm (z : ℕ) (Y X : ℝ) :
    anisoBareXMinus z Y Y X X = anisoBareXPlus z Y Y X X := by
  unfold anisoBareXMinus anisoBareXPlus
  refine sum_congr rfl fun i hi_range ↦ ?_
  rw [mem_range] at hi_range
  by_cases hi : i + 1 ≤ z - i - 1
  · refine sum_bij (fun m _ ↦ z - 1 - m) ?_ ?_ ?_ ?_
    · intro m hm; rw [mem_Icc] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ h; rw [mem_Icc] at hm₁ hm₂; omega
    · intro m' hm'; rw [mem_Icc] at hm'
      exact ⟨z - 1 - m', mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm; rw [mem_Icc] at hm
      have hfac : ((z - m - 1 + 1).factorial : ℝ) = ((z - m).factorial : ℝ) := by
        by_cases hmz : m < z
        · congr 2; omega
        · obtain ⟨rfl, rfl⟩ : z = 0 ∧ m = 0 := ⟨by omega, by omega⟩; norm_num
      have hY : ∀ (a : ℝ) (b c : ℕ), a * Y ^ b * Y ^ c = a * Y ^ (b + c) :=
        fun a b c ↦ by rw [mul_assoc, ← pow_add]
      rw [Nat.choose_symm (by omega : m ≤ z - 1), show z - 1 - m = z - m - 1 by omega, hfac,
        show z - (z - m - 1) - 1 = m by omega, hY, hY,
        show z - m - 1 - i + (z - (z - m - 1) - i - 2) = m - i - 1 + (z - m - i - 1) by omega]
      ring
  · simp [Icc_eq_empty (by omega : ¬i + 1 ≤ z - i - 1), Icc_eq_empty (by omega : ¬i ≤ z - i - 2)]

/-- Reduced combinatorial sum for `Y_{M+1}^{(1)}` in the `y`- and `z`-symmetric subspace
`Y = Z, X^+ = X^-` (Section 5). -/
def anisoY1 (γ : ℝ) (z : ℕ) (Y1 X1 : ℝ) : ℝ :=
  2 * (1 + γ) * ((z - 1).factorial : ℝ) *
    ∑ i ∈ range ((z - 1) / 2 + 1),
      ((i : ℝ) + 1) * Y1 ^ (z - 2 * i - 1) * X1 ^ (2 * i) *
        ∑ m ∈ Icc i (z - i - 1),
          ((m + 1).choose (i + 1) : ℝ) * ((z - m - 1).choose i : ℝ)

/-- Reduced combinatorial sum for `X_{M+1}^{(1)}` in the `y`- and `z`-symmetric subspace
`Y = Z, X^+ = X^-` (Section 5). -/
def anisoX1 (γ : ℝ) (z : ℕ) (Y1 X1 : ℝ) : ℝ :=
  2 * γ * ((z - 1).factorial : ℝ) *
    ∑ i ∈ range (z / 2),
      ((i : ℝ) + 1) * Y1 ^ (z - 2 * i - 2) * X1 ^ (2 * i + 1) *
        ∑ m ∈ Icc (i + 1) (z - i - 1),
          (m.choose (i + 1) : ℝ) * ((z - m).choose (i + 1) : ℝ)

/-- Closed-form basal-plane (`x`-polarized) recurrence map `g_{γ,z}(V)` (`eq:Vrecur`). -/
noncomputable def basalRecurMap (γ : ℝ) (z : ℕ) (V : ℝ) : ℝ :=
  (γ / (1 + γ)) *
    (((V * (z : ℝ) - 1) * (1 + V) ^ z + (1 + V * (z : ℝ)) * (1 - V) ^ z) /
      (V * ((z : ℝ) + 1) * ((1 + V) ^ z - (1 - V) ^ z)))

lemma basalRecurMap_def (γ : ℝ) (z : ℕ) (V : ℝ) : basalRecurMap γ z V =
    (γ / (1 + γ)) * (((V * (z : ℝ) - 1) * (1 + V) ^ z + (1 + V * (z : ℝ)) * (1 - V) ^ z) /
      (V * ((z : ℝ) + 1) * ((1 + V) ^ z - (1 - V) ^ z))) := rfl

private lemma hockey_stick_choose (a n : ℕ) :
    ∑ k ∈ range (n + 1), (k + a).choose a = (n + a + 1).choose (a + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, show m + 1 + a = m + a + 1 by omega, add_comm]
    exact (Nat.choose_succ_succ (m + a + 1) a).symm

private lemma vandermonde_range_choose (a b n : ℕ) :
    ∑ k ∈ range (n + 1), (k + a).choose a * (n - k + b).choose b =
      (n + a + b + 1).choose (a + b + 1) := by
  induction b generalizing n with
  | zero => simpa using hockey_stick_choose a n
  | succ b ihb =>
    induction n with
    | zero => simp
    | succ m ihn =>
      have hterm : ∑ k ∈ range (m + 1 + 1), (k + a).choose a * (m + 1 - k + (b + 1)).choose (b +
        1) =
          (∑ k ∈ range (m + 1 + 1), (k + a).choose a * (m + 1 - k + b).choose b) +
            ∑ k ∈ range (m + 1), (k + a).choose a * (m - k + (b + 1)).choose (b + 1) := by
        rw [sum_range_succ (fun k ↦ (k + a).choose a * (m + 1 - k + (b + 1)).choose (b + 1)),
          Nat.sub_self, zero_add, Nat.choose_self, mul_one,
          sum_range_succ (fun k ↦ (k + a).choose a * (m + 1 - k + b).choose b),
          Nat.sub_self, zero_add, Nat.choose_self, mul_one]
        suffices ∑ k ∈ range (m + 1), (k + a).choose a * (m + 1 - k + (b + 1)).choose (b + 1) =
            (∑ k ∈ range (m + 1), (k + a).choose a * (m + 1 - k + b).choose b) +
              ∑ k ∈ range (m + 1), (k + a).choose a * (m - k + (b + 1)).choose (b + 1) by omega
        rw [← sum_add_distrib]
        refine sum_congr rfl fun k hk ↦ ?_
        rw [mem_range] at hk
        rw [show m + 1 - k + (b + 1) = (m + 1 - k + b) + 1 by omega, Nat.choose_succ_succ,
          show m + 1 - k + b = m - k + (b + 1) by omega, mul_add]
      rw [hterm, ihb (m + 1), ihn, show m + 1 + a + b + 1 = m + a + b + 2 by omega,
        show m + a + (b + 1) + 1 = m + a + b + 2 by omega,
        show a + (b + 1) + 1 = (a + b + 1) + 1 by omega,
        show m + 1 + a + (b + 1) + 1 = (m + a + b + 2) + 1 by omega]
      exact (Nat.choose_succ_succ (m + a + b + 2) (a + b + 1)).symm

private lemma vandermonde_Icc_even (z i : ℕ) (hi : 2 * i + 1 ≤ z) :
    ∑ m ∈ Icc i (z - i - 1), (m + 1).choose (i + 1) * (z - m - 1).choose i =
      (z + 1).choose (2 * i + 2) := by
  trans ∑ k ∈ range (z - 2 * i), (k + (i + 1)).choose (i + 1) * (z - 2 * i - 1 - k + i).choose i
  · refine sum_bij (fun m _ ↦ m - i) ?_ ?_ ?_ ?_
    · intro m hm; rw [mem_Icc] at hm; exact mem_range.mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ h; rw [mem_Icc] at hm₁ hm₂; omega
    · intro k hk; rw [mem_range] at hk; exact ⟨k + i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm; rw [mem_Icc] at hm
      rw [show m - i + (i + 1) = m + 1 by omega, show z - 2 * i - 1 - (m - i) + i =
        z - m - 1 by omega]
  · rw [show z - 2 * i = (z - 2 * i - 1) + 1 by omega]
    exact (vandermonde_range_choose (i + 1) i (z - 2 * i - 1)).trans (by congr 1 <;> omega)

private lemma vandermonde_Icc_odd (z i : ℕ) (hi : 2 * i + 2 ≤ z) :
    ∑ m ∈ Icc (i + 1) (z - i - 1), m.choose (i + 1) * (z - m).choose (i + 1) =
      (z + 1).choose (2 * i + 3) := by
  trans ∑ k ∈ range (z - 2 * i - 1),
      (k + (i + 1)).choose (i + 1) * (z - 2 * i - 2 - k + (i + 1)).choose (i + 1)
  · refine sum_bij (fun m _ ↦ m - (i + 1)) ?_ ?_ ?_ ?_
    · intro m hm; rw [mem_Icc] at hm; exact mem_range.mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ h; rw [mem_Icc] at hm₁ hm₂; omega
    · intro k hk; rw [mem_range] at hk
      exact ⟨k + i + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm; rw [mem_Icc] at hm
      rw [show m - (i + 1) + (i + 1) = m by omega,
        show z - 2 * i - 2 - (m - (i + 1)) + (i + 1) = z - m by omega]
  · rw [show z - 2 * i - 1 = (z - 2 * i - 2) + 1 by omega]
    exact (vandermonde_range_choose (i + 1) (i + 1) (z - 2 * i - 2)).trans (by congr 1 <;> omega)

private lemma succ_mul_choose_succ (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero => cases k with | zero => simp | succ j => simp [Nat.choose_eq_zero_of_lt]
  | succ m ih =>
    cases k with
    | zero => simp
    | succ j =>
      rw [Nat.choose_succ_succ (m + 1) (j + 1), mul_add]
      have h1 : (j + 1 + 1) * (m + 1).choose (j + 1) =
          (j + 1) * (m + 1).choose (j + 1) + (m + 1).choose (j + 1) := by ring
      have h2 := ih j; have h3 := ih (j + 1)
      have hpas := Nat.choose_succ_succ m j
      nlinarith

private lemma choose_mul_even_id (z i : ℕ) :
    2 * (((i : ℝ) + 1) * ((z + 1).choose (2 * i + 2) : ℝ)) =
      ((z : ℝ) + 1) * (z.choose (2 * i + 1) : ℝ) := by
  have hcast : ((2 * i + 2 : ℕ) : ℝ) * ((z + 1).choose (2 * i + 2) : ℝ) =
      ((z + 1 : ℕ) : ℝ) * (z.choose (2 * i + 1) : ℝ) := by
    exact_mod_cast (by simpa [Nat.add_assoc] using succ_mul_choose_succ z (2 * i + 1))
  push_cast at hcast; linarith

private lemma choose_mul_odd_id (z i : ℕ) :
    2 * (((i : ℝ) + 1) * ((z + 1).choose (2 * i + 3) : ℝ)) =
      ((z : ℝ) + 1) * (z.choose (2 * i + 2) : ℝ) - ((z + 1).choose (2 * i + 3) : ℝ) := by
  have hcast : ((2 * i + 3 : ℕ) : ℝ) * ((z + 1).choose (2 * i + 3) : ℝ) =
      ((z + 1 : ℕ) : ℝ) * (z.choose (2 * i + 2) : ℝ) := by
    exact_mod_cast (by simpa [Nat.add_assoc] using succ_mul_choose_succ z (2 * i + 2))
  push_cast at hcast; linarith

private lemma odd_binomial_sum {z : ℕ} (hz : 1 ≤ z) (V : ℝ) :
    2 * ∑ i ∈ range ((z - 1) / 2 + 1), (z.choose (2 * i + 1) : ℝ) * V ^ (2 * i + 1) =
      (1 + V) ^ z - (1 - V) ^ z := by
  have hplus : (1 + V) ^ z = ∑ k ∈ range (z + 1), (z.choose k : ℝ) * V ^ k := by
    rw [add_comm, add_pow]; exact sum_congr rfl fun k _ ↦ by simp [mul_comm]
  have hminus : (1 - V) ^ z = ∑ k ∈ range (z + 1), (z.choose k : ℝ) * (-V) ^ k := by
    rw [sub_eq_add_neg, add_comm, add_pow]; exact sum_congr rfl fun k _ ↦ by simp [mul_comm]
  rw [hplus, hminus, ← sum_sub_distrib, ← sum_filter_add_sum_filter_not (range (z + 1)) Odd,
    sum_eq_zero (s := (range (z + 1)).filter (fun k ↦ ¬Odd k)) (fun k hk ↦ by
      rw [mem_filter, Nat.not_odd_iff_even] at hk; rw [hk.2.neg_pow, sub_self]), add_zero, mul_sum]
  refine sum_bij (fun i _ ↦ 2 * i + 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_range] at hi; exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨i, rfl⟩⟩
  · intro _ _ _ _ h; omega
  · intro k hk; rw [mem_filter, mem_range] at hk; obtain ⟨i, rfl⟩ := hk.2
    exact ⟨i, mem_range.mpr (by omega), rfl⟩
  · intro i _; rw [Odd.neg_pow ⟨i, rfl⟩]; ring

private lemma even_binomial_sum (z : ℕ) (V : ℝ) :
    2 * ∑ i ∈ range (z / 2 + 1), (z.choose (2 * i) : ℝ) * V ^ (2 * i) =
      (1 + V) ^ z + (1 - V) ^ z := by
  have hplus : (1 + V) ^ z = ∑ k ∈ range (z + 1), (z.choose k : ℝ) * V ^ k := by
    rw [add_comm, add_pow]; exact sum_congr rfl fun k _ ↦ by simp [mul_comm]
  have hminus : (1 - V) ^ z = ∑ k ∈ range (z + 1), (z.choose k : ℝ) * (-V) ^ k := by
    rw [sub_eq_add_neg, add_comm, add_pow]; exact sum_congr rfl fun k _ ↦ by simp [mul_comm]
  rw [hplus, hminus, ← sum_add_distrib, ← sum_filter_add_sum_filter_not (range (z + 1)) Even,
    sum_eq_zero (s := (range (z + 1)).filter (fun k ↦ ¬Even k)) (fun k hk ↦ by
      rw [mem_filter, Nat.not_even_iff_odd] at hk; rw [hk.2.neg_pow]; ring), add_zero, mul_sum]
  refine sum_bij (fun i _ ↦ 2 * i) ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_range] at hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨i, by omega⟩⟩
  · intro _ _ _ _ h; omega
  · intro k hk; rw [mem_filter, mem_range] at hk; obtain ⟨i, rfl⟩ := hk.2
    exact ⟨i, mem_range.mpr (by omega), by omega⟩
  · intro i _; rw [Even.neg_pow ⟨i, two_mul i⟩]; ring

/-- Exact closed-form evaluation of `anisoY1` for `z ≥ 1`, `Y1 ≠ 0`, and `V ≠ 0` (Section 5). -/
theorem anisoY1_closed_form (γ : ℝ) {z : ℕ} (hz : 1 ≤ z) (Y1 : ℝ) {V : ℝ} (hV : V ≠ 0) :
    anisoY1 γ z Y1 (V * Y1) =
      2 * (1 + γ) * ((z - 1).factorial : ℝ) * Y1 ^ (z - 1) *
        (((z : ℝ) + 1) * ((1 + V) ^ z - (1 - V) ^ z) / (4 * V)) := by
  unfold anisoY1
  rw [← mul_div_assoc, eq_div_iff (mul_ne_zero (by norm_num) hV)]
  have hterm :
      ∑ i ∈ range ((z - 1) / 2 + 1),
        4 * V * (((i : ℝ) + 1) * Y1 ^ (z - 2 * i - 1) * (V * Y1) ^ (2 * i) *
          ∑ m ∈ Icc i (z - i - 1),
            ((m + 1).choose (i + 1) : ℝ) * ((z - m - 1).choose i : ℝ)) =
      Y1 ^ (z - 1) * ((z : ℝ) + 1) *
        (2 * ∑ i ∈ range ((z - 1) / 2 + 1), (z.choose (2 * i + 1) : ℝ) * V ^ (2 * i + 1)) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    have hv : ∑ m ∈ Icc i (z - i - 1),
        ((m + 1).choose (i + 1) : ℝ) * ((z - m - 1).choose i : ℝ) =
        ((z + 1).choose (2 * i + 2) : ℝ) := by
      exact_mod_cast vandermonde_Icc_even z i (by omega)
    have hYp : Y1 ^ (z - 2 * i - 1) * (V * Y1) ^ (2 * i) = Y1 ^ (z - 1) * V ^ (2 * i) := by
      rw [mul_pow, ← mul_assoc, mul_right_comm _ (V ^ (2 * i)), ← pow_add,
        show z - 2 * i - 1 + 2 * i = z - 1 by omega]
    rw [hv, mul_assoc ((i : ℝ) + 1), hYp, pow_succ]
    linear_combination 2 * Y1 ^ (z - 1) * V ^ (2 * i + 1) * choose_mul_even_id z i
  rw [mul_right_comm _ _ (4 * V), mul_assoc _ (4 * V), mul_sum, hterm, odd_binomial_sum hz]; ring

/-- Exact closed-form evaluation of `anisoX1` for `z ≥ 1` and `V ≠ 0` (Section 5). -/
theorem anisoX1_closed_form (γ : ℝ) {z : ℕ} (hz : 1 ≤ z) (Y1 : ℝ) {V : ℝ} (hV : V ≠ 0) :
    anisoX1 γ z Y1 (V * Y1) =
      2 * γ * ((z - 1).factorial : ℝ) * Y1 ^ (z - 1) *
        (((V * (z : ℝ) - 1) * (1 + V) ^ z + (1 + V * (z : ℝ)) * (1 - V) ^ z) / (4 * V ^ 2)) := by
  unfold anisoX1
  rw [← mul_div_assoc, eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hV))]
  have hterm :
      4 * V ^ 2 * ∑ i ∈ range (z / 2),
        ((i : ℝ) + 1) * Y1 ^ (z - 2 * i - 2) * (V * Y1) ^ (2 * i + 1) *
          ∑ m ∈ Icc (i + 1) (z - i - 1),
            (m.choose (i + 1) : ℝ) * ((z - m).choose (i + 1) : ℝ) =
      Y1 ^ (z - 1) *
        (V * ((z : ℝ) + 1) *
          (2 * ∑ i ∈ range (z / 2), (z.choose (2 * i + 2) : ℝ) * V ^ (2 * i + 2)) -
          (2 * ∑ i ∈ range (z / 2), ((z + 1).choose (2 * i + 3) : ℝ) * V ^ (2 * i + 3))) := by
    rw [mul_sum, mul_sub, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    have hv : ∑ m ∈ Icc (i + 1) (z - i - 1),
        (m.choose (i + 1) : ℝ) * ((z - m).choose (i + 1) : ℝ) =
        ((z + 1).choose (2 * i + 3) : ℝ) := by
      exact_mod_cast vandermonde_Icc_odd z i (by omega)
    have hYp :
        Y1 ^ (z - 2 * i - 2) * (V * Y1) ^ (2 * i + 1) = Y1 ^ (z - 1) * V ^ (2 * i + 1) := by
      rw [mul_pow, ← mul_assoc, mul_right_comm _ (V ^ (2 * i + 1)), ← pow_add,
        show z - 2 * i - 2 + (2 * i + 1) = z - 1 by omega]
    rw [hv, mul_assoc ((i : ℝ) + 1), hYp]
    have hp2 : V ^ 2 * V ^ (2 * i + 1) = V ^ (2 * i + 3) := by rw [← pow_add]; congr 1; omega
    have hp3 : V ^ (2 * i + 3) = V * V ^ (2 * i + 2) := by rw [pow_succ]; ring
    linear_combination 2 * Y1 ^ (z - 1) * V ^ (2 * i + 3) * choose_mul_odd_id z i +
      4 * ((i : ℝ) + 1) * ((z + 1).choose (2 * i + 3) : ℝ) * Y1 ^ (z - 1) * hp2 +
      2 * ((z : ℝ) + 1) * (z.choose (2 * i + 2) : ℝ) * Y1 ^ (z - 1) * hp3
  have heven_tail :
      ∑ i ∈ range (z / 2), (z.choose (2 * i + 2) : ℝ) * V ^ (2 * i + 2) =
        (∑ i ∈ range (z / 2 + 1), (z.choose (2 * i) : ℝ) * V ^ (2 * i)) - 1 := by
    rw [sum_range_succ']; simp [show ∀ k, 2 * (k + 1) = 2 * k + 2 by intro; omega]
  have hodd_tail :
      ∑ i ∈ range (z / 2), ((z + 1).choose (2 * i + 3) : ℝ) * V ^ (2 * i + 3) =
        (∑ i ∈ range (z / 2 + 1), ((z + 1).choose (2 * i + 1) : ℝ) * V ^ (2 * i + 1)) -
          ((z : ℝ) + 1) * V := by
    rw [sum_range_succ']
    simp [Nat.choose_one_right, add_comm, show ∀ x, 1 + 2 * (x + 1) = 2 * x + 3 by intro; omega]
  have h_odd_z1 : ((z + 1 - 1) / 2 + 1) = z / 2 + 1 := by omega
  rw [mul_right_comm _ _ (4 * V ^ 2), mul_assoc _ (4 * V ^ 2), hterm, heven_tail, hodd_tail,
    show 2 * ((∑ i ∈ range (z / 2 + 1), (z.choose (2 * i) : ℝ) * V ^ (2 * i)) - 1) =
      (2 * ∑ i ∈ range (z / 2 + 1), (z.choose (2 * i) : ℝ) * V ^ (2 * i)) - 2 by ring,
    even_binomial_sum z V,
    show 2 * ((∑ i ∈ range (z / 2 + 1), ((z + 1).choose (2 * i + 1) : ℝ) * V ^ (2 * i + 1)) -
      ((z : ℝ) + 1) * V) =
      (2 * ∑ i ∈ range (((z + 1) - 1) / 2 + 1),
        ((z + 1).choose (2 * i + 1) : ℝ) * V ^ (2 * i + 1)) - 2 * ((z : ℝ) + 1) * V by
      rw [h_odd_z1]; ring,
    odd_binomial_sum (by omega : 1 ≤ z + 1) V, pow_succ (1 + V) z, pow_succ (1 - V) z]; ring

/-- Exact quotient theorem `X_{M+1}^{(1)} / Y_{M+1}^{(1)} = g_{\gamma,z}(V)` (`eq:Vrecur`). -/
theorem aniso_quotient_eq_basalRecurMap {γ : ℝ} (hγ : γ ≠ -1) {z : ℕ} (hz : 1 ≤ z)
    {Y1 V : ℝ} (hY1 : Y1 ≠ 0) (hV : V ≠ 0)
    (hodd : (1 + V) ^ z - (1 - V) ^ z ≠ 0) :
    anisoX1 γ z Y1 (V * Y1) / anisoY1 γ z Y1 (V * Y1) = basalRecurMap γ z V := by
  rw [anisoX1_closed_form γ hz Y1 hV, anisoY1_closed_form γ hz Y1 hV, basalRecurMap_def]
  have h1γ : 1 + γ ≠ 0 := fun h0 ↦ hγ (by linarith)
  have hfac : ((z - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hYp : Y1 ^ (z - 1) ≠ 0 := pow_ne_zero _ hY1
  have hz1 : (z : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h1γ, hfac, hYp, hz1, hV, hodd]

/-! ### Bridge from Bare-Vertex Recurrences and Edge Steps to `(Y^{(1)}, X^{(1)})` -/

/-- Exact bridge from `anisoBareY` to `anisoY1` in the symmetric subspace `Y = Z`, `X^+ = X^-`
for `z ≥ 1` (Section 5). -/
theorem anisoBareY_symm_eq {z : ℕ} (hz : 1 ≤ z) (γ Y X : ℝ) :
    2 * (1 + γ) * anisoBareY z Y Y X X = anisoY1 γ z Y X := by
  unfold anisoBareY anisoY1
  rw [mul_assoc (2 * (1 + γ)), mul_sum (range ((z - 1) / 2 + 1)) _ ((z - 1).factorial : ℝ)]
  refine congr_arg _ (sum_congr rfl fun i hi ↦ ?_)
  rw [mem_range] at hi; rw [mul_sum, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [mem_Icc] at hm
  have hnat : (z - 1).choose m * m.choose i * (z - m - 1).choose i * (m + 1).factorial *
      (z - m - 1).factorial =
      (z - 1).factorial * (i + 1) * (m + 1).choose (i + 1) * (z - m - 1).choose i := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity :
      0 < m.factorial * (z - m - 1).factorial * (i + 1) * i.factorial * (m - i).factorial)
    have hc1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ z - 1 by omega)
    have hc2 := Nat.choose_mul_factorial_mul_factorial hm.1
    have hc3 := Nat.choose_mul_factorial_mul_factorial (show i + 1 ≤ m + 1 by omega)
    rw [show z - 1 - m = z - m - 1 by omega] at hc1
    rw [show m + 1 - (i + 1) = m - i by omega, Nat.factorial_succ i] at hc3
    calc
      _ = ((z - 1).choose m * m.factorial * (z - m - 1).factorial) *
            (m.choose i * i.factorial * (m - i).factorial) *
            (i + 1) * (z - m - 1).choose i * (m + 1).factorial * (z - m - 1).factorial := by ring
      _ = (z - 1).factorial * (i + 1) *
            ((m + 1).choose (i + 1) * ((i + 1) * i.factorial) * (m - i).factorial) *
            (z - m - 1).choose i * m.factorial * (z - m - 1).factorial := by
          rw [hc1, hc2, hc3]; ring
      _ = _ := by ring
  have hcast : ((z - 1).choose m : ℝ) * (m.choose i : ℝ) * ((z - m - 1).choose i : ℝ) *
      ((m + 1).factorial : ℝ) * ((z - m - 1).factorial : ℝ) =
      ((z - 1).factorial : ℝ) * ((i : ℝ) + 1) * ((m + 1).choose (i + 1) : ℝ) *
        ((z - m - 1).choose i : ℝ) := by exact_mod_cast hnat
  calc
    _ = (((z - 1).choose m : ℝ) * (m.choose i : ℝ) * ((z - m - 1).choose i : ℝ) *
          ((m + 1).factorial : ℝ) * ((z - m - 1).factorial : ℝ)) *
          (Y ^ (m - i) * Y ^ (z - m - i - 1)) * (X ^ i * X ^ i) := by ring
    _ = _ := by
      rw [hcast, ← pow_add, show m - i + (z - m - i - 1) = z - 2 * i - 1 by omega,
        ← pow_add, ← two_mul]; ring

/-- Exact bridge from `anisoBareXMinus` to `anisoX1` in the symmetric subspace `Y = Z`,
`X^+ = X^-` for `z ≥ 1` (Section 5). -/
theorem anisoBareXMinus_symm_eq {z : ℕ} (hz : 1 ≤ z) (γ Y X : ℝ) :
    2 * γ * anisoBareXMinus z Y Y X X = anisoX1 γ z Y X := by
  unfold anisoBareXMinus anisoX1
  rw [mul_assoc (2 * γ), mul_sum (range (z / 2)) _ ((z - 1).factorial : ℝ)]
  refine congr_arg _ (sum_congr rfl fun i hi ↦ ?_)
  rw [mem_range] at hi; rw [mul_sum, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [mem_Icc] at hm
  have hnat : (z - 1).choose m * m.choose (i + 1) * (z - m - 1).choose i * m.factorial *
      (z - m).factorial =
      (z - 1).factorial * (i + 1) * m.choose (i + 1) * (z - m).choose (i + 1) := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity :
      0 < m.factorial * (z - m - 1).factorial * (i + 1) * i.factorial *
        (z - m - i - 1).factorial)
    have hc1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ z - 1 by omega)
    have hc2 := Nat.choose_mul_factorial_mul_factorial (show i ≤ z - m - 1 by omega)
    have hc3 := Nat.choose_mul_factorial_mul_factorial (show i + 1 ≤ z - m by omega)
    rw [show z - 1 - m = z - m - 1 by omega] at hc1
    rw [show z - m - 1 - i = z - m - i - 1 by omega] at hc2
    rw [show z - m - (i + 1) = z - m - i - 1 by omega, Nat.factorial_succ i] at hc3
    calc
      _ = ((z - 1).choose m * m.factorial * (z - m - 1).factorial) *
            ((z - m - 1).choose i * i.factorial * (z - m - i - 1).factorial) *
            (i + 1) * m.choose (i + 1) * m.factorial * (z - m).factorial := by ring
      _ = (z - 1).factorial * (i + 1) * m.choose (i + 1) *
            ((z - m).choose (i + 1) * ((i + 1) * i.factorial) * (z - m - i - 1).factorial) *
            m.factorial * (z - m - 1).factorial := by rw [hc1, hc2, hc3]; ring
      _ = _ := by ring
  have hcast : ((z - 1).choose m : ℝ) * (m.choose (i + 1) : ℝ) * ((z - m - 1).choose i : ℝ) *
      (m.factorial : ℝ) * ((z - m).factorial : ℝ) =
      ((z - 1).factorial : ℝ) * ((i : ℝ) + 1) * (m.choose (i + 1) : ℝ) *
        ((z - m).choose (i + 1) : ℝ) := by exact_mod_cast hnat
  calc
    _ = (((z - 1).choose m : ℝ) * (m.choose (i + 1) : ℝ) * ((z - m - 1).choose i : ℝ) *
          (m.factorial : ℝ) * ((z - m).factorial : ℝ)) *
          (Y ^ (m - i - 1) * Y ^ (z - m - i - 1)) * (X ^ (i + 1) * X ^ i) := by ring
    _ = _ := by
      rw [hcast, ← pow_add, show m - i - 1 + (z - m - i - 1) = z - 2 * i - 2 by omega,
        ← pow_add, show i + 1 + i = 2 * i + 1 by omega]; ring

/-- Composing the single-decoration edge step `anisoEdgeStep` with the bare-vertex recurrences
in the symmetric subspace `Y = Z`, `X^+ = X^-` yields `(anisoY1, anisoY1, anisoX1, anisoX1)` for
all `z ≥ 1` (Section 5). -/
theorem anisoEdgeStep_comp_bare_eq {z : ℕ} (hz : 1 ≤ z) (γ Y X : ℝ) :
    anisoEdgeStep γ (anisoBareY z Y Y X X) (anisoBareZ z Y Y X X)
      (anisoBareXPlus z Y Y X X) (anisoBareXMinus z Y Y X X) =
    (anisoY1 γ z Y X, anisoY1 γ z Y X, anisoX1 γ z Y X, anisoX1 γ z Y X) := by
  rw [anisoEdgeStep, anisoBareZ_eq_anisoBareY_of_symm z Y X,
    anisoBareXMinus_eq_anisoBareXPlus_of_symm z Y X]
  have hY : 2 * anisoBareY z Y Y X X + 2 * γ * anisoBareY z Y Y X X = anisoY1 γ z Y X := by
    linear_combination anisoBareY_symm_eq hz γ Y X
  have hX : 2 * γ * anisoBareXPlus z Y Y X X = anisoX1 γ z Y X := by
    rw [← anisoBareXMinus_eq_anisoBareXPlus_of_symm z Y X]; exact anisoBareXMinus_symm_eq hz γ Y X
  rw [hY, hX, show 2 * γ * anisoBareY z Y Y X X + 2 * anisoBareY z Y Y X X = anisoY1 γ z Y X by
    linarith]

/-! ### Subgraph-Pair Sum Derivation (`eq:norm-loops`) -/

/-- Branch weight assigned to an edge-configuration pair `(b, b') ∈ Bool × Bool` in the
subgraph-pair expansion (`eq:norm-loops`, Section 5). -/
def anisoEdgePairWeight (Y Z XPlus XMinus : ℝ) (b b' : Bool) : ℝ :=
  match b, b' with
  | true, true => Y
  | false, false => Z
  | true, false => XPlus
  | false, true => XMinus

/-- Edge-pair weight on `(true, true)` (`eq:norm-loops`). -/
@[simp] theorem anisoEdgePairWeight_true_true (Y Z XPlus XMinus : ℝ) :
    anisoEdgePairWeight Y Z XPlus XMinus true true = Y := rfl

/-- Edge-pair weight on `(false, false)` (`eq:norm-loops`). -/
@[simp] theorem anisoEdgePairWeight_false_false (Y Z XPlus XMinus : ℝ) :
    anisoEdgePairWeight Y Z XPlus XMinus false false = Z := rfl

/-- Edge-pair weight on `(true, false)` (`eq:norm-loops`). -/
@[simp] theorem anisoEdgePairWeight_true_false (Y Z XPlus XMinus : ℝ) :
    anisoEdgePairWeight Y Z XPlus XMinus true false = XPlus := rfl

/-- Edge-pair weight on `(false, true)` (`eq:norm-loops`). -/
@[simp] theorem anisoEdgePairWeight_false_true (Y Z XPlus XMinus : ℝ) :
    anisoEdgePairWeight Y Z XPlus XMinus false true = XMinus := rfl

/-- Subgraph-pair sum representation of `Y_{M+1}` over edge pairs `(e, e')` (`eq:norm-loops`,
Section 5). -/
def anisoPairSumY (z : ℕ) (Y Z XPlus XMinus : ℝ) : ℝ :=
  ∑ p : (Fin (z - 1) → Bool) × (Fin (z - 1) → Bool),
    if (univ.filter (fun j ↦ p.1 j = true)).card =
        (univ.filter (fun j ↦ p.2 j = true)).card then
      (spinWeight z ((univ.filter (fun j ↦ p.1 j = true)).card + 1) : ℝ) *
        ∏ j : Fin (z - 1), anisoEdgePairWeight Y Z XPlus XMinus (p.1 j) (p.2 j)
    else 0

/-- Subgraph-pair sum representation of `Z_{M+1}` over edge pairs `(e, e')` (`eq:norm-loops`,
Section 5). -/
def anisoPairSumZ (z : ℕ) (Y Z XPlus XMinus : ℝ) : ℝ :=
  ∑ p : (Fin (z - 1) → Bool) × (Fin (z - 1) → Bool),
    if (univ.filter (fun j ↦ p.1 j = true)).card =
        (univ.filter (fun j ↦ p.2 j = true)).card then
      (spinWeight z (univ.filter (fun j ↦ p.1 j = true)).card : ℝ) *
        ∏ j : Fin (z - 1), anisoEdgePairWeight Y Z XPlus XMinus (p.1 j) (p.2 j)
    else 0

/-- Subgraph-pair sum representation of `X^+_{M+1}` over edge pairs `(e, e')` (`eq:norm-loops`,
Section 5). -/
def anisoPairSumXPlus (z : ℕ) (Y Z XPlus XMinus : ℝ) : ℝ :=
  ∑ p : (Fin (z - 1) → Bool) × (Fin (z - 1) → Bool),
    if (univ.filter (fun j ↦ p.1 j = true)).card + 1 =
        (univ.filter (fun j ↦ p.2 j = true)).card then
      (spinWeight z ((univ.filter (fun j ↦ p.1 j = true)).card + 1) : ℝ) *
        ∏ j : Fin (z - 1), anisoEdgePairWeight Y Z XPlus XMinus (p.1 j) (p.2 j)
    else 0

/-- Subgraph-pair sum representation of `X^-_{M+1}` over edge pairs `(e, e')` (`eq:norm-loops`,
Section 5). -/
def anisoPairSumXMinus (z : ℕ) (Y Z XPlus XMinus : ℝ) : ℝ :=
  ∑ p : (Fin (z - 1) → Bool) × (Fin (z - 1) → Bool),
    if (univ.filter (fun j ↦ p.1 j = true)).card =
        (univ.filter (fun j ↦ p.2 j = true)).card + 1 then
      (spinWeight z (univ.filter (fun j ↦ p.1 j = true)).card : ℝ) *
        ∏ j : Fin (z - 1), anisoEdgePairWeight Y Z XPlus XMinus (p.1 j) (p.2 j)
    else 0

private lemma prod_const_of_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ)
    (h : ∀ j ∈ s, f j = c) : (∏ j ∈ s, f j) = c ^ s.card := by
  rw [prod_congr rfl h, prod_const]

private lemma filter_sdiff_card_eq {n : ℕ} (S S' : Finset (Fin n)) :
    S.card + (S' \ S).card = S'.card + (S \ S').card := by
  have h1 := card_union_of_disjoint (disjoint_sdiff_inter (s := S) (t := S'))
  have h2 := card_union_of_disjoint (disjoint_sdiff_inter (s := S') (t := S))
  rw [sdiff_union_inter] at h1 h2; rw [inter_comm] at h2; omega

private lemma prod_anisoEdgePairWeight_eq {n : ℕ} (p : (Fin n → Bool) × (Fin n → Bool))
    (Y Z XPlus XMinus : ℝ) :
    let S := univ.filter (fun j ↦ p.1 j = true)
    let S' := univ.filter (fun j ↦ p.2 j = true)
    (∏ j : Fin n, anisoEdgePairWeight Y Z XPlus XMinus (p.1 j) (p.2 j)) =
      Y ^ (S.card - (S \ S').card) * Z ^ (n - S.card - (S' \ S).card) *
        XPlus ^ (S \ S').card * XMinus ^ (S' \ S).card := by
  dsimp only
  set S := univ.filter (fun j ↦ p.1 j = true); set S' := univ.filter (fun j ↦ p.2 j = true)
  have hsubB : S' \ S ⊆ Sᶜ := fun j hj ↦ mem_compl.mpr (mem_sdiff.mp hj).2
  have hS : (∏ j ∈ S, anisoEdgePairWeight Y Z XPlus XMinus (p.1 j) (p.2 j)) =
      (∏ j ∈ S \ S', anisoEdgePairWeight Y Z XPlus XMinus (p.1 j) (p.2 j)) *
        ∏ j ∈ S ∩ S', anisoEdgePairWeight Y Z XPlus XMinus (p.1 j) (p.2 j) := by
    conv_lhs => rw [← sdiff_union_inter S S']; exact prod_union (disjoint_sdiff_inter (s := S) (t :=
      S'))
  have hSc : (∏ j ∈ Sᶜ, anisoEdgePairWeight Y Z XPlus XMinus (p.1 j) (p.2 j)) =
      (∏ j ∈ S' \ S, anisoEdgePairWeight Y Z XPlus XMinus (p.1 j) (p.2 j)) *
        ∏ j ∈ Sᶜ \ (S' \ S), anisoEdgePairWeight Y Z XPlus XMinus (p.1 j) (p.2 j) := by
    conv_lhs => rw [← union_sdiff_of_subset hsubB]; exact prod_union disjoint_sdiff
  rw [← prod_mul_prod_compl S, hS, hSc,
    prod_const_of_eq (S \ S') _ XPlus fun j hj ↦ by
      rw [mem_sdiff, mem_filter, mem_filter] at hj
      simp [hj.1.2, Bool.eq_false_iff.mpr fun h ↦ hj.2 ⟨mem_univ j, h⟩],
    prod_const_of_eq (S ∩ S') _ Y fun j hj ↦ by
      rw [mem_inter, mem_filter, mem_filter] at hj; simp [hj.1.2, hj.2.2],
    prod_const_of_eq (S' \ S) _ XMinus fun j hj ↦ by
      rw [mem_sdiff, mem_filter, mem_filter] at hj
      simp [Bool.eq_false_iff.mpr fun h ↦ hj.2 ⟨mem_univ j, h⟩, hj.1.2],
    prod_const_of_eq (Sᶜ \ (S' \ S)) _ Z fun j hj ↦ by
      rw [mem_sdiff, mem_compl, mem_sdiff, mem_filter, mem_filter] at hj
      simp [Bool.eq_false_iff.mpr fun h ↦ hj.1 ⟨mem_univ j, h⟩,
        Bool.eq_false_iff.mpr fun h ↦ hj.2 ⟨⟨mem_univ j, h⟩, hj.1⟩]]
  have h1 : (S ∩ S').card = S.card - (S \ S').card := by
    have hu := card_union_of_disjoint (disjoint_sdiff_inter (s := S) (t := S'))
    rw [sdiff_union_inter] at hu; omega
  have h2 : (Sᶜ \ (S' \ S)).card = n - S.card - (S' \ S).card := by
    rw [card_sdiff_of_subset hsubB, card_compl, Fintype.card_fin]
  rw [h1, h2]; ring

private lemma sum_biUnion_pair {α β γ : Type*} [DecidableEq γ]
    (s : Finset α) (t : α → Finset β) (g : α → β → γ)
    (hg : ∀ a₁ b₁ a₂ b₂, g a₁ b₁ = g a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) (f : γ → ℝ) :
    (∑ x ∈ s.biUnion (fun a ↦ (t a).image (g a)), f x) = ∑ a ∈ s, ∑ b ∈ t a, f (g a b) := by
  rw [sum_biUnion]
  · refine sum_congr rfl fun a _ ↦ sum_image fun b₁ _ b₂ _ h ↦ (hg a b₁ a b₂ h).2
  · intro a₁ _ a₂ _ ha; simp only [Function.onFun, Finset.disjoint_left, mem_image]
    rintro x ⟨b₁, _, rfl⟩ ⟨b₂, _, h⟩; exact ha (hg a₁ b₁ a₂ b₂ h.symm).1

private lemma anisoPairSum_general (n δ₁ δ₂ : ℕ) (hδ : δ₁ + δ₂ ≤ 1) (w : ℕ → ℝ)
    (Y Z XPlus XMinus : ℝ) :
    (∑ p : (Fin n → Bool) × (Fin n → Bool),
      if (univ.filter (fun j ↦ p.1 j = true)).card + δ₁ =
          (univ.filter (fun j ↦ p.2 j = true)).card + δ₂ then
        w (univ.filter (fun j ↦ p.1 j = true)).card *
          ∏ j : Fin n, anisoEdgePairWeight Y Z XPlus XMinus (p.1 j) (p.2 j)
      else 0) =
    ∑ i ∈ range ((n + 2 - (δ₁ + δ₂)) / 2),
      ∑ m ∈ Icc (i + δ₂) (n - i - δ₁),
        (n.choose m : ℝ) * (m.choose (i + δ₂) : ℝ) * ((n - m).choose (i + δ₁) : ℝ) *
          w m * Y ^ (m - i - δ₂) * Z ^ (n - m - i - δ₁) * XPlus ^ (i + δ₂) * XMinus ^ (i + δ₁) := by
  let P := fun p : (Fin n → Bool) × (Fin n → Bool) ↦
    (univ.filter (fun j ↦ p.1 j = true)).card + δ₁ =
      (univ.filter (fun j ↦ p.2 j = true)).card + δ₂
  let term : ℕ → ℕ → ℝ := fun i m ↦
    w m * Y ^ (m - i - δ₂) * Z ^ (n - m - i - δ₁) * XPlus ^ (i + δ₂) * XMinus ^ (i + δ₁)
  let T : Finset (ℕ × ℕ × Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :=
    (range ((n + 2 - (δ₁ + δ₂)) / 2)).biUnion fun i ↦
      ((Icc (i + δ₂) (n - i - δ₁)).biUnion fun m ↦
        ((powersetCard m (univ : Finset (Fin n))).biUnion fun S ↦
          ((powersetCard (i + δ₂) S).biUnion fun A ↦
            (powersetCard (i + δ₁) Sᶜ).image fun B ↦ (A, B)).image
          fun p ↦ (S, p)).image fun p ↦ (m, p)).image fun p ↦ (i, p)
  have hT : ∑ t ∈ T, term t.1 t.2.1 =
      ∑ i ∈ range ((n + 2 - (δ₁ + δ₂)) / 2), ∑ m ∈ Icc (i + δ₂) (n - i - δ₁),
        (n.choose m : ℝ) * (m.choose (i + δ₂) : ℝ) * ((n - m).choose (i + δ₁) : ℝ) * term i m := by
    dsimp only [T]
    rw [sum_biUnion_pair _ _ _ fun _ _ _ _ h ↦ Prod.mk.inj h]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_biUnion_pair _ _ _ fun _ _ _ _ h ↦ Prod.mk.inj h]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [sum_biUnion_pair _ _ _ fun _ _ _ _ h ↦ Prod.mk.inj h]
    have hS : ∀ S ∈ powersetCard m (univ : Finset (Fin n)),
        ∑ _t ∈ (powersetCard (i + δ₂) S).biUnion (fun A ↦
          (powersetCard (i + δ₁) Sᶜ).image fun B ↦ (A, B)), term i m =
        (m.choose (i + δ₂) : ℝ) * ((n - m).choose (i + δ₁) : ℝ) * term i m := by
      intro S hS; have hSm := (mem_powersetCard.mp hS).2
      rw [sum_biUnion_pair _ _ _ fun _ _ _ _ h ↦ Prod.mk.inj h]
      simp only [sum_const, nsmul_eq_mul, card_powersetCard, card_compl, Fintype.card_fin, hSm,
        mul_assoc]
    rw [sum_congr rfl hS, sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
    ring
  dsimp only [term] at hT; simp only [← mul_assoc] at hT; rw [← sum_filter, ← hT]
  let φ : (Fin n → Bool) × (Fin n → Bool) →
      ℕ × ℕ × Finset (Fin n) × Finset (Fin n) × Finset (Fin n) := fun p ↦
    let S := univ.filter (fun j ↦ p.1 j = true); let S' := univ.filter (fun j ↦ p.2 j = true)
    ((S \ S').card - δ₂, S.card, S, S \ S', S' \ S)
  refine sum_nbij φ ?_ ?_ ?_ ?_
  · intro p hp
    have hP : P p := (mem_filter.mp hp).2; dsimp only [P] at hP; dsimp only [φ, T]
    set S := univ.filter (fun j ↦ p.1 j = true); set S' := univ.filter (fun j ↦ p.2 j = true)
    have hSc_le : S.card ≤ n := by simpa using card_le_univ S
    have hAB : (S \ S').card + δ₁ = (S' \ S).card + δ₂ := by
      have := filter_sdiff_card_eq S S'; omega
    set i := (S \ S').card - δ₂; set m := S.card
    have hAc : (S \ S').card = i + δ₂ := by omega
    have hBc : (S' \ S).card = i + δ₁ := by omega
    have hBsub : S' \ S ⊆ Sᶜ := fun j hj ↦ mem_compl.mpr (mem_sdiff.mp hj).2
    have hAle : i + δ₂ ≤ m := hAc ▸ card_le_card sdiff_subset
    have hBle : i + δ₁ ≤ n - m := by
      have h1 := card_le_card hBsub; rwa [hBc, card_compl, Fintype.card_fin] at h1
    simp only [mem_biUnion, mem_image, mem_powersetCard, mem_range, mem_Icc]
    exact ⟨i, by omega, _, ⟨m, ⟨hAle, by omega⟩, _, ⟨S, ⟨subset_univ S, rfl⟩, _,
      ⟨S \ S', ⟨sdiff_subset, hAc⟩, S' \ S, ⟨hBsub, hBc⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · intro p₁ _ p₂ _ hφ
    dsimp only [φ] at hφ
    have h2 := (Prod.mk.inj (Prod.mk.inj hφ).2).2
    have hS := (Prod.mk.inj h2).1; have hA := (Prod.mk.inj (Prod.mk.inj h2).2).1
    have hB := (Prod.mk.inj (Prod.mk.inj h2).2).2
    have hrec : ∀ U V : Finset (Fin n), V = (U \ (U \ V)) ∪ (V \ U) := fun U V ↦ by
      ext j; simp only [mem_union, mem_sdiff]; tauto
    have hS' : univ.filter (fun j ↦ p₁.2 j = true) = univ.filter (fun j ↦ p₂.2 j = true) := by
      rw [hrec (univ.filter (fun j ↦ p₁.1 j = true)) (univ.filter (fun j ↦ p₁.2 j = true)),
        hrec (univ.filter (fun j ↦ p₂.1 j = true)) (univ.filter (fun j ↦ p₂.2 j = true)),
        hA, hB, hS]
    ext j
    · have hj := Finset.ext_iff.mp hS j
      simp only [mem_filter, mem_univ, true_and] at hj; exact Bool.eq_iff_iff.mpr hj
    · have hj := Finset.ext_iff.mp hS' j
      simp only [mem_filter, mem_univ, true_and] at hj; exact Bool.eq_iff_iff.mpr hj
  · intro t ht
    dsimp only [T] at ht
    simp only [mem_coe, mem_biUnion, mem_image, mem_powersetCard, mem_range, mem_Icc] at ht
    obtain ⟨i, hi, _, ⟨m, hm, _, ⟨S, ⟨_, hSm⟩, _, ⟨A, ⟨hAS, hAc⟩, B, ⟨hBSc, hBc⟩, rfl⟩,
      rfl⟩, rfl⟩, rfl⟩ := ht
    let S' := (S \ A) ∪ B
    let p : (Fin n → Bool) × (Fin n → Bool) := (fun j ↦ decide (j ∈ S), fun j ↦ decide (j ∈ S'))
    have hp1 : univ.filter (fun j ↦ p.1 j = true) = S := by ext j; simp [p]
    have hp2 : univ.filter (fun j ↦ p.2 j = true) = S' := by ext j; simp [p]
    have hdisjB : Disjoint S B := subset_compl_iff_disjoint_left.mp hBSc
    have hSs : S \ S' = A := by
      ext j; simp only [mem_sdiff, mem_union, S']
      refine ⟨fun ⟨hjS, h⟩ ↦ by_contra fun hjA ↦ h (Or.inl ⟨hjS, hjA⟩), fun hjA ↦ ⟨hAS hjA, ?_⟩⟩
      rintro (⟨_, h⟩ | hjB)
      · exact h hjA
      · exact Finset.disjoint_left.mp hdisjB (hAS hjA) hjB
    have hS's : S' \ S = B := by
      ext j; simp only [mem_sdiff, mem_union, S']
      refine ⟨?_, fun hjB ↦ ⟨Or.inr hjB, Finset.disjoint_right.mp hdisjB hjB⟩⟩
      rintro ⟨(⟨hjS, _⟩ | hjB), hnjS⟩
      · exact absurd hjS hnjS
      · exact hjB
    have hS'c : S'.card = (m - (i + δ₂)) + (i + δ₁) := by
      rw [card_union_of_disjoint (disjoint_of_subset_left sdiff_subset hdisjB),
        card_sdiff_of_subset hAS, hSm, hAc, hBc]
    refine ⟨p, mem_filter.mpr ⟨mem_univ p, ?_⟩, ?_⟩
    · rw [hp1, hp2, hSm, hS'c]; omega
    · dsimp only [φ]; rw [hp1, hp2, hSs, hS's, hAc, hSm]; congr 1; omega
  · intro p hp
    have hP : P p := (mem_filter.mp hp).2; dsimp only [P] at hP; dsimp only [term, φ]
    rw [prod_anisoEdgePairWeight_eq]
    set S := univ.filter (fun j ↦ p.1 j = true); set S' := univ.filter (fun j ↦ p.2 j = true)
    have hAB : (S \ S').card + δ₁ = (S' \ S).card + δ₂ := by
      have := filter_sdiff_card_eq S S'; omega
    rw [show S.card - (S \ S').card = S.card - ((S \ S').card - δ₂) - δ₂ by omega,
      show n - S.card - (S' \ S).card = n - S.card - ((S \ S').card - δ₂) - δ₁ by omega,
      show (S' \ S).card = (S \ S').card - δ₂ + δ₁ by omega]
    conv_lhs => rw [show (S \ S').card = (S \ S').card - δ₂ + δ₂ by omega]
    simp only [Nat.add_sub_cancel]; ring

private lemma anisoPairSum_diag {z : ℕ} (hz : 1 ≤ z) (w : ℕ → ℝ) (Y Z XPlus XMinus : ℝ) :
    (∑ p : (Fin (z - 1) → Bool) × (Fin (z - 1) → Bool),
      if (univ.filter (fun j ↦ p.1 j = true)).card =
          (univ.filter (fun j ↦ p.2 j = true)).card then
        w (univ.filter (fun j ↦ p.1 j = true)).card *
          ∏ j : Fin (z - 1), anisoEdgePairWeight Y Z XPlus XMinus (p.1 j) (p.2 j)
      else 0) =
    ∑ i ∈ range ((z - 1) / 2 + 1), ∑ m ∈ Icc i (z - i - 1),
      ((z - 1).choose m : ℝ) * (m.choose i : ℝ) * ((z - m - 1).choose i : ℝ) *
        w m * Y ^ (m - i) * Z ^ (z - m - i - 1) * XPlus ^ i * XMinus ^ i := by
  trans (∑ p : (Fin (z - 1) → Bool) × (Fin (z - 1) → Bool),
      if (univ.filter (fun j ↦ p.1 j = true)).card + 0 =
          (univ.filter (fun j ↦ p.2 j = true)).card + 0 then
        w (univ.filter (fun j ↦ p.1 j = true)).card *
          ∏ j : Fin (z - 1), anisoEdgePairWeight Y Z XPlus XMinus (p.1 j) (p.2 j)
      else 0)
  · exact sum_congr rfl fun _ _ ↦ by split_ifs <;> first | rfl | omega
  · rw [anisoPairSum_general (z - 1) 0 0 (by omega) w,
      show (z - 1 + 2 - (0 + 0)) / 2 = (z - 1) / 2 + 1 by omega]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show i + 0 = i by omega, show z - 1 - i - 0 = z - i - 1 by omega]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [show z - 1 - m = z - m - 1 by omega, show m - i - 0 = m - i by omega,
      show z - m - 1 - i - 0 = z - m - i - 1 by omega]

/-- Exact reduction of the subgraph-pair sum `anisoPairSumY` to `anisoBareY` for `z ≥ 1`
(Section 5). -/
theorem anisoPairSumY_eq {z : ℕ} (hz : 1 ≤ z) (Y Z XPlus XMinus : ℝ) :
    anisoPairSumY z Y Z XPlus XMinus = anisoBareY z Y Z XPlus XMinus := by
  unfold anisoPairSumY anisoBareY
  rw [anisoPairSum_diag hz (fun m ↦ (spinWeight z (m + 1) : ℝ))]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun m _ ↦ ?_
  simp only [spinWeight_def, Nat.cast_mul, show z - (m + 1) = z - m - 1 by omega]; ring

/-- Exact reduction of the subgraph-pair sum `anisoPairSumZ` to `anisoBareZ` for `z ≥ 1`
(Section 5). -/
theorem anisoPairSumZ_eq {z : ℕ} (hz : 1 ≤ z) (Y Z XPlus XMinus : ℝ) :
    anisoPairSumZ z Y Z XPlus XMinus = anisoBareZ z Y Z XPlus XMinus := by
  unfold anisoPairSumZ anisoBareZ
  rw [anisoPairSum_diag hz (fun m ↦ (spinWeight z m : ℝ))]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun m _ ↦ ?_
  simp only [spinWeight_def, Nat.cast_mul]; ring

/-- Exact reduction of the subgraph-pair sum `anisoPairSumXPlus` to `anisoBareXPlus` for `z ≥ 1`
(Section 5). -/
theorem anisoPairSumXPlus_eq {z : ℕ} (hz : 1 ≤ z) (Y Z XPlus XMinus : ℝ) :
    anisoPairSumXPlus z Y Z XPlus XMinus = anisoBareXPlus z Y Z XPlus XMinus := by
  unfold anisoPairSumXPlus anisoBareXPlus
  trans (∑ p : (Fin (z - 1) → Bool) × (Fin (z - 1) → Bool),
      if (univ.filter (fun j ↦ p.1 j = true)).card + 1 =
          (univ.filter (fun j ↦ p.2 j = true)).card + 0 then
        (spinWeight z ((univ.filter (fun j ↦ p.1 j = true)).card + 1) : ℝ) *
          ∏ j : Fin (z - 1), anisoEdgePairWeight Y Z XPlus XMinus (p.1 j) (p.2 j)
      else 0)
  · exact sum_congr rfl fun _ _ ↦ by split_ifs <;> first | rfl | omega
  · rw [anisoPairSum_general (z - 1) 1 0 (by omega) (fun m ↦ (spinWeight z (m + 1) : ℝ)),
      show (z - 1 + 2 - (1 + 0)) / 2 = z / 2 by omega]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show i + 0 = i by omega, show z - 1 - i - 1 = z - i - 2 by omega]
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [spinWeight_def, Nat.cast_mul, show z - 1 - m = z - m - 1 by omega,
      show z - (m + 1) = z - m - 1 by omega, show m - i - 0 = m - i by omega,
      show z - m - 1 - i - 1 = z - m - i - 2 by omega]; ring

/-- Exact reduction of the subgraph-pair sum `anisoPairSumXMinus` to `anisoBareXMinus` for `z ≥ 1`
(Section 5). -/
theorem anisoPairSumXMinus_eq {z : ℕ} (hz : 1 ≤ z) (Y Z XPlus XMinus : ℝ) :
    anisoPairSumXMinus z Y Z XPlus XMinus = anisoBareXMinus z Y Z XPlus XMinus := by
  unfold anisoPairSumXMinus anisoBareXMinus
  trans (∑ p : (Fin (z - 1) → Bool) × (Fin (z - 1) → Bool),
      if (univ.filter (fun j ↦ p.1 j = true)).card + 0 =
          (univ.filter (fun j ↦ p.2 j = true)).card + 1 then
        (spinWeight z (univ.filter (fun j ↦ p.1 j = true)).card : ℝ) *
          ∏ j : Fin (z - 1), anisoEdgePairWeight Y Z XPlus XMinus (p.1 j) (p.2 j)
      else 0)
  · exact sum_congr rfl fun _ _ ↦ by split_ifs <;> first | rfl | omega
  · rw [anisoPairSum_general (z - 1) 0 1 (by omega) (fun m ↦ (spinWeight z m : ℝ)),
      show (z - 1 + 2 - (0 + 1)) / 2 = z / 2 by omega]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show z - 1 - i - 0 = z - i - 1 by omega]
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [spinWeight_def, Nat.cast_mul, Nat.add_zero, show z - 1 - m = z - m - 1 by omega,
      show z - m - 1 - i - 0 = z - m - i - 1 by omega, mul_assoc]

end Papers.arxiv_2103_11819
