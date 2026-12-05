module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Sprittulla, "The ordered Bell numbers
   as weighted sums of odd or even Stirling numbers of the second kind", arXiv:2109.12705,
   https://arxiv.org/abs/2109.12705. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BooleanChainBound
public import Mathlib.Combinatorics.Enumerative.Stirling

import Mathlib.Tactic.Ring

/-!
# Weighted Stirling Sums, Harmonic Sums, and Worpitzky Numbers

This module defines the weighted Stirling sums and Worpitzky numbers introduced in
`arXiv:2109.12705` (*The ordered Bell numbers as weighted sums of odd or even Stirling numbers of
the second kind* by Jacob Sprittulla) on top of the canonical carriers `Nat.stirlingSecond` and
`Nat.orderedBell`, together with parity-splitting identities and small-value evaluations.

## Main declarations

- `Papers.arxiv_2109_12705.orderedBell_eq_sum`: Eq. `(1)` (``) relating
  `Nat.orderedBell n` to `∑ k ∈ Finset.range (n + 1), k! * Nat.stirlingSecond n k`.
- `Papers.arxiv_2109_12705.harmonicStirlingSum`: $H(n) = \sum_{k=1}^n (k-1)! S(n, k)$.
- `Papers.arxiv_2109_12705.shiftedHarmonicSum`: $G(1) = 2$ and $G(n) = H(n)$ for $n \neq 1$.
- `Papers.arxiv_2109_12705.evenHarmonicStirlingSum`,
  `Papers.arxiv_2109_12705.oddHarmonicStirlingSum`: even- and odd-index harmonic Stirling sums
  $H_e(n)$ and $H_o(n)$.
- `Papers.arxiv_2109_12705.evenBellStirlingSum`,
  `Papers.arxiv_2109_12705.oddBellStirlingSum`: even- and odd-index factorial Stirling sums
  appearing in Theorem 1 (``).
- `Papers.arxiv_2109_12705.worpitzkyNumber`: Worpitzky triangle $W(n, k) = k! S(n + 1, k + 1)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2109.12705`):

- `` (Section 1): `orderedBell_eq_sum`, `orderedBell_eq_sum_Icc`.
- ``, `` (Section 1): `evenBellStirlingSum`,
  `oddBellStirlingSum`, `evenBellStirlingSum_add_oddBellStirlingSum`.
- `` and its proof (Section 2): `harmonicStirlingSum`, `shiftedHarmonicSum`.
- Remark 1 (Section 2): `evenHarmonicStirlingSum`, `oddHarmonicStirlingSum`,
  `evenHarmonicStirlingSum_add_oddHarmonicStirlingSum`.
- Remark 2 (Section 2): `worpitzkyNumber`.

## Formalization Notes

None in this definitions module; discrepancies in the proof of Theorem 2 (`main.tex:180`),
Remark 1 (`main.tex:190-197`), and Remark 2 (`main.tex:203-208`) are documented and verified in
`Papers/arxiv_2109_12705/Errata.lean` and `README.md#formalization-notes`.
-/

public section

open Finset

namespace Papers.arxiv_2109_12705

private lemma range_succ_eq_Icc_zero (n : ℕ) :
    Finset.range (n + 1) = Finset.Icc 0 n := by
  ext k
  simp

/-! ### Ordered Bell number Stirling expansion and parity-splitting bridge -/

/-- Ordered Bell number Stirling expansion:
$B(n) = \sum_{k=0}^n k!\, S(n, k)$ for all $n \in \mathbb{N}$. -/
theorem orderedBell_eq_sum (n : ℕ) :
    Nat.orderedBell n = ∑ k ∈ Finset.range (n + 1), k.factorial * n.stirlingSecond k :=
  Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond n

/-- Closed-interval form of the ordered Bell number Stirling expansion:
$B(n) = \sum_{k \in [0, n]} k!\, S(n, k)$. -/
theorem orderedBell_eq_sum_Icc (n : ℕ) :
    Nat.orderedBell n = ∑ k ∈ Finset.Icc 0 n, k.factorial * n.stirlingSecond k := by
  rw [orderedBell_eq_sum, range_succ_eq_Icc_zero]

private lemma sum_range_two_mul_eq_even_add_odd {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), f j =
      (∑ k ∈ Finset.range m, f (2 * k)) + ∑ k ∈ Finset.range m, f (2 * k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [hmul, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    abel

/-- Parity splitting for a finite sum over `0 ≤ j ≤ n` when `f (n + 1) = 0`:
$\sum_{j=0}^n f(j) = \sum_{k=0}^{\lfloor n/2 \rfloor} f(2k) +
\sum_{k=0}^{\lfloor n/2 \rfloor} f(2k + 1)$. -/
theorem sum_range_succ_eq_sum_even_add_sum_odd {M : Type*} [AddCommMonoid M]
    {f : ℕ → M} (n : ℕ) (hf : f (n + 1) = 0) :
    ∑ j ∈ Finset.range (n + 1), f j =
      (∑ k ∈ Finset.range (n / 2 + 1), f (2 * k)) +
        ∑ k ∈ Finset.range (n / 2 + 1), f (2 * k + 1) := by
  rw [← sum_range_two_mul_eq_even_add_odd]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hdiv : (m + m) / 2 + 1 = m + 1 := by omega
    have h2 : 2 * (m + 1) = m + m + 1 + 1 := by omega
    rw [hdiv, h2]
    conv_rhs => rw [Finset.sum_range_succ, hf, add_zero]
  · have hdiv : (2 * m + 1) / 2 + 1 = m + 1 := by omega
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [hdiv, h2]

/-! ### Weighted harmonic Stirling sums `H`, `G`, `H_e`, and `H_o` -/

/-- Harmonic-weighted Stirling sum $H(n) := \sum_{k=1}^n (k - 1)!\, S(n, k)$
(returning `0` at `n = 0`). -/
def harmonicStirlingSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, (k - 1).factorial * n.stirlingSecond k

/-- Definitional unfolding of `harmonicStirlingSum`. -/
theorem harmonicStirlingSum_def (n : ℕ) :
    harmonicStirlingSum n =
      ∑ k ∈ Finset.Icc 1 n, (k - 1).factorial * n.stirlingSecond k := by
  rfl

/-- Zero-shifted range form $H(n) = \sum_{k=0}^{n-1} k!\, S(n, k + 1)$ of
`harmonicStirlingSum`. -/
theorem harmonicStirlingSum_eq_sum_range (n : ℕ) :
    harmonicStirlingSum n = ∑ k ∈ Finset.range n, k.factorial * n.stirlingSecond (k + 1) := by
  rw [harmonicStirlingSum_def]
  refine Finset.sum_nbij' (fun k ↦ k - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    omega
  · intro k _
    omega
  · intro k hk
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    have hksub : k - 1 + 1 = k := by omega
    rw [hksub]

/-- Base value $H(0) = 0$. -/
@[simp, grind =]
theorem harmonicStirlingSum_zero : harmonicStirlingSum 0 = 0 := by
  simp [harmonicStirlingSum_def]

/-- Base value $H(1) = 1$. -/
@[simp, grind =]
theorem harmonicStirlingSum_one : harmonicStirlingSum 1 = 1 := by
  rw [harmonicStirlingSum_def]
  decide

/-- Small-value evaluation $H(2) = 2$. -/
theorem harmonicStirlingSum_two : harmonicStirlingSum 2 = 2 := by
  rw [harmonicStirlingSum_def]
  decide

/-- Small-value evaluation $H(3) = 6$. -/
theorem harmonicStirlingSum_three : harmonicStirlingSum 3 = 6 := by
  rw [harmonicStirlingSum_def]
  decide

/-- Small-value evaluation $H(4) = 26$. -/
theorem harmonicStirlingSum_four : harmonicStirlingSum 4 = 26 := by
  rw [harmonicStirlingSum_def]
  decide

/-- Positivity $0 < H(n)$ for all $n \ge 1$. -/
theorem harmonicStirlingSum_pos {n : ℕ} (hn : 1 ≤ n) : 0 < harmonicStirlingSum n := by
  rw [harmonicStirlingSum_def]
  have hmem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have h1 : 0 < (1 - 1).factorial * n.stirlingSecond 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [Nat.stirlingSecond_one_right]
  exact lt_of_lt_of_le h1 (Finset.single_le_sum
    (f := fun k ↦ (k - 1).factorial * n.stirlingSecond k) (fun _ _ ↦ Nat.zero_le _) hmem)

/-- Shifted harmonic Stirling sequence $G(n)$ satisfying $G(0) = 0$, $G(1) = 2$,
and $G(n) = H(n)$ for $n \ge 2$. -/
def shiftedHarmonicSum (n : ℕ) : ℕ :=
  if n = 1 then 2 else harmonicStirlingSum n

/-- Definitional unfolding of `shiftedHarmonicSum`. -/
theorem shiftedHarmonicSum_def (n : ℕ) :
    shiftedHarmonicSum n = if n = 1 then 2 else harmonicStirlingSum n := by
  rfl

/-- Base value $G(0) = 0$. -/
@[simp, grind =]
theorem shiftedHarmonicSum_zero : shiftedHarmonicSum 0 = 0 := by
  simp [shiftedHarmonicSum_def]

/-- Value $G(1) = 2$. -/
@[simp, grind =]
theorem shiftedHarmonicSum_one : shiftedHarmonicSum 1 = 2 := by
  simp [shiftedHarmonicSum_def]

/-- Coincidence $G(n) = H(n)$ for $n \neq 1$. -/
theorem shiftedHarmonicSum_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    shiftedHarmonicSum n = harmonicStirlingSum n := by
  simp [shiftedHarmonicSum_def, hn]

/-- Coincidence $G(n) = H(n)$ for $n \ge 2$. -/
theorem shiftedHarmonicSum_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    shiftedHarmonicSum n = harmonicStirlingSum n :=
  shiftedHarmonicSum_of_ne_one (by omega)

/-- Integer/ring bridge $G(n) = H(n) + \delta_{n, 1}$ over any ring $R$. -/
theorem shiftedHarmonicSum_cast_eq {R : Type*} [Ring R] (n : ℕ) :
    (shiftedHarmonicSum n : R) = (harmonicStirlingSum n : R) + if n = 1 then 1 else 0 := by
  by_cases hn : n = 1
  · subst hn
    simp [shiftedHarmonicSum_one, harmonicStirlingSum_one]
    norm_num
  · simp [shiftedHarmonicSum_of_ne_one hn, hn]

/-- Even-index harmonic Stirling sum
$H_e(n) := \sum_{k=1}^{\lfloor n/2 \rfloor} (2k - 1)!\, S(n, 2k)$. -/
def evenHarmonicStirlingSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 (n / 2), (2 * k - 1).factorial * n.stirlingSecond (2 * k)

/-- Definitional unfolding of `evenHarmonicStirlingSum`. -/
theorem evenHarmonicStirlingSum_def (n : ℕ) :
    evenHarmonicStirlingSum n =
      ∑ k ∈ Finset.Icc 1 (n / 2), (2 * k - 1).factorial * n.stirlingSecond (2 * k) := by
  rfl

/-- Zero-shifted range form $H_e(n) = \sum_{k=0}^{\lfloor n/2 \rfloor - 1} (2k + 1)!\,
S(n, 2k + 2)$. -/
theorem evenHarmonicStirlingSum_eq_sum_range (n : ℕ) :
    evenHarmonicStirlingSum n =
      ∑ k ∈ Finset.range (n / 2), (2 * k + 1).factorial * n.stirlingSecond (2 * k + 2) := by
  rw [evenHarmonicStirlingSum_def]
  refine Finset.sum_nbij' (fun k ↦ k - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro k hk
    have hkn : k < n / 2 := Finset.mem_range.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    omega
  · intro k _
    omega
  · intro k hk
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    have h1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    have h2 : 2 * k = 2 * (k - 1) + 2 := by omega
    rw [h1, h2]

/-- Base value $H_e(0) = 0$. -/
@[simp, grind =]
theorem evenHarmonicStirlingSum_zero : evenHarmonicStirlingSum 0 = 0 := by
  simp [evenHarmonicStirlingSum_def]

/-- Base value $H_e(1) = 0$. -/
@[simp, grind =]
theorem evenHarmonicStirlingSum_one : evenHarmonicStirlingSum 1 = 0 := by
  simp [evenHarmonicStirlingSum_def]

/-- Small-value evaluation $H_e(2) = 1$. -/
theorem evenHarmonicStirlingSum_two : evenHarmonicStirlingSum 2 = 1 := by
  rw [evenHarmonicStirlingSum_def]
  decide

/-- Small-value evaluation $H_e(3) = 3$. -/
theorem evenHarmonicStirlingSum_three : evenHarmonicStirlingSum 3 = 3 := by
  rw [evenHarmonicStirlingSum_def]
  decide

/-- Small-value evaluation $H_e(4) = 13$. -/
theorem evenHarmonicStirlingSum_four : evenHarmonicStirlingSum 4 = 13 := by
  rw [evenHarmonicStirlingSum_def]
  decide

/-- Odd-index harmonic Stirling sum
$H_o(n) := \sum_{k=0}^{\lfloor n/2 \rfloor} (2k)!\, S(n, 2k + 1)$. -/
def oddHarmonicStirlingSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (2 * k).factorial * n.stirlingSecond (2 * k + 1)

/-- Definitional unfolding of `oddHarmonicStirlingSum`. -/
theorem oddHarmonicStirlingSum_def (n : ℕ) :
    oddHarmonicStirlingSum n =
      ∑ k ∈ Finset.range (n / 2 + 1), (2 * k).factorial * n.stirlingSecond (2 * k + 1) := by
  rfl

/-- Closed-interval form $H_o(n) = \sum_{k \in [0, \lfloor n/2 \rfloor]} (2k)!\, S(n, 2k + 1)$. -/
theorem oddHarmonicStirlingSum_eq_sum_Icc (n : ℕ) :
    oddHarmonicStirlingSum n =
      ∑ k ∈ Finset.Icc 0 (n / 2), (2 * k).factorial * n.stirlingSecond (2 * k + 1) := by
  rw [oddHarmonicStirlingSum_def, range_succ_eq_Icc_zero]

/-- Base value $H_o(0) = 0$. -/
@[simp, grind =]
theorem oddHarmonicStirlingSum_zero : oddHarmonicStirlingSum 0 = 0 := by
  rw [oddHarmonicStirlingSum_def]
  decide

/-- Base value $H_o(1) = 1$. -/
@[simp, grind =]
theorem oddHarmonicStirlingSum_one : oddHarmonicStirlingSum 1 = 1 := by
  rw [oddHarmonicStirlingSum_def]
  decide

/-- Small-value evaluation $H_o(2) = 1$. -/
theorem oddHarmonicStirlingSum_two : oddHarmonicStirlingSum 2 = 1 := by
  rw [oddHarmonicStirlingSum_def]
  decide

/-- Small-value evaluation $H_o(3) = 3$. -/
theorem oddHarmonicStirlingSum_three : oddHarmonicStirlingSum 3 = 3 := by
  rw [oddHarmonicStirlingSum_def]
  decide

/-- Small-value evaluation $H_o(4) = 13$. -/
theorem oddHarmonicStirlingSum_four : oddHarmonicStirlingSum 4 = 13 := by
  rw [oddHarmonicStirlingSum_def]
  decide

/-- Decomposition $H_e(n) + H_o(n) = H(n)$ for all $n \in \mathbb{N}$. -/
theorem evenHarmonicStirlingSum_add_oddHarmonicStirlingSum (n : ℕ) :
    evenHarmonicStirlingSum n + oddHarmonicStirlingSum n = harmonicStirlingSum n := by
  let f : ℕ → ℕ := fun k ↦ if k = 0 then 0 else (k - 1).factorial * n.stirlingSecond k
  have hf_top : f (n + 1) = 0 := by
    simp [f, Nat.stirlingSecond_eq_zero_of_lt n.lt_succ_self]
  have hf_even :
      ∑ k ∈ Finset.range (n / 2 + 1), f (2 * k) = evenHarmonicStirlingSum n := by
    rw [Finset.sum_range_succ']
    have h0 : f (2 * 0) = 0 := by simp [f]
    rw [h0, add_zero, evenHarmonicStirlingSum_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    simp [f, h2]
  have hf_odd :
      ∑ k ∈ Finset.range (n / 2 + 1), f (2 * k + 1) = oddHarmonicStirlingSum n := by
    rw [oddHarmonicStirlingSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [f]
  have hf_all : ∑ j ∈ Finset.range (n + 1), f j = harmonicStirlingSum n := by
    rw [Finset.sum_range_succ']
    have h0 : f 0 = 0 := by simp [f]
    rw [h0, add_zero, harmonicStirlingSum_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [f]
  rw [← hf_even, ← hf_odd, ← sum_range_succ_eq_sum_even_add_sum_odd n hf_top, hf_all]

/-! ### Even and odd factorial-weighted Stirling sums and Worpitzky numbers -/

/-- Even-index factorial Stirling sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (2k)!\, S(n, 2k)$. -/
def evenBellStirlingSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (2 * k).factorial * n.stirlingSecond (2 * k)

/-- Definitional unfolding of `evenBellStirlingSum`. -/
theorem evenBellStirlingSum_def (n : ℕ) :
    evenBellStirlingSum n =
      ∑ k ∈ Finset.range (n / 2 + 1), (2 * k).factorial * n.stirlingSecond (2 * k) := by
  rfl

/-- Closed-interval form of `evenBellStirlingSum`. -/
theorem evenBellStirlingSum_eq_sum_Icc (n : ℕ) :
    evenBellStirlingSum n =
      ∑ k ∈ Finset.Icc 0 (n / 2), (2 * k).factorial * n.stirlingSecond (2 * k) := by
  rw [evenBellStirlingSum_def, range_succ_eq_Icc_zero]

/-- Base value `evenBellStirlingSum 0 = 1`. -/
@[simp, grind =]
theorem evenBellStirlingSum_zero : evenBellStirlingSum 0 = 1 := by
  rw [evenBellStirlingSum_def]
  decide

/-- Small-value evaluation `evenBellStirlingSum 1 = 0`. -/
theorem evenBellStirlingSum_one : evenBellStirlingSum 1 = 0 := by
  rw [evenBellStirlingSum_def]
  decide

/-- Small-value evaluation `evenBellStirlingSum 2 = 2`. -/
theorem evenBellStirlingSum_two : evenBellStirlingSum 2 = 2 := by
  rw [evenBellStirlingSum_def]
  decide

/-- Small-value evaluation `evenBellStirlingSum 3 = 6`. -/
theorem evenBellStirlingSum_three : evenBellStirlingSum 3 = 6 := by
  rw [evenBellStirlingSum_def]
  decide

/-- Odd-index factorial Stirling sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (2k + 1)!\, S(n, 2k + 1)$. -/
def oddBellStirlingSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (2 * k + 1).factorial * n.stirlingSecond (2 * k + 1)

/-- Definitional unfolding of `oddBellStirlingSum`. -/
theorem oddBellStirlingSum_def (n : ℕ) :
    oddBellStirlingSum n =
      ∑ k ∈ Finset.range (n / 2 + 1), (2 * k + 1).factorial * n.stirlingSecond (2 * k + 1) := by
  rfl

/-- Closed-interval form of `oddBellStirlingSum`. -/
theorem oddBellStirlingSum_eq_sum_Icc (n : ℕ) :
    oddBellStirlingSum n =
      ∑ k ∈ Finset.Icc 0 (n / 2), (2 * k + 1).factorial * n.stirlingSecond (2 * k + 1) := by
  rw [oddBellStirlingSum_def, range_succ_eq_Icc_zero]

/-- Base value `oddBellStirlingSum 0 = 0`. -/
@[simp, grind =]
theorem oddBellStirlingSum_zero : oddBellStirlingSum 0 = 0 := by
  rw [oddBellStirlingSum_def]
  decide

/-- Small-value evaluation `oddBellStirlingSum 1 = 1`. -/
theorem oddBellStirlingSum_one : oddBellStirlingSum 1 = 1 := by
  rw [oddBellStirlingSum_def]
  decide

/-- Small-value evaluation `oddBellStirlingSum 2 = 1`. -/
theorem oddBellStirlingSum_two : oddBellStirlingSum 2 = 1 := by
  rw [oddBellStirlingSum_def]
  decide

/-- Small-value evaluation `oddBellStirlingSum 3 = 7`. -/
theorem oddBellStirlingSum_three : oddBellStirlingSum 3 = 7 := by
  rw [oddBellStirlingSum_def]
  decide

/-- Parity decomposition of `Nat.orderedBell n`:
`evenBellStirlingSum n + oddBellStirlingSum n = Nat.orderedBell n`. -/
theorem evenBellStirlingSum_add_oddBellStirlingSum (n : ℕ) :
    evenBellStirlingSum n + oddBellStirlingSum n = Nat.orderedBell n := by
  rw [orderedBell_eq_sum, evenBellStirlingSum_def, oddBellStirlingSum_def]
  exact (sum_range_succ_eq_sum_even_add_sum_odd
    (f := fun k ↦ k.factorial * n.stirlingSecond k) n
    (by rw [Nat.stirlingSecond_eq_zero_of_lt n.lt_succ_self, mul_zero])).symm

/-- Worpitzky numbers $W(n, k) := k!\, S(n + 1, k + 1)$ (OEIS A130850). -/
def worpitzkyNumber (n k : ℕ) : ℕ :=
  k.factorial * (n + 1).stirlingSecond (k + 1)

/-- Definitional unfolding of `worpitzkyNumber`. -/
theorem worpitzkyNumber_def (n k : ℕ) :
    worpitzkyNumber n k = k.factorial * (n + 1).stirlingSecond (k + 1) := by
  rfl

/-- First column $W(n, 0) = 1$ for all $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem worpitzkyNumber_zero_right (n : ℕ) : worpitzkyNumber n 0 = 1 := by
  simp [worpitzkyNumber_def, Nat.stirlingSecond_one_right]

/-- Diagonal evaluation $W(n, n) = n!$ for all $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem worpitzkyNumber_self (n : ℕ) : worpitzkyNumber n n = n.factorial := by
  simp [worpitzkyNumber_def, Nat.stirlingSecond_self]

/-- Vanishing above the main diagonal: $W(n, k) = 0$ whenever $n < k$. -/
theorem worpitzkyNumber_eq_zero_of_lt {n k : ℕ} (h : n < k) : worpitzkyNumber n k = 0 := by
  simp [worpitzkyNumber_def, Nat.stirlingSecond_eq_zero_of_lt (Nat.succ_lt_succ h)]

/-- Triangular recurrence $W(n + 1, k + 1) = (k + 2) W(n, k + 1) + (k + 1) W(n, k)$. -/
theorem worpitzkyNumber_succ_succ (n k : ℕ) :
    worpitzkyNumber (n + 1) (k + 1) =
      (k + 2) * worpitzkyNumber n (k + 1) + (k + 1) * worpitzkyNumber n k := by
  simp only [worpitzkyNumber_def, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
  ring

/-- Non-vacuity and concrete evaluation witness for the weighted Stirling, harmonic, and Worpitzky
quantities at `n = 3` and `n = 4`. -/
theorem exists_orderedBell_stirling_witness :
    Nat.orderedBell 3 = 13 ∧
      evenBellStirlingSum 3 = 6 ∧
      oddBellStirlingSum 3 = 7 ∧
      harmonicStirlingSum 4 = 26 ∧
      evenHarmonicStirlingSum 4 = 13 ∧
      oddHarmonicStirlingSum 4 = 13 ∧
      worpitzkyNumber 3 0 = 1 ∧
      worpitzkyNumber 3 1 = 7 ∧
      worpitzkyNumber 3 2 = 12 ∧
      worpitzkyNumber 3 3 = 6 := by
  refine ⟨Nat.orderedBell_three, evenBellStirlingSum_three, oddBellStirlingSum_three,
    harmonicStirlingSum_four, evenHarmonicStirlingSum_four, oddHarmonicStirlingSum_four, ?_⟩
  simp only [worpitzkyNumber_def]
  decide

end Papers.arxiv_2109_12705
