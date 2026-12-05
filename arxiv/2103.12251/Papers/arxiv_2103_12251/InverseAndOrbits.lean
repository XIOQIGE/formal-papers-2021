module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinny Pagano, "A $p$-adic Approach To
   Piecewise Polynomial Dynamical Systems", arXiv:2103.12251, https://arxiv.org/abs/2103.12251.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2103_12251.CollatzCycles

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inverse Collatz Map, Cycle Inequalities, and Orbit Prefix Identities

Inverse Collatz maps $\mathrm{Col}^{-1}$ on $\mathbb{N}$ and $\mathbb{Z}$, exact and inequality
forms of the inverse-cycle relation $2 S \le 5 S_{\mathrm{odd}'} - N_{\mathrm{even}'}$ with
derived branch count and branch sum bounds, and the finite orbit-prefix identity
$S - (5 S_{\mathrm{odd}} + 2 N_{\mathrm{odd}}) = 2 (n - 1)$ over orbits ending at $2$ (both
unconditionally and conditionally on `Nat.CollatzConjecture`). All proofs rely only on standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2103_12251.invCollatz`, `Papers.arxiv_2103_12251.intInvCollatz`:
  the inverse Collatz map on $\mathbb{N}$ and $\mathbb{Z}$ sending even $n$ ($n \ge 1$ on
  $\mathbb{N}$) with $3 \mid (n - 1)$ to $(n - 1) / 3$ and all other $n$ to $2n$, with
  right-inverse proofs `collatz_invCollatz` and `intCollatz_intInvCollatz`.
- `Papers.arxiv_2103_12251.natInvCollatzDivCond`,
  `Papers.arxiv_2103_12251.intInvCollatzDivCond`:
  the dividing-branch predicate (`even'`) for `invCollatz` and `intInvCollatz`, with
  decidability instances `instDecidablePredNatInvCollatzDivCond` and
  `instDecidablePredIntInvCollatzDivCond`.
- `Papers.arxiv_2103_12251.invCollatz_cycle_two_mul_sum_eq`,
  `Papers.arxiv_2103_12251.invCollatz_cycle_stat_le`,
  `Papers.arxiv_2103_12251.invCollatz_cycle_two_mul_sum_eq_int`,
  `Papers.arxiv_2103_12251.invCollatz_cycle_stat_le_int`,
  `Papers.arxiv_2103_12251.rightInverse_collatz_cycle_two_mul_sum_eq`,
  `Papers.arxiv_2103_12251.rightInverse_collatz_cycle_stat_le`:
  the sharp identity $2 S = 5 S_{\mathrm{odd}'} - N_{\mathrm{even}'}$ and inequality
  $2 S \le 5 S_{\mathrm{odd}'} - N_{\mathrm{even}'}$ for `invCollatz`, `intInvCollatz`, and
  arbitrary right inverses of `collatz`.
- `Papers.arxiv_2103_12251.step_cycle_parity_count_eq`,
  `Papers.arxiv_2103_12251.rightInverse_collatz_cycle_inequalities`,
  `Papers.arxiv_2103_12251.invCollatz_cycle_count_eq`,
  `Papers.arxiv_2103_12251.invCollatz_cycle_even'_le`,
  `Papers.arxiv_2103_12251.invCollatz_cycle_odd'_ge`,
  `Papers.arxiv_2103_12251.invCollatz_cycle_diff_le`,
  `Papers.arxiv_2103_12251.inv_inequalities_of_stat_bounds`:
  branch-count identities ($N_{\mathrm{even}'} = N_{\mathrm{odd}}$,
  $N_{\mathrm{odd}'} = N_{\mathrm{even}}$) and the derived branch-sum inequalities.
- `Papers.arxiv_2103_12251.collatz_orbit_prefix_identity_int`,
  `Papers.arxiv_2103_12251.collatz_orbit_prefix_identity`,
  `Papers.arxiv_2103_12251.collatz_orbit_to_two_identity`,
  `Papers.arxiv_2103_12251.collatz_orbit_to_two_identity_of_conjecture`:
  unconditional finite orbit-prefix telescope identity and the conditional identity for orbits
  $n, \mathrm{Col}(n), \dots, 2$ assuming `Nat.CollatzConjecture`, with concrete witnesses at
  `n = 1, 2, 3, 7`.

## Source correspondence

- `arXiv:2103.12251` (`main.tex`, lines 194–203): `\mathrm{Col}^{-1}` (`invCollatz`,
  `intInvCollatz`) and Theorem 5 (`invCollatz_cycle_stat_le`, `invCollatz_cycle_stat_le_int`,
  `rightInverse_collatz_cycle_stat_le`, together with the sharp identities
  `invCollatz_cycle_two_mul_sum_eq`, `invCollatz_cycle_two_mul_sum_eq_int`,
  `rightInverse_collatz_cycle_two_mul_sum_eq`).
- `arXiv:2103.12251` (`main.tex`, lines 205–207): branch count/sum inequalities
  (`step_cycle_parity_count_eq`, `invCollatz_cycle_count_eq`,
  `rightInverse_collatz_cycle_inequalities`, `invCollatz_cycle_even'_le`,
  `invCollatz_cycle_odd'_ge`, `invCollatz_cycle_diff_le`, `inv_inequalities_of_stat_bounds`).
- `arXiv:2103.12251` (`main.tex`, Theorem 6 at lines 209–222):
  `collatz_orbit_prefix_identity_int`, `collatz_orbit_prefix_identity`,
  `collatz_orbit_to_two_identity`, `collatz_orbit_to_two_identity_of_conjecture`, and
  `collatz_orbit_to_two_{one,two,three,seven}_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_12251

open PaperLib

section InverseCollatz

/-- The inverse Collatz map $\mathrm{Col}^{-1} : \mathbb{N} \to \mathbb{N}$: sends even
$n \ge 1$ with $3 \mid (n - 1)$ to $(n - 1) / 3$, and all other $n$ to $2n$. -/
def invCollatz (n : ℕ) : ℕ :=
  if Even n ∧ 1 ≤ n ∧ 3 ∣ (n - 1) then (n - 1) / 3 else 2 * n

/-- Definitional equality for `invCollatz`. -/
lemma invCollatz_def (n : ℕ) :
    invCollatz n = if Even n ∧ 1 ≤ n ∧ 3 ∣ (n - 1) then (n - 1) / 3 else 2 * n := by
  unfold invCollatz
  rfl

/-- `invCollatz` fixes `0`. -/
@[simp, grind =]
theorem invCollatz_zero : invCollatz 0 = 0 := by
  simp [invCollatz_def]

/-- `invCollatz` maps `1` to `2`. -/
@[simp, grind =]
theorem invCollatz_one : invCollatz 1 = 2 := by
  simp [invCollatz_def]

/-- `invCollatz` maps `2` to `4`. -/
@[simp, grind =]
theorem invCollatz_two : invCollatz 2 = 4 := by
  rw [invCollatz_def]
  decide

/-- `invCollatz` maps `4` to `1`. -/
@[simp, grind =]
theorem invCollatz_four : invCollatz 4 = 1 := by
  rw [invCollatz_def]
  decide

/-- Evaluation of `invCollatz` on the `(n - 1) / 3` dividing branch. -/
theorem invCollatz_of_div {n : ℕ} (hev : Even n) (hn : 1 ≤ n) (hd : 3 ∣ (n - 1)) :
    invCollatz n = (n - 1) / 3 := by
  simp [invCollatz_def, hev, hn, hd]

/-- Evaluation of `invCollatz` on the `2 * n` doubling branch. -/
theorem invCollatz_of_not_div {n : ℕ} (h : ¬ (Even n ∧ 1 ≤ n ∧ 3 ∣ (n - 1))) :
    invCollatz n = 2 * n := by
  simp [invCollatz_def, h]

/-- `invCollatz n` is odd if and only if `n` takes the `(n - 1) / 3` branch. -/
theorem odd_invCollatz_iff (n : ℕ) :
    Odd (invCollatz n) ↔ Even n ∧ 1 ≤ n ∧ 3 ∣ (n - 1) := by
  rw [invCollatz_def]
  split_ifs with h
  · refine ⟨fun _ ↦ h, fun _ ↦ ?_⟩
    rcases h with ⟨hev, hn, hd⟩
    have hmul : 3 * ((n - 1) / 3) = n - 1 := Nat.mul_div_cancel' hd
    by_contra hno
    have hevq : Even ((n - 1) / 3) := Nat.not_odd_iff_even.mp hno
    obtain ⟨q, hq⟩ := hevq
    obtain ⟨k, hk⟩ := hev
    omega
  · simp [Nat.not_odd_iff_even.mpr (even_two_mul n), h]

/-- `invCollatz` preserves `1 ≤ n`. -/
theorem invCollatz_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ invCollatz n := by
  rw [invCollatz_def]
  split_ifs with h
  · rcases h with ⟨hev, _, hd⟩
    have hmul : 3 * ((n - 1) / 3) = n - 1 := Nat.mul_div_cancel' hd
    obtain ⟨k, hk⟩ := hev
    omega
  · omega

/-- `invCollatz` is a right inverse of `collatz` on all of `ℕ`. -/
theorem collatz_invCollatz (n : ℕ) : collatz (invCollatz n) = n := by
  by_cases h : Even n ∧ 1 ≤ n ∧ 3 ∣ (n - 1)
  · have hodd : Odd (invCollatz n) := (odd_invCollatz_iff n).mpr h
    rw [collatz_of_odd hodd, invCollatz_of_div h.1 h.2.1 h.2.2]
    have hmul : 3 * ((n - 1) / 3) = n - 1 := Nat.mul_div_cancel' h.2.2
    omega
  · rw [invCollatz_of_not_div h, collatz_two_mul]

/-- Bundled `Function.RightInverse` witness for `invCollatz` and `collatz`. -/
theorem collatz_rightInverse_invCollatz : Function.RightInverse invCollatz collatz :=
  collatz_invCollatz

end InverseCollatz

section IntInverseCollatz

/-- The inverse Collatz map on `ℤ`: sends even `x` with `3 ∣ (x - 1)` to `(x - 1) / 3`,
and all other `x` to `2 * x`. -/
def intInvCollatz (x : ℤ) : ℤ :=
  if Even x ∧ (3 : ℤ) ∣ (x - 1) then (x - 1) / 3 else 2 * x

/-- Definitional equality for `intInvCollatz`. -/
lemma intInvCollatz_def (x : ℤ) :
    intInvCollatz x = if Even x ∧ (3 : ℤ) ∣ (x - 1) then (x - 1) / 3 else 2 * x := by
  unfold intInvCollatz
  rfl

/-- Evaluation of `intInvCollatz` on the `(x - 1) / 3` branch. -/
theorem intInvCollatz_of_div {x : ℤ} (hev : Even x) (hd : (3 : ℤ) ∣ (x - 1)) :
    intInvCollatz x = (x - 1) / 3 := by
  simp [intInvCollatz_def, hev, hd]

/-- Evaluation of `intInvCollatz` on the `2 * x` branch. -/
theorem intInvCollatz_of_not_div {x : ℤ} (h : ¬ (Even x ∧ (3 : ℤ) ∣ (x - 1))) :
    intInvCollatz x = 2 * x := by
  simp [intInvCollatz_def, h]

/-- `¬ (2 : ℤ) ∣ intInvCollatz x` if and only if `x` takes the `(x - 1) / 3` branch. -/
theorem not_two_dvd_intInvCollatz_iff (x : ℤ) :
    ¬ (2 : ℤ) ∣ intInvCollatz x ↔ Even x ∧ (3 : ℤ) ∣ (x - 1) := by
  rw [intInvCollatz_def]
  split_ifs with h
  · refine ⟨fun _ ↦ h, fun _ hd2 ↦ ?_⟩
    rcases h with ⟨⟨k, hk⟩, hd3⟩
    have hmul : 3 * ((x - 1) / 3) = x - 1 := Int.mul_ediv_cancel' hd3
    obtain ⟨q, hq⟩ := hd2
    omega
  · simp [h]

/-- `intInvCollatz` is a right inverse of `intCollatz` on all of `ℤ`. -/
theorem intCollatz_intInvCollatz (x : ℤ) : intCollatz (intInvCollatz x) = x := by
  by_cases h : Even x ∧ (3 : ℤ) ∣ (x - 1)
  · have hnd : ¬ (2 : ℤ) ∣ intInvCollatz x := (not_two_dvd_intInvCollatz_iff x).mpr h
    rw [intCollatz_def, ite_eq_right_iff.mpr (fun hd2 ↦ absurd hd2 hnd),
      intInvCollatz_of_div h.1 h.2]
    have hmul : 3 * ((x - 1) / 3) = x - 1 := Int.mul_ediv_cancel' h.2
    omega
  · have hd2 : (2 : ℤ) ∣ 2 * x := dvd_mul_right 2 x
    rw [intInvCollatz_of_not_div h, intCollatz_def,
      ite_eq_left_iff.mpr (fun hnd ↦ absurd hd2 hnd)]
    omega

/-- Bundled `Function.RightInverse` witness for `intInvCollatz` and `intCollatz`. -/
theorem intCollatz_rightInverse_intInvCollatz : Function.RightInverse intInvCollatz intCollatz :=
  intCollatz_intInvCollatz

/-- Compatibility of `invCollatz` with `intInvCollatz` under coercion `ℕ → ℤ`. -/
@[simp, norm_cast]
theorem intInvCollatz_natCast (n : ℕ) : (invCollatz n : ℤ) = intInvCollatz (n : ℤ) := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [invCollatz_zero, intInvCollatz_def]
    decide
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    by_cases h : Even n ∧ 1 ≤ n ∧ 3 ∣ (n - 1)
    · have hevz : Even (n : ℤ) := by
        obtain ⟨k, rfl⟩ := h.1
        exact ⟨(k : ℤ), by omega⟩
      have hd3z : (3 : ℤ) ∣ ((n : ℤ) - 1) := by
        obtain ⟨q, hq⟩ := h.2.2
        exact ⟨(q : ℤ), by omega⟩
      rw [invCollatz_of_div h.1 h.2.1 h.2.2, intInvCollatz_of_div hevz hd3z]
      have hmul : 3 * ((n - 1) / 3) = n - 1 := Nat.mul_div_cancel' h.2.2
      have hmulz : 3 * (((n : ℤ) - 1) / 3) = (n : ℤ) - 1 := Int.mul_ediv_cancel' hd3z
      omega
    · have hnz : ¬ (Even (n : ℤ) ∧ (3 : ℤ) ∣ ((n : ℤ) - 1)) := by
        intro ⟨⟨k, hk⟩, ⟨q, hq⟩⟩
        apply h
        refine ⟨⟨k.natAbs, by omega⟩, hn1, ⟨q.natAbs, by omega⟩⟩
      rw [invCollatz_of_not_div h, intInvCollatz_of_not_div hnz]
      push_cast
      ring

end IntInverseCollatz

section InverseCollatzCycles

/-- Dividing-branch predicate `even'` for `invCollatz`: `Even n ∧ 1 ≤ n ∧ 3 ∣ (n - 1)`. -/
def natInvCollatzDivCond (n : ℕ) : Prop :=
  Even n ∧ 1 ≤ n ∧ 3 ∣ (n - 1)

/-- Dividing-branch predicate `even'` for `intInvCollatz`: `Even x ∧ (3 : ℤ) ∣ (x - 1)`. -/
def intInvCollatzDivCond (x : ℤ) : Prop :=
  Even x ∧ (3 : ℤ) ∣ (x - 1)

/-- Definitional equality for `natInvCollatzDivCond`. -/
lemma natInvCollatzDivCond_def (n : ℕ) :
    natInvCollatzDivCond n = (Even n ∧ 1 ≤ n ∧ 3 ∣ (n - 1)) := by
  unfold natInvCollatzDivCond
  rfl

/-- Definitional equality for `intInvCollatzDivCond`. -/
lemma intInvCollatzDivCond_def (x : ℤ) :
    intInvCollatzDivCond x = (Even x ∧ (3 : ℤ) ∣ (x - 1)) := by
  unfold intInvCollatzDivCond
  rfl

/-- `natInvCollatzDivCond n` holds if and only if `invCollatz n` is odd. -/
@[simp]
theorem natInvCollatzDivCond_iff (n : ℕ) :
    natInvCollatzDivCond n ↔ Odd (invCollatz n) :=
  (odd_invCollatz_iff n).symm

/-- `intInvCollatzDivCond x` holds if and only if `¬ (2 : ℤ) ∣ intInvCollatz x`. -/
@[simp]
theorem intInvCollatzDivCond_iff (x : ℤ) :
    intInvCollatzDivCond x ↔ ¬ (2 : ℤ) ∣ intInvCollatz x :=
  (not_two_dvd_intInvCollatz_iff x).symm

/-- Decidability instance for `natInvCollatzDivCond`. -/
instance instDecidablePredNatInvCollatzDivCond : DecidablePred natInvCollatzDivCond := fun n ↦
  inferInstanceAs (Decidable (Even n ∧ 1 ≤ n ∧ 3 ∣ (n - 1)))

/-- Decidability instance for `intInvCollatzDivCond`. -/
instance instDecidablePredIntInvCollatzDivCond : DecidablePred intInvCollatzDivCond := fun x ↦
  inferInstanceAs (Decidable (Even x ∧ (3 : ℤ) ∣ (x - 1)))

private lemma two_dvd_natCast_iff_even (k : ℕ) : (2 : ℤ) ∣ (k : ℤ) ↔ Even k := by
  rw [← even_iff_two_dvd]
  constructor
  · intro ⟨t, ht⟩
    exact ⟨t.natAbs, by omega⟩
  · intro ⟨t, ht⟩
    exact ⟨(t : ℤ), by omega⟩

private lemma not_two_dvd_natCast_iff_odd (k : ℕ) : ¬ (2 : ℤ) ∣ (k : ℤ) ↔ Odd k := by
  rw [two_dvd_natCast_iff_even, Nat.not_even_iff_odd]

private lemma three_mul_sub_eq_of_int_collatz {x y : ℤ} (hcol : intCollatz y = x) :
    3 * y - x = if ¬ (2 : ℤ) ∣ y then -1 else 5 * x := by
  rw [intCollatz_def] at hcol
  split_ifs at hcol ⊢ with hd <;> omega

private lemma two_mul_sub_eq_of_int_collatz {x y : ℤ} (hcol : intCollatz y = x) :
    2 * x - y = if ¬ (2 : ℤ) ∣ y then 5 * y + 2 else 0 := by
  rw [intCollatz_def] at hcol
  split_ifs at hcol ⊢ with hd <;> omega

private lemma pred_collatz_cycle_two_mul_sum_eq_int {m : ℕ} {α : ℕ → ℤ}
    (hpred : ∀ i, intCollatz (α (i + 1)) = α i) (hper : ∀ i, α (i + m) = α i) :
    2 * totalOrbitSum m α =
      5 * (∑ i ∈ Finset.range m, if (2 : ℤ) ∣ α (i + 1) then α i else 0) -
        (∑ i ∈ Finset.range m, if ¬ (2 : ℤ) ∣ α (i + 1) then (1 : ℤ) else 0) := by
  have hshift : ∑ i ∈ Finset.range m, α (i + 1) = totalOrbitSum m α := by
    simpa [totalOrbitSum_def] using sum_range_shift m α hper 1
  have hsum :
      2 * totalOrbitSum m α = ∑ i ∈ Finset.range m, (3 * α (i + 1) - α i) := by
    calc
      2 * totalOrbitSum m α =
          3 * (∑ i ∈ Finset.range m, α (i + 1)) - ∑ i ∈ Finset.range m, α i := by
        rw [hshift, totalOrbitSum_def]
        ring
      _ = ∑ i ∈ Finset.range m, (3 * α (i + 1) - α i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hsum]
  have hterm :
      (∑ i ∈ Finset.range m, (3 * α (i + 1) - α i)) =
        (∑ i ∈ Finset.range m, if (2 : ℤ) ∣ α (i + 1) then 5 * α i else 0) -
          ∑ i ∈ Finset.range m, if ¬ (2 : ℤ) ∣ α (i + 1) then (1 : ℤ) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [three_mul_sub_eq_of_int_collatz (hpred i)]
    by_cases hd : (2 : ℤ) ∣ α (i + 1) <;> simp [hd]
  rw [hterm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

private lemma pred_collatz_cycle_stat_eq_int {m : ℕ} {α : ℕ → ℤ}
    (hpred : ∀ i, intCollatz (α (i + 1)) = α i) (hper : ∀ i, α (i + m) = α i) :
    totalOrbitSum m α =
      5 * orbitSum m (fun x ↦ ¬ (2 : ℤ) ∣ x) α +
        2 * (orbitCount m (fun x ↦ ¬ (2 : ℤ) ∣ x) α : ℤ) := by
  have hshift : ∑ i ∈ Finset.range m, α (i + 1) = totalOrbitSum m α := by
    simpa [totalOrbitSum_def] using sum_range_shift m α hper 1
  have hsum :
      totalOrbitSum m α = ∑ i ∈ Finset.range m, (2 * α i - α (i + 1)) := by
    calc
      totalOrbitSum m α =
          2 * (∑ i ∈ Finset.range m, α i) - ∑ i ∈ Finset.range m, α (i + 1) := by
        rw [hshift, totalOrbitSum_def]
        ring
      _ = ∑ i ∈ Finset.range m, (2 * α i - α (i + 1)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hrew :
      (∑ i ∈ Finset.range m, (2 * α i - α (i + 1))) =
        ∑ i ∈ Finset.range m, if ¬ (2 : ℤ) ∣ α (i + 1) then 5 * α (i + 1) + 2 else 0 :=
    Finset.sum_congr rfl fun i _ ↦ two_mul_sub_eq_of_int_collatz (hpred i)
  have hsh :
      (∑ i ∈ Finset.range m, if ¬ (2 : ℤ) ∣ α (i + 1) then 5 * α (i + 1) + 2 else 0) =
        ∑ i ∈ Finset.range m, if ¬ (2 : ℤ) ∣ α i then 5 * α i + 2 else 0 := by
    simpa [add_comm 1] using
      sum_range_shift m (fun t ↦ if ¬ (2 : ℤ) ∣ α t then 5 * α t + 2 else 0)
        (fun t ↦ by rw [hper t]) 1
  rw [hsum, hrew, hsh, orbitSum_def, orbitCount_def, Nat.cast_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

private lemma pred_nat_rightInverse_int {g : ℕ → ℕ}
    (hg : Function.RightInverse g collatz) (x : ℕ) :
    intCollatz (g x : ℤ) = (x : ℤ) := by
  rw [← intCollatz_natCast, hg x]

/-- Sharp cycle equation $2 S = 5 S_{\mathrm{odd}'} - N_{\mathrm{even}'}$ for `intInvCollatz`
cycles. -/
theorem invCollatz_cycle_two_mul_sum_eq_int {m : ℕ} {α : ℕ → ℤ}
    (hstep : ∀ i, α (i + 1) = intInvCollatz (α i)) (hper : ∀ i, α (i + m) = α i) :
    2 * totalOrbitSum m α =
      5 * orbitSum m (fun x ↦ ¬ intInvCollatzDivCond x) α -
        (orbitCount m intInvCollatzDivCond α : ℤ) := by
  have hpred : ∀ i, intCollatz (α (i + 1)) = α i := fun i ↦ by
    rw [hstep i, intCollatz_intInvCollatz]
  have hbase := pred_collatz_cycle_two_mul_sum_eq_int hpred hper
  rw [orbitSum_def, orbitCount_def, Nat.cast_sum]
  refine hbase.trans (congrArg₂ (· - ·) ?_ ?_)
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd : (2 : ℤ) ∣ α (i + 1) ↔ ¬ intInvCollatzDivCond (α i) := by
      rw [hstep i, intInvCollatzDivCond_iff, not_not]
    simp only [hd]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnd : ¬ (2 : ℤ) ∣ α (i + 1) ↔ intInvCollatzDivCond (α i) := by
      rw [hstep i, intInvCollatzDivCond_iff]
    simp only [hnd, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Inverse-cycle inequality $2 S \le 5 S_{\mathrm{odd}'} - N_{\mathrm{even}'}$ for periodic
`intInvCollatz` orbits. -/
theorem invCollatz_cycle_stat_le_int {m : ℕ} {α : ℕ → ℤ}
    (hstep : ∀ i, α (i + 1) = intInvCollatz (α i)) (hper : ∀ i, α (i + m) = α i) :
    2 * totalOrbitSum m α ≤
      5 * orbitSum m (fun x ↦ ¬ intInvCollatzDivCond x) α -
        (orbitCount m intInvCollatzDivCond α : ℤ) :=
  (invCollatz_cycle_two_mul_sum_eq_int hstep hper).le

/-- Sharp cycle equation $2 S = 5 S_{\mathrm{odd}'} - N_{\mathrm{even}'}$ for any candidate
right inverse `g` of `collatz`, where `even'` selects `Odd (g x)` (the dividing preimage
branch) and `odd'` selects `Even (g x)` (the doubling `2 * x` branch). -/
theorem rightInverse_collatz_cycle_two_mul_sum_eq {g : ℕ → ℕ}
    (hg : Function.RightInverse g collatz) {m : ℕ} {α : ℕ → ℕ}
    (hstep : ∀ i, α (i + 1) = g (α i)) (hper : ∀ i, α (i + m) = α i) :
    2 * totalOrbitSum m (fun i ↦ (α i : ℤ)) =
      5 * (∑ i ∈ Finset.range m, if Even (g (α i)) then (α i : ℤ) else 0) -
        (∑ i ∈ Finset.range m, if Odd (g (α i)) then (1 : ℤ) else 0) := by
  have hpred : ∀ i, intCollatz (α (i + 1) : ℤ) = (α i : ℤ) := fun i ↦ by
    rw [hstep i]
    exact pred_nat_rightInverse_int hg (α i)
  have hperz : ∀ i, (α (i + m) : ℤ) = (α i : ℤ) := fun i ↦ by rw [hper i]
  have hbase := pred_collatz_cycle_two_mul_sum_eq_int (α := fun t ↦ (α t : ℤ)) hpred hperz
  refine hbase.trans (congrArg₂ (· - ·) ?_ ?_)
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev : (2 : ℤ) ∣ (α (i + 1) : ℤ) ↔ Even (g (α i)) := by
      rw [hstep i, two_dvd_natCast_iff_even]
    simp only [hev]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hod : ¬ (2 : ℤ) ∣ (α (i + 1) : ℤ) ↔ Odd (g (α i)) := by
      rw [hstep i, not_two_dvd_natCast_iff_odd]
    simp only [hod]

/-- Inverse-cycle inequality $2 S \le 5 S_{\mathrm{odd}'} - N_{\mathrm{even}'}$ for any
candidate right inverse `g` of `collatz`. -/
theorem rightInverse_collatz_cycle_stat_le {g : ℕ → ℕ}
    (hg : Function.RightInverse g collatz) {m : ℕ} {α : ℕ → ℕ}
    (hstep : ∀ i, α (i + 1) = g (α i)) (hper : ∀ i, α (i + m) = α i) :
    2 * totalOrbitSum m (fun i ↦ (α i : ℤ)) ≤
      5 * (∑ i ∈ Finset.range m, if Even (g (α i)) then (α i : ℤ) else 0) -
        (∑ i ∈ Finset.range m, if Odd (g (α i)) then (1 : ℤ) else 0) :=
  (rightInverse_collatz_cycle_two_mul_sum_eq hg hstep hper).le

/-- Sharp cycle equation $2 S = 5 S_{\mathrm{odd}'} - N_{\mathrm{even}'}$ for `invCollatz`
cycles. -/
theorem invCollatz_cycle_two_mul_sum_eq {m : ℕ} {α : ℕ → ℕ}
    (hstep : ∀ i, α (i + 1) = invCollatz (α i)) (hper : ∀ i, α (i + m) = α i) :
    2 * totalOrbitSum m (fun i ↦ (α i : ℤ)) =
      5 * (∑ i ∈ Finset.range m, if ¬ natInvCollatzDivCond (α i) then (α i : ℤ) else 0) -
        (∑ i ∈ Finset.range m, if natInvCollatzDivCond (α i) then (1 : ℤ) else 0) := by
  have h := rightInverse_collatz_cycle_two_mul_sum_eq collatz_rightInverse_invCollatz
    hstep hper
  refine h.trans (congrArg₂ (· - ·) ?_ ?_)
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [natInvCollatzDivCond_iff, Nat.not_odd_iff_even]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [natInvCollatzDivCond_iff]

/-- Inverse-cycle inequality $2 S \le 5 S_{\mathrm{odd}'} - N_{\mathrm{even}'}$ for
`invCollatz` cycles. -/
theorem invCollatz_cycle_stat_le {m : ℕ} {α : ℕ → ℕ}
    (hstep : ∀ i, α (i + 1) = invCollatz (α i)) (hper : ∀ i, α (i + m) = α i) :
    2 * totalOrbitSum m (fun i ↦ (α i : ℤ)) ≤
      5 * (∑ i ∈ Finset.range m, if ¬ natInvCollatzDivCond (α i) then (α i : ℤ) else 0) -
        (∑ i ∈ Finset.range m, if natInvCollatzDivCond (α i) then (1 : ℤ) else 0) :=
  (invCollatz_cycle_two_mul_sum_eq hstep hper).le

/-- Pure algebraic deduction of the three inverse-branch cycle inequalities from
$S = S_{\mathrm{even}'} + S_{\mathrm{odd}'}$, $2 S \le 5 S_{\mathrm{odd}'} - N_{\mathrm{even}'}$,
$S = 5 S_{\mathrm{odd}} + 2 N_{\mathrm{odd}}$, and $N_{\mathrm{even}'} \le N_{\mathrm{odd}}$. -/
theorem inv_inequalities_of_stat_bounds {S S_even' S_odd' S_odd N_even' N_odd : ℤ}
    (hpart : S = S_even' + S_odd') (h5 : 2 * S ≤ 5 * S_odd' - N_even')
    (heq : S = 5 * S_odd + 2 * N_odd) (hcount : N_even' ≤ N_odd) :
    S_even' ≤ 3 * S_odd + 2 * N_odd - N_even' ∧
      2 * S_odd + N_even' ≤ S_odd' ∧
      S_even' - S_odd' ≤ S_odd + 2 * N_odd - 2 * N_even' := by
  have hodd' : 2 * S_odd + N_even' ≤ S_odd' := by linarith
  exact ⟨by linarith, hodd', by linarith⟩

private lemma rightInverse_collatz_cycle_collatz_eq {g : ℕ → ℕ}
    (hg : Function.RightInverse g collatz) {m : ℕ} {α : ℕ → ℕ}
    (hstep : ∀ i, α (i + 1) = g (α i)) (hper : ∀ i, α (i + m) = α i) :
    totalOrbitSum m (fun i ↦ (α i : ℤ)) =
      5 * (∑ i ∈ Finset.range m, if Odd (α i) then (α i : ℤ) else 0) +
        2 * (∑ i ∈ Finset.range m, if Odd (α i) then (1 : ℤ) else 0) := by
  have hpred : ∀ i, intCollatz (α (i + 1) : ℤ) = (α i : ℤ) := fun i ↦ by
    rw [hstep i]
    exact pred_nat_rightInverse_int hg (α i)
  have hperz : ∀ i, (α (i + m) : ℤ) = (α i : ℤ) := fun i ↦ by rw [hper i]
  have hst := pred_collatz_cycle_stat_eq_int (α := fun t ↦ (α t : ℤ)) hpred hperz
  refine hst.trans ?_
  rw [orbitSum_def, orbitCount_def, Nat.cast_sum]
  congr 1
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [not_two_dvd_natCast_iff_odd]
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [not_two_dvd_natCast_iff_odd, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Branch-count identities $N_{\mathrm{even}'} = N_{\mathrm{odd}}$ and
$N_{\mathrm{odd}'} = N_{\mathrm{even}}$ on any periodic orbit of a step map `g : ℕ → ℕ`. -/
theorem step_cycle_parity_count_eq {g : ℕ → ℕ} {m : ℕ} {α : ℕ → ℕ}
    (hstep : ∀ i, α (i + 1) = g (α i)) (hper : ∀ i, α (i + m) = α i) :
    (∑ i ∈ Finset.range m, if Odd (g (α i)) then 1 else 0) =
        (∑ i ∈ Finset.range m, if Odd (α i) then 1 else 0) ∧
      (∑ i ∈ Finset.range m, if Even (g (α i)) then 1 else 0) =
        (∑ i ∈ Finset.range m, if Even (α i) then 1 else 0) := by
  have hodd_eq :
      (∑ i ∈ Finset.range m, if Odd (g (α i)) then 1 else 0) =
        ∑ i ∈ Finset.range m, if Odd (α i) then 1 else 0 := by
    calc
      (∑ i ∈ Finset.range m, if Odd (g (α i)) then 1 else 0) =
          ∑ i ∈ Finset.range m, if Odd (α (i + 1)) then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hstep i]
      _ = ∑ i ∈ Finset.range m, if Odd (α i) then 1 else 0 :=
        sum_range_shift m (fun t ↦ if Odd (α t) then 1 else 0) (fun t ↦ by rw [hper t]) 1
  have hev_eq :
      (∑ i ∈ Finset.range m, if Even (g (α i)) then 1 else 0) =
        ∑ i ∈ Finset.range m, if Even (α i) then 1 else 0 := by
    calc
      (∑ i ∈ Finset.range m, if Even (g (α i)) then 1 else 0) =
          ∑ i ∈ Finset.range m, if Even (α (i + 1)) then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hstep i]
      _ = ∑ i ∈ Finset.range m, if Even (α i) then 1 else 0 :=
        sum_range_shift m (fun t ↦ if Even (α t) then 1 else 0) (fun t ↦ by rw [hper t]) 1
  exact ⟨hodd_eq, hev_eq⟩

/-- Combined inverse-branch sum inequalities for any candidate right inverse `g` of `collatz`. -/
theorem rightInverse_collatz_cycle_inequalities {g : ℕ → ℕ}
    (hg : Function.RightInverse g collatz) {m : ℕ} {α : ℕ → ℕ}
    (hstep : ∀ i, α (i + 1) = g (α i)) (hper : ∀ i, α (i + m) = α i) :
    (∑ i ∈ Finset.range m, if Odd (g (α i)) then (α i : ℤ) else 0) ≤
        3 * (∑ i ∈ Finset.range m, if Odd (α i) then (α i : ℤ) else 0) +
          2 * (∑ i ∈ Finset.range m, if Odd (α i) then (1 : ℤ) else 0) -
          (∑ i ∈ Finset.range m, if Odd (g (α i)) then (1 : ℤ) else 0) ∧
      2 * (∑ i ∈ Finset.range m, if Odd (α i) then (α i : ℤ) else 0) +
          (∑ i ∈ Finset.range m, if Odd (g (α i)) then (1 : ℤ) else 0) ≤
        (∑ i ∈ Finset.range m, if Even (g (α i)) then (α i : ℤ) else 0) ∧
      (∑ i ∈ Finset.range m, if Odd (g (α i)) then (α i : ℤ) else 0) -
          (∑ i ∈ Finset.range m, if Even (g (α i)) then (α i : ℤ) else 0) ≤
        (∑ i ∈ Finset.range m, if Odd (α i) then (α i : ℤ) else 0) +
          2 * (∑ i ∈ Finset.range m, if Odd (α i) then (1 : ℤ) else 0) -
          2 * (∑ i ∈ Finset.range m, if Odd (g (α i)) then (1 : ℤ) else 0) := by
  have hpart :
      totalOrbitSum m (fun i ↦ (α i : ℤ)) =
        (∑ i ∈ Finset.range m, if Odd (g (α i)) then (α i : ℤ) else 0) +
          ∑ i ∈ Finset.range m, if Even (g (α i)) then (α i : ℤ) else 0 := by
    rw [totalOrbitSum_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases Nat.even_or_odd (g (α i)) with h | h
    · simp [h, Nat.not_odd_iff_even.mpr h]
    · simp [h, Nat.not_even_iff_odd.mpr h]
  have h5 := rightInverse_collatz_cycle_stat_le hg hstep hper
  have heq := rightInverse_collatz_cycle_collatz_eq hg hstep hper
  have hcnt :
      (∑ i ∈ Finset.range m, if Odd (g (α i)) then (1 : ℤ) else 0) ≤
        ∑ i ∈ Finset.range m, if Odd (α i) then (1 : ℤ) else 0 := by
    have hc := (step_cycle_parity_count_eq hstep hper).1
    have hcz :
        ((∑ i ∈ Finset.range m, if Odd (g (α i)) then (1 : ℕ) else 0 : ℕ) : ℤ) =
          ((∑ i ∈ Finset.range m, if Odd (α i) then (1 : ℕ) else 0 : ℕ) : ℤ) :=
      congrArg (Nat.cast : ℕ → ℤ) hc
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hcz
    exact hcz.le
  exact inv_inequalities_of_stat_bounds hpart h5 heq hcnt

/-- Branch-count identities $N_{\mathrm{even}'} = N_{\mathrm{odd}}$ and
$N_{\mathrm{odd}'} = N_{\mathrm{even}}$ on any `invCollatz` cycle. -/
theorem invCollatz_cycle_count_eq {m : ℕ} {α : ℕ → ℕ}
    (hstep : ∀ i, α (i + 1) = invCollatz (α i)) (hper : ∀ i, α (i + m) = α i) :
    (∑ i ∈ Finset.range m, if natInvCollatzDivCond (α i) then 1 else 0) =
        (∑ i ∈ Finset.range m, if Odd (α i) then 1 else 0) ∧
      (∑ i ∈ Finset.range m, if ¬ natInvCollatzDivCond (α i) then 1 else 0) =
        (∑ i ∈ Finset.range m, if Even (α i) then 1 else 0) := by
  have h := step_cycle_parity_count_eq hstep hper
  simpa only [natInvCollatzDivCond_iff, Nat.not_odd_iff_even] using h

/-- Branch-sum inequality `S_{even'} ≤ 3 S_{odd} + 2 N_{odd} - N_{even'}` for `invCollatz`
cycles. -/
theorem invCollatz_cycle_even'_le {m : ℕ} {α : ℕ → ℕ}
    (hstep : ∀ i, α (i + 1) = invCollatz (α i)) (hper : ∀ i, α (i + m) = α i) :
    (∑ i ∈ Finset.range m, if natInvCollatzDivCond (α i) then (α i : ℤ) else 0) ≤
      3 * (∑ i ∈ Finset.range m, if Odd (α i) then (α i : ℤ) else 0) +
        2 * (∑ i ∈ Finset.range m, if Odd (α i) then (1 : ℤ) else 0) -
        (∑ i ∈ Finset.range m, if natInvCollatzDivCond (α i) then (1 : ℤ) else 0) := by
  have h := (rightInverse_collatz_cycle_inequalities collatz_rightInverse_invCollatz
    hstep hper).1
  simpa only [natInvCollatzDivCond_iff] using h

/-- Branch-sum inequality `S_{odd'} ≥ 2 S_{odd} + N_{even'}` for `invCollatz` cycles. -/
theorem invCollatz_cycle_odd'_ge {m : ℕ} {α : ℕ → ℕ}
    (hstep : ∀ i, α (i + 1) = invCollatz (α i)) (hper : ∀ i, α (i + m) = α i) :
    2 * (∑ i ∈ Finset.range m, if Odd (α i) then (α i : ℤ) else 0) +
        (∑ i ∈ Finset.range m, if natInvCollatzDivCond (α i) then (1 : ℤ) else 0) ≤
      ∑ i ∈ Finset.range m, if ¬ natInvCollatzDivCond (α i) then (α i : ℤ) else 0 := by
  have h := (rightInverse_collatz_cycle_inequalities collatz_rightInverse_invCollatz
    hstep hper).2.1
  simpa only [natInvCollatzDivCond_iff, Nat.not_odd_iff_even] using h

/-- Branch-sum difference inequality `S_{even'} - S_{odd'} ≤ S_{odd} + 2 N_{odd} - 2 N_{even'}`
for `invCollatz` cycles. -/
theorem invCollatz_cycle_diff_le {m : ℕ} {α : ℕ → ℕ}
    (hstep : ∀ i, α (i + 1) = invCollatz (α i)) (hper : ∀ i, α (i + m) = α i) :
    (∑ i ∈ Finset.range m, if natInvCollatzDivCond (α i) then (α i : ℤ) else 0) -
        (∑ i ∈ Finset.range m, if ¬ natInvCollatzDivCond (α i) then (α i : ℤ) else 0) ≤
      (∑ i ∈ Finset.range m, if Odd (α i) then (α i : ℤ) else 0) +
        2 * (∑ i ∈ Finset.range m, if Odd (α i) then (1 : ℤ) else 0) -
        2 * (∑ i ∈ Finset.range m, if natInvCollatzDivCond (α i) then (1 : ℤ) else 0) := by
  have h := (rightInverse_collatz_cycle_inequalities collatz_rightInverse_invCollatz
    hstep hper).2.2
  simpa only [natInvCollatzDivCond_iff, Nat.not_odd_iff_even] using h

/-- Concrete witness on `(1, 2, 4)` under `invCollatz`: `2 * S = 14 = 5 * 3 - 1`. -/
theorem invCollatz_cycle_trivial_witness :
    2 * totalOrbitSum 3 (fun i ↦ (invCollatz^[i] 1 : ℤ)) =
      5 * (∑ i ∈ Finset.range 3, if ¬ natInvCollatzDivCond (invCollatz^[i] 1) then
          (invCollatz^[i] 1 : ℤ) else 0) -
        (∑ i ∈ Finset.range 3,
          if natInvCollatzDivCond (invCollatz^[i] 1) then (1 : ℤ) else 0) := by
  refine invCollatz_cycle_two_mul_sum_eq
    (fun i ↦ Function.iterate_succ_apply' invCollatz i 1) ?_
  intro i
  have h3 : invCollatz^[3] 1 = 1 := by simp [Function.iterate_succ_apply']
  rw [Function.iterate_add_apply, h3]

/-- Concrete witness on `(-2, -1)` under `intInvCollatz`: `2 * S = -6 = 5 * (-1) - 1`. -/
theorem invCollatz_cycle_neg_witness :
    2 * totalOrbitSum 2 (fun i ↦ intInvCollatz^[i] (-2)) =
      5 * orbitSum 2 (fun x ↦ ¬ intInvCollatzDivCond x) (fun i ↦ intInvCollatz^[i] (-2)) -
        (orbitCount 2 intInvCollatzDivCond (fun i ↦ intInvCollatz^[i] (-2)) : ℤ) := by
  refine invCollatz_cycle_two_mul_sum_eq_int
    (fun i ↦ Function.iterate_succ_apply' intInvCollatz i (-2)) ?_
  intro i
  have h2 : intInvCollatz^[2] (-2) = -2 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, intInvCollatz_def]
    decide
  rw [Function.iterate_add_apply, h2]

end InverseCollatzCycles

section OrbitPrefixIdentities

/-- Unconditional integer Collatz finite orbit-prefix identity: for any `n : ℤ` and `k : ℕ`,
`S(k) - (5 S_{odd}(k) + 2 N_{odd}(k)) = 2 * (n - intCollatz^[k] n)`. -/
theorem collatz_orbit_prefix_identity_int (n : ℤ) (k : ℕ) :
    totalOrbitSum k (fun i ↦ intCollatz^[i] n) -
        (5 * orbitSum k (fun x ↦ ¬ (2 : ℤ) ∣ x) (fun i ↦ intCollatz^[i] n) +
          2 * (orbitCount k (fun x ↦ ¬ (2 : ℤ) ∣ x) (fun i ↦ intCollatz^[i] n) : ℤ)) =
      2 * (n - intCollatz^[k] n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [totalOrbitSum_succ, orbitSum_succ, orbitCount_succ, Nat.cast_add]
    have hstep := two_mul_sub_eq_of_int_collatz
      (rfl : intCollatz (intCollatz^[k] n) = intCollatz (intCollatz^[k] n))
    rw [← Function.iterate_succ_apply' intCollatz k n] at hstep
    by_cases hd : (2 : ℤ) ∣ intCollatz^[k] n
    · simp only [hd, not_true_eq_false, ↓reduceIte, Nat.cast_zero, add_zero] at hstep ⊢
      linarith
    · simp only [hd, not_false_eq_true, ↓reduceIte, Nat.cast_one] at hstep ⊢
      linarith

/-- Unconditional natural-number Collatz finite orbit-prefix identity: for any `n k : ℕ`,
`S(k) - (5 S_{odd}(k) + 2 N_{odd}(k)) = 2 * (n - collatz^[k] n)`. -/
theorem collatz_orbit_prefix_identity (n k : ℕ) :
    (∑ i ∈ Finset.range k, (collatz^[i] n : ℤ)) -
        (5 * (∑ i ∈ Finset.range k,
            if Odd (collatz^[i] n) then (collatz^[i] n : ℤ) else 0) +
          2 * ∑ i ∈ Finset.range k, if Odd (collatz^[i] n) then (1 : ℤ) else 0) =
      2 * ((n : ℤ) - (collatz^[k] n : ℤ)) := by
  have hz := collatz_orbit_prefix_identity_int (n : ℤ) k
  rw [totalOrbitSum_def, orbitSum_def, orbitCount_def, Nat.cast_sum] at hz
  simp only [← intCollatz_iterate_natCast, not_two_dvd_natCast_iff_odd, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero] at hz
  exact hz

/-- Unconditional orbit-to-two prefix identity: whenever `collatz^[m] n = 2`, the orbit prefix
`(n, collatz n, ..., 2)` of length `m + 1` satisfies `S - (5 S_{odd} + 2 N_{odd}) = 2 * (n - 1)`
in both `ℤ` and `ℕ` (when `1 ≤ n`). -/
theorem collatz_orbit_to_two_identity {n m : ℕ} (hn : 1 ≤ n) (hm : collatz^[m] n = 2) :
    (∑ i ∈ Finset.range (m + 1), (collatz^[i] n : ℤ)) -
          (5 * (∑ i ∈ Finset.range (m + 1),
              if Odd (collatz^[i] n) then (collatz^[i] n : ℤ) else 0) +
            2 * ∑ i ∈ Finset.range (m + 1), if Odd (collatz^[i] n) then (1 : ℤ) else 0) =
        2 * ((n : ℤ) - 1) ∧
      (∑ i ∈ Finset.range (m + 1), collatz^[i] n) -
          (5 * (∑ i ∈ Finset.range (m + 1),
              if Odd (collatz^[i] n) then collatz^[i] n else 0) +
            2 * ∑ i ∈ Finset.range (m + 1), if Odd (collatz^[i] n) then 1 else 0) =
        2 * (n - 1) := by
  have hm1 : collatz^[m + 1] n = 1 := by
    rw [Function.iterate_succ_apply', hm, collatz_two]
  have hid := collatz_orbit_prefix_identity n (m + 1)
  rw [hm1, Nat.cast_one] at hid
  refine ⟨hid, Nat.cast_injective (R := ℤ) ?_⟩
  set S : ℕ := ∑ i ∈ Finset.range (m + 1), collatz^[i] n
  set S_odd : ℕ := ∑ i ∈ Finset.range (m + 1), if Odd (collatz^[i] n) then collatz^[i] n else 0
  set N_odd : ℕ := ∑ i ∈ Finset.range (m + 1), if Odd (collatz^[i] n) then 1 else 0
  have hid' : (S : ℤ) - (5 * (S_odd : ℤ) + 2 * (N_odd : ℤ)) = 2 * ((n : ℤ) - 1) := by
    simpa only [S, S_odd, N_odd, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using hid
  have hle : 5 * S_odd + 2 * N_odd ≤ S := by
    rw [← Nat.cast_le (α := ℤ)]
    push_cast
    linarith
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hn]
  push_cast
  exact hid'

/-- Conditional on `Nat.CollatzConjecture`, for every positive `n ≥ 1` the first hitting orbit
`n, collatz n, ..., 2` of length `m + 1` satisfies `S - (5 S_{odd} + 2 N_{odd}) = 2 * (n - 1)`. -/
theorem collatz_orbit_to_two_identity_of_conjecture (hc : Nat.CollatzConjecture) (n : ℕ)
    (hn : 1 ≤ n) :
    ∃ m : ℕ, collatz^[m] n = 2 ∧ (∀ j < m, collatz^[j] n ≠ 2) ∧
      (∑ i ∈ Finset.range (m + 1), collatz^[i] n) -
        (5 * (∑ i ∈ Finset.range (m + 1),
            if Odd (collatz^[i] n) then collatz^[i] n else 0) +
          2 * ∑ i ∈ Finset.range (m + 1), if Odd (collatz^[i] n) then 1 else 0) =
        2 * (n - 1) := by
  classical
  have hc' := (collatzConjecture_iff_collatz.mp hc) n hn
  obtain ⟨k, hk1, hk⟩ := hc'
  have hex2 : ∃ j : ℕ, collatz^[j] n = 2 := by
    refine ⟨k - 1, ?_⟩
    have hsucc : k = Nat.succ (k - 1) := by omega
    have hcol : collatz (collatz^[k - 1] n) = 1 := by
      rw [hsucc, Function.iterate_succ_apply'] at hk
      exact hk
    have hpos : 1 ≤ collatz^[k - 1] n := collatz_iterate_pos hn (k - 1)
    rw [collatz_def] at hcol
    split_ifs at hcol with ho
    · omega
    · have hev : collatz^[k - 1] n % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
      omega
  let m : ℕ := Nat.find hex2
  have hm : collatz^[m] n = 2 := Nat.find_spec hex2
  have hmin : ∀ j < m, collatz^[j] n ≠ 2 := fun j hj ↦ Nat.find_min hex2 hj
  exact ⟨m, hm, hmin, (collatz_orbit_to_two_identity hn hm).2⟩

/-- Concrete prefix witness at `n = 1` (`[1, 4, 2]`, `m = 2`): `S - (5 S_odd + 2 N_odd) = 0`. -/
theorem collatz_orbit_to_two_one_witness :
    (∑ i ∈ Finset.range 3, collatz^[i] 1) -
        (5 * (∑ i ∈ Finset.range 3, if Odd (collatz^[i] 1) then collatz^[i] 1 else 0) +
          2 * ∑ i ∈ Finset.range 3, if Odd (collatz^[i] 1) then 1 else 0) = 0 :=
  (collatz_orbit_to_two_identity (n := 1) (m := 2) (by decide) collatz_iterate_two_one).2

/-- Concrete prefix witness at `n = 2` (`[2]`, `m = 0`): `S - (5 S_odd + 2 N_odd) = 2`. -/
theorem collatz_orbit_to_two_two_witness :
    (∑ i ∈ Finset.range 1, collatz^[i] 2) -
        (5 * (∑ i ∈ Finset.range 1, if Odd (collatz^[i] 2) then collatz^[i] 2 else 0) +
          2 * ∑ i ∈ Finset.range 1, if Odd (collatz^[i] 2) then 1 else 0) = 2 :=
  (collatz_orbit_to_two_identity (n := 2) (m := 0) (by decide) rfl).2

/-- Concrete prefix witness at `n = 3` (`[3, 10, 5, 16, 8, 4, 2]`, `m = 6`):
`S - (5 S_odd + 2 N_odd) = 4`. -/
theorem collatz_orbit_to_two_three_witness :
    (∑ i ∈ Finset.range 7, collatz^[i] 3) -
        (5 * (∑ i ∈ Finset.range 7, if Odd (collatz^[i] 3) then collatz^[i] 3 else 0) +
          2 * ∑ i ∈ Finset.range 7, if Odd (collatz^[i] 3) then 1 else 0) = 4 :=
  (collatz_orbit_to_two_identity (n := 3) (m := 6) (by decide) collatz_iterate_six_three).2

/-- Concrete prefix witness at `n = 7` (`m = 15`): `S - (5 S_odd + 2 N_odd) = 12`. -/
theorem collatz_orbit_to_two_seven_witness :
    (∑ i ∈ Finset.range 16, collatz^[i] 7) -
        (5 * (∑ i ∈ Finset.range 16, if Odd (collatz^[i] 7) then collatz^[i] 7 else 0) +
          2 * ∑ i ∈ Finset.range 16, if Odd (collatz^[i] 7) then 1 else 0) = 12 :=
  (collatz_orbit_to_two_identity (n := 7) (m := 15) (by decide) collatz_iterate_fifteen_seven).2

end OrbitPrefixIdentities

end Papers.arxiv_2103_12251
