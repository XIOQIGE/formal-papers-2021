module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinny Pagano, "A $p$-adic Approach To
   Piecewise Polynomial Dynamical Systems", arXiv:2103.12251, https://arxiv.org/abs/2103.12251.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumberTheory.Collatz.Basic
public import Papers.arxiv_2103_12251.PadicCorrespondence
public import Papers.arxiv_2103_12251.CycleEquations

import Mathlib.Tactic.Ring

/-!
# Uncompressed Collatz Dynamics and Cycle Corollaries

Uncompressed Collatz maps on $\mathbb{N}$ and $\mathbb{Z}$, equivalence with the compressed
Collatz step map and `Nat.CollatzConjecture`, the cycle-to-divergence reduction (in both
`Filter.Tendsto` and `BddAbove` formulations), and the Collatz specializations of the $p$-adic
correspondence theorem, weighted integer cycle identity, odd-term sum identity, and cycle
statistics equation $S = 5 S_{\mathrm{odd}} + 2 N_{\mathrm{odd}}$. All proofs rely only on
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_12251.collatz`, `Papers.arxiv_2103_12251.intCollatz`:
  the uncompressed Collatz $3n + 1$ map on $\mathbb{N}$ and $\mathbb{Z}$, with `*_def`,
  `@[simp, grind =]` evaluation lemmas, concrete iterate witnesses
  (`collatz_iterate_two_one`, `collatz_iterate_six_three`, `collatz_iterate_fifteen_seven`),
  and compatibility with `Nat.collatzStep` and `piecewisePolyIntMap 2 X (3 * X + 1)`.
- `Papers.arxiv_2103_12251.collatzConjecture_iff_collatz`,
  `Papers.arxiv_2103_12251.collatz_no_nontrivial_cycles_reduces`,
  `Papers.arxiv_2103_12251.collatz_no_nontrivial_cycles_reduces_bddAbove`:
  equivalence of `Nat.CollatzConjecture` with termination of `collatz`, and the reduction of
  `Nat.CollatzConjecture` to non-divergence / trajectory boundedness under the absence of
  non-trivial positive Collatz cycles.
- `Papers.arxiv_2103_12251.collatz_twoadic_correspondence_int`,
  `Papers.arxiv_2103_12251.collatz_twoadic_correspondence`,
  `Papers.arxiv_2103_12251.collatz_twoadic_correspondence_subtype`,
  `Papers.arxiv_2103_12251.collatz_twoadic_correspondence_padic`:
  $2$-adic correspondence identities for Collatz orbits in $\mathbb{Z}_2$ and $\mathbb{Q}_2$.
- `Papers.arxiv_2103_12251.collatz_cycle_mul_pow_sub_one_eq_int`,
  `Papers.arxiv_2103_12251.collatz_cycle_mul_pow_sub_one_eq`:
  weighted $\mathbb{Z}_2$-to-$\mathbb{Z}$ Collatz cycle identities over $\mathbb{Z}$ and
  $\mathbb{N}$.
- `Papers.arxiv_2103_12251.collatz_cycle_sum_eq_int`,
  `Papers.arxiv_2103_12251.collatz_cycle_sum_eq`:
  odd-term sum identities for Collatz cycles over $\mathbb{Z}$ and $\mathbb{N}$.
- `Papers.arxiv_2103_12251.collatz_cycle_stat_eq_int`,
  `Papers.arxiv_2103_12251.collatz_cycle_stat_eq`:
  the cycle-statistics equation $S = 5 S_{\mathrm{odd}} + 2 N_{\mathrm{odd}}$, together with
  concrete witnesses `collatz_cycle_stat_trivial_witness`,
  `collatz_cycle_stat_neg_one_witness`, and `collatz_cycle_stat_neg_five_witness`.

## Source correspondence

- `arXiv:2103.12251` (`main.tex`, Abstract at lines 38–41): `collatz`,
  `collatzConjecture_iff_collatz`, `collatz_no_nontrivial_cycles_reduces`, and
  `collatz_no_nontrivial_cycles_reduces_bddAbove`.
- `arXiv:2103.12251` (`main.tex`, Corollary `` at lines
  133–136): `collatz_twoadic_correspondence_int`, `collatz_twoadic_correspondence`,
  `collatz_twoadic_correspondence_subtype`, and `collatz_twoadic_correspondence_padic`.
- `arXiv:2103.12251` (`main.tex`, Corollary `` at lines 150–155):
  `collatz_cycle_mul_pow_sub_one_eq_int` and `collatz_cycle_mul_pow_sub_one_eq`.
- `arXiv:2103.12251` (`main.tex`, Corollary `` at lines 168–173):
  `collatz_cycle_sum_eq_int` and `collatz_cycle_sum_eq`.
- `arXiv:2103.12251` (`main.tex`, Equation `` at lines 190–193):
  `collatz_cycle_stat_eq_int`, `collatz_cycle_stat_eq`, and the concrete cycle witnesses.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_12251

open PaperLib

section UncompressedCollatz

/-- The uncompressed Collatz map $\mathrm{Col} : \mathbb{N} \to \mathbb{N}$, sending odd $n$ to
$3n + 1$ and even $n$ to $n / 2$. -/
def collatz (n : ℕ) : ℕ :=
  if Odd n then 3 * n + 1 else n / 2

/-- Definitional equality for `collatz`. -/
lemma collatz_def (n : ℕ) : collatz n = if Odd n then 3 * n + 1 else n / 2 := by
  unfold collatz
  rfl

/-- `collatz` fixes `0`. -/
@[simp, grind =]
theorem collatz_zero : collatz 0 = 0 := by
  simp [collatz_def]

/-- `collatz` maps `1` to `4`. -/
@[simp, grind =]
theorem collatz_one : collatz 1 = 4 := by
  simp [collatz_def]

/-- `collatz` maps `2` to `1`. -/
@[simp, grind =]
theorem collatz_two : collatz 2 = 1 := by
  simp [collatz_def]

/-- `collatz` maps `4` to `2`. -/
@[simp, grind =]
theorem collatz_four : collatz 4 = 2 := by
  rw [collatz_def]
  decide

/-- Evaluation of `collatz` on an even natural number. -/
theorem collatz_of_even {n : ℕ} (hn : Even n) : collatz n = n / 2 := by
  have hno : ¬ Odd n := Nat.not_odd_iff_even.mpr hn
  simp [collatz_def, hno]

/-- Evaluation of `collatz` on an odd natural number. -/
theorem collatz_of_odd {n : ℕ} (hn : Odd n) : collatz n = 3 * n + 1 := by
  simp [collatz_def, hn]

/-- Evaluation of `collatz` on `2 * n`. -/
@[simp, grind =]
theorem collatz_two_mul (n : ℕ) : collatz (2 * n) = n := by
  rw [collatz_of_even (even_two_mul n)]
  omega

/-- Evaluation of `collatz` on `2 * n + 1`. -/
@[simp, grind =]
theorem collatz_two_mul_add_one (n : ℕ) : collatz (2 * n + 1) = 6 * n + 4 := by
  rw [collatz_of_odd ⟨n, rfl⟩]
  ring

/-- `collatz` preserves strict positivity. -/
theorem collatz_pos {n : ℕ} (hn : 0 < n) : 0 < collatz n := by
  rcases Nat.even_or_odd n with h | h
  · rw [collatz_of_even h]
    obtain ⟨k, rfl⟩ := h
    omega
  · rw [collatz_of_odd h]
    omega

/-- Iterates of `collatz` preserve strict positivity. -/
theorem collatz_iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < collatz^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact collatz_pos ih

/-- Two iterates of `collatz` send `1` to `2`. -/
theorem collatz_iterate_two_one : collatz^[2] 1 = 2 := by
  simp [Function.iterate_succ_apply']

/-- Six iterates of `collatz` send `3` to `2`. -/
theorem collatz_iterate_six_three : collatz^[6] 3 = 2 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, collatz_def]
  decide

/-- Fifteen iterates of `collatz` send `7` to `2`. -/
theorem collatz_iterate_fifteen_seven : collatz^[15] 7 = 2 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, collatz_def]
  decide

/-- Exact periodicity of the trivial `1 → 4 → 2 → 1` orbit under `collatz`. -/
theorem collatz_iterate_one_mod_three (k : ℕ) : collatz^[3 * k] 1 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep3 : collatz^[3] 1 = 1 := by simp [Function.iterate_succ_apply']
    have hmul : 3 * (k + 1) = 3 * k + 3 := by ring
    rw [hmul, add_comm, Function.iterate_add_apply, ih, hstep3]

/-- On even natural numbers, `Nat.collatzStep` equals one step of `collatz`. -/
theorem collatzStep_eq_collatz_of_even {n : ℕ} (hn : Even n) : Nat.collatzStep n = collatz n := by
  rw [Nat.collatzStep_of_even hn, collatz_of_even hn]

/-- On odd natural numbers, `Nat.collatzStep` equals two steps of `collatz`. -/
theorem collatzStep_eq_collatz_collatz_of_odd {n : ℕ} (hn : Odd n) :
    Nat.collatzStep n = collatz (collatz n) := by
  have hev : Even (3 * n + 1) := by
    obtain ⟨k, rfl⟩ := hn
    exact ⟨3 * k + 2, by ring⟩
  rw [Nat.collatzStep_of_odd hn, collatz_of_odd hn, collatz_of_even hev]

private lemma exists_collatz_iterate_eq_collatzStep_iterate (n k : ℕ) :
    ∃ j : ℕ, collatz^[j] n = Nat.collatzStep^[k] n := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    rw [Function.iterate_succ_apply', ← hj]
    rcases Nat.even_or_odd (collatz^[j] n) with hev | hodd
    · refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply', collatzStep_eq_collatz_of_even hev]
    · refine ⟨j + 2, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        collatzStep_eq_collatz_collatz_of_odd hodd]

private lemma exists_collatzStep_iterate_near_collatz (n m : ℕ) :
    ∃ k : ℕ, Nat.collatzStep^[k] n = collatz^[m] n ∨
      Nat.collatzStep^[k] n = collatz^[m + 1] n := by
  induction m with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ m ih =>
    obtain ⟨k, hk | hk⟩ := ih
    · rcases Nat.even_or_odd (collatz^[m] n) with hev | hodd
      · refine ⟨k + 1, Or.inl ?_⟩
        simp only [Function.iterate_succ_apply'] at hk ⊢
        rw [hk, collatzStep_eq_collatz_of_even hev]
      · refine ⟨k + 1, Or.inr ?_⟩
        simp only [Function.iterate_succ_apply']
        rw [hk, collatzStep_eq_collatz_collatz_of_odd hodd]
    · exact ⟨k, Or.inl hk⟩

/-- `Nat.CollatzConjecture` holds if and only if every positive integer reaches `1` in `k ≥ 1`
steps under the uncompressed Collatz map `collatz`. -/
theorem collatzConjecture_iff_collatz :
    Nat.CollatzConjecture ↔ ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ collatz^[k] n = 1 := by
  rw [Nat.collatzConjecture_iff_exists_zero_le]
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n hn
    obtain ⟨j, hj⟩ := exists_collatz_iterate_eq_collatzStep_iterate n k
    have hj1 : collatz^[j] n = 1 := hj.trans hk
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp only [Function.iterate_zero_apply] at hj1
      subst hj1
      exact ⟨3, by omega, by simp [Function.iterate_succ_apply']⟩
    · exact ⟨j, hjpos, hj1⟩
  · intro h n hn
    obtain ⟨m, -, hm⟩ := h n hn
    obtain ⟨k, hk | hk⟩ := exists_collatzStep_iterate_near_collatz n m
    · exact ⟨k, hk.trans hm⟩
    · have hk4 : Nat.collatzStep^[k] n = 4 := by
        rw [hk, Function.iterate_succ_apply', hm, collatz_one]
      have h4 : Nat.collatzStep 4 = 2 := Nat.collatzStep_of_even ⟨2, rfl⟩
      refine ⟨k + 2, ?_⟩
      rw [add_comm k 2, Function.iterate_add_apply, hk4]
      simp [Function.iterate_succ_apply', h4]

private lemma exists_collatz_iterate_eq_of_not_tendsto {n : ℕ}
    (hnot : ¬ Filter.Tendsto (fun k : ℕ ↦ collatz^[k] n) Filter.atTop Filter.atTop) :
    ∃ i j : ℕ, i < j ∧ collatz^[i] n = collatz^[j] n := by
  rw [Filter.tendsto_atTop_atTop] at hnot
  push Not at hnot
  obtain ⟨B, hB⟩ := hnot
  choose next hnext using hB
  let g : ℕ → ℕ := Nat.rec (next 0) fun _ prev ↦ next (prev + 1)
  have hg_lt : ∀ t : ℕ, collatz^[g t] n < B := fun t ↦ by
    cases t with
    | zero => exact (hnext 0).2
    | succ t => exact (hnext (g t + 1)).2
  have hg_mono : StrictMono g := by
    refine strictMono_nat_of_lt_succ fun t ↦ ?_
    have hle : g t + 1 ≤ g (t + 1) := (hnext (g t + 1)).1
    omega
  let f : Fin (B + 1) → Fin B := fun t ↦ ⟨collatz^[g t.1] n, hg_lt t.1⟩
  obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hval : collatz^[g t₁.1] n = collatz^[g t₂.1] n := congrArg Fin.val heq
  rcases Nat.lt_trichotomy t₁.1 t₂.1 with hlt | heq_nat | hgt
  · exact ⟨g t₁.1, g t₂.1, hg_mono hlt, hval⟩
  · exact absurd (Fin.ext heq_nat) hne
  · exact ⟨g t₂.1, g t₁.1, hg_mono hgt, hval.symm⟩

private lemma tendsto_collatz_atTop_iff_not_bddAbove (n : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ collatz^[k] n) Filter.atTop Filter.atTop ↔
      ¬ BddAbove (Set.range fun k : ℕ ↦ collatz^[k] n) := by
  constructor
  · intro htend ⟨M, hM⟩
    rw [Filter.tendsto_atTop_atTop] at htend
    obtain ⟨K, hK⟩ := htend (M + 1)
    have hle : collatz^[K] n ≤ M := hM ⟨K, rfl⟩
    have hge : M + 1 ≤ collatz^[K] n := hK K le_rfl
    omega
  · intro hunbdd
    by_contra hnot
    obtain ⟨i, j, hij, heq⟩ := exists_collatz_iterate_eq_of_not_tendsto hnot
    set m : ℕ := j - i
    have hm_pos : 0 < m := by omega
    have hstep_m : ∀ k : ℕ, collatz^[i + (k + m)] n = collatz^[i + k] n := fun k ↦ by
      rw [show i + (k + m) = k + j by omega, show i + k = k + i by omega,
        Function.iterate_add_apply, Function.iterate_add_apply, heq]
    have hmul_m : ∀ q r : ℕ, collatz^[i + (m * q + r)] n = collatz^[i + r] n := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        intro r
        rw [show m * (q + 1) + r = (m * q + r) + m by ring, hstep_m, ih]
    refine hunbdd ⟨∑ t ∈ Finset.range j, collatz^[t] n, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hex_lt : ∃ t < j, collatz^[k] n = collatz^[t] n := by
      by_cases hk : k < j
      · exact ⟨k, hk, rfl⟩
      · refine ⟨i + (k - i) % m, by have := Nat.mod_lt (k - i) hm_pos; omega, ?_⟩
        have hdiv : m * ((k - i) / m) + (k - i) % m = k - i := Nat.div_add_mod (k - i) m
        have hk_eq : k = i + (m * ((k - i) / m) + (k - i) % m) := by omega
        exact (congrArg (fun t ↦ collatz^[t] n) hk_eq).trans (hmul_m _ _)
    obtain ⟨t, ht, hkt⟩ := hex_lt
    dsimp only
    rw [hkt]
    exact Finset.single_le_sum (f := fun t ↦ collatz^[t] n) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr ht)

/-- If every positive periodic point of `collatz` lies in `{1, 2, 4}`, then
`Nat.CollatzConjecture` holds if and only if no positive integer has a trajectory diverging to
infinity under `collatz`. -/
theorem collatz_no_nontrivial_cycles_reduces
    (hcyc : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → collatz^[m] n = n → n = 1 ∨ n = 2 ∨ n = 4) :
    Nat.CollatzConjecture ↔
      ∀ n : ℕ, 1 ≤ n →
        ¬ Filter.Tendsto (fun k : ℕ ↦ collatz^[k] n) Filter.atTop Filter.atTop := by
  rw [collatzConjecture_iff_collatz]
  constructor
  · intro hc n hn htend
    obtain ⟨k, -, hk⟩ := hc n hn
    rw [Filter.tendsto_atTop_atTop] at htend
    obtain ⟨K, hK⟩ := htend 2
    have hval : collatz^[k + 3 * K] n = 1 := by
      rw [add_comm k (3 * K), Function.iterate_add_apply, hk, collatz_iterate_one_mod_three]
    have h2 : 2 ≤ collatz^[k + 3 * K] n := hK (k + 3 * K) (by omega)
    omega
  · intro hndiv n hn
    obtain ⟨i, j, hij, heq⟩ := exists_collatz_iterate_eq_of_not_tendsto (hndiv n hn)
    set x : ℕ := collatz^[i] n
    set m : ℕ := j - i
    have hx_pos : 1 ≤ x := collatz_iterate_pos hn i
    have hm_pos : 1 ≤ m := by omega
    have hfix : collatz^[m] x = x := by
      dsimp only [x]
      rw [← Function.iterate_add_apply, show m + i = j by omega, ← heq]
    rcases hcyc x m hx_pos hm_pos hfix with hx1 | hx2 | hx4
    · rcases Nat.eq_zero_or_pos i with rfl | hipos
      · change collatz^[0] n = 1 at hx1
        rw [Function.iterate_zero_apply] at hx1
        exact ⟨3, by omega, by rw [hx1]; simp [Function.iterate_succ_apply']⟩
      · exact ⟨i, hipos, hx1⟩
    · refine ⟨i + 1, by omega, ?_⟩
      rw [add_comm i 1, Function.iterate_add_apply]
      change collatz^[1] x = 1
      rw [hx2]
      simp
    · refine ⟨i + 2, by omega, ?_⟩
      rw [add_comm i 2, Function.iterate_add_apply]
      change collatz^[2] x = 1
      rw [hx4]
      simp [Function.iterate_succ_apply']

/-- Bounded-orbit formulation of `collatz_no_nontrivial_cycles_reduces`: if every positive
periodic point of `collatz` lies in `{1, 2, 4}`, then `Nat.CollatzConjecture` holds if and only
if every positive integer has a bounded trajectory under `collatz`. -/
theorem collatz_no_nontrivial_cycles_reduces_bddAbove
    (hcyc : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → collatz^[m] n = n → n = 1 ∨ n = 2 ∨ n = 4) :
    Nat.CollatzConjecture ↔ ∀ n : ℕ, 1 ≤ n → BddAbove (Set.range fun k : ℕ ↦ collatz^[k] n) := by
  rw [collatz_no_nontrivial_cycles_reduces hcyc]
  refine forall₂_congr fun n _ ↦ ?_
  rw [tendsto_collatz_atTop_iff_not_bddAbove n, not_not]

end UncompressedCollatz

section IntCollatz

/-- Uncompressed Collatz map on `ℤ`: `x / 2` when `2 ∣ x` and `3 * x + 1` otherwise. -/
def intCollatz (x : ℤ) : ℤ :=
  if (2 : ℤ) ∣ x then x / 2 else 3 * x + 1

/-- Definitional equality for `intCollatz`. -/
lemma intCollatz_def (x : ℤ) : intCollatz x = if (2 : ℤ) ∣ x then x / 2 else 3 * x + 1 := by
  unfold intCollatz
  rfl

/-- Evaluation of `intCollatz` on an even integer. -/
@[simp, grind =]
theorem intCollatz_of_even {x : ℤ} (hx : Even x) : intCollatz x = x / 2 := by
  have hd : (2 : ℤ) ∣ x := even_iff_two_dvd.mp hx
  simp [intCollatz_def, hd]

/-- Evaluation of `intCollatz` on an odd integer. -/
@[simp, grind =]
theorem intCollatz_of_odd {x : ℤ} (hx : Odd x) : intCollatz x = 3 * x + 1 := by
  have hnd : ¬ (2 : ℤ) ∣ x := fun h ↦ Int.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h) hx
  simp [intCollatz_def, hnd]

/-- `intCollatz` coincides with `piecewisePolyIntMap 2 X (3 * X + 1)`. -/
theorem intCollatz_eq_piecewisePolyIntMap (x : ℤ) :
    intCollatz x = piecewisePolyIntMap 2 Polynomial.X (3 * Polynomial.X + 1) x := by
  rw [intCollatz_def, piecewisePolyIntMap_def]
  simp

/-- Single-step piecewise polynomial characterization for `intCollatz`. -/
theorem isPiecewisePolyStep_intCollatz (x : ℤ) :
    IsPiecewisePolyStep 2 Polynomial.X (3 * Polynomial.X + 1) x (intCollatz x) := by
  rw [intCollatz_eq_piecewisePolyIntMap]
  exact isPiecewisePolyStep_piecewisePolyIntMap (by norm_num) (by simp) _ x

/-- Compatibility of `collatz` with `intCollatz` under coercion `ℕ → ℤ`. -/
@[simp, norm_cast]
theorem intCollatz_natCast (n : ℕ) : (collatz n : ℤ) = intCollatz (n : ℤ) := by
  rcases Nat.even_or_odd n with hn | hn
  · have hnz : Even (n : ℤ) := by
      obtain ⟨k, rfl⟩ := hn
      exact ⟨(k : ℤ), by omega⟩
    rw [collatz_of_even hn, intCollatz_of_even hnz]
    omega
  · have hnz : Odd (n : ℤ) := by
      obtain ⟨k, rfl⟩ := hn
      exact ⟨(k : ℤ), by omega⟩
    rw [collatz_of_odd hn, intCollatz_of_odd hnz]
    push_cast
    ring

/-- Iterate compatibility of `collatz` and `intCollatz`. -/
@[simp, norm_cast]
theorem intCollatz_iterate_natCast (n k : ℕ) : (collatz^[k] n : ℤ) = intCollatz^[k] (n : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', intCollatz_natCast, ih]

end IntCollatz

section CollatzCorollaries

open Polynomial

private lemma not_two_dvd_natCast_iff_odd (k : ℕ) : ¬ (2 : ℤ) ∣ (k : ℤ) ↔ Odd k := by
  rw [← even_iff_two_dvd]
  constructor
  · intro hne
    by_contra hno
    exact hne (by obtain ⟨t, rfl⟩ := Nat.not_odd_iff_even.mp hno; exact ⟨(t : ℤ), by omega⟩)
  · intro ho ⟨t, ht⟩
    have hev : Even k := ⟨t.natAbs, by omega⟩
    exact Nat.not_odd_iff_even.mpr hev ho

private lemma branchDiffTerm_collatz (x : ℤ) :
    branchDiffTerm 2 Polynomial.X (3 * Polynomial.X + 1) x =
      if ¬ (2 : ℤ) ∣ x then 5 * x + 2 else 0 := by
  have hmul := mul_sub_eq_branchDiffTerm (isPiecewisePolyStep_intCollatz x)
  rw [← hmul]
  by_cases hx : (2 : ℤ) ∣ x
  · simp only [intCollatz_def, hx, not_true_eq_false, ↓reduceIte]
    omega
  · simp only [intCollatz_def, hx, not_false_eq_true, ↓reduceIte]
    ring

/-- $2$-adic correspondence identity in $\mathbb{Z}_2$ for integer orbits of `intCollatz`:
$-n = \sum_{2 \nmid \alpha_i} (5 \alpha_i + 2) \cdot 2^i$. -/
theorem collatz_twoadic_correspondence_int (n : ℤ) :
    -(n : ℤ_[2]) =
      ∑' i : ℕ, if ¬ (2 : ℤ) ∣ intCollatz^[i] n then
        ((5 * intCollatz^[i] n + 2 : ℤ) : ℤ_[2]) * (2 : ℤ_[2]) ^ i
      else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hstep : ∀ i : ℕ, IsPiecewisePolyStep 2 Polynomial.X (3 * Polynomial.X + 1)
      (intCollatz^[i] n) (intCollatz^[i + 1] n) := fun i ↦ by
    rw [Function.iterate_succ_apply']
    exact isPiecewisePolyStep_intCollatz _
  have hcorr := padic_correspondence_branchDiff (p := 2) hstep
  simp only [Function.iterate_zero_apply] at hcorr
  refine hcorr.trans (tsum_congr fun i ↦ ?_)
  rw [branchDiffTerm_collatz]
  split_ifs <;> simp

/-- $2$-adic correspondence identity in $\mathbb{Z}_2$ for natural-number orbits of `collatz`:
$-n = \sum_{\alpha_i\text{ odd}} (5 \alpha_i + 2) \cdot 2^i$. -/
theorem collatz_twoadic_correspondence (n : ℕ) :
    -((n : ℤ) : ℤ_[2]) =
      ∑' i : ℕ, if Odd (collatz^[i] n) then
        ((5 * (collatz^[i] n : ℤ) + 2 : ℤ) : ℤ_[2]) * (2 : ℤ_[2]) ^ i
      else 0 := by
  have h := collatz_twoadic_correspondence_int (n : ℤ)
  simp only [← intCollatz_iterate_natCast, not_two_dvd_natCast_iff_odd] at h
  exact h

/-- Subtype-indexed $2$-adic correspondence identity in $\mathbb{Z}_2$ over the odd iterates
of `collatz`. -/
theorem collatz_twoadic_correspondence_subtype (n : ℕ) :
    -((n : ℤ) : ℤ_[2]) =
      ∑' i : {i : ℕ // Odd (collatz^[i] n)},
        ((5 * (collatz^[i.1] n : ℤ) + 2 : ℤ) : ℤ_[2]) * (2 : ℤ_[2]) ^ i.1 := by
  have hs :
      (∑' i : {i : ℕ // Odd (collatz^[i] n)},
        ((5 * (collatz^[i.1] n : ℤ) + 2 : ℤ) : ℤ_[2]) * (2 : ℤ_[2]) ^ i.1) =
        ∑' i : ℕ, Set.indicator {i : ℕ | Odd (collatz^[i] n)}
          (fun i ↦ ((5 * (collatz^[i] n : ℤ) + 2 : ℤ) : ℤ_[2]) * (2 : ℤ_[2]) ^ i) i :=
    tsum_subtype {i : ℕ | Odd (collatz^[i] n)}
      (fun i ↦ ((5 * (collatz^[i] n : ℤ) + 2 : ℤ) : ℤ_[2]) * (2 : ℤ_[2]) ^ i)
  rw [hs, collatz_twoadic_correspondence n]
  refine tsum_congr fun i ↦ ?_
  simp [Set.indicator_apply]

/-- Ambient dyadic-rational ($\mathbb{Q}_2$) form of `collatz_twoadic_correspondence`. -/
theorem collatz_twoadic_correspondence_padic (n : ℕ) :
    -((n : ℤ) : ℚ_[2]) =
      ∑' i : ℕ, if Odd (collatz^[i] n) then
        ((5 * (collatz^[i] n : ℤ) + 2 : ℤ) : ℚ_[2]) * (2 : ℚ_[2]) ^ i
      else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcast := congrArg (PadicInt.Coe.ringHom (p := 2)) (collatz_twoadic_correspondence n)
  let c : ℕ → ℤ := fun i ↦ if Odd (collatz^[i] n) then 5 * (collatz^[i] n : ℤ) + 2 else 0
  have hsum :
      Summable fun i : ℕ ↦ if Odd (collatz^[i] n) then
        ((5 * (collatz^[i] n : ℤ) + 2 : ℤ) : ℤ_[2]) * (2 : ℤ_[2]) ^ i else 0 := by
    refine (summable_int_mul_pow_padicInt (p := 2) c).congr fun i ↦ ?_
    dsimp only [c]
    split_ifs <;> simp
  have hcont : Continuous (PadicInt.Coe.ringHom (p := 2)) :=
    PadicInt.isOpenEmbedding_coe.continuous
  rw [map_neg, hsum.map_tsum _ hcont] at hcast
  refine hcast.trans (tsum_congr fun i ↦ ?_)
  dsimp only [Function.comp_apply, PadicInt.Coe.ringHom_apply]
  split_ifs
  · push_cast
    rfl
  · simp

/-- Weighted integer cycle identity for periodic `intCollatz` orbits:
$\alpha_j (2^m - 1) = \sum_{i = 0,\, 2 \nmid \alpha_{i+j}}^{m-1} (5 \alpha_{i+j} + 2) 2^i$. -/
theorem collatz_cycle_mul_pow_sub_one_eq_int {m : ℕ} {α : ℕ → ℤ}
    (hstep : ∀ i, α (i + 1) = intCollatz (α i)) (hper : ∀ i, α (i + m) = α i) (j : ℕ) :
    α j * ((2 : ℤ) ^ m - 1) =
      ∑ i ∈ Finset.range m, if ¬ (2 : ℤ) ∣ α (i + j) then
        (5 * α (i + j) + 2) * (2 : ℤ) ^ i else 0 := by
  have hst : ∀ i, IsPiecewisePolyStep 2 Polynomial.X (3 * Polynomial.X + 1) (α i) (α (i + 1)) :=
    fun i ↦ by rw [hstep i]; exact isPiecewisePolyStep_intCollatz _
  have h := cycle_mul_pow_sub_one_eq_branchDiff (p := 2) hst hper j
  norm_num at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [branchDiffTerm_collatz]
  split_ifs <;> simp

/-- Weighted cycle identity for periodic `collatz` orbits over $\mathbb{N}$:
$\alpha_j (2^m - 1) = \sum_{i = 0,\, \alpha_{i+j}\text{ odd}}^{m-1} (5 \alpha_{i+j} + 2) 2^i$. -/
theorem collatz_cycle_mul_pow_sub_one_eq {m : ℕ} {α : ℕ → ℕ}
    (hstep : ∀ i, α (i + 1) = collatz (α i)) (hper : ∀ i, α (i + m) = α i) (j : ℕ) :
    α j * (2 ^ m - 1) =
      ∑ i ∈ Finset.range m, if Odd (α (i + j)) then (5 * α (i + j) + 2) * 2 ^ i else 0 := by
  have hz := collatz_cycle_mul_pow_sub_one_eq_int (α := fun i ↦ (α i : ℤ))
    (fun i ↦ by rw [hstep i, intCollatz_natCast])
    (fun i ↦ by rw [hper i]) j
  simp only [not_two_dvd_natCast_iff_odd] at hz
  have h1 : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_two_pow
  refine Nat.cast_injective (R := ℤ) ?_
  push_cast [h1]
  refine hz.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  split_ifs <;> simp

/-- Odd-term sum identity for periodic `intCollatz` orbits:
$\sum_{i=0}^{m-1} \alpha_i = \sum_{i=0,\, 2 \nmid \alpha_i}^{m-1} (5 \alpha_i + 2)$. -/
theorem collatz_cycle_sum_eq_int {m : ℕ} {α : ℕ → ℤ}
    (hstep : ∀ i, α (i + 1) = intCollatz (α i)) (hper : ∀ i, α (i + m) = α i) :
    totalOrbitSum m α =
      ∑ i ∈ Finset.range m, if ¬ (2 : ℤ) ∣ α i then 5 * α i + 2 else 0 := by
  have hst : ∀ i, IsPiecewisePolyStep 2 Polynomial.X (3 * Polynomial.X + 1) (α i) (α (i + 1)) :=
    fun i ↦ by rw [hstep i]; exact isPiecewisePolyStep_intCollatz _
  have h := cycle_p_sub_one_mul_totalOrbitSum_eq_branchDiff (p := 2) hst hper
  norm_num at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [branchDiffTerm_collatz]

/-- Odd-term sum identity for periodic `collatz` orbits over $\mathbb{N}$:
$\sum_{i=0}^{m-1} \alpha_i = \sum_{i=0,\, \alpha_i\text{ odd}}^{m-1} (5 \alpha_i + 2)$. -/
theorem collatz_cycle_sum_eq {m : ℕ} {α : ℕ → ℕ}
    (hstep : ∀ i, α (i + 1) = collatz (α i)) (hper : ∀ i, α (i + m) = α i) :
    ∑ i ∈ Finset.range m, α i =
      ∑ i ∈ Finset.range m, if Odd (α i) then 5 * α i + 2 else 0 := by
  have hz := collatz_cycle_sum_eq_int (α := fun i ↦ (α i : ℤ))
    (fun i ↦ by rw [hstep i, intCollatz_natCast])
    (fun i ↦ by rw [hper i])
  simp only [totalOrbitSum_def, not_two_dvd_natCast_iff_odd] at hz
  refine Nat.cast_injective (R := ℤ) ?_
  push_cast
  refine hz.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  split_ifs <;> simp

/-- Cycle-statistics equation $S = 5 S_{\mathrm{odd}} + 2 N_{\mathrm{odd}}$ for periodic
`intCollatz` orbits. -/
theorem collatz_cycle_stat_eq_int {m : ℕ} {α : ℕ → ℤ}
    (hstep : ∀ i, α (i + 1) = intCollatz (α i)) (hper : ∀ i, α (i + m) = α i) :
    totalOrbitSum m α =
      5 * orbitSum m (fun x ↦ ¬ (2 : ℤ) ∣ x) α +
        2 * (orbitCount m (fun x ↦ ¬ (2 : ℤ) ∣ x) α : ℤ) := by
  rw [collatz_cycle_sum_eq_int hstep hper]
  have hsplit :
      (∑ i ∈ Finset.range m, if ¬ (2 : ℤ) ∣ α i then 5 * α i + 2 else 0) =
        (∑ i ∈ Finset.range m, if ¬ (2 : ℤ) ∣ α i then 5 * α i else 0) +
          ∑ i ∈ Finset.range m, if ¬ (2 : ℤ) ∣ α i then (2 : ℤ) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit, orbitSum_def, orbitCount_def, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> split_ifs <;> simp

/-- Cycle-statistics equation $S = 5 S_{\mathrm{odd}} + 2 N_{\mathrm{odd}}$ for periodic
`collatz` orbits over $\mathbb{N}$. -/
theorem collatz_cycle_stat_eq {m : ℕ} {α : ℕ → ℕ}
    (hstep : ∀ i, α (i + 1) = collatz (α i)) (hper : ∀ i, α (i + m) = α i) :
    ∑ i ∈ Finset.range m, α i =
      5 * (∑ i ∈ Finset.range m, if Odd (α i) then α i else 0) +
        2 * ∑ i ∈ Finset.range m, if Odd (α i) then 1 else 0 := by
  have hz := collatz_cycle_stat_eq_int (α := fun i ↦ (α i : ℤ))
    (fun i ↦ by rw [hstep i, intCollatz_natCast])
    (fun i ↦ by rw [hper i])
  simp only [totalOrbitSum_def, orbitSum_def, orbitCount_def, not_two_dvd_natCast_iff_odd] at hz
  refine Nat.cast_injective (R := ℤ) ?_
  push_cast
  rw [hz]
  simp

end CollatzCorollaries

section CycleWitnesses

/-- Concrete cycle witness on the trivial positive Collatz cycle `(1, 4, 2)`:
`S = 7 = 5 * 1 + 2 * 1`. -/
theorem collatz_cycle_stat_trivial_witness :
    ∑ i ∈ Finset.range 3, collatz^[i] 1 =
      5 * (∑ i ∈ Finset.range 3, if Odd (collatz^[i] 1) then collatz^[i] 1 else 0) +
        2 * ∑ i ∈ Finset.range 3, if Odd (collatz^[i] 1) then 1 else 0 := by
  refine collatz_cycle_stat_eq (fun i ↦ Function.iterate_succ_apply' collatz i 1) ?_
  intro i
  have h3 : collatz^[3] 1 = 1 := by simp [Function.iterate_succ_apply']
  rw [Function.iterate_add_apply, h3]

/-- Concrete cycle witness on the negative integer Collatz cycle `(-1, -2)`: `S = -3`. -/
theorem collatz_cycle_stat_neg_one_witness :
    totalOrbitSum 2 (fun i ↦ intCollatz^[i] (-1)) = -3 := by
  have hper : ∀ i, intCollatz^[i + 2] (-1) = intCollatz^[i] (-1) := fun i ↦ by
    have h2 : intCollatz^[2] (-1) = -1 := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, intCollatz_def]
      decide
    rw [Function.iterate_add_apply, h2]
  have h := collatz_cycle_stat_eq_int (m := 2) (α := fun i ↦ intCollatz^[i] (-1))
    (fun i ↦ Function.iterate_succ_apply' intCollatz i (-1)) hper
  rw [h, orbitSum_def, orbitCount_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_succ_apply',
    Function.iterate_zero_apply, intCollatz_def]
  decide

/-- Concrete cycle witness on the negative integer Collatz cycle `(-5, -14, -7, -20, -10)`:
`S = -56 = 5 * (-12) + 2 * 2`. -/
theorem collatz_cycle_stat_neg_five_witness :
    totalOrbitSum 5 (fun i ↦ intCollatz^[i] (-5)) = -56 := by
  have hper : ∀ i, intCollatz^[i + 5] (-5) = intCollatz^[i] (-5) := fun i ↦ by
    have h5 : intCollatz^[5] (-5) = -5 := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, intCollatz_def]
      decide
    rw [Function.iterate_add_apply, h5]
  have h := collatz_cycle_stat_eq_int (m := 5) (α := fun i ↦ intCollatz^[i] (-5))
    (fun i ↦ Function.iterate_succ_apply' intCollatz i (-5)) hper
  rw [h, orbitSum_def, orbitCount_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_succ_apply',
    Function.iterate_zero_apply, intCollatz_def]
  decide

end CycleWitnesses

end Papers.arxiv_2103_12251
