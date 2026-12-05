module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Zawiślak, "The Lehmer factorial norm
   on $S_{n}$", arXiv:2111.03951, https://arxiv.org/abs/2111.03951. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paweł Zawiślak, "The Lehmer factorial norm on
$S_{n}$", arXiv:2111.03951, https://arxiv.org/abs/2111.03951. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03951.LehmerCode
public import Mathlib.Basic.Real.Basic

/-!
# The Lehmer Factorial Norm $\mathcal{LF}_2$ on $S_n$ (`arXiv:2111.03951`)

This module formalizes Section 3 and the norm-restriction remark of
Section 4 of Paweł Zawiślak, *The Lehmer factorial norm on
$S_n$* (`arXiv:2111.03951`):

1. **Definition of $\mathcal{LF}_2$**: `lehmerFactorialNorm` on
   `Perm (Fin n)`, defined as $\sum_{i=0}^{n-1} (2^i - 2^{i - k_i(\sigma)})$, together with its
   forward-code form $\sum_{j=0}^{n-1} (2^{n - 1 - j} - 2^{n - 1 - j - c_j(\sigma)})$ and the
   complementary sum identity $\mathcal{LF}_2(\sigma) + \sum 2^{i - k_i(\sigma)} = 2^n - 1$.
2. **Factorial number system formula**: `factorialDigit`, `lf2Nat`, and
   the identity $\mathcal{LF}_2(\sigma) = LF_2(\mathrm{n}_{\mathrm{lex}}(\sigma))$.
3. **Shift inclusion $\iota_n : S_n \to^* S_{n+1}$**: `lehmerShiftEmb`, prepending a fixed point
   at index `0` and shifting `c_j` to `c_{j+1}` (`c_0 = 0`).
4. **Seven fundamental norm properties**:
   - `(i)` minimality $\mathcal{LF}_2(\sigma) = 0 \iff \sigma = 1$;
   - `(ii)` maximality $\mathcal{LF}_2(\sigma) \le 2^n - (n + 1)$ with equality iff
     $\sigma = \mathrm{Fin.revPerm}$;
   - `(iii)` adjacent transposition value $\mathcal{LF}_2(\sigma_s) = 2^{n - 2 - s}$ and strict
     decrease in $s$;
   - `(iv)` invariance under $\iota_n$;
   - `(v)` inverse symmetry $\mathcal{LF}_2(\sigma^{-1}) = \mathcal{LF}_2(\sigma)$;
   - `(vi)` submultiplicativity (triangle inequality)
     $\mathcal{LF}_2(\sigma\tau) \le \mathcal{LF}_2(\sigma) + \mathcal{LF}_2(\tau)$;
   - `(vii)` adjacent-transposition step magnitude
     $|\mathcal{LF}_2(\sigma\sigma_s) - \mathcal{LF}_2(\sigma)| =
     2^{-\min\{c_s(\sigma), c_{s+1}(\sigma)\}} \mathcal{LF}_2(\sigma_s)$.
5. **Table 1 & Restriction bounds**: full verification of $\mathcal{LF}_2$ on $S_3$ and
   the dichotomy bounds depending on whether $c_0(\sigma) = 0$ or $c_0(\sigma) > 0$.

## Main declarations

- `Papers.arxiv_2111_03951.lehmerFactorialNorm`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_def`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_eq_sum_lehmerCode`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_add_sum_pow_rev`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_add_sum_pow`: definition and sum identities.
- `Papers.arxiv_2111_03951.factorialDigit`, `Papers.arxiv_2111_03951.lf2Nat`,
  `Papers.arxiv_2111_03951.factorialDigit_permLexRank`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_eq_lf2Nat_permLexRank`: factorial number system
  evaluation.
- `Papers.arxiv_2111_03951.lehmerShiftEmb`, `Papers.arxiv_2111_03951.lehmerShiftEmb_apply_zero`,
  `Papers.arxiv_2111_03951.lehmerShiftEmb_apply_succ`,
  `Papers.arxiv_2111_03951.lehmerCode_lehmerShiftEmb_zero`,
  `Papers.arxiv_2111_03951.lehmerCode_lehmerShiftEmb_succ`,
  `Papers.arxiv_2111_03951.lehmerCode_zero_eq_zero_iff_mem_range_lehmerShiftEmb`: shift inclusion.
- `Papers.arxiv_2111_03951.lehmerFactorialNorm_one`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_eq_zero_iff`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_revPerm`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_le_two_pow_sub`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_eq_two_pow_sub_iff`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_transposition`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_transposition_strictAnti`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_lehmerShiftEmb`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_inv`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_mul_le`,
  `Papers.arxiv_2111_03951.abs_lehmerFactorialNorm_mul_transposition_sub_rat`,
  `Papers.arxiv_2111_03951.abs_lehmerFactorialNorm_mul_transposition_sub_real`,
  `Papers.arxiv_2111_03951.two_pow_min_mul_natAbs_lehmerFactorialNorm_sub`: properties
  `(i)`–`(vii)`.
- `Papers.arxiv_2111_03951.lehmerDist`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_table_three`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_le_of_lehmerCode_zero_eq_zero`,
  `Papers.arxiv_2111_03951.two_pow_sub_two_le_lehmerFactorialNorm_of_lehmerCode_zero_pos`:
  induced distance, $S_3$ table, and restriction bounds.

## Source correspondence

`arXiv:2111.03951`:

- `\label{def:LehmerNorm}`: `Papers.arxiv_2111_03951.lehmerFactorialNorm`.
- `\label{rem:LehmerNorm}`: `Papers.arxiv_2111_03951.factorialDigit`,
  `Papers.arxiv_2111_03951.lf2Nat`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_eq_lf2Nat_permLexRank`.
- `\label{thm:LehmerNorm}` (`\label{thm:LehmerNormMinimal}` through
  `\label{thm:LehmerNormTransposition}`): `Papers.arxiv_2111_03951.lehmerFactorialNorm_one`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_eq_zero_iff`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_revPerm`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_le_two_pow_sub`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_eq_two_pow_sub_iff`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_transposition`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_transposition_strictAnti`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_lehmerShiftEmb`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_inv`,
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_mul_le`,
  `Papers.arxiv_2111_03951.abs_lehmerFactorialNorm_mul_transposition_sub_rat`,
  `Papers.arxiv_2111_03951.abs_lehmerFactorialNorm_mul_transposition_sub_real`.
- `\label{table:LehmerNorm}`: `Papers.arxiv_2111_03951.lehmerFactorialNorm_table_three`.
- `\label{rem:DistributionRestriction}`:
  `Papers.arxiv_2111_03951.lehmerFactorialNorm_le_of_lehmerCode_zero_eq_zero`,
  `Papers.arxiv_2111_03951.two_pow_sub_two_le_lehmerFactorialNorm_of_lehmerCode_zero_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_03951

open Equiv Equiv.Perm TauCeti TauCeti.BraidGroup

section LehmerNormDefinition

variable {n : ℕ}

/-- The Lehmer factorial norm (with base 2) $\mathcal{LF}_2(\sigma)$ of a permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$, given by
$\sum_{i=0}^{n-1} (2^i - 2^{i - k_i(\sigma)})$. -/
def lehmerFactorialNorm (σ : Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, (2 ^ i.val - 2 ^ (i.val - lehmerRevCode σ i))

theorem lehmerFactorialNorm_def (σ : Perm (Fin n)) :
    lehmerFactorialNorm σ = ∑ i : Fin n, (2 ^ i.val - 2 ^ (i.val - lehmerRevCode σ i)) :=
  rfl

/-- Forward-indexed sum expression for `lehmerFactorialNorm`:
$\mathcal{LF}_2(\sigma) = \sum_{j=0}^{n-1} (2^{n - 1 - j} - 2^{n - 1 - j - c_j(\sigma)})$. -/
theorem lehmerFactorialNorm_eq_sum_lehmerCode (σ : Perm (Fin n)) :
    lehmerFactorialNorm σ =
      ∑ j : Fin n, (2 ^ (n - 1 - j.val) - 2 ^ (n - 1 - j.val - σ.lehmerCode j)) := by
  rw [lehmerFactorialNorm_def,
    ← Equiv.sum_comp (Fin.revPerm : Perm (Fin n))
      (fun j : Fin n ↦ 2 ^ (n - 1 - j.val) - 2 ^ (n - 1 - j.val - σ.lehmerCode j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.revPerm_apply, ← lehmerRevCode_def, Fin.val_rev]
  have hi : n - 1 - (n - (i.val + 1)) = i.val := by omega
  rw [hi]

private lemma sum_two_pow_fin (n : ℕ) : (∑ i : Fin n, 2 ^ i.val) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ']
    omega

private lemma sum_two_pow_rev_fin (n : ℕ) : (∑ j : Fin n, 2 ^ (n - 1 - j.val)) = 2 ^ n - 1 := by
  rw [← Equiv.sum_comp (Fin.revPerm : Perm (Fin n)) (fun j : Fin n ↦ 2 ^ (n - 1 - j.val)),
    ← sum_two_pow_fin n]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.revPerm_apply, Fin.val_rev]
  have hi : n - 1 - (n - (i.val + 1)) = i.val := by omega
  rw [hi]

/-- Complementary sum identity for `lehmerFactorialNorm` in reversed code coordinates:
$\mathcal{LF}_2(\sigma) + \sum_{i=0}^{n-1} 2^{i - k_i(\sigma)} = 2^n - 1$. -/
theorem lehmerFactorialNorm_add_sum_pow_rev (σ : Perm (Fin n)) :
    lehmerFactorialNorm σ + ∑ i : Fin n, 2 ^ (i.val - lehmerRevCode σ i) = 2 ^ n - 1 := by
  rw [lehmerFactorialNorm_def, ← Finset.sum_add_distrib, ← sum_two_pow_fin n]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle : 2 ^ (i.val - lehmerRevCode σ i) ≤ 2 ^ i.val :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  omega

/-- Complementary sum identity for `lehmerFactorialNorm` in forward code coordinates:
$\mathcal{LF}_2(\sigma) + \sum_{j=0}^{n-1} 2^{n - 1 - j - c_j(\sigma)} = 2^n - 1$. -/
theorem lehmerFactorialNorm_add_sum_pow (σ : Perm (Fin n)) :
    lehmerFactorialNorm σ +
      ∑ j : Fin n, 2 ^ (n - 1 - j.val - σ.lehmerCode j) = 2 ^ n - 1 := by
  rw [lehmerFactorialNorm_eq_sum_lehmerCode, ← Finset.sum_add_distrib, ← sum_two_pow_rev_fin n]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle : 2 ^ (n - 1 - j.val - σ.lehmerCode j) ≤ 2 ^ (n - 1 - j.val) :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  omega

end LehmerNormDefinition

section FactorialNumberSystem

/-- The $i$-th factorial number system digit $k_i(m) = \lfloor m / i! \rfloor \bmod (i + 1)$ of a
natural number $m \in \mathbb{N}$. -/
def factorialDigit (m i : ℕ) : ℕ :=
  (m / i.factorial) % (i + 1)

theorem factorialDigit_def (m i : ℕ) :
    factorialDigit m i = (m / i.factorial) % (i + 1) :=
  rfl

/-- Base-2 factorial norm $LF_2(m) = \sum_{i=0}^{m} (2^i - 2^{i - k_i(m)})$ defined directly on
natural numbers via their factorial number system digits. -/
def lf2Nat (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), (2 ^ i - 2 ^ (i - factorialDigit m i))

theorem lf2Nat_def (m : ℕ) :
    lf2Nat m = ∑ i ∈ Finset.range (m + 1), (2 ^ i - 2 ^ (i - factorialDigit m i)) :=
  rfl

private lemma sum_prefix_factorial_lt (n i : ℕ) (hi : i ≤ n) (d : Fin n → ℕ)
    (hd : ∀ j : Fin n, d j ≤ j.val) :
    (∑ j : Fin n, if j.val < i then d j * j.val.factorial else 0) < i.factorial := by
  induction i with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ n := Nat.le_of_succ_le hi
    let j₀ : Fin n := ⟨m, hi⟩
    have hsplit :
        (∑ j : Fin n, if j.val < m + 1 then d j * j.val.factorial else 0) =
          (∑ j : Fin n, if j.val < m then d j * j.val.factorial else 0) +
            d j₀ * m.factorial := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase Finset.univ
          (fun j : Fin n ↦ if j.val < m then d j * j.val.factorial else 0)
          (Finset.mem_univ j₀)]
      have h1 : (if j₀.val < m + 1 then d j₀ * j₀.val.factorial else 0) = d j₀ * m.factorial := by
        simp [j₀]
      have h0 : (if j₀.val < m then d j₀ * j₀.val.factorial else 0) = 0 := by
        simp [j₀]
      rw [h1, h0, zero_add, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j.val ≠ m := fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hv)
      by_cases hlt : j.val < m
      · have hlt' : j.val < m + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ j.val < m + 1 := by omega
        simp [hlt, hlt']
    have hlt1 := ih hm
    have hdm : d j₀ ≤ m := hd j₀
    rw [hsplit, Nat.factorial_succ]
    have hmul : d j₀ * m.factorial ≤ m * m.factorial := Nat.mul_le_mul_right _ hdm
    linarith

private lemma factorialDigit_sum_digits {n : ℕ} (d : Fin n → ℕ)
    (hd : ∀ j : Fin n, d j ≤ j.val) (i : Fin n) :
    factorialDigit (∑ j : Fin n, d j * j.val.factorial) i.val = d i := by
  rw [factorialDigit_def]
  have hpart :
      (∑ j : Fin n, d j * j.val.factorial) =
        (∑ j : Fin n, if j.val < i.val then d j * j.val.factorial else 0) +
          (d i * i.val.factorial +
            ∑ j : Fin n, if i.val + 1 ≤ j.val then d j * j.val.factorial else 0) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have herase :
        (∑ j ∈ Finset.univ.erase i, d j * j.val.factorial) =
          (∑ j : Fin n, if j.val < i.val then d j * j.val.factorial else 0) +
            (∑ j : Fin n, if i.val + 1 ≤ j.val then d j * j.val.factorial else 0) := by
      rw [← Finset.sum_add_distrib,
        ← Finset.add_sum_erase Finset.univ
          (fun j : Fin n ↦
            (if j.val < i.val then d j * j.val.factorial else 0) +
              (if i.val + 1 ≤ j.val then d j * j.val.factorial else 0))
          (Finset.mem_univ i)]
      simp only [lt_irrefl, ↓reduceIte, add_le_iff_nonpos_right, nonpos_iff_eq_zero,
        Nat.one_ne_zero, add_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j.val ≠ i.val := fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hv)
      by_cases hlt : j.val < i.val
      · have hge : ¬ i.val + 1 ≤ j.val := by omega
        simp [hlt, hge]
      · have hge : i.val + 1 ≤ j.val := by omega
        simp [hlt, hge]
    rw [herase]
    omega
  have hrem : (∑ j : Fin n, if j.val < i.val then d j * j.val.factorial else 0) <
      i.val.factorial :=
    sum_prefix_factorial_lt n i.val (Nat.le_of_lt i.isLt) d hd
  have hdvd : (i.val + 1) * i.val.factorial ∣
      ∑ j : Fin n, if i.val + 1 ≤ j.val then d j * j.val.factorial else 0 := by
    refine Finset.dvd_sum fun j _ ↦ ?_
    split_ifs with hge
    · rw [← Nat.factorial_succ]
      exact dvd_mul_of_dvd_right (Nat.factorial_dvd_factorial hge) _
    · exact dvd_zero _
  obtain ⟨Q, hQ⟩ := hdvd
  have hdiv :
      (∑ j : Fin n, d j * j.val.factorial) / i.val.factorial = d i + (i.val + 1) * Q := by
    rw [hpart, hQ]
    have hmul :
        d i * i.val.factorial + (i.val + 1) * i.val.factorial * Q =
          (d i + (i.val + 1) * Q) * i.val.factorial := by ring
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.factorial_pos _), Nat.div_eq_of_lt hrem, zero_add]
  rw [hdiv, add_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hd i))]

/-- The $i$-th factorial digit of `permLexRank σ` recovers the reversed Lehmer code entry
$k_i(\sigma)$. -/
theorem factorialDigit_permLexRank {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    factorialDigit (permLexRank σ) i.val = lehmerRevCode σ i := by
  rw [permLexRank_eq_sum_lehmerRevCode_mul_factorial]
  exact factorialDigit_sum_digits (lehmerRevCode σ) (lehmerRevCode_le σ) i

/-- Factorial digits of `permLexRank σ` vanish at all indices $i \ge n$. -/
theorem factorialDigit_permLexRank_of_ge {n : ℕ} (σ : Perm (Fin n)) {i : ℕ} (hi : n ≤ i) :
    factorialDigit (permLexRank σ) i = 0 := by
  rw [factorialDigit_def]
  have hlt : permLexRank σ < i.factorial :=
    lt_of_lt_of_le (permLexRank_lt_factorial σ) (Nat.factorial_le hi)
  rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

/-- Remark `\ref{rem:LehmerNorm}`: evaluating the natural-number factorial norm `lf2Nat` on
$\mathrm{n}_{\mathrm{lex}}(\sigma)$ reproduces $\mathcal{LF}_2(\sigma)$. -/
theorem lehmerFactorialNorm_eq_lf2Nat_permLexRank {n : ℕ} (σ : Perm (Fin n)) :
    lehmerFactorialNorm σ = lf2Nat (permLexRank σ) := by
  let M := max n (permLexRank σ + 1)
  have h1 :
      (∑ i ∈ Finset.range n, (2 ^ i - 2 ^ (i - factorialDigit (permLexRank σ) i))) =
        ∑ i ∈ Finset.range M, (2 ^ i - 2 ^ (i - factorialDigit (permLexRank σ) i)) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hni ↦ ?_
    rw [Finset.mem_range] at hni
    rw [factorialDigit_permLexRank_of_ge σ (Nat.not_lt.mp hni), Nat.sub_zero, Nat.sub_self]
  have h2 :
      lf2Nat (permLexRank σ) =
        ∑ i ∈ Finset.range M, (2 ^ i - 2 ^ (i - factorialDigit (permLexRank σ) i)) := by
    rw [lf2Nat_def]
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hni ↦ ?_
    rw [Finset.mem_range] at hni
    have hlt : permLexRank σ < i.factorial :=
      lt_of_lt_of_le (by omega) (Nat.self_le_factorial i)
    rw [factorialDigit_def, Nat.div_eq_of_lt hlt, Nat.zero_mod, Nat.sub_zero, Nat.sub_self]
  rw [h2, ← h1, ← Fin.sum_univ_eq_sum_range, lehmerFactorialNorm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [factorialDigit_permLexRank]

end FactorialNumberSystem

section ShiftEmbedding

/-- The standard shift inclusion $\iota_n : S_n \to^* S_{n+1}$ given by
$\iota_n(\sigma)(0) = 0$ and $\iota_n(\sigma)(i + 1) = \sigma(i) + 1$ (in 1-indexed notation,
$\iota_n(\sigma) = (1, \sigma(1) + 1, \dots, \sigma(n) + 1)$). -/
def lehmerShiftEmb (n : ℕ) : Perm (Fin n) →* Perm (Fin (n + 1)) where
  toFun σ :=
    { toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
      invFun := Fin.cases 0 (fun i ↦ (σ⁻¹ i).succ)
      left_inv := fun x ↦ Fin.cases (by simp) (fun i ↦ by simp) x
      right_inv := fun x ↦ Fin.cases (by simp) (fun i ↦ by simp) x }
  map_one' := by
    ext x
    refine Fin.cases ?_ ?_ x <;> simp
  map_mul' σ τ := by
    ext x
    refine Fin.cases ?_ ?_ x <;> simp

@[simp, grind =]
theorem lehmerShiftEmb_apply_zero {n : ℕ} (σ : Perm (Fin n)) :
    lehmerShiftEmb n σ 0 = 0 :=
  rfl

@[simp, grind =]
theorem lehmerShiftEmb_apply_succ {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    lehmerShiftEmb n σ i.succ = (σ i).succ :=
  rfl

/-- The shift inclusion `lehmerShiftEmb n` is injective. -/
theorem lehmerShiftEmb_injective (n : ℕ) : Function.Injective (lehmerShiftEmb n) := by
  intro σ τ h
  ext i
  have hi := congrArg (fun ρ : Perm (Fin (n + 1)) ↦ ρ i.succ) h
  exact congrArg Fin.val (Fin.succ_injective n hi)

/-- The first Lehmer code entry of $\iota_n(\sigma)$ is always $0$. -/
@[simp, grind =]
theorem lehmerCode_lehmerShiftEmb_zero {n : ℕ} (σ : Perm (Fin n)) :
    (lehmerShiftEmb n σ).lehmerCode 0 = 0 := by
  rw [← card_lehmerRightSet, lehmerRightSet_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hj
  exact not_lt_of_ge (Fin.zero_le _) hj.2

/-- The shifted Lehmer code entries of $\iota_n(\sigma)$ satisfy
$c_{i+1}(\iota_n(\sigma)) = c_i(\sigma)$. -/
@[simp, grind =]
theorem lehmerCode_lehmerShiftEmb_succ {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    (lehmerShiftEmb n σ).lehmerCode i.succ = σ.lehmerCode i := by
  rw [← card_lehmerRightSet, ← card_lehmerRightSet]
  refine Finset.card_bij (fun j hj ↦ j.pred (by
      intro h0
      subst h0
      rw [mem_lehmerRightSet_iff] at hj
      exact not_lt_of_ge (Fin.zero_le _) hj.1))
    ?_ ?_ ?_
  · intro j hj
    rw [mem_lehmerRightSet_iff] at hj ⊢
    refine ⟨?_, ?_⟩
    · rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]
      exact hj.1
    · have hj2 := hj.2
      rw [← Fin.succ_pred j (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hj.1))] at hj2
      exact Fin.succ_lt_succ_iff.mp hj2
  · intro j₁ _ j₂ _ h
    exact (Fin.pred_inj).mp h
  · intro j hj
    rw [mem_lehmerRightSet_iff] at hj
    refine ⟨j.succ, (mem_lehmerRightSet_iff _ _ _).mpr
      ⟨Fin.succ_lt_succ_iff.mpr hj.1, Fin.succ_lt_succ_iff.mpr hj.2⟩, Fin.pred_succ j⟩

/-- The last reversed Lehmer code entry of $\iota_n(\sigma)$ is $0$. -/
@[simp, grind =]
theorem lehmerRevCode_lehmerShiftEmb_last {n : ℕ} (σ : Perm (Fin n)) :
    lehmerRevCode (lehmerShiftEmb n σ) (Fin.last n) = 0 := by
  rw [lehmerRevCode_def, Fin.rev_last, lehmerCode_lehmerShiftEmb_zero]

/-- Reversed Lehmer code entries at `i.castSucc` are preserved by $\iota_n$. -/
@[simp, grind =]
theorem lehmerRevCode_lehmerShiftEmb_castSucc {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    lehmerRevCode (lehmerShiftEmb n σ) i.castSucc = lehmerRevCode σ i := by
  rw [lehmerRevCode_def, Fin.rev_castSucc, lehmerCode_lehmerShiftEmb_succ, lehmerRevCode_def]

/-- A permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}(n + 1))$ satisfies $c_0(\sigma) = 0$ if
and only if it lies in the image of `lehmerShiftEmb n`. -/
theorem lehmerCode_zero_eq_zero_iff_mem_range_lehmerShiftEmb {n : ℕ} (σ : Perm (Fin (n + 1))) :
    σ.lehmerCode 0 = 0 ↔ ∃ τ : Perm (Fin n), lehmerShiftEmb n τ = σ := by
  constructor
  · intro hc0
    have h0 : σ 0 = 0 := by
      have hle := val_apply_le_add_lehmerCode σ 0
      rw [hc0] at hle
      exact Fin.ext (by simp at hle; omega)
    have hinv0 : σ⁻¹ 0 = 0 := σ.injective (by simp [h0])
    let τ : Perm (Fin n) :=
      { toFun := fun i ↦ (σ i.succ).pred fun hsucc ↦
          Fin.succ_ne_zero i (σ.injective (hsucc.trans h0.symm))
        invFun := fun i ↦ (σ⁻¹ i.succ).pred fun hsucc ↦
          Fin.succ_ne_zero i (σ⁻¹.injective (hsucc.trans hinv0.symm))
        left_inv := fun i ↦ by
          apply Fin.succ_injective
          dsimp only
          rw [Fin.succ_pred]
          simp
        right_inv := fun i ↦ by
          apply Fin.succ_injective
          dsimp only
          rw [Fin.succ_pred]
          simp }
    refine ⟨τ, ?_⟩
    ext x
    refine Fin.cases ?_ ?_ x
    · exact congrArg Fin.val h0.symm
    · intro i
      dsimp only [lehmerShiftEmb, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk,
        Fin.cases_succ, τ]
      rw [Fin.succ_pred]
  · rintro ⟨τ, rfl⟩
    exact lehmerCode_lehmerShiftEmb_zero τ

end ShiftEmbedding

section MainProperties

variable {n : ℕ}

/-- Theorem `\ref{thm:LehmerNorm}` `(i)` (value at identity): $\mathcal{LF}_2(e_n) = 0$. -/
@[simp, grind =]
theorem lehmerFactorialNorm_one :
    lehmerFactorialNorm (1 : Perm (Fin n)) = 0 := by
  simp [lehmerFactorialNorm_def]

/-- Theorem `\ref{thm:LehmerNorm}` `(i)` (uniqueness of minimum): $\mathcal{LF}_2(\sigma) = 0$ if
and only if $\sigma = 1$. -/
@[simp, grind =]
theorem lehmerFactorialNorm_eq_zero_iff {σ : Perm (Fin n)} :
    lehmerFactorialNorm σ = 0 ↔ σ = 1 := by
  constructor
  · intro h0
    rw [lehmerFactorialNorm_def, Finset.sum_eq_zero_iff] at h0
    apply lehmerRevCode_injective
    ext i
    have hi := h0 i (Finset.mem_univ i)
    have hle : 2 ^ (i.val - lehmerRevCode σ i) ≤ 2 ^ i.val :=
      Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
    have hpow : 2 ^ i.val = 2 ^ (i.val - lehmerRevCode σ i) := by omega
    have hexp : i.val = i.val - lehmerRevCode σ i :=
      Nat.pow_right_injective (by omega) hpow
    have hbound := lehmerRevCode_le σ i
    have hki : lehmerRevCode σ i = 0 := by omega
    rw [hki, lehmerRevCode_one]
  · rintro rfl
    exact lehmerFactorialNorm_one

/-- Theorem `\ref{thm:LehmerNorm}` `(ii)` (value at reverse identity):
$\mathcal{LF}_2(\bar{e}_n) = 2^n - (n + 1)$. -/
@[simp, grind =]
theorem lehmerFactorialNorm_revPerm :
    lehmerFactorialNorm (Fin.revPerm : Perm (Fin n)) = 2 ^ n - (n + 1) := by
  have hsum := lehmerFactorialNorm_add_sum_pow_rev (Fin.revPerm : Perm (Fin n))
  simp only [lehmerRevCode_revPerm, Nat.sub_self, pow_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  have hle : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  omega

/-- Theorem `\ref{thm:LehmerNorm}` `(ii)` (upper bound):
$\mathcal{LF}_2(\sigma) \le 2^n - (n + 1)$ for all $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
theorem lehmerFactorialNorm_le_two_pow_sub (σ : Perm (Fin n)) :
    lehmerFactorialNorm σ ≤ 2 ^ n - (n + 1) := by
  have hsum := lehmerFactorialNorm_add_sum_pow_rev σ
  have hlow : n ≤ ∑ i : Fin n, 2 ^ (i.val - lehmerRevCode σ i) := by
    calc
      n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, 2 ^ (i.val - lehmerRevCode σ i) :=
          Finset.sum_le_sum fun _ _ ↦ Nat.one_le_two_pow
  have hle : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  omega

/-- Theorem `\ref{thm:LehmerNorm}` `(ii)` (uniqueness of maximum):
$\mathcal{LF}_2(\sigma) = 2^n - (n + 1)$ if and only if $\sigma = \mathrm{Fin.revPerm}$. -/
@[simp, grind =]
theorem lehmerFactorialNorm_eq_two_pow_sub_iff {σ : Perm (Fin n)} :
    lehmerFactorialNorm σ = 2 ^ n - (n + 1) ↔ σ = Fin.revPerm := by
  constructor
  · intro hmax
    have hsum := lehmerFactorialNorm_add_sum_pow_rev σ
    have hle : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have hones : ∑ i : Fin n, 2 ^ (i.val - lehmerRevCode σ i) = ∑ _i : Fin n, 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), 1 = 2 ^ (i.val - lehmerRevCode σ i) :=
      (Finset.sum_eq_sum_iff_of_le fun _ _ ↦ Nat.one_le_two_pow).mp hones.symm
    apply lehmerRevCode_eq_self_iff_eq_revPerm.mp
    intro i
    have hi : 2 ^ (i.val - lehmerRevCode σ i) = 2 ^ 0 := (hall i (Finset.mem_univ i)).symm
    have hexp : i.val - lehmerRevCode σ i = 0 := Nat.pow_right_injective (by omega) hi
    have hbound := lehmerRevCode_le σ i
    omega
  · rintro rfl
    exact lehmerFactorialNorm_revPerm

/-- Theorem `\ref{thm:LehmerNorm}` `(iii)`: for an adjacent transposition $\sigma_s$
($s \in \mathrm{Fin}(n - 1)$), $\mathcal{LF}_2(\sigma_s) = 2^{n - 2 - s}$. -/
@[simp, grind =]
theorem lehmerFactorialNorm_transposition (s : Fin (n - 1)) :
    lehmerFactorialNorm (transposition s) = 2 ^ (n - 2 - s.val) := by
  rw [lehmerFactorialNorm_eq_sum_lehmerCode,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (strand s))]
  have hrest :
      (∑ j ∈ Finset.univ.erase (strand s),
        (2 ^ (n - 1 - j.val) - 2 ^ (n - 1 - j.val - (transposition s).lehmerCode j))) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : j ≠ strand s := (Finset.mem_erase.mp hj).1
    rw [lehmerCode_transposition, ite_eq_right hne, Nat.sub_zero, Nat.sub_self]
  rw [hrest, add_zero, lehmerCode_transposition, ite_eq_left rfl]
  have hs : s.val + 1 < n := by omega
  have h1 : n - 1 - (strand s).val = n - 2 - s.val + 1 := by
    simp only [val_strand]
    omega
  have h2 : n - 1 - (strand s).val - 1 = n - 2 - s.val := by
    simp only [val_strand]
    omega
  rw [h2, h1, pow_succ']
  omega

/-- Theorem `\ref{thm:LehmerNorm}` `(iii)` (strict ordering): adjacent transpositions have
strictly decreasing Lehmer factorial norms,
$\mathcal{LF}_2(\sigma_{s_2}) < \mathcal{LF}_2(\sigma_{s_1})$ for $s_1 < s_2$. -/
theorem lehmerFactorialNorm_transposition_strictAnti {s₁ s₂ : Fin (n - 1)} (h : s₁ < s₂) :
    lehmerFactorialNorm (transposition s₂) < lehmerFactorialNorm (transposition s₁) := by
  rw [lehmerFactorialNorm_transposition, lehmerFactorialNorm_transposition]
  refine Nat.pow_lt_pow_right (by omega) ?_
  have hs₂ : s₂.val + 1 < n := by omega
  have hlt : s₁.val < s₂.val := h
  omega

/-- Theorem `\ref{thm:LehmerNorm}` `(iv)`: the shift inclusion $\iota_n : S_n \to S_{n+1}$
preserves $\mathcal{LF}_2$. -/
@[simp, grind =]
theorem lehmerFactorialNorm_lehmerShiftEmb (σ : Perm (Fin n)) :
    lehmerFactorialNorm (lehmerShiftEmb n σ) = lehmerFactorialNorm σ := by
  rw [lehmerFactorialNorm_def, Fin.sum_univ_castSucc, lehmerRevCode_lehmerShiftEmb_last,
    Nat.sub_zero, Nat.sub_self, add_zero, lehmerFactorialNorm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lehmerRevCode_lehmerShiftEmb_castSucc, Fin.val_castSucc]

/-- Theorem `\ref{thm:LehmerNorm}` `(v)`: symmetry under group inversion,
$\mathcal{LF}_2(\sigma^{-1}) = \mathcal{LF}_2(\sigma)$. -/
@[simp, grind =]
theorem lehmerFactorialNorm_inv (σ : Perm (Fin n)) :
    lehmerFactorialNorm σ⁻¹ = lehmerFactorialNorm σ := by
  have h1 := lehmerFactorialNorm_add_sum_pow σ
  have h2 := lehmerFactorialNorm_add_sum_pow σ⁻¹
  have hsum :
      (∑ j : Fin n, 2 ^ (n - 1 - j.val - σ⁻¹.lehmerCode j)) =
        ∑ j : Fin n, 2 ^ (n - 1 - j.val - σ.lehmerCode j) := by
    rw [← Equiv.sum_comp σ (fun j : Fin n ↦ 2 ^ (n - 1 - j.val - σ⁻¹.lehmerCode j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hinv := add_lehmerCode_eq_apply_add_lehmerCode_inv σ j
    have hbound := val_apply_le_add_lehmerCode σ j
    omega
  omega

private lemma two_pow_inv_add_le_of_le {a b c d e : ℕ} (he : e ≤ b + d) (hc : c ≤ a + b) :
    (1 : ℚ) / 2 ^ (a + b) + 1 / 2 ^ (c + d) ≤ 1 / 2 ^ c + 1 / 2 ^ (a + e) := by
  have hmono : (1 : ℚ) / 2 ^ (a + b + d) ≤ 1 / 2 ^ (a + e) := by
    refine one_div_le_one_div_of_le (pow_pos (by norm_num) _) ?_
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hcore : (1 : ℚ) / 2 ^ (a + b) + 1 / 2 ^ (c + d) ≤ 1 / 2 ^ c + 1 / 2 ^ (a + b + d) := by
    have h1 : (2 : ℚ) ^ c ≤ 2 ^ (a + b) := pow_le_pow_right₀ (by norm_num) hc
    have h2 : (1 : ℚ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have hprod : (2 ^ (a + b) - (2 : ℚ) ^ c) * (2 ^ d - 1) ≥ 0 :=
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    rw [div_add_div _ _ (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
      div_add_div _ _ (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
      div_le_div_iff₀ (mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _))
        (mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _))]
    have hexp1 : (1 : ℚ) * 2 ^ (c + d) + 2 ^ (a + b) * 1 = 2 ^ c * 2 ^ d + 2 ^ (a + b) := by
      rw [one_mul, mul_one, pow_add]
    have hexp2 : (1 : ℚ) * 2 ^ (a + b + d) + 2 ^ c * 1 = 2 ^ (a + b) * 2 ^ d + 2 ^ c := by
      rw [one_mul, mul_one, pow_add]
    have hden1 : (2 : ℚ) ^ (a + b) * 2 ^ (c + d) = 2 ^ (a + b + c + d) := by
      rw [← pow_add, ← add_assoc]
    have hden2 : (2 : ℚ) ^ c * 2 ^ (a + b + d) = 2 ^ (a + b + c + d) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hden1, hden2, hexp1, hexp2]
    have hdiff : (2 : ℚ) ^ c * 2 ^ d + 2 ^ (a + b) ≤ 2 ^ (a + b) * 2 ^ d + 2 ^ c := by linarith
    exact mul_le_mul_of_nonneg_right hdiff (pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) _)
  linarith

/-- Theorem `\ref{thm:LehmerNorm}` `(vi)` (triangle inequality):
$\mathcal{LF}_2(\sigma\tau) \le \mathcal{LF}_2(\sigma) + \mathcal{LF}_2(\tau)$ for all
$\sigma, \tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
theorem lehmerFactorialNorm_mul_le (σ τ : Perm (Fin n)) :
    lehmerFactorialNorm (σ * τ) ≤ lehmerFactorialNorm σ + lehmerFactorialNorm τ := by
  have h1 := lehmerFactorialNorm_add_sum_pow σ
  have h2 := lehmerFactorialNorm_add_sum_pow τ
  have h3 := lehmerFactorialNorm_add_sum_pow (σ * τ)
  suffices hsum :
      (∑ j : Fin n, 2 ^ (n - 1 - j.val - τ.lehmerCode j)) +
        (∑ j : Fin n, 2 ^ (n - 1 - j.val - σ.lehmerCode j)) ≤
      (∑ j : Fin n, 2 ^ (n - 1 - j.val)) +
        (∑ j : Fin n, 2 ^ (n - 1 - j.val - (σ * τ).lehmerCode j)) by
    rw [sum_two_pow_rev_fin n] at hsum
    have hle : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  rw [← Equiv.sum_comp τ (fun j : Fin n ↦ 2 ^ (n - 1 - j.val - σ.lehmerCode j)),
    ← Equiv.sum_comp τ (fun j : Fin n ↦ 2 ^ (n - 1 - j.val)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  suffices hrat :
      ((∑ j : Fin n,
          (2 ^ (n - 1 - j.val - τ.lehmerCode j) +
            2 ^ (n - 1 - (τ j).val - σ.lehmerCode (τ j)))) : ℚ) ≤
        ((∑ j : Fin n,
          (2 ^ (n - 1 - (τ j).val) +
            2 ^ (n - 1 - j.val - (σ * τ).lehmerCode j))) : ℚ) by
    exact_mod_cast hrat
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcomp := lehmerCode_mul_le σ τ j
  have hval := val_apply_le_add_lehmerCode τ j
  have hlt1 := τ.lehmerCode_lt j
  have hlt2 := σ.lehmerCode_lt (τ j)
  have hlt3 := (σ * τ).lehmerCode_lt j
  have hineq := two_pow_inv_add_le_of_le (a := j.val) (b := τ.lehmerCode j)
    (c := (τ j).val) (d := σ.lehmerCode (τ j)) (e := (σ * τ).lehmerCode j) hcomp hval
  have hscale := mul_le_mul_of_nonneg_left hineq (pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) (n - 1))
  have hterm : ∀ (k : ℕ), k ≤ n - 1 →
      (2 : ℚ) ^ (n - 1) * (1 / 2 ^ k) = (2 : ℚ) ^ (n - 1 - k) := by
    intro k hk
    rw [mul_one_div, div_eq_iff (pow_ne_zero _ (by norm_num)), ← pow_add, Nat.sub_add_cancel hk]
  rw [mul_add, mul_add,
    hterm (j.val + τ.lehmerCode j) (by omega),
    hterm ((τ j).val + σ.lehmerCode (τ j)) (by omega),
    hterm (τ j).val (by omega),
    hterm (j.val + (σ * τ).lehmerCode j) (by omega)] at hscale
  have he1 : n - 1 - (j.val + τ.lehmerCode j) = n - 1 - j.val - τ.lehmerCode j := by omega
  have he2 : n - 1 - ((τ j).val + σ.lehmerCode (τ j)) =
      n - 1 - (τ j).val - σ.lehmerCode (τ j) := by omega
  have he3 : n - 1 - (j.val + (σ * τ).lehmerCode j) =
      n - 1 - j.val - (σ * τ).lehmerCode j := by omega
  rwa [he1, he2, he3] at hscale

private lemma lehmerFactorialNorm_mul_transposition_of_lt {σ : Perm (Fin n)} {s : Fin (n - 1)}
    (h : σ (strand s) < σ (strandSucc s)) :
    lehmerFactorialNorm (σ * transposition s) =
      lehmerFactorialNorm σ + 2 ^ (n - 2 - s.val - σ.lehmerCode (strand s)) := by
  set τ : Perm (Fin n) := σ * transposition s
  have h1 := lehmerFactorialNorm_add_sum_pow σ
  have h2 := lehmerFactorialNorm_add_sum_pow τ
  have hne : strand s ≠ strandSucc s := strand_ne_strandSucc s
  have hs : s.val + 1 < n := by omega
  have hsplit : ∀ ρ : Perm (Fin n),
      (∑ j : Fin n, 2 ^ (n - 1 - j.val - ρ.lehmerCode j)) =
        2 ^ (n - 1 - (strand s).val - ρ.lehmerCode (strand s)) +
          (2 ^ (n - 1 - (strandSucc s).val - ρ.lehmerCode (strandSucc s)) +
            ∑ j ∈ (Finset.univ.erase (strand s)).erase (strandSucc s),
              2 ^ (n - 1 - j.val - ρ.lehmerCode j)) := by
    intro ρ
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (strand s)),
      ← Finset.add_sum_erase (Finset.univ.erase (strand s)) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
  have herase :
      (∑ j ∈ (Finset.univ.erase (strand s)).erase (strandSucc s),
        2 ^ (n - 1 - j.val - τ.lehmerCode j)) =
      ∑ j ∈ (Finset.univ.erase (strand s)).erase (strandSucc s),
        2 ^ (n - 1 - j.val - σ.lehmerCode j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : j ≠ strandSucc s := (Finset.mem_erase.mp hj).1
    have hj1 : j ≠ strand s := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    rw [lehmerCode_mul_transposition_of_lt h j, ite_eq_right hj1, ite_eq_right hj2]
  rw [hsplit σ] at h1
  rw [hsplit τ, herase] at h2
  have hcs : τ.lehmerCode (strand s) = σ.lehmerCode (strandSucc s) + 1 := by
    rw [lehmerCode_mul_transposition_of_lt h, ite_eq_left rfl]
  have hcss : τ.lehmerCode (strandSucc s) = σ.lehmerCode (strand s) := by
    rw [lehmerCode_mul_transposition_of_lt h, ite_eq_right hne.symm, ite_eq_left rfl]
  rw [hcs, hcss] at h2
  have hexp1 : n - 1 - (strand s).val - (σ.lehmerCode (strandSucc s) + 1) =
      n - 1 - (strandSucc s).val - σ.lehmerCode (strandSucc s) := by
    simp only [val_strand, val_strandSucc]
    omega
  have hexp2 : n - 1 - (strand s).val - σ.lehmerCode (strand s) =
      n - 2 - s.val - σ.lehmerCode (strand s) + 1 := by
    have hle := lehmerCode_strand_le_strandSucc_of_lt h
    have hlt := σ.lehmerCode_lt (strandSucc s)
    simp only [val_strand, val_strandSucc] at hle hlt ⊢
    omega
  have hexp3 : n - 1 - (strandSucc s).val - σ.lehmerCode (strand s) =
      n - 2 - s.val - σ.lehmerCode (strand s) := by
    simp only [val_strandSucc]
    omega
  have hexp4 : n - 1 - (strandSucc s).val - σ.lehmerCode (strandSucc s) =
      n - 2 - s.val - σ.lehmerCode (strandSucc s) := by
    simp only [val_strandSucc]
    omega
  rw [hexp1, hexp3, hexp4] at h2
  rw [hexp2, pow_succ', two_mul, hexp4] at h1
  have h12 := h1.trans h2.symm
  have h12' :
      (lehmerFactorialNorm σ + 2 ^ (n - 2 - s.val - σ.lehmerCode (strand s))) +
        (2 ^ (n - 2 - s.val - σ.lehmerCode (strand s)) +
          (2 ^ (n - 2 - s.val - σ.lehmerCode (strandSucc s)) +
            ∑ j ∈ (Finset.univ.erase (strand s)).erase (strandSucc s),
              2 ^ (n - 1 - j.val - σ.lehmerCode j))) =
      lehmerFactorialNorm τ +
        (2 ^ (n - 2 - s.val - σ.lehmerCode (strand s)) +
          (2 ^ (n - 2 - s.val - σ.lehmerCode (strandSucc s)) +
            ∑ j ∈ (Finset.univ.erase (strand s)).erase (strandSucc s),
              2 ^ (n - 1 - j.val - σ.lehmerCode j))) := by
    simpa only [add_assoc, add_left_comm] using h12
  exact (Nat.add_right_cancel h12').symm

private lemma lehmerFactorialNorm_mul_transposition_of_gt {σ : Perm (Fin n)} {s : Fin (n - 1)}
    (h : σ (strandSucc s) < σ (strand s)) :
    lehmerFactorialNorm σ =
      lehmerFactorialNorm (σ * transposition s) +
        2 ^ (n - 2 - s.val - σ.lehmerCode (strandSucc s)) := by
  set τ : Perm (Fin n) := σ * transposition s
  have hlt : τ (strand s) < τ (strandSucc s) := by simpa [τ] using h
  have hup := lehmerFactorialNorm_mul_transposition_of_lt hlt
  rw [mul_transposition_mul_self] at hup
  have hcss : τ.lehmerCode (strand s) = σ.lehmerCode (strandSucc s) := by
    rw [lehmerCode_mul_transposition_of_gt h, ite_eq_left rfl]
  rwa [hcss] at hup

/-- Theorem `\ref{thm:LehmerNorm}` `(vii)` (integer-difference form): for $\tau = \sigma \sigma_s$,
$2^{\min\{c_s(\sigma), c_{s+1}(\sigma)\}} \cdot |\mathcal{LF}_2(\tau) - \mathcal{LF}_2(\sigma)| =
\mathcal{LF}_2(\sigma_s)$. -/
theorem two_pow_min_mul_natAbs_lehmerFactorialNorm_sub (σ : Perm (Fin n)) (s : Fin (n - 1)) :
    2 ^ min (σ.lehmerCode (strand s)) (σ.lehmerCode (strandSucc s)) *
      Int.natAbs ((lehmerFactorialNorm (σ * transposition s) : ℤ) -
        (lehmerFactorialNorm σ : ℤ)) =
      lehmerFactorialNorm (transposition s) := by
  rw [lehmerFactorialNorm_transposition]
  rcases lt_trichotomy (σ (strand s)) (σ (strandSucc s)) with hlt | heq | hgt
  · have hmin : min (σ.lehmerCode (strand s)) (σ.lehmerCode (strandSucc s)) =
        σ.lehmerCode (strand s) := min_eq_left (lehmerCode_strand_le_strandSucc_of_lt hlt)
    rw [lehmerFactorialNorm_mul_transposition_of_lt hlt, Nat.cast_add, add_sub_cancel_left,
      Int.natAbs_natCast, hmin, ← pow_add]
    congr 1
    have hle := lehmerCode_strand_le_strandSucc_of_lt hlt
    have hbd := σ.lehmerCode_lt (strandSucc s)
    simp only [val_strandSucc] at hbd
    have hs : s.val + 1 < n := by omega
    have hbd' : σ.lehmerCode (strand s) ≤ n - 2 - s.val := by omega
    exact Nat.add_sub_of_le hbd'
  · exact absurd (σ.injective heq) (strand_ne_strandSucc s)
  · have hmin : min (σ.lehmerCode (strand s)) (σ.lehmerCode (strandSucc s)) =
        σ.lehmerCode (strandSucc s) := min_eq_right (lehmerCode_strandSucc_lt_strand_of_gt hgt).le
    rw [lehmerFactorialNorm_mul_transposition_of_gt hgt, Nat.cast_add, sub_add_cancel_left,
      Int.natAbs_neg, Int.natAbs_natCast, hmin, ← pow_add]
    congr 1
    have hbd := σ.lehmerCode_lt (strandSucc s)
    simp only [val_strandSucc] at hbd
    have hs : s.val + 1 < n := by omega
    have hbd' : σ.lehmerCode (strandSucc s) ≤ n - 2 - s.val := by omega
    exact Nat.add_sub_of_le hbd'

/-- Theorem `\ref{thm:LehmerNorm}` `(vii)` (rational form): for $\tau = \sigma \sigma_s$,
$|\mathcal{LF}_2(\tau) - \mathcal{LF}_2(\sigma)| =
2^{-\min\{c_s(\sigma), c_{s+1}(\sigma)\}} \mathcal{LF}_2(\sigma_s)$. -/
theorem abs_lehmerFactorialNorm_mul_transposition_sub_rat (σ : Perm (Fin n)) (s : Fin (n - 1)) :
    |(lehmerFactorialNorm (σ * transposition s) : ℚ) - (lehmerFactorialNorm σ : ℚ)| =
      (2 : ℚ) ^ (-(min (σ.lehmerCode (strand s)) (σ.lehmerCode (strandSucc s)) : ℤ)) *
        (lehmerFactorialNorm (transposition s) : ℚ) := by
  have hnat :
      ((2 ^ min (σ.lehmerCode (strand s)) (σ.lehmerCode (strandSucc s)) *
          Int.natAbs ((lehmerFactorialNorm (σ * transposition s) : ℤ) -
            (lehmerFactorialNorm σ : ℤ)) : ℕ) : ℚ) =
        (lehmerFactorialNorm (transposition s) : ℚ) :=
    congrArg Nat.cast (two_pow_min_mul_natAbs_lehmerFactorialNorm_sub σ s)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub,
    Int.cast_natCast, Int.cast_natCast] at hnat
  rw [zpow_neg, ← hnat, ← Nat.cast_min, zpow_natCast,
    inv_mul_cancel_left₀ (pow_ne_zero _ (by norm_num))]

/-- Theorem `\ref{thm:LehmerNorm}` `(vii)` (real form): for $\tau = \sigma \sigma_s$,
$|\mathcal{LF}_2(\tau) - \mathcal{LF}_2(\sigma)| =
2^{-\min\{c_s(\sigma), c_{s+1}(\sigma)\}} \mathcal{LF}_2(\sigma_s)$. -/
theorem abs_lehmerFactorialNorm_mul_transposition_sub_real (σ : Perm (Fin n)) (s : Fin (n - 1)) :
    |(lehmerFactorialNorm (σ * transposition s) : ℝ) - (lehmerFactorialNorm σ : ℝ)| =
      (2 : ℝ) ^ (-(min (σ.lehmerCode (strand s)) (σ.lehmerCode (strandSucc s)) : ℤ)) *
        (lehmerFactorialNorm (transposition s) : ℝ) := by
  have h := congrArg (Rat.cast (K := ℝ)) (abs_lehmerFactorialNorm_mul_transposition_sub_rat σ s)
  rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_mul, Rat.cast_zpow,
    Rat.cast_ofNat, Rat.cast_natCast] at h
  exact h

end MainProperties

section DistanceAndRestriction

/-- The left-invariant Lehmer distance $d(\sigma, \tau) = \mathcal{LF}_2(\sigma^{-1}\tau)$ on
`Perm (Fin n)` induced by the group norm $\mathcal{LF}_2$. -/
def lehmerDist {n : ℕ} (σ τ : Perm (Fin n)) : ℕ :=
  lehmerFactorialNorm (σ⁻¹ * τ)

@[simp, grind =]
theorem lehmerDist_self {n : ℕ} (σ : Perm (Fin n)) : lehmerDist σ σ = 0 := by
  simp [lehmerDist]

@[simp, grind =]
theorem lehmerDist_eq_zero_iff {n : ℕ} {σ τ : Perm (Fin n)} :
    lehmerDist σ τ = 0 ↔ σ = τ := by
  rw [lehmerDist, lehmerFactorialNorm_eq_zero_iff, inv_mul_eq_one]

theorem lehmerDist_symm {n : ℕ} (σ τ : Perm (Fin n)) :
    lehmerDist σ τ = lehmerDist τ σ := by
  rw [lehmerDist, lehmerDist, ← lehmerFactorialNorm_inv (σ⁻¹ * τ), mul_inv_rev, inv_inv]

theorem lehmerDist_triangle {n : ℕ} (σ ρ τ : Perm (Fin n)) :
    lehmerDist σ τ ≤ lehmerDist σ ρ + lehmerDist ρ τ := by
  have hmul : σ⁻¹ * τ = (σ⁻¹ * ρ) * (ρ⁻¹ * τ) := by group
  rw [lehmerDist, hmul]
  exact lehmerFactorialNorm_mul_le _ _

@[simp, grind =]
theorem lehmerDist_mul_left {n : ℕ} (π σ τ : Perm (Fin n)) :
    lehmerDist (π * σ) (π * τ) = lehmerDist σ τ := by
  have hmul : (π * σ)⁻¹ * (π * τ) = σ⁻¹ * τ := by group
  rw [lehmerDist, hmul]
  rfl

/-- Remark `\ref{rem:DistributionRestriction}` (upper bound for $c_0(\sigma) = 0$):
if $n \ge 1$ and $c_0(\sigma) = 0$, then $\mathcal{LF}_2(\sigma) \le 2^{n-1} - n$. -/
theorem lehmerFactorialNorm_le_of_lehmerCode_zero_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {σ : Perm (Fin n)} (hc0 : σ.lehmerCode ⟨0, hn⟩ = 0) :
    lehmerFactorialNorm σ ≤ 2 ^ (n - 1) - n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨τ, rfl⟩ := (lehmerCode_zero_eq_zero_iff_mem_range_lehmerShiftEmb σ).mp hc0
  rw [lehmerFactorialNorm_lehmerShiftEmb]
  simpa using lehmerFactorialNorm_le_two_pow_sub τ

/-- Remark `\ref{rem:DistributionRestriction}` (lower bound for $c_0(\sigma) > 0$):
if $c_0(\sigma) > 0$, then $2^{n-2} \le \mathcal{LF}_2(\sigma)$. -/
theorem two_pow_sub_two_le_lehmerFactorialNorm_of_lehmerCode_zero_pos {n : ℕ} (hn : 1 ≤ n)
    {σ : Perm (Fin n)} (hc0 : 0 < σ.lehmerCode ⟨0, hn⟩) :
    2 ^ (n - 2) ≤ lehmerFactorialNorm σ := by
  have hn2 : 2 ≤ n := by
    have hlt := σ.lehmerCode_lt ⟨0, hn⟩
    omega
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hlast : lehmerRevCode σ lastIdx = σ.lehmerCode ⟨0, hn⟩ := by
    rw [lehmerRevCode_def]
    congr 1
    ext
    simp only [Fin.val_rev, lastIdx]
    omega
  have hterm_le :
      (2 ^ lastIdx.val - 2 ^ (lastIdx.val - lehmerRevCode σ lastIdx)) ≤ lehmerFactorialNorm σ :=
    Finset.single_le_sum (f := fun i : Fin n ↦ 2 ^ i.val - 2 ^ (i.val - lehmerRevCode σ i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ lastIdx)
  have hpow : 2 ^ (n - 2) ≤ 2 ^ (n - 1) - 2 ^ (n - 1 - σ.lehmerCode ⟨0, hn⟩) := by
    have hle1 : n - 1 - σ.lehmerCode ⟨0, hn⟩ ≤ n - 2 := by omega
    have hle2 : 2 ^ (n - 1 - σ.lehmerCode ⟨0, hn⟩) ≤ 2 ^ (n - 2) :=
      Nat.pow_le_pow_right (by omega) hle1
    have hpow2 : 2 ^ (n - 1) = 2 ^ (n - 2) + 2 ^ (n - 2) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ', two_mul]
    omega
  have hlastval : lastIdx.val = n - 1 := rfl
  rw [hlast, hlastval] at hterm_le
  omega

/-- Table `\ref{table:LehmerNorm}`: complete verification of the Lehmer factorial norm values
for all six permutations in $S_3$. -/
theorem lehmerFactorialNorm_table_three :
    let σ₁ : Perm (Fin 3) := 1
    let σ₂ : Perm (Fin 3) := transposition 1
    let σ₃ : Perm (Fin 3) := transposition 0
    let σ₄ : Perm (Fin 3) := finRotate 3
    let σ₅ : Perm (Fin 3) := (finRotate 3)⁻¹
    let σ₆ : Perm (Fin 3) := Fin.revPerm
    lehmerFactorialNorm σ₁ = 0 ∧ lehmerFactorialNorm σ₂ = 1 ∧
      lehmerFactorialNorm σ₃ = 2 ∧ lehmerFactorialNorm σ₄ = 3 ∧
      lehmerFactorialNorm σ₅ = 3 ∧ lehmerFactorialNorm σ₆ = 4 := by
  dsimp only
  rw [transposition_eq_swap_castSucc_succ (m := 2) 1,
    transposition_eq_swap_castSucc_succ (m := 2) 0]
  decide

end DistanceAndRestriction

end Papers.arxiv_2111_03951
