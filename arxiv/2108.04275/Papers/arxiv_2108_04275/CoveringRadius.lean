module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Solé, "The covering radius of
   permutation designs", arXiv:2108.04275, https://arxiv.org/abs/2108.04275. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.CharlierZeros
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2108_04275.Defs

import Papers.arxiv_2108_04275.Structure

/-!
# Covering Radius of Permutation Designs

This module establishes the reversed Charlier orthogonality relation, the real root and
non-integrality properties of Solé's Charlier polynomials, and upper bounds on the covering radius
of permutation $t$-designs:

1. **Reversed Charlier orthogonality**: bridge between `Equiv.Perm.permSpaceInner` on composed
   polynomials and `Polynomial.poissonFunctional ℝ 1`, yielding full orthogonality of
   `Polynomial.revSoleCharlierPoly` up to degree $n / 2$ (and whenever $r + s \le n$).
2. **Real zeros, non-integrality, and Krasikov bound**: real splitting, simplicity, separability,
   root counts, evaluation at `Polynomial.charlierLargestZero`, non-integrality of roots of
   `Polynomial.soleCharlierPoly` and `Polynomial.revSoleCharlierPoly` for $k > 1$, and the
   $a = 1$ Krasikov largest-zero bound.
3. **Covering radius bounds**: the general bound `Equiv.Perm.permCoveringRadius_lt_of_isPermDesign`
   (under $x(s) < |\alpha|$), its sharpness counterexample on `Fin 2`, corollaries under
   $2s - 1 \le |\alpha|$ and $t \le |\alpha|$, the $1$-design and $2$-design bounds, explicit
   low-strength bounds for $t \in \{3, \dots, 8\}$, and a concrete non-vacuity witness on
   `alternatingGroup (Fin 5)`.

## Main declarations

- `Equiv.Perm.permSpaceInner_comp_eq_poissonFunctional`
- `Equiv.Perm.permSpaceInner_revSoleCharlierPoly_mul_comp_eq_zero`
- `Equiv.Perm.permSpaceInner_revSoleCharlierPoly_of_add_le`
- `Equiv.Perm.permSpaceInner_revSoleCharlierPoly`
- `Polynomial.splits_soleCharlierPoly`
- `Polynomial.nodup_roots_soleCharlierPoly`
- `Polynomial.separable_soleCharlierPoly`
- `Polynomial.card_roots_soleCharlierPoly`
- `Polynomial.card_roots_toFinset_soleCharlierPoly`
- `Polynomial.eval_soleCharlierPoly_charlierLargestZero`
- `Polynomial.not_isRoot_intCast_soleCharlierPoly`
- `Polynomial.not_isRoot_natCast_soleCharlierPoly`
- `Polynomial.not_isRoot_intCast_revSoleCharlierPoly`
- `Polynomial.charlierLargestZero_one_le_krasikov`
- `Equiv.Perm.permCoveringRadius_lt_of_isPermDesign`
- `Equiv.Perm.permCoveringRadius_not_lt_of_card_le_charlierLargestZero`
- `Equiv.Perm.permCoveringRadius_lt_of_isPermDesign_of_two_mul_sub_le`
- `Equiv.Perm.permCoveringRadius_lt_of_isPermDesign_of_le_card`
- `Equiv.Perm.permCoveringRadius_le_card_sub_one_of_isPermDesign_one`
- `Equiv.Perm.permCoveringRadius_lt_of_isPermDesign_two`
- `Equiv.Perm.permCoveringRadius_le_card_sub_two_of_isPermDesign_two`
- `Equiv.Perm.permCoveringRadius_le_card_sub_three_of_three_or_four`
- `Equiv.Perm.permCoveringRadius_le_card_sub_five_of_five_or_six`
- `Equiv.Perm.permCoveringRadius_le_card_sub_six_of_seven_or_eight`
- `Equiv.Perm.coveringRadius_witness_alternating_fin_five`

## Source correspondence

- `main.tex` (`\label{Charlier}`, lines 236–237; Section 4,
  lines 252–309: `\label{Sz}`, `\label{root}`, Theorem 2, Example 1, Krasikov bound, Theorem 3).

## Formalization notes

- In `main.tex` line 271 (Theorem 2), the inequality
  $\rho(D) < n - x(s)$ requires $x(s) < n$ (in particular, it holds when $2s - 1 \le n$ or
  $t \le n$); for $n = 2$, $t = 3$ ($s = 2$), $D = S_2$ is a $3$-design with $\rho(D) = 0$, while
  $2 - x(2) = (1 - \sqrt{5}) / 2 < 0$
  (`Equiv.Perm.permCoveringRadius_not_lt_of_card_le_charlierLargestZero`).
- In `main.tex` line 274, the auxiliary polynomial in the proof is
  written as $P_s(x) = \widehat{C_s}(x) / (n - x + x(s))$ with $+ x(s)$ in the denominator;
  factoring out the root $x(s)$ of $C_s$ from $\widehat{C_s}(x) = C_s(n - x)$ divides by
  $n - x - x(s)$ (or $x(s) - (n - x)$ up to sign).
- In `main.tex` line 302 (Theorem 3), the bound $\rho(D) \le n - 1$
  assumes $1 \le n$ (`Equiv.Perm.permCoveringRadius_le_card_sub_one_of_isPermDesign_one`).
-/

@[expose] public section

namespace Papers.arxiv_2108_04275

open Equiv (Perm)
open Equiv.Perm
open scoped Polynomial

section ReversedCharlierOrthogonality

private lemma permSpaceInner_eq_one_mul (n : ℕ) (f g : ℝ[X]) :
    permSpaceInner n f g = permSpaceInner n 1 (f * g) := by
  rw [permSpaceInner_def, permSpaceInner_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_one, Polynomial.eval_mul, mul_one, mul_assoc]

private lemma permSpaceInner_comp_eq_perm_avg (n : ℕ) (R : ℝ[X]) :
    permSpaceInner n 1 (R.comp (Polynomial.C (n : ℝ) - Polynomial.X)) =
      ((n.factorial : ℝ)⁻¹) * ∑ σ : Perm (Fin n), R.eval (σ.fixedPointCount : ℝ) := by
  have havg := permSpaceInner_eq_perm_avg (α := Fin n)
    (R.comp (Polynomial.C (n : ℝ) - Polynomial.X))
  simp only [Fintype.card_fin] at havg
  rw [havg]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hle : σ.fixedPointCount ≤ n := by
    simpa [Fintype.card_fin] using σ.fixedPointCount_le_card
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    Nat.cast_sub hle, sub_sub_cancel]

private lemma perm_avg_eq_poissonFunctional (n : ℕ) :
    ∀ d ≤ n, ∀ R : ℝ[X], R.natDegree ≤ d →
      ((n.factorial : ℝ)⁻¹) * ∑ σ : Perm (Fin n), R.eval (σ.fixedPointCount : ℝ) =
        Polynomial.poissonFunctional ℝ 1 R := by
  let L : ℝ[X] → ℝ := fun R ↦
    ((n.factorial : ℝ)⁻¹) * ∑ σ : Perm (Fin n), R.eval (σ.fixedPointCount : ℝ)
  have hL_add (P Q : ℝ[X]) : L (P + Q) = L P + L Q := by
    simp only [L, Polynomial.eval_add, Finset.sum_add_distrib, mul_add]
  have hL_smul (c : ℝ) (P : ℝ[X]) : L (Polynomial.C c * P) = c * L P := by
    simp only [L, Polynomial.eval_mul, Polynomial.eval_C, ← Finset.mul_sum]
    ring
  have hL_C (c : ℝ) : L (Polynomial.C c) = c := by
    have hfac : ((n.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [L, Polynomial.eval_C, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  have hL_desc {k : ℕ} (hk : k ≤ n) : L (descPochhammer ℝ k) = 1 := by
    have havg :=
      avg_descFactorial_fixedPointCount (α := Fin n) (by simpa [Fintype.card_fin] using hk)
    simp only [Fintype.card_fin] at havg
    simpa only [L, descPochhammer_eval_eq_descFactorial] using havg
  intro d
  induction d with
  | zero =>
    intro _ R hR
    rw [Polynomial.eq_C_of_natDegree_le_zero hR]
    change L (Polynomial.C (R.coeff 0)) =
      Polynomial.poissonFunctional ℝ 1 (Polynomial.C (R.coeff 0))
    rw [hL_C, Polynomial.poissonFunctional_C]
  | succ d ih =>
    intro hdn R hR
    by_cases hRd : R.natDegree ≤ d
    · exact ih (Nat.le_of_succ_le hdn) R hRd
    · have hdeg : R.natDegree = d + 1 := Nat.le_antisymm hR (Nat.lt_of_not_ge hRd)
      let c : ℝ := R.coeff (d + 1)
      let pk : ℝ[X] := descPochhammer ℝ (d + 1)
      let R' : ℝ[X] := R - Polynomial.C c * pk
      have hpk_deg : pk.natDegree = d + 1 := descPochhammer_natDegree ℝ (d + 1)
      have hpk_coeff : pk.coeff (d + 1) = 1 := by
        have hlc := (monic_descPochhammer ℝ (d + 1)).leadingCoeff
        rwa [Polynomial.leadingCoeff, hpk_deg] at hlc
      have hsub_deg : R'.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
        have hdm : d + 1 ≤ m := hm
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le hdm with rfl | hgt
        · rw [hpk_coeff, mul_one, sub_self]
        · have hR0 : R.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt)
          have hpk0 : pk.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hpk_deg ▸ hgt)
          rw [hR0, hpk0, mul_zero, sub_zero]
      have hR_eq : R = R' + Polynomial.C c * pk := by
        dsimp [R']
        ring
      have hIH := ih (Nat.le_of_succ_le hdn) R' hsub_deg
      change L R' = Polynomial.poissonFunctional ℝ 1 R' at hIH
      change L R = Polynomial.poissonFunctional ℝ 1 R
      rw [hR_eq, hL_add, hL_smul, hL_desc hdn, hIH, map_add, ← Polynomial.smul_eq_C_mul, map_smul,
        smul_eq_mul, Polynomial.poissonFunctional_descPochhammer, one_pow]

/-- Bridge between the symmetric-group scalar product `permSpaceInner n` on polynomials composed
with `n - X` and the unit-parameter algebraic Poisson functional `Polynomial.poissonFunctional ℝ 1`,
valid whenever `(P * Q).natDegree ≤ n`. -/
theorem permSpaceInner_comp_eq_poissonFunctional {n : ℕ} {P Q : ℝ[X]}
    (hdeg : (P * Q).natDegree ≤ n) :
    permSpaceInner n (P.comp (Polynomial.C (n : ℝ) - Polynomial.X))
        (Q.comp (Polynomial.C (n : ℝ) - Polynomial.X)) =
      Polynomial.poissonFunctional ℝ 1 (P * Q) := by
  rw [permSpaceInner_eq_one_mul, ← Polynomial.mul_comp, permSpaceInner_comp_eq_perm_avg]
  exact perm_avg_eq_poissonFunctional n (P * Q).natDegree hdeg (P * Q) le_rfl

/-- Orthogonality of `Polynomial.revSoleCharlierPoly ℝ n r` to polynomials of the form
`Q.comp (C n - X)` when `Q.degree < r` and `r + Q.natDegree ≤ n`. -/
theorem permSpaceInner_revSoleCharlierPoly_mul_comp_eq_zero {n r : ℕ} {Q : ℝ[X]}
    (hQ : Q.degree < r) (hsum : r + Q.natDegree ≤ n) :
    permSpaceInner n (revSoleCharlierPoly ℝ n r)
        (Q.comp (Polynomial.C (n : ℝ) - Polynomial.X)) = 0 := by
  have hdeg : (soleCharlierPoly ℝ r * Q).natDegree ≤ n := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rwa [natDegree_soleCharlierPoly]
  rw [revSoleCharlierPoly_def, permSpaceInner_comp_eq_poissonFunctional hdeg,
    soleCharlierPoly_def, smul_mul_assoc, map_smul, smul_eq_mul,
    Polynomial.poissonFunctional_charlierPoly_mul_eq_zero_of_degree_lt ℝ one_ne_zero hQ,
    mul_zero]

/-- Orthogonality relation for `revSoleCharlierPoly ℝ n` whenever `r + s ≤ n`:
$\langle \widehat{C_r}, \widehat{C_s} \rangle_n = r! \, \delta_{rs}$. -/
theorem permSpaceInner_revSoleCharlierPoly_of_add_le {n r s : ℕ} (hrs : r + s ≤ n) :
    permSpaceInner n (revSoleCharlierPoly ℝ n r)
        (revSoleCharlierPoly ℝ n s) =
      if r = s then (r.factorial : ℝ) else 0 := by
  have hdeg :
      (soleCharlierPoly ℝ r * soleCharlierPoly ℝ s).natDegree ≤ n := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rwa [natDegree_soleCharlierPoly, natDegree_soleCharlierPoly]
  rw [revSoleCharlierPoly_def, revSoleCharlierPoly_def,
    permSpaceInner_comp_eq_poissonFunctional hdeg, soleCharlierPoly_def,
    soleCharlierPoly_def, smul_mul_smul_comm, map_smul, smul_eq_mul,
    Polynomial.poissonFunctional_charlierPoly_mul_charlierPoly ℝ one_ne_zero r s]
  split_ifs with h
  · subst h
    have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
    rw [hsq, inv_one, one_pow, one_mul, one_mul]
  · simp

/-- Orthogonality of reversed Charlier polynomials `revSoleCharlierPoly` up to degree
`n / 2`: for `r ≤ n / 2` and `s ≤ n / 2`,
$\langle \widehat{C_r}, \widehat{C_s} \rangle_n = r! \, \delta_{rs}$. -/
theorem permSpaceInner_revSoleCharlierPoly {n r s : ℕ} (hr : r ≤ n / 2) (hs : s ≤ n / 2) :
    permSpaceInner n (revSoleCharlierPoly ℝ n r)
        (revSoleCharlierPoly ℝ n s) =
      if r = s then (r.factorial : ℝ) else 0 :=
  permSpaceInner_revSoleCharlierPoly_of_add_le (by omega)

end ReversedCharlierOrthogonality

section SoleCharlierRoots

open Polynomial

private lemma roots_soleCharlierPoly (k : ℕ) :
    (soleCharlierPoly ℝ k).roots = (charlierPoly ℝ 1 k).roots := by
  rw [soleCharlierPoly_def, smul_eq_C_mul, roots_C_mul _ (pow_ne_zero k (by norm_num))]

/-- `soleCharlierPoly ℝ k` has `k` real roots counted with multiplicity. -/
theorem card_roots_soleCharlierPoly (k : ℕ) :
    (soleCharlierPoly ℝ k).roots.card = k := by
  rw [roots_soleCharlierPoly]
  exact card_roots_charlierPoly zero_lt_one k

/-- `soleCharlierPoly ℝ k` has `k` distinct real roots. -/
theorem card_roots_toFinset_soleCharlierPoly (k : ℕ) :
    (soleCharlierPoly ℝ k).roots.toFinset.card = k := by
  classical
  rw [roots_soleCharlierPoly]
  exact card_roots_toFinset_charlierPoly zero_lt_one k

/-- `soleCharlierPoly ℝ k` splits completely over `ℝ`. -/
theorem splits_soleCharlierPoly (k : ℕ) : (soleCharlierPoly ℝ k).Splits := by
  rw [splits_iff_card_roots, card_roots_soleCharlierPoly, natDegree_soleCharlierPoly]

/-- All real roots of `soleCharlierPoly ℝ k` are simple (no duplicates). -/
theorem nodup_roots_soleCharlierPoly (k : ℕ) : (soleCharlierPoly ℝ k).roots.Nodup := by
  rw [roots_soleCharlierPoly]
  exact nodup_roots_charlierPoly zero_lt_one k

/-- `soleCharlierPoly ℝ k` is separable over `ℝ`. -/
theorem separable_soleCharlierPoly (k : ℕ) : (soleCharlierPoly ℝ k).Separable :=
  (nodup_roots_iff_of_splits (soleCharlierPoly_ne_zero ℝ k) (splits_soleCharlierPoly k)).mp
    (nodup_roots_soleCharlierPoly k)

/-- For `0 < k`, `soleCharlierPoly ℝ k` vanishes at `charlierLargestZero 1 k`. -/
@[simp]
theorem eval_soleCharlierPoly_charlierLargestZero {k : ℕ} (hk : 0 < k) :
    (soleCharlierPoly ℝ k).eval (charlierLargestZero 1 k) = 0 := by
  rw [soleCharlierPoly_def, smul_eq_C_mul, eval_mul, eval_charlierLargestZero zero_lt_one hk,
    mul_zero]

/-- For `1 < k`, `soleCharlierPoly ℝ k` has no integer roots. -/
theorem not_isRoot_intCast_soleCharlierPoly {k : ℕ} (hk : 1 < k) (z : ℤ) :
    (soleCharlierPoly ℝ k).eval (z : ℝ) ≠ 0 := by
  rw [soleCharlierPoly_def, smul_eq_C_mul, eval_mul, eval_C]
  exact mul_ne_zero (pow_ne_zero k (by norm_num)) (not_isRoot_intCast_charlierPoly_one hk z)

/-- For `1 < k`, `soleCharlierPoly ℝ k` has no natural-number roots. -/
theorem not_isRoot_natCast_soleCharlierPoly {k : ℕ} (hk : 1 < k) (m : ℕ) :
    (soleCharlierPoly ℝ k).eval (m : ℝ) ≠ 0 := by
  simpa only [Int.cast_natCast] using not_isRoot_intCast_soleCharlierPoly hk (m : ℤ)

/-- For `1 < k`, `revSoleCharlierPoly ℝ n k` has no integer roots. -/
theorem not_isRoot_intCast_revSoleCharlierPoly {n k : ℕ} (hk : 1 < k) (z : ℤ) :
    (revSoleCharlierPoly ℝ n k).eval (z : ℝ) ≠ 0 := by
  rw [eval_revSoleCharlierPoly]
  have hcast : (n : ℝ) - (z : ℝ) = (((n : ℤ) - z : ℤ) : ℝ) := by
    rw [Int.cast_sub, Int.cast_natCast]
  rw [hcast]
  exact not_isRoot_intCast_soleCharlierPoly hk ((n : ℤ) - z)

/-- Krasikov's upper bound on the largest zero of `soleCharlierPoly ℝ k`:
`charlierLargestZero 1 k ≤ k + 2 * √k + 1`. -/
theorem charlierLargestZero_one_le_krasikov (k : ℕ) :
    charlierLargestZero 1 k ≤ (k : ℝ) + 2 * Real.sqrt (k : ℝ) + 1 := by
  have hk := charlierLargestZero_le_krasikov (a := 1) zero_lt_one k
  rw [mul_one] at hk
  exact hk.trans_eq (by ring)

end SoleCharlierRoots

section CoveringRadiusBounds

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma eq_univ_of_isPermDesign_of_card_le {D : Set (Perm α)} {t : ℕ}
    (hD : IsPermDesign D t) (hnt : Fintype.card α ≤ t) :
    D = _root_.Set.univ := by
  classical
  let n : ℕ := Fintype.card α
  let Q : ℝ[X] := ∏ k ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C (k : ℝ))
  have hQ_deg : Q.natDegree = n := by
    dsimp only [Q]
    rw [Polynomial.natDegree_prod_of_monic (s := Finset.Icc 1 n)
      (f := fun k : ℕ ↦ Polynomial.X - Polynomial.C (k : ℝ))
      fun k _ ↦ Polynomial.monic_X_sub_C (k : ℝ)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
      mul_one, Nat.add_sub_cancel]
  have hdeg : ((1 : ℝ[X]) * Q).natDegree ≤ t := by
    rw [one_mul, hQ_deg]
    exact hnt
  have hQ_eval_zero : Q.eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using neg_ne_zero.mpr hk_ne
  have hQ_eval_pos : ∀ k ∈ Finset.range (n + 1), k ≠ 0 → Q.eval (k : ℝ) = 0 := by
    intro k hk hne
    have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
    have hk_mem : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hkn⟩
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hk_mem (by simp)
  have hinner := permInner_one_mul_eq_permSpaceInner hD hdeg
  have hLHS : permInner D 1 Q = permFreq D 0 * Q.eval 0 := by
    rw [permInner_def, Finset.sum_eq_single 0]
    · rw [Nat.cast_zero, Polynomial.eval_one, mul_one]
    · intro k hk hne
      rw [hQ_eval_pos k hk hne, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot
  have hRHS : permSpaceInner n 1 Q = ((n.factorial : ℝ)⁻¹) * Q.eval 0 := by
    rw [permSpaceInner_def, Finset.sum_eq_single 0]
    · rw [Nat.cast_zero, permSphereValency_zero, Nat.cast_one, Polynomial.eval_one, one_mul,
        one_mul]
    · intro k hk hne
      rw [hQ_eval_pos k hk hne, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot
  rw [hLHS, hRHS] at hinner
  have hfreq0 : permFreq D 0 = ((n.factorial : ℝ)⁻¹) := mul_right_cancel₀ hQ_eval_zero hinner
  rw [permFreq_zero hD.nonempty] at hfreq0
  have hcard_real : (D.ncard : ℝ) = (n.factorial : ℝ) := inv_injective hfreq0
  have hcard : D.ncard = Fintype.card (Perm α) := by
    rw [Fintype.card_perm]
    exact_mod_cast hcard_real
  have hfin : (Set.toFinite D).toFinset = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [← Set.ncard_eq_toFinset_card D (Set.toFinite D)]
    exact hcard
  ext x
  have hx := congrArg (x ∈ ·) hfin
  simpa using hx

private lemma permCoveringRadius_lt_of_two_mul_sub_one_le {D : Set (Perm α)} {t : ℕ}
    (hD : IsPermDesign D t) (hs : 1 < halfStrength t)
    (hle : 2 * halfStrength t - 1 ≤ Fintype.card α) :
    (permCoveringRadius D : ℝ) <
      (Fintype.card α : ℝ) - Polynomial.charlierLargestZero 1 (halfStrength t) := by
  let n : ℕ := Fintype.card α
  let s : ℕ := halfStrength t
  let x : ℝ := Polynomial.charlierLargestZero 1 s
  have hs_pos : 0 < s := by omega
  have hroot : (soleCharlierPoly ℝ s).IsRoot x :=
    eval_soleCharlierPoly_charlierLargestZero hs_pos
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply soleCharlierPoly_ne_zero ℝ s
    rw [hq, hq0, mul_zero]
  have hq_deg : q.natDegree = s - 1 := by
    have hmul := Polynomial.natDegree_mul (Polynomial.monic_X_sub_C x).ne_zero hq_ne
    rw [← hq, natDegree_soleCharlierPoly, Polynomial.natDegree_X_sub_C] at hmul
    omega
  let R : ℝ[X] := (-q).comp (Polynomial.C (n : ℝ) - Polynomial.X)
  have hnq_deg_lt : (-q).degree < s := by
    rw [Polynomial.degree_eq_natDegree (neg_ne_zero.mpr hq_ne), Polynomial.natDegree_neg, hq_deg]
    exact WithBot.coe_lt_coe.mpr (Nat.sub_lt hs_pos one_pos)
  have hsum_le : s + (-q).natDegree ≤ n := by
    rw [Polynomial.natDegree_neg, hq_deg]
    have hle' : 2 * s - 1 ≤ n := hle
    change s + (s - 1) ≤ n
    omega
  have horth : permSpaceInner n 1 (revSoleCharlierPoly ℝ n s * R) = 0 := by
    rw [← permSpaceInner_eq_one_mul]
    exact permSpaceInner_revSoleCharlierPoly_mul_comp_eq_zero hnq_deg_lt hsum_le
  have hR_deg : R.natDegree ≤ s - 1 := by
    refine Polynomial.natDegree_comp_le.trans ?_
    have hlin : (Polynomial.C (n : ℝ) - Polynomial.X).natDegree = 1 := by
      rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_C, Polynomial.natDegree_neg,
        Polynomial.natDegree_X]
    rw [hlin, mul_one, Polynomial.natDegree_neg, hq_deg]
  have hdeg : (revSoleCharlierPoly ℝ n s * R).natDegree ≤ t := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [natDegree_revSoleCharlierPoly]
    have hts := two_mul_halfStrength_sub_one_le (by omega : 1 ≤ s)
    change 2 * s - 1 ≤ t at hts
    omega
  obtain ⟨σ, hσ⟩ := exists_permSetDist_eq_permCoveringRadius D
  have havg := sum_eval_permDist_eq_permSpaceInner hD σ hdeg
  change (D.ncard : ℝ)⁻¹ * ∑ y ∈ (Set.toFinite D).toFinset,
      (revSoleCharlierPoly ℝ n s * R).eval (permDist σ y : ℝ) =
    permSpaceInner n 1 (revSoleCharlierPoly ℝ n s * R) at havg
  rw [horth] at havg
  have hD_ne : (D.ncard : ℝ)⁻¹ ≠ 0 := by
    have hD_pos : 0 < D.ncard := (Set.ncard_pos (Set.toFinite D)).mpr hD.nonempty
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hD_pos.ne')
  have hsum0 : ∑ y ∈ (Set.toFinite D).toFinset,
      (revSoleCharlierPoly ℝ n s * R).eval (permDist σ y : ℝ) = 0 :=
    (mul_eq_zero.mp havg).resolve_left hD_ne
  have heval (u : ℝ) :
      (revSoleCharlierPoly ℝ n s * R).eval u =
        (x - ((n : ℝ) - u)) * (q.eval ((n : ℝ) - u)) ^ 2 := by
    rw [Polynomial.eval_mul, eval_revSoleCharlierPoly]
    simp only [R, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  by_contra hge
  push Not at hge
  have hnonneg : ∀ y ∈ (Set.toFinite D).toFinset,
      0 ≤ (revSoleCharlierPoly ℝ n s * R).eval (permDist σ y : ℝ) := by
    intro y hy
    have hyD : y ∈ D := (Set.Finite.mem_toFinset (Set.toFinite D)).mp hy
    have hdist : permCoveringRadius D ≤ permDist σ y := hσ ▸ permSetDist_le_of_mem hyD
    have hdist_r : (n : ℝ) - x ≤ (permDist σ y : ℝ) :=
      hge.trans (Nat.cast_le.mpr hdist)
    rw [heval]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hall := Finset.sum_eq_zero_iff_of_nonneg hnonneg |>.mp hsum0
  obtain ⟨y₀, hy₀⟩ := hD.nonempty
  have hy₀_mem : y₀ ∈ (Set.toFinite D).toFinset :=
    (Set.Finite.mem_toFinset (Set.toFinite D)).mpr hy₀
  have hterm0 := hall y₀ hy₀_mem
  rw [heval] at hterm0
  let u : ℝ := (n : ℝ) - (permDist σ y₀ : ℝ)
  have hroot_u : (soleCharlierPoly ℝ s).eval u = 0 := by
    rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rcases mul_eq_zero.mp hterm0 with hlin | hsq
    · have hux : u - x = 0 := by dsimp [u]; linarith
      rw [hux, zero_mul]
    · rw [sq_eq_zero_iff.mp hsq, mul_zero]
  have h1 := not_isRoot_intCast_soleCharlierPoly hs ((n : ℤ) - (permDist σ y₀ : ℤ))
  have h2 : (((n : ℤ) - (permDist σ y₀ : ℤ) : ℤ) : ℝ) = u := by
    dsimp [u]
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  rw [h2] at h1
  exact h1 hroot_u

/-- Sharp covering radius bound for permutation $t$-designs of half-strength `s > 1`:
whenever `charlierLargestZero 1 (halfStrength t) < Fintype.card α`,
`(permCoveringRadius D : ℝ) < Fintype.card α - charlierLargestZero 1 (halfStrength t)`. -/
theorem permCoveringRadius_lt_of_isPermDesign {D : Set (Perm α)} {t : ℕ}
    (hD : IsPermDesign D t) (hs : 1 < halfStrength t)
    (hcard : Polynomial.charlierLargestZero 1 (halfStrength t) < (Fintype.card α : ℝ)) :
    (permCoveringRadius D : ℝ) <
      (Fintype.card α : ℝ) - Polynomial.charlierLargestZero 1 (halfStrength t) := by
  by_cases hle : 2 * halfStrength t - 1 ≤ Fintype.card α
  · exact permCoveringRadius_lt_of_two_mul_sub_one_le hD hs hle
  · have hnt : Fintype.card α ≤ t := by
      have hts := two_mul_halfStrength_sub_one_le (by omega : 1 ≤ halfStrength t)
      omega
    have hD_univ := eq_univ_of_isPermDesign_of_card_le hD hnt
    rw [hD_univ, permCoveringRadius_univ, Nat.cast_zero]
    linarith

/-- Counterexample showing that `charlierLargestZero 1 (halfStrength t) < Fintype.card α` cannot
be omitted from the covering radius bound: on `Fin 2`, `Set.univ : Set (Perm (Fin 2))` is a
`3`-design (`halfStrength 3 = 2 > 1`) with covering radius `0`, whereas `2 - x(2) < 0`. -/
theorem permCoveringRadius_not_lt_of_card_le_charlierLargestZero :
    IsPermDesign (_root_.Set.univ : Set (Perm (Fin 2))) 3 ∧
      1 < halfStrength 3 ∧
      ¬ ((permCoveringRadius (_root_.Set.univ : Set (Perm (Fin 2))) : ℝ) <
        (Fintype.card (Fin 2) : ℝ) - Polynomial.charlierLargestZero 1 (halfStrength 3)) := by
  have hs3 : halfStrength 3 = 2 := by rw [halfStrength_def]
  refine ⟨isPermDesign_univ 3, by omega, ?_⟩
  rw [hs3, permCoveringRadius_univ, Fintype.card_fin]
  have h2 := Polynomial.two_lt_charlierLargestZero_one_two
  norm_num
  linarith

/-- Covering radius bound for permutation $t$-designs under
`2 * halfStrength t - 1 ≤ Fintype.card α`. -/
theorem permCoveringRadius_lt_of_isPermDesign_of_two_mul_sub_le {D : Set (Perm α)} {t : ℕ}
    (hD : IsPermDesign D t) (hs : 1 < halfStrength t)
    (hle : 2 * halfStrength t - 1 ≤ Fintype.card α) :
    (permCoveringRadius D : ℝ) <
      (Fintype.card α : ℝ) - Polynomial.charlierLargestZero 1 (halfStrength t) := by
  have hlt := Polynomial.charlierLargestZero_one_lt_two_mul_sub_one (by omega : 2 ≤ halfStrength t)
  have h1 : 1 ≤ 2 * halfStrength t := by omega
  have hle_r : 2 * (halfStrength t : ℝ) - 1 ≤ (Fintype.card α : ℝ) := by
    have hnat : ((2 * halfStrength t - 1 : ℕ) : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_le.mpr hle
    rwa [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hnat
  exact permCoveringRadius_lt_of_isPermDesign hD hs (hlt.trans_le hle_r)

/-- Covering radius bound for permutation $t$-designs under `3 ≤ t` and `t ≤ Fintype.card α`. -/
theorem permCoveringRadius_lt_of_isPermDesign_of_le_card {D : Set (Perm α)} {t : ℕ}
    (hD : IsPermDesign D t) (ht : 3 ≤ t) (htn : t ≤ Fintype.card α) :
    (permCoveringRadius D : ℝ) <
      (Fintype.card α : ℝ) - Polynomial.charlierLargestZero 1 (halfStrength t) := by
  have hs : 1 < halfStrength t := by
    rw [halfStrength_def]
    omega
  have hle : 2 * halfStrength t - 1 ≤ Fintype.card α :=
    (two_mul_halfStrength_sub_one_le (by omega)).trans htn
  exact permCoveringRadius_lt_of_isPermDesign_of_two_mul_sub_le hD hs hle

/-- Covering radius bound for permutation $1$-designs: for `1 ≤ Fintype.card α`, every
permutation $1$-design `D` has `permCoveringRadius D ≤ Fintype.card α - 1`. -/
theorem permCoveringRadius_le_card_sub_one_of_isPermDesign_one
    {D : Set (Perm α)} (hn : 1 ≤ Fintype.card α) (hD : IsPermDesign D 1) :
    permCoveringRadius D ≤ Fintype.card α - 1 := by
  rw [permCoveringRadius_le_iff hD.nonempty]
  intro σ
  by_contra hlt
  push Not at hlt
  have havg := sum_eval_permDist_eq_permSpaceInner hD σ (f := Polynomial.X) (by simp)
  rw [permSpaceInner_one_X_of_pos hn] at havg
  have hD_pos : 0 < (Set.ncard D : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite D)).mpr hD.nonempty)
  have hsum_eq :
      ∑ y ∈ (Set.toFinite D).toFinset, (permDist σ y : ℝ) =
        (Set.ncard D : ℝ) * ((Fintype.card α : ℝ) - 1) := by
    have h := congrArg ((Set.ncard D : ℝ) * ·) havg
    simp only [Polynomial.eval_X] at h
    rwa [← mul_assoc, mul_inv_cancel₀ hD_pos.ne', one_mul] at h
  have hsum_ge :
      (Set.ncard D : ℝ) * (Fintype.card α : ℝ) ≤
        ∑ y ∈ (Set.toFinite D).toFinset, (permDist σ y : ℝ) := by
    have hcard : (Set.ncard D : ℝ) = ((Set.toFinite D).toFinset.card : ℝ) := by
      exact_mod_cast Set.ncard_eq_toFinset_card D (Set.toFinite D)
    rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    have hyD : y ∈ D := (Set.Finite.mem_toFinset (Set.toFinite D)).mp hy
    have hdist : Fintype.card α - 1 < permDist σ y := hlt y hyD
    exact_mod_cast (show Fintype.card α ≤ permDist σ y by omega)
  nlinarith

/-- Covering radius bound for permutation $2$-designs: for `2 ≤ Fintype.card α`, every
permutation $2$-design `D` satisfies `permCoveringRadius D ≤ Fintype.card α - 2`. -/
theorem permCoveringRadius_le_card_sub_two_of_isPermDesign_two
    {D : Set (Perm α)} (hn : 2 ≤ Fintype.card α) (hD : IsPermDesign D 2) :
    permCoveringRadius D ≤ Fintype.card α - 2 := by
  by_contra hlt
  push Not at hlt
  have hge : Fintype.card α - 1 ≤ permCoveringRadius D := by omega
  obtain ⟨σ, hσ⟩ := (le_permCoveringRadius_iff hD.nonempty).mp hge
  have hD_pos : 0 < (Set.ncard D : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite D)).mpr hD.nonempty)
  have h1 := sum_eval_permDist_eq_permSpaceInner (hD.mono (by decide : 1 ≤ 2)) σ
    (f := Polynomial.X) (by simp)
  rw [permSpaceInner_one_X_of_pos (by omega)] at h1
  have hsum1 :
      ∑ y ∈ (Set.toFinite D).toFinset,
          ((permDist σ y : ℝ) - ((Fintype.card α : ℝ) - 1)) = 0 := by
    have hcard : ((Set.toFinite D).toFinset.card : ℝ) = (Set.ncard D : ℝ) := by
      exact_mod_cast (Set.ncard_eq_toFinset_card D (Set.toFinite D)).symm
    have h1' : ∑ y ∈ (Set.toFinite D).toFinset, (permDist σ y : ℝ) =
        (Set.ncard D : ℝ) * ((Fintype.card α : ℝ) - 1) := by
      have h := congrArg ((Set.ncard D : ℝ) * ·) h1
      simp only [Polynomial.eval_X] at h
      rwa [← mul_assoc, mul_inv_cancel₀ hD_pos.ne', one_mul] at h
    rw [Finset.sum_sub_distrib, h1', Finset.sum_const, nsmul_eq_mul, hcard, sub_self]
  have hnonneg : ∀ y ∈ (Set.toFinite D).toFinset,
      0 ≤ (permDist σ y : ℝ) - ((Fintype.card α : ℝ) - 1) := by
    intro y hy
    have hyD : y ∈ D := (Set.Finite.mem_toFinset (Set.toFinite D)).mp hy
    have hdist : ((Fintype.card α - 1 : ℕ) : ℝ) ≤ (permDist σ y : ℝ) :=
      Nat.cast_le.mpr (hσ y hyD)
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hdist
    linarith
  have hall := Finset.sum_eq_zero_iff_of_nonneg hnonneg |>.mp hsum1
  have hdeg2 :
      ((Polynomial.X - Polynomial.C ((Fintype.card α : ℝ) - 1)) ^ 2).natDegree ≤ 2 := by
    refine Polynomial.natDegree_pow_le.trans ?_
    rw [Polynomial.natDegree_X_sub_C, mul_one]
  have h2 := sum_eval_permDist_eq_permSpaceInner hD σ hdeg2
  rw [permSpaceInner_one_X_sub_one_sq_of_two_le hn] at h2
  have hzero :
      ∑ y ∈ (Set.toFinite D).toFinset,
          ((Polynomial.X - Polynomial.C ((Fintype.card α : ℝ) - 1)) ^ 2).eval
            (permDist σ y : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hall y hy, zero_pow two_ne_zero]
  rw [hzero, mul_zero] at h2
  exact zero_ne_one h2

/-- Real-valued covering radius bound for permutation $2$-designs: for `2 ≤ Fintype.card α`,
`(permCoveringRadius D : ℝ) < Fintype.card α - charlierLargestZero 1 1`. -/
theorem permCoveringRadius_lt_of_isPermDesign_two
    {D : Set (Perm α)} (hn : 2 ≤ Fintype.card α) (hD : IsPermDesign D 2) :
    (permCoveringRadius D : ℝ) <
      (Fintype.card α : ℝ) - Polynomial.charlierLargestZero 1 1 := by
  have hle := permCoveringRadius_le_card_sub_two_of_isPermDesign_two hn hD
  have hler : (permCoveringRadius D : ℝ) ≤ ((Fintype.card α - 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hle
  rw [Nat.cast_sub hn, Nat.cast_ofNat] at hler
  rw [Polynomial.charlierLargestZero_one zero_lt_one]
  linarith

private lemma permCoveringRadius_le_card_sub_of_lt {D : Set (Perm α)} {t k : ℕ}
    (hD : IsPermDesign D t) (hs : 1 < halfStrength t)
    (hcard : Polynomial.charlierLargestZero 1 (halfStrength t) < (Fintype.card α : ℝ))
    (hlb : (k : ℝ) < Polynomial.charlierLargestZero 1 (halfStrength t))
    (hk : k + 1 ≤ Fintype.card α) :
    permCoveringRadius D ≤ Fintype.card α - (k + 1) := by
  have hlt := permCoveringRadius_lt_of_isPermDesign hD hs hcard
  have hlt_k : (permCoveringRadius D : ℝ) < ((Fintype.card α - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    linarith
  have hnat : permCoveringRadius D < Fintype.card α - k := Nat.cast_lt.mp hlt_k
  omega

/-- For `t = 3` or `t = 4` and `3 ≤ Fintype.card α`, any permutation `t`-design `D` has
`permCoveringRadius D ≤ Fintype.card α - 3`. -/
theorem permCoveringRadius_le_card_sub_three_of_three_or_four {D : Set (Perm α)} {t : ℕ}
    (ht : t = 3 ∨ t = 4) (hn : 3 ≤ Fintype.card α) (hD : IsPermDesign D t) :
    permCoveringRadius D ≤ Fintype.card α - 3 := by
  have hs_eq : halfStrength t = 2 := by
    rw [halfStrength_def]
    rcases ht with rfl | rfl <;> rfl
  have hcard : Polynomial.charlierLargestZero 1 (halfStrength t) < (Fintype.card α : ℝ) := by
    rw [hs_eq]
    exact Polynomial.charlierLargestZero_one_two_lt_three.trans_le (by exact_mod_cast hn)
  have hlb : ((2 : ℕ) : ℝ) < Polynomial.charlierLargestZero 1 (halfStrength t) := by
    rw [hs_eq]
    exact_mod_cast Polynomial.two_lt_charlierLargestZero_one_two
  exact permCoveringRadius_le_card_sub_of_lt hD (by omega) hcard hlb hn

/-- For `t = 5` or `t = 6` and `5 ≤ Fintype.card α`, any permutation `t`-design `D` has
`permCoveringRadius D ≤ Fintype.card α - 5`. -/
theorem permCoveringRadius_le_card_sub_five_of_five_or_six {D : Set (Perm α)} {t : ℕ}
    (ht : t = 5 ∨ t = 6) (hn : 5 ≤ Fintype.card α) (hD : IsPermDesign D t) :
    permCoveringRadius D ≤ Fintype.card α - 5 := by
  have hs_eq : halfStrength t = 3 := by
    rw [halfStrength_def]
    rcases ht with rfl | rfl <;> rfl
  have hcard : Polynomial.charlierLargestZero 1 (halfStrength t) < (Fintype.card α : ℝ) := by
    rw [hs_eq]
    exact Polynomial.charlierLargestZero_one_three_lt_five.trans_le (by exact_mod_cast hn)
  have hlb : ((4 : ℕ) : ℝ) < Polynomial.charlierLargestZero 1 (halfStrength t) := by
    rw [hs_eq]
    exact_mod_cast Polynomial.four_lt_charlierLargestZero_one_three
  exact permCoveringRadius_le_card_sub_of_lt hD (by omega) hcard hlb hn

/-- For `t = 7` or `t = 8` and `6 ≤ Fintype.card α`, any permutation `t`-design `D` has
`permCoveringRadius D ≤ Fintype.card α - 6`. -/
theorem permCoveringRadius_le_card_sub_six_of_seven_or_eight {D : Set (Perm α)} {t : ℕ}
    (ht : t = 7 ∨ t = 8) (hn : 6 ≤ Fintype.card α) (hD : IsPermDesign D t) :
    permCoveringRadius D ≤ Fintype.card α - 6 := by
  have hs_eq : halfStrength t = 4 := by
    rw [halfStrength_def]
    rcases ht with rfl | rfl <;> rfl
  have hcard : Polynomial.charlierLargestZero 1 (halfStrength t) < (Fintype.card α : ℝ) := by
    rw [hs_eq]
    exact Polynomial.charlierLargestZero_one_four_lt_six.trans_le (by exact_mod_cast hn)
  have hlb : ((5 : ℕ) : ℝ) < Polynomial.charlierLargestZero 1 (halfStrength t) := by
    rw [hs_eq]
    exact_mod_cast Polynomial.five_lt_charlierLargestZero_one_four
  exact permCoveringRadius_le_card_sub_of_lt hD (by omega) hcard hlb hn

end CoveringRadiusBounds

section Witness

/-- Non-vacuity witness: `alternatingGroup (Fin 5)` is a permutation `3`-design in
`Perm (Fin 5)` and therefore has covering radius at most `2`. -/
theorem coveringRadius_witness_alternating_fin_five :
    IsPermDesign (alternatingGroup (Fin 5) : Set (Perm (Fin 5))) 3 ∧
      permCoveringRadius (alternatingGroup (Fin 5) : Set (Perm (Fin 5))) ≤ 2 := by
  have hD : IsPermDesign (alternatingGroup (Fin 5) : Set (Perm (Fin 5))) 3 :=
    isPermDesign_of_isMultiplyPretransitive
      (by simpa [Nat.card_fin] using alternatingGroup.isMultiplyPretransitive (Fin 5))
      (by simp)
  exact ⟨hD, permCoveringRadius_le_card_sub_three_of_three_or_four (Or.inl rfl) (by simp) hD⟩

end Witness

end Papers.arxiv_2108_04275
