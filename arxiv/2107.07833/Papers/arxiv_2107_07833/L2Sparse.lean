module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean functions on $S_n$
   which are nearly linear", arXiv:2107.07833, https://arxiv.org/abs/2107.07833, DOI:
   https://doi.org/10.19086/da.30186. Original paper copyright (c) 2021 Yuval Filmus, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07833.CubeReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $L_2$ Sparse Integer Representation of Nearly Boolean Linear Functions on $S_n$

Section 2.3 $L_2$ sparse integer-coefficient approximation (`lem:L2-sparse`) for linear functions
on `Equiv.Perm (Fin n)` that are $\varepsilon$-close to Boolean in $L_2$, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2107_07833.int_affine_eq_intCast`,
  `Papers.arxiv_2107_07833.exists_int_eq_int_affine`,
  `Papers.arxiv_2107_07833.isPermLinear_int_affine`: integer-valuedness and permutation
  linearity of integer-coefficient affine forms $e + \sum_{i, j} e_{i, j} x_{i, j}(\pi)$.
- `Papers.arxiv_2107_07833.lem_l2_sparse`: Lemma 2.3, approximating
  any linear function on `Equiv.Perm (Fin n)` that is $\varepsilon$-close to Boolean in $L_2$
  ($\varepsilon \le 1$) by an $O(n)$-sparse $\{-1, 0, 1\}$-coefficient integer affine form $g$
  with $\mathbb{E}[(f - g)^2] = O(\varepsilon)$ and $\Pr[g \notin \{0, 1\}] = O(\varepsilon)$.

## Source correspondence

- `filmus2021.tex` (`arXiv:2107.07833`):
  - Section 2.3 (`\label{sec:L2-sparse}`, lines 316–452), Lemma `\label{lem:L2-sparse}`:
    `Papers.arxiv_2107_07833.lem_l2_sparse`,
    `Papers.arxiv_2107_07833.isPermLinear_int_affine`,
    `Papers.arxiv_2107_07833.int_affine_eq_intCast`,
    `Papers.arxiv_2107_07833.exists_int_eq_int_affine`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2107_07833

open BooleanFunction
open scoped BigOperators BooleanFunction

/-! ### Integer-Coefficient Affine Forms on `Equiv.Perm (Fin n)` -/

section IntAffine

/-- Every integer-coefficient affine form $e + \sum_{i, j} e_{i, j} x_{i, j}(\pi)$ on
`Equiv.Perm (Fin n)` evaluates to the integer $e + \sum_i e_{i, \pi(i)}$. -/
theorem int_affine_eq_intCast {n : ℕ} (e : ℤ) (eMat : Fin n → Fin n → ℤ)
    (π : Equiv.Perm (Fin n)) :
    (e : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π =
      ((e + ∑ i : Fin n, eMat i (π i) : ℤ) : ℝ) := by
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (π i) (fun j _ hj ↦ by simp [permCoord_of_ne hj.symm])
    (fun hm ↦ absurd (Finset.mem_univ _) hm), permCoord_apply_self, mul_one]

/-- Every integer-coefficient affine form $e + \sum_{i, j} e_{i, j} x_{i, j}(\pi)$ on
`Equiv.Perm (Fin n)` is integer-valued. -/
theorem exists_int_eq_int_affine {n : ℕ} (e : ℤ) (eMat : Fin n → Fin n → ℤ)
    (π : Equiv.Perm (Fin n)) :
    ∃ z : ℤ,
      (e : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π = (z : ℝ) :=
  ⟨e + ∑ i : Fin n, eMat i (π i), int_affine_eq_intCast e eMat π⟩

/-- Every integer-coefficient affine form $e + \sum_{i, j} e_{i, j} x_{i, j}(\pi)$ on
`Equiv.Perm (Fin n)` ($n \ge 1$) is permutation-linear. -/
theorem isPermLinear_int_affine {n : ℕ} [NeZero n] (e : ℤ) (eMat : Fin n → Fin n → ℤ) :
    IsPermLinear (fun π : Equiv.Perm (Fin n) ↦
      (e : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π) := by
  have : Nonempty (Fin n) := ⟨0⟩
  exact (isPermLinear_const (e : ℝ)).add
    (isPermLinear_iff.mpr ⟨fun i j ↦ (eMat i j : ℝ), fun _ ↦ rfl⟩)

end IntAffine

/-! ### Centered Coordinate Covariance and Second-Moment Bound -/

section CenteredVariance

private lemma symExpect_centered_permCoord_mul {n : ℕ} (hn : 2 ≤ n) (p q : Fin n × Fin n) :
    symExpect (fun π : Equiv.Perm (Fin n) ↦
      (permCoord p.1 p.2 π - 1 / (n : ℝ)) * (permCoord q.1 q.2 π - 1 / (n : ℝ))) =
      if p.1 = q.1 then
        if p.2 = q.2 then ((n : ℝ) - 1) / (n : ℝ) ^ 2 else -(1 / (n : ℝ) ^ 2)
      else
        if p.2 = q.2 then -(1 / (n : ℝ) ^ 2) else 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hnm1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hexpand :
      symExpect (fun π : Equiv.Perm (Fin n) ↦
        (permCoord p.1 p.2 π - 1 / (n : ℝ)) * (permCoord q.1 q.2 π - 1 / (n : ℝ))) =
        symExpect (fun π ↦ permCoord p.1 p.2 π * permCoord q.1 q.2 π) - 1 / (n : ℝ) ^ 2 := by
    have hfun : (fun π : Equiv.Perm (Fin n) ↦
          (permCoord p.1 p.2 π - 1 / (n : ℝ)) * (permCoord q.1 q.2 π - 1 / (n : ℝ))) =
        fun π ↦
          (permCoord p.1 p.2 π * permCoord q.1 q.2 π - (1 / (n : ℝ)) * permCoord p.1 p.2 π) -
            (1 / (n : ℝ)) * permCoord q.1 q.2 π + 1 / (n : ℝ) ^ 2 := by
      ext π; ring
    rw [hfun, symExpect_add, symExpect_sub, symExpect_sub, symExpect_smul, symExpect_smul,
      symExpect_const, symExpect_permCoord, symExpect_permCoord, Fintype.card_fin]
    ring
  rw [hexpand]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
  · simp only [h1, h2, ↓reduceIte]
    have hsq : (fun π : Equiv.Perm (Fin n) ↦ permCoord q.1 q.2 π * permCoord q.1 q.2 π) =
        permCoord q.1 q.2 := by
      ext π; rw [← sq, permCoord_sq]
    rw [hsq, symExpect_permCoord, Fintype.card_fin]
    field_simp [hn_ne]
  · simp only [h1, h2, ↓reduceIte]
    rw [symExpect_permCoord_mul_eq_zero_of_same_row h2, zero_sub]
  · simp only [h1, h2, ↓reduceIte]
    rw [symExpect_permCoord_mul_eq_zero_of_same_col h1, zero_sub]
  · simp only [h1, h2, ↓reduceIte]
    rw [symExpect_permCoord_mul_of_ne h1 h2, Fintype.card_fin]
    field_simp [hn_ne, hnm1_ne]
    ring

private lemma sum_abs_centered_cov_eq {n : ℕ} (hn : 2 ≤ n) (p : Fin n × Fin n) :
    ∑ q : Fin n × Fin n,
      |symExpect (fun π : Equiv.Perm (Fin n) ↦
        (permCoord p.1 p.2 π - 1 / (n : ℝ)) * (permCoord q.1 q.2 π - 1 / (n : ℝ)))| =
      4 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hcard_erase : ∀ k : Fin n, ((Finset.univ.erase k).card : ℝ) = (n : ℝ) - 1 := fun k ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have habs1 : |((n : ℝ) - 1) / (n : ℝ) ^ 2| = ((n : ℝ) - 1) / (n : ℝ) ^ 2 :=
    abs_of_pos (by positivity)
  have habs2 : |-(1 / (n : ℝ) ^ 2)| = 1 / (n : ℝ) ^ 2 := by
    rw [abs_neg, abs_of_pos (by positivity)]
  have habs3 : |1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))| = 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) :=
    abs_of_pos (by positivity)
  simp_rw [symExpect_centered_permCoord_mul hn p]
  rw [Fintype.sum_prod_type]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p.1)]
  have hsame : (∑ j : Fin n,
      |if p.1 = p.1 then
          if p.2 = j then ((n : ℝ) - 1) / (n : ℝ) ^ 2 else -(1 / (n : ℝ) ^ 2)
        else
          if p.2 = j then -(1 / (n : ℝ) ^ 2) else 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))|) =
      2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p.2)]
    simp only [↓reduceIte, habs1]
    have hrest : ∑ j ∈ Finset.univ.erase p.2,
        |if p.2 = j then ((n : ℝ) - 1) / (n : ℝ) ^ 2 else -(1 / (n : ℝ) ^ 2)| =
        ((n : ℝ) - 1) * (1 / (n : ℝ) ^ 2) := by
      calc ∑ j ∈ Finset.univ.erase p.2,
              |if p.2 = j then ((n : ℝ) - 1) / (n : ℝ) ^ 2 else -(1 / (n : ℝ) ^ 2)|
          = ∑ _j ∈ Finset.univ.erase p.2, (1 / (n : ℝ) ^ 2) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne : p.2 ≠ j := (Finset.ne_of_mem_erase hj).symm
            simp only [hne, ↓reduceIte, habs2]
        _ = ((n : ℝ) - 1) * (1 / (n : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
    rw [hrest]; ring
  have hdiff : ∀ i ∈ Finset.univ.erase p.1,
      (∑ j : Fin n,
        |if p.1 = i then
            if p.2 = j then ((n : ℝ) - 1) / (n : ℝ) ^ 2 else -(1 / (n : ℝ) ^ 2)
          else
            if p.2 = j then -(1 / (n : ℝ) ^ 2) else 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))|) =
        2 / (n : ℝ) ^ 2 := fun i hi ↦ by
    have hne1 : p.1 ≠ i := (Finset.ne_of_mem_erase hi).symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p.2)]
    simp only [hne1, ↓reduceIte, habs2]
    have hrest : ∑ j ∈ Finset.univ.erase p.2,
        |if p.2 = j then -(1 / (n : ℝ) ^ 2) else 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))| =
        ((n : ℝ) - 1) * (1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) := by
      calc ∑ j ∈ Finset.univ.erase p.2,
              |if p.2 = j then -(1 / (n : ℝ) ^ 2) else 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))|
          = ∑ _j ∈ Finset.univ.erase p.2, (1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne2 : p.2 ≠ j := (Finset.ne_of_mem_erase hj).symm
            simp only [hne2, ↓reduceIte, habs3]
        _ = ((n : ℝ) - 1) * (1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
    rw [hrest]
    field_simp [hn_pos.ne', hnm1_pos.ne']
    ring
  rw [hsame, Finset.sum_congr rfl hdiff, Finset.sum_const, nsmul_eq_mul, hcard_erase]
  ring

private lemma symExpect_centered_linear_sq_le {n : ℕ} (hn : 2 ≤ n) (δ : Fin n → Fin n → ℝ) :
    symExpect (fun π : Equiv.Perm (Fin n) ↦
      (∑ i : Fin n, ∑ j : Fin n, δ i j * (permCoord i j π - 1 / (n : ℝ))) ^ 2) ≤
      (4 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, δ i j ^ 2 := by
  let y : Fin n × Fin n → Equiv.Perm (Fin n) → ℝ := fun p π ↦ permCoord p.1 p.2 π - 1 / (n : ℝ)
  let cov : Fin n × Fin n → Fin n × Fin n → ℝ := fun p q ↦ symExpect (fun π ↦ y p π * y q π)
  have hcov_symm : ∀ p q, cov p q = cov q p := fun p q ↦
    congrArg symExpect (funext fun π ↦ mul_comm (y p π) (y q π))
  have hexp :
      symExpect (fun π : Equiv.Perm (Fin n) ↦
        (∑ i : Fin n, ∑ j : Fin n, δ i j * (permCoord i j π - 1 / (n : ℝ))) ^ 2) =
        ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, (δ p.1 p.2 * δ q.1 q.2) * cov p q := by
    have hfun : (fun π : Equiv.Perm (Fin n) ↦
          (∑ i : Fin n, ∑ j : Fin n, δ i j * (permCoord i j π - 1 / (n : ℝ))) ^ 2) =
        fun π ↦ ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
          (δ p.1 p.2 * δ q.1 q.2) * (y p π * y q π) := by
      ext π
      rw [← Fintype.sum_prod_type', sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp [y]; ring
    rw [hfun, symExpect_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [symExpect_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact symExpect_smul _ _
  have hpt : ∀ p q : Fin n × Fin n,
      (δ p.1 p.2 * δ q.1 q.2) * cov p q ≤
        (δ p.1 p.2 ^ 2 / 2) * |cov p q| + (δ q.1 q.2 ^ 2 / 2) * |cov p q| := fun p q ↦ by
    have h1 : (δ p.1 p.2 * δ q.1 q.2) * cov p q ≤ |(δ p.1 p.2 * δ q.1 q.2) * cov p q| :=
      le_abs_self _
    have h2 : |(δ p.1 p.2 * δ q.1 q.2) * cov p q| = |δ p.1 p.2| * |δ q.1 q.2| * |cov p q| := by
      rw [abs_mul, abs_mul]
    have h3 : |δ p.1 p.2| * |δ q.1 q.2| ≤ δ p.1 p.2 ^ 2 / 2 + δ q.1 q.2 ^ 2 / 2 := by
      nlinarith [sq_nonneg (|δ p.1 p.2| - |δ q.1 q.2|), sq_abs (δ p.1 p.2), sq_abs (δ q.1 q.2)]
    nlinarith [abs_nonneg (cov p q)]
  have hbound :
      (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, (δ p.1 p.2 * δ q.1 q.2) * cov p q) ≤
        ∑ p : Fin n × Fin n, δ p.1 p.2 ^ 2 * ∑ q : Fin n × Fin n, |cov p q| := by
    calc (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, (δ p.1 p.2 * δ q.1 q.2) * cov p q)
        ≤ ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
            ((δ p.1 p.2 ^ 2 / 2) * |cov p q| + (δ q.1 q.2 ^ 2 / 2) * |cov p q|) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hpt p q
      _ = (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, (δ p.1 p.2 ^ 2 / 2) * |cov p q|) +
            (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, (δ q.1 q.2 ^ 2 / 2) * |cov p q|) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, (δ p.1 p.2 ^ 2 / 2) * |cov p q|) +
            (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, (δ p.1 p.2 ^ 2 / 2) * |cov p q|) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [hcov_symm]
      _ = ∑ p : Fin n × Fin n, δ p.1 p.2 ^ 2 * ∑ q : Fin n × Fin n, |cov p q| := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.mul_sum]; ring
  rw [hexp]
  refine hbound.trans ?_
  have hsum_cov : ∀ p : Fin n × Fin n,
      (∑ q : Fin n × Fin n, |cov p q|) = 4 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 := fun p ↦
    sum_abs_centered_cov_eq hn p
  simp_rw [hsum_cov, ← Finset.sum_mul, Fintype.sum_prod_type]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcoeff : 4 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 ≤ 4 / (n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith
  have hsq_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, δ i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

end CenteredVariance

/-! ### Averaging and Index-Sum Helpers -/

section AveragingHelpers

private lemma sum_erase_eq_sum_univ_of_diag_zero {n : ℕ}
    (w : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hleft : ∀ i j₁ j₂, w i i j₁ j₂ = 0)
    (hright : ∀ i₁ i₂ j, w i₁ i₂ j j = 0) :
    (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
      ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, w i₁ i₂ j₁ j₂) =
      ∑ i₁ : Fin n, ∑ j₁ : Fin n, ∑ i₂ : Fin n, ∑ j₂ : Fin n, w i₁ i₂ j₁ j₂ := by
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  have hinner : ∀ i₂ j₁ : Fin n,
      (∑ j₂ ∈ Finset.univ.erase j₁, w i₁ i₂ j₁ j₂) = ∑ j₂ : Fin n, w i₁ i₂ j₁ j₂ := fun i₂ j₁ ↦ by
    have h := Finset.add_sum_erase Finset.univ (fun j₂ ↦ w i₁ i₂ j₁ j₂) (Finset.mem_univ j₁)
    rw [hright, zero_add] at h
    exact h
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  have h := Finset.add_sum_erase Finset.univ (fun i₂ ↦ ∑ j₂ : Fin n, w i₁ i₂ j₁ j₂)
    (Finset.mem_univ i₁)
  have h0 : ∑ j₂ : Fin n, w i₁ i₁ j₁ j₂ = 0 := Finset.sum_eq_zero fun j₂ _ ↦ hleft i₁ j₁ j₂
  rw [h0, zero_add] at h
  exact h

private lemma exists_pair_simultaneous_bound {n : ℕ} [NeZero n]
    (P Q : Fin n → Fin n → ℝ) (A B : ℝ)
    (hP0 : ∀ i j, 0 ≤ P i j) (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hA0 : 0 ≤ A) (hBpos : 0 < B)
    (hPsum : ∑ i : Fin n, ∑ j : Fin n, P i j ≤ A * (n : ℝ) ^ 2)
    (hQsum : ∑ i : Fin n, ∑ j : Fin n, Q i j ≤ B * (n : ℝ) ^ 2) :
    ∃ i j : Fin n, P i j ≤ 2 * A ∧ Q i j ≤ 2 * B := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hconst_sum : ∀ c : ℝ, (∑ _i : Fin n, ∑ _j : Fin n, c) = c * (n : ℝ) ^ 2 := fun c ↦ by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  by_cases hA : A = 0
  · subst hA
    have hPzero : ∀ i j : Fin n, P i j = 0 := by
      have hsum0 : ∑ i : Fin n, ∑ j : Fin n, P i j = 0 :=
        le_antisymm (by simpa using hPsum)
          (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hP0 i j)
      intro i j
      have hi0 : ∑ j' : Fin n, P i j' = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
          Finset.sum_nonneg fun j' _ ↦ hP0 i' j').mp hsum0 i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hP0 i j').mp hi0 j (Finset.mem_univ j)
    by_contra hnone
    push Not at hnone
    have hQgt : ∀ i j : Fin n, 2 * B < Q i j := fun i j ↦ hnone i j (by simp [hPzero i j])
    have hlt : (∑ _i : Fin n, ∑ _j : Fin n, (2 * B)) < ∑ i : Fin n, ∑ j : Fin n, Q i j :=
      Finset.sum_lt_sum_of_nonempty huniv_ne fun i _ ↦
        Finset.sum_lt_sum_of_nonempty huniv_ne fun j _ ↦ hQgt i j
    rw [hconst_sum] at hlt
    nlinarith
  · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    by_contra hnone
    push Not at hnone
    have hWgt : ∀ i j : Fin n, 1 < P i j / (2 * A) + Q i j / (2 * B) := fun i j ↦ by
      by_cases hle : P i j ≤ 2 * A
      · have hq : 2 * B < Q i j := hnone i j hle
        have h1 : 1 < Q i j / (2 * B) := (one_lt_div (by linarith)).mpr hq
        have h2 : 0 ≤ P i j / (2 * A) := div_nonneg (hP0 i j) (by linarith)
        linarith
      · have hp : 2 * A < P i j := lt_of_not_ge hle
        have h1 : 1 < P i j / (2 * A) := (one_lt_div (by linarith)).mpr hp
        have h2 : 0 ≤ Q i j / (2 * B) := div_nonneg (hQ0 i j) (by linarith)
        linarith
    have hlt : (∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ)) <
        ∑ i : Fin n, ∑ j : Fin n, (P i j / (2 * A) + Q i j / (2 * B)) :=
      Finset.sum_lt_sum_of_nonempty huniv_ne fun i _ ↦
        Finset.sum_lt_sum_of_nonempty huniv_ne fun j _ ↦ hWgt i j
    rw [hconst_sum, one_mul] at hlt
    have hWsum : (∑ i : Fin n, ∑ j : Fin n, (P i j / (2 * A) + Q i j / (2 * B))) =
        (∑ i : Fin n, ∑ j : Fin n, P i j) / (2 * A) +
          (∑ i : Fin n, ∑ j : Fin n, Q i j) / (2 * B) := by
      simp_rw [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, P i j) / (2 * A) ≤ (n : ℝ) ^ 2 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have h2 : (∑ i : Fin n, ∑ j : Fin n, Q i j) / (2 * B) ≤ (n : ℝ) ^ 2 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith

end AveragingHelpers

/-! ### Section 2.3 Lemma `lem:L2-sparse` -/

section L2Sparse

private lemma lem_l2_sparse_one (f : Equiv.Perm (Fin 1) → ℝ) (ε : ℝ)
    (hLin : IsPermLinear f) (hBool : IsCloseToBooleanL2 ε f) :
    ∃ (e : ℤ) (eMat : Fin 1 → Fin 1 → ℤ),
      (∀ i j : Fin 1, eMat i j = -1 ∨ eMat i j = 0 ∨ eMat i j = 1) ∧
      ((Finset.univ.filter fun p : Fin 1 × Fin 1 ↦ eMat p.1 p.2 ≠ 0).card : ℝ) ≤
        115398 * ((1 : ℕ) : ℝ) ∧
      let g : Equiv.Perm (Fin 1) → ℝ := fun π ↦
        (e : ℝ) + ∑ i : Fin 1, ∑ j : Fin 1, (eMat i j : ℝ) * permCoord i j π
      symExpect (fun π ↦ (f π - g π) ^ 2) ≤ 1384714 * ε ∧
      symProb (fun π ↦ g π ≠ 0 ∧ g π ≠ 1) ≤ 1384714 * ε := by
  have hε0 : 0 ≤ ε := hBool.nonneg
  obtain ⟨c, hc⟩ := isPermLinear_iff.mp hLin
  have hf_const : ∀ π : Equiv.Perm (Fin 1), f π = c 0 0 := fun π ↦ by
    rw [hc π]
    have hπ0 : π 0 = 0 := Subsingleton.elim _ _
    simp [permCoord_of_eq hπ0]
  let e : ℤ := if c 0 0 ≤ 1 / 2 then 0 else 1
  refine ⟨e, fun _ _ ↦ 0, fun _ _ ↦ Or.inr (Or.inl rfl), by simp, ?_, ?_⟩
  · have hge : ∀ π : Equiv.Perm (Fin 1),
        (f π - ((e : ℝ) + ∑ i : Fin 1, ∑ j : Fin 1, ((0 : ℤ) : ℝ) * permCoord i j π)) ^ 2 =
          distZeroOne (f π) ^ 2 := fun π ↦ by
      simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, hf_const π]
      have her : (e : ℝ) = roundZeroOne (c 0 0) := by
        dsimp [e]; rw [roundZeroOne_def]; split_ifs <;> simp
      rw [her, sub_roundZeroOne_sq]
    simp_rw [hge]
    have hle : symExpect (fun π ↦ distZeroOne (f π) ^ 2) ≤ ε := isCloseToBooleanL2_iff.mp hBool
    linarith
  · have hprob0 :
        symProb (fun π : Equiv.Perm (Fin 1) ↦
          ((e : ℝ) + ∑ i : Fin 1, ∑ j : Fin 1, ((0 : ℤ) : ℝ) * permCoord i j π) ≠ 0 ∧
          ((e : ℝ) + ∑ i : Fin 1, ∑ j : Fin 1, ((0 : ℤ) : ℝ) * permCoord i j π) ≠ 1) = 0 := by
      convert symProb_false (α := Fin 1) with π
      simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, iff_false,
        not_and, not_not]
      dsimp [e]; split_ifs <;> simp
    rw [hprob0]
    linarith

private lemma lem_l2_sparse_ge_two {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (f : Equiv.Perm (Fin n) → ℝ) (ε : ℝ)
    (hLin : IsPermLinear f) (hBool : IsCloseToBooleanL2 ε f) (hε1 : ε ≤ 1) :
    ∃ (e : ℤ) (eMat : Fin n → Fin n → ℤ),
      (∀ i j : Fin n, eMat i j = -1 ∨ eMat i j = 0 ∨ eMat i j = 1) ∧
      ((Finset.univ.filter fun p : Fin n × Fin n ↦ eMat p.1 p.2 ≠ 0).card : ℝ) ≤
        115398 * (n : ℝ) ∧
      let g : Equiv.Perm (Fin n) → ℝ := fun π ↦
        (e : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π
      symExpect (fun π ↦ (f π - g π) ^ 2) ≤ 1384714 * ε ∧
      symProb (fun π ↦ g π ≠ 0 ∧ g π ≠ 1) ≤ 1384714 * ε := by
  classical
  have hε0 : 0 ≤ ε := hBool.nonneg
  have hBool' : symExpect (fun π ↦ distZeroOne (f π) ^ 2) ≤ ε := isCloseToBooleanL2_iff.mp hBool
  obtain ⟨c, hc⟩ := isPermLinear_iff.mp hLin
  let e4 : Fin n → Fin n → Fin n → Fin n → ℤ :=
    fun i₁ i₂ j₁ j₂ ↦ roundZeroOneNegOne (rectMinor c i₁ i₂ j₁ j₂)
  let w₁ : Fin n → Fin n → Fin n → Fin n → ℝ :=
    fun i₁ i₂ j₁ j₂ ↦ (rectMinor c i₁ i₂ j₁ j₂ - (e4 i₁ i₂ j₁ j₂ : ℝ)) ^ 2
  let w₂ : Fin n → Fin n → Fin n → Fin n → ℝ :=
    fun i₁ i₂ j₁ j₂ ↦ if e4 i₁ i₂ j₁ j₂ ≠ 0 then 1 else 0
  let εab : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ := fun a b ↦
    cubeExpect (fun x ↦ distZeroOne (f (cubeEmbed a b x)) ^ 2)
  have hper_ab : ∀ a b : Equiv.Perm (Fin n),
      (∑ t : Fin (n / 2),
        w₁ (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
          (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩)) ≤ 4808 * εab a b ∧
      (∑ t : Fin (n / 2),
        w₂ (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
          (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩)) ≤ 1 + 19232 * εab a b := by
    intro a b
    let cVec : Fin (n / 2) → ℝ := fun t ↦
      rectMinor c (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
        (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩)
    obtain ⟨d, hd_mem, hd_card, hd_sq⟩ :=
      fkn_cube_linear_close_to_boolean (cubeEmbedOffset c a b) cVec
    have hεab_eq :
        cubeExpect (fun x ↦
          distZeroOne (cubeEmbedOffset c a b + ∑ t : Fin (n / 2), cVec t * cubeCoord01 t x) ^ 2) =
          εab a b := by
      refine congrArg cubeExpect (funext fun x ↦ ?_)
      dsimp [cVec]
      rw [← linear_comp_cubeEmbed, ← hc (cubeEmbed a b x)]
    rw [hεab_eq] at hd_sq
    have hsum1 :
        (∑ t : Fin (n / 2),
          w₁ (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
            (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩)) ≤ 4808 * εab a b := by
      refine (Finset.sum_le_sum fun t _ ↦ ?_).trans hd_sq
      exact sub_roundZeroOneNegOne_sq_le_of_mem (hd_mem t)
    have hdiff_sq :
        (∑ t : Fin (n / 2),
          ((e4 (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
            (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩) : ℝ) - (d t : ℝ)) ^ 2) ≤
          19232 * εab a b := by
      have hpt : ∀ t : Fin (n / 2),
          ((e4 (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
            (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩) : ℝ) - (d t : ℝ)) ^ 2 ≤
            2 * w₁ (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
              (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩) +
            2 * (cVec t - (d t : ℝ)) ^ 2 := fun t ↦ by
        dsimp only [w₁, cVec]
        nlinarith [sq_nonneg ((cVec t - (e4 (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
          (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩) : ℝ)) + (cVec t - (d t : ℝ)))]
      calc (∑ t : Fin (n / 2),
              ((e4 (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
                (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩) : ℝ) - (d t : ℝ)) ^ 2)
          ≤ ∑ t : Fin (n / 2),
              (2 * w₁ (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
                (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩) +
              2 * (cVec t - (d t : ℝ)) ^ 2) := Finset.sum_le_sum fun t _ ↦ hpt t
        _ = 2 * (∑ t : Fin (n / 2),
              w₁ (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
                (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩)) +
            2 * ∑ t : Fin (n / 2), (cVec t - (d t : ℝ)) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 19232 * εab a b := by linarith
    have hsum2 :
        (∑ t : Fin (n / 2),
          w₂ (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
            (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩)) ≤ 1 + 19232 * εab a b := by
      have hpt2 : ∀ t : Fin (n / 2),
          w₂ (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
            (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩) ≤
            (if d t ≠ 0 then (1 : ℝ) else 0) +
            ((e4 (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
              (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩) : ℝ) - (d t : ℝ)) ^ 2 := by
        intro t
        dsimp only [w₂]
        by_cases hdt : d t = 0
        · simp only [hdt, ne_eq, not_true_eq_false, ↓reduceIte, Int.cast_zero, sub_zero, zero_add]
          by_cases het : e4 (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
              (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩) = 0
          · simp [het]
          · simp only [het, not_false_eq_true, ↓reduceIte]
            rcases roundZeroOneNegOne_mem (cVec t) with h | h | h
            · have heq : e4 (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
                  (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩) = -1 := h
              rw [heq]; norm_num
            · exact absurd h het
            · have heq : e4 (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
                  (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩) = 1 := h
              rw [heq]; norm_num
        · simp only [hdt, ne_eq, not_false_eq_true, ↓reduceIte]
          split_ifs <;> nlinarith [sq_nonneg ((e4 (a ⟨2 * t.1, by omega⟩)
            (a ⟨2 * t.1 + 1, by omega⟩) (b ⟨2 * t.1, by omega⟩)
            (b ⟨2 * t.1 + 1, by omega⟩) : ℝ) - (d t : ℝ))]
      have hd_sum : (∑ t : Fin (n / 2), if d t ≠ 0 then (1 : ℝ) else 0) ≤ 1 := by
        have hcast : (∑ t : Fin (n / 2), if d t ≠ 0 then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun t : Fin (n / 2) ↦ d t ≠ 0).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp
        rw [hcast]
        exact_mod_cast hd_card
      calc (∑ t : Fin (n / 2),
              w₂ (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
                (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩))
          ≤ ∑ t : Fin (n / 2),
              ((if d t ≠ 0 then (1 : ℝ) else 0) +
              ((e4 (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
                (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩) : ℝ) - (d t : ℝ)) ^ 2) :=
            Finset.sum_le_sum fun t _ ↦ hpt2 t
        _ = (∑ t : Fin (n / 2), if d t ≠ 0 then (1 : ℝ) else 0) +
            ∑ t : Fin (n / 2),
              ((e4 (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
                (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩) : ℝ) - (d t : ℝ)) ^ 2 :=
            Finset.sum_add_distrib
        _ ≤ 1 + 19232 * εab a b := by linarith
    exact ⟨hsum1, hsum2⟩
  have havg_εab : symExpect (fun a ↦ symExpect (fun b ↦ εab a b)) ≤ ε := by
    have hce := symExpect_cubeEmbed (fun π : Equiv.Perm (Fin n) ↦ distZeroOne (f π) ^ 2)
    change symExpect (fun a ↦ symExpect (fun b ↦ εab a b)) =
      symExpect (fun π ↦ distZeroOne (f π) ^ 2) at hce
    rw [hce]
    exact hBool'
  have havg_w1 :
      ((n / 2 : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 *
        (∑ i₁ : Fin n, ∑ j₁ : Fin n, ∑ i₂ : Fin n, ∑ j₂ : Fin n, w₁ i₁ i₂ j₁ j₂) ≤ 4808 * ε := by
    rw [← sum_erase_eq_sum_univ_of_diag_zero w₁
      (fun i j₁ j₂ ↦ by simp [w₁, e4]) (fun i₁ i₂ j ↦ by simp [w₁, e4]),
      ← symExpect_sum_pair_slots hn w₁]
    calc symExpect (fun a ↦ symExpect (fun b ↦ ∑ t : Fin (n / 2),
            w₁ (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
              (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩)))
        ≤ symExpect (fun a ↦ symExpect (fun b ↦ 4808 * εab a b)) :=
          symExpect_mono fun a ↦ symExpect_mono fun b ↦ (hper_ab a b).1
      _ = 4808 * symExpect (fun a ↦ symExpect (fun b ↦ εab a b)) := by
          simp_rw [symExpect_smul]
      _ ≤ 4808 * ε := by linarith
  have havg_w2 :
      ((n / 2 : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 *
        (∑ i₁ : Fin n, ∑ j₁ : Fin n, ∑ i₂ : Fin n, ∑ j₂ : Fin n, w₂ i₁ i₂ j₁ j₂) ≤ 19233 := by
    rw [← sum_erase_eq_sum_univ_of_diag_zero w₂
      (fun i j₁ j₂ ↦ by simp [w₂, e4]) (fun i₁ i₂ j ↦ by simp [w₂, e4]),
      ← symExpect_sum_pair_slots hn w₂]
    calc symExpect (fun a ↦ symExpect (fun b ↦ ∑ t : Fin (n / 2),
            w₂ (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
              (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩)))
        ≤ symExpect (fun a ↦ symExpect (fun b ↦ 1 + 19232 * εab a b)) :=
          symExpect_mono fun a ↦ symExpect_mono fun b ↦ (hper_ab a b).2
      _ = 1 + 19232 * symExpect (fun a ↦ symExpect (fun b ↦ εab a b)) := by
          simp_rw [symExpect_add, symExpect_const, symExpect_smul]
      _ ≤ 19233 := by linarith
  have hscale : ∀ (S R : ℝ), 0 ≤ S → 0 ≤ R →
      ((n / 2 : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 * S ≤ R →
      S ≤ 3 * R * (n : ℝ) ^ 3 := by
    intro S R hS hR hle
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hprod_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    have hdenom_pos : (0 : ℝ) < ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 := pow_pos hprod_pos 2
    have hdenom_le : ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 ≤ (n : ℝ) ^ 4 := by
      have h1 : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h2 := pow_le_pow_left₀ hprod_pos.le h1 2
      have h3 : ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 := by ring
      linarith
    have hmul : ((n / 2 : ℕ) : ℝ) * S ≤ R * ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hle hdenom_pos.le
      rw [mul_assoc, mul_comm S, ← mul_assoc, div_mul_cancel₀ _ hdenom_pos.ne'] at h1
      exact h1
    have h3 : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
      have hnat : n ≤ 3 * (n / 2) := by omega
      exact_mod_cast hnat
    have hstep : (n : ℝ) * S ≤ 3 * R * (n : ℝ) ^ 4 := by
      calc (n : ℝ) * S ≤ (3 * ((n / 2 : ℕ) : ℝ)) * S := by nlinarith
        _ = 3 * (((n / 2 : ℕ) : ℝ) * S) := by ring
        _ ≤ 3 * (R * ((n : ℝ) * ((n : ℝ) - 1)) ^ 2) := by linarith
        _ ≤ 3 * (R * (n : ℝ) ^ 4) := by nlinarith
        _ = 3 * R * (n : ℝ) ^ 4 := by ring
    nlinarith
  let P : Fin n → Fin n → ℝ := fun i₁ j₁ ↦ ∑ i₂ : Fin n, ∑ j₂ : Fin n, w₁ i₁ i₂ j₁ j₂
  let Q : Fin n → Fin n → ℝ := fun i₁ j₁ ↦ ∑ i₂ : Fin n, ∑ j₂ : Fin n, w₂ i₁ i₂ j₁ j₂
  have hP0 : ∀ i₁ j₁, 0 ≤ P i₁ j₁ := fun i₁ j₁ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ0 : ∀ i₁ j₁, 0 ≤ Q i₁ j₁ := fun i₁ j₁ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp [w₂]; split_ifs <;> norm_num
  have hPsum : ∑ i₁ : Fin n, ∑ j₁ : Fin n, P i₁ j₁ ≤ (14424 * (n : ℝ) * ε) * (n : ℝ) ^ 2 := by
    have h := hscale (∑ i₁ : Fin n, ∑ j₁ : Fin n, P i₁ j₁) (4808 * ε)
      (Finset.sum_nonneg fun i₁ _ ↦ Finset.sum_nonneg fun j₁ _ ↦ hP0 i₁ j₁)
      (by linarith) havg_w1
    linarith
  have hQsum : ∑ i₁ : Fin n, ∑ j₁ : Fin n, Q i₁ j₁ ≤ (57699 * (n : ℝ)) * (n : ℝ) ^ 2 := by
    have h := hscale (∑ i₁ : Fin n, ∑ j₁ : Fin n, Q i₁ j₁) 19233
      (Finset.sum_nonneg fun i₁ _ ↦ Finset.sum_nonneg fun j₁ _ ↦ hQ0 i₁ j₁)
      (by norm_num) havg_w2
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨i₁, j₁, hP_pick, hQ_pick⟩ := exists_pair_simultaneous_bound P Q
    (14424 * (n : ℝ) * ε) (57699 * (n : ℝ)) hP0 hQ0 (by positivity) (by positivity) hPsum hQsum
  let dMat : Fin n → Fin n → ℝ := fun i j ↦ rectMinor c i₁ i j₁ j
  let eMat : Fin n → Fin n → ℤ := fun i j ↦ e4 i₁ i j₁ j
  let δ : Fin n → Fin n → ℝ := fun i j ↦ dMat i j - (eMat i j : ℝ)
  let d₀ : ℝ := -(n : ℝ) * c i₁ j₁ + (∑ j : Fin n, c i₁ j) + (∑ i : Fin n, c i j₁)
  let d' : ℝ := d₀ + (∑ i : Fin n, ∑ j : Fin n, dMat i j) / (n : ℝ)
  let eReal : ℝ := d' - (∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ)) / (n : ℝ)
  let g₀ : Equiv.Perm (Fin n) → ℝ := fun π ↦
    eReal + ∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π
  let e : ℤ := roundInt eReal
  let g : Equiv.Perm (Fin n) → ℝ := fun π ↦
    (e : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π
  have hfg₀_eq : ∀ π : Equiv.Perm (Fin n),
      f π - g₀ π = ∑ i : Fin n, ∑ j : Fin n, δ i j * (permCoord i j π - 1 / (n : ℝ)) := fun π ↦ by
    have hf_piv : f π = d₀ + ∑ i : Fin n, ∑ j : Fin n, dMat i j * permCoord i j π := by
      rw [hc π, sum_permCoord_eq_pivot_rectMinor c i₁ j₁ π]
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, δ i j * (permCoord i j π - 1 / (n : ℝ))) =
        (∑ i : Fin n, ∑ j : Fin n, dMat i j * permCoord i j π) -
        (∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π) -
        (∑ i : Fin n, ∑ j : Fin n, dMat i j) / (n : ℝ) +
        (∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ)) / (n : ℝ) := by
      simp_rw [δ, sub_mul, mul_sub, Finset.sum_sub_distrib, mul_one_div, div_eq_mul_inv,
        ← Finset.sum_mul]
      ring
    rw [hf_piv, hsplit]
    dsimp [g₀, eReal, d']
    ring
  have hL2_fg₀ : symExpect (fun π ↦ (f π - g₀ π) ^ 2) ≤ 115392 * ε := by
    simp_rw [hfg₀_eq]
    have h1 := symExpect_centered_linear_sq_le hn δ
    have h2 : ∑ i : Fin n, ∑ j : Fin n, δ i j ^ 2 ≤ 2 * (14424 * (n : ℝ) * ε) := hP_pick
    have h3 : (4 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, δ i j ^ 2 ≤
        (4 / (n : ℝ)) * (2 * (14424 * (n : ℝ) * ε)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (4 / (n : ℝ)) * (2 * (14424 * (n : ℝ) * ε)) = 115392 * ε := by
      field_simp [hn_pos.ne']; ring
    linarith
  have he_err : (eReal - (e : ℝ)) ^ 2 ≤ 230786 * ε := by
    have hpt : ∀ π : Equiv.Perm (Fin n),
        (eReal - (e : ℝ)) ^ 2 ≤ 2 * distZeroOne (f π) ^ 2 + 2 * (f π - g₀ π) ^ 2 := fun π ↦ by
      have hg₀_int : g₀ π = eReal + ((∑ i : Fin n, eMat i (π i) : ℤ) : ℝ) := by
        have hsum := int_affine_eq_intCast 0 eMat π
        simp only [Int.cast_zero, zero_add] at hsum
        dsimp [g₀]
        rw [hsum]
      have hdist : distInt eReal ≤ distZeroOne (g₀ π) := by
        rw [hg₀_int]
        exact distInt_le_distZeroOne_add_int eReal _
      have hsq1 : (eReal - (e : ℝ)) ^ 2 ≤ distZeroOne (g₀ π) ^ 2 := by
        have hle := pow_le_pow_left₀ (distInt_nonneg eReal) hdist 2
        simpa only [distInt_def, sq_abs] using hle
      have hsq2 := distZeroOne_sq_le_two_mul (g₀ π) (f π)
      have hsym : (g₀ π - f π) ^ 2 = (f π - g₀ π) ^ 2 := by ring
      linarith
    have hex := symExpect_mono hpt
    rw [symExpect_const, symExpect_add, symExpect_smul, symExpect_smul] at hex
    linarith
  have hL2_fg : symExpect (fun π ↦ (f π - g π) ^ 2) ≤ 692356 * ε := by
    have hpt : ∀ π : Equiv.Perm (Fin n),
        (f π - g π) ^ 2 ≤ 2 * (f π - g₀ π) ^ 2 + 2 * (eReal - (e : ℝ)) ^ 2 := fun π ↦ by
      have hg_diff : g₀ π - g π = eReal - (e : ℝ) := by dsimp [g₀, g]; ring
      nlinarith [sq_nonneg ((f π - g₀ π) - (g₀ π - g π))]
    have hex := symExpect_mono hpt
    rw [symExpect_add, symExpect_smul, symExpect_const] at hex
    linarith
  have hL0_g : symProb (fun π ↦ g π ≠ 0 ∧ g π ≠ 1) ≤ 1384714 * ε := by
    have hprob_le :
        symProb (fun π ↦ g π ≠ 0 ∧ g π ≠ 1) ≤ symExpect (fun π ↦ distZeroOne (g π) ^ 2) := by
      rw [symProb_def]
      refine symExpect_mono fun π ↦ ?_
      split_ifs with hne
      · obtain ⟨z, hz⟩ := exists_int_eq_int_affine e eMat π
        change g π = (z : ℝ) at hz
        rw [hz] at hne ⊢
        exact one_le_distZeroOne_sq_of_int hne
      · exact sq_nonneg _
    have hdist_le :
        symExpect (fun π ↦ distZeroOne (g π) ^ 2) ≤
          2 * symExpect (fun π ↦ distZeroOne (f π) ^ 2) +
            2 * symExpect (fun π ↦ (f π - g π) ^ 2) := by
      have hex := symExpect_mono fun π ↦ distZeroOne_sq_le_two_mul (g π) (f π)
      rw [symExpect_add, symExpect_smul, symExpect_smul] at hex
      have hsym : symExpect (fun π ↦ (g π - f π) ^ 2) = symExpect (fun π ↦ (f π - g π) ^ 2) :=
        congrArg symExpect (funext fun π ↦ by ring)
      linarith
    linarith
  have hcard :
      ((Finset.univ.filter fun p : Fin n × Fin n ↦ eMat p.1 p.2 ≠ 0).card : ℝ) ≤
        115398 * (n : ℝ) := by
    have hcard_eq :
        ((Finset.univ.filter fun p : Fin n × Fin n ↦ eMat p.1 p.2 ≠ 0).card : ℝ) = Q i₁ j₁ := by
      rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [w₂, eMat]; split_ifs <;> simp
    rw [hcard_eq]
    linarith
  refine ⟨e, eMat, fun i j ↦ roundZeroOneNegOne_mem _, hcard, ?_, hL0_g⟩
  linarith

/-- **Lemma 2.3 (`lem:L2-sparse`)**: every linear function $f : \mathrm{Perm}(\mathrm{Fin}\,n) \to
\mathbb{R}$ ($n \ge 1$) that is $\varepsilon$-close to Boolean in $L_2$ with $\varepsilon \le 1$
is $O(\varepsilon)$-close in $L_2$ to an integer-coefficient affine form
$g(\pi) = e + \sum_{i, j} e_{i, j} x_{i, j}(\pi)$ with $e_{i, j} \in \{-1, 0, 1\}$, at most
$O(n)$ nonzero entries $e_{i, j}$, and $\Pr[g(\pi) \notin \{0, 1\}] = O(\varepsilon)$. -/
theorem lem_l2_sparse :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (n : ℕ) [NeZero n] (f : Equiv.Perm (Fin n) → ℝ) (ε : ℝ),
        IsPermLinear f → IsCloseToBooleanL2 ε f → ε ≤ 1 →
        ∃ (e : ℤ) (eMat : Fin n → Fin n → ℤ),
          (∀ i j : Fin n, eMat i j = -1 ∨ eMat i j = 0 ∨ eMat i j = 1) ∧
          ((Finset.univ.filter fun p : Fin n × Fin n ↦ eMat p.1 p.2 ≠ 0).card : ℝ) ≤
            C₁ * (n : ℝ) ∧
          let g : Equiv.Perm (Fin n) → ℝ := fun π ↦
            (e : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π
          symExpect (fun π ↦ (f π - g π) ^ 2) ≤ C₂ * ε ∧
          symProb (fun π ↦ g π ≠ 0 ∧ g π ≠ 1) ≤ C₂ * ε := by
  refine ⟨115398, 1384714, by norm_num, by norm_num, ?_⟩
  intro n _ f ε hLin hBool hε1
  rcases show n = 1 ∨ 2 ≤ n by have := NeZero.ne n; omega with rfl | hn
  · exact lem_l2_sparse_one f ε hLin hBool
  · exact lem_l2_sparse_ge_two hn f ε hLin hBool hε1

end L2Sparse

end Papers.arxiv_2107_07833
