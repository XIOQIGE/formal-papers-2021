module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frether Getachew Kebede, Fanja
   Rakotondrajao, "Parity alternating permutations starting with an odd integer",
   arXiv:2101.09125, https://arxiv.org/abs/2101.09125, DOI:
   https://doi.org/10.54550/ECA2021V1S2R16. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Papers.arxiv_2101_09125.DerangementBijections
public import Papers.arxiv_2101_09125.Preliminaries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Parity Alternating Permutations: Enumeration, Parity Equidistribution, and EGFs (Section 2)

This module formalizes Section 2 ("Parity Alternating Permutations (PAPs)") and the Table 1 /
Section 1 PAP benchmarks of Frether Getachew Kebede and Fanja Rakotondrajao, *Parity alternating
permutations starting with an odd integer* (`arXiv:2101.09125v1`), under standard Lean axioms.

## Main declarations

- **Product formula, length-$7$ benchmarks, and table values**:
  `papCount_eq_factorial_mul_factorial` ($p_n = \lceil n/2 \rceil! \lfloor n/2 \rfloor!$),
  concrete length-$7$ PAPs `papExampleSevenA` ($5\,2\,1\,4\,3\,6\,7$) and `papExampleSevenB`
  ($7\,4\,5\,6\,3\,2\,1$) with their $\phi_7$ images (`papSplitEquiv_papExampleSevenA`,
  `papSplitEquiv_papExampleSevenB`), and Table 1/3/4 evaluations (`papCount_three`, ...,
  `papCount_ten`, `evenPapCount_three`, ..., `oddPapCount_ten`).
- **Bijective one-step recurrence (Proposition 2.1)**: `permRemoveMaxEquiv` ($\omega_n$),
  `papRemoveMaxEquiv` ($\Omega_n$), `papCount_succ`, and `papCount_rec`
  ($p_n = \lceil n/2 \rceil p_{n-1}$).
- **Parity-preserving/reversing bijections and recurrences (Theorem 2.3, Proposition 2.4)**:
  `permRemoveMaxParityEquiv` ($\omega_n^e$, $\omega_n^o$), `papRemoveMaxSignEquiv`,
  `papRemoveMaxEvenEquiv` ($\Omega_n^e$), `papRemoveMaxOddEquiv` ($\Omega_n^o$),
  `evenPapCount_succ`, `oddPapCount_succ`, `papParitySwapEquiv`, and
  `evenPapCount_eq_oddPapCount` ($p_n^e = p_n^o$ for $n \ge 3$).
- **Exponential generating functions (Theorem 2.2 and Corollary 2.5)**:
  `papCount_even_eq_sq_factorial`, `papCount_odd_eq`, `hasSum_papCount_even` ($P_0(x)$),
  `hasSum_papCount_odd` ($P_1(x)$), `hasSum_papCount` and `tsum_papCount` ($P(x)$ in
  $\arcsin(x/2)$ form on $|x| < 2$), `hasSum_papCount_arccos` and `tsum_papCount_arccos`
  ($\arccos(1 - x^2/2)$ form on $[0, 2)$), `papEGF_arccos_ne_arcsin_neg_one` (witnessing the
  $\arccos(1 - x^2/2)$ sign discrepancy at $x = -1$), `hasSum_evenPapCount`, `tsum_evenPapCount`,
  `hasSum_oddPapCount`, `tsum_oddPapCount`, `hasSum_evenPapCount_arccos`, and
  `hasSum_oddPapCount_arccos`.

## Source correspondence

- `main.tex`, Section 1 (lines 87--104) and Section 2 (lines
  154--307):
  - Line 87 (concrete PAPs $5\,2\,1\,4\,3\,6\,7$ and $7\,4\,5\,6\,3\,2\,1$ over $[7]$):
    `papExampleSevenA`, `papExampleSevenB`, `isPap_papExampleSevenA`, `isPap_papExampleSevenB`,
    `papSplitEquiv_papExampleSevenA`, `papSplitEquiv_papExampleSevenB`.
  - Lines 89--104 (Table 1 ``): `papCount_zero`..`papCount_five`,
    `evenPapCount_zero`..`oddPapCount_seven`, `hasSum_papCount`, `tsum_papCount`,
    `hasSum_papCount_arccos`, `tsum_papCount_arccos`, `hasSum_evenPapCount_arccos`,
    `hasSum_oddPapCount_arccos`.
  - Lines 155--169 (product formula and Table 3 ``, lines 160--169):
    `papCount_eq_factorial_mul_factorial`, `papCount_three`..`papCount_ten`.
  - Lines 171--194 (Proposition 2.1 ``, $\omega_n$, $\Omega_n$):
    `permRemoveMaxEquiv`, `papRemoveMaxEquiv`, `papCount_succ`, `papCount_rec`.
  - Lines 196--219 (Theorem 2.2 ``): `hasSum_papCount_even`, `hasSum_papCount_odd`,
    `papCount_odd_egf_eq_paper_form`, `hasSum_papCount`, `tsum_papCount`,
    `hasSum_papCount_arccos`, `tsum_papCount_arccos`, `papEGF_arccos_ne_arcsin_neg_one`.
  - Lines 224--234 (Table 4 ``): `evenPapCount_three`..`oddPapCount_ten`.
  - Lines 237--286 (Theorem 2.3 ``, $\omega_n^{e/o}$, $\Omega_n^{e/o}$):
    `permRemoveMaxParityEquiv`, `papRemoveMaxSignEquiv`, `papRemoveMaxEvenEquiv`,
    `papRemoveMaxOddEquiv`, `evenPapCount_succ`, `oddPapCount_succ`, `evenPapCount_rec`,
    `oddPapCount_rec`.
  - Lines 288--297 (Proposition 2.4 ``): `papParitySwapEquiv`,
    `evenPapCount_eq_oddPapCount`, `two_mul_evenPapCount`, `two_mul_oddPapCount`.
  - Lines 301--307 (Corollary 2.5 ``): `hasSum_evenPapCount`, `tsum_evenPapCount`,
    `hasSum_oddPapCount`, `tsum_oddPapCount`, `hasSum_evenPapCount_arccos`,
    `hasSum_oddPapCount_arccos`.

## Formalization Notes

- In `arXiv:2101.09125v1` (Theorem 2.2 ``, `main.tex` lines 196--201, and Table 1
  ``, lines 95--99), the EGF $P(x)$ is written using $\arccos(1 - x^2/2)$ without
  restricting $x \ge 0$; since $\arccos(1 - x^2/2) = 2 \arcsin(|x|/2)$ for $|x| < 2$, the
  $\arccos$ expression holds on $[0, 2)$ (`hasSum_papCount_arccos`, `tsum_papCount_arccos`) and
  differs at negative $x$ such as $x = -1$ (`papEGF_arccos_ne_arcsin_neg_one`), while replacing
  $\arccos(1 - x^2/2)$ by $2\arcsin(x/2)$ holds on all of $(-2, 2)$ (`hasSum_papCount`,
  `tsum_papCount`).
-/

public section

namespace Papers.arxiv_2101_09125

open scoped Nat

/-! ### 1. Product formula $p_n = \lceil n/2 \rceil! \lfloor n/2 \rfloor!$, length-$7$ benchmarks,
and Table 3 values -/

/-- Exact factorial product formula $p_n = \lceil n/2 \rceil! \lfloor n/2 \rfloor!$ from the
splitting bijection $\phi_n : P_n \simeq \mathfrak{S}_{\lceil n/2 \rceil} \times
\mathfrak{S}_{\lfloor n/2 \rfloor}$. -/
theorem papCount_eq_factorial_mul_factorial (n : ℕ) :
    papCount n = ((n + 1) / 2)! * (n / 2)! := by
  have hcard := Fintype.card_congr (papSplitEquiv n)
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    ← papCount_def] at hcard
  exact hcard

/-- Closed form for even-indexed PAP counts: $p_{2m} = (m!)^2$. -/
theorem papCount_even_eq_sq_factorial (m : ℕ) : papCount (2 * m) = (m !) ^ 2 := by
  rw [papCount_eq_factorial_mul_factorial]
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : (2 * m) / 2 = m := by omega
  rw [h1, h2, sq]

/-- Closed form for odd-indexed PAP counts: $p_{2m+1} = (m + 1)! \cdot m!$. -/
theorem papCount_odd_eq (m : ℕ) : papCount (2 * m + 1) = (m + 1)! * m ! := by
  rw [papCount_eq_factorial_mul_factorial]
  have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2]

@[simp, grind =] theorem papCount_three : papCount 3 = 2 := by
  rw [papCount_eq_factorial_mul_factorial]; decide
@[simp, grind =] theorem papCount_four : papCount 4 = 4 := by
  rw [papCount_eq_factorial_mul_factorial]; decide
@[simp, grind =] theorem papCount_five : papCount 5 = 12 := by
  rw [papCount_eq_factorial_mul_factorial]; decide
@[simp, grind =] theorem papCount_six : papCount 6 = 36 := by
  rw [papCount_eq_factorial_mul_factorial]; decide
@[simp, grind =] theorem papCount_seven : papCount 7 = 144 := by
  rw [papCount_eq_factorial_mul_factorial]; decide
@[simp, grind =] theorem papCount_eight : papCount 8 = 576 := by
  rw [papCount_eq_factorial_mul_factorial]; decide
@[simp, grind =] theorem papCount_nine : papCount 9 = 2880 := by
  rw [papCount_eq_factorial_mul_factorial]; decide
@[simp, grind =] theorem papCount_ten : papCount 10 = 14400 := by
  rw [papCount_eq_factorial_mul_factorial]; decide

/-- Concrete length-$7$ PAP $5\,2\,1\,4\,3\,6\,7$ in one-line notation, represented in $0$-based
`Fin 7` by `![4, 1, 0, 3, 2, 5, 6]`. -/
def papExampleSevenA : Equiv.Perm (Fin 7) where
  toFun := ![4, 1, 0, 3, 2, 5, 6]
  invFun := ![2, 1, 4, 3, 0, 5, 6]
  left_inv := by decide
  right_inv := by decide

@[simp] theorem coe_papExampleSevenA :
    (papExampleSevenA : Fin 7 → Fin 7) = ![4, 1, 0, 3, 2, 5, 6] := by rfl

/-- `papExampleSevenA` ($5\,2\,1\,4\,3\,6\,7$) is a parity alternating permutation starting with an
odd integer. -/
theorem isPap_papExampleSevenA : IsPap papExampleSevenA := by decide

/-- Under $\phi_7$, `papExampleSevenA` ($5\,2\,1\,4\,3\,6\,7$) splits into $(3\,1\,2\,4, 1\,2\,3)$,
represented in $0$-based coordinates by `(![2, 0, 1, 3], ![0, 1, 2])`. -/
theorem papSplitEquiv_papExampleSevenA :
    ((papSplitEquiv 7 ⟨papExampleSevenA, mem_papFinset_iff.mpr isPap_papExampleSevenA⟩).1 :
        Fin 4 → Fin 4) = ![2, 0, 1, 3] ∧
      ((papSplitEquiv 7 ⟨papExampleSevenA, mem_papFinset_iff.mpr isPap_papExampleSevenA⟩).2 :
        Fin 3 → Fin 3) = ![0, 1, 2] := by
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;> revert i <;> decide

/-- Concrete length-$7$ PAP $7\,4\,5\,6\,3\,2\,1$ in one-line notation, represented in $0$-based
`Fin 7` by `![6, 3, 4, 5, 2, 1, 0]`. -/
def papExampleSevenB : Equiv.Perm (Fin 7) where
  toFun := ![6, 3, 4, 5, 2, 1, 0]
  invFun := ![6, 5, 4, 1, 2, 3, 0]
  left_inv := by decide
  right_inv := by decide

@[simp] theorem coe_papExampleSevenB :
    (papExampleSevenB : Fin 7 → Fin 7) = ![6, 3, 4, 5, 2, 1, 0] := by rfl

/-- `papExampleSevenB` ($7\,4\,5\,6\,3\,2\,1$) is a parity alternating permutation starting with an
odd integer. -/
theorem isPap_papExampleSevenB : IsPap papExampleSevenB := by decide

/-- Under $\phi_7$, `papExampleSevenB` ($7\,4\,5\,6\,3\,2\,1$) splits into $(4\,3\,2\,1, 2\,3\,1)$,
represented in $0$-based coordinates by `(![3, 2, 1, 0], ![1, 2, 0])`. -/
theorem papSplitEquiv_papExampleSevenB :
    ((papSplitEquiv 7 ⟨papExampleSevenB, mem_papFinset_iff.mpr isPap_papExampleSevenB⟩).1 :
        Fin 4 → Fin 4) = ![3, 2, 1, 0] ∧
      ((papSplitEquiv 7 ⟨papExampleSevenB, mem_papFinset_iff.mpr isPap_papExampleSevenB⟩).2 :
        Fin 3 → Fin 3) = ![1, 2, 0] := by
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;> revert i <;> decide

/-! ### 2. Bijections $\omega_n, \Omega_n$ and Proposition 2.1 -/

/-- Bijection $\omega_{k+1} : \mathfrak{S}_{k+1} \simeq \mathrm{Fin}(k + 1) \times \mathfrak{S}_k$
removing the maximum element `Fin.last k` (with $i = \pi^{-1}(\mathrm{last}\ k)$). -/
def permRemoveMaxEquiv (k : ℕ) :
    Equiv.Perm (Fin (k + 1)) ≃ Fin (k + 1) × Equiv.Perm (Fin k) where
  toFun π :=
    let i := π⁻¹ (Fin.last k)
    (i, restrictFixLast (π * Equiv.swap i (Fin.last k)) (by simp [i, Equiv.Perm.mul_apply]))
  invFun p := extendFinLast p.2 * Equiv.swap p.1 (Fin.last k)
  left_inv := by
    intro π; dsimp only
    rw [extendFinLast_restrictFixLast]; simp [mul_assoc]
  right_inv := by
    rintro ⟨i, π'⟩; dsimp only
    set τ := extendFinLast π' * Equiv.swap i (Fin.last k)
    have hi : τ⁻¹ (Fin.last k) = i := by
      have hτ : τ i = Fin.last k := by simp [τ, Equiv.Perm.mul_apply]
      rw [← hτ]; simp
    refine Prod.ext hi ?_
    have hmul : τ * Equiv.swap (τ⁻¹ (Fin.last k)) (Fin.last k) = extendFinLast π' := by
      rw [hi]; simp [τ, mul_assoc]
    have hrestrict : ∀ (g : Equiv.Perm (Fin (k + 1))) (hg : g (Fin.last k) = Fin.last k)
        (_ : g = extendFinLast π'), restrictFixLast g hg = π' := by
      rintro _ hg rfl; exact restrictFixLast_extendFinLast π'
    exact hrestrict _ (by simp [τ, Equiv.Perm.mul_apply]) hmul

@[simp, grind =] theorem permRemoveMaxEquiv_symm_apply (k : ℕ) (i : Fin (k + 1))
    (π' : Equiv.Perm (Fin k)) :
    (permRemoveMaxEquiv k).symm (i, π') = extendFinLast π' * Equiv.swap i (Fin.last k) := by rfl

@[simp, grind =] theorem permRemoveMaxEquiv_fst (k : ℕ) (π : Equiv.Perm (Fin (k + 1))) :
    (permRemoveMaxEquiv k π).1 = π⁻¹ (Fin.last k) := by rfl

/-- Sign transformation under $\omega_{k+1}^{-1}$: multiplying by `(i, Fin.last k)` reverses sign
iff `i ≠ Fin.last k`. -/
theorem sign_permRemoveMaxEquiv_symm (k : ℕ) (i : Fin (k + 1)) (π' : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign ((permRemoveMaxEquiv k).symm (i, π')) =
      if i = Fin.last k then Equiv.Perm.sign π' else -Equiv.Perm.sign π' := by
  rw [permRemoveMaxEquiv_symm_apply, map_mul, sign_extendFinLast]
  split_ifs with hi
  · subst hi; simp
  · rw [Equiv.Perm.sign_swap hi, mul_neg, mul_one]

/-- When `(permRemoveMaxEquiv k π).1 = Fin.last k`, $\pi$ fixes `Fin.last k` and removing the
cycle `(Fin.last k)` preserves the permutation sign. -/
theorem sign_permRemoveMaxEquiv_snd_of_fst_eq (k : ℕ) (π : Equiv.Perm (Fin (k + 1)))
    (hi : (permRemoveMaxEquiv k π).1 = Fin.last k) :
    Equiv.Perm.sign (permRemoveMaxEquiv k π).2 = Equiv.Perm.sign π := by
  have heq := sign_permRemoveMaxEquiv_symm k (permRemoveMaxEquiv k π).1 (permRemoveMaxEquiv k π).2
  rw [(permRemoveMaxEquiv k).symm_apply_apply π, hi] at heq
  simpa using heq.symm

/-- When `(permRemoveMaxEquiv k π).1 ≠ Fin.last k`, removing `Fin.last k` reverses sign. -/
theorem sign_permRemoveMaxEquiv_snd_of_fst_ne (k : ℕ) (π : Equiv.Perm (Fin (k + 1)))
    (hi : (permRemoveMaxEquiv k π).1 ≠ Fin.last k) :
    Equiv.Perm.sign (permRemoveMaxEquiv k π).2 = -Equiv.Perm.sign π := by
  have heq := sign_permRemoveMaxEquiv_symm k (permRemoveMaxEquiv k π).1 (permRemoveMaxEquiv k π).2
  rw [(permRemoveMaxEquiv k).symm_apply_apply π] at heq
  split_ifs at heq with h
  · exact absurd h hi
  · exact neg_eq_iff_eq_neg.mp heq.symm

/-- Bijection $\Omega_{n+1} : P_{n+1} \simeq \mathrm{Fin}((n + 2) / 2) \times P_n$ removing the
largest element of a parity alternating permutation. -/
def papRemoveMaxEquiv :
    ∀ n : ℕ, papFinset (n + 1) ≃ Fin ((n + 2) / 2) × papFinset n
  | 0 =>
    { toFun _ := (⟨0, by decide⟩, (papSplitEquiv 0).symm (1, 1))
      invFun _ := (papSplitEquiv 1).symm (1, 1)
      left_inv σ := by
        apply (papSplitEquiv 1).injective
        ext x
        · exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
        · exact x.elim0
      right_inv p := by
        refine Prod.ext (Fin.eq_zero p.1).symm ?_
        apply (papSplitEquiv 0).injective
        ext x <;> exact x.elim0 }
  | n + 1 =>
    if h : Even (n + 2) then
      have hm : (n + 2) / 2 = (n + 1) / 2 + 1 := by obtain ⟨m, hm⟩ := h; omega
      have h1eq : (n + 2 + 1) / 2 = (n + 1 + 1) / 2 := by obtain ⟨m, hm⟩ := h; omega
      (papSplitEquiv (n + 2)).trans <|
        (Equiv.prodCongr (Equiv.permCongr (finCongr h1eq))
          (Equiv.permCongr (finCongr hm))).trans <|
          (Equiv.prodCongr (Equiv.refl _) (permRemoveMaxEquiv ((n + 1) / 2))).trans <|
            (Equiv.prodAssoc _ _ _).symm.trans <|
              (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans <|
                (Equiv.prodAssoc _ _ _).trans <|
                  (Equiv.prodCongr (finCongr (by omega)) (papSplitEquiv (n + 1)).symm)
    else
      have hm : (n + 2 + 1) / 2 = (n + 1 + 1) / 2 + 1 := by
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp h; omega
      have h2eq : (n + 2) / 2 = (n + 1) / 2 := by
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp h; omega
      (papSplitEquiv (n + 2)).trans <|
        (Equiv.prodCongr (Equiv.permCongr (finCongr hm))
          (Equiv.permCongr (finCongr h2eq))).trans <|
          (Equiv.prodCongr (permRemoveMaxEquiv ((n + 1 + 1) / 2)) (Equiv.refl _)).trans <|
            (Equiv.prodAssoc _ _ _).trans <|
              (Equiv.prodCongr (finCongr (by omega)) (papSplitEquiv (n + 1)).symm)

/-- One-step recurrence $p_{n+1} = \lceil (n + 1)/2 \rceil p_n$ for the number of PAPs. -/
theorem papCount_succ (n : ℕ) : papCount (n + 1) = (n + 2) / 2 * papCount n := by
  have hcard := Fintype.card_congr (papRemoveMaxEquiv n)
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, ← papCount_def] at hcard
  exact hcard

/-- Subtracted-index recurrence $p_n = \lceil n/2 \rceil p_{n-1}$ for the number of PAPs of length
$n \ge 1$. -/
theorem papCount_rec {n : ℕ} (hn : 1 ≤ n) : papCount n = (n + 1) / 2 * papCount (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa [Nat.add_assoc] using papCount_succ m

/-! ### 3. Parity bijections $\omega_n^e, \omega_n^o, \Omega_n^e, \Omega_n^o$ and Theorem 2.3 -/

/-- Bijection $\omega_{k+1}^s : \{ \pi \in \mathfrak{S}_{k+1} \mid \mathrm{sign}(\pi) = s \} \simeq
(\mathrm{Fin}\ k \times \{ \pi' \in \mathfrak{S}_k \mid \mathrm{sign}(\pi') = -s \}) \oplus
\{ \pi'' \in \mathfrak{S}_k \mid \mathrm{sign}(\pi'') = s \}$. -/
def permRemoveMaxParityEquiv (k : ℕ) (s : ℤˣ) :
    {π : Equiv.Perm (Fin (k + 1)) // Equiv.Perm.sign π = s} ≃
      (Fin k × {π' : Equiv.Perm (Fin k) // Equiv.Perm.sign π' = -s}) ⊕
        {π'' : Equiv.Perm (Fin k) // Equiv.Perm.sign π'' = s} where
  toFun x :=
    let i := (permRemoveMaxEquiv k x.1).1
    let π' := (permRemoveMaxEquiv k x.1).2
    if hi : i = Fin.last k then
      Sum.inr ⟨π', (sign_permRemoveMaxEquiv_snd_of_fst_eq k x.1 hi).trans x.2⟩
    else
      Sum.inl (i.castPred hi, ⟨π', by
        rw [sign_permRemoveMaxEquiv_snd_of_fst_ne k x.1 hi, x.2]⟩)
  invFun
    | Sum.inl (j, π') =>
      ⟨(permRemoveMaxEquiv k).symm (j.castSucc, π'.1), by
        rw [sign_permRemoveMaxEquiv_symm]; split_ifs with h
        · exact absurd h (Fin.castSucc_ne_last j)
        · rw [π'.2, neg_neg]⟩
    | Sum.inr π'' =>
      ⟨(permRemoveMaxEquiv k).symm (Fin.last k, π''.1), by
        rw [sign_permRemoveMaxEquiv_symm]; split_ifs with h
        · exact π''.2
        · exact absurd rfl h⟩
  left_inv := by
    rintro ⟨π, hπ⟩; apply Subtype.ext; dsimp only
    by_cases hi : (permRemoveMaxEquiv k π).1 = Fin.last k
    · rw [dite_eq_left hi]
      change (permRemoveMaxEquiv k).symm (Fin.last k, (permRemoveMaxEquiv k π).2) = π
      rw [← hi]; exact (permRemoveMaxEquiv k).symm_apply_apply π
    · rw [dite_eq_right hi]
      change (permRemoveMaxEquiv k).symm
        (((permRemoveMaxEquiv k π).1.castPred hi).castSucc, (permRemoveMaxEquiv k π).2) = π
      rw [Fin.castSucc_castPred]; exact (permRemoveMaxEquiv k).symm_apply_apply π
  right_inv := by
    rintro (⟨j, ⟨π', hπ'⟩⟩ | ⟨π'', hπ''⟩)
    · dsimp only
      have hf : ((permRemoveMaxEquiv k) ((permRemoveMaxEquiv k).symm (j.castSucc, π'))).1 =
          j.castSucc := by rw [(permRemoveMaxEquiv k).apply_symm_apply]
      have hne : ((permRemoveMaxEquiv k) ((permRemoveMaxEquiv k).symm (j.castSucc, π'))).1 ≠
          Fin.last k := by rw [hf]; exact Fin.castSucc_ne_last j
      rw [dite_eq_right (fun h ↦ absurd h hne)]
      apply congrArg Sum.inl; apply Prod.ext
      · apply Fin.castSucc_injective; rw [Fin.castSucc_castPred, hf]
      · apply Subtype.ext; dsimp only; rw [(permRemoveMaxEquiv k).apply_symm_apply]
    · dsimp only
      have hf : ((permRemoveMaxEquiv k) ((permRemoveMaxEquiv k).symm (Fin.last k, π''))).1 =
          Fin.last k := by rw [(permRemoveMaxEquiv k).apply_symm_apply]
      rw [dite_eq_left hf]
      apply congrArg Sum.inr; apply Subtype.ext; dsimp only
      rw [(permRemoveMaxEquiv k).apply_symm_apply]

/-- Bijection between signed PAPs of length $n$ and signed pairs in
$\mathfrak{S}_{\lceil n/2 \rceil} \times \mathfrak{S}_{\lfloor n/2 \rfloor}$. -/
def papParityEquiv (n : ℕ) (s : ℤˣ) :
    {σ : papFinset n // Equiv.Perm.sign σ.1 = s} ≃
      {p : Equiv.Perm (Fin ((n + 1) / 2)) × Equiv.Perm (Fin (n / 2)) //
        Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 = s} :=
  (papSplitEquiv n).subtypeEquiv fun σ ↦ by
    have h := sign_of_isPap (mem_papFinset_iff.mp σ.2)
    change Equiv.Perm.sign σ.1 = s ↔
      Equiv.Perm.sign (papSplitEquiv n σ).1 * Equiv.Perm.sign (papSplitEquiv n σ).2 = s
    rw [papSplitEquiv_apply, h]

private lemma sign_permCongr_fin {a b : ℕ} (h : a = b) (π : Equiv.Perm (Fin a)) :
    Equiv.Perm.sign ((Equiv.permCongr (finCongr h)) π) = Equiv.Perm.sign π :=
  Equiv.Perm.sign_permCongr (finCongr h) π

private def papParityPermCongr {a₁ a₂ b₁ b₂ : ℕ} (h₁ : a₁ = a₂) (h₂ : b₁ = b₂) (s : ℤˣ) :
    {p : Equiv.Perm (Fin a₁) × Equiv.Perm (Fin b₁) //
        Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 = s} ≃
      {q : Equiv.Perm (Fin a₂) × Equiv.Perm (Fin b₂) //
        Equiv.Perm.sign q.1 * Equiv.Perm.sign q.2 = s} :=
  (Equiv.prodCongr (Equiv.permCongr (finCongr h₁))
    (Equiv.permCongr (finCongr h₂))).subtypeEquiv fun p ↦ by
    change Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 = s ↔
      Equiv.Perm.sign ((Equiv.permCongr (finCongr h₁)) p.1) *
        Equiv.Perm.sign ((Equiv.permCongr (finCongr h₂)) p.2) = s
    rw [sign_permCongr_fin, sign_permCongr_fin]

private def permProdSignRemoveFstEquiv (k b : ℕ) (s : ℤˣ) :
    {p : Equiv.Perm (Fin (k + 1)) × Equiv.Perm (Fin b) //
        Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 = s} ≃
      (Fin k × {q : Equiv.Perm (Fin k) × Equiv.Perm (Fin b) //
          Equiv.Perm.sign q.1 * Equiv.Perm.sign q.2 = -s}) ⊕
        {q : Equiv.Perm (Fin k) × Equiv.Perm (Fin b) //
          Equiv.Perm.sign q.1 * Equiv.Perm.sign q.2 = s} where
  toFun p :=
    let i := (permRemoveMaxEquiv k p.1.1).1
    let π₁' := (permRemoveMaxEquiv k p.1.1).2
    if hi : i = Fin.last k then
      Sum.inr ⟨(π₁', p.1.2), by
        change Equiv.Perm.sign π₁' * Equiv.Perm.sign p.1.2 = s
        rw [sign_permRemoveMaxEquiv_snd_of_fst_eq k p.1.1 hi]; exact p.2⟩
    else
      Sum.inl (i.castPred hi, ⟨(π₁', p.1.2), by
        change Equiv.Perm.sign π₁' * Equiv.Perm.sign p.1.2 = -s
        rw [sign_permRemoveMaxEquiv_snd_of_fst_ne k p.1.1 hi, neg_mul, p.2]⟩)
  invFun
    | Sum.inl (j, q) =>
      ⟨((permRemoveMaxEquiv k).symm (j.castSucc, q.1.1), q.1.2), by
        change Equiv.Perm.sign ((permRemoveMaxEquiv k).symm (j.castSucc, q.1.1)) *
          Equiv.Perm.sign q.1.2 = s
        rw [sign_permRemoveMaxEquiv_symm]; split_ifs with h
        · exact absurd h (Fin.castSucc_ne_last j)
        · rw [neg_mul, q.2, neg_neg]⟩
    | Sum.inr q =>
      ⟨((permRemoveMaxEquiv k).symm (Fin.last k, q.1.1), q.1.2), by
        change Equiv.Perm.sign ((permRemoveMaxEquiv k).symm (Fin.last k, q.1.1)) *
          Equiv.Perm.sign q.1.2 = s
        rw [sign_permRemoveMaxEquiv_symm]; split_ifs with h
        · exact q.2
        · exact absurd rfl h⟩
  left_inv := by
    rintro ⟨⟨π₁, π₂⟩, h⟩; apply Subtype.ext; dsimp only
    by_cases hi : (permRemoveMaxEquiv k π₁).1 = Fin.last k
    · rw [dite_eq_left hi]
      refine Prod.ext ?_ rfl
      change (permRemoveMaxEquiv k).symm (Fin.last k, (permRemoveMaxEquiv k π₁).2) = π₁
      rw [← hi]; exact (permRemoveMaxEquiv k).symm_apply_apply π₁
    · rw [dite_eq_right hi]
      refine Prod.ext ?_ rfl
      change (permRemoveMaxEquiv k).symm
        (((permRemoveMaxEquiv k π₁).1.castPred hi).castSucc, (permRemoveMaxEquiv k π₁).2) = π₁
      rw [Fin.castSucc_castPred]; exact (permRemoveMaxEquiv k).symm_apply_apply π₁
  right_inv := by
    rintro (⟨j, ⟨⟨π₁', π₂⟩, h⟩⟩ | ⟨⟨π₁'', π₂⟩, h⟩)
    · dsimp only
      have hf : ((permRemoveMaxEquiv k) ((permRemoveMaxEquiv k).symm (j.castSucc, π₁'))).1 =
          j.castSucc := by rw [(permRemoveMaxEquiv k).apply_symm_apply]
      have hne : ((permRemoveMaxEquiv k) ((permRemoveMaxEquiv k).symm (j.castSucc, π₁'))).1 ≠
          Fin.last k := by rw [hf]; exact Fin.castSucc_ne_last j
      rw [dite_eq_right (fun h ↦ absurd h hne)]
      apply congrArg Sum.inl; apply Prod.ext
      · apply Fin.castSucc_injective; rw [Fin.castSucc_castPred, hf]
      · apply Subtype.ext; apply Prod.ext
        · dsimp only; rw [(permRemoveMaxEquiv k).apply_symm_apply]
        · rfl
    · dsimp only
      have hf : ((permRemoveMaxEquiv k) ((permRemoveMaxEquiv k).symm (Fin.last k, π₁''))).1 =
          Fin.last k := by rw [(permRemoveMaxEquiv k).apply_symm_apply]
      rw [dite_eq_left hf]
      apply congrArg Sum.inr; apply Subtype.ext; apply Prod.ext
      · dsimp only; rw [(permRemoveMaxEquiv k).apply_symm_apply]
      · rfl

private def permProdSignRemoveSndEquiv (a k : ℕ) (s : ℤˣ) :
    {p : Equiv.Perm (Fin a) × Equiv.Perm (Fin (k + 1)) //
        Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 = s} ≃
      (Fin k × {q : Equiv.Perm (Fin a) × Equiv.Perm (Fin k) //
          Equiv.Perm.sign q.1 * Equiv.Perm.sign q.2 = -s}) ⊕
        {q : Equiv.Perm (Fin a) × Equiv.Perm (Fin k) //
          Equiv.Perm.sign q.1 * Equiv.Perm.sign q.2 = s} where
  toFun p :=
    let i := (permRemoveMaxEquiv k p.1.2).1
    let π₂' := (permRemoveMaxEquiv k p.1.2).2
    if hi : i = Fin.last k then
      Sum.inr ⟨(p.1.1, π₂'), by
        change Equiv.Perm.sign p.1.1 * Equiv.Perm.sign π₂' = s
        rw [sign_permRemoveMaxEquiv_snd_of_fst_eq k p.1.2 hi]; exact p.2⟩
    else
      Sum.inl (i.castPred hi, ⟨(p.1.1, π₂'), by
        change Equiv.Perm.sign p.1.1 * Equiv.Perm.sign π₂' = -s
        rw [sign_permRemoveMaxEquiv_snd_of_fst_ne k p.1.2 hi, mul_neg, p.2]⟩)
  invFun
    | Sum.inl (j, q) =>
      ⟨(q.1.1, (permRemoveMaxEquiv k).symm (j.castSucc, q.1.2)), by
        change Equiv.Perm.sign q.1.1 *
          Equiv.Perm.sign ((permRemoveMaxEquiv k).symm (j.castSucc, q.1.2)) = s
        rw [sign_permRemoveMaxEquiv_symm]; split_ifs with h
        · exact absurd h (Fin.castSucc_ne_last j)
        · rw [mul_neg, q.2, neg_neg]⟩
    | Sum.inr q =>
      ⟨(q.1.1, (permRemoveMaxEquiv k).symm (Fin.last k, q.1.2)), by
        change Equiv.Perm.sign q.1.1 *
          Equiv.Perm.sign ((permRemoveMaxEquiv k).symm (Fin.last k, q.1.2)) = s
        rw [sign_permRemoveMaxEquiv_symm]; split_ifs with h
        · exact q.2
        · exact absurd rfl h⟩
  left_inv := by
    rintro ⟨⟨π₁, π₂⟩, h⟩; apply Subtype.ext; dsimp only
    by_cases hi : (permRemoveMaxEquiv k π₂).1 = Fin.last k
    · rw [dite_eq_left hi]
      refine Prod.ext rfl ?_
      change (permRemoveMaxEquiv k).symm (Fin.last k, (permRemoveMaxEquiv k π₂).2) = π₂
      rw [← hi]; exact (permRemoveMaxEquiv k).symm_apply_apply π₂
    · rw [dite_eq_right hi]
      refine Prod.ext rfl ?_
      change (permRemoveMaxEquiv k).symm
        (((permRemoveMaxEquiv k π₂).1.castPred hi).castSucc, (permRemoveMaxEquiv k π₂).2) = π₂
      rw [Fin.castSucc_castPred]; exact (permRemoveMaxEquiv k).symm_apply_apply π₂
  right_inv := by
    rintro (⟨j, ⟨⟨π₁, π₂'⟩, h⟩⟩ | ⟨⟨π₁, π₂''⟩, h⟩)
    · dsimp only
      have hf : ((permRemoveMaxEquiv k) ((permRemoveMaxEquiv k).symm (j.castSucc, π₂'))).1 =
          j.castSucc := by rw [(permRemoveMaxEquiv k).apply_symm_apply]
      have hne : ((permRemoveMaxEquiv k) ((permRemoveMaxEquiv k).symm (j.castSucc, π₂'))).1 ≠
          Fin.last k := by rw [hf]; exact Fin.castSucc_ne_last j
      rw [dite_eq_right (fun h ↦ absurd h hne)]
      apply congrArg Sum.inl; apply Prod.ext
      · apply Fin.castSucc_injective; rw [Fin.castSucc_castPred, hf]
      · apply Subtype.ext; apply Prod.ext
        · rfl
        · dsimp only; rw [(permRemoveMaxEquiv k).apply_symm_apply]
    · dsimp only
      have hf : ((permRemoveMaxEquiv k) ((permRemoveMaxEquiv k).symm (Fin.last k, π₂''))).1 =
          Fin.last k := by rw [(permRemoveMaxEquiv k).apply_symm_apply]
      rw [dite_eq_left hf]
      apply congrArg Sum.inr; apply Subtype.ext; apply Prod.ext
      · rfl
      · dsimp only; rw [(permRemoveMaxEquiv k).apply_symm_apply]

/-- Bijection $\Omega_{n+1}^s$ splitting PAPs of length $n + 1$ and sign $s \in \{1, -1\}$ into
$\lfloor n/2 \rfloor$ copies of PAPs of length $n$ and sign $-s$ together with one copy of PAPs of
length $n$ and sign $s$. -/
def papRemoveMaxSignEquiv (n : ℕ) (s : ℤˣ) :
    {σ : papFinset (n + 1) // Equiv.Perm.sign σ.1 = s} ≃
      (Fin (n / 2) × {τ : papFinset n // Equiv.Perm.sign τ.1 = -s}) ⊕
        {τ : papFinset n // Equiv.Perm.sign τ.1 = s} :=
  match n with
  | 0 =>
    { toFun σ := Sum.inr ⟨(papSplitEquiv 0).symm (1, 1), by
        have h1 : (σ.1 : Equiv.Perm (Fin 1)) = 1 :=
          Equiv.ext fun x ↦ Fin.eq_zero (σ.1.1 x) |>.trans (Fin.eq_zero x).symm
        have h0 : (((papSplitEquiv 0).symm (1, 1) : papFinset 0) : Equiv.Perm (Fin 0)) = 1 :=
          Equiv.ext fun x ↦ x.elim0
        have hσ := σ.2; rw [h1, map_one] at hσ; rw [h0, map_one, ← hσ]⟩
      invFun
        | Sum.inl ⟨j, _⟩ => j.elim0
        | Sum.inr τ => ⟨(papSplitEquiv 1).symm (1, 1), by
            have h0 : (τ.1 : Equiv.Perm (Fin 0)) = 1 := Equiv.ext fun x ↦ x.elim0
            have h1 : (((papSplitEquiv 1).symm (1, 1) : papFinset 1) : Equiv.Perm (Fin 1)) = 1 :=
              Equiv.ext fun x ↦ (Fin.eq_zero _).trans (Fin.eq_zero x).symm
            have hτ := τ.2; rw [h0, map_one] at hτ; rw [h1, map_one, ← hτ]⟩
      left_inv σ := Subtype.ext <| Subtype.ext <| Equiv.ext fun x ↦
        (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      right_inv
        | Sum.inl ⟨j, _⟩ => j.elim0
        | Sum.inr τ => congrArg Sum.inr <| Subtype.ext <| Subtype.ext <| Equiv.ext fun x ↦
            x.elim0 }
  | m + 1 =>
    if h : Even (m + 2) then
      have hm : (m + 2) / 2 = (m + 1) / 2 + 1 := by obtain ⟨k, hk⟩ := h; omega
      have h1eq : (m + 2 + 1) / 2 = (m + 1 + 1) / 2 := by obtain ⟨k, hk⟩ := h; omega
      (papParityEquiv (m + 2) s).trans <|
        (papParityPermCongr h1eq hm s).trans <|
          (permProdSignRemoveSndEquiv ((m + 1 + 1) / 2) ((m + 1) / 2) s).trans <|
            Equiv.sumCongr
              (Equiv.prodCongr (finCongr (by omega)) (papParityEquiv (m + 1) (-s)).symm)
              (papParityEquiv (m + 1) s).symm
    else
      have hm : (m + 2 + 1) / 2 = (m + 1 + 1) / 2 + 1 := by
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp h; omega
      have h2eq : (m + 2) / 2 = (m + 1) / 2 := by
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp h; omega
      (papParityEquiv (m + 2) s).trans <|
        (papParityPermCongr hm h2eq s).trans <|
          (permProdSignRemoveFstEquiv ((m + 1 + 1) / 2) ((m + 1) / 2) s).trans <|
            Equiv.sumCongr
              (Equiv.prodCongr (finCongr (by omega)) (papParityEquiv (m + 1) (-s)).symm)
              (papParityEquiv (m + 1) s).symm

/-- Bijection $\Omega_{n+1}^e$ decomposing even PAPs of length $n + 1$ by removing the maximum
entry. -/
def papRemoveMaxEvenEquiv (n : ℕ) :
    {σ : papFinset (n + 1) // Equiv.Perm.sign σ.1 = 1} ≃
      (Fin (n / 2) × {τ : papFinset n // Equiv.Perm.sign τ.1 = -1}) ⊕
        {τ : papFinset n // Equiv.Perm.sign τ.1 = 1} :=
  papRemoveMaxSignEquiv n 1

/-- Bijection $\Omega_{n+1}^o$ decomposing odd PAPs of length $n + 1$ by removing the maximum
entry. -/
def papRemoveMaxOddEquiv (n : ℕ) :
    {σ : papFinset (n + 1) // Equiv.Perm.sign σ.1 = -1} ≃
      (Fin (n / 2) × {τ : papFinset n // Equiv.Perm.sign τ.1 = 1}) ⊕
        {τ : papFinset n // Equiv.Perm.sign τ.1 = -1} :=
  (papRemoveMaxSignEquiv n (-1)).trans <|
    Equiv.sumCongr
      (Equiv.prodCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun _ ↦ by rw [neg_neg]))
      (Equiv.refl _)

private lemma card_sign_pap_subtype (m : ℕ) (s : ℤˣ) :
    Fintype.card {σ : papFinset m // Equiv.Perm.sign σ.1 = s} =
      ((papFinset m).filter fun σ ↦ Equiv.Perm.sign σ = s).card := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun ⟨⟨σ, hσ⟩, hs⟩ ↦ ⟨σ, Finset.mem_filter.mpr ⟨hσ, hs⟩⟩
      invFun := fun ⟨σ, h⟩ ↦ ⟨⟨σ, (Finset.mem_filter.mp h).1⟩, (Finset.mem_filter.mp h).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Recurrence $p_{n+1}^e = \lfloor n/2 \rfloor p_n^o + p_n^e$ for the number of even PAPs. -/
theorem evenPapCount_succ (n : ℕ) :
    evenPapCount (n + 1) = (n / 2) * oddPapCount n + evenPapCount n := by
  have hcard := Fintype.card_congr (papRemoveMaxEvenEquiv n)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    card_sign_pap_subtype] at hcard
  simpa only [evenPapCount_def, oddPapCount_def, evenPapFinset_def, oddPapFinset_def] using hcard

/-- Recurrence $p_{n+1}^o = \lfloor n/2 \rfloor p_n^e + p_n^o$ for the number of odd PAPs. -/
theorem oddPapCount_succ (n : ℕ) :
    oddPapCount (n + 1) = (n / 2) * evenPapCount n + oddPapCount n := by
  have hcard := Fintype.card_congr (papRemoveMaxOddEquiv n)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    card_sign_pap_subtype] at hcard
  simpa only [evenPapCount_def, oddPapCount_def, evenPapFinset_def, oddPapFinset_def] using hcard

/-- Subtracted-index recurrence $p_n^e = \lfloor (n - 1)/2 \rfloor p_{n-1}^o + p_{n-1}^e$ for
$n \ge 1$. -/
theorem evenPapCount_rec {n : ℕ} (hn : 1 ≤ n) :
    evenPapCount n = ((n - 1) / 2) * oddPapCount (n - 1) + evenPapCount (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using evenPapCount_succ m

/-- Subtracted-index recurrence $p_n^o = \lfloor (n - 1)/2 \rfloor p_{n-1}^e + p_{n-1}^o$ for
$n \ge 1$. -/
theorem oddPapCount_rec {n : ℕ} (hn : 1 ≤ n) :
    oddPapCount n = ((n - 1) / 2) * evenPapCount (n - 1) + oddPapCount (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using oddPapCount_succ m

@[simp, grind =] theorem evenPapCount_three : evenPapCount 3 = 1 := by
  rw [evenPapCount_succ, evenPapCount_two, oddPapCount_two]
@[simp, grind =] theorem oddPapCount_three : oddPapCount 3 = 1 := by
  rw [oddPapCount_succ, evenPapCount_two, oddPapCount_two]
@[simp, grind =] theorem evenPapCount_four : evenPapCount 4 = 2 := by
  rw [evenPapCount_succ, evenPapCount_three, oddPapCount_three]
@[simp, grind =] theorem oddPapCount_four : oddPapCount 4 = 2 := by
  rw [oddPapCount_succ, evenPapCount_three, oddPapCount_three]
@[simp, grind =] theorem evenPapCount_five : evenPapCount 5 = 6 := by
  rw [evenPapCount_succ, evenPapCount_four, oddPapCount_four]
@[simp, grind =] theorem oddPapCount_five : oddPapCount 5 = 6 := by
  rw [oddPapCount_succ, evenPapCount_four, oddPapCount_four]
@[simp, grind =] theorem evenPapCount_six : evenPapCount 6 = 18 := by
  rw [evenPapCount_succ, evenPapCount_five, oddPapCount_five]
@[simp, grind =] theorem oddPapCount_six : oddPapCount 6 = 18 := by
  rw [oddPapCount_succ, evenPapCount_five, oddPapCount_five]
@[simp, grind =] theorem evenPapCount_seven : evenPapCount 7 = 72 := by
  rw [evenPapCount_succ, evenPapCount_six, oddPapCount_six]
@[simp, grind =] theorem oddPapCount_seven : oddPapCount 7 = 72 := by
  rw [oddPapCount_succ, evenPapCount_six, oddPapCount_six]
@[simp, grind =] theorem evenPapCount_eight : evenPapCount 8 = 288 := by
  rw [evenPapCount_succ, evenPapCount_seven, oddPapCount_seven]
@[simp, grind =] theorem oddPapCount_eight : oddPapCount 8 = 288 := by
  rw [oddPapCount_succ, evenPapCount_seven, oddPapCount_seven]
@[simp, grind =] theorem evenPapCount_nine : evenPapCount 9 = 1440 := by
  rw [evenPapCount_succ, evenPapCount_eight, oddPapCount_eight]
@[simp, grind =] theorem oddPapCount_nine : oddPapCount 9 = 1440 := by
  rw [oddPapCount_succ, evenPapCount_eight, oddPapCount_eight]
@[simp, grind =] theorem evenPapCount_ten : evenPapCount 10 = 7200 := by
  rw [evenPapCount_succ, evenPapCount_nine, oddPapCount_nine]
@[simp, grind =] theorem oddPapCount_ten : oddPapCount 10 = 7200 := by
  rw [oddPapCount_succ, evenPapCount_nine, oddPapCount_nine]

/-- The index of the last odd $1$-based entry in `Fin n` for $n \ge 3$. -/
def papLastOddIdx {n : ℕ} (hn : 3 ≤ n) : Fin n :=
  ⟨2 * ((n - 1) / 2), by omega⟩

private lemma papLastOddIdx_mod_two {n : ℕ} (hn : 3 ≤ n) :
    (papLastOddIdx hn).val % 2 = 0 := by simp [papLastOddIdx]

private lemma papLastOddIdx_ne_zero {n : ℕ} (hn : 3 ≤ n) :
    papLastOddIdx hn ≠ ⟨0, by omega⟩ := fun h ↦ by
  have := congrArg Fin.val h; simp [papLastOddIdx] at this; omega

private lemma isPap_swap_first_lastOdd_mul {n : ℕ} (hn : 3 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hσ : IsPap σ) :
    IsPap (Equiv.swap ⟨0, by omega⟩ (papLastOddIdx hn) * σ) := by
  refine IsPap.mul ?_ hσ
  rw [isPap_iff_mod_two]; intro i
  rw [Equiv.swap_apply_def]; split_ifs with h0 hl
  · rw [h0]; exact papLastOddIdx_mod_two hn
  · rw [hl]; exact (papLastOddIdx_mod_two hn).symm
  · rfl

/-- Bijection $P_n^e \simeq P_n^o$ for $n \ge 3$ given by left-multiplying by the transposition
swapping the first and last odd $1$-based integers (`(1, n)` for odd $n$, `(1, n - 1)` for
even $n$). -/
def papParitySwapEquiv {n : ℕ} (hn : 3 ≤ n) :
    evenPapFinset n ≃ oddPapFinset n where
  toFun σ :=
    ⟨Equiv.swap (⟨0, by omega⟩ : Fin n) (papLastOddIdx hn) * σ.1, by
      have hσ := mem_evenPapFinset_iff.mp σ.2
      refine mem_oddPapFinset_iff.mpr ⟨isPap_swap_first_lastOdd_mul hn hσ.1, ?_⟩
      rw [map_mul, Equiv.Perm.sign_swap (papLastOddIdx_ne_zero hn).symm, hσ.2, mul_one]⟩
  invFun σ :=
    ⟨Equiv.swap (⟨0, by omega⟩ : Fin n) (papLastOddIdx hn) * σ.1, by
      have hσ := mem_oddPapFinset_iff.mp σ.2
      refine mem_evenPapFinset_iff.mpr ⟨isPap_swap_first_lastOdd_mul hn hσ.1, ?_⟩
      rw [map_mul, Equiv.Perm.sign_swap (papLastOddIdx_ne_zero hn).symm, hσ.2]; decide⟩
  left_inv σ := Subtype.ext <| by simp [← mul_assoc]
  right_inv σ := Subtype.ext <| by simp [← mul_assoc]

/-- Equidistribution of even and odd PAPs: $p_n^e = p_n^o$ for $n \ge 3$. -/
theorem evenPapCount_eq_oddPapCount {n : ℕ} (hn : 3 ≤ n) :
    evenPapCount n = oddPapCount n := by
  have hcard := Fintype.card_congr (papParitySwapEquiv hn)
  simp only [Fintype.card_coe, ← evenPapCount_def, ← oddPapCount_def] at hcard
  exact hcard

/-- Exact closed values $2 p_n^e = p_n$ for $n \ge 3$. -/
theorem two_mul_evenPapCount {n : ℕ} (hn : 3 ≤ n) : 2 * evenPapCount n = papCount n := by
  rw [papCount_eq_evenPapCount_add_oddPapCount, evenPapCount_eq_oddPapCount hn, two_mul]

/-- Exact closed values $2 p_n^o = p_n$ for $n \ge 3$. -/
theorem two_mul_oddPapCount {n : ℕ} (hn : 3 ≤ n) : 2 * oddPapCount n = papCount n := by
  rw [← evenPapCount_eq_oddPapCount hn]; exact two_mul_evenPapCount hn

/-! ### 4. Exponential generating functions for $p_n$, $p_n^e$, and $p_n^o$
(Theorem 2.2, Table 1, and Corollary 2.5) -/

private lemma centralBinom_inv_cast (m : ℕ) :
    ((m ! : ℝ) * (m ! : ℝ)) / ((2 * m)! : ℝ) = ((Nat.centralBinom m : ℝ))⁻¹ := by
  have hcb : (m ! : ℕ) ^ 2 * Nat.centralBinom m = (2 * m)! := by
    rw [sq, Nat.centralBinom_eq_two_mul_choose, mul_comm (m ! * m !), ← mul_assoc]
    have hmul := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    have hsub : 2 * m - m = m := by omega
    rwa [hsub] at hmul
  have hne : ((2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcne : (Nat.centralBinom m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero m)
  field_simp [hne, hcne]
  exact_mod_cast hcb

private lemma four_pow_div_centralBinom_le_two_mul_add_one (m : ℕ) :
    (4 : ℝ) ^ m / (Nat.centralBinom m : ℝ) ≤ 2 * (m : ℝ) + 1 := by
  have hcb : 0 < (Nat.centralBinom m : ℝ) := by exact_mod_cast Nat.centralBinom_pos m
  rw [div_le_iff₀ hcb]
  have hnat : 4 ^ m ≤ (2 * m + 1) * Nat.centralBinom m := by
    have hsum : 4 ^ m = ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k := by
      have hch := (Nat.sum_range_choose (2 * m)).symm
      rw [show (2 : ℕ) ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num] at hch
      exact hch
    calc 4 ^ m = ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k := hsum
      _ ≤ ∑ _k ∈ Finset.range (2 * m + 1), Nat.centralBinom m :=
        Finset.sum_le_sum fun k _ ↦ Nat.choose_le_centralBinom k m
      _ = (2 * m + 1) * Nat.centralBinom m := by simp
  exact_mod_cast hnat

private noncomputable def auxSeriesCoeff (m : ℕ) : ℝ :=
  (4 : ℝ) ^ m / ((2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ))

private lemma auxSeriesCoeff_zero : auxSeriesCoeff 0 = 1 := by
  simp [auxSeriesCoeff, Nat.centralBinom_zero]

private lemma auxSeriesCoeff_le_one (m : ℕ) : auxSeriesCoeff m ≤ 1 := by
  have hcb : 0 < (Nat.centralBinom m : ℝ) := by exact_mod_cast Nat.centralBinom_pos m
  rw [auxSeriesCoeff, div_le_one (by positivity)]
  have hnat := four_pow_div_centralBinom_le_two_mul_add_one m
  rw [div_le_iff₀ hcb] at hnat
  linarith

private lemma auxSeriesCoeff_nonneg (m : ℕ) : 0 ≤ auxSeriesCoeff m := by
  have hcb : 0 < (Nat.centralBinom m : ℝ) := by exact_mod_cast Nat.centralBinom_pos m
  rw [auxSeriesCoeff]; positivity

private lemma auxSeriesCoeff_rec (m : ℕ) :
    (2 * (m : ℝ) + 3) * auxSeriesCoeff (m + 1) = (2 * (m : ℝ) + 2) * auxSeriesCoeff m := by
  have hcb : ((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  simp only [auxSeriesCoeff, Nat.cast_add, Nat.cast_one]
  have hc0 : (Nat.centralBinom m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero m)
  have hc1 : (Nat.centralBinom (m + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero (m + 1))
  have hm1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hm2 : (2 * ((m : ℝ) + 1) + 1) ≠ 0 := by positivity
  have hm3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  rw [pow_succ _ m]
  field_simp [hc0, hc1, hm1, hm2, hm3]
  nlinarith [hcb]

private lemma summable_auxSeriesCoeff_deriv_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℕ ↦ (2 * (m : ℝ) + 1) * r ^ (2 * m) := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hgeo := summable_geometric_of_lt_one (sq_nonneg r) hr2
  have h1 : Summable fun m : ℕ ↦ (m : ℝ) * (r ^ 2) ^ m := by
    have hmem : r ^ 2 ∈ Metric.eball (0 : ℝ) 1 := by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball,
        dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
      exact hr2
    have hs := (Real.one_div_one_sub_sq_hasFPowerSeriesOnBall_zero.hasSum hmem).summable
    have hsm : Summable fun m : ℕ ↦ ((m : ℝ) + 1) * (r ^ 2) ^ m := by
      refine hs.congr fun m ↦ ?_
      simp [smul_eq_mul]; ring
    exact (hsm.sub hgeo).congr fun m ↦ by ring
  exact ((h1.mul_left 2).add hgeo).congr fun m ↦ by rw [← pow_mul]; ring

private lemma summable_auxSeries_eval {t : ℝ} (ht : |t| < 1) :
    Summable fun m : ℕ ↦ auxSeriesCoeff m * t ^ (2 * m + 1) := by
  refine .of_norm_bounded (g := fun m ↦ |t| ^ (2 * m + 1)) ?_ fun m ↦ ?_
  · have hgeo : Summable fun m : ℕ ↦ (|t| ^ 2) ^ m :=
      summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith [abs_nonneg t])
    exact (hgeo.mul_left |t|).congr fun m ↦ by rw [← pow_mul, ← pow_succ']
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (auxSeriesCoeff_nonneg m)]
    exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg t) _) (auxSeriesCoeff_le_one m)

private lemma summable_auxSeries_deriv_eval {t : ℝ} (ht : |t| < 1) :
    Summable fun m : ℕ ↦ (2 * (m : ℝ) + 1) * auxSeriesCoeff m * t ^ (2 * m) := by
  refine .of_norm_bounded (g := fun m ↦ (2 * (m : ℝ) + 1) * |t| ^ (2 * m))
    (summable_auxSeriesCoeff_deriv_bound (abs_nonneg t) ht) fun m ↦ ?_
  have hm0 : 0 ≤ 2 * (m : ℝ) + 1 := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hm0,
    abs_of_nonneg (auxSeriesCoeff_nonneg m), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (pow_nonneg (abs_nonneg t) (2 * m)) (auxSeriesCoeff_le_one m)) hm0

private lemma hasDerivAt_auxSeries (u : ℝ) (hu : |u| < 1) :
    HasDerivAt (fun t : ℝ ↦ ∑' m : ℕ, auxSeriesCoeff m * t ^ (2 * m + 1))
      (∑' m : ℕ, (2 * (m : ℝ) + 1) * auxSeriesCoeff m * u ^ (2 * m)) u := by
  obtain ⟨r, hur, hr1⟩ : ∃ r : ℝ, |u| < r ∧ r < 1 := ⟨(|u| + 1) / 2, by linarith, by linarith⟩
  have hpos_r : 0 < r := (abs_nonneg u).trans_lt hur
  let bound : ℕ → ℝ := fun m ↦ (2 * (m : ℝ) + 1) * r ^ (2 * m)
  have hbound : Summable bound := summable_auxSeriesCoeff_deriv_bound hpos_r.le hr1
  let g : ℕ → ℝ → ℝ := fun m t ↦ auxSeriesCoeff m * t ^ (2 * m + 1)
  let g' : ℕ → ℝ → ℝ := fun m t ↦ (2 * (m : ℝ) + 1) * auxSeriesCoeff m * t ^ (2 * m)
  have hg : ∀ (m : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) r → HasDerivAt (g m) (g' m y) y := by
    intro m y _
    have hpow := (hasDerivAt_pow (2 * m + 1) y).const_mul (auxSeriesCoeff m)
    convert hpow using 1
    simp only [g', Nat.add_sub_cancel]; push_cast; ring
  have hg' : ∀ (m : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) r → ‖g' m y‖ ≤ bound m := by
    intro m y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    have hm0 : 0 ≤ 2 * (m : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hm0,
      abs_of_nonneg (auxSeriesCoeff_nonneg m), mul_assoc]
    have hpow : |y| ^ (2 * m) ≤ r ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg y) hy.le (2 * m)
    have hcoeff : auxSeriesCoeff m * |y| ^ (2 * m) ≤ r ^ (2 * m) :=
      (mul_le_of_le_one_left (pow_nonneg (abs_nonneg y) _) (auxSeriesCoeff_le_one m)).trans hpow
    exact mul_le_mul_of_nonneg_left hcoeff hm0
  have hg0 : Summable fun m ↦ g m 0 := by
    simp only [g, zero_pow (Nat.succ_ne_zero _), mul_zero]
    exact summable_zero
  exact hasDerivAt_tsum_of_isPreconnected hbound Metric.isOpen_ball
    (convex_ball (0 : ℝ) r).isPreconnected hg hg' (Metric.mem_ball_self hpos_r) hg0
    (Metric.mem_ball.mpr (by simpa [dist_zero_right, Real.norm_eq_abs] using hur))

private lemma auxSeries_ode (u : ℝ) (hu : |u| < 1) :
    (1 - u ^ 2) * (∑' m : ℕ, (2 * (m : ℝ) + 1) * auxSeriesCoeff m * u ^ (2 * m)) =
      1 + u * (∑' m : ℕ, auxSeriesCoeff m * u ^ (2 * m + 1)) := by
  have hs := summable_auxSeries_eval hu
  have hsd := summable_auxSeries_deriv_eval hu
  have hshift : ∑' m : ℕ, (2 * (m : ℝ) + 1) * auxSeriesCoeff m * u ^ (2 * m) =
      1 + ∑' m : ℕ, (2 * (m : ℝ) + 3) * auxSeriesCoeff (m + 1) * u ^ (2 * m + 2) := by
    rw [hsd.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, auxSeriesCoeff_zero, pow_zero]
    congr 1
    refine tsum_congr fun m ↦ ?_
    push_cast
    ring_nf
  have hrhs : ∑' m : ℕ, (2 * (m : ℝ) + 3) * auxSeriesCoeff (m + 1) * u ^ (2 * m + 2) =
      u * (∑' m : ℕ, auxSeriesCoeff m * u ^ (2 * m + 1)) +
        u ^ 2 * (∑' m : ℕ, (2 * (m : ℝ) + 1) * auxSeriesCoeff m * u ^ (2 * m)) := by
    have hsplit : (fun m : ℕ ↦ (2 * (m : ℝ) + 3) * auxSeriesCoeff (m + 1) * u ^ (2 * m + 2)) =
        fun m ↦ u * (auxSeriesCoeff m * u ^ (2 * m + 1)) +
          u ^ 2 * ((2 * (m : ℝ) + 1) * auxSeriesCoeff m * u ^ (2 * m)) := by
      ext m
      have hrec := auxSeriesCoeff_rec m
      calc (2 * (m : ℝ) + 3) * auxSeriesCoeff (m + 1) * u ^ (2 * m + 2)
          = ((2 * (m : ℝ) + 2) * auxSeriesCoeff m) * u ^ (2 * m + 2) := by rw [hrec]
        _ = (1 + (2 * (m : ℝ) + 1)) * auxSeriesCoeff m * u ^ (2 * m + 2) := by ring
        _ = u * (auxSeriesCoeff m * u ^ (2 * m + 1)) +
            u ^ 2 * ((2 * (m : ℝ) + 1) * auxSeriesCoeff m * u ^ (2 * m)) := by
          rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]
          ring
    rw [hsplit, (hs.mul_left u).tsum_add (hsd.mul_left (u ^ 2)), tsum_mul_left, tsum_mul_left]
  linarith [hshift, hrhs]

private lemma hasSum_arcsin_over_sqrt_one_sub_sq {u : ℝ} (hu : |u| < 1) :
    HasSum (fun m : ℕ ↦ auxSeriesCoeff m * u ^ (2 * m + 1))
      (Real.arcsin u / Real.sqrt (1 - u ^ 2)) := by
  let S : ℝ → ℝ := fun t ↦ ∑' m : ℕ, auxSeriesCoeff m * t ^ (2 * m + 1)
  have hS0 : S 0 = 0 := by simp [S]
  let fPhi : ℝ → ℝ := fun t ↦ Real.sqrt (1 - t ^ 2) * S t - Real.arcsin t
  have hPhi0 : fPhi 0 = 0 := by simp [fPhi, hS0, Real.arcsin_zero]
  have hdiff : ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivWithinAt fPhi 0 (Metric.ball (0 : ℝ) 1) t := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have ht1 : t ≠ -1 := by linarith [abs_lt.mp ht]
    have ht2 : t ≠ 1 := by linarith [abs_lt.mp ht]
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
    have hsq : HasDerivAt (fun z : ℝ ↦ Real.sqrt (1 - z ^ 2)) (-t / Real.sqrt (1 - t ^ 2)) t := by
      have hinner : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (-2 * t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; ring
      convert hinner.sqrt hpos.ne' using 1
      have hsne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hsne]
    have hS := hasDerivAt_auxSeries t ht
    have hA := Real.hasDerivAt_arcsin ht1 ht2
    have hprod := (hsq.mul hS).sub hA
    have hval : (-t / Real.sqrt (1 - t ^ 2)) * S t +
        Real.sqrt (1 - t ^ 2) *
          (∑' m : ℕ, (2 * (m : ℝ) + 1) * auxSeriesCoeff m * t ^ (2 * m)) -
        1 / Real.sqrt (1 - t ^ 2) = 0 := by
      have hode := auxSeries_ode t ht
      have hsq_sq : Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1 - t ^ 2 :=
        Real.mul_self_sqrt hpos.le
      have hsne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      calc (-t / Real.sqrt (1 - t ^ 2)) * S t +
            Real.sqrt (1 - t ^ 2) *
              (∑' m : ℕ, (2 * (m : ℝ) + 1) * auxSeriesCoeff m * t ^ (2 * m)) -
            1 / Real.sqrt (1 - t ^ 2)
          = ((Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) *
              (∑' m : ℕ, (2 * (m : ℝ) + 1) * auxSeriesCoeff m * t ^ (2 * m)) -
              (1 + t * S t)) / Real.sqrt (1 - t ^ 2) := by
            field_simp [hsne]; ring
        _ = 0 := by rw [hsq_sq, hode, sub_self, zero_div]
    rw [← hval]
    exact hprod.hasDerivWithinAt
  have hnorm : ‖fPhi u - fPhi 0‖ ≤ 0 * ‖u - 0‖ :=
    (convex_ball (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hdiff (fun _ _ ↦ by simp) (Metric.mem_ball_self zero_lt_one)
      (Metric.mem_ball.mpr (by simpa [dist_zero_right, Real.norm_eq_abs] using hu))
  have hconst : fPhi u = 0 := by
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hPhi0] at hnorm
    exact hnorm
  change Real.sqrt (1 - u ^ 2) * S u - Real.arcsin u = 0 at hconst
  rw [sub_eq_zero] at hconst
  have hpos : 0 < 1 - u ^ 2 := by nlinarith [abs_lt.mp hu]
  have hsne : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hSu : S u = Real.arcsin u / Real.sqrt (1 - u ^ 2) := by
    rw [eq_div_iff hsne, mul_comm]; exact hconst
  simpa [S, hSu] using (summable_auxSeries_eval hu).hasSum

private lemma papCount_even_term_eq (x : ℝ) (m : ℕ) :
    (papCount (2 * m) : ℝ) * x ^ (2 * m) / ((2 * m)! : ℝ) =
      (2 * (m : ℝ) + 1) * auxSeriesCoeff m * (x / 2) ^ (2 * m) := by
  rw [papCount_even_eq_sq_factorial, sq, Nat.cast_mul, div_pow]
  simp only [auxSeriesCoeff]
  have h2pow : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hcb0 : (Nat.centralBinom m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero m)
  have hcb_mul : (Nat.centralBinom m : ℝ) * ((m ! : ℝ) * (m ! : ℝ)) = ((2 * m)! : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rw [← Nat.centralBinom_eq_two_mul_choose, show 2 * m - m = m by omega, mul_assoc] at this
    exact_mod_cast this
  rw [h2pow, ← hcb_mul]
  field_simp [h2m1, hcb0]

private lemma sqrt_one_sub_half_sq {x : ℝ} (hx : |x| < 2) :
    Real.sqrt (1 - (x / 2) ^ 2) = Real.sqrt (4 - x ^ 2) / 2 := by
  have hpos4 : 0 < 4 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  have h1 : 1 - (x / 2) ^ 2 = (4 - x ^ 2) / 4 := by ring
  rw [h1, Real.sqrt_div hpos4.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

private lemma four_sub_sq_rpow_three_halves {x : ℝ} (hx : |x| < 2) :
    (4 - x ^ 2) ^ (3 / 2 : ℝ) = (4 - x ^ 2) * Real.sqrt (4 - x ^ 2) := by
  have hpos4 : 0 < 4 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos4, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- Closed form of the even-index subseries $P_0(x) = \sum_{m \ge 0} p_{2m} \frac{x^{2m}}{(2m)!}$
for $|x| < 2$. -/
theorem hasSum_papCount_even {x : ℝ} (hx : |x| < 2) :
    HasSum (fun m : ℕ ↦ (papCount (2 * m) : ℝ) * x ^ (2 * m) / ((2 * m)! : ℝ))
      (4 / (4 - x ^ 2) + 4 * x * Real.arcsin (x / 2) / (4 - x ^ 2) ^ (3 / 2 : ℝ)) := by
  have hu : |x / 2| < 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hpos4 : 0 < 4 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  have hpos1 : 0 < 1 - (x / 2) ^ 2 := by nlinarith [abs_lt.mp hu]
  have hsum_d : HasSum (fun m : ℕ ↦ (2 * (m : ℝ) + 1) * auxSeriesCoeff m * (x / 2) ^ (2 * m))
      (∑' m : ℕ, (2 * (m : ℝ) + 1) * auxSeriesCoeff m * (x / 2) ^ (2 * m)) :=
    (summable_auxSeries_deriv_eval hu).hasSum
  have hode := auxSeries_ode (x / 2) hu
  have hS := (hasSum_arcsin_over_sqrt_one_sub_sq hu).tsum_eq
  rw [hS] at hode
  have htsum_eq :
      ∑' m : ℕ, (2 * (m : ℝ) + 1) * auxSeriesCoeff m * (x / 2) ^ (2 * m) =
        4 / (4 - x ^ 2) + 4 * x * Real.arcsin (x / 2) / (4 - x ^ 2) ^ (3 / 2 : ℝ) := by
    have hne1 : 1 - (x / 2) ^ 2 ≠ 0 := hpos1.ne'
    have hne4 : 4 - x ^ 2 ≠ 0 := hpos4.ne'
    have hsr : Real.sqrt (4 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos4).ne'
    have hode' : (1 - (x / 2) ^ 2) *
        (∑' m : ℕ, (2 * (m : ℝ) + 1) * auxSeriesCoeff m * (x / 2) ^ (2 * m)) =
        1 + (x / 2) * (Real.arcsin (x / 2) / (Real.sqrt (4 - x ^ 2) / 2)) := by
      rwa [sqrt_one_sub_half_sq hx] at hode
    rw [four_sub_sq_rpow_three_halves hx]
    field_simp [hne1, hne4, hsr] at hode' ⊢
    linarith [hode']
  rw [htsum_eq] at hsum_d
  have heq : (fun m : ℕ ↦ (2 * (m : ℝ) + 1) * auxSeriesCoeff m * (x / 2) ^ (2 * m)) =
      (fun m : ℕ ↦ (papCount (2 * m) : ℝ) * x ^ (2 * m) / ((2 * m)! : ℝ)) :=
    funext fun m ↦ (papCount_even_term_eq x m).symm
  rwa [heq] at hsum_d

/-- Closed form of the odd-index subseries $P_1(x) = \sum_{m \ge 0} p_{2m+1}
\frac{x^{2m+1}}{(2m+1)!}$ for $|x| < 2$:
$P_1(x) = \frac{2x}{4 - x^2} + \frac{8\arcsin(x/2)}{(4 - x^2)^{3/2}}$
(which equals $\frac{8}{4x - x^3} + \frac{8x\arcsin(x/2)}{x(4 - x^2)^{3/2}} - \frac{2}{x}$ for
$x \ne 0$). -/
theorem hasSum_papCount_odd {x : ℝ} (hx : |x| < 2) :
    HasSum (fun m : ℕ ↦ (papCount (2 * m + 1) : ℝ) * x ^ (2 * m + 1) / ((2 * m + 1)! : ℝ))
      (2 * x / (4 - x ^ 2) + 8 * Real.arcsin (x / 2) / (4 - x ^ 2) ^ (3 / 2 : ℝ)) := by
  have hu : |x / 2| < 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hpos4 : 0 < 4 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  have hS := hasSum_arcsin_over_sqrt_one_sub_sq hu
  have heq : (fun m : ℕ ↦ (papCount (2 * m) : ℝ) * x ^ (2 * m) / ((2 * m)! : ℝ)) =
      (fun m : ℕ ↦ (2 * (m : ℝ) + 1) * auxSeriesCoeff m * (x / 2) ^ (2 * m)) :=
    funext fun m ↦ papCount_even_term_eq x m
  have hD : HasSum (fun m : ℕ ↦ (2 * (m : ℝ) + 1) * auxSeriesCoeff m * (x / 2) ^ (2 * m))
      (4 / (4 - x ^ 2) + 4 * x * Real.arcsin (x / 2) / (4 - x ^ 2) ^ (3 / 2 : ℝ)) := by
    rw [← heq]; exact hasSum_papCount_even hx
  have hsum_add := hS.add (hD.mul_left (x / 2))
  have hrhs : Real.arcsin (x / 2) / Real.sqrt (1 - (x / 2) ^ 2) +
      (x / 2) * (4 / (4 - x ^ 2) + 4 * x * Real.arcsin (x / 2) / (4 - x ^ 2) ^ (3 / 2 : ℝ)) =
      2 * x / (4 - x ^ 2) + 8 * Real.arcsin (x / 2) / (4 - x ^ 2) ^ (3 / 2 : ℝ) := by
    have hne4 : 4 - x ^ 2 ≠ 0 := hpos4.ne'
    have hsr : Real.sqrt (4 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos4).ne'
    rw [sqrt_one_sub_half_sq hx, four_sub_sq_rpow_three_halves hx]
    field_simp [hne4, hsr]
    ring
  rw [hrhs] at hsum_add
  refine hsum_add.congr_fun fun m ↦ ?_
  rw [papCount_odd_eq, Nat.factorial_succ (2 * m), Nat.factorial_succ m]
  push_cast
  have h2pow : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  have h2pow1 : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by rw [pow_succ', h2pow]
  have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hcb0 : (Nat.centralBinom m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero m)
  have hcb_mul : (Nat.centralBinom m : ℝ) * ((m ! : ℝ) * (m ! : ℝ)) = ((2 * m)! : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rw [← Nat.centralBinom_eq_two_mul_choose, show 2 * m - m = m by omega, mul_assoc] at this
    exact_mod_cast this
  simp only [auxSeriesCoeff]
  rw [div_pow, div_pow, pow_succ' x (2 * m), h2pow, h2pow1, ← hcb_mul]
  calc ((m : ℝ) + 1) * (m ! : ℝ) * (m ! : ℝ) * (x * x ^ (2 * m)) /
        ((2 * (m : ℝ) + 1) * ((Nat.centralBinom m : ℝ) * ((m ! : ℝ) * (m ! : ℝ))))
      = ((m : ℝ) + 1) * (x * x ^ (2 * m)) /
          ((2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ)) := by
        have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp [hmf, h2m1, hcb0]
    _ = (4 : ℝ) ^ m / ((2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ)) *
          (x * x ^ (2 * m) / (2 * (4 : ℝ) ^ m)) +
          x / 2 * ((2 * (m : ℝ) + 1) *
            ((4 : ℝ) ^ m / ((2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ))) *
            (x ^ (2 * m) / (4 : ℝ) ^ m)) := by
        have h40 : (4 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [h2m1, hcb0, h40]; ring

/-- Equivalent nonzero-$x$ rational-radical decomposition of $P_1(x)$ for $0 < |x| < 2$. -/
theorem papCount_odd_egf_eq_paper_form {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 2) :
    2 * x / (4 - x ^ 2) + 8 * Real.arcsin (x / 2) / (4 - x ^ 2) ^ (3 / 2 : ℝ) =
      8 / (4 * x - x ^ 3) + 8 * x * Real.arcsin (x / 2) / (x * (4 - x ^ 2) ^ (3 / 2 : ℝ)) -
        2 / x := by
  have hpos4 : 0 < 4 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  have hne4 : 4 - x ^ 2 ≠ 0 := hpos4.ne'
  have hne_den : 4 * x - x ^ 3 ≠ 0 := by
    rw [show 4 * x - x ^ 3 = x * (4 - x ^ 2) by ring]
    exact mul_ne_zero hx0 hne4
  have hrpow : (4 - x ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos4 _).ne'
  field_simp [hx0, hne4, hne_den, hrpow]
  ring

/-- Exponential generating function of $p_n$ on $|x| < 2$:
$$P(x) = \sum_{n \ge 0} p_n \frac{x^n}{n!} = \frac{2}{2 - x} +
\frac{2 \arcsin(x / 2)}{(2 - x)\sqrt{1 - x^2 / 4}}.$$ -/
theorem hasSum_papCount {x : ℝ} (hx : |x| < 2) :
    HasSum (fun n : ℕ ↦ (papCount n : ℝ) * x ^ n / (n ! : ℝ))
      (2 / (2 - x) + 2 * Real.arcsin (x / 2) / ((2 - x) * Real.sqrt (1 - x ^ 2 / 4))) := by
  let f : ℕ → ℝ := fun n ↦ (papCount n : ℝ) * x ^ n / (n ! : ℝ)
  have he : HasSum (fun m : ℕ ↦ f (2 * m))
      (4 / (4 - x ^ 2) + 4 * x * Real.arcsin (x / 2) / (4 - x ^ 2) ^ (3 / 2 : ℝ)) :=
    hasSum_papCount_even hx
  have ho : HasSum (fun m : ℕ ↦ f (2 * m + 1))
      (2 * x / (4 - x ^ 2) + 8 * Real.arcsin (x / 2) / (4 - x ^ 2) ^ (3 / 2 : ℝ)) :=
    hasSum_papCount_odd hx
  have hadd : HasSum f
      ((4 / (4 - x ^ 2) + 4 * x * Real.arcsin (x / 2) / (4 - x ^ 2) ^ (3 / 2 : ℝ)) +
        (2 * x / (4 - x ^ 2) + 8 * Real.arcsin (x / 2) / (4 - x ^ 2) ^ (3 / 2 : ℝ))) :=
    he.even_add_odd ho
  have hpos4 : 0 < 4 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  have h2x : 2 - x ≠ 0 := by linarith [abs_lt.mp hx]
  have h2px : 2 + x ≠ 0 := by linarith [abs_lt.mp hx]
  have hsr : Real.sqrt (4 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos4).ne'
  have hrhs :
      (4 / (4 - x ^ 2) + 4 * x * Real.arcsin (x / 2) / (4 - x ^ 2) ^ (3 / 2 : ℝ)) +
          (2 * x / (4 - x ^ 2) + 8 * Real.arcsin (x / 2) / (4 - x ^ 2) ^ (3 / 2 : ℝ)) =
        2 / (2 - x) + 2 * Real.arcsin (x / 2) / ((2 - x) * Real.sqrt (1 - x ^ 2 / 4)) := by
    rw [show 1 - x ^ 2 / 4 = 1 - (x / 2) ^ 2 by ring, sqrt_one_sub_half_sq hx,
      four_sub_sq_rpow_three_halves hx]
    have hdiff : 4 - x ^ 2 = (2 - x) * (2 + x) := by ring
    have h1 : 4 / (4 - x ^ 2) + 2 * x / (4 - x ^ 2) = 2 / (2 - x) := by
      rw [hdiff]; field_simp [h2x, h2px]; ring
    have h2 : 4 * x * Real.arcsin (x / 2) / ((4 - x ^ 2) * Real.sqrt (4 - x ^ 2)) +
          8 * Real.arcsin (x / 2) / ((4 - x ^ 2) * Real.sqrt (4 - x ^ 2)) =
        2 * Real.arcsin (x / 2) / ((2 - x) * (Real.sqrt (4 - x ^ 2) / 2)) := by
      rw [hdiff]; field_simp [h2x, h2px, hsr]; ring
    linarith [h1, h2]
  rwa [hrhs] at hadd

/-- `tsum` form of the exponential generating function of $p_n$ on $|x| < 2$. -/
theorem tsum_papCount {x : ℝ} (hx : |x| < 2) :
    ∑' n : ℕ, (papCount n : ℝ) * x ^ n / (n ! : ℝ) =
      2 / (2 - x) + 2 * Real.arcsin (x / 2) / ((2 - x) * Real.sqrt (1 - x ^ 2 / 4)) :=
  (hasSum_papCount hx).tsum_eq

private lemma arccos_one_sub_half_sq {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2) :
    Real.arccos (1 - x ^ 2 / 2) = 2 * Real.arcsin (x / 2) := by
  have hu0 : 0 ≤ x / 2 := by linarith
  have hu1 : x / 2 ≤ 1 := by linarith
  set θ := Real.arcsin (x / 2)
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr hu0
  have hθpi : 2 * θ ≤ Real.pi := by
    have hle := Real.arcsin_le_pi_div_two (x / 2)
    linarith
  have hcos : Real.cos (2 * θ) = 1 - x ^ 2 / 2 := by
    rw [Real.cos_two_mul', Real.sin_arcsin (by linarith) hu1]
    have hsq := Real.cos_sq_add_sin_sq θ
    rw [Real.sin_arcsin (by linarith) hu1] at hsq
    linarith
  rw [← hcos, Real.arccos_cos (by linarith) hθpi]

/-- Exponential generating function of $p_n$ in $\arccos(1 - x^2 / 2)$ form on $0 \le x < 2$. -/
theorem hasSum_papCount_arccos {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2) :
    HasSum (fun n : ℕ ↦ (papCount n : ℝ) * x ^ n / (n ! : ℝ))
      (2 / (2 - x) + Real.arccos (1 - x ^ 2 / 2) / ((2 - x) * Real.sqrt (1 - x ^ 2 / 4))) := by
  have hx : |x| < 2 := abs_lt.mpr ⟨by linarith, hx2⟩
  rw [arccos_one_sub_half_sq hx0 hx2]
  exact hasSum_papCount hx

/-- `tsum` form of the exponential generating function of $p_n$ in $\arccos(1 - x^2 / 2)$ form on
$0 \le x < 2$. -/
theorem tsum_papCount_arccos {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2) :
    ∑' n : ℕ, (papCount n : ℝ) * x ^ n / (n ! : ℝ) =
      2 / (2 - x) + Real.arccos (1 - x ^ 2 / 2) / ((2 - x) * Real.sqrt (1 - x ^ 2 / 4)) :=
  (hasSum_papCount_arccos hx0 hx2).tsum_eq

/-- At $x = -1 \in (-2, 0)$, $\arccos(1 - x^2/2) = \pi/3 \ne -\pi/3 = 2\arcsin(x/2)$, so the
$\arccos(1 - x^2/2)$ expression does not equal the PAP exponential generating function $P(-1)$
(which equals the $\arcsin$ expression in `hasSum_papCount`). -/
theorem papEGF_arccos_ne_arcsin_neg_one :
    (2 : ℝ) / (2 - (-1 : ℝ)) +
        Real.arccos (1 - (-1 : ℝ) ^ 2 / 2) /
          ((2 - (-1 : ℝ)) * Real.sqrt (1 - (-1 : ℝ) ^ 2 / 4)) ≠
      ∑' n : ℕ, (papCount n : ℝ) * (-1 : ℝ) ^ n / (n ! : ℝ) := by
  have hx : |(-1 : ℝ)| < 2 := by norm_num
  rw [(hasSum_papCount hx).tsum_eq]
  have h1 : Real.arccos (1 - (-1 : ℝ) ^ 2 / 2) = Real.pi / 3 := by
    rw [show (1 : ℝ) - (-1 : ℝ) ^ 2 / 2 = Real.cos (Real.pi / 3) by
      norm_num [Real.cos_pi_div_three]]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have h2 : Real.arcsin ((-1 : ℝ) / 2) = -(Real.pi / 6) := by
    rw [show (-1 : ℝ) / 2 = Real.sin (-(Real.pi / 6)) by
      norm_num [Real.sin_neg, Real.sin_pi_div_six]]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hpos : 0 < Real.sqrt (1 - (-1 : ℝ) ^ 2 / 4) := Real.sqrt_pos.mpr (by norm_num)
  intro heq
  have hsub := sub_eq_zero.mpr heq
  rw [h1, h2] at hsub
  have hpi : Real.pi = 0 := by
    have hden : (2 - (-1 : ℝ)) * Real.sqrt (1 - (-1 : ℝ) ^ 2 / 4) ≠ 0 := by positivity
    field_simp [hden] at hsub
    linarith
  exact Real.pi_ne_zero hpi

private lemma hasSum_papCount_neg_one_pow_correction (x : ℝ) :
    HasSum (fun n : ℕ ↦
        (if n ≤ 2 then (papCount n : ℝ) else 0) * x ^ n / (n ! : ℝ))
      (x ^ 2 / 2 + x + 1) := by
  have hfin : ∀ n : ℕ, n ∉ Finset.range 3 →
      (if n ≤ 2 then (papCount n : ℝ) else 0) * x ^ n / (n ! : ℝ) = 0 := by
    intro n hn
    have hgt : ¬ n ≤ 2 := by simp [Finset.mem_range] at hn; omega
    simp [hgt]
  have hsum : ∑ n ∈ Finset.range 3,
      (if n ≤ 2 then (papCount n : ℝ) else 0) * x ^ n / (n ! : ℝ) =
      x ^ 2 / 2 + x + 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [papCount_zero, papCount_one, papCount_two]
    ring
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hfin

/-- Exponential generating function of $p_n^e$ on $|x| < 2$:
$$P^e(x) = \sum_{n \ge 0} p_n^e \frac{x^n}{n!} =
\frac{1}{2}\left(P(x) + \frac{x^2}{2} + x + 1\right).$$ -/
theorem hasSum_evenPapCount {x : ℝ} (hx : |x| < 2) :
    HasSum (fun n : ℕ ↦ (evenPapCount n : ℝ) * x ^ n / (n ! : ℝ))
      ((2 / (2 - x) + 2 * Real.arcsin (x / 2) / ((2 - x) * Real.sqrt (1 - x ^ 2 / 4)) +
        x ^ 2 / 2 + x + 1) / 2) := by
  have hP := hasSum_papCount hx
  have hC := hasSum_papCount_neg_one_pow_correction x
  have hsum := ((hP.add hC).div_const 2)
  have hrhs :
      ((2 / (2 - x) + 2 * Real.arcsin (x / 2) / ((2 - x) * Real.sqrt (1 - x ^ 2 / 4))) +
          (x ^ 2 / 2 + x + 1)) / 2 =
        (2 / (2 - x) + 2 * Real.arcsin (x / 2) / ((2 - x) * Real.sqrt (1 - x ^ 2 / 4)) +
          x ^ 2 / 2 + x + 1) / 2 := by ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · interval_cases n
    · norm_num
    · norm_num
    · norm_num
  · have hgt : ¬ n ≤ 2 := by omega
    have h2 : 2 * (evenPapCount n : ℝ) = (papCount n : ℝ) := by
      exact_mod_cast two_mul_evenPapCount hn3
    simp only [hgt, ↓reduceIte, zero_mul, zero_div, add_zero]
    rw [← h2]; ring

/-- `tsum` form of the exponential generating function of $p_n^e$ on $|x| < 2$. -/
theorem tsum_evenPapCount {x : ℝ} (hx : |x| < 2) :
    ∑' n : ℕ, (evenPapCount n : ℝ) * x ^ n / (n ! : ℝ) =
      (2 / (2 - x) + 2 * Real.arcsin (x / 2) / ((2 - x) * Real.sqrt (1 - x ^ 2 / 4)) +
        x ^ 2 / 2 + x + 1) / 2 :=
  (hasSum_evenPapCount hx).tsum_eq

/-- Exponential generating function of $p_n^o$ on $|x| < 2$:
$$P^o(x) = \sum_{n \ge 0} p_n^o \frac{x^n}{n!} =
\frac{1}{2}\left(P(x) - \frac{x^2}{2} - x - 1\right).$$ -/
theorem hasSum_oddPapCount {x : ℝ} (hx : |x| < 2) :
    HasSum (fun n : ℕ ↦ (oddPapCount n : ℝ) * x ^ n / (n ! : ℝ))
      ((2 / (2 - x) + 2 * Real.arcsin (x / 2) / ((2 - x) * Real.sqrt (1 - x ^ 2 / 4)) -
        x ^ 2 / 2 - x - 1) / 2) := by
  have hP := hasSum_papCount hx
  have hC := hasSum_papCount_neg_one_pow_correction x
  have hsum := ((hP.sub hC).div_const 2)
  have hrhs :
      ((2 / (2 - x) + 2 * Real.arcsin (x / 2) / ((2 - x) * Real.sqrt (1 - x ^ 2 / 4))) -
          (x ^ 2 / 2 + x + 1)) / 2 =
        (2 / (2 - x) + 2 * Real.arcsin (x / 2) / ((2 - x) * Real.sqrt (1 - x ^ 2 / 4)) -
          x ^ 2 / 2 - x - 1) / 2 := by ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · interval_cases n
    · norm_num
    · norm_num
    · norm_num
  · have hgt : ¬ n ≤ 2 := by omega
    have h2 : 2 * (oddPapCount n : ℝ) = (papCount n : ℝ) := by
      exact_mod_cast two_mul_oddPapCount hn3
    simp only [hgt, ↓reduceIte, zero_mul, zero_div, sub_zero]
    rw [← h2]; ring

/-- `tsum` form of the exponential generating function of $p_n^o$ on $|x| < 2$. -/
theorem tsum_oddPapCount {x : ℝ} (hx : |x| < 2) :
    ∑' n : ℕ, (oddPapCount n : ℝ) * x ^ n / (n ! : ℝ) =
      (2 / (2 - x) + 2 * Real.arcsin (x / 2) / ((2 - x) * Real.sqrt (1 - x ^ 2 / 4)) -
        x ^ 2 / 2 - x - 1) / 2 :=
  (hasSum_oddPapCount hx).tsum_eq

/-- Exponential generating function of $p_n^e$ in $\arccos(1 - x^2 / 2)$ form on $0 \le x < 2$. -/
theorem hasSum_evenPapCount_arccos {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2) :
    HasSum (fun n : ℕ ↦ (evenPapCount n : ℝ) * x ^ n / (n ! : ℝ))
      ((2 / (2 - x) + Real.arccos (1 - x ^ 2 / 2) / ((2 - x) * Real.sqrt (1 - x ^ 2 / 4)) +
        x ^ 2 / 2 + x + 1) / 2) := by
  rw [arccos_one_sub_half_sq hx0 hx2]
  exact hasSum_evenPapCount (abs_lt.mpr ⟨by linarith, hx2⟩)

/-- Exponential generating function of $p_n^o$ in $\arccos(1 - x^2 / 2)$ form on $0 \le x < 2$. -/
theorem hasSum_oddPapCount_arccos {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2) :
    HasSum (fun n : ℕ ↦ (oddPapCount n : ℝ) * x ^ n / (n ! : ℝ))
      ((2 / (2 - x) + Real.arccos (1 - x ^ 2 / 2) / ((2 - x) * Real.sqrt (1 - x ^ 2 / 4)) -
        x ^ 2 / 2 - x - 1) / 2) := by
  rw [arccos_one_sub_half_sq hx0 hx2]
  exact hasSum_oddPapCount (abs_lt.mpr ⟨by linarith, hx2⟩)

end Papers.arxiv_2101_09125

