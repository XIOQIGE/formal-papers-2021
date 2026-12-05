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

public import Papers.arxiv_2101_09125.DerangementBijections
public import Papers.arxiv_2101_09125.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parity Alternating Derangements: Recurrences and Parity Split

This module formalizes the first half of Section 3 ("Parity Alternating Derangements (PADs)") of
Frether Getachew Kebede and Fanja Rakotondrajao, *Parity alternating permutations starting with an
odd integer* (`arXiv:2101.09125v1`), under standard Lean axioms.

## Main declarations

- **Double alternating sum, two-term PAD recurrence, and Table 5 (Theorem 3.1)**:
  `padCount_eq_numDerangements_mul`, `padCount_eq_double_sum_real`,
  `four_mul_floor_pred_div_two`, `padPsiEquiv` ($\Psi$), `padCount_rec`, `padCount_add_four`, and
  Table 5 evaluations (`padCount_four`, ..., `padCount_ten`).
- **Bijective one-term PAD recurrence (Theorem 3.2)**: `four_mul_ceil_div_two`,
  `padZetaZeroEquiv` ($Z_0$), `padZetaOneEquiv` ($Z_1$), `padTwoMulSplitEquiv`,
  `padOddSplitEquiv`, `padZetaZeroPadEquiv`, `padZetaOnePadEquiv`, `padCount_two_mul_succ`,
  `padCount_two_mul_add_one`, `padCount_rec_one`, and `padCount_succ_int`.
- **Parity split, parity recurrences, and Table 6 (Proposition 3.3, Corollary 3.4)**:
  `evenPadCount_eq`, `oddPadCount_eq`, `evenPadCount_rec`, `oddPadCount_rec`, and Table 6 values
  (`evenPadCount_four`, ..., `oddPadCount_ten`).

## Source correspondence

- `main.tex`, Section 3 (lines 309--455):
  - Lines 310--325 (line 312 double-sum formula and Table 5 ``):
    `padCount_eq_numDerangements_mul`, `padCount_eq_double_sum_real`,
    `padCount_zero`..`padCount_ten`.
  - Lines 329--384 (Theorem 3.1 ``, ``):
    `four_mul_floor_pred_div_two`, `padPsiEquiv`, `padCount_rec`, `padCount_add_four`.
  - Lines 388--415 (Theorem 3.2 ``): `four_mul_ceil_div_two`, `padZetaZeroEquiv`,
    `padZetaOneEquiv`, `padZetaZeroPadEquiv`, `padZetaOnePadEquiv`, `padCount_two_mul_succ`,
    `padCount_two_mul_add_one`, `padCount_rec_one`, `padCount_succ_int`.
  - Lines 419--429 (Table 6 ``): `evenPadCount_four`..`oddPadCount_ten`.
  - Lines 431--442 (Proposition 3.3 ``): `evenPadCount_eq`, `oddPadCount_eq`.
  - Lines 444--455 (Corollary 3.4 ``, ``, ``):
    `evenPadCount_rec`, `oddPadCount_rec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_09125

open scoped Nat

/-! ### 1. Double alternating sum and two-term PAD recurrence -/

/-- Product formula for PAD counts:
$\mathfrak{d}_n = d_{\lceil n/2 \rceil} d_{\lfloor n/2 \rfloor}$. -/
theorem padCount_eq_numDerangements_mul (n : ℕ) :
    padCount n = numDerangements ((n + 1) / 2) * numDerangements (n / 2) := by
  have hcard := Fintype.card_congr (padSplitEquiv n)
  simp only [Fintype.card_coe, Fintype.card_prod, card_derangementFinset, ← padCount_def] at hcard
  exact hcard

/-- Double alternating-sum formula for $\mathfrak{d}_n$:
$$\mathfrak{d}_n = \sum_{j=0}^{\lceil n/2 \rceil} \sum_{i=0}^{\lfloor n/2 \rfloor}
\lceil n/2 \rceil! \lfloor n/2 \rfloor! \frac{(-1)^{i+j}}{j!\, i!}.$$ -/
theorem padCount_eq_double_sum_real (n : ℕ) :
    (padCount n : ℝ) =
      ∑ j ∈ Finset.range ((n + 1) / 2 + 1),
        ∑ i ∈ Finset.range (n / 2 + 1),
          (((n + 1) / 2)! : ℝ) * ((n / 2)! : ℝ) * (-1 : ℝ) ^ (i + j) / ((j ! : ℝ) * (i ! : ℝ)) := by
  rw [padCount_eq_numDerangements_mul, Nat.cast_mul,
    Nat.numDerangements_eq_factorial_mul_altSum_real,
    Nat.numDerangements_eq_factorial_mul_altSum_real,
    Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [div_eq_mul_inv, mul_inv, pow_add]
  ring

/-- Closed parity identity $4 \lfloor (n - 1)/2 \rfloor = 2n - 3 - (-1)^n$ for $n \ge 1$. -/
theorem four_mul_floor_pred_div_two (n : ℕ) (hn : 1 ≤ n) :
    4 * (((n - 1) / 2 : ℕ) : ℤ) = 2 * (n : ℤ) - 3 - (-1 : ℤ) ^ n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk1 : 1 ≤ k := by omega
    have hdiv : (k + k - 1) / 2 = k - 1 := by omega
    have hpow : (-1 : ℤ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hdiv, hpow]
    omega
  · have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
    have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hdiv, hpow]
    omega

private def derangCongr {a b : ℕ} (h : a = b) :
    derangementFinset a ≃ derangementFinset b :=
  (Equiv.permCongr (finCongr h)).subtypeEquiv fun δ ↦ by
    simp only [mem_derangementFinset_iff, Equiv.Perm.mem_derangements]
    constructor
    · intro hd i hi
      apply hd ((finCongr h).symm i)
      apply (finCongr h).injective
      simpa [Equiv.permCongr_apply] using hi
    · intro hd i hi
      apply hd ((finCongr h) i)
      simpa [Equiv.permCongr_apply] using congrArg (finCongr h) hi

private def derangPairCongr {a₁ a₂ b₁ b₂ : ℕ} (h₁ : a₁ = a₂) (h₂ : b₁ = b₂) :
    (derangementFinset a₁ × derangementFinset b₁) ≃
      (derangementFinset a₂ × derangementFinset b₂) :=
  Equiv.prodCongr (derangCongr h₁) (derangCongr h₂)

private def derangBranchPairFst (a b : ℕ) :
    (derangementFinset (a + 2) × derangementFinset b) ≃
      (Fin (a + 1) × (derangementFinset (a + 1) × derangementFinset b)) ⊕
        (Fin (a + 1) × (derangementFinset a × derangementFinset b)) :=
  (Equiv.prodCongr (mantaciSplitEquiv a) (Equiv.refl _)).trans <|
    (Equiv.prodAssoc _ _ _).trans <|
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumProdDistrib _ _ _)).trans <|
        Equiv.prodSumDistrib _ _ _

private def derangBranchPairSnd (a b : ℕ) :
    (derangementFinset a × derangementFinset (b + 2)) ≃
      (Fin (b + 1) × (derangementFinset a × derangementFinset (b + 1))) ⊕
        (Fin (b + 1) × (derangementFinset a × derangementFinset b)) :=
  (Equiv.prodComm _ _).trans <|
    (derangBranchPairFst b a).trans <|
      Equiv.sumCongr
        (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))
        (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))

private def prodSumProdFactorEquiv (A B C D E : Type*) :
    (A × B) ⊕ (A × (C × (D ⊕ E))) ≃ A × (B ⊕ (C × (D ⊕ E))) :=
  (Equiv.prodSumDistrib A B (C × (D ⊕ E))).symm

/-- Bijection $\Psi_n : \mathfrak{D}_n \simeq \mathrm{Fin}(s) \times (\mathfrak{D}_{n-1} \oplus
\mathrm{Fin}(n - 2 - s) \times (\mathfrak{D}_{n-3} \oplus \mathfrak{D}_{n-4}))$ for $n \ge 4$,
where $s = \lfloor (n - 1) / 2 \rfloor$. -/
noncomputable def padPsiEquiv (n : ℕ) (hn : 4 ≤ n) :
    padFinset n ≃
      Fin ((n - 1) / 2) ×
        (padFinset (n - 1) ⊕
          Fin (n - 2 - (n - 1) / 2) × (padFinset (n - 3) ⊕ padFinset (n - 4))) :=
  if hmod : n % 2 = 0 then
    let k := n / 2
    let a := k - 2
    have hk : n = 2 * k := by omega
    have hk2 : 2 ≤ k := by omega
    have ha1 : a + 1 = (n - 1) / 2 := by omega
    have hfst : (n + 1) / 2 = a + 2 := by omega
    have hsnd : n / 2 = a + 2 := by omega
    have h3_1 : (n - 1 + 1) / 2 = a + 2 := by omega
    have h3_2 : (n - 1) / 2 = a + 1 := by omega
    have h4_1 : (n - 3 + 1) / 2 = a + 1 := by omega
    have h4_2 : (n - 3) / 2 = a := by omega
    have h5_1 : (n - 4 + 1) / 2 = a := by omega
    have h5_2 : (n - 4) / 2 = a := by omega
    have hrem : n - 2 - (n - 1) / 2 = a + 1 := by omega
    (padSplitEquiv n).trans <|
      (derangPairCongr hfst hsnd).trans <|
        (derangBranchPairSnd (a + 2) a).trans <|
          (Equiv.sumCongr
            (Equiv.prodCongr (finCongr ha1)
              ((derangPairCongr h3_1.symm h3_2.symm).trans (padSplitEquiv (n - 1)).symm))
            (Equiv.prodCongr (finCongr ha1)
              ((derangBranchPairFst a a).trans <|
                (Equiv.sumCongr
                  (Equiv.prodCongr (finCongr hrem.symm)
                    ((derangPairCongr h4_1.symm h4_2.symm).trans (padSplitEquiv (n - 3)).symm))
                  (Equiv.prodCongr (finCongr hrem.symm)
                    ((derangPairCongr h5_1.symm h5_2.symm).trans
                      (padSplitEquiv (n - 4)).symm))).trans
                (Equiv.prodSumDistrib _ _ _).symm))).trans <|
            prodSumProdFactorEquiv _ _ _ _ _
  else
    let k := n / 2
    let a := k - 1
    have hk : n = 2 * k + 1 := by omega
    have hk2 : 2 ≤ k := by omega
    have ha1 : a + 1 = (n - 1) / 2 := by omega
    have hfst : (n + 1) / 2 = a + 2 := by omega
    have hsnd : n / 2 = a + 1 := by omega
    have h3_1 : (n - 1 + 1) / 2 = a + 1 := by omega
    have h3_2 : (n - 1) / 2 = a + 1 := by omega
    have h4_1 : (n - 3 + 1) / 2 = a := by omega
    have h4_2 : (n - 3) / 2 = a - 1 + 1 := by omega
    have h5_1 : (n - 4 + 1) / 2 = a := by omega
    have h5_2 : (n - 4) / 2 = a - 1 := by omega
    have hrem : a - 1 + 1 = n - 2 - (n - 1) / 2 := by omega
    have hsnd' : a + 1 = (a - 1) + 2 := by omega
    (padSplitEquiv n).trans <|
      (derangPairCongr hfst hsnd).trans <|
        (derangBranchPairFst a (a + 1)).trans <|
          (Equiv.sumCongr
            (Equiv.prodCongr (finCongr ha1)
              ((derangPairCongr h3_1.symm h3_2.symm).trans (padSplitEquiv (n - 1)).symm))
            (Equiv.prodCongr (finCongr ha1)
              ((derangPairCongr rfl hsnd').trans <|
                (derangBranchPairSnd a (a - 1)).trans <|
                  (Equiv.sumCongr
                    (Equiv.prodCongr (finCongr hrem)
                      ((derangPairCongr h4_1.symm h4_2.symm).trans (padSplitEquiv (n - 3)).symm))
                    (Equiv.prodCongr (finCongr hrem)
                      ((derangPairCongr h5_1.symm h5_2.symm).trans
                        (padSplitEquiv (n - 4)).symm))).trans
                    (Equiv.prodSumDistrib _ _ _).symm))).trans <|
            prodSumProdFactorEquiv _ _ _ _ _

/-- Two-term recurrence
$\mathfrak{d}_n = s (\mathfrak{d}_{n-1} + (n - 2 - s)(\mathfrak{d}_{n-3} + \mathfrak{d}_{n-4}))$
for $n \ge 4$, where $s = \lfloor (n - 1) / 2 \rfloor$. -/
theorem padCount_rec {n : ℕ} (hn : 4 ≤ n) :
    padCount n =
      ((n - 1) / 2) *
        (padCount (n - 1) + (n - 2 - (n - 1) / 2) * (padCount (n - 3) + padCount (n - 4))) := by
  have hcard := Fintype.card_congr (padPsiEquiv n hn)
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    ← padCount_def] at hcard
  exact hcard

/-- Shifted-index two-term recurrence for $\mathfrak{d}_{m+4}$. -/
theorem padCount_add_four (m : ℕ) :
    padCount (m + 4) =
      ((m + 3) / 2) *
        (padCount (m + 3) + (m + 2 - (m + 3) / 2) * (padCount (m + 1) + padCount m)) := by
  simpa using padCount_rec (n := m + 4) (by omega)

@[simp, grind =] theorem padCount_four : padCount 4 = 1 := by
  rw [padCount_rec (by omega)]; norm_num [padCount_three, padCount_one, padCount_zero]
@[simp, grind =] theorem padCount_five : padCount 5 = 2 := by
  rw [padCount_rec (by omega)]; norm_num [padCount_four, padCount_two, padCount_one]
@[simp, grind =] theorem padCount_six : padCount 6 = 4 := by
  rw [padCount_rec (by omega)]; norm_num [padCount_five, padCount_three, padCount_two]
@[simp, grind =] theorem padCount_seven : padCount 7 = 18 := by
  rw [padCount_rec (by omega)]; norm_num [padCount_six, padCount_four, padCount_three]
@[simp, grind =] theorem padCount_eight : padCount 8 = 81 := by
  rw [padCount_rec (by omega)]; norm_num [padCount_seven, padCount_five, padCount_four]
@[simp, grind =] theorem padCount_nine : padCount 9 = 396 := by
  rw [padCount_rec (by omega)]; norm_num [padCount_eight, padCount_six, padCount_five]
@[simp, grind =] theorem padCount_ten : padCount 10 = 1936 := by
  rw [padCount_rec (by omega)]; norm_num [padCount_nine, padCount_seven, padCount_six]

/-! ### 2. Bijective one-term PAD recurrence -/

/-- Closed parity identity $4 \lceil n/2 \rceil = 2n + 1 - (-1)^n$ for all $n \in \mathbb{N}$. -/
theorem four_mul_ceil_div_two (n : ℕ) :
    4 * (((n + 1) / 2 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 - (-1 : ℤ) ^ n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hdiv : (k + k + 1) / 2 = k := by omega
    have hpow : (-1 : ℤ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hdiv, hpow]
    omega
  · have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hdiv, hpow]
    omega

/-- Bijection $Z_0 : (D_{k+1} \setminus E_{k+1}) \times D_{k+1} \simeq
((\mathrm{Fin}(k + 1) \times D_k) \setminus F_{k+1}) \times D_{k+1}$ for $s = k + 1 \ge 1$
(even $n = 2s$). -/
def padZetaZeroEquiv (k : ℕ) :
    ↥(derangementFinset (k + 1) \ rakotondrajaoSetE (k + 1)) × derangementFinset (k + 1) ≃
      ↥(((Finset.univ : Finset (Fin (k + 1))) ×ˢ derangementFinset k) \
          rakotondrajaoSetF k) ×
        derangementFinset (k + 1) :=
  Equiv.prodCongr (rakotondrajaoTauEquiv k).symm (Equiv.refl _)

/-- Bijection $Z_1 : (D_{k+1} \setminus E_{k+1}) \times D_k \simeq
((\mathrm{Fin}(k + 1) \times D_k) \setminus F_{k+1}) \times D_k$ for $s = k + 1 \ge 1$
(odd $n = 2s - 1$). -/
def padZetaOneEquiv (k : ℕ) :
    ↥(derangementFinset (k + 1) \ rakotondrajaoSetE (k + 1)) × derangementFinset k ≃
      ↥(((Finset.univ : Finset (Fin (k + 1))) ×ˢ derangementFinset k) \
          rakotondrajaoSetF k) ×
        derangementFinset k :=
  Equiv.prodCongr (rakotondrajaoTauEquiv k).symm (Equiv.refl _)

/-- Splitting equivalence $\Phi_{2k} : \mathfrak{D}_{2k} \simeq D_k \times D_k$ for even lengths
$2k$. -/
def padTwoMulSplitEquiv (k : ℕ) :
    padFinset (2 * k) ≃ derangementFinset k × derangementFinset k :=
  (padSplitEquiv (2 * k)).trans (derangPairCongr (by omega) (by omega))

/-- Splitting equivalence $\Phi_{2k+1} : \mathfrak{D}_{2k+1} \simeq D_{k+1} \times D_k$ for odd
lengths $2k + 1$. -/
def padOddSplitEquiv (k : ℕ) :
    padFinset (2 * k + 1) ≃ derangementFinset (k + 1) × derangementFinset k :=
  (padSplitEquiv (2 * k + 1)).trans (derangPairCongr (by omega) (by omega))

private def sdiffSetESndEquiv (A : Type*) (k : ℕ) :
    {q : A × derangementFinset (k + 1) // q.2.1 ∉ rakotondrajaoSetE (k + 1)} ≃
      ↥(derangementFinset (k + 1) \ rakotondrajaoSetE (k + 1)) × A where
  toFun q := (⟨q.1.2.1, Finset.mem_sdiff.mpr ⟨q.1.2.2, q.2⟩⟩, q.1.1)
  invFun r := ⟨(r.2, ⟨r.1.1, (Finset.mem_sdiff.mp r.1.2).1⟩), (Finset.mem_sdiff.mp r.1.2).2⟩
  left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private def sdiffSetEFstEquiv (B : Type*) (k : ℕ) :
    {q : derangementFinset (k + 1) × B // q.1.1 ∉ rakotondrajaoSetE (k + 1)} ≃
      ↥(derangementFinset (k + 1) \ rakotondrajaoSetE (k + 1)) × B where
  toFun q := (⟨q.1.1.1, Finset.mem_sdiff.mpr ⟨q.1.1.2, q.2⟩⟩, q.1.2)
  invFun r := ⟨(⟨r.1.1, (Finset.mem_sdiff.mp r.1.2).1⟩, r.2), (Finset.mem_sdiff.mp r.1.2).2⟩
  left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private def sdiffSetFSndEquiv (A : Type*) (k : ℕ) :
    ↥(((Finset.univ : Finset (Fin (k + 1))) ×ˢ derangementFinset k) \ rakotondrajaoSetF k) × A ≃
      {r : Fin (k + 1) × (A × derangementFinset k) //
        (r.1, r.2.2.1) ∉ rakotondrajaoSetF k} where
  toFun x :=
    ⟨(x.1.1.1, (x.2, ⟨x.1.1.2, (Finset.mem_product.mp (Finset.mem_sdiff.mp x.1.2).1).2⟩)),
      (Finset.mem_sdiff.mp x.1.2).2⟩
  invFun r :=
    (⟨(r.1.1, r.1.2.2.1),
        Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, r.1.2.2.2⟩, r.2⟩⟩,
      r.1.2.1)
  left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, ⟨_, ⟨_, _⟩⟩⟩, _⟩ ↦ rfl

private def sdiffSetFFstEquiv (B : Type*) (k : ℕ) :
    ↥(((Finset.univ : Finset (Fin (k + 1))) ×ˢ derangementFinset k) \ rakotondrajaoSetF k) × B ≃
      {r : Fin (k + 1) × (derangementFinset k × B) //
        (r.1, r.2.1.1) ∉ rakotondrajaoSetF k} where
  toFun x :=
    ⟨(x.1.1.1, (⟨x.1.1.2, (Finset.mem_product.mp (Finset.mem_sdiff.mp x.1.2).1).2⟩, x.2)),
      (Finset.mem_sdiff.mp x.1.2).2⟩
  invFun r :=
    (⟨(r.1.1, r.1.2.1.1),
        Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, r.1.2.1.2⟩, r.2⟩⟩,
      r.1.2.2)
  left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, ⟨⟨_, _⟩, _⟩⟩, _⟩ ↦ rfl

/-- Full PAD-domain bijection $\delta \mapsto (i, \Phi_{2k+1}^{-1}(\delta_1, \delta'_2))$ for even
length $2(k + 1)$, composing `padTwoMulSplitEquiv (k + 1)`, `padZetaZeroEquiv k`, and
`(padOddSplitEquiv k).symm`. -/
def padZetaZeroPadEquiv (k : ℕ) :
    {δ : padFinset (2 * (k + 1)) //
        (padTwoMulSplitEquiv (k + 1) δ).2.1 ∉ rakotondrajaoSetE (k + 1)} ≃
      {p : Fin (k + 1) × padFinset (2 * k + 1) //
        (p.1, (padOddSplitEquiv k p.2).2.1) ∉ rakotondrajaoSetF k} :=
  ((padTwoMulSplitEquiv (k + 1)).subtypeEquiv fun _ ↦ Iff.rfl).trans <|
    (sdiffSetESndEquiv (derangementFinset (k + 1)) k).trans <|
      (padZetaZeroEquiv k).trans <|
        (sdiffSetFSndEquiv (derangementFinset (k + 1)) k).trans <|
          ((Equiv.prodCongr (Equiv.refl (Fin (k + 1))) (padOddSplitEquiv k)).subtypeEquiv
            fun _ ↦ Iff.rfl).symm

/-- Full PAD-domain bijection $\delta \mapsto (i, \Phi_{2k}^{-1}(\delta'_1, \delta_2))$ for odd
length $2k + 1$, composing `padOddSplitEquiv k`, `padZetaOneEquiv k`, and
`(padTwoMulSplitEquiv k).symm`. -/
def padZetaOnePadEquiv (k : ℕ) :
    {δ : padFinset (2 * k + 1) //
        (padOddSplitEquiv k δ).1.1 ∉ rakotondrajaoSetE (k + 1)} ≃
      {p : Fin (k + 1) × padFinset (2 * k) //
        (p.1, (padTwoMulSplitEquiv k p.2).1.1) ∉ rakotondrajaoSetF k} :=
  ((padOddSplitEquiv k).subtypeEquiv fun _ ↦ Iff.rfl).trans <|
    (sdiffSetEFstEquiv (derangementFinset k) k).trans <|
      (padZetaOneEquiv k).trans <|
        (sdiffSetFFstEquiv (derangementFinset k) k).trans <|
          ((Equiv.prodCongr (Equiv.refl (Fin (k + 1))) (padTwoMulSplitEquiv k)).subtypeEquiv
            fun _ ↦ Iff.rfl).symm

private lemma card_subtype_not_add_card {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    Fintype.card {x : α // ¬ P x} + Fintype.card {x : α // P x} = Fintype.card α := by
  have h := Fintype.card_congr (Equiv.sumCompl P)
  rw [Fintype.card_sum, add_comm] at h
  exact h

private lemma card_mem_setE_snd (A : Type*) [Fintype A] (k : ℕ) :
    Fintype.card {q : A × derangementFinset (k + 1) // q.2.1 ∈ rakotondrajaoSetE (k + 1)} =
      Fintype.card A * (rakotondrajaoSetE (k + 1)).card := by
  have hsub := rakotondrajaoSetE_subset_derangementFinset (k + 1)
  rw [← Fintype.card_coe (rakotondrajaoSetE (k + 1)), ← Fintype.card_prod]
  exact Fintype.card_congr
    { toFun := fun q ↦ (q.1.1, ⟨q.1.2.1, q.2⟩)
      invFun := fun r ↦ ⟨(r.1, ⟨r.2.1, hsub r.2.2⟩), r.2.2⟩
      left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }

private lemma card_mem_setE_fst (B : Type*) [Fintype B] (k : ℕ) :
    Fintype.card {q : derangementFinset (k + 1) × B // q.1.1 ∈ rakotondrajaoSetE (k + 1)} =
      (rakotondrajaoSetE (k + 1)).card * Fintype.card B := by
  have hsub := rakotondrajaoSetE_subset_derangementFinset (k + 1)
  rw [← Fintype.card_coe (rakotondrajaoSetE (k + 1)), ← Fintype.card_prod]
  exact Fintype.card_congr
    { toFun := fun q ↦ (⟨q.1.1.1, q.2⟩, q.1.2)
      invFun := fun r ↦ ⟨(⟨r.1.1, hsub r.1.2⟩, r.2), r.1.2⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

private lemma card_mem_setF_snd (A : Type*) [Fintype A] (k : ℕ) :
    Fintype.card {r : Fin (k + 1) × (A × derangementFinset k) //
        (r.1, r.2.2.1) ∈ rakotondrajaoSetF k} =
      Fintype.card A * (rakotondrajaoSetF k).card := by
  have hsub := rakotondrajaoSetF_subset_univ_product_derangementFinset k
  rw [← Fintype.card_coe (rakotondrajaoSetF k), ← Fintype.card_prod]
  exact Fintype.card_congr
    { toFun := fun r ↦ (r.1.2.1, ⟨(r.1.1, r.1.2.2.1), r.2⟩)
      invFun := fun x ↦ ⟨(x.2.1.1, (x.1, ⟨x.2.1.2, (Finset.mem_product.mp (hsub x.2.2)).2⟩)),
        x.2.2⟩
      left_inv := fun ⟨⟨_, ⟨_, ⟨_, _⟩⟩⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl }

private lemma card_mem_setF_fst (B : Type*) [Fintype B] (k : ℕ) :
    Fintype.card {r : Fin (k + 1) × (derangementFinset k × B) //
        (r.1, r.2.1.1) ∈ rakotondrajaoSetF k} =
      (rakotondrajaoSetF k).card * Fintype.card B := by
  have hsub := rakotondrajaoSetF_subset_univ_product_derangementFinset k
  rw [← Fintype.card_coe (rakotondrajaoSetF k), ← Fintype.card_prod]
  exact Fintype.card_congr
    { toFun := fun r ↦ (⟨(r.1.1, r.1.2.1.1), r.2⟩, r.1.2.2)
      invFun := fun x ↦ ⟨(x.1.1.1, (⟨x.1.1.2, (Finset.mem_product.mp (hsub x.1.2)).2⟩, x.2)),
        x.1.2⟩
      left_inv := fun ⟨⟨_, ⟨⟨_, _⟩, _⟩⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl }

private lemma card_setE_sub_card_setF (k : ℕ) :
    ((rakotondrajaoSetE (k + 1)).card : ℤ) - ((rakotondrajaoSetF k).card : ℤ) =
      (-1 : ℤ) ^ (k + 1) := by
  rw [card_rakotondrajaoSetE, card_rakotondrajaoSetF]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have he0 : Even (m + m) := ⟨m, rfl⟩
    have he1 : ¬ Even (m + m + 1) := fun ⟨r, hr⟩ ↦ by omega
    have hp : (-1 : ℤ) ^ (m + m + 1) = -1 := by
      rw [← two_mul, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    simp [he0, he1, hp]
  · have ho0 : ¬ Even (2 * m + 1) := fun ⟨r, hr⟩ ↦ by omega
    have he1 : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
    have hp : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow]
    simp [ho0, he1, hp]

/-- Even-length one-term recurrence $\mathfrak{d}_{2(k+1)} = (k + 1) \mathfrak{d}_{2k+1} +
(-1)^{k+1} d_{k+1}$, proved bijectively via `padZetaZeroPadEquiv` (`padZetaZeroEquiv`). -/
theorem padCount_two_mul_succ (k : ℕ) :
    (padCount (2 * (k + 1)) : ℤ) =
      ((k + 1 : ℕ) : ℤ) * (padCount (2 * k + 1) : ℤ) +
        (-1 : ℤ) ^ (k + 1) * (numDerangements (k + 1) : ℤ) := by
  have hbij := Fintype.card_congr (padZetaZeroPadEquiv k)
  have hlhs := card_subtype_not_add_card
    (fun δ : padFinset (2 * (k + 1)) ↦
      (padTwoMulSplitEquiv (k + 1) δ).2.1 ∈ rakotondrajaoSetE (k + 1))
  have hrhs := card_subtype_not_add_card
    (fun p : Fin (k + 1) × padFinset (2 * k + 1) ↦
      (p.1, (padOddSplitEquiv k p.2).2.1) ∈ rakotondrajaoSetF k)
  have hcE : Fintype.card {δ : padFinset (2 * (k + 1)) //
        (padTwoMulSplitEquiv (k + 1) δ).2.1 ∈ rakotondrajaoSetE (k + 1)} =
      numDerangements (k + 1) * (rakotondrajaoSetE (k + 1)).card := by
    rw [Fintype.card_congr ((padTwoMulSplitEquiv (k + 1)).subtypeEquiv
        (q := fun q ↦ q.2.1 ∈ rakotondrajaoSetE (k + 1)) fun _ ↦ Iff.rfl),
      card_mem_setE_snd, Fintype.card_coe, card_derangementFinset]
  have hcF : Fintype.card {p : Fin (k + 1) × padFinset (2 * k + 1) //
        (p.1, (padOddSplitEquiv k p.2).2.1) ∈ rakotondrajaoSetF k} =
      numDerangements (k + 1) * (rakotondrajaoSetF k).card :=
    (Fintype.card_congr
      ((Equiv.prodCongr (Equiv.refl (Fin (k + 1))) (padOddSplitEquiv k)).subtypeEquiv
        (q := fun r ↦ (r.1, r.2.2.1) ∈ rakotondrajaoSetF k) fun _ ↦ Iff.rfl)).trans <| by
      rw [card_mem_setF_snd, Fintype.card_coe, card_derangementFinset]
  rw [hcE, Fintype.card_coe, ← padCount_def] at hlhs
  rw [hcF, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, ← padCount_def] at hrhs
  have hnat : padCount (2 * (k + 1)) + numDerangements (k + 1) * (rakotondrajaoSetF k).card =
      (k + 1) * padCount (2 * k + 1) + numDerangements (k + 1) * (rakotondrajaoSetE (k + 1)).card :=
    by omega
  have hint : (padCount (2 * (k + 1)) : ℤ) +
      (numDerangements (k + 1) : ℤ) * ((rakotondrajaoSetF k).card : ℤ) =
      ((k + 1 : ℕ) : ℤ) * (padCount (2 * k + 1) : ℤ) +
        (numDerangements (k + 1) : ℤ) * ((rakotondrajaoSetE (k + 1)).card : ℤ) := by
    exact_mod_cast hnat
  have hlin : (padCount (2 * (k + 1)) : ℤ) =
      ((k + 1 : ℕ) : ℤ) * (padCount (2 * k + 1) : ℤ) +
        (((rakotondrajaoSetE (k + 1)).card : ℤ) - ((rakotondrajaoSetF k).card : ℤ)) *
          (numDerangements (k + 1) : ℤ) := by
    linarith
  rw [hlin, card_setE_sub_card_setF]

/-- Odd-length one-term recurrence $\mathfrak{d}_{2k+1} = (k + 1) \mathfrak{d}_{2k} +
(-1)^{k+1} d_k$, proved bijectively via `padZetaOnePadEquiv` (`padZetaOneEquiv`). -/
theorem padCount_two_mul_add_one (k : ℕ) :
    (padCount (2 * k + 1) : ℤ) =
      ((k + 1 : ℕ) : ℤ) * (padCount (2 * k) : ℤ) +
        (-1 : ℤ) ^ (k + 1) * (numDerangements k : ℤ) := by
  have hbij := Fintype.card_congr (padZetaOnePadEquiv k)
  have hlhs := card_subtype_not_add_card
    (fun δ : padFinset (2 * k + 1) ↦
      (padOddSplitEquiv k δ).1.1 ∈ rakotondrajaoSetE (k + 1))
  have hrhs := card_subtype_not_add_card
    (fun p : Fin (k + 1) × padFinset (2 * k) ↦
      (p.1, (padTwoMulSplitEquiv k p.2).1.1) ∈ rakotondrajaoSetF k)
  have hcE : Fintype.card {δ : padFinset (2 * k + 1) //
        (padOddSplitEquiv k δ).1.1 ∈ rakotondrajaoSetE (k + 1)} =
      (rakotondrajaoSetE (k + 1)).card * numDerangements k := by
    rw [Fintype.card_congr ((padOddSplitEquiv k).subtypeEquiv
        (q := fun q ↦ q.1.1 ∈ rakotondrajaoSetE (k + 1)) fun _ ↦ Iff.rfl),
      card_mem_setE_fst, Fintype.card_coe, card_derangementFinset]
  have hcF : Fintype.card {p : Fin (k + 1) × padFinset (2 * k) //
        (p.1, (padTwoMulSplitEquiv k p.2).1.1) ∈ rakotondrajaoSetF k} =
      (rakotondrajaoSetF k).card * numDerangements k :=
    (Fintype.card_congr
      ((Equiv.prodCongr (Equiv.refl (Fin (k + 1))) (padTwoMulSplitEquiv k)).subtypeEquiv
        (q := fun r ↦ (r.1, r.2.1.1) ∈ rakotondrajaoSetF k) fun _ ↦ Iff.rfl)).trans <| by
      rw [card_mem_setF_fst, Fintype.card_coe, card_derangementFinset]
  rw [hcE, Fintype.card_coe, ← padCount_def] at hlhs
  rw [hcF, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, ← padCount_def] at hrhs
  have hnat : padCount (2 * k + 1) + (rakotondrajaoSetF k).card * numDerangements k =
      (k + 1) * padCount (2 * k) + (rakotondrajaoSetE (k + 1)).card * numDerangements k := by
    omega
  have hint : (padCount (2 * k + 1) : ℤ) +
      ((rakotondrajaoSetF k).card : ℤ) * (numDerangements k : ℤ) =
      ((k + 1 : ℕ) : ℤ) * (padCount (2 * k) : ℤ) +
        ((rakotondrajaoSetE (k + 1)).card : ℤ) * (numDerangements k : ℤ) := by
    exact_mod_cast hnat
  have hlin : (padCount (2 * k + 1) : ℤ) =
      ((k + 1 : ℕ) : ℤ) * (padCount (2 * k) : ℤ) +
        (((rakotondrajaoSetE (k + 1)).card : ℤ) - ((rakotondrajaoSetF k).card : ℤ)) *
          (numDerangements k : ℤ) := by
    linarith
  rw [hlin, card_setE_sub_card_setF]

/-- One-term recurrence $\mathfrak{d}_n = s \mathfrak{d}_{n-1} + (-1)^s d_{n-s}$ for $n \ge 1$,
where $s = \lceil n/2 \rceil$, deduced from `padCount_two_mul_succ` and
`padCount_two_mul_add_one`. -/
theorem padCount_rec_one {n : ℕ} (hn : 1 ≤ n) :
    (padCount n : ℤ) =
      (((n + 1) / 2 : ℕ) : ℤ) * (padCount (n - 1) : ℤ) +
        (-1 : ℤ) ^ ((n + 1) / 2) * (numDerangements (n - (n + 1) / 2) : ℤ) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [show k + 1 + (k + 1) = 2 * (k + 1) by omega,
      show (2 * (k + 1) + 1) / 2 = k + 1 by omega,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      show 2 * (k + 1) - (k + 1) = k + 1 by omega]
    exact padCount_two_mul_succ k
  · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      show 2 * k + 1 - 1 = 2 * k by omega,
      show 2 * k + 1 - (k + 1) = k by omega]
    exact padCount_two_mul_add_one k

/-- Shifted-index one-term recurrence $\mathfrak{d}_{n+1} = s \mathfrak{d}_n + (-1)^s d_{n+1-s}$
with $s = \lceil (n + 1)/2 \rceil$. -/
theorem padCount_succ_int (n : ℕ) :
    (padCount (n + 1) : ℤ) =
      (((n + 2) / 2 : ℕ) : ℤ) * (padCount n : ℤ) +
        (-1 : ℤ) ^ ((n + 2) / 2) * (numDerangements (n + 1 - (n + 2) / 2) : ℤ) := by
  have h := padCount_rec_one (n := n + 1) (by omega)
  rwa [Nat.add_sub_cancel, show n + 1 + 1 = n + 2 by omega] at h

/-! ### 3. Parity split and parity recurrences -/

private def padParityEquiv (n : ℕ) (s : ℤˣ) :
    {δ : padFinset n // Equiv.Perm.sign δ.1 = s} ≃
      {p : derangementFinset ((n + 1) / 2) × derangementFinset (n / 2) //
        Equiv.Perm.sign p.1.1 * Equiv.Perm.sign p.2.1 = s} :=
  (padSplitEquiv n).subtypeEquiv fun δ ↦ by
    have h := sign_padSplitEquiv_symm n (padSplitEquiv n δ).1 (padSplitEquiv n δ).2
    have hinv : (((padSplitEquiv n).symm (padSplitEquiv n δ) : padFinset n) : Equiv.Perm (Fin n)) =
        δ.1 := congrArg Subtype.val ((padSplitEquiv n).symm_apply_apply δ)
    rw [hinv] at h
    exact eq_comm.mp h ▸ Iff.rfl

private def derangPairSignEquiv (a b : ℕ) (s : ℤˣ) :
    {p : derangementFinset a × derangementFinset b //
        Equiv.Perm.sign p.1.1 * Equiv.Perm.sign p.2.1 = s} ≃
      ({δ₁ : derangementFinset a // Equiv.Perm.sign δ₁.1 = 1} ×
          {δ₂ : derangementFinset b // Equiv.Perm.sign δ₂.1 = s}) ⊕
        ({δ₁ : derangementFinset a // Equiv.Perm.sign δ₁.1 = -1} ×
          {δ₂ : derangementFinset b // Equiv.Perm.sign δ₂.1 = -s}) where
  toFun p :=
    if h1 : Equiv.Perm.sign p.1.1.1 = 1 then
      Sum.inl (⟨p.1.1, h1⟩, ⟨p.1.2, by have hp := p.2; rwa [h1, one_mul] at hp⟩)
    else
      have hm1 : Equiv.Perm.sign p.1.1.1 = -1 :=
        (Int.units_eq_one_or (Equiv.Perm.sign p.1.1.1)).resolve_left h1
      Sum.inr (⟨p.1.1, hm1⟩, ⟨p.1.2, by
        have hp := p.2; rw [hm1, neg_one_mul] at hp; exact neg_eq_iff_eq_neg.mp hp⟩)
  invFun
    | Sum.inl (δ₁, δ₂) => ⟨(δ₁.1, δ₂.1), by rw [δ₁.2, δ₂.2, one_mul]⟩
    | Sum.inr (δ₁, δ₂) => ⟨(δ₁.1, δ₂.1), by rw [δ₁.2, δ₂.2, neg_mul_neg, one_mul]⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by dsimp only; split_ifs <;> rfl
  right_inv := by rintro (⟨⟨_, h1⟩, _⟩ | ⟨⟨_, h1⟩, _⟩) <;> simp [h1]

private lemma card_sign_subtype {n : ℕ} (S : Finset (Equiv.Perm (Fin n))) (s : ℤˣ) :
    Fintype.card {δ : S // Equiv.Perm.sign δ.1 = s} =
      (S.filter fun δ ↦ Equiv.Perm.sign δ = s).card := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun ⟨⟨δ, hδ⟩, hs⟩ ↦ ⟨δ, Finset.mem_filter.mpr ⟨hδ, hs⟩⟩
      invFun := fun ⟨δ, h⟩ ↦ ⟨⟨δ, (Finset.mem_filter.mp h).1⟩, (Finset.mem_filter.mp h).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Parity decomposition of even PAD counts:
$\mathfrak{d}_n^e = d_{\lfloor n/2 \rfloor}^e d_{\lceil n/2 \rceil}^e +
d_{\lfloor n/2 \rfloor}^o d_{\lceil n/2 \rceil}^o$. -/
theorem evenPadCount_eq (n : ℕ) :
    evenPadCount n =
      evenDerangementCount (n / 2) * evenDerangementCount ((n + 1) / 2) +
        oddDerangementCount (n / 2) * oddDerangementCount ((n + 1) / 2) := by
  have hcard := Fintype.card_congr
    ((padParityEquiv n 1).trans (derangPairSignEquiv ((n + 1) / 2) (n / 2) 1))
  simp only [Fintype.card_sum, Fintype.card_prod, card_sign_subtype] at hcard
  simp only [evenPadCount_def, evenPadFinset_def, evenDerangementCount_def,
    evenDerangementFinset_def, oddDerangementCount_def, oddDerangementFinset_def]
  linarith

/-- Parity decomposition of odd PAD counts:
$\mathfrak{d}_n^o = d_{\lfloor n/2 \rfloor}^e d_{\lceil n/2 \rceil}^o +
d_{\lceil n/2 \rceil}^e d_{\lfloor n/2 \rfloor}^o$. -/
theorem oddPadCount_eq (n : ℕ) :
    oddPadCount n =
      evenDerangementCount (n / 2) * oddDerangementCount ((n + 1) / 2) +
        evenDerangementCount ((n + 1) / 2) * oddDerangementCount (n / 2) := by
  have hcard := Fintype.card_congr
    ((padParityEquiv n (-1)).trans (derangPairSignEquiv ((n + 1) / 2) (n / 2) (-1)))
  simp only [Fintype.card_sum, Fintype.card_prod, neg_neg, card_sign_subtype] at hcard
  simp only [oddPadCount_def, oddPadFinset_def, evenDerangementCount_def,
    evenDerangementFinset_def, oddDerangementCount_def, oddDerangementFinset_def]
  linarith

/-- Recurrence
$\mathfrak{d}_n^e = s (\mathfrak{d}_{n-1}^o +
(n - 2 - s)(\mathfrak{d}_{n-3}^e + \mathfrak{d}_{n-4}^e))$ for $n \ge 4$, where
$s = \lfloor (n - 1) / 2 \rfloor$. -/
theorem evenPadCount_rec {n : ℕ} (hn : 4 ≤ n) :
    evenPadCount n =
      ((n - 1) / 2) *
        (oddPadCount (n - 1) +
          (n - 2 - (n - 1) / 2) * (evenPadCount (n - 3) + evenPadCount (n - 4))) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    have hk2 : 2 ≤ k := by omega
    have hs : (k + k - 1) / 2 = k - 1 := by omega
    have hrem : k + k - 2 - (k - 1) = k - 1 := by omega
    rw [hs, hrem, evenPadCount_eq (k + k), oddPadCount_eq (k + k - 1),
      evenPadCount_eq (k + k - 3), evenPadCount_eq (k + k - 4)]
    rw [show (k + k + 1) / 2 = k by omega, show (k + k) / 2 = k by omega,
      show (k + k - 1) / 2 = k - 1 by omega, show (k + k - 1 + 1) / 2 = k by omega,
      show (k + k - 3) / 2 = k - 2 by omega, show (k + k - 3 + 1) / 2 = k - 1 by omega,
      show (k + k - 4) / 2 = k - 2 by omega, show (k + k - 4 + 1) / 2 = k - 2 by omega,
      evenDerangementCount_rec hk2, oddDerangementCount_rec hk2]
    ring
  · subst hk
    have hk2 : 2 ≤ k := by omega
    have hs : (2 * k + 1 - 1) / 2 = k := by omega
    have hrem : 2 * k + 1 - 2 - k = k - 1 := by omega
    rw [hs, hrem, evenPadCount_eq (2 * k + 1), oddPadCount_eq (2 * k + 1 - 1),
      evenPadCount_eq (2 * k + 1 - 3), evenPadCount_eq (2 * k + 1 - 4)]
    rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega,
      show (2 * k + 1 - 1) / 2 = k by omega, show (2 * k + 1 - 1 + 1) / 2 = k by omega,
      show (2 * k + 1 - 3) / 2 = k - 1 by omega, show (2 * k + 1 - 3 + 1) / 2 = k - 1 by omega,
      show (2 * k + 1 - 4) / 2 = k - 2 by omega, show (2 * k + 1 - 4 + 1) / 2 = k - 1 by omega,
      evenDerangementCount_rec (by omega : 2 ≤ k + 1),
      oddDerangementCount_rec (by omega : 2 ≤ k + 1)]
    rw [show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega,
      evenDerangementCount_rec hk2, oddDerangementCount_rec hk2]
    ring

/-- Recurrence
$\mathfrak{d}_n^o = s (\mathfrak{d}_{n-1}^e +
(n - 2 - s)(\mathfrak{d}_{n-3}^o + \mathfrak{d}_{n-4}^o))$ for $n \ge 4$, where
$s = \lfloor (n - 1) / 2 \rfloor$. -/
theorem oddPadCount_rec {n : ℕ} (hn : 4 ≤ n) :
    oddPadCount n =
      ((n - 1) / 2) *
        (evenPadCount (n - 1) +
          (n - 2 - (n - 1) / 2) * (oddPadCount (n - 3) + oddPadCount (n - 4))) := by
  have htot := padCount_rec hn
  have hev := evenPadCount_rec hn
  rw [padCount_eq_evenPadCount_add_oddPadCount n,
    padCount_eq_evenPadCount_add_oddPadCount (n - 1),
    padCount_eq_evenPadCount_add_oddPadCount (n - 3),
    padCount_eq_evenPadCount_add_oddPadCount (n - 4), hev] at htot
  simp only [mul_add] at htot ⊢
  omega

@[simp, grind =] theorem evenPadCount_four : evenPadCount 4 = 1 := by
  rw [evenPadCount_rec (by omega)]
  norm_num [oddPadCount_three, evenPadCount_one, evenPadCount_zero]
@[simp, grind =] theorem oddPadCount_four : oddPadCount 4 = 0 := by
  rw [oddPadCount_rec (by omega)]
  norm_num [evenPadCount_three, oddPadCount_one, oddPadCount_zero]
@[simp, grind =] theorem evenPadCount_five : evenPadCount 5 = 0 := by
  rw [evenPadCount_rec (by omega)]
  norm_num [oddPadCount_four, evenPadCount_two, evenPadCount_one]
@[simp, grind =] theorem oddPadCount_five : oddPadCount 5 = 2 := by
  rw [oddPadCount_rec (by omega)]
  norm_num [evenPadCount_four, oddPadCount_two, oddPadCount_one]
@[simp, grind =] theorem evenPadCount_six : evenPadCount 6 = 4 := by
  rw [evenPadCount_rec (by omega)]
  norm_num [oddPadCount_five, evenPadCount_three, evenPadCount_two]
@[simp, grind =] theorem oddPadCount_six : oddPadCount 6 = 0 := by
  rw [oddPadCount_rec (by omega)]
  norm_num [evenPadCount_five, oddPadCount_three, oddPadCount_two]
@[simp, grind =] theorem evenPadCount_seven : evenPadCount 7 = 6 := by
  rw [evenPadCount_rec (by omega)]
  norm_num [oddPadCount_six, evenPadCount_four, evenPadCount_three]
@[simp, grind =] theorem oddPadCount_seven : oddPadCount 7 = 12 := by
  rw [oddPadCount_rec (by omega)]
  norm_num [evenPadCount_six, oddPadCount_four, oddPadCount_three]
@[simp, grind =] theorem evenPadCount_eight : evenPadCount 8 = 45 := by
  rw [evenPadCount_rec (by omega)]
  norm_num [oddPadCount_seven, evenPadCount_five, evenPadCount_four]
@[simp, grind =] theorem oddPadCount_eight : oddPadCount 8 = 36 := by
  rw [oddPadCount_rec (by omega)]
  norm_num [evenPadCount_seven, oddPadCount_five, oddPadCount_four]
@[simp, grind =] theorem evenPadCount_nine : evenPadCount 9 = 192 := by
  rw [evenPadCount_rec (by omega)]
  norm_num [oddPadCount_eight, evenPadCount_six, evenPadCount_five]
@[simp, grind =] theorem oddPadCount_nine : oddPadCount 9 = 204 := by
  rw [oddPadCount_rec (by omega)]
  norm_num [evenPadCount_eight, oddPadCount_six, oddPadCount_five]
@[simp, grind =] theorem evenPadCount_ten : evenPadCount 10 = 976 := by
  rw [evenPadCount_rec (by omega)]
  norm_num [oddPadCount_nine, evenPadCount_seven, evenPadCount_six]
@[simp, grind =] theorem oddPadCount_ten : oddPadCount 10 = 960 := by
  rw [oddPadCount_rec (by omega)]
  norm_num [evenPadCount_nine, oddPadCount_seven, oddPadCount_six]

end Papers.arxiv_2101_09125
