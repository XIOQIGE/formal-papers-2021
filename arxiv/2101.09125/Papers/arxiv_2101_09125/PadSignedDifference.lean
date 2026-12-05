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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2101_09125.ExceptionalDerangement
public import Papers.arxiv_2101_09125.ParityAlternatingDerangement

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exceptional PADs, Signed PAD Difference, and Exponential Generating Function

This module formalizes exceptional parity alternating derangements $\mathcal{X}_n$, the
sign-reversing involution $F_n$ on $\mathfrak{D}_n \setminus \mathcal{X}_n$, the closed signed-count
formulas for $\mathfrak{f}_n = \mathfrak{d}_n^e - \mathfrak{d}_n^o$, and the exponential generating
function of $\mathfrak{f}_n$ from Section 3 (Definition 3.6, Example 3.7, Remark 3.8, Proposition
3.10, Table 7, and Theorem 3.11) of Frether Getachew Kebede and Fanja Rakotondrajao, *Parity
alternating permutations starting with an odd integer* (`arXiv:2101.09125v1`), under standard Lean
axioms.

## Main declarations

- **Exceptional PADs $\mathcal{X}_n$ and Example 3.7 (Definition 3.6, Example 3.7, Remark 3.8)**:
  `exceptionalPadFinset`, `exceptionalPadFinset_def`, `card_exceptionalPadFinset`,
  `card_exceptionalPadFinset_eight`, `exceptionalPadFinset_eight_eq`,
  `mem_exceptionalPadFinset_iff_padSplitEquiv`, and
  `mem_padFinset_and_sign_of_mem_exceptionalPadFinset`.
- **Sign-reversing involution $F_n$ and signed PAD difference (Proposition 3.10, Table 7)**:
  `padBbnInvolutionEquiv`, `padBbnInvolutionEquiv_apply_apply`, `sign_padBbnInvolutionEquiv`,
  `padBbnEvenOddEquiv`, `exists_mem_padFinset_sdiff_snd_mem_exceptional_eight`,
  `exists_mem_padFinset_sdiff_fst_mem_exceptional_nine`,
  `evenPadCount_sub_oddPadCount_eq_sign_mul_card`, `evenPadCount_sub_oddPadCount`,
  `evenPadCount_sub_oddPadCount_eq_ceil_mul_floor`, and Table 7 values
  (`padDiff_zero`, ..., `padDiff_twelve`).
- **Exponential generating function of $\mathfrak{f}_n$ (Theorem 3.11)**: `hasSum_padDiff` and
  `tsum_padDiff`
  ($\sum_{n \ge 0} \mathfrak{f}_n \frac{x^n}{n!} =
  \frac{e^x}{8} + \frac{e^{-x}}{8}(2x^2 + 6x + 7)$).

## Source correspondence

- `main.tex`, Section 3 (lines 461--545):
  - Lines 461--467 (Definition 3.6): `exceptionalPadFinset`, `card_exceptionalPadFinset`,
    `mem_exceptionalPadFinset_iff_padSplitEquiv`.
  - Lines 469--476 (Example 3.7): `exceptionalPadFinset_eight_eq`,
    `card_exceptionalPadFinset_eight`.
  - Lines 477--479 (Remark 3.8): `mem_padFinset_and_sign_of_mem_exceptionalPadFinset`.
  - Lines 492--518 (Proposition 3.10 ``, `` and Table 7
    ``): `padBbnInvolutionEquiv`, `padBbnInvolutionEquiv_apply_apply`,
    `sign_padBbnInvolutionEquiv`, `padBbnEvenOddEquiv`,
    `evenPadCount_sub_oddPadCount_eq_sign_mul_card`, `evenPadCount_sub_oddPadCount`,
    `evenPadCount_sub_oddPadCount_eq_ceil_mul_floor`, `padDiff_zero`..`padDiff_twelve`.
  - Lines 522--545 (Theorem 3.11): `hasSum_padDiff`, `tsum_padDiff`.

## Formalization Notes

- In `arXiv:2101.09125v1` (proof of Proposition 3.10 ``, `main.tex` lines 501--505),
  the sign-reversing involution $F$ on $\mathfrak{D}_n \setminus \mathcal{X}_n$ is written by cases
  on the parity of $n$ (applying $f_{\lceil n/2 \rceil}$ to $\delta_1$ when $n$ is odd and
  $f_{\lfloor n/2 \rfloor}$ to $\delta_2$ when $n$ is even). However, $\delta =
  \Phi_n^{-1}(\delta_1, \delta_2) \in \mathfrak{D}_n \setminus \mathcal{X}_n$ only ensures
  $(\delta_1, \delta_2) \notin X_{\lceil n/2 \rceil} \times X_{\lfloor n/2 \rfloor}$: for even
  $n = 8$, taking $\delta_1 = \Delta_4 \in D_4 \setminus X_4$ and $\delta_2 \in X_4$ gives
  $\delta \in \mathfrak{D}_8 \setminus \mathcal{X}_8$ with $\delta_2 \in X_4$ outside the domain of
  $f_4$ (`exists_mem_padFinset_sdiff_snd_mem_exceptional_eight`), and similarly for odd $n = 9$ one
  has elements of $\mathfrak{D}_9 \setminus \mathcal{X}_9$ with $\delta_1 \in X_5$ outside the
  domain of $f_5$ (`exists_mem_padFinset_sdiff_fst_mem_exceptional_nine`). Branching instead on
  whether $\delta_1 \notin X_{\lceil n/2 \rceil}$ or $\delta_1 \in X_{\lceil n/2 \rceil}$ (in which
  case $\delta_2 \notin X_{\lfloor n/2 \rfloor}$) yields a well-defined sign-reversing involution on
  all of $\mathfrak{D}_n \setminus \mathcal{X}_n$ (`padBbnInvolutionEquiv`), establishing the
  Proposition 3.10 formula (`evenPadCount_sub_oddPadCount_eq_ceil_mul_floor`).
-/

public section

namespace Papers.arxiv_2101_09125

open scoped Nat

/-! ### 1. Exceptional PADs $\mathcal{X}_n$ and explicit $n = 8$ cycle decomposition -/

/-- Set $\mathcal{X}_n$ of exceptional PADs over $[n]$: images under $\Phi_n^{-1}$ of pairs of
exceptional derangements in $X_{\lceil n/2 \rceil} \times X_{\lfloor n/2 \rfloor}$
(empty for $n \le 3$). -/
def exceptionalPadFinset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (exceptionalDerangementFinset ((n + 1) / 2) ×ˢ exceptionalDerangementFinset (n / 2)).map
    ⟨fun p ↦ ((papSplitMulEquiv n).symm (p.1, p.2)).1, fun p q hpq ↦ by
      have hsub : ((papSplitMulEquiv n).symm (p.1, p.2)) =
          ((papSplitMulEquiv n).symm (q.1, q.2)) := Subtype.ext hpq
      exact (papSplitMulEquiv n).symm.injective hsub⟩

theorem exceptionalPadFinset_def (n : ℕ) :
    exceptionalPadFinset n =
      (exceptionalDerangementFinset ((n + 1) / 2) ×ˢ exceptionalDerangementFinset (n / 2)).map
        ⟨fun p ↦ ((papSplitMulEquiv n).symm (p.1, p.2)).1, fun p q hpq ↦ by
          have hsub : ((papSplitMulEquiv n).symm (p.1, p.2)) =
              ((papSplitMulEquiv n).symm (q.1, q.2)) := Subtype.ext hpq
          exact (papSplitMulEquiv n).symm.injective hsub⟩ := by
  rfl

/-- Cardinality of $\mathcal{X}_n$:
$|\mathcal{X}_n| = (\lceil n/2 \rceil - 1)(\lfloor n/2 \rfloor - 1)
= \lceil (n - 2)/2 \rceil \lfloor (n - 2)/2 \rfloor$ for $n \ge 2$, and $0$ for $n \le 3$. -/
theorem card_exceptionalPadFinset (n : ℕ) :
    (exceptionalPadFinset n).card = ((n - 1) / 2) * ((n - 2) / 2) := by
  rw [exceptionalPadFinset, Finset.card_map, Finset.card_product,
    card_exceptionalDerangementFinset, card_exceptionalDerangementFinset]
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · rw [show n / 2 - 1 = 0 by omega, show (n - 2) / 2 = 0 by omega, mul_zero, mul_zero]
  · rw [show (n + 1) / 2 - 1 = (n - 1) / 2 by omega, show n / 2 - 1 = (n - 2) / 2 by omega]

/-- Cardinality evaluation $|\mathcal{X}_8| = 9$ for exceptional PADs of length $8$. -/
@[simp, grind =] theorem card_exceptionalPadFinset_eight :
    (exceptionalPadFinset 8).card = 9 := by
  rw [card_exceptionalPadFinset]

private def oddCycleEight : Fin 3 → List (Fin 8)
  | ⟨0, _⟩ => [0, 2, 6, 4]
  | ⟨1, _⟩ => [0, 4, 6, 2]
  | ⟨2, _⟩ => [0, 6, 4, 2]

private def evenCycleEight : Fin 3 → List (Fin 8)
  | ⟨0, _⟩ => [1, 3, 7, 5]
  | ⟨1, _⟩ => [1, 5, 7, 3]
  | ⟨2, _⟩ => [1, 7, 5, 3]

private lemma papSplitMulEquiv_symm_exceptionalDerangement_four (i j : Fin 3) :
    ((papSplitMulEquiv 8).symm
      (exceptionalDerangement 4 i, exceptionalDerangement 4 j)).1 =
      (oddCycleEight i).formPerm * (evenCycleEight j).formPerm := by
  apply Equiv.ext; intro x; apply Fin.ext
  rw [val_papSplitMulEquiv_symm_apply, exceptionalDerangement_def 4 i,
    exceptionalDerangement_def 4 j]
  fin_cases i <;> fin_cases j <;> fin_cases x <;> decide

/-- Explicit $9$-element disjoint $4$-cycle product representation of $\mathcal{X}_8$, matching in
$1$-based cycle notation the nine products $(1\,3\,7\,5)(2\,4\,8\,6)$ through
$(1\,7\,5\,3)(2\,8\,6\,4)$. -/
theorem exceptionalPadFinset_eight_eq :
    exceptionalPadFinset 8 =
      {([0, 2, 6, 4] : List (Fin 8)).formPerm * ([1, 3, 7, 5] : List (Fin 8)).formPerm,
       ([0, 2, 6, 4] : List (Fin 8)).formPerm * ([1, 5, 7, 3] : List (Fin 8)).formPerm,
       ([0, 2, 6, 4] : List (Fin 8)).formPerm * ([1, 7, 5, 3] : List (Fin 8)).formPerm,
       ([0, 4, 6, 2] : List (Fin 8)).formPerm * ([1, 3, 7, 5] : List (Fin 8)).formPerm,
       ([0, 4, 6, 2] : List (Fin 8)).formPerm * ([1, 5, 7, 3] : List (Fin 8)).formPerm,
       ([0, 4, 6, 2] : List (Fin 8)).formPerm * ([1, 7, 5, 3] : List (Fin 8)).formPerm,
       ([0, 6, 4, 2] : List (Fin 8)).formPerm * ([1, 3, 7, 5] : List (Fin 8)).formPerm,
       ([0, 6, 4, 2] : List (Fin 8)).formPerm * ([1, 5, 7, 3] : List (Fin 8)).formPerm,
       ([0, 6, 4, 2] : List (Fin 8)).formPerm * ([1, 7, 5, 3] : List (Fin 8)).formPerm} := by
  ext δ
  rw [exceptionalPadFinset, Finset.mem_map]
  refine Iff.trans
    (b := ∃ i j : Fin 3, (oddCycleEight i).formPerm * (evenCycleEight j).formPerm = δ) ?_ ?_
  · constructor
    · rintro ⟨⟨a, b⟩, hp, h⟩
      rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
      rcases mem_exceptionalDerangementFinset_iff.mp ha with ⟨i, rfl⟩
      rcases mem_exceptionalDerangementFinset_iff.mp hb with ⟨j, rfl⟩
      exact ⟨i, j, (papSplitMulEquiv_symm_exceptionalDerangement_four i j).symm.trans h⟩
    · rintro ⟨i, j, h⟩
      refine ⟨(exceptionalDerangement 4 i, exceptionalDerangement 4 j),
        Finset.mem_product.mpr ⟨mem_exceptionalDerangementFinset_iff.mpr ⟨i, rfl⟩,
          mem_exceptionalDerangementFinset_iff.mpr ⟨j, rfl⟩⟩, ?_⟩
      exact (papSplitMulEquiv_symm_exceptionalDerangement_four i j).trans h
  · constructor
    · rintro ⟨i, j, rfl⟩
      fin_cases i <;> fin_cases j <;>
        simp [oddCycleEight, evenCycleEight]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, ⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, ⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, ⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, ⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, ⟨2, by decide⟩, rfl⟩

/-- Componentwise characterization of $\mathcal{X}_n$ under $\Phi_n$: a PAD $\delta \in
\mathfrak{D}_n$ belongs to $\mathcal{X}_n$ iff its two components under `padSplitEquiv n` belong to
$X_{\lceil n/2 \rceil}$ and $X_{\lfloor n/2 \rfloor}$. -/
theorem mem_exceptionalPadFinset_iff_padSplitEquiv {n : ℕ} (δ : padFinset n) :
    δ.1 ∈ exceptionalPadFinset n ↔
      (padSplitEquiv n δ).1.1 ∈ exceptionalDerangementFinset ((n + 1) / 2) ∧
        (padSplitEquiv n δ).2.1 ∈ exceptionalDerangementFinset (n / 2) := by
  rw [exceptionalPadFinset, Finset.mem_map]
  constructor
  · rintro ⟨⟨ε₁, ε₂⟩, hmem, heq⟩
    rw [Finset.mem_product] at hmem
    have happ : papSplitMulEquiv n ⟨δ.1, (mem_padFinset_iff.mp δ.2).1⟩ = (ε₁, ε₂) := by
      have hsymm : (papSplitMulEquiv n).symm (ε₁, ε₂) = ⟨δ.1, (mem_padFinset_iff.mp δ.2).1⟩ :=
        Subtype.ext heq
      rw [← hsymm, (papSplitMulEquiv n).apply_symm_apply]
    rw [coe_fst_padSplitEquiv_apply, coe_snd_padSplitEquiv_apply, happ]
    exact hmem
  · rintro ⟨h1, h2⟩
    refine ⟨((padSplitEquiv n δ).1.1, (padSplitEquiv n δ).2.1), Finset.mem_product.mpr ⟨h1, h2⟩, ?_⟩
    exact congrArg Subtype.val ((padSplitEquiv n).symm_apply_apply δ)

/-- Every element of $\mathcal{X}_n$ is a PAD with sign $(-1)^n$. -/
theorem mem_padFinset_and_sign_of_mem_exceptionalPadFinset {n : ℕ}
    {δ : Equiv.Perm (Fin n)} (hδ : δ ∈ exceptionalPadFinset n) :
    δ ∈ padFinset n ∧ Equiv.Perm.sign δ = (-1 : ℤˣ) ^ n := by
  rw [exceptionalPadFinset, Finset.mem_map] at hδ
  rcases hδ with ⟨⟨δ₁, δ₂⟩, hmem, rfl⟩
  rw [Finset.mem_product] at hmem
  rcases mem_exceptionalDerangementFinset_iff.mp hmem.1 with ⟨i₁, rfl⟩
  rcases mem_exceptionalDerangementFinset_iff.mp hmem.2 with ⟨i₂, rfl⟩
  have hd₁ := exceptionalDerangement_mem_derangementFinset ((n + 1) / 2) i₁
  have hd₂ := exceptionalDerangement_mem_derangementFinset (n / 2) i₂
  refine ⟨mem_padFinset_iff.mpr ⟨((papSplitMulEquiv n).symm _).2,
    mem_derangements_papSplitMulEquiv_symm_iff.mpr
      ⟨mem_derangementFinset_iff.mp hd₁, mem_derangementFinset_iff.mp hd₂⟩⟩, ?_⟩
  change Equiv.Perm.sign (((papSplitMulEquiv n).symm
    (exceptionalDerangement ((n + 1) / 2) i₁, exceptionalDerangement (n / 2) i₂)).1) =
    (-1 : ℤˣ) ^ n
  rw [sign_papSplitMulEquiv_symm, sign_exceptionalDerangement, sign_exceptionalDerangement,
    ← pow_add]
  have hge4 : 4 ≤ n := by have := i₁.isLt; have := i₂.isLt; omega
  rw [show (n + 1) / 2 - 1 + (n / 2 - 1) = n - 2 by omega]
  conv_rhs => rw [show n = (n - 2) + 2 by omega, pow_add, neg_one_sq, mul_one]

/-! ### 2. Sign-reversing involution $F_n$ and signed PAD difference $\mathfrak{f}_n$ -/

private def pairBbnFun {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (q : {p : derangementFinset a × derangementFinset b //
      ¬ (p.1.1 ∈ exceptionalDerangementFinset a ∧ p.2.1 ∈ exceptionalDerangementFinset b)}) :
    {p : derangementFinset a × derangementFinset b //
      ¬ (p.1.1 ∈ exceptionalDerangementFinset a ∧ p.2.1 ∈ exceptionalDerangementFinset b)} :=
  if h1 : q.1.1.1 ∈ exceptionalDerangementFinset a then
    have h2 : q.1.2.1 ∉ exceptionalDerangementFinset b := fun h2_in ↦ q.2 ⟨h1, h2_in⟩
    let d₂' := bbnInvolutionEquiv hb ⟨q.1.2.1, Finset.mem_sdiff.mpr ⟨q.1.2.2, h2⟩⟩
    ⟨(q.1.1, ⟨d₂'.1, (Finset.mem_sdiff.mp d₂'.2).1⟩),
      fun h ↦ (Finset.mem_sdiff.mp d₂'.2).2 h.2⟩
  else
    let d₁' := bbnInvolutionEquiv ha ⟨q.1.1.1, Finset.mem_sdiff.mpr ⟨q.1.1.2, h1⟩⟩
    ⟨(⟨d₁'.1, (Finset.mem_sdiff.mp d₁'.2).1⟩, q.1.2),
      fun h ↦ (Finset.mem_sdiff.mp d₁'.2).2 h.1⟩

private lemma pairBbnFun_involutive {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Function.Involutive (pairBbnFun ha hb) := by
  intro q
  by_cases h1 : q.1.1.1 ∈ exceptionalDerangementFinset a
  · simp only [pairBbnFun, h1, ↓reduceDIte]
    apply Subtype.ext; dsimp only; refine Prod.ext rfl (Subtype.ext ?_)
    dsimp only; exact congrArg Subtype.val (bbnInvolutionEquiv_apply_apply hb _)
  · have h1' : (bbnInvolutionEquiv ha ⟨q.1.1.1, Finset.mem_sdiff.mpr ⟨q.1.1.2, h1⟩⟩).1 ∉
        exceptionalDerangementFinset a :=
      (Finset.mem_sdiff.mp (bbnInvolutionEquiv ha _).2).2
    simp only [pairBbnFun, h1, h1', ↓reduceDIte]
    apply Subtype.ext; dsimp only; refine Prod.ext (Subtype.ext ?_) rfl
    dsimp only; exact congrArg Subtype.val (bbnInvolutionEquiv_apply_apply ha _)

private def pairBbnEquiv {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    {p : derangementFinset a × derangementFinset b //
      ¬ (p.1.1 ∈ exceptionalDerangementFinset a ∧ p.2.1 ∈ exceptionalDerangementFinset b)} ≃
    {p : derangementFinset a × derangementFinset b //
      ¬ (p.1.1 ∈ exceptionalDerangementFinset a ∧ p.2.1 ∈ exceptionalDerangementFinset b)} where
  toFun := pairBbnFun ha hb
  invFun := pairBbnFun ha hb
  left_inv := pairBbnFun_involutive ha hb
  right_inv := pairBbnFun_involutive ha hb

private def padSdiffSplitEquiv (n : ℕ) :
    ↥(padFinset n \ exceptionalPadFinset n) ≃
      {p : derangementFinset ((n + 1) / 2) × derangementFinset (n / 2) //
        ¬ (p.1.1 ∈ exceptionalDerangementFinset ((n + 1) / 2) ∧
          p.2.1 ∈ exceptionalDerangementFinset (n / 2))} where
  toFun x :=
    let δ : padFinset n := ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
    ⟨padSplitEquiv n δ, fun h ↦
      (Finset.mem_sdiff.mp x.2).2 ((mem_exceptionalPadFinset_iff_padSplitEquiv δ).mpr h)⟩
  invFun q :=
    let δ := (padSplitEquiv n).symm q.1
    ⟨δ.1, Finset.mem_sdiff.mpr ⟨δ.2, fun hmem ↦ by
      have h := (mem_exceptionalPadFinset_iff_padSplitEquiv δ).mp hmem
      rw [(padSplitEquiv n).apply_symm_apply] at h; exact q.2 h⟩⟩
  left_inv x := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val
      ((padSplitEquiv n).symm_apply_apply ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
  right_inv q := by
    apply Subtype.ext; dsimp only; exact (padSplitEquiv n).apply_symm_apply q.1

/-- Sign-reversing involution $F_n : (\mathfrak{D}_n \setminus \mathcal{X}_n) \simeq
(\mathfrak{D}_n \setminus \mathcal{X}_n)$ for $n \ge 4$, applying $f_{\lceil n/2 \rceil}$ to the
first component $\delta_1$ of $\Phi_n(\delta)$ when $\delta_1 \notin X_{\lceil n/2 \rceil}$, and
applying $f_{\lfloor n/2 \rfloor}$ to $\delta_2$ when $\delta_1 \in X_{\lceil n/2 \rceil}$
(so $\delta_2 \notin X_{\lfloor n/2 \rfloor}$). -/
def padBbnInvolutionEquiv {n : ℕ} (hn : 4 ≤ n) :
    ↥(padFinset n \ exceptionalPadFinset n) ≃
      ↥(padFinset n \ exceptionalPadFinset n) :=
  (padSdiffSplitEquiv n).trans <|
    (pairBbnEquiv (by omega) (by omega)).trans (padSdiffSplitEquiv n).symm

/-- `padBbnInvolutionEquiv` is an involution on $\mathfrak{D}_n \setminus \mathcal{X}_n$. -/
@[simp, grind =] theorem padBbnInvolutionEquiv_apply_apply {n : ℕ} (hn : 4 ≤ n)
    (x : ↥(padFinset n \ exceptionalPadFinset n)) :
    padBbnInvolutionEquiv hn (padBbnInvolutionEquiv hn x) = x := by
  simp only [padBbnInvolutionEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hinv : pairBbnEquiv (a := (n + 1) / 2) (b := n / 2) (by omega) (by omega)
      (pairBbnEquiv (by omega) (by omega) (padSdiffSplitEquiv n x)) = padSdiffSplitEquiv n x :=
    pairBbnFun_involutive (by omega) (by omega) (padSdiffSplitEquiv n x)
  rw [hinv, (padSdiffSplitEquiv n).symm_apply_apply]

/-- `padBbnInvolutionEquiv` reverses the sign of every non-exceptional PAD. -/
@[grind =] theorem sign_padBbnInvolutionEquiv {n : ℕ} (hn : 4 ≤ n)
    (x : ↥(padFinset n \ exceptionalPadFinset n)) :
    Equiv.Perm.sign (padBbnInvolutionEquiv hn x).1 = -Equiv.Perm.sign x.1 := by
  set q := padSdiffSplitEquiv n x
  have hsign_x : Equiv.Perm.sign x.1 = Equiv.Perm.sign q.1.1.1 * Equiv.Perm.sign q.1.2.1 := by
    have h := sign_padSplitEquiv_symm n q.1.1 q.1.2
    have hinv : (((padSplitEquiv n).symm q.1 : padFinset n) : Equiv.Perm (Fin n)) = x.1 :=
      congrArg Subtype.val ((padSdiffSplitEquiv n).symm_apply_apply x)
    rwa [hinv] at h
  change Equiv.Perm.sign (((padSplitEquiv n).symm
    (pairBbnFun (by omega) (by omega) q).1 : padFinset n) : Equiv.Perm (Fin n)) =
      -Equiv.Perm.sign x.1
  by_cases h1 : q.1.1.1 ∈ exceptionalDerangementFinset ((n + 1) / 2)
  · simp only [pairBbnFun, h1, ↓reduceDIte, sign_padSplitEquiv_symm]
    rw [sign_bbnInvolutionEquiv, hsign_x, mul_neg]
  · simp only [pairBbnFun, h1, ↓reduceDIte, sign_padSplitEquiv_symm]
    rw [sign_bbnInvolutionEquiv, hsign_x, neg_mul]

/-- Bijection between even and odd non-exceptional PADs in $\mathfrak{D}_n \setminus \mathcal{X}_n$
($n \ge 4$) induced by `padBbnInvolutionEquiv`. -/
def padBbnEvenOddEquiv {n : ℕ} (hn : 4 ≤ n) :
    {x : ↥(padFinset n \ exceptionalPadFinset n) // Equiv.Perm.sign x.1 = 1} ≃
      {x : ↥(padFinset n \ exceptionalPadFinset n) // Equiv.Perm.sign x.1 = -1} where
  toFun x := ⟨padBbnInvolutionEquiv hn x.1, by rw [sign_padBbnInvolutionEquiv, x.2]⟩
  invFun x := ⟨padBbnInvolutionEquiv hn x.1, by rw [sign_padBbnInvolutionEquiv, x.2, neg_neg]⟩
  left_inv x := Subtype.ext (padBbnInvolutionEquiv_apply_apply hn x.1)
  right_inv x := Subtype.ext (padBbnInvolutionEquiv_apply_apply hn x.1)

private lemma pairSwapFour_mem_and_sign :
    Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 ∈ derangementFinset 4 ∧
      Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) = 1 := by
  refine ⟨mem_derangementFinset_iff.mpr fun x ↦ by fin_cases x <;> decide, ?_⟩
  rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  decide

/-- For even $n = 8$, there exists $\delta \in \mathfrak{D}_8 \setminus \mathcal{X}_8$ whose second
component $\delta_2$ under $\Phi_8$ belongs to $X_4$ (hence lies outside the domain
$D_4 \setminus X_4$ of $f_4$), showing why `padBbnInvolutionEquiv` branches on membership in
$X_{\lceil n/2 \rceil}$ rather than on the parity of $n$. -/
theorem exists_mem_padFinset_sdiff_snd_mem_exceptional_eight :
    ∃ δ : padFinset 8, δ.1 ∉ exceptionalPadFinset 8 ∧
      (padSplitEquiv 8 δ).2.1 ∈ exceptionalDerangementFinset 4 := by
  let δ₁ : derangementFinset 4 := ⟨_, pairSwapFour_mem_and_sign.1⟩
  let δ₂ : derangementFinset 4 :=
    ⟨exceptionalDerangement 4 ⟨0, by decide⟩, exceptionalDerangement_mem_derangementFinset 4 _⟩
  refine ⟨(padSplitEquiv 8).symm (δ₁, δ₂), fun hmem ↦ ?_, ?_⟩
  · have hsplit := (mem_exceptionalPadFinset_iff_padSplitEquiv _).mp hmem
    rw [(padSplitEquiv 8).apply_symm_apply] at hsplit
    rcases mem_exceptionalDerangementFinset_iff.mp hsplit.1 with ⟨i, hi⟩
    have hs1 : Equiv.Perm.sign (exceptionalDerangement 4 i) = -1 :=
      (sign_exceptionalDerangement 4 i).trans (by decide)
    exact absurd (hs1.symm.trans ((congrArg Equiv.Perm.sign hi).trans pairSwapFour_mem_and_sign.2))
      (by decide)
  · rw [(padSplitEquiv 8).apply_symm_apply]
    exact mem_exceptionalDerangementFinset_iff.mpr ⟨_, rfl⟩

/-- For odd $n = 9$, there exists $\delta \in \mathfrak{D}_9 \setminus \mathcal{X}_9$ whose first
component $\delta_1$ under $\Phi_9$ belongs to $X_5$ (hence lies outside the domain
$D_5 \setminus X_5$ of $f_5$). -/
theorem exists_mem_padFinset_sdiff_fst_mem_exceptional_nine :
    ∃ δ : padFinset 9, δ.1 ∉ exceptionalPadFinset 9 ∧
      (padSplitEquiv 9 δ).1.1 ∈ exceptionalDerangementFinset 5 := by
  let δ₁ : derangementFinset 5 :=
    ⟨exceptionalDerangement 5 ⟨0, by decide⟩, exceptionalDerangement_mem_derangementFinset 5 _⟩
  let δ₂ : derangementFinset 4 := ⟨_, pairSwapFour_mem_and_sign.1⟩
  refine ⟨(padSplitEquiv 9).symm (δ₁, δ₂), fun hmem ↦ ?_, ?_⟩
  · have hsplit := (mem_exceptionalPadFinset_iff_padSplitEquiv _).mp hmem
    rw [(padSplitEquiv 9).apply_symm_apply] at hsplit
    rcases mem_exceptionalDerangementFinset_iff.mp hsplit.2 with ⟨i, hi⟩
    have hs1 : Equiv.Perm.sign (exceptionalDerangement 4 i) = -1 :=
      (sign_exceptionalDerangement 4 i).trans (by decide)
    exact absurd (hs1.symm.trans ((congrArg Equiv.Perm.sign hi).trans pairSwapFour_mem_and_sign.2))
      (by decide)
  · rw [(padSplitEquiv 9).apply_symm_apply]
    exact mem_exceptionalDerangementFinset_iff.mpr ⟨_, rfl⟩

/-- For every $n \ge 1$, the signed difference $\mathfrak{f}_n = \mathfrak{d}_n^e -
\mathfrak{d}_n^o$ equals $(-1)^n |\mathcal{X}_n|$, proved bijectively by cancelling
$\mathfrak{D}_n \setminus \mathcal{X}_n$ via `padBbnEvenOddEquiv` (`padBbnInvolutionEquiv`) and
counting $\mathcal{X}_n$ with sign $(-1)^n$. -/
theorem evenPadCount_sub_oddPadCount_eq_sign_mul_card {n : ℕ} (hn : 1 ≤ n) :
    (evenPadCount n : ℤ) - (oddPadCount n : ℤ) =
      (-1 : ℤ) ^ n * ((exceptionalPadFinset n).card : ℤ) := by
  rcases Nat.lt_or_ge n 4 with hlt | hn4
  · have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl <;>
      simp [card_exceptionalPadFinset]
  · have hsub : exceptionalPadFinset n ⊆ padFinset n :=
      fun _ hx ↦ (mem_padFinset_and_sign_of_mem_exceptionalPadFinset hx).1
    have hsign : ∀ x ∈ exceptionalPadFinset n, Equiv.Perm.sign x = (-1 : ℤˣ) ^ n :=
      fun _ hx ↦ (mem_padFinset_and_sign_of_mem_exceptionalPadFinset hx).2
    rw [evenPadCount_def, evenPadFinset_def, oddPadCount_def, oddPadFinset_def]
    exact filter_sign_card_sub_eq_of_sdiff_equiv (padFinset n) (exceptionalPadFinset n)
      hsub n hsign (padBbnEvenOddEquiv hn4)

/-- Signed difference $\mathfrak{f}_n = \mathfrak{d}_n^e - \mathfrak{d}_n^o$ in natural-number
division form (with $\mathfrak{f}_0 = 1$ and $\mathfrak{f}_n = (-1)^n \lfloor (n - 1)/2 \rfloor
\lfloor (n - 2)/2 \rfloor$ for $n \ge 1$). -/
theorem evenPadCount_sub_oddPadCount (n : ℕ) :
    (evenPadCount n : ℤ) - (oddPadCount n : ℤ) =
      if n = 0 then 1 else (-1 : ℤ) ^ n * (((n - 1) / 2 : ℕ) : ℤ) * (((n - 2) / 2 : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right_iff.mpr (by omega),
      evenPadCount_sub_oddPadCount_eq_sign_mul_card hn, card_exceptionalPadFinset]
    push_cast
    ring

/-- Uniform rational ceiling-floor formula for $\mathfrak{f}_n = \mathfrak{d}_n^e -
\mathfrak{d}_n^o$ valid for all $n \in \mathbb{N}$ (including $n = 0$):
$$\mathfrak{f}_n = (-1)^{n-2} \left\lceil \frac{n - 2}{2} \right\rceil
\left\lfloor \frac{n - 2}{2} \right\rfloor.$$ -/
theorem evenPadCount_sub_oddPadCount_eq_ceil_mul_floor (n : ℕ) :
    (evenPadCount n : ℤ) - (oddPadCount n : ℤ) =
      Units.val ((-1 : ℤˣ) ^ ((n : ℤ) - 2)) * ⌈(((n : ℤ) - 2 : ℚ) / 2)⌉ *
        ⌊(((n : ℤ) - 2 : ℚ) / 2)⌋ := by
  have hunit : Units.val ((-1 : ℤˣ) ^ ((n : ℤ) - 2)) = (-1 : ℤ) ^ n := by
    have hz : ((-1 : ℤˣ) ^ ((n : ℤ) - 2)) = (-1 : ℤˣ) ^ n := by
      rw [sub_eq_add_neg, zpow_add, zpow_natCast]
      have hneg2 : ((-1 : ℤˣ) ^ (-2 : ℤ) : ℤˣ) = 1 := by decide
      rw [hneg2, mul_one]
    rw [hz, Units.val_pow_eq_pow_val]; rfl
  rw [hunit, evenPadCount_sub_oddPadCount]
  rcases n with _ | _ | m
  · norm_num
  · have hc : ⌈(((1 : ℕ) : ℤ) - 2 : ℚ) / 2⌉ = 0 :=
      Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hc]; simp
  · rw [ite_eq_right_iff.mpr (by omega)]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hq : ((((k + k + 2 : ℕ) : ℤ) - 2 : ℚ) / 2) = (k : ℚ) := by push_cast; ring
      have hd1 : (k + k + 2 - 1) / 2 = k := by omega
      have hd2 : (k + k + 2 - 2) / 2 = k := by omega
      rw [hq, hd1, hd2, Int.ceil_natCast, Int.floor_natCast]
    · have hq : ((((2 * k + 1 + 2 : ℕ) : ℤ) - 2 : ℚ) / 2) = (k : ℚ) + 1 / 2 := by
        push_cast; ring
      have hc : ⌈(k : ℚ) + 1 / 2⌉ = (k : ℤ) + 1 :=
        Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hf : ⌊(k : ℚ) + 1 / 2⌋ = (k : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hd1 : (2 * k + 1 + 2 - 1) / 2 = k + 1 := by omega
      have hd2 : (2 * k + 1 + 2 - 2) / 2 = k := by omega
      rw [hq, hc, hf, hd1, hd2]
      push_cast; ring

theorem padDiff_zero : (evenPadCount 0 : ℤ) - oddPadCount 0 = 1 := by simp
theorem padDiff_one : (evenPadCount 1 : ℤ) - oddPadCount 1 = 0 := by simp
theorem padDiff_two : (evenPadCount 2 : ℤ) - oddPadCount 2 = 0 := by simp
theorem padDiff_three : (evenPadCount 3 : ℤ) - oddPadCount 3 = 0 := by simp
theorem padDiff_four : (evenPadCount 4 : ℤ) - oddPadCount 4 = 1 := by simp
theorem padDiff_five : (evenPadCount 5 : ℤ) - oddPadCount 5 = -2 := by simp
theorem padDiff_six : (evenPadCount 6 : ℤ) - oddPadCount 6 = 4 := by simp
theorem padDiff_seven : (evenPadCount 7 : ℤ) - oddPadCount 7 = -6 := by
  rw [evenPadCount_seven, oddPadCount_seven]; norm_num
theorem padDiff_eight : (evenPadCount 8 : ℤ) - oddPadCount 8 = 9 := by
  rw [evenPadCount_eight, oddPadCount_eight]; norm_num
theorem padDiff_nine : (evenPadCount 9 : ℤ) - oddPadCount 9 = -12 := by
  rw [evenPadCount_nine, oddPadCount_nine]; norm_num
theorem padDiff_ten : (evenPadCount 10 : ℤ) - oddPadCount 10 = 16 := by
  rw [evenPadCount_ten, oddPadCount_ten]; norm_num
theorem padDiff_eleven : (evenPadCount 11 : ℤ) - oddPadCount 11 = -20 := by
  rw [evenPadCount_sub_oddPadCount]; norm_num
theorem padDiff_twelve : (evenPadCount 12 : ℤ) - oddPadCount 12 = 25 := by
  rw [evenPadCount_sub_oddPadCount]; norm_num

/-! ### 3. Exponential generating function of $\mathfrak{f}_n$ -/

private lemma padDiff_real_coeff (n : ℕ) :
    ((evenPadCount n : ℝ) - (oddPadCount n : ℝ)) =
      (1 : ℝ) / 8 +
        (-1 : ℝ) ^ n * (2 * (n : ℝ) * ((n : ℝ) - 1) - 6 * (n : ℝ) + 7) / 8 := by
  have hz : ((evenPadCount n : ℝ) - (oddPadCount n : ℝ)) =
      (((if n = 0 then (1 : ℤ)
        else (-1 : ℤ) ^ n * (((n - 1) / 2 : ℕ) : ℤ) * (((n - 2) / 2 : ℕ) : ℤ)) : ℤ) : ℝ) := by
    exact_mod_cast evenPadCount_sub_oddPadCount n
  rw [hz]
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h1 : (n - 1) / 2 = m - 1 := by omega
      have h2 : (n - 2) / 2 = m - 1 := by omega
      have hm1 : 1 ≤ m := by omega
      have hpow : (-1 : ℝ) ^ n = 1 := by rw [hm, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hcast : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : n = 2 * m)
      have hmcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        have := Nat.cast_sub hm1 (R := ℝ); simpa using this
      rw [h1, h2]
      push_cast
      rw [hpow, hmcast, hcast]
      ring
    · have h1 : (n - 1) / 2 = m := by omega
      have h2 : (n - 2) / 2 = m - 1 := by omega
      have hm1 : 1 ≤ m := by omega
      have hpow : (-1 : ℝ) ^ n = -1 := by
        rw [hm, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      have hcast : (n : ℝ) = 2 * (m : ℝ) + 1 := by
        exact_mod_cast (by omega : n = 2 * m + 1)
      have hmcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        have := Nat.cast_sub hm1 (R := ℝ); simpa using this
      rw [h1, h2]
      push_cast
      rw [hpow, hmcast, hcast]
      ring

private lemma real_hasSum_exp (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma hasSum_exp_neg_mul_x_sq (x : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * (-x) ^ n / (n ! : ℝ))
      (x ^ 2 * Real.exp (-x)) := by
  have hexp := real_hasSum_exp (-x)
  have hterm : (fun k : ℕ ↦ (k + 2 : ℝ) * ((k + 2 : ℝ) - 1) * (-x) ^ (k + 2) / ((k + 2)! : ℝ)) =
      (fun k : ℕ ↦ x ^ 2 * ((-x) ^ k / (k ! : ℝ))) := by
    ext k
    rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [pow_succ (-x) (k + 1), pow_succ (-x) k]
    field_simp [hk1, hk2, hkf]
    ring
  have hmul := hexp.mul_left (x ^ 2)
  rw [← hterm] at hmul
  have h01 : ∑ i ∈ Finset.range 2, (i : ℝ) * ((i : ℝ) - 1) * (-x) ^ i / (i ! : ℝ) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  rw [← hasSum_nat_add_iff' 2]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  simpa [h01] using hmul

private lemma hasSum_exp_neg_mul_x (x : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (-x) ^ n / (n ! : ℝ))
      ((-x) * Real.exp (-x)) := by
  have hexp := real_hasSum_exp (-x)
  have hterm : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (-x) ^ (k + 1) / ((k + 1)! : ℝ)) =
      (fun k : ℕ ↦ (-x) * ((-x) ^ k / (k ! : ℝ))) := by
    ext k
    rw [Nat.factorial_succ k]
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [pow_succ (-x) k]
    field_simp [hk1, hkf]
  have hmul := hexp.mul_left (-x)
  rw [← hterm] at hmul
  rw [← hasSum_nat_add_iff' 1]
  simpa using hmul

/-- Exponential generating function of $\mathfrak{f}_n = \mathfrak{d}_n^e - \mathfrak{d}_n^o$:
$$\sum_{n \ge 0} \mathfrak{f}_n \frac{x^n}{n!} =
\frac{e^x}{8} + \frac{e^{-x}}{8}(2x^2 + 6x + 7).$$ -/
theorem hasSum_padDiff (x : ℝ) :
    HasSum (fun n : ℕ ↦ ((evenPadCount n : ℝ) - (oddPadCount n : ℝ)) * x ^ n / (n ! : ℝ))
      (Real.exp x / 8 + Real.exp (-x) / 8 * (2 * x ^ 2 + 6 * x + 7)) := by
  have h0 := (real_hasSum_exp x).div_const 8
  have h1 := ((hasSum_exp_neg_mul_x_sq x).mul_left (2 : ℝ)).div_const 8
  have h2 := ((hasSum_exp_neg_mul_x x).mul_left (6 : ℝ)).div_const 8
  have h3 := ((real_hasSum_exp (-x)).mul_left (7 : ℝ)).div_const 8
  have hcomb := h0.add ((h1.sub h2).add h3)
  have hrhs :
      Real.exp x / 8 +
          ((2 * (x ^ 2 * Real.exp (-x)) / 8 - 6 * ((-x) * Real.exp (-x)) / 8) +
            7 * Real.exp (-x) / 8) =
        Real.exp x / 8 + Real.exp (-x) / 8 * (2 * x ^ 2 + 6 * x + 7) := by
    ring
  rw [hrhs] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  rw [padDiff_real_coeff]
  have hnx : (-x) ^ n = (-1 : ℝ) ^ n * x ^ n := by rw [← mul_pow, neg_one_mul]
  rw [hnx]
  ring

/-- `tsum` form of the exponential generating function of $\mathfrak{f}_n = \mathfrak{d}_n^e -
\mathfrak{d}_n^o$. -/
theorem tsum_padDiff (x : ℝ) :
    ∑' n : ℕ, ((evenPadCount n : ℝ) - (oddPadCount n : ℝ)) * x ^ n / (n ! : ℝ) =
      Real.exp x / 8 + Real.exp (-x) / 8 * (2 * x ^ 2 + 6 * x + 7) :=
  (hasSum_padDiff x).tsum_eq

end Papers.arxiv_2101_09125
