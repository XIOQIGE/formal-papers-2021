module

/- Source paper attribution (adapted work):
   Adapted from: Michal Boczek, Ondrej Hutník, Marek Kaluszka,
   "Choquet-Sugeno-like operator based on relation and conditional aggregation operators",
   arXiv:2102.00064 (v1), https://arxiv.org/abs/2102.00064.
   Copyright (c) 2021 Michal Boczek, Ondrej Hutník, Marek Kaluszka,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2102_00064.Dissimilarity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coincidence and $t$-Level-Set Representations for $\mathfrak{C}_\mu^{\circ,\delta}$

This module formalizes the second half of Section 4 ("Connection with
$\mathfrak{C}^{\circ,\delta}_\mu$") of Boczek, Hutník, and Kaluszka,
*Choquet-Sugeno-like operator based on relation and conditional aggregation operators*
(`arXiv:2102.00064v1`), under standard Lean axioms:

- coincidence characterizations on spaces of cardinality at least $3$
  (`dissim_subadd_of_csChainDissimOp_eq_fCDissim`, `csChainDissimOp_eq_fCDissim_of_zero_left`,
  `csChainDissimOp_eq_fCDissim_iff`), together with the `Fin 3` sharpness counterexample under
  $0 \circ 0 = 0$ alone (`counterexample_tw413_zero_zero`) and the unit-interval corollaries for
  the $d$-Choquet (`csChainDissimOp_mul_eq_dChoquetOp_iff`) and $\circ$-based Choquet-like
  (`csChainDissimOp_abs_eq_fCDissimAbs_iff`) integrals;
- $t$-level-set representations of $\mathfrak{C}_\mu^{\circ,\delta}(f)$
  (`fCDissim_eq_sum_levelSet`, `fCDissim_eq_sum_levelSet_of_injective`,
  `fCDissim_eq_sum_levelSet_of_strictMono`, `fCDissim_eq_sum_levelSet_of_strictAnti`) and the
  two-point sharpness example when $0 \circ a = 0$ fails (`ex411_levelSet_ne`).

## Main declarations

- `dissim_subadd_of_csChainDissimOp_eq_fCDissim`, `csChainDissimOp_eq_fCDissim_of_zero_left`,
  `csChainDissimOp_eq_fCDissim_iff`, `counterexample_tw413_zero_zero`: coincidence
  characterizations and sharpness counterexample for $|X| \ge 3$.
- `csChainDissimOp_mul_eq_dChoquetOp_iff`, `csChainDissimOp_abs_eq_fCDissimAbs_iff`:
  corollaries for the $d$-Choquet and $\circ$-based discrete Choquet-like integrals.
- `fCDissim_eq_sum_levelSet`, `fCDissim_eq_sum_levelSet_of_injective`, `ex411_levelSet_ne`:
  $t$-level-set representation and sharpness example.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2102.00064v1`):

- Theorem 4.9 (`\label{tw:4.13}`) and Remark 4.10 (`lines 747--829`):
  `dissim_subadd_of_csChainDissimOp_eq_fCDissim`, `csChainDissimOp_eq_fCDissim_of_zero_left`,
  `csChainDissimOp_eq_fCDissim_iff`, `counterexample_tw413_zero_zero`,
  `csChainDissimOp_mul_eq_dChoquetOp_iff`, `csChainDissimOp_abs_eq_fCDissimAbs_iff`.
- `\label{n3f}` and Example 4.12 (`lines 832--856`): `fCDissim_eq_sum_levelSet`,
  `fCDissim_eq_sum_levelSet_of_injective`, `fCDissim_eq_sum_levelSet_of_strictMono`,
  `fCDissim_eq_sum_levelSet_of_strictAnti`, `ex411_levelSet_ne`.

## Formalization notes

In `main.tex:747--750` (Theorem 4.9, `\label{tw:4.13}`) and Corollary `(b)` (`main.tex:828--829`),
the sufficiency direction assumes only $0 \circ 0 = 0$; when a chain $\mathcal{D}$ has repeated
conditional infima $\mathsf{A}^{\inf}(f \mid D_i) = \mathsf{A}^{\inf}(f \mid D_{i-1})$ with
$\mu(D_i) > 0$, the zero-jump term $0 \circ \mu(D_i)$ need not vanish unless $0 \circ y = 0$ for
all relevant $y \ge 0$. A three-point counterexample on `Fin 3` refuting both unmodified
sufficiency claims under $0 \circ 0 = 0$ alone is proved in `counterexample_tw413_zero_zero`, and
the sharp repaired equivalences assuming $0 \circ y = 0$ are proved in
`csChainDissimOp_eq_fCDissim_iff` and `csChainDissimOp_abs_eq_fCDissimAbs_iff`.
-/

public section

open Set

namespace Papers.arxiv_2102_00064

/-! ### Coincidence for $|X| \ge 3$, sharpness counterexample, and unit-interval corollaries -/

private lemma subadd_three_of_test {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (hcard : 3 ≤ Fintype.card X)
    {op : ℝ → ℝ → ℝ} {δ : ℝ → ℝ → ℝ} (hop00 : op 0 0 = 0)
    {x₁ x₂ x₃ y y_top : ℝ} (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂₃ : x₂ ≤ x₃)
    (hy : 0 ≤ y) (hy_top : y ≤ y_top) (hδ₃ : δ x₃ x₃ = 0)
    (heq_on : ∀ (f : NonnegBddMeasFun X) (μ : MonotoneMeasure X),
      (∀ x, f x ≤ x₃) → μ.IsSymmetric → μ Set.univ = y_top →
      csChainDissimOp op δ μ f = fCDissim op δ μ f) :
    op (δ x₃ x₁) y ≤ op (δ x₂ x₁) y + op (δ x₃ x₂) y := by
  let n := Fintype.card X
  let e : Fin n ≃ X := (Fintype.equivFin X).symm
  let f : NonnegBddMeasFun X := NonnegBddMeasFun.ofFinite
    (fun x ↦ if (e.symm x).1 = 0 then x₁ else if (e.symm x).1 = 1 then x₂ else x₃)
    (fun x ↦ by split_ifs <;> linarith)
  have hf_le : ∀ x, f x ≤ x₃ := fun x ↦ by
    simp only [f, NonnegBddMeasFun.ofFinite_apply]; split_ifs <;> linarith
  have hσ : IsSortingEquiv f e := by
    rw [isSortingEquiv_iff]
    intro a b hab
    have hab' : a.1 ≤ b.1 := hab
    simp only [f, NonnegBddMeasFun.ofFinite_apply, Equiv.symm_apply_apply]
    split_ifs <;> [exact le_rfl; linarith; linarith; omega; exact le_rfl; linarith; omega;
      omega; exact le_rfl]
  let μ : MonotoneMeasure X :=
    { toFun := fun D ↦ if D.ncard = n then y_top else if n - 2 ≤ D.ncard then y else 0
      map_empty' := by
        have h1 : (0 : ℕ) ≠ n := by omega
        have h2 : ¬ (n - 2 ≤ 0) := by omega
        simp [h1, h2]
      nonneg' := fun D _ ↦ by split_ifs <;> linarith
      mono' := fun C D _ _ hCD ↦ by
        have hle := Set.ncard_le_ncard hCD (Set.toFinite D)
        have hDn : D.ncard ≤ n := by
          simpa [Nat.card_eq_fintype_card, n] using Set.ncard_le_card D
        split_ifs <;> [exact le_rfl; omega; omega; exact hy_top; exact le_rfl; omega;
          linarith; exact hy; exact le_rfl] }
  have hμ_symm : μ.IsSymmetric := fun C D h ↦ by
    change (if C.ncard = n then y_top else if n - 2 ≤ C.ncard then y else 0) =
      (if D.ncard = n then y_top else if n - 2 ≤ D.ncard then y else 0)
    rw [h]
  have hμ_univ : μ Set.univ = y_top := by
    change (if (Set.univ : Set X).ncard = n then y_top else _) = y_top
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]; simp [n]
  let S : Fin 2 → Set X := ![suffixSet e 0, suffixSet e 2]
  have hS_mem : ∀ i, S i ∈ nonemptyMeasurableSets X := fun i ↦ by
    fin_cases i
    · exact suffixSet_mem_sigma0 e ⟨0, by omega⟩
    · exact suffixSet_mem_sigma0 e ⟨2, by omega⟩
  have hS_anti : StrictAnti S := fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    · exact absurd hab (lt_irrefl _)
    · exact suffixSet_strictAnti e (show (⟨0, by omega⟩ : Fin n) < ⟨2, by omega⟩ by
        change 0 < 2; omega)
    · exact absurd hab (by decide)
    · exact absurd hab (lt_irrefl _)
  have h𝒟 : Set.range S ∈ decompChain X :=
    mem_decompChain_range_of_strictAnti (by decide) hS_mem hS_anti
  have hchain_val : op (δ x₁ 0) y_top + op (δ x₃ x₁) y ≤ csChainDissimOp op δ μ f := by
    have hterm : choquetSugenoTerm (relMinus X) (fun x y z _ ↦ op (δ x y) z)
        (infFamily X) (infFamily X) μ μ.toSignedSetFun f (Set.range S) =
        op (δ x₁ 0) y_top + op (δ x₃ x₁) y := by
      rw [choquetSugenoTerm_relMinus_range_of_strictAnti _ _ _ _ _ _ (by decide) hS_mem hS_anti,
        Fin.sum_univ_two]
      have hinf0 : (infFamily X).eval (suffixSet e 0) f = x₁ := by
        rw [infFamily_eval_suffixSet hσ ⟨0, by omega⟩]; simp [f]
      have hinf2 : (infFamily X).eval (suffixSet e 2) f = x₃ := by
        rw [infFamily_eval_suffixSet hσ ⟨2, by omega⟩]; simp [f]
      have hμ0 : μ (suffixSet e 0) = y_top := by rw [suffixSet_zero]; exact hμ_univ
      have hμ2 : μ (suffixSet e 2) = y := by
        change (if (suffixSet e 2).ncard = Fintype.card X then y_top else
          if Fintype.card X - 2 ≤ (suffixSet e 2).ncard then y else 0) = y
        rw [ncard_suffixSet e (by omega),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
      change op (δ ((infFamily X).eval (suffixSet e 0) f) ((infFamily X).eval ∅ f))
          (μ (suffixSet e 0)) +
        op (δ ((infFamily X).eval (suffixSet e 2) f) ((infFamily X).eval (suffixSet e 0) f))
          (μ (suffixSet e 2)) = _
      rw [CondAggFamily.eval_empty, hinf0, hinf2, hμ0, hμ2]
    rw [← hterm, csChainDissimOp_apply]
    exact choquetSugenoTerm_le_choquetSugenoOp_of_finite h𝒟
  have hfC : fCDissim op δ μ f =
      op (δ x₁ 0) y_top + op (δ x₂ x₁) y + op (δ x₃ x₂) y := by
    rw [fCDissim_apply, fCDissimPerm_eq_of_isSymmetric op δ hμ_symm
      (isSortingEquiv_sortingEquiv f) hσ, fCDissimPerm_apply]
    let g : ℕ → ℝ := fun k ↦
      if hk : k < n then
        op (δ (f (e ⟨k, hk⟩)) (if h : 0 < k then f (e ⟨k - 1, by omega⟩) else 0))
          (μ (suffixSet e k))
      else 0
    have hsum_eq : (∑ i : Fin n,
        op (δ (f (e i)) (if h : 0 < i.1 then f (e ⟨i.1 - 1, by omega⟩) else 0))
          (μ (suffixSet e i.1))) = ∑ k ∈ Finset.range n, g k := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [g, i.2]
    rw [hsum_eq, ← Finset.sum_range_add_sum_Ico _ (show 3 ≤ n from hcard)]
    have hf_ge2 : ∀ m, 2 ≤ m → (hm : m < n) → f (e ⟨m, hm⟩) = x₃ := fun m hm2 hm ↦ by
      simp only [f, NonnegBddMeasFun.ofFinite_apply, Equiv.symm_apply_apply]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    have htail : ∑ k ∈ Finset.Ico 3 n, g k = 0 := Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      have hμk : μ (suffixSet e k) = 0 := by
        change (if (suffixSet e k).ncard = Fintype.card X then y_top else
          if Fintype.card X - 2 ≤ (suffixSet e k).ncard then y else 0) = 0
        rw [ncard_suffixSet e hk.2.le, ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega)]
      simp [g, hk.2, show 0 < k by omega, hf_ge2 k (by omega) hk.2,
        hf_ge2 (k - 1) (by omega) (by omega), hδ₃, hμk, hop00]
    rw [htail, add_zero]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hμ_mid : ∀ k ∈ ({1, 2} : Set ℕ), μ (suffixSet e k) = y := by
      rintro k (rfl | rfl) <;>
      · change (if (suffixSet e _).ncard = Fintype.card X then y_top else
          if Fintype.card X - 2 ≤ (suffixSet e _).ncard then y else 0) = y
        rw [ncard_suffixSet e (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_left_iff.mpr (by omega)]
    have hg0 : g 0 = op (δ x₁ 0) y_top := by
      dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true (by omega : 0 < n)),
        dite_eq_right_of_eq_false (eq_false (by omega : ¬ 0 < 0)), suffixSet_zero, hμ_univ]
      simp [f]
    have hg1 : g 1 = op (δ x₂ x₁) y := by
      dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true (by omega : 1 < n)),
        dite_eq_left_of_eq_true (eq_true (by omega : 0 < 1)), hμ_mid 1 (by simp)]; simp [f]
    have hg2 : g 2 = op (δ x₃ x₂) y := by
      dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true (by omega : 2 < n)),
        dite_eq_left_of_eq_true (eq_true (by omega : 0 < 2)), hμ_mid 2 (by simp)]; simp [f]
    rw [hg0, hg1, hg2]
  linarith [heq_on f μ hf_le hμ_symm hμ_univ]

/-- Necessity of three-point dissimilarity subadditivity on a discrete space with $|X| \ge 3$: if
$\delta$ is a dissimilarity function, $0 \circ 0 = 0$, and `csChainDissimOp op δ μ f` coincides
with `fCDissim op δ μ f` for all $f \in \mathbf{F}$ and all symmetric $\mu \in \mathbf{M}$, then
$\delta(x_3, x_1) \circ y \le \delta(x_2, x_1) \circ y + \delta(x_3, x_2) \circ y$ for all
$0 \le x_1 \le x_2 \le x_3$ and $y \ge 0$. -/
theorem dissim_subadd_of_csChainDissimOp_eq_fCDissim {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (hcard : 3 ≤ Fintype.card X)
    {op : ℝ → ℝ → ℝ} {δ : ℝ → ℝ → ℝ} (hδ : IsDissimilarity δ) (hop00 : op 0 0 = 0)
    (heq : ∀ (f : NonnegBddMeasFun X) (μ : MonotoneMeasure X), μ.IsSymmetric →
      csChainDissimOp op δ μ f = fCDissim op δ μ f) :
    ∀ ⦃x₁ x₂ x₃ y : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ x₃ → 0 ≤ y →
      op (δ x₃ x₁) y ≤ op (δ x₂ x₁) y + op (δ x₃ x₂) y := by
  intro x₁ x₂ x₃ y hx₁ hx₁₂ hx₂₃ hy
  exact subadd_three_of_test hcard hop00 hx₁ hx₁₂ hx₂₃ hy le_rfl
    (hδ.self (hx₁.trans (hx₁₂.trans hx₂₃))) (fun f μ _ hμ _ ↦ heq f μ hμ)

private lemma csChainDissimOp_le_fCDissim_bdd {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {op : ℝ → ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    {Bf Bμ : ℝ} (hBf : 0 ≤ Bf) (hBμ : 0 ≤ Bμ)
    (hδ_nonneg : ∀ ⦃x y : ℝ⦄, x ∈ Set.Icc 0 Bf → y ∈ Set.Icc 0 Bf → 0 ≤ δ x y)
    (hδ_self : ∀ ⦃x : ℝ⦄, x ∈ Set.Icc 0 Bf → δ x x = 0)
    (hop_nonneg : ∀ ⦃x y : ℝ⦄, x ∈ Set.Icc 0 Bf → y ∈ Set.Icc 0 Bf →
      ∀ ⦃z : ℝ⦄, z ∈ Set.Icc 0 Bμ → 0 ≤ op (δ x y) z)
    (hop_mono_z : ∀ ⦃x y z₁ z₂ : ℝ⦄, x ∈ Set.Icc 0 Bf → y ∈ Set.Icc 0 Bf →
      0 ≤ z₁ → z₁ ≤ z₂ → z₂ ≤ Bμ → op (δ x y) z₁ ≤ op (δ x y) z₂)
    (hop_zero : ∀ ⦃z : ℝ⦄, z ∈ Set.Icc 0 Bμ → op 0 z = 0)
    (hsub : ∀ ⦃x₁ x₂ x₃ z : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ x₃ → x₃ ≤ Bf →
      z ∈ Set.Icc 0 Bμ → op (δ x₃ x₁) z ≤ op (δ x₂ x₁) z + op (δ x₃ x₂) z)
    {μ : MonotoneMeasure X} (hμB : μ Set.univ ≤ Bμ)
    {f : NonnegBddMeasFun X} (hfB : ∀ x, f x ≤ Bf) :
    csChainDissimOp op δ μ f ≤ fCDissim op δ μ f := by
  let _ := hδ_nonneg
  let _ := hBμ
  let n := Fintype.card X
  let σ := sortingEquiv f
  have hσ : IsSortingEquiv f σ := isSortingEquiv_sortingEquiv f
  let val : ℕ → ℝ := fun m ↦ if hm : 0 < m ∧ m ≤ n then f (σ ⟨m - 1, by omega⟩) else 0
  have hval0 : val 0 = 0 := by simp [val]
  have hval_succ : ∀ k (hk : k < n), val (k + 1) = f (σ ⟨k, hk⟩) := fun k hk ↦ by
    have hc : 0 < k + 1 ∧ k + 1 ≤ n := ⟨by omega, by omega⟩
    simp [val, hc]
  have hval_mem : ∀ m ≤ n, val m ∈ Set.Icc 0 Bf := fun m hm ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [hval0]; exact ⟨le_rfl, hBf⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hval_succ k (by omega)]
      exact ⟨f.nonneg _, hfB _⟩
  have hval_mono : ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ n → val a ≤ val b := by
    intro a b hab hbn
    rcases Nat.eq_zero_or_pos a with rfl | hapos
    · rw [hval0]; exact (hval_mem b hbn).1
    · obtain ⟨ka, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hapos.ne'
      obtain ⟨kb, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      rw [hval_succ ka (by omega), hval_succ kb (by omega)]
      exact (isSortingEquiv_iff.mp hσ) (show (⟨ka, _⟩ : Fin n) ≤ ⟨kb, _⟩ by
        change ka ≤ kb; omega)
  let term : ℕ → ℝ := fun j ↦
    if hj : j < n then op (δ (val (j + 1)) (val j)) (μ (suffixSet σ j)) else 0
  have hμ_mem : ∀ D : Set X, μ D ∈ Set.Icc 0 Bμ := fun D ↦
    ⟨μ.nonneg MeasurableSet.of_discrete,
      (μ.mono MeasurableSet.of_discrete MeasurableSet.univ (Set.subset_univ D)).trans hμB⟩
  have hterm_nonneg : ∀ j, 0 ≤ term j := fun j ↦ by
    by_cases hj : j < n
    · simp only [term, hj, ↓reduceDIte]
      exact hop_nonneg (hval_mem (j + 1) (by omega)) (hval_mem j hj.le) (hμ_mem _)
    · simp [term, hj]
  have hfC_eq : fCDissim op δ μ f = ∑ j ∈ Finset.Ico 0 n, term j := by
    rw [Nat.Ico_zero_eq_range, fCDissim_apply, fCDissimPerm_apply, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [term]
    rw [dite_eq_left_of_eq_true (eq_true i.2), hval_succ i.1 i.2]
    congr 2
    by_cases hi : 0 < i.1
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      have hidx : (⟨i.1 - 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ :=
        Fin.ext (by change i.1 - 1 = k; omega)
      change (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0) = val i.1
      rw [dite_eq_left_of_eq_true (eq_true hi), hidx, hk, hval_succ k (by omega)]
    · have hi0 : i.1 = 0 := by omega
      change (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0) = val i.1
      rw [dite_eq_right_of_eq_false (eq_false hi), hi0, hval0]
  have htelescope : ∀ (a b : ℕ) (hb : b ≤ n) (z : ℝ), a ≤ b → z ∈ Set.Icc 0 Bμ →
      (∀ j, a ≤ j → j < b → z ≤ μ (suffixSet σ j)) →
      op (δ (val b) (val a)) z ≤ ∑ j ∈ Finset.Ico a b, term j := by
    intro a b
    induction b with
    | zero =>
      intro hb z hab hz _
      have ha0 : a = 0 := by omega
      subst ha0
      rw [Finset.Ico_self, Finset.sum_empty, hδ_self (hval_mem 0 hb), hop_zero hz]
    | succ k ih =>
      intro hb z hab hz hz_le
      rcases hab.eq_or_lt with rfl | halt
      · rw [Finset.Ico_self, Finset.sum_empty, hδ_self (hval_mem (k + 1) hb), hop_zero hz]
      · have hak : a ≤ k := by omega
        have hk_lt : k < n := by omega
        have hstep1 : op (δ (val (k + 1)) (val a)) z ≤
            op (δ (val k) (val a)) z + op (δ (val (k + 1)) (val k)) z :=
          hsub (hval_mem a (by omega)).1 (hval_mono hak hk_lt.le)
            (hval_mono (Nat.le_succ k) hb) (hval_mem (k + 1) hb).2 hz
        have hstep2 : op (δ (val k) (val a)) z ≤ ∑ j ∈ Finset.Ico a k, term j :=
          ih hk_lt.le z hak hz (fun j hja hjk ↦ hz_le j hja (by omega))
        have hstep3 : op (δ (val (k + 1)) (val k)) z ≤ term k := by
          simp only [term, hk_lt, ↓reduceDIte]
          exact hop_mono_z (hval_mem (k + 1) hb) (hval_mem k hk_lt.le) hz.1
            (hz_le k hak (Nat.lt_succ_self k)) (hμ_mem _).2
        rw [Finset.sum_Ico_succ_top hak]
        linarith
  rw [csChainDissimOp_apply, hfC_eq]
  refine choquetSugenoOp_le fun 𝒟 h𝒟 ↦ ?_
  rw [choquetSugenoTerm_relMinus_eq _ _ _ _ _ _ h𝒟]
  let l := chainLen h𝒟
  have hl_pos : 0 < l := chainLen_pos h𝒟
  have hatt : ∀ i : Fin l, ∃ k : Fin n, f (σ k) = (infFamily X).eval (chainSeq h𝒟 i) f := by
    intro i
    have hD : chainSeq h𝒟 i ∈ nonemptyMeasurableSets X := chainSeq_mem_sigma0 h𝒟 i
    have hDne : (chainSeq h𝒟 i).toFinite.toFinset.Nonempty :=
      (Set.Finite.toFinset_nonempty _).mpr hD.2
    obtain ⟨x, hx, hmin⟩ := Finset.exists_mem_eq_inf' hDne f
    refine ⟨σ.symm x, ?_⟩
    have hcoe : ((chainSeq h𝒟 i).toFinite.toFinset : Set X) = chainSeq h𝒟 i :=
      Set.Finite.coe_toFinset _
    rw [Equiv.apply_symm_apply, ← hcoe, infFamily_eval_finset _ hDne f, hmin]
  let kSet : Fin l → Finset (Fin n) := fun i ↦
    Finset.univ.filter (fun k : Fin n ↦ f (σ k) = (infFamily X).eval (chainSeq h𝒟 i) f)
  have hkSet_ne : ∀ i : Fin l, (kSet i).Nonempty := fun i ↦
    let ⟨k, hk⟩ := hatt i; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let kIdx : Fin l → Fin n := fun i ↦ (kSet i).min' (hkSet_ne i)
  have hk_val : ∀ i : Fin l, f (σ (kIdx i)) = (infFamily X).eval (chainSeq h𝒟 i) f := fun i ↦
    (Finset.mem_filter.mp (Finset.min'_mem (kSet i) (hkSet_ne i))).2
  have hk_sub : ∀ i : Fin l, chainSeq h𝒟 i ⊆ suffixSet σ (kIdx i).1 := by
    intro i x hx
    rw [mem_suffixSet_iff]
    by_contra! hlt
    have hle_sort : f (σ (σ.symm x)) ≤ f (σ (kIdx i)) :=
      (isSortingEquiv_iff.mp hσ) (show σ.symm x ≤ kIdx i by
        change (σ.symm x).1 ≤ (kIdx i).1; omega)
    rw [Equiv.apply_symm_apply] at hle_sort
    have hge_inf : (infFamily X).eval (chainSeq h𝒟 i) f ≤ f x := by
      rw [infFamily_eval_of_mem (chainSeq_mem_sigma0 h𝒟 i)]
      exact csInf_le (f.bddBelow_image _) ⟨x, hx, rfl⟩
    have heq_fx : f (σ (σ.symm x)) = (infFamily X).eval (chainSeq h𝒟 i) f := by
      rw [Equiv.apply_symm_apply]; linarith [hk_val i]
    have hmin_le : kIdx i ≤ σ.symm x :=
      Finset.min'_le _ (σ.symm x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq_fx⟩)
    exact (lt_of_lt_of_le hlt hmin_le).false
  have hk_mono : ∀ ⦃i j : Fin l⦄, i ≤ j → kIdx i ≤ kIdx j := by
    intro i j hij
    have hsub_ij : chainSeq h𝒟 j ⊆ chainSeq h𝒟 i := chainSeq_antitone h𝒟 hij
    have hinf_le :
        (infFamily X).eval (chainSeq h𝒟 i) f ≤ (infFamily X).eval (chainSeq h𝒟 j) f := by
      rw [infFamily_eval_of_mem (chainSeq_mem_sigma0 h𝒟 i),
        infFamily_eval_of_mem (chainSeq_mem_sigma0 h𝒟 j)]
      refine le_csInf ((chainSeq_mem_sigma0 h𝒟 j).2.image f) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact csInf_le (f.bddBelow_image _) ⟨x, hsub_ij hx, rfl⟩
    rw [← hk_val i, ← hk_val j] at hinf_le
    rcases hinf_le.eq_or_lt with heq | hlt
    · exact Finset.min'_le _ (kIdx j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm.trans (hk_val i)⟩)
    · by_contra! hgt
      have hle := (isSortingEquiv_iff.mp hσ) hgt.le
      linarith
  let K : ℕ → ℕ := fun m ↦ if hm : 0 < m ∧ m ≤ l then (kIdx ⟨m - 1, by omega⟩).1 + 1 else 0
  have hK0 : K 0 = 0 := by simp [K]
  have hK_succ : ∀ r (hr : r < l), K (r + 1) = (kIdx ⟨r, hr⟩).1 + 1 := fun r hr ↦ by
    have hc : 0 < r + 1 ∧ r + 1 ≤ l := ⟨by omega, by omega⟩
    simp [K, hc]
  have hK_le_n : ∀ m ≤ l, K m ≤ n := fun m hm ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [hK0]; exact Nat.zero_le n
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hK_succ r (by omega)]
      exact (kIdx ⟨r, by omega⟩).2
  have hK_mono : ∀ m < l, K m ≤ K (m + 1) := fun m hm ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [hK0]; exact Nat.zero_le _
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hK_succ r (by omega), hK_succ (r + 1) hm]
      have hle : (kIdx ⟨r, by omega⟩).1 ≤ (kIdx ⟨r + 1, hm⟩).1 :=
        hk_mono (show (⟨r, _⟩ : Fin l) ≤ ⟨r + 1, hm⟩ by change r ≤ r + 1; omega)
      omega
  have hterm_bound : ∀ i : Fin l,
      op (δ ((infFamily X).eval (chainSeq h𝒟 i) f) ((infFamily X).eval (chainPrev h𝒟 i) f))
        (μ (chainSeq h𝒟 i)) ≤ ∑ j ∈ Finset.Ico (K i.1) (K (i.1 + 1)), term j := by
    intro i
    have hval_top : (infFamily X).eval (chainSeq h𝒟 i) f = val (K (i.1 + 1)) := by
      rw [hK_succ i.1 i.2, hval_succ (kIdx i).1 (kIdx i).2, ← hk_val i]
    have hval_prev : (infFamily X).eval (chainPrev h𝒟 i) f = val (K i.1) := by
      by_cases hi : 0 < i.1
      · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
        rw [chainPrev_of_pos h𝒟 hi]
        have hidx : (⟨i.1 - 1, by omega⟩ : Fin l) = ⟨r, by omega⟩ :=
          Fin.ext (by change i.1 - 1 = r; omega)
        rw [hidx, ← hk_val ⟨r, by omega⟩, hr, hK_succ r (by omega),
          hval_succ (kIdx ⟨r, by omega⟩).1 (kIdx ⟨r, by omega⟩).2]
      · have hi0 : i.1 = 0 := by omega
        rw [chainPrev_of_eq_zero h𝒟 hi0, CondAggFamily.eval_empty, hi0, hK0, hval0]
    rw [hval_top, hval_prev]
    refine htelescope (K i.1) (K (i.1 + 1)) (hK_le_n (i.1 + 1) i.2) (μ (chainSeq h𝒟 i))
      (hK_mono i.1 i.2) (hμ_mem _) ?_
    intro j _ hjb
    rw [hK_succ i.1 i.2, Fin.eta] at hjb
    have hj_le : j ≤ (kIdx i).1 := by omega
    exact μ.mono MeasurableSet.of_discrete MeasurableSet.of_discrete
      ((hk_sub i).trans (suffixSet_antitone σ hj_le))
  have hconsec : ∀ m ≤ l,
      (∑ r ∈ Finset.range m, ∑ j ∈ Finset.Ico (K r) (K (r + 1)), term j) =
        ∑ j ∈ Finset.Ico 0 (K m), term j := by
    intro m
    induction m with
    | zero => simp [hK0]
    | succ r ih =>
      intro hr
      rw [Finset.sum_range_succ, ih (by omega),
        Finset.sum_Ico_consecutive term (Nat.zero_le _) (hK_mono r (by omega))]
  calc
    (∑ i : Fin l,
        op (δ ((infFamily X).eval (chainSeq h𝒟 i) f) ((infFamily X).eval (chainPrev h𝒟 i) f))
          (μ (chainSeq h𝒟 i)))
        ≤ ∑ i : Fin l, ∑ j ∈ Finset.Ico (K i.1) (K (i.1 + 1)), term j :=
      Finset.sum_le_sum fun i _ ↦ hterm_bound i
    _ = ∑ r ∈ Finset.range l, ∑ j ∈ Finset.Ico (K r) (K (r + 1)), term j :=
      Fin.sum_univ_eq_sum_range (fun r ↦ ∑ j ∈ Finset.Ico (K r) (K (r + 1)), term j) l
    _ = ∑ j ∈ Finset.Ico 0 (K l), term j := hconsec l le_rfl
    _ ≤ ∑ j ∈ Finset.Ico 0 n, term j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (hK_le_n l le_rfl))
        (fun j _ _ ↦ hterm_nonneg j)

/-- Sufficiency of three-point dissimilarity subadditivity under $0 \circ y = 0$ for all $y \ge 0$
(valid on any nonempty finite discrete space without requiring $|X| \ge 3$ or symmetry of $\mu$):
if $\delta$ is a dissimilarity function, $\circ$ is nonnegative and nondecreasing on
$[0, \infty)^2$ with $0 \circ y = 0$ for all $y \ge 0$, and
$\delta(x_3, x_1) \circ y \le \delta(x_2, x_1) \circ y + \delta(x_3, x_2) \circ y$ for all
$0 \le x_1 \le x_2 \le x_3$ and $y \ge 0$, then
`csChainDissimOp op δ μ f = fCDissim op δ μ f` for all
$(f, \mu) \in \mathbf{F} \times \mathbf{M}$. -/
theorem csChainDissimOp_eq_fCDissim_of_zero_left {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {op : ℝ → ℝ → ℝ} {δ : ℝ → ℝ → ℝ} (hδ : IsDissimilarity δ)
    (hop_nonneg : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → 0 ≤ op a b)
    (hop_mono : ∀ ⦃a₁ a₂ b₁ b₂ : ℝ⦄, 0 ≤ a₁ → a₁ ≤ a₂ → 0 ≤ b₁ → b₁ ≤ b₂ →
      op a₁ b₁ ≤ op a₂ b₂)
    (hop_zero : ∀ ⦃y : ℝ⦄, 0 ≤ y → op 0 y = 0)
    (hsub : ∀ ⦃x₁ x₂ x₃ y : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ x₃ → 0 ≤ y →
      op (δ x₃ x₁) y ≤ op (δ x₂ x₁) y + op (δ x₃ x₂) y)
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    csChainDissimOp op δ μ f = fCDissim op δ μ f := by
  obtain ⟨M, hM⟩ := f.bddAbove_range
  refine le_antisymm ?_ (fCDissim_le_csChainDissimOp op δ μ f)
  exact csChainDissimOp_le_fCDissim_bdd (Bf := max M 0) (Bμ := μ Set.univ)
    (le_max_right M 0) (μ.nonneg MeasurableSet.univ)
    (fun _ _ hx hy ↦ hδ.nonneg hx.1 hy.1)
    (fun _ hx ↦ hδ.self hx.1)
    (fun _ _ hx hy _ hz ↦ hop_nonneg (hδ.nonneg hx.1 hy.1) hz.1)
    (fun _ _ _ _ hx hy hz₁ hz₁₂ _ ↦ hop_mono (hδ.nonneg hx.1 hy.1) le_rfl hz₁ hz₁₂)
    (fun _ hz ↦ hop_zero hz.1)
    (fun _ _ _ _ hx₁ hx₁₂ hx₂₃ _ hz ↦ hsub hx₁ hx₁₂ hx₂₃ hz.1)
    le_rfl (fun x ↦ (hM ⟨x, rfl⟩).trans (le_max_left M 0))

/-- Repaired characterization for $|X| \ge 3$ under $0 \circ y = 0$ for all $y \ge 0$:
`csChainDissimOp op δ μ f` coincides with `fCDissim op δ μ f` for all $f \in \mathbf{F}$ and all
symmetric $\mu \in \mathbf{M}$ if and only if
$\delta(x_3, x_1) \circ y \le \delta(x_2, x_1) \circ y + \delta(x_3, x_2) \circ y$ for all
$0 \le x_1 \le x_2 \le x_3$ and $y \ge 0$. -/
theorem csChainDissimOp_eq_fCDissim_iff {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (hcard : 3 ≤ Fintype.card X)
    {op : ℝ → ℝ → ℝ} {δ : ℝ → ℝ → ℝ} (hδ : IsDissimilarity δ)
    (hop_nonneg : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → 0 ≤ op a b)
    (hop_mono : ∀ ⦃a₁ a₂ b₁ b₂ : ℝ⦄, 0 ≤ a₁ → a₁ ≤ a₂ → 0 ≤ b₁ → b₁ ≤ b₂ →
      op a₁ b₁ ≤ op a₂ b₂)
    (hop_zero : ∀ ⦃y : ℝ⦄, 0 ≤ y → op 0 y = 0) :
    (∀ (f : NonnegBddMeasFun X) (μ : MonotoneMeasure X), μ.IsSymmetric →
      csChainDissimOp op δ μ f = fCDissim op δ μ f) ↔
      ∀ ⦃x₁ x₂ x₃ y : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ x₃ → 0 ≤ y →
        op (δ x₃ x₁) y ≤ op (δ x₂ x₁) y + op (δ x₃ x₂) y :=
  ⟨dissim_subadd_of_csChainDissimOp_eq_fCDissim hcard hδ (hop_zero le_rfl),
   fun hsub f μ _ ↦ csChainDissimOp_eq_fCDissim_of_zero_left hδ hop_nonneg hop_mono hop_zero
     hsub μ f⟩

/-- Counterexample on `Fin 3` showing that under $0 \circ 0 = 0$ alone (without $0 \circ y = 0$
for $y > 0$), the sufficiency direction of both the `[0, ∞)` characterization and the
unit-interval `|x - y|` specialization fails: taking $\delta(x, y) = |x - y|$,
$a \circ y = 0$ for $y \le 0$ and $\min(1, \max(a, 1/4))$ for $y > 0$, the non-empty-indicator
symmetric capacity $\mu$, and $f = (0, 1/3, 1)$, all standing and subadditivity hypotheses hold on
both $[0, \infty)^2$ and $[0, 1]^2$, yet `fCDissim op δ μ f = 5 / 4` while
`3 / 2 ≤ csChainDissimOp op δ μ f`. -/
theorem counterexample_tw413_zero_zero :
    ∃ (op : ℝ → ℝ → ℝ) (μ : MonotoneMeasure (Fin 3)) (f : NonnegBddMeasFun (Fin 3)),
      (∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → 0 ≤ op a b) ∧
      (∀ ⦃a b : ℝ⦄, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → op a b ∈ Set.Icc 0 1) ∧
      (∀ ⦃a₁ a₂ b₁ b₂ : ℝ⦄, 0 ≤ a₁ → a₁ ≤ a₂ → 0 ≤ b₁ → b₁ ≤ b₂ →
        op a₁ b₁ ≤ op a₂ b₂) ∧
      op 0 0 = 0 ∧
      (∀ ⦃x₁ x₂ x₃ y : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ x₃ → 0 ≤ y →
        op |(x₃ - x₁)| y ≤ op |(x₂ - x₁)| y + op |(x₃ - x₂)| y) ∧
      (∀ ⦃u₁ u₂ b : ℝ⦄, 0 ≤ u₁ → 0 ≤ u₂ → b ∈ Set.Icc 0 1 →
        op (u₁ + u₂) b ≤ op u₁ b + op u₂ b) ∧
      f.IsUnitBounded ∧ μ.IsSymmetric ∧ μ.IsCapacity ∧
      fCDissim op (fun x y ↦ |x - y|) μ f = 5 / 4 ∧
      3 / 2 ≤ csChainDissimOp op (fun x y ↦ |x - y|) μ f ∧
      csChainDissimOp op (fun x y ↦ |x - y|) μ f ≠ fCDissimAbs op μ f := by
  let op : ℝ → ℝ → ℝ := fun a y ↦ if y ≤ 0 then 0 else min 1 (max a (1 / 4))
  let μ : MonotoneMeasure (Fin 3) :=
    { toFun := fun D ↦ if D.ncard = 0 then 0 else 1
      map_empty' := by simp
      nonneg' := fun D _ ↦ by split_ifs <;> norm_num
      mono' := fun C D _ _ hCD ↦ by
        have hle := Set.ncard_le_ncard hCD (Set.toFinite D)
        split_ifs <;> [exact le_rfl; norm_num; omega; exact le_rfl] }
  let f : NonnegBddMeasFun (Fin 3) := NonnegBddMeasFun.ofFinite ![0, 1 / 3, 1]
    (fun i ↦ by fin_cases i <;> norm_num)
  have hop_ge : ∀ t : ℝ, 0 ≤ min 1 (max t (1 / 4)) := fun t ↦
    le_min (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans (le_max_right t _))
  have hsub_uv : ∀ ⦃u₁ u₂ y : ℝ⦄, 0 ≤ u₁ → 0 ≤ u₂ → 0 ≤ y →
      op (u₁ + u₂) y ≤ op u₁ y + op u₂ y := by
    intro u₁ u₂ y hu₁ hu₂ hy
    dsimp only [op]
    split_ifs with hy0
    · norm_num
    · have hg_ge : ∀ t : ℝ, 1 / 4 ≤ min 1 (max t (1 / 4)) := fun t ↦
        le_min (by norm_num) (le_max_right t _)
      by_cases h1 : 1 ≤ u₁
      · have heq1 : min 1 (max u₁ (1 / 4)) = 1 :=
          min_eq_left ((le_trans (by norm_num) h1).trans (le_max_left _ _))
        linarith [min_le_left 1 (max (u₁ + u₂) (1 / 4)), hg_ge u₂]
      · by_cases h2 : 1 ≤ u₂
        · have heq2 : min 1 (max u₂ (1 / 4)) = 1 :=
            min_eq_left ((le_trans (by norm_num) h2).trans (le_max_left _ _))
          linarith [min_le_left 1 (max (u₁ + u₂) (1 / 4)), hg_ge u₁]
        · push Not at h1 h2
          rw [min_eq_right (max_le h1.le (by norm_num)),
            min_eq_right (max_le h2.le (by norm_num))]
          refine (min_le_right 1 _).trans (max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
            ?_)
          linarith [le_max_right u₁ (1 / 4), le_max_right u₂ (1 / 4)]
  have hμ_symm : μ.IsSymmetric := fun C D h ↦ by
    change (if C.ncard = 0 then (0 : ℝ) else 1) = (if D.ncard = 0 then 0 else 1); rw [h]
  have hμ_cap : μ.IsCapacity := by
    rw [MonotoneMeasure.isCapacity_iff]
    change (if (Set.univ : Set (Fin 3)).ncard = 0 then (0 : ℝ) else 1) = 1
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num
  have hfC : fCDissim op (fun x y ↦ |x - y|) μ f = 5 / 4 := by
    let σ0 : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
    have hσ0 : IsSortingEquiv f σ0 := by
      rw [isSortingEquiv_iff]
      intro a b hab
      have hab' : (σ0 a) ≤ σ0 b := hab
      dsimp only
      generalize σ0 a = x, σ0 b = y at hab' ⊢
      fin_cases x <;> fin_cases y <;> simp [f] at hab' ⊢; norm_num
    rw [fCDissim_apply, fCDissimPerm_eq_of_isSymmetric op _ hμ_symm
      (isSortingEquiv_sortingEquiv f) hσ0, fCDissimPerm_apply,
      ← Equiv.sum_comp (finCongr (Fintype.card_fin 3).symm), Fin.sum_univ_three]
    have hμ_suf : ∀ k < 3, μ (suffixSet σ0 k) = 1 := fun k hk ↦ by
      change (if (suffixSet σ0 k).ncard = 0 then (0 : ℝ) else 1) = 1
      rw [ncard_suffixSet σ0 (by rw [Fintype.card_fin]; omega), Fintype.card_fin]
      have : 3 - k ≠ 0 := by omega
      simp [this]
    change op |(f (σ0 ⟨0, by decide⟩) - 0)| (μ (suffixSet σ0 0)) +
      op |(f (σ0 ⟨1, by decide⟩) - f (σ0 ⟨0, by decide⟩))| (μ (suffixSet σ0 1)) +
      op |(f (σ0 ⟨2, by decide⟩) - f (σ0 ⟨1, by decide⟩))| (μ (suffixSet σ0 2)) = 5 / 4
    rw [hμ_suf 0 (by decide), hμ_suf 1 (by decide), hμ_suf 2 (by decide)]
    simp only [f, σ0, op, NonnegBddMeasFun.ofFinite_apply, finCongr_apply, Fin.cast_mk]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcs : 3 / 2 ≤ csChainDissimOp op (fun x y ↦ |x - y|) μ f := by
    let S : Fin 3 → Set (Fin 3) := ![Set.univ, ({0, 2} : Set (Fin 3)), ({2} : Set (Fin 3))]
    have hS_mem : ∀ i, S i ∈ nonemptyMeasurableSets (Fin 3) := fun i ↦ by
      fin_cases i
      · exact ⟨MeasurableSet.univ, Set.univ_nonempty⟩
      · exact ⟨MeasurableSet.of_discrete, ⟨0, by simp [S]⟩⟩
      · exact ⟨MeasurableSet.of_discrete, ⟨2, by simp [S]⟩⟩
    have hS_anti : StrictAnti S := fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · exact absurd hab (lt_irrefl _)
      · refine ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun h ↦ ?_⟩
        have h1 := Set.ext_iff.mp h 1; simp [S] at h1
      · refine ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun h ↦ ?_⟩
        have h1 := Set.ext_iff.mp h 0; simp [S] at h1
      · exact absurd hab (by decide)
      · exact absurd hab (lt_irrefl _)
      · refine ssubset_iff_subset_ne.mpr ⟨Set.singleton_subset_iff.mpr (by simp [S]), fun h ↦ ?_⟩
        have h1 := Set.ext_iff.mp h 0; simp [S] at h1
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (lt_irrefl _)
    have h𝒟 : Set.range S ∈ decompChain (Fin 3) :=
      mem_decompChain_range_of_strictAnti (by decide) hS_mem hS_anti
    have hterm : choquetSugenoTerm (relMinus (Fin 3))
        (fun x y z _ ↦ op |x - y| z) (infFamily (Fin 3)) (infFamily (Fin 3))
        μ μ.toSignedSetFun f (Set.range S) = 3 / 2 := by
      rw [choquetSugenoTerm_relMinus_range_of_strictAnti _ _ _ _ _ _ (by decide) hS_mem hS_anti,
        Fin.sum_univ_three]
      have hne02 : ({0, 2} : Set (Fin 3)).Nonempty := ⟨0, by simp⟩
      have hinf0 : (infFamily (Fin 3)).eval Set.univ f = 0 := by
        rw [infFamily_eval_of_mem ⟨MeasurableSet.univ, Set.univ_nonempty⟩]
        exact le_antisymm
          ((csInf_le (f.bddBelow_image _) ⟨0, Set.mem_univ _, rfl⟩).trans_eq (by simp [f]))
          (le_csInf (Set.univ_nonempty.image f) (by rintro _ ⟨x, -, rfl⟩; exact f.nonneg x))
      have hinf1 : (infFamily (Fin 3)).eval ({0, 2} : Set (Fin 3)) f = 0 := by
        rw [infFamily_eval_of_mem ⟨MeasurableSet.of_discrete, hne02⟩]
        exact le_antisymm
          ((csInf_le (f.bddBelow_image _) ⟨0, by simp, rfl⟩).trans_eq (by simp [f]))
          (le_csInf (hne02.image f) (by rintro _ ⟨x, -, rfl⟩; exact f.nonneg x))
      have hinf2 : (infFamily (Fin 3)).eval ({2} : Set (Fin 3)) f = 1 := by
        rw [← Finset.coe_singleton, infFamily_eval_finset _ (Finset.singleton_nonempty _) f,
          Finset.inf'_singleton]
        simp [f]
      have hμ1 : μ ({0, 2} : Set (Fin 3)) = 1 := by
        change (if ({0, 2} : Set (Fin 3)).ncard = 0 then (0 : ℝ) else 1) = 1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h
          ((Set.ncard_pos (Set.toFinite _)).mpr hne02).ne')]
      have hμ2 : μ ({2} : Set (Fin 3)) = 1 := by
        change (if ({2} : Set (Fin 3)).ncard = 0 then (0 : ℝ) else 1) = 1; simp
      have hμ0 : μ Set.univ = 1 := hμ_cap
      change op |((infFamily (Fin 3)).eval Set.univ f -
            (infFamily (Fin 3)).eval ∅ f)| (μ Set.univ) +
        op |((infFamily (Fin 3)).eval ({0, 2} : Set (Fin 3)) f -
            (infFamily (Fin 3)).eval Set.univ f)| (μ ({0, 2} : Set (Fin 3))) +
        op |((infFamily (Fin 3)).eval ({2} : Set (Fin 3)) f -
            (infFamily (Fin 3)).eval ({0, 2} : Set (Fin 3)) f)| (μ ({2} : Set (Fin 3))) = 3 / 2
      rw [CondAggFamily.eval_empty, hinf0, hinf1, hinf2, hμ0, hμ1, hμ2]
      norm_num [op]
    rw [← hterm, csChainDissimOp_apply]
    exact choquetSugenoTerm_le_choquetSugenoOp_of_finite h𝒟
  refine ⟨op, μ, f, ?_, ?_, ?_, by simp [op], ?_, ?_, ?_, hμ_symm, hμ_cap, hfC, hcs, ?_⟩
  · intro a b _ _; dsimp only [op]; split_ifs <;> [norm_num; exact hop_ge a]
  · intro a b _ _; dsimp only [op]
    split_ifs <;> [exact ⟨by norm_num, by norm_num⟩; exact ⟨hop_ge a, min_le_left _ _⟩]
  · intro a₁ a₂ b₁ b₂ _ ha _ hb
    dsimp only [op]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact hop_ge a₂
    · linarith
    · exact min_le_min_left 1 (max_le_max_right _ ha)
  · intro x₁ x₂ x₃ y _ hx₁₂ hx₂₃ hy
    have h1 : |x₃ - x₁| = (x₂ - x₁) + (x₃ - x₂) := by
      rw [abs_of_nonneg (by linarith)]; ring
    rw [h1, abs_of_nonneg (sub_nonneg.mpr hx₁₂), abs_of_nonneg (sub_nonneg.mpr hx₂₃)]
    exact hsub_uv (sub_nonneg.mpr hx₁₂) (sub_nonneg.mpr hx₂₃) hy
  · intro u₁ u₂ b hu₁ hu₂ hb
    exact hsub_uv hu₁ hu₂ hb.1
  · rw [NonnegBddMeasFun.isUnitBounded_iff]
    intro i; fin_cases i <;> simp [f]; norm_num
  · rw [fCDissimAbs_apply]; linarith

/-- Unit-interval characterization for the $d$-Choquet integral on $|X| \ge 3$: for a restricted
dissimilarity function $\delta$ on $[0, 1]^2$, `csChainDissimOp (· * ·) δ μ f` coincides with
`dChoquetOp δ μ f` for all $f \in \mathbf{F}^1$ and all symmetric capacities
$\mu \in \mathbf{M}^1$ if and only if $\delta(x_3, x_1) \le \delta(x_2, x_1) + \delta(x_3, x_2)$
for all $0 \le x_1 \le x_2 \le x_3 \le 1$. -/
theorem csChainDissimOp_mul_eq_dChoquetOp_iff {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (hcard : 3 ≤ Fintype.card X)
    {δ : ℝ → ℝ → ℝ} (hδ : IsRestrictedDissimilarity δ) :
    (∀ (f : NonnegBddMeasFun X) (μ : MonotoneMeasure X),
      f.IsUnitBounded → μ.IsSymmetric → μ.IsCapacity →
      csChainDissimOp (· * ·) δ μ f = dChoquetOp δ μ f) ↔
      ∀ ⦃x₁ x₂ x₃ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ x₃ → x₃ ≤ 1 →
        δ x₃ x₁ ≤ δ x₂ x₁ + δ x₃ x₂ := by
  have hδ_iff := isRestrictedDissimilarity_iff.mp hδ
  constructor
  · intro heq x₁ x₂ x₃ hx₁ hx₁₂ hx₂₃ hx₃
    have hx₃_mem : x₃ ∈ Set.Icc 0 1 := ⟨hx₁.trans (hx₁₂.trans hx₂₃), hx₃⟩
    have hmul := subadd_three_of_test (op := (· * ·)) hcard (by ring)
      hx₁ hx₁₂ hx₂₃ (y := 1) (y_top := 1) (by norm_num) le_rfl
      ((hδ_iff.2.2.1 hx₃_mem hx₃_mem).mpr rfl)
      (fun f μ hf_le hμ_symm hμ_univ ↦ by
        rw [← dChoquetOp_apply]
        exact heq f μ (fun x ↦ (hf_le x).trans hx₃) hμ_symm hμ_univ)
    linarith
  · intro hsub f μ hf hμ_symm hμ_cap
    let _ := hμ_symm
    rw [dChoquetOp_apply]
    refine le_antisymm ?_ (fCDissim_le_csChainDissimOp (· * ·) δ μ f)
    exact csChainDissimOp_le_fCDissim_bdd (Bf := 1) (Bμ := 1)
      (by norm_num) (by norm_num)
      (fun _ _ hx hy ↦ (hδ_iff.1 hx hy).1)
      (fun _ hx ↦ (hδ_iff.2.2.1 hx hx).mpr rfl)
      (fun _ _ hx hy _ hz ↦ mul_nonneg (hδ_iff.1 hx hy).1 hz.1)
      (fun _ _ _ _ hx hy _ hz₁₂ _ ↦ mul_le_mul_of_nonneg_left hz₁₂ (hδ_iff.1 hx hy).1)
      (fun _ _ ↦ zero_mul _)
      (fun x₁ x₂ x₃ z hx₁ hx₁₂ hx₂₃ hx₃ hz ↦ by
        have h := mul_le_mul_of_nonneg_right (hsub hx₁ hx₁₂ hx₂₃ hx₃) hz.1
        linarith)
      (le_of_eq hμ_cap) hf

/-- Repaired unit-interval characterization for the $\circ$-based discrete Choquet-like integral
on $|X| \ge 3$ under $0 \circ y = 0$ for all $y \in [0, 1]$: for $\delta(x, y) = |x - y|$ and
$\circ : [0, 1]^2 \to [0, 1]$ nondecreasing with $0 \circ y = 0$ for all $y \in [0, 1]$,
`csChainDissimOp op (fun x y ↦ |x - y|) μ f` coincides with `fCDissimAbs op μ f` for all
$f \in \mathbf{F}^1$ and all symmetric capacities $\mu \in \mathbf{M}^1$ if and only if
$u \mapsto u \circ b$ is subadditive on $[0, 1]$ ($u_1, u_2 \ge 0$ with $u_1 + u_2 \le 1$) for
every $b \in [0, 1]$. -/
theorem csChainDissimOp_abs_eq_fCDissimAbs_iff {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (hcard : 3 ≤ Fintype.card X)
    {op : ℝ → ℝ → ℝ}
    (hop_icc : ∀ ⦃a b : ℝ⦄, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → op a b ∈ Set.Icc 0 1)
    (hop_mono : ∀ ⦃a₁ a₂ b₁ b₂ : ℝ⦄, a₁ ∈ Set.Icc 0 1 → a₂ ∈ Set.Icc 0 1 → a₁ ≤ a₂ →
      b₁ ∈ Set.Icc 0 1 → b₂ ∈ Set.Icc 0 1 → b₁ ≤ b₂ → op a₁ b₁ ≤ op a₂ b₂)
    (hop_zero : ∀ ⦃y : ℝ⦄, y ∈ Set.Icc 0 1 → op 0 y = 0) :
    (∀ (f : NonnegBddMeasFun X) (μ : MonotoneMeasure X),
      f.IsUnitBounded → μ.IsSymmetric → μ.IsCapacity →
      csChainDissimOp op (fun x y ↦ |x - y|) μ f = fCDissimAbs op μ f) ↔
      ∀ ⦃u₁ u₂ b : ℝ⦄, 0 ≤ u₁ → 0 ≤ u₂ → u₁ + u₂ ≤ 1 → b ∈ Set.Icc 0 1 →
        op (u₁ + u₂) b ≤ op u₁ b + op u₂ b := by
  constructor
  · intro heq u₁ u₂ b hu₁ hu₂ hu₁₂ hb
    have h := subadd_three_of_test (op := op) (δ := fun x y ↦ |x - y|) hcard
      (hop_zero ⟨le_rfl, by norm_num⟩)
      (x₁ := 0) (x₂ := u₁) (x₃ := u₁ + u₂) (y := b) (y_top := 1)
      le_rfl hu₁ (by linarith) hb.1 hb.2 (by simp)
      (fun f μ hf_le hμ_symm hμ_univ ↦ by
        rw [← fCDissimAbs_apply]
        exact heq f μ (fun x ↦ (hf_le x).trans hu₁₂) hμ_symm hμ_univ)
    have ha1 : |u₁ + u₂ - 0| = u₁ + u₂ := by rw [sub_zero, abs_of_nonneg (by linarith)]
    have ha2 : |u₁ - 0| = u₁ := by rw [sub_zero, abs_of_nonneg hu₁]
    have ha3 : |u₁ + u₂ - u₁| = u₂ := by rw [add_sub_cancel_left, abs_of_nonneg hu₂]
    rw [ha1, ha2, ha3] at h
    exact h
  · intro hsub f μ hf hμ_symm hμ_cap
    let _ := hμ_symm
    rw [fCDissimAbs_apply]
    refine le_antisymm ?_ (fCDissim_le_csChainDissimOp op (fun x y ↦ |x - y|) μ f)
    have habs_icc : ∀ ⦃x y : ℝ⦄, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        |x - y| ∈ Set.Icc 0 1 := fun _ _ hx hy ↦
      (isRestrictedDissimilarity_iff.mp isRestrictedDissimilarity_abs_sub).1 hx hy
    exact csChainDissimOp_le_fCDissim_bdd (Bf := 1) (Bμ := 1)
      (by norm_num) (by norm_num)
      (fun _ _ _ _ ↦ abs_nonneg _)
      (fun x _ ↦ by simp)
      (fun _ _ hx hy _ hz ↦ (hop_icc (habs_icc hx hy) hz).1)
      (fun _ _ z₁ z₂ hx hy hz₁ hz₁₂ hz₂ ↦
        hop_mono (habs_icc hx hy) (habs_icc hx hy) le_rfl ⟨hz₁, hz₁₂.trans hz₂⟩
          ⟨hz₁.trans hz₁₂, hz₂⟩ hz₁₂)
      hop_zero
      (fun x₁ x₂ x₃ z hx₁ hx₁₂ hx₂₃ hx₃ hz ↦ by
        have h1 : |x₃ - x₁| = (x₂ - x₁) + (x₃ - x₂) := by
          rw [abs_of_nonneg (by linarith)]; ring
        rw [h1, abs_of_nonneg (sub_nonneg.mpr hx₁₂), abs_of_nonneg (sub_nonneg.mpr hx₂₃)]
        exact hsub (sub_nonneg.mpr hx₁₂) (sub_nonneg.mpr hx₂₃) (by linarith) hz)
      (le_of_eq hμ_cap) hf

/-! ### Level-set representation of $\mathfrak{C}_\mu^{\circ,\delta}$ and sharpness example -/

/-- Level-set representation of `fCDissim` under $0 \circ a = 0$ for all $a \ge 0$: for any
sorting bijection `σ` of $f$, $\mathfrak{C}_\mu^{\circ,\delta}(f) =
\sum_{i=0}^{n-1} \delta(f(\sigma(i)), f(\sigma(i-1))) \circ \mu(\{f \ge f(\sigma(i))\})$. -/
theorem fCDissim_eq_sum_levelSet {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {op : ℝ → ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hδ : IsDissimilarity δ) (hop : ∀ ⦃a : ℝ⦄, 0 ≤ a → op 0 a = 0)
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X)
    {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCDissim op δ μ f =
      ∑ i : Fin (Fintype.card X),
        op (δ (f (σ i)) (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0))
          (μ (f.levelSet (f (σ i)))) := by
  rw [fCDissim_apply, fCDissimPerm_eq_of_zero_left hδ hop μ (isSortingEquiv_sortingEquiv f) hσ,
    fCDissimPerm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : 0 < i.1
  · simp only [hi, ↓reduceDIte]
    have hle : f (σ ⟨i.1 - 1, by omega⟩) ≤ f (σ i) :=
      (isSortingEquiv_iff.mp hσ) (show (⟨i.1 - 1, by omega⟩ : Fin _) ≤ i by
        change i.1 - 1 ≤ i.1; omega)
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq, hδ.self (f.nonneg _), hop (μ.nonneg MeasurableSet.of_discrete),
        hop (μ.nonneg (f.measurableSet_levelSet _))]
    · rw [levelSet_eq_suffixSet_of_lt hσ i hi hlt]
  · have hi0 : i.1 = 0 := by omega
    have hsuf0 : suffixSet σ i.1 = Set.univ := by rw [hi0, suffixSet_zero]
    rw [levelSet_eq_univ_of_zero hσ i hi0, hsuf0]

/-- Level-set representation of `fCDissim` for an injective function $f$ (requiring neither
$0 \circ a = 0$ nor symmetry of $\mu$). -/
theorem fCDissim_eq_sum_levelSet_of_injective {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X)
    {f : NonnegBddMeasFun X} (hf : Function.Injective f)
    {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCDissim op δ μ f =
      ∑ i : Fin (Fintype.card X),
        op (δ (f (σ i)) (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0))
          (μ (f.levelSet (f (σ i)))) := by
  rw [fCDissim_apply, fCDissimPerm_eq_of_injective op δ μ hf (isSortingEquiv_sortingEquiv f) hσ,
    fCDissimPerm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : 0 < i.1
  · have hle : f (σ ⟨i.1 - 1, by omega⟩) ≤ f (σ i) :=
      (isSortingEquiv_iff.mp hσ) (show (⟨i.1 - 1, by omega⟩ : Fin _) ≤ i by
        change i.1 - 1 ≤ i.1; omega)
    have hne : f (σ ⟨i.1 - 1, by omega⟩) ≠ f (σ i) := fun heq ↦ by
      have hidx : i.1 - 1 = i.1 := congrArg Fin.val (σ.injective (hf heq))
      omega
    rw [levelSet_eq_suffixSet_of_lt hσ i hi (lt_of_le_of_ne hle hne)]
  · have hi0 : i.1 = 0 := by omega
    have hsuf0 : suffixSet σ i.1 = Set.univ := by rw [hi0, suffixSet_zero]
    rw [levelSet_eq_univ_of_zero hσ i hi0, hsuf0]

/-- Level-set representation of `fCDissim` when $f$ is strictly increasing on a linear order. -/
theorem fCDissim_eq_sum_levelSet_of_strictMono {X : Type*} [Fintype X] [LinearOrder X]
    [MeasurableSpace X] (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X)
    {f : NonnegBddMeasFun X} (hf : StrictMono f)
    {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCDissim op δ μ f =
      ∑ i : Fin (Fintype.card X),
        op (δ (f (σ i)) (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0))
          (μ (f.levelSet (f (σ i)))) :=
  fCDissim_eq_sum_levelSet_of_injective op δ μ hf.injective hσ

/-- Level-set representation of `fCDissim` when $f$ is strictly decreasing on a linear order. -/
theorem fCDissim_eq_sum_levelSet_of_strictAnti {X : Type*} [Fintype X] [LinearOrder X]
    [MeasurableSpace X] (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X)
    {f : NonnegBddMeasFun X} (hf : StrictAnti f)
    {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCDissim op δ μ f =
      ∑ i : Fin (Fintype.card X),
        op (δ (f (σ i)) (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0))
          (μ (f.levelSet (f (σ i)))) :=
  fCDissim_eq_sum_levelSet_of_injective op δ μ hf.injective hσ

/-- Two-element sharpness example showing that when $0 \circ 2 \ne 0 \circ 1$, the $t$-level-set
sum differs from `fCDissim op δ μ f` even for the symmetric counting measure `μ = counting` and
constant function $f \equiv 1/2$ on `Fin 2`. -/
theorem ex411_levelSet_ne {op : ℝ → ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hδ : IsDissimilarity δ) (hop : op 0 2 ≠ op 0 1)
    {σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2}
    (hσ : IsSortingEquiv (NonnegBddMeasFun.const (X := Fin 2) (1 / 2) (by norm_num)) σ) :
    let f := NonnegBddMeasFun.const (X := Fin 2) (1 / 2) (by norm_num)
    let μ := MonotoneMeasure.counting (X := Fin 2)
    (∑ i : Fin (Fintype.card (Fin 2)),
      op (δ (f (σ i)) (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0))
        (μ (f.levelSet (f (σ i))))) ≠ fCDissim op δ μ f := by
  intro f μ
  let i0 : Fin (Fintype.card (Fin 2)) := finCongr (Fintype.card_fin 2).symm 0
  let i1 : Fin (Fintype.card (Fin 2)) := finCongr (Fintype.card_fin 2).symm 1
  have hi0 : ¬ (0 < i0.1) := by decide
  have hi1 : 0 < i1.1 := by decide
  have hf_eq : ∀ j, f (σ j) = 1 / 2 := fun _ ↦ rfl
  have hlvl : ∀ t ≤ (1 / 2 : ℝ), f.levelSet t = Set.univ := fun t ht ↦ by
    ext x; simp only [NonnegBddMeasFun.mem_levelSet_iff, Set.mem_univ, iff_true]; exact ht
  have hμ_univ : μ Set.univ = 2 := by
    rw [MonotoneMeasure.counting_apply, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]; norm_num
  have hsum_lvl : (∑ i : Fin (Fintype.card (Fin 2)),
      op (δ (f (σ i)) (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0))
        (μ (f.levelSet (f (σ i))))) = op (δ (1 / 2) 0) 2 + op 0 2 := by
    rw [← Equiv.sum_comp (finCongr (Fintype.card_fin 2).symm), Fin.sum_univ_two]
    change op (δ (f (σ i0)) (if h : 0 < i0.1 then f (σ ⟨i0.1 - 1, by omega⟩) else 0))
        (μ (f.levelSet (f (σ i0)))) +
      op (δ (f (σ i1)) (if h : 0 < i1.1 then f (σ ⟨i1.1 - 1, by omega⟩) else 0))
        (μ (f.levelSet (f (σ i1)))) = _
    rw [dite_eq_right_of_eq_false (eq_false hi0), dite_eq_left_of_eq_true (eq_true hi1),
      hf_eq, hf_eq, hf_eq, hlvl _ le_rfl, hμ_univ, hδ.self (by norm_num)]
  have hfC : fCDissim op δ μ f = op (δ (1 / 2) 0) 2 + op 0 1 := by
    rw [fCDissim_apply, fCDissimPerm_eq_of_isSymmetric op δ MonotoneMeasure.isSymmetric_counting
      (isSortingEquiv_sortingEquiv f) hσ, fCDissimPerm_apply,
      ← Equiv.sum_comp (finCongr (Fintype.card_fin 2).symm), Fin.sum_univ_two]
    have hμ0 : μ (suffixSet σ i0.1) = 2 := by
      change μ (suffixSet σ 0) = 2; rw [suffixSet_zero, hμ_univ]
    have hμ1 : μ (suffixSet σ i1.1) = 1 := by
      change (suffixSet σ 1).ncard = (1 : ℝ)
      rw [ncard_suffixSet σ (by decide), Fintype.card_fin]; norm_num
    change op (δ (f (σ i0)) (if h : 0 < i0.1 then f (σ ⟨i0.1 - 1, by omega⟩) else 0))
        (μ (suffixSet σ i0.1)) +
      op (δ (f (σ i1)) (if h : 0 < i1.1 then f (σ ⟨i1.1 - 1, by omega⟩) else 0))
        (μ (suffixSet σ i1.1)) = _
    rw [dite_eq_right_of_eq_false (eq_false hi0), dite_eq_left_of_eq_true (eq_true hi1),
      hf_eq, hf_eq, hf_eq, hμ0, hμ1, hδ.self (by norm_num)]
  rw [hsum_lvl, hfC]
  exact fun heq ↦ hop (add_left_cancel heq)

end Papers.arxiv_2102_00064
