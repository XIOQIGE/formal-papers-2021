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

public import Papers.arxiv_2102_00064.Chains
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Connection with the Dissimilarity-Based Operator $\mathfrak{C}_\mu^{\circ,\delta}$

This module formalizes the first half of Section 4 ("Connection with
$\mathfrak{C}^{\circ,\delta}_\mu$") of Boczek, Hutník, and Kaluszka,
*Choquet-Sugeno-like operator based on relation and conditional aggregation operators*
(`arXiv:2102.00064v1`), under standard Lean axioms (the $|X| \ge 3$ coincidence theorems,
unit-interval corollaries, and $t$-level-set representations are formalized in
`Papers.«arxiv-2102.00064».DissimilarityCoincidence`):

- restricted dissimilarity functions `IsRestrictedDissimilarity` on $[0, 1]^2$;
- the dissimilarity-based discrete Choquet-like operator `fCDissimPerm` / `fCDissim`
  ($\mathfrak{C}_\mu^{\circ,\delta}(f)$), its permutation-invariance criteria (including
  necessity of $0 \circ b = 0$ in `zero_left_of_fCDissimPerm_eq`), and its special cases
  (`dChoquetOp`, `fCDissimAbs`, `clampedFCDissimAbs`);
- the chain-based Choquet–Sugeno-like dissimilarity operator `csChainDissimOp` along
  $\mathcal{H}_{\text{chain}}$, $\mathcal{R}^-$, and $\mathscr{A}^{\inf}$;
- exact coincidence characterizations on two-point spaces
  (`csChainDissimOp_eq_fCDissim_card_two_iff`, `csChainDissimOp_eq_fCDissim_fin_two_iff`, and
  `csChainDissimOp_eq_fCDissim_card_two_all_iff`).

## Main declarations

- `IsRestrictedDissimilarity`, `isRestrictedDissimilarity_abs_sub`: restricted dissimilarities.
- `fCDissimPerm`, `fCDissim`, `zero_left_of_fCDissimPerm_eq`, `dChoquetOp`, `fCDissimAbs`,
  `clampedFCDissimAbs`, `csChainDissimOp`: dissimilarity-based operators and permutation
  invariance.
- `csChainDissimOp_eq_fCDissim_card_two_iff`, `csChainDissimOp_eq_fCDissim_fin_two_iff`,
  `csChainDissimOp_eq_fCDissim_card_two_all_iff`: two-element coincidence characterizations.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2102.00064v1`):

- `\label{def:dis}` and footnote (`lines 681--706`), `\label{n:d1a}`, `\label{n:d1b}`:
  `IsRestrictedDissimilarity`, `isRestrictedDissimilarity_abs_sub`, `fCDissimPerm`, `fCDissim`,
  `fCDissimPerm_eq_of_zero_left`, `fCDissimPerm_eq_of_injective`,
  `fCDissimPerm_eq_of_isSymmetric`, `zero_left_of_fCDissimPerm_eq`, `dChoquetOp`, `fCDissimAbs`,
  `clampedFCDissimAbs`, `csChainDissimOp`, `csChainDissimOp_eq_sSup`.
- `\label{n:3h}` (`lines 718--744`): `csChainDissimOp_eq_fCDissim_card_two_iff`,
  `csChainDissimOp_eq_fCDissim_fin_two_iff`, `csChainDissimOp_eq_fCDissim_card_two_all_iff`.
-/

public section

open Set

namespace Papers.arxiv_2102_00064

/-! ### Restricted dissimilarities and the operator $\mathfrak{C}_\mu^{\circ,\delta}$ -/

/-- A *restricted dissimilarity function* on $[0, 1]^2$: maps $[0, 1]^2$ into $[0, 1]$, is
symmetric, vanishes iff its arguments are equal, is monotone along intervals
$0 \le x \le y \le z \le 1$, and attains $1$ iff $\{x, y\} = \{0, 1\}$. -/
def IsRestrictedDissimilarity (δ : ℝ → ℝ → ℝ) : Prop :=
  (∀ ⦃x y⦄, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → δ x y ∈ Set.Icc 0 1) ∧
  (∀ ⦃x y⦄, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → δ x y = δ y x) ∧
  (∀ ⦃x y⦄, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → (δ x y = 0 ↔ x = y)) ∧
  (∀ ⦃x y z⦄, 0 ≤ x → x ≤ y → y ≤ z → z ≤ 1 → δ x y ≤ δ x z ∧ δ y z ≤ δ x z) ∧
  (∀ ⦃x y⦄, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
    (δ x y = 1 ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))

/-- Characterization of `IsRestrictedDissimilarity`. -/
@[simp, grind =]
theorem isRestrictedDissimilarity_iff {δ : ℝ → ℝ → ℝ} :
    IsRestrictedDissimilarity δ ↔
      (∀ ⦃x y⦄, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → δ x y ∈ Set.Icc 0 1) ∧
      (∀ ⦃x y⦄, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → δ x y = δ y x) ∧
      (∀ ⦃x y⦄, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → (δ x y = 0 ↔ x = y)) ∧
      (∀ ⦃x y z⦄, 0 ≤ x → x ≤ y → y ≤ z → z ≤ 1 → δ x y ≤ δ x z ∧ δ y z ≤ δ x z) ∧
      (∀ ⦃x y⦄, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (δ x y = 1 ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) := Iff.rfl

/-- Absolute difference `fun x y ↦ |x - y|` is a restricted dissimilarity on $[0, 1]^2$. -/
theorem isRestrictedDissimilarity_abs_sub :
    IsRestrictedDissimilarity (fun x y ↦ |x - y|) := by
  refine ⟨?_, fun x y _ _ ↦ abs_sub_comm x y,
    fun x y _ _ ↦ abs_eq_zero.trans sub_eq_zero,
    fun x y z hx hxy hyz _ ↦ (isDissimilarity_abs_sub.2.2.2 hx hxy hyz), ?_⟩
  · intro x y hx hy
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩⟩
  · intro x y hx hy
    constructor
    · intro h
      rcases eq_or_eq_neg_of_abs_eq h with h1 | h1
      · right; exact ⟨by linarith [hx.2, hy.1], by linarith [hx.2, hy.1]⟩
      · left; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.1, hy.2]⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Permutation-indexed dissimilarity operator
$\sum_{i=0}^{n-1} \delta(f(\sigma(i)), f(\sigma(i-1))) \circ \mu(B_{(i)})$ with convention
$f(\sigma(-1)) = 0$. -/
def fCDissimPerm {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X)
    (f : NonnegBddMeasFun X) (σ : Fin (Fintype.card X) ≃ X) : ℝ :=
  ∑ i : Fin (Fintype.card X),
    op (δ (f (σ i)) (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0))
      (μ (suffixSet σ i.1))

/-- Definitional unfolding of `fCDissimPerm`. -/
theorem fCDissimPerm_def {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X)
    (f : NonnegBddMeasFun X) :
    fCDissimPerm op δ μ f = fun σ ↦
      ∑ i : Fin (Fintype.card X),
        op (δ (f (σ i)) (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0))
          (μ (suffixSet σ i.1)) := by rfl

/-- Evaluation of `fCDissimPerm`. -/
@[simp, grind =]
theorem fCDissimPerm_apply {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X)
    (f : NonnegBddMeasFun X) (σ : Fin (Fintype.card X) ≃ X) :
    fCDissimPerm op δ μ f σ =
      ∑ i : Fin (Fintype.card X),
        op (δ (f (σ i)) (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0))
          (μ (suffixSet σ i.1)) := by rfl

/-- The dissimilarity-based discrete Choquet-like operator $\mathfrak{C}_\mu^{\circ,\delta}(f)$,
evaluated using the canonical sorting bijection `sortingEquiv f`. -/
noncomputable def fCDissim {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X)
    (f : NonnegBddMeasFun X) : ℝ :=
  fCDissimPerm op δ μ f (sortingEquiv f)

/-- Definitional unfolding of `fCDissim`. -/
theorem fCDissim_def {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) :
    fCDissim op δ μ = fun f ↦ fCDissimPerm op δ μ f (sortingEquiv f) := by rfl

/-- Evaluation of `fCDissim`. -/
@[simp, grind =]
theorem fCDissim_apply {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X)
    (f : NonnegBddMeasFun X) :
    fCDissim op δ μ f = fCDissimPerm op δ μ f (sortingEquiv f) := by rfl

/-- Permutation invariance of `fCDissimPerm` across sorting bijections when $\delta$ is a
dissimilarity function and $0 \circ b = 0$ for all $b \ge 0$. -/
theorem fCDissimPerm_eq_of_zero_left {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {op : ℝ → ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hδ : IsDissimilarity δ) (hop : ∀ ⦃b : ℝ⦄, 0 ≤ b → op 0 b = 0)
    (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    {σ₁ σ₂ : Fin (Fintype.card X) ≃ X}
    (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    fCDissimPerm op δ μ f σ₁ = fCDissimPerm op δ μ f σ₂ := by
  simp only [fCDissimPerm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hval : f (σ₁ i) = f (σ₂ i) := apply_eq_of_isSortingEquiv h₁ h₂ i
  by_cases hi : 0 < i.1
  · simp only [hi, ↓reduceDIte]
    have hprev : f (σ₁ ⟨i.1 - 1, by omega⟩) = f (σ₂ ⟨i.1 - 1, by omega⟩) :=
      apply_eq_of_isSortingEquiv h₁ h₂ ⟨i.1 - 1, by omega⟩
    have hle : f (σ₁ ⟨i.1 - 1, by omega⟩) ≤ f (σ₁ i) :=
      (isSortingEquiv_iff.mp h₁) (show (⟨i.1 - 1, by omega⟩ : Fin _) ≤ i by
        change i.1 - 1 ≤ i.1; omega)
    rcases hle.eq_or_lt with heq | hlt
    · have heq₂ : f (σ₂ ⟨i.1 - 1, by omega⟩) = f (σ₂ i) := by linarith
      rw [← heq, hδ.self (f.nonneg _), ← heq₂, hδ.self (f.nonneg _),
        hop (μ.nonneg MeasurableSet.of_discrete), hop (μ.nonneg MeasurableSet.of_discrete)]
    · have hlt₂ : f (σ₂ ⟨i.1 - 1, by omega⟩) < f (σ₂ i) := by linarith
      have hs₁ := levelSet_eq_suffixSet_of_lt h₁ i hi hlt
      have hs₂ := levelSet_eq_suffixSet_of_lt h₂ i hi hlt₂
      rw [← hs₁, ← hs₂, hval, hprev]
  · have hi0 : i.1 = 0 := by omega
    simp only [hi, ↓reduceDIte]
    rw [hi0, suffixSet_zero, suffixSet_zero, hval]

/-- Permutation invariance of `fCDissimPerm` across sorting bijections when $f$ is injective. -/
theorem fCDissimPerm_eq_of_injective {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X)
    {f : NonnegBddMeasFun X} (hf : Function.Injective f)
    {σ₁ σ₂ : Fin (Fintype.card X) ≃ X}
    (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    fCDissimPerm op δ μ f σ₁ = fCDissimPerm op δ μ f σ₂ := by
  have hσ : σ₁ = σ₂ := Equiv.ext fun i ↦ hf (apply_eq_of_isSortingEquiv h₁ h₂ i)
  rw [hσ]

/-- Permutation invariance of `fCDissimPerm` when $f$ is strictly increasing on a linear order. -/
theorem fCDissimPerm_eq_of_strictMono {X : Type*} [Fintype X] [LinearOrder X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X)
    {f : NonnegBddMeasFun X} (hf : StrictMono f)
    {σ₁ σ₂ : Fin (Fintype.card X) ≃ X}
    (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    fCDissimPerm op δ μ f σ₁ = fCDissimPerm op δ μ f σ₂ :=
  fCDissimPerm_eq_of_injective op δ μ hf.injective h₁ h₂

/-- Permutation invariance of `fCDissimPerm` when $f$ is strictly decreasing on a linear order. -/
theorem fCDissimPerm_eq_of_strictAnti {X : Type*} [Fintype X] [LinearOrder X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X)
    {f : NonnegBddMeasFun X} (hf : StrictAnti f)
    {σ₁ σ₂ : Fin (Fintype.card X) ≃ X}
    (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    fCDissimPerm op δ μ f σ₁ = fCDissimPerm op δ μ f σ₂ :=
  fCDissimPerm_eq_of_injective op δ μ hf.injective h₁ h₂

/-- Permutation invariance of `fCDissimPerm` across sorting bijections when $\mu$ is symmetric. -/
theorem fCDissimPerm_eq_of_isSymmetric {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ) {μ : MonotoneMeasure X} (hμ : μ.IsSymmetric)
    {f : NonnegBddMeasFun X} {σ₁ σ₂ : Fin (Fintype.card X) ≃ X}
    (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    fCDissimPerm op δ μ f σ₁ = fCDissimPerm op δ μ f σ₂ := by
  simp only [fCDissimPerm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hval : f (σ₁ i) = f (σ₂ i) := apply_eq_of_isSortingEquiv h₁ h₂ i
  have hμeq : μ (suffixSet σ₁ i.1) = μ (suffixSet σ₂ i.1) := by
    apply hμ
    rw [ncard_suffixSet σ₁ i.2.le, ncard_suffixSet σ₂ i.2.le]
  by_cases hi : 0 < i.1
  · simp only [hi, ↓reduceDIte, hval, hμeq,
      apply_eq_of_isSortingEquiv h₁ h₂ ⟨i.1 - 1, by omega⟩]
  · simp only [hi, ↓reduceDIte, hval, hμeq]

/-- Necessity of $0 \circ b = 0$ for all $b \ge 0$ in order for `fCDissimPerm` to be invariant
across sorting bijections when $|X| \ge 2$, $\delta$ is a dissimilarity, and $0 \circ 0 = 0$. -/
theorem zero_left_of_fCDissimPerm_eq {X : Type*} [Fintype X] [MeasurableSpace X]
    (hcard : 2 ≤ Fintype.card X)
    {op : ℝ → ℝ → ℝ} {δ : ℝ → ℝ → ℝ} (hδ : IsDissimilarity δ)
    (hop00 : op 0 0 = 0)
    (hperm : ∀ (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X)
      {σ₁ σ₂ : Fin (Fintype.card X) ≃ X},
      IsSortingEquiv f σ₁ → IsSortingEquiv f σ₂ →
      fCDissimPerm op δ μ f σ₁ = fCDissimPerm op δ μ f σ₂) :
    ∀ ⦃b : ℝ⦄, 0 ≤ b → op 0 b = 0 := by
  intro b hb
  classical
  obtain ⟨x₀, x₁, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card X)
  let μ : MonotoneMeasure X :=
    { toFun := fun D ↦ if x₀ ∈ D then b else 0
      map_empty' := by simp
      nonneg' := fun _ _ ↦ by split_ifs <;> linarith
      mono' := fun _ _ _ _ hCD ↦ by
        split_ifs with h1 h2 <;> [exact le_rfl; exact absurd (hCD h1) h2; exact hb; exact le_rfl] }
  let f : NonnegBddMeasFun X := NonnegBddMeasFun.const 1 zero_le_one
  let n := Fintype.card X
  let e : Fin n ≃ X := (Fintype.equivFin X).symm
  let τ : Fin n ≃ X := (Equiv.swap (⟨0, by omega⟩ : Fin n) (e.symm x₁)).trans e
  have hτ0 : τ ⟨0, by omega⟩ = x₁ := by simp [τ]
  have hτx₀ : (⟨0, by omega⟩ : Fin n) ≠ τ.symm x₀ :=
    fun h ↦ hne (by simpa [hτ0] using (congrArg τ h).symm)
  let σ₁ : Fin n ≃ X := (Equiv.swap (⟨n - 1, by omega⟩ : Fin n) (τ.symm x₀)).trans τ
  have hσ₁_last : σ₁ ⟨n - 1, by omega⟩ = x₀ := by simp [σ₁]
  have hσ₁_0 : σ₁ ⟨0, by omega⟩ = x₁ := by
    have h0last : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    simp [σ₁, Equiv.swap_apply_of_ne_of_ne h0last hτx₀, hτ0]
  let σ₂ : Fin n ≃ X := σ₁.trans (Equiv.swap x₀ x₁)
  have hσ₂_0 : σ₂ ⟨0, by omega⟩ = x₀ := by simp [σ₂, hσ₁_0]
  have heq := @hperm μ f σ₁ σ₂ (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
  simp only [fCDissimPerm_apply] at heq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))] at heq
  have h0 : op (δ (f (σ₁ ⟨0, by omega⟩)) (if h : 0 < 0 then f (σ₁ ⟨0 - 1, by omega⟩) else 0))
      (μ (suffixSet σ₁ 0)) =
      op (δ (f (σ₂ ⟨0, by omega⟩)) (if h : 0 < 0 then f (σ₂ ⟨0 - 1, by omega⟩) else 0))
      (μ (suffixSet σ₂ 0)) := by simp [f, suffixSet_zero]
  have hterm : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
      op (δ (f (σ₁ i)) (if h : 0 < i.1 then f (σ₁ ⟨i.1 - 1, by omega⟩) else 0))
        (μ (suffixSet σ₁ i.1)) = op 0 b ∧
      op (δ (f (σ₂ i)) (if h : 0 < i.1 then f (σ₂ ⟨i.1 - 1, by omega⟩) else 0))
        (μ (suffixSet σ₂ i.1)) = 0 := by
    intro i hi
    have hipos : 0 < i.1 := Nat.pos_of_ne_zero fun h0i ↦
      (Finset.mem_erase.mp hi).1 (Fin.ext h0i)
    have hx₁ : x₀ ∈ suffixSet σ₁ i.1 := by
      rw [mem_suffixSet_iff, σ₁.symm_apply_eq.mpr hσ₁_last.symm]; exact Nat.le_sub_one_of_lt i.2
    have hx₂ : x₀ ∉ suffixSet σ₂ i.1 := by
      rw [mem_suffixSet_iff, σ₂.symm_apply_eq.mpr hσ₂_0.symm]; dsimp; omega
    refine ⟨?_, ?_⟩
    · change op (δ (f (σ₁ i)) (if h : 0 < i.1 then f (σ₁ ⟨i.1 - 1, by omega⟩) else 0))
          (if x₀ ∈ suffixSet σ₁ i.1 then b else 0) = op 0 b
      simp [hipos, f, hδ.self zero_le_one, hx₁]
    · change op (δ (f (σ₂ i)) (if h : 0 < i.1 then f (σ₂ ⟨i.1 - 1, by omega⟩) else 0))
          (if x₀ ∈ suffixSet σ₂ i.1 then b else 0) = 0
      simp [hipos, f, hδ.self zero_le_one, hx₂, hop00]
  rw [h0, Finset.sum_congr rfl fun i hi ↦ (hterm i hi).1,
      Finset.sum_congr rfl fun i hi ↦ (hterm i hi).2] at heq
  simp only [Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero] at heq
  have hmul : ((Finset.univ.erase (⟨0, by omega⟩ : Fin n)).card : ℝ) * op 0 b = 0 := by linarith
  refine (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  dsimp [n]; omega

/-- The $d$-Choquet integral $\mathfrak{C}_\mu^{\cdot,\delta}(f)$ with respect to a dissimilarity
function $\delta$. -/
noncomputable def dChoquetOp {X : Type*} [Fintype X] [MeasurableSpace X]
    (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  fCDissim (· * ·) δ μ f

/-- Definitional unfolding of `dChoquetOp`. -/
theorem dChoquetOp_def {X : Type*} [Fintype X] [MeasurableSpace X]
    (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) :
    dChoquetOp δ μ = fCDissim (· * ·) δ μ := by rfl

/-- Evaluation of `dChoquetOp`. -/
@[simp, grind =]
theorem dChoquetOp_apply {X : Type*} [Fintype X] [MeasurableSpace X]
    (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    dChoquetOp δ μ f = fCDissim (· * ·) δ μ f := by rfl

/-- The $\circ$-based discrete Choquet-like integral $\mathfrak{C}_\mu^\circ(f)$ with
$\delta(x, y) = |x - y|$. -/
noncomputable def fCDissimAbs {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  fCDissim op (fun x y ↦ |x - y|) μ f

/-- Definitional unfolding of `fCDissimAbs`. -/
theorem fCDissimAbs_def {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) :
    fCDissimAbs op μ = fCDissim op (fun x y ↦ |x - y|) μ := by rfl

/-- Evaluation of `fCDissimAbs`. -/
@[simp, grind =]
theorem fCDissimAbs_apply {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    fCDissimAbs op μ f = fCDissim op (fun x y ↦ |x - y|) μ f := by rfl

/-- Clamped $\circ$-based discrete Choquet-like integral
$\overline{\mathfrak{C}}_\mu^\circ(f) = \min(1, \mathfrak{C}_\mu^\circ(f))$. -/
noncomputable def clampedFCDissimAbs {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  min 1 (fCDissimAbs op μ f)

/-- Definitional unfolding of `clampedFCDissimAbs`. -/
theorem clampedFCDissimAbs_def {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) :
    clampedFCDissimAbs op μ = fun f ↦ min 1 (fCDissimAbs op μ f) := by rfl

/-- Evaluation of `clampedFCDissimAbs`. -/
@[simp, grind =]
theorem clampedFCDissimAbs_apply {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    clampedFCDissimAbs op μ f = min 1 (fCDissimAbs op μ f) := by rfl

/-- The chain-based Choquet–Sugeno-like dissimilarity operator on $\mathcal{H}_{\text{chain}}$
with $\mathscr{A} = \widehat{\mathscr{A}} = \mathscr{A}^{\inf}$, relation $\mathcal{R}^-$, and
$\mathrm{L}(x, y, z, w) = \delta(x, y) \circ z$. -/
noncomputable def csChainDissimOp {X : Type*} [MeasurableSpace X] [Nonempty X]
    (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X)
    (f : NonnegBddMeasFun X) : ℝ :=
  choquetSugenoOp (decompChain X) (relMinus X) (fun x y z _ ↦ op (δ x y) z)
    (infFamily X) (infFamily X) μ μ.toSignedSetFun f

/-- Definitional unfolding of `csChainDissimOp`. -/
theorem csChainDissimOp_def {X : Type*} [MeasurableSpace X] [Nonempty X]
    (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) :
    csChainDissimOp op δ μ =
      choquetSugenoOp (decompChain X) (relMinus X) (fun x y z _ ↦ op (δ x y) z)
        (infFamily X) (infFamily X) μ μ.toSignedSetFun := by rfl

/-- Evaluation of `csChainDissimOp`. -/
@[simp, grind =]
theorem csChainDissimOp_apply {X : Type*} [MeasurableSpace X] [Nonempty X]
    (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X)
    (f : NonnegBddMeasFun X) :
    csChainDissimOp op δ μ f =
      choquetSugenoOp (decompChain X) (relMinus X) (fun x y z _ ↦ op (δ x y) z)
        (infFamily X) (infFamily X) μ μ.toSignedSetFun f := by rfl

/-- Explicit supremum representation of `csChainDissimOp` over all chains in `decompChain X`. -/
theorem csChainDissimOp_eq_sSup {X : Type*} [MeasurableSpace X] [Nonempty X]
    (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X)
    (f : NonnegBddMeasFun X) :
    csChainDissimOp op δ μ f =
      sSup {r : ℝ | ∃ (𝒟 : Set (Set X)) (h𝒟 : 𝒟 ∈ decompChain X),
        r = ∑ i : Fin (chainLen h𝒟),
          op (δ ((infFamily X).eval (chainSeq h𝒟 i) f)
                ((infFamily X).eval (chainPrev h𝒟 i) f))
             (μ (chainSeq h𝒟 i))} := by
  rw [csChainDissimOp_apply, choquetSugenoOp_def]
  congr 1; ext r; simp only [Set.mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨𝒟, h𝒟, hr⟩ ↦ ⟨𝒟, h𝒟, hr.symm.trans (choquetSugenoTerm_relMinus_eq _ _ _ _ _ _ h𝒟)⟩,
    fun ⟨𝒟, h𝒟, hr⟩ ↦ ⟨𝒟, h𝒟, (choquetSugenoTerm_relMinus_eq _ _ _ _ _ _ h𝒟).trans hr.symm⟩⟩

/-- On a nonempty finite discrete space, the suffix chain associated with any sorting bijection
witnesses `fCDissimPerm op δ μ f σ ≤ csChainDissimOp op δ μ f`. -/
theorem fCDissimPerm_le_csChainDissimOp {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ)
    (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCDissimPerm op δ μ f σ ≤ csChainDissimOp op δ μ f := by
  let S : Fin (Fintype.card X) → Set X := fun i ↦ suffixSet σ i.1
  have hm : 0 < Fintype.card X := Fintype.card_pos
  have hS_mem : ∀ i, S i ∈ nonemptyMeasurableSets X := suffixSet_mem_sigma0 σ
  have hS_anti : StrictAnti S := suffixSet_strictAnti σ
  have h𝒟 : Set.range S ∈ decompChain X :=
    mem_decompChain_range_of_strictAnti hm hS_mem hS_anti
  have hterm : choquetSugenoTerm (relMinus X) (fun x y z _ ↦ op (δ x y) z)
      (infFamily X) (infFamily X) μ μ.toSignedSetFun f (Set.range S) =
      fCDissimPerm op δ μ f σ := by
    rw [choquetSugenoTerm_relMinus_range_of_strictAnti _ _ _ _ _ _ hm hS_mem hS_anti,
      fCDissimPerm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_eval : (infFamily X).eval (S i) f = f (σ i) := infFamily_eval_suffixSet hσ i
    have hprev_eval :
        (infFamily X).eval (if h : 0 < i.1 then S ⟨i.1 - 1, by omega⟩ else ∅) f =
          if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0 := by
      split_ifs with h
      · exact infFamily_eval_suffixSet hσ ⟨i.1 - 1, by omega⟩
      · exact CondAggFamily.eval_empty (infFamily X) f
    rw [hi_eval, hprev_eval]
  rw [← hterm, csChainDissimOp_apply]
  exact choquetSugenoTerm_le_choquetSugenoOp_of_finite h𝒟

/-- On a nonempty finite discrete space, `fCDissim op δ μ f ≤ csChainDissimOp op δ μ f`. -/
theorem fCDissim_le_csChainDissimOp {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (op : ℝ → ℝ → ℝ) (δ : ℝ → ℝ → ℝ)
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    fCDissim op δ μ f ≤ csChainDissimOp op δ μ f :=
  fCDissimPerm_le_csChainDissimOp op δ μ (isSortingEquiv_sortingEquiv f)

/-! ### Coincidence on two-point spaces ($|X| = 2$) -/

private lemma eq_univ_or_singleton_of_card_two {X : Type*}
    (e : Fin 2 ≃ X) {D : Set X} (hne : D.Nonempty) :
    D = Set.univ ∨ D = {e 0} ∨ D = {e 1} := by
  by_cases h0 : e 0 ∈ D <;> by_cases h1 : e 1 ∈ D
  · left; ext x; obtain ⟨i, rfl⟩ := e.surjective x; fin_cases i <;> simp [h0, h1]
  · right; left; ext x; obtain ⟨i, rfl⟩ := e.surjective x; fin_cases i <;> simp [h0, h1]
  · right; right; ext x; obtain ⟨i, rfl⟩ := e.surjective x; fin_cases i <;> simp [h0, h1]
  · obtain ⟨x, hx⟩ := hne; obtain ⟨i, rfl⟩ := e.surjective x; fin_cases i <;> contradiction

private lemma csChainDissimOp_le_fCDissim_card_two {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (hcard : Fintype.card X = 2)
    {op : ℝ → ℝ → ℝ} {δ : ℝ → ℝ → ℝ} (hδ : IsDissimilarity δ)
    (hop_nonneg : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → 0 ≤ op a b)
    (hop_mono : ∀ ⦃a₁ a₂ b₁ b₂ : ℝ⦄, 0 ≤ a₁ → a₁ ≤ a₂ → 0 ≤ b₁ → b₁ ≤ b₂ →
      op a₁ b₁ ≤ op a₂ b₂)
    (hsub : ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y →
      op (δ x₂ 0) y ≤ op (δ x₁ 0) y + op (δ x₂ x₁) y)
    {μ : MonotoneMeasure X} {f : NonnegBddMeasFun X}
    (hzero_or_symm : (∀ ⦃a : ℝ⦄, 0 ≤ a → op 0 a = 0) ∨ μ.IsSymmetric) :
    csChainDissimOp op δ μ f ≤ fCDissim op δ μ f := by
  let σ := sortingEquiv f
  have hσ : IsSortingEquiv f σ := isSortingEquiv_sortingEquiv f
  let e : Fin 2 ≃ X := (finCongr hcard.symm).trans σ
  let i0 : Fin (Fintype.card X) := Fin.cast hcard.symm 0
  let i1 : Fin (Fintype.card X) := Fin.cast hcard.symm 1
  have he0 : e 0 = σ i0 := rfl
  have he1 : e 1 = σ i1 := rfl
  have hx1_nonneg : 0 ≤ f (e 0) := f.nonneg _
  have hx2_nonneg : 0 ≤ f (e 1) := f.nonneg _
  have hx12 : f (e 0) ≤ f (e 1) :=
    (isSortingEquiv_iff.mp hσ) (show i0 ≤ i1 by change 0 ≤ 1; omega)
  have hsuf1 : suffixSet σ 1 = {e 1} := by
    ext x
    simp only [mem_suffixSet_iff, Set.mem_singleton_iff]
    obtain ⟨j, rfl⟩ := e.surjective x
    fin_cases j
    · change (1 ≤ (σ.symm (σ i0)).1) ↔ σ i0 = σ i1
      simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
      exact ⟨fun h ↦ absurd (show 1 ≤ 0 from h) (by omega),
        fun h ↦ absurd (show (0 : ℕ) = 1 from congrArg Fin.val h) (by omega)⟩
    · change (1 ≤ (σ.symm (σ i1)).1) ↔ σ i1 = σ i1
      simp only [Equiv.symm_apply_apply, iff_true]
      change 1 ≤ 1; omega
  have hfC : fCDissim op δ μ f =
      op (δ (f (e 0)) 0) (μ Set.univ) + op (δ (f (e 1)) (f (e 0))) (μ {e 1}) := by
    rw [fCDissim_apply, fCDissimPerm_apply, ← Equiv.sum_comp (finCongr hcard.symm),
      Fin.sum_univ_two]
    change op (δ (f (σ i0)) (if h : 0 < i0.1 then f (σ ⟨i0.1 - 1, by omega⟩) else 0))
        (μ (suffixSet σ i0.1)) +
      op (δ (f (σ i1)) (if h : 0 < i1.1 then f (σ ⟨i1.1 - 1, by omega⟩) else 0))
        (μ (suffixSet σ i1.1)) = _
    have hi0_not : ¬ (0 < i0.1) := by change ¬ 0 < 0; omega
    have hi1_pos : 0 < i1.1 := by change 0 < 1; omega
    have hi1_sub : (⟨i1.1 - 1, by omega⟩ : Fin (Fintype.card X)) = i0 := rfl
    have hs0 : suffixSet σ i0.1 = Set.univ := suffixSet_zero σ
    have hs1 : suffixSet σ i1.1 = {e 1} := hsuf1
    rw [dite_eq_right_of_eq_false (eq_false hi0_not),
      dite_eq_left_of_eq_true (eq_true hi1_pos), hi1_sub, hs0, hs1, he0, he1]
  have hinf_univ : (infFamily X).eval Set.univ f = f (e 0) := by
    rw [← suffixSet_zero σ]
    exact infFamily_eval_suffixSet hσ i0
  have hinf_0 : (infFamily X).eval {e 0} f = f (e 0) := by
    rw [← Finset.coe_singleton, infFamily_eval_finset _ (Finset.singleton_nonempty _) f,
      Finset.inf'_singleton]
  have hinf_1 : (infFamily X).eval {e 1} f = f (e 1) := by
    rw [← Finset.coe_singleton, infFamily_eval_finset _ (Finset.singleton_nonempty _) f,
      Finset.inf'_singleton]
  rw [csChainDissimOp_apply]
  refine choquetSugenoOp_le fun 𝒟 h𝒟 ↦ ?_
  rw [choquetSugenoTerm_relMinus_eq _ _ _ _ _ _ h𝒟, hfC]
  have hl_pos : 0 < chainLen h𝒟 := chainLen_pos h𝒟
  have hl_le : chainLen h𝒟 ≤ 2 := by
    by_contra! hgt
    have h01 : (chainSeq h𝒟 ⟨1, by omega⟩).ncard < (chainSeq h𝒟 ⟨0, by omega⟩).ncard :=
      Set.ncard_lt_ncard (chainSeq_strictAnti h𝒟 (show (⟨0, _⟩ : Fin _) < ⟨1, _⟩ by
        change 0 < 1; omega)) (Set.toFinite _)
    have h12 : (chainSeq h𝒟 ⟨2, by omega⟩).ncard < (chainSeq h𝒟 ⟨1, by omega⟩).ncard :=
      Set.ncard_lt_ncard (chainSeq_strictAnti h𝒟 (show (⟨1, _⟩ : Fin _) < ⟨2, _⟩ by
        change 1 < 2; omega)) (Set.toFinite _)
    have hpos2 : 0 < (chainSeq h𝒟 ⟨2, by omega⟩).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr (chainSeq_mem_sigma0 h𝒟 _).2
    have hmax0 : (chainSeq h𝒟 ⟨0, by omega⟩).ncard ≤ 2 := by
      simpa [Nat.card_eq_fintype_card, hcard] using Set.ncard_le_card (chainSeq h𝒟 ⟨0, by omega⟩)
    omega
  have hl_cases : chainLen h𝒟 = 1 ∨ chainLen h𝒟 = 2 := by omega
  rcases hl_cases with hl1 | hl2
  · rw [← Equiv.sum_comp (finCongr hl1.symm), Fin.sum_univ_one]
    have hc0 : finCongr hl1.symm 0 = ⟨0, hl_pos⟩ := rfl
    rw [hc0, chainPrev_of_eq_zero h𝒟 rfl, CondAggFamily.eval_empty]
    have hD0_ne := (chainSeq_mem_sigma0 h𝒟 ⟨0, hl_pos⟩).2
    rcases eq_univ_or_singleton_of_card_two e hD0_ne with hD0 | hD0 | hD0
    · rw [hD0, hinf_univ]
      have hterm2 : 0 ≤ op (δ (f (e 1)) (f (e 0))) (μ {e 1}) :=
        hop_nonneg (hδ.nonneg hx2_nonneg hx1_nonneg) (μ.nonneg MeasurableSet.of_discrete)
      linarith
    · rw [hD0, hinf_0]
      have h1 : op (δ (f (e 0)) 0) (μ {e 0}) ≤ op (δ (f (e 0)) 0) (μ Set.univ) :=
        hop_mono (hδ.nonneg hx1_nonneg le_rfl) le_rfl (μ.nonneg MeasurableSet.of_discrete)
          (μ.mono MeasurableSet.of_discrete MeasurableSet.univ (Set.subset_univ _))
      have h2 : 0 ≤ op (δ (f (e 1)) (f (e 0))) (μ {e 1}) :=
        hop_nonneg (hδ.nonneg hx2_nonneg hx1_nonneg) (μ.nonneg MeasurableSet.of_discrete)
      linarith
    · rw [hD0, hinf_1]
      have h1 := hsub hx1_nonneg hx12 (μ.nonneg (D := {e 1}) MeasurableSet.of_discrete)
      have h2 : op (δ (f (e 0)) 0) (μ {e 1}) ≤ op (δ (f (e 0)) 0) (μ Set.univ) :=
        hop_mono (hδ.nonneg hx1_nonneg le_rfl) le_rfl (μ.nonneg MeasurableSet.of_discrete)
          (μ.mono MeasurableSet.of_discrete MeasurableSet.univ (Set.subset_univ _))
      linarith
  · rw [← Equiv.sum_comp (finCongr hl2.symm), Fin.sum_univ_two]
    have hc0 : finCongr hl2.symm 0 = ⟨0, hl_pos⟩ := rfl
    have hc1 : finCongr hl2.symm 1 = ⟨1, by omega⟩ := rfl
    have hprev1 : chainPrev h𝒟 ⟨1, by omega⟩ = chainSeq h𝒟 ⟨0, hl_pos⟩ :=
      chainPrev_of_pos h𝒟 (by simp)
    rw [hc0, hc1, chainPrev_of_eq_zero h𝒟 rfl, hprev1, CondAggFamily.eval_empty]
    have hss : chainSeq h𝒟 ⟨1, by omega⟩ ⊂ chainSeq h𝒟 ⟨0, hl_pos⟩ :=
      chainSeq_strictAnti h𝒟 (show (⟨0, hl_pos⟩ : Fin _) < ⟨1, _⟩ by change 0 < 1; omega)
    have hD1_ne := (chainSeq_mem_sigma0 h𝒟 ⟨1, by omega⟩).2
    have hD0_ne := (chainSeq_mem_sigma0 h𝒟 ⟨0, hl_pos⟩).2
    have hD0_univ : chainSeq h𝒟 ⟨0, hl_pos⟩ = Set.univ := by
      have hpos1 : 0 < (chainSeq h𝒟 ⟨1, by omega⟩).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr hD1_ne
      have hlt01 : (chainSeq h𝒟 ⟨1, by omega⟩).ncard < (chainSeq h𝒟 ⟨0, hl_pos⟩).ncard :=
        Set.ncard_lt_ncard hss (Set.toFinite _)
      rcases eq_univ_or_singleton_of_card_two e hD0_ne with h | h | h
      · exact h
      · rw [h, Set.ncard_singleton] at hlt01; omega
      · rw [h, Set.ncard_singleton] at hlt01; omega
    rw [hD0_univ, hinf_univ]
    rcases eq_univ_or_singleton_of_card_two e hD1_ne with hD1 | hD1 | hD1
    · exfalso; rw [hD0_univ, hD1] at hss; exact hss.ne rfl
    · rw [hD1, hinf_0, hδ.self hx1_nonneg]
      have hterm2 : op 0 (μ {e 0}) ≤ op (δ (f (e 1)) (f (e 0))) (μ {e 1}) := by
        rcases hzero_or_symm with hzero | hsymm
        · rw [hzero (μ.nonneg MeasurableSet.of_discrete)]
          exact hop_nonneg (hδ.nonneg hx2_nonneg hx1_nonneg)
            (μ.nonneg MeasurableSet.of_discrete)
        · have hμ01 : μ {e 0} = μ {e 1} := by
            apply hsymm
            simp
          rw [hμ01]
          exact hop_mono le_rfl (hδ.nonneg hx2_nonneg hx1_nonneg)
            (μ.nonneg MeasurableSet.of_discrete) le_rfl
      linarith
    · rw [hD1, hinf_1]

private lemma subadd_two_of_csChainDissimOp_eq_fCDissim {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (hcard : Fintype.card X = 2)
    {op : ℝ → ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (heq : ∀ (f : NonnegBddMeasFun X) (μ : MonotoneMeasure X), μ.IsSymmetric →
      csChainDissimOp op δ μ f = fCDissim op δ μ f) :
    ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y →
      op (δ x₂ 0) y ≤ op (δ x₁ 0) y + op (δ x₂ x₁) y := by
  intro x₁ x₂ y hx₁ hx₁₂ hy
  let σ : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let f : NonnegBddMeasFun X := NonnegBddMeasFun.ofFinite
    (fun x ↦ if (σ.symm x).1 = 0 then x₁ else x₂) (fun _ ↦ by split_ifs <;> linarith)
  have hσ : IsSortingEquiv f σ := by
    rw [isSortingEquiv_iff]; intro a b hab; have ha : a.1 ≤ b.1 := hab
    simp only [f, NonnegBddMeasFun.ofFinite_apply, Equiv.symm_apply_apply]
    split_ifs <;> [exact le_rfl; exact hx₁₂; omega; exact le_rfl]
  let μ : MonotoneMeasure X :=
    { toFun := fun D ↦ if D.ncard = 0 then 0 else y
      map_empty' := by simp
      nonneg' := fun D _ ↦ by split_ifs <;> linarith
      mono' := fun C D _ _ hCD ↦ by
        have hle := Set.ncard_le_ncard hCD (Set.toFinite D)
        split_ifs <;> [exact le_rfl; exact hy; omega; exact le_rfl] }
  have hμ_symm : μ.IsSymmetric := fun C D h ↦ by
    change (if C.ncard = 0 then 0 else y) = (if D.ncard = 0 then 0 else y); rw [h]
  let j0 : Fin (Fintype.card X) := ⟨0, by omega⟩
  let j1 : Fin (Fintype.card X) := ⟨1, by omega⟩
  let S : Fin 1 → Set X := fun _ ↦ {σ j1}
  have hS_mem : ∀ i, S i ∈ nonemptyMeasurableSets X :=
    fun _ ↦ ⟨MeasurableSet.of_discrete, Set.singleton_nonempty _⟩
  have hS_anti : StrictAnti S := fun _ _ hab ↦ absurd hab (by omega)
  have hle_cs : op (δ x₂ 0) y ≤ csChainDissimOp op δ μ f := by
    have hterm : choquetSugenoTerm (relMinus X) (fun x y z _ ↦ op (δ x y) z)
        (infFamily X) (infFamily X) μ μ.toSignedSetFun f (Set.range S) = op (δ x₂ 0) y := by
      rw [choquetSugenoTerm_relMinus_range_of_strictAnti _ _ _ _ _ _
        Nat.zero_lt_one hS_mem hS_anti, Fin.sum_univ_one]
      have hinf1 : (infFamily X).eval {σ j1} f = x₂ := by
        rw [← Finset.coe_singleton, infFamily_eval_finset _ (Finset.singleton_nonempty _) f,
          Finset.inf'_singleton]; simp [f, j1]
      have hμ1 : μ {σ j1} = y := by
        change (if ({σ j1} : Set X).ncard = 0 then 0 else y) = y; simp
      have h0not : ¬ (0 < (0 : Fin 1).1) := by simp
      simp only [S, hinf1, hμ1, h0not, ↓reduceDIte, CondAggFamily.eval_empty]
    rw [← hterm, csChainDissimOp_apply]
    exact choquetSugenoTerm_le_choquetSugenoOp_of_finite
      (mem_decompChain_range_of_strictAnti Nat.zero_lt_one hS_mem hS_anti)
  have hfC : fCDissim op δ μ f = op (δ x₁ 0) y + op (δ x₂ x₁) y := by
    rw [fCDissim_apply,
      fCDissimPerm_eq_of_isSymmetric op δ hμ_symm (isSortingEquiv_sortingEquiv f) hσ,
      fCDissimPerm_apply, ← Equiv.sum_comp (finCongr hcard.symm), Fin.sum_univ_two]
    have hμ0 : μ (suffixSet σ 0) = y := by
      change (if (suffixSet σ 0).ncard = 0 then 0 else y) = y
      rw [ncard_suffixSet σ (by omega), hcard]; simp
    have hμ1 : μ (suffixSet σ 1) = y := by
      change (if (suffixSet σ 1).ncard = 0 then 0 else y) = y
      rw [ncard_suffixSet σ (by omega), hcard]; simp
    have hf0 : f (σ j0) = x₁ := by simp [f, j0]
    have hf1 : f (σ j1) = x₂ := by simp [f, j1]
    change op (δ (f (σ j0)) (if h : 0 < j0.1 then f (σ ⟨j0.1 - 1, by omega⟩) else 0))
        (μ (suffixSet σ 0)) +
      op (δ (f (σ j1)) (if h : 0 < j1.1 then f (σ ⟨j1.1 - 1, by omega⟩) else 0))
        (μ (suffixSet σ 1)) = _
    have hj0_not : ¬ (0 < j0.1) := by change ¬ 0 < 0; omega
    have hj1_pos : 0 < j1.1 := by change 0 < 1; omega
    have hj1_sub : (⟨j1.1 - 1, by omega⟩ : Fin (Fintype.card X)) = j0 := rfl
    rw [dite_eq_right_of_eq_false (eq_false hj0_not),
      dite_eq_left_of_eq_true (eq_true hj1_pos), hj1_sub, hf0, hf1, hμ0, hμ1]
  linarith [heq f μ hμ_symm]

/-- On a two-element discrete space ($|X| = 2$), `csChainDissimOp op δ μ f` coincides with
`fCDissim op δ μ f` for all $f \in \mathbf{F}$ and all symmetric $\mu \in \mathbf{M}$ if and only
if $\delta(x_2, 0) \circ y \le \delta(x_1, 0) \circ y + \delta(x_2, x_1) \circ y$ for all
$0 \le x_1 \le x_2$ and $y \ge 0$. -/
theorem csChainDissimOp_eq_fCDissim_card_two_iff {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (hcard : Fintype.card X = 2)
    {op : ℝ → ℝ → ℝ} {δ : ℝ → ℝ → ℝ} (hδ : IsDissimilarity δ)
    (hop_nonneg : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → 0 ≤ op a b)
    (hop_mono : ∀ ⦃a₁ a₂ b₁ b₂ : ℝ⦄, 0 ≤ a₁ → a₁ ≤ a₂ → 0 ≤ b₁ → b₁ ≤ b₂ →
      op a₁ b₁ ≤ op a₂ b₂) :
    (∀ (f : NonnegBddMeasFun X) (μ : MonotoneMeasure X), μ.IsSymmetric →
      csChainDissimOp op δ μ f = fCDissim op δ μ f) ↔
      ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y →
        op (δ x₂ 0) y ≤ op (δ x₁ 0) y + op (δ x₂ x₁) y :=
  ⟨subadd_two_of_csChainDissimOp_eq_fCDissim hcard, fun hsub f μ hμ ↦ le_antisymm
    (csChainDissimOp_le_fCDissim_card_two hcard hδ hop_nonneg hop_mono hsub (Or.inr hμ))
    (fCDissim_le_csChainDissimOp op δ μ f)⟩

/-- Specialization of `csChainDissimOp_eq_fCDissim_card_two_iff` to `X = Fin 2`. -/
theorem csChainDissimOp_eq_fCDissim_fin_two_iff
    {op : ℝ → ℝ → ℝ} {δ : ℝ → ℝ → ℝ} (hδ : IsDissimilarity δ)
    (hop_nonneg : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → 0 ≤ op a b)
    (hop_mono : ∀ ⦃a₁ a₂ b₁ b₂ : ℝ⦄, 0 ≤ a₁ → a₁ ≤ a₂ → 0 ≤ b₁ → b₁ ≤ b₂ →
      op a₁ b₁ ≤ op a₂ b₂) :
    (∀ (f : NonnegBddMeasFun (Fin 2)) (μ : MonotoneMeasure (Fin 2)), μ.IsSymmetric →
      csChainDissimOp op δ μ f = fCDissim op δ μ f) ↔
      ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y →
        op (δ x₂ 0) y ≤ op (δ x₁ 0) y + op (δ x₂ x₁) y :=
  csChainDissimOp_eq_fCDissim_card_two_iff (Fintype.card_fin 2) hδ hop_nonneg hop_mono

/-- On a two-element discrete space ($|X| = 2$) under $0 \circ a = 0$ for all $a \ge 0$,
`csChainDissimOp op δ μ f` coincides with `fCDissim op δ μ f` for all
$(f, \mu) \in \mathbf{F} \times \mathbf{M}$ if and only if
$\delta(x_2, 0) \circ y \le \delta(x_1, 0) \circ y + \delta(x_2, x_1) \circ y$ for all
$0 \le x_1 \le x_2$ and $y \ge 0$. -/
theorem csChainDissimOp_eq_fCDissim_card_two_all_iff {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (hcard : Fintype.card X = 2)
    {op : ℝ → ℝ → ℝ} {δ : ℝ → ℝ → ℝ} (hδ : IsDissimilarity δ)
    (hop_nonneg : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → 0 ≤ op a b)
    (hop_mono : ∀ ⦃a₁ a₂ b₁ b₂ : ℝ⦄, 0 ≤ a₁ → a₁ ≤ a₂ → 0 ≤ b₁ → b₁ ≤ b₂ →
      op a₁ b₁ ≤ op a₂ b₂)
    (hop_zero : ∀ ⦃a : ℝ⦄, 0 ≤ a → op 0 a = 0) :
    (∀ (f : NonnegBddMeasFun X) (μ : MonotoneMeasure X),
      csChainDissimOp op δ μ f = fCDissim op δ μ f) ↔
      ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y →
        op (δ x₂ 0) y ≤ op (δ x₁ 0) y + op (δ x₂ x₁) y :=
  ⟨fun hall ↦ subadd_two_of_csChainDissimOp_eq_fCDissim hcard (fun f μ _ ↦ hall f μ),
   fun hsub f μ ↦ le_antisymm
     (csChainDissimOp_le_fCDissim_card_two hcard hδ hop_nonneg hop_mono hsub (Or.inl hop_zero))
     (fCDissim_le_csChainDissimOp op δ μ f)⟩


end Papers.arxiv_2102_00064
