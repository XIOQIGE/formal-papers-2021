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

public import PaperLib.Statistics.Dependence.Copula.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2102_00064.Chains

/-!
# Pairwise Fusion Operators, Copulas, and Extended Interaction Operators

This module formalizes the last two subsections of Section 4 ("Connection with
$\mathfrak{C}_{\mu}^{(\mathrm{F}_1,\mathrm{F}_2)}$" and "Connection with
$\mathfrak{IE}_\mu^{\circ,\mathsf{I}}$") of Boczek, Hutník, and Kaluszka,
*Choquet-Sugeno-like operator based on relation and conditional aggregation operators*
(`arXiv:2102.00064v1`), under standard Lean axioms:

- the finite-space pairwise Choquet-like operator `fCPairPerm` / `fCPair`
  ($\mathfrak{C}_\mu^{(\mathrm{F}_1, \mathrm{F}_2)}$), its reindexed summation identity, its
  invariance across sorting permutations when $\mathrm{F}_1 = \mathrm{F}_2$, when $f$ is injective
  (including strictly monotone or strictly antitone $f$), or when $\mu$ is symmetric, and its
  $C_{\mathrm{F}_1 \mathrm{F}_2}$-integral reduction when $\mathrm{F}_1(a, \mu(X)) = a$ and
  $\mathrm{F}_2(0, \mu(X)) = 0$;
- the chain-based Choquet–Sugeno-like specialization `csChainPairOp`
  ($\mathrm{CS}^{(\mathrm{F}_1, \mathrm{F}_2)}_{\mathcal{H}_{\text{chain}},
  \mathscr{A}^{\inf}, \mathscr{A}^{\inf}}$) along $\mathcal{R}^-$, pairwise $2$-increasing pairs
  `IsPairwiseTwoIncreasingOn` / `IsPairwiseTwoIncreasing`, canonical bivariate copulas
  `ProbabilityTheory.Copula`, coincidence of `csChainPairOp` with `fCPair` for symmetric monotone
  measures, and the $\mathrm{CC}$-integral corollary for copulas on unit-bounded data;
- the $t$-level-set representation of `fCPair` when $\mathrm{F}_1 = \mathrm{F}_2$ or when $f$ is
  injective, together with the two-point counterexample `ex414_levelSet_ne` showing failure for
  $\mathrm{F}_1 = \mathrm{F}$ and $\mathrm{F}_2 = c \mathrm{F}$ ($c \in (0, 1)$) under a symmetric
  monotone measure;
- extended interaction operators `ExtInteractionOp` ($\mathsf{I}$) with canonical infimum instance
  `infExtInteractionOp`, the Möbius-based operator `ieOp` ($\mathfrak{IE}_\mu^{\circ, \mathsf{I}}$),
  the $\ell^p$ and Łukasiewicz conditional aggregation counterexamples (`lpCondAggFamily`,
  `lukasiewiczCondAggFamily`), the embedding `ExtInteractionOp.toCondAggFamily` into conjunctive
  FCAs, and the coincidence of `ieOp` with `choquetSugenoOp` over `decompOne`.

## Main declarations

- `fCPairPerm`, `fCPair`, `fCPairPerm_eq_reindexed`:
  the operator $\mathfrak{C}_\mu^{(\mathrm{F}_1, \mathrm{F}_2)}$ and its reindexed form.
- `csChainPairOp`, `csChainPairOp_eq_sSup`: the chain operator along $\mathcal{R}^-$ with kernel
  $\mathrm{L}(x, y, z, w) = \mathrm{F}_1(x, z) - \mathrm{F}_2(y, z)$.
- `IsPairwiseTwoIncreasingOn`, `IsPairwiseTwoIncreasing`, `isPairwiseTwoIncreasingOn_copula`:
  pairwise $2$-increasing pairs and connection to `ProbabilityTheory.Copula`.
- `csChainPairOp_eq_fCPair`, `csChainPairOp_copula_eq_fCPair`,
  `csChainPairOp_copula_cdf_eq_fCPair`: coincidence theorems for symmetric monotone measures and
  for copulas on capacities.
- `fCPair_same_eq_sum_levelSet`, `fCPair_eq_sum_levelSet_of_injective`, `ex414_levelSet_ne`:
  $t$-level-set representations and two-point counterexample.
- `ExtInteractionOp`, `infExtInteractionOp`, `ieOp`: extended interaction operators and
  $\mathfrak{IE}_\mu^{\circ, \mathsf{I}}$.
- `lpCondAggFamily`, `ex415_lp_not_anti_set`, `lukasiewiczCondAggFamily`,
  `ex415_lukasiewicz_not_map_singleton`, `ex415_lukasiewicz_not_anti_set`: conditional aggregation
  operators violating interaction axioms.
- `ExtInteractionOp.toCondAggFamily`, `ExtInteractionOp.isConjunctive_toCondAggFamily`,
  `ieOp_eq_choquetSugenoOp`: embedding into conjunctive FCAs and coincidence with the generalized
  Lovász extension.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2102.00064v1`):

- `\label{n:cf1}` (`lines 859--870`): `fCPairPerm`, `fCPair`,
  `fCPairPerm_same_eq_of_isSortingEquiv`, `fCPairPerm_eq_of_injective`,
  `fCPairPerm_eq_of_isSymmetric`.
- `\label{n:cf2}` (`lines 866--869`): `fCPairPerm_eq_reindexed`, `fCPair_eq_reindexed`.
- `\label{n:cf1a}` and $C_{\mathrm{F}_1 \mathrm{F}_2}$-integral reduction (`lines 872--882`):
  `fCPair_copula_eq_cdf`, `fCPair_copula_mem_Icc`, `fCPair_copula_cdf_mem_Icc`,
  `fCPairPerm_eq_head_add_sum`, `fCPair_eq_head_add_sum_of_unitBounded`.
- `\label{n:cf3}` (`lines 885--891`): `csChainPairOp`, `csChainPairOp_eq_sSup`.
- Pairwise $2$-increasing pairs and copulas (`lines 894--900`): `IsPairwiseTwoIncreasingOn`,
  `IsPairwiseTwoIncreasing`, `isPairwiseTwoIncreasingOn_copula`,
  `isPairwiseTwoIncreasingOn_copula_cdf`.
- `\label{tw:4.11}` (Theorem 4.13, `lines 904--961`) and copula corollary (`lines 963--965`):
  `csChainPairOp_eq_fCPair`, `csChainPairOp_copula_eq_fCPair`,
  `csChainPairOp_copula_cdf_eq_fCPair`.
- `\label{n:4c}` (`lines 967--976`) and Example 4.14 (`lines 980--988`):
  `fCPairPerm_same_eq_sum_levelSet`, `fCPair_same_eq_sum_levelSet`,
  `fCPairPerm_eq_sum_levelSet_of_injective`, `fCPair_eq_sum_levelSet_of_injective`,
  `fCPair_eq_sum_levelSet_of_strictMono`, `fCPair_eq_sum_levelSet_of_strictAnti`,
  `ex414Fun`, `ex414_levelSet_sum_eq`, `ex414_fCPair_eq`, `ex414_levelSet_ne`.
- `\label{ie:n1}` (`lines 995--1008`): `ExtInteractionOp`, `infExtInteractionOp`, `ieOp`.
- Example 4.15 (`lines 1016--1021`): `lpCondAggOp`, `lpCondAggFamily`, `ex415_lp_not_anti_set`,
  `lukasiewiczCondAggOp`, `lukasiewiczCondAggFamily`, `ex415_lukasiewicz_not_map_singleton`,
  `ex415_lukasiewicz_not_anti_set`.
- `\label{pro:4.12}` (Proposition 4.16, `lines 1027--1038`): `ExtInteractionOp.toCondAggOp`,
  `ExtInteractionOp.toCondAggFamily`, `ExtInteractionOp.isConjunctive_toCondAggFamily`.
- Theorem 4.17 (`lines 1052--1055`, referencing `\label{n:chm1}`): `ieOp_eq_choquetSugenoOp`.

## Formalization notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2102_00064

/-! ### Pairwise fusion operator $\mathfrak{C}_\mu^{(\mathrm{F}_1, \mathrm{F}_2)}$ -/

section PairwiseOp

private lemma sum_pair_sub_reindex {m : ℕ} (hm : 0 < m) (F₁ F₂ : ℝ → ℝ → ℝ)
    (a b : Fin m → ℝ) (a₀ : ℝ) :
    (∑ i : Fin m,
        (F₁ (a i) (b i) - F₂ (if h : 0 < i.1 then a ⟨i.1 - 1, by omega⟩ else a₀) (b i))) =
      (∑ i : Fin (m - 1),
        (F₁ (a ⟨i.1, by omega⟩) (b ⟨i.1, by omega⟩) -
          F₂ (a ⟨i.1, by omega⟩) (b ⟨i.1 + 1, by omega⟩))) +
      F₁ (a ⟨m - 1, by omega⟩) (b ⟨m - 1, by omega⟩) - F₂ a₀ (b ⟨0, hm⟩) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ, Finset.sum_sub_distrib]
  have h0 : (if h : 0 < (0 : Fin (k + 1)).1 then a ⟨(0 : Fin (k + 1)).1 - 1, by omega⟩ else a₀) =
      a₀ := rfl
  have hsucc : ∀ i : Fin k,
      (if h : 0 < (i.succ).1 then a ⟨(i.succ).1 - 1, by omega⟩ else a₀) = a i.castSucc := fun i ↦
    dite_eq_left_of_eq_true (eq_true (Nat.succ_pos i.1))
  simp only [h0, hsucc]
  change (∑ i : Fin k, F₁ (a i.castSucc) (b i.castSucc)) + F₁ (a (Fin.last k)) (b (Fin.last k)) -
      (F₂ a₀ (b 0) + ∑ i : Fin k, F₂ (a i.castSucc) (b i.succ)) =
    (∑ i : Fin k, F₁ (a i.castSucc) (b i.castSucc) -
      ∑ i : Fin k, F₂ (a i.castSucc) (b i.succ)) +
      F₁ (a (Fin.last k)) (b (Fin.last k)) - F₂ a₀ (b 0)
  ring

private lemma isSortingEquiv_unique_of_injective {X : Type*} [Fintype X] [MeasurableSpace X]
    {f : NonnegBddMeasFun X} (hf : Function.Injective f)
    {σ₁ σ₂ : Fin (Fintype.card X) ≃ X} (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    σ₁ = σ₂ := by
  ext i; exact hf (apply_eq_of_isSortingEquiv h₁ h₂ i)

private lemma levelSet_eq_suffixSet_of_injective {X : Type*} [Fintype X] [MeasurableSpace X]
    {f : NonnegBddMeasFun X} (hf : Function.Injective f)
    {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) (i : Fin (Fintype.card X)) :
    f.levelSet (f (σ i)) = suffixSet σ i.1 := by
  rcases Nat.eq_zero_or_pos i.1 with hi | hi
  · rw [levelSet_eq_univ_of_zero hσ i hi, hi, suffixSet_zero]
  · refine levelSet_eq_suffixSet_of_lt hσ i hi (lt_of_le_of_ne ?_ fun heq ↦ ?_)
    · exact (isSortingEquiv_iff.mp hσ) (show (⟨i.1 - 1, by omega⟩ : Fin _) ≤ i by
        change i.1 - 1 ≤ i.1; omega)
    · have hval : i.1 - 1 = i.1 := congrArg Fin.val (σ.injective (hf heq))
      omega

/-- Permutation-indexed pairwise Choquet-like sum
$\sum_{i=0}^{n-1} (\mathrm{F}_1(f(\sigma(i)), \mu(B_{(i)})) -
\mathrm{F}_2(f(\sigma(i - 1)), \mu(B_{(i)})))$ with $f(\sigma(-1)) = 0$. -/
noncomputable def fCPairPerm {X : Type*} [Fintype X] [MeasurableSpace X]
    (F₁ F₂ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X)
    (σ : Fin (Fintype.card X) ≃ X) : ℝ :=
  ∑ i : Fin (Fintype.card X),
    (F₁ (f (σ i)) (μ (suffixSet σ i.1)) -
      F₂ (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0) (μ (suffixSet σ i.1)))

/-- Definitional unfolding of `fCPairPerm`. -/
theorem fCPairPerm_def {X : Type*} [Fintype X] [MeasurableSpace X]
    (F₁ F₂ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X)
    (σ : Fin (Fintype.card X) ≃ X) :
    fCPairPerm F₁ F₂ μ f σ =
      ∑ i : Fin (Fintype.card X),
        (F₁ (f (σ i)) (μ (suffixSet σ i.1)) -
          F₂ (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0) (μ (suffixSet σ i.1))) :=
  rfl

/-- The pairwise Choquet-like operator $\mathfrak{C}_\mu^{(\mathrm{F}_1, \mathrm{F}_2)}(f)$
evaluated via `sortingEquiv f`. -/
noncomputable def fCPair {X : Type*} [Fintype X] [MeasurableSpace X]
    (F₁ F₂ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  fCPairPerm F₁ F₂ μ f (sortingEquiv f)

/-- Definitional unfolding of `fCPair`. -/
theorem fCPair_def {X : Type*} [Fintype X] [MeasurableSpace X]
    (F₁ F₂ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    fCPair F₁ F₂ μ f = fCPairPerm F₁ F₂ μ f (sortingEquiv f) := rfl

/-- Reindexed summation formula for `fCPairPerm` on a nonempty finite space, grouping each
order statistic $f(\sigma(i))$ with $\mu(B_{(i)})$ and $\mu(B_{(i+1)})$. -/
theorem fCPairPerm_eq_reindexed {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    (F₁ F₂ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X)
    (σ : Fin (Fintype.card X) ≃ X) :
    fCPairPerm F₁ F₂ μ f σ =
      (∑ i : Fin (Fintype.card X - 1),
        (F₁ (f (σ ⟨i.1, by have := Fintype.card_pos (α := X); omega⟩)) (μ (suffixSet σ i.1)) -
          F₂ (f (σ ⟨i.1, by have := Fintype.card_pos (α := X); omega⟩))
            (μ (suffixSet σ (i.1 + 1))))) +
      F₁ (f (σ ⟨Fintype.card X - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩))
        (μ (suffixSet σ (Fintype.card X - 1))) -
      F₂ 0 (μ (suffixSet σ 0)) :=
  sum_pair_sub_reindex Fintype.card_pos F₁ F₂ (fun i ↦ f (σ i)) (fun i ↦ μ (suffixSet σ i.1)) 0

/-- Reindexed summation formula for `fCPair` on a nonempty finite space. -/
theorem fCPair_eq_reindexed {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    (F₁ F₂ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    fCPair F₁ F₂ μ f =
      (∑ i : Fin (Fintype.card X - 1),
        (F₁ (f (sortingEquiv f ⟨i.1, by have := Fintype.card_pos (α := X); omega⟩))
            (μ (suffixSet (sortingEquiv f) i.1)) -
          F₂ (f (sortingEquiv f ⟨i.1, by have := Fintype.card_pos (α := X); omega⟩))
            (μ (suffixSet (sortingEquiv f) (i.1 + 1))))) +
      F₁ (f (sortingEquiv f ⟨Fintype.card X - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩))
        (μ (suffixSet (sortingEquiv f) (Fintype.card X - 1))) -
      F₂ 0 (μ (suffixSet (sortingEquiv f) 0)) :=
  fCPairPerm_eq_reindexed F₁ F₂ μ f (sortingEquiv f)

/-- When $\mathrm{F}_1 = \mathrm{F}_2 = \mathrm{F}$, `fCPairPerm` is independent of the choice of
sorting bijection for `f`. -/
theorem fCPairPerm_same_eq_of_isSortingEquiv {X : Type*} [Fintype X] [MeasurableSpace X]
    (F : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    {σ₁ σ₂ : Fin (Fintype.card X) ≃ X} (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    fCPairPerm F F μ f σ₁ = fCPairPerm F F μ f σ₂ := by
  rw [fCPairPerm_def, fCPairPerm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfi : f (σ₁ i) = f (σ₂ i) := apply_eq_of_isSortingEquiv h₁ h₂ i
  rcases Nat.eq_zero_or_pos i.1 with hi | hi
  · have hnot : ¬ (0 < i.1) := by omega
    have hs₁ : suffixSet σ₁ i.1 = Set.univ := by rw [hi, suffixSet_zero]
    have hs₂ : suffixSet σ₂ i.1 = Set.univ := by rw [hi, suffixSet_zero]
    rw [dite_eq_right_of_eq_false (eq_false hnot), dite_eq_right_of_eq_false (eq_false hnot),
      hs₁, hs₂, hfi]
  · rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hi)]
    have hfprev : f (σ₁ ⟨i.1 - 1, by omega⟩) = f (σ₂ ⟨i.1 - 1, by omega⟩) :=
      apply_eq_of_isSortingEquiv h₁ h₂ ⟨i.1 - 1, by omega⟩
    have hle : f (σ₁ ⟨i.1 - 1, by omega⟩) ≤ f (σ₁ i) :=
      (isSortingEquiv_iff.mp h₁) (show (⟨i.1 - 1, by omega⟩ : Fin _) ≤ i by
        change i.1 - 1 ≤ i.1; omega)
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, show f (σ₂ ⟨i.1 - 1, by omega⟩) = f (σ₂ i) by linarith, sub_self, sub_self]
    · have hsuf : suffixSet σ₁ i.1 = suffixSet σ₂ i.1 := by
        rw [← levelSet_eq_suffixSet_of_lt h₁ i hi hlt,
          ← levelSet_eq_suffixSet_of_lt h₂ i hi (by linarith), hfi]
      rw [hfi, hfprev, hsuf]

/-- When $\mathrm{F}_1 = \mathrm{F}_2 = \mathrm{F}$, `fCPairPerm` at any sorting bijection equals
`fCPair`. -/
theorem fCPairPerm_same_eq_fCPair {X : Type*} [Fintype X] [MeasurableSpace X]
    (F : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCPairPerm F F μ f σ = fCPair F F μ f :=
  fCPairPerm_same_eq_of_isSortingEquiv F μ hσ (isSortingEquiv_sortingEquiv f)

/-- When `f` is injective, `fCPairPerm` is independent of the choice of sorting bijection. -/
theorem fCPairPerm_eq_of_injective {X : Type*} [Fintype X] [MeasurableSpace X]
    (F₁ F₂ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    (hf : Function.Injective f) {σ₁ σ₂ : Fin (Fintype.card X) ≃ X}
    (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    fCPairPerm F₁ F₂ μ f σ₁ = fCPairPerm F₁ F₂ μ f σ₂ := by
  rw [isSortingEquiv_unique_of_injective hf h₁ h₂]

/-- When `f` is injective, `fCPairPerm` at any sorting bijection equals `fCPair`. -/
theorem fCPairPerm_eq_fCPair_of_injective {X : Type*} [Fintype X] [MeasurableSpace X]
    (F₁ F₂ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    (hf : Function.Injective f) {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCPairPerm F₁ F₂ μ f σ = fCPair F₁ F₂ μ f :=
  fCPairPerm_eq_of_injective F₁ F₂ μ hf hσ (isSortingEquiv_sortingEquiv f)

/-- When `f` is strictly increasing on a linearly ordered finite space, `fCPairPerm` at any sorting
bijection equals `fCPair`. -/
theorem fCPairPerm_eq_fCPair_of_strictMono {X : Type*} [Fintype X] [LinearOrder X]
    [MeasurableSpace X] (F₁ F₂ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    (hf : StrictMono f) {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCPairPerm F₁ F₂ μ f σ = fCPair F₁ F₂ μ f :=
  fCPairPerm_eq_fCPair_of_injective F₁ F₂ μ hf.injective hσ

/-- When `f` is strictly decreasing on a linearly ordered finite space, `fCPairPerm` at any sorting
bijection equals `fCPair`. -/
theorem fCPairPerm_eq_fCPair_of_strictAnti {X : Type*} [Fintype X] [LinearOrder X]
    [MeasurableSpace X] (F₁ F₂ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    (hf : StrictAnti f) {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCPairPerm F₁ F₂ μ f σ = fCPair F₁ F₂ μ f :=
  fCPairPerm_eq_fCPair_of_injective F₁ F₂ μ hf.injective hσ

/-- When `μ` is symmetric, `fCPairPerm` is independent of the choice of sorting bijection for
`f`. -/
theorem fCPairPerm_eq_of_isSymmetric {X : Type*} [Fintype X] [MeasurableSpace X]
    (F₁ F₂ : ℝ → ℝ → ℝ) {μ : MonotoneMeasure X} (hμ : μ.IsSymmetric)
    {f : NonnegBddMeasFun X} {σ₁ σ₂ : Fin (Fintype.card X) ≃ X}
    (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    fCPairPerm F₁ F₂ μ f σ₁ = fCPairPerm F₁ F₂ μ f σ₂ := by
  rw [fCPairPerm_def, fCPairPerm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hμi : μ (suffixSet σ₁ i.1) = μ (suffixSet σ₂ i.1) := by
    apply MonotoneMeasure.isSymmetric_iff.mp hμ
    rw [ncard_suffixSet σ₁ i.2.le, ncard_suffixSet σ₂ i.2.le]
  have hprev :
      (if h : 0 < i.1 then f (σ₁ ⟨i.1 - 1, by omega⟩) else 0) =
        (if h : 0 < i.1 then f (σ₂ ⟨i.1 - 1, by omega⟩) else 0) := by
    split_ifs with h
    · exact apply_eq_of_isSortingEquiv h₁ h₂ ⟨i.1 - 1, by omega⟩
    · rfl
  rw [apply_eq_of_isSortingEquiv h₁ h₂ i, hμi, hprev]

/-- When `μ` is symmetric, `fCPairPerm` at any sorting bijection equals `fCPair`. -/
theorem fCPairPerm_eq_fCPair_of_isSymmetric {X : Type*} [Fintype X] [MeasurableSpace X]
    (F₁ F₂ : ℝ → ℝ → ℝ) {μ : MonotoneMeasure X} (hμ : μ.IsSymmetric)
    {f : NonnegBddMeasFun X} {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCPairPerm F₁ F₂ μ f σ = fCPair F₁ F₂ μ f :=
  fCPairPerm_eq_of_isSymmetric F₁ F₂ hμ hσ (isSortingEquiv_sortingEquiv f)

/-- Head-plus-tail $C_{\mathrm{F}_1 \mathrm{F}_2}$-integral reduction of `fCPairPerm` when
$\mathrm{F}_1(f(\sigma(0)), \mu(X)) = f(\sigma(0))$ and $\mathrm{F}_2(0, \mu(X)) = 0$. -/
theorem fCPairPerm_eq_head_add_sum {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    (F₁ F₂ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X)
    (σ : Fin (Fintype.card X) ≃ X)
    (hF₁ : F₁ (f (σ ⟨0, Fintype.card_pos⟩)) (μ Set.univ) = f (σ ⟨0, Fintype.card_pos⟩))
    (hF₂ : F₂ 0 (μ Set.univ) = 0) :
    fCPairPerm F₁ F₂ μ f σ =
      f (σ ⟨0, Fintype.card_pos⟩) +
        ∑ i : Fin (Fintype.card X - 1),
          (F₁ (f (σ ⟨i.1 + 1, by have := Fintype.card_pos (α := X); omega⟩))
              (μ (suffixSet σ (i.1 + 1))) -
            F₂ (f (σ ⟨i.1, by have := Fintype.card_pos (α := X); omega⟩))
              (μ (suffixSet σ (i.1 + 1)))) := by
  rw [fCPairPerm_def]
  have hcard : 0 < Fintype.card X := Fintype.card_pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
  let e : Fin (k + 1) ≃ Fin (Fintype.card X) := finCongr hk.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
  have head_eq :
      F₁ (f (σ (e 0))) (μ (suffixSet σ (e 0).1)) -
          F₂ (if h : 0 < (e 0).1 then f (σ ⟨(e 0).1 - 1, by omega⟩) else 0)
            (μ (suffixSet σ (e 0).1)) =
        f (σ ⟨0, hcard⟩) := by
    change F₁ (f (σ ⟨0, hcard⟩)) (μ (suffixSet σ 0)) - F₂ 0 (μ (suffixSet σ 0)) =
      f (σ ⟨0, hcard⟩)
    rw [suffixSet_zero, hF₁, hF₂, sub_zero]
  rw [head_eq]
  congr 1
  refine Fintype.sum_equiv (finCongr (show k = Fintype.card X - 1 by omega)) _ _ fun i ↦ ?_
  change F₁ (f (σ ⟨i.1 + 1, _⟩)) (μ (suffixSet σ (i.1 + 1))) -
      F₂ (if h : 0 < i.1 + 1 then f (σ ⟨(i.1 + 1) - 1, by omega⟩) else 0)
        (μ (suffixSet σ (i.1 + 1))) = _
  rw [dite_eq_left_of_eq_true (eq_true (Nat.succ_pos i.1))]
  rfl

/-- On unit-bounded data $(f, \mu) \in \mathbf{F}^1 \times \mathbf{M}^1$, if
$\mathrm{F}_1, \mathrm{F}_2 : [0, 1]^2 \to [0, 1]$ satisfy $\mathrm{F}_2 \le \mathrm{F}_1$ and
$\mathrm{F}_1(a, \mu(X)) = a$ for all $a \in [0, 1]$, then `fCPair` reduces to the
$C_{\mathrm{F}_1 \mathrm{F}_2}$-integral form
$f_{(0)} + \sum_{i=1}^{n-1} (\mathrm{F}_1(f_{(i)}, \mu(B_{(i)})) -
\mathrm{F}_2(f_{(i-1)}, \mu(B_{(i)})))$. -/
theorem fCPair_eq_head_add_sum_of_unitBounded {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] {F₁ F₂ : ℝ → ℝ → ℝ} {μ : MonotoneMeasure X} {f : NonnegBddMeasFun X}
    (hf : f.IsUnitBounded) (hμ : μ.IsCapacity)
    (hF : ∀ ⦃x y : ℝ⦄, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → 0 ≤ F₂ x y ∧ F₂ x y ≤ F₁ x y)
    (hF₁_univ : ∀ a ∈ Set.Icc (0 : ℝ) 1, F₁ a (μ Set.univ) = a) :
    fCPair F₁ F₂ μ f =
      f (sortingEquiv f ⟨0, Fintype.card_pos⟩) +
        ∑ i : Fin (Fintype.card X - 1),
          (F₁ (f (sortingEquiv f ⟨i.1 + 1, by have := Fintype.card_pos (α := X); omega⟩))
              (μ (suffixSet (sortingEquiv f) (i.1 + 1))) -
            F₂ (f (sortingEquiv f ⟨i.1, by have := Fintype.card_pos (α := X); omega⟩))
              (μ (suffixSet (sortingEquiv f) (i.1 + 1)))) := by
  have huniv_mem : μ Set.univ ∈ Set.Icc (0 : ℝ) 1 := by
    rw [MonotoneMeasure.isCapacity_iff.mp hμ]; exact ⟨zero_le_one, le_rfl⟩
  have hf0_mem : f (sortingEquiv f ⟨0, Fintype.card_pos⟩) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨f.nonneg _, NonnegBddMeasFun.isUnitBounded_iff.mp hf _⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hF₂_zero : F₂ 0 (μ Set.univ) = 0 := by
    have hbounds := hF h0_mem huniv_mem
    linarith [hF₁_univ 0 h0_mem]
  exact fCPairPerm_eq_head_add_sum F₁ F₂ μ f (sortingEquiv f) (hF₁_univ _ hf0_mem) hF₂_zero

end PairwiseOp

/-! ### Chain operator `csChainPairOp`, pairwise $2$-increasing pairs, and copulas -/

/-- The Choquet–Sugeno-like chain operator
$\mathrm{CS}^{(\mathrm{F}_1, \mathrm{F}_2)}_{\mathcal{H}_{\text{chain}},
\mathscr{A}^{\inf}, \mathscr{A}^{\inf}}(f, \mu)$ along $\mathcal{R}^-$ with kernel
$\mathrm{L}(x, y, z, w) = \mathrm{F}_1(x, z) - \mathrm{F}_2(y, z)$. -/
noncomputable def csChainPairOp {X : Type*} [MeasurableSpace X] [Nonempty X]
    (F₁ F₂ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  choquetSugenoOp (decompChain X) (relMinus X) (fun x y z _ ↦ F₁ x z - F₂ y z)
    (infFamily X) (infFamily X) μ μ.toSignedSetFun f

/-- Definitional unfolding of `csChainPairOp`. -/
theorem csChainPairOp_def {X : Type*} [MeasurableSpace X] [Nonempty X]
    (F₁ F₂ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    csChainPairOp F₁ F₂ μ f =
      choquetSugenoOp (decompChain X) (relMinus X) (fun x y z _ ↦ F₁ x z - F₂ y z)
        (infFamily X) (infFamily X) μ μ.toSignedSetFun f := rfl

/-- Explicit supremum-over-chains representation of `csChainPairOp` with $D_{-1} = \emptyset$. -/
theorem csChainPairOp_eq_sSup {X : Type*} [MeasurableSpace X] [Nonempty X]
    (F₁ F₂ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    csChainPairOp F₁ F₂ μ f =
      sSup (Set.range fun 𝒟 : decompChain X ↦
        ∑ i : Fin (chainLen 𝒟.2),
          (F₁ ((infFamily X).eval (chainSeq 𝒟.2 i) f) (μ (chainSeq 𝒟.2 i)) -
            F₂ ((infFamily X).eval (chainPrev 𝒟.2 i) f) (μ (chainSeq 𝒟.2 i)))) := by
  rw [csChainPairOp_def, choquetSugenoOp_def]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_range]
  exact ⟨fun ⟨𝒟, h𝒟, hy⟩ ↦ ⟨⟨𝒟, h𝒟⟩,
      (choquetSugenoTerm_relMinus_eq (fun x y z _ ↦ F₁ x z - F₂ y z)
        (infFamily X) (infFamily X) μ μ.toSignedSetFun f h𝒟).symm.trans hy⟩,
    fun ⟨⟨𝒟, h𝒟⟩, hy⟩ ↦ ⟨𝒟, h𝒟,
      (choquetSugenoTerm_relMinus_eq (fun x y z _ ↦ F₁ x z - F₂ y z)
        (infFamily X) (infFamily X) μ μ.toSignedSetFun f h𝒟).trans hy⟩⟩

/-- A pair $(\mathrm{F}_1, \mathrm{F}_2)$ is *pairwise $2$-increasing* on $E_1 \times E_2$ if
$\mathrm{F}_1(x_1, y_2) - \mathrm{F}_2(x_1, y_1) \le
\mathrm{F}_1(x_2, y_2) - \mathrm{F}_2(x_2, y_1)$ whenever $x_1, x_2 \in E_1$ ($x_1 \le x_2$) and
$y_1, y_2 \in E_2$ ($y_1 \le y_2$). -/
def IsPairwiseTwoIncreasingOn (E₁ E₂ : Set ℝ) (F₁ F₂ : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ∈ E₁ → x₂ ∈ E₁ → x₁ ≤ x₂ →
    y₁ ∈ E₂ → y₂ ∈ E₂ → y₁ ≤ y₂ → F₁ x₁ y₂ - F₂ x₁ y₁ ≤ F₁ x₂ y₂ - F₂ x₂ y₁

@[simp, grind =]
theorem isPairwiseTwoIncreasingOn_iff {E₁ E₂ : Set ℝ} {F₁ F₂ : ℝ → ℝ → ℝ} :
    IsPairwiseTwoIncreasingOn E₁ E₂ F₁ F₂ ↔
      ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ∈ E₁ → x₂ ∈ E₁ → x₁ ≤ x₂ →
        y₁ ∈ E₂ → y₂ ∈ E₂ → y₁ ≤ y₂ → F₁ x₁ y₂ - F₂ x₁ y₁ ≤ F₁ x₂ y₂ - F₂ x₂ y₁ := Iff.rfl

/-- A pair $(\mathrm{F}_1, \mathrm{F}_2)$ is *pairwise $2$-increasing* on $[0, \infty)^2$. -/
def IsPairwiseTwoIncreasing (F₁ F₂ : ℝ → ℝ → ℝ) : Prop :=
  IsPairwiseTwoIncreasingOn (Set.Ici 0) (Set.Ici 0) F₁ F₂

/-- Definitional unfolding of `IsPairwiseTwoIncreasing`. -/
theorem isPairwiseTwoIncreasing_def (F₁ F₂ : ℝ → ℝ → ℝ) :
    IsPairwiseTwoIncreasing F₁ F₂ = IsPairwiseTwoIncreasingOn (Set.Ici 0) (Set.Ici 0) F₁ F₂ :=
  rfl

@[simp, grind =]
theorem isPairwiseTwoIncreasing_iff {F₁ F₂ : ℝ → ℝ → ℝ} :
    IsPairwiseTwoIncreasing F₁ F₂ ↔
      ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ →
        F₁ x₁ y₂ - F₂ x₁ y₁ ≤ F₁ x₂ y₂ - F₂ x₂ y₁ := by
  rw [isPairwiseTwoIncreasing_def, isPairwiseTwoIncreasingOn_iff]; simp only [Set.mem_Ici]
  exact ⟨fun h x₁ x₂ y₁ y₂ hx₁ hx₁₂ hy₁ hy₁₂ ↦
      h hx₁ (hx₁.trans hx₁₂) hx₁₂ hy₁ (hy₁.trans hy₁₂) hy₁₂,
    fun h x₁ x₂ y₁ y₂ hx₁ _ hx₁₂ hy₁ _ hy₁₂ ↦ h hx₁ hx₁₂ hy₁ hy₁₂⟩

/-- Any pair $(\mathrm{F}_1, \mathrm{F}_2)$ whose restrictions to $[0, 1]^2$ agree with a bivariate
copula $C$ is pairwise $2$-increasing on $[0, 1]^2$. -/
theorem isPairwiseTwoIncreasingOn_copula (C : ProbabilityTheory.Copula) {F₁ F₂ : ℝ → ℝ → ℝ}
    (hF₁ : ∀ u v : unitInterval, F₁ u v = C u v)
    (hF₂ : ∀ u v : unitInterval, F₂ u v = C u v) :
    IsPairwiseTwoIncreasingOn (Set.Icc 0 1) (Set.Icc 0 1) F₁ F₂ := by
  intro x₁ x₂ y₁ y₂ hx₁ hx₂ hx₁₂ hy₁ hy₂ hy₁₂
  let u₁ : unitInterval := ⟨x₁, hx₁⟩
  let u₂ : unitInterval := ⟨x₂, hx₂⟩
  let v₁ : unitInterval := ⟨y₁, hy₁⟩
  let v₂ : unitInterval := ⟨y₂, hy₂⟩
  have hvol := C.rectVol_nonneg (show u₁ ≤ u₂ from hx₁₂) (show v₁ ≤ v₂ from hy₁₂)
  rw [ProbabilityTheory.Copula.rectVol_def] at hvol
  rw [show F₁ x₁ y₂ = C u₁ v₂ from hF₁ u₁ v₂, show F₂ x₁ y₁ = C u₁ v₁ from hF₂ u₁ v₁,
    show F₁ x₂ y₂ = C u₂ v₂ from hF₂ u₂ v₂ ▸ (hF₁ u₂ v₂).trans (hF₂ u₂ v₂).symm,
    show F₂ x₂ y₁ = C u₂ v₁ from hF₂ u₂ v₁]
  linarith [show F₁ x₂ y₂ = C u₂ v₂ from hF₁ u₂ v₂]

/-- For any bivariate copula $C$, the pair $(C.\mathrm{cdf}, C.\mathrm{cdf})$ is pairwise
$2$-increasing on $[0, 1]^2$. -/
theorem isPairwiseTwoIncreasingOn_copula_cdf (C : ProbabilityTheory.Copula) :
    IsPairwiseTwoIncreasingOn (Set.Icc 0 1) (Set.Icc 0 1) C.cdf C.cdf :=
  isPairwiseTwoIncreasingOn_copula C C.cdf_coe C.cdf_coe

/-- On unit-bounded data $(f, \mu) \in \mathbf{F}^1 \times \mathbf{M}^1$, `fCPair F₁ F₂ μ f`
depends only on the restriction of $(\mathrm{F}_1, \mathrm{F}_2)$ to $[0, 1]^2$: if
$\mathrm{F}_1|_{[0, 1]^2} = \mathrm{F}_2|_{[0, 1]^2} = C$ for a copula $C$, it equals the
$\mathrm{CC}$-integral `fCPair C.cdf C.cdf μ f`. -/
theorem fCPair_copula_eq_cdf {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (C : ProbabilityTheory.Copula) {F₁ F₂ : ℝ → ℝ → ℝ}
    (hF₁ : ∀ u v : unitInterval, F₁ u v = C u v)
    (hF₂ : ∀ u v : unitInterval, F₂ u v = C u v)
    {μ : MonotoneMeasure X} (hμ : μ.IsCapacity) {f : NonnegBddMeasFun X} (hf : f.IsUnitBounded) :
    fCPair F₁ F₂ μ f = fCPair C.cdf C.cdf μ f := by
  rw [fCPair_def, fCPair_def, fCPairPerm_def, fCPairPerm_def]
  let σ := sortingEquiv f
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let ui : unitInterval := ⟨f (σ i), f.nonneg _, NonnegBddMeasFun.isUnitBounded_iff.mp hf _⟩
  let vi : unitInterval := ⟨μ (suffixSet σ i.1), μ.nonneg MeasurableSet.of_discrete,
    μ.le_one_of_isCapacity hμ MeasurableSet.of_discrete⟩
  let uprev : unitInterval :=
    if h : 0 < i.1 then
      ⟨f (σ ⟨i.1 - 1, by omega⟩), f.nonneg _, NonnegBddMeasFun.isUnitBounded_iff.mp hf _⟩
    else 0
  have huprev_coe : (uprev : ℝ) = if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0 := by
    dsimp only [uprev]; split_ifs <;> rfl
  rw [← huprev_coe, show f (σ i) = (ui : ℝ) from rfl,
    show μ (suffixSet σ i.1) = (vi : ℝ) from rfl, hF₁ ui vi, hF₂ uprev vi,
    C.cdf_coe ui vi, C.cdf_coe uprev vi]

/-- For any copula $C$, unit-bounded $f \in \mathbf{F}^1$, and capacity $\mu \in \mathbf{M}^1$ on a
nonempty finite discrete space, the $\mathrm{CC}$-integral `fCPair C.cdf C.cdf μ f` takes values in
$[0, 1]$. -/
theorem fCPair_copula_cdf_mem_Icc {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (C : ProbabilityTheory.Copula)
    {μ : MonotoneMeasure X} (hμ : μ.IsCapacity) {f : NonnegBddMeasFun X} (hf : f.IsUnitBounded) :
    fCPair C.cdf C.cdf μ f ∈ Set.Icc (0 : ℝ) 1 := by
  let σ := sortingEquiv f
  have hσ : IsSortingEquiv f σ := isSortingEquiv_sortingEquiv f
  let u : Fin (Fintype.card X) → unitInterval :=
    fun i ↦ ⟨f (σ i), f.nonneg _, NonnegBddMeasFun.isUnitBounded_iff.mp hf _⟩
  let v : Fin (Fintype.card X) → unitInterval :=
    fun i ↦ ⟨μ (suffixSet σ i.1), μ.nonneg MeasurableSet.of_discrete,
      μ.le_one_of_isCapacity hμ MeasurableSet.of_discrete⟩
  rw [fCPair_def, fCPairPerm_def]
  refine ⟨Finset.sum_nonneg fun i _ ↦ ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos i.1 with hi | hi
    · rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ 0 < i.1)),
        show f (σ i) = (u i : ℝ) from rfl, show μ (suffixSet σ i.1) = (v i : ℝ) from rfl,
        C.cdf_coe, show (0 : ℝ) = ((0 : unitInterval) : ℝ) from rfl, C.cdf_coe, C.zero_left,
        sub_zero]
      exact C.nonneg (u i) (v i)
    · rw [dite_eq_left_of_eq_true (eq_true hi),
        show f (σ i) = (u i : ℝ) from rfl,
        show f (σ ⟨i.1 - 1, by omega⟩) = (u ⟨i.1 - 1, by omega⟩ : ℝ) from rfl,
        show μ (suffixSet σ i.1) = (v i : ℝ) from rfl, C.cdf_coe, C.cdf_coe]
      have hle : u ⟨i.1 - 1, by omega⟩ ≤ u i :=
        (isSortingEquiv_iff.mp hσ) (show (⟨i.1 - 1, by omega⟩ : Fin _) ≤ i by
          change i.1 - 1 ≤ i.1; omega)
      exact sub_nonneg.mpr (C.mono_left hle (v i))
  · have hterm_le : ∀ i : Fin (Fintype.card X),
        C.cdf (f (σ i)) (μ (suffixSet σ i.1)) -
            C.cdf (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0) (μ (suffixSet σ i.1)) ≤
          f (σ i) - (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0) := fun i ↦ by
      rcases Nat.eq_zero_or_pos i.1 with hi | hi
      · rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ 0 < i.1)),
          C.cdf_of_nonpos_left le_rfl, sub_zero, sub_zero,
          show f (σ i) = (u i : ℝ) from rfl, show μ (suffixSet σ i.1) = (v i : ℝ) from rfl,
          C.cdf_coe]
        exact C.le_left (u i) (v i)
      · rw [dite_eq_left_of_eq_true (eq_true hi),
          show f (σ i) = (u i : ℝ) from rfl,
          show f (σ ⟨i.1 - 1, by omega⟩) = (u ⟨i.1 - 1, by omega⟩ : ℝ) from rfl,
          show μ (suffixSet σ i.1) = (v i : ℝ) from rfl, C.cdf_coe, C.cdf_coe]
        have hle : u ⟨i.1 - 1, by omega⟩ ≤ u i :=
          (isSortingEquiv_iff.mp hσ) (show (⟨i.1 - 1, by omega⟩ : Fin _) ≤ i by
            change i.1 - 1 ≤ i.1; omega)
        exact C.sub_le_left hle (v i)
    have htel := sum_pair_sub_reindex Fintype.card_pos (fun x _ ↦ x) (fun x _ ↦ x)
      (fun i ↦ f (σ i)) (fun _ ↦ (0 : ℝ)) 0
    simp only [sub_self, Finset.sum_const_zero, zero_add, sub_zero] at htel
    exact (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans
      (htel.le.trans (NonnegBddMeasFun.isUnitBounded_iff.mp hf _))

/-- Whenever $\mathrm{F}_1|_{[0, 1]^2} = \mathrm{F}_2|_{[0, 1]^2} = C$ for a copula $C$,
`fCPair F₁ F₂ μ f` takes values in $[0, 1]$ for all $(f, \mu) \in \mathbf{F}^1 \times \mathbf{M}^1$
on a nonempty finite discrete space. -/
theorem fCPair_copula_mem_Icc {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (C : ProbabilityTheory.Copula)
    {F₁ F₂ : ℝ → ℝ → ℝ}
    (hF₁ : ∀ u v : unitInterval, F₁ u v = C u v)
    (hF₂ : ∀ u v : unitInterval, F₂ u v = C u v)
    {μ : MonotoneMeasure X} (hμ : μ.IsCapacity) {f : NonnegBddMeasFun X} (hf : f.IsUnitBounded) :
    fCPair F₁ F₂ μ f ∈ Set.Icc (0 : ℝ) 1 := by
  rw [fCPair_copula_eq_cdf C hF₁ hF₂ hμ hf]
  exact fCPair_copula_cdf_mem_Icc C hμ hf

/-! ### Coincidence theorem for `csChainPairOp` and `fCPair` -/

section Coincidence

private lemma sum_Ico_telescope {m : ℕ} (g : ℕ → ℝ) (κ : ℕ → ℕ)
    (hmono : ∀ j < m, κ j ≤ κ (j + 1)) :
    κ 0 ≤ κ m ∧
      (∑ j ∈ Finset.range m, ∑ i ∈ Finset.Ico (κ j) (κ (j + 1)), g i) =
        ∑ i ∈ Finset.Ico (κ 0) (κ m), g i := by
  induction m with
  | zero => exact ⟨le_rfl, by simp⟩
  | succ m ih =>
    obtain ⟨h0m, hsum⟩ := ih (fun j hj ↦ hmono j (Nat.lt_succ_of_lt hj))
    have hm1 : κ m ≤ κ (m + 1) := hmono m (Nat.lt_succ_self m)
    refine ⟨h0m.trans hm1, ?_⟩
    rw [Finset.sum_range_succ, hsum, Finset.sum_Ico_consecutive g h0m hm1]

private lemma suffixPairStep_bounds {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {E₁ E₂ : Set ℝ}
    {F₁ F₂ : ℝ → ℝ → ℝ} {μ : MonotoneMeasure X} {f : NonnegBddMeasFun X}
    {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ)
    (hfE₁ : ∀ x, f x ∈ E₁) (hμE₂ : ∀ ⦃D : Set X⦄, MeasurableSet D → μ D ∈ E₂)
    (hpair : IsPairwiseTwoIncreasingOn E₁ E₂ F₁ F₂)
    (hF₁_mono : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄,
      x₁ ∈ E₁ → x₂ ∈ E₁ → x₁ ≤ x₂ → y₁ ∈ E₂ → y₂ ∈ E₂ → y₁ ≤ y₂ → F₁ x₁ y₁ ≤ F₁ x₂ y₂)
    (hF₁₂ : ∀ ⦃x y : ℝ⦄, x ∈ E₁ → y ∈ E₂ → F₂ x y ≤ F₁ x y) :
    let stepTerm : ℕ → ℝ := fun i ↦
      if hi : i < Fintype.card X then
        F₁ (f (σ ⟨i, hi⟩)) (μ (suffixSet σ i)) - F₂ (f (σ ⟨i, hi⟩)) (μ (suffixSet σ (i + 1)))
      else 0
    (∀ i, i + 1 < Fintype.card X → 0 ≤ stepTerm i) ∧
    (∀ d p : ℕ, ∀ hq : p + 1 + d < Fintype.card X,
      F₁ (f (σ ⟨p, by omega⟩)) (μ (suffixSet σ p)) -
          F₂ (f (σ ⟨p, by omega⟩)) (μ (suffixSet σ (p + 1 + d))) ≤
        ∑ i ∈ Finset.Ico p (p + 1 + d), stepTerm i) ∧
    (∀ d r : ℕ, r + d = Fintype.card X - 1 → ∀ hr : r < Fintype.card X,
      F₁ (f (σ ⟨r, hr⟩)) (μ (suffixSet σ r)) ≤
        (∑ i ∈ Finset.Ico r (Fintype.card X - 1), stepTerm i) +
          F₁ (f (σ ⟨Fintype.card X - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩))
            (μ (suffixSet σ (Fintype.card X - 1)))) := by
  intro stepTerm
  have hsuf_E₂ : ∀ m : ℕ, μ (suffixSet σ m) ∈ E₂ := fun _ ↦ hμE₂ MeasurableSet.of_discrete
  have hsuf_mono : ∀ ⦃m₁ m₂ : ℕ⦄, m₁ ≤ m₂ → μ (suffixSet σ m₂) ≤ μ (suffixSet σ m₁) :=
    fun _ _ hm ↦ μ.mono MeasurableSet.of_discrete MeasurableSet.of_discrete
      (suffixSet_antitone σ hm)
  refine ⟨fun i hi ↦ ?_, fun d ↦ ?_, fun d ↦ ?_⟩
  · have hin : i < Fintype.card X := by omega
    dsimp only [stepTerm]; rw [dite_eq_left_of_eq_true (eq_true hin)]
    linarith [hF₁₂ (hfE₁ (σ ⟨i, hin⟩)) (hsuf_E₂ (i + 1)),
      hF₁_mono (hfE₁ (σ ⟨i, hin⟩)) (hfE₁ (σ ⟨i, hin⟩)) le_rfl (hsuf_E₂ (i + 1)) (hsuf_E₂ i)
        (hsuf_mono (Nat.le_succ i))]
  · induction d with
    | zero =>
      intro p hp
      have hpn : p < Fintype.card X := by omega
      simp only [Nat.add_zero, Nat.Ico_succ_singleton, Finset.sum_singleton, stepTerm,
        dite_eq_left_of_eq_true (eq_true hpn), le_rfl]
    | succ d ih =>
      intro p hp
      have hpn : p < Fintype.card X := by omega
      have hp1 : p + 1 < Fintype.card X := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : p < p + 1 + (d + 1))]
      have hhead : stepTerm p = F₁ (f (σ ⟨p, hpn⟩)) (μ (suffixSet σ p)) -
          F₂ (f (σ ⟨p, hpn⟩)) (μ (suffixSet σ (p + 1))) := by
        dsimp only [stepTerm]; rw [dite_eq_left_of_eq_true (eq_true hpn)]
      have hfp : f (σ ⟨p, hpn⟩) ≤ f (σ ⟨p + 1, hp1⟩) :=
        (isSortingEquiv_iff.mp hσ) (show (⟨p, hpn⟩ : Fin _) ≤ ⟨p + 1, hp1⟩ by
          change p ≤ p + 1; omega)
      have hih := ih (p + 1) (by omega)
      simp only [show (p + 1) + 1 + d = p + 1 + (d + 1) by omega] at hih
      linarith [hF₁₂ (hfE₁ (σ ⟨p, hpn⟩)) (hsuf_E₂ (p + 1)),
        hpair (hfE₁ (σ ⟨p, hpn⟩)) (hfE₁ (σ ⟨p + 1, hp1⟩)) hfp
          (hsuf_E₂ (p + 1 + (d + 1))) (hsuf_E₂ (p + 1))
          (hsuf_mono (show p + 1 ≤ p + 1 + (d + 1) by omega))]
  · induction d with
    | zero =>
      intro r hrd hr
      have hreq : r = Fintype.card X - 1 := by omega
      subst hreq; simp
    | succ d ihd =>
      intro r hrd hr
      have hr1 : r + 1 < Fintype.card X := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : r < Fintype.card X - 1)]
      have hstep_r : stepTerm r = F₁ (f (σ ⟨r, hr⟩)) (μ (suffixSet σ r)) -
          F₂ (f (σ ⟨r, hr⟩)) (μ (suffixSet σ (r + 1))) := by
        dsimp only [stepTerm]; rw [dite_eq_left_of_eq_true (eq_true hr)]
      have hfr : f (σ ⟨r, hr⟩) ≤ f (σ ⟨r + 1, hr1⟩) :=
        (isSortingEquiv_iff.mp hσ) (show (⟨r, hr⟩ : Fin _) ≤ ⟨r + 1, hr1⟩ by
          change r ≤ r + 1; omega)
      linarith [ihd (r + 1) (by omega) hr1, hF₁₂ (hfE₁ (σ ⟨r, hr⟩)) (hsuf_E₂ (r + 1)),
        hF₁_mono (hfE₁ (σ ⟨r, hr⟩)) (hfE₁ (σ ⟨r + 1, hr1⟩)) hfr
          (hsuf_E₂ (r + 1)) (hsuf_E₂ (r + 1)) le_rfl]

private lemma csChainPairOp_eq_fCPair_on {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {E₁ E₂ : Set ℝ}
    {F₁ F₂ : ℝ → ℝ → ℝ} {μ : MonotoneMeasure X} {f : NonnegBddMeasFun X}
    (hfE₁ : ∀ x, f x ∈ E₁)
    (hinfE₁ : ∀ ⦃D : Set X⦄, D ∈ nonemptyMeasurableSets X → (infFamily X).eval D f ∈ E₁)
    (hμE₂ : ∀ ⦃D : Set X⦄, MeasurableSet D → μ D ∈ E₂)
    (hpair : IsPairwiseTwoIncreasingOn E₁ E₂ F₁ F₂)
    (hF₁_mono : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄,
      x₁ ∈ E₁ → x₂ ∈ E₁ → x₁ ≤ x₂ → y₁ ∈ E₂ → y₂ ∈ E₂ → y₁ ≤ y₂ → F₁ x₁ y₁ ≤ F₁ x₂ y₂)
    (hF₁₂ : ∀ ⦃x y : ℝ⦄, x ∈ E₁ → y ∈ E₂ → F₂ x y ≤ F₁ x y)
    (hF₂_zero : ∀ ⦃b : ℝ⦄, b ∈ E₂ → F₂ 0 b = 0)
    (hμ_symm : μ.IsSymmetric) :
    csChainPairOp F₁ F₂ μ f = fCPair F₁ F₂ μ f := by
  have hn : 0 < Fintype.card X := Fintype.card_pos
  let σ := sortingEquiv f
  have hσ : IsSortingEquiv f σ := isSortingEquiv_sortingEquiv f
  apply le_antisymm
  · rw [csChainPairOp_def]
    refine choquetSugenoOp_le fun 𝒟 h𝒟 ↦ ?_
    have hl : 0 < chainLen h𝒟 := chainLen_pos h𝒟
    rw [choquetSugenoTerm_relMinus_eq _ _ _ _ _ _ h𝒟]
    have hprev_eq : ∀ i : Fin (chainLen h𝒟),
        (infFamily X).eval (chainPrev h𝒟 i) f =
          if h : 0 < i.1 then (infFamily X).eval (chainSeq h𝒟 ⟨i.1 - 1, by omega⟩) f else 0 := by
      intro i
      by_cases hi : 0 < i.1
      · rw [chainPrev_of_pos h𝒟 hi, dite_eq_left_of_eq_true (eq_true hi)]
      · rw [chainPrev_of_eq_zero h𝒟 (by omega), CondAggFamily.eval_empty,
          dite_eq_right_of_eq_false (eq_false hi)]
    simp_rw [hprev_eq]
    rw [sum_pair_sub_reindex hl F₁ F₂ (fun i ↦ (infFamily X).eval (chainSeq h𝒟 i) f)
      (fun i ↦ μ (chainSeq h𝒟 i)) 0,
      hF₂_zero (hμE₂ (mem_nonemptyMeasurableSets_iff.mp (chainSeq_mem_sigma0 h𝒟 ⟨0, hl⟩)).1),
      sub_zero]
    let stepTerm : ℕ → ℝ := fun i ↦
      if hi : i < Fintype.card X then
        F₁ (f (σ ⟨i, hi⟩)) (μ (suffixSet σ i)) - F₂ (f (σ ⟨i, hi⟩)) (μ (suffixSet σ (i + 1)))
      else 0
    obtain ⟨hstep_nonneg, hinterp, hright_tail⟩ :=
      suffixPairStep_bounds hσ hfE₁ hμE₂ hpair hF₁_mono hF₁₂
    let κ : ℕ → ℕ := fun j ↦
      if hj : j < chainLen h𝒟 then Fintype.card X - (chainSeq h𝒟 ⟨j, hj⟩).ncard else Fintype.card X
    have hκ_spec : ∀ (j : ℕ) (hj : j < chainLen h𝒟), ∃ hlt : κ j < Fintype.card X,
        μ (chainSeq h𝒟 ⟨j, hj⟩) = μ (suffixSet σ (κ j)) ∧
        (infFamily X).eval (chainSeq h𝒟 ⟨j, hj⟩) f ≤ f (σ ⟨κ j, hlt⟩) := fun j hj ↦ by
      obtain ⟨hk, hcard, hinf⟩ :=
        infFamily_eval_le_sorted_of_mem_sigma0 hσ (chainSeq_mem_sigma0 h𝒟 ⟨j, hj⟩)
      have hκj : κ j = Fintype.card X - (chainSeq h𝒟 ⟨j, hj⟩).ncard := by
        dsimp only [κ]; rw [dite_eq_left_of_eq_true (eq_true hj)]
      refine ⟨hκj ▸ hk, hκj ▸ MonotoneMeasure.isSymmetric_iff.mp hμ_symm hcard.symm,
        hinf.trans_eq ?_⟩
      congr 2; ext; exact hκj.symm
    have hκ_strict : ∀ j : Fin (chainLen h𝒟 - 1), κ j.1 < κ (j.1 + 1) := fun j ↦ by
      have hj0 : j.1 < chainLen h𝒟 := by omega
      have hj1 : j.1 + 1 < chainLen h𝒟 := by omega
      have hssub : chainSeq h𝒟 ⟨j.1 + 1, hj1⟩ ⊂ chainSeq h𝒟 ⟨j.1, hj0⟩ :=
        chainSeq_strictAnti h𝒟 (show (⟨j.1, hj0⟩ : Fin _) < ⟨j.1 + 1, hj1⟩ by
          change j.1 < j.1 + 1; omega)
      have hncard_lt := Set.ncard_lt_ncard hssub (Set.toFinite _)
      have hncard_le : (chainSeq h𝒟 ⟨j.1, hj0⟩).ncard ≤ Fintype.card X := by
        simpa [Nat.card_eq_fintype_card] using Set.ncard_le_card (chainSeq h𝒟 ⟨j.1, hj0⟩)
      dsimp only [κ]
      rw [dite_eq_left_of_eq_true (eq_true hj0), dite_eq_left_of_eq_true (eq_true hj1)]
      omega
    have htel_κ := sum_Ico_telescope stepTerm κ (fun j hj ↦ (hκ_strict ⟨j, hj⟩).le)
    have hsum_le :
        (∑ j : Fin (chainLen h𝒟 - 1),
            (F₁ ((infFamily X).eval (chainSeq h𝒟 ⟨j.1, by omega⟩) f)
                (μ (chainSeq h𝒟 ⟨j.1, by omega⟩)) -
              F₂ ((infFamily X).eval (chainSeq h𝒟 ⟨j.1, by omega⟩) f)
                (μ (chainSeq h𝒟 ⟨j.1 + 1, by omega⟩)))) ≤
          ∑ i ∈ Finset.Ico (κ 0) (κ (chainLen h𝒟 - 1)), stepTerm i := by
      rw [← htel_κ.2, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      obtain ⟨hk₀, hμ₀, hinf₀⟩ := hκ_spec j.1 (by omega)
      obtain ⟨hk₁, hμ₁, _⟩ := hκ_spec (j.1 + 1) (by omega)
      have hD₀_mem := chainSeq_mem_sigma0 h𝒟 ⟨j.1, by omega⟩
      have hD₁_mem := chainSeq_mem_sigma0 h𝒟 ⟨j.1 + 1, by omega⟩
      have hμ_le : μ (chainSeq h𝒟 ⟨j.1 + 1, by omega⟩) ≤ μ (chainSeq h𝒟 ⟨j.1, by omega⟩) :=
        μ.mono (mem_nonemptyMeasurableSets_iff.mp hD₁_mem).1
          (mem_nonemptyMeasurableSets_iff.mp hD₀_mem).1
          (chainSeq_antitone h𝒟 (show (⟨j.1, by omega⟩ : Fin _) ≤ ⟨j.1 + 1, by omega⟩ by
            change j.1 ≤ j.1 + 1; omega))
      have hp1 := hpair (hinfE₁ hD₀_mem) (hfE₁ _) hinf₀
        (hμE₂ (mem_nonemptyMeasurableSets_iff.mp hD₁_mem).1)
        (hμE₂ (mem_nonemptyMeasurableSets_iff.mp hD₀_mem).1) hμ_le
      rw [hμ₀, hμ₁] at hp1 ⊢
      have hk_lt : κ j.1 < κ (j.1 + 1) := hκ_strict j
      have hp2 := hinterp (κ (j.1 + 1) - (κ j.1 + 1)) (κ j.1) (by omega)
      simp only [show κ j.1 + 1 + (κ (j.1 + 1) - (κ j.1 + 1)) = κ (j.1 + 1) by omega] at hp2
      exact hp1.trans hp2
    obtain ⟨hklast, hμlast, hinflast⟩ := hκ_spec (chainLen h𝒟 - 1) (by omega)
    have hlast_le :
        F₁ ((infFamily X).eval (chainSeq h𝒟 ⟨chainLen h𝒟 - 1, by omega⟩) f)
            (μ (chainSeq h𝒟 ⟨chainLen h𝒟 - 1, by omega⟩)) ≤
          F₁ (f (σ ⟨κ (chainLen h𝒟 - 1), hklast⟩)) (μ (suffixSet σ (κ (chainLen h𝒟 - 1)))) := by
      rw [hμlast]
      exact hF₁_mono (hinfE₁ (chainSeq_mem_sigma0 h𝒟 _)) (hfE₁ _) hinflast
        (hμE₂ MeasurableSet.of_discrete) (hμE₂ MeasurableSet.of_discrete) le_rfl
    have hrt := hright_tail (Fintype.card X - 1 - κ (chainLen h𝒟 - 1))
      (κ (chainLen h𝒟 - 1)) (by omega) hklast
    have hleft_nonneg : 0 ≤ ∑ i ∈ Finset.Ico 0 (κ 0), stepTerm i := by
      refine Finset.sum_nonneg fun i hi ↦ hstep_nonneg i ?_
      have hi' : i < κ 0 := (Finset.mem_Ico.mp hi).2
      have hk0 : κ 0 < Fintype.card X := (hκ_spec 0 hl).1
      omega
    have hconsec :
        (∑ i ∈ Finset.Ico 0 (κ 0), stepTerm i) +
            (∑ i ∈ Finset.Ico (κ 0) (κ (chainLen h𝒟 - 1)), stepTerm i) +
            (∑ i ∈ Finset.Ico (κ (chainLen h𝒟 - 1)) (Fintype.card X - 1), stepTerm i) =
          ∑ i ∈ Finset.Ico 0 (Fintype.card X - 1), stepTerm i := by
      rw [Finset.sum_Ico_consecutive stepTerm (Nat.zero_le _) htel_κ.1,
        Finset.sum_Ico_consecutive stepTerm (Nat.zero_le _) (by omega)]
    have hreidx : fCPair F₁ F₂ μ f =
        (∑ i ∈ Finset.Ico 0 (Fintype.card X - 1), stepTerm i) +
          F₁ (f (σ ⟨Fintype.card X - 1, by omega⟩)) (μ (suffixSet σ (Fintype.card X - 1))) := by
      rw [fCPair_eq_reindexed, hF₂_zero (hμE₂ MeasurableSet.of_discrete), sub_zero,
        Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hin : i.1 < Fintype.card X := by omega
      dsimp only [stepTerm]; rw [dite_eq_left_of_eq_true (eq_true hin)]
    linarith
  · rw [csChainPairOp_def, fCPair_def]
    let S : Fin (Fintype.card X) → Set X := fun i ↦ suffixSet σ i.1
    have hS_mem : ∀ i, S i ∈ nonemptyMeasurableSets X := suffixSet_mem_sigma0 σ
    have hS_anti : StrictAnti S := suffixSet_strictAnti σ
    refine le_trans ?_ (choquetSugenoTerm_le_choquetSugenoOp_of_finite
      (mem_decompChain_range_of_strictAnti hn hS_mem hS_anti))
    rw [choquetSugenoTerm_relMinus_range_of_strictAnti _ _ _ _ _ _ hn hS_mem hS_anti,
      fCPairPerm_def]
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have h1 : (infFamily X).eval (S i) f = f (σ i) := infFamily_eval_suffixSet hσ i
    have h2 : (infFamily X).eval (if h : 0 < i.1 then S ⟨i.1 - 1, by omega⟩ else ∅) f =
        if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0 := by
      by_cases hi : 0 < i.1
      · rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hi)]
        exact infFamily_eval_suffixSet hσ ⟨i.1 - 1, by omega⟩
      · rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hi),
          CondAggFamily.eval_empty]
    rw [h1, h2]

/-- If $(\mathrm{F}_1, \mathrm{F}_2)$ is a pairwise $2$-increasing pair of nonnegative functions on
$[0, \infty)^2$ with $\mathrm{F}_1$ nondecreasing, $\mathrm{F}_2 \le \mathrm{F}_1$, and
$\mathrm{F}_2(0, b) = 0$ for all $b \ge 0$, then `csChainPairOp F₁ F₂ μ f` coincides with
`fCPair F₁ F₂ μ f` for every $f \in \mathbf{F}$ and every symmetric monotone measure
$\mu \in \mathbf{M}$ on a nonempty finite discrete space. -/
theorem csChainPairOp_eq_fCPair {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {F₁ F₂ : ℝ → ℝ → ℝ}
    (hpair : IsPairwiseTwoIncreasing F₁ F₂)
    (hF₁_mono : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → F₁ x₁ y₁ ≤ F₁ x₂ y₂)
    (hF : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ F₂ x y ∧ F₂ x y ≤ F₁ x y)
    (hF₂_zero : ∀ ⦃b : ℝ⦄, 0 ≤ b → F₂ 0 b = 0)
    (f : NonnegBddMeasFun X) {μ : MonotoneMeasure X} (hμ : μ.IsSymmetric) :
    csChainPairOp F₁ F₂ μ f = fCPair F₁ F₂ μ f :=
  csChainPairOp_eq_fCPair_on (E₁ := Set.Ici 0) (E₂ := Set.Ici 0)
    (fun x ↦ f.nonneg x) (fun D _ ↦ (infFamily X).eval_nonneg D f) (fun _ hD ↦ μ.nonneg hD)
    hpair (fun _ _ _ _ hx₁ _ hx₁₂ hy₁ _ hy₁₂ ↦ hF₁_mono hx₁ hx₁₂ hy₁ hy₁₂)
    (fun _ _ hx hy ↦ (hF hx hy).2) (fun _ hb ↦ hF₂_zero hb) hμ

/-- For any copula $C$, any pair $(\mathrm{F}_1, \mathrm{F}_2)$ satisfying
$\mathrm{F}_1|_{[0, 1]^2} = \mathrm{F}_2|_{[0, 1]^2} = C$, any unit-bounded $f \in \mathbf{F}^1$,
and any symmetric capacity $\mu \in \mathbf{M}^1$ on a nonempty finite discrete space,
`csChainPairOp F₁ F₂ μ f` coincides with `fCPair F₁ F₂ μ f` (and with the $\mathrm{CC}$-integral
`fCPair C.cdf C.cdf μ f`). -/
theorem csChainPairOp_copula_eq_fCPair {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (C : ProbabilityTheory.Copula)
    {F₁ F₂ : ℝ → ℝ → ℝ}
    (hF₁ : ∀ u v : unitInterval, F₁ u v = C u v)
    (hF₂ : ∀ u v : unitInterval, F₂ u v = C u v)
    {f : NonnegBddMeasFun X} (hf : f.IsUnitBounded)
    {μ : MonotoneMeasure X} (hμ_symm : μ.IsSymmetric) (hμ_cap : μ.IsCapacity) :
    csChainPairOp F₁ F₂ μ f = fCPair F₁ F₂ μ f :=
  csChainPairOp_eq_fCPair_on (E₁ := Set.Icc 0 1) (E₂ := Set.Icc 0 1)
    (fun x ↦ ⟨f.nonneg x, NonnegBddMeasFun.isUnitBounded_iff.mp hf x⟩)
    (fun D hD ↦ by
      obtain ⟨x₀, hx₀⟩ := (mem_nonemptyMeasurableSets_iff.mp hD).2
      refine ⟨(infFamily X).eval_nonneg D f, ?_⟩
      rw [infFamily_eval_of_mem hD]
      exact (csInf_le (f.bddBelow_image D) ⟨x₀, hx₀, rfl⟩).trans
        (NonnegBddMeasFun.isUnitBounded_iff.mp hf x₀))
    (fun _ hD ↦ ⟨μ.nonneg hD, μ.le_one_of_isCapacity hμ_cap hD⟩)
    (isPairwiseTwoIncreasingOn_copula C hF₁ hF₂)
    (fun x₁ x₂ y₁ y₂ hx₁ hx₂ hx₁₂ hy₁ hy₂ hy₁₂ ↦ by
      rw [show F₁ x₁ y₁ = C ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ from hF₁ ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩,
        show F₁ x₂ y₂ = C ⟨x₂, hx₂⟩ ⟨y₂, hy₂⟩ from hF₁ ⟨x₂, hx₂⟩ ⟨y₂, hy₂⟩]
      exact C.mono hx₁₂ hy₁₂)
    (fun x y hx hy ↦ by
      rw [show F₂ x y = C ⟨x, hx⟩ ⟨y, hy⟩ from hF₂ ⟨x, hx⟩ ⟨y, hy⟩,
        show F₁ x y = C ⟨x, hx⟩ ⟨y, hy⟩ from hF₁ ⟨x, hx⟩ ⟨y, hy⟩])
    (fun b hb ↦ by
      rw [show F₂ 0 b = C 0 ⟨b, hb⟩ from hF₂ 0 ⟨b, hb⟩, C.zero_left])
    hμ_symm

/-- Specialization of `csChainPairOp_copula_eq_fCPair` to the clamped copula distribution function
`C.cdf`: for any copula $C$, unit-bounded $f \in \mathbf{F}^1$, and symmetric capacity
$\mu \in \mathbf{M}^1$ on a nonempty finite discrete space, `csChainPairOp C.cdf C.cdf μ f`
coincides with the $\mathrm{CC}$-integral `fCPair C.cdf C.cdf μ f`. -/
theorem csChainPairOp_copula_cdf_eq_fCPair {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (C : ProbabilityTheory.Copula)
    {f : NonnegBddMeasFun X} (hf : f.IsUnitBounded)
    {μ : MonotoneMeasure X} (hμ_symm : μ.IsSymmetric) (hμ_cap : μ.IsCapacity) :
    csChainPairOp C.cdf C.cdf μ f = fCPair C.cdf C.cdf μ f :=
  csChainPairOp_copula_eq_fCPair C C.cdf_coe C.cdf_coe hf hμ_symm hμ_cap

end Coincidence

/-! ### Level-set representation and two-point counterexample -/

section LevelSet

/-- When $\mathrm{F}_1 = \mathrm{F}_2 = \mathrm{F}$, `fCPairPerm` at any sorting bijection equals
its $t$-level-set sum representation. -/
theorem fCPairPerm_same_eq_sum_levelSet {X : Type*} [Fintype X] [MeasurableSpace X]
    (F : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCPairPerm F F μ f σ =
      ∑ i : Fin (Fintype.card X),
        (F (f (σ i)) (μ (f.levelSet (f (σ i)))) -
          F (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0)
            (μ (f.levelSet (f (σ i))))) := by
  rw [fCPairPerm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Nat.eq_zero_or_pos i.1 with hi | hi
  · have hs : suffixSet σ i.1 = Set.univ := by rw [hi, suffixSet_zero]
    rw [levelSet_eq_univ_of_zero hσ i hi, hs]
  · rw [dite_eq_left_of_eq_true (eq_true hi)]
    have hle : f (σ ⟨i.1 - 1, by omega⟩) ≤ f (σ i) :=
      (isSortingEquiv_iff.mp hσ) (show (⟨i.1 - 1, by omega⟩ : Fin _) ≤ i by
        change i.1 - 1 ≤ i.1; omega)
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, sub_self, sub_self]
    · rw [levelSet_eq_suffixSet_of_lt hσ i hi hlt]

/-- When $\mathrm{F}_1 = \mathrm{F}_2 = \mathrm{F}$, `fCPair F F μ f` equals its $t$-level-set sum
representation for any sorting bijection `σ` of `f`. -/
theorem fCPair_same_eq_sum_levelSet {X : Type*} [Fintype X] [MeasurableSpace X]
    (F : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCPair F F μ f =
      ∑ i : Fin (Fintype.card X),
        (F (f (σ i)) (μ (f.levelSet (f (σ i)))) -
          F (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0)
            (μ (f.levelSet (f (σ i))))) :=
  (fCPairPerm_same_eq_fCPair F μ hσ).symm.trans (fCPairPerm_same_eq_sum_levelSet F μ hσ)

/-- When `f` is injective, `fCPairPerm` at any sorting bijection equals its $t$-level-set sum
representation. -/
theorem fCPairPerm_eq_sum_levelSet_of_injective {X : Type*} [Fintype X] [MeasurableSpace X]
    (F₁ F₂ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    (hf : Function.Injective f) {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCPairPerm F₁ F₂ μ f σ =
      ∑ i : Fin (Fintype.card X),
        (F₁ (f (σ i)) (μ (f.levelSet (f (σ i)))) -
          F₂ (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0)
            (μ (f.levelSet (f (σ i))))) := by
  rw [fCPairPerm_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [levelSet_eq_suffixSet_of_injective hf hσ i]

/-- When `f` is injective, `fCPair F₁ F₂ μ f` equals its $t$-level-set sum representation for any
sorting bijection `σ` of `f`. -/
theorem fCPair_eq_sum_levelSet_of_injective {X : Type*} [Fintype X] [MeasurableSpace X]
    (F₁ F₂ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    (hf : Function.Injective f) {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCPair F₁ F₂ μ f =
      ∑ i : Fin (Fintype.card X),
        (F₁ (f (σ i)) (μ (f.levelSet (f (σ i)))) -
          F₂ (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0)
            (μ (f.levelSet (f (σ i))))) :=
  (fCPairPerm_eq_fCPair_of_injective F₁ F₂ μ hf hσ).symm.trans
    (fCPairPerm_eq_sum_levelSet_of_injective F₁ F₂ μ hf hσ)

/-- When `f` is strictly increasing on a linearly ordered finite space, `fCPair F₁ F₂ μ f` equals
its $t$-level-set sum representation. -/
theorem fCPair_eq_sum_levelSet_of_strictMono {X : Type*} [Fintype X] [LinearOrder X]
    [MeasurableSpace X] (F₁ F₂ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    (hf : StrictMono f) {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCPair F₁ F₂ μ f =
      ∑ i : Fin (Fintype.card X),
        (F₁ (f (σ i)) (μ (f.levelSet (f (σ i)))) -
          F₂ (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0)
            (μ (f.levelSet (f (σ i))))) :=
  fCPair_eq_sum_levelSet_of_injective F₁ F₂ μ hf.injective hσ

/-- When `f` is strictly decreasing on a linearly ordered finite space, `fCPair F₁ F₂ μ f` equals
its $t$-level-set sum representation. -/
theorem fCPair_eq_sum_levelSet_of_strictAnti {X : Type*} [Fintype X] [LinearOrder X]
    [MeasurableSpace X] (F₁ F₂ : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    (hf : StrictAnti f) {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCPair F₁ F₂ μ f =
      ∑ i : Fin (Fintype.card X),
        (F₁ (f (σ i)) (μ (f.levelSet (f (σ i)))) -
          F₂ (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0)
            (μ (f.levelSet (f (σ i))))) :=
  fCPair_eq_sum_levelSet_of_injective F₁ F₂ μ hf.injective hσ

/-- Constant function $f \equiv 1 / 2$ on `Fin 2` used to separate `fCPair` from its $t$-level-set
formula when $\mathrm{F}_1 \ne \mathrm{F}_2$. -/
noncomputable def ex414Fun : NonnegBddMeasFun (Fin 2) :=
  NonnegBddMeasFun.const (1 / 2) (by norm_num)

@[simp, grind =]
theorem ex414Fun_apply (x : Fin 2) : ex414Fun x = 1 / 2 := rfl

/-- Evaluation of the $t$-level-set sum on `Fin 2` for `ex414Fun` and the symmetric counting
measure $\mu(X) = 2$, $\mu(\{0\}) = \mu(\{1\}) = 1$. -/
theorem ex414_levelSet_sum_eq (F₁ F₂ : ℝ → ℝ → ℝ) (σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2) :
    (∑ i : Fin (Fintype.card (Fin 2)),
        (F₁ (ex414Fun (σ i)) (MonotoneMeasure.counting (ex414Fun.levelSet (ex414Fun (σ i)))) -
          F₂ (if h : 0 < i.1 then ex414Fun (σ ⟨i.1 - 1, by omega⟩) else 0)
            (MonotoneMeasure.counting (ex414Fun.levelSet (ex414Fun (σ i)))))) =
      F₁ (1 / 2) 2 - F₂ 0 2 + F₁ (1 / 2) 2 - F₂ (1 / 2) 2 := by
  have hlvl : ex414Fun.levelSet (1 / 2) = Set.univ := by ext x; simp
  have hcnt : (MonotoneMeasure.counting (X := Fin 2)) Set.univ = 2 := by
    rw [MonotoneMeasure.counting_apply, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    norm_num
  rw [← Equiv.sum_comp (finCongr (Fintype.card_fin 2).symm), Fin.sum_univ_two]
  simp only [ex414Fun_apply, hlvl, hcnt]
  have h0 : ¬ (0 < (finCongr (Fintype.card_fin 2).symm 0).1) := by simp
  have h1 : 0 < (finCongr (Fintype.card_fin 2).symm 1).1 := by simp
  rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true h1)]
  ring

/-- Evaluation of `fCPair` on `Fin 2` for `ex414Fun` and the symmetric counting measure
$\mu(X) = 2$, $\mu(\{0\}) = \mu(\{1\}) = 1$. -/
theorem ex414_fCPair_eq (F₁ F₂ : ℝ → ℝ → ℝ) :
    fCPair F₁ F₂ MonotoneMeasure.counting ex414Fun =
      F₁ (1 / 2) 2 - F₂ 0 2 + F₁ (1 / 2) 1 - F₂ (1 / 2) 1 := by
  rw [fCPair_def, fCPairPerm_def]
  let σ := sortingEquiv ex414Fun
  have hsuf0 : (MonotoneMeasure.counting (X := Fin 2)) (suffixSet σ 0) = 2 := by
    rw [suffixSet_zero, MonotoneMeasure.counting_apply, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    norm_num
  have hsuf1 : (MonotoneMeasure.counting (X := Fin 2)) (suffixSet σ 1) = 1 := by
    rw [MonotoneMeasure.counting_apply, ncard_suffixSet σ (by simp), Fintype.card_fin]
    norm_num
  rw [← Equiv.sum_comp (finCongr (Fintype.card_fin 2).symm), Fin.sum_univ_two]
  have h0 : ¬ (0 < (finCongr (Fintype.card_fin 2).symm 0).1) := by simp
  have h1 : 0 < (finCongr (Fintype.card_fin 2).symm 1).1 := by simp
  rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true h1)]
  change (F₁ (ex414Fun _) (MonotoneMeasure.counting (suffixSet σ 0)) -
      F₂ 0 (MonotoneMeasure.counting (suffixSet σ 0))) +
    (F₁ (ex414Fun _) (MonotoneMeasure.counting (suffixSet σ 1)) -
      F₂ (ex414Fun _) (MonotoneMeasure.counting (suffixSet σ 1))) = _
  rw [hsuf0, hsuf1, ex414Fun_apply, ex414Fun_apply, ex414Fun_apply]
  ring

/-- Separation on `Fin 2` showing that the $t$-level-set formula for `fCPair` fails under the
symmetric counting measure whenever $\mathrm{F}_1 = \mathrm{F}$,
$\mathrm{F}_2 = c \mathrm{F}$ with $c \in (0, 1)$, and $\mathrm{F}(1/2, 2) \ne \mathrm{F}(1/2, 1)$.
-/
theorem ex414_levelSet_ne {F : ℝ → ℝ → ℝ} {c : ℝ}
    (hc : c ∈ Set.Ioo 0 1) (hF : F (1 / 2) 2 ≠ F (1 / 2) 1)
    (σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2) :
    (∑ i : Fin (Fintype.card (Fin 2)),
        (F (ex414Fun (σ i)) (MonotoneMeasure.counting (ex414Fun.levelSet (ex414Fun (σ i)))) -
          (c * F (if h : 0 < i.1 then ex414Fun (σ ⟨i.1 - 1, by omega⟩) else 0)
            (MonotoneMeasure.counting (ex414Fun.levelSet (ex414Fun (σ i))))))) ≠
      fCPair F (fun x y ↦ c * F x y) MonotoneMeasure.counting ex414Fun := by
  rw [ex414_levelSet_sum_eq F (fun x y ↦ c * F x y) σ,
    ex414_fCPair_eq F (fun x y ↦ c * F x y)]
  intro heq
  rcases mul_eq_zero.mp (show (1 - c) * (F (1 / 2) 2 - F (1 / 2) 1) = 0 by linarith) with hc1 | h0
  · linarith [hc.2]
  · exact hF (sub_eq_zero.mp h0)

end LevelSet

/-! ### Extended interaction operators and $\mathfrak{IE}_\mu^{\circ, \mathsf{I}}$ -/

/-- An *extended interaction operator* $\mathsf{I} : \mathbf{F} \times \Sigma_0 \to [0, \infty)$ on
a measurable space $(X, \Sigma)$ whose singletons are measurable, satisfying:
- `(I1)` $\mathsf{I}(f, \{x\}) = f(x)$ for all $f \in \mathbf{F}$ and $x \in X$;
- `(I2)` $\mathsf{I}(f, D) \le \mathsf{I}(g, D)$ whenever $f \le g$ on $D \in \Sigma_0$;
- `(I3)` $\mathsf{I}(f, E) \le \mathsf{I}(f, D)$ whenever $D, E \in \Sigma_0$ and $D \subseteq E$.
-/
structure ExtInteractionOp (X : Type*) [MeasurableSpace X] [MeasurableSingletonClass X] where
  /-- Underlying evaluation map $(f, D, hD) \mapsto \mathsf{I}(f, D)$ for $D \in \Sigma_0$. -/
  toFun : NonnegBddMeasFun X → ∀ (D : Set X), D ∈ nonemptyMeasurableSets X → ℝ
  /-- Nonnegativity on $\Sigma_0$. -/
  nonneg' : ∀ (f : NonnegBddMeasFun X) ⦃D : Set X⦄ (hD : D ∈ nonemptyMeasurableSets X),
    0 ≤ toFun f D hD
  /-- `(I1)`: singleton projection $\mathsf{I}(f, \{x\}) = f(x)$. -/
  map_singleton' : ∀ (f : NonnegBddMeasFun X) (x : X),
    toFun f {x} (mem_nonemptyMeasurableSets_iff.mpr
      ⟨measurableSet_singleton x, Set.singleton_nonempty x⟩) = f x
  /-- `(I2)`: monotonicity with respect to pointwise dominance on $D$. -/
  mono_fun' : ∀ ⦃D : Set X⦄ (hD : D ∈ nonemptyMeasurableSets X) ⦃f g : NonnegBddMeasFun X⦄,
    (∀ x ∈ D, f x ≤ g x) → toFun f D hD ≤ toFun g D hD
  /-- `(I3)`: antitonicity with respect to set inclusion on $\Sigma_0$. -/
  anti_set' : ∀ (f : NonnegBddMeasFun X) ⦃D E : Set X⦄
    (hD : D ∈ nonemptyMeasurableSets X) (hE : E ∈ nonemptyMeasurableSets X),
    D ⊆ E → toFun f E hE ≤ toFun f D hD

namespace ExtInteractionOp

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Extensionality for extended interaction operators. -/
@[ext]
theorem ext {I₁ I₂ : ExtInteractionOp X}
    (h : ∀ (f : NonnegBddMeasFun X) (D : Set X) (hD : D ∈ nonemptyMeasurableSets X),
      I₁.toFun f D hD = I₂.toFun f D hD) : I₁ = I₂ := by
  cases I₁; cases I₂; congr; funext f D hD; exact h f D hD

/-- Nonnegativity of `I.toFun` on $\Sigma_0$. -/
theorem nonneg (I : ExtInteractionOp X) (f : NonnegBddMeasFun X) {D : Set X}
    (hD : D ∈ nonemptyMeasurableSets X) : 0 ≤ I.toFun f D hD := I.nonneg' f hD

@[simp, grind =]
theorem map_singleton (I : ExtInteractionOp X) (f : NonnegBddMeasFun X) (x : X) :
    I.toFun f {x} (mem_nonemptyMeasurableSets_iff.mpr
      ⟨measurableSet_singleton x, Set.singleton_nonempty x⟩) = f x :=
  I.map_singleton' f x

/-- Axiom `(I2)`: monotonicity in $f$ restricted to $D \in \Sigma_0$. -/
theorem mono_fun (I : ExtInteractionOp X) {D : Set X} (hD : D ∈ nonemptyMeasurableSets X)
    {f g : NonnegBddMeasFun X} (hfg : ∀ x ∈ D, f x ≤ g x) :
    I.toFun f D hD ≤ I.toFun g D hD := I.mono_fun' hD hfg

/-- Axiom `(I3)`: antitonicity in the set argument on $\Sigma_0$. -/
theorem anti_set (I : ExtInteractionOp X) (f : NonnegBddMeasFun X) {D E : Set X}
    (hD : D ∈ nonemptyMeasurableSets X) (hE : E ∈ nonemptyMeasurableSets X) (hDE : D ⊆ E) :
    I.toFun f E hE ≤ I.toFun f D hD := I.anti_set' f hD hE hDE

/-- Totalized evaluation of an extended interaction operator on arbitrary subsets of `X`, returning
`I.toFun f D hD` on $D \in \Sigma_0$ and `0` otherwise. -/
noncomputable def eval (I : ExtInteractionOp X) (f : NonnegBddMeasFun X) (D : Set X) : ℝ := by
  classical exact if hD : D ∈ nonemptyMeasurableSets X then I.toFun f D hD else 0

/-- Definitional unfolding of `ExtInteractionOp.eval`. -/
theorem eval_def (I : ExtInteractionOp X) (f : NonnegBddMeasFun X) (D : Set X) :
    I.eval f D = by
      classical exact if hD : D ∈ nonemptyMeasurableSets X then I.toFun f D hD else 0 := rfl

@[simp, grind =]
theorem eval_of_mem (I : ExtInteractionOp X) (f : NonnegBddMeasFun X) {D : Set X}
    (hD : D ∈ nonemptyMeasurableSets X) : I.eval f D = I.toFun f D hD := by
  classical rw [eval_def, dite_eq_left_of_eq_true (eq_true hD)]

@[simp, grind =]
theorem eval_empty (I : ExtInteractionOp X) (f : NonnegBddMeasFun X) : I.eval f ∅ = 0 := by
  classical
  have hnot : (∅ : Set X) ∉ nonemptyMeasurableSets X := fun hc ↦ by
    obtain ⟨_, hx⟩ := (mem_nonemptyMeasurableSets_iff.mp hc).2; exact hx
  rw [eval_def, dite_eq_right_of_eq_false (eq_false hnot)]

/-- Conditional aggregation operator on $D \in \Sigma_0$ induced by an extended interaction
operator `I`. -/
def toCondAggOp (I : ExtInteractionOp X) (D : Set X) (hD : D ∈ nonemptyMeasurableSets X) :
    CondAggOp X D hD where
  toFun f := I.toFun f D hD
  nonneg' f := I.nonneg f hD
  mono_on' _ _ hfg := I.mono_fun hD hfg
  map_indicator_compl' := by
    obtain ⟨j, hj⟩ := (mem_nonemptyMeasurableSets_iff.mp hD).2
    have hsing : ({j} : Set X) ∈ nonemptyMeasurableSets X :=
      mem_nonemptyMeasurableSets_iff.mpr ⟨measurableSet_singleton j, Set.singleton_nonempty j⟩
    refine le_antisymm ?_ (I.nonneg _ hD)
    exact (I.anti_set _ hsing hD (Set.singleton_subset_iff.mpr hj)).trans_eq
      ((I.map_singleton _ j).trans
        (NonnegBddMeasFun.indicator_of_notMem _ (Set.notMem_compl_iff.mpr hj)))

@[simp, grind =]
theorem toCondAggOp_apply (I : ExtInteractionOp X) (D : Set X)
    (hD : D ∈ nonemptyMeasurableSets X) (f : NonnegBddMeasFun X) :
    I.toCondAggOp D hD f = I.toFun f D hD := rfl

/-- Family of conditional aggregation operators induced by an extended interaction operator `I`. -/
def toCondAggFamily (I : ExtInteractionOp X) : CondAggFamily X where
  op D hD := I.toCondAggOp D hD

@[simp, grind =]
theorem toCondAggFamily_op (I : ExtInteractionOp X) (D : Set X)
    (hD : D ∈ nonemptyMeasurableSets X) :
    I.toCondAggFamily.op D hD = I.toCondAggOp D hD := rfl

@[simp, grind =]
theorem toCondAggFamily_eval (I : ExtInteractionOp X) (D : Set X) (f : NonnegBddMeasFun X) :
    I.toCondAggFamily.eval D f = I.eval f D := by
  classical
  by_cases hD : D ∈ nonemptyMeasurableSets X
  · rw [CondAggFamily.eval_of_mem _ hD, eval_of_mem _ _ hD, toCondAggFamily_op, toCondAggOp_apply]
  · rw [eval_def, dite_eq_right_of_eq_false (eq_false hD), CondAggFamily.eval_def,
      dite_eq_right_of_eq_false (eq_false hD)]

/-- Every extended interaction operator `I` induces a conjunctive family of conditional aggregation
operators: $\mathsf{I}(f, D) \le \mathsf{A}^{\inf}(f \mid D)$ for all $D \in \Sigma_0$ and
$f \in \mathbf{F}$. -/
theorem isConjunctive_toCondAggFamily (I : ExtInteractionOp X) :
    I.toCondAggFamily.IsConjunctive := by
  rw [CondAggFamily.isConjunctive_iff]; intro D hD f
  rw [toCondAggFamily_op, toCondAggOp_apply, infCondAggOp_apply]
  refine le_csInf ((mem_nonemptyMeasurableSets_iff.mp hD).2.image f) ?_
  rintro _ ⟨j, hj, rfl⟩
  exact (I.anti_set f
    (mem_nonemptyMeasurableSets_iff.mpr ⟨measurableSet_singleton j, Set.singleton_nonempty j⟩)
    hD (Set.singleton_subset_iff.mpr hj)).trans_eq (I.map_singleton f j)

end ExtInteractionOp

/-- The canonical infimum extended interaction operator
$\mathsf{I}^{\inf}(f, D) = \inf_{x \in D} f(x)$. -/
noncomputable def infExtInteractionOp (X : Type*) [MeasurableSpace X]
    [MeasurableSingletonClass X] : ExtInteractionOp X where
  toFun f D hD := infCondAggOp D hD f
  nonneg' f _ hD := (infCondAggOp _ hD).nonneg f
  map_singleton' f x := by rw [infCondAggOp_apply, Set.image_singleton, csInf_singleton]
  mono_fun' _ hD _ _ hfg := (infCondAggOp _ hD).mono_on hfg
  anti_set' f D E hD _ hDE := by
    rw [infCondAggOp_apply, infCondAggOp_apply]
    exact csInf_le_csInf (f.bddBelow_image E)
      ((mem_nonemptyMeasurableSets_iff.mp hD).2.image f) (Set.image_mono hDE)

@[simp, grind =]
theorem infExtInteractionOp_toFun {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (f : NonnegBddMeasFun X) {D : Set X} (hD : D ∈ nonemptyMeasurableSets X) :
    (infExtInteractionOp X).toFun f D hD = sInf (f '' D) := rfl

@[simp, grind =]
theorem infExtInteractionOp_toCondAggFamily {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] :
    (infExtInteractionOp X).toCondAggFamily = infFamily X := rfl

/-- The extended inclusion–exclusion operator
$\mathfrak{IE}_\mu^{\circ, \mathsf{I}}(f) =
\sum_{\emptyset \ne D \subseteq X} \mathsf{I}(f, D) \circ \mathsf{Mob}_\mu(D)$
on a finite discrete measurable space. -/
noncomputable def ieOp {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (I : ExtInteractionOp X) (μ : MonotoneMeasure X)
    (f : NonnegBddMeasFun X) : ℝ :=
  ∑ D ∈ (Finset.univ : Finset X).powerset.filter Finset.Nonempty,
    op (I.eval f (D : Set X)) (mobiusTransform μ (D : Set X))

/-- Definitional unfolding of `ieOp`. -/
theorem ieOp_def {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (I : ExtInteractionOp X) (μ : MonotoneMeasure X)
    (f : NonnegBddMeasFun X) :
    ieOp op I μ f =
      ∑ D ∈ (Finset.univ : Finset X).powerset.filter Finset.Nonempty,
        op (I.eval f (D : Set X)) (mobiusTransform μ (D : Set X)) := rfl

/-! ### Conditional aggregation operators violating interaction axioms -/

section Counterexamples

private lemma toFinset_singleton_eq {X : Type*} [Finite X] (x : X) :
    ({x} : Set X).toFinite.toFinset = {x} := by ext; simp

private lemma toFinset_pair_eq {X : Type*} [Finite X] [DecidableEq X] (x₁ x₂ : X) :
    ({x₁, x₂} : Set X).toFinite.toFinset = {x₁, x₂} := by ext; simp

/-- The $\ell^p$ conditional aggregation operator
$\mathsf{A}(f \mid D) = (\sum_{x \in D} f(x)^p)^{1/p}$ for $p \ge 1$ and $D \in \Sigma_0$ on a
finite measurable space. -/
noncomputable def lpCondAggOp {X : Type*} [Fintype X] [MeasurableSpace X]
    (p : ℝ) (hp : 1 ≤ p) (D : Set X) (hD : D ∈ nonemptyMeasurableSets X) : CondAggOp X D hD where
  toFun f := (∑ x ∈ D.toFinite.toFinset, (f x) ^ p) ^ (1 / p)
  nonneg' f :=
    Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (f.nonneg x) p) (1 / p)
  mono_on' f _ hfg :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (f.nonneg x) p)
      (Finset.sum_le_sum fun x hx ↦
        Real.rpow_le_rpow (f.nonneg x) (hfg x ((Set.Finite.mem_toFinset _).mp hx)) (by linarith))
      (one_div_nonneg.mpr (by linarith))
  map_indicator_compl' := by
    have hp_ne : p ≠ 0 := by linarith
    have hsum : (∑ x ∈ D.toFinite.toFinset,
        (NonnegBddMeasFun.indicator Dᶜ (mem_nonemptyMeasurableSets_iff.mp hD).1.compl x) ^ p) =
        0 := Finset.sum_eq_zero fun x hx ↦ by
      rw [NonnegBddMeasFun.indicator_of_notMem _
        (Set.notMem_compl_iff.mpr ((Set.Finite.mem_toFinset _).mp hx)), Real.zero_rpow hp_ne]
    rw [hsum, Real.zero_rpow (one_div_ne_zero hp_ne)]

@[simp, grind =]
theorem lpCondAggOp_apply {X : Type*} [Fintype X] [MeasurableSpace X]
    (p : ℝ) (hp : 1 ≤ p) {D : Set X} (hD : D ∈ nonemptyMeasurableSets X)
    (f : NonnegBddMeasFun X) :
    lpCondAggOp p hp D hD f = (∑ x ∈ D.toFinite.toFinset, (f x) ^ p) ^ (1 / p) := rfl

/-- The $\ell^p$ family of conditional aggregation operators on a finite space for $p \ge 1$. -/
noncomputable def lpCondAggFamily (X : Type*) [Fintype X] [MeasurableSpace X]
    (p : ℝ) (hp : 1 ≤ p) : CondAggFamily X where
  op D hD := lpCondAggOp p hp D hD

@[simp, grind =]
theorem lpCondAggFamily_op {X : Type*} [Fintype X] [MeasurableSpace X]
    (p : ℝ) (hp : 1 ≤ p) {D : Set X} (hD : D ∈ nonemptyMeasurableSets X) :
    (lpCondAggFamily X p hp).op D hD = lpCondAggOp p hp D hD := rfl

/-- On any finite discrete space with $|X| \ge 2$ and any $p \ge 1$, the $\ell^p$ conditional
aggregation family violates set-antitonicity `(I3)`. -/
theorem ex415_lp_not_anti_set {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (hcard : 2 ≤ Fintype.card X) {p : ℝ} (hp : 1 ≤ p) :
    ¬ ∀ (f : NonnegBddMeasFun X) ⦃D E : Set X⦄
      (hD : D ∈ nonemptyMeasurableSets X) (hE : E ∈ nonemptyMeasurableSets X),
      D ⊆ E → (lpCondAggFamily X p hp).op E hE f ≤ (lpCondAggFamily X p hp).op D hD f := by
  classical
  intro hanti
  obtain ⟨x₁, x₂, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card X)
  have hD : ({x₁} : Set X) ∈ nonemptyMeasurableSets X :=
    mem_nonemptyMeasurableSets_iff.mpr ⟨MeasurableSet.of_discrete, Set.singleton_nonempty x₁⟩
  have hE : ({x₁, x₂} : Set X) ∈ nonemptyMeasurableSets X :=
    mem_nonemptyMeasurableSets_iff.mpr ⟨MeasurableSet.of_discrete, ⟨x₁, by simp⟩⟩
  have hle := hanti (NonnegBddMeasFun.const 1 zero_le_one) hD hE
    (by intro x hx; simp at hx ⊢; tauto)
  rw [lpCondAggFamily_op, lpCondAggFamily_op, lpCondAggOp_apply, lpCondAggOp_apply,
    toFinset_singleton_eq, toFinset_pair_eq, Finset.sum_singleton, Finset.sum_pair hne] at hle
  simp only [NonnegBddMeasFun.const_apply, Real.one_rpow] at hle
  have hlt := Real.rpow_lt_rpow zero_le_one one_lt_two (one_div_pos.mpr (by linarith : 0 < p))
  rw [Real.one_rpow] at hlt
  linarith

/-- The Łukasiewicz t-conorm conditional aggregation operator
$\mathsf{A}(f \mid D) = \min(1, \sum_{x \in D} f(x))$ for $D \in \Sigma_0$ on a finite measurable
space. -/
noncomputable def lukasiewiczCondAggOp {X : Type*} [Fintype X] [MeasurableSpace X]
    (D : Set X) (hD : D ∈ nonemptyMeasurableSets X) : CondAggOp X D hD where
  toFun f := min 1 (∑ x ∈ D.toFinite.toFinset, f x)
  nonneg' f := le_min zero_le_one (Finset.sum_nonneg fun x _ ↦ f.nonneg x)
  mono_on' _ _ hfg :=
    min_le_min_left 1 (Finset.sum_le_sum fun x hx ↦ hfg x ((Set.Finite.mem_toFinset _).mp hx))
  map_indicator_compl' := by
    have hsum : (∑ x ∈ D.toFinite.toFinset,
        NonnegBddMeasFun.indicator Dᶜ (mem_nonemptyMeasurableSets_iff.mp hD).1.compl x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ NonnegBddMeasFun.indicator_of_notMem _
        (Set.notMem_compl_iff.mpr ((Set.Finite.mem_toFinset _).mp hx))
    rw [hsum, min_eq_right zero_le_one]

@[simp, grind =]
theorem lukasiewiczCondAggOp_apply {X : Type*} [Fintype X] [MeasurableSpace X]
    {D : Set X} (hD : D ∈ nonemptyMeasurableSets X) (f : NonnegBddMeasFun X) :
    lukasiewiczCondAggOp D hD f = min 1 (∑ x ∈ D.toFinite.toFinset, f x) := rfl

/-- The Łukasiewicz t-conorm family of conditional aggregation operators on a finite space. -/
noncomputable def lukasiewiczCondAggFamily (X : Type*) [Fintype X] [MeasurableSpace X] :
    CondAggFamily X where
  op D hD := lukasiewiczCondAggOp D hD

@[simp, grind =]
theorem lukasiewiczCondAggFamily_op {X : Type*} [Fintype X] [MeasurableSpace X]
    {D : Set X} (hD : D ∈ nonemptyMeasurableSets X) :
    (lukasiewiczCondAggFamily X).op D hD = lukasiewiczCondAggOp D hD := rfl

/-- On any nonempty finite discrete space, the Łukasiewicz conditional aggregation family violates
singleton projection `(I1)`. -/
theorem ex415_lukasiewicz_not_map_singleton {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] :
    ¬ ∀ (f : NonnegBddMeasFun X) (x : X),
      (lukasiewiczCondAggFamily X).op {x}
        (mem_nonemptyMeasurableSets_iff.mpr
          ⟨MeasurableSet.of_discrete, Set.singleton_nonempty x⟩) f = f x := by
  classical
  intro hsing
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have heq := hsing (NonnegBddMeasFun.const 2 (by norm_num)) x₀
  rw [lukasiewiczCondAggFamily_op, lukasiewiczCondAggOp_apply, toFinset_singleton_eq,
    Finset.sum_singleton, NonnegBddMeasFun.const_apply] at heq
  norm_num at heq

/-- On any finite discrete space with $|X| \ge 2$, the Łukasiewicz conditional aggregation family
violates set-antitonicity `(I3)`. -/
theorem ex415_lukasiewicz_not_anti_set {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (hcard : 2 ≤ Fintype.card X) :
    ¬ ∀ (f : NonnegBddMeasFun X) ⦃D E : Set X⦄
      (hD : D ∈ nonemptyMeasurableSets X) (hE : E ∈ nonemptyMeasurableSets X),
      D ⊆ E →
        (lukasiewiczCondAggFamily X).op E hE f ≤ (lukasiewiczCondAggFamily X).op D hD f := by
  classical
  intro hanti
  obtain ⟨x₁, x₂, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card X)
  have hD : ({x₁} : Set X) ∈ nonemptyMeasurableSets X :=
    mem_nonemptyMeasurableSets_iff.mpr ⟨MeasurableSet.of_discrete, Set.singleton_nonempty x₁⟩
  have hE : ({x₁, x₂} : Set X) ∈ nonemptyMeasurableSets X :=
    mem_nonemptyMeasurableSets_iff.mpr ⟨MeasurableSet.of_discrete, ⟨x₁, by simp⟩⟩
  have hle := hanti (NonnegBddMeasFun.const (1 / 2) (by norm_num)) hD hE
    (by intro x hx; simp at hx ⊢; tauto)
  rw [lukasiewiczCondAggFamily_op, lukasiewiczCondAggFamily_op, lukasiewiczCondAggOp_apply,
    lukasiewiczCondAggOp_apply, toFinset_singleton_eq, toFinset_pair_eq, Finset.sum_singleton,
    Finset.sum_pair hne] at hle
  simp only [NonnegBddMeasFun.const_apply] at hle
  norm_num at hle

end Counterexamples

/-! ### Coincidence of `ieOp` with `choquetSugenoOp` over `decompOne` -/

/-- For any binary operation $\circ$, extended interaction operator `I`, monotone measure `μ`, and
$f \in \mathbf{F}$ on a finite discrete space, $\mathfrak{IE}_\mu^{\circ, \mathsf{I}}(f)$ coincides
with the Choquet–Sugeno-like operator over `decompOne X` along the diagonal relation with kernel
$\mathrm{L}(x, y, z, w) = y \circ w$, second FCA `I.toCondAggFamily`, and signed set function
`mobiusTransform μ`. -/
theorem ieOp_eq_choquetSugenoOp {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (op : ℝ → ℝ → ℝ) (I : ExtInteractionOp X)
    (𝒜 : CondAggFamily X) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    ieOp op I μ f =
      choquetSugenoOp (decompOne X)
        (RelationFamily.diagonal (decompOne X) (fun _ _ ↦ Set.toFinite _))
        (fun _ y _ w ↦ op y w) 𝒜 I.toCondAggFamily μ (mobiusTransform μ) f := by
  have hcol : (decompOne X : Set (Set (Set X))) = {nonemptyMeasurableSets X} :=
    Set.ext fun _ ↦ mem_decompOne_iff
  have hmem_one : nonemptyMeasurableSets X ∈ decompOne X := mem_decompOne_iff.mpr rfl
  rw [choquetSugenoOp_def, hcol, Set.image_singleton, csSup_singleton, choquetSugenoTerm_def,
    RelationFamily.diagonal_rel_eq _ _ hmem_one, Finset.sum_image]
  · rw [ieOp_def]
    refine Finset.sum_nbij' (fun D : Finset X ↦ (D : Set X))
      (fun S : Set X ↦ S.toFinite.toFinset) ?_ ?_ ?_ ?_ ?_
    · intro D hD
      rw [Set.Finite.mem_toFinset, mem_nonemptyMeasurableSets_iff]
      exact ⟨MeasurableSet.of_discrete, Finset.coe_nonempty.mpr (Finset.mem_filter.mp hD).2⟩
    · intro S hS
      rw [Set.Finite.mem_toFinset, mem_nonemptyMeasurableSets_iff] at hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        (Set.Finite.toFinset_nonempty _).mpr hS.2⟩
    · intro D _; exact Finset.finite_toSet_toFinset D
    · intro _ _; exact Set.Finite.coe_toFinset _
    · intro D _; rw [I.toCondAggFamily_eval]
  · intro _ _ _ _ heq; exact congrArg Prod.fst heq

end Papers.arxiv_2102_00064
