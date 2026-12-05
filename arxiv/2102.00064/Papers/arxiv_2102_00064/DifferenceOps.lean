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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Difference-Based Choquet-Like Operator

This module formalizes the first subsection of Section 4 ("Connection with
$\mathfrak{C}_{\circ}^{\mu,\widehat{\mu}}$") of Boczek, Hutník, and Kaluszka,
*Choquet-Sugeno-like operator based on relation and conditional aggregation operators*
(`arXiv:2102.00064v1`), under standard Lean axioms (the reverse operator
$\mathfrak{R}\mathfrak{C}_\circ^{\mu, \widehat{\mu}}$ is formalized in
`Papers.«arxiv-2102.00064».ReverseDifferenceOps`):

- the difference-based operator `fCCircPerm` / `fCCirc`
  ($\mathfrak{C}_\circ^{\mu, \widehat{\mu}}$), its conditional-aggregation rewriting via
  $\mathscr{A}^{\inf}$, and permutation invariance for injective (in particular strictly
  monotone or strictly antitone) functions, for symmetric monotone measures, and in the
  diagonal case $\widehat{\mu} = \mu$ when $a \circ b = g(a) b$, together with a two-point
  counterexample showing permutation dependence when $\widehat{\mu} \ne \mu$ even for product
  $a \circ b = a b$;
- the chain Choquet–Sugeno-like specialization `csChainPlusOp` along $\mathcal{R}^+$ with
  kernel $\mathrm{L}(x, y, z, w) = x \circ (z - w)_+$, the two-point separation example for
  asymmetric measures, the coincidence characterization with `fCCirc` for symmetric monotone
  measures in terms of right-subadditivity of $\circ$, and the unit-capacity coincidence
  characterization for $|X| \ge 3$ together with a two-point counterexample for $|X| = 2$;
- the $t$-level-set representation of `fCCirc op μ μ` when $a \circ b = g(a) b$ with $g(0) = 0$
  or when $f$ is injective (including strictly monotone or strictly antitone $f$), together with
  the two-point counterexample for $\circ = \wedge$ under the symmetric counting measure.

## Main declarations

- `fCCircPerm`, `fCCirc`, `fCCircPerm_eq_infFamily`: the operator
  $\mathfrak{C}_\circ^{\mu, \widehat{\mu}}$ and its $\mathscr{A}^{\inf}$ rewriting.
- `fCCircPerm_eq_of_injective`, `fCCircPerm_eq_of_isSymmetric`,
  `fCCircPerm_diag_eq_of_mul_right`, `ex_line482_fCCircPerm_ne`: permutation invariance and
  off-diagonal counterexample.
- `csChainPlusOp`, `csChainPlusOp_eq_sSup_of_leOnMeas`, `ex42_fCCirc_lt_csChainPlusOp`: the
  chain operator along $\mathcal{R}^+$ and the asymmetric two-point example.
- `csChainPlusOp_eq_fCCirc_iff`, `csChainPlusOp_eq_fCCirc_unitCapacity_iff`,
  `ex_line604_fin_two_not_subadditive`: coincidence characterizations for symmetric monotone
  measures and symmetric capacities.
- `fCCirc_diag_eq_sum_levelSet`, `fCCirc_diag_eq_sum_levelSet_of_injective`,
  `ex45_levelSet_ne`: $t$-level-set representations and two-point counterexample.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2102.00064v1`):

- `\label{n:c1a}`, `\label{n:c1ab}`, `\label{pro:4.1}` (Section 4, "Connection with
  $\mathfrak{C}_{\circ}^{\mu,\widehat{\mu}}$", lines 474–493):
  `fCCircPerm`, `fCCirc`, `fCCircPerm_eq_infFamily`, `fCCircPerm_eq_of_injective`,
  `fCCircPerm_eq_of_strictMono`, `fCCircPerm_eq_of_strictAnti`,
  `fCCircPerm_eq_of_isSymmetric`, `fCCircPerm_diag_eq_of_mul_right`,
  `ex_line482_fCCircPerm_ne`.
- `\label{n:c1b}`, `\label{ex:4.2}` (lines 494–515): `csChainPlusOp`,
  `csChainPlusOp_eq_sSup_of_leOnMeas`, `ex42Fun`, `ex42Meas`, `ex42_fCCirc_eq`,
  `ex42_one_le_csChainPlusOp`, `ex42_csChainPlusOp_eq`, `ex42_fCCirc_lt_csChainPlusOp`.
- `\label{tw:4.3}` and unit-capacity remark (lines 520–605): `csChainPlusOp_eq_fCCirc_iff`,
  `csChainPlusOp_eq_fCCirc_unitCapacity_iff`, `ex_line604_fin_two_not_subadditive`.
- `\label{pro:4.6}` (Proposition 4.5), `\label{n:c1e}`, `\label{ex:4.6}` (lines 611–646):
  `fCCirc_diag_eq_sum_levelSet`, `fCCirc_diag_eq_sum_levelSet_of_injective`,
  `fCCirc_diag_eq_sum_levelSet_of_strictMono`, `fCCirc_diag_eq_sum_levelSet_of_strictAnti`,
  `ex45Fun`, `ex45_fCCirc_eq`, `ex45_levelSet_sum_eq`, `ex45_levelSet_ne`.

## Formalization notes

- Line 482 asserts that $\mathfrak{C}_\circ^{\mu, \widehat{\mu}}$ is permutation-invariant for all
  $(f, \mu, \widehat{\mu}) \in \mathbf{F} \times \mathbf{M} \times \mathbf{M}$ ($\mu \ge
  \widehat{\mu}$) whenever $a \circ b = g(a) b$; this holds for $\widehat{\mu} = \mu$
  (`fCCircPerm_diag_eq_of_mul_right`) and fails when $\widehat{\mu} \ne \mu$
  (`ex_line482_fCCircPerm_ne`).
- Line 604 states the unit-capacity coincidence equivalence under the standing assumption
  $n \ge 2$; it holds for $|X| \ge 3$ (`csChainPlusOp_eq_fCCirc_unitCapacity_iff`) and fails
  for $|X| = 2$ (`ex_line604_fin_two_not_subadditive`).
-/

public section

open Set

namespace Papers.arxiv_2102_00064

/-! ### Private summation, sorting, and symmetric-measure helpers -/

section Helpers

private lemma abel_sum_diff {m : ℕ} (a : Fin m → ℝ) (b : ℕ → ℝ) (hbm : b m = 0) :
    (∑ i : Fin m, a i * (b i.1 - b (i.1 + 1))) =
      ∑ i : Fin m, (a i - if h : 0 < i.1 then a ⟨i.1 - 1, by omega⟩ else 0) * b i.1 := by
  induction m with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [Fin.val_castSucc, Fin.val_last, hbm, sub_zero, Fin.val_zero, lt_self_iff_false,
      ↓reduceDIte, Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel]
    have h1 : ∑ i : Fin m, a i.castSucc * (b i.1 - b (i.1 + 1)) =
        (∑ i : Fin m, a i.castSucc * b i.1) - ∑ i : Fin m, a i.castSucc * b (i.1 + 1) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
    have h2 : ∑ i : Fin m, (a i.succ - a ⟨i.1, Nat.lt_succ_of_lt i.2⟩) * b (i.1 + 1) =
        (∑ i : Fin m, a i.succ * b (i.1 + 1)) - ∑ i : Fin m, a i.castSucc * b (i.1 + 1) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ sub_mul _ _ _
    have hs : a 0 * b 0 + ∑ i : Fin m, a i.succ * b (i.1 + 1) =
        (∑ i : Fin m, a i.castSucc * b i.1) + a (Fin.last m) * b m := by
      simpa using (Fin.sum_univ_succ (fun i : Fin (m + 1) ↦ a i * b i.1)).symm.trans
        (Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ a i * b i.1))
    linarith

private lemma isSortingEquiv_unique_of_injective {X : Type*} [Fintype X] [MeasurableSpace X]
    {f : NonnegBddMeasFun X} (hf : Function.Injective f)
    {σ₁ σ₂ : Fin (Fintype.card X) ≃ X} (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    σ₁ = σ₂ :=
  Equiv.ext fun i ↦ hf (apply_eq_of_isSortingEquiv h₁ h₂ i)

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
    exact ⟨h0m.trans hm1,
      by rw [Finset.sum_range_succ, hsum, Finset.sum_Ico_consecutive g h0m hm1]⟩

private noncomputable def symmCardMeas {X : Type*} [Fintype X] [MeasurableSpace X]
    (v : ℕ → ℝ) (hv0 : v 0 = 0) (hv_mono : Monotone v) : MonotoneMeasure X where
  toFun D := v D.ncard
  map_empty' := by simp [hv0]
  nonneg' D _ := by linarith [hv_mono (Nat.zero_le D.ncard)]
  mono' _ D _ _ hCD := hv_mono (Set.ncard_le_ncard hCD (Set.toFinite D))

private lemma symmCardMeas_apply {X : Type*} [Fintype X] [MeasurableSpace X]
    (v : ℕ → ℝ) (hv0 : v 0 = 0) (hv_mono : Monotone v) (D : Set X) :
    symmCardMeas (X := X) v hv0 hv_mono D = v D.ncard := rfl

private lemma isSymmetric_symmCardMeas {X : Type*} [Fintype X] [MeasurableSpace X]
    (v : ℕ → ℝ) (hv0 : v 0 = 0) (hv_mono : Monotone v) :
    (symmCardMeas (X := X) v hv0 hv_mono).IsSymmetric :=
  fun _ _ h ↦ by simp [symmCardMeas_apply, h]

private lemma card_fin_two : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2

end Helpers

/-! ### Difference-based operator $\mathfrak{C}_\circ^{\mu, \widehat{\mu}}$ -/

section DifferenceOp

/-- Permutation-indexed difference-based Choquet-like sum
$\sum_{i=0}^{n-1} f(\sigma(i)) \circ (\mu(B_{(i)}) - \widehat{\mu}(B_{(i+1)}))$. -/
noncomputable def fCCircPerm {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ μhat : MonotoneMeasure X) (f : NonnegBddMeasFun X)
    (σ : Fin (Fintype.card X) ≃ X) : ℝ :=
  ∑ i : Fin (Fintype.card X),
    op (f (σ i)) (μ (suffixSet σ i.1) - μhat (suffixSet σ (i.1 + 1)))

/-- Definitional unfolding of `fCCircPerm`. -/
theorem fCCircPerm_def {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ μhat : MonotoneMeasure X) (f : NonnegBddMeasFun X)
    (σ : Fin (Fintype.card X) ≃ X) :
    fCCircPerm op μ μhat f σ =
      ∑ i : Fin (Fintype.card X),
        op (f (σ i)) (μ (suffixSet σ i.1) - μhat (suffixSet σ (i.1 + 1))) := by
  rfl

/-- The difference-based Choquet-like operator $\mathfrak{C}_\circ^{\mu, \widehat{\mu}}(f)$
evaluated via the canonical sorting bijection `sortingEquiv f`. -/
noncomputable def fCCirc {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ μhat : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  fCCircPerm op μ μhat f (sortingEquiv f)

/-- Definitional unfolding of `fCCirc`. -/
theorem fCCirc_def {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ μhat : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    fCCirc op μ μhat f = fCCircPerm op μ μhat f (sortingEquiv f) := by
  rfl

/-- Rewriting of `fCCircPerm` in terms of the infimum conditional aggregation family
$\mathscr{A}^{\inf}$ on suffix sets. -/
theorem fCCircPerm_eq_infFamily {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (op : ℝ → ℝ → ℝ) (μ μhat : MonotoneMeasure X)
    {f : NonnegBddMeasFun X} {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCCircPerm op μ μhat f σ =
      ∑ i : Fin (Fintype.card X),
        op ((infFamily X).eval (suffixSet σ i.1) f)
          (μ (suffixSet σ i.1) - μhat (suffixSet σ (i.1 + 1))) :=
  Finset.sum_congr rfl fun i _ ↦ by rw [infFamily_eval_suffixSet hσ i]

/-- When `f` is injective, `fCCircPerm` is independent of the choice of sorting bijection. -/
theorem fCCircPerm_eq_of_injective {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ μhat : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    (hf : Function.Injective f) {σ₁ σ₂ : Fin (Fintype.card X) ≃ X}
    (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    fCCircPerm op μ μhat f σ₁ = fCCircPerm op μ μhat f σ₂ := by
  rw [isSortingEquiv_unique_of_injective hf h₁ h₂]

/-- When `f` is strictly increasing on a linearly ordered finite space, `fCCircPerm` is
independent of the choice of sorting bijection. -/
theorem fCCircPerm_eq_of_strictMono {X : Type*} [Fintype X] [LinearOrder X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ μhat : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    (hf : StrictMono f) {σ₁ σ₂ : Fin (Fintype.card X) ≃ X}
    (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    fCCircPerm op μ μhat f σ₁ = fCCircPerm op μ μhat f σ₂ :=
  fCCircPerm_eq_of_injective op μ μhat hf.injective h₁ h₂

/-- When `f` is strictly decreasing on a linearly ordered finite space, `fCCircPerm` is
independent of the choice of sorting bijection. -/
theorem fCCircPerm_eq_of_strictAnti {X : Type*} [Fintype X] [LinearOrder X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ μhat : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    (hf : StrictAnti f) {σ₁ σ₂ : Fin (Fintype.card X) ≃ X}
    (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    fCCircPerm op μ μhat f σ₁ = fCCircPerm op μ μhat f σ₂ :=
  fCCircPerm_eq_of_injective op μ μhat hf.injective h₁ h₂

/-- Whenever $\mu$ and $\widehat{\mu}$ are symmetric monotone measures, `fCCircPerm` does not
depend on the choice of sorting bijection for `f`. -/
theorem fCCircPerm_eq_of_isSymmetric {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) {μ μhat : MonotoneMeasure X}
    (hμ : μ.IsSymmetric) (hμhat : μhat.IsSymmetric)
    {f : NonnegBddMeasFun X} {σ₁ σ₂ : Fin (Fintype.card X) ≃ X}
    (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    fCCircPerm op μ μhat f σ₁ = fCCircPerm op μ μhat f σ₂ := by
  rw [fCCircPerm_def, fCCircPerm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc1 : (suffixSet σ₁ i.1).ncard = (suffixSet σ₂ i.1).ncard := by
    rw [ncard_suffixSet σ₁ i.2.le, ncard_suffixSet σ₂ i.2.le]
  have hc2 : (suffixSet σ₁ (i.1 + 1)).ncard = (suffixSet σ₂ (i.1 + 1)).ncard := by
    rw [ncard_suffixSet σ₁ (Nat.succ_le_of_lt i.2), ncard_suffixSet σ₂ (Nat.succ_le_of_lt i.2)]
  rw [apply_eq_of_isSortingEquiv h₁ h₂ i,
    MonotoneMeasure.isSymmetric_iff.mp hμ hc1,
    MonotoneMeasure.isSymmetric_iff.mp hμhat hc2]

/-- Whenever $\mu$ and $\widehat{\mu}$ are symmetric, `fCCircPerm` at any sorting bijection equals
`fCCirc`. -/
theorem fCCircPerm_eq_fCCirc_of_isSymmetric {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) {μ μhat : MonotoneMeasure X}
    (hμ : μ.IsSymmetric) (hμhat : μhat.IsSymmetric)
    {f : NonnegBddMeasFun X} {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCCircPerm op μ μhat f σ = fCCirc op μ μhat f :=
  fCCircPerm_eq_of_isSymmetric op hμ hμhat hσ (isSortingEquiv_sortingEquiv f)

private lemma fCCircPerm_diag_abel {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {op : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hop : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → op a b = g a * b)
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) (σ : Fin (Fintype.card X) ≃ X) :
    fCCircPerm op μ μ f σ =
      ∑ i : Fin (Fintype.card X),
        (g (f (σ i)) - if h : 0 < i.1 then g (f (σ ⟨i.1 - 1, by omega⟩)) else 0) *
          μ (suffixSet σ i.1) := by
  rw [fCCircPerm_def]
  have hmul : (∑ i : Fin (Fintype.card X),
        op (f (σ i)) (μ (suffixSet σ i.1) - μ (suffixSet σ (i.1 + 1)))) =
      ∑ i : Fin (Fintype.card X),
        g (f (σ i)) * (μ (suffixSet σ i.1) - μ (suffixSet σ (i.1 + 1))) :=
    Finset.sum_congr rfl fun i _ ↦ hop (f.nonneg _) (sub_nonneg.mpr
      (μ.mono MeasurableSet.of_discrete MeasurableSet.of_discrete
        (suffixSet_antitone σ (Nat.le_succ i.1))))
  rw [hmul]
  exact abel_sum_diff (fun i ↦ g (f (σ i))) (fun k ↦ μ (suffixSet σ k))
    (by rw [suffixSet_of_card_le σ le_rfl, MonotoneMeasure.map_empty])

/-- In the diagonal case $\widehat{\mu} = \mu$, if $a \circ b = g(a) b$ on $[0, \infty)^2$, then
`fCCircPerm op μ μ f` is independent of the choice of sorting bijection for `f`. -/
theorem fCCircPerm_diag_eq_of_mul_right {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {op : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hop : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → op a b = g a * b)
    (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    {σ₁ σ₂ : Fin (Fintype.card X) ≃ X} (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) :
    fCCircPerm op μ μ f σ₁ = fCCircPerm op μ μ f σ₂ := by
  rw [fCCircPerm_diag_abel hop μ f σ₁, fCCircPerm_diag_abel hop μ f σ₂]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfi : f (σ₁ i) = f (σ₂ i) := apply_eq_of_isSortingEquiv h₁ h₂ i
  rcases Nat.eq_zero_or_pos i.1 with hi | hi
  · have hnot : ¬ (0 < i.1) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot), dite_eq_right_of_eq_false (eq_false hnot),
      hi, suffixSet_zero, suffixSet_zero, hfi]
  · rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hi)]
    have hfprev : f (σ₁ ⟨i.1 - 1, by omega⟩) = f (σ₂ ⟨i.1 - 1, by omega⟩) :=
      apply_eq_of_isSortingEquiv h₁ h₂ ⟨i.1 - 1, by omega⟩
    have hle : f (σ₁ ⟨i.1 - 1, by omega⟩) ≤ f (σ₁ i) :=
      (isSortingEquiv_iff.mp h₁) (show (⟨i.1 - 1, by omega⟩ : Fin _) ≤ i by
        change i.1 - 1 ≤ i.1; omega)
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, show f (σ₂ ⟨i.1 - 1, by omega⟩) = f (σ₂ i) by linarith, sub_self, sub_self,
        zero_mul, zero_mul]
    · have hsuf : suffixSet σ₁ i.1 = suffixSet σ₂ i.1 := by
        rw [← levelSet_eq_suffixSet_of_lt h₁ i hi hlt,
          ← levelSet_eq_suffixSet_of_lt h₂ i hi (by linarith), hfi]
      rw [hfi, hfprev, hsuf]

/-- Off-diagonal counterexample on `Fin 2`: even for the product $a \circ b = a b$
($g = \mathrm{id}$) and $\widehat{\mu} \le \mu$ with $\mu(X) = \widehat{\mu}(X)$, `fCCircPerm`
can depend on the choice of sorting bijection. -/
theorem ex_line482_fCCircPerm_ne :
    ∃ (μ μhat : MonotoneMeasure (Fin 2)) (f : NonnegBddMeasFun (Fin 2))
      (σ₁ σ₂ : Fin (Fintype.card (Fin 2)) ≃ Fin 2),
      μhat.LeOnMeas μ ∧ μ Set.univ = μhat Set.univ ∧
        IsSortingEquiv f σ₁ ∧ IsSortingEquiv f σ₂ ∧
        fCCircPerm (· * ·) μ μhat f σ₁ ≠ fCCircPerm (· * ·) μ μhat f σ₂ := by
  classical
  let μ : MonotoneMeasure (Fin 2) :=
    { toFun := fun D ↦ if D = ∅ then 0 else 1
      map_empty' := by simp
      nonneg' := fun D _ ↦ by split_ifs <;> norm_num
      mono' := fun C D _ _ hCD ↦ by
        by_cases hC : C = ∅
        · simp [hC]; split_ifs <;> norm_num
        · have hD : D ≠ ∅ := fun h ↦ hC (Set.eq_empty_of_subset hCD h)
          simp [hC, hD] }
  let μhat : MonotoneMeasure (Fin 2) :=
    { toFun := fun D ↦ if (0 : Fin 2) ∈ D then 1 else 0
      map_empty' := by simp
      nonneg' := fun D _ ↦ by split_ifs <;> norm_num
      mono' := fun C D _ _ hCD ↦ by
        split_ifs with hC hD
        · exact le_rfl
        · exact absurd (hCD hC) hD
        · norm_num
        · exact le_rfl }
  have hμ_apply : ∀ D, μ D = if D = ∅ then 0 else 1 := fun _ ↦ rfl
  have hμhat_apply : ∀ D, μhat D = if (0 : Fin 2) ∈ D then 1 else 0 := fun _ ↦ rfl
  have hle : μhat.LeOnMeas μ := fun D _ ↦ by
    rw [hμ_apply, hμhat_apply]
    split_ifs with h0 hD
    · exact absurd hD (Set.nonempty_iff_ne_empty.mp ⟨0, h0⟩)
    · exact le_rfl
    · exact le_rfl
    · norm_num
  have huniv : μ Set.univ = μhat Set.univ := by rw [hμ_apply, hμhat_apply]; simp
  let f : NonnegBddMeasFun (Fin 2) := NonnegBddMeasFun.const 1 zero_le_one
  let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr card_fin_two
  let σ₁ : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := e
  let σ₂ : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := e.trans (Equiv.swap 0 1)
  have hsuf1_1 : suffixSet σ₁ 1 = {(1 : Fin 2)} := by
    ext x; fin_cases x <;> simp [mem_suffixSet_iff, σ₁, e]
  have hsuf2_1 : suffixSet σ₂ 1 = {(0 : Fin 2)} := by
    ext x; fin_cases x <;> simp [mem_suffixSet_iff, σ₂, e]
  have hval₁ : fCCircPerm (· * ·) μ μhat f σ₁ = 2 := by
    rw [fCCircPerm_def, ← Equiv.sum_comp e.symm, Fin.sum_univ_two]
    change f (σ₁ (e.symm 0)) * (μ (suffixSet σ₁ 0) - μhat (suffixSet σ₁ 1)) +
        f (σ₁ (e.symm 1)) * (μ (suffixSet σ₁ 1) - μhat (suffixSet σ₁ 2)) = 2
    rw [suffixSet_zero, hsuf1_1, suffixSet_of_card_le σ₁ (by simp), MonotoneMeasure.map_empty,
      hμ_apply, hμ_apply, hμhat_apply]
    simp [f]; norm_num
  have hval₂ : fCCircPerm (· * ·) μ μhat f σ₂ = 1 := by
    rw [fCCircPerm_def, ← Equiv.sum_comp e.symm, Fin.sum_univ_two]
    change f (σ₂ (e.symm 0)) * (μ (suffixSet σ₂ 0) - μhat (suffixSet σ₂ 1)) +
        f (σ₂ (e.symm 1)) * (μ (suffixSet σ₂ 1) - μhat (suffixSet σ₂ 2)) = 1
    rw [suffixSet_zero, hsuf2_1, suffixSet_of_card_le σ₂ (by simp), MonotoneMeasure.map_empty,
      hμ_apply, hμ_apply, hμhat_apply]
    simp [f]
  refine ⟨μ, μhat, f, σ₁, σ₂, hle, huniv, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, ?_⟩
  rw [hval₁, hval₂]; norm_num

end DifferenceOp

/-! ### Chain operator along $\mathcal{R}^+$ and coincidence theorems -/

section ChainPlus

/-- The chain Choquet–Sugeno-like operator along $\mathcal{R}^+$ with $\mathscr{A}^{\inf}$ and
kernel $\mathrm{L}(x, y, z, w) = x \circ (z - w)_+$. -/
noncomputable def csChainPlusOp {X : Type*} [MeasurableSpace X] [Nonempty X]
    (op : ℝ → ℝ → ℝ) (μ μhat : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  choquetSugenoOp (decompChain X) (relPlus X) (fun x _ z w ↦ op x (posPart (z - w)))
    (infFamily X) (infFamily X) μ μhat.toSignedSetFun f

/-- Definitional unfolding of `csChainPlusOp`. -/
theorem csChainPlusOp_def {X : Type*} [MeasurableSpace X] [Nonempty X]
    (op : ℝ → ℝ → ℝ) (μ μhat : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    csChainPlusOp op μ μhat f =
      choquetSugenoOp (decompChain X) (relPlus X) (fun x _ z w ↦ op x (posPart (z - w)))
        (infFamily X) (infFamily X) μ μhat.toSignedSetFun f := by
  rfl

/-- When $\widehat{\mu} \le \mu$ on measurable sets, every successor difference along a chain is
nonnegative, so `posPart` simplifies away in `csChainPlusOp`. -/
theorem csChainPlusOp_eq_sSup_of_leOnMeas {X : Type*} [MeasurableSpace X] [Nonempty X]
    (op : ℝ → ℝ → ℝ) {μ μhat : MonotoneMeasure X} (hle : μhat.LeOnMeas μ)
    (f : NonnegBddMeasFun X) :
    csChainPlusOp op μ μhat f =
      sSup ((fun 𝒟 : {𝒟 : Set (Set X) // 𝒟 ∈ decompChain X} ↦
        ∑ i : Fin (chainLen 𝒟.2),
          op ((infFamily X).eval (chainSeq 𝒟.2 i) f)
            (μ (chainSeq 𝒟.2 i) - μhat (chainNext 𝒟.2 i))) '' Set.univ) := by
  have hterm : ∀ {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X),
      choquetSugenoTerm (relPlus X) (fun x _ z w ↦ op x (posPart (z - w)))
        (infFamily X) (infFamily X) μ μhat.toSignedSetFun f 𝒟 =
        ∑ i : Fin (chainLen h𝒟),
          op ((infFamily X).eval (chainSeq h𝒟 i) f)
            (μ (chainSeq h𝒟 i) - μhat (chainNext h𝒟 i)) := fun h𝒟 ↦ by
    rw [choquetSugenoTerm_relPlus_eq _ _ _ _ _ _ h𝒟]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hD_m := (mem_nonemptyMeasurableSets_iff.mp (chainSeq_mem_sigma0 h𝒟 i)).1
    have hN_m := measurableSet_chainNext h𝒟 i
    have hdiff : 0 ≤ μ (chainSeq h𝒟 i) - μhat (chainNext h𝒟 i) :=
      sub_nonneg.mpr ((hle hN_m).trans (μ.mono hN_m hD_m (chainNext_subset h𝒟 i)))
    rw [MonotoneMeasure.toSignedSetFun_apply, posPart_of_nonneg hdiff]
  rw [csChainPlusOp_def, choquetSugenoOp_def]
  congr 1; ext y
  simp only [Set.mem_image, Set.mem_univ, true_and, SetLike.mem_coe, Subtype.exists]
  exact ⟨fun ⟨𝒟, h𝒟, h⟩ ↦ ⟨𝒟, h𝒟, (hterm h𝒟).symm.trans h⟩,
    fun ⟨𝒟, h𝒟, h⟩ ↦ ⟨𝒟, h𝒟, (hterm h𝒟).trans h⟩⟩

/-- Function $f(0) = 1 / 2$, $f(1) = 1$ on `Fin 2` separating `fCCirc` from `csChainPlusOp` for
an asymmetric monotone measure. -/
noncomputable def ex42Fun : NonnegBddMeasFun (Fin 2) :=
  NonnegBddMeasFun.ofFinite ![1 / 2, 1] fun x ↦ by fin_cases x <;> norm_num

/-- Evaluation of `ex42Fun`. -/
@[simp, grind =]
theorem ex42Fun_apply (x : Fin 2) : ex42Fun x = ![1 / 2, 1] x := by
  rfl

/-- Asymmetric capacity on `Fin 2` with $\mu(\{0\}) = 1 / 2$, $\mu(\{1\}) = 2 / 5$,
$\mu(X) = 1$. -/
noncomputable def ex42Meas : MonotoneMeasure (Fin 2) where
  toFun D := by
    classical
    exact if (0 : Fin 2) ∈ D then (if (1 : Fin 2) ∈ D then 1 else 1 / 2)
      else (if (1 : Fin 2) ∈ D then 2 / 5 else 0)
  map_empty' := by simp
  nonneg' _ _ := by classical split_ifs <;> norm_num
  mono' C D _ _ hCD := by
    classical
    by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C
    · simp [h0, h1, hCD h0, hCD h1]
    · simp [h0, h1, hCD h0]; split_ifs <;> norm_num
    · simp [h0, h1, hCD h1]; split_ifs <;> norm_num
    · simp [h0, h1]; split_ifs <;> norm_num

private lemma ex42Meas_apply (D : Set (Fin 2)) :
    ex42Meas D = by
      classical
      exact if (0 : Fin 2) ∈ D then (if (1 : Fin 2) ∈ D then 1 else 1 / 2)
        else (if (1 : Fin 2) ∈ D then 2 / 5 else 0) := rfl

private lemma ex42Meas_zero : ex42Meas {(0 : Fin 2)} = 1 / 2 := by
  rw [ex42Meas_apply]; simp

private lemma ex42Meas_one : ex42Meas {(1 : Fin 2)} = 2 / 5 := by
  rw [ex42Meas_apply]; simp

private lemma ex42Meas_univ : ex42Meas Set.univ = 1 := by
  rw [ex42Meas_apply]; simp

/-- Evaluation of `fCCirc min ex42Meas ex42Meas ex42Fun` equals `9 / 10`. -/
theorem ex42_fCCirc_eq : fCCirc min ex42Meas ex42Meas ex42Fun = 9 / 10 := by
  let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr card_fin_two
  have hf_inj : Function.Injective ex42Fun := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp [ex42Fun] at hxy ⊢
  have he_sort : IsSortingEquiv ex42Fun e := fun i j hij ↦ by
    have hi : i.1 < 2 := by simpa [card_fin_two] using i.2
    have hj : j.1 < 2 := by simpa [card_fin_two] using j.2
    have hle : i.1 ≤ j.1 := hij
    change ex42Fun ⟨i.1, hi⟩ ≤ ex42Fun ⟨j.1, hj⟩
    interval_cases h1 : i.1 <;> interval_cases h2 : j.1 <;> simp [ex42Fun]; norm_num
  rw [fCCirc_def, fCCircPerm_eq_of_injective min ex42Meas ex42Meas hf_inj
    (isSortingEquiv_sortingEquiv ex42Fun) he_sort,
    fCCircPerm_def, ← Equiv.sum_comp e.symm, Fin.sum_univ_two]
  have hsuf1 : suffixSet e 1 = {(1 : Fin 2)} := by
    ext x; fin_cases x <;> simp [mem_suffixSet_iff, e]
  change min (ex42Fun (e (e.symm 0))) (ex42Meas (suffixSet e 0) - ex42Meas (suffixSet e 1)) +
      min (ex42Fun (e (e.symm 1))) (ex42Meas (suffixSet e 1) - ex42Meas (suffixSet e 2)) = 9 / 10
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, suffixSet_zero, hsuf1,
    suffixSet_of_card_le e (by simp), ex42Meas_univ, ex42Meas_one, MonotoneMeasure.map_empty]
  simp only [ex42Fun_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Lower bound `1 ≤ csChainPlusOp min ex42Meas ex42Meas ex42Fun` via the chain $\{X, \{0\}\}$. -/
theorem ex42_one_le_csChainPlusOp : 1 ≤ csChainPlusOp min ex42Meas ex42Meas ex42Fun := by
  let S : Fin 2 → Set (Fin 2) := ![Set.univ, {(0 : Fin 2)}]
  have hS_mem : ∀ i, S i ∈ nonemptyMeasurableSets (Fin 2) := fun i ↦ by
    fin_cases i
    · exact ⟨MeasurableSet.univ, Set.univ_nonempty⟩
    · exact ⟨MeasurableSet.of_discrete, Set.singleton_nonempty 0⟩
  have hS_anti : StrictAnti S := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · refine ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun h ↦ ?_⟩
      change ({(0 : Fin 2)} : Set (Fin 2)) = Set.univ at h
      have : (1 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2)) := h.symm ▸ Set.mem_univ 1
      simp at this
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  rw [csChainPlusOp_def]
  refine le_trans ?_ (choquetSugenoTerm_le_choquetSugenoOp_of_finite
    (mem_decompChain_range_of_strictAnti (by norm_num) hS_mem hS_anti))
  rw [choquetSugenoTerm_relPlus_range_of_strictAnti _ _ _ _ _ _ (by norm_num) hS_mem hS_anti,
    Fin.sum_univ_two]
  have hinf_univ : (infFamily (Fin 2)).eval Set.univ ex42Fun = 1 / 2 := by
    have hcoe : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) = Set.univ := by simp
    rw [← hcoe, infFamily_eval_finset Finset.univ Finset.univ_nonempty ex42Fun]
    exact le_antisymm
      ((Finset.inf'_le ex42Fun (Finset.mem_univ (0 : Fin 2))).trans_eq (by simp [ex42Fun]))
      (Finset.le_inf' Finset.univ_nonempty ex42Fun fun x _ ↦ by
        fin_cases x <;> simp [ex42Fun]; norm_num)
  have hinf_zero : (infFamily (Fin 2)).eval {(0 : Fin 2)} ex42Fun = 1 / 2 := by
    have hcoe : (({(0 : Fin 2)} : Finset (Fin 2)) : Set (Fin 2)) = {(0 : Fin 2)} := by simp
    rw [← hcoe, infFamily_eval_finset {0} (Finset.singleton_nonempty 0) ex42Fun,
      Finset.inf'_singleton]; simp [ex42Fun]
  have hS0 : S 0 = Set.univ := rfl
  have hS1 : S 1 = {(0 : Fin 2)} := rfl
  simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.lt_succ_self, ↓reduceDIte,
    show ¬ (1 + 1 < 2) by omega, MonotoneMeasure.toSignedSetFun_apply,
    show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, hS0, hS1, hinf_univ, hinf_zero, ex42Meas_univ,
    ex42Meas_zero, MonotoneMeasure.map_empty, posPart_apply]
  norm_num

/-- Exact evaluation `csChainPlusOp min ex42Meas ex42Meas ex42Fun = 1`. -/
theorem ex42_csChainPlusOp_eq : csChainPlusOp min ex42Meas ex42Meas ex42Fun = 1 := by
  refine le_antisymm ?_ ex42_one_le_csChainPlusOp
  rw [csChainPlusOp_def]
  refine choquetSugenoOp_le fun 𝒟 h𝒟 ↦ ?_
  rw [choquetSugenoTerm_relPlus_eq _ _ _ _ _ _ h𝒟]
  have hsum_le :
      (∑ i : Fin (chainLen h𝒟),
          min ((infFamily (Fin 2)).eval (chainSeq h𝒟 i) ex42Fun)
            (posPart (ex42Meas (chainSeq h𝒟 i) - ex42Meas.toSignedSetFun (chainNext h𝒟 i)))) ≤
        ∑ i : Fin (chainLen h𝒟), (ex42Meas (chainSeq h𝒟 i) - ex42Meas (chainNext h𝒟 i)) :=
    Finset.sum_le_sum fun i _ ↦ by
      have hdiff : 0 ≤ ex42Meas (chainSeq h𝒟 i) - ex42Meas (chainNext h𝒟 i) :=
        sub_nonneg.mpr (ex42Meas.mono MeasurableSet.of_discrete MeasurableSet.of_discrete
          (chainNext_subset h𝒟 i))
      rw [MonotoneMeasure.toSignedSetFun_apply, posPart_of_nonneg hdiff]
      exact min_le_right _ _
  have htel :
      (∑ i : Fin (chainLen h𝒟), (ex42Meas (chainSeq h𝒟 i) - ex42Meas (chainNext h𝒟 i))) =
        ex42Meas (chainSeq h𝒟 ⟨0, chainLen_pos h𝒟⟩) := by
    have h := abel_sum_diff (m := chainLen h𝒟) (fun _ ↦ (1 : ℝ))
      (fun k ↦ if hk : k < chainLen h𝒟 then ex42Meas (chainSeq h𝒟 ⟨k, hk⟩) else 0) (by simp)
    have hL : (∑ i : Fin (chainLen h𝒟), (1 : ℝ) *
          ((if hk : i.1 < chainLen h𝒟 then ex42Meas (chainSeq h𝒟 ⟨i.1, hk⟩) else 0) -
            (if hk : i.1 + 1 < chainLen h𝒟 then
              ex42Meas (chainSeq h𝒟 ⟨i.1 + 1, hk⟩) else 0))) =
        ∑ i : Fin (chainLen h𝒟), (ex42Meas (chainSeq h𝒟 i) - ex42Meas (chainNext h𝒟 i)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [one_mul, dite_eq_left_of_eq_true (eq_true i.2)]
        by_cases hi : i.1 + 1 < chainLen h𝒟
        · rw [dite_eq_left_of_eq_true (eq_true hi), chainNext_of_lt h𝒟 hi]
        · rw [dite_eq_right_of_eq_false (eq_false hi),
            chainNext_of_eq_last h𝒟 (by omega), MonotoneMeasure.map_empty]
    have hR : (∑ i : Fin (chainLen h𝒟),
          ((1 : ℝ) - if h : 0 < i.1 then (1 : ℝ) else 0) *
            (if hk : i.1 < chainLen h𝒟 then ex42Meas (chainSeq h𝒟 ⟨i.1, hk⟩) else 0)) =
        ex42Meas (chainSeq h𝒟 ⟨0, chainLen_pos h𝒟⟩) := by
      rw [Finset.sum_eq_single (⟨0, chainLen_pos h𝒟⟩ : Fin (chainLen h𝒟))]
      · simp [chainLen_pos h𝒟]
      · intro i _ hi
        have hpos : 0 < i.1 := Nat.pos_of_ne_zero (fun h0 ↦ hi (Fin.ext h0)); simp [hpos]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  have hle1 : ex42Meas (chainSeq h𝒟 ⟨0, chainLen_pos h𝒟⟩) ≤ 1 := by
    rw [← ex42Meas_univ]
    exact ex42Meas.mono MeasurableSet.of_discrete MeasurableSet.univ (Set.subset_univ _)
  linarith

/-- Strict separation `fCCirc min ex42Meas ex42Meas ex42Fun < csChainPlusOp min ex42Meas ex42Meas
ex42Fun` for an asymmetric monotone measure on `Fin 2`. -/
theorem ex42_fCCirc_lt_csChainPlusOp :
    fCCirc min ex42Meas ex42Meas ex42Fun < csChainPlusOp min ex42Meas ex42Meas ex42Fun := by
  rw [ex42_fCCirc_eq, ex42_csChainPlusOp_eq]; norm_num

private lemma csChainPlusOp_eq_fCCirc_on {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {E₁ E₂ : Set ℝ} {op : ℝ → ℝ → ℝ} {μ μhat : MonotoneMeasure X}
    {f : NonnegBddMeasFun X}
    (hμ_symm : μ.IsSymmetric) (hμhat_symm : μhat.IsSymmetric) (hle : μhat.LeOnMeas μ)
    (hfE₁ : ∀ x, f x ∈ E₁)
    (hinfE₁ : ∀ ⦃D : Set X⦄, D ∈ nonemptyMeasurableSets X → (infFamily X).eval D f ∈ E₁)
    (hdiffE₂ : ∀ ⦃C D : Set X⦄, MeasurableSet C → MeasurableSet D → D ⊆ C →
      μ C - μhat D ∈ E₂ ∧ μhat C - μhat D ∈ E₂)
    (hop_nonneg : ∀ ⦃a z : ℝ⦄, a ∈ E₁ → z ∈ E₂ → 0 ≤ op a z)
    (hop_mono : ∀ ⦃x₁ x₂ z₁ z₂ : ℝ⦄,
      x₁ ∈ E₁ → x₂ ∈ E₁ → x₁ ≤ x₂ → z₁ ∈ E₂ → z₂ ∈ E₂ → z₁ ≤ z₂ → op x₁ z₁ ≤ op x₂ z₂)
    (hop_subadd : ∀ ⦃a y z : ℝ⦄,
      a ∈ E₁ → y ∈ E₂ → z ∈ E₂ → y + z ∈ E₂ → op a (y + z) ≤ op a y + op a z) :
    csChainPlusOp op μ μhat f = fCCirc op μ μhat f := by
  have hn : 0 < Fintype.card X := Fintype.card_pos
  let σ := sortingEquiv f
  have hσ : IsSortingEquiv f σ := isSortingEquiv_sortingEquiv f
  apply le_antisymm
  · rw [csChainPlusOp_def]
    refine choquetSugenoOp_le fun 𝒟 h𝒟 ↦ ?_
    have hl : 0 < chainLen h𝒟 := chainLen_pos h𝒟
    rw [choquetSugenoTerm_relPlus_eq _ _ _ _ _ _ h𝒟]
    let stepTerm : ℕ → ℝ := fun i ↦
      if hi : i < Fintype.card X then
        op (f (σ ⟨i, hi⟩)) (μ (suffixSet σ i) - μhat (suffixSet σ (i + 1)))
      else 0
    have hstep_nonneg : ∀ i, 0 ≤ stepTerm i := fun i ↦ by
      by_cases hi : i < Fintype.card X
      · dsimp only [stepTerm]; rw [dite_eq_left_of_eq_true (eq_true hi)]
        exact hop_nonneg (hfE₁ _) (hdiffE₂ MeasurableSet.of_discrete MeasurableSet.of_discrete
          (suffixSet_antitone σ (Nat.le_succ i))).1
      · dsimp only [stepTerm]; rw [dite_eq_right_of_eq_false (eq_false hi)]
    have hinterp : ∀ d p : ℕ, ∀ hq : p + 1 + d ≤ Fintype.card X,
        op (f (σ ⟨p, by omega⟩)) (μ (suffixSet σ p) - μhat (suffixSet σ (p + 1 + d))) ≤
          ∑ i ∈ Finset.Ico p (p + 1 + d), stepTerm i := by
      intro d
      induction d with
      | zero =>
        intro p hp; have hpn : p < Fintype.card X := by omega
        simp only [Nat.add_zero, Nat.Ico_succ_singleton, Finset.sum_singleton, stepTerm,
          dite_eq_left_of_eq_true (eq_true hpn), le_rfl]
      | succ d ih =>
        intro p hp
        have hpn : p < Fintype.card X := by omega
        have hp1 : p + 1 < Fintype.card X := by omega
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : p < p + 1 + (d + 1))]
        have hhead : stepTerm p =
            op (f (σ ⟨p, hpn⟩)) (μ (suffixSet σ p) - μhat (suffixSet σ (p + 1))) := by
          dsimp only [stepTerm]; rw [dite_eq_left_of_eq_true (eq_true hpn)]
        have hsplit : μ (suffixSet σ p) - μhat (suffixSet σ (p + 1 + (d + 1))) =
            (μ (suffixSet σ p) - μhat (suffixSet σ (p + 1))) +
              (μhat (suffixSet σ (p + 1)) - μhat (suffixSet σ (p + 1 + (d + 1)))) := by ring
        have hEp := (hdiffE₂ MeasurableSet.of_discrete MeasurableSet.of_discrete
          (suffixSet_antitone σ (Nat.le_succ p))).1
        have hEhat := (hdiffE₂ MeasurableSet.of_discrete MeasurableSet.of_discrete
          (suffixSet_antitone σ (show p + 1 ≤ p + 1 + (d + 1) by omega))).2
        have hEsum : (μ (suffixSet σ p) - μhat (suffixSet σ (p + 1))) +
            (μhat (suffixSet σ (p + 1)) - μhat (suffixSet σ (p + 1 + (d + 1)))) ∈ E₂ := by
          rw [← hsplit]
          exact (hdiffE₂ MeasurableSet.of_discrete MeasurableSet.of_discrete
            (suffixSet_antitone σ (show p ≤ p + 1 + (d + 1) by omega))).1
        have hfp : f (σ ⟨p, hpn⟩) ≤ f (σ ⟨p + 1, hp1⟩) :=
          (isSortingEquiv_iff.mp hσ) (show (⟨p, hpn⟩ : Fin _) ≤ ⟨p + 1, hp1⟩ by
            change p ≤ p + 1; omega)
        have hEnext := (hdiffE₂ MeasurableSet.of_discrete MeasurableSet.of_discrete
          (suffixSet_antitone σ (show p + 1 ≤ p + 1 + (d + 1) by omega))).1
        have hih := ih (p + 1) (by omega)
        simp only [show (p + 1) + 1 + d = p + 1 + (d + 1) by omega] at hih
        have h1 := hop_subadd (hfE₁ (σ ⟨p, hpn⟩)) hEp hEhat hEsum
        have h2 := hop_mono (hfE₁ (σ ⟨p, hpn⟩)) (hfE₁ (σ ⟨p + 1, hp1⟩)) hfp hEhat hEnext
          (sub_le_sub_right (hle MeasurableSet.of_discrete) _)
        rw [hsplit, hhead]; linarith
    let κ : ℕ → ℕ := fun j ↦
      if hj : j < chainLen h𝒟 then
        Fintype.card X - (chainSeq h𝒟 ⟨j, hj⟩).ncard
      else Fintype.card X
    have hκ_spec : ∀ (j : ℕ) (hj : j < chainLen h𝒟), ∃ hlt : κ j < Fintype.card X,
        μ (chainSeq h𝒟 ⟨j, hj⟩) = μ (suffixSet σ (κ j)) ∧
        μhat (chainSeq h𝒟 ⟨j, hj⟩) = μhat (suffixSet σ (κ j)) ∧
        (infFamily X).eval (chainSeq h𝒟 ⟨j, hj⟩) f ≤ f (σ ⟨κ j, hlt⟩) := fun j hj ↦ by
      obtain ⟨hk, hcard, hinf⟩ :=
        infFamily_eval_le_sorted_of_mem_sigma0 hσ (chainSeq_mem_sigma0 h𝒟 ⟨j, hj⟩)
      have hκj : κ j = Fintype.card X - (chainSeq h𝒟 ⟨j, hj⟩).ncard := by
        dsimp only [κ]; rw [dite_eq_left_of_eq_true (eq_true hj)]
      refine ⟨hκj ▸ hk, hκj ▸ MonotoneMeasure.isSymmetric_iff.mp hμ_symm hcard.symm,
        hκj ▸ MonotoneMeasure.isSymmetric_iff.mp hμhat_symm hcard.symm,
        hinf.trans_eq (by congr 2; ext; exact hκj.symm)⟩
    have hκ_strict : ∀ j : Fin (chainLen h𝒟), κ j.1 < κ (j.1 + 1) := fun j ↦ by
      by_cases hj1 : j.1 + 1 < chainLen h𝒟
      · have hlt : (chainSeq h𝒟 ⟨j.1 + 1, hj1⟩).ncard < (chainSeq h𝒟 ⟨j.1, j.2⟩).ncard :=
          Set.ncard_lt_ncard (chainSeq_strictAnti h𝒟
            (show (⟨j.1, j.2⟩ : Fin _) < ⟨j.1 + 1, hj1⟩ by change j.1 < j.1 + 1; omega))
            (Set.toFinite _)
        have hle' : (chainSeq h𝒟 ⟨j.1, j.2⟩).ncard ≤ Fintype.card X := by
          simpa [Nat.card_eq_fintype_card] using Set.ncard_le_card (chainSeq h𝒟 ⟨j.1, j.2⟩)
        dsimp only [κ]
        rw [dite_eq_left_of_eq_true (eq_true j.2), dite_eq_left_of_eq_true (eq_true hj1)]
        omega
      · have := (hκ_spec j.1 j.2).1
        have hκe : κ (j.1 + 1) = Fintype.card X := by
          dsimp only [κ]; rw [dite_eq_right_of_eq_false (eq_false hj1)]
        omega
    have hκ_end : κ (chainLen h𝒟) = Fintype.card X := by
      dsimp only [κ]; rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl _))]
    have htel_κ := sum_Ico_telescope stepTerm κ (fun j hj ↦ (hκ_strict ⟨j, hj⟩).le)
    have hsum_le :
        (∑ j : Fin (chainLen h𝒟),
            op ((infFamily X).eval (chainSeq h𝒟 j) f)
              (posPart (μ (chainSeq h𝒟 j) - μhat.toSignedSetFun (chainNext h𝒟 j)))) ≤
          ∑ i ∈ Finset.Ico (κ 0) (Fintype.card X), stepTerm i := by
      rw [← hκ_end, ← htel_κ.2, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      obtain ⟨hk₀, hμ₀, _, hinf₀⟩ := hκ_spec j.1 j.2
      have hD₀ := chainSeq_mem_sigma0 h𝒟 j
      have hNm := measurableSet_chainNext h𝒟 j
      rw [MonotoneMeasure.toSignedSetFun_apply, posPart_of_nonneg (sub_nonneg.mpr
        ((hle hNm).trans (μ.mono hNm (mem_nonemptyMeasurableSets_iff.mp hD₀).1
          (chainNext_subset h𝒟 j))))]
      have hμhat_next : μhat (chainNext h𝒟 j) = μhat (suffixSet σ (κ (j.1 + 1))) := by
        by_cases hj1 : j.1 + 1 < chainLen h𝒟
        · rw [chainNext_of_lt h𝒟 hj1]; exact (hκ_spec (j.1 + 1) hj1).2.2.1
        · rw [chainNext_of_eq_last h𝒟 (by omega)]
          have hκ1 : κ (j.1 + 1) = Fintype.card X := by
            dsimp only [κ]; rw [dite_eq_right_of_eq_false (eq_false hj1)]
          rw [hκ1, suffixSet_of_card_le σ le_rfl]
      have hk_lt := hκ_strict j
      have hk_le : κ (j.1 + 1) ≤ Fintype.card X := by
        by_cases hj1 : j.1 + 1 < chainLen h𝒟
        · exact (hκ_spec (j.1 + 1) hj1).1.le
        · dsimp only [κ]; rw [dite_eq_right_of_eq_false (eq_false hj1)]
      have hEd := (hdiffE₂ MeasurableSet.of_discrete MeasurableSet.of_discrete
        (suffixSet_antitone σ hk_lt.le)).1
      have h1 :
          op ((infFamily X).eval (chainSeq h𝒟 j) f) (μ (chainSeq h𝒟 j) - μhat (chainNext h𝒟 j)) ≤
            op (f (σ ⟨κ j.1, hk₀⟩))
              (μ (suffixSet σ (κ j.1)) - μhat (suffixSet σ (κ (j.1 + 1)))) := by
        rw [hμ₀, hμhat_next]; exact hop_mono (hinfE₁ hD₀) (hfE₁ _) hinf₀ hEd hEd le_rfl
      have h2 := hinterp (κ (j.1 + 1) - (κ j.1 + 1)) (κ j.1) (by omega)
      simp only [show κ j.1 + 1 + (κ (j.1 + 1) - (κ j.1 + 1)) = κ (j.1 + 1) by omega] at h2
      exact h1.trans h2
    have hleft : 0 ≤ ∑ i ∈ Finset.Ico 0 (κ 0), stepTerm i :=
      Finset.sum_nonneg fun i _ ↦ hstep_nonneg i
    have hconsec := Finset.sum_Ico_consecutive stepTerm (Nat.zero_le _) (hκ_spec 0 hl).1.le
    have hfull : (∑ i ∈ Finset.Ico 0 (Fintype.card X), stepTerm i) = fCCirc op μ μhat f := by
      rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range, fCCirc_def, fCCircPerm_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [stepTerm]; rw [dite_eq_left_of_eq_true (eq_true i.2)]
    linarith
  · rw [csChainPlusOp_def, fCCirc_def, fCCircPerm_eq_infFamily op μ μhat hσ]
    let S : Fin (Fintype.card X) → Set X := fun i ↦ suffixSet σ i.1
    refine le_trans ?_ (choquetSugenoTerm_le_choquetSugenoOp_of_finite
      (mem_decompChain_range_of_strictAnti hn (suffixSet_mem_sigma0 σ) (suffixSet_strictAnti σ)))
    rw [choquetSugenoTerm_relPlus_range_of_strictAnti _ _ _ _ _ _ hn
      (suffixSet_mem_sigma0 σ) (suffixSet_strictAnti σ)]
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hnext : (if h : i.1 + 1 < Fintype.card X then S ⟨i.1 + 1, h⟩ else ∅) =
        suffixSet σ (i.1 + 1) := by
      by_cases hi : i.1 + 1 < Fintype.card X
      · rw [dite_eq_left_of_eq_true (eq_true hi)]
      · rw [dite_eq_right_of_eq_false (eq_false hi), suffixSet_of_card_le σ (by omega)]
    rw [hnext, MonotoneMeasure.toSignedSetFun_apply, posPart_of_nonneg (sub_nonneg.mpr
      ((hle MeasurableSet.of_discrete).trans (μ.mono MeasurableSet.of_discrete
        MeasurableSet.of_discrete (suffixSet_antitone σ (Nat.le_succ i.1)))))]

private lemma subadd_of_tail_coinc {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (hcard : 2 ≤ Fintype.card X) {op : ℝ → ℝ → ℝ}
    {a y z : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (v : ℕ → ℝ) (hv0 : v 0 = 0) (hv1 : v 1 = z) (hv2 : v 2 = y + z) (hv_mono : Monotone v) :
    let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
    let f : NonnegBddMeasFun X :=
      NonnegBddMeasFun.ofFinite (fun x ↦ if (e.symm x).1 < Fintype.card X - 2 then 0 else a)
        (fun x ↦ by split_ifs <;> linarith)
    let μ : MonotoneMeasure X := symmCardMeas v hv0 hv_mono
    csChainPlusOp op μ μ f = fCCirc op μ μ f → op a (y + z) ≤ op a y + op a z := by
  intro e f μ heq
  have he_sort : IsSortingEquiv f e := fun i j hij ↦ by
    change (if (e.symm (e i)).1 < Fintype.card X - 2 then (0 : ℝ) else a) ≤
      if (e.symm (e j)).1 < Fintype.card X - 2 then 0 else a
    simp only [Equiv.symm_apply_apply]
    by_cases h1 : i.1 < Fintype.card X - 2 <;> by_cases h2 : j.1 < Fintype.card X - 2
    · simp [h1, h2]
    · simp [h1, h2, ha]
    · exact absurd (lt_of_le_of_lt (show i.1 ≤ j.1 from hij) h2) h1
    · simp [h1, h2]
  have hμ_symm : μ.IsSymmetric := isSymmetric_symmCardMeas v hv0 hv_mono
  rw [← fCCircPerm_eq_fCCirc_of_isSymmetric op hμ_symm hμ_symm he_sort] at heq
  let m := Fintype.card X - 1
  have hm : 0 < m := by omega
  let S : Fin m → Set X := fun i ↦ suffixSet e i.1
  have hS_mem : ∀ i : Fin m, S i ∈ nonemptyMeasurableSets X := fun i ↦
    suffixSet_mem_sigma0 e ⟨i.1, by omega⟩
  have hS_anti : StrictAnti S := fun i j hij ↦
    suffixSet_strictAnti e
      (show (⟨i.1, by omega⟩ : Fin (Fintype.card X)) < ⟨j.1, by omega⟩ from hij)
  have hchain_le : choquetSugenoTerm (relPlus X) (fun x _ z w ↦ op x (posPart (z - w)))
      (infFamily X) (infFamily X) μ μ.toSignedSetFun f (Set.range S) ≤ fCCircPerm op μ μ f e := by
    rw [← heq, csChainPlusOp_def]
    exact choquetSugenoTerm_le_choquetSugenoOp_of_finite
      (mem_decompChain_range_of_strictAnti hm hS_mem hS_anti)
  rw [choquetSugenoTerm_relPlus_range_of_strictAnti _ _ _ _ _ _ hm hS_mem hS_anti] at hchain_le
  have hm1 : m = (Fintype.card X - 2) + 1 := by omega
  have hchain_split :
      (∑ i : Fin m,
          op ((infFamily X).eval (S i) f)
            (posPart (μ (S i) -
              μ.toSignedSetFun (if h : i.1 + 1 < m then S ⟨i.1 + 1, h⟩ else ∅)))) =
        (∑ i : Fin (Fintype.card X - 2),
          op (f (e ⟨i.1, by omega⟩)) (μ (suffixSet e i.1) - μ (suffixSet e (i.1 + 1)))) +
        op a (y + z) := by
    rw [← Equiv.sum_comp (finCongr hm1.symm), Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_lt : i.1 + 1 < m := by omega
      have hi_n : i.1 < Fintype.card X := by omega
      have hSi : S (finCongr hm1.symm i.castSucc) = suffixSet e i.1 := rfl
      have hnext : (if h : (finCongr hm1.symm i.castSucc).1 + 1 < m then
          S ⟨(finCongr hm1.symm i.castSucc).1 + 1, h⟩ else ∅) = suffixSet e (i.1 + 1) := by
        change (if h : i.1 + 1 < m then S ⟨i.1 + 1, h⟩ else ∅) = suffixSet e (i.1 + 1)
        rw [dite_eq_left_of_eq_true (eq_true hi_lt)]
      rw [hSi, hnext, infFamily_eval_suffixSet he_sort ⟨i.1, hi_n⟩,
        MonotoneMeasure.toSignedSetFun_apply, posPart_of_nonneg (sub_nonneg.mpr
          (μ.mono MeasurableSet.of_discrete MeasurableSet.of_discrete
            (suffixSet_antitone e (Nat.le_succ i.1))))]
    · have hlast_n : Fintype.card X - 2 < Fintype.card X := by omega
      have hinf : (infFamily X).eval (S (finCongr hm1.symm (Fin.last (Fintype.card X - 2)))) f =
          a :=
        (infFamily_eval_suffixSet he_sort ⟨Fintype.card X - 2, hlast_n⟩).trans (by simp [f])
      have hnot : ¬ ((finCongr hm1.symm (Fin.last (Fintype.card X - 2))).1 + 1 < m) := by
        change ¬ (Fintype.card X - 2 + 1 < m); omega
      have hc2 : (S (finCongr hm1.symm (Fin.last (Fintype.card X - 2)))).ncard = 2 := by
        change (suffixSet e (Fintype.card X - 2)).ncard = 2
        rw [ncard_suffixSet e (by omega)]; omega
      rw [hinf, dite_eq_right_of_eq_false (eq_false hnot), MonotoneMeasure.toSignedSetFun_apply,
        MonotoneMeasure.map_empty, sub_zero, symmCardMeas_apply, hc2, hv2,
        posPart_of_nonneg (add_nonneg hy hz)]
  have hn2 : Fintype.card X = (Fintype.card X - 2) + 1 + 1 := by omega
  have hcirc_split :
      fCCircPerm op μ μ f e =
        (∑ i : Fin (Fintype.card X - 2),
          op (f (e ⟨i.1, by omega⟩)) (μ (suffixSet e i.1) - μ (suffixSet e (i.1 + 1)))) +
        op a y + op a z := by
    rw [fCCircPerm_def, ← Equiv.sum_comp (finCongr hn2.symm), Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    have ht1 :
        op (f (e (finCongr hn2.symm (Fin.last (Fintype.card X - 2)).castSucc)))
            (μ (suffixSet e (finCongr hn2.symm (Fin.last (Fintype.card X - 2)).castSucc).1) -
              μ (suffixSet e
                ((finCongr hn2.symm (Fin.last (Fintype.card X - 2)).castSucc).1 + 1))) =
          op a y := by
      have hfa : f (e (finCongr hn2.symm (Fin.last (Fintype.card X - 2)).castSucc)) = a := by
        change (if (e.symm (e _)).1 < Fintype.card X - 2 then (0 : ℝ) else a) = a; simp
      have hc1 : (suffixSet e (Fintype.card X - 2)).ncard = 2 := by
        rw [ncard_suffixSet e (by omega)]; omega
      have hc2 : (suffixSet e (Fintype.card X - 2 + 1)).ncard = 1 := by
        rw [ncard_suffixSet e (by omega)]; omega
      rw [hfa]
      change op a (μ (suffixSet e (Fintype.card X - 2)) -
        μ (suffixSet e (Fintype.card X - 2 + 1))) = op a y
      rw [symmCardMeas_apply, symmCardMeas_apply, hc1, hc2, hv2, hv1, add_sub_cancel_right]
    have ht2 :
        op (f (e (finCongr hn2.symm (Fin.last ((Fintype.card X - 2) + 1)))))
            (μ (suffixSet e (finCongr hn2.symm (Fin.last ((Fintype.card X - 2) + 1))).1) -
              μ (suffixSet e
                ((finCongr hn2.symm (Fin.last ((Fintype.card X - 2) + 1))).1 + 1))) =
          op a z := by
      have hfa : f (e (finCongr hn2.symm (Fin.last ((Fintype.card X - 2) + 1)))) = a := by
        change (if (e.symm (e _)).1 < Fintype.card X - 2 then (0 : ℝ) else a) = a; simp
      have hc1 : (suffixSet e ((Fintype.card X - 2) + 1)).ncard = 1 := by
        rw [ncard_suffixSet e (by omega)]; omega
      have hzero : suffixSet e ((Fintype.card X - 2) + 1 + 1) = ∅ :=
        suffixSet_of_card_le e (by omega)
      rw [hfa]
      change op a (μ (suffixSet e ((Fintype.card X - 2) + 1)) -
        μ (suffixSet e ((Fintype.card X - 2) + 1 + 1))) = op a z
      rw [hzero, MonotoneMeasure.map_empty, sub_zero, symmCardMeas_apply, hc1, hv1]
    rw [ht1, ht2]
    rfl
  linarith

/-- On a finite discrete space with $|X| \ge 2$, for a nonnegative nondecreasing binary operation
$\circ : [0, \infty)^2 \to [0, \infty)$, the chain operator `csChainPlusOp` coincides with
`fCCirc` for all $f \in \mathbf{F}$ and all symmetric monotone measures $\mu, \widehat{\mu} \in
\mathbf{M}$ with $\widehat{\mu} \le \mu$ if and only if $z \mapsto a \circ z$ is subadditive on
$[0, \infty)$ for every $a \ge 0$. -/
theorem csChainPlusOp_eq_fCCirc_iff {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (hcard : 2 ≤ Fintype.card X) {op : ℝ → ℝ → ℝ}
    (hop_nonneg : ∀ ⦃x z : ℝ⦄, 0 ≤ x → 0 ≤ z → 0 ≤ op x z)
    (hop_mono : ∀ ⦃x₁ x₂ z₁ z₂ : ℝ⦄,
      0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ z₁ → z₁ ≤ z₂ → op x₁ z₁ ≤ op x₂ z₂) :
    have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    (∀ (f : NonnegBddMeasFun X) (μ μhat : MonotoneMeasure X),
        μ.IsSymmetric → μhat.IsSymmetric → μhat.LeOnMeas μ →
        csChainPlusOp op μ μhat f = fCCirc op μ μhat f) ↔
      ∀ ⦃a y z : ℝ⦄, 0 ≤ a → 0 ≤ y → 0 ≤ z → op a (y + z) ≤ op a y + op a z := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro hcoinc a y z ha hy hz
    let v : ℕ → ℝ := fun k ↦ if k = 0 then 0 else if k = 1 then z else y + z
    have hv_mono : Monotone v := fun j k hjk ↦ by
      dsimp only [v]; split_ifs <;> first | exact le_rfl | linarith | omega
    have hμ_symm := isSymmetric_symmCardMeas (X := X) v (by simp [v]) hv_mono
    exact subadd_of_tail_coinc hcard ha hy hz v (by simp [v]) (by simp [v]) (by simp [v]) hv_mono
      (hcoinc _ _ _ hμ_symm hμ_symm (MonotoneMeasure.leOnMeas_refl _))
  · intro hsubadd f μ μhat hμ hμhat hle
    exact csChainPlusOp_eq_fCCirc_on (E₁ := Set.Ici 0) (E₂ := Set.Ici 0) hμ hμhat hle
      (fun x ↦ f.nonneg x) (fun D _ ↦ (infFamily X).eval_nonneg D f)
      (fun _ _ hC hD hDC ↦ ⟨sub_nonneg.mpr ((hle hD).trans (μ.mono hD hC hDC)),
        sub_nonneg.mpr (μhat.mono hD hC hDC)⟩)
      (fun _ _ hx hz ↦ hop_nonneg hx hz)
      (fun _ _ _ _ hx₁ _ hx₁₂ hz₁ _ hz₁₂ ↦ hop_mono hx₁ hx₁₂ hz₁ hz₁₂)
      (fun _ _ _ ha hy hz _ ↦ hsubadd ha hy hz)

/-- Unit-capacity variant for $|X| \ge 3$: for a nondecreasing binary operation
$\circ : [0, 1]^2 \to [0, 1]$, the chain operator `csChainPlusOp` coincides with `fCCirc` for all
unit-bounded $f \in \mathbf{F}^1$ and all symmetric capacities $\mu, \widehat{\mu} \in
\mathbf{M}^1$ with $\widehat{\mu} \le \mu$ if and only if $z \mapsto a \circ z$ is subadditive on
$[0, 1]$ (for $y, z \ge 0$ with $y + z \le 1$) for every $a \in [0, 1]$. -/
theorem csChainPlusOp_eq_fCCirc_unitCapacity_iff {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (hcard : 3 ≤ Fintype.card X) {op : ℝ → ℝ → ℝ}
    (hop_mem : ∀ ⦃x z : ℝ⦄, x ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 → op x z ∈ Set.Icc 0 1)
    (hop_mono : ∀ ⦃x₁ x₂ z₁ z₂ : ℝ⦄,
      x₁ ∈ Set.Icc 0 1 → x₂ ∈ Set.Icc 0 1 → x₁ ≤ x₂ →
      z₁ ∈ Set.Icc 0 1 → z₂ ∈ Set.Icc 0 1 → z₁ ≤ z₂ → op x₁ z₁ ≤ op x₂ z₂) :
    have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    (∀ (f : NonnegBddMeasFun X) (μ μhat : MonotoneMeasure X),
        f.IsUnitBounded → μ.IsSymmetric → μhat.IsSymmetric →
        μ.IsCapacity → μhat.IsCapacity → μhat.LeOnMeas μ →
        csChainPlusOp op μ μhat f = fCCirc op μ μhat f) ↔
      ∀ ⦃a y z : ℝ⦄, a ∈ Set.Icc 0 1 → 0 ≤ y → 0 ≤ z → y + z ≤ 1 →
        op a (y + z) ≤ op a y + op a z := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro hcoinc a y z ha hy hz hyz
    let v : ℕ → ℝ := fun k ↦
      if k = 0 then 0 else if k = 1 then z else if k < Fintype.card X then y + z else 1
    have hv_mono : Monotone v := fun j k hjk ↦ by
      dsimp only [v]; split_ifs <;> first | exact le_rfl | linarith | omega
    have hv2 : v 2 = y + z := by
      have h2lt : 2 < Fintype.card X := by omega
      simp [v, h2lt]
    have hμ_symm := isSymmetric_symmCardMeas (X := X) v (by simp [v]) hv_mono
    have hμ_cap : (symmCardMeas (X := X) v (by simp [v]) hv_mono).IsCapacity := by
      rw [MonotoneMeasure.isCapacity_iff, symmCardMeas_apply, Set.ncard_univ,
        Nat.card_eq_fintype_card]
      dsimp only [v]
      have h0 : Fintype.card X ≠ 0 := by omega
      have h1 : Fintype.card X ≠ 1 := by omega
      simp [h0, h1]
    have hf_unit : (NonnegBddMeasFun.ofFinite
        (fun x ↦ if ((Fintype.equivFin X) x).1 < Fintype.card X - 2 then 0 else a)
        (fun x ↦ by split_ifs <;> linarith [ha.1])).IsUnitBounded := fun x ↦ by
      change (if ((Fintype.equivFin X) x).1 < Fintype.card X - 2 then (0 : ℝ) else a) ≤ 1
      split_ifs <;> linarith [ha.2]
    exact subadd_of_tail_coinc (by omega) ha.1 hy hz v (by simp [v]) (by simp [v]) hv2 hv_mono
      (hcoinc _ _ _ hf_unit hμ_symm hμ_symm hμ_cap hμ_cap (MonotoneMeasure.leOnMeas_refl _))
  · intro hsubadd f μ μhat hf hμ hμhat hμcap hμhatcap hle
    exact csChainPlusOp_eq_fCCirc_on (E₁ := Set.Icc 0 1) (E₂ := Set.Icc 0 1) hμ hμhat hle
      (fun x ↦ ⟨f.nonneg x, NonnegBddMeasFun.isUnitBounded_iff.mp hf x⟩)
      (fun D hD ↦ by
        obtain ⟨x₀, hx₀⟩ := (mem_nonemptyMeasurableSets_iff.mp hD).2
        refine ⟨(infFamily X).eval_nonneg D f, ?_⟩
        rw [infFamily_eval_of_mem hD]
        exact (csInf_le (f.bddBelow_image D) ⟨x₀, hx₀, rfl⟩).trans
          (NonnegBddMeasFun.isUnitBounded_iff.mp hf x₀))
      (fun C D hC hD hDC ↦
        ⟨⟨sub_nonneg.mpr ((hle hD).trans (μ.mono hD hC hDC)),
            by linarith [μ.le_one_of_isCapacity hμcap hC, μhat.nonneg hD]⟩,
          ⟨sub_nonneg.mpr (μhat.mono hD hC hDC),
            by linarith [μhat.le_one_of_isCapacity hμhatcap hC, μhat.nonneg hD]⟩⟩)
      (fun _ _ hx hz ↦ (hop_mem hx hz).1)
      (fun _ _ _ _ hx₁ hx₂ hx₁₂ hz₁ hz₂ hz₁₂ ↦ hop_mono hx₁ hx₂ hx₁₂ hz₁ hz₂ hz₁₂)
      (fun _ _ _ ha hy hz hyz ↦ hsubadd ha hy.1 hz.1 hyz.2)

/-- Two-point counterexample to the unit-capacity coincidence equivalence when $|X| = 2$:
$\mathrm{op}(a, z) = \mathbf{1}_{z \ge 1 / 3}$ is nondecreasing on $[0, 1]^2$, satisfies
`csChainPlusOp op μ μhat f = fCCirc op μ μhat f` for all unit-bounded `f` and all symmetric
capacities $\widehat{\mu} \le \mu$ on `Fin 2`, yet fails subadditivity at $y = z = 1 / 5$. -/
theorem ex_line604_fin_two_not_subadditive :
    let op : ℝ → ℝ → ℝ := fun _ z ↦ if z < 1 / 3 then 0 else 1
    (∀ ⦃x z : ℝ⦄, x ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 → op x z ∈ Set.Icc 0 1) ∧
    (∀ ⦃x₁ x₂ z₁ z₂ : ℝ⦄,
      x₁ ∈ Set.Icc 0 1 → x₂ ∈ Set.Icc 0 1 → x₁ ≤ x₂ →
      z₁ ∈ Set.Icc 0 1 → z₂ ∈ Set.Icc 0 1 → z₁ ≤ z₂ → op x₁ z₁ ≤ op x₂ z₂) ∧
    (∀ (f : NonnegBddMeasFun (Fin 2)) (μ μhat : MonotoneMeasure (Fin 2)),
        f.IsUnitBounded → μ.IsSymmetric → μhat.IsSymmetric →
        μ.IsCapacity → μhat.IsCapacity → μhat.LeOnMeas μ →
        csChainPlusOp op μ μhat f = fCCirc op μ μhat f) ∧
    op 1 (1 / 5) + op 1 (1 / 5) < op 1 (1 / 5 + 1 / 5) := by
  intro op
  refine ⟨fun _ _ _ _ ↦ by dsimp only [op]; split_ifs <;> norm_num,
    fun _ _ _ _ _ _ _ _ _ hz ↦ by dsimp only [op]; split_ifs <;> first | exact le_rfl | linarith,
    ?_, by dsimp only [op]; norm_num⟩
  intro f μ μhat _ hμ_symm hμhat_symm hμ_cap hμhat_cap hle
  let σ := sortingEquiv f
  have hσ : IsSortingEquiv f σ := isSortingEquiv_sortingEquiv f
  have hsuf1_eq : μ (suffixSet σ 1) = μ {(0 : Fin 2)} :=
    MonotoneMeasure.isSymmetric_iff.mp hμ_symm
      (by rw [ncard_suffixSet σ (by simp), card_fin_two, Set.ncard_singleton])
  have hsuf1_hat_eq : μhat (suffixSet σ 1) = μhat {(0 : Fin 2)} :=
    MonotoneMeasure.isSymmetric_iff.mp hμhat_symm
      (by rw [ncard_suffixSet σ (by simp), card_fin_two, Set.ncard_singleton])
  have hfC : fCCirc op μ μhat f = op 0 (1 - μhat {(0 : Fin 2)}) + op 0 (μ {(0 : Fin 2)}) := by
    let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr card_fin_two
    rw [fCCirc_def, fCCircPerm_def, ← Equiv.sum_comp e.symm, Fin.sum_univ_two]
    change op (f (σ (e.symm 0))) (μ (suffixSet σ 0) - μhat (suffixSet σ 1)) +
        op (f (σ (e.symm 1))) (μ (suffixSet σ 1) - μhat (suffixSet σ 2)) = _
    have hsuf2 : suffixSet σ 2 = ∅ := suffixSet_of_card_le σ (by simp)
    rw [suffixSet_zero, hsuf2, MonotoneMeasure.map_empty, sub_zero,
      MonotoneMeasure.isCapacity_iff.mp hμ_cap, hsuf1_eq, hsuf1_hat_eq]
  apply le_antisymm
  · rw [csChainPlusOp_def]
    refine choquetSugenoOp_le fun 𝒟 h𝒟 ↦ ?_
    rw [choquetSugenoTerm_relPlus_eq _ _ _ _ _ _ h𝒟, hfC]
    have hlen_le : chainLen h𝒟 ≤ 2 := by
      by_contra! hgt
      have hlt01 := Set.ncard_lt_ncard (chainSeq_strictAnti h𝒟
        (show (⟨0, by omega⟩ : Fin _) < ⟨1, by omega⟩ by change 0 < 1; omega)) (Set.toFinite _)
      have hlt12 := Set.ncard_lt_ncard (chainSeq_strictAnti h𝒟
        (show (⟨1, by omega⟩ : Fin _) < ⟨2, by omega⟩ by change 1 < 2; omega)) (Set.toFinite _)
      have hpos2 : 0 < (chainSeq h𝒟 ⟨2, by omega⟩).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr
          (mem_nonemptyMeasurableSets_iff.mp (chainSeq_mem_sigma0 h𝒟 ⟨2, by omega⟩)).2
      have hle2 : (chainSeq h𝒟 ⟨0, by omega⟩).ncard ≤ 2 := by
        simpa [Nat.card_eq_fintype_card, card_fin_two] using
          Set.ncard_le_card (chainSeq h𝒟 ⟨0, by omega⟩)
      omega
    have hlen_pos := chainLen_pos h𝒟
    have hcases : chainLen h𝒟 = 1 ∨ chainLen h𝒟 = 2 := by omega
    rcases hcases with hlen1 | hlen2
    · rw [← Equiv.sum_comp (finCongr hlen1.symm), Fin.sum_univ_one,
        chainNext_of_eq_last h𝒟 (by change 0 + 1 = chainLen h𝒟; omega),
        MonotoneMeasure.toSignedSetFun_apply, MonotoneMeasure.map_empty, sub_zero,
        posPart_of_nonneg (μ.nonneg MeasurableSet.of_discrete)]
      have hle_one : op ((infFamily (Fin 2)).eval (chainSeq h𝒟 (finCongr hlen1.symm 0)) f)
          (μ (chainSeq h𝒟 (finCongr hlen1.symm 0))) ≤ 1 := by
        dsimp only [op]; split_ifs <;> norm_num
      have hhat_le_μ : μhat {(0 : Fin 2)} ≤ μ {(0 : Fin 2)} := hle MeasurableSet.of_discrete
      have hge_one : 1 ≤ op 0 (1 - μhat {(0 : Fin 2)}) + op 0 (μ {(0 : Fin 2)}) := by
        dsimp only [op]; split_ifs <;> linarith
      linarith
    · rw [← Equiv.sum_comp (finCongr hlen2.symm), Fin.sum_univ_two]
      have h0lt : (finCongr hlen2.symm 0).1 + 1 < chainLen h𝒟 := by
        change 0 + 1 < chainLen h𝒟; omega
      have hnext0 :
          chainNext h𝒟 (finCongr hlen2.symm 0) = chainSeq h𝒟 (finCongr hlen2.symm 1) := by
        rw [chainNext_of_lt h𝒟 h0lt]; rfl
      have hnext1 : chainNext h𝒟 (finCongr hlen2.symm 1) = ∅ :=
        chainNext_of_eq_last h𝒟 (by change 1 + 1 = chainLen h𝒟; omega)
      have hlt_ncard := Set.ncard_lt_ncard (chainSeq_strictAnti h𝒟
        (show finCongr hlen2.symm 0 < finCongr hlen2.symm 1 by change 0 < 1; omega))
        (Set.toFinite _)
      have hpos1 : 0 < (chainSeq h𝒟 (finCongr hlen2.symm 1)).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr
          (mem_nonemptyMeasurableSets_iff.mp (chainSeq_mem_sigma0 h𝒟 (finCongr hlen2.symm 1))).2
      have hle2 : (chainSeq h𝒟 (finCongr hlen2.symm 0)).ncard ≤ 2 := by
        simpa [Nat.card_eq_fintype_card, card_fin_two] using
          Set.ncard_le_card (chainSeq h𝒟 (finCongr hlen2.symm 0))
      have hμ0 : μ (chainSeq h𝒟 (finCongr hlen2.symm 0)) = 1 := by
        rw [← MonotoneMeasure.isCapacity_iff.mp hμ_cap]
        exact MonotoneMeasure.isSymmetric_iff.mp hμ_symm
          (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_fin_two]; omega)
      have hμ1 : μ (chainSeq h𝒟 (finCongr hlen2.symm 1)) = μ {(0 : Fin 2)} :=
        MonotoneMeasure.isSymmetric_iff.mp hμ_symm (by rw [Set.ncard_singleton]; omega)
      have hμhat1 : μhat (chainSeq h𝒟 (finCongr hlen2.symm 1)) = μhat {(0 : Fin 2)} :=
        MonotoneMeasure.isSymmetric_iff.mp hμhat_symm (by rw [Set.ncard_singleton]; omega)
      have h1_nonneg : 0 ≤ 1 - μhat {(0 : Fin 2)} :=
        sub_nonneg.mpr (μhat.le_one_of_isCapacity hμhat_cap MeasurableSet.of_discrete)
      rw [hnext0, hnext1, MonotoneMeasure.toSignedSetFun_apply,
        MonotoneMeasure.toSignedSetFun_apply, MonotoneMeasure.map_empty, sub_zero,
        hμ0, hμ1, hμhat1, posPart_of_nonneg h1_nonneg,
        posPart_of_nonneg (μ.nonneg MeasurableSet.of_discrete)]
  · rw [csChainPlusOp_def, fCCirc_def, fCCircPerm_eq_infFamily op μ μhat hσ]
    let S : Fin (Fintype.card (Fin 2)) → Set (Fin 2) := fun i ↦ suffixSet σ i.1
    refine le_trans ?_ (choquetSugenoTerm_le_choquetSugenoOp_of_finite
      (mem_decompChain_range_of_strictAnti Fintype.card_pos
        (suffixSet_mem_sigma0 σ) (suffixSet_strictAnti σ)))
    rw [choquetSugenoTerm_relPlus_range_of_strictAnti _ _ _ _ _ _ Fintype.card_pos
      (suffixSet_mem_sigma0 σ) (suffixSet_strictAnti σ)]
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hnext : (if h : i.1 + 1 < Fintype.card (Fin 2) then S ⟨i.1 + 1, h⟩ else ∅) =
        suffixSet σ (i.1 + 1) := by
      by_cases hi : i.1 + 1 < Fintype.card (Fin 2)
      · rw [dite_eq_left_of_eq_true (eq_true hi)]
      · rw [dite_eq_right_of_eq_false (eq_false hi), suffixSet_of_card_le σ (by omega)]
    rw [hnext, MonotoneMeasure.toSignedSetFun_apply, posPart_of_nonneg (sub_nonneg.mpr
      ((hle MeasurableSet.of_discrete).trans (μ.mono MeasurableSet.of_discrete
        MeasurableSet.of_discrete (suffixSet_antitone σ (Nat.le_succ i.1)))))]

end ChainPlus

/-! ### $t$-level-set representations of $\mathfrak{C}_\circ^{\mu, \mu}$ -/

section LevelSet

/-- If $a \circ b = g(a) b$ on $[0, \infty)^2$, then $\mathfrak{C}_\circ^{\mu, \mu}(f)$ can be
expressed via $t$-level sets $\{f \ge f(\sigma(i))\}$ for any sorting bijection `σ` of `f` (in
particular when $g$ is nonnegative with $g(0) = 0$). -/
theorem fCCirc_diag_eq_sum_levelSet {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {op : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hop : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → op a b = g a * b)
    (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCCirc op μ μ f =
      ∑ i : Fin (Fintype.card X),
        op (f (σ i))
          (μ (f.levelSet (f (σ i))) -
            μ (if h : i.1 + 1 < Fintype.card X then f.levelSet (f (σ ⟨i.1 + 1, h⟩)) else ∅)) := by
  rw [fCCirc_def, fCCircPerm_diag_eq_of_mul_right hop μ (isSortingEquiv_sortingEquiv f) hσ,
    fCCircPerm_diag_abel hop μ f σ]
  let lvl : ℕ → Set X := fun k ↦
    if hk : k < Fintype.card X then f.levelSet (f (σ ⟨k, hk⟩)) else ∅
  have hR :
      (∑ i : Fin (Fintype.card X),
          op (f (σ i))
            (μ (f.levelSet (f (σ i))) -
              μ (if h : i.1 + 1 < Fintype.card X then f.levelSet (f (σ ⟨i.1 + 1, h⟩)) else ∅))) =
        ∑ i : Fin (Fintype.card X),
          (g (f (σ i)) - if h : 0 < i.1 then g (f (σ ⟨i.1 - 1, by omega⟩)) else 0) *
            μ (lvl i.1) := by
    have hmul :
        (∑ i : Fin (Fintype.card X),
            op (f (σ i))
              (μ (f.levelSet (f (σ i))) -
                μ (if h : i.1 + 1 < Fintype.card X then
                  f.levelSet (f (σ ⟨i.1 + 1, h⟩)) else ∅))) =
          ∑ i : Fin (Fintype.card X),
            g (f (σ i)) * (μ (lvl i.1) - μ (lvl (i.1 + 1))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hli : lvl i.1 = f.levelSet (f (σ i)) := by
        dsimp only [lvl]; rw [dite_eq_left_of_eq_true (eq_true i.2)]
      have hli1 : lvl (i.1 + 1) =
          if h : i.1 + 1 < Fintype.card X then f.levelSet (f (σ ⟨i.1 + 1, h⟩)) else ∅ := rfl
      rw [← hli, ← hli1]
      refine hop (f.nonneg _) (sub_nonneg.mpr
        (μ.mono MeasurableSet.of_discrete MeasurableSet.of_discrete ?_))
      by_cases hi1 : i.1 + 1 < Fintype.card X
      · rw [hli, hli1, dite_eq_left_of_eq_true (eq_true hi1)]
        exact fun x hx ↦ ((isSortingEquiv_iff.mp hσ)
          (show i ≤ ⟨i.1 + 1, hi1⟩ by change i.1 ≤ i.1 + 1; omega)).trans hx
      · rw [hli1, dite_eq_right_of_eq_false (eq_false hi1)]; exact Set.empty_subset _
    rw [hmul]
    exact abel_sum_diff (fun i ↦ g (f (σ i))) (fun k ↦ μ (lvl k)) (by simp [lvl])
  rw [hR]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hli : lvl i.1 = f.levelSet (f (σ i)) := by
    dsimp only [lvl]; rw [dite_eq_left_of_eq_true (eq_true i.2)]
  rw [hli]
  rcases Nat.eq_zero_or_pos i.1 with hi | hi
  · have hs : suffixSet σ i.1 = Set.univ := by rw [hi, suffixSet_zero]
    rw [levelSet_eq_univ_of_zero hσ i hi, hs]
  · rw [dite_eq_left_of_eq_true (eq_true hi)]
    have hle : f (σ ⟨i.1 - 1, by omega⟩) ≤ f (σ i) :=
      (isSortingEquiv_iff.mp hσ) (show (⟨i.1 - 1, by omega⟩ : Fin _) ≤ i by
        change i.1 - 1 ≤ i.1; omega)
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, sub_self, zero_mul, zero_mul]
    · rw [levelSet_eq_suffixSet_of_lt hσ i hi hlt]

/-- When `f` is injective, `fCCirc op μ μ f` equals its $t$-level-set sum for any binary
operation `op` and any sorting bijection `σ` of `f`. -/
theorem fCCirc_diag_eq_sum_levelSet_of_injective {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    (hf : Function.Injective f) {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCCirc op μ μ f =
      ∑ i : Fin (Fintype.card X),
        op (f (σ i))
          (μ (f.levelSet (f (σ i))) -
            μ (if h : i.1 + 1 < Fintype.card X then f.levelSet (f (σ ⟨i.1 + 1, h⟩)) else ∅)) := by
  rw [fCCirc_def, fCCircPerm_eq_of_injective op μ μ hf (isSortingEquiv_sortingEquiv f) hσ,
    fCCircPerm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [levelSet_eq_suffixSet_of_injective hf hσ i]
  by_cases hi1 : i.1 + 1 < Fintype.card X
  · rw [dite_eq_left_of_eq_true (eq_true hi1),
      levelSet_eq_suffixSet_of_injective hf hσ ⟨i.1 + 1, hi1⟩]
  · have hge : Fintype.card X ≤ i.1 + 1 := Nat.le_of_not_lt hi1
    rw [dite_eq_right_of_eq_false (eq_false hi1), suffixSet_of_card_le σ hge]

/-- When `f` is strictly increasing on a linearly ordered finite space, `fCCirc op μ μ f` equals
its $t$-level-set sum. -/
theorem fCCirc_diag_eq_sum_levelSet_of_strictMono {X : Type*} [Fintype X] [LinearOrder X]
    [MeasurableSpace X] (op : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    (hf : StrictMono f) {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCCirc op μ μ f =
      ∑ i : Fin (Fintype.card X),
        op (f (σ i))
          (μ (f.levelSet (f (σ i))) -
            μ (if h : i.1 + 1 < Fintype.card X then f.levelSet (f (σ ⟨i.1 + 1, h⟩)) else ∅)) :=
  fCCirc_diag_eq_sum_levelSet_of_injective op μ hf.injective hσ

/-- When `f` is strictly decreasing on a linearly ordered finite space, `fCCirc op μ μ f` equals
its $t$-level-set sum. -/
theorem fCCirc_diag_eq_sum_levelSet_of_strictAnti {X : Type*} [Fintype X] [LinearOrder X]
    [MeasurableSpace X] (op : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    (hf : StrictAnti f) {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    fCCirc op μ μ f =
      ∑ i : Fin (Fintype.card X),
        op (f (σ i))
          (μ (f.levelSet (f (σ i))) -
            μ (if h : i.1 + 1 < Fintype.card X then f.levelSet (f (σ ⟨i.1 + 1, h⟩)) else ∅)) :=
  fCCirc_diag_eq_sum_levelSet_of_injective op μ hf.injective hσ

/-- Constant function $f \equiv 1 / 2$ on `Fin 2` separating `fCCirc min` from its $t$-level-set
sum under the symmetric counting measure. -/
noncomputable def ex45Fun : NonnegBddMeasFun (Fin 2) :=
  NonnegBddMeasFun.const (1 / 2) (by norm_num)

/-- Evaluation of `ex45Fun`. -/
@[simp, grind =]
theorem ex45Fun_apply (x : Fin 2) : ex45Fun x = 1 / 2 := by
  rfl

/-- Under the symmetric counting measure on `Fin 2`, `fCCirc min` evaluates `ex45Fun` to `1`. -/
theorem ex45_fCCirc_eq :
    fCCirc min MonotoneMeasure.counting MonotoneMeasure.counting ex45Fun = 1 := by
  let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr card_fin_two
  let σ := sortingEquiv ex45Fun
  rw [fCCirc_def, fCCircPerm_def, ← Equiv.sum_comp e.symm, Fin.sum_univ_two]
  change min (ex45Fun (σ (e.symm 0)))
      ((MonotoneMeasure.counting (X := Fin 2)) (suffixSet σ 0) -
        (MonotoneMeasure.counting (X := Fin 2)) (suffixSet σ 1)) +
    min (ex45Fun (σ (e.symm 1)))
      ((MonotoneMeasure.counting (X := Fin 2)) (suffixSet σ 1) -
        (MonotoneMeasure.counting (X := Fin 2)) (suffixSet σ 2)) = 1
  have hc0 : (MonotoneMeasure.counting (X := Fin 2)) (suffixSet σ 0) = 2 := by
    rw [MonotoneMeasure.counting_apply, ncard_suffixSet σ (Nat.zero_le _), card_fin_two]; norm_num
  have hc1 : (MonotoneMeasure.counting (X := Fin 2)) (suffixSet σ 1) = 1 := by
    rw [MonotoneMeasure.counting_apply, ncard_suffixSet σ (by simp), card_fin_two]; norm_num
  have hc2 : (MonotoneMeasure.counting (X := Fin 2)) (suffixSet σ 2) = 0 := by
    rw [suffixSet_of_card_le σ (by simp), MonotoneMeasure.map_empty]
  rw [hc0, hc1, hc2]; simp only [ex45Fun_apply]; norm_num

/-- Under the symmetric counting measure on `Fin 2`, the $t$-level-set sum for `ex45Fun` with
$\circ = \wedge$ evaluates to `1 / 2`. -/
theorem ex45_levelSet_sum_eq (σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2) :
    (∑ i : Fin (Fintype.card (Fin 2)),
        min (ex45Fun (σ i))
          (MonotoneMeasure.counting (ex45Fun.levelSet (ex45Fun (σ i))) -
            MonotoneMeasure.counting
              (if h : i.1 + 1 < Fintype.card (Fin 2) then
                ex45Fun.levelSet (ex45Fun (σ ⟨i.1 + 1, h⟩)) else ∅))) = 1 / 2 := by
  let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr card_fin_two
  have hlvl : ex45Fun.levelSet (1 / 2) = Set.univ := by ext x; simp
  have hcnt : (MonotoneMeasure.counting (X := Fin 2)) Set.univ = 2 := by
    rw [MonotoneMeasure.counting_apply, Set.ncard_univ, Nat.card_eq_fintype_card, card_fin_two]
    norm_num
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]
  simp only [ex45Fun_apply, hlvl]
  have h0 : (e.symm 0).1 + 1 < Fintype.card (Fin 2) := by simp [e]
  have h1 : ¬ ((e.symm 1).1 + 1 < Fintype.card (Fin 2)) := by simp [e]
  rw [dite_eq_left_of_eq_true (eq_true h0), dite_eq_right_of_eq_false (eq_false h1),
    hcnt, MonotoneMeasure.map_empty]
  norm_num

/-- Even for a symmetric monotone measure, the $t$-level-set representation fails for
$\circ = \wedge$ on `Fin 2`. -/
theorem ex45_levelSet_ne (σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2) :
    (∑ i : Fin (Fintype.card (Fin 2)),
        min (ex45Fun (σ i))
          (MonotoneMeasure.counting (ex45Fun.levelSet (ex45Fun (σ i))) -
            MonotoneMeasure.counting
              (if h : i.1 + 1 < Fintype.card (Fin 2) then
                ex45Fun.levelSet (ex45Fun (σ ⟨i.1 + 1, h⟩)) else ∅))) <
      fCCirc min MonotoneMeasure.counting MonotoneMeasure.counting ex45Fun := by
  rw [ex45_levelSet_sum_eq σ, ex45_fCCirc_eq]; norm_num

end LevelSet

end Papers.arxiv_2102_00064
