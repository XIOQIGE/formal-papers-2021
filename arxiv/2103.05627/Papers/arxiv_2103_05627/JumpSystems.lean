module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Basarik, Jana Borzová, Lenka
   Halčinová, "Survival functions versus conditional aggregation-based survival functions
   on discrete space", arXiv:2103.05627v2, https://arxiv.org/abs/2103.05627v2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.MeasureTheory.Capacity.Nonadditive.Integrals
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Order-Statistic Jump Systems and Step-Function Survival Representations

This module formalizes the order-statistic jump system $\Psi_{\mathbf{x}}$ for nonnegative vectors
on `Fin n` with respect to a monotone set measure (`MeasureTheory.MonotoneMeasure`), establishing
its permutation invariance, coordinate attainment, interval partition of `ℝ≥0`, and step-function
survival representation from Section 3 of Basarik, Borzová, and Halčinová (`arXiv:2103.05627v2`)
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.05627».permOrdStat`, `Papers.«arxiv-2103.05627».permPsiSet`,
  `Papers.«arxiv-2103.05627».psiSet`: permutation-indexed and canonical strict jump systems with
  sorting invariance (`permPsiSet_eq_psiSet`, `permPsiSet_eq_of_monotone`).
- `Papers.«arxiv-2103.05627».exists_mem_psiSet_erase_zero_ordStat_eq`,
  `Papers.«arxiv-2103.05627».image_ordStat_psiSet_erase_zero`,
  `Papers.«arxiv-2103.05627».ordStat_min'_psiSet_eq_zero`,
  `Papers.«arxiv-2103.05627».ordInterval_nonempty_of_mem_psiSet`,
  `Papers.«arxiv-2103.05627».pairwiseDisjoint_psiSet_ordInterval`,
  `Papers.«arxiv-2103.05627».biUnion_psiSet_ordInterval`: coordinate attainment, zero-minimum
  property, and partition of `ℝ≥0` into nonempty intervals `[x_{(k)}, x_{(k+1)})`.
- `Papers.«arxiv-2103.05627».survivalFun_eq_of_mem_psiSet_of_mem_ordInterval`,
  `Papers.«arxiv-2103.05627».survivalFun_ordStat_of_mem_psiSet`,
  `Papers.«arxiv-2103.05627».survivalFun_eq_sum_psiSet`,
  `Papers.«arxiv-2103.05627».survivalFun_eq_sum_psiSet_perm`: step-function representation of
  `MonotoneMeasure.survivalFun` over `psiSet x`, plus the inline benchmark `psiSet_benchmark_vec`.

## Source correspondence

Compiled source `main_rev_clear.tex` (Section 3):
- `\label{pi}` and inline benchmark `x = (3, 2, 3, 1)`: `permOrdStat`, `permPsiSet`, `psiSet`,
  `psiSet_benchmark_vec`.
- `\label{vlastnostipi}`: `permPsiSet_eq_of_monotone`, `permPsiSet_eq_psiSet`,
  `exists_mem_psiSet_erase_zero_ordStat_eq`, `image_ordStat_psiSet_erase_zero`,
  `ordStat_min'_psiSet_eq_zero`, `ordInterval_nonempty_of_mem_psiSet`,
  `pairwiseDisjoint_psiSet_ordInterval`, `biUnion_psiSet_ordInterval`.
- `\label{LM=SLM_max}` part i) (`\label{PiLM_form}`):
  `survivalFun_eq_of_mem_psiSet_of_mem_ordInterval`, `survivalFun_ordStat_of_mem_psiSet`,
  `survivalFun_eq_sum_psiSet`, `survivalFun_eq_sum_psiSet_perm`.
-/

@[expose] public section

namespace Papers.arxiv_2103_05627

open PaperLib.MeasureTheory Set
open scoped NNReal ENNReal

/-! ### 1. Permutation-Indexed and Canonical Jump Systems $\Psi_{\mathbf{x}}$ -/

section PsiSet

variable {n : ℕ}

/-- Permutation-indexed (`1`-indexed) coordinate lookup of `x : Fin n → ℝ≥0` along
`σ : Equiv.Perm (Fin n)`, with boundary convention `permOrdStat x σ 0 = 0` and out-of-range
fallback `0` for `k > n`. -/
def permOrdStat (x : Fin n → ℝ≥0) (σ : Equiv.Perm (Fin n)) (k : ℕ) : ℝ≥0 :=
  if k = 0 then 0 else if h : k - 1 < n then x (σ ⟨k - 1, h⟩) else 0

lemma permOrdStat_def (x : Fin n → ℝ≥0) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    permOrdStat x σ k =
      if k = 0 then 0 else if h : k - 1 < n then x (σ ⟨k - 1, h⟩) else 0 := rfl

@[simp, grind =] lemma permOrdStat_zero (x : Fin n → ℝ≥0) (σ : Equiv.Perm (Fin n)) :
    permOrdStat x σ 0 = 0 := rfl

lemma permOrdStat_succ_of_lt (x : Fin n → ℝ≥0) (σ : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    permOrdStat x σ (k + 1) = x (σ ⟨k, hk⟩) := by simp [permOrdStat_def, hk]

@[simp] lemma permOrdStat_of_gt (x : Fin n → ℝ≥0) (σ : Equiv.Perm (Fin n)) {k : ℕ} (hk : n < k) :
    permOrdStat x σ k = 0 := by
  rw [permOrdStat_def]; split_ifs <;> first | rfl | omega

@[simp] lemma permOrdStat_sort (x : Fin n → ℝ≥0) (k : ℕ) :
    permOrdStat x (Tuple.sort x) k = ordStat x k := by rw [permOrdStat_def, ordStat_def]

/-- For any sorting permutation `σ` with `Monotone (x ∘ σ)`, `permOrdStat x σ` agrees everywhere
with the canonical order statistic `ordStat x`. -/
theorem permOrdStat_eq_ordStat {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (x ∘ σ)) (k : ℕ) : permOrdStat x σ k = ordStat x k := by
  rw [permOrdStat_def, ordStat_def]; split_ifs with hk0 hlt
  · rfl
  · exact apply_perm_eq_apply_sort hσ ⟨k - 1, hlt⟩
  · rfl

/-- Permutation-indexed jump system
`{i ∈ {0, ..., n - 1} | permOrdStat x σ i < permOrdStat x σ (i + 1)} ∪ {n}` associated with
`x : Fin n → ℝ≥0` and `σ : Equiv.Perm (Fin n)`. -/
noncomputable def permPsiSet (x : Fin n → ℝ≥0) (σ : Equiv.Perm (Fin n)) : Finset ℕ :=
  (Finset.range n).filter (fun i ↦ permOrdStat x σ i < permOrdStat x σ (i + 1)) ∪ {n}

lemma permPsiSet_def (x : Fin n → ℝ≥0) (σ : Equiv.Perm (Fin n)) :
    permPsiSet x σ =
      (Finset.range n).filter (fun i ↦ permOrdStat x σ i < permOrdStat x σ (i + 1)) ∪ {n} := rfl

lemma mem_permPsiSet_iff {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)} {k : ℕ} :
    k ∈ permPsiSet x σ ↔
      (k < n ∧ permOrdStat x σ k < permOrdStat x σ (k + 1)) ∨ k = n := by
  simp [permPsiSet_def, or_comm]

@[simp] lemma self_mem_permPsiSet (x : Fin n → ℝ≥0) (σ : Equiv.Perm (Fin n)) :
    n ∈ permPsiSet x σ := by simp [permPsiSet_def]

/-- Canonical order-statistic jump system $\Psi_{\mathbf{x}}$ of `x : Fin n → ℝ≥0`, defined via
the canonical stable sorting permutation `Tuple.sort x`. -/
noncomputable def psiSet (x : Fin n → ℝ≥0) : Finset ℕ := permPsiSet x (Tuple.sort x)

lemma psiSet_def (x : Fin n → ℝ≥0) : psiSet x = permPsiSet x (Tuple.sort x) := rfl

/-- Membership characterization of `psiSet` in terms of `ordStat`. -/
@[grind =] theorem mem_psiSet_iff {x : Fin n → ℝ≥0} {k : ℕ} :
    k ∈ psiSet x ↔ (k < n ∧ ordStat x k < ordStat x (k + 1)) ∨ k = n := by
  rw [psiSet_def, mem_permPsiSet_iff, permOrdStat_sort, permOrdStat_sort]

/-- Unified membership characterization of `psiSet` via `extOrdStat`: `k ∈ psiSet x` if and only if
`k ≤ n` and `extOrdStat x k < extOrdStat x (k + 1)`. -/
theorem mem_psiSet_iff_extOrdStat {x : Fin n → ℝ≥0} {k : ℕ} :
    k ∈ psiSet x ↔ k ≤ n ∧ extOrdStat x k < extOrdStat x (k + 1) := by
  rw [mem_psiSet_iff]
  refine ⟨?_, fun ⟨hkn, hlt⟩ ↦ ?_⟩
  · rintro (⟨hkn, hlt⟩ | rfl)
    · rw [extOrdStat_of_le x hkn.le, extOrdStat_of_le x hkn]
      exact ⟨hkn.le, ENNReal.coe_lt_coe.mpr hlt⟩
    · rw [extOrdStat_of_le x le_rfl, extOrdStat_succ_self]
      exact ⟨le_rfl, ENNReal.coe_lt_top⟩
  · rcases eq_or_lt_of_le hkn with rfl | hklt
    · exact Or.inr rfl
    · rw [extOrdStat_of_le x hkn, extOrdStat_of_le x hklt, ENNReal.coe_lt_coe] at hlt
      exact Or.inl ⟨hklt, hlt⟩

@[simp] theorem self_mem_psiSet (x : Fin n → ℝ≥0) : n ∈ psiSet x := by
  rw [psiSet_def]; exact self_mem_permPsiSet x (Tuple.sort x)

/-- `psiSet x` is always nonempty since `n ∈ psiSet x`. -/
theorem psiSet_nonempty (x : Fin n → ℝ≥0) : (psiSet x).Nonempty := ⟨n, self_mem_psiSet x⟩

lemma le_of_mem_psiSet {x : Fin n → ℝ≥0} {k : ℕ} (hk : k ∈ psiSet x) : k ≤ n :=
  (mem_psiSet_iff_extOrdStat.mp hk).1

lemma ordStat_lt_succ_of_mem_psiSet_of_lt {x : Fin n → ℝ≥0} {k : ℕ}
    (hk : k ∈ psiSet x) (hkn : k < n) : ordStat x k < ordStat x (k + 1) :=
  (mem_psiSet_iff.mp hk).elim And.right fun heq ↦ absurd (heq ▸ hkn) (lt_irrefl _)

lemma extOrdStat_lt_succ_of_mem_psiSet {x : Fin n → ℝ≥0} {k : ℕ} (hk : k ∈ psiSet x) :
    extOrdStat x k < extOrdStat x (k + 1) := (mem_psiSet_iff_extOrdStat.mp hk).2

/-- `ordStat x` is strictly increasing on `psiSet x`. -/
theorem strictMonoOn_ordStat_psiSet (x : Fin n → ℝ≥0) :
    StrictMonoOn (ordStat x) (psiSet x : Set ℕ) := by
  intro i hi j hj hij
  have hjn : j ≤ n := le_of_mem_psiSet hj
  exact (ordStat_lt_succ_of_mem_psiSet_of_lt hi (hij.trans_le hjn)).trans_le
    (ordStat_mono_on x hij hjn)

/-- `ordStat x` is injective on `psiSet x`. -/
theorem injOn_ordStat_psiSet (x : Fin n → ℝ≥0) : Set.InjOn (ordStat x) (psiSet x : Set ℕ) :=
  (strictMonoOn_ordStat_psiSet x).injOn

/-- At any jump index `k ∈ psiSet x`, `permUpperSet σ (k + 1)` coincides with the canonical upper
tail set `upperTailSet x (k + 1)` for every sorting permutation `σ` of `x`. -/
theorem permUpperSet_succ_eq_upperTailSet_of_mem_psiSet {x : Fin n → ℝ≥0}
    {σ : Equiv.Perm (Fin n)} {k : ℕ} (hσ : Monotone (x ∘ σ)) (hk : k ∈ psiSet x) :
    permUpperSet σ (k + 1) = upperTailSet x (k + 1) :=
  permUpperSet_succ_eq_upperTailSet hσ (le_of_mem_psiSet hk) (extOrdStat_lt_succ_of_mem_psiSet hk)

/-- At any jump index `k ∈ psiSet x`, `upperTailSet x (k + 1)` is the strict superlevel set
`{i : Fin n | ordStat x k < x i}`. -/
theorem upperTailSet_succ_eq_setOf_lt_of_mem_psiSet {x : Fin n → ℝ≥0} {k : ℕ} (hk : k ∈ psiSet x) :
    upperTailSet x (k + 1) = {i : Fin n | ordStat x k < x i} :=
  upperTailSet_def x (k + 1) ▸ permUpperSet_succ_eq_setOf_lt (Tuple.monotone_sort x)
    (le_of_mem_psiSet hk) (extOrdStat_lt_succ_of_mem_psiSet hk)

/-- At any jump index `k ∈ psiSet x`, `(upperTailSet x (k + 1))ᶜ` is the sublevel set
`{i : Fin n | x i ≤ ordStat x k}`. -/
theorem compl_upperTailSet_succ_eq_setOf_le_of_mem_psiSet {x : Fin n → ℝ≥0} {k : ℕ}
    (hk : k ∈ psiSet x) : (upperTailSet x (k + 1))ᶜ = {i : Fin n | x i ≤ ordStat x k} :=
  upperTailSet_def x (k + 1) ▸ compl_permUpperSet_succ_eq_setOf_le (Tuple.monotone_sort x)
    (le_of_mem_psiSet hk) (extOrdStat_lt_succ_of_mem_psiSet hk)

lemma setMax_le_ordStat_iff_subset_compl_upperTailSet_succ {x : Fin n → ℝ≥0}
    {E : Set (Fin n)} {k : ℕ} (hk : k ∈ psiSet x) :
    setMax E x ≤ ordStat x k ↔ E ⊆ (upperTailSet x (k + 1))ᶜ := by
  rw [compl_upperTailSet_succ_eq_setOf_le_of_mem_psiSet hk, setMax_le_iff]; rfl

lemma coe_setMax_lt_extOrdStat_succ_iff_subset_compl_upperTailSet_succ {x : Fin n → ℝ≥0}
    {E : Set (Fin n)} {k : ℕ} (hk : k ∈ psiSet x) :
    (setMax E x : ℝ≥0∞) < extOrdStat x (k + 1) ↔ E ⊆ (upperTailSet x (k + 1))ᶜ := by
  refine ⟨fun hlt i hiE ↦ ?_, fun hsub ↦ ?_⟩
  · by_contra hni
    have hi : k ≤ ((Tuple.sort x).symm i).val := by
      simpa [upperTailSet_succ_eq] using notMem_compl_iff.mp hni
    have hkn : k < n := hi.trans_lt ((Tuple.sort x).symm i).isLt
    rw [extOrdStat_of_le x hkn, ENNReal.coe_lt_coe] at hlt
    have hm_le : (⟨k, hkn⟩ : Fin n) ≤ (Tuple.sort x).symm i := hi
    exact not_le_of_gt hlt <| ((ordStat_succ_of_lt x hkn).trans_le <|
      (Tuple.monotone_sort x hm_le).trans_eq
        (congrArg x ((Tuple.sort x).apply_symm_apply i))).trans (le_setMax hiE)
  · exact (ENNReal.coe_le_coe.mpr
      ((setMax_le_ordStat_iff_subset_compl_upperTailSet_succ hk).mpr hsub)).trans_lt <|
      (extOrdStat_of_le x (le_of_mem_psiSet hk)).symm.trans_lt
        (extOrdStat_lt_succ_of_mem_psiSet hk)

@[simp] theorem psiSet_zero_vec : psiSet (0 : Fin n → ℝ≥0) = {n} := by ext k; simp [mem_psiSet_iff]

/-- Consecutive-element plateau identity on `psiSet x`: if `k ∈ psiSet x`, `r < k`, and no member
of `psiSet x` lies strictly between `r` and `k`, then `ordStat x (r + 1) = ordStat x k`. -/
theorem ordStat_succ_eq_of_forall_not_mem_psiSet {x : Fin n → ℝ≥0} {r k : ℕ}
    (hk : k ∈ psiSet x) (hrk : r < k) (hgap : ∀ m ∈ psiSet x, ¬ (r < m ∧ m < k)) :
    ordStat x (r + 1) = ordStat x k := by
  have hkn : k ≤ n := le_of_mem_psiSet hk
  have hstep : ∀ d : ℕ, r + 1 + d ≤ k → ordStat x (r + 1) = ordStat x (r + 1 + d) := by
    intro d
    induction d with
    | zero => exact fun _ ↦ rfl
    | succ d ih =>
      intro hd
      let m := r + 1 + d
      have hmn : m < n := by omega
      have hm_not : m ∉ psiSet x := fun hm ↦ hgap m hm ⟨by omega, by omega⟩
      have hnot_lt : ¬ (ordStat x m < ordStat x (m + 1)) := fun hlt ↦
        hm_not (mem_psiSet_iff.mpr (Or.inl ⟨hmn, hlt⟩))
      exact (ih (by omega)).trans
        (le_antisymm (ordStat_mono_on x (Nat.le_succ m) (by omega)) (not_lt.mp hnot_lt))
  have hdiff := hstep (k - (r + 1)) (by omega)
  rwa [show r + 1 + (k - (r + 1)) = k by omega] at hdiff

/-- Every non-minimal jump index `k ∈ psiSet x` has an immediate predecessor `r ∈ psiSet x` with
`r < k` and `ordStat x (r + 1) = ordStat x k`. -/
theorem exists_lt_mem_psiSet_ordStat_succ_eq {x : Fin n → ℝ≥0} {k : ℕ}
    (hk : k ∈ psiSet x) (hne : k ≠ (psiSet x).min' (psiSet_nonempty x)) :
    ∃ r ∈ psiSet x, r < k ∧ (∀ m ∈ psiSet x, ¬ (r < m ∧ m < k)) ∧
      ordStat x (r + 1) = ordStat x k := by
  let m₀ := (psiSet x).min' (psiSet_nonempty x)
  have hm₀_lt : m₀ < k := lt_of_le_of_ne (Finset.min'_le _ k hk) hne.symm
  let S := (psiSet x).filter (· < k)
  have hS : S.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.min'_mem _ _, hm₀_lt⟩⟩
  let r := S.max' hS
  rcases Finset.mem_filter.mp (Finset.max'_mem S hS) with ⟨hr_psi, hrk⟩
  have hgap : ∀ m ∈ psiSet x, ¬ (r < m ∧ m < k) := fun m hm ⟨hrm, hmk⟩ ↦
    not_le_of_gt hrm (Finset.le_max' S m (Finset.mem_filter.mpr ⟨hm, hmk⟩))
  exact ⟨r, hr_psi, hrk, hgap, ordStat_succ_eq_of_forall_not_mem_psiSet hk hrk hgap⟩

/-! ### 2. Structural Properties of $\Psi_{\mathbf{x}}$ and Step-Function Survival Formula -/

/-- Sorting-permutation invariance against the canonical jump system: any permutation `σ` sorting
`x` in nondecreasing order satisfies `permPsiSet x σ = psiSet x`. -/
theorem permPsiSet_eq_psiSet {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) :
    permPsiSet x σ = psiSet x := by
  ext k; simp only [mem_permPsiSet_iff, mem_psiSet_iff, permOrdStat_eq_ordStat hσ]

/-- Two sorting permutations `σ₁, σ₂` of `x` yield identical jump systems
`permPsiSet x σ₁ = permPsiSet x σ₂`. -/
theorem permPsiSet_eq_of_monotone {x : Fin n → ℝ≥0} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (hσ₁ : Monotone (x ∘ σ₁)) (hσ₂ : Monotone (x ∘ σ₂)) : permPsiSet x σ₁ = permPsiSet x σ₂ :=
  (permPsiSet_eq_psiSet hσ₁).trans (permPsiSet_eq_psiSet hσ₂).symm

/-- Every coordinate value `x i` (`i : Fin n`) is attained at some nonzero jump index
`k ∈ (psiSet x).erase 0` as `x i = ordStat x k`. -/
theorem exists_mem_psiSet_erase_zero_ordStat_eq (x : Fin n → ℝ≥0) (i : Fin n) :
    ∃ k ∈ (psiSet x).erase 0, x i = ordStat x k := by
  let j₀ : Fin n := (Tuple.sort x).symm i
  have hj₀_eq : ordStat x (j₀.val + 1) = x i := by
    rw [ordStat_succ_of_lt x j₀.isLt, Equiv.apply_symm_apply]
  let S : Finset ℕ := (Finset.Icc 1 n).filter (fun k ↦ ordStat x k = x i)
  have hj₀S : j₀.val + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt j₀.isLt⟩, hj₀_eq⟩
  set k := S.max' ⟨j₀.val + 1, hj₀S⟩
  rcases Finset.mem_filter.mp (Finset.max'_mem S ⟨j₀.val + 1, hj₀S⟩) with ⟨hk_icc, hk_eq⟩
  rcases Finset.mem_Icc.mp hk_icc with ⟨hk_pos, hkn⟩
  have hk_psi : k ∈ psiSet x := by
    rcases eq_or_lt_of_le hkn with hkeq | hklt
    · change k = n at hkeq; rw [hkeq]; exact self_mem_psiSet x
    · refine mem_psiSet_iff.mpr (Or.inl ⟨hklt, ?_⟩)
      refine lt_of_le_of_ne (ordStat_mono_on x (Nat.le_succ k) hklt) fun heq ↦ ?_
      have hk1S : k + 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hklt⟩, heq.symm.trans hk_eq⟩
      exact Nat.not_succ_le_self k (Finset.le_max' S (k + 1) hk1S)
  exact ⟨k, Finset.mem_erase.mpr ⟨by omega, hk_psi⟩, hk_eq.symm⟩

/-- The image of `(psiSet x).erase 0` under `ordStat x` equals `Set.range x`. -/
theorem image_ordStat_psiSet_erase_zero (x : Fin n → ℝ≥0) :
    ordStat x '' ((psiSet x).erase 0 : Set ℕ) = Set.range x := by
  ext y; simp only [mem_image, Finset.mem_coe, Finset.mem_erase, mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, ⟨hk0, hk_psi⟩, rfl⟩
    have hkn : k ≤ n := le_of_mem_psiSet hk_psi
    have hk_lt : k - 1 < n := by omega
    exact ⟨Tuple.sort x ⟨k - 1, hk_lt⟩, by
      rw [← ordStat_succ_of_lt x hk_lt, show k - 1 + 1 = k by omega]⟩
  · rintro ⟨i, rfl⟩
    rcases exists_mem_psiSet_erase_zero_ordStat_eq x i with ⟨k, hk, hxk⟩
    exact ⟨k, Finset.mem_erase.mp hk, hxk.symm⟩

/-- On any nonempty subset `E ⊆ Fin n`, `setMax E x` equals `ordStat x k` for some
`k ∈ (psiSet x).erase 0`. -/
theorem exists_mem_psiSet_erase_zero_setMax_eq (x : Fin n → ℝ≥0) {E : Set (Fin n)}
    (hE : E.Nonempty) : ∃ k ∈ (psiSet x).erase 0, setMax E x = ordStat x k := by
  rcases exists_mem_eq_setMax hE x with ⟨i, _, hmax⟩
  rcases exists_mem_psiSet_erase_zero_ordStat_eq x i with ⟨k, hk, hxk⟩
  exact ⟨k, hk, hmax.trans hxk⟩

/-- At the minimum element of `psiSet x`, `ordStat x` vanishes:
`ordStat x ((psiSet x).min' (psiSet_nonempty x)) = 0`. -/
theorem ordStat_min'_psiSet_eq_zero (x : Fin n → ℝ≥0) :
    ordStat x ((psiSet x).min' (psiSet_nonempty x)) = 0 := by
  set m := (psiSet x).min' (psiSet_nonempty x)
  have hmn : m ≤ n := le_of_mem_psiSet (Finset.min'_mem _ _)
  by_contra hne
  let S : Finset ℕ := (Finset.range (m + 1)).filter (fun j ↦ ordStat x j = 0)
  have h0S : 0 ∈ S := by simp [S]
  set r := S.max' ⟨0, h0S⟩
  rcases Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩) with ⟨hr_range, hr_zero⟩
  have hrm : r < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_range))
    fun heq ↦ hne (by rwa [← heq])
  have hr1_ne : ordStat x (r + 1) ≠ 0 := fun h0 ↦
    Nat.not_succ_le_self r <| Finset.le_max' S (r + 1) <|
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩
  exact not_le_of_gt hrm <| Finset.min'_le _ r <| mem_psiSet_iff.mpr <|
    Or.inl ⟨hrm.trans_le hmn, hr_zero.symm ▸ pos_iff_ne_zero.mpr hr1_ne⟩

lemma ordStat_eq_zero_iff_le_min'_psiSet {x : Fin n → ℝ≥0} {k : ℕ} (hk : k ≤ n) :
    ordStat x k = 0 ↔ k ≤ (psiSet x).min' (psiSet_nonempty x) := by
  let m := (psiSet x).min' (psiSet_nonempty x)
  have hm_psi : m ∈ psiSet x := Finset.min'_mem _ _
  refine ⟨fun hk0 ↦ ?_, fun hkm ↦ nonpos_iff_eq_zero.mp
    ((ordStat_mono_on x hkm (le_of_mem_psiSet hm_psi)).trans_eq (ordStat_min'_psiSet_eq_zero x))⟩
  by_contra hgt
  have hmk : m < k := not_le.mp hgt
  exact ((ordStat_min'_psiSet_eq_zero x).symm.trans_lt <|
    (ordStat_lt_succ_of_mem_psiSet_of_lt hm_psi (hmk.trans_le hk)).trans_le
      (ordStat_mono_on x hmk hk)).ne' hk0

/-- `0 ∈ psiSet x` if and only if every coordinate of `x` is strictly positive (`∀ i, 0 < x i`). -/
theorem zero_mem_psiSet_iff {x : Fin n → ℝ≥0} : 0 ∈ psiSet x ↔ ∀ i, 0 < x i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [IsEmpty.forall_iff]
  · rw [mem_psiSet_iff]
    simp only [hn, true_and, Nat.pos_iff_ne_zero.mp hn, eq_comm (a := (0 : ℕ)), or_false,
      ordStat_zero, zero_add]
    refine ⟨fun h1 i ↦ h1.trans_le ?_, fun hall ↦ (ordStat_succ_of_lt x hn).symm ▸ hall _⟩
    exact (ordStat_succ_of_lt x hn).trans_le <|
      (Tuple.monotone_sort x (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans_eq
        (congrArg x ((Tuple.sort x).apply_symm_apply i))

/-- `(psiSet x).min' (psiSet_nonempty x) = 0` if and only if `∀ i, 0 < x i`. -/
theorem min'_psiSet_eq_zero_iff {x : Fin n → ℝ≥0} :
    (psiSet x).min' (psiSet_nonempty x) = 0 ↔ ∀ i, 0 < x i := by
  rw [← zero_mem_psiSet_iff]
  exact ⟨fun h ↦ h ▸ Finset.min'_mem _ _, fun h0 ↦ Nat.eq_zero_of_le_zero (Finset.min'_le _ 0 h0)⟩

/-- The image of `psiSet x` under `ordStat x` equals `insert 0 (Set.range x)`. -/
theorem image_ordStat_psiSet (x : Fin n → ℝ≥0) :
    ordStat x '' (psiSet x : Set ℕ) = insert 0 (Set.range x) := by
  rw [← image_ordStat_psiSet_erase_zero x]; ext y
  simp only [mem_image, Finset.mem_coe, Finset.mem_erase, mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk_psi, rfl⟩
    exact (eq_or_ne k 0).elim (fun hk0 ↦ Or.inl (hk0 ▸ ordStat_zero x))
      fun hk0 ↦ Or.inr ⟨k, ⟨hk0, hk_psi⟩, rfl⟩
  · rintro (rfl | ⟨k, ⟨_, hk_psi⟩, rfl⟩)
    · exact ⟨_, Finset.min'_mem _ _, ordStat_min'_psiSet_eq_zero x⟩
    · exact ⟨k, hk_psi, rfl⟩

/-- For any subset `E : Set (Fin n)`, `setMax E x` equals `ordStat x k` for some `k ∈ psiSet x`. -/
theorem exists_mem_psiSet_setMax_eq (x : Fin n → ℝ≥0) (E : Set (Fin n)) :
    ∃ k ∈ psiSet x, setMax E x = ordStat x k := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨_, Finset.min'_mem _ _, (setMax_empty x).trans (ordStat_min'_psiSet_eq_zero x).symm⟩
  · rcases exists_mem_psiSet_erase_zero_setMax_eq x hE with ⟨k, hk, hmax⟩
    exact ⟨k, Finset.mem_of_mem_erase hk, hmax⟩

lemma ordStat_mem_ordInterval_of_mem_psiSet {x : Fin n → ℝ≥0} {k : ℕ} (hk : k ∈ psiSet x) :
    ordStat x k ∈ ordInterval x k := by
  rw [mem_ordInterval_iff, ← extOrdStat_of_le x (le_of_mem_psiSet hk)]
  exact ⟨le_rfl, extOrdStat_lt_succ_of_mem_psiSet hk⟩

/-- Every order-statistic interval `ordInterval x k` indexed by `k ∈ psiSet x` is nonempty. -/
theorem ordInterval_nonempty_of_mem_psiSet {x : Fin n → ℝ≥0} {k : ℕ} (hk : k ∈ psiSet x) :
    (ordInterval x k).Nonempty := ⟨ordStat x k, ordStat_mem_ordInterval_of_mem_psiSet hk⟩

lemma ordInterval_eq_empty_of_notMem_psiSet {x : Fin n → ℝ≥0} {k : ℕ} (hk : k ∉ psiSet x) :
    ordInterval x k = ∅ := by
  rcases le_or_gt k n with hkn | hgt
  · rw [Set.not_nonempty_iff_eq_empty.symm, ordInterval_nonempty_iff x hkn]
    exact fun hlt ↦ hk (mem_psiSet_iff_extOrdStat.mpr ⟨hkn, hlt⟩)
  · exact ordInterval_of_gt x hgt

lemma ordInterval_nonempty_iff_mem_psiSet {x : Fin n → ℝ≥0} {k : ℕ} :
    (ordInterval x k).Nonempty ↔ k ∈ psiSet x :=
  ⟨fun hne ↦ by by_contra hk; exact hne.ne_empty (ordInterval_eq_empty_of_notMem_psiSet hk),
    ordInterval_nonempty_of_mem_psiSet⟩

/-- The intervals `ordInterval x k` (`k ∈ psiSet x`) are pairwise disjoint. -/
theorem pairwiseDisjoint_psiSet_ordInterval (x : Fin n → ℝ≥0) :
    (psiSet x : Set ℕ).PairwiseDisjoint (ordInterval x) :=
  (pairwise_disjoint_ordInterval x).set_pairwise (psiSet x : Set ℕ)

/-- The intervals `ordInterval x k` (`k ∈ psiSet x`) cover `ℝ≥0`. -/
theorem biUnion_psiSet_ordInterval (x : Fin n → ℝ≥0) :
    (⋃ k ∈ psiSet x, ordInterval x k) = Set.univ := by
  refine eq_univ_of_forall fun t ↦ ?_
  rcases mem_iUnion₂.mp (biUnion_ordInterval_range x ▸ mem_univ t) with ⟨k, _, htk⟩
  exact mem_iUnion₂.mpr ⟨k, ordInterval_nonempty_iff_mem_psiSet.mp ⟨t, htk⟩, htk⟩

/-- On `ordInterval x k` for `k ∈ psiSet x`, `μ.survivalFun x t` equals the constant value
`μ (upperTailSet x (k + 1))`. -/
theorem survivalFun_eq_of_mem_psiSet_of_mem_ordInterval (μ : MonotoneMeasure (Fin n))
    {x : Fin n → ℝ≥0} {k : ℕ} {t : ℝ≥0} (hk : k ∈ psiSet x) (ht : t ∈ ordInterval x k) :
    μ.survivalFun x t = μ (upperTailSet x (k + 1)) :=
  upperTailSet_def x (k + 1) ▸
    μ.survivalFun_eq_of_mem_ordInterval (Tuple.monotone_sort x) (le_of_mem_psiSet hk) ht

/-- At any jump point `k ∈ psiSet x`,
`μ.survivalFun x (ordStat x k) = μ (upperTailSet x (k + 1))`. -/
theorem survivalFun_ordStat_of_mem_psiSet (μ : MonotoneMeasure (Fin n))
    {x : Fin n → ℝ≥0} {k : ℕ} (hk : k ∈ psiSet x) :
    μ.survivalFun x (ordStat x k) = μ (upperTailSet x (k + 1)) :=
  survivalFun_eq_of_mem_psiSet_of_mem_ordInterval μ hk (ordStat_mem_ordInterval_of_mem_psiSet hk)

/-- Step-function representation of `μ.survivalFun x` over the jump system `psiSet x`. -/
theorem survivalFun_eq_sum_psiSet (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) (t : ℝ≥0) :
    μ.survivalFun x t =
      ∑ k ∈ psiSet x, μ (upperTailSet x (k + 1)) * (ordInterval x k).indicator 1 t := by
  rw [μ.survivalFun_eq_sum_range_succ_upperTailSet x t]; symm
  refine Finset.sum_subset
    (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_mem_psiSet hk))) fun k _ hk_not ↦ ?_
  rw [ordInterval_eq_empty_of_notMem_psiSet hk_not, indicator_empty, mul_zero]

/-- Permutation-indexed step-function representation of `μ.survivalFun x` over `psiSet x` along any
sorting permutation `σ` of `x`. -/
theorem survivalFun_eq_sum_psiSet_perm (μ : MonotoneMeasure (Fin n)) {x : Fin n → ℝ≥0}
    {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) (t : ℝ≥0) :
    μ.survivalFun x t =
      ∑ k ∈ psiSet x, μ (permUpperSet σ (k + 1)) * (ordInterval x k).indicator 1 t := by
  rw [survivalFun_eq_sum_psiSet μ x t]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hσ hk]

end PsiSet

/-! ### 3. Concrete Jump-System Benchmark on `Fin 4` -/

section Benchmark

private def benchmarkPerm3231 : Equiv.Perm (Fin 4) where
  toFun := ![3, 1, 0, 2]
  invFun := ![2, 1, 3, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Benchmark verification that `psiSet ![3, 2, 3, 1] = {0, 1, 2, 4}` on `Fin 4`. -/
theorem psiSet_benchmark_vec :
    psiSet (![3, 2, 3, 1] : Fin 4 → ℝ≥0) = ({0, 1, 2, 4} : Finset ℕ) := by
  let x : Fin 4 → ℝ≥0 := ![3, 2, 3, 1]
  have hmono : Monotone (x ∘ benchmarkPerm3231) :=
    Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [x, benchmarkPerm3231]
  rw [← permPsiSet_eq_psiSet hmono]; ext k
  simp only [mem_permPsiSet_iff, Finset.mem_insert, Finset.mem_singleton]
  rcases k with _ | _ | _ | _ | _ | k
  · simp [x, benchmarkPerm3231, permOrdStat_def]
  · simp [x, benchmarkPerm3231, permOrdStat_def]
  · norm_num [x, benchmarkPerm3231, permOrdStat_def]
  · simp [x, benchmarkPerm3231, permOrdStat_def]
  · simp
  · omega

end Benchmark

end Papers.arxiv_2103_05627
