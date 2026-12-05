module

/- Source paper attribution (adapted work):
   Adapted from: Rasoul Abazari, "Statistical convergence in g-metric spaces",
   arXiv:2103.05527 (2021-02-26), https://arxiv.org/abs/2103.05527.
   Copyright (c) 2021 Rasoul Abazari, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.Basic
public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.Completeness
public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.ModulusDensity
public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.Pushforward
public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.TupleDensity
public import Papers.arxiv_2103_05527.Preliminaries

import Mathlib.Data.Nat.Nth
import Mathlib.Tactic

/-!
# Section 2 Main Results for Statistical Convergence in $g$-Metric Spaces

Formalization of Section 2 of Rasoul Abazari, *Statistical convergence in $g$-metric spaces*
(`arXiv:2103.05527v1`, `main.tex`), built on
`PaperLib.Analysis.StatisticalConvergence` and `Papers.arxiv_2103_05527.Preliminaries`:

1. **Preliminary recalls & definitions**: density and classical statistical predicates
   (`HasAsymptoticDensity`, `IsClassicalStatisticallyConvergentTo`,
   `IsClassicalStatisticallyCauchy`, `HasTupleDensity`, `HasIncreasingDensity`) and $g$-metric
   statistical predicates (`IsStatisticallyConvergentTo`, `IsStatisticallyCauchy`,
   `IsStatisticallyDenseSet`, `IsStatisticallyDenseSubseq`, `IsStatisticallyComplete`).
2. **Normalization & metric reductions**: equivalence of full-box (`HasTupleDensity`) and
   strictly-increasing (`HasIncreasingDensity`) tuple density, $1$-dimensional asymptotic density
   equivalence, and reduction to classical statistical convergence/Cauchyness on `toMetricSpace`.
3. **Main theorems, example & corollaries**: ordinary convergence implies statistical
   convergence, the real-line order-$2$ square-spike separation example, uniqueness of statistical
   limits, the four-way Fast–Fridy `List.TFAE` equivalence (`statisticallyConvergent_tfae`,
   `statisticallyConvergent_tfae_tuple`), existence of an ordinarily convergent subsequence,
   statistical Cauchyness of statistically convergent sequences, and completeness of statistically
   complete $g$-metric spaces.

## Main declarations

- `Papers.arxiv_2103_05527.HasAsymptoticDensity`, `HasTupleDensity`, `HasIncreasingDensity`,
  `IsClassicalStatisticallyConvergentTo`, `IsClassicalStatisticallyCauchy`
- `Papers.arxiv_2103_05527.IsStatisticallyConvergentTo`, `isStatisticallyConvergentTo_def`,
  `isStatisticallyConvergentTo_iff`, `isStatisticallyConvergentTo_const`
- `Papers.arxiv_2103_05527.IsStatisticallyCauchy`, `isStatisticallyCauchy_def`,
  `isStatisticallyCauchy_iff`, `isStatisticallyCauchy_iff_pos`
- `Papers.arxiv_2103_05527.IsStatisticallyDenseSet`, `isStatisticallyDenseSet_def`,
  `isStatisticallyDenseSet_iff`, `isStatisticallyDenseSet_univ`,
  `isStatisticallyDenseSet_iff_hasAsymptoticDensity`, `IsStatisticallyDenseSubseq`,
  `isStatisticallyDenseSubseq_def`, `isStatisticallyDenseSubseq_iff`
- `Papers.arxiv_2103_05527.IsStatisticallyComplete`, `isStatisticallyComplete_def`,
  `isStatisticallyComplete_iff`
- `Papers.arxiv_2103_05527.isStatisticallyConvergentTo_iff_increasing`,
  `isStatisticallyCauchy_iff_increasing`, `isStatisticallyDenseSet_iff_increasing`,
  `isStatisticallyConvergentTo_iff_asymptoticDensity`,
  `isStatisticallyConvergentTo_iff_toMetricSpace`, `isStatisticallyCauchy_iff_toMetricSpace`
- `Papers.arxiv_2103_05527.isStatisticallyConvergentTo_of_convergesTo`,
  `exists_isStatisticallyConvergentTo_of_exists_convergesTo`, `ex2_1_isStatisticallyConvergentTo`,
  `ex2_1_not_convergesTo`, `isStatisticallyConvergentTo_unique`
- `Papers.arxiv_2103_05527.exists_convergent_eq_tupleDensity_one_iff`,
  `statisticallyConvergent_tfae`, `statisticallyConvergent_tfae_tuple`,
  `exists_convergent_subseq_of_isStatisticallyConvergentTo`,
  `isStatisticallyCauchy_of_isStatisticallyConvergentTo`, `isComplete_of_isStatisticallyComplete`

## Source correspondence (`arXiv:2103.05527v1`, `main.tex`)

- Definitions 2.1–2.3 (lines 134–164): `HasAsymptoticDensity`,
  `IsClassicalStatisticallyConvergentTo`, `IsClassicalStatisticallyCauchy`, `HasTupleDensity`,
  `HasIncreasingDensity`.
- Definition 2.4 (lines 166–182): `IsStatisticallyConvergentTo`, `IsStatisticallyCauchy`.
- Theorem 2.1 (lines 184–202): `isStatisticallyConvergentTo_of_convergesTo`,
  `exists_isStatisticallyConvergentTo_of_exists_convergesTo`.
- Example 2.1 (lines 204–220): `ex2_1_isStatisticallyConvergentTo`, `ex2_1_not_convergesTo`.
- Theorem 2.2 (lines 222–244): `isStatisticallyConvergentTo_unique`.
- Definitions 2.5–2.6 (lines 245–257): `IsStatisticallyDenseSet`, `IsStatisticallyDenseSubseq`.
- Theorem 2.3 (lines 261–330): `statisticallyConvergent_tfae`, `statisticallyConvergent_tfae_tuple`,
  `exists_convergent_eq_tupleDensity_one_iff`.
- Corollary 2.1 (lines 332–334): `exists_convergent_subseq_of_isStatisticallyConvergentTo`.
- Theorem 2.4 (lines 336–359): `isStatisticallyCauchy_of_isStatisticallyConvergentTo`.
- Definition 2.7 & Corollary 2.2 (lines 360–380): `IsStatisticallyComplete`,
  `isComplete_of_isStatisticallyComplete`.

## Formalization Notes

- Definition 2.3 (lines 157–163) writes $A \in \mathbb{N}^l$ for $A \subseteq \mathbb{N}^l$, and
  Definitions 2.3–2.5 (lines 161, 172, 180, 250) normalize full-box counts over $\{1,\dots,n\}^l$
  by $l! / n^l$ instead of $1 / n^l$, whereas Theorems 2.1 and 2.3 count strictly increasing
  $l$-tuples; `HasTupleDensity` and `HasIncreasingDensity` are proved equivalent for all
  permutation-invariant predicates (`isStatisticallyConvergentTo_iff_increasing`,
  `isStatisticallyCauchy_iff_increasing`, `isStatisticallyDenseSet_iff_increasing`).
- Theorem 2.3's proof (line 291) has a piecewise copy-paste typo for $y_m$ on $(n_k, n_{k+1}]$ and
  (lines 298–309) bounds $l$-tuple rather than $1$-dimensional disagreement; both the
  $1$-dimensional (`statisticallyConvergent_tfae`) and $l$-tuple
  (`statisticallyConvergent_tfae_tuple`, `exists_convergent_eq_tupleDensity_one_iff`) equivalences
  are formalized.
- Theorem 2.4's proof (line 340) writes "statistical $g$-Cauchy" for "statistically convergent", and
  Corollary 2.2's proof (lines 369–371) prints $\frac{\epsilon}{2l(l+1))}$ and $x_{i_{n_1}}$ for
  $x_{n_{i_1}}$.
-/

public section

namespace Papers.arxiv_2103_05527

open PaperLib
open Filter Set GMetric ProbabilityTheory
open scoped Topology

/-! ### Section 2 Preliminary Density and Classical Statistical Convergence Recalls -/

section PreliminaryRecalls

/-- One-dimensional asymptotic (natural) density predicate on subsets of `ℕ`. -/
public abbrev HasAsymptoticDensity := ProbabilityTheory.HasAsymptoticDensity

/-- Classical one-dimensional statistical convergence predicate in pseudometric spaces. -/
public abbrev IsClassicalStatisticallyConvergentTo := @Filter.IsStatisticallyConvergentTo

/-- Classical one-dimensional statistical Cauchy predicate in pseudometric spaces. -/
public abbrev IsClassicalStatisticallyCauchy := @Filter.IsStatisticallyCauchy

/-- Full-box $l$-dimensional tuple density predicate on subsets of `Fin l → ℕ`. -/
public abbrev HasTupleDensity := ProbabilityTheory.HasTupleDensity

/-- Strictly increasing $l$-tuple density predicate on subsets of `Fin l → ℕ`. -/
public abbrev HasIncreasingDensity := ProbabilityTheory.HasIncreasingDensity

end PreliminaryRecalls

/-! ### Section 2 Definitions -/

section Definitions

/-- A sequence `xseq : ℕ → X` *statistically converges* to `x ∈ X` with respect to
`g : (Fin (l + 1) → X) → ℝ` if for every `ε > 0`, the set of index `l`-tuples
`{v : Fin l → ℕ | g (consVec x (xseq ∘ v)) < ε}` has `l`-dimensional tuple density `1`. -/
@[expose] def IsStatisticallyConvergentTo {X : Type*} {l : ℕ} (g : (Fin (l + 1) → X) → ℝ)
    (xseq : ℕ → X) (x : X) : Prop :=
  ∀ ε > 0, ProbabilityTheory.HasTupleDensity l {v : Fin l → ℕ | g (consVec x (xseq ∘ v)) < ε} 1

/-- Definitional unfolding of `Papers.arxiv_2103_05527.IsStatisticallyConvergentTo`. -/
lemma isStatisticallyConvergentTo_def {X : Type*} {l : ℕ} (g : (Fin (l + 1) → X) → ℝ)
    (xseq : ℕ → X) (x : X) :
    IsStatisticallyConvergentTo g xseq x =
      (∀ ε > 0,
        ProbabilityTheory.HasTupleDensity l {v : Fin l → ℕ | g (consVec x (xseq ∘ v)) < ε} 1) :=
  rfl

/-- Characterization of `Papers.arxiv_2103_05527.IsStatisticallyConvergentTo`. -/
lemma isStatisticallyConvergentTo_iff {X : Type*} {l : ℕ} {g : (Fin (l + 1) → X) → ℝ}
    {xseq : ℕ → X} {x : X} :
    IsStatisticallyConvergentTo g xseq x ↔
      ∀ ε > 0,
        ProbabilityTheory.HasTupleDensity l {v : Fin l → ℕ | g (consVec x (xseq ∘ v)) < ε} 1 :=
  Iff.rfl

/-- A sequence `xseq : ℕ → X` is *statistically $g$-Cauchy* with respect to
`g : (Fin (l + 1) → X) → ℝ` if for every `ε > 0` there exists `i₀ : ℕ` such that
`{v : Fin l → ℕ | g (consVec (xseq i₀) (xseq ∘ v)) < ε}` has `l`-dimensional tuple density `1`. -/
@[expose] def IsStatisticallyCauchy {X : Type*} {l : ℕ} (g : (Fin (l + 1) → X) → ℝ)
    (xseq : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ i₀ : ℕ,
    ProbabilityTheory.HasTupleDensity l {v : Fin l → ℕ | g (consVec (xseq i₀) (xseq ∘ v)) < ε} 1

/-- Definitional unfolding of `Papers.arxiv_2103_05527.IsStatisticallyCauchy`. -/
lemma isStatisticallyCauchy_def {X : Type*} {l : ℕ} (g : (Fin (l + 1) → X) → ℝ)
    (xseq : ℕ → X) :
    IsStatisticallyCauchy g xseq =
      (∀ ε > 0, ∃ i₀ : ℕ,
        ProbabilityTheory.HasTupleDensity l
          {v : Fin l → ℕ | g (consVec (xseq i₀) (xseq ∘ v)) < ε} 1) :=
  rfl

/-- Characterization of `Papers.arxiv_2103_05527.IsStatisticallyCauchy`. -/
lemma isStatisticallyCauchy_iff {X : Type*} {l : ℕ} {g : (Fin (l + 1) → X) → ℝ}
    {xseq : ℕ → X} :
    IsStatisticallyCauchy g xseq ↔
      ∀ ε > 0, ∃ i₀ : ℕ,
        ProbabilityTheory.HasTupleDensity l
          {v : Fin l → ℕ | g (consVec (xseq i₀) (xseq ∘ v)) < ε} 1 :=
  Iff.rfl

/-- A subset `A : Set ℕ` is *statistically dense* of order `l` if the Cartesian power
`Set.pi Set.univ fun _ : Fin l ↦ A` has `l`-dimensional tuple density `1`. -/
@[expose] def IsStatisticallyDenseSet (l : ℕ) (A : Set ℕ) : Prop :=
  ProbabilityTheory.HasTupleDensity l (Set.pi Set.univ fun _ : Fin l ↦ A) 1

/-- Definitional unfolding of `Papers.arxiv_2103_05527.IsStatisticallyDenseSet`. -/
lemma isStatisticallyDenseSet_def (l : ℕ) (A : Set ℕ) :
    IsStatisticallyDenseSet l A =
      ProbabilityTheory.HasTupleDensity l (Set.pi Set.univ fun _ : Fin l ↦ A) 1 :=
  rfl

/-- Characterization of `Papers.arxiv_2103_05527.IsStatisticallyDenseSet`. -/
lemma isStatisticallyDenseSet_iff {l : ℕ} {A : Set ℕ} :
    IsStatisticallyDenseSet l A ↔
      ProbabilityTheory.HasTupleDensity l (Set.pi Set.univ fun _ : Fin l ↦ A) 1 :=
  Iff.rfl

/-- The full set `Set.univ : Set ℕ` is statistically dense of every order `l`. -/
@[simp]
theorem isStatisticallyDenseSet_univ (l : ℕ) : IsStatisticallyDenseSet l Set.univ := by
  rw [isStatisticallyDenseSet_iff]
  have huniv : (Set.pi Set.univ fun _ : Fin l ↦ (Set.univ : Set ℕ)) = Set.univ := by
    ext v
    simp
  rw [huniv]
  exact ProbabilityTheory.hasTupleDensity_univ l

/-- A subsequence indexed by `φ : ℕ → ℕ` is *statistically dense* of order `l` if `φ` is strictly
monotone and `Set.range φ` is statistically dense of order `l`. -/
@[expose] def IsStatisticallyDenseSubseq (l : ℕ) (φ : ℕ → ℕ) : Prop :=
  StrictMono φ ∧ IsStatisticallyDenseSet l (Set.range φ)

/-- Definitional unfolding of `Papers.arxiv_2103_05527.IsStatisticallyDenseSubseq`. -/
lemma isStatisticallyDenseSubseq_def (l : ℕ) (φ : ℕ → ℕ) :
    IsStatisticallyDenseSubseq l φ = (StrictMono φ ∧ IsStatisticallyDenseSet l (Set.range φ)) :=
  rfl

/-- Characterization of `Papers.arxiv_2103_05527.IsStatisticallyDenseSubseq`. -/
lemma isStatisticallyDenseSubseq_iff {l : ℕ} {φ : ℕ → ℕ} :
    IsStatisticallyDenseSubseq l φ ↔ StrictMono φ ∧ IsStatisticallyDenseSet l (Set.range φ) :=
  Iff.rfl

/-- A space `(X, g)` is *statistically complete* if every statistically $g$-Cauchy sequence in `X`
statistically converges to some limit in `X`. -/
@[expose] def IsStatisticallyComplete {X : Type*} {l : ℕ} (g : (Fin (l + 1) → X) → ℝ) : Prop :=
  ∀ xseq : ℕ → X, IsStatisticallyCauchy g xseq → ∃ x : X, IsStatisticallyConvergentTo g xseq x

/-- Definitional unfolding of `Papers.arxiv_2103_05527.IsStatisticallyComplete`. -/
lemma isStatisticallyComplete_def {X : Type*} {l : ℕ} (g : (Fin (l + 1) → X) → ℝ) :
    IsStatisticallyComplete g =
      (∀ xseq : ℕ → X, IsStatisticallyCauchy g xseq →
        ∃ x : X, IsStatisticallyConvergentTo g xseq x) :=
  rfl

/-- Characterization of `Papers.arxiv_2103_05527.IsStatisticallyComplete`. -/
lemma isStatisticallyComplete_iff {X : Type*} {l : ℕ} {g : (Fin (l + 1) → X) → ℝ} :
    IsStatisticallyComplete g ↔
      ∀ xseq : ℕ → X, IsStatisticallyCauchy g xseq →
        ∃ x : X, IsStatisticallyConvergentTo g xseq x :=
  Iff.rfl

end Definitions

/-! ### Normalization Equivalence and Metric Reductions -/

section NormalizationAndReductions

private lemma consVec_le_sum_pair {X : Type*} {l : ℕ} {g : (Fin (l + 1) → X) → ℝ}
    (hg : Papers.arxiv_2103_05527.IsGMetric l g) (x : X) (v : Fin l → X) :
    g (consVec x v) ≤ ∑ j : Fin l, g (pairVec l x (v j)) := by
  have hsum := hg.le_sum_pair (consVec x v) x
  rw [Fin.sum_univ_succ, consVec_zero, hg.self x, zero_add] at hsum
  refine hsum.trans_eq ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [consVec_succ, hg.pair_comm]

private lemma range_pairVec_subset_range_consVec {X : Type*} {l : ℕ} (x : X) (v : Fin l → X)
    (j : Fin l) :
    Set.range (pairVec l x (v j)) ⊆ Set.range (consVec x v) := by
  rintro y ⟨i, rfl⟩
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    exact ⟨0, by rw [pairVec_zero, consVec_zero]⟩
  · have hine : i ≠ 0 := fun h ↦ hi (congrArg Fin.val h)
    exact ⟨j.succ, by rw [pairVec_of_ne_zero x (v j) hine, consVec_succ]⟩

private lemma g_consVec_comp_perm {X : Type*} {l : ℕ} {g : (Fin (l + 1) → X) → ℝ}
    (hg : Papers.arxiv_2103_05527.IsGMetric l g) (σ : Equiv.Perm (Fin l)) (x : X)
    (xs : ℕ → X) (v : Fin l → ℕ) :
    g (consVec x (xs ∘ (v ∘ σ))) = g (consVec x (xs ∘ v)) := by
  let σ' : Equiv.Perm (Fin (l + 1)) :=
    { toFun := Fin.cases 0 fun j ↦ (σ j).succ
      invFun := Fin.cases 0 fun j ↦ (σ.symm j).succ
      left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
      right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i }
  have hcomp : consVec x (xs ∘ (v ∘ σ)) = (consVec x (xs ∘ v)) ∘ σ' := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [σ']
    · simp [σ']
  rw [hcomp]
  exact hg.perm σ' (consVec x (xs ∘ v))

/-- Under `hg : IsGMetric l g`, statistical $g$-convergence with full box density is equivalent
to statistical $g$-convergence with strictly increasing tuple density. -/
theorem isStatisticallyConvergentTo_iff_increasing {X : Type*} {l : ℕ}
    {g : (Fin (l + 1) → X) → ℝ} (hg : Papers.arxiv_2103_05527.IsGMetric l g)
    {xseq : ℕ → X} {x : X} :
    IsStatisticallyConvergentTo g xseq x ↔
      ∀ ε > 0, ProbabilityTheory.HasIncreasingDensity l
        {v : Fin l → ℕ | g (consVec x (xseq ∘ v)) < ε} 1 := by
  rw [isStatisticallyConvergentTo_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  refine ProbabilityTheory.hasTupleDensity_iff_hasIncreasingDensity_of_perm fun σ v ↦ ?_
  simp only [Set.mem_ofPred_eq, g_consVec_comp_perm hg σ x xseq v]

/-- Under `hg : IsGMetric l g`, statistical $g$-Cauchyness with full box density is equivalent to
statistical $g$-Cauchyness with strictly increasing tuple density. -/
theorem isStatisticallyCauchy_iff_increasing {X : Type*} {l : ℕ}
    {g : (Fin (l + 1) → X) → ℝ} (hg : Papers.arxiv_2103_05527.IsGMetric l g)
    {xseq : ℕ → X} :
    IsStatisticallyCauchy g xseq ↔
      ∀ ε > 0, ∃ i₀ : ℕ, ProbabilityTheory.HasIncreasingDensity l
        {v : Fin l → ℕ | g (consVec (xseq i₀) (xseq ∘ v)) < ε} 1 := by
  rw [isStatisticallyCauchy_iff]
  refine forall₂_congr fun ε _ ↦ exists_congr fun i₀ ↦ ?_
  refine ProbabilityTheory.hasTupleDensity_iff_hasIncreasingDensity_of_perm fun σ v ↦ ?_
  simp only [Set.mem_ofPred_eq, g_consVec_comp_perm hg σ (xseq i₀) xseq v]

/-- Statistical density of `A : Set ℕ` with full box density is equivalent to statistical density
with strictly increasing tuple density. -/
theorem isStatisticallyDenseSet_iff_increasing {l : ℕ} {A : Set ℕ} :
    IsStatisticallyDenseSet l A ↔
      ProbabilityTheory.HasIncreasingDensity l (Set.pi Set.univ fun _ : Fin l ↦ A) 1 := by
  rw [isStatisticallyDenseSet_iff]
  refine ProbabilityTheory.hasTupleDensity_iff_hasIncreasingDensity_of_perm fun σ v ↦ ?_
  simp only [Set.mem_univ_pi, Function.comp_apply]
  exact ⟨fun h j ↦ by simpa using h (σ.symm j), fun h j ↦ h (σ j)⟩

/-- In an order-$l$ $g$-metric space, statistical $g$-convergence to `x` is equivalent to
`g (pairVec l x (xseq k)) < ε` having one-dimensional asymptotic natural density `1` for every
`ε > 0`. -/
theorem isStatisticallyConvergentTo_iff_asymptoticDensity {X : Type*} {l : ℕ}
    {g : (Fin (l + 1) → X) → ℝ} (hg : Papers.arxiv_2103_05527.IsGMetric l g)
    {xseq : ℕ → X} {x : X} :
    IsStatisticallyConvergentTo g xseq x ↔
      ∀ ε > 0, ProbabilityTheory.HasAsymptoticDensity {k : ℕ | g (pairVec l x (xseq k)) < ε} 1 := by
  rw [isStatisticallyConvergentTo_iff]
  constructor
  · intro h ε hε
    refine (ProbabilityTheory.hasTupleDensity_pi_univ_one_iff hg.one_le).mp ?_
    refine ProbabilityTheory.HasTupleDensity.mono_one (fun v hv ↦ ?_) (h ε hε)
    rw [Set.mem_ofPred_eq] at hv
    simp only [Set.mem_univ_pi, Set.mem_ofPred_eq]
    intro j
    exact (hg.mono_range (range_pairVec_subset_range_consVec x (xseq ∘ v) j)).trans_lt hv
  · intro h ε hε
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hg.one_le
    have hδ : 0 < ε / (l : ℝ) := div_pos hε hl_pos
    have hpi : ProbabilityTheory.HasTupleDensity l
        (Set.pi Set.univ fun _ : Fin l ↦ {k : ℕ | g (pairVec l x (xseq k)) < ε / (l : ℝ)}) 1 :=
      (ProbabilityTheory.hasTupleDensity_pi_univ_one_iff hg.one_le).mpr (h (ε / (l : ℝ)) hδ)
    refine ProbabilityTheory.HasTupleDensity.mono_one (fun v hv ↦ ?_) hpi
    simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at hv ⊢
    have hle : g (consVec x (xseq ∘ v)) ≤ ∑ j : Fin l, g (pairVec l x (xseq (v j))) :=
      consVec_le_sum_pair hg x (xseq ∘ v)
    have hne : (Finset.univ : Finset (Fin l)).Nonempty := ⟨⟨0, hg.one_le⟩, Finset.mem_univ _⟩
    have hsum_lt : ∑ j : Fin l, g (pairVec l x (xseq (v j))) < ∑ _ : Fin l, ε / (l : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hv j
    have hsum_eq : (∑ _ : Fin l, ε / (l : ℝ)) = ε := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ ε hl_pos.ne'
    exact hle.trans_lt (hsum_lt.trans_eq hsum_eq)

/-- In an order-$l$ $g$-metric space, statistical $g$-convergence coincides with classical
1D statistical convergence in the canonical induced metric space `hg.toMetricSpace`. -/
theorem isStatisticallyConvergentTo_iff_toMetricSpace {X : Type*} {l : ℕ}
    {g : (Fin (l + 1) → X) → ℝ} (hg : Papers.arxiv_2103_05527.IsGMetric l g)
    {xseq : ℕ → X} {x : X} :
    IsStatisticallyConvergentTo g xseq x ↔
      @Filter.IsStatisticallyConvergentTo X hg.toMetricSpace.toPseudoMetricSpace xseq x := by
  let inst : MetricSpace X := hg.toMetricSpace
  rw [isStatisticallyConvergentTo_iff_asymptoticDensity hg, Filter.isStatisticallyConvergentTo_iff]
  refine forall₂_congr fun ε _ ↦ iff_of_eq (congrArg (fun S ↦
    ProbabilityTheory.HasAsymptoticDensity S 1) ?_)
  ext k
  simp only [Set.mem_ofPred_eq]
  have hdist : @Dist.dist X inst.toDist (xseq k) x = g (pairVec l x (xseq k)) := by
    rw [hg.toMetricSpace_dist, inducedDist_apply, hg.pair_comm]
  rw [hdist]

private lemma hasTupleDensity_consVec_of_dist_toMetricSpace {X : Type*} {l : ℕ}
    {g : (Fin (l + 1) → X) → ℝ} (hg : Papers.arxiv_2103_05527.IsGMetric l g)
    {xseq : ℕ → X} {i₀ : ℕ} {ε : ℝ}
    (h : ProbabilityTheory.HasAsymptoticDensity
      {k : ℕ | @Dist.dist X hg.toMetricSpace.toDist (xseq k) (xseq i₀) < ε / (l : ℝ)} 1) :
    ProbabilityTheory.HasTupleDensity l
      {v : Fin l → ℕ | g (consVec (xseq i₀) (xseq ∘ v)) < ε} 1 := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hg.one_le
  have hset :
      {k : ℕ | @Dist.dist X hg.toMetricSpace.toDist (xseq k) (xseq i₀) < ε / (l : ℝ)} =
        {k : ℕ | g (pairVec l (xseq i₀) (xseq k)) < ε / (l : ℝ)} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    rw [hg.toMetricSpace_dist, inducedDist_apply, hg.pair_comm]
  rw [hset] at h
  have hpi : ProbabilityTheory.HasTupleDensity l
      (Set.pi Set.univ fun _ : Fin l ↦
        {k : ℕ | g (pairVec l (xseq i₀) (xseq k)) < ε / (l : ℝ)}) 1 :=
    (ProbabilityTheory.hasTupleDensity_pi_univ_one_iff hg.one_le).mpr h
  refine ProbabilityTheory.HasTupleDensity.mono_one (fun v hv ↦ ?_) hpi
  simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at hv ⊢
  have hle : g (consVec (xseq i₀) (xseq ∘ v)) ≤
      ∑ j : Fin l, g (pairVec l (xseq i₀) (xseq (v j))) :=
    consVec_le_sum_pair hg (xseq i₀) (xseq ∘ v)
  have hne : (Finset.univ : Finset (Fin l)).Nonempty := ⟨⟨0, hg.one_le⟩, Finset.mem_univ _⟩
  have hsum_lt : ∑ j : Fin l, g (pairVec l (xseq i₀) (xseq (v j))) < ∑ _ : Fin l, ε / (l : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hv j
  have hsum_eq : (∑ _ : Fin l, ε / (l : ℝ)) = ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ ε hl_pos.ne'
  exact hle.trans_lt (hsum_lt.trans_eq hsum_eq)

/-- In an order-$l$ $g$-metric space, statistical $g$-Cauchyness coincides with classical
1D statistical Cauchyness in the canonical induced metric space `hg.toMetricSpace`. -/
theorem isStatisticallyCauchy_iff_toMetricSpace {X : Type*} {l : ℕ}
    {g : (Fin (l + 1) → X) → ℝ} (hg : Papers.arxiv_2103_05527.IsGMetric l g)
    {xseq : ℕ → X} :
    IsStatisticallyCauchy g xseq ↔
      @Filter.IsStatisticallyCauchy X hg.toMetricSpace.toPseudoMetricSpace xseq := by
  let instM : MetricSpace X := hg.toMetricSpace
  rw [isStatisticallyCauchy_iff, Filter.isStatisticallyCauchy_iff]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨i₀, hi₀⟩
    refine ⟨i₀, (ProbabilityTheory.hasTupleDensity_pi_univ_one_iff hg.one_le).mp ?_⟩
    refine ProbabilityTheory.HasTupleDensity.mono_one (fun v hv ↦ ?_) hi₀
    rw [Set.mem_ofPred_eq] at hv
    simp only [Set.mem_univ_pi, Set.mem_ofPred_eq]
    intro j
    have hdist : @Dist.dist X instM.toDist (xseq (v j)) (xseq i₀) =
        g (pairVec l (xseq i₀) (xseq (v j))) := by
      rw [hg.toMetricSpace_dist, inducedDist_apply, hg.pair_comm]
    rw [hdist]
    exact (hg.mono_range (range_pairVec_subset_range_consVec (xseq i₀) (xseq ∘ v) j)).trans_lt hv
  · intro h ε hε
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hg.one_le
    rcases h (ε / (l : ℝ)) (div_pos hε hl_pos) with ⟨i₀, hi₀⟩
    exact ⟨i₀, hasTupleDensity_consVec_of_dist_toMetricSpace hg hi₀⟩

/-- Positive-index characterization of `Papers.arxiv_2103_05527.IsStatisticallyCauchy`: an
anchor index `i₀` with `1 ≤ i₀` can always be chosen in an order-$l$ $g$-metric space. -/
theorem isStatisticallyCauchy_iff_pos {X : Type*} {l : ℕ} {g : (Fin (l + 1) → X) → ℝ}
    (hg : Papers.arxiv_2103_05527.IsGMetric l g) {xseq : ℕ → X} :
    IsStatisticallyCauchy g xseq ↔
      ∀ ε > 0, ∃ i₀ : ℕ, 1 ≤ i₀ ∧
        ProbabilityTheory.HasTupleDensity l
          {v : Fin l → ℕ | g (consVec (xseq i₀) (xseq ∘ v)) < ε} 1 := by
  constructor
  · intro hx ε hε
    let instM : MetricSpace X := hg.toMetricSpace
    have hx' : @Filter.IsStatisticallyCauchy X instM.toPseudoMetricSpace xseq :=
      (isStatisticallyCauchy_iff_toMetricSpace hg).mp hx
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hg.one_le
    rcases (@Filter.isStatisticallyCauchy_iff_pos X instM.toPseudoMetricSpace xseq).mp hx'
        (ε / (l : ℝ)) (div_pos hε hl_pos) with ⟨i₀, hi₀_pos, hi₀⟩
    exact ⟨i₀, hi₀_pos, hasTupleDensity_consVec_of_dist_toMetricSpace hg hi₀⟩
  · intro h
    rw [isStatisticallyCauchy_iff]
    intro ε hε
    rcases h ε hε with ⟨i₀, _, hi₀⟩
    exact ⟨i₀, hi₀⟩

/-- For `1 ≤ l`, a subset `A : Set ℕ` is statistically dense of order `l` if and only if `A` has
one-dimensional asymptotic natural density `1`. -/
theorem isStatisticallyDenseSet_iff_hasAsymptoticDensity {l : ℕ} (hl : 1 ≤ l) {A : Set ℕ} :
    IsStatisticallyDenseSet l A ↔ ProbabilityTheory.HasAsymptoticDensity A 1 := by
  rw [isStatisticallyDenseSet_iff]
  exact ProbabilityTheory.hasTupleDensity_pi_univ_one_iff hl

/-- Every constant sequence `fun _ ↦ x` statistically converges to `x` in an order-$l$ $g$-metric
space. -/
@[simp]
theorem isStatisticallyConvergentTo_const {X : Type*} {l : ℕ}
    {g : (Fin (l + 1) → X) → ℝ} (hg : Papers.arxiv_2103_05527.IsGMetric l g) (x : X) :
    IsStatisticallyConvergentTo g (fun _ ↦ x) x := by
  rw [isStatisticallyConvergentTo_iff_toMetricSpace hg]
  let inst : MetricSpace X := hg.toMetricSpace
  exact @Filter.isStatisticallyConvergentTo_const X inst.toPseudoMetricSpace x

end NormalizationAndReductions

/-! ### Section 2 Main Theorems, Example, and Corollaries -/

section MainResults

/-- In an order-$l$ $g$-metric space, every ordinarily $g$-convergent sequence is statistically
$g$-convergent to the same limit. -/
theorem isStatisticallyConvergentTo_of_convergesTo {X : Type*} {l : ℕ}
    {g : (Fin (l + 1) → X) → ℝ} (hg : Papers.arxiv_2103_05527.IsGMetric l g)
    {xseq : ℕ → X} {x : X} (hx : Papers.arxiv_2103_05527.ConvergesTo g xseq x) :
    IsStatisticallyConvergentTo g xseq x := by
  let instM : MetricSpace X := hg.toMetricSpace
  exact (isStatisticallyConvergentTo_iff_toMetricSpace hg).mpr
    (@Filter.Tendsto.isStatisticallyConvergentTo X instM.toPseudoMetricSpace xseq x
      (hg.convergesTo_iff_tendsto_toMetricSpace.mp hx))

/-- In an order-$l$ $g$-metric space, every ordinarily $g$-convergent sequence has a statistical
$g$-limit. -/
theorem exists_isStatisticallyConvergentTo_of_exists_convergesTo {X : Type*} {l : ℕ}
    {g : (Fin (l + 1) → X) → ℝ} (hg : Papers.arxiv_2103_05527.IsGMetric l g)
    {xseq : ℕ → X} (hx : ∃ x : X, Papers.arxiv_2103_05527.ConvergesTo g xseq x) :
    ∃ x : X, IsStatisticallyConvergentTo g xseq x :=
  let ⟨x, hxx⟩ := hx
  ⟨x, isStatisticallyConvergentTo_of_convergesTo hg hxx⟩

/-- With respect to `Papers.arxiv_2103_05527.realMaxThreeMetric` on `ℝ`, the unbounded
square-indicator sequence `Filter.squareIndicatorSeq` statistically converges to `0`. -/
theorem ex2_1_isStatisticallyConvergentTo :
    IsStatisticallyConvergentTo realMaxThreeMetric Filter.squareIndicatorSeq 0 := by
  rw [isStatisticallyConvergentTo_iff_asymptoticDensity isGMetric_realMaxThreeMetric]
  intro ε hε
  have h1d := Filter.isStatisticallyConvergentTo_squareIndicatorSeq_zero ε hε
  have hset : {k : ℕ | realMaxThreeMetric (pairVec 2 0 (Filter.squareIndicatorSeq k)) < ε} =
      {k : ℕ | dist (Filter.squareIndicatorSeq k) 0 < ε} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    rw [realMaxThreeMetric_def, supDist_pairVec (by omega), dist_comm]
  rw [hset]
  exact h1d

/-- The sequence `Filter.squareIndicatorSeq` does not converge ordinarily to any real number `x`
with respect to `Papers.arxiv_2103_05527.realMaxThreeMetric`. -/
theorem ex2_1_not_convergesTo :
    ∀ x : ℝ, ¬ Papers.arxiv_2103_05527.ConvergesTo realMaxThreeMetric
      Filter.squareIndicatorSeq x := by
  intro x hx
  exact Filter.not_tendsto_squareIndicatorSeq x (convergesTo_ex2_1_iff.mp hx)

/-- Statistical $g$-limits are unique in every order-$l$ $g$-metric space. -/
theorem isStatisticallyConvergentTo_unique {X : Type*} {l : ℕ}
    {g : (Fin (l + 1) → X) → ℝ} (hg : Papers.arxiv_2103_05527.IsGMetric l g)
    {xseq : ℕ → X} {x y : X}
    (hx : IsStatisticallyConvergentTo g xseq x) (hy : IsStatisticallyConvergentTo g xseq y) :
    x = y :=
  @Filter.IsStatisticallyConvergentTo.unique X hg.toMetricSpace xseq x y
    ((isStatisticallyConvergentTo_iff_toMetricSpace hg).mp hx)
    ((isStatisticallyConvergentTo_iff_toMetricSpace hg).mp hy)

/-- Equivalence between agreement on a set of one-dimensional asymptotic density `1` with an
ordinarily $g$-convergent sequence and the corresponding $l$-tuple density-`1` agreement and
density-`0` disagreement conditions, for `1 ≤ l`. -/
theorem exists_convergent_eq_tupleDensity_one_iff {X : Type*} {l : ℕ} (hl : 1 ≤ l)
    (g : (Fin (l + 1) → X) → ℝ) (xseq : ℕ → X) :
    (∃ yseq : ℕ → X, (∃ x : X, Papers.arxiv_2103_05527.ConvergesTo g yseq x) ∧
        ProbabilityTheory.HasAsymptoticDensity {n : ℕ | xseq n = yseq n} 1) ↔
      ∃ yseq : ℕ → X, (∃ x : X, Papers.arxiv_2103_05527.ConvergesTo g yseq x) ∧
        ProbabilityTheory.HasTupleDensity l {v : Fin l → ℕ | ∀ j, xseq (v j) = yseq (v j)} 1 ∧
        ProbabilityTheory.HasTupleDensity l {v : Fin l → ℕ | ∃ j, xseq (v j) ≠ yseq (v j)} 0 := by
  refine exists_congr fun yseq ↦ and_congr_right fun _ ↦ ?_
  have heq_set : {v : Fin l → ℕ | ∀ j, xseq (v j) = yseq (v j)} =
      Set.pi Set.univ fun _ : Fin l ↦ {n : ℕ | xseq n = yseq n} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
  have hcompl_set : {v : Fin l → ℕ | ∀ j, xseq (v j) = yseq (v j)}ᶜ =
      {v : Fin l → ℕ | ∃ j, xseq (v j) ≠ yseq (v j)} := by
    ext v
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall]
  constructor
  · intro h
    have h1 : ProbabilityTheory.HasTupleDensity l
        {v : Fin l → ℕ | ∀ j, xseq (v j) = yseq (v j)} 1 := by
      rw [heq_set]
      exact (ProbabilityTheory.hasTupleDensity_pi_univ_one_iff hl).mpr h
    have h0 : ProbabilityTheory.HasTupleDensity l
        {v : Fin l → ℕ | ∃ j, xseq (v j) ≠ yseq (v j)} 0 := by
      rw [← hcompl_set]
      simpa only [sub_self] using h1.compl
    exact ⟨h1, h0⟩
  · rintro ⟨h1, _⟩
    rw [heq_set] at h1
    exact (ProbabilityTheory.hasTupleDensity_pi_univ_one_iff hl).mp h1

private lemma exists_convergent_eq_zeroTupleDensity_iff {X : Type*} {l : ℕ} (hl : 1 ≤ l)
    (g : (Fin (l + 1) → X) → ℝ) (xseq : ℕ → X) :
    (∃ yseq : ℕ → X, (∃ x : X, Papers.arxiv_2103_05527.ConvergesTo g yseq x) ∧
        ProbabilityTheory.HasAsymptoticDensity {n : ℕ | xseq n = yseq n} 1) ↔
      ∃ yseq : ℕ → X, (∃ x : X, Papers.arxiv_2103_05527.ConvergesTo g yseq x) ∧
        ProbabilityTheory.HasTupleDensity l {v : Fin l → ℕ | ∃ j, xseq (v j) ≠ yseq (v j)} 0 := by
  rw [exists_convergent_eq_tupleDensity_one_iff hl g xseq]
  refine exists_congr fun yseq ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨_, h0⟩
    exact h0
  · intro h0
    have hcompl : {v : Fin l → ℕ | ∃ j, xseq (v j) ≠ yseq (v j)}ᶜ =
        {v : Fin l → ℕ | ∀ j, xseq (v j) = yseq (v j)} := by
      ext v
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_ne_iff]
    have h1 : ProbabilityTheory.HasTupleDensity l
        {v : Fin l → ℕ | ∀ j, xseq (v j) = yseq (v j)} 1 := by
      rw [← hcompl]
      simpa only [sub_zero] using h0.compl
    exact ⟨h1, h0⟩

private lemma isStatisticallyConvergentTo_of_denseSubseq {X : Type*} {l : ℕ}
    {g : (Fin (l + 1) → X) → ℝ} (hg : Papers.arxiv_2103_05527.IsGMetric l g)
    {xseq : ℕ → X} {x : X} {φ : ℕ → ℕ}
    (hφ : IsStatisticallyDenseSubseq l φ) (hx : IsStatisticallyConvergentTo g (xseq ∘ φ) x) :
    IsStatisticallyConvergentTo g xseq x := by
  obtain ⟨hφ_mono, hφ_dense⟩ := isStatisticallyDenseSubseq_iff.mp hφ
  have hφd : ProbabilityTheory.HasAsymptoticDensity (Set.range φ) 1 :=
    (isStatisticallyDenseSet_iff_hasAsymptoticDensity hg.one_le).mp hφ_dense
  rw [isStatisticallyConvergentTo_iff]
  intro ε hε
  exact ProbabilityTheory.HasTupleDensity.of_comp_strictMono_of_density_one hφ_mono hφd
    (isStatisticallyConvergentTo_iff.mp hx ε hε)

private lemma exists_convergent_eq_density_one {X : Type*} {l : ℕ}
    {g : (Fin (l + 1) → X) → ℝ} (hg : Papers.arxiv_2103_05527.IsGMetric l g)
    {xseq : ℕ → X} {x : X}
    (hx : IsStatisticallyConvergentTo g xseq x) :
    ∃ yseq : ℕ → X, Papers.arxiv_2103_05527.ConvergesTo g yseq x ∧
      ProbabilityTheory.HasAsymptoticDensity {n : ℕ | xseq n = yseq n} 1 := by
  let instM : MetricSpace X := hg.toMetricSpace
  have hx' : @Filter.IsStatisticallyConvergentTo X instM.toPseudoMetricSpace xseq x :=
    (isStatisticallyConvergentTo_iff_toMetricSpace hg).mp hx
  obtain ⟨yseq, hy_tend, hdens⟩ :=
    @Filter.IsStatisticallyConvergentTo.exists_tendsto_eq_density_one
      X instM.toPseudoMetricSpace xseq x hx'
  exact ⟨yseq, hg.convergesTo_iff_tendsto_toMetricSpace.mpr hy_tend, hdens⟩

private lemma exists_denseSubseq_convergesTo_of_eq {X : Type*} {l : ℕ}
    {g : (Fin (l + 1) → X) → ℝ} (hg : Papers.arxiv_2103_05527.IsGMetric l g)
    {xseq yseq : ℕ → X} {x : X}
    (hy : Papers.arxiv_2103_05527.ConvergesTo g yseq x)
    (hdens : ProbabilityTheory.HasAsymptoticDensity {n : ℕ | xseq n = yseq n} 1) :
    ∃ φ : ℕ → ℕ, IsStatisticallyDenseSubseq l φ ∧
      Papers.arxiv_2103_05527.ConvergesTo g (xseq ∘ φ) x := by
  have hinf : {n : ℕ | xseq n = yseq n}.Infinite := hdens.infinite_of_pos one_pos
  let φ : ℕ → ℕ := Nat.nth (· ∈ {n : ℕ | xseq n = yseq n})
  have hφ_mono : StrictMono φ := Nat.nth_strictMono hinf
  have hφ_range : Set.range φ = {n : ℕ | xseq n = yseq n} := Nat.range_nth_of_infinite hinf
  have hφ_dense : IsStatisticallyDenseSet l (Set.range φ) := by
    rw [hφ_range, isStatisticallyDenseSet_iff_hasAsymptoticDensity hg.one_le]
    exact hdens
  have heq : xseq ∘ φ = yseq ∘ φ := by
    ext k
    have hmem : φ k ∈ {n : ℕ | xseq n = yseq n} := hφ_range ▸ ⟨k, rfl⟩
    exact hmem
  refine ⟨φ, isStatisticallyDenseSubseq_iff.mpr ⟨hφ_mono, hφ_dense⟩, ?_⟩
  rw [heq]
  exact IsGMetric.ConvergesTo.subseq hg hφ_mono hy

/-- Four-way Fast–Fridy characterization of statistical $g$-convergence in an order-$l$
$g$-metric space. -/
theorem statisticallyConvergent_tfae {X : Type*} {l : ℕ}
    {g : (Fin (l + 1) → X) → ℝ} (hg : Papers.arxiv_2103_05527.IsGMetric l g)
    (xseq : ℕ → X) :
    List.TFAE
      [∃ x : X, IsStatisticallyConvergentTo g xseq x,
       ∃ yseq : ℕ → X, (∃ x : X, Papers.arxiv_2103_05527.ConvergesTo g yseq x) ∧
         ProbabilityTheory.HasAsymptoticDensity {n : ℕ | xseq n = yseq n} 1,
       ∃ φ : ℕ → ℕ, IsStatisticallyDenseSubseq l φ ∧
         ∃ x : X, Papers.arxiv_2103_05527.ConvergesTo g (xseq ∘ φ) x,
       ∃ φ : ℕ → ℕ, IsStatisticallyDenseSubseq l φ ∧
         ∃ x : X, IsStatisticallyConvergentTo g (xseq ∘ φ) x] := by
  tfae_have 1 → 2 := by
    rintro ⟨x, hx⟩
    obtain ⟨yseq, hy, hdens⟩ := exists_convergent_eq_density_one hg hx
    exact ⟨yseq, ⟨x, hy⟩, hdens⟩
  tfae_have 2 → 3 := by
    rintro ⟨yseq, ⟨x, hy⟩, hdens⟩
    obtain ⟨φ, hφ, hconv⟩ := exists_denseSubseq_convergesTo_of_eq hg hy hdens
    exact ⟨φ, hφ, x, hconv⟩
  tfae_have 3 → 4 := by
    rintro ⟨φ, hφ, x, hx⟩
    exact ⟨φ, hφ, x, isStatisticallyConvergentTo_of_convergesTo hg hx⟩
  tfae_have 4 → 1 := by
    rintro ⟨φ, hφ, x, hx⟩
    exact ⟨x, isStatisticallyConvergentTo_of_denseSubseq hg hφ hx⟩
  tfae_finish

/-- Four-way Fast–Fridy characterization of statistical $g$-convergence in an order-$l$
$g$-metric space with clause (2) formulated via zero $l$-tuple density of disagreement indices
`{v : Fin l → ℕ | ∃ j, xseq (v j) ≠ yseq (v j)}`. -/
theorem statisticallyConvergent_tfae_tuple {X : Type*} {l : ℕ}
    {g : (Fin (l + 1) → X) → ℝ} (hg : Papers.arxiv_2103_05527.IsGMetric l g)
    (xseq : ℕ → X) :
    List.TFAE
      [∃ x : X, IsStatisticallyConvergentTo g xseq x,
       ∃ yseq : ℕ → X, (∃ x : X, Papers.arxiv_2103_05527.ConvergesTo g yseq x) ∧
         ProbabilityTheory.HasTupleDensity l {v : Fin l → ℕ | ∃ j, xseq (v j) ≠ yseq (v j)} 0,
       ∃ φ : ℕ → ℕ, IsStatisticallyDenseSubseq l φ ∧
         ∃ x : X, Papers.arxiv_2103_05527.ConvergesTo g (xseq ∘ φ) x,
       ∃ φ : ℕ → ℕ, IsStatisticallyDenseSubseq l φ ∧
         ∃ x : X, IsStatisticallyConvergentTo g (xseq ∘ φ) x] := by
  have hbase := statisticallyConvergent_tfae hg xseq
  have h2iff := exists_convergent_eq_zeroTupleDensity_iff hg.one_le g xseq
  tfae_have 1 → 2 := fun h1 ↦ h2iff.mp ((hbase.out 1 2).mp h1)
  tfae_have 2 → 3 := fun h2 ↦ (hbase.out 2 3).mp (h2iff.mpr h2)
  tfae_have 3 → 4 := (hbase.out 3 4).mp
  tfae_have 4 → 1 := (hbase.out 4 1).mp
  tfae_finish

/-- Every sequence statistically $g$-convergent to `x` admits a subsequence that converges
ordinarily to `x`. -/
theorem exists_convergent_subseq_of_isStatisticallyConvergentTo {X : Type*} {l : ℕ}
    {g : (Fin (l + 1) → X) → ℝ} (hg : Papers.arxiv_2103_05527.IsGMetric l g)
    {xseq : ℕ → X} {x : X}
    (hx : IsStatisticallyConvergentTo g xseq x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Papers.arxiv_2103_05527.ConvergesTo g (xseq ∘ φ) x := by
  obtain ⟨yseq, hy, hdens⟩ := exists_convergent_eq_density_one hg hx
  obtain ⟨φ, hφ, hconv⟩ := exists_denseSubseq_convergesTo_of_eq hg hy hdens
  exact ⟨φ, (isStatisticallyDenseSubseq_iff.mp hφ).1, hconv⟩

/-- Every statistically $g$-convergent sequence in an order-$l$ $g$-metric space is statistically
$g$-Cauchy. -/
theorem isStatisticallyCauchy_of_isStatisticallyConvergentTo {X : Type*} {l : ℕ}
    {g : (Fin (l + 1) → X) → ℝ} (hg : Papers.arxiv_2103_05527.IsGMetric l g)
    {xseq : ℕ → X} {x : X}
    (hx : IsStatisticallyConvergentTo g xseq x) : IsStatisticallyCauchy g xseq := by
  let instM : MetricSpace X := hg.toMetricSpace
  have hx' : @Filter.IsStatisticallyConvergentTo X instM.toPseudoMetricSpace xseq x :=
    (isStatisticallyConvergentTo_iff_toMetricSpace hg).mp hx
  exact (isStatisticallyCauchy_iff_toMetricSpace hg).mpr
    (@Filter.IsStatisticallyConvergentTo.isStatisticallyCauchy
      X instM.toPseudoMetricSpace xseq x hx')

/-- Every statistically complete order-$l$ $g$-metric space is complete. -/
theorem isComplete_of_isStatisticallyComplete {X : Type*} {l : ℕ}
    {g : (Fin (l + 1) → X) → ℝ} (hg : Papers.arxiv_2103_05527.IsGMetric l g)
    (hc : IsStatisticallyComplete g) :
    Papers.arxiv_2103_05527.IsComplete g := by
  intro xseq hx_cauchy
  have hscauchy : IsStatisticallyCauchy g xseq := by
    rw [isStatisticallyCauchy_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := isCauchySeq_iff.mp hx_cauchy ε hε
    refine ⟨N, ProbabilityTheory.HasTupleDensity.mono_one (fun v hv ↦ ?_)
      (ProbabilityTheory.hasTupleDensity_pi_univ_Ici_one l N)⟩
    rw [Set.mem_ofPred_eq] at hv ⊢
    have hf : ∀ j : Fin (l + 1), N ≤ consVec N v j := fun j ↦
      Fin.cases le_rfl (fun k ↦ hv k) j
    have hcomp : xseq ∘ consVec N v = consVec (xseq N) (xseq ∘ v) := by
      ext j
      refine Fin.cases rfl (fun k ↦ rfl) j
    rw [← hcomp]
    exact hN (consVec N v) hf
  obtain ⟨x, hst⟩ := hc xseq hscauchy
  obtain ⟨φ, hφ_mono, hsub⟩ := exists_convergent_subseq_of_isStatisticallyConvergentTo hg hst
  refine ⟨x, ?_⟩
  rw [hg.convergesTo_iff_tendsto_pair, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := (hg.isCauchySeq_iff_pair.mp hx_cauchy) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hg.convergesTo_iff_tendsto_pair.mp hsub)
    (ε / 2) (half_pos hε)
  let k : ℕ := max N₁ N₂
  have hk₁ : N₁ ≤ φ k := (le_max_left N₁ N₂).trans (hφ_mono.id_le k)
  have hxk_lt : g (pairVec l x (xseq (φ k))) < ε / 2 := by
    have hd := hN₂ k (le_max_right N₁ N₂)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hg.nonneg _)] at hd
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have htri : g (pairVec l x (xseq n)) ≤
      g (pairVec l x (xseq (φ k))) + g (pairVec l (xseq (φ k)) (xseq n)) :=
    hg.pair_triangle x (xseq n) (xseq (φ k))
  have hpair_lt : g (pairVec l (xseq (φ k)) (xseq n)) < ε / 2 := hN₁ (φ k) n hk₁ hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg.nonneg _)]
  linarith

end MainResults

end Papers.arxiv_2103_05527
