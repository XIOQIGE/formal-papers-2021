module

/- Source paper attribution (adapted work):
   Authors: Mohamed Amouch, Otmane Benchiheb.
   Title: "Codiskcyclic sets of operators on complex topological vector spaces",
   arXiv:2102.12174 (v1), https://arxiv.org/abs/2102.12174.
   Copyright © 2021 Mohamed Amouch, Otmane Benchiheb, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (see Section 5 disclaimer of warranties).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Papers.arxiv_2102_12174.SemigroupCharacterizations

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Weighted Translation $C_0$-Semigroups on $C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$

This module constructs the weighted left-translation $C_0$-semigroup
$(T_t f)(s) = e^t f(s + t)$ on the separable infinite-dimensional complex Banach space
$C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$ (`ZeroAtInftyContinuousMap ℝ≥0 ℂ`), establishing joint
intended-domain inhabitation for the infinite-dimensional Banach $C_0$-semigroup results of
Section 4 of Mohamed Amouch and Otmane Benchiheb, *Codiskcyclic sets of operators on complex
topological vector spaces* (`arXiv:2102.12174v1`), together with its restriction to the dense
compactly supported $\mathbb{C}$-submodule $C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$, which provides a
concrete non-Baire counterexample to the implication $(ii) \Rightarrow (i)$ of Theorem 4.6.

## Main declarations

- `Papers.«arxiv-2102.12174».compactlySupportedZeroAtInfty`,
  `Papers.«arxiv-2102.12174».tentZeroAtInfty`, `Papers.«arxiv-2102.12174».cutoffExtend`,
  `Papers.«arxiv-2102.12174».dense_compactlySupportedZeroAtInfty`,
  `Papers.«arxiv-2102.12174».separableSpace_zeroAtInftyNNRealComplex`,
  `Papers.«arxiv-2102.12174».not_finiteDimensional_compactlySupportedZeroAtInfty`,
  `Papers.«arxiv-2102.12174».not_finiteDimensional_zeroAtInftyNNRealComplex`: the
  $\mathbb{C}$-submodule $C_c(\mathbb{R}_{\ge 0}, \mathbb{C}) \subseteq
  C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$, tent and cutoff extension operators, density of
  compactly supported functions, separability, and infinite-dimensionality over $\mathbb{C}$.
- `Papers.«arxiv-2102.12174».weightedShiftCLM`,
  `Papers.«arxiv-2102.12174».weightedShiftSemigroup`,
  `Papers.«arxiv-2102.12174».weightedRightShift`,
  `Papers.«arxiv-2102.12174».weightedShiftSemigroup_weightedRightShift`,
  `Papers.«arxiv-2102.12174».norm_weightedRightShift_le`,
  `Papers.«arxiv-2102.12174».weightedShiftSemigroup_eq_zero_of_ge`,
  `Papers.«arxiv-2102.12174».tendsto_weightedShiftSemigroup_atTop_zero_of_mem`: the weighted
  left-translation $C_0$-semigroup $(T_t f)(s) = e^t f(s + t)$ on
  $C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$, its contractive right inverse
  $(S_t g)(s) = e^{-t} g(s - t)$, and eventual annihilation on compactly supported functions.
- `Papers.«arxiv-2102.12174».satisfiesCodiskcyclicityCriterion_weightedShiftSemigroup`,
  `Papers.«arxiv-2102.12174».isCodiskTransitiveSet_weightedShiftSemigroup`,
  `Papers.«arxiv-2102.12174».dense_codiskcyclicVectors_weightedShiftSemigroup`,
  `Papers.«arxiv-2102.12174».isCodiskcyclicSet_weightedShiftSemigroup`,
  `exists_separable_infiniteDimensional_banach_isCodiskcyclicSet_c0Semigroup` (in
  `Papers.«arxiv-2102.12174»`):
  verification of the Criterion of Codiskcyclicity, codisk transitivity, dense codiskcyclic
  vectors, and codiskcyclicity for `Papers.«arxiv-2102.12174».weightedShiftSemigroup` and its
  `TauCeti.Semigroups.StronglyContinuousSemigroup` counterpart.
- `Papers.«arxiv-2102.12174».dense_decayingSet_weightedShiftSemigroup`,
  `Papers.«arxiv-2102.12174».bddCodiskExpandingSet_weightedShiftSemigroup`,
  `Papers.«arxiv-2102.12174».dense_bddCodiskExpandingSet_weightedShiftSemigroup`,
  `Papers.«arxiv-2102.12174».dense_scaledDecayingSet_weightedShiftSemigroup`,
  `Papers.«arxiv-2102.12174».scaledExpandingSet_weightedShiftSemigroup`,
  `Papers.«arxiv-2102.12174».dense_scaledExpandingSet_weightedShiftSemigroup`: joint inhabitation of
  both repaired codisk-expanding sufficient conditions for
  `Papers.«arxiv-2102.12174».weightedShiftSemigroup`.
- `Papers.«arxiv-2102.12174».compactSupportShiftCLM`,
  `Papers.«arxiv-2102.12174».compactSupportShiftSemigroup`,
  `Papers.«arxiv-2102.12174».satisfiesCodiskcyclicityCriterion_compactSupportShiftSemigroup`,
  `Papers.«arxiv-2102.12174».isCodiskTransitiveSet_compactSupportShiftSemigroup`,
  `Papers.«arxiv-2102.12174».not_isSupercyclicSet_compactSupportShiftSemigroup`,
  `Papers.«arxiv-2102.12174».not_isCodiskcyclicSet_compactSupportShiftSemigroup`,
  `Papers.«arxiv-2102.12174».not_baireSpace_compactlySupportedZeroAtInfty`,
  `Papers.«arxiv-2102.12174».not_completeSpace_compactlySupportedZeroAtInfty`: the restricted
  weighted shift $C_0$-semigroup on $C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$, which is codisk
  transitive (and satisfies the Criterion of Codiskcyclicity) yet admits no supercyclic or
  codiskcyclic vector.

## Source correspondence

Corresponds to Section 4 (`main.tex`, lines 690–837, `arXiv:2102.12174v1`):

- Intended-domain infinite-dimensional separable Banach witness for Lemma 4.3 (lines 740–765),
  Theorem 4.4 (lines 766–804), and both repaired sufficient conditions of Theorem 4.5
  (lines 807–821), as well as Theorem 3.22 (lines 668–684):
  `Papers.«arxiv-2102.12174».weightedShiftSemigroup`,
  `Papers.«arxiv-2102.12174».satisfiesCodiskcyclicityCriterion_weightedShiftSemigroup`,
  `Papers.«arxiv-2102.12174».dense_codiskcyclicVectors_weightedShiftSemigroup`,
  `Papers.«arxiv-2102.12174».isCodiskcyclicSet_weightedShiftSemigroup`,
  `exists_separable_infiniteDimensional_banach_isCodiskcyclicSet_c0Semigroup` (in
  `Papers.«arxiv-2102.12174»`),
  `Papers.«arxiv-2102.12174».dense_decayingSet_weightedShiftSemigroup`,
  `Papers.«arxiv-2102.12174».bddCodiskExpandingSet_weightedShiftSemigroup`,
  `Papers.«arxiv-2102.12174».dense_bddCodiskExpandingSet_weightedShiftSemigroup`,
  `Papers.«arxiv-2102.12174».dense_scaledDecayingSet_weightedShiftSemigroup`,
  `Papers.«arxiv-2102.12174».scaledExpandingSet_weightedShiftSemigroup`,
  `Papers.«arxiv-2102.12174».dense_scaledExpandingSet_weightedShiftSemigroup`.
- Sharpness counterexample for Theorem 4.6 (lines 827–836):
  `Papers.«arxiv-2102.12174».compactlySupportedZeroAtInfty`,
  `Papers.«arxiv-2102.12174».compactSupportShiftSemigroup`,
  `Papers.«arxiv-2102.12174».isCodiskTransitiveSet_compactSupportShiftSemigroup`,
  `Papers.«arxiv-2102.12174».not_isSupercyclicSet_compactSupportShiftSemigroup`,
  `Papers.«arxiv-2102.12174».not_isCodiskcyclicSet_compactSupportShiftSemigroup`,
  `Papers.«arxiv-2102.12174».not_baireSpace_compactlySupportedZeroAtInfty`.

## Formalization notes

- **Theorem 4.6 (`arXiv:2102.12174v1`, lines 827–836) — statement discrepancy in
  omitted Baire and second-countability hypotheses for $(ii) \Rightarrow (i)$**: Theorem 4.6 states
  that on an arbitrary complex topological vector space $X$, a $C_0$-semigroup $(T_t)_{t \ge 0}$ is
  codiskcyclic if and only if it is codisk transitive, citing Theorem 3.7 via the
  semigroup factorization $T_{t_1} = T_{t_1 - t_2} T_{t_2}$ for $t_1 > t_2 \ge 0$. While
  $(i) \Rightarrow (ii)$ holds on every Hausdorff complex topological vector space, the converse
  $(ii) \Rightarrow (i)$ requires a second-countable Baire space: on the separable normed space
  $C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$ (`Papers.«arxiv-2102.12174».compactlySupportedZeroAtInfty`)
  equipped with the supremum norm inherited from $C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$, the
  restricted weighted left-translation $C_0$-semigroup $(T_t f)(s) = e^t f(s + t)$
  (`Papers.«arxiv-2102.12174».compactSupportShiftSemigroup`) is codisk transitive
  (`Papers.«arxiv-2102.12174».isCodiskTransitiveSet_compactSupportShiftSemigroup`), yet every
  element of the supercyclic orbit of a function vanishing on $[R, \infty)$ vanishes at $R + 1$, so
  the semigroup is neither supercyclic
  (`Papers.«arxiv-2102.12174».not_isSupercyclicSet_compactSupportShiftSemigroup`) nor codiskcyclic
  (`Papers.«arxiv-2102.12174».not_isCodiskcyclicSet_compactSupportShiftSemigroup`), reflecting the
  fact that $C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$ is not a Baire space
  (`Papers.«arxiv-2102.12174».not_baireSpace_compactlySupportedZeroAtInfty`).
-/

@[expose] public section

namespace Papers.arxiv_2102_12174

open scoped NNReal Topology ZeroAtInfty Pointwise

noncomputable section

/-! ### Compactly Supported Functions, Cutoff Extensions, Separability, and Infinite Dimension -/

section ZeroAtInftyStructure

private lemma mk_zeroAtInfty_of_eventually_eq_zero {f : ℝ≥0 → ℂ} {R : ℝ≥0}
    (hf : ∀ s : ℝ≥0, R ≤ s → f s = 0) :
    Filter.Tendsto f (Filter.cocompact ℝ≥0) (𝓝 0) := by
  rw [cocompact_eq_atTop]
  exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨R, fun s hs ↦ (hf s hs).symm⟩)

/-- The $\mathbb{C}$-submodule $C_c(\mathbb{R}_{\ge 0}, \mathbb{C}) \subseteq
C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$ consisting of continuous functions on $\mathbb{R}_{\ge 0}$
that vanish identically outside a bounded interval $[0, R]$. -/
def compactlySupportedZeroAtInfty : Submodule ℂ C₀(ℝ≥0, ℂ) where
  carrier := {f : C₀(ℝ≥0, ℂ) | ∃ R : ℝ≥0, ∀ s : ℝ≥0, R ≤ s → f s = 0}
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' {f g} := by
    rintro ⟨R₁, h₁⟩ ⟨R₂, h₂⟩
    refine ⟨max R₁ R₂, fun s hs ↦ ?_⟩
    simp [h₁ s ((le_max_left R₁ R₂).trans hs), h₂ s ((le_max_right R₁ R₂).trans hs)]
  smul_mem' c {f} := by
    rintro ⟨R, h⟩
    exact ⟨R, fun s hs ↦ by simp [h s hs]⟩

/-- Definitional carrier identity for `Papers.«arxiv-2102.12174».compactlySupportedZeroAtInfty`. -/
lemma compactlySupportedZeroAtInfty_def :
    (compactlySupportedZeroAtInfty : Set C₀(ℝ≥0, ℂ)) =
      {f : C₀(ℝ≥0, ℂ) | ∃ R : ℝ≥0, ∀ s : ℝ≥0, R ≤ s → f s = 0} :=
  rfl

/-- Membership characterization for `Papers.«arxiv-2102.12174».compactlySupportedZeroAtInfty`. -/
@[simp, grind =]
lemma mem_compactlySupportedZeroAtInfty_iff {f : C₀(ℝ≥0, ℂ)} :
    f ∈ compactlySupportedZeroAtInfty ↔ ∃ R : ℝ≥0, ∀ s : ℝ≥0, R ≤ s → f s = 0 :=
  Iff.rfl

/-- The compactly supported continuous tent function centered at $c \in \mathbb{R}_{\ge 0}$,
mapping $s \in \mathbb{R}_{\ge 0}$ to $\max(0, 1 - |s - c|)$. -/
def tentZeroAtInfty (c : ℝ≥0) : C₀(ℝ≥0, ℂ) where
  toFun s := ((max (0 : ℝ) (1 - |(s : ℝ) - (c : ℝ)|) : ℝ) : ℂ)
  continuous_toFun := by
    exact Complex.continuous_ofReal.comp <|
      continuous_const.max <| continuous_const.sub <|
        continuous_abs.comp (NNReal.continuous_coe.sub continuous_const)
  zero_at_infty' := by
    refine mk_zeroAtInfty_of_eventually_eq_zero (R := c + 1) fun s hs ↦ ?_
    have hs_real : (c : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hs
    have habs : 1 ≤ |(s : ℝ) - (c : ℝ)| :=
      (by linarith : 1 ≤ (s : ℝ) - (c : ℝ)).trans (le_abs_self _)
    have hmax : max (0 : ℝ) (1 - |(s : ℝ) - (c : ℝ)|) = 0 := max_eq_left (by linarith)
    simp [hmax]

/-- Definitional formula for `Papers.«arxiv-2102.12174».tentZeroAtInfty` as an underlying
function. -/
lemma tentZeroAtInfty_def (c : ℝ≥0) :
    (tentZeroAtInfty c : ℝ≥0 → ℂ) =
      fun s : ℝ≥0 ↦ ((max (0 : ℝ) (1 - |(s : ℝ) - (c : ℝ)|) : ℝ) : ℂ) :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2102.12174».tentZeroAtInfty`. -/
@[simp, grind =]
lemma tentZeroAtInfty_apply (c s : ℝ≥0) :
    tentZeroAtInfty c s = ((max (0 : ℝ) (1 - |(s : ℝ) - (c : ℝ)|) : ℝ) : ℂ) :=
  rfl

/-- At its center $c$, `Papers.«arxiv-2102.12174».tentZeroAtInfty` evaluates to $1$. -/
lemma tentZeroAtInfty_self (c : ℝ≥0) : tentZeroAtInfty c c = 1 := by
  simp

/-- `Papers.«arxiv-2102.12174».tentZeroAtInfty c` vanishes whenever $|s - c| \ge 1$. -/
lemma tentZeroAtInfty_eq_zero_of_one_le_abs {c s : ℝ≥0} (h : 1 ≤ |(s : ℝ) - (c : ℝ)|) :
    tentZeroAtInfty c s = 0 := by
  have hmax : max (0 : ℝ) (1 - |(s : ℝ) - (c : ℝ)|) = 0 := max_eq_left (by linarith)
  simp [hmax]

/-- `Papers.«arxiv-2102.12174».tentZeroAtInfty c` vanishes on $[c + 1, \infty)$. -/
lemma tentZeroAtInfty_eq_zero_of_ge {c s : ℝ≥0} (hs : c + 1 ≤ s) :
    tentZeroAtInfty c s = 0 := by
  have hs_real : (c : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hs
  exact tentZeroAtInfty_eq_zero_of_one_le_abs
    ((by linarith : 1 ≤ (s : ℝ) - (c : ℝ)).trans (le_abs_self _))

/-- Every tent function `tentZeroAtInfty c` belongs to
`Papers.«arxiv-2102.12174».compactlySupportedZeroAtInfty`. -/
theorem tentZeroAtInfty_mem_compactlySupportedZeroAtInfty (c : ℝ≥0) :
    tentZeroAtInfty c ∈ compactlySupportedZeroAtInfty :=
  mem_compactlySupportedZeroAtInfty_iff.mpr ⟨c + 1, fun _ hs ↦ tentZeroAtInfty_eq_zero_of_ge hs⟩

/-- `Papers.«arxiv-2102.12174».compactlySupportedZeroAtInfty` is nontrivial. -/
instance instNontrivialCompactlySupportedZeroAtInfty :
    Nontrivial compactlySupportedZeroAtInfty := by
  refine ⟨⟨⟨tentZeroAtInfty 0, tentZeroAtInfty_mem_compactlySupportedZeroAtInfty 0⟩, 0, fun h ↦ ?_⟩⟩
  have heval : tentZeroAtInfty 0 0 = (0 : C₀(ℝ≥0, ℂ)) 0 :=
    DFunLike.congr_fun (congrArg Subtype.val h) 0
  simp at heval

private def cutoffWeight (n : ℕ) (s : ℝ≥0) : ℝ :=
  max 0 (1 - ((s - (n : ℝ≥0) : ℝ≥0) : ℝ))

private lemma continuous_cutoffWeight (n : ℕ) : Continuous (cutoffWeight n) :=
  continuous_const.max <| continuous_const.sub <|
    NNReal.continuous_coe.comp (continuous_id.sub continuous_const)

private lemma cutoffWeight_nonneg (n : ℕ) (s : ℝ≥0) : 0 ≤ cutoffWeight n s :=
  le_max_left 0 _

private lemma cutoffWeight_le_one (n : ℕ) (s : ℝ≥0) : cutoffWeight n s ≤ 1 := by
  refine max_le zero_le_one ?_
  have hnn : 0 ≤ ((s - (n : ℝ≥0) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  linarith

private lemma cutoffWeight_eq_one_of_le {n : ℕ} {s : ℝ≥0} (hs : s ≤ (n : ℝ≥0)) :
    cutoffWeight n s = 1 := by
  simp [cutoffWeight, tsub_eq_zero_of_le hs]

private lemma cutoffWeight_eq_zero_of_ge {n : ℕ} {s : ℝ≥0} (hs : (n : ℝ≥0) + 1 ≤ s) :
    cutoffWeight n s = 0 := by
  have hle : (n : ℝ≥0) ≤ s := le_self_add.trans hs
  have hsub : ((s - (n : ℝ≥0) : ℝ≥0) : ℝ) = (s : ℝ) - (n : ℝ) := NNReal.coe_sub hle
  have hs_real : (n : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hs
  exact max_eq_left (by rw [hsub]; linarith)

/-- Continuous cutoff extension of a function $f \in C([0, n], \mathbb{C})$ to
$C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$, agreeing with $f$ on $[0, n]$, decaying linearly on
$[n, n + 1]$, and vanishing on $[n + 1, \infty)$. -/
def cutoffExtend (n : ℕ) (f : C(Set.Icc (0 : ℝ≥0) (n : ℝ≥0), ℂ)) : C₀(ℝ≥0, ℂ) where
  toFun s := ((max 0 (1 - ((s - (n : ℝ≥0) : ℝ≥0) : ℝ)) : ℝ) : ℂ) *
    f ⟨min s (n : ℝ≥0), ⟨zero_le, min_le_right _ _⟩⟩
  continuous_toFun := by
    exact (Complex.continuous_ofReal.comp (continuous_cutoffWeight n)).mul
      (f.continuous.comp ((continuous_id.min continuous_const).subtype_mk _))
  zero_at_infty' := by
    refine mk_zeroAtInfty_of_eventually_eq_zero (R := (n : ℝ≥0) + 1) fun s hs ↦ ?_
    have hw : max (0 : ℝ) (1 - ((s - (n : ℝ≥0) : ℝ≥0) : ℝ)) = 0 := cutoffWeight_eq_zero_of_ge hs
    simp [hw]

/-- Definitional formula for `Papers.«arxiv-2102.12174».cutoffExtend`. -/
lemma cutoffExtend_def (n : ℕ) (f : C(Set.Icc (0 : ℝ≥0) (n : ℝ≥0), ℂ)) :
    (cutoffExtend n f : ℝ≥0 → ℂ) = fun s : ℝ≥0 ↦
      ((max 0 (1 - ((s - (n : ℝ≥0) : ℝ≥0) : ℝ)) : ℝ) : ℂ) *
        f ⟨min s (n : ℝ≥0), ⟨zero_le, min_le_right _ _⟩⟩ :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2102.12174».cutoffExtend`. -/
@[simp, grind =]
lemma cutoffExtend_apply (n : ℕ) (f : C(Set.Icc (0 : ℝ≥0) (n : ℝ≥0), ℂ)) (s : ℝ≥0) :
    cutoffExtend n f s =
      ((max 0 (1 - ((s - (n : ℝ≥0) : ℝ≥0) : ℝ)) : ℝ) : ℂ) *
        f ⟨min s (n : ℝ≥0), ⟨zero_le, min_le_right _ _⟩⟩ :=
  rfl

/-- On $[0, n]$, `cutoffExtend n f` agrees with $f$. -/
lemma cutoffExtend_apply_of_le (n : ℕ) (f : C(Set.Icc (0 : ℝ≥0) (n : ℝ≥0), ℂ))
    {s : ℝ≥0} (hs : s ≤ (n : ℝ≥0)) :
    cutoffExtend n f s = f ⟨s, ⟨zero_le, hs⟩⟩ := by
  have hw : max (0 : ℝ) (1 - ((s - (n : ℝ≥0) : ℝ≥0) : ℝ)) = 1 := cutoffWeight_eq_one_of_le hs
  simp [cutoffExtend_apply, hw, min_eq_left hs]

/-- On $[n + 1, \infty)$, `cutoffExtend n f` vanishes identically. -/
lemma cutoffExtend_eq_zero_of_ge (n : ℕ) (f : C(Set.Icc (0 : ℝ≥0) (n : ℝ≥0), ℂ))
    {s : ℝ≥0} (hs : (n : ℝ≥0) + 1 ≤ s) :
    cutoffExtend n f s = 0 := by
  have hw : max (0 : ℝ) (1 - ((s - (n : ℝ≥0) : ℝ≥0) : ℝ)) = 0 := cutoffWeight_eq_zero_of_ge hs
  simp [cutoffExtend_apply, hw]

/-- Every cutoff extension `cutoffExtend n f` belongs to
`Papers.«arxiv-2102.12174».compactlySupportedZeroAtInfty`. -/
theorem cutoffExtend_mem_compactlySupportedZeroAtInfty (n : ℕ)
    (f : C(Set.Icc (0 : ℝ≥0) (n : ℝ≥0), ℂ)) :
    cutoffExtend n f ∈ compactlySupportedZeroAtInfty :=
  mem_compactlySupportedZeroAtInfty_iff.mpr ⟨(n : ℝ≥0) + 1, fun _ hs ↦
    cutoffExtend_eq_zero_of_ge n f hs⟩

private lemma cutoffExtend_sub (n : ℕ) (f g : C(Set.Icc (0 : ℝ≥0) (n : ℝ≥0), ℂ)) :
    cutoffExtend n f - cutoffExtend n g = cutoffExtend n (f - g) := by
  ext s
  simp [cutoffExtend_apply, mul_sub]

/-- `Papers.«arxiv-2102.12174».cutoffExtend` is norm-nonincreasing with respect to the supremum
norms on $C([0, n], \mathbb{C})$ and $C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$. -/
theorem norm_cutoffExtend_le (n : ℕ) (f : C(Set.Icc (0 : ℝ≥0) (n : ℝ≥0), ℂ)) :
    ‖cutoffExtend n f‖ ≤ ‖f‖ := by
  refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr fun s ↦ ?_
  rw [cutoffExtend_apply, norm_mul, Complex.norm_real]
  change ‖cutoffWeight n s‖ * ‖f ⟨min s (n : ℝ≥0), ⟨zero_le, min_le_right _ _⟩⟩‖ ≤ ‖f‖
  rw [Real.norm_of_nonneg (cutoffWeight_nonneg n s)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (cutoffWeight_le_one n s)).trans
    (f.norm_coe_le_norm _)

/-- `Papers.«arxiv-2102.12174».cutoffExtend` is $1$-Lipschitz from $C([0, n], \mathbb{C})$ into
$C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$. -/
theorem dist_cutoffExtend_le (n : ℕ) (f g : C(Set.Icc (0 : ℝ≥0) (n : ℝ≥0), ℂ)) :
    dist (cutoffExtend n f) (cutoffExtend n g) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm, cutoffExtend_sub]
  exact norm_cutoffExtend_le n (f - g)

private lemma exists_nat_norm_sub_cutoffExtend_le (g : C₀(ℝ≥0, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ,
      ‖g - cutoffExtend n (g.toContinuousMap.restrict (Set.Icc (0 : ℝ≥0) (n : ℝ≥0)))‖ ≤
        2 * (ε / 3) := by
  have hg_zero : Filter.Tendsto g Filter.atTop (𝓝 (0 : ℂ)) := by
    simpa [cocompact_eq_atTop] using zero_at_infty g
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    (hg_zero.eventually (Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < ε / 3)))
  obtain ⟨n, hnR⟩ := exists_nat_ge R
  have htail : ∀ s : ℝ≥0, (n : ℝ≥0) ≤ s → ‖g s‖ < ε / 3 := fun s hs ↦ by
    simpa [Metric.mem_ball, dist_zero_right] using hR s (hnR.trans hs)
  refine ⟨n, (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun s ↦ ?_⟩
  let gRestr : C(Set.Icc (0 : ℝ≥0) (n : ℝ≥0), ℂ) :=
    g.toContinuousMap.restrict (Set.Icc (0 : ℝ≥0) (n : ℝ≥0))
  change ‖g s - cutoffExtend n gRestr s‖ ≤ 2 * (ε / 3)
  rcases le_or_gt s (n : ℝ≥0) with hle | hgt
  · rw [cutoffExtend_apply_of_le n gRestr hle]
    have heq : gRestr ⟨s, ⟨zero_le, hle⟩⟩ = g s := rfl
    rw [heq, sub_self, norm_zero]
    positivity
  · have hmin : min s (n : ℝ≥0) = (n : ℝ≥0) := min_eq_right hgt.le
    have hval : gRestr ⟨min s (n : ℝ≥0), ⟨zero_le, min_le_right _ _⟩⟩ = g (n : ℝ≥0) := by
      change g (min s (n : ℝ≥0)) = g (n : ℝ≥0)
      rw [hmin]
    have hcut_le : ‖cutoffExtend n gRestr s‖ ≤ ε / 3 := by
      rw [cutoffExtend_apply, hval, norm_mul, Complex.norm_real]
      change ‖cutoffWeight n s‖ * ‖g (n : ℝ≥0)‖ ≤ ε / 3
      rw [Real.norm_of_nonneg (cutoffWeight_nonneg n s)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (cutoffWeight_le_one n s)).trans
        (htail (n : ℝ≥0) le_rfl).le
    calc
      ‖g s - cutoffExtend n gRestr s‖ ≤ ‖g s‖ + ‖cutoffExtend n gRestr s‖ := norm_sub_le _ _
      _ ≤ ε / 3 + ε / 3 := add_le_add (htail s hgt.le).le hcut_le
      _ = 2 * (ε / 3) := by ring

/-- The submodule $C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$ of compactly supported continuous functions
is dense in $C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$. -/
theorem dense_compactlySupportedZeroAtInfty :
    Dense (compactlySupportedZeroAtInfty : Set C₀(ℝ≥0, ℂ)) := by
  rw [Metric.dense_iff]
  intro g ε hε
  obtain ⟨n, hn⟩ := exists_nat_norm_sub_cutoffExtend_le g hε
  let f := cutoffExtend n (g.toContinuousMap.restrict (Set.Icc (0 : ℝ≥0) (n : ℝ≥0)))
  refine ⟨f, ?_, cutoffExtend_mem_compactlySupportedZeroAtInfty n _⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  exact hn.trans_lt (by linarith)

/-- The Banach space $C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$ is separable. -/
theorem separableSpace_zeroAtInftyNNRealComplex :
    TopologicalSpace.SeparableSpace C₀(ℝ≥0, ℂ) := by
  let D : Set C₀(ℝ≥0, ℂ) := ⋃ n : ℕ, Set.range fun k : ℕ ↦
    cutoffExtend n (TopologicalSpace.denseSeq C(Set.Icc (0 : ℝ≥0) (n : ℝ≥0), ℂ) k)
  have hD_cnt : D.Countable := Set.countable_iUnion fun _ ↦ Set.countable_range _
  refine ⟨⟨D, hD_cnt, Metric.dense_iff.mpr fun g ε hε ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_norm_sub_cutoffExtend_le g hε
  let gRestr : C(Set.Icc (0 : ℝ≥0) (n : ℝ≥0), ℂ) :=
    g.toContinuousMap.restrict (Set.Icc (0 : ℝ≥0) (n : ℝ≥0))
  have hd_seq := TopologicalSpace.denseRange_denseSeq C(Set.Icc (0 : ℝ≥0) (n : ℝ≥0), ℂ)
  obtain ⟨_, hball, k, rfl⟩ :=
    Metric.dense_iff.mp hd_seq gRestr (ε / 3) (by positivity)
  let approx := cutoffExtend n (TopologicalSpace.denseSeq C(Set.Icc (0 : ℝ≥0) (n : ℝ≥0), ℂ) k)
  refine ⟨approx, ?_, Set.mem_iUnion.mpr ⟨n, Set.mem_range_self k⟩⟩
  rw [Metric.mem_ball]
  calc
    dist approx g ≤ dist approx (cutoffExtend n gRestr) + dist (cutoffExtend n gRestr) g :=
      dist_triangle _ _ _
    _ < ε / 3 + 2 * (ε / 3) := by
      refine add_lt_add_of_lt_of_le ?_ ?_
      · exact (dist_cutoffExtend_le n _ gRestr).trans_lt (Metric.mem_ball.mp hball)
      · rw [dist_comm, dist_eq_norm]
        exact hn
    _ = ε := by ring

/-- `Papers.«arxiv-2102.12174».compactlySupportedZeroAtInfty` has a second-countable topology
induced by the supremum norm of $C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$. -/
instance instSecondCountableCompactlySupportedZeroAtInfty :
    SecondCountableTopology compactlySupportedZeroAtInfty :=
  have : TopologicalSpace.SeparableSpace C₀(ℝ≥0, ℂ) := separableSpace_zeroAtInftyNNRealComplex
  TopologicalSpace.secondCountableTopology_induced
    compactlySupportedZeroAtInfty C₀(ℝ≥0, ℂ) Subtype.val

/-- `Papers.«arxiv-2102.12174».compactlySupportedZeroAtInfty` is a separable normed space. -/
theorem separableSpace_compactlySupportedZeroAtInfty :
    TopologicalSpace.SeparableSpace compactlySupportedZeroAtInfty :=
  inferInstance

private def disjointTentSeq (k : ℕ) : compactlySupportedZeroAtInfty :=
  ⟨tentZeroAtInfty (2 * (k : ℝ≥0) + 1),
    tentZeroAtInfty_mem_compactlySupportedZeroAtInfty (2 * (k : ℝ≥0) + 1)⟩

private lemma disjointTentSeq_apply_eq (k j : ℕ) :
    (disjointTentSeq k : C₀(ℝ≥0, ℂ)) (2 * (j : ℝ≥0) + 1) = if j = k then 1 else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp [disjointTentSeq]
  · simp only [hjk, ↓reduceIte]
    change tentZeroAtInfty (2 * (k : ℝ≥0) + 1) (2 * (j : ℝ≥0) + 1) = 0
    refine tentZeroAtInfty_eq_zero_of_one_le_abs ?_
    push_cast
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact (by linarith : 1 ≤ -((2 * (j : ℝ) + 1) - (2 * (k : ℝ) + 1))).trans (neg_le_abs _)
    · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      exact (by linarith : 1 ≤ (2 * (j : ℝ) + 1) - (2 * (k : ℝ) + 1)).trans (le_abs_self _)

private lemma linearIndependent_disjointTentSeq :
    LinearIndependent ℂ disjointTentSeq := by
  rw [linearIndependent_iff']
  intro s g hg j hj
  have hval : ((∑ k ∈ s, g k • disjointTentSeq k : compactlySupportedZeroAtInfty) : C₀(ℝ≥0, ℂ))
      (2 * (j : ℝ≥0) + 1) = 0 := by
    rw [hg]
    rfl
  rw [Submodule.coe_sum, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply] at hval
  have hsum :
      (∑ k ∈ s, ((g k • disjointTentSeq k : compactlySupportedZeroAtInfty) : C₀(ℝ≥0, ℂ))
        (2 * (j : ℝ≥0) + 1)) = g j := by
    simp_rw [SetLike.val_smul, _root_.smul_apply, disjointTentSeq_apply_eq, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    simp [hj]
  exact hsum ▸ hval

/-- The space $C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$ of compactly supported continuous functions is
infinite-dimensional over $\mathbb{C}$. -/
theorem not_finiteDimensional_compactlySupportedZeroAtInfty :
    ¬ FiniteDimensional ℂ compactlySupportedZeroAtInfty := fun _ ↦
  Module.Finite.not_linearIndependent_of_infinite disjointTentSeq
    linearIndependent_disjointTentSeq

/-- The Banach space $C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$ is infinite-dimensional over
$\mathbb{C}$. -/
theorem not_finiteDimensional_zeroAtInftyNNRealComplex :
    ¬ FiniteDimensional ℂ C₀(ℝ≥0, ℂ) := fun _ ↦
  Module.Finite.not_linearIndependent_of_infinite
    (compactlySupportedZeroAtInfty.subtype ∘ disjointTentSeq)
    (linearIndependent_disjointTentSeq.map' compactlySupportedZeroAtInfty.subtype
      compactlySupportedZeroAtInfty.ker_subtype)

end ZeroAtInftyStructure

/-! ### Weighted Left-Translation $C_0$-Semigroup on $C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$ -/

section WeightedShiftSemigroup

private def leftShiftZeroAtInfty (t : ℝ≥0) (f : C₀(ℝ≥0, ℂ)) : C₀(ℝ≥0, ℂ) where
  toFun s := f (s + t)
  continuous_toFun := f.continuous.comp (continuous_id.add continuous_const)
  zero_at_infty' := by
    have hf : Filter.Tendsto f Filter.atTop (𝓝 (0 : ℂ)) := by
      simpa [cocompact_eq_atTop] using zero_at_infty f
    rw [cocompact_eq_atTop]
    exact hf.comp (Filter.tendsto_atTop_atTop.mpr fun R ↦ ⟨R, fun s hs ↦ hs.trans le_self_add⟩)

@[simp]
private lemma leftShiftZeroAtInfty_apply (t : ℝ≥0) (f : C₀(ℝ≥0, ℂ)) (s : ℝ≥0) :
    leftShiftZeroAtInfty t f s = f (s + t) :=
  rfl

private lemma continuous_leftShiftZeroAtInfty_orbit (f : C₀(ℝ≥0, ℂ)) :
    Continuous fun t : ℝ≥0 ↦ leftShiftZeroAtInfty t f := by
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuous_iff.mp (ZeroAtInftyContinuousMap.uniformContinuous f)
      (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  rw [dist_eq_norm]
  refine ((ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).mpr fun s ↦ ?_).trans_lt (by linarith)
  have hdist : dist (s + t) (s + t₀) = dist t t₀ := by
    change |((s + t : ℝ≥0) : ℝ) - ((s + t₀ : ℝ≥0) : ℝ)| = |(t : ℝ) - (t₀ : ℝ)|
    push_cast
    ring_nf
  exact (dist_eq_norm (f (s + t)) (f (s + t₀)) ▸ hδ (hdist ▸ ht)).le

/-- The weighted left-translation continuous linear operator
$(T_t f)(s) = e^t f(s + t)$ on $C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$ for
$t \in \mathbb{R}_{\ge 0}$. -/
def weightedShiftCLM (t : ℝ≥0) : C₀(ℝ≥0, ℂ) →L[ℂ] C₀(ℝ≥0, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        { toFun := fun s ↦ (Real.exp (t : ℝ) : ℂ) * f (s + t)
          continuous_toFun := by
            exact continuous_const.mul (f.continuous.comp (continuous_id.add continuous_const))
          zero_at_infty' := by
            have hf : Filter.Tendsto f Filter.atTop (𝓝 (0 : ℂ)) := by
              simpa [cocompact_eq_atTop] using zero_at_infty f
            rw [cocompact_eq_atTop]
            simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul
              (hf.comp <| Filter.tendsto_atTop_atTop.mpr fun R ↦
                ⟨R, fun s hs ↦ hs.trans le_self_add⟩) }
      map_add' := fun f g ↦ by ext s; simp [mul_add]
      map_smul' := fun c f ↦ by ext s; simp [mul_left_comm] }
    (Real.exp (t : ℝ))
    fun f ↦ by
      refine (ZeroAtInftyContinuousMap.norm_le
        (mul_nonneg (Real.exp_pos _).le (norm_nonneg f))).mpr fun s ↦ ?_
      change ‖(Real.exp (t : ℝ) : ℂ) * f (s + t)‖ ≤ Real.exp (t : ℝ) * ‖f‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (s + t)) (Real.exp_pos _).le

/-- Definitional formula for `Papers.«arxiv-2102.12174».weightedShiftCLM` on an element $f$. -/
lemma weightedShiftCLM_def (t : ℝ≥0) (f : C₀(ℝ≥0, ℂ)) :
    (weightedShiftCLM t f : ℝ≥0 → ℂ) = fun s ↦ (Real.exp (t : ℝ) : ℂ) * f (s + t) :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2102.12174».weightedShiftCLM`. -/
@[simp, grind =]
lemma weightedShiftCLM_apply (t : ℝ≥0) (f : C₀(ℝ≥0, ℂ)) (s : ℝ≥0) :
    weightedShiftCLM t f s = (Real.exp (t : ℝ) : ℂ) * f (s + t) :=
  rfl

/-- Operator-norm bound $\|T_t\| \le e^t$ for `Papers.«arxiv-2102.12174».weightedShiftCLM`. -/
theorem norm_weightedShiftCLM_le (t : ℝ≥0) :
    ‖weightedShiftCLM t‖ ≤ Real.exp (t : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (Real.exp_pos _).le _

/-- Pointwise operator-norm bound $\|T_t f\| \le e^t \|f\|$ for
`Papers.«arxiv-2102.12174».weightedShiftCLM`. -/
theorem norm_weightedShiftCLM_apply_le (t : ℝ≥0) (f : C₀(ℝ≥0, ℂ)) :
    ‖weightedShiftCLM t f‖ ≤ Real.exp (t : ℝ) * ‖f‖ :=
  ((weightedShiftCLM t).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_weightedShiftCLM_le t) (norm_nonneg f))

/-- The weighted left-translation $C_0$-semigroup $(T_t)_{t \ge 0}$ on
$C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$ given by $(T_t f)(s) = e^t f(s + t)$. -/
def weightedShiftSemigroup : C0Semigroup ℂ C₀(ℝ≥0, ℂ) where
  toFun := weightedShiftCLM
  map_zero' := by ext f s; simp
  map_add' t r := by
    ext f s
    simp only [weightedShiftCLM_apply, ContinuousLinearMap.comp_apply, NNReal.coe_add,
      Real.exp_add, Complex.ofReal_mul]
    rw [add_assoc s t r, mul_assoc]
  continuous_orbit' f := by
    exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp NNReal.continuous_coe)).smul
      (continuous_leftShiftZeroAtInfty_orbit f)).congr fun _ ↦ by ext s; rfl

/-- Definitional equality identifying `Papers.«arxiv-2102.12174».weightedShiftSemigroup t` with
`Papers.«arxiv-2102.12174».weightedShiftCLM t`. -/
lemma weightedShiftSemigroup_def (t : ℝ≥0) :
    weightedShiftSemigroup t = weightedShiftCLM t :=
  rfl

/-- Operator evaluation of `Papers.«arxiv-2102.12174».weightedShiftSemigroup` at time $t$. -/
@[simp, grind =]
lemma weightedShiftSemigroup_apply (t : ℝ≥0) :
    weightedShiftSemigroup t = weightedShiftCLM t :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2102.12174».weightedShiftSemigroup` at time $t$,
function $f$, and point $s$. -/
@[grind =]
lemma weightedShiftSemigroup_apply_apply (t : ℝ≥0) (f : C₀(ℝ≥0, ℂ)) (s : ℝ≥0) :
    weightedShiftSemigroup t f s = (Real.exp (t : ℝ) : ℂ) * f (s + t) :=
  rfl

/-- The contractive right-shift operator $S_t : C_0(\mathbb{R}_{\ge 0}, \mathbb{C}) \to
C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$ sending $g$ to $s \mapsto e^{-t} g(s - t)$ via truncated
subtraction on $\mathbb{R}_{\ge 0}$. -/
def weightedRightShift (t : ℝ≥0) (g : C₀(ℝ≥0, ℂ)) : C₀(ℝ≥0, ℂ) where
  toFun s := (Real.exp (-(t : ℝ)) : ℂ) * g (s - t)
  continuous_toFun :=
    continuous_const.mul (g.continuous.comp (continuous_id.sub continuous_const))
  zero_at_infty' := by
    have hg : Filter.Tendsto g Filter.atTop (𝓝 (0 : ℂ)) := by
      simpa [cocompact_eq_atTop] using zero_at_infty g
    have hsub : Filter.Tendsto (fun s : ℝ≥0 ↦ s - t) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun R ↦ ⟨R + t, fun s hs ↦ le_tsub_of_add_le_right hs⟩
    rw [cocompact_eq_atTop]
    simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul (hg.comp hsub)

/-- Definitional formula for `Papers.«arxiv-2102.12174».weightedRightShift`. -/
lemma weightedRightShift_def (t : ℝ≥0) (g : C₀(ℝ≥0, ℂ)) :
    (weightedRightShift t g : ℝ≥0 → ℂ) = fun s ↦ (Real.exp (-(t : ℝ)) : ℂ) * g (s - t) :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2102.12174».weightedRightShift`. -/
@[simp, grind =]
lemma weightedRightShift_apply (t : ℝ≥0) (g : C₀(ℝ≥0, ℂ)) (s : ℝ≥0) :
    weightedRightShift t g s = (Real.exp (-(t : ℝ)) : ℂ) * g (s - t) :=
  rfl

/-- `Papers.«arxiv-2102.12174».weightedRightShift t` is an exact right inverse to
`Papers.«arxiv-2102.12174».weightedShiftCLM t`. -/
@[simp]
theorem weightedShiftCLM_weightedRightShift (t : ℝ≥0) (g : C₀(ℝ≥0, ℂ)) :
    weightedShiftCLM t (weightedRightShift t g) = g := by
  ext s
  simp only [weightedShiftCLM_apply, weightedRightShift_apply, add_tsub_cancel_right, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one,
    one_mul]

/-- `Papers.«arxiv-2102.12174».weightedRightShift t` is an exact right inverse to
`Papers.«arxiv-2102.12174».weightedShiftSemigroup t`. -/
theorem weightedShiftSemigroup_weightedRightShift (t : ℝ≥0) (g : C₀(ℝ≥0, ℂ)) :
    weightedShiftSemigroup t (weightedRightShift t g) = g :=
  weightedShiftCLM_weightedRightShift t g

/-- Norm contraction bound $\|S_t g\| \le e^{-t} \|g\|$ for
`Papers.«arxiv-2102.12174».weightedRightShift`. -/
theorem norm_weightedRightShift_le (t : ℝ≥0) (g : C₀(ℝ≥0, ℂ)) :
    ‖weightedRightShift t g‖ ≤ Real.exp (-(t : ℝ)) * ‖g‖ := by
  refine (ZeroAtInftyContinuousMap.norm_le
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg g))).mpr fun s ↦ ?_
  rw [weightedRightShift_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm (s - t)) (Real.exp_pos _).le

/-- If $f \in C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$ vanishes on $[R, \infty)$, then
`weightedShiftSemigroup t f = 0` for every $t \ge R$. -/
theorem weightedShiftSemigroup_eq_zero_of_ge {f : C₀(ℝ≥0, ℂ)} {R t : ℝ≥0}
    (hf : ∀ s : ℝ≥0, R ≤ s → f s = 0) (ht : R ≤ t) :
    weightedShiftSemigroup t f = 0 := by
  ext s
  have hst : R ≤ s + t := ht.trans le_add_self
  simp [hf (s + t) hst]

/-- For every $f \in C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$, the orbit $t \mapsto T_t f$ under
`Papers.«arxiv-2102.12174».weightedShiftSemigroup` tends to $0$ as $t \to \infty$. -/
theorem tendsto_weightedShiftSemigroup_atTop_zero_of_mem {f : C₀(ℝ≥0, ℂ)}
    (hf : f ∈ compactlySupportedZeroAtInfty) :
    Filter.Tendsto (fun t : ℝ≥0 ↦ weightedShiftSemigroup t f) Filter.atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := mem_compactlySupportedZeroAtInfty_iff.mp hf
  exact tendsto_const_nhds.congr'
    (Filter.eventually_atTop.mpr ⟨R, fun t ht ↦ (weightedShiftSemigroup_eq_zero_of_ge hR ht).symm⟩)

private lemma tendsto_natCast_add_one_nnreal_atTop :
    Filter.Tendsto (fun k : ℕ ↦ (k : ℝ≥0) + 1) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun R ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact ⟨n, fun k hk ↦ hn.trans ((Nat.cast_le.mpr hk).trans le_self_add)⟩

private lemma tendsto_exp_neg_nat_mul_zero (c : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ Real.exp (-(((k : ℝ≥0) + 1 : ℝ≥0) : ℝ)) * c)
      Filter.atTop (𝓝 0) := by
  have hreal : Filter.Tendsto (fun k : ℕ ↦ (((k : ℝ≥0) + 1 : ℝ≥0) : ℝ))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge b
    refine ⟨n, fun k hk ↦ ?_⟩
    push_cast
    have hnk : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith
  simpa only [Function.comp_def, zero_mul] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hreal).mul_const c

private lemma tendsto_weightedRightShift_nat_zero (g : C₀(ℝ≥0, ℂ)) :
    Filter.Tendsto (fun k : ℕ ↦ weightedRightShift ((k : ℝ≥0) + 1) g) Filter.atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_weightedRightShift_le ((k : ℝ≥0) + 1) g) (tendsto_exp_neg_nat_mul_zero ‖g‖)

/-- The operator set of `Papers.«arxiv-2102.12174».weightedShiftSemigroup` on
$C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$ satisfies the Criterion of Codiskcyclicity
(`Papers.«arxiv-2102.12174».SatisfiesCodiskcyclicityCriterion`). -/
theorem satisfiesCodiskcyclicityCriterion_weightedShiftSemigroup :
    SatisfiesCodiskcyclicityCriterion weightedShiftSemigroup.operatorSet := by
  rw [satisfiesCodiskcyclicityCriterion_iff]
  refine ⟨(compactlySupportedZeroAtInfty : Set C₀(ℝ≥0, ℂ)), Set.univ, fun _ ↦ (1 : ℂ),
    fun k ↦ weightedShiftSemigroup ((k : ℝ≥0) + 1),
    fun k y ↦ weightedRightShift ((k : ℝ≥0) + 1) y.1,
    dense_compactlySupportedZeroAtInfty, dense_univ, fun _ ↦ one_mem_codisk,
    fun k ↦ weightedShiftSemigroup.apply_mem_operatorSet ((k : ℝ≥0) + 1), ?_, ?_, ?_⟩
  · intro x hx
    simpa only [Function.comp_def, one_smul] using
      (tendsto_weightedShiftSemigroup_atTop_zero_of_mem hx).comp
        tendsto_natCast_add_one_nnreal_atTop
  · intro y
    simpa only [inv_one, one_smul] using tendsto_weightedRightShift_nat_zero y.1
  · intro y
    exact tendsto_const_nhds.congr fun k ↦
      (weightedShiftSemigroup_weightedRightShift ((k : ℝ≥0) + 1) y.1).symm

/-- `Papers.«arxiv-2102.12174».weightedShiftSemigroup` is codisk transitive on
$C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$. -/
theorem isCodiskTransitiveSet_weightedShiftSemigroup :
    IsCodiskTransitiveSet weightedShiftSemigroup.operatorSet :=
  satisfiesCodiskcyclicityCriterion_weightedShiftSemigroup.isCodiskTransitiveSet

/-- The set of codiskcyclic vectors of `Papers.«arxiv-2102.12174».weightedShiftSemigroup` is dense
in $C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$. -/
theorem dense_codiskcyclicVectors_weightedShiftSemigroup :
    Dense (codiskcyclicVectors weightedShiftSemigroup.operatorSet) := by
  have : TopologicalSpace.SeparableSpace C₀(ℝ≥0, ℂ) := separableSpace_zeroAtInftyNNRealComplex
  exact satisfiesCodiskcyclicityCriterion_weightedShiftSemigroup.dense_codiskcyclicVectors

/-- `Papers.«arxiv-2102.12174».weightedShiftSemigroup` is a codiskcyclic $C_0$-semigroup on
$C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$. -/
theorem isCodiskcyclicSet_weightedShiftSemigroup :
    IsCodiskcyclicSet weightedShiftSemigroup.operatorSet := by
  have : TopologicalSpace.SeparableSpace C₀(ℝ≥0, ℂ) := separableSpace_zeroAtInftyNNRealComplex
  exact satisfiesCodiskcyclicityCriterion_weightedShiftSemigroup.isCodiskcyclicSet

/-- Existence of a separable infinite-dimensional complex Banach space supporting a codiskcyclic
$C_0$-semigroup (and its complex-linear `TauCeti.Semigroups.StronglyContinuousSemigroup`
counterpart) that satisfies the Criterion of Codiskcyclicity and has dense codiskcyclic vectors. -/
theorem exists_separable_infiniteDimensional_banach_isCodiskcyclicSet_c0Semigroup :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X),
      TopologicalSpace.SeparableSpace X ∧ ¬ FiniteDimensional ℂ X ∧
      ∃ T : C0Semigroup ℂ X,
        SatisfiesCodiskcyclicityCriterion T.operatorSet ∧
        Dense (codiskcyclicVectors T.operatorSet) ∧
        IsCodiskcyclicSet T.operatorSet ∧
        ∃ (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hS : S.IsComplexLinear),
          S = T.toStronglyContinuousSemigroup ∧
          IsCodiskcyclicSet (Set.range (S.complexLinearOperator hS)) := by
  refine ⟨C₀(ℝ≥0, ℂ), inferInstance, inferInstance, inferInstance,
    separableSpace_zeroAtInftyNNRealComplex, not_finiteDimensional_zeroAtInftyNNRealComplex,
    weightedShiftSemigroup, satisfiesCodiskcyclicityCriterion_weightedShiftSemigroup,
    dense_codiskcyclicVectors_weightedShiftSemigroup, isCodiskcyclicSet_weightedShiftSemigroup,
    weightedShiftSemigroup.toStronglyContinuousSemigroup,
    weightedShiftSemigroup.isComplexLinear_toStronglyContinuousSemigroup, rfl, ?_⟩
  rw [← C0Semigroup.operatorSet_ofStronglyContinuousSemigroup,
    C0Semigroup.ofStronglyContinuousSemigroup_toStronglyContinuousSemigroup]
  exact isCodiskcyclicSet_weightedShiftSemigroup

end WeightedShiftSemigroup

/-! ### Joint Inhabitation of Decaying and Codisk-Expanding Subsets -/

/-- The decaying subset `decayingSet` of `Papers.«arxiv-2102.12174».weightedShiftSemigroup` is
dense in $C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$. -/
theorem dense_decayingSet_weightedShiftSemigroup : Dense weightedShiftSemigroup.decayingSet :=
  dense_compactlySupportedZeroAtInfty.mono fun _ hf ↦
    C0Semigroup.mem_decayingSet_iff.mpr (tendsto_weightedShiftSemigroup_atTop_zero_of_mem hf)

/-- The bounded-scalar asymptotic codisk-expanding subset `bddCodiskExpandingSet` of
`Papers.«arxiv-2102.12174».weightedShiftSemigroup` is all of $C_0(\mathbb{R}_{\ge 0},
  \mathbb{C})$. -/
theorem bddCodiskExpandingSet_weightedShiftSemigroup :
    weightedShiftSemigroup.bddCodiskExpandingSet = Set.univ := by
  ext z; simp only [C0Semigroup.mem_bddCodiskExpandingSet_iff, Set.mem_univ, iff_true]
  refine ⟨1, fun ε hε l ↦ ?_⟩
  obtain ⟨k, hk_lt, hk_gt⟩ := (((tendsto_exp_neg_nat_mul_zero ‖z‖).eventually
    (Iio_mem_nhds hε)).and (tendsto_natCast_add_one_nnreal_atTop.eventually
      (Filter.eventually_gt_atTop l))).exists
  refine ⟨weightedRightShift ((k : ℝ≥0) + 1) z, 1, one_mem_codisk, norm_one.le,
    (k : ℝ≥0) + 1, hk_gt, (norm_weightedRightShift_le _ z).trans_lt hk_lt, ?_⟩
  rw [one_smul, weightedShiftSemigroup_weightedRightShift, sub_self, norm_zero]; exact hε

/-- The bounded-scalar asymptotic codisk-expanding subset `bddCodiskExpandingSet` of
`Papers.«arxiv-2102.12174».weightedShiftSemigroup` is dense in
$C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$. -/
theorem dense_bddCodiskExpandingSet_weightedShiftSemigroup :
    Dense weightedShiftSemigroup.bddCodiskExpandingSet :=
  bddCodiskExpandingSet_weightedShiftSemigroup.symm ▸ dense_univ

/-- The synchronized decaying subset `scaledDecayingSet` of
`Papers.«arxiv-2102.12174».weightedShiftSemigroup` along $\alpha_k = 1$ and $t_k = k + 1$ is dense
in $C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$. -/
theorem dense_scaledDecayingSet_weightedShiftSemigroup :
    Dense (weightedShiftSemigroup.scaledDecayingSet
      (fun _ ↦ (1 : ℂ)) (fun k : ℕ ↦ (k : ℝ≥0) + 1)) :=
  dense_compactlySupportedZeroAtInfty.mono fun _ hf ↦
    C0Semigroup.mem_scaledDecayingSet_iff.mpr <| by
      simpa only [Function.comp_def, one_smul] using
        (tendsto_weightedShiftSemigroup_atTop_zero_of_mem hf).comp
          tendsto_natCast_add_one_nnreal_atTop

/-- The synchronized expanding subset `scaledExpandingSet` of
`Papers.«arxiv-2102.12174».weightedShiftSemigroup` along $\alpha_k = 1$ and $t_k = k + 1$ is all of
$C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$. -/
theorem scaledExpandingSet_weightedShiftSemigroup :
    weightedShiftSemigroup.scaledExpandingSet
      (fun _ ↦ (1 : ℂ)) (fun k : ℕ ↦ (k : ℝ≥0) + 1) = Set.univ := by
  ext z; simp only [C0Semigroup.mem_scaledExpandingSet_iff, Set.mem_univ, iff_true]
  intro ε hε N
  obtain ⟨k, hk_lt, hkN⟩ := (((tendsto_exp_neg_nat_mul_zero ‖z‖).eventually
    (Iio_mem_nhds hε)).and (Filter.eventually_ge_atTop N)).exists
  refine ⟨k, hkN, weightedRightShift ((k : ℝ≥0) + 1) z,
    (norm_weightedRightShift_le _ z).trans_lt hk_lt, ?_⟩
  rw [one_smul, weightedShiftSemigroup_weightedRightShift, sub_self, norm_zero]; exact hε

/-- The synchronized expanding subset `scaledExpandingSet` of
`Papers.«arxiv-2102.12174».weightedShiftSemigroup` along $\alpha_k = 1$ and $t_k = k + 1$ is dense
in $C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$. -/
theorem dense_scaledExpandingSet_weightedShiftSemigroup :
    Dense (weightedShiftSemigroup.scaledExpandingSet
      (fun _ ↦ (1 : ℂ)) (fun k : ℕ ↦ (k : ℝ≥0) + 1)) :=
  scaledExpandingSet_weightedShiftSemigroup.symm ▸ dense_univ

/-! ### Restricted Shift Semigroup on $C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$ -/

section CompactSupportShiftCounterexample

/-- `Papers.«arxiv-2102.12174».weightedShiftCLM t` maps
`Papers.«arxiv-2102.12174».compactlySupportedZeroAtInfty` into itself. -/
theorem weightedShiftCLM_mem_compactlySupportedZeroAtInfty (t : ℝ≥0) {f : C₀(ℝ≥0, ℂ)}
    (hf : f ∈ compactlySupportedZeroAtInfty) :
    weightedShiftCLM t f ∈ compactlySupportedZeroAtInfty := by
  obtain ⟨R, hR⟩ := mem_compactlySupportedZeroAtInfty_iff.mp hf
  exact mem_compactlySupportedZeroAtInfty_iff.mpr
    ⟨R, fun s hs ↦ by simp [hR (s + t) (hs.trans le_self_add)]⟩

/-- `Papers.«arxiv-2102.12174».weightedRightShift t` maps
`Papers.«arxiv-2102.12174».compactlySupportedZeroAtInfty` into itself. -/
theorem weightedRightShift_mem_compactlySupportedZeroAtInfty (t : ℝ≥0) {f : C₀(ℝ≥0, ℂ)}
    (hf : f ∈ compactlySupportedZeroAtInfty) :
    weightedRightShift t f ∈ compactlySupportedZeroAtInfty := by
  obtain ⟨R, hR⟩ := mem_compactlySupportedZeroAtInfty_iff.mp hf
  exact mem_compactlySupportedZeroAtInfty_iff.mpr
    ⟨R + t, fun s hs ↦ by simp [hR (s - t) (le_tsub_of_add_le_right hs)]⟩

/-- The weighted left-translation operator restricted to the normed submodule
$C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$
(`Papers.«arxiv-2102.12174».compactlySupportedZeroAtInfty`). -/
def compactSupportShiftCLM (t : ℝ≥0) :
    compactlySupportedZeroAtInfty →L[ℂ] compactlySupportedZeroAtInfty where
  toFun f := ⟨weightedShiftCLM t f.1, weightedShiftCLM_mem_compactlySupportedZeroAtInfty t f.2⟩
  map_add' f g := Subtype.ext ((weightedShiftCLM t).map_add f.1 g.1)
  map_smul' c f := Subtype.ext ((weightedShiftCLM t).map_smul c f.1)
  cont := ((weightedShiftCLM t).continuous.comp continuous_subtype_val).subtype_mk _

/-- Definitional formula for the coercion of `Papers.«arxiv-2102.12174».compactSupportShiftCLM`
to $C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$. -/
lemma compactSupportShiftCLM_def (t : ℝ≥0) (f : compactlySupportedZeroAtInfty) :
    (compactSupportShiftCLM t f : C₀(ℝ≥0, ℂ)) = weightedShiftCLM t f.1 :=
  rfl

/-- Coercion of `Papers.«arxiv-2102.12174».compactSupportShiftCLM t f` to
$C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$. -/
@[simp, grind =]
lemma compactSupportShiftCLM_coe (t : ℝ≥0) (f : compactlySupportedZeroAtInfty) :
    (compactSupportShiftCLM t f : C₀(ℝ≥0, ℂ)) = weightedShiftCLM t f.1 :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2102.12174».compactSupportShiftCLM`. -/
@[grind =]
lemma compactSupportShiftCLM_apply_apply (t : ℝ≥0) (f : compactlySupportedZeroAtInfty)
    (s : ℝ≥0) :
    (compactSupportShiftCLM t f : C₀(ℝ≥0, ℂ)) s = (Real.exp (t : ℝ) : ℂ) * f.1 (s + t) :=
  rfl

/-- The restricted weighted left-translation $C_0$-semigroup on
$C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$
(`Papers.«arxiv-2102.12174».compactlySupportedZeroAtInfty`). -/
def compactSupportShiftSemigroup : C0Semigroup ℂ compactlySupportedZeroAtInfty where
  toFun := compactSupportShiftCLM
  map_zero' := ContinuousLinearMap.ext fun f ↦ Subtype.ext <|
    DFunLike.congr_fun weightedShiftSemigroup.map_zero f.1
  map_add' t r := ContinuousLinearMap.ext fun f ↦ Subtype.ext <|
    DFunLike.congr_fun (weightedShiftSemigroup.map_add t r) f.1
  continuous_orbit' f := (weightedShiftSemigroup.continuous_orbit f.1).subtype_mk _

/-- Definitional equality identifying `Papers.«arxiv-2102.12174».compactSupportShiftSemigroup t`
with `Papers.«arxiv-2102.12174».compactSupportShiftCLM t`. -/
lemma compactSupportShiftSemigroup_def (t : ℝ≥0) :
    compactSupportShiftSemigroup t = compactSupportShiftCLM t :=
  rfl

/-- Operator evaluation of `Papers.«arxiv-2102.12174».compactSupportShiftSemigroup` at time $t$. -/
@[simp, grind =]
lemma compactSupportShiftSemigroup_apply (t : ℝ≥0) :
    compactSupportShiftSemigroup t = compactSupportShiftCLM t :=
  rfl

/-- Coercion of `Papers.«arxiv-2102.12174».compactSupportShiftSemigroup t f` to
$C_0(\mathbb{R}_{\ge 0}, \mathbb{C})$. -/
@[grind =]
lemma compactSupportShiftSemigroup_coe_apply (t : ℝ≥0) (f : compactlySupportedZeroAtInfty) :
    (compactSupportShiftSemigroup t f : C₀(ℝ≥0, ℂ)) = weightedShiftSemigroup t f.1 :=
  rfl

/-- Quantitative exact-hit approximation on $C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$: for any
$f, g \in C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$, $\varepsilon > 0$, and $l \ge 0$, there exist
$z \in C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$ and $t > l$ with $\|f - z\| < \varepsilon$ and
`compactSupportShiftSemigroup t z = g`. -/
theorem exists_compactSupportShiftSemigroup_apply_eq_of_pos
    (f g : compactlySupportedZeroAtInfty) {ε : ℝ} (hε : 0 < ε) (l : ℝ≥0) :
    ∃ z : compactlySupportedZeroAtInfty, ∃ t : ℝ≥0,
      l < t ∧ ‖f - z‖ < ε ∧ compactSupportShiftSemigroup t z = g := by
  obtain ⟨R₁, hR₁⟩ := mem_compactlySupportedZeroAtInfty_iff.mp f.2
  have hsmall : ∀ᶠ k : ℕ in Filter.atTop,
      Real.exp (-(((k : ℝ≥0) + 1 : ℝ≥0) : ℝ)) * ‖g.1‖ < ε :=
    (tendsto_exp_neg_nat_mul_zero ‖g.1‖).eventually (Iio_mem_nhds hε)
  have hlarge : ∀ᶠ k : ℕ in Filter.atTop, max R₁ l < (k : ℝ≥0) + 1 :=
    tendsto_natCast_add_one_nnreal_atTop.eventually (Filter.eventually_gt_atTop (max R₁ l))
  obtain ⟨k, hk_lt, hk_gt⟩ := (hsmall.and hlarge).exists
  let t : ℝ≥0 := (k : ℝ≥0) + 1
  let w : compactlySupportedZeroAtInfty :=
    ⟨weightedRightShift t g.1, weightedRightShift_mem_compactlySupportedZeroAtInfty t g.2⟩
  let z : compactlySupportedZeroAtInfty := f + w
  refine ⟨z, t, (le_max_right R₁ l).trans_lt hk_gt, ?_, ?_⟩
  · have hsub : f - z = -w := by simp [z]
    rw [hsub, norm_neg]
    exact (norm_weightedRightShift_le t g.1).trans_lt hk_lt
  · apply Subtype.ext
    change weightedShiftCLM t (f.1 + weightedRightShift t g.1) = g.1
    rw [map_add, weightedShiftCLM_weightedRightShift]
    have hf0 : weightedShiftCLM t f.1 = 0 :=
      weightedShiftSemigroup_eq_zero_of_ge hR₁ ((le_max_left R₁ l).trans hk_gt.le)
    rw [hf0, zero_add]

/-- The operator set of `Papers.«arxiv-2102.12174».compactSupportShiftSemigroup` on
$C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$ satisfies the Criterion of Codiskcyclicity. -/
theorem satisfiesCodiskcyclicityCriterion_compactSupportShiftSemigroup :
    SatisfiesCodiskcyclicityCriterion compactSupportShiftSemigroup.operatorSet := by
  rw [satisfiesCodiskcyclicityCriterion_iff]
  refine ⟨Set.univ, Set.univ, fun _ ↦ (1 : ℂ),
    fun k ↦ compactSupportShiftSemigroup ((k : ℝ≥0) + 1),
    fun k y ↦ ⟨weightedRightShift ((k : ℝ≥0) + 1) y.1.1,
      weightedRightShift_mem_compactlySupportedZeroAtInfty ((k : ℝ≥0) + 1) y.1.2⟩,
    dense_univ, dense_univ, fun _ ↦ one_mem_codisk,
    fun k ↦ compactSupportShiftSemigroup.apply_mem_operatorSet ((k : ℝ≥0) + 1), ?_, ?_, ?_⟩
  · intro x _
    rw [tendsto_subtype_rng]
    simpa only [Function.comp_def, one_smul, Submodule.coe_zero, compactSupportShiftSemigroup_apply,
      compactSupportShiftCLM_coe, weightedShiftSemigroup_apply] using
        (tendsto_weightedShiftSemigroup_atTop_zero_of_mem x.2).comp
          tendsto_natCast_add_one_nnreal_atTop
  · intro y
    rw [tendsto_subtype_rng]
    simpa only [inv_one, one_smul, Submodule.coe_zero] using
      tendsto_weightedRightShift_nat_zero y.1.1
  · intro y
    refine tendsto_const_nhds.congr fun k ↦ Subtype.ext ?_
    exact (weightedShiftCLM_weightedRightShift ((k : ℝ≥0) + 1) y.1.1).symm

/-- `Papers.«arxiv-2102.12174».compactSupportShiftSemigroup` is codisk transitive on
$C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$. -/
theorem isCodiskTransitiveSet_compactSupportShiftSemigroup :
    IsCodiskTransitiveSet compactSupportShiftSemigroup.operatorSet := by
  rw [isCodiskTransitiveSet_iff_forall_nhds_zero]
  intro f g W hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨z, t, _, hfz, htz⟩ := exists_compactSupportShiftSemigroup_apply_eq_of_pos f g hε 0
  refine ⟨z, 1, one_mem_codisk, compactSupportShiftSemigroup t,
    compactSupportShiftSemigroup.apply_mem_operatorSet t, ?_, ?_⟩
  · exact hball (by simpa [Metric.mem_ball, dist_zero_right] using hfz)
  · rw [one_smul, htz, sub_self]
    exact hball (Metric.mem_ball_self hε)

/-- `Papers.«arxiv-2102.12174».compactSupportShiftSemigroup` is not supercyclic on
$C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$: for any $f \in C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$
vanishing on $[R, \infty)$, every element of its supercyclic orbit vanishes at $R + 1$. -/
theorem not_isSupercyclicSet_compactSupportShiftSemigroup :
    ¬ IsSupercyclicSet compactSupportShiftSemigroup.operatorSet := by
  rw [isSupercyclicSet_iff]
  rintro ⟨f, hf⟩
  obtain ⟨R, hR⟩ := mem_compactlySupportedZeroAtInfty_iff.mp f.2
  let b : compactlySupportedZeroAtInfty :=
    ⟨tentZeroAtInfty (R + 1), tentZeroAtInfty_mem_compactlySupportedZeroAtInfty (R + 1)⟩
  obtain ⟨h, hh_ball, hh_orb⟩ :=
    Metric.dense_iff.mp (isSupercyclicVector_iff.mp hf) b (1 / 2) (by norm_num)
  obtain ⟨α, _, ⟨t, rfl⟩, rfl⟩ := mem_supercyclicOrbit_iff.mp hh_orb
  have hf_zero : f.1 (R + 1 + t) = 0 :=
    hR (R + 1 + t) ((le_self_add (a := R) (b := 1)).trans le_self_add)
  have hb_val : (b : C₀(ℝ≥0, ℂ)) (R + 1) = 1 := tentZeroAtInfty_self (R + 1)
  have heval : (((α • compactSupportShiftSemigroup t f - b : compactlySupportedZeroAtInfty) :
      C₀(ℝ≥0, ℂ)) (R + 1)) = -1 := by
    simp [SetLike.val_smul, hf_zero, hb_val]
  have hpt : (1 : ℝ) ≤
      ‖((α • compactSupportShiftSemigroup t f - b : compactlySupportedZeroAtInfty) :
        C₀(ℝ≥0, ℂ))‖ := by
    have hle := ZeroAtInftyContinuousMap.norm_coe_le_norm
      ((α • compactSupportShiftSemigroup t f - b : compactlySupportedZeroAtInfty) :
        C₀(ℝ≥0, ℂ)) (R + 1)
    rwa [heval, norm_neg, norm_one] at hle
  have hlt : ‖α • compactSupportShiftSemigroup t f - b‖ < 1 / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hh_ball
  change ‖((α • compactSupportShiftSemigroup t f - b : compactlySupportedZeroAtInfty) :
      C₀(ℝ≥0, ℂ))‖ < 1 / 2 at hlt
  linarith

/-- `Papers.«arxiv-2102.12174».compactSupportShiftSemigroup` is not codiskcyclic on
$C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$. -/
theorem not_isCodiskcyclicSet_compactSupportShiftSemigroup :
    ¬ IsCodiskcyclicSet compactSupportShiftSemigroup.operatorSet := fun h ↦
  not_isSupercyclicSet_compactSupportShiftSemigroup h.isSupercyclicSet

/-- The normed space $C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$
(`Papers.«arxiv-2102.12174».compactlySupportedZeroAtInfty`) is not a Baire space. -/
theorem not_baireSpace_compactlySupportedZeroAtInfty :
    ¬ BaireSpace compactlySupportedZeroAtInfty := fun _ ↦
  not_isCodiskcyclicSet_compactSupportShiftSemigroup
    isCodiskTransitiveSet_compactSupportShiftSemigroup.isCodiskcyclicSet

/-- The normed space $C_c(\mathbb{R}_{\ge 0}, \mathbb{C})$
(`Papers.«arxiv-2102.12174».compactlySupportedZeroAtInfty`) is not complete. -/
theorem not_completeSpace_compactlySupportedZeroAtInfty :
    ¬ CompleteSpace compactlySupportedZeroAtInfty := fun _ ↦
  not_baireSpace_compactlySupportedZeroAtInfty inferInstance

end CompactSupportShiftCounterexample

end

end Papers.arxiv_2102_12174
