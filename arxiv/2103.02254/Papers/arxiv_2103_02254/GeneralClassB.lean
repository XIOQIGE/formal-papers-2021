/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mayer, Mariusz Urbański, "The exact
   value of Hausdorff dimension of escaping sets of class $${\mathcal {B}}$$ meromorphic
   functions", arXiv:2103.02254, https://arxiv.org/abs/2103.02254, DOI:
   https://doi.org/10.1007/s00039-021-00582-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02254.UpperBound
public import Papers.arxiv_2103_02254.LowerBound

/-!
# Escaping Sets Through Bounded-Multiplicity Poles for General Class $\mathcal{B}$ Maps

Formalization of Section 6 (`Theorem 6.1` / `\label{thm main extension}` and `Corollary 6.2` /
`\label{c120210326}`) of Volker Mayer and Mariusz Urbański, *The exact value of Hausdorff dimension
of escaping sets of class $\mathcal{B}$ meromorphic functions* (`arXiv:2103.02254`), built directly
on `Papers.«arxiv-2103.02254».UpperBound` and `Papers.«arxiv-2103.02254».LowerBound`.

## Main declarations

* `Papers.«arxiv-2103.02254».poleSeriesCriticalExponentInf`: the supremum
  $\delta_\infty(f) = \sup_{M \in \mathbb{N}} \delta_M(f)$ in `ℝ≥0∞`.
* `Papers.«arxiv-2103.02254».theorem6_1_eq` and `Papers.«arxiv-2103.02254».theorem6_1`: exact
  Hausdorff dimension formula
  $\dim_{\mathrm{H}}(\mathcal{I}(f, \mathcal{U}_{M, R})) = \delta_M(f)$
  (`\label{thm main extension}`).
* `Papers.«arxiv-2103.02254».corollary6_2`: universal escaping-set lower bound
  $\delta_\infty(f) \le \dim_{\mathrm{H}}(\mathcal{I}(f))$ for maps in class $\mathcal{B}$
  (`\label{c120210326}`).

## Source correspondence

* Section 6, `\label{thm main extension}` (`Theorem 6.1`):
  `Papers.«arxiv-2103.02254».theorem6_1_eq`, `Papers.«arxiv-2103.02254».theorem6_1`.
* Section 6, `\label{c120210326}` (`Corollary 6.2`):
  `Papers.«arxiv-2103.02254».poleSeriesCriticalExponentInf`,
  `Papers.«arxiv-2103.02254».corollary6_2`.

## Formalization notes

None. Note that `theorem6_1_eq`, `theorem6_1`, and `corollary6_2` generalize the source statements
by omitting the redundant transcendence assumption (which is automatic whenever
`meromorphicPoles f` is infinite) and by allowing finitely many poles in `corollary6_2` (where
$\delta_\infty(f) = 0$).
-/

public section

namespace Papers.arxiv_2103_02254

open Dynamics Filter Metric Set Topology ValueDistribution
open scoped ENNReal

section GeneralClassB

/-- The limiting pole-series critical exponent
$\delta_\infty(f) := \sup_{M \in \mathbb{N}} \mathrm{ENNReal.ofReal}(\delta_M(f))$
from Section 6 (`main.tex:1357`). -/
noncomputable def poleSeriesCriticalExponentInf (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ M : ℕ, ENNReal.ofReal (poleSeriesCriticalExponentLE f M)

/-- Definitional formula for `poleSeriesCriticalExponentInf`. -/
theorem poleSeriesCriticalExponentInf_def (f : ℂ → ℂ) :
    poleSeriesCriticalExponentInf f =
      ⨆ M : ℕ, ENNReal.ofReal (poleSeriesCriticalExponentLE f M) := by rfl

private lemma poleSeriesCriticalExponentLE_le_zero_of_finite {f : ℂ → ℂ} {M : ℕ}
    (hfin : (meromorphicPolesLE f M).Finite) :
    poleSeriesCriticalExponentLE f M ≤ 0 := by
  rw [poleSeriesCriticalExponentLE_def, poleSeriesCriticalExponentOn_def]
  have hsum0 : poleSeriesSummable f (meromorphicPolesLE f M) (poleMultiplicityLimsupLE f M) 0 := by
    rw [poleSeriesSummable_iff]
    have : Finite ↑(meromorphicPolesLE f M \ {0}) := (hfin.subset Set.sdiff_subset).to_subtype
    exact Summable.of_finite
  have h0_mem : (0 : ℝ) ∈ {t : ℝ |
      poleSeriesSummable f (meromorphicPolesLE f M) (poleMultiplicityLimsupLE f M) t} :=
    hsum0
  by_cases hbdd : BddBelow {t : ℝ |
      poleSeriesSummable f (meromorphicPolesLE f M) (poleMultiplicityLimsupLE f M) t}
  · exact csInf_le hbdd h0_mem
  · rw [Real.sInf_of_not_bddBelow hbdd]

/-- Under `InClassB f`, `ENNReal.ofReal (poleSeriesCriticalExponentLE f M)` converges to
`poleSeriesCriticalExponentInf f` as `M → ∞`. -/
theorem tendsto_poleSeriesCriticalExponentLE_inf {f : ℂ → ℂ} (hfB : InClassB f) :
    Tendsto (fun M : ℕ ↦ ENNReal.ofReal (poleSeriesCriticalExponentLE f M)) atTop
      (𝓝 (poleSeriesCriticalExponentInf f)) := by
  refine tendsto_atTop_iSup fun M₁ M₂ hM ↦ ?_
  by_cases hinf₁ : (meromorphicPolesLE f M₁).Infinite
  · exact ENNReal.ofReal_le_ofReal (poleSeriesCriticalExponentLE_mono hfB hM hinf₁)
  · have hle0 := poleSeriesCriticalExponentLE_le_zero_of_finite (Set.not_infinite.mp hinf₁)
    rw [ENNReal.ofReal_of_nonpos hle0]
    exact zero_le

/-- **Sharp threshold form of Theorem 6.1 (`\label{thm main extension}`).**
For every `f ∈ B`, `R₀ > 0` enclosing `closure (finiteSingularValues f)`, and `M ≥ M_f` where
`meromorphicPolesLE f M_f` is infinite, every `R ≥ R₀` satisfies
`dimH (escapingThroughPoles f M R) = ENNReal.ofReal (poleSeriesCriticalExponentLE f M)`. -/
theorem theorem6_1_eq {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {M_f M : ℕ}
    (hMf_inf : (meromorphicPolesLE f M_f).Infinite) (hM : M_f ≤ M) {R : ℝ} (hR : R₀ ≤ R) :
    dimH (escapingThroughPoles f M R) = ENNReal.ofReal (poleSeriesCriticalExponentLE f M) := by
  have hM_inf : (meromorphicPolesLE f M).Infinite :=
    hMf_inf.mono (meromorphicPolesLE_mono hM)
  have hup := dimH_escapingThroughPoles_le hfB hR₀ hS M hR
  have hlow := le_dimH_meromorphicOrbitInSet_poleSeriesCriticalExponentLE hfB hR₀ hS hM_inf R
  rw [escapingThroughPoles_def, poleTractUnion_def]
  exact le_antisymm (by simpa [escapingThroughPoles_def, poleTractUnion_def] using hup) hlow

/-- **Theorem 6.1 (`main.tex:1334-1346`, `\label{thm main extension}`).**
Let `f ∈ B` have infinitely many poles of multiplicity at most `M_f` (hence transcendental).
For every `M ≥ M_f`, there exists `R_M > R₀` such that for all `R ≥ R_M`,
`dimH (escapingThroughPoles f M R) = ENNReal.ofReal (poleSeriesCriticalExponentLE f M)`. -/
theorem theorem6_1 {f : ℂ → ℂ} (hfB : InClassB f)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀)
    {M_f : ℕ} (hMf_inf : (meromorphicPolesLE f M_f).Infinite) {M : ℕ} (hM : M_f ≤ M) :
    ∃ R_M > R₀, ∀ R ≥ R_M,
      dimH (escapingThroughPoles f M R) = ENNReal.ofReal (poleSeriesCriticalExponentLE f M) :=
  ⟨R₀ + 1, by linarith, fun _ hR ↦ theorem6_1_eq hfB hR₀ hS hMf_inf hM (by linarith)⟩

/-- **Corollary 6.2 (`main.tex:1359-1364`, `\label{c120210326}`).**
For every meromorphic function `f ∈ B` (in particular every transcendental `f ∈ B` with infinitely
many poles), `poleSeriesCriticalExponentInf f ≤ dimH (meromorphicEscapingSet f)`. -/
theorem corollary6_2 {f : ℂ → ℂ} (hfB : InClassB f) :
    poleSeriesCriticalExponentInf f ≤ dimH (meromorphicEscapingSet f) := by
  obtain ⟨R₀, hR₀, _, hS⟩ := hfB.exists_radius_finiteSingularValues_subset_ball
  refine iSup_le fun M ↦ ?_
  by_cases hM_inf : (meromorphicPolesLE f M).Infinite
  · calc ENNReal.ofReal (poleSeriesCriticalExponentLE f M)
        = dimH (escapingThroughPoles f M R₀) :=
          (theorem6_1_eq hfB hR₀ hS hM_inf le_rfl le_rfl).symm
      _ ≤ dimH (meromorphicEscapingSet f) :=
          dimH_mono (escapingThroughPoles_subset_escapingSet f M R₀)
  · have hle0 := poleSeriesCriticalExponentLE_le_zero_of_finite (Set.not_infinite.mp hM_inf)
    rw [ENNReal.ofReal_of_nonpos hle0]
    exact zero_le

end GeneralClassB

end Papers.arxiv_2103_02254
