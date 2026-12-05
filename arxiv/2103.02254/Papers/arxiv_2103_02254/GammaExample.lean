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

public import PaperLib.Dynamics.Meromorphic.Corollaries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2103_02254.UpperBound

import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Translated Euler Gamma Functions in Class $\mathcal{B}$

Formalization of the Section 6 Euler Gamma example (`main.tex`, lines 1376–1416) from Volker Mayer
and Mariusz Urbański, *The exact value of Hausdorff dimension of escaping sets of class
$\mathcal{B}$ meromorphic functions* (`arXiv:2103.02254`).

For every shift $a \in \mathbb{C}$, the translated Euler Gamma map $\Gamma_a(z) = \Gamma(z + a)$
is a transcendental meromorphic function of finite Nevanlinna order (order at most $1$) in class
$\mathcal{B}$, with $\infty$ as a meromorphic asymptotic value and simple poles at $a_n = -n - a$
($n \in \mathbb{N}$) of residue $(-1)^n / n!$ and principal-part scale $(n!)^{-1}$. Consequently
$\dim_{\mathrm{H}}(\mathcal{I}(\Gamma_a)) = \dim_{\mathrm{H}}(\mathcal{I}_R(\Gamma_a)) = 2$
(`Equation (25)`), whereas $\delta_1(\Gamma_a) = 0$ and
$\dim_{\mathrm{H}}(\mathcal{I}(\Gamma_a, \mathcal{U}_{1, R})) = 0$ for all sufficiently large $R$
(`Lemma 6.3`).

## Main declarations

* `Papers.«arxiv-2103.02254».gammaTranslate`: $\Gamma_a(z) = \Gamma(z + a)$.
* `Papers.«arxiv-2103.02254».meromorphicOn_gammaTranslate`,
  `Papers.«arxiv-2103.02254».meromorphicNFOn_gammaTranslate`,
  `Papers.«arxiv-2103.02254».meroEval_gammaTranslate`: meromorphic normal form on $\mathbb{C}$.
* `Papers.«arxiv-2103.02254».meromorphicPoles_gammaTranslate`,
  `Papers.«arxiv-2103.02254».poleMultiplicity_gammaTranslate`,
  `Papers.«arxiv-2103.02254».meromorphicTrailingCoeffAt_gammaTranslate`,
  `Papers.«arxiv-2103.02254».poleScale_gammaTranslate`,
  `Papers.«arxiv-2103.02254».infinite_meromorphicPolesLE_gammaTranslate_one`,
  `Papers.«arxiv-2103.02254».isTranscendental_gammaTranslate`: exact simple poles, residues,
  pole scales, and transcendence.
* `Papers.«arxiv-2103.02254».inClassB_gamma`,
  `Papers.«arxiv-2103.02254».inClassB_gammaTranslate`: membership in class $\mathcal{B}$.
* `Papers.«arxiv-2103.02254».hasOrderLE_gammaTranslate`,
  `Papers.«arxiv-2103.02254».isFiniteNevanlinnaOrder_gammaTranslate`: Nevanlinna order $\le 1$.
* `Papers.«arxiv-2103.02254».isMeromorphicAsymptoticValue_gammaTranslate_infty`:
  $\infty$ as a meromorphic asymptotic value.
* `Papers.«arxiv-2103.02254».dimH_meromorphicEscapingSet_gammaTranslate`,
  `Papers.«arxiv-2103.02254».dimH_meromorphicEventuallyLargeSet_gammaTranslate`,
  `Papers.«arxiv-2103.02254».dimH_meromorphicEscapingSet_sdiff_escapingThroughPoles_gammaTranslate`:
  Equation `(25)` full escaping Hausdorff dimension `2` and non-pole complement dimension `2`.
* `Papers.«arxiv-2103.02254».poleSeriesCriticalExponentLE_gammaTranslate_one`,
  `Papers.«arxiv-2103.02254».lemma6_3_gammaTranslate`: $\delta_1(\Gamma_a) = 0$ and `Lemma 6.3`.

## Source correspondence

* Section 6, `main.tex:1376-1388`: `gammaTranslate`, `meromorphicPoles_gammaTranslate`,
  `poleMultiplicity_gammaTranslate`, `meromorphicTrailingCoeffAt_gammaTranslate`,
  `poleScale_gammaTranslate`, `inClassB_gammaTranslate`, `isTranscendental_gammaTranslate`,
  `isFiniteNevanlinnaOrder_gammaTranslate`, `isMeromorphicAsymptoticValue_gammaTranslate_infty`.
* Section 6, `main.tex:1390-1397` (`Equation (25)` / `\label{220210326}`):
  `dimH_meromorphicEscapingSet_gammaTranslate`,
  `dimH_meromorphicEventuallyLargeSet_gammaTranslate`,
  `dimH_meromorphicEscapingSet_sdiff_escapingThroughPoles_gammaTranslate`.
* Section 6, `main.tex:1400-1415` (`Lemma 6.3`):
  `poleSeriesCriticalExponentLE_gammaTranslate_one`, `lemma6_3_gammaTranslate`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_02254

open Asymptotics Bornology Dynamics Filter Metric OnePoint Set Topology ValueDistribution
open scoped ENNReal Nat

/-! ### Section 1: Definition, Meromorphic Normal Form, Poles, and Residues -/

section PolesAndResidues

/-- The translated Euler Gamma function $\Gamma_a(z) := \Gamma(z + a)$ (`main.tex:1381-1384`). -/
noncomputable def gammaTranslate (a : ℂ) (z : ℂ) : ℂ :=
  Complex.Gamma (z + a)

/-- Definitional formula for `gammaTranslate`. -/
theorem gammaTranslate_def (a : ℂ) :
    gammaTranslate a = fun z : ℂ ↦ Complex.Gamma (z + a) := by rfl

/-- Evaluation rule for `gammaTranslate`. -/
@[simp, grind =]
theorem gammaTranslate_apply (a z : ℂ) : gammaTranslate a z = Complex.Gamma (z + a) := by rfl

/-- Translating by `0` recovers `Complex.Gamma`. -/
@[simp]
theorem gammaTranslate_zero : gammaTranslate 0 = Complex.Gamma := by ext z; simp

private lemma analyticAt_add_const_complex (a z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ w + a) z :=
  analyticAt_id.add analyticAt_const

/-- `gammaTranslate a` is meromorphic at every point of `ℂ`. -/
theorem meromorphicOn_gammaTranslate (a : ℂ) : MeromorphicOn (gammaTranslate a) Set.univ := by
  intro z _
  exact (Meromorphic.Gamma (z + a)).comp_analyticAt (g := fun w : ℂ ↦ w + a)
    (analyticAt_add_const_complex a z)

/-- `gammaTranslate a` is meromorphic on `ℂ`. -/
theorem meromorphic_gammaTranslate (a : ℂ) : Meromorphic (gammaTranslate a) :=
  fun z ↦ meromorphicOn_gammaTranslate a z (mem_univ z)

/-- The meromorphic order of `gammaTranslate a` at `z` equals that of `Complex.Gamma` at `z + a`. -/
theorem meromorphicOrderAt_gammaTranslate (a z : ℂ) :
    meromorphicOrderAt (gammaTranslate a) z = meromorphicOrderAt Complex.Gamma (z + a) := by
  change meromorphicOrderAt (Complex.Gamma ∘ (· + a)) z = meromorphicOrderAt Complex.Gamma (z + a)
  exact meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt

/-- `gammaTranslate a` is in meromorphic normal form on all of `ℂ`. -/
theorem meromorphicNFOn_gammaTranslate (a : ℂ) : MeromorphicNFOn (gammaTranslate a) Set.univ := by
  intro z _
  rw [meromorphicNFAt_iff_analyticAt_or]
  by_cases h : ∃ n : ℕ, z + a = -(n : ℂ)
  · obtain ⟨n, hn⟩ := h
    right
    refine ⟨meromorphicOn_gammaTranslate a z (mem_univ z), ?_, ?_⟩
    · rw [meromorphicOrderAt_gammaTranslate, hn, Complex.meromorphicOrderAt_Gamma_neg_nat]; decide
    · rw [gammaTranslate_apply, hn, Complex.Gamma_neg_nat_eq_zero]
  · left
    exact (Complex.analyticAt_Gamma (not_exists.mp h)).comp (f := fun w : ℂ ↦ w + a)
      (analyticAt_add_const_complex a z)

/-- Normal-form evaluation leaves `gammaTranslate a` unchanged. -/
theorem meroEval_gammaTranslate (a : ℂ) : meroEval (gammaTranslate a) = gammaTranslate a :=
  meroEval_eq_self (meromorphicNFOn_gammaTranslate a)

/-- Pole multiplicity of `gammaTranslate a` at `z` equals that of `Complex.Gamma` at `z + a`. -/
theorem poleMultiplicity_gammaTranslate_eq (a z : ℂ) :
    poleMultiplicity (gammaTranslate a) z = poleMultiplicity Complex.Gamma (z + a) := by
  rw [poleMultiplicity_def, poleMultiplicity_def,
    MeromorphicOn.divisor_apply (meromorphicOn_gammaTranslate a) (mem_univ z),
    MeromorphicOn.divisor_apply MeromorphicOn.Gamma (mem_univ (z + a)),
    meromorphicOrderAt_gammaTranslate]

/-- Every point `-(n : ℂ) - a` (`n : ℕ`) is a simple pole of `gammaTranslate a`. -/
theorem poleMultiplicity_gammaTranslate (a : ℂ) (n : ℕ) :
    poleMultiplicity (gammaTranslate a) (-(n : ℂ) - a) = 1 := by
  rw [poleMultiplicity_gammaTranslate_eq, sub_add_cancel, poleMultiplicity_def,
    MeromorphicOn.divisor_apply MeromorphicOn.Gamma (mem_univ _),
    Complex.meromorphicOrderAt_Gamma_neg_nat]
  rfl

/-- Away from `{-n - a | n ∈ ℕ}`, `gammaTranslate a` has pole multiplicity `0`. -/
theorem poleMultiplicity_gammaTranslate_eq_zero {a z : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ) - a) :
    poleMultiplicity (gammaTranslate a) z = 0 := by
  have hreg : ∀ n : ℕ, z + a ≠ -(n : ℂ) := fun n hn ↦ hz n (eq_sub_of_add_eq hn)
  exact poleMultiplicity_eq_zero_of_analyticAt
    ((Complex.analyticAt_Gamma hreg).comp (f := fun w : ℂ ↦ w + a)
      (analyticAt_add_const_complex a z))

/-- The exact pole set of `gammaTranslate a` is `{-(n : ℂ) - a | n : ℕ}`. -/
theorem meromorphicPoles_gammaTranslate (a : ℂ) :
    meromorphicPoles (gammaTranslate a) = {z : ℂ | ∃ n : ℕ, z = -(n : ℂ) - a} := by
  ext z
  rw [mem_meromorphicPoles_iff, mem_ofPred_eq]
  refine ⟨fun hp ↦ ?_, fun ⟨n, hn⟩ ↦ by rw [hn, poleMultiplicity_gammaTranslate]; exact one_pos⟩
  by_contra h
  have hz0 := poleMultiplicity_gammaTranslate_eq_zero (not_exists.mp h)
  omega

/-- Since all poles of `gammaTranslate a` are simple, `meromorphicPolesLE` at `1` equals the full
pole set. -/
theorem meromorphicPolesLE_gammaTranslate_one (a : ℂ) :
    meromorphicPolesLE (gammaTranslate a) 1 = meromorphicPoles (gammaTranslate a) := by
  ext z
  rw [mem_meromorphicPolesLE_iff, mem_meromorphicPoles_iff]
  refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, ?_⟩⟩
  have hmem : z ∈ meromorphicPoles (gammaTranslate a) := mem_meromorphicPoles_iff.mpr hp
  rw [meromorphicPoles_gammaTranslate] at hmem
  obtain ⟨n, rfl⟩ := hmem
  rw [poleMultiplicity_gammaTranslate]

/-- `gammaTranslate a` has infinitely many poles. -/
theorem infinite_meromorphicPoles_gammaTranslate (a : ℂ) :
    (meromorphicPoles (gammaTranslate a)).Infinite := by
  have hinj : Function.Injective (fun n : ℕ ↦ -(n : ℂ) - a) := fun m n h ↦ by
    have h1 : (m : ℂ) = (n : ℂ) := by linear_combination -h
    exact_mod_cast h1
  have hrange : Set.range (fun n : ℕ ↦ -(n : ℂ) - a) = meromorphicPoles (gammaTranslate a) := by
    rw [meromorphicPoles_gammaTranslate]; ext z; simp [eq_comm]
  rw [← hrange]
  exact Set.infinite_range_of_injective hinj

/-- `gammaTranslate a` has infinitely many simple poles (`M = 1`). -/
theorem infinite_meromorphicPolesLE_gammaTranslate_one (a : ℂ) :
    (meromorphicPolesLE (gammaTranslate a) 1).Infinite := by
  rw [meromorphicPolesLE_gammaTranslate_one]
  exact infinite_meromorphicPoles_gammaTranslate a

/-- The truncated multiplicity upper limit of `gammaTranslate a` at `M = 1` is `1`. -/
theorem poleMultiplicityLimsupLE_gammaTranslate_one (a : ℂ) :
    poleMultiplicityLimsupLE (gammaTranslate a) 1 = 1 := by
  have hspec := poleMultiplicityLimsupLE_spec (infinite_meromorphicPolesLE_gammaTranslate_one a)
  omega

/-- Every translated Euler Gamma function is transcendental. -/
theorem isTranscendental_gammaTranslate (a : ℂ) :
    ValueDistribution.IsTranscendental (gammaTranslate a) :=
  isTranscendental_of_infinite_meromorphicPoles (meromorphic_gammaTranslate a)
    (infinite_meromorphicPoles_gammaTranslate a)

private lemma tendsto_sub_mul_Gamma_neg_nat (n : ℕ) :
    Tendsto (fun s : ℂ ↦ (s - -(n : ℂ)) * Complex.Gamma s) (𝓝[≠] (-(n : ℂ)))
      (𝓝 ((-1 : ℂ) ^ n / (n.factorial : ℂ))) := by
  have hd := hasDerivAt_iff_tendsto_slope.mp (Complex.hasDerivAt_inv_Gamma_neg_nat n)
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hne : (-1 : ℂ) ^ n * (n.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (by norm_num)) hf
  have hinv := hd.inv₀ hne
  have hval : ((-1 : ℂ) ^ n * (n.factorial : ℂ))⁻¹ = (-1 : ℂ) ^ n / (n.factorial : ℂ) := by
    refine inv_eq_of_mul_eq_one_right ?_
    calc ((-1 : ℂ) ^ n * (n.factorial : ℂ)) * ((-1 : ℂ) ^ n / (n.factorial : ℂ))
        = ((-1 : ℂ) * (-1 : ℂ)) ^ n * ((n.factorial : ℂ) / (n.factorial : ℂ)) := by
          rw [mul_pow]; ring
      _ = 1 := by rw [div_self hf]; norm_num
  rw [hval] at hinv
  refine hinv.congr fun s ↦ ?_
  simp only [slope_def_field, Complex.Gamma_neg_nat_eq_zero, inv_zero, sub_zero, div_eq_mul_inv,
    mul_inv, inv_inv, mul_comm]

/-- The residue (meromorphic trailing coefficient) of `Complex.Gamma` at `-n` is `(-1)^n / n!`. -/
theorem meromorphicTrailingCoeffAt_Gamma_neg_nat (n : ℕ) :
    meromorphicTrailingCoeffAt Complex.Gamma (-(n : ℂ)) = (-1 : ℂ) ^ n / (n.factorial : ℂ) := by
  have ht := (Meromorphic.Gamma (-(n : ℂ))).tendsto_nhds_meromorphicTrailingCoeffAt
  rw [Complex.meromorphicOrderAt_Gamma_neg_nat] at ht
  exact tendsto_nhds_unique (ht.congr fun s ↦ by simp [smul_eq_mul])
    (tendsto_sub_mul_Gamma_neg_nat n)

/-- The residue (meromorphic trailing coefficient) of `gammaTranslate a` at `-n - a` is
`(-1)^n / n!`. -/
theorem meromorphicTrailingCoeffAt_gammaTranslate (a : ℂ) (n : ℕ) :
    meromorphicTrailingCoeffAt (gammaTranslate a) (-(n : ℂ) - a) =
      (-1 : ℂ) ^ n / (n.factorial : ℂ) := by
  have ht := (meromorphic_gammaTranslate a (-(n : ℂ) - a)).tendsto_nhds_meromorphicTrailingCoeffAt
  rw [meromorphicOrderAt_gammaTranslate, sub_add_cancel,
    Complex.meromorphicOrderAt_Gamma_neg_nat] at ht
  have hshift : Tendsto (fun z : ℂ ↦ z + a) (𝓝[≠] (-(n : ℂ) - a)) (𝓝[≠] (-(n : ℂ))) := by
    have hmap := Filter.map_add_right_nhdsNE (a := -(n : ℂ) - a) (c := a)
    rw [sub_add_cancel] at hmap
    exact hmap.le
  have hcomp : Tendsto (fun z : ℂ ↦ (z - (-(n : ℂ) - a)) * gammaTranslate a z)
      (𝓝[≠] (-(n : ℂ) - a)) (𝓝 ((-1 : ℂ) ^ n / (n.factorial : ℂ))) :=
    ((tendsto_sub_mul_Gamma_neg_nat n).comp hshift).congr fun z ↦ by
      simp only [Function.comp_apply, gammaTranslate_apply]; ring
  exact tendsto_nhds_unique (ht.congr fun z ↦ by simp [smul_eq_mul]) hcomp

/-- The principal-part pole scale of `gammaTranslate a` at `-n - a` is `(n!)⁻¹`. -/
theorem poleScale_gammaTranslate (a : ℂ) (n : ℕ) :
    poleScale (gammaTranslate a) (-(n : ℂ) - a) = (n.factorial : ℝ)⁻¹ := by
  rw [poleScale_of_poleMultiplicity_pos (by rw [poleMultiplicity_gammaTranslate]; exact one_pos),
    poleMultiplicity_gammaTranslate, Nat.cast_one, div_one, Real.rpow_one,
    meromorphicTrailingCoeffAt_gammaTranslate, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Complex.norm_natCast, one_div]

end PolesAndResidues

/-! ### Section 2: Finite Nevanlinna Order and Infinite Asymptotic Value -/

section OrderAndAsymptoticInfty

/-- The entire reciprocal Gamma function has maximum-modulus order at most `1`. -/
private lemma orderLE_inv_Gamma : TauCeti.OrderLE (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) 1 := by
  rw [TauCeti.orderLE_def]
  intro A' hA'
  have hε : 0 < A' - 1 := sub_pos.mpr hA'
  have hsum_o : (fun r : ℝ ↦ Real.log 2 + Real.log r) =o[atTop] fun r : ℝ ↦ r ^ (A' - 1) :=
    (isLittleO_const_left.mpr (Or.inr
      (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hε)))).add (isLittleO_log_rpow_atTop hε)
  have hev_r : ∀ᶠ r : ℝ in atTop, 22 * (1 + r) * Real.log (2 + r) ≤ r ^ A' := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      hsum_o.bound (by norm_num : (0 : ℝ) < (44 : ℝ)⁻¹)] with r hr hbr
    have hr_pos : 0 < r := by linarith
    have hlog_pos : 0 ≤ Real.log 2 + Real.log r :=
      add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by linarith))
    have hlog2r_nn : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hlog_pos,
      Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)] at hbr
    have hlog_le : Real.log (2 + r) ≤ Real.log 2 + Real.log r := by
      rw [← Real.log_mul two_ne_zero hr_pos.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    have h44 : 44 * (Real.log 2 + Real.log r) ≤ r ^ (A' - 1) := by linarith
    calc 22 * (1 + r) * Real.log (2 + r)
        ≤ 22 * (2 * r) * (Real.log 2 + Real.log r) := by gcongr; linarith
      _ = r * (44 * (Real.log 2 + Real.log r)) := by ring
      _ ≤ r * r ^ (A' - 1) := mul_le_mul_of_nonneg_left h44 hr_pos.le
      _ = r ^ (1 : ℝ) * r ^ (A' - 1) := by rw [Real.rpow_one]
      _ = r ^ A' := by rw [← Real.rpow_add hr_pos]; ring_nf
  refine IsBigO.of_bound 1 ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually hev_r] with s hs
  rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (Complex.norm_inv_Gamma_le_exp_mul_log s).trans (Real.exp_le_exp.mpr hs)

/-- `Complex.Gamma` has Nevanlinna order at most `1`. -/
theorem hasOrderLE_gamma : ValueDistribution.HasOrderLE Complex.Gamma 1 := by
  have hinv_ord : ValueDistribution.HasOrderLE (Complex.Gamma)⁻¹ 1 :=
    (ValueDistribution.hasOrderLE_iff_orderLE Complex.differentiable_one_div_Gamma
      zero_le_one).mpr orderLE_inv_Gamma
  have hinv_le : ValueDistribution.nevanlinnaOrder (Complex.Gamma)⁻¹ ≤ ENNReal.ofReal 1 :=
    (ValueDistribution.nevanlinnaOrder_le_ofReal_iff zero_le_one).mpr hinv_ord
  rw [ValueDistribution.nevanlinnaOrder_inv Meromorphic.Gamma] at hinv_le
  exact (ValueDistribution.nevanlinnaOrder_le_ofReal_iff zero_le_one).mp hinv_le

/-- Every translated Euler Gamma function has Nevanlinna order at most `1`. -/
theorem hasOrderLE_gammaTranslate (a : ℂ) :
    ValueDistribution.HasOrderLE (gammaTranslate a) 1 :=
  (ValueDistribution.hasOrderLE_shift_iff Meromorphic.Gamma a 1).mpr hasOrderLE_gamma

/-- `Complex.Gamma` has finite Nevanlinna order. -/
theorem isFiniteNevanlinnaOrder_gamma : ValueDistribution.IsFiniteNevanlinnaOrder Complex.Gamma :=
  ⟨1, zero_le_one, hasOrderLE_gamma⟩

/-- Every translated Euler Gamma function has finite Nevanlinna order. -/
theorem isFiniteNevanlinnaOrder_gammaTranslate (a : ℂ) :
    ValueDistribution.IsFiniteNevanlinnaOrder (gammaTranslate a) :=
  ⟨1, zero_le_one, hasOrderLE_gammaTranslate a⟩

/-- Translation commutes with `TauCeti.RiemannSurface.sphereMap` for `gammaTranslate`. -/
private lemma sphereMap_gammaTranslate (a z : ℂ) :
    TauCeti.RiemannSurface.sphereMap (gammaTranslate a) z =
      TauCeti.RiemannSurface.sphereMap Complex.Gamma (z + a) := by
  rcases Nat.eq_zero_or_pos (poleMultiplicity (gammaTranslate a) z) with hz0 | hzpos
  · have hz0' : poleMultiplicity Complex.Gamma (z + a) = 0 := by
      rwa [← poleMultiplicity_gammaTranslate_eq a z]
    rw [sphereMap_eq_coe_meroEval (meromorphicOn_gammaTranslate a) hz0,
      sphereMap_eq_coe_meroEval MeromorphicOn.Gamma hz0',
      meroEval_gammaTranslate, meroEval_eq_self MeromorphicNFOn.Gamma, gammaTranslate_apply]
  · have hzpos' : 0 < poleMultiplicity Complex.Gamma (z + a) := by
      rwa [← poleMultiplicity_gammaTranslate_eq a z]
    rw [(sphereMap_eq_infty_iff_poleMultiplicity_pos (meromorphicOn_gammaTranslate a) z).mpr hzpos,
      (sphereMap_eq_infty_iff_poleMultiplicity_pos MeromorphicOn.Gamma (z + a)).mpr hzpos']

/-- Translation invariance of meromorphic asymptotic values for `gammaTranslate`. -/
private lemma isMeromorphicAsymptoticValue_gammaTranslate_iff (a : ℂ) (b : OnePoint ℂ) :
    IsMeromorphicAsymptoticValue (gammaTranslate a) b ↔
      IsMeromorphicAsymptoticValue Complex.Gamma b := by
  rw [isMeromorphicAsymptoticValue_iff, isMeromorphicAsymptoticValue_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, γ, hγc, hγ_inf, hγb⟩
    exact ⟨MeromorphicOn.Gamma, fun t ↦ γ t + a, hγc.add continuous_const,
      (tendsto_add_const_cobounded a).comp hγ_inf,
      hγb.congr fun t ↦ sphereMap_gammaTranslate a (γ t)⟩
  · rintro ⟨_, γ, hγc, hγ_inf, hγb⟩
    refine ⟨meromorphicOn_gammaTranslate a, fun t ↦ γ t - a, hγc.sub continuous_const, ?_, ?_⟩
    · rw [show (fun t ↦ γ t - a) = (fun z : ℂ ↦ z + (-a)) ∘ γ by ext t; simp [sub_eq_add_neg]]
      exact (tendsto_add_const_cobounded (-a)).comp hγ_inf
    · exact hγb.congr fun t ↦ by rw [sphereMap_gammaTranslate a (γ t - a), sub_add_cancel]

/-- `Real.Gamma x → +∞` as `x → +∞`. -/
private lemma tendsto_real_Gamma_atTop : Tendsto Real.Gamma atTop atTop := by
  have hge : ∀ᶠ x : ℝ in atTop, x - 1 ≤ Real.Gamma x := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hx1 : (2 : ℝ) ≤ x - 1 := by linarith
    have hG1 : (1 : ℝ) ≤ Real.Gamma (x - 1) := by
      have h := Real.Gamma_strictMonoOn_Ici.monotoneOn (by norm_num : (2 : ℝ) ∈ Set.Ici 2) hx1 hx1
      rwa [Real.Gamma_two] at h
    have hrec : Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
      simpa [sub_add_cancel] using Real.Gamma_add_one (s := x - 1) (by linarith)
    rw [hrec]; nlinarith
  exact tendsto_atTop_mono' atTop hge
    (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)

/-- `∞` is a meromorphic asymptotic value of `Complex.Gamma`. -/
theorem isMeromorphicAsymptoticValue_gamma_infty :
    IsMeromorphicAsymptoticValue Complex.Gamma (∞ : OnePoint ℂ) := by
  rw [isMeromorphicAsymptoticValue_iff]
  let γ : ℝ → ℂ := fun t ↦ ((max t 2 : ℝ) : ℂ)
  refine ⟨MeromorphicOn.Gamma, γ,
    Complex.continuous_ofReal.comp (continuous_id.max continuous_const), ?_, ?_⟩
  · rw [← tendsto_norm_atTop_iff_cobounded]
    refine Filter.tendsto_atTop_mono (fun t : ℝ ↦ ?_) tendsto_id
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (le_max_left t 2).trans (le_abs_self _)
  · have hcoe : ∀ t : ℝ, TauCeti.RiemannSurface.sphereMap Complex.Gamma (γ t) =
        (Complex.Gamma (γ t) : OnePoint ℂ) := fun t ↦
      TauCeti.RiemannSurface.sphereMap_of_continuousAt (Complex.continuousAt_Gamma _ fun m hm ↦ by
        have hre : max t 2 = -(m : ℝ) := by simpa [γ] using congrArg Complex.re hm
        linarith [le_max_right t (2 : ℝ), Nat.cast_nonneg (α := ℝ) m])
    simp_rw [hcoe]
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact.symm,
      ← tendsto_norm_atTop_iff_cobounded]
    have hmax : Tendsto (fun t : ℝ ↦ max t 2) atTop atTop :=
      Filter.tendsto_atTop_mono (fun t ↦ le_max_left t 2) tendsto_id
    refine (tendsto_real_Gamma_atTop.comp hmax).congr fun t ↦ ?_
    have hpos : 0 < Real.Gamma (max t 2) :=
      Real.Gamma_pos_of_pos (lt_of_lt_of_le two_pos (le_max_right t 2))
    simp [γ, Complex.Gamma_ofReal, Real.norm_of_nonneg hpos.le]

/-- `∞` is a meromorphic asymptotic value of every translated Euler Gamma function. -/
theorem isMeromorphicAsymptoticValue_gammaTranslate_infty (a : ℂ) :
    IsMeromorphicAsymptoticValue (gammaTranslate a) (∞ : OnePoint ℂ) :=
  (isMeromorphicAsymptoticValue_gammaTranslate_iff a ∞).mpr
    isMeromorphicAsymptoticValue_gamma_infty

end OrderAndAsymptoticInfty

/-! ### Section 3: Membership in Eremenko–Lyubich Class $\mathcal{B}$ -/

section ClassBGamma

private lemma one_le_prod_real {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self _ _)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma real_Gamma_le_one_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    Real.Gamma x ≤ 1 := by
  simpa [Real.Gamma_one] using Real.Gamma_add_div_Gamma_le_rpow (x := 1) (s := x - 1) one_pos
    ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Uniform bound `‖Complex.Gamma s‖ ≤ 4` on every vertical line `s.re = -n - 1 / 2` (`n : ℕ`). -/
private lemma norm_Gamma_le_four_of_re_eq_neg_nat_sub_half {s : ℂ} {n : ℕ}
    (hre : s.re = -(n : ℝ) - 1 / 2) : ‖Complex.Gamma s‖ ≤ 4 := by
  have hbound := Complex.norm_Gamma_mul_prod_norm_le (s := s) (n := n + 2)
    (by push_cast; linarith)
  rw [show s.re + ((n + 2 : ℕ) : ℝ) = 3 / 2 by push_cast; linarith] at hbound
  have hprod_ge : (1 / 4 : ℝ) ≤ ∏ k ∈ Finset.range (n + 2), ‖s + k‖ := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hinit : (1 : ℝ) ≤ ∏ k ∈ Finset.range n, ‖s + k‖ := one_le_prod_real fun k hk ↦ by
      have hk_lt : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hre_k : (s + (k : ℂ)).re = -(n : ℝ) - 1 / 2 + k := by simp [hre]
      have habs : (1 : ℝ) ≤ |(s + (k : ℂ)).re| := by
        rw [hre_k, abs_of_nonpos (by linarith)]; linarith
      exact habs.trans (Complex.abs_re_le_norm _)
    have hn0 : (1 / 2 : ℝ) ≤ ‖s + (n : ℂ)‖ := by
      have hre_n : (s + (n : ℂ)).re = -1 / 2 := by simp [hre]; ring
      exact (by rw [hre_n]; norm_num : (1 / 2 : ℝ) ≤ |(s + (n : ℂ)).re|).trans
        (Complex.abs_re_le_norm _)
    have hn1 : (1 / 2 : ℝ) ≤ ‖s + ((n + 1 : ℕ) : ℂ)‖ := by
      have hre_n1 : (s + ((n + 1 : ℕ) : ℂ)).re = 1 / 2 := by push_cast; simp [hre]; ring
      exact (by rw [hre_n1]; norm_num : (1 / 2 : ℝ) ≤ |(s + ((n + 1 : ℕ) : ℂ)).re|).trans
        (Complex.abs_re_le_norm _)
    nlinarith [mul_le_mul (mul_le_mul hinit hn0 (by norm_num) (by positivity)) hn1
      (by norm_num) (by positivity)]
  have hG32 : Real.Gamma (3 / 2 : ℝ) ≤ 1 := real_Gamma_le_one_of_mem_Icc ⟨by norm_num, by norm_num⟩
  have h1 : ‖Complex.Gamma s‖ * (1 / 4) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hprod_ge (norm_nonneg _)).trans (hbound.trans hG32)
  linarith

/-- Uniform bound `‖Complex.Gamma s‖ ≤ 1` on `{s : ℂ | s.re ≤ 1 ∧ 1 ≤ |s.im|}`. -/
private lemma norm_Gamma_le_one_of_re_le_one_of_one_le_abs_im {s : ℂ} (hre : s.re ≤ 1)
    (him : 1 ≤ |s.im|) : ‖Complex.Gamma s‖ ≤ 1 := by
  let n : ℕ := ⌈1 - s.re⌉₊
  have hmem : s.re + (n : ℝ) ∈ Set.Icc (1 : ℝ) 2 :=
    ⟨by linarith [Nat.le_ceil (1 - s.re)],
      by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 1 - s.re)]⟩
  have hbound := Complex.norm_Gamma_mul_prod_norm_le (s := s) (n := n) (by linarith [hmem.1])
  have hprod : (1 : ℝ) ≤ ∏ k ∈ Finset.range n, ‖s + k‖ := one_le_prod_real fun k _ ↦
    him.trans (by simpa using Complex.abs_im_le_norm (s + (k : ℂ)))
  have h1 : ‖Complex.Gamma s‖ * 1 ≤ Real.Gamma (s.re + n) :=
    (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans hbound
  linarith [real_Gamma_le_one_of_mem_Icc hmem]

/-- Every critical point of `Complex.Gamma` is real (`c.im = 0`), proved from the imaginary part
of Gauss' series for `Complex.digamma`. -/
private lemma im_eq_zero_of_digamma_eq_zero {c : ℂ} (hreg : ∀ n : ℕ, c ≠ -(n : ℂ))
    (hdig : Complex.digamma c = 0) : c.im = 0 := by
  by_contra him_ne
  have hsum := Complex.hasSum_im (Complex.summable_gaussSeries c).hasSum
  have him_zero : (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (c + n))).im = 0 := by
    have h0 := congrArg Complex.im (Complex.digamma_eq_gaussSeries hreg)
    rw [hdig] at h0; simpa using h0.symm
  rw [him_zero] at hsum
  have hterm : ∀ n : ℕ, c.im / Complex.normSq (c + n) =
      (1 / ((n : ℂ) + 1) - 1 / (c + n)).im := fun n ↦ by
    simp only [one_div, Complex.sub_im, Complex.inv_im, Complex.add_im, Complex.natCast_im,
      Complex.one_im, add_zero]
    ring
  have hsum' : HasSum (fun n : ℕ ↦ c.im / Complex.normSq (c + n)) 0 := hsum.congr_fun hterm
  have hns_pos : ∀ n : ℕ, 0 < Complex.normSq (c + n) := fun n ↦
    Complex.normSq_pos.mpr fun h0 ↦ him_ne (by simpa using congrArg Complex.im h0)
  rcases lt_or_gt_of_ne him_ne with hneg | hpos
  · have hpos' : ∀ n : ℕ, 0 < (-c.im) / Complex.normSq (c + n) := fun n ↦
      div_pos (by linarith) (hns_pos n)
    have hsum_neg : HasSum (fun n : ℕ ↦ (-c.im) / Complex.normSq (c + n)) 0 := by
      simpa [neg_div] using hsum'.neg
    exact lt_irrefl 0 (hasSum_lt (f := 0) (i := 0) (fun n ↦ (hpos' n).le) (hpos' 0)
      hasSum_zero hsum_neg)
  · have hpos' : ∀ n : ℕ, 0 < c.im / Complex.normSq (c + n) := fun n ↦ div_pos hpos (hns_pos n)
    exact lt_irrefl 0 (hasSum_lt (f := 0) (i := 0) (fun n ↦ (hpos' n).le) (hpos' 0)
      hasSum_zero hsum')

/-- Every regular real critical point of `Real.Gamma` satisfies `|Real.Gamma x| ≤ 4`. -/
private lemma abs_real_Gamma_le_four_of_digamma_eq_zero {x : ℝ} (hreg : ∀ n : ℕ, x ≠ -(n : ℝ))
    (hdig : Real.digamma x = 0) : |Real.Gamma x| ≤ 4 := by
  have hx0 : x ≠ 0 := by simpa using hreg 0
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · let n : ℕ := ⌊-x⌋₊
    have hx_gt : -(n : ℝ) - 1 < x := by linarith [Nat.lt_floor_add_one (-x)]
    have hx_lt : x < -(n : ℝ) := lt_of_le_of_ne (by linarith [Nat.floor_le (by linarith : 0 ≤ -x)])
      (hreg n)
    let I : Set ℝ := Set.Ioo (-(n : ℝ) - 1) (-(n : ℝ))
    have hI_reg : ∀ t ∈ I, ∀ k : ℕ, t + (k : ℝ) ≠ 0 := fun t ht k hk ↦ by
      have hk_gt : n < k := by exact_mod_cast (by linarith [ht.2] : (n : ℝ) < k)
      have hk_lt : k < n + 1 := by exact_mod_cast (by linarith [ht.1] : (k : ℝ) < n + 1)
      omega
    have hI_reg' : ∀ t ∈ I, ∀ k : ℕ, t ≠ -(k : ℝ) := fun t ht k hk ↦ hI_reg t ht k (by linarith)
    have hdig_mono : StrictMonoOn Real.digamma I := by
      have hcont : ContinuousOn Real.digamma I := fun t ht ↦ by
        simpa [funext Real.polygamma_zero] using
          (Real.differentiableAt_polygamma 0 (hI_reg t ht)).continuousAt.continuousWithinAt
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) hcont fun t ht ↦ ?_
      rw [interior_Ioo] at ht; rw [← Real.polygamma_one]
      have hps' : HasSum (fun k : ℕ ↦ 1 / (t + (k : ℝ)) ^ 2) (Real.polygamma 1 t) :=
        (Real.hasSum_polygamma (le_refl 1) (hI_reg t ht)).congr_fun fun k ↦ by norm_num
      have hterm : ∀ k : ℕ, 0 < 1 / (t + (k : ℝ)) ^ 2 := fun k ↦
        div_pos one_pos (sq_pos_of_ne_zero (hI_reg t ht k))
      exact hasSum_lt (f := 0) (i := 0) (fun k ↦ (hterm k).le) (hterm 0) hasSum_zero hps'
    let m : ℝ := -(n : ℝ) - 1 / 2
    have hm_mem : m ∈ I := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hx_mem : x ∈ I := ⟨hx_gt, hx_lt⟩
    have hlog_cont : ∀ a b, Set.Icc a b ⊆ I →
        ContinuousOn (Real.log ∘ Real.Gamma) (Set.Icc a b) := fun a b hsub t ht ↦
      (Real.hasDerivAt_log_Gamma (hI_reg' t (hsub ht))).continuousAt.continuousWithinAt
    have hlog_diff : ∀ a b, Set.Icc a b ⊆ I →
        DifferentiableOn ℝ (Real.log ∘ Real.Gamma) (interior (Set.Icc a b)) := fun a b hsub t ht ↦
      (Real.hasDerivAt_log_Gamma (hI_reg' t (hsub (interior_subset ht)))).differentiableAt
        |>.differentiableWithinAt
    have hlog_le : Real.log (Real.Gamma x) ≤ Real.log (Real.Gamma m) := by
      rcases le_total x m with hxm | hmx
      · have hsub : Set.Icc x m ⊆ I := fun t ht ↦ ⟨hx_gt.trans_le ht.1, ht.2.trans_lt hm_mem.2⟩
        exact monotoneOn_of_deriv_nonneg (convex_Icc x m) (hlog_cont x m hsub) (hlog_diff x m hsub)
          (fun t ht ↦ by
            have htI : t ∈ I := hsub (interior_subset ht)
            rw [(Real.hasDerivAt_log_Gamma (hI_reg' t htI)).deriv, ← hdig]
            exact hdig_mono.monotoneOn hx_mem htI (interior_subset ht).1)
          (left_mem_Icc.mpr hxm) (right_mem_Icc.mpr hxm) hxm
      · have hsub : Set.Icc m x ⊆ I := fun t ht ↦ ⟨hm_mem.1.trans_le ht.1, ht.2.trans_lt hx_lt⟩
        exact antitoneOn_of_deriv_nonpos (convex_Icc m x) (hlog_cont m x hsub) (hlog_diff m x hsub)
          (fun t ht ↦ by
            have htI : t ∈ I := hsub (interior_subset ht)
            rw [(Real.hasDerivAt_log_Gamma (hI_reg' t htI)).deriv, ← hdig]
            exact hdig_mono.monotoneOn htI hx_mem (interior_subset ht).2)
          (left_mem_Icc.mpr hmx) (right_mem_Icc.mpr hmx) hmx
    rw [← Real.log_abs (Real.Gamma x), ← Real.log_abs (Real.Gamma m)] at hlog_le
    have habs_le : |Real.Gamma x| ≤ |Real.Gamma m| :=
      (Real.log_le_log_iff (abs_pos.mpr (Real.Gamma_ne_zero hreg))
        (abs_pos.mpr (Real.Gamma_ne_zero (hI_reg' m hm_mem)))).mp hlog_le
    exact habs_le.trans (by
      simpa [Complex.Gamma_ofReal] using
        norm_Gamma_le_four_of_re_eq_neg_nat_sub_half (s := (m : ℂ)) (n := n) (by simp [m]))
  · have hx_ge1 : 1 ≤ x := by
      by_contra hlt
      linarith [(Real.digamma_le_log_le hx_pos).1, Real.log_neg hx_pos (not_le.mp hlt)]
    have hx_le2 : x ≤ 2 := by
      by_contra hgt
      have hdig2 : 0 ≤ Real.digamma 2 := by
        have h := (Real.digamma_le_log_le one_pos).2
        norm_num at h
        exact h
      linarith [Real.strictMonoOn_digamma_Ioi (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
        hx_pos (not_le.mp hgt)]
    rw [abs_of_pos (Real.Gamma_pos_of_pos hx_pos)]
    exact (real_Gamma_le_one_of_mem_Icc ⟨hx_ge1, hx_le2⟩).trans (by norm_num)

/-- Every finite critical value of `Complex.Gamma` has modulus at most `4`. -/
theorem norm_le_four_of_mem_meromorphicCriticalValues_gamma {w : ℂ}
    (hw : w ∈ meromorphicCriticalValues Complex.Gamma) : ‖w‖ ≤ 4 := by
  obtain ⟨c, hc, rfl⟩ := mem_meromorphicCriticalValues_iff.mp hw
  obtain ⟨_, hc0, hderiv⟩ := mem_meromorphicCriticalPoints_iff.mp hc
  rw [meroEval_eq_self MeromorphicNFOn.Gamma] at hderiv ⊢
  have hreg : ∀ n : ℕ, c ≠ -(n : ℂ) := fun n hn ↦ by
    have hp : poleMultiplicity Complex.Gamma c = 1 := by
      simpa [hn] using poleMultiplicity_gammaTranslate 0 n
    omega
  have hdig : Complex.digamma c = 0 := by rw [Complex.digamma_def, logDeriv_apply, hderiv, zero_div]
  have hc_eq : c = (c.re : ℂ) :=
    Complex.ext rfl (by simpa using im_eq_zero_of_digamma_eq_zero hreg hdig)
  have hreg_re : ∀ n : ℕ, c.re ≠ -(n : ℝ) := fun n hn ↦
    hreg n (by rw [hc_eq, hn]; push_cast; rfl)
  have hdig_re : Real.digamma c.re = 0 := by
    have h0 := hdig; rw [hc_eq, Complex.digamma_ofReal] at h0; exact_mod_cast h0
  rw [hc_eq, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact abs_real_Gamma_le_four_of_digamma_eq_zero hreg_re hdig_re

/-- No continuous curve escaping to `∞` inside `1 ≤ Re z` can yield a nonzero finite asymptotic
value for `Complex.Gamma`, by path-lifting boundedness of `TauCeti.logGamma` and Stirling's
asymptotic formula on the right half-plane. -/
private lemma eq_zero_of_asymptotic_curve_re_ge_one {γ : ℝ → ℂ} {b : ℂ}
    (hγc : Continuous γ) (hγ_inf : Tendsto γ atTop (cobounded ℂ))
    (hγ_re : ∀ᶠ t in atTop, 1 ≤ (γ t).re)
    (hγb : Tendsto (fun t ↦ Complex.Gamma (γ t)) atTop (𝓝 b)) : b = 0 := by
  by_contra hb0
  have hdiv : Tendsto (fun t ↦ Complex.Gamma (γ t) / b) atTop (𝓝 1) := by
    simpa [div_self hb0] using hγb.div_const b
  have hball_slit : Metric.ball (1 : ℂ) (1 / 2) ⊆ Complex.slitPlane := fun z hz ↦ by
    rw [Complex.mem_slitPlane_iff]; left
    have hre : |(z - 1).re| < 1 / 2 :=
      (Complex.abs_re_le_norm (z - 1)).trans_lt (by simpa [dist_eq_norm] using hz)
    simp only [Complex.sub_re, Complex.one_re] at hre
    linarith [(abs_lt.mp hre).1]
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp
    (hγ_re.and (hdiv (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))))
  have hslit : ∀ t ∈ Ici T₁, γ t ∈ Complex.slitPlane := fun t ht ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [(hT₁ t ht).1]))
  let d : ℝ → ℂ := fun t ↦
    TauCeti.logGamma (γ t) - Complex.log b - Complex.log (Complex.Gamma (γ t) / b)
  have hgc : ContinuousOn (fun t ↦ TauCeti.logGamma (γ t)) (Ici T₁) :=
    TauCeti.differentiableOn_logGamma.continuousOn.comp hγc.continuousOn hslit
  have hLc : ContinuousOn (fun t ↦ Complex.log (Complex.Gamma (γ t) / b)) (Ici T₁) :=
    ContinuousOn.clog (((Complex.continuous_exp.comp_continuousOn hgc).div_const b).congr
      fun t ht ↦ by simp [TauCeti.exp_logGamma (hslit t ht)]) (fun t ht ↦ hball_slit (hT₁ t ht).2)
  have hdc : ContinuousOn d (Ici T₁) := (hgc.sub continuousOn_const).sub hLc
  have hd_exp : ∀ t ∈ Ici T₁, Complex.exp (d t) = 1 := fun t ht ↦ by
    have hG_ne : Complex.Gamma (γ t) ≠ 0 := by
      rw [← TauCeti.exp_logGamma (hslit t ht)]; exact Complex.exp_ne_zero _
    simp only [d, Complex.exp_sub, TauCeti.exp_logGamma (hslit t ht), Complex.exp_log hb0,
      Complex.exp_log (div_ne_zero hG_ne hb0)]
    field_simp [hb0, hG_ne]
  have hd_const : ∀ t ∈ Ici T₁, d t = d T₁ := fun t ht ↦
    TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one (isPreconnected_Ici.image d hdc)
      (by rintro _ ⟨u, hu, rfl⟩; exact hd_exp u hu) ⟨t, ht, rfl⟩ ⟨T₁, le_rfl, rfl⟩
  let c₀ : ℂ := Complex.log b + d T₁
  have hlogG_lim : Tendsto (fun t : ℝ ↦ TauCeti.logGamma (γ t)) atTop (𝓝 c₀) := by
    have hL_lim : Tendsto (fun t : ℝ ↦ Complex.log (Complex.Gamma (γ t) / b)) atTop (𝓝 0) := by
      simpa only [Complex.log_one] using hdiv.clog Complex.one_mem_slitPlane
    refine (by simpa using tendsto_const_nhds.add hL_lim :
      Tendsto (fun t : ℝ ↦ c₀ + Complex.log (Complex.Gamma (γ t) / b)) atTop (𝓝 c₀)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop T₁] with t ht
    have := hd_const t ht; dsimp [d, c₀] at this ⊢; linear_combination -this
  let M : ℝ := ‖c₀‖ + 1
  have hlogG_bdd : ∀ᶠ t in atTop, ‖TauCeti.logGamma (γ t)‖ ≤ M := by
    filter_upwards [hlogG_lim (Metric.ball_mem_nhds c₀ one_pos)] with t ht
    have htri := norm_add_le (TauCeti.logGamma (γ t) - c₀) c₀
    rw [sub_add_cancel] at htri
    have hdist : ‖TauCeti.logGamma (γ t) - c₀‖ < 1 := by simpa [dist_eq_norm] using ht
    dsimp [M]; linarith
  let C : ℝ := M + 2 + |Real.log (2 * Real.pi) / 2|
  let R_big : ℝ := max (Real.exp 20) (max C 1)
  have hnorm_atTop : Tendsto (fun t ↦ ‖γ t‖) atTop atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr hγ_inf
  obtain ⟨t, ht_ge, ht_bdd, ht_big⟩ := ((Filter.eventually_ge_atTop T₁).and
    (hlogG_bdd.and (hnorm_atTop.eventually (Filter.eventually_ge_atTop R_big)))).exists
  set s : ℂ := γ t; set x : ℝ := s.re; set y : ℝ := s.im; set r : ℝ := ‖s‖; set θ : ℝ := s.arg
  have hx1 : 1 ≤ x := (hT₁ t ht_ge).1
  have hs0 : s ≠ 0 := by
    intro h0
    have hx0 : x = 0 := by simp [x, h0]
    linarith
  have hr_exp : Real.exp 20 ≤ r := (le_max_left _ _).trans ht_big
  have hC_le_r : C ≤ r := ((le_max_left C 1).trans (le_max_right _ _)).trans ht_big
  have hr_ge1 : 1 ≤ r := ((le_max_right C 1).trans (le_max_right _ _)).trans ht_big
  have hlog_ge20 : (20 : ℝ) ≤ Real.log r := by
    simpa using Real.log_le_log (Real.exp_pos 20) hr_exp
  have hlog_le_r : Real.log r ≤ r := Real.log_le_self (zero_lt_one.trans_le hr_ge1).le
  have hθ_le : |θ| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith : 0 ≤ s.re)
  have hθ_le2 : |θ| ≤ 2 := hθ_le.trans (by linarith [Real.pi_le_four])
  have hstir := TauCeti.norm_logGamma_sub_stirling_le (s := s) (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith : |s.arg| ≤ Real.pi - Real.pi / 2) hs0
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hstir
  set S : ℂ := (s - 1 / 2) * Complex.log s - s + (Real.log (2 * Real.pi) / 2 : ℝ)
  have hS_norm : ‖S‖ ≤ M + 2 := by
    have htri := norm_add_le (TauCeti.logGamma s) (S - TauCeti.logGamma s)
    rw [add_sub_cancel, norm_sub_rev] at htri
    linarith [hstir.trans (div_le_self zero_le_two hr_ge1)]
  have hS_re : S.re = (x - 1 / 2) * Real.log r - y * θ - x + Real.log (2 * Real.pi) / 2 := by
    simp only [S, x, y, r, θ, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.log_re,
      Complex.log_im, Complex.ofReal_re, Complex.sub_im, one_div, Complex.inv_re,
      Complex.normSq_ofNat, Complex.re_ofNat, Complex.inv_im, Complex.im_ofNat]; norm_num
  have hS_im : S.im = y * (Real.log r - 1) + (x - 1 / 2) * θ := by
    simp only [S, x, y, r, θ, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.log_re,
      Complex.log_im, Complex.ofReal_im, Complex.sub_re, one_div, Complex.inv_re,
      Complex.normSq_ofNat, Complex.re_ofNat, Complex.inv_im, Complex.im_ofNat]; ring
  have hre_abs : |(x - 1 / 2) * Real.log r - y * θ - x| ≤ C := by
    have h1 : |S.re| ≤ M + 2 := (Complex.abs_re_le_norm S).trans hS_norm
    rw [hS_re] at h1
    have h2 := abs_sub ((x - 1 / 2) * Real.log r - y * θ - x + Real.log (2 * Real.pi) / 2)
      (Real.log (2 * Real.pi) / 2)
    rw [add_sub_cancel_right] at h2; dsimp [C]; linarith
  have him_abs : |y * (Real.log r - 1) + (x - 1 / 2) * θ| ≤ C := by
    have h1 : |S.im| ≤ M + 2 := (Complex.abs_im_le_norm S).trans hS_norm
    rw [hS_im] at h1; dsimp [C]; linarith [abs_nonneg (Real.log (2 * Real.pi) / 2)]
  have hy_le_r : |y| ≤ r := Complex.abs_im_le_norm s
  have hyθ : y * θ ≤ 2 * r :=
    (le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg y, abs_nonneg θ])
  have hx_bound : x ≤ r / 2 := by
    have hre_up : (x - 1 / 2) * Real.log r - y * θ - x ≤ C := (abs_le.mp hre_abs).2
    have h19 : 19 * x ≤ x * (Real.log r - 1) := by nlinarith
    linarith
  have hy_ge : r / 2 ≤ |y| := by
    have hsq : x ^ 2 + y ^ 2 = r ^ 2 := by
      have h := Complex.normSq_eq_norm_sq s
      rw [Complex.normSq_apply] at h; dsimp [x, y, r]; linarith
    exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith) (abs_nonneg y)
  have him_dom : |y| * (Real.log r - 1) ≤ |(x - 1 / 2) * θ| + C := by
    have htri := abs_sub (y * (Real.log r - 1) + (x - 1 / 2) * θ) ((x - 1 / 2) * θ)
    rw [add_sub_cancel_right] at htri
    have h1 : |y * (Real.log r - 1)| ≤ |(x - 1 / 2) * θ| + C := by linarith
    rwa [abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.log r - 1)] at h1
  have hcross : |(x - 1 / 2) * θ| ≤ r := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ x - 1 / 2)]; nlinarith [abs_nonneg θ]
  have hbig_lhs : (19 / 2 : ℝ) * r ≤ |y| * (Real.log r - 1) := by nlinarith
  linarith

/-- Every finite asymptotic value of `Complex.Gamma` has modulus at most `4`. -/
theorem norm_le_four_of_mem_finiteAsymptoticValues_gamma {b : ℂ}
    (hb : b ∈ finiteAsymptoticValues Complex.Gamma) : ‖b‖ ≤ 4 := by
  obtain ⟨γ, hγc, hγ_inf, _, hγb⟩ :=
    (mem_finiteAsymptoticValues_iff_exists_pole_free_curve MeromorphicOn.Gamma).mp hb
  rw [meroEval_eq_self MeromorphicNFOn.Gamma] at hγb
  by_cases hre_ge : ∀ᶠ t in atTop, 1 ≤ (γ t).re
  · rw [eq_zero_of_asymptotic_curve_re_ge_one hγc hγ_inf hre_ge hγb, norm_zero]; norm_num
  · have hfreq_le : ∃ᶠ t in atTop, (γ t).re ≤ 1 :=
      (Filter.not_eventually.mp hre_ge).mono fun _ h ↦ (not_le.mp h).le
    have hfreq_four : ∃ᶠ t in atTop, ‖Complex.Gamma (γ t)‖ ≤ 4 := by
      rw [Filter.frequently_atTop]; intro T
      by_cases hre_le : ∀ᶠ t in atTop, (γ t).re ≤ 1
      · obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hre_le
        let T₁ := max T T₀
        by_cases him : ∃ s ≥ T₁, 1 ≤ |(γ s).im|
        · obtain ⟨s, hs, hsim⟩ := him
          exact ⟨s, (le_max_left T T₀).trans hs,
            (norm_Gamma_le_one_of_re_le_one_of_one_le_abs_im
              (hT₀ s ((le_max_right T T₀).trans hs)) hsim).trans (by norm_num)⟩
        · push Not at him
          let n : ℕ := ⌈|(γ T₁).re|⌉₊ + 1
          have htarget_lt : -(n : ℝ) - 1 / 2 < (γ T₁).re := by
            have := Nat.le_ceil |(γ T₁).re|; have := neg_abs_le (γ T₁).re
            dsimp [n]; push_cast; linarith
          have hnorm_top := tendsto_norm_atTop_iff_cobounded.mpr hγ_inf
          obtain ⟨t₂, ht₂_ge, ht₂_norm⟩ := ((Filter.eventually_ge_atTop T₁).and
            (hnorm_top.eventually (Filter.eventually_ge_atTop ((n : ℝ) + 3)))).exists
          have hre_t₂_le : (γ t₂).re ≤ 1 := hT₀ t₂ ((le_max_right T T₀).trans ht₂_ge)
          have him_t₂_lt : |(γ t₂).im| < 1 := him t₂ ht₂_ge
          have hnorm_sum : ‖γ t₂‖ ≤ |(γ t₂).re| + |(γ t₂).im| := by
            have h := norm_add_le ((γ t₂).re : ℂ) ((γ t₂).im * Complex.I)
            simpa [Complex.re_add_im, Complex.norm_real, norm_mul, Complex.norm_I] using h
          have hre_t₂_neg : (γ t₂).re ≤ -(n : ℝ) - 1 / 2 := by
            have habs_gt : (n : ℝ) + 2 < |(γ t₂).re| := by linarith
            rcases le_or_gt 0 (γ t₂).re with hnn | hneg
            · rw [abs_of_nonneg hnn] at habs_gt; linarith [Nat.cast_nonneg (α := ℝ) n]
            · rw [abs_of_neg hneg] at habs_gt; linarith
          obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' ht₂_ge
            (Complex.continuous_re.comp hγc).continuousOn ⟨hre_t₂_neg, htarget_lt.le⟩
          exact ⟨s, (le_max_left T T₀).trans hs_mem.1,
            norm_Gamma_le_four_of_re_eq_neg_nat_sub_half hs_eq⟩
      · have hfreq_ge : ∃ᶠ t in atTop, 1 ≤ (γ t).re :=
          (Filter.not_eventually.mp hre_le).mono fun _ h ↦ (not_le.mp h).le
        obtain ⟨t₁, ht₁_ge, ht₁_le⟩ := Filter.frequently_atTop.mp hfreq_le T
        obtain ⟨t₂, ht₂_ge, ht₂_ge1⟩ := Filter.frequently_atTop.mp hfreq_ge t₁
        obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc ht₂_ge
          (Complex.continuous_re.comp hγc).continuousOn ⟨ht₁_le, ht₂_ge1⟩
        change (γ s).re = 1 at hs_eq
        have hG1 := Complex.norm_Gamma_le_Gamma_re (s := γ s) (by linarith)
        rw [hs_eq, Real.Gamma_one] at hG1
        exact ⟨s, ht₁_ge.trans hs_mem.1, by linarith⟩
    exact isClosed_Iic.mem_of_frequently_of_tendsto hfreq_four hγb.norm

/-- Every finite singular value of `Complex.Gamma` has modulus at most `4`. -/
theorem norm_le_four_of_mem_finiteSingularValues_gamma {w : ℂ}
    (hw : w ∈ finiteSingularValues Complex.Gamma) : ‖w‖ ≤ 4 := by
  rcases mem_finiteSingularValues_iff.mp hw with hcv | hav
  · exact norm_le_four_of_mem_meromorphicCriticalValues_gamma hcv
  · exact norm_le_four_of_mem_finiteAsymptoticValues_gamma hav

/-- `Complex.Gamma` belongs to the Eremenko–Lyubich class $\mathcal{B}$. -/
theorem inClassB_gamma : InClassB Complex.Gamma := by
  rw [inClassB_iff]
  refine ⟨MeromorphicOn.Gamma, (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr ⟨4, ?_⟩⟩
  exact fun _ hw ↦ mem_closedBall_zero_iff.mpr (norm_le_four_of_mem_finiteSingularValues_gamma hw)

/-- Translation invariance of the finite singular value set for `gammaTranslate`. -/
theorem finiteSingularValues_gammaTranslate (a : ℂ) :
    finiteSingularValues (gammaTranslate a) = finiteSingularValues Complex.Gamma := by
  have hcv : meromorphicCriticalValues (gammaTranslate a) =
      meromorphicCriticalValues Complex.Gamma := by
    ext w
    simp only [mem_meromorphicCriticalValues_iff, mem_meromorphicCriticalPoints_iff,
      meroEval_gammaTranslate, meroEval_eq_self MeromorphicNFOn.Gamma]
    constructor
    · rintro ⟨c, ⟨_, hc0, hderiv⟩, rfl⟩
      refine ⟨c + a, ⟨MeromorphicOn.Gamma, ?_, ?_⟩, rfl⟩
      · rwa [← poleMultiplicity_gammaTranslate_eq a c]
      · simpa [gammaTranslate_def, deriv_comp_add_const] using hderiv
    · rintro ⟨c, ⟨_, hc0, hderiv⟩, rfl⟩
      refine ⟨c - a, ⟨meromorphicOn_gammaTranslate a, ?_, ?_⟩, by simp⟩
      · rw [poleMultiplicity_gammaTranslate_eq, sub_add_cancel]; exact hc0
      · change deriv (fun z : ℂ ↦ Complex.Gamma (z + a)) (c - a) = 0
        rw [deriv_comp_add_const, sub_add_cancel]; exact hderiv
  have hav : finiteAsymptoticValues (gammaTranslate a) = finiteAsymptoticValues Complex.Gamma := by
    ext w; rw [mem_finiteAsymptoticValues_iff, mem_finiteAsymptoticValues_iff]
    exact isMeromorphicAsymptoticValue_gammaTranslate_iff a (w : OnePoint ℂ)
  rw [finiteSingularValues_def, finiteSingularValues_def, hcv, hav]

/-- Every translated Euler Gamma function belongs to the Eremenko–Lyubich class $\mathcal{B}$. -/
theorem inClassB_gammaTranslate (a : ℂ) : InClassB (gammaTranslate a) := by
  rw [inClassB_iff, finiteSingularValues_gammaTranslate]
  exact ⟨meromorphicOn_gammaTranslate a, inClassB_gamma.isBounded_finiteSingularValues⟩

end ClassBGamma

/-! ### Section 4: Critical Exponent $\delta_1(\Gamma_a) = 0$ and Lemma 6.3 -/

section CriticalExponentAndLemma63

private lemma two_pow_pred_le_factorial (n : ℕ) : 2 ^ (n - 1) ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ k =>
      calc 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        _ ≤ (k + 2) * (k + 1).factorial := Nat.mul_le_mul (by omega) ih
        _ = (k + 2).factorial := (Nat.factorial_succ (k + 1)).symm

/-- For every `t > 0`, the simple-pole series of `gammaTranslate a` converges. -/
theorem poleSeriesSummable_gammaTranslate_one (a : ℂ) {t : ℝ} (ht : 0 < t) :
    poleSeriesSummable (gammaTranslate a) (meromorphicPolesLE (gammaTranslate a) 1) 1 t := by
  classical
  rw [poleSeriesSummable_iff]
  let g : ℂ → ℝ := fun z ↦ (poleScale (gammaTranslate a) z / ‖z‖ ^ (1 + 1 / ((1 : ℕ) : ℝ))) ^ t
  let fNat : ℕ → ℝ := fun n ↦ if -(n : ℂ) - a = 0 then 0 else g (-(n : ℂ) - a)
  have hfNat_nn : ∀ n : ℕ, 0 ≤ fNat n := fun n ↦ by
    dsimp [fNat, g]; split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg
        (div_nonneg (poleScale_nonneg _ _) (Real.rpow_nonneg (norm_nonneg _) _)) t
  let q : ℝ := (2 : ℝ) ^ (-t)
  have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ) ^ t * q ^ n) :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos ht))).mul_left ((2 : ℝ) ^ t)
  have hfNat_sum : Summable fNat := by
    refine hgeom.of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop (⌈‖a‖⌉₊ + 1)] with n hn
    have hnorm_ge1 : 1 ≤ ‖-(n : ℂ) - a‖ := by
      have hnR : (⌈‖a‖⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
      have htri : (n : ℝ) - ‖a‖ ≤ ‖(n : ℂ) + a‖ := by
        simpa only [Complex.norm_natCast] using norm_sub_le_norm_add (n : ℂ) a
      rw [show -(n : ℂ) - a = -((n : ℂ) + a) by ring, norm_neg]
      linarith [Nat.le_ceil ‖a‖]
    have hne0 : -(n : ℂ) - a ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hnorm_ge1)
    rw [Real.norm_of_nonneg (hfNat_nn n)]
    dsimp [fNat, g]; split_ifs with h0
    · exact absurd h0 hne0
    rw [poleScale_gammaTranslate]
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hdiv_le : (n.factorial : ℝ)⁻¹ / ‖-(n : ℂ) - a‖ ^ (1 + 1 / ((1 : ℕ) : ℝ)) ≤
        ((2 : ℝ) ^ (n - 1))⁻¹ :=
      (div_le_self (inv_nonneg.mpr hfac_pos.le) (Real.one_le_rpow hnorm_ge1 (by norm_num))).trans
        (inv_anti₀ (by positivity) (by exact_mod_cast two_pow_pred_le_factorial n))
    refine (Real.rpow_le_rpow (div_nonneg (inv_nonneg.mpr hfac_pos.le) (by positivity))
      hdiv_le ht.le).trans_eq ?_
    have hinv_rpow : (((2 : ℝ) ^ (n - 1))⁻¹) ^ t = q ^ (n - 1) := by
      dsimp [q]
      rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_natCast (2 : ℝ) (n - 1), ← Real.rpow_mul zero_le_two, mul_comm,
        Real.rpow_mul zero_le_two, Real.rpow_natCast]
    rw [hinv_rpow, show q ^ n = q * q ^ (n - 1) by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ'],
      ← mul_assoc, show (2 : ℝ) ^ t * q = 1 by
        dsimp [q]; rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero], one_mul]
  let S := meromorphicPolesLE (gammaTranslate a) 1
  have hmem_nat : ∀ z : ↥(S \ {0}), ∃ n : ℕ, (z : ℂ) = -(n : ℂ) - a := fun z ↦ by
    have hp : (z : ℂ) ∈ meromorphicPoles (gammaTranslate a) :=
      meromorphicPolesLE_subset (gammaTranslate a) 1 z.2.1
    rwa [meromorphicPoles_gammaTranslate] at hp
  let idx : ↥(S \ {0}) → ℕ := fun z ↦ Classical.choose (hmem_nat z)
  have hidx_spec : ∀ z : ↥(S \ {0}), (z : ℂ) = -(idx z : ℂ) - a := fun z ↦
    Classical.choose_spec (hmem_nat z)
  have hidx_inj : Function.Injective idx := fun z₁ z₂ h ↦
    Subtype.ext (by rw [hidx_spec z₁, hidx_spec z₂, h])
  refine (hfNat_sum.comp_injective hidx_inj).congr fun z ↦ ?_
  dsimp only [Function.comp_apply, fNat, g]
  split_ifs with h0
  · exact absurd (by rw [hidx_spec z]; exact h0) z.2.2
  · rw [← hidx_spec z]

/-- The truncated critical exponent of `gammaTranslate a` at `M = 1` vanishes:
`poleSeriesCriticalExponentLE (gammaTranslate a) 1 = 0`. -/
theorem poleSeriesCriticalExponentLE_gammaTranslate_one (a : ℂ) :
    poleSeriesCriticalExponentLE (gammaTranslate a) 1 = 0 := by
  rw [poleSeriesCriticalExponentLE_def, poleMultiplicityLimsupLE_gammaTranslate_one,
    poleSeriesCriticalExponentOn_def]
  let S := meromorphicPolesLE (gammaTranslate a) 1
  let T : Set ℝ := {t : ℝ | poleSeriesSummable (gammaTranslate a) S 1 t}
  have hnot_nonpos : ∀ t ≤ 0, t ∉ T := fun t ht ↦ by
    refine not_poleSeriesSummable_of_nonpos (meromorphicOn_gammaTranslate a)
      (meromorphicPolesLE_subset _ 1) (infinite_meromorphicPolesLE_gammaTranslate_one a)
      (C := 1) one_pos ?_ ht
    have hfar := (tendsto_norm_cofinite_of_subset_meromorphicPoles (S := S \ {0})
      (sdiff_subset.trans (meromorphicPolesLE_subset (gammaTranslate a) 1)))
      (Filter.Ici_mem_atTop (1 : ℝ))
    filter_upwards [hfar] with z hz
    have hp : (z : ℂ) ∈ meromorphicPoles (gammaTranslate a) :=
      meromorphicPolesLE_subset (gammaTranslate a) 1 z.2.1
    rw [meromorphicPoles_gammaTranslate] at hp
    obtain ⟨n, hn⟩ := hp
    have hscale : poleScale (gammaTranslate a) (z : ℂ) ≤ 1 := by
      rw [hn, poleScale_gammaTranslate]
      exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.factorial_pos n))
    have hpow : (1 : ℝ) ≤ ‖(z : ℂ)‖ ^ (1 + 1 / ((1 : ℕ) : ℝ)) :=
      Real.one_le_rpow hz (by norm_num)
    linarith
  have hge0 : ∀ t ∈ T, 0 ≤ t := fun t ht ↦ by
    by_contra hlt; exact hnot_nonpos t (le_of_lt (not_le.mp hlt)) ht
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    exact csInf_le ⟨0, hge0⟩ (poleSeriesSummable_gammaTranslate_one a hε)
  · exact le_csInf ⟨1, poleSeriesSummable_gammaTranslate_one a one_pos⟩ hge0

/-- Quantitative version of Lemma 6.3: for every `a : ℂ` and every `R ≥ 5`,
`dimH (escapingThroughPoles (gammaTranslate a) 1 R) = 0`. -/
theorem dimH_escapingThroughPoles_gammaTranslate_one (a : ℂ) {R : ℝ} (hR : 5 ≤ R) :
    dimH (escapingThroughPoles (gammaTranslate a) 1 R) = 0 := by
  have hcl : closure (finiteSingularValues (gammaTranslate a)) ⊆ Metric.ball (0 : ℂ) 5 := by
    have hsub : finiteSingularValues (gammaTranslate a) ⊆ Metric.closedBall (0 : ℂ) 4 := fun _ hw ↦
      mem_closedBall_zero_iff.mpr (norm_le_four_of_mem_finiteSingularValues_gamma
        (finiteSingularValues_gammaTranslate a ▸ hw))
    exact (closure_minimal hsub isClosed_closedBall).trans (closedBall_subset_ball (by norm_num))
  have hle := dimH_escapingThroughPoles_le (inClassB_gammaTranslate a)
    (by norm_num : (0 : ℝ) < 5) hcl 1 hR
  rw [poleSeriesCriticalExponentLE_gammaTranslate_one a, ENNReal.ofReal_zero] at hle
  exact le_antisymm hle zero_le

/-- **Lemma 6.3 (`main.tex:1403-1415`).** For every shift `a : ℂ`, there exists `R₁ > 0` such that
for all `R ≥ R₁`, the set of orbits of `gammaTranslate a` escaping through simple poles has
Hausdorff dimension `0`. -/
theorem lemma6_3_gammaTranslate (a : ℂ) :
    ∃ R₁ > 0, ∀ R ≥ R₁, dimH (escapingThroughPoles (gammaTranslate a) 1 R) = 0 :=
  ⟨5, by norm_num, fun _ hR ↦ dimH_escapingThroughPoles_gammaTranslate_one a hR⟩

/-- **Equation (25) (`main.tex:1390-1393`, `\label{220210326}`).** For every shift `a : ℂ`,
the translated Euler Gamma function `gammaTranslate a` has escaping set of full planar Hausdorff
dimension `2`. -/
theorem dimH_meromorphicEscapingSet_gammaTranslate (a : ℂ) :
    dimH (meromorphicEscapingSet (gammaTranslate a)) = 2 :=
  dimH_meromorphicEscapingSet_eq_two_of_asymptoticValue_infty (gammaTranslate a)
    (isTranscendental_gammaTranslate a) (isFiniteNevanlinnaOrder_gammaTranslate a)
    (inClassB_gammaTranslate a) (isMeromorphicAsymptoticValue_gammaTranslate_infty a)

/-- For every shift `a : ℂ` and threshold `R : ℝ`,
`dimH (meromorphicEventuallyLargeSet (gammaTranslate a) R) = 2`. -/
theorem dimH_meromorphicEventuallyLargeSet_gammaTranslate (a : ℂ) (R : ℝ) :
    dimH (meromorphicEventuallyLargeSet (gammaTranslate a) R) = 2 :=
  dimH_meromorphicEventuallyLargeSet_eq_two_of_asymptoticValue_infty
    (isTranscendental_gammaTranslate a) (isFiniteNevanlinnaOrder_gammaTranslate a)
    (inClassB_gammaTranslate a) (isMeromorphicAsymptoticValue_gammaTranslate_infty a) R

/-- Contrast between logarithmic-tract escaping orbits and simple-pole escaping orbits of
`gammaTranslate a` (`main.tex:1394-1415`): for every `a : ℂ` and `R ≥ 5`, removing all points
whose orbits eventually stay inside `escapingThroughPoles (gammaTranslate a) 1 R` leaves an
escaping subset of full Hausdorff dimension `2`. -/
theorem dimH_meromorphicEscapingSet_sdiff_escapingThroughPoles_gammaTranslate (a : ℂ)
    {R : ℝ} (hR : 5 ≤ R) :
    dimH (meromorphicEscapingSet (gammaTranslate a) \
      escapingThroughPoles (gammaTranslate a) 1 R) = 2 := by
  refine le_antisymm (dimH_complex_le_two _) ?_
  have hcov : meromorphicEscapingSet (gammaTranslate a) ⊆
      (meromorphicEscapingSet (gammaTranslate a) \
        escapingThroughPoles (gammaTranslate a) 1 R) ∪
        escapingThroughPoles (gammaTranslate a) 1 R := fun z hz ↦ by
    by_cases hp : z ∈ escapingThroughPoles (gammaTranslate a) 1 R
    · exact Or.inr hp
    · exact Or.inl ⟨hz, hp⟩
  calc (2 : ℝ≥0∞)
      = dimH (meromorphicEscapingSet (gammaTranslate a)) :=
        (dimH_meromorphicEscapingSet_gammaTranslate a).symm
    _ ≤ dimH ((meromorphicEscapingSet (gammaTranslate a) \
          escapingThroughPoles (gammaTranslate a) 1 R) ∪
          escapingThroughPoles (gammaTranslate a) 1 R) := dimH_mono hcov
    _ = max (dimH (meromorphicEscapingSet (gammaTranslate a) \
          escapingThroughPoles (gammaTranslate a) 1 R))
          (dimH (escapingThroughPoles (gammaTranslate a) 1 R)) := dimH_union _ _
    _ = dimH (meromorphicEscapingSet (gammaTranslate a) \
          escapingThroughPoles (gammaTranslate a) 1 R) := by
        rw [dimH_escapingThroughPoles_gammaTranslate_one a hR, max_eq_left zero_le]

end CriticalExponentAndLemma63

end Papers.arxiv_2103_02254
