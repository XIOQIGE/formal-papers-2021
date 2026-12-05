module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "A continuous version of
   multiple zeta functions and multiple zeta values", arXiv:2111.15062,
   https://arxiv.org/abs/2111.15062, DOI: https://doi.org/10.5802/crmath.440. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15062.AnalyticContinuation
public import Papers.arxiv_2111_15062.Simplex

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Coordinate Change and Pole Structure for Continuous Multiple Zeta Functions

This module formalizes the prefix-minimum indexing, coordinate change, pole hyperplane
structure, and counterexample to the literal pole formula of Proposition `\label{ac}` in Section 2
of Jiangtao Li's paper `"A continuous version of multiple zeta functions and multiple zeta
values"` (`arXiv:2111.15062v2`, `main.tex`, v2 lines 120–125 and
267–313):

1. Prefix-minimum indexing $m_i = \min_{j \le i} \sigma(j)$, its dual tail start
   $a(\sigma, p) = \min_{k \le p} \sigma^{-1}(k)$, and the true pole hyperplane sets
   `sigmaTruePoleSet σ`, `cmzvPoleSet r`, `sigmaPoleHyperplanesAt σ s₀`, and
   `cmzvPoleHyperplanesAt s₀`.
2. The exact coordinate change $x_q = \prod_{p \ge q} y_p$ from the open unit cube $(0, 1)^r$ to
   `openSimplex r` (`contMZVSimplexIntegral_eq_cube_integral`).
3. A concrete counterexample (`prop_ac_literal_counterexample`) disproving the literal pole-set
   formula stated in Proposition `\label{ac}` at $r = 2$, $\sigma = (1\;2)$, $z_0 = (2, 1)$.

The global meromorphic continuation theorems (repaired Proposition `\label{ac}` and Theorem
`\label{cmzv}`) are proved on top of this module in
`Papers/arxiv_2111_15062/MeromorphicTheorem.lean`.

## Main declarations

- `Papers.arxiv_2111_15062.sigmaPrefixMin`, `Papers.arxiv_2111_15062.sigmaTailStart`:
  prefix-minimum indexing $m_i = \min_{j \le i} \sigma(j)$ and its dual tail start
  $a(\sigma, p) = \min_{k \le p} \sigma^{-1}(k)$.
- `Papers.arxiv_2111_15062.propAcLiteralPoleSet`,
  `Papers.arxiv_2111_15062.prop_ac_literal_counterexample`: the literal pole set from
  Proposition `\label{ac}` and its disproof at $r = 2$, $\sigma = \mathrm{swap}\;0\;1$,
  $z_0 = (2, 1)$.
- `Papers.arxiv_2111_15062.simplexCoordMap`, `Papers.arxiv_2111_15062.sigmaYExponent`,
  `Papers.arxiv_2111_15062.sigmaBasePoly`, `Papers.arxiv_2111_15062.sigmaPhi`,
  `Papers.arxiv_2111_15062.contMZVSimplexIntegral_eq_cube_integral`: exact $y$-coordinate
  change $x_q = \prod_{p \ge q} y_p$ on `openSimplex r`.
- `Papers.arxiv_2111_15062.sigmaTruePoleSet`, `Papers.arxiv_2111_15062.cmzvPoleSet`,
  `Papers.arxiv_2111_15062.sigmaPoleHyperplanesAt`,
  `Papers.arxiv_2111_15062.cmzvPoleHyperplanesAt`: true pole hyperplanes for $I_\sigma$ and
  $\zeta^{\mathcal{C}}$.

## Source correspondence

- Proposition `\label{ac}` (`v2 lines 267–308`): `sigmaPrefixMin`, `propAcLiteralPoleSet`,
  `prop_ac_literal_counterexample`, `contMZVSimplexIntegral_eq_cube_integral`,
  `sigmaTruePoleSet`, `sigmaPoleHyperplanesAt`.
- Theorem `\label{cmzv}` (`v2 lines 120–125`, `310`): `cmzvPoleSet`, `cmzvPoleHyperplanesAt`.

## Formalization Notes

In Proposition `\label{ac}` (`v2 lines 267–308`), `line 282` miswrites $\prod_j x_{m_j}^{s_j}
x_j^{-2}$ as $\prod_j x_j^{m_j s_j - 2}$, yielding the false pole equations
$m_1 s_1 + \cdots + m_q s_q = (q + 1) - k_q$. This literal statement is disproved in
`prop_ac_literal_counterexample`, and the corrected pole hyperplanes
$\sum_{j : m_j \le p} s_j = (p + 1) - n$ (which are tail-sum hyperplanes contained in
`cmzvPoleSet r`) are established in `Papers/arxiv_2111_15062/MeromorphicTheorem.lean`; see
`Papers/arxiv_2111_15062/README.md`.
-/

public section

namespace Papers.arxiv_2111_15062

open Filter MeasureTheory Metric Set Topology

/-! ### 1. Prefix-Minimum Indexing and Pole Hyperplanes -/

section Indexing

/-- Prefix minimum $m_i = \min_{j \le i} \sigma(j)$ for a permutation $\sigma \in S_r$. -/
def sigmaPrefixMin {r : ℕ} (σ : Equiv.Perm (Fin r)) (i : Fin r) : Fin r :=
  ((Finset.Iic i).image σ).min' ⟨σ i, Finset.mem_image_of_mem σ (Finset.mem_Iic.mpr le_rfl)⟩

/-- Definitional characterization of `sigmaPrefixMin`. -/
lemma sigmaPrefixMin_def {r : ℕ} (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    sigmaPrefixMin σ i =
      ((Finset.Iic i).image σ).min'
        ⟨σ i, Finset.mem_image_of_mem σ (Finset.mem_Iic.mpr le_rfl)⟩ := by
  rfl

lemma sigmaPrefixMin_le {r : ℕ} (σ : Equiv.Perm (Fin r)) {j i : Fin r} (hji : j ≤ i) :
    sigmaPrefixMin σ i ≤ σ j := by
  rw [sigmaPrefixMin_def]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem σ (Finset.mem_Iic.mpr hji))

lemma exists_sigmaPrefixMin_eq {r : ℕ} (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    ∃ j ≤ i, σ j = sigmaPrefixMin σ i := by
  have hmem : sigmaPrefixMin σ i ∈ (Finset.Iic i).image σ := by
    rw [sigmaPrefixMin_def]
    exact Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
  exact ⟨j, Finset.mem_Iic.mp hj, hjeq⟩

lemma sigmaPrefixMin_antitone {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    Antitone (sigmaPrefixMin σ) := by
  intro i₁ i₂ hle
  obtain ⟨j, hj, hjeq⟩ := exists_sigmaPrefixMin_eq σ i₁
  rw [← hjeq]
  exact sigmaPrefixMin_le σ (hj.trans hle)

lemma sigmaPrefixMin_last {r : ℕ} (hr : 1 ≤ r) (σ : Equiv.Perm (Fin r)) :
    sigmaPrefixMin σ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = ⟨0, hr⟩ := by
  apply le_antisymm
  · let j : Fin r := σ.symm ⟨0, hr⟩
    have hj : j ≤ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
      rw [Fin.le_iff_val_le_val]; dsimp; omega
    calc sigmaPrefixMin σ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
        ≤ σ j := sigmaPrefixMin_le σ hj
      _ = ⟨0, hr⟩ := Equiv.apply_symm_apply σ _
  · exact Fin.le_iff_val_le_val.mpr (Nat.zero_le _)

/-- Dual tail start $a(\sigma, p) = \min_{k \le p} \sigma^{-1}(k)$ satisfying
`sigmaPrefixMin σ j ≤ p ↔ sigmaTailStart σ p ≤ j`. -/
def sigmaTailStart {r : ℕ} (σ : Equiv.Perm (Fin r)) (p : Fin r) : Fin r :=
  ((Finset.Iic p).image σ.symm).min'
    ⟨σ.symm p, Finset.mem_image_of_mem σ.symm (Finset.mem_Iic.mpr le_rfl)⟩

/-- Definitional characterization of `sigmaTailStart`. -/
lemma sigmaTailStart_def {r : ℕ} (σ : Equiv.Perm (Fin r)) (p : Fin r) :
    sigmaTailStart σ p =
      ((Finset.Iic p).image σ.symm).min'
        ⟨σ.symm p, Finset.mem_image_of_mem σ.symm (Finset.mem_Iic.mpr le_rfl)⟩ := by
  rfl

lemma sigmaPrefixMin_le_iff_sigmaTailStart_le {r : ℕ} (σ : Equiv.Perm (Fin r)) (j p : Fin r) :
    sigmaPrefixMin σ j ≤ p ↔ sigmaTailStart σ p ≤ j := by
  constructor
  · intro h
    obtain ⟨i, hij, hi⟩ := exists_sigmaPrefixMin_eq σ j
    have hik : σ i ≤ p := hi.symm ▸ h
    have hle : sigmaTailStart σ p ≤ σ.symm (σ i) := by
      rw [sigmaTailStart_def]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem σ.symm (Finset.mem_Iic.mpr hik))
    rw [Equiv.symm_apply_apply] at hle
    exact hle.trans hij
  · intro h
    have hmem : sigmaTailStart σ p ∈ (Finset.Iic p).image σ.symm := by
      rw [sigmaTailStart_def]
      exact Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨k, hk, hkeq⟩
    have hle : sigmaPrefixMin σ j ≤ σ (sigmaTailStart σ p) := sigmaPrefixMin_le σ h
    rw [← hkeq, Equiv.apply_symm_apply] at hle
    exact hle.trans (Finset.mem_Iic.mp hk)

lemma sigmaTailStart_antitone {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    Antitone (sigmaTailStart σ) := by
  intro p₁ p₂ hle
  rw [← sigmaPrefixMin_le_iff_sigmaTailStart_le]
  exact ((sigmaPrefixMin_le_iff_sigmaTailStart_le σ _ p₁).mpr le_rfl).trans hle

lemma filter_sigmaPrefixMin_le_eq_Ici {r : ℕ} (σ : Equiv.Perm (Fin r)) (p : Fin r) :
    Finset.univ.filter (fun j : Fin r ↦ sigmaPrefixMin σ j ≤ p) =
      Finset.Ici (sigmaTailStart σ p) := by
  ext j
  simp [sigmaPrefixMin_le_iff_sigmaTailStart_le]

lemma succ_le_sub_sigmaTailStart {r : ℕ} (σ : Equiv.Perm (Fin r)) (p : Fin r) :
    p.1 + 1 ≤ r - (sigmaTailStart σ p).1 := by
  have hsub : (Finset.Iic p).image σ.symm ⊆ Finset.Ici (sigmaTailStart σ p) := by
    intro j hj
    rw [Finset.mem_Ici, sigmaTailStart_def]
    exact Finset.min'_le _ _ hj
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ σ.symm.injective, Fin.card_Iic, Fin.card_Ici] at hcard
  exact hcard

/-- The literal pole set claimed in Proposition `\label{ac}` (`main.tex`, v2 lines 270–272):
$m_1 s_1 + \cdots + m_q s_q = (q + 1) - k_q$ with $k_q \ge 1$. -/
def propAcLiteralPoleSet {r : ℕ} (σ : Equiv.Perm (Fin r)) : Set (Fin r → ℂ) :=
  {s | ∃ (q : Fin r) (k : ℕ), 1 ≤ k ∧
    ∑ i ∈ Finset.Iic q, (((sigmaPrefixMin σ i).1 + 1 : ℕ) : ℂ) * s i =
      ((q.1 + 2 : ℕ) : ℂ) - (k : ℂ)}

/-- Definitional characterization of `propAcLiteralPoleSet`. -/
lemma propAcLiteralPoleSet_def {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    propAcLiteralPoleSet σ =
      {s | ∃ (q : Fin r) (k : ℕ), 1 ≤ k ∧
        ∑ i ∈ Finset.Iic q, (((sigmaPrefixMin σ i).1 + 1 : ℕ) : ℂ) * s i =
          ((q.1 + 2 : ℕ) : ℂ) - (k : ℂ)} := by
  rfl

@[simp, grind =]
lemma mem_propAcLiteralPoleSet_iff {r : ℕ} {σ : Equiv.Perm (Fin r)} {s : Fin r → ℂ} :
    s ∈ propAcLiteralPoleSet σ ↔
      ∃ (q : Fin r) (k : ℕ), 1 ≤ k ∧
        ∑ i ∈ Finset.Iic q, (((sigmaPrefixMin σ i).1 + 1 : ℕ) : ℂ) * s i =
          ((q.1 + 2 : ℕ) : ℂ) - (k : ℂ) := by
  rw [propAcLiteralPoleSet_def]; rfl

/-- The true $y_p$-exponent in the coordinate-changed chamber integral $I_\sigma$:
$z_{\sigma, p}(s) = \sum_{j : m_j \le p} s_j - (p + 1)$. -/
def sigmaYExponent {r : ℕ} (σ : Equiv.Perm (Fin r)) (p : Fin r) (s : Fin r → ℂ) : ℂ :=
  (∑ j ∈ Finset.univ.filter (fun j ↦ sigmaPrefixMin σ j ≤ p), s j) - ((p.1 + 1 : ℕ) : ℂ)

/-- Definitional characterization of `sigmaYExponent`. -/
lemma sigmaYExponent_def {r : ℕ} (σ : Equiv.Perm (Fin r)) (p : Fin r) (s : Fin r → ℂ) :
    sigmaYExponent σ p s =
      (∑ j ∈ Finset.univ.filter (fun j ↦ sigmaPrefixMin σ j ≤ p), s j) -
        ((p.1 + 1 : ℕ) : ℂ) := by
  rfl

@[simp, grind =]
lemma sigmaYExponent_apply {r : ℕ} (σ : Equiv.Perm (Fin r)) (p : Fin r) (s : Fin r → ℂ) :
    sigmaYExponent σ p s =
      (∑ j ∈ Finset.univ.filter (fun j ↦ sigmaPrefixMin σ j ≤ p), s j) -
        ((p.1 + 1 : ℕ) : ℂ) := by
  rfl

lemma sigmaYExponent_eq_sum_Ici {r : ℕ} (σ : Equiv.Perm (Fin r)) (p : Fin r) (s : Fin r → ℂ) :
    sigmaYExponent σ p s =
      (∑ j ∈ Finset.Ici (sigmaTailStart σ p), s j) - ((p.1 + 1 : ℕ) : ℂ) := by
  rw [sigmaYExponent_def, filter_sigmaPrefixMin_le_eq_Ici]

lemma sigmaYExponent_re_pos_of_mem_cmzvConvRegion {r : ℕ} (σ : Equiv.Perm (Fin r))
    (p : Fin r) {s : Fin r → ℂ} (hs : s ∈ cmzvConvRegion r) :
    0 < (sigmaYExponent σ p s).re := by
  rw [sigmaYExponent_eq_sum_Ici, Complex.sub_re, Complex.re_sum, Complex.natCast_re]
  have hconv := (mem_cmzvConvRegion_iff.mp hs) (sigmaTailStart σ p)
  have hle : ((p.1 + 1 : ℕ) : ℝ) ≤ ((r - (sigmaTailStart σ p).1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (succ_le_sub_sigmaTailStart σ p)
  linarith

/-- Polynomial factor $B_{\sigma, j}(y) = \sum_{i \le j} \prod_{m_j \le p < \sigma(i)} y_p$. -/
def sigmaBasePoly {r : ℕ} (σ : Equiv.Perm (Fin r)) (j : Fin r) (y : Fin r → ℝ) : ℝ :=
  ∑ i ∈ Finset.Iic j, ∏ p ∈ Finset.Ico (sigmaPrefixMin σ j) (σ i), y p

/-- Definitional characterization of `sigmaBasePoly`. -/
lemma sigmaBasePoly_def {r : ℕ} (σ : Equiv.Perm (Fin r)) (j : Fin r) (y : Fin r → ℝ) :
    sigmaBasePoly σ j y =
      ∑ i ∈ Finset.Iic j, ∏ p ∈ Finset.Ico (sigmaPrefixMin σ j) (σ i), y p := by
  rfl

@[simp, grind =]
lemma sigmaBasePoly_apply {r : ℕ} (σ : Equiv.Perm (Fin r)) (j : Fin r) (y : Fin r → ℝ) :
    sigmaBasePoly σ j y =
      ∑ i ∈ Finset.Iic j, ∏ p ∈ Finset.Ico (sigmaPrefixMin σ j) (σ i), y p := by
  rfl

lemma one_le_sigmaBasePoly {r : ℕ} (σ : Equiv.Perm (Fin r)) (j : Fin r) {y : Fin r → ℝ}
    (hy : ∀ p, 0 ≤ y p) : 1 ≤ sigmaBasePoly σ j y := by
  obtain ⟨i₀, hi₀j, hi₀eq⟩ := exists_sigmaPrefixMin_eq σ j
  rw [sigmaBasePoly_def]
  have hterm : ∏ p ∈ Finset.Ico (sigmaPrefixMin σ j) (σ i₀), y p = 1 := by
    rw [hi₀eq, Finset.Ico_self, Finset.prod_empty]
  have hnonneg : ∀ i ∈ Finset.Iic j, 0 ≤ ∏ p ∈ Finset.Ico (sigmaPrefixMin σ j) (σ i), y p :=
    fun _ _ ↦ Finset.prod_nonneg fun p _ ↦ hy p
  have hle := Finset.single_le_sum (f := fun i ↦ ∏ p ∈ Finset.Ico (sigmaPrefixMin σ j) (σ i), y p)
    hnonneg (Finset.mem_Iic.mpr hi₀j)
  linarith

lemma sigmaBasePoly_zero {r : ℕ} (σ : Equiv.Perm (Fin r)) (j : Fin r) :
    sigmaBasePoly σ j 0 = 1 := by
  obtain ⟨i₀, hi₀j, hi₀eq⟩ := exists_sigmaPrefixMin_eq σ j
  rw [sigmaBasePoly_def, ← Finset.add_sum_erase _ _ (Finset.mem_Iic.mpr hi₀j)]
  have h1 : ∏ p ∈ Finset.Ico (sigmaPrefixMin σ j) (σ i₀), (0 : Fin r → ℝ) p = 1 := by
    rw [hi₀eq, Finset.Ico_self, Finset.prod_empty]
  have h0 : ∑ i ∈ (Finset.Iic j).erase i₀,
      ∏ p ∈ Finset.Ico (sigmaPrefixMin σ j) (σ i), (0 : Fin r → ℝ) p = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hle : sigmaPrefixMin σ j ≤ σ i := sigmaPrefixMin_le σ (Finset.mem_Iic.mp
      (Finset.mem_erase.mp hi).2)
    have hlt : sigmaPrefixMin σ j < σ i := lt_of_le_of_ne hle fun heq ↦
      hne (σ.injective (heq.symm.trans hi₀eq.symm))
    exact Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩) rfl
  rw [h1, h0, add_zero]

/-- Smooth factor $\Phi_\sigma(s, y) = \prod_j B_{\sigma, j}(y)^{-s_j}$ on $[0, 1]^r$. -/
noncomputable def sigmaPhi {r : ℕ} (σ : Equiv.Perm (Fin r))
    (s : Fin r → ℂ) (y : Fin r → ℝ) : ℂ :=
  ∏ j : Fin r, ((sigmaBasePoly σ j y : ℝ) : ℂ) ^ (-s j)

/-- Definitional characterization of `sigmaPhi`. -/
lemma sigmaPhi_def {r : ℕ} (σ : Equiv.Perm (Fin r)) (s : Fin r → ℂ) (y : Fin r → ℝ) :
    sigmaPhi σ s y = ∏ j : Fin r, ((sigmaBasePoly σ j y : ℝ) : ℂ) ^ (-s j) := by
  rfl

@[simp, grind =]
lemma sigmaPhi_apply {r : ℕ} (σ : Equiv.Perm (Fin r)) (s : Fin r → ℂ) (y : Fin r → ℝ) :
    sigmaPhi σ s y = ∏ j : Fin r, ((sigmaBasePoly σ j y : ℝ) : ℂ) ^ (-s j) := by
  rfl

lemma sigmaPhi_zero {r : ℕ} (σ : Equiv.Perm (Fin r)) (s : Fin r → ℂ) :
    sigmaPhi σ s 0 = 1 := by
  rw [sigmaPhi_def]
  simp_rw [sigmaBasePoly_zero]
  simp

/-- The true pole hyperplane union of the chamber integral $I_\sigma$. -/
def sigmaTruePoleSet {r : ℕ} (σ : Equiv.Perm (Fin r)) : Set (Fin r → ℂ) :=
  {s | ∃ (p : Fin r) (n : ℕ), sigmaYExponent σ p s + (n : ℂ) = 0}

/-- Definitional characterization of `sigmaTruePoleSet`. -/
lemma sigmaTruePoleSet_def {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    sigmaTruePoleSet σ = {s | ∃ (p : Fin r) (n : ℕ), sigmaYExponent σ p s + (n : ℂ) = 0} := by
  rfl

@[simp, grind =]
lemma mem_sigmaTruePoleSet_iff {r : ℕ} {σ : Equiv.Perm (Fin r)} {s : Fin r → ℂ} :
    s ∈ sigmaTruePoleSet σ ↔ ∃ (p : Fin r) (n : ℕ), sigmaYExponent σ p s + (n : ℂ) = 0 := by
  rw [sigmaTruePoleSet_def]; rfl

/-- The special pole hyperplane union of $\zeta^{\mathcal{C}}(s_1, \dots, s_r)$:
$\sum_{j \ge a} s_j = (r - a) - n$ for $a \in \mathrm{Fin}\,r$, $n \in \mathbb{N}$. -/
def cmzvPoleSet (r : ℕ) : Set (Fin r → ℂ) :=
  {s | ∃ (a : Fin r) (n : ℕ), (∑ j ∈ Finset.Ici a, s j) = ((r - a.1 : ℕ) : ℂ) - (n : ℂ)}

/-- Definitional characterization of `cmzvPoleSet`. -/
lemma cmzvPoleSet_def (r : ℕ) :
    cmzvPoleSet r =
      {s | ∃ (a : Fin r) (n : ℕ),
        (∑ j ∈ Finset.Ici a, s j) = ((r - a.1 : ℕ) : ℂ) - (n : ℂ)} := by
  rfl

@[simp, grind =]
lemma mem_cmzvPoleSet_iff {r : ℕ} {s : Fin r → ℂ} :
    s ∈ cmzvPoleSet r ↔
      ∃ (a : Fin r) (n : ℕ), (∑ j ∈ Finset.Ici a, s j) = ((r - a.1 : ℕ) : ℂ) - (n : ℂ) := by
  rw [cmzvPoleSet_def]; rfl

lemma sigmaTruePoleSet_subset_cmzvPoleSet {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    sigmaTruePoleSet σ ⊆ cmzvPoleSet r := by
  intro s hs
  rcases mem_sigmaTruePoleSet_iff.mp hs with ⟨p, n, hpn⟩
  rw [sigmaYExponent_eq_sum_Ici] at hpn
  have hle : p.1 + 1 ≤ r - (sigmaTailStart σ p).1 := succ_le_sub_sigmaTailStart σ p
  refine mem_cmzvPoleSet_iff.mpr
    ⟨sigmaTailStart σ p, (r - (sigmaTailStart σ p).1 - (p.1 + 1)) + n, ?_⟩
  have hcast : (((r - (sigmaTailStart σ p).1 - (p.1 + 1) + n : ℕ) : ℂ)) =
      ((r - (sigmaTailStart σ p).1 : ℕ) : ℂ) - ((p.1 + 1 : ℕ) : ℂ) + (n : ℂ) := by
    rw [Nat.cast_add, Nat.cast_sub hle]
  rw [hcast]
  linear_combination hpn

/-- The finite set of distinct pole hyperplanes `(a, c)` (representing
$\sum_{j \ge a} s_j = c$) in `sigmaTruePoleSet σ` passing through `s₀`. -/
noncomputable def sigmaPoleHyperplanesAt {r : ℕ} (σ : Equiv.Perm (Fin r))
    (s₀ : Fin r → ℂ) : Finset (Fin r × ℤ) :=
  @Finset.filter (Fin r × ℤ)
    (fun h ↦
      (∃ (p : Fin r) (n : ℕ), sigmaTailStart σ p = h.1 ∧ ((p.1 + 1 : ℤ) - (n : ℤ)) = h.2) ∧
      ∑ j ∈ Finset.Ici h.1, s₀ j = (h.2 : ℂ))
    (Classical.decPred _)
    (Finset.univ.image fun a : Fin r ↦ (a, ⌊∑ j ∈ Finset.Ici a, (s₀ j).re⌋))

/-- Definitional characterization of `sigmaPoleHyperplanesAt`. -/
lemma sigmaPoleHyperplanesAt_def {r : ℕ} (σ : Equiv.Perm (Fin r)) (s₀ : Fin r → ℂ) :
    sigmaPoleHyperplanesAt σ s₀ =
      @Finset.filter (Fin r × ℤ)
        (fun h ↦
          (∃ (p : Fin r) (n : ℕ), sigmaTailStart σ p = h.1 ∧ ((p.1 + 1 : ℤ) - (n : ℤ)) = h.2) ∧
          ∑ j ∈ Finset.Ici h.1, s₀ j = (h.2 : ℂ))
        (Classical.decPred _)
        (Finset.univ.image fun a : Fin r ↦ (a, ⌊∑ j ∈ Finset.Ici a, (s₀ j).re⌋)) := by
  rfl

@[simp]
lemma mem_sigmaPoleHyperplanesAt_iff {r : ℕ} {σ : Equiv.Perm (Fin r)} {s₀ : Fin r → ℂ}
    {h : Fin r × ℤ} :
    h ∈ sigmaPoleHyperplanesAt σ s₀ ↔
      (∃ (p : Fin r) (n : ℕ), sigmaTailStart σ p = h.1 ∧ ((p.1 + 1 : ℤ) - (n : ℤ)) = h.2) ∧
      ∑ j ∈ Finset.Ici h.1, s₀ j = (h.2 : ℂ) := by
  rw [sigmaPoleHyperplanesAt_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  constructor
  · exact fun H ↦ H.2
  · intro ⟨h1, h2⟩
    refine ⟨Finset.mem_image.mpr ⟨h.1, Finset.mem_univ _, ?_⟩, h1, h2⟩
    have hre : ∑ j ∈ Finset.Ici h.1, (s₀ j).re = (h.2 : ℝ) := by
      have := congrArg Complex.re h2
      simpa only [Complex.re_sum, Complex.intCast_re] using this
    exact Prod.ext rfl (by rw [hre, Int.floor_intCast])

/-- The finite set of distinct pole hyperplanes `(a, c)` in `cmzvPoleSet r` passing through
`s₀`. -/
noncomputable def cmzvPoleHyperplanesAt {r : ℕ} (s₀ : Fin r → ℂ) : Finset (Fin r × ℤ) :=
  @Finset.filter (Fin r × ℤ)
    (fun h ↦
      (∃ n : ℕ, ((r - h.1.1 : ℕ) : ℤ) - (n : ℤ) = h.2) ∧
      ∑ j ∈ Finset.Ici h.1, s₀ j = (h.2 : ℂ))
    (Classical.decPred _)
    (Finset.univ.image fun a : Fin r ↦ (a, ⌊∑ j ∈ Finset.Ici a, (s₀ j).re⌋))

/-- Definitional characterization of `cmzvPoleHyperplanesAt`. -/
lemma cmzvPoleHyperplanesAt_def {r : ℕ} (s₀ : Fin r → ℂ) :
    cmzvPoleHyperplanesAt s₀ =
      @Finset.filter (Fin r × ℤ)
        (fun h ↦
          (∃ n : ℕ, ((r - h.1.1 : ℕ) : ℤ) - (n : ℤ) = h.2) ∧
          ∑ j ∈ Finset.Ici h.1, s₀ j = (h.2 : ℂ))
        (Classical.decPred _)
        (Finset.univ.image fun a : Fin r ↦ (a, ⌊∑ j ∈ Finset.Ici a, (s₀ j).re⌋)) := by
  rfl

@[simp]
lemma mem_cmzvPoleHyperplanesAt_iff {r : ℕ} {s₀ : Fin r → ℂ} {h : Fin r × ℤ} :
    h ∈ cmzvPoleHyperplanesAt s₀ ↔
      (∃ n : ℕ, ((r - h.1.1 : ℕ) : ℤ) - (n : ℤ) = h.2) ∧
      ∑ j ∈ Finset.Ici h.1, s₀ j = (h.2 : ℂ) := by
  rw [cmzvPoleHyperplanesAt_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  constructor
  · exact fun H ↦ H.2
  · intro ⟨h1, h2⟩
    refine ⟨Finset.mem_image.mpr ⟨h.1, Finset.mem_univ _, ?_⟩, h1, h2⟩
    have hre : ∑ j ∈ Finset.Ici h.1, (s₀ j).re = (h.2 : ℝ) := by
      have := congrArg Complex.re h2
      simpa only [Complex.re_sum, Complex.intCast_re] using this
    exact Prod.ext rfl (by rw [hre, Int.floor_intCast])

lemma sigmaPoleHyperplanesAt_subset_cmzvPoleHyperplanesAt {r : ℕ}
    (σ : Equiv.Perm (Fin r)) (s₀ : Fin r → ℂ) :
    sigmaPoleHyperplanesAt σ s₀ ⊆ cmzvPoleHyperplanesAt s₀ := by
  intro h hh
  rcases mem_sigmaPoleHyperplanesAt_iff.mp hh with ⟨⟨p, n, hp1, hp2⟩, hsum⟩
  refine mem_cmzvPoleHyperplanesAt_iff.mpr ⟨?_, hsum⟩
  have hle : p.1 + 1 ≤ r - h.1.1 := hp1 ▸ succ_le_sub_sigmaTailStart σ p
  refine ⟨(r - h.1.1 - (p.1 + 1)) + n, ?_⟩
  omega

end Indexing

/-! ### 2. Coordinate Change $x_q = \prod_{p \ge q} y_p$ on `openSimplex r` -/

section CoordChange

/-- The simplex coordinate map $x_q = \prod_{p \ge q} y_p$ mapping $(0, 1)^r$ bijectively onto
`openSimplex r`. -/
def simplexCoordMap {r : ℕ} (y : Fin r → ℝ) : Fin r → ℝ :=
  fun q ↦ ∏ p ∈ Finset.Ici q, y p

/-- Definitional characterization of `simplexCoordMap`. -/
lemma simplexCoordMap_def {r : ℕ} (y : Fin r → ℝ) :
    simplexCoordMap y = fun q ↦ ∏ p ∈ Finset.Ici q, y p := by
  rfl

@[simp, grind =]
lemma simplexCoordMap_apply {r : ℕ} (y : Fin r → ℝ) (q : Fin r) :
    simplexCoordMap y q = ∏ p ∈ Finset.Ici q, y p := by
  rfl

private lemma finset_Ici_eq_Ico_union_Ici {r : ℕ} {a b : Fin r} (hab : a ≤ b) :
    Finset.Ici a = Finset.Ico a b ∪ Finset.Ici b := by
  ext p
  simp only [Finset.mem_Ici, Finset.mem_union, Finset.mem_Ico]
  exact ⟨fun ha ↦ by
    rcases lt_or_ge p b with hlt | hge
    · exact Or.inl ⟨ha, hlt⟩
    · exact Or.inr hge,
    fun h ↦ h.elim And.left (hab.trans ·)⟩

private lemma simplexCoordMap_split {r : ℕ} (y : Fin r → ℝ) {a b : Fin r} (hab : a ≤ b) :
    simplexCoordMap y a = (∏ p ∈ Finset.Ico a b, y p) * simplexCoordMap y b := by
  rw [simplexCoordMap_apply, simplexCoordMap_apply, finset_Ici_eq_Ico_union_Ici hab,
    Finset.prod_union]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  exact not_lt_of_ge (Finset.mem_Ici.mp hp2) (Finset.mem_Ico.mp hp1).2

private lemma simplexCoordMap_step {r : ℕ} (y : Fin r → ℝ) (q : Fin r) (hq : q.1 + 1 < r) :
    simplexCoordMap y q = y q * simplexCoordMap y ⟨q.1 + 1, hq⟩ := by
  have hle : q ≤ ⟨q.1 + 1, hq⟩ := Fin.le_iff_val_le_val.mpr (Nat.le_succ _)
  rw [simplexCoordMap_split y hle]
  have hIco : Finset.Ico q ⟨q.1 + 1, hq⟩ = {q} := by
    ext p
    simp only [Finset.mem_Ico, Finset.mem_singleton, Fin.le_iff_val_le_val, Fin.lt_def,
      Fin.ext_iff]
    omega
  rw [hIco, Finset.prod_singleton]

private lemma simplexCoordMap_last {r : ℕ} (y : Fin r → ℝ) (q : Fin r) (hq : ¬ q.1 + 1 < r) :
    simplexCoordMap y q = y q := by
  rw [simplexCoordMap_apply]
  have hIci : Finset.Ici q = {q} := by
    ext p
    simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_iff_val_le_val, Fin.ext_iff]
    omega
  rw [hIci, Finset.prod_singleton]

lemma simplexCoordMap_image_unitCube (r : ℕ) :
    simplexCoordMap '' (Set.univ.pi fun _ : Fin r ↦ Set.Ioo (0 : ℝ) 1) = openSimplex r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine mem_openSimplex_iff.mpr ⟨fun q ↦ ⟨?_, ?_⟩, fun a b hab ↦ ?_⟩
    · exact Finset.prod_pos fun p _ ↦ (hy p trivial).1
    · rw [simplexCoordMap_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_Ici.mpr le_rfl)]
      have hle : ∏ p ∈ (Finset.Ici q).erase q, y p ≤ 1 :=
        Finset.prod_le_one₀ (fun p _ ↦ (hy p trivial).1.le) fun p _ ↦ (hy p trivial).2.le
      calc y q * ∏ p ∈ (Finset.Ici q).erase q, y p ≤ y q * 1 :=
            mul_le_mul_of_nonneg_left hle (hy q trivial).1.le
        _ < 1 := by linarith [(hy q trivial).2]
    · rw [simplexCoordMap_split y hab.le]
      have hpos : 0 < simplexCoordMap y b := Finset.prod_pos fun p _ ↦ (hy p trivial).1
      have hlt : ∏ p ∈ Finset.Ico a b, y p < 1 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩)]
        have hle : ∏ p ∈ (Finset.Ico a b).erase a, y p ≤ 1 :=
          Finset.prod_le_one₀ (fun p _ ↦ (hy p trivial).1.le) fun p _ ↦ (hy p trivial).2.le
        calc y a * ∏ p ∈ (Finset.Ico a b).erase a, y p ≤ y a * 1 :=
              mul_le_mul_of_nonneg_left hle (hy a trivial).1.le
          _ < 1 := by linarith [(hy a trivial).2]
      nlinarith
  · intro hx
    obtain ⟨hx_mem, hx_mono⟩ := mem_openSimplex_iff.mp hx
    let y : Fin r → ℝ := fun p ↦ if h : p.1 + 1 < r then x p / x ⟨p.1 + 1, h⟩ else x p
    refine ⟨y, fun p _ ↦ ?_, funext fun q ↦ ?_⟩
    · dsimp only [y]
      split_ifs with h
      · have hlt : x p < x ⟨p.1 + 1, h⟩ := hx_mono (Fin.lt_def.mpr (Nat.lt_succ_self _))
        exact ⟨div_pos (hx_mem p).1 (hx_mem _).1, (div_lt_one (hx_mem _).1).mpr hlt⟩
      · exact hx_mem p
    · suffices hgen : ∀ k : ℕ, ∀ q : Fin r, r - 1 - q.1 = k → simplexCoordMap y q = x q from
        hgen (r - 1 - q.1) q rfl
      intro k
      induction k with
      | zero =>
        intro q hq
        have hnot : ¬ q.1 + 1 < r := by omega
        rw [simplexCoordMap_last y q hnot]
        simp [y, hnot]
      | succ k ih =>
        intro q hq
        have hlt : q.1 + 1 < r := by omega
        rw [simplexCoordMap_step y q hlt]
        have hih := ih ⟨q.1 + 1, hlt⟩ (by dsimp; omega)
        rw [hih]
        have hne : x ⟨q.1 + 1, hlt⟩ ≠ 0 := (hx_mem _).1.ne'
        simp [y, hlt, div_mul_cancel₀ _ hne]

lemma simplexCoordMap_injOn (r : ℕ) :
    Set.InjOn simplexCoordMap (Set.univ.pi fun _ : Fin r ↦ Set.Ioo (0 : ℝ) 1) := by
  intro y₁ hy₁ y₂ hy₂ hxy
  ext p
  by_cases h : p.1 + 1 < r
  · have h1 := simplexCoordMap_step y₁ p h
    have h2 := simplexCoordMap_step y₂ p h
    have heq1 : simplexCoordMap y₁ p = simplexCoordMap y₂ p := congrFun hxy p
    have heq2 : simplexCoordMap y₁ ⟨p.1 + 1, h⟩ = simplexCoordMap y₂ ⟨p.1 + 1, h⟩ :=
      congrFun hxy ⟨p.1 + 1, h⟩
    have hpos : simplexCoordMap y₂ ⟨p.1 + 1, h⟩ ≠ 0 :=
      (Finset.prod_pos fun k _ ↦ (hy₂ k trivial).1).ne'
    rw [h1, h2, heq2] at heq1
    exact mul_right_cancel₀ hpos heq1
  · have h1 := simplexCoordMap_last y₁ p h
    have h2 := simplexCoordMap_last y₂ p h
    rw [← h1, ← h2]
    exact congrFun hxy p

private lemma cpow_ofReal_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (z : ℂ) :
    ((∏ i ∈ s, f i : ℝ) : ℂ) ^ z = ∏ i ∈ s, ((f i : ℝ) : ℂ) ^ z := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma cpow_finset_sum {ι : Type*} {x : ℂ} (hx : x ≠ 0) (s : Finset ι) (f : ι → ℂ) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Complex.cpow_add _ _ hx, ih]

private lemma ofReal_inv_cpow_neg {a : ℝ} (ha : 0 < a) (z : ℂ) :
    ((a⁻¹ : ℝ) : ℂ) ^ (-z) = (a : ℂ) ^ z := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hainv_ne : ((a⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_pos.mpr ha).ne'
  rw [Complex.cpow_def_of_ne_zero hainv_ne, Complex.cpow_def_of_ne_zero ha_ne,
    ← Complex.ofReal_log (inv_pos.mpr ha).le, Real.log_inv, Complex.ofReal_neg,
    ← Complex.ofReal_log ha.le, neg_mul_neg]

private lemma simplexCoordMap_integrand_eq {r : ℕ} (σ : Equiv.Perm (Fin r))
    (s : Fin r → ℂ) {y : Fin r → ℝ} (hy : ∀ p, 0 < y p) :
    (∏ p : Fin r, y p ^ p.1) • contMZVSimplexIntegrand σ s (simplexCoordMap y) =
      (∏ p : Fin r, (y p : ℂ) ^ (sigmaYExponent σ p s - 1)) * sigmaPhi σ s y := by
  have hx_pos : ∀ q : Fin r, 0 < simplexCoordMap y q := fun q ↦
    Finset.prod_pos fun p _ ↦ hy p
  have hfactor : ∀ j : Fin r,
      ((∑ i ∈ Finset.Iic j, (simplexCoordMap y (σ i))⁻¹ : ℝ) : ℂ) ^ (-s j) =
        (∏ p ∈ Finset.Ici (sigmaPrefixMin σ j), (y p : ℂ) ^ s j) *
          ((sigmaBasePoly σ j y : ℝ) : ℂ) ^ (-s j) := fun j ↦ by
    have hsum : ∑ i ∈ Finset.Iic j, (simplexCoordMap y (σ i))⁻¹ =
        (simplexCoordMap y (sigmaPrefixMin σ j))⁻¹ * sigmaBasePoly σ j y := by
      rw [sigmaBasePoly_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : sigmaPrefixMin σ j ≤ σ i := sigmaPrefixMin_le σ (Finset.mem_Iic.mp hi)
      have hsp := simplexCoordMap_split y hle
      have h1 : simplexCoordMap y (sigmaPrefixMin σ j) ≠ 0 := (hx_pos _).ne'
      have h2 : simplexCoordMap y (σ i) ≠ 0 := (hx_pos _).ne'
      field_simp [h1, h2]
      linarith
    have hbp_nn : 0 ≤ sigmaBasePoly σ j y :=
      zero_le_one.trans (one_le_sigmaBasePoly σ j fun p ↦ (hy p).le)
    rw [hsum, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (inv_pos.mpr (hx_pos _)).le hbp_nn,
      ofReal_inv_cpow_neg (hx_pos _), simplexCoordMap_apply,
      cpow_ofReal_finset_prod _ _ fun p _ ↦ (hy p).le]
  have hprod1 : ∏ j : Fin r, ((∑ i ∈ Finset.Iic j, (simplexCoordMap y (σ i))⁻¹ : ℝ) : ℂ) ^ (-s j) =
      (∏ p : Fin r, (y p : ℂ) ^
        (∑ j ∈ Finset.univ.filter (fun j ↦ sigmaPrefixMin σ j ≤ p), s j)) *
        sigmaPhi σ s y := by
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, sigmaPhi_def]
    congr 1
    have hcomm : ∏ j : Fin r, ∏ p ∈ Finset.Ici (sigmaPrefixMin σ j), (y p : ℂ) ^ s j =
        ∏ p : Fin r, ∏ j ∈ Finset.univ.filter (fun j ↦ sigmaPrefixMin σ j ≤ p),
          (y p : ℂ) ^ s j := by
      rw [Finset.prod_comm' (t' := Finset.univ)
        (s' := fun p ↦ Finset.univ.filter (fun j ↦ sigmaPrefixMin σ j ≤ p))]
      intro j p
      simp
    rw [hcomm]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [cpow_finset_sum (Complex.ofReal_ne_zero.mpr (hy p).ne')]
  have hprod2 : ((∏ p : Fin r, y p ^ p.1 : ℝ) : ℂ) *
        ∏ l : Fin r, ((simplexCoordMap y l : ℂ) ^ 2)⁻¹ =
      ∏ p : Fin r, (y p : ℂ) ^ (-((p.1 + 1 : ℕ) : ℂ) - 1) := by
    rw [Complex.ofReal_prod]
    have hinv_prod : ∏ l : Fin r, ((simplexCoordMap y l : ℂ) ^ 2)⁻¹ =
        ∏ p : Fin r, ((y p : ℂ) ^ (2 * (p.1 + 1)))⁻¹ := by
      have hl : ∀ l : Fin r, ((simplexCoordMap y l : ℂ) ^ 2)⁻¹ =
          ∏ p ∈ Finset.Ici l, ((y p : ℂ) ^ 2)⁻¹ := fun l ↦ by
        rw [simplexCoordMap_apply, Complex.ofReal_prod, ← Finset.prod_pow, Finset.prod_inv_distrib]
      simp_rw [hl]
      rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun p ↦ Finset.Iic p)]
      · refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [Finset.prod_const, Fin.card_Iic, inv_pow, ← pow_mul]
      · intro l p; simp
    rw [hinv_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hyp_ne : (y p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy p).ne'
    have hexp : (-((p.1 + 1 : ℕ) : ℂ) - 1) = (p.1 : ℂ) + (-(2 * (p.1 + 1) : ℕ) : ℂ) := by
      push_cast; ring
    rw [hexp, Complex.cpow_add _ _ hyp_ne, Complex.cpow_natCast, Complex.cpow_neg,
      Complex.cpow_natCast, Complex.ofReal_pow]
  rw [Complex.real_smul, contMZVSimplexIntegrand_apply, hprod1]
  have hassoc : ((∏ p : Fin r, y p ^ p.1 : ℝ) : ℂ) *
        (((∏ p : Fin r, (y p : ℂ) ^
            (∑ j ∈ Finset.univ.filter (fun j ↦ sigmaPrefixMin σ j ≤ p), s j)) *
          sigmaPhi σ s y) * ∏ l : Fin r, ((simplexCoordMap y l : ℂ) ^ 2)⁻¹) =
      ((∏ p : Fin r, (y p : ℂ) ^
          (∑ j ∈ Finset.univ.filter (fun j ↦ sigmaPrefixMin σ j ≤ p), s j)) *
        (((∏ p : Fin r, y p ^ p.1 : ℝ) : ℂ) *
          ∏ l : Fin r, ((simplexCoordMap y l : ℂ) ^ 2)⁻¹)) * sigmaPhi σ s y := by
    ring
  rw [hassoc, hprod2, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hy p).ne'), sigmaYExponent_apply]
  congr 1; ring

/-- Exact change of variables $x_q = \prod_{p \ge q} y_p$ transforming the simplex chamber
integral $I_\sigma(s)$ into an integral over the open unit cube $(0, 1)^r$. -/
theorem contMZVSimplexIntegral_eq_cube_integral {r : ℕ} (σ : Equiv.Perm (Fin r))
    (s : Fin r → ℂ) :
    contMZVSimplexIntegral σ s =
      ∫ y in Set.univ.pi (fun _ : Fin r ↦ Set.Ioo (0 : ℝ) 1),
        (∏ p : Fin r, (y p : ℂ) ^ (sigmaYExponent σ p s - 1)) * sigmaPhi σ s y := by
  let U : Set (Fin r → ℝ) := Set.univ.pi fun _ : Fin r ↦ Set.Ioo (0 : ℝ) 1
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  let df : (Fin r → ℝ) → (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := fun y ↦
    ContinuousLinearMap.pi fun q ↦
      ∑ p ∈ Finset.Ici q,
        (∏ k ∈ (Finset.Ici q).erase p, y k) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) p
  have hfderiv : ∀ y ∈ U, HasFDerivWithinAt simplexCoordMap (df y) U y := fun y _ ↦ by
    refine (hasFDerivAt_pi.2 fun q ↦ ?_).hasFDerivWithinAt
    exact HasFDerivAt.finsetProd (u := Finset.Ici q) (g := fun p (w : Fin r → ℝ) ↦ w p)
      (g' := fun p ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) p)
      fun p _ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) p).hasFDerivAt
  have hdet : ∀ y ∈ U, |(df y).det| = ∏ p : Fin r, y p ^ p.1 := fun y hy ↦ by
    let M : Matrix (Fin r) (Fin r) ℝ :=
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin r)) (Pi.basisFun ℝ (Fin r))
        ((df y : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    have hM_apply : ∀ q p : Fin r,
        M q p = if q ≤ p then ∏ k ∈ (Finset.Ici q).erase p, y k else 0 := fun q p ↦ by
      simp only [M, df, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, ContinuousLinearMap.proj_apply, Pi.basisFun_repr,
        Pi.basisFun_apply, smul_eq_mul]
      by_cases hqp : q ≤ p
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hqp).elim]
        rw [Finset.sum_eq_single p]
        · simp
        · intro k _ hkp
          simp [Pi.single_eq_of_ne hkp]
        · intro hp
          exact (hp (Finset.mem_Ici.mpr hqp)).elim
      · rw [ite_eq_right_iff.mpr fun h ↦ (hqp h).elim]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkp : k ≠ p := fun heq ↦ hqp (heq ▸ Finset.mem_Ici.mp hk)
        simp [Pi.single_eq_of_ne hkp]
    have htri : M.BlockTriangular id := fun q p hqp ↦ by
      have hnot : ¬ q ≤ p := not_le_of_gt hqp
      rw [hM_apply, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
    have hdet_eq : (df y).det = ∏ p : Fin r, y p ^ p.1 := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin r))]
      change M.det = _
      rw [htri.det_eq_prod_diag Function.injective_id]
      have hdiag : ∀ q : Fin r, M q q = ∏ k ∈ Finset.Ioi q, y k := fun q ↦ by
        rw [hM_apply, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext k
        simp only [Finset.mem_erase, Finset.mem_Ici, Finset.mem_Ioi]
        exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle hne.symm, fun hlt ↦ ⟨hlt.ne', hlt.le⟩⟩
      simp_rw [hdiag]
      rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun k ↦ Finset.Iio k)]
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [Finset.prod_const, Fin.card_Iio]
      · intro q k; simp
    rw [hdet_eq, abs_of_pos (Finset.prod_pos fun p _ ↦ pow_pos (hy p trivial).1 _)]
  rw [contMZVSimplexIntegral_def, ← simplexCoordMap_image_unitCube r,
    integral_image_eq_integral_abs_det_fderiv_smul volume hU_meas hfderiv (simplexCoordMap_injOn r)]
  refine setIntegral_congr_fun hU_meas fun y hy ↦ ?_
  rw [hdet y hy]
  exact simplexCoordMap_integrand_eq σ s fun p ↦ (hy p trivial).1

end CoordChange

/-! ### 3. Counterexample to Literal Proposition `\label{ac}` -/

section Counterexample

private lemma sigmaPrefixMin_swap_zero :
    sigmaPrefixMin (Equiv.swap (0 : Fin 2) 1) 0 = 1 := by
  rw [sigmaPrefixMin_def]
  simp

private lemma sigmaPrefixMin_swap_one :
    sigmaPrefixMin (Equiv.swap (0 : Fin 2) 1) 1 = 0 := by
  exact sigmaPrefixMin_last (by omega : 1 ≤ 2) (Equiv.swap (0 : Fin 2) 1)

private lemma counterexample_not_mem_literalPoleSet :
    (![(2 : ℂ), 1] : Fin 2 → ℂ) ∉ propAcLiteralPoleSet (Equiv.swap (0 : Fin 2) 1) := by
  intro hmem
  rcases mem_propAcLiteralPoleSet_iff.mp hmem with ⟨q, k, hk, heq⟩
  fin_cases q
  · change ∑ i ∈ Finset.Iic (0 : Fin 2),
        (((sigmaPrefixMin (Equiv.swap (0 : Fin 2) 1) i).1 + 1 : ℕ) : ℂ) * ![2, 1] i =
        (((0 : Fin 2).1 + 2 : ℕ) : ℂ) - (k : ℂ) at heq
    have hIic : Finset.Iic (0 : Fin 2) = {0} := by decide
    rw [hIic, Finset.sum_singleton, sigmaPrefixMin_swap_zero] at heq
    have hre := congrArg Complex.re heq
    simp at hre
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  · change ∑ i ∈ Finset.Iic (1 : Fin 2),
        (((sigmaPrefixMin (Equiv.swap (0 : Fin 2) 1) i).1 + 1 : ℕ) : ℂ) * ![2, 1] i =
        (((1 : Fin 2).1 + 2 : ℕ) : ℂ) - (k : ℂ) at heq
    have hIic : Finset.Iic (1 : Fin 2) = {0, 1} := by decide
    rw [hIic, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
      sigmaPrefixMin_swap_zero, sigmaPrefixMin_swap_one] at heq
    have hre := congrArg Complex.re heq
    simp at hre
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith

private lemma counterexample_mem_cmzvConvRegion {t : ℝ} (ht : 1 < t) :
    (![(2 : ℂ), (t : ℂ)] : Fin 2 → ℂ) ∈ cmzvConvRegion 2 := by
  refine mem_cmzvConvRegion_iff.mpr fun i ↦ ?_
  fin_cases i
  · change ((2 - (0 : Fin 2).1 : ℕ) : ℝ) < ∑ j ∈ Finset.Ici (0 : Fin 2), (![(2 : ℂ), (t : ℂ)] j).re
    have hIci : Finset.Ici (0 : Fin 2) = {0, 1} := by decide
    rw [hIci, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    simp; linarith
  · change ((2 - (1 : Fin 2).1 : ℕ) : ℝ) < ∑ j ∈ Finset.Ici (1 : Fin 2), (![(2 : ℂ), (t : ℂ)] j).re
    have hIci : Finset.Ici (1 : Fin 2) = {1} := by decide
    rw [hIci, Finset.sum_singleton]
    simp; linarith

private lemma counterexample_norm_ge {t : ℝ} (ht1 : 1 < t) (ht2 : t ≤ 2) :
    (4 * t * (t - 1))⁻¹ ≤ ‖contMZVSimplexIntegral (Equiv.swap (0 : Fin 2) 1)
      (![(2 : ℂ), (t : ℂ)] : Fin 2 → ℂ)‖ := by
  let σ₀ := Equiv.swap (0 : Fin 2) 1
  let s : Fin 2 → ℂ := ![(2 : ℂ), (t : ℂ)]
  have hcube := contMZVSimplexIntegral_eq_cube_integral σ₀ s
  have hexp0 : sigmaYExponent σ₀ 0 s = (t : ℂ) - 1 := by
    rw [sigmaYExponent_apply]
    have hf : Finset.univ.filter (fun j : Fin 2 ↦ sigmaPrefixMin σ₀ j ≤ 0) = {1} := by
      ext j; fin_cases j <;> simp [σ₀, sigmaPrefixMin_swap_zero, sigmaPrefixMin_swap_one]
    rw [hf, Finset.sum_singleton]
    simp [s]
  have hexp1 : sigmaYExponent σ₀ 1 s = (t : ℂ) := by
    rw [sigmaYExponent_apply]
    have hf : Finset.univ.filter (fun j : Fin 2 ↦ sigmaPrefixMin σ₀ j ≤ 1) = {0, 1} := by
      ext j; fin_cases j <;> simp [σ₀, sigmaPrefixMin_swap_zero, sigmaPrefixMin_swap_one]
    rw [hf, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    simp [s]
  have hbp0 : ∀ y : Fin 2 → ℝ, sigmaBasePoly σ₀ 0 y = 1 := fun y ↦ by
    have hIic : Finset.Iic (0 : Fin 2) = {0} := by decide
    rw [sigmaBasePoly_apply, hIic, Finset.sum_singleton, sigmaPrefixMin_swap_zero]
    simp [σ₀]
  have hbp1 : ∀ y : Fin 2 → ℝ, sigmaBasePoly σ₀ 1 y = y 0 + 1 := fun y ↦ by
    have hIic : Finset.Iic (1 : Fin 2) = {0, 1} := by decide
    have hIco0 : Finset.Ico (0 : Fin 2) 1 = {0} := by decide
    rw [sigmaBasePoly_apply, hIic, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
      sigmaPrefixMin_swap_one]
    simp [σ₀, hIco0]
  have hint_real : contMZVSimplexIntegral σ₀ s =
      ((∫ y in Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1,
          (y 0 ^ (t - 2) * (y 0 + 1) ^ (-t)) * y 1 ^ (t - 1) : ℝ) : ℂ) := by
    rw [hcube, ← integral_complex_ofReal]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun y hy ↦ ?_
    have hy0 : 0 < y 0 := (hy 0 trivial).1
    have hy1 : 0 < y 1 := (hy 1 trivial).1
    have hy01 : 0 < y 0 + 1 := by linarith
    rw [Fin.prod_univ_two, hexp0, hexp1, sigmaPhi_apply, Fin.prod_univ_two, hbp0, hbp1]
    simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_one, Complex.one_cpow, one_mul, Complex.ofReal_mul]
    have he1 : ((t : ℂ) - 1 - 1) = ((t - 2 : ℝ) : ℂ) := by push_cast; ring
    have he2 : ((t : ℂ) - 1) = ((t - 1 : ℝ) : ℂ) := by push_cast; ring
    have he3 : -(t : ℂ) = ((-t : ℝ) : ℂ) := by push_cast; ring
    rw [he1, he2, he3, ← Complex.ofReal_cpow hy0.le, ← Complex.ofReal_cpow hy1.le,
      ← Complex.ofReal_cpow hy01.le]
    ring
  let em := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  have hmp : MeasurePreserving em volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  let em1 := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
  have hmp1 : MeasurePreserving em1 volume volume :=
    volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := em.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) em1)
  have hmpe : MeasurePreserving e volume volume :=
    hmp.trans ((MeasurePreserving.id volume).prod hmp1)
  have he_symm : ∀ p : ℝ × ℝ, e.symm p = ![p.1, p.2] := fun ⟨a, b⟩ ↦ by
    ext i; fin_cases i <;> rfl
  have hpre : e.symm ⁻¹' (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) =
      Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
    ext ⟨a, b⟩
    simp only [mem_preimage, he_symm, mem_univ_pi, mem_prod, mem_Ioo]
    exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
  have hprod_eq : (∫ y in Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1,
        (y 0 ^ (t - 2) * (y 0 + 1) ^ (-t)) * y 1 ^ (t - 1)) =
      (∫ a in Set.Ioo (0 : ℝ) 1, a ^ (t - 2) * (a + 1) ^ (-t)) *
        (∫ b in Set.Ioo (0 : ℝ) 1, b ^ (t - 1)) := by
    rw [← hmpe.symm.setIntegral_preimage_emb e.symm.measurableEmbedding _ _, hpre]
    have hcongr : ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
          (e.symm p 0 ^ (t - 2) * (e.symm p 0 + 1) ^ (-t)) * e.symm p 1 ^ (t - 1) =
        ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
          (p.1 ^ (t - 2) * (p.1 + 1) ^ (-t)) * p.2 ^ (t - 1) :=
      setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ by
        rw [he_symm]; rfl
    rw [hcongr, Measure.volume_eq_prod]
    exact setIntegral_prod_mul (fun a ↦ a ^ (t - 2) * (a + 1) ^ (-t))
      (fun b ↦ b ^ (t - 1)) _ _
  have hint_b : ∫ b in Set.Ioo (0 : ℝ) 1, b ^ (t - 1) = t⁻¹ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : -1 < t - 1))]
    have ht0 : t ≠ 0 := by linarith
    have hadd : t - 1 + 1 = t := by ring
    rw [hadd, Real.one_rpow, Real.zero_rpow ht0, sub_zero, one_div]
  have hint_a_pow : IntegrableOn (fun a : ℝ ↦ a ^ (t - 2)) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  have hint_a_int :
      IntegrableOn (fun a : ℝ ↦ a ^ (t - 2) * (a + 1) ^ (-t)) (Set.Ioo (0 : ℝ) 1) := by
    have hmeas : AEStronglyMeasurable (fun a : ℝ ↦ a ^ (t - 2) * (a + 1) ^ (-t))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine (ContinuousOn.rpow_const (continuousOn_id (s := Set.Ioo (0 : ℝ) 1))
        fun a ha ↦ Or.inl ha.1.ne').mul ?_
      exact ContinuousOn.rpow_const
        ((continuousOn_id (s := Set.Ioo (0 : ℝ) 1)).add continuousOn_const)
        fun a ha ↦ Or.inl (by linarith [ha.1])
    refine hint_a_pow.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    have ha1 : 1 ≤ a + 1 := by linarith [ha.1]
    have h1 : (a + 1) ^ (-t) ≤ 1 := by
      calc (a + 1) ^ (-t) ≤ (a + 1) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)
        _ = 1 := Real.rpow_zero _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ha.1.le _)
      (Real.rpow_nonneg (by linarith [ha.1]) _))]
    calc a ^ (t - 2) * (a + 1) ^ (-t) ≤ a ^ (t - 2) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha.1.le _)
      _ = a ^ (t - 2) := mul_one _
  have hint_a_ge : (4 : ℝ)⁻¹ * (t - 1)⁻¹ ≤
      ∫ a in Set.Ioo (0 : ℝ) 1, a ^ (t - 2) * (a + 1) ^ (-t) := by
    have hpow_val : ∫ a in Set.Ioo (0 : ℝ) 1, a ^ (t - 2) = (t - 1)⁻¹ := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith : -1 < t - 2))]
      have hne : t - 1 ≠ 0 := by linarith
      have hadd : t - 2 + 1 = t - 1 := by ring
      rw [hadd, Real.one_rpow, Real.zero_rpow hne, sub_zero, one_div]
    rw [← hpow_val, ← integral_const_mul]
    refine setIntegral_mono_on (hint_a_pow.const_mul _) hint_a_int measurableSet_Ioo fun a ha ↦ ?_
    have hge : (4 : ℝ)⁻¹ ≤ (a + 1) ^ (-t) := by
      have h4 : (4 : ℝ)⁻¹ = (2 : ℝ) ^ (-(2 : ℝ)) := by norm_num
      rw [h4]
      calc (2 : ℝ) ^ (-(2 : ℝ)) ≤ (2 : ℝ) ^ (-t) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ (a + 1) ^ (-t) :=
            Real.rpow_le_rpow_of_nonpos (by linarith [ha.1]) (by linarith [ha.2]) (by linarith)
    calc (4 : ℝ)⁻¹ * a ^ (t - 2) = a ^ (t - 2) * (4 : ℝ)⁻¹ := mul_comm _ _
      _ ≤ a ^ (t - 2) * (a + 1) ^ (-t) :=
          mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg ha.1.le _)
  rw [hint_real, hprod_eq, hint_b, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
    (le_trans (by positivity) hint_a_ge) (inv_nonneg.mpr (by linarith)))]
  calc (4 * t * (t - 1))⁻¹ = ((4 : ℝ)⁻¹ * (t - 1)⁻¹) * t⁻¹ := by field_simp
    _ ≤ (∫ a in Set.Ioo (0 : ℝ) 1, a ^ (t - 2) * (a + 1) ^ (-t)) * t⁻¹ :=
        mul_le_mul_of_nonneg_right hint_a_ge (inv_nonneg.mpr (by linarith))

/-- **Counterexample to the literal pole-locus formula of Proposition `\label{ac}`**: at $r = 2$,
$\sigma = \mathrm{swap}\;0\;1$, and $z_0 = (2, 1)$, the point $z_0$ lies outside the literal
claimed pole set `propAcLiteralPoleSet σ`, yet $\|I_\sigma(2, t)\| \to +\infty$ as $t \to 1^+$,
so $I_\sigma$ admits no analytic continuation across $z_0$. -/
theorem prop_ac_literal_counterexample :
    (![(2 : ℂ), 1] : Fin 2 → ℂ) ∉ propAcLiteralPoleSet (Equiv.swap (0 : Fin 2) 1) ∧
    Tendsto (fun t : ℝ ↦ ‖contMZVSimplexIntegral (Equiv.swap (0 : Fin 2) 1)
      (![(2 : ℂ), (t : ℂ)] : Fin 2 → ℂ)‖) (𝓝[>] (1 : ℝ)) atTop ∧
    ¬ ∃ F : (Fin 2 → ℂ) → ℂ, AnalyticAt ℂ F (![(2 : ℂ), 1] : Fin 2 → ℂ) ∧
      Set.EqOn F (contMZVSimplexIntegral (Equiv.swap (0 : Fin 2) 1)) (cmzvConvRegion 2) := by
  have hnot : (![(2 : ℂ), 1] : Fin 2 → ℂ) ∉ propAcLiteralPoleSet (Equiv.swap (0 : Fin 2) 1) :=
    counterexample_not_mem_literalPoleSet
  have htend : Tendsto (fun t : ℝ ↦ ‖contMZVSimplexIntegral (Equiv.swap (0 : Fin 2) 1)
      (![(2 : ℂ), (t : ℂ)] : Fin 2 → ℂ)‖) (𝓝[>] (1 : ℝ)) atTop := by
    have hlow : Tendsto (fun t : ℝ ↦ (4 * t * (t - 1))⁻¹) (𝓝[>] (1 : ℝ)) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun t : ℝ ↦ 4 * t * (t - 1)) := by fun_prop
        have h0 : 4 * (1 : ℝ) * (1 - 1) = 0 := by norm_num
        exact h0 ▸ (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht1 : 1 < t := mem_Ioi.mp ht
        exact mem_Ioi.mpr (by positivity)
    refine tendsto_atTop_mono' _ ?_ hlow
    have hmem : Set.Ioo (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with t ht
    exact counterexample_norm_ge ht.1 ht.2.le
  refine ⟨hnot, htend, ?_⟩
  rintro ⟨F, hF_an, hF_eq⟩
  let s : ℝ → Fin 2 → ℂ := fun t ↦ ![(2 : ℂ), (t : ℂ)]
  have hs_tend : Tendsto s (𝓝[>] (1 : ℝ)) (𝓝 (![(2 : ℂ), 1] : Fin 2 → ℂ)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp [s]
    · simpa [s] using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  have hF_tend : Tendsto (fun t : ℝ ↦ ‖F (s t)‖) (𝓝[>] (1 : ℝ))
      (𝓝 ‖F (![(2 : ℂ), 1] : Fin 2 → ℂ)‖) :=
    (hF_an.continuousAt.norm.tendsto).comp hs_tend
  have hev : (fun t : ℝ ↦ ‖F (s t)‖) =ᶠ[𝓝[>] (1 : ℝ)]
      fun t : ℝ ↦ ‖contMZVSimplexIntegral (Equiv.swap (0 : Fin 2) 1) (s t)‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hF_eq (counterexample_mem_cmzvConvRegion (mem_Ioi.mp ht))]
  exact not_tendsto_nhds_of_tendsto_atTop htend _ (hF_tend.congr' hev)

/-- No function holomorphic away from the literal pole locus `propAcLiteralPoleSet σ` can
agree with $I_\sigma$ on `cmzvConvRegion 2` for $\sigma = \mathrm{swap}\;0\;1$. -/
theorem prop_ac_literal_no_continuation_on_compl :
    ¬ ∃ F : (Fin 2 → ℂ) → ℂ,
      AnalyticOnNhd ℂ F (propAcLiteralPoleSet (Equiv.swap (0 : Fin 2) 1))ᶜ ∧
      Set.EqOn F (contMZVSimplexIntegral (Equiv.swap (0 : Fin 2) 1)) (cmzvConvRegion 2) := by
  rintro ⟨F, hF_an, hF_eq⟩
  exact prop_ac_literal_counterexample.2.2
    ⟨F, hF_an _ prop_ac_literal_counterexample.1, hF_eq⟩

/-- Standing-hypothesis non-vacuity witness for Proposition `\label{ac}` and
`prop_ac_literal_counterexample`: $r = 2 \ge 1$ is nontrivial, $\sigma = \mathrm{swap}\;0\;1 \ne 1$,
$(2, 2)$ lies in `cmzvConvRegion 2` with nonzero chamber integral $I_\sigma(2, 2) \ne 0$, and
$(2, 1)$ lies on `sigmaTruePoleSet σ`. -/
theorem prop_ac_standing_hypotheses_nonvacuous :
    1 ≤ (2 : ℕ) ∧
    Equiv.swap (0 : Fin 2) 1 ≠ 1 ∧
    (![(2 : ℂ), 2] : Fin 2 → ℂ) ∈ cmzvConvRegion 2 ∧
    contMZVSimplexIntegral (Equiv.swap (0 : Fin 2) 1) (![(2 : ℂ), 2] : Fin 2 → ℂ) ≠ 0 ∧
    (![(2 : ℂ), 1] : Fin 2 → ℂ) ∈ sigmaTruePoleSet (Equiv.swap (0 : Fin 2) 1) := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := DFunLike.congr_fun h 0
    simp at h0
  · simpa using counterexample_mem_cmzvConvRegion (by norm_num : (1 : ℝ) < 2)
  · have hnorm : (4 * (2 : ℝ) * (2 - 1))⁻¹ ≤
        ‖contMZVSimplexIntegral (Equiv.swap (0 : Fin 2) 1)
          (![(2 : ℂ), 2] : Fin 2 → ℂ)‖ := by
      simpa using counterexample_norm_ge (by norm_num : (1 : ℝ) < 2) (le_rfl : (2 : ℝ) ≤ 2)
    have hpos : (0 : ℝ) < ‖contMZVSimplexIntegral (Equiv.swap (0 : Fin 2) 1)
        (![(2 : ℂ), 2] : Fin 2 → ℂ)‖ :=
      lt_of_lt_of_le (by norm_num) hnorm
    exact norm_pos_iff.mp hpos
  · refine mem_sigmaTruePoleSet_iff.mpr ⟨0, 0, ?_⟩
    rw [sigmaYExponent_apply]
    have hf : Finset.univ.filter
        (fun j : Fin 2 ↦ sigmaPrefixMin (Equiv.swap (0 : Fin 2) 1) j ≤ 0) = {1} := by
      ext j
      fin_cases j <;> simp [sigmaPrefixMin_swap_zero, sigmaPrefixMin_swap_one]
    rw [hf, Finset.sum_singleton]
    simp

end Counterexample

end Papers.arxiv_2111_15062
