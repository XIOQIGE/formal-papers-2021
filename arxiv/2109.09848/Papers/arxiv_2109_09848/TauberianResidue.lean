module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Beneš, "Counting extensions of
   imaginary quadratic fields", arXiv:2109.09848 (v1), https://arxiv.org/abs/2109.09848. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.IkeharaDelange
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Papers.arxiv_2109_09848.Defs
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Papers.arxiv_2109_09848.ConductorsDiscriminant
import Papers.arxiv_2109_09848.LocalUnits
import TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic
import TauCeti.RingTheory.ClassGroup.ElementaryTwoQuotient
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Basic
import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Even
import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminants
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.ElementaryTwoQuotient
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import TauCeti.NumberTheory.NumberField.Quadratic.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.NarrowClassGroup
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Radicand
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Tauberian Theorem, Dedekind Zeta Residue, and Odd-Class-Number Quadratic Fields

This module formalizes the analytic and genus-theoretic prerequisites from Sections 8 and 10 of
Alexandr Beneš, *Counting extensions of imaginary quadratic fields* (`arXiv:2109.09848v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Theorem `\label{tauberian}`** (`thesis.tex`, lines 525–537): the Ikehara–Delange Tauberian
  theorem (`tauberian_ikehara_delange`, `tauberian_ikehara_delange_real`), its simple-pole
  specializations (`tauberian_simple_pole`, `tauberian_simple_pole_nat`), and the sign-changing
  erratum counterexample (`tauberian_sign_changing_counterexample`).
* **Theorem `\label{residue}`** (`thesis.tex`, lines 542–549): the class number formula for
  `NumberField.dedekindZeta_residue` (`dedekindZeta_residue_formula`), the residue limit of
  `(s - 1) * dedekindZetaC K s` at `s = 1` (`tendsto_sub_one_mul_dedekindZetaC`), and the
  imaginary and real quadratic specializations (`dedekindZeta_residue_imaginary_quadratic`,
  `dedekindZeta_residue_imaginary_quadratic_of_discr_ne`, `dedekindZeta_residue_real_quadratic`).
* **Imaginary quadratic odd-class-number theorem** (`thesis.tex`, lines 613–615):
  `imaginary_quadratic_odd_classNumber_classification` and its converse
  `imaginary_quadratic_odd_classNumber_of_prime_discr`.
* **Real quadratic odd-class-number characterization** (`thesis.tex`, lines 690–692):
  `real_quadratic_odd_classNumber_norm_neg_one_two_unramified_iff`.

## Source correspondence

* Section 8, Theorem `\label{tauberian}` (`thesis.tex`, lines 525–537):
  `tauberian_ikehara_delange`, `tauberian_ikehara_delange_real`, `tauberian_simple_pole`,
  `tauberian_simple_pole_nat`, and `tauberian_sign_changing_counterexample`.
* Section 8, Theorem `\label{residue}` (`thesis.tex`, lines 542–549):
  `dedekindZeta_residue_formula`, `tendsto_sub_one_mul_dedekindZetaC`,
  `dedekindZeta_residue_imaginary_quadratic`,
  `dedekindZeta_residue_imaginary_quadratic_of_discr_ne`, and
  `dedekindZeta_residue_real_quadratic`.
* Section 8, Theorem (`thesis.tex`, lines 613–615):
  `imaginary_quadratic_odd_classNumber_classification` and
  `imaginary_quadratic_odd_classNumber_of_prime_discr`.
* Section 10, Theorem (`thesis.tex`, lines 690–692):
  `real_quadratic_odd_classNumber_norm_neg_one_two_unramified_iff`.

## Formalization notes

In `thesis.tex` (lines 525–537), Theorem `\label{tauberian}` omits coefficient non-negativity
$a_n \ge 0$ (and in the simple-pole special case omits analyticity of $f(s) - r / (s - 1)$ on
$\mathrm{Re}(s) \ge 1$). See `tauberian_sign_changing_counterexample` for an explicit witness.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_09848

open Asymptotics Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open NumberField NumberField.InfinitePlace NumberField.Units Polynomial
open TauCeti TauCeti.Multiquadratic
open scoped Topology

/-! ### Section 8, Theorem `\label{tauberian}`: Ikehara–Delange Tauberian theorem -/

section Tauberian

/-- **Ikehara–Delange Tauberian theorem** (complex little-$o$ form, `thesis.tex`, lines 525–537,
Theorem `\label{tauberian}`, with the required coefficient non-negativity $a_n \ge 0$). -/
theorem tauberian_ikehara_delange {a : ℕ → ℝ} {α w : ℝ} {g h : ℂ → ℂ}
    (hα : 0 < α) (hw : 0 < w) (ha : ∀ n, 1 ≤ n → 0 ≤ a n)
    (hg : AnalyticOnNhd ℂ g {s : ℂ | α ≤ s.re})
    (hh : AnalyticOnNhd ℂ h {s : ℂ | α ≤ s.re})
    (hL : ∀ s : ℂ, α < s.re →
      LSeriesHasSum (fun n ↦ (a n : ℂ)) s (g s * (s - α) ^ (-(w : ℂ)) + h s)) :
    (fun X : ℝ ↦ ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n : ℝ) : ℂ) -
      (g α / ((α : ℂ) * Complex.Gamma w)) * ((X ^ α * (Real.log X) ^ (w - 1) : ℝ) : ℂ)) =o[atTop]
      fun X : ℝ ↦ ((X ^ α * (Real.log X) ^ (w - 1) : ℝ) : ℂ) :=
  LSeries.ikehara_delange_isLittleO hα hw ha hg hh hL

/-- **Ikehara–Delange Tauberian theorem** (real little-$o$ form, `thesis.tex`, lines 525–537,
Theorem `\label{tauberian}`, with the required coefficient non-negativity $a_n \ge 0$). -/
theorem tauberian_ikehara_delange_real {a : ℕ → ℝ} {α w : ℝ} {g h : ℂ → ℂ}
    (hα : 0 < α) (hw : 0 < w) (ha : ∀ n, 1 ≤ n → 0 ≤ a n)
    (hg : AnalyticOnNhd ℂ g {s : ℂ | α ≤ s.re})
    (hh : AnalyticOnNhd ℂ h {s : ℂ | α ≤ s.re})
    (hL : ∀ s : ℂ, α < s.re →
      LSeriesHasSum (fun n ↦ (a n : ℂ)) s (g s * (s - α) ^ (-(w : ℂ)) + h s)) :
    (fun X : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) -
      ((g α).re / (α * Real.Gamma w)) * (X ^ α * (Real.log X) ^ (w - 1))) =o[atTop]
      fun X : ℝ ↦ X ^ α * (Real.log X) ^ (w - 1) :=
  LSeries.ikehara_delange_isLittleO_real hα hw ha hg hh hL

/-- Positivity of the leading coefficient $\mathrm{Re}\,g(\alpha)$ when $g(\alpha) \neq 0$ in
Theorem `\label{tauberian}` (`thesis.tex`, lines 525–537). -/
theorem tauberian_ikehara_delange_leading_pos {a : ℕ → ℝ} {α w : ℝ} {g h : ℂ → ℂ}
    (hα : 0 < α) (hw : 0 < w) (ha : ∀ n, 1 ≤ n → 0 ≤ a n)
    (hg : AnalyticOnNhd ℂ g {s : ℂ | α ≤ s.re})
    (hh : AnalyticOnNhd ℂ h {s : ℂ | α ≤ s.re}) (hgα : g α ≠ 0)
    (hL : ∀ s : ℂ, α < s.re →
      LSeriesHasSum (fun n ↦ (a n : ℂ)) s (g s * (s - α) ^ (-(w : ℂ)) + h s)) :
    (g α).im = 0 ∧ 0 < (g α).re := by
  obtain ⟨him, hre, _⟩ := LSeries.ikehara_delange hα hw ha hg hh hL
  refine ⟨him, lt_of_le_of_ne hre fun h0 ↦ hgα (Complex.ext h0.symm him)⟩

/-- **Simple-pole Tauberian theorem** (`thesis.tex`, lines 532–537, special case of Theorem
`\label{tauberian}`, with non-negativity $a_n \ge 0$ and boundary holomorphicity of
$f(s) - r/(s - 1)$ on $\mathrm{Re}(s) \ge 1$). -/
theorem tauberian_simple_pole {a : ℕ → ℝ} {r : ℂ} {h : ℂ → ℂ}
    (ha : ∀ n, 1 ≤ n → 0 ≤ a n) (hh : AnalyticOnNhd ℂ h {s : ℂ | 1 ≤ s.re})
    (hL : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n ↦ (a n : ℂ)) s (r / (s - 1) + h s)) :
    (fun X : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) - r.re * X) =o[atTop] fun X : ℝ ↦ X :=
  (LSeries.ikehara_delange_simple_pole ha hh hL).2.2

/-- **Simple-pole Tauberian theorem** over $\mathbb{N}$ (`thesis.tex`, lines 532–537). -/
theorem tauberian_simple_pole_nat {a : ℕ → ℝ} {r : ℂ} {h : ℂ → ℂ}
    (ha : ∀ n, 1 ≤ n → 0 ≤ a n) (hh : AnalyticOnNhd ℂ h {s : ℂ | 1 ≤ s.re})
    (hL : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n ↦ (a n : ℂ)) s (r / (s - 1) + h s)) :
    (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, a n) - r.re * (N : ℝ)) =o[atTop]
      fun N : ℕ ↦ (N : ℝ) :=
  LSeries.ikehara_delange_simple_pole_nat ha hh hL

/-- **Erratum counterexample for Theorem `\label{tauberian}`** (`thesis.tex`, lines 525–537):
without coefficient non-negativity $a_n \ge 0$, the asymptotic $\sum_{1 \le n \le X} a_n = r X +
o(X)$ can fail even when $f(s) - 1/(s - 1)$ extends analytically across $\mathrm{Re}(s) \ge 1$. -/
theorem tauberian_sign_changing_counterexample :
    ∃ (a : ℕ → ℝ) (h : ℂ → ℂ),
      AnalyticOnNhd ℂ h {s : ℂ | 1 ≤ s.re} ∧
      (∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n ↦ (a n : ℂ)) s (1 / (s - 1) + h s)) ∧
      ¬ ((fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, a n) - (N : ℝ)) =o[atTop] fun N : ℕ ↦ (N : ℝ)) ∧
      ¬ ((fun X : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) - X) =o[atTop] fun X : ℝ ↦ X) :=
  LSeries.exists_not_ikehara_delange_of_sign_changing

end Tauberian

/-! ### Section 8, Theorem `\label{residue}`: Residue of the Dedekind zeta function -/

section ResidueFormula

/-- **Class number formula for the residue of $\zeta_K(s)$ at $s = 1$** (`thesis.tex`,
lines 542–549, Theorem `\label{residue}`). -/
theorem dedekindZeta_residue_formula (K : Type*) [Field K] [NumberField K] :
    NumberField.dedekindZeta_residue K =
      (2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
        regulator K * NumberField.classNumber K) /
        (torsionOrder K * Real.sqrt |(NumberField.discr K : ℝ)|) :=
  NumberField.dedekindZeta_residue_def K

/-- **Residue limit of the continued Dedekind zeta function** at $s = 1$:
$\lim_{s \to 1} (s - 1) \zeta_K(s) = \mathrm{Res}_{s = 1} \zeta_K(s)$ (`thesis.tex`,
lines 542–549). -/
theorem tendsto_sub_one_mul_dedekindZetaC (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun s : ℂ ↦ (s - 1) * TauCeti.LFunctions.dedekindZetaC K s)
      (nhdsWithin 1 {1}ᶜ) (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) := by
  have hcont : ContinuousAt (NumberField.Hecke.dedekindZetaMulSubOne K) 1 :=
    (NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne (K := K) 1 (by simp)).continuousAt
  have htend : Tendsto (NumberField.Hecke.dedekindZetaMulSubOne K) (nhdsWithin 1 {1}ᶜ)
      (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) := by
    simpa only [NumberField.Hecke.dedekindZetaMulSubOne_one] using
      hcont.continuousWithinAt.tendsto
  refine htend.congr' ?_
  have hmem : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs hs1
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hs1' : s ≠ 1 := hs1
  rw [NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont (K := K) hs hs1',
    NumberField.Hecke.dedekindZetaMulSubOne_eq_mul (K := K) hs0 hs1']

/-- **Imaginary quadratic specialization of Theorem `\label{residue}`** (`thesis.tex`,
lines 542–549): $r_1 = 0$, $r_2 = 1$, $\mathrm{Reg}_K = 1$, and
$\mathrm{Res}_{s = 1} \zeta_K(s) = 2 \pi h_K / (w_K \sqrt{\mathfrak{d}_K})$. -/
theorem dedekindZeta_residue_imaginary_quadratic (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) :
    nrRealPlaces K = 0 ∧
      nrComplexPlaces K = 1 ∧
      regulator K = 1 ∧
      NumberField.dedekindZeta_residue K =
        (2 * Real.pi * NumberField.classNumber K) /
          (torsionOrder K * Real.sqrt |(NumberField.discr K : ℝ)|) := by
  have hr1 : nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have hr2 : nrComplexPlaces K = 1 :=
    InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two (K := K) hK
  have hreg : regulator K = 1 := Units.regulator_eq_one_of_isTotallyComplex_of_finrank_eq_two K hK
  refine ⟨hr1, hr2, hreg, ?_⟩
  rw [dedekindZeta_residue_formula, hr1, hr2, hreg, pow_zero, one_mul, pow_one, mul_one]

/-- When an imaginary quadratic field has $\mathrm{disc}(K) \notin \{-4, -3\}$, its torsion order
is $w_K = 2$ and $\mathrm{Res}_{s = 1} \zeta_K(s) = \pi h_K / \sqrt{\mathfrak{d}_K}$. -/
theorem dedekindZeta_residue_imaginary_quadratic_of_discr_ne (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (h4 : NumberField.discr K ≠ -4) (h3 : NumberField.discr K ≠ -3) :
    torsionOrder K = 2 ∧
      NumberField.dedekindZeta_residue K =
        (Real.pi * NumberField.classNumber K) / Real.sqrt |(NumberField.discr K : ℝ)| := by
  have hw : torsionOrder K = 2 := by
    simpa [h4, h3] using TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two hK
  refine ⟨hw, ?_⟩
  have hres := (dedekindZeta_residue_imaginary_quadratic K hK).2.2.2
  rw [hres, hw, Nat.cast_ofNat]
  ring

/-- **Real quadratic specialization of Theorem `\label{residue}`** (`thesis.tex`, lines 542–549
and 704): $r_1 = 2$, $r_2 = 0$, $w_K = 2$, $\mathrm{Reg}_K = \log \varepsilon$, and
$\mathrm{Res}_{s = 1} \zeta_K(s) = 2 \log(\varepsilon) h_K / \sqrt{\mathfrak{d}_K}$. -/
theorem dedekindZeta_residue_real_quadratic (K : Type*) [Field K] [NumberField K]
    [IsTotallyReal K] (hK : Module.finrank ℚ K = 2) (ε : (𝓞 K)ˣ)
    (hε : Subgroup.closure {ε} ⊔ torsion K = ⊤) (w₀ : InfinitePlace K) (hw₀ : w₀.IsReal)
    (hε_gt : 1 < w₀.embedding_of_isReal hw₀ (ε : K)) :
    nrRealPlaces K = 2 ∧
      nrComplexPlaces K = 0 ∧
      torsionOrder K = 2 ∧
      regulator K = Real.log (w₀.embedding_of_isReal hw₀ (ε : K)) ∧
      NumberField.dedekindZeta_residue K =
        (2 * Real.log (w₀.embedding_of_isReal hw₀ (ε : K)) * NumberField.classNumber K) /
          Real.sqrt |(NumberField.discr K : ℝ)| := by
  have hr1 : nrRealPlaces K = 2 := (IsTotallyReal.finrank K).symm.trans hK
  have hr2 : nrComplexPlaces K = 0 := IsTotallyReal.nrComplexPlaces_eq_zero K
  have hw : torsionOrder K = 2 := TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal hw₀
  have hrank : rank K = 1 := Units.rank_eq_one_of_finrank_eq_two_of_isReal hK hw₀
  have hw_eq : w₀ ((ε : 𝓞 K) : K) = w₀.embedding_of_isReal hw₀ (ε : K) := by
    rw [← norm_embedding_of_isReal hw₀ ((ε : 𝓞 K) : K), Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans hε_gt)]
  have hw_gt : 1 < w₀ ((ε : 𝓞 K) : K) := by rwa [hw_eq]
  have hreg : regulator K = Real.log (w₀.embedding_of_isReal hw₀ (ε : K)) := by
    rw [TauCeti.NumberField.Units.regulator_eq_mult_log_of_rank_eq_one hrank ε hε w₀ hw_gt,
      hw₀.mult_eq_one, Nat.cast_one, one_mul, hw_eq]
  refine ⟨hr1, hr2, hw, hreg, ?_⟩
  rw [dedekindZeta_residue_formula, hr1, hr2, hw, hreg, pow_zero, mul_one]
  norm_num [mul_assoc, mul_comm, mul_left_comm]
  ring

end ResidueFormula

/-! ### Genus-theoretic helpers for odd class numbers -/

section OddClassNumberHelpers

private lemma odd_card_of_twoRank_eq_zero {G : Type*} [CommGroup G] [Finite G]
    (h : TauCeti.twoRank G = 0) : Odd (Nat.card G) := by
  by_contra hnot
  have heven : Even (Nat.card G) := Nat.not_odd_iff_even.mp hnot
  have hdvd : 2 ∣ Nat.card G := even_iff_two_dvd.mp heven
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
  have hx2 : x ^ 2 = 1 := by rw [← hx, pow_orderOf_eq_one]
  have hx1 : x ≠ 1 := fun h1 ↦ by simp [h1] at hx
  have hcard1 : Nat.card {g : G // g ^ 2 = 1} = 1 := by
    rw [← TauCeti.card_elementaryTwoQuotient_eq_card_twoTorsion,
      TauCeti.card_elementaryTwoQuotient_eq_two_pow_twoRank, h, pow_zero]
  obtain ⟨y, hy⟩ := Nat.card_eq_one_iff_exists.mp hcard1
  exact hx1 (congrArg Subtype.val ((hy ⟨x, hx2⟩).trans (hy ⟨1, one_pow 2⟩).symm))

private lemma odd_classNumber_of_twoRank_eq_zero (K : Type*) [Field K] [NumberField K]
    (h : ClassGroup.twoRank (𝓞 K) = 0) : Odd (NumberField.classNumber K) := by
  have h2 : TauCeti.twoRank (ClassGroup (𝓞 K)) = 0 := by
    rwa [TauCeti.twoRank_def, ← ClassGroup.twoRank_def]
  rw [NumberField.classNumber, ← Nat.card_eq_fintype_card]
  exact odd_card_of_twoRank_eq_zero h2

private lemma twoRank_eq_zero_of_odd_classNumber (K : Type*) [Field K] [NumberField K]
    (hodd : Odd (NumberField.classNumber K)) : ClassGroup.twoRank (𝓞 K) = 0 := by
  rw [ClassGroup.twoRank_def, ← TauCeti.twoRank_def]
  apply TauCeti.twoRank_of_odd_card
  rwa [Nat.card_eq_fintype_card, ← NumberField.classNumber]

private lemma isUnramifiedIn_two_iff_forall_ramificationIdx_eq_one (K : Type*) [Field K]
    [NumberField K] :
    Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(2 : ℤ)}) ↔
      ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v.asIdeal.ramificationIdx ℤ = 1 := by
  rw [← NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) Int.prime_two,
    NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) Int.prime_two]
  constructor
  · intro h v hv
    have hunr : Algebra.IsUnramifiedAt ℤ v.asIdeal := h v.asIdeal v.isPrime (by simpa using hv)
    exact (Ideal.ramificationIdx_eq_one_iff (R := ℤ) (q := v.asIdeal)).mpr hunr
  · intro h P hP h2P
    have hPbot : P ≠ ⊥ := fun hbot ↦ by
      rw [hbot, Ideal.mem_bot] at h2P
      exact absurd h2P (by norm_num)
    have he := h ⟨P, hP, hPbot⟩ (by simpa using h2P)
    exact (Ideal.ramificationIdx_eq_one_iff (R := ℤ) (q := P)).mp he

end OddClassNumberHelpers

/-! ### Section 8: Imaginary quadratic fields with odd class number -/

section ImaginaryQuadraticOddClassNumber

/-- **Classification of imaginary quadratic fields with odd class number** (`thesis.tex`,
lines 613–615): an imaginary quadratic field $K$ with odd class number and
$K \not\cong \mathbb{Q}(i), \mathbb{Q}(\sqrt{-2})$ has discriminant $-p$ and is isomorphic to
$\mathbb{Q}(\sqrt{-p})$ for some prime $p \equiv 3 \pmod{4}$. -/
theorem imaginary_quadratic_odd_classNumber_classification (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (hodd : Odd (NumberField.classNumber K))
    (h4 : NumberField.discr K ≠ -4) (h8 : NumberField.discr K ≠ -8) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ NumberField.discr K = -(p : ℤ) ∧
      Nonempty (K ≃ₐ[ℚ] QuadraticAlgebra ℚ (-(p : ℚ)) 0) := by
  obtain ⟨θ, d, hmin, hgen, hsf, hd⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top_of_isTotallyComplex hK
  have h2rank : ClassGroup.twoRank (𝓞 K) = 0 :=
    twoRank_eq_zero_of_odd_classNumber K hodd
  have htr : ClassGroup.twoRank (𝓞 K) = (ramifiedPrimes K).ncard - 1 :=
    TauCeti.Multiquadratic.twoRank_eq_ncard_ramifiedPrimes_sub_one hmin hgen hsf hd
  have hne : (ramifiedPrimes K).Nonempty :=
    NumberField.ramifiedPrimes_nonempty_iff.mpr (by omega)
  have hpos : 0 < (ramifiedPrimes K).ncard :=
    (Set.ncard_pos NumberField.finite_ramifiedPrimes).mpr hne
  have hncard : (ramifiedPrimes K).ncard = 1 := by omega
  obtain ⟨s, hs, hprod, hscard⟩ :=
    exists_finset_primeDiscriminant_ncard_ramifiedPrimes hmin hgen hsf
  have hs1 : s.card = 1 := by omega
  obtain ⟨D, rfl⟩ := Finset.card_eq_one.mp hs1
  rw [Finset.prod_singleton] at hprod
  have hD : IsPrimeDiscriminant D := hs D (Finset.mem_singleton_self D)
  have hdisc : NumberField.discr K = D := by
    rw [discr_eq_fundamentalDiscriminant hmin hgen hsf, ← hprod]
  have hDneg : D < 0 := by
    rw [hprod]
    by_cases hd4 : d % 4 = 1
    · rwa [fundamentalDiscriminant_of_mod_four_eq_one hd4]
    · rw [fundamentalDiscriminant_of_mod_four_ne_one hd4]; omega
  rcases isPrimeDiscriminant_iff.mp hD with hDeven | ⟨p, hp, hpodd, rfl⟩
  · rcases isEvenPrimeDiscriminant_iff.mp hDeven with rfl | rfl | rfl
    · exact absurd hdisc h4
    · omega
    · exact absurd hdisc h8
  · have hp4 : p % 4 = 3 := (oddPrimeDiscriminant_neg_iff hpodd).mp hDneg
    have hDp : oddPrimeDiscriminant p = -(p : ℤ) := oddPrimeDiscriminant_of_mod_four_eq_three hp4
    rw [hDp] at hdisc hprod
    have hd4 : d % 4 = 1 := by
      by_contra hd4'
      have hmul : -(p : ℤ) = 4 * d := by
        rwa [fundamentalDiscriminant_of_mod_four_ne_one hd4'] at hprod
      have h2p : 2 ∣ p := by omega
      rcases (Nat.Prime.dvd_iff_eq hp (by norm_num)).mp h2p with rfl
      exact Nat.not_odd_iff_even.mpr (by decide) hpodd
    have hdp : d = -(p : ℤ) := by
      rw [fundamentalDiscriminant_of_mod_four_eq_one hd4] at hprod
      exact hprod.symm
    have heq := NumberField.nonempty_algEquiv_quadraticAlgebra hK hmin
    rw [hdp] at heq
    push_cast at heq
    exact ⟨p, hp, hp4, hdisc, heq⟩

/-- **Converse to the imaginary quadratic odd-class-number classification** (`thesis.tex`,
lines 613–615): for a prime $p > 3$ with $p \equiv 3 \pmod{4}$, an imaginary quadratic field $K$
of discriminant $-p$ has odd class number and satisfies
$\mathrm{disc}(K) \notin \{-4, -3, -8\}$. -/
theorem imaginary_quadratic_odd_classNumber_of_prime_discr (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hp4 : p % 4 = 3) (hdisc : NumberField.discr K = -(p : ℤ)) :
    Odd (NumberField.classNumber K) ∧
      NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3 ∧ NumberField.discr K ≠ -8 := by
  refine ⟨?_, by omega, by omega, by omega⟩
  obtain ⟨θ, d, hmin, hgen, hsf, hd⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top_of_isTotallyComplex hK
  have hram : ramifiedPrimes K = {p} := by
    ext q
    rw [Set.mem_singleton_iff]
    constructor
    · intro hq
      have hqp : q.Prime := NumberField.prime_of_mem_ramifiedPrimes hq
      have hdvd : (q : ℤ) ∣ -(p : ℤ) := by
        rw [← hdisc]
        exact (NumberField.mem_ramifiedPrimes_iff_dvd_discr hqp).mp hq
      have hdvd' : q ∣ p := Int.natCast_dvd_natCast.mp (Int.dvd_neg.mp hdvd)
      exact ((Nat.Prime.dvd_iff_eq hp hqp.ne_one).mp hdvd').symm
    · rintro rfl
      refine (NumberField.mem_ramifiedPrimes_iff_dvd_discr hp).mpr ?_
      rw [hdisc]
      exact dvd_neg.mpr dvd_rfl
  have h2rank : ClassGroup.twoRank (𝓞 K) = 0 := by
    rw [TauCeti.Multiquadratic.twoRank_eq_ncard_ramifiedPrimes_sub_one hmin hgen hsf hd, hram,
      Set.ncard_singleton]
  exact odd_classNumber_of_twoRank_eq_zero K h2rank

end ImaginaryQuadraticOddClassNumber

/-! ### Section 10: Real quadratic odd-class-number characterization -/

section RealQuadraticOddClassNumber

/-- **Characterization of real quadratic fields with odd class number, a unit of norm $-1$, and
$2$ unramified** (`thesis.tex`, lines 690–692): such fields are precisely those of the form
$\mathbb{Q}(\sqrt{p})$ for a prime $p \equiv 1 \pmod{4}$. -/
theorem real_quadratic_odd_classNumber_norm_neg_one_two_unramified_iff (K : Type*) [Field K]
    [NumberField K] [IsTotallyReal K] (hK : Module.finrank ℚ K = 2) :
    (Odd (NumberField.classNumber K) ∧
      (∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal →
        v.asIdeal.ramificationIdx ℤ = 1)) ↔
      ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ NumberField.discr K = (p : ℤ) := by
  obtain ⟨θ, d, hmin, hgen, hsf⟩ := NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  have hd_pos : 0 < d := by
    by_contra hd_le
    rcases eq_or_lt_of_le (not_lt.mp hd_le) with rfl | hd_neg
    · exact absurd hsf (not_squarefree_zero)
    · have : IsTotallyComplex K :=
        NumberField.isTotallyComplex_of_minpoly_eq_X_sq_sub_C_of_neg hmin hd_neg
      exact IsTotallyComplex.not_isTotallyReal (K := K) inferInstance
  constructor
  · rintro ⟨hodd, hu, h2⟩
    have hunr2 : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(2 : ℤ)}) :=
      (isUnramifiedIn_two_iff_forall_ramificationIdx_eq_one K).mpr h2
    have hd4 : d % 4 = 1 :=
      (isUnramifiedIn_two_iff_mod_four_eq_one hmin hgen hsf).mp hunr2
    have hdisc_d : NumberField.discr K = d := by
      rw [discr_eq_fundamentalDiscriminant hmin hgen hsf,
        fundamentalDiscriminant_of_mod_four_eq_one hd4]
    have h2rank : ClassGroup.twoRank (𝓞 K) = 0 :=
      twoRank_eq_zero_of_odd_classNumber K hodd
    have htr : ClassGroup.twoRank (𝓞 K) = (ramifiedPrimes K).ncard - 1 :=
      TauCeti.Multiquadratic.twoRank_eq_ncard_ramifiedPrimes_sub_one_of_exists_norm_eq_neg_one
        hmin hgen hsf hu
    have hne : (ramifiedPrimes K).Nonempty :=
      NumberField.ramifiedPrimes_nonempty_iff.mpr (by omega)
    have hpos : 0 < (ramifiedPrimes K).ncard :=
      (Set.ncard_pos NumberField.finite_ramifiedPrimes).mpr hne
    have hncard : (ramifiedPrimes K).ncard = 1 := by omega
    obtain ⟨s, hs, hprod, hscard⟩ :=
      exists_finset_primeDiscriminant_ncard_ramifiedPrimes hmin hgen hsf
    have hs1 : s.card = 1 := by omega
    obtain ⟨D, rfl⟩ := Finset.card_eq_one.mp hs1
    rw [Finset.prod_singleton, fundamentalDiscriminant_of_mod_four_eq_one hd4] at hprod
    have hD : IsPrimeDiscriminant D := hs D (Finset.mem_singleton_self D)
    have hD_pos : 0 < D := by rw [hprod]; exact hd_pos
    rcases isPrimeDiscriminant_iff.mp hD with hDeven | ⟨p, hp, _, rfl⟩
    · rcases isEvenPrimeDiscriminant_iff.mp hDeven with rfl | rfl | rfl <;> omega
    · have hp4 : p % 4 = 1 := oddPrimeDiscriminant_pos_iff.mp hD_pos
      have hDp : oddPrimeDiscriminant p = (p : ℤ) := oddPrimeDiscriminant_of_mod_four_eq_one hp4
      rw [hDp] at hprod
      exact ⟨p, hp, hp4, hdisc_d.trans hprod.symm⟩
  · rintro ⟨p, hp, hp4, hdisc⟩
    have h2ndvd : ¬ (2 : ℤ) ∣ NumberField.discr K := by rw [hdisc]; omega
    have hunr2 : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(2 : ℤ)}) :=
      (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) Int.prime_two).mp h2ndvd
    have h2 : ∀ v : HeightOneSpectrum (𝓞 K),
        (2 : 𝓞 K) ∈ v.asIdeal → v.asIdeal.ramificationIdx ℤ = 1 :=
      (isUnramifiedIn_two_iff_forall_ramificationIdx_eq_one K).mp hunr2
    have hram : ramifiedPrimes K = {p} := by
      ext q
      rw [Set.mem_singleton_iff]
      constructor
      · intro hq
        have hqp : q.Prime := NumberField.prime_of_mem_ramifiedPrimes hq
        have hdvd : (q : ℤ) ∣ (p : ℤ) := by
          rw [← hdisc]
          exact (NumberField.mem_ramifiedPrimes_iff_dvd_discr hqp).mp hq
        exact ((Nat.Prime.dvd_iff_eq hp hqp.ne_one).mp (Int.natCast_dvd_natCast.mp hdvd)).symm
      · rintro rfl
        refine (NumberField.mem_ramifiedPrimes_iff_dvd_discr hp).mpr ?_
        rw [hdisc]
    have hnarrow_rank : NumberField.NarrowClassGroup.twoRank K = 0 := by
      rw [TauCeti.Multiquadratic.narrowTwoRank_eq_ncard_ramifiedPrimes_sub_one hmin hgen hsf,
        hram, Set.ncard_singleton]
    have hnarrow_rank' : TauCeti.twoRank (NumberField.NarrowClassGroup K) = 0 := by
      rwa [TauCeti.twoRank_def, ← NumberField.NarrowClassGroup.twoRank_def]
    have hnarrow_odd : Odd (Nat.card (NumberField.NarrowClassGroup K)) :=
      odd_card_of_twoRank_eq_zero hnarrow_rank'
    have hmul := NumberField.NarrowClassGroup.card_eq_card_classGroup_mul_card_ker (K := K)
    have hodd_prod : Odd (Nat.card (ClassGroup (𝓞 K)) *
        Nat.card (MonoidHom.ker (NumberField.NarrowClassGroup.toClassGroup (K := K)))) := by
      rwa [← hmul]
    obtain ⟨hodd_cg, hodd_ker⟩ := Nat.odd_mul.mp hodd_prod
    have hodd : Odd (NumberField.classNumber K) := by
      rwa [NumberField.classNumber, ← Nat.card_eq_fintype_card]
    have hker_le : Nat.card (MonoidHom.ker (NumberField.NarrowClassGroup.toClassGroup (K := K))) ≤
        2 := NumberField.card_ker_toClassGroup_le_two hK
    have hker_pos : 0 <
        Nat.card (MonoidHom.ker (NumberField.NarrowClassGroup.toClassGroup (K := K))) :=
      Nat.card_pos
    have hker_one :
        Nat.card (MonoidHom.ker (NumberField.NarrowClassGroup.toClassGroup (K := K))) = 1 := by
      rcases hodd_ker with ⟨m, hm⟩
      omega
    have hcard_eq : Nat.card (NumberField.NarrowClassGroup K) = Nat.card (ClassGroup (𝓞 K)) := by
      rw [hmul, hker_one, mul_one]
    have hu : ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1 :=
      (NumberField.NarrowClassGroup.card_eq_card_classGroup_iff_exists_norm_eq_neg_one
        hmin hgen hd_pos).mp hcard_eq
    exact ⟨hodd, hu, h2⟩

/-- **Explicit field form of the real quadratic classification** (`thesis.tex`, lines 690–692):
under the conditions of `real_quadratic_odd_classNumber_norm_neg_one_two_unramified_iff`, $K$ is
isomorphic to $\mathbb{Q}(\sqrt{p})$ for a prime $p \equiv 1 \pmod{4}$ with
$\mathrm{disc}(K) = p$. -/
theorem real_quadratic_algEquiv_of_odd_classNumber_norm_neg_one_two_unramified (K : Type*)
    [Field K] [NumberField K] [IsTotallyReal K] (hK : Module.finrank ℚ K = 2)
    (hodd : Odd (NumberField.classNumber K))
    (hu : ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal →
      v.asIdeal.ramificationIdx ℤ = 1) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ NumberField.discr K = (p : ℤ) ∧
      Nonempty (K ≃ₐ[ℚ] QuadraticAlgebra ℚ (p : ℚ) 0) := by
  obtain ⟨p, hp, hp4, hdisc⟩ :=
    (real_quadratic_odd_classNumber_norm_neg_one_two_unramified_iff K hK).mp ⟨hodd, hu, h2⟩
  obtain ⟨θ, d, hmin, hgen, hsf⟩ := NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  have hd4 : d % 4 = 1 := by
    by_contra hd4'
    have hmul : 4 * d = (p : ℤ) := by
      rw [discr_eq_fundamentalDiscriminant hmin hgen hsf,
        fundamentalDiscriminant_of_mod_four_ne_one hd4'] at hdisc
      exact hdisc
    have h2p : 2 ∣ p := by omega
    rcases (Nat.Prime.dvd_iff_eq hp (by norm_num)).mp h2p with rfl
    norm_num at hp4
  have hdp : d = (p : ℤ) := by
    rwa [discr_eq_fundamentalDiscriminant hmin hgen hsf,
      fundamentalDiscriminant_of_mod_four_eq_one hd4] at hdisc
  have heq := NumberField.nonempty_algEquiv_quadraticAlgebra hK hmin
  rw [hdp] at heq
  push_cast at heq
  exact ⟨p, hp, hp4, hdisc, heq⟩

end RealQuadraticOddClassNumber

end Papers.arxiv_2109_09848

end
