module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Altavilla, Samuele Mongodi, "Slice
   regular functions as covering maps and global $\star$-roots", arXiv:2109.06920,
   https://arxiv.org/abs/2109.06920, DOI: https://doi.org/10.1007/s12220-022-00945-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2109_06920.SliceDecomposition

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Papers.arxiv_2109_06920.CoveringHelpers
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Quadratic Cones, Real Differential, and Degeneracy Criteria for Slice Regular Functions

Section 3 (`\label{coversect}`, first part) of A. Altavilla and S. Mongodi, *Slice regular
functions as covering maps and global $\star$-roots* (`arXiv:2109.06920`): complex quadratic cones
$Z_q$, their lifted foliations $\mathfrak{Z}_q$, the defining quadratic form $\Phi_q$, the lifted
stem map $\mathscr{F}$, the anticommuting tangent subspace $A_I$ and cone tangent space
$T_w Z_q$, smoothness and explicit real Fréchet differential $Df_q$ at both non-real and real
points, and the degeneracy criteria of Lemma 3.1, Lemma 3.2, and Corollary 3.3.

## Main declarations

* `Papers.arxiv_2109_06920.coneZq`, `Papers.arxiv_2109_06920.foliationZq`,
  `Papers.arxiv_2109_06920.phiZq`, `Papers.arxiv_2109_06920.mem_coneZq_iff_phiZq_eq_zero`,
  `Papers.arxiv_2109_06920.mem_coneZq_iff_eq_of_imagPart_eq_zero`,
  `Papers.arxiv_2109_06920.phiZq_eq_zero_iff_symmetrize_sub_eq_zero`,
  `Papers.arxiv_2109_06920.liftedStemMap`,
  `Papers.arxiv_2109_06920.antiCommSubspace`,
  `Papers.arxiv_2109_06920.mem_antiCommSubspace_iff_orthogonal_span`,
  `Papers.arxiv_2109_06920.tangentSpaceZq`: geometric objects of Section 3.
* `Papers.arxiv_2109_06920.hasFDerivAt_induceSlice_nonreal`,
  `Papers.arxiv_2109_06920.fderiv_induceSlice_sliceTangent_mul_I`,
  `Papers.arxiv_2109_06920.hasFDerivAt_induceSlice_ofReal`,
  `Papers.arxiv_2109_06920.contDiffOn_induceSlice`,
  `Papers.arxiv_2109_06920.contDiffOn_one_induceSlice`: $C^\infty$ smoothness and explicit
  real Fréchet differential formulas for slice regular functions on $\mathrm{axialDomain}(U_0)$.
* `Papers.arxiv_2109_06920.tangent_coneZq_of_not_isInvertible_fderiv`: Lemma 3.1 (`lmm_tang`).
* `Papers.arxiv_2109_06920.not_isInvertible_fderiv_induceSlice_iff`,
  `Papers.arxiv_2109_06920.not_isInvertible_fderiv_induceSlice_ofReal_iff`: Lemma 3.2
  (`lmm_zeroD`) and its real-axis counterpart.
* `Papers.arxiv_2109_06920.not_isInvertible_fderiv_iff_deriv_phiZq_eq_zero`,
  `Papers.arxiv_2109_06920.not_isInvertible_fderiv_iff_analyticOrder_gt_one`: Corollary 3.3
  (`cor_mult`, with the necessary hypothesis $\mathrm{Im}(z) \neq 0$).

## Source correspondence

`main_revised__2_.tex` (`\label{coversect}`): Remark
`\label{rem1}`, Remark `\label{rem_Clinear}`, Lemma `\label{lmm_tang}`, Lemma `\label{lmm_zeroD}`,
and Corollary `\label{cor_mult}`.

## Formalization notes

In Corollary `\label{cor_mult}` (`main_revised__2_.tex` line 565), the hypothesis
$\mathrm{Im}(z) \neq 0$ is required: at
real points $q = x \in \mathbb{R}$, $\Phi_{f(x)} \circ F$ always vanishes to order $\ge 2$ at $x$
even when $Df_x$ is invertible (e.g., $f(q) = q$ at $q = 0$). Here Corollary 3.3 is proved under
$\mathrm{Im}(z) \neq 0$, and real points are characterized separately via `stemDeriv F x = 0`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal Quaternion RealInnerProductSpace

namespace Papers.arxiv_2109_06920

/-! ### 1. Quadratic cones $Z_q$, foliations $\mathfrak{Z}_q$, $\Phi_q$, $\mathscr{F}$, and $A_I$ -/

section ConesAndFoliations

/-- The complex quadratic cone $Z_q = \{w \in \mathbb{H}[\mathbb{C}] \mid \exists I \in \mathbb{S},
\ \pi(w, I) = q\}$. -/
def coneZq (q : ℍ) : Set ℍ[ℂ] :=
  {w : ℍ[ℂ] | ∃ I ∈ Quaternion.imaginaryUnitSphere, biquatEval w I = q}

/-- Definitional unfolding of `coneZq`. -/
theorem coneZq_def (q : ℍ) :
    coneZq q = {w : ℍ[ℂ] | ∃ I ∈ Quaternion.imaginaryUnitSphere, biquatEval w I = q} := by
  rfl

@[simp, grind =]
theorem mem_coneZq_iff {q : ℍ} {w : ℍ[ℂ]} :
    w ∈ coneZq q ↔ ∃ I ∈ Quaternion.imaginaryUnitSphere, biquatEval w I = q := by
  rfl

/-- The lifted foliation leaf $\mathfrak{Z}_q = \{(w, I) \in \mathbb{H}[\mathbb{C}] \times
\mathbb{S} \mid \pi(w, I) = q\}$. -/
def foliationZq (q : ℍ) : Set (ℍ[ℂ] × ℍ) :=
  {p : ℍ[ℂ] × ℍ | p.2 ∈ Quaternion.imaginaryUnitSphere ∧ biquatEval p.1 p.2 = q}

/-- Definitional unfolding of `foliationZq`. -/
theorem foliationZq_def (q : ℍ) :
    foliationZq q =
      {p : ℍ[ℂ] × ℍ | p.2 ∈ Quaternion.imaginaryUnitSphere ∧ biquatEval p.1 p.2 = q} := by
  rfl

@[simp, grind =]
theorem mem_foliationZq_iff {q : ℍ} {p : ℍ[ℂ] × ℍ} :
    p ∈ foliationZq q ↔ p.2 ∈ Quaternion.imaginaryUnitSphere ∧ biquatEval p.1 p.2 = q := by
  rfl

/-- The first projection maps $\mathfrak{Z}_q$ onto $Z_q$. -/
theorem fst_image_foliationZq (q : ℍ) : Prod.fst '' foliationZq q = coneZq q := by
  ext w
  constructor
  · rintro ⟨⟨w', I⟩, ⟨hI, hpi⟩, rfl⟩; exact ⟨I, hI, hpi⟩
  · rintro ⟨I, hI, hpi⟩; exact ⟨(w, I), ⟨hI, hpi⟩, rfl⟩

/-- The defining quadratic function $\Phi_q(w) = \sum_{h=0}^3 (\phi(w)_h - q_h)^2$. -/
noncomputable def phiZq (q : ℍ) (w : ℍ[ℂ]) : ℂ :=
  ∑ h : Fin 4, (phiLinearEquiv w h - phiLinearEquiv (Quaternion.toComplex q) h) ^ 2

/-- Definitional unfolding of `phiZq`. -/
theorem phiZq_def (q : ℍ) :
    phiZq q = fun w : ℍ[ℂ] ↦
      ∑ h : Fin 4, (phiLinearEquiv w h - phiLinearEquiv (Quaternion.toComplex q) h) ^ 2 := by
  rfl

@[simp, grind =]
theorem phiZq_apply (q : ℍ) (w : ℍ[ℂ]) :
    phiZq q w =
      ∑ h : Fin 4, (phiLinearEquiv w h - phiLinearEquiv (Quaternion.toComplex q) h) ^ 2 := by
  rfl

/-- Coordinate expansion of $\Phi_q(w)$ as the biquaternion norm squared of $w - q$. -/
theorem phiZq_eq_normSq_sub (q : ℍ) (w : ℍ[ℂ]) :
    phiZq q w = (w - Quaternion.toComplex q).normSq := by
  rw [phiZq_apply, Fin.sum_univ_four, Quaternion.normSq_def']
  simp only [phiLinearEquiv_apply_zero, phiLinearEquiv_apply_one, phiLinearEquiv_apply_two,
    phiLinearEquiv_apply_three, Quaternion.re_toComplex, Quaternion.imI_toComplex,
    Quaternion.imJ_toComplex, Quaternion.imK_toComplex, Quaternion.re_sub, Quaternion.imI_sub,
    Quaternion.imJ_sub, Quaternion.imK_sub, sq]

/-- Complex conjugation on $\mathbb{H}[\mathbb{C}]$ conjugates $\Phi_q(w)$. -/
theorem phiZq_complexConj (q : ℍ) (w : ℍ[ℂ]) :
    phiZq q (Quaternion.complexConj w) = star (phiZq q w) := by
  rw [phiZq_apply, phiZq_apply, star_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [phiLinearEquiv_complexConj, Pi.star_apply, star_pow, star_sub]
  have hreal : star (phiLinearEquiv (Quaternion.toComplex q) h) =
      phiLinearEquiv (Quaternion.toComplex q) h := by
    fin_cases h <;> simp
  rw [hreal]

/-- The cone $Z_q$ is the zero locus of $\Phi_q$: $w \in Z_q \iff \Phi_q(w) = 0$. -/
theorem mem_coneZq_iff_phiZq_eq_zero (q : ℍ) (w : ℍ[ℂ]) :
    w ∈ coneZq q ↔ phiZq q w = 0 := by
  rw [mem_coneZq_iff, phiZq_eq_normSq_sub, Quaternion.normSq_complex_eq_zero_iff]
  have hr : (w - Quaternion.toComplex q).realPart = w.realPart - q := by
    rw [map_sub, Quaternion.realPart_toComplex]
  have hi : (w - Quaternion.toComplex q).imagPart = w.imagPart := by
    rw [map_sub, Quaternion.imagPart_toComplex, sub_zero]
  rw [hr, hi]
  set p := w.realPart - q; set r := w.imagPart
  constructor
  · rintro ⟨I, hI, hpi⟩
    have hp : p = -(I * r) := by
      have hsub : p + I * r = 0 := by
        simpa only [p, r, biquatEval_def, sub_add_eq_add_sub, sub_eq_zero] using hpi
      exact eq_neg_of_add_eq_zero_left hsub
    exact ⟨by rw [hp, Quaternion.normSq_neg, map_mul, show Quaternion.normSq I = 1 by
          rw [Quaternion.normSq_eq_norm_mul_self, hI.2, mul_one], one_mul],
      by rw [Quaternion.inner_def, hp, neg_mul, Quaternion.re_neg, mul_assoc,
        Quaternion.self_mul_star, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul,
        Quaternion.re_smul, hI.1, smul_zero, neg_zero]⟩
  · rintro ⟨hnorm, horth⟩
    by_cases hr0 : r = 0
    · refine ⟨⟨0, 1, 0, 0⟩, Quaternion.imI_mem_imaginaryUnitSphere, ?_⟩
      have hp0 : p = 0 := by
        have hns : p.normSq = 0 := by simpa [hr0] using hnorm
        exact Quaternion.normSq_eq_zero.mp hns
      rw [biquatEval_def]
      change w.realPart + _ * r = q
      rw [hr0, mul_zero, add_zero]
      exact sub_eq_zero.mp hp0
    · set I : ℍ := -(p * r⁻¹)
      have hI : I ∈ Quaternion.imaginaryUnitSphere := Quaternion.mem_imaginaryUnitSphere_iff.mpr
        ⟨by rw [Quaternion.re_neg, Quaternion.inv_def r, mul_smul_comm, Quaternion.re_smul,
            ← Quaternion.inner_def, horth, smul_zero, neg_zero],
         by have hnr : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr0
            have hnpr : ‖p‖ = ‖r‖ := by
              have hsq : ‖p‖ ^ 2 = ‖r‖ ^ 2 := by
                simpa [sq, Quaternion.normSq_eq_norm_mul_self] using hnorm
              nlinarith [norm_nonneg p, norm_nonneg r]
            rw [norm_neg, norm_mul, norm_inv, hnpr, mul_inv_cancel₀ hnr]⟩
      refine ⟨I, hI, ?_⟩
      rw [biquatEval_def]
      have hIr : I * r = -p := by simp [I, mul_assoc, inv_mul_cancel₀ hr0]
      change w.realPart + I * r = q
      rw [hIr]
      simp [p]

/-- A real point $w \in \mathbb{H}[\mathbb{C}]$ (with $w_1 = 0$) lies in $Z_q$ iff
$w = q$ (equivalently $w_0 = q$). -/
theorem mem_coneZq_iff_eq_of_imagPart_eq_zero {q : ℍ} {w : ℍ[ℂ]} (hw : w.imagPart = 0) :
    w ∈ coneZq q ↔ w = Quaternion.toComplex q := by
  constructor
  · rintro ⟨I, -, hpi⟩
    rw [biquatEval_def, hw, mul_zero, add_zero] at hpi
    exact Quaternion.ext_realPart_imagPart (by rw [hpi, Quaternion.realPart_toComplex])
      (by rw [hw, Quaternion.imagPart_toComplex])
  · rintro rfl
    exact ⟨⟨0, 1, 0, 0⟩, Quaternion.imI_mem_imaginaryUnitSphere, biquatEval_toComplex q _⟩

/-- Real-part characterization: when `w.imagPart = 0`, `w ∈ coneZq q ↔ w.realPart = q`. -/
theorem mem_coneZq_iff_realPart_eq_of_imagPart_eq_zero {q : ℍ} {w : ℍ[ℂ]} (hw : w.imagPart = 0) :
    w ∈ coneZq q ↔ w.realPart = q := by
  rw [mem_coneZq_iff_eq_of_imagPart_eq_zero hw]
  constructor
  · rintro rfl; exact Quaternion.realPart_toComplex q
  · intro h; exact Quaternion.ext_realPart_imagPart (by rw [h, Quaternion.realPart_toComplex])
      (by rw [hw, Quaternion.imagPart_toComplex])

/-- Equivalence between $\Phi_q(F(z)) = 0$, vanishing of $(F(z) - q)(F^c(z) - q^c)$, and
vanishing of the symmetrization $(f - q)^{\mathsf{s}}$ along $\pi(z, I)$. -/
theorem phiZq_eq_zero_iff_symmetrize_sub_eq_zero {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) {z : ℂ} (hz : z ∈ U₀) (q : ℍ) :
    (phiZq q (F z) = 0 ↔
        (F z - Quaternion.toComplex q) * star (F z - Quaternion.toComplex q) = 0) ∧
      (phiZq q (F z) = 0 ↔ ∀ I ∈ Quaternion.imaginaryUnitSphere,
        induceSlice (stemSymmetrize (fun w ↦ F w - Quaternion.toComplex q))
          (sliceEvalC z I) = 0) := by
  have hstem : IsStemFunction U₀ (fun w ↦ F w - Quaternion.toComplex q) :=
    hF.sub (isStemFunction_const_toComplex U₀ q)
  have h1 : phiZq q (F z) = 0 ↔
      (F z - Quaternion.toComplex q) * star (F z - Quaternion.toComplex q) = 0 := by
    rw [phiZq_eq_normSq_sub, Quaternion.self_mul_star]
    constructor
    · intro h; rw [h]; simp
    · intro h; simpa using congrArg QuaternionAlgebra.re h
  refine ⟨h1, ⟨fun h I hI ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [induceSlice_sliceEvalC (isStemFunction_stemSymmetrize hstem) hz hI,
      stemSymmetrize_apply, h1.mp h, biquatEval_zero]
  · have hI₀ := Quaternion.imI_mem_imaginaryUnitSphere
    have h0 := h _ hI₀
    rw [induceSlice_sliceEvalC (isStemFunction_stemSymmetrize hstem) hz hI₀,
      stemSymmetrize_apply, Quaternion.self_mul_star, biquatEval_coe_complex,
      sliceEvalC_eq_sliceEmbed, ← Quaternion.sliceEmbed_zero ⟨0, 1, 0, 0⟩] at h0
    rw [phiZq_eq_normSq_sub]
    exact Quaternion.sliceEmbed_injective hI₀ h0

/-- The lifted stem map $\mathscr{F}(z, I) = (F(z), I)$. -/
def liftedStemMap (F : ℂ → ℍ[ℂ]) : ℂ × ℍ → ℍ[ℂ] × ℍ :=
  fun p ↦ (F p.1, p.2)

/-- Definitional unfolding of `liftedStemMap`. -/
theorem liftedStemMap_def (F : ℂ → ℍ[ℂ]) :
    liftedStemMap F = fun p : ℂ × ℍ ↦ (F p.1, p.2) := by
  rfl

@[simp, grind =]
theorem liftedStemMap_apply (F : ℂ → ℍ[ℂ]) (p : ℂ × ℍ) :
    liftedStemMap F p = (F p.1, p.2) := by
  rfl

/-- Commutative diagram $f \circ \pi = \pi \circ \mathscr{F}$. -/
theorem induceSlice_sliceEvalC_eq_biquatEval_liftedStemMap {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) {z : ℂ} (hz : z ∈ U₀) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    induceSlice F (sliceEvalC z I) =
      biquatEval (liftedStemMap F (z, I)).1 (liftedStemMap F (z, I)).2 :=
  induceSlice_sliceEvalC hF hz hI

/-- The anticommuting subspace $A_I = \{p \in \mathbb{H} \mid I p + p I = 0\} \cong T_I \mathbb{S}$.
-/
def antiCommSubspace (I : ℍ) : Submodule ℝ ℍ where
  carrier := {p : ℍ | I * p + p * I = 0}
  add_mem' {p q} hp hq := by
    change I * (p + q) + (p + q) * I = 0
    rw [mul_add, add_mul, show I * p + I * q + (p * I + q * I) =
      (I * p + p * I) + (I * q + q * I) by abel, hp, hq, add_zero]
  zero_mem' := by change I * 0 + 0 * I = 0; simp
  smul_mem' r {p} hp := by
    change I * (r • p) + (r • p) * I = 0
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hp, smul_zero]

@[simp, grind =]
theorem mem_antiCommSubspace_iff {I p : ℍ} :
    p ∈ antiCommSubspace I ↔ I * p + p * I = 0 := by
  rfl

/-- For $I \in \mathbb{S}$, $p \in A_I$ iff $p$ is purely imaginary and orthogonal to $I$. -/
theorem mem_antiCommSubspace_iff_re_and_inner {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    (p : ℍ) : p ∈ antiCommSubspace I ↔ p.re = 0 ∧ ⟪I, p⟫ = 0 := by
  have hsplit : I * p + p * I =
      (((-2 * ⟪I, p.im⟫ : ℝ) : ℍ)) + (2 * p.re) • I := by
    conv_lhs => rw [← Quaternion.re_add_im p]
    rw [mul_add, add_mul, ← Quaternion.coe_commutes p.re I, Quaternion.coe_mul_eq_smul,
      show p.re • I + I * p.im + (p.re • I + p.im * I) =
        (I * p.im + p.im * I) + (2 * p.re) • I by rw [mul_smul, two_smul]; abel,
      Quaternion.mul_add_mul_eq_neg_two_inner_of_re_eq_zero hI.1 (Quaternion.re_im p)]
  have hinner : ⟪I, p⟫ = ⟪I, p.im⟫ := by
    conv_lhs => rw [← Quaternion.re_add_im p]
    rw [inner_add_right, Quaternion.inner_coe_right_of_re_eq_zero hI.1, zero_add]
  rw [mem_antiCommSubspace_iff, hsplit, hinner]
  constructor
  · intro h
    have hre : -2 * ⟪I, p.im⟫ = 0 := by
      have := congrArg QuaternionAlgebra.re h
      simpa [hI.1] using this
    have horth : ⟪I, p.im⟫ = 0 := by linarith
    have him : (2 * p.re) • I = 0 := by simpa [horth] using h
    have hpre : p.re = 0 := by
      rcases smul_eq_zero.mp him with h2 | hI0
      · linarith
      · exact absurd hI0 (Quaternion.ne_zero_of_mem_imaginaryUnitSphere hI)
    exact ⟨hpre, horth⟩
  · rintro ⟨hpre, horth⟩
    simp [hpre, horth]

/-- Left multiplication by $I$ preserves $A_I$. -/
theorem mul_left_mem_antiCommSubspace {I p : ℍ} (hp : p ∈ antiCommSubspace I) :
    I * p ∈ antiCommSubspace I := by
  rw [mem_antiCommSubspace_iff] at hp ⊢
  rw [mul_assoc, ← mul_add, hp, mul_zero]

/-- Left multiplication by any slice element $\iota_I(c)$ preserves $A_I$. -/
theorem sliceEmbed_mul_mem_antiCommSubspace {I p : ℍ} (c : ℂ) (hp : p ∈ antiCommSubspace I) :
    Quaternion.sliceEmbed I c * p ∈ antiCommSubspace I := by
  rw [Quaternion.sliceEmbed_def, add_mul, Quaternion.coe_mul_eq_smul, smul_mul_assoc]
  exact (antiCommSubspace I).add_mem ((antiCommSubspace I).smul_mem c.re hp)
    ((antiCommSubspace I).smul_mem c.im (mul_left_mem_antiCommSubspace hp))

/-- For $q = \pi(z, I)$ with $\mathrm{Im}(z) \neq 0$, $p \in A_I$ iff $p$ is
orthogonal to both $1$ and $q$. -/
theorem mem_antiCommSubspace_iff_orthogonal_span {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) {z : ℂ} (hz : z.im ≠ 0) (p : ℍ) :
    p ∈ antiCommSubspace I ↔ ⟪(1 : ℍ), p⟫ = 0 ∧ ⟪sliceEvalC z I, p⟫ = 0 := by
  rw [mem_antiCommSubspace_iff_re_and_inner hI]
  have h1 : ⟪(1 : ℍ), p⟫ = p.re := by simp [Quaternion.inner_eq_re_mul_add]
  have hq : ⟪sliceEvalC z I, p⟫ = z.re * p.re + z.im * ⟪I, p⟫ := by
    rw [sliceEvalC_eq_sliceEmbed, Quaternion.sliceEmbed_def, inner_add_left, inner_smul_left]
    simp [Quaternion.inner_eq_re_mul_add]
  rw [h1, hq]
  constructor
  · rintro ⟨hre, hi⟩; exact ⟨hre, by rw [hre, hi, mul_zero, mul_zero, add_zero]⟩
  · rintro ⟨hre, hlin⟩
    refine ⟨hre, ?_⟩
    rw [hre, mul_zero, zero_add] at hlin
    exact (mul_eq_zero.mp hlin).resolve_left hz

/-- The tangent space $T_w Z_q = \ker (D\Phi_q)_w$ in $\mathbb{C}^4$. -/
noncomputable def tangentSpaceZq (q : ℍ) (w : ℍ[ℂ]) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v : Fin 4 → ℂ |
    ∑ h : Fin 4, (phiLinearEquiv w h - phiLinearEquiv (Quaternion.toComplex q) h) * v h = 0}
  add_mem' {u v} hu hv := by
    change ∑ h : Fin 4, _ * (u h + v h) = 0
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hu, hv, add_zero]
  zero_mem' := by change ∑ h : Fin 4, _ * (0 : ℂ) = 0; simp
  smul_mem' c {v} hv := by
    change ∑ h : Fin 4, _ * (c * v h) = 0
    have heq : ∀ h : Fin 4,
        (phiLinearEquiv w h - phiLinearEquiv (Quaternion.toComplex q) h) * (c * v h) =
          c * ((phiLinearEquiv w h - phiLinearEquiv (Quaternion.toComplex q) h) * v h) :=
      fun _ ↦ by ring
    have hzero : ∑ h : Fin 4,
        (phiLinearEquiv w h - phiLinearEquiv (Quaternion.toComplex q) h) * v h = 0 := hv
    simp_rw [heq, ← Finset.mul_sum, hzero, mul_zero]

@[simp, grind =]
theorem mem_tangentSpaceZq_iff {q : ℍ} {w : ℍ[ℂ]} {v : Fin 4 → ℂ} :
    v ∈ tangentSpaceZq q w ↔
      ∑ h : Fin 4, (phiLinearEquiv w h - phiLinearEquiv (Quaternion.toComplex q) h) * v h = 0 := by
  rfl

end ConesAndFoliations

/-! ### 2. Smoothness and explicit real Fréchet differential of slice regular functions -/

section RealDifferential

private noncomputable def reQuatCLM : ℍ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ q.re
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun q ↦ by
      rw [one_mul, Real.norm_eq_abs]
      have hsq : q.re ^ 2 ≤ ‖q‖ ^ 2 := by
        have hns : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
          rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        linarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg q)))

private noncomputable def imQuatCLM : ℍ →L[ℝ] ℍ :=
  ContinuousLinearMap.id ℝ ℍ -
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ)).comp reQuatCLM

private lemma imQuatCLM_apply (q : ℍ) : imQuatCLM q = q.im := by
  change q - q.re • (1 : ℍ) = q.im
  rw [← Quaternion.coe_mul_eq_smul, mul_one]
  exact (eq_sub_of_add_eq' (Quaternion.re_add_im q)).symm

private lemma norm_part_le_two {p : ℍ} {M : ℝ} (hM : 0 ≤ M) (h0 : |p.re| ≤ M)
    (h1 : |p.imI| ≤ M) (h2 : |p.imJ| ≤ M) (h3 : |p.imK| ≤ M) : ‖p‖ ≤ 2 * M := by
  have hs (x : ℝ) (hx : |x| ≤ M) : x ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hns : ‖p‖ ^ 2 = p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have hsq : ‖p‖ ^ 2 ≤ (2 * M) ^ 2 := by linarith [hs _ h0, hs _ h1, hs _ h2, hs _ h3]
  nlinarith [norm_nonneg p]

private lemma real_smul_eq_coe_smul_biquat (r : ℝ) (w : ℍ[ℂ]) : r • w = (r : ℂ) • w :=
  (algebraMap_smul (R := ℝ) (A := ℂ) r w).symm

private noncomputable def realPartPhiCLM : (Fin 4 → ℂ) →L[ℝ] ℍ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ (phiLinearEquiv.symm z).realPart
      map_add' := fun z w ↦ by rw [map_add, map_add]
      map_smul' := fun r z ↦ by
        have hrz : r • z = (r : ℂ) • z := (algebraMap_smul (R := ℝ) (A := ℂ) r z).symm
        rw [hrz, map_smul, RingHom.id_apply, ← real_smul_eq_coe_smul_biquat, map_smul] }
    2 (fun z ↦ norm_part_le_two (norm_nonneg z)
      (by simpa [Quaternion.re_realPart] using
        (Complex.abs_re_le_norm (z 0)).trans (norm_le_pi_norm z 0))
      (by simpa [Quaternion.imI_realPart] using
        (Complex.abs_re_le_norm (z 1)).trans (norm_le_pi_norm z 1))
      (by simpa [Quaternion.imJ_realPart] using
        (Complex.abs_re_le_norm (z 2)).trans (norm_le_pi_norm z 2))
      (by simpa [Quaternion.imK_realPart] using
        (Complex.abs_re_le_norm (z 3)).trans (norm_le_pi_norm z 3)))

private noncomputable def imagPartPhiCLM : (Fin 4 → ℂ) →L[ℝ] ℍ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ (phiLinearEquiv.symm z).imagPart
      map_add' := fun z w ↦ by rw [map_add, map_add]
      map_smul' := fun r z ↦ by
        have hrz : r • z = (r : ℂ) • z := (algebraMap_smul (R := ℝ) (A := ℂ) r z).symm
        rw [hrz, map_smul, RingHom.id_apply, ← real_smul_eq_coe_smul_biquat, map_smul] }
    2 (fun z ↦ norm_part_le_two (norm_nonneg z)
      (by simpa [Quaternion.re_imagPart] using
        (Complex.abs_im_le_norm (z 0)).trans (norm_le_pi_norm z 0))
      (by simpa [Quaternion.imI_imagPart] using
        (Complex.abs_im_le_norm (z 1)).trans (norm_le_pi_norm z 1))
      (by simpa [Quaternion.imJ_imagPart] using
        (Complex.abs_im_le_norm (z 2)).trans (norm_le_pi_norm z 2))
      (by simpa [Quaternion.imK_imagPart] using
        (Complex.abs_im_le_norm (z 3)).trans (norm_le_pi_norm z 3)))

private noncomputable def biquatEvalPhiCLM (I : ℍ) : (Fin 4 → ℂ) →L[ℝ] ℍ :=
  realPartPhiCLM + ((ContinuousLinearMap.mul ℝ ℍ) I).comp imagPartPhiCLM

private lemma biquatEvalPhiCLM_apply (I : ℍ) (z : Fin 4 → ℂ) :
    biquatEvalPhiCLM I z = biquatEval (phiLinearEquiv.symm z) I :=
  rfl

/-- Conjugate symmetry of `stemDeriv` on an open conjugate-symmetric domain. -/
theorem stemDeriv_star {U₀ : Set ℂ} (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (hhol : IsHolomorphicStem U₀ F)
    {z : ℂ} (hz : z ∈ U₀) :
    stemDeriv F (star z) = Quaternion.complexConj (stemDeriv F z) := by
  have hdiff_z : DifferentiableAt ℂ (fun w ↦ phiLinearEquiv (F w)) z :=
    hhol.differentiableAt (hopen.mem_nhds hz)
  have hdiff_sz : DifferentiableAt ℂ (fun w ↦ phiLinearEquiv (F w)) (star z) :=
    hhol.differentiableAt (hopen.mem_nhds (hsym hz))
  let hstar_clm : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
    ContinuousLinearMap.pi fun m ↦ Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj m)
  have hstar_apply : ∀ u : Fin 4 → ℂ, hstar_clm u = star u := fun _ ↦ funext fun _ ↦ rfl
  have h1 : HasFDerivAt (fun w : ℂ ↦ star (phiLinearEquiv (F w)))
      (hstar_clm.comp ((ContinuousLinearMap.toSpanSingleton ℂ
        (deriv (fun w ↦ phiLinearEquiv (F w)) z)).restrictScalars ℝ)) z := by
    have hcomp := hstar_clm.hasFDerivAt.comp z (hdiff_z.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    simpa only [Function.comp_def, hstar_apply] using hcomp
  have h2 : HasFDerivAt (fun w : ℂ ↦ phiLinearEquiv (F (star w)))
      (((ContinuousLinearMap.toSpanSingleton ℂ
        (deriv (fun w ↦ phiLinearEquiv (F w)) (star z))).restrictScalars ℝ).comp
        Complex.conjCLE.toContinuousLinearMap) z :=
    (hdiff_sz.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp z Complex.conjCLE.hasFDerivAt
  have hev : (fun w : ℂ ↦ phiLinearEquiv (F (star w))) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ star (phiLinearEquiv (F w))) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    rw [hF hw, phiLinearEquiv_complexConj]
  have huniq := (h2.congr_of_eventuallyEq hev.symm).unique h1
  have hval := congrArg (fun L : ℂ →L[ℝ] (Fin 4 → ℂ) ↦ L 1) huniq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hval
  have hstar1 : (Complex.conjCLE : ℂ →L[ℝ] ℂ) 1 = 1 := by simp
  rw [hstar1, one_smul, hstar_apply] at hval
  apply phiLinearEquiv.injective
  rw [phiLinearEquiv_stemDeriv, phiLinearEquiv_complexConj, phiLinearEquiv_stemDeriv, hval]

/-- At a real point $x \in U_0 \cap \mathbb{R}$, the stem derivative has vanishing `imagPart`. -/
theorem imagPart_stemDeriv_ofReal {U₀ : Set ℂ} (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (hhol : IsHolomorphicStem U₀ F)
    {x : ℝ} (hx : (x : ℂ) ∈ U₀) :
    (stemDeriv F (x : ℂ)).imagPart = 0 := by
  have hconj := stemDeriv_star hopen hsym hF hhol hx
  rw [Complex.star_def, Complex.conj_ofReal] at hconj
  have him : (stemDeriv F (x : ℂ)).imagPart = -(stemDeriv F (x : ℂ)).imagPart := by
    simpa only [Quaternion.imagPart_complexConj] using congrArg Quaternion.imagPart hconj
  exact (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr him :
    (2 : ℝ) • (stemDeriv F (x : ℂ)).imagPart = 0)).resolve_left two_ne_zero

/-- Explicit real Fréchet differential linear map of $\mathcal{I}(F)$ at a non-real point
$q = \pi(z, I)$ ($\mathrm{Im}(z) \neq 0$, $I \in \mathbb{S}$). -/
noncomputable def sliceFDerivNonrealCLM (F : ℂ → ℍ[ℂ]) (z : ℂ) (I : ℍ) : ℍ →L[ℝ] ℍ :=
  let sliceProj : ℍ →L[ℝ] ℍ :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ)).comp reQuatCLM +
      (innerSL ℝ I).smulRight I
  let perpProj : ℍ →L[ℝ] ℍ := ContinuousLinearMap.id ℝ ℍ - sliceProj
  ((ContinuousLinearMap.mul ℝ ℍ).flip (biquatEval (stemDeriv F z) I)).comp sliceProj +
    ((ContinuousLinearMap.mul ℝ ℍ).flip (F z).imagPart).comp (z.im⁻¹ • perpProj)

/-- Formula for `sliceFDerivNonrealCLM` applied to an arbitrary vector $v \in \mathbb{H}$. -/
@[simp, grind =]
theorem sliceFDerivNonrealCLM_apply (F : ℂ → ℍ[ℂ]) (z : ℂ) (I v : ℍ) :
    sliceFDerivNonrealCLM F z I v =
      ((v.re : ℍ) + ⟪I, v⟫ • I) * biquatEval (stemDeriv F z) I +
        (z.im⁻¹ • (v - ((v.re : ℍ) + ⟪I, v⟫ • I))) * (F z).imagPart := by
  simp only [sliceFDerivNonrealCLM, FunLike.coe_add, FunLike.coe_sub,
    FunLike.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  change (v.re • (1 : ℍ) + ⟪I, v⟫ • I) * biquatEval (stemDeriv F z) I +
    (z.im⁻¹ • (v - (v.re • (1 : ℍ) + ⟪I, v⟫ • I))) * (F z).imagPart = _
  rw [← Quaternion.coe_mul_eq_smul, mul_one]

/-- Decomposition action of `sliceFDerivNonrealCLM` on $v = \iota_I(c) + \mathrm{Im}(z)\,h$ with
$h \in A_I$. -/
theorem sliceFDerivNonrealCLM_apply_decomp (F : ℂ → ℍ[ℂ]) {z : ℂ} (hz : z.im ≠ 0)
    {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) (c : ℂ) {h : ℍ}
    (hh : h ∈ antiCommSubspace I) :
    sliceFDerivNonrealCLM F z I (Quaternion.sliceEmbed I c + z.im • h) =
      Quaternion.sliceEmbed I c * biquatEval (stemDeriv F z) I + h * (F z).imagPart := by
  obtain ⟨hhre, hhi⟩ := (mem_antiCommSubspace_iff_re_and_inner hI h).mp hh
  have hv_re : (Quaternion.sliceEmbed I c + z.im • h).re = c.re := by
    rw [Quaternion.re_add, Quaternion.re_sliceEmbed hI, Quaternion.re_smul, hhre, smul_zero,
      add_zero]
  have hv_in : ⟪I, Quaternion.sliceEmbed I c + z.im • h⟫ = c.im := by
    rw [inner_add_right, inner_smul_right, hhi, mul_zero, add_zero, Quaternion.sliceEmbed_def,
      inner_add_right, Quaternion.inner_coe_right_of_re_eq_zero hI.1, zero_add, inner_smul_right,
      real_inner_self_eq_norm_sq, hI.2, one_pow, mul_one]
  rw [sliceFDerivNonrealCLM_apply, hv_re, hv_in, ← Quaternion.sliceEmbed_def,
    add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hz, one_smul]

private lemma hasFDerivAt_induceSlice_posIm {U₀ : Set ℂ} (hopen : IsOpen U₀)
    {F : ℂ → ℍ[ℂ]} (hhol : IsHolomorphicStem U₀ F)
    {z : ℂ} (hz : z ∈ U₀) (hzim : 0 < z.im) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    HasFDerivAt (induceSlice F) (sliceFDerivNonrealCLM F z I) (sliceEvalC z I) := by
  set q : ℍ := sliceEvalC z I
  have hqim : q.im = z.im • I := Quaternion.im_sliceEmbed hI z
  have hqim_ne : q.im ≠ 0 := by
    rw [hqim]
    exact smul_ne_zero hzim.ne' (Quaternion.ne_zero_of_mem_imaginaryUnitSphere hI)
  have hnqim : ‖q.im‖ = z.im := by
    rw [hqim, norm_smul, hI.2, mul_one, Real.norm_eq_abs, abs_of_pos hzim]
  have huq : ‖q.im‖⁻¹ • q.im = I := by
    rw [hnqim, hqim, smul_smul, inv_mul_cancel₀ hzim.ne', one_smul]
  have hzq : (⟨q.re, ‖q.im‖⟩ : ℂ) = z :=
    Complex.ext (Quaternion.re_sliceEmbed hI z) hnqim
  have him_eq : (fun p : ℍ ↦ p.im) = ⇑imQuatCLM := funext fun p ↦ (imQuatCLM_apply p).symm
  -- Derivative of `q ↦ ‖q.im‖` at `q`
  have hnorm_fd : HasFDerivAt (fun p : ℍ ↦ ‖p.im‖) (innerSL ℝ I) q := by
    have h1 : HasFDerivAt (fun p : ℍ ↦ ‖imQuatCLM p‖)
        ((‖imQuatCLM q‖⁻¹ • innerSL ℝ (imQuatCLM q)).comp imQuatCLM) q :=
      (TauCeti.hasFDerivAt_norm_of_ne (by rwa [imQuatCLM_apply])).comp q imQuatCLM.hasFDerivAt
    have h2 : (‖imQuatCLM q‖⁻¹ • innerSL ℝ (imQuatCLM q)).comp imQuatCLM = innerSL ℝ I := by
      ext1 v
      rw [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
        imQuatCLM_apply, imQuatCLM_apply, hnqim, hqim, inner_smul_left, RCLike.conj_to_real,
        smul_eq_mul, innerSL_apply_apply]
      have hIv : ⟪I, v.im⟫ = ⟪I, v⟫ := by
        conv_rhs => rw [← Quaternion.re_add_im v]
        rw [inner_add_right, Quaternion.inner_coe_right_of_re_eq_zero hI.1, zero_add]
      rw [hIv, ← mul_assoc, inv_mul_cancel₀ hzim.ne', one_mul]
    rw [h2] at h1
    simpa only [imQuatCLM_apply] using h1
  -- Derivative of `ζ : ℍ → ℂ := p ↦ ⟨p.re, ‖p.im‖⟩` at `q`
  let dζ : ℍ →L[ℝ] ℂ :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℂ)).comp reQuatCLM +
      (innerSL ℝ I).smulRight Complex.I
  have hζ_fd : HasFDerivAt (fun p : ℍ ↦ (⟨p.re, ‖p.im‖⟩ : ℂ)) dζ q := by
    have heq : (fun p : ℍ ↦ (⟨p.re, ‖p.im‖⟩ : ℂ)) =
        fun p : ℍ ↦ reQuatCLM p • (1 : ℂ) + ‖p.im‖ • Complex.I := by
      funext p; apply Complex.ext <;> simp [reQuatCLM]
    rw [heq]
    exact (reQuatCLM.hasFDerivAt.smul_const (1 : ℂ)).add (hnorm_fd.smul_const Complex.I)
  -- Derivative of `u : ℍ → ℍ := p ↦ ‖p.im‖⁻¹ • p.im` at `q`
  let du : ℍ →L[ℝ] ℍ :=
    z.im⁻¹ • (imQuatCLM - (innerSL ℝ I).smulRight I)
  have hu_fd : HasFDerivAt (fun p : ℍ ↦ ‖p.im‖⁻¹ • p.im) du q := by
    have hinv_fd : HasFDerivAt (fun p : ℍ ↦ ‖p.im‖⁻¹) (-(z.im ^ 2)⁻¹ • innerSL ℝ I) q := by
      have hinv1 := (hasDerivAt_inv (x := ‖q.im‖) (by rw [hnqim]; exact hzim.ne')).hasFDerivAt
      have hcomp := hinv1.comp q hnorm_fd
      have hder_eq :
          (ContinuousLinearMap.toSpanSingleton ℝ (-(‖q.im‖ ^ 2)⁻¹)).comp (innerSL ℝ I) =
            -(z.im ^ 2)⁻¹ • innerSL ℝ I := by
        ext1 v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, hnqim, smul_eq_mul]
        ring
      rwa [hder_eq] at hcomp
    have him_fd : HasFDerivAt (fun p : ℍ ↦ p.im) imQuatCLM q := by
      rw [him_eq]; exact imQuatCLM.hasFDerivAt
    have hsmul := hinv_fd.smul him_fd
    have hdu_eq :
        ‖q.im‖⁻¹ • imQuatCLM + (-(z.im ^ 2)⁻¹ • innerSL ℝ I).smulRight q.im = du := by
      ext1 v
      simp only [du, FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_add, Pi.smul_apply,
        Pi.sub_apply, Pi.add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        imQuatCLM_apply]
      rw [hnqim, hqim, smul_sub, sub_eq_add_neg]
      congr 1
      rw [smul_smul, smul_smul, ← neg_smul]
      congr 1
      simp only [smul_eq_mul]
      field_simp [hzim.ne']
    rwa [hdu_eq] at hsmul
  -- Derivative of `F₀ ∘ ζ` and `F₁ ∘ ζ`
  have hFdiff : DifferentiableAt ℂ (fun w ↦ phiLinearEquiv (F w)) z :=
    hhol.differentiableAt (hopen.mem_nhds hz)
  set dF : ℂ →L[ℝ] (Fin 4 → ℂ) :=
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun w ↦ phiLinearEquiv (F w)) z)).restrictScalars
      ℝ
  have hFreal_fd : HasFDerivAt (fun w : ℂ ↦ (F w).realPart) (realPartPhiCLM.comp dF) z := by
    simpa only [Function.comp_def, realPartPhiCLM, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, phiLinearEquiv.symm_apply_apply] using
      realPartPhiCLM.hasFDerivAt.comp z (hFdiff.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have hFimag_fd : HasFDerivAt (fun w : ℂ ↦ (F w).imagPart) (imagPartPhiCLM.comp dF) z := by
    simpa only [Function.comp_def, imagPartPhiCLM, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, phiLinearEquiv.symm_apply_apply] using
      imagPartPhiCLM.hasFDerivAt.comp z (hFdiff.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have h0_fd := (hzq ▸ hFreal_fd).comp q hζ_fd
  have h1_fd := (hzq ▸ hFimag_fd).comp q hζ_fd
  have hmul_fd :=
    ((ContinuousLinearMap.mul ℝ ℍ).isBoundedBilinearMap.hasFDerivAt
      (‖q.im‖⁻¹ • q.im, (F ⟨q.re, ‖q.im‖⟩).imagPart)).comp q (hu_fd.prodMk h1_fd)
  have htot := h0_fd.add hmul_fd
  have heq_fn : induceSlice F = fun p : ℍ ↦
      (F ⟨p.re, ‖p.im‖⟩).realPart + (‖p.im‖⁻¹ • p.im) * (F ⟨p.re, ‖p.im‖⟩).imagPart :=
    funext fun p ↦ induceSlice_def F p
  rw [heq_fn]
  have htot_eq :
      (realPartPhiCLM.comp dF).comp dζ +
        ((ContinuousLinearMap.mul ℝ ℍ).isBoundedBilinearMap.deriv
          (‖q.im‖⁻¹ • q.im, (F ⟨q.re, ‖q.im‖⟩).imagPart)).comp
            (du.prod ((imagPartPhiCLM.comp dF).comp dζ)) =
        sliceFDerivNonrealCLM F z I := by
    ext1 v
    simp only [sliceFDerivNonrealCLM_apply, FunLike.coe_add, Pi.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, IsBoundedBilinearMap.deriv_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.id_apply, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
      Pi.sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, imQuatCLM_apply,
      hzq, huq, du, dζ, dF]
    set w : ℂ := reQuatCLM v • (1 : ℂ) + ⟪I, v⟫ • Complex.I
    have hw_embed : Quaternion.sliceEmbed I w = (v.re : ℍ) + ⟪I, v⟫ • I := by
      rw [Quaternion.sliceEmbed_def]; simp [w, reQuatCLM]
    have hslice : realPartPhiCLM (w • deriv (fun ζ ↦ phiLinearEquiv (F ζ)) z) +
        I * imagPartPhiCLM (w • deriv (fun ζ ↦ phiLinearEquiv (F ζ)) z) =
        ((v.re : ℍ) + ⟪I, v⟫ • I) * biquatEval (stemDeriv F z) I := by
      rw [← hw_embed]
      change biquatEval (phiLinearEquiv.symm (w • deriv (fun ζ ↦ phiLinearEquiv (F ζ)) z)) I = _
      rw [map_smul, stemDeriv_def]
      exact biquatEval_smul_complex hI w _
    have hperp : v.im - ⟪I, v⟫ • I = v - ((v.re : ℍ) + ⟪I, v⟫ • I) := by
      have := Quaternion.re_add_im v
      rw [← sub_sub, show v - (v.re : ℍ) = v.im from (eq_sub_of_add_eq' this).symm]
    rw [← hslice, hperp]
    abel
  rwa [htot_eq] at htot

/-- Explicit real Fréchet derivative of $\mathcal{I}(F)$ at any non-real point $q = \pi(z, I)$
($\mathrm{Im}(z) \neq 0$, $I \in \mathbb{S}$). -/
theorem hasFDerivAt_induceSlice_nonreal {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hhol : IsHolomorphicStem U₀ F) {z : ℂ} (hz : z ∈ U₀) (hzim : z.im ≠ 0)
    {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    HasFDerivAt (induceSlice F) (sliceFDerivNonrealCLM F z I) (sliceEvalC z I) := by
  rcases lt_or_gt_of_ne hzim with hneg | hpos
  · have hpos' : 0 < (star z).im := by simp [hneg]
    have hnI : -I ∈ Quaternion.imaginaryUnitSphere :=
      Quaternion.neg_mem_imaginaryUnitSphere_iff.mpr hI
    have hfd := hasFDerivAt_induceSlice_posIm hopen hhol (hsym hz) hpos' hnI
    have hq : sliceEvalC (star z) (-I) = sliceEvalC z I := by
      simp [sliceEvalC_eq_sliceEmbed, Quaternion.sliceEmbed_neg_left]
    rw [hq] at hfd
    convert hfd using 1
    ext1 v
    rw [sliceFDerivNonrealCLM_apply, sliceFDerivNonrealCLM_apply,
      stemDeriv_star hopen hsym hF hhol hz, biquatEval_complexConj_neg, hF hz,
      Quaternion.imagPart_complexConj]
    simp only [Complex.star_def, Complex.conj_im, inner_neg_left, neg_smul, smul_neg, neg_neg,
      inv_neg, mul_neg, neg_mul]
  · exact hasFDerivAt_induceSlice_posIm hopen hhol hz hpos hI

/-- Along the slice tangent plane $\mathrm{Span}_{\mathbb{R}}\{1, I\}$, the real
differential is $I$-complex linear: $Df_q(I v) = I \cdot Df_q(v)$. -/
theorem fderiv_induceSlice_sliceTangent_mul_I {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hhol : IsHolomorphicStem U₀ F) {z : ℂ} (hz : z ∈ U₀) (hzim : z.im ≠ 0)
    {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    {v : ℍ} (hv : v ∈ Submodule.span ℝ ({(1 : ℍ), I} : Set ℍ)) :
    fderiv ℝ (induceSlice F) (sliceEvalC z I) (I * v) =
      I * fderiv ℝ (induceSlice F) (sliceEvalC z I) v := by
  have hfd := (hasFDerivAt_induceSlice_nonreal hopen hsym hF hhol hz hzim hI).fderiv
  rw [hfd]
  rw [Submodule.mem_span_pair] at hv
  obtain ⟨a, b, rfl⟩ := hv
  have hv_eq : a • (1 : ℍ) + b • I = Quaternion.sliceEmbed I ⟨a, b⟩ := by
    rw [Quaternion.sliceEmbed_def, ← Quaternion.coe_mul_eq_smul, mul_one]
  rw [hv_eq]
  have hIv_eq : I * Quaternion.sliceEmbed I ⟨a, b⟩ =
      Quaternion.sliceEmbed I (Complex.I * ⟨a, b⟩) := by
    rw [Quaternion.sliceEmbed_mul hI, Quaternion.sliceEmbed_I]
  rw [hIv_eq]
  have h1 := sliceFDerivNonrealCLM_apply_decomp F hzim hI ⟨a, b⟩ (antiCommSubspace I).zero_mem
  have h2 := sliceFDerivNonrealCLM_apply_decomp F hzim hI (Complex.I * ⟨a, b⟩)
    (antiCommSubspace I).zero_mem
  simp only [smul_zero, add_zero, zero_mul] at h1 h2
  rw [h1, h2, Quaternion.sliceEmbed_mul hI, Quaternion.sliceEmbed_I, mul_assoc]

private lemma norm_realPart_phiSymm_le (z : Fin 4 → ℂ) :
    ‖(phiLinearEquiv.symm z).realPart‖ ≤ 2 * ‖z‖ :=
  norm_part_le_two (norm_nonneg z)
    (by simpa [Quaternion.re_realPart] using
      (Complex.abs_re_le_norm (z 0)).trans (norm_le_pi_norm z 0))
    (by simpa [Quaternion.imI_realPart] using
      (Complex.abs_re_le_norm (z 1)).trans (norm_le_pi_norm z 1))
    (by simpa [Quaternion.imJ_realPart] using
      (Complex.abs_re_le_norm (z 2)).trans (norm_le_pi_norm z 2))
    (by simpa [Quaternion.imK_realPart] using
      (Complex.abs_re_le_norm (z 3)).trans (norm_le_pi_norm z 3))

private lemma hasFPowerSeriesOnBall_induceSlice_ofReal {U₀ : Set ℂ} (hopen : IsOpen U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (hhol : IsHolomorphicStem U₀ F)
    {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ U₀) :
    ∃ (P : FormalMultilinearSeries ℝ ℍ ℍ) (R : ℝ≥0), 0 < R ∧
      HasFPowerSeriesOnBall (induceSlice F) P (x₀ : ℍ) R ∧
      ∀ v : ℍ, P 1 (fun _ ↦ v) = v * (stemDeriv F (x₀ : ℂ)).realPart := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen (x₀ : ℂ) hx₀
  set R : ℝ≥0 := ⟨r / 2, by positivity⟩
  have hR_pos : 0 < R := by change (0 : ℝ) < r / 2; positivity
  have hcb_sub : closedBall (x₀ : ℂ) R ⊆ U₀ :=
    (Metric.closedBall_subset_ball (show (R : ℝ) < r by change r / 2 < r; linarith)).trans hr_sub
  set g : ℂ → (Fin 4 → ℂ) := fun z ↦ phiLinearEquiv (F z)
  have hg_diff : DifferentiableOn ℂ g (closedBall (x₀ : ℂ) R) := hhol.mono hcb_sub
  set p₁ : FormalMultilinearSeries ℂ ℂ (Fin 4 → ℂ) := cauchyPowerSeries g (x₀ : ℂ) R
  have hp₁ : HasFPowerSeriesOnBall g p₁ (x₀ : ℂ) R := hg_diff.hasFPowerSeriesOnBall hR_pos
  set b : ℕ → (Fin 4 → ℂ) := fun n ↦ p₁ n (fun _ ↦ 1)
  have hp₁_apply : ∀ (n : ℕ) (y : ℂ), p₁ n (fun _ ↦ y) = y ^ n • b n := fun n y ↦ by
    have hfun : (fun _ : Fin n ↦ y) = fun _ : Fin n ↦ y • (1 : ℂ) := by funext _; simp
    rw [hfun, ContinuousMultilinearMap.map_smul_univ]
    simp [b]
  -- Show `star (b n) = b n` using uniqueness of power series
  set p₂ : FormalMultilinearSeries ℂ ℂ (Fin 4 → ℂ) :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (star (b n))
  have hp₂_norm : ∀ n, ‖p₂ n‖ ≤ ‖p₁ n‖ := fun n ↦ by
    have h1 : ‖p₂ n‖ = ‖star (b n)‖ := ContinuousMultilinearMap.norm_mkPiRing (star (b n))
    rw [h1, norm_star]
    have h2 := (p₁ n).le_opNorm (fun _ : Fin n ↦ (1 : ℂ))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_one, one_pow,
      mul_one] at h2
    exact h2
  have hp₂_rad : (R : ℝ≥0∞) ≤ p₂.radius := by
    refine hp₁.r_le.trans ?_
    simp only [FormalMultilinearSeries.radius]
    refine iSup_mono fun ρ ↦ ?_
    refine iSup_le fun C ↦ iSup_le fun hC ↦ ?_
    refine le_iSup_of_le C <| le_iSup_of_le (fun n ↦ ?_) le_rfl
    exact (mul_le_mul_of_nonneg_right (hp₂_norm n) (pow_nonneg ρ.coe_nonneg n)).trans (hC n)
  have hstar_cont : Continuous (star : (Fin 4 → ℂ) → (Fin 4 → ℂ)) :=
    continuous_pi fun m ↦ Complex.conjCLE.continuous.comp (continuous_apply m)
  have hp₂ : HasFPowerSeriesOnBall g p₂ (x₀ : ℂ) R := by
    refine ⟨hp₂_rad, by exact_mod_cast hR_pos, fun {y} hy ↦ ?_⟩
    have hsy : star y ∈ Metric.eball (0 : ℂ) R := by
      simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using hy
    have hsum := hp₁.hasSum hsy
    have hstar_sum : HasSum (fun n ↦ star (p₁ n fun _ ↦ star y)) (star (g ((x₀ : ℂ) + star y))) :=
      hsum.map (AddMonoidHom.mk' (star : (Fin 4 → ℂ) → (Fin 4 → ℂ)) star_add) hstar_cont
    have hmem : (x₀ : ℂ) + y ∈ U₀ := by
      apply hcb_sub
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hlt : ‖y‖ < (R : ℝ) := by
        simpa [Metric.mem_eball, eDist_eq_eNorm_sub, ENNReal.coe_lt_coe] using hy
      exact hlt.le
    have hg_eq : star (g ((x₀ : ℂ) + star y)) = g ((x₀ : ℂ) + y) := by
      have harg : (x₀ : ℂ) + star y = star ((x₀ : ℂ) + y) := by simp
      rw [harg]
      dsimp only [g]
      rw [hF hmem, phiLinearEquiv_complexConj, star_star]
    rw [hg_eq] at hstar_sum
    refine hstar_sum.congr_fun fun n ↦ ?_
    rw [hp₁_apply]
    simp only [p₂, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, star_smul, star_pow, star_star]
  have hp_eq : p₁ = p₂ := hp₁.hasFPowerSeriesAt.eq_formalMultilinearSeries hp₂.hasFPowerSeriesAt
  have hb_real : ∀ n, star (b n) = b n := fun n ↦ by
    have h := congrArg (fun p : FormalMultilinearSeries ℂ ℂ (Fin 4 → ℂ) ↦ p n (fun _ ↦ 1)) hp_eq
    simpa [b, p₂] using h.symm
  set a : ℕ → ℍ := fun n ↦ (phiLinearEquiv.symm (b n)).realPart
  have hb_toComplex : ∀ n, phiLinearEquiv.symm (b n) = Quaternion.toComplex (a n) := fun n ↦ by
    have him0 : (phiLinearEquiv.symm (b n)).imagPart = 0 := by
      have hconj : Quaternion.complexConj (phiLinearEquiv.symm (b n)) =
          phiLinearEquiv.symm (b n) := by
        apply phiLinearEquiv.injective
        rw [phiLinearEquiv_complexConj, phiLinearEquiv.apply_symm_apply, hb_real n]
      have him : (phiLinearEquiv.symm (b n)).imagPart =
          -(phiLinearEquiv.symm (b n)).imagPart := by
        simpa only [Quaternion.imagPart_complexConj] using
          (congrArg Quaternion.imagPart hconj).symm
      exact (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr him :
        (2 : ℝ) • (phiLinearEquiv.symm (b n)).imagPart = 0)).resolve_left two_ne_zero
    exact Quaternion.ext_realPart_imagPart (by simp [a])
      (by rw [him0, Quaternion.imagPart_toComplex])
  have ha1 : a 1 = (stemDeriv F (x₀ : ℂ)).realPart := by
    have hd : deriv g (x₀ : ℂ) = b 1 := hp₁.hasFPowerSeriesAt.hasDerivAt.deriv
    rw [stemDeriv_def]
    exact congrArg (fun u ↦ (phiLinearEquiv.symm u).realPart) hd.symm
  -- Construct the real quaternionic power series `P n v = (∏ v) * a n`
  set P : FormalMultilinearSeries ℝ ℍ ℍ := fun n ↦
    ((ContinuousLinearMap.mul ℝ ℍ).flip (a n)).compContinuousMultilinearMap
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℍ)
  have hP_norm : ∀ n, ‖P n‖ ≤ 2 * ‖p₁ n‖ := fun n ↦ by
    have h1 : ‖P n‖ ≤ ‖(ContinuousLinearMap.mul ℝ ℍ).flip (a n)‖ *
        ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℍ‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    have h2 : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℍ‖ = 1 :=
      ContinuousMultilinearMap.norm_mkPiAlgebraFin
    have h3 : ‖(ContinuousLinearMap.mul ℝ ℍ).flip (a n)‖ ≤ ‖a n‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (a n)) fun v ↦ by
        simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
        rw [norm_mul, mul_comm]
    have h4 : ‖a n‖ ≤ 2 * ‖b n‖ := norm_realPart_phiSymm_le (b n)
    have h5 : ‖b n‖ ≤ ‖p₁ n‖ := by
      have hle := (p₁ n).le_opNorm (fun _ : Fin n ↦ (1 : ℂ))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_one, one_pow,
        mul_one] at hle
      exact hle
    nlinarith [norm_nonneg (a n), norm_nonneg (b n)]
  have hP_rad : (R : ℝ≥0∞) ≤ P.radius := by
    refine hp₁.r_le.trans ?_
    simp only [FormalMultilinearSeries.radius]
    refine iSup_mono fun ρ ↦ ?_
    refine iSup_le fun C ↦ iSup_le fun hC ↦ ?_
    refine le_iSup_of_le (2 * C) <| le_iSup_of_le (fun n ↦ ?_) le_rfl
    calc ‖P n‖ * (ρ : ℝ) ^ n
        ≤ (2 * ‖p₁ n‖) * (ρ : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (hP_norm n) (pow_nonneg ρ.coe_nonneg n)
      _ = 2 * (‖p₁ n‖ * (ρ : ℝ) ^ n) := by ring
      _ ≤ 2 * C := by linarith [hC n]
  refine ⟨P, R, hR_pos, ⟨hP_rad, by exact_mod_cast hR_pos, fun {y} hy ↦ ?_⟩, fun v ↦ ?_⟩
  · obtain ⟨I, hI, hIy⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed y
    set w : ℂ := ⟨y.re, ‖y.im‖⟩
    have hnw : ‖w‖ = ‖y‖ := by
      rw [← Quaternion.norm_sliceEmbed hI w, hIy]
    have hw_eb : w ∈ Metric.eball (0 : ℂ) R := by
      simpa [Metric.mem_eball, eDist_eq_eNorm_sub, hnw] using hy
    have hsum_w := hp₁.hasSum hw_eb
    have hsum_q := hsum_w.map (biquatEvalPhiCLM I).toLinearMap.toAddMonoidHom
      (biquatEvalPhiCLM I).continuous
    have hw_mem : (x₀ : ℂ) + w ∈ U₀ := by
      apply hcb_sub
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hlt : ‖w‖ < (R : ℝ) := by
        simpa [Metric.mem_eball, eDist_eq_eNorm_sub, ENNReal.coe_lt_coe] using hw_eb
      exact hlt.le
    have htarget : biquatEvalPhiCLM I (g ((x₀ : ℂ) + w)) = induceSlice F ((x₀ : ℍ) + y) := by
      rw [biquatEvalPhiCLM_apply]
      dsimp only [g]
      rw [phiLinearEquiv.symm_apply_apply, ← induceSlice_sliceEvalC hF hw_mem hI,
        sliceEvalC_eq_sliceEmbed, Quaternion.sliceEmbed_add, Quaternion.sliceEmbed_coe_real, hIy]
    change HasSum (fun n ↦ biquatEvalPhiCLM I (p₁ n fun _ ↦ w))
      (biquatEvalPhiCLM I (g ((x₀ : ℂ) + w))) at hsum_q
    rw [htarget] at hsum_q
    refine hsum_q.congr_fun fun n ↦ ?_
    symm
    change biquatEval (phiLinearEquiv.symm (p₁ n fun _ ↦ w)) I =
      (List.ofFn fun _ : Fin n ↦ y).prod * a n
    rw [hp₁_apply, map_smul, hb_toComplex, biquatEval_smul_complex hI, biquatEval_toComplex,
      Quaternion.sliceEmbed_pow hI, hIy]
    simp [List.ofFn_const]
  · simp [P, ha1]

/-- Real Fréchet derivative of $\mathcal{I}(F)$ at a real point $x_0 \in U_0 \cap \mathbb{R}$:
$Df_{x_0}(v) = v \cdot F'(x_0)_0$. -/
theorem hasFDerivAt_induceSlice_ofReal {U₀ : Set ℂ} (hopen : IsOpen U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (hhol : IsHolomorphicStem U₀ F)
    {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ U₀) :
    HasFDerivAt (induceSlice F)
      ((ContinuousLinearMap.mul ℝ ℍ).flip (stemDeriv F (x₀ : ℂ)).realPart) (x₀ : ℍ) := by
  obtain ⟨P, R, -, hP, hP1⟩ := hasFPowerSeriesOnBall_induceSlice_ofReal hopen hF hhol hx₀
  have hfd := hP.hasFPowerSeriesAt.hasFDerivAt
  have hder : continuousMultilinearCurryFin1 ℝ ℍ ℍ (P 1) =
      (ContinuousLinearMap.mul ℝ ℍ).flip (stemDeriv F (x₀ : ℂ)).realPart := by
    ext1 v
    have hfun : (fun _ : Fin 1 ↦ v) = Fin.snoc (0 : Fin 0 → ℍ) v := by
      funext i; fin_cases i; rfl
    rw [continuousMultilinearCurryFin1_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', ← hfun, hP1 v]
  rwa [hder] at hfd

/-- Every slice regular function $\mathcal{I}(F)$ induced by a holomorphic stem function on an open
conjugate-symmetric domain $U_0$ is $C^\infty$ on $\mathrm{axialDomain}(U_0)$. -/
theorem contDiffOn_induceSlice {U₀ : Set ℂ} (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (hhol : IsHolomorphicStem U₀ F) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (induceSlice F) (axialDomain U₀) := by
  intro q hq
  by_cases hqim : q.im = 0
  · have hq_eq : q = (q.re : ℍ) := by
      conv_lhs => rw [← Quaternion.re_add_im q, hqim, add_zero]
    have hx₀ : (q.re : ℂ) ∈ U₀ := by
      have hz := (mem_axialDomain_iff_re_norm_im hsym).mp hq
      have hceq : (⟨q.re, ‖q.im‖⟩ : ℂ) = (q.re : ℂ) := by
        apply Complex.ext <;> simp [hqim]
      rwa [hceq] at hz
    obtain ⟨P, R, -, hP, -⟩ := hasFPowerSeriesOnBall_induceSlice_ofReal hopen hF hhol hx₀
    rw [hq_eq]
    exact hP.analyticAt.contDiffAt.contDiffWithinAt
  · have hz : (⟨q.re, ‖q.im‖⟩ : ℂ) ∈ U₀ := (mem_axialDomain_iff_re_norm_im hsym).mp hq
    have him_eq : (fun p : ℍ ↦ p.im) = ⇑imQuatCLM := funext fun p ↦ (imQuatCLM_apply p).symm
    have hnorm : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℍ ↦ ‖p.im‖) q := by
      have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℍ ↦ imQuatCLM p) q :=
        imQuatCLM.contDiff.contDiffAt
      simpa only [imQuatCLM_apply] using h1.norm ℝ (by simpa [imQuatCLM_apply] using hqim)
    have hζ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℍ ↦ (⟨p.re, ‖p.im‖⟩ : ℂ)) q := by
      have heq : (fun p : ℍ ↦ (⟨p.re, ‖p.im‖⟩ : ℂ)) =
          fun p : ℍ ↦ reQuatCLM p • (1 : ℂ) + ‖p.im‖ • Complex.I := by
        funext p; apply Complex.ext <;> simp [reQuatCLM]
      rw [heq]
      exact (reQuatCLM.contDiff.contDiffAt.smul contDiffAt_const).add
        (hnorm.smul contDiffAt_const)
    have hu : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℍ ↦ ‖p.im‖⁻¹ • p.im) q := by
      have hinv := hnorm.inv (norm_ne_zero_iff.mpr hqim)
      have him : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℍ ↦ p.im) q := by
        rw [him_eq]; exact imQuatCLM.contDiff.contDiffAt
      exact hinv.smul him
    have hF_an : AnalyticAt ℂ (fun w ↦ phiLinearEquiv (F w)) ⟨q.re, ‖q.im‖⟩ :=
      (hhol.analyticOnNhd hopen) _ hz
    have hF_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w ↦ phiLinearEquiv (F w))
        ⟨q.re, ‖q.im‖⟩ :=
      hF_an.contDiffAt.restrict_scalars ℝ
    have hF0 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℂ ↦ (F w).realPart)
        ⟨q.re, ‖q.im‖⟩ := by
      simpa only [Function.comp_def, realPartPhiCLM, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, phiLinearEquiv.symm_apply_apply] using
        realPartPhiCLM.contDiff.contDiffAt.comp _ hF_cd
    have hF1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℂ ↦ (F w).imagPart)
        ⟨q.re, ‖q.im‖⟩ := by
      simpa only [Function.comp_def, imagPartPhiCLM, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, phiLinearEquiv.symm_apply_apply] using
        imagPartPhiCLM.contDiff.contDiffAt.comp _ hF_cd
    have hcd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (induceSlice F) q := by
      have heq : induceSlice F = fun p : ℍ ↦
          (F ⟨p.re, ‖p.im‖⟩).realPart + (‖p.im‖⁻¹ • p.im) * (F ⟨p.re, ‖p.im‖⟩).imagPart :=
        funext fun p ↦ induceSlice_def F p
      rw [heq]
      exact (hF0.comp q hζ).add (hu.mul (hF1.comp q hζ))
    exact hcd.contDiffWithinAt

/-- Every slice regular function $\mathcal{I}(F)$ is $C^1$ on $\mathrm{axialDomain}(U_0)$. -/
theorem contDiffOn_one_induceSlice {U₀ : Set ℂ} (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (hhol : IsHolomorphicStem U₀ F) :
    ContDiffOn ℝ 1 (induceSlice F) (axialDomain U₀) :=
  (contDiffOn_induceSlice hopen hsym hF hhol).of_le (by exact_mod_cast le_top)

end RealDifferential

/-! ### 3. Degeneracy criteria, tangency to $Z_q$, and analytic multiplicity -/

section DegeneracyCriteria

private lemma quat_re_mul_comm (a b : ℍ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]; ring

private lemma inner_neg_mul_left {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) (u v : ℍ) :
    ⟪-(I * u), v⟫ = ⟪u, I * v⟫ := by
  rw [Quaternion.inner_def, Quaternion.inner_def, neg_mul, Quaternion.re_neg, star_mul,
    Quaternion.star_eq_neg_of_mem_imaginaryUnitSphere hI, mul_neg, mul_neg, Quaternion.re_neg,
    neg_inj, mul_assoc, ← mul_assoc u]
  exact quat_re_mul_comm I (u * star v)

private lemma complex_sum_phi_mul (w d : ℍ[ℂ]) :
    (∑ h : Fin 4, phiLinearEquiv w h * phiLinearEquiv d h) =
      ⟨⟪w.realPart, d.realPart⟫ - ⟪w.imagPart, d.imagPart⟫,
       ⟪w.realPart, d.imagPart⟫ + ⟪w.imagPart, d.realPart⟫⟩ := by
  apply Complex.ext
  · simp [Fin.sum_univ_four, Quaternion.inner_eq_re_mul_add, Quaternion.realPart_def,
      Quaternion.imagPart_def]
    ring
  · simp [Fin.sum_univ_four, Quaternion.inner_eq_re_mul_add, Quaternion.realPart_def,
      Quaternion.imagPart_def]
    ring

private lemma hasDerivAt_phiZq_comp {U₀ : Set ℂ} (hopen : IsOpen U₀) {F : ℂ → ℍ[ℂ]}
    (hhol : IsHolomorphicStem U₀ F) {z : ℂ} (hz : z ∈ U₀) (p : ℍ) :
    HasDerivAt (fun ζ ↦ phiZq p (F ζ))
      (2 * ∑ h : Fin 4, (phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p) h) *
        phiLinearEquiv (stemDeriv F z) h) z := by
  have hdiff : DifferentiableAt ℂ (fun ζ ↦ phiLinearEquiv (F ζ)) z :=
    hhol.differentiableAt (hopen.mem_nhds hz)
  have hd_coord (h : Fin 4) :
      HasDerivAt (fun ζ ↦ phiLinearEquiv (F ζ) h) (phiLinearEquiv (stemDeriv F z) h) z := by
    have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) h).hasFDerivAt
      (x := phiLinearEquiv (F z))).comp_hasDerivAt z hdiff.hasDerivAt
    rw [phiLinearEquiv_stemDeriv]
    exact h1
  have hterm (h : Fin 4) :
      HasDerivAt (fun ζ ↦ (phiLinearEquiv (F ζ) h -
          phiLinearEquiv (Quaternion.toComplex p) h) ^ 2)
        (2 * (phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p) h) *
          phiLinearEquiv (stemDeriv F z) h) z := by
    have hsq := ((hd_coord h).sub_const (phiLinearEquiv (Quaternion.toComplex p) h)).fun_pow 2
    simpa [pow_one, mul_assoc] using hsq
  have hsum_d := HasDerivAt.fun_sum fun h (_ : h ∈ Finset.univ) ↦ hterm h
  have hfac : (∑ h : Fin 4, 2 * (phiLinearEquiv (F z) h -
        phiLinearEquiv (Quaternion.toComplex p) h) * phiLinearEquiv (stemDeriv F z) h) =
      2 * ∑ h : Fin 4, (phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p) h) *
        phiLinearEquiv (stemDeriv F z) h := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    ring
  rw [← hfac]
  simpa only [phiZq_apply] using hsum_d

/-- Explicit formula for the complex derivative of $\Phi_{f(q)} \circ F$ at $z$ where
$q = \pi(z, I)$. -/
theorem deriv_phiZq_comp_eq {U₀ : Set ℂ} (hopen : IsOpen U₀) {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) (hhol : IsHolomorphicStem U₀ F)
    {z : ℂ} (hz : z ∈ U₀) {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    deriv (fun ζ ↦ phiZq (induceSlice F (sliceEvalC z I)) (F ζ)) z =
      2 * (⟨⟪(F z).imagPart, I * biquatEval (stemDeriv F z) I⟫,
            ⟪(F z).imagPart, biquatEval (stemDeriv F z) I⟫⟩ : ℂ) := by
  set p := induceSlice F (sliceEvalC z I)
  rw [(hasDerivAt_phiZq_comp hopen hhol hz p).deriv]
  have hsub_phi : (∑ h : Fin 4, (phiLinearEquiv (F z) h -
        phiLinearEquiv (Quaternion.toComplex p) h) * phiLinearEquiv (stemDeriv F z) h) =
      ∑ h : Fin 4, phiLinearEquiv (F z - Quaternion.toComplex p) h *
        phiLinearEquiv (stemDeriv F z) h := by
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [map_sub, Pi.sub_apply]
  rw [hsub_phi, complex_sum_phi_mul]
  congr 1
  have hwp : (F z - Quaternion.toComplex p).realPart = -(I * (F z).imagPart) := by
    rw [map_sub, Quaternion.realPart_toComplex]
    have hp_eq : p = (F z).realPart + I * (F z).imagPart := by
      change induceSlice F (sliceEvalC z I) = _
      rw [induceSlice_sliceEvalC hF hz hI, biquatEval_def]
    rw [hp_eq]
    abel
  have hwi : (F z - Quaternion.toComplex p).imagPart = (F z).imagPart := by
    rw [map_sub, Quaternion.imagPart_toComplex, sub_zero]
  rw [hwp, hwi, inner_neg_mul_left hI, inner_neg_mul_left hI]
  have hII := Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
  set D := stemDeriv F z
  apply Complex.ext
  · change ⟪(F z).imagPart, I * D.realPart⟫ - ⟪(F z).imagPart, D.imagPart⟫ =
      ⟪(F z).imagPart, I * biquatEval D I⟫
    rw [biquatEval_def, mul_add, ← mul_assoc, hII, neg_one_mul, ← sub_eq_add_neg, inner_sub_right]
  · change ⟪(F z).imagPart, I * D.imagPart⟫ + ⟪(F z).imagPart, D.realPart⟫ =
      ⟪(F z).imagPart, biquatEval D I⟫
    rw [biquatEval_def, inner_add_right, add_comm]

private lemma star_smul_quat (r : ℝ) (q : ℍ) : star (r • q) = r • star q := by
  ext <;> simp

/-- Helper equivalence characterizing `A * B⁻¹ ∈ A_I` via inner products with `B`. -/
private lemma mul_inv_mem_antiCommSubspace_iff {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    (A : ℍ) {B : ℍ} (hB : B ≠ 0) :
    A * B⁻¹ ∈ antiCommSubspace I ↔ ⟪B, I * A⟫ = 0 ∧ ⟪B, A⟫ = 0 := by
  rw [mem_antiCommSubspace_iff_re_and_inner hI]
  have hns_ne : B.normSq ≠ 0 := fun h ↦ hB (Quaternion.normSq_eq_zero.mp h)
  have hre : (A * B⁻¹).re = (B.normSq)⁻¹ * ⟪B, A⟫ := by
    rw [Quaternion.inv_def, mul_smul_comm, Quaternion.re_smul, ← Quaternion.inner_def,
      real_inner_comm, smul_eq_mul]
  have hin : ⟪I, A * B⁻¹⟫ = -(B.normSq)⁻¹ * ⟪B, I * A⟫ := by
    rw [Quaternion.inner_def, star_mul, Quaternion.inv_def, star_smul_quat, star_star,
      smul_mul_assoc, mul_smul_comm, Quaternion.re_smul, smul_eq_mul]
    have hrot : (I * (B * star A)).re = -⟪B, I * A⟫ := by
      rw [Quaternion.inner_def, star_mul, Quaternion.star_eq_neg_of_mem_imaginaryUnitSphere hI,
        mul_neg, mul_neg, Quaternion.re_neg, neg_neg, ← mul_assoc B]
      exact (quat_re_mul_comm (B * star A) I).symm
    rw [hrot]; ring
  rw [hre, hin]
  have hinv_ne : (B.normSq)⁻¹ ≠ 0 := inv_ne_zero hns_ne
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr hinv_ne),
      (mul_eq_zero.mp h1).resolve_left hinv_ne⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h2, mul_zero], by rw [h1, mul_zero]⟩

/-- Core kernel equivalence for `sliceFDerivNonrealCLM` at non-real points. -/
private lemma not_isInvertible_sliceFDerivNonrealCLM_iff {F : ℂ → ℍ[ℂ]} {z : ℂ} (hz : z.im ≠ 0)
    {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    ¬ (sliceFDerivNonrealCLM F z I).IsInvertible ↔
      (F z).imagPart = 0 ∨
        ((F z).imagPart ≠ 0 ∧
          biquatEval (stemDeriv F z) I * ((F z).imagPart)⁻¹ ∈ antiCommSubspace I) := by
  rw [isInvertible_iff_ker_eq_bot, ← ne_eq, Submodule.ne_bot_iff]
  set A := biquatEval (stemDeriv F z) I
  set B := (F z).imagPart
  constructor
  · rintro ⟨v, hv_ker, hv_ne⟩
    have hv_zero : sliceFDerivNonrealCLM F z I v = 0 := hv_ker
    by_cases hB : B = 0
    · exact Or.inl hB
    · refine Or.inr ⟨hB, ?_⟩
      set c : ℂ := ⟨v.re, ⟪I, v⟫⟩
      set h : ℍ := z.im⁻¹ • (v - Quaternion.sliceEmbed I c)
      have hh : h ∈ antiCommSubspace I := by
        rw [mem_antiCommSubspace_iff_re_and_inner hI]
        refine ⟨?_, ?_⟩
        · simp [h, Quaternion.re_sliceEmbed hI, c]
        · rw [inner_smul_right, inner_sub_right, Quaternion.sliceEmbed_def, inner_add_right,
            Quaternion.inner_coe_right_of_re_eq_zero hI.1, zero_add, inner_smul_right,
            real_inner_self_eq_norm_sq, hI.2, one_pow, mul_one]
          simp [c]
      have hv_split : v = Quaternion.sliceEmbed I c + z.im • h := by
        simp [h, smul_smul, mul_inv_cancel₀ hz]
      rw [hv_split, sliceFDerivNonrealCLM_apply_decomp F hz hI c hh] at hv_zero
      have hc_ne : c ≠ 0 := by
        intro hc0
        rw [hc0, Quaternion.sliceEmbed_zero, zero_mul, zero_add] at hv_zero
        have hh0 : h = 0 := (mul_eq_zero.mp hv_zero).resolve_right hB
        apply hv_ne
        rw [hv_split, hc0, Quaternion.sliceEmbed_zero, hh0, smul_zero, add_zero]
      have hmul : Quaternion.sliceEmbed I c * (A * B⁻¹) = -h := by
        have h1 : Quaternion.sliceEmbed I c * A = -h * B := by
          rw [neg_mul]
          exact eq_neg_of_add_eq_zero_left hv_zero
        calc Quaternion.sliceEmbed I c * (A * B⁻¹)
            = (Quaternion.sliceEmbed I c * A) * B⁻¹ := (mul_assoc _ _ _).symm
          _ = (-h * B) * B⁻¹ := by rw [h1]
          _ = -h := by rw [mul_assoc, mul_inv_cancel₀ hB, mul_one]
      have hmem : Quaternion.sliceEmbed I c⁻¹ * (Quaternion.sliceEmbed I c * (A * B⁻¹)) ∈
          antiCommSubspace I := by
        rw [hmul]
        exact sliceEmbed_mul_mem_antiCommSubspace c⁻¹ ((antiCommSubspace I).neg_mem hh)
      rw [← mul_assoc, ← Quaternion.sliceEmbed_mul hI, inv_mul_cancel₀ hc_ne,
        Quaternion.sliceEmbed_one, one_mul] at hmem
      exact hmem
  · rintro (hB | ⟨hB, hmem⟩)
    · obtain ⟨J, hJ, hIJ⟩ := Quaternion.exists_mem_imaginaryUnitSphere_orthogonal I
      have hJ_mem : J ∈ antiCommSubspace I :=
        (mem_antiCommSubspace_iff_re_and_inner hI J).mpr ⟨hJ.1, hIJ⟩
      refine ⟨z.im • J, ?_, smul_ne_zero hz (Quaternion.ne_zero_of_mem_imaginaryUnitSphere hJ)⟩
      change sliceFDerivNonrealCLM F z I (z.im • J) = 0
      have h0 := sliceFDerivNonrealCLM_apply_decomp F hz hI 0 hJ_mem
      rw [Quaternion.sliceEmbed_zero, zero_add, zero_mul, zero_add] at h0
      rw [h0]; change J * B = 0; rw [hB, mul_zero]
    · set h : ℍ := -(A * B⁻¹)
      have hh : h ∈ antiCommSubspace I := (antiCommSubspace I).neg_mem hmem
      refine ⟨Quaternion.sliceEmbed I 1 + z.im • h, ?_, ?_⟩
      · change sliceFDerivNonrealCLM F z I (Quaternion.sliceEmbed I 1 + z.im • h) = 0
        rw [sliceFDerivNonrealCLM_apply_decomp F hz hI 1 hh, Quaternion.sliceEmbed_one, one_mul]
        change A + h * B = 0
        rw [show h * B = -A by simp only [h, neg_mul, mul_assoc, inv_mul_cancel₀ hB, mul_one]]
        exact add_neg_cancel A
      · intro hzero
        have hre := congrArg QuaternionAlgebra.re hzero
        have hhre : h.re = 0 := ((mem_antiCommSubspace_iff_re_and_inner hI h).mp hh).1
        simp [hhre] at hre

/-- At a non-real point $q = \pi(z, I)$ ($\mathrm{Im}(z) \neq 0$), the real differential $Df_q$
is singular iff $F_1(z) = 0$, or $F'(z) = 0$, or $F_1(z) \neq 0$ and
$\pi(F'(z), I)\,F_1(z)^{-1} \in A_I$. -/
theorem not_isInvertible_fderiv_induceSlice_iff {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hhol : IsHolomorphicStem U₀ F) {z : ℂ} (hz : z ∈ U₀) (hzim : z.im ≠ 0)
    {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    ¬ (fderiv ℝ (induceSlice F) (sliceEvalC z I)).IsInvertible ↔
      (F z).imagPart = 0 ∨ stemDeriv F z = 0 ∨
        ((F z).imagPart ≠ 0 ∧
          biquatEval (stemDeriv F z) I * ((F z).imagPart)⁻¹ ∈ antiCommSubspace I) := by
  rw [(hasFDerivAt_induceSlice_nonreal hopen hsym hF hhol hz hzim hI).fderiv,
    not_isInvertible_sliceFDerivNonrealCLM_iff hzim hI]
  constructor
  · rintro (h | h); exacts [Or.inl h, Or.inr (Or.inr h)]
  · rintro (h | h | h)
    · exact Or.inl h
    · by_cases hB : (F z).imagPart = 0
      · exact Or.inl hB
      · exact Or.inr ⟨hB, by simp [h]⟩
    · exact Or.inr h

/-- Sharpened non-real degeneracy criterion with the slice derivative $\pi(F'(z), I) = 0$ in the
second disjunct. -/
theorem not_isInvertible_fderiv_induceSlice_iff_sliceDeriv {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hhol : IsHolomorphicStem U₀ F) {z : ℂ} (hz : z ∈ U₀) (hzim : z.im ≠ 0)
    {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    ¬ (fderiv ℝ (induceSlice F) (sliceEvalC z I)).IsInvertible ↔
      (F z).imagPart = 0 ∨ biquatEval (stemDeriv F z) I = 0 ∨
        ((F z).imagPart ≠ 0 ∧
          biquatEval (stemDeriv F z) I * ((F z).imagPart)⁻¹ ∈ antiCommSubspace I) := by
  rw [(hasFDerivAt_induceSlice_nonreal hopen hsym hF hhol hz hzim hI).fderiv,
    not_isInvertible_sliceFDerivNonrealCLM_iff hzim hI]
  constructor
  · rintro (h | h); exacts [Or.inl h, Or.inr (Or.inr h)]
  · rintro (h | h | h)
    · exact Or.inl h
    · by_cases hB : (F z).imagPart = 0
      · exact Or.inl hB
      · exact Or.inr ⟨hB, by simp [h]⟩
    · exact Or.inr h

/-- Real-axis degeneracy criterion: at a real point $x \in U_0 \cap \mathbb{R}$, $Df_x$ is singular
iff $(F'(x))_0 = 0$. -/
theorem not_isInvertible_fderiv_induceSlice_ofReal_iff {U₀ : Set ℂ} (hopen : IsOpen U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (hhol : IsHolomorphicStem U₀ F)
    {x : ℝ} (hx : (x : ℂ) ∈ U₀) :
    ¬ (fderiv ℝ (induceSlice F) (x : ℍ)).IsInvertible ↔ (stemDeriv F (x : ℂ)).realPart = 0 := by
  rw [(hasFDerivAt_induceSlice_ofReal hopen hF hhol hx).fderiv, isInvertible_iff_ker_eq_bot,
    ← ne_eq, Submodule.ne_bot_iff]
  set a := (stemDeriv F (x : ℂ)).realPart
  constructor
  · rintro ⟨v, hv_ker, hv_ne⟩
    have hmul : v * a = 0 := hv_ker
    exact (mul_eq_zero.mp hmul).resolve_left hv_ne
  · intro ha
    refine ⟨1, ?_, one_ne_zero⟩
    change (1 : ℍ) * a = 0
    simp [ha]

/-- Equivalent real-axis degeneracy criterion in terms of `stemDeriv F x = 0`. -/
theorem not_isInvertible_fderiv_induceSlice_ofReal_iff_stemDeriv {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hhol : IsHolomorphicStem U₀ F) {x : ℝ} (hx : (x : ℂ) ∈ U₀) :
    ¬ (fderiv ℝ (induceSlice F) (x : ℍ)).IsInvertible ↔ stemDeriv F (x : ℂ) = 0 := by
  rw [not_isInvertible_fderiv_induceSlice_ofReal_iff hopen hF hhol hx]
  constructor
  · intro hre
    exact Quaternion.ext_realPart_imagPart (by simpa using hre)
      (by simpa using imagPart_stemDeriv_ofReal hopen hsym hF hhol hx)
  · intro h; simp [h]

/-- For $q = \pi(z, I)$ with $\mathrm{Im}(z) \neq 0$, the real differential $Df_q$ is singular iff
$(\Phi_{f(q)} \circ F)'(z) = 0$. -/
theorem not_isInvertible_fderiv_iff_deriv_phiZq_eq_zero {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hhol : IsHolomorphicStem U₀ F) {z : ℂ} (hz : z ∈ U₀) (hzim : z.im ≠ 0)
    {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    ¬ (fderiv ℝ (induceSlice F) (sliceEvalC z I)).IsInvertible ↔
      deriv (fun ζ ↦ phiZq (induceSlice F (sliceEvalC z I)) (F ζ)) z = 0 := by
  rw [(hasFDerivAt_induceSlice_nonreal hopen hsym hF hhol hz hzim hI).fderiv,
    not_isInvertible_sliceFDerivNonrealCLM_iff hzim hI,
    deriv_phiZq_comp_eq hopen hF hhol hz hI, mul_eq_zero, or_iff_right two_ne_zero,
    Complex.ext_iff]
  simp only [Complex.zero_re, Complex.zero_im]
  by_cases hB : (F z).imagPart = 0
  · simp [hB]
  · simp only [hB, false_or, ne_eq, not_false_eq_true, true_and]
    exact mul_inv_mem_antiCommSubspace_iff hI _ hB

/-- At a non-real point $q = \pi(z, I)$ with $F_1(z) \neq 0$ where $Df_q$ is singular, $F(z)$ is
a smooth (non-vertex) point of $Z_{f(q)}$, $(\Phi_{f(q)} \circ F)'(z) = 0$, and the image of
$DF_z$ lies in the hyperplane $T_{F(z)} Z_{f(q)}$. -/
theorem tangent_coneZq_of_not_isInvertible_fderiv {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hhol : IsHolomorphicStem U₀ F) {z : ℂ} (hz : z ∈ U₀) (hzim : z.im ≠ 0)
    {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    (hF1 : (F z).imagPart ≠ 0)
    (hsing : ¬ (fderiv ℝ (induceSlice F) (sliceEvalC z I)).IsInvertible) :
    F z ∈ coneZq (induceSlice F (sliceEvalC z I)) ∧
      F z ≠ Quaternion.toComplex (induceSlice F (sliceEvalC z I)) ∧
      tangentSpaceZq (induceSlice F (sliceEvalC z I)) (F z) ≠ ⊤ ∧
      deriv (fun ζ ↦ phiZq (induceSlice F (sliceEvalC z I)) (F ζ)) z = 0 ∧
      ∀ v : ℂ, fderiv ℂ (fun ζ ↦ phiLinearEquiv (F ζ)) z v ∈
        tangentSpaceZq (induceSlice F (sliceEvalC z I)) (F z) := by
  set p := induceSlice F (sliceEvalC z I)
  have hmem_cone : F z ∈ coneZq p := ⟨I, hI, (induceSlice_sliceEvalC hF hz hI).symm⟩
  have hne_vtx : F z ≠ Quaternion.toComplex p := fun heq ↦
    hF1 (by rw [heq, Quaternion.imagPart_toComplex])
  have hne_top : tangentSpaceZq p (F z) ≠ ⊤ := by
    intro htop
    have hdiff_ne : phiLinearEquiv (F z - Quaternion.toComplex p) ≠ 0 := by
      intro h0
      exact hne_vtx (sub_eq_zero.mp (phiLinearEquiv.injective (by simpa using h0)))
    obtain ⟨h, hh⟩ : ∃ h : Fin 4, phiLinearEquiv (F z - Quaternion.toComplex p) h ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hdiff_ne (funext hall)
    have hmem : Pi.single (M := fun _ : Fin 4 ↦ ℂ) h (1 : ℂ) ∈ tangentSpaceZq p (F z) := by
      rw [htop]; trivial
    rw [mem_tangentSpaceZq_iff] at hmem
    have hsum : (∑ m : Fin 4, (phiLinearEquiv (F z) m -
        phiLinearEquiv (Quaternion.toComplex p) m) *
          Pi.single (M := fun _ : Fin 4 ↦ ℂ) h (1 : ℂ) m) =
        phiLinearEquiv (F z - Quaternion.toComplex p) h := by
      rw [Finset.sum_eq_single h]
      · simp [map_sub]
      · intro m _ hm; simp [Pi.single_eq_of_ne hm]
      · intro hm; exact absurd (Finset.mem_univ h) hm
    exact hh (hsum.symm.trans hmem)
  have hd0 := (not_isInvertible_fderiv_iff_deriv_phiZq_eq_zero hopen hsym hF hhol hz hzim hI).mp
    hsing
  refine ⟨hmem_cone, hne_vtx, hne_top, hd0, fun v ↦ ?_⟩
  have hdiff : DifferentiableAt ℂ (fun ζ ↦ phiLinearEquiv (F ζ)) z :=
    hhol.differentiableAt (hopen.mem_nhds hz)
  have hfderiv : fderiv ℂ (fun ζ ↦ phiLinearEquiv (F ζ)) z v =
      v • phiLinearEquiv (stemDeriv F z) := by
    rw [hdiff.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
      phiLinearEquiv_stemDeriv]
  rw [hfderiv, mem_tangentSpaceZq_iff]
  have hsum_zero : ∑ h : Fin 4,
      (phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p) h) *
        phiLinearEquiv (stemDeriv F z) h = 0 := by
    have h2 : 2 * ∑ h : Fin 4,
        (phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p) h) *
          phiLinearEquiv (stemDeriv F z) h = 0 :=
      (hasDerivAt_phiZq_comp hopen hhol hz p).deriv.symm.trans hd0
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hpull : (∑ h : Fin 4, (phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p) h) *
      (v • phiLinearEquiv (stemDeriv F z)) h) =
      v * ∑ h : Fin 4, (phiLinearEquiv (F z) h - phiLinearEquiv (Quaternion.toComplex p) h) *
        phiLinearEquiv (stemDeriv F z) h := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hpull, hsum_zero, mul_zero]

/-- For a holomorphic stem function $F$ on open $U_0$, $\Phi_q \circ F$ is complex analytic on
$U_0$. -/
theorem analyticOnNhd_phiZq_comp {U₀ : Set ℂ} (hopen : IsOpen U₀) {F : ℂ → ℍ[ℂ]}
    (hhol : IsHolomorphicStem U₀ F) (q : ℍ) :
    AnalyticOnNhd ℂ (fun ζ ↦ phiZq q (F ζ)) U₀ := by
  have hdiff : DifferentiableOn ℂ (fun ζ ↦ phiZq q (F ζ)) U₀ := by
    have hcoords : ∀ h : Fin 4, DifferentiableOn ℂ (fun ζ ↦ phiLinearEquiv (F ζ) h) U₀ :=
      differentiableOn_pi.mp hhol
    simpa only [phiZq_apply] using DifferentiableOn.fun_sum fun h _ ↦
      ((hcoords h).fun_sub (differentiableOn_const _)).fun_pow 2
  exact hdiff.analyticOnNhd hopen

/-- For $q = \pi(z, I)$ with $\mathrm{Im}(z) \neq 0$, $Df_q$ is singular iff $z$ is a zero of
multiplicity $> 1$ of $\Phi_{f(q)} \circ F$. -/
theorem not_isInvertible_fderiv_iff_analyticOrder_gt_one {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hhol : IsHolomorphicStem U₀ F) {z : ℂ} (hz : z ∈ U₀) (hzim : z.im ≠ 0)
    {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    ¬ (fderiv ℝ (induceSlice F) (sliceEvalC z I)).IsInvertible ↔
      (1 : ℕ∞) < analyticOrderAt (fun ζ ↦ phiZq (induceSlice F (sliceEvalC z I)) (F ζ)) z := by
  rw [not_isInvertible_fderiv_iff_deriv_phiZq_eq_zero hopen hsym hF hhol hz hzim hI]
  set g : ℂ → ℂ := fun ζ ↦ phiZq (induceSlice F (sliceEvalC z I)) (F ζ)
  have hg_an : AnalyticAt ℂ g z := analyticOnNhd_phiZq_comp hopen hhol _ z hz
  have hgz : g z = 0 := (mem_coneZq_iff_phiZq_eq_zero _ _).mp
    ⟨I, hI, (induceSlice_sliceEvalC hF hz hI).symm⟩
  have hsub : (fun ζ ↦ g ζ - g z) = g := by funext ζ; simp [hgz]
  have hord_ne0 : analyticOrderAt g z ≠ 0 := by
    rw [ne_eq, hg_an.analyticOrderAt_eq_zero, not_not]; exact hgz
  have hord_eq1 : analyticOrderAt g z = 1 ↔ deriv g z ≠ 0 := by
    simpa only [hsub] using hg_an.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero
  constructor
  · intro hd0
    have hne1 : analyticOrderAt g z ≠ 1 := fun h1 ↦ hord_eq1.mp h1 hd0
    rcases eq_or_ne (analyticOrderAt g z) ⊤ with htop | hntop
    · rw [htop]; exact ENat.natCast_lt_top 1
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hntop
      rw [← hn] at hord_ne0 hne1 ⊢
      have hn0 : n ≠ 0 := by exact_mod_cast hord_ne0
      have hn1 : n ≠ 1 := by exact_mod_cast hne1
      exact_mod_cast (by omega : 1 < n)
  · intro hgt
    by_contra hdne
    exact hgt.ne' (hord_eq1.mpr hdne)

end DegeneracyCriteria

end Papers.arxiv_2109_06920
