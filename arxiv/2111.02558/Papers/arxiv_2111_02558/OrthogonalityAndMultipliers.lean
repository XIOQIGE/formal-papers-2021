/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng, Christopher Felder, "On the
   geometry of the multiplier space of $\ell_A^p$", arXiv:2111.02558v1,
   https://arxiv.org/abs/2111.02558v1, DOI: https://doi.org/10.1515/conop-2022-0126. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Papers.arxiv_2111_02558.Defs

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.InnerProductSpace.Clarkson

/-!
# Orthogonality in $\ell^p_A$ and Basic Multiplier Properties (`arXiv:2111.02558`)

This module formalizes the foundational analytic and geometric results on $\ell^p_A$ and its
multiplier algebra $\mathscr{M}_p$ from Cheng--Felder, *On the geometry of the multiplier space
of $\ell_A^p$*:

* **Strict exponent norm decay**: `elemresellp_le` and `elemresellp` characterizing
  $\|f\|_{p_2} \le \|f\|_{p_1}$ and norm equality for $1 \le p_1 < p_2 \le \infty$.
* **Birkhoff--James orthogonality and $p$-inner functions**: algebraic and norm identities for
  `conjPow`, the conjugate-exponent map `funcConjPowHolder` ($f^{\langle p-1 \rangle} \in
  \ell^{p'}_A$), James's criterion `birkhoffOrthogonal_iff_conjPow_tsum` and
  `birkhoffOrthogonal_iff_pairing`, right-argument linearity, subspace extremality, the pairing
  characterization `isPInner_iff_pairing` of $p$-inner functions, and the functional bridge maps
  `FunctionalSeq.ofHolder` and `FunctionalSeq.ofFuncConjPow`.
* **Multiplier properties**: the bounded-holomorphic bound `MultiplierSpace.norm_apply_le`,
  `MultiplierSpace.isBoundedHolomorphicOn`, isometric duality
  `MultiplierSpace.dualIso : MultiplierSpace p ≃ₗᵢ[ℂ] MultiplierSpace q`, partial coefficient
  sum bounds `MultiplierSpace.sum_norm_coeff_le`, nonnegative-coefficient identification with
  $\ell^1_A$ (`MultiplierSpace.norm_eq_ellOne_of_nonneg_coeff`), a Rudin--Shapiro multiplier
  outside $\ell^1_A$ (`MultiplierSpace.exists_multiplier_not_mem_ellOne`), a counterexample
  (`MultiplierSpace.not_diffQuotMultiplier_bound_without_norm`) demonstrating the necessity of
  the modulus on $\varphi(w)$ in the difference-quotient norm estimate, the linear multiplier
  norm formula `MultiplierSpace.norm_add_smul_monomial`, and failure of strict convexity
  `MultiplierSpace.not_strictConvexSpace_multiplierSpace`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open Complex (AnalyticEllpSpace)
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2111_02558

private lemma holderConjugate_symm {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) :
    q.HolderConjugate p := hpq.symm

private lemma toReal_holderConjugate {p q : ℝ≥0∞} [p.HolderConjugate q] (hp1 : 1 < p.toReal) :
    p.toReal.HolderConjugate q.toReal :=
  ENNReal.HolderConjugate.toReal hp1

private lemma conj_toReal_gt_one {p q : ℝ≥0∞} [p.HolderConjugate q] (hp1 : 1 < p.toReal) :
    1 < q.toReal :=
  (toReal_holderConjugate hp1).symm.lt

private lemma conj_ne_top {p q : ℝ≥0∞} [p.HolderConjugate q] (hp1 : 1 < p.toReal) :
    q ≠ ∞ := by
  intro hq
  have h1 : 1 < (0 : ℝ) := by simpa [hq] using conj_toReal_gt_one (p := p) (q := q) hp1
  linarith

/-! ### Section 1: Strict Exponent Inclusion in $\ell^p_A$ -/

section ExponentInclusion

/-- Monotonicity of $\ell^p_A$ norms under exponent increase: for $1 \le p_1 \le p_2 \le \infty$
and $f \in \ell^{p_1}_A$, $\|f\|_{p_2} \le \|f\|_{p_1}$. -/
theorem elemresellp_le {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hp : p₁ ≤ p₂)
    (f : ellpA p₁) : ‖AnalyticEllpSpace.inclusionCLM hp f‖ ≤ ‖f‖ :=
  ((AnalyticEllpSpace.inclusionCLM hp).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (AnalyticEllpSpace.norm_inclusionCLM_le hp))

/-- For $1 \le p_1 < p_2 \le \infty$ and $f \in \ell^{p_1}_A$, $\|f\|_{p_2} \le \|f\|_{p_1}$,
with equality if and only if $f(z) = \gamma z^k$ for some $\gamma \in \mathbb{C}$ and
$k \in \mathbb{N}$. -/
theorem elemresellp {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hp : p₁ < p₂)
    (f : ellpA p₁) :
    ‖AnalyticEllpSpace.inclusionCLM hp.le f‖ ≤ ‖f‖ ∧
      (‖AnalyticEllpSpace.inclusionCLM hp.le f‖ = ‖f‖ ↔
        ∃ (γ : ℂ) (k : ℕ), f = γ • AnalyticEllpSpace.monomial p₁ k) :=
  ⟨elemresellp_le hp.le f, AnalyticEllpSpace.norm_eq_norm_of_exponent_lt_iff_monomial hp f⟩

end ExponentInclusion

/-! ### Section 2: Signed Conjugate Powers, Birkhoff--James Orthogonality, and $p$-Inner
Functions -/

section ConjPowAndOrthogonality

/-- Signed conjugate power of zero vanishes: `0^{\langle s \rangle} = 0`. -/
theorem conjPow_zero (s : ℝ) : conjPow s 0 = 0 := by rw [conjPow_def, RCLike.conjPow_zero]

/-- Signed conjugate power of one is one: `1^{\langle s \rangle} = 1`. -/
theorem conjPow_one (s : ℝ) : conjPow s 1 = 1 := by rw [conjPow_def, RCLike.conjPow_one]

/-- Signed conjugate power commutes with negation. -/
theorem conjPow_neg (s : ℝ) (α : ℂ) : conjPow s (-α) = -conjPow s α := by
  rw [conjPow_def, conjPow_def, RCLike.conjPow_neg]

/-- Multiplicativity of signed conjugate powers:
`(\alpha \beta)^{\langle s \rangle} = \alpha^{\langle s \rangle} \beta^{\langle s \rangle}`. -/
theorem conjPow_mul (s : ℝ) (α β : ℂ) : conjPow s (α * β) = conjPow s α * conjPow s β := by
  rw [conjPow_def, conjPow_def, conjPow_def, RCLike.conjPow_mul]

/-- Modulus of signed conjugate power: `‖\alpha^{\langle s \rangle}‖ = ‖\alpha‖^s` for
`0 < s`. -/
theorem norm_conjPow {s : ℝ} (hs : 0 < s) (α : ℂ) : ‖conjPow s α‖ = ‖α‖ ^ s := by
  rw [conjPow_def, RCLike.norm_conjPow hs]

/-- Self-product identity: `\alpha^{\langle s \rangle} \alpha = ‖\alpha‖^{s + 1}` for
`0 \le s`. -/
theorem conjPow_mul_self {s : ℝ} (hs : 0 ≤ s) (α : ℂ) :
    conjPow s α * α = ((‖α‖ ^ (s + 1) : ℝ) : ℂ) := by
  rw [conjPow_def, RCLike.conjPow_mul_self hs]; rfl

/-- Power compatibility of signed conjugate powers:
`(\alpha^n)^{\langle s \rangle} = (\alpha^{\langle s \rangle})^n`. -/
theorem conjPow_pow (s : ℝ) (α : ℂ) (n : ℕ) : conjPow s (α ^ n) = conjPow s α ^ n := by
  rw [conjPow_def, conjPow_def, RCLike.conjPow_pow]

/-- General involution for reciprocal exponents `s * t = 1`:
`(\alpha^{\langle s \rangle})^{\langle t \rangle} = \alpha`. -/
theorem conjPow_conjPow_of_mul_eq_one {s t : ℝ} (hst : s * t = 1) (α : ℂ) :
    conjPow t (conjPow s α) = α := by
  rw [conjPow_def, conjPow_def, RCLike.conjPow_conjPow hst]

/-- Conjugate-exponent involution:
`(\alpha^{\langle p - 1 \rangle})^{\langle p' - 1 \rangle} = \alpha` for `1 < p < \infty`. -/
theorem conjPow_conjPow {p q : ℝ≥0∞} [p.HolderConjugate q] (hp1 : 1 < p.toReal)
    (_hp_top : p ≠ ∞) (α : ℂ) :
    conjPow (q.toReal - 1) (conjPow (p.toReal - 1) α) = α := by
  have hpq : p.toReal.HolderConjugate q.toReal := toReal_holderConjugate hp1
  have hinv : p.toReal⁻¹ + q.toReal⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have hp0 : p.toReal ≠ 0 := hpq.pos.ne'
  have hq0 : q.toReal ≠ 0 := hpq.symm.pos.ne'
  have hst : (p.toReal - 1) * (q.toReal - 1) = 1 := by field_simp at hinv; linarith
  exact conjPow_conjPow_of_mul_eq_one hst α

/-- Explicit piecewise representation of `conjPow (p.toReal - 1) α` matching the convention
`|0|^{p - 2} 0 = 0`. -/
theorem conjPow_eq_zero_or_rpow_mul_conj (p : ℝ≥0∞) (α : ℂ) :
    conjPow (p.toReal - 1) α =
      if α = 0 then 0 else ((‖α‖ ^ (p.toReal - 2) : ℝ) : ℂ) * starRingEnd ℂ α := by
  split_ifs with hα
  · subst hα; rw [conjPow_zero]
  · rw [conjPow_eq_rpow_mul_conj]; ring_nf

/-- For $1 < p < \infty$ with Hölder conjugate $q$ and $f \in \ell^p_A$, the conjugate-power
function $f^{\langle p - 1 \rangle}$ as an element of $\ell^q_A$. -/
def funcConjPowHolder {p q : ℝ≥0∞} [p.HolderConjugate q] (hp1 : 1 < p.toReal)
    (hp_top : p ≠ ∞) (f : ellpA p) : ellpA q :=
  AnalyticEllpSpace.conjPowMap (q := q) hp1 hp_top f

theorem funcConjPowHolder_def {p q : ℝ≥0∞} [p.HolderConjugate q] (hp1 : 1 < p.toReal)
    (hp_top : p ≠ ∞) (f : ellpA p) :
    funcConjPowHolder (q := q) hp1 hp_top f =
      AnalyticEllpSpace.conjPowMap (q := q) hp1 hp_top f := by rfl

@[simp, grind =] theorem coeff_funcConjPowHolder {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f : ellpA p) (k : ℕ) :
    (funcConjPowHolder (q := q) hp1 hp_top f).coeff k =
      conjPow (p.toReal - 1) (f.coeff k) := by
  rw [funcConjPowHolder_def, AnalyticEllpSpace.coeff_conjPowMap, conjPow_def]

/-- Norm identity `‖f^{\langle p - 1 \rangle}‖_q = ‖f‖_p^{p - 1}` for $1 < p < \infty$. -/
theorem norm_funcConjPowHolder {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f : ellpA p) :
    ‖funcConjPowHolder (q := q) hp1 hp_top f‖ = ‖f‖ ^ (p.toReal - 1) :=
  AnalyticEllpSpace.norm_conjPowMap (q := q) hp1 hp_top f

/-- Identification of `funcConjPowHolder` with `funcConjPow` inside $\ell^\infty_A$. -/
theorem inclusionCLM_funcConjPowHolder {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f : ellpA p) :
    AnalyticEllpSpace.inclusionCLM le_top (funcConjPowHolder (q := q) hp1 hp_top f) =
      funcConjPow (p.toReal - 1) (sub_pos.mpr hp1) f :=
  AnalyticEllpSpace.ext_coeff fun k ↦ by simp

/-- Pointwise agreement between `funcConjPowHolder` and `funcConjPow` on the unit disc. -/
theorem funcConjPowHolder_toEllpA_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f : ellpA p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    funcConjPowHolder (q := q) hp1 hp_top f z =
      funcConjPow (p.toReal - 1) (sub_pos.mpr hp1) f z := by
  rw [(funcConjPowHolder (q := q) hp1 hp_top f).apply_of_mem hz,
    (funcConjPow (p.toReal - 1) (sub_pos.mpr hp1) f).apply_of_mem hz]
  exact tsum_congr fun k ↦ by simp

/-- Self-pairing identity `\langle f, f^{\langle p - 1 \rangle} \rangle = ‖f‖_p^p`. -/
theorem pairing_funcConjPowHolder_self {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f : ellpA p) :
    pairing f (funcConjPowHolder (q := q) hp1 hp_top f) = ((‖f‖ ^ p.toReal : ℝ) : ℂ) := by
  rw [pairing_def, funcConjPowHolder_def]
  have hrew : (fun k : ℕ ↦
      f.coeff k * (AnalyticEllpSpace.conjPowMap (q := q) hp1 hp_top f).coeff k) =
      fun k : ℕ ↦ (AnalyticEllpSpace.conjPowMap (q := q) hp1 hp_top f).coeff k * f.coeff k :=
    funext fun k ↦ mul_comm _ _
  rw [hrew]
  exact AnalyticEllpSpace.tsum_conjPowMap_mul_self (q := q) hp1 hp_top f

/-- Summability of the conjugate-power pairing series for $f, g \in \ell^p_A$
($1 < p < \infty$). -/
theorem summable_conjPow_mul {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p.toReal)
    (hp_top : p ≠ ∞) (f g : ellpA p) :
    Summable fun k : ℕ ↦ conjPow (p.toReal - 1) (f.coeff k) * g.coeff k := by
  have h : Summable fun k : ℕ ↦ RCLike.conjPow (p.toReal - 1) (f.coeff k) * g.coeff k := by
    simpa only [AnalyticEllpSpace.toLp_apply] using
      lp.summable_conjPowMap_mul hp1 hp_top
        (AnalyticEllpSpace.toLp f) (AnalyticEllpSpace.toLp g)
  simpa only [← conjPow_def] using h

/-- James's criterion for Birkhoff--James orthogonality in $\ell^p_A$ ($1 < p < \infty$):
$f \perp_p g$ if and only if $\sum_{k=0}^\infty |f_k|^{p-2} \overline{f_k} g_k = 0$ with
$|0|^{p-2} 0 = 0$. -/
theorem birkhoffOrthogonal_iff_conjPow_tsum {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p.toReal)
    (hp_top : p ≠ ∞) (f g : ellpA p) :
    NormedSpace.IsBirkhoffOrthogonal ℂ f g ↔
      ∑' k : ℕ,
        (if f.coeff k = 0 then 0
          else ((‖f.coeff k‖ ^ (p.toReal - 2) : ℝ) : ℂ) * starRingEnd ℂ (f.coeff k)) *
            g.coeff k = 0 := by
  rw [AnalyticEllpSpace.isBirkhoffOrthogonal_iff hp1 hp_top f g]
  have hrew : (fun k : ℕ ↦ RCLike.conjPow (p.toReal - 1) (f.coeff k) * g.coeff k) =
      fun k : ℕ ↦
        (if f.coeff k = 0 then 0
          else ((‖f.coeff k‖ ^ (p.toReal - 2) : ℝ) : ℂ) * starRingEnd ℂ (f.coeff k)) *
            g.coeff k := funext fun k ↦ by
    rw [← conjPow_def, conjPow_eq_zero_or_rpow_mul_conj]
  rw [hrew]

/-- Pairing form of James's criterion: $f \perp_p g$ if and only if
$\langle g, f^{\langle p - 1 \rangle} \rangle = 0$. -/
theorem birkhoffOrthogonal_iff_pairing {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f g : ellpA p) :
    NormedSpace.IsBirkhoffOrthogonal ℂ f g ↔
      pairing g (funcConjPowHolder (q := q) hp1 hp_top f) = 0 := by
  rw [AnalyticEllpSpace.isBirkhoffOrthogonal_iff_conjPowMap (q := q) hp1 hp_top f g,
    pairing_def, funcConjPowHolder_def]
  have hrew : (fun k : ℕ ↦
      (AnalyticEllpSpace.conjPowMap (q := q) hp1 hp_top f).coeff k * g.coeff k) =
      fun k : ℕ ↦
        g.coeff k * (AnalyticEllpSpace.conjPowMap (q := q) hp1 hp_top f).coeff k :=
    funext fun k ↦ mul_comm _ _
  rw [hrew]

/-- Additivity of Birkhoff--James orthogonality in $\ell^p_A$ ($1 < p < \infty$) in the second
argument. -/
theorem birkhoffOrthogonal_add_right {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p.toReal)
    (hp_top : p ≠ ∞) {f g₁ g₂ : ellpA p} (h₁ : NormedSpace.IsBirkhoffOrthogonal ℂ f g₁)
    (h₂ : NormedSpace.IsBirkhoffOrthogonal ℂ f g₂) :
    NormedSpace.IsBirkhoffOrthogonal ℂ f (g₁ + g₂) := by
  rw [AnalyticEllpSpace.isBirkhoffOrthogonal_iff hp1 hp_top] at h₁ h₂ ⊢
  have hs₁ : Summable fun k : ℕ ↦ RCLike.conjPow (p.toReal - 1) (f.coeff k) * g₁.coeff k := by
    simpa only [conjPow_def] using summable_conjPow_mul hp1 hp_top f g₁
  have hs₂ : Summable fun k : ℕ ↦ RCLike.conjPow (p.toReal - 1) (f.coeff k) * g₂.coeff k := by
    simpa only [conjPow_def] using summable_conjPow_mul hp1 hp_top f g₂
  have hadd : (fun k : ℕ ↦ RCLike.conjPow (p.toReal - 1) (f.coeff k) * (g₁ + g₂).coeff k) =
      fun k : ℕ ↦
        RCLike.conjPow (p.toReal - 1) (f.coeff k) * g₁.coeff k +
          RCLike.conjPow (p.toReal - 1) (f.coeff k) * g₂.coeff k := funext fun k ↦ by
    rw [AnalyticEllpSpace.coeff_add, mul_add]
  rw [hadd, hs₁.tsum_add hs₂, h₁, h₂, add_zero]

/-- Complex right-homogeneity of Birkhoff--James orthogonality in $\ell^p_A$. -/
theorem birkhoffOrthogonal_smul_right {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : ellpA p}
    (h : NormedSpace.IsBirkhoffOrthogonal ℂ f g) (c : ℂ) :
    NormedSpace.IsBirkhoffOrthogonal ℂ f (c • g) :=
  h.smul_right c

/-- Subspace extremality: if $f \perp_p g$ for every $g$ in a subspace $X \subseteq \ell^p_A$,
then $\|f\|_p \le \|f + g\|_p$ for all $g \in X$. -/
theorem norm_le_norm_add_of_forall_birkhoffOrthogonal {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℂ (ellpA p)} {f : ellpA p}
    (hf : ∀ g ∈ X, NormedSpace.IsBirkhoffOrthogonal ℂ f g) :
    ∀ g ∈ X, ‖f‖ ≤ ‖f + g‖ := fun g hg ↦ by
  simpa using (NormedSpace.isBirkhoffOrthogonal_def.mp (hf g hg)) (1 : ℂ)

/-- Pairing characterization of $p$-inner functions for $1 < p < \infty$. -/
theorem isPInner_iff_pairing {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f : ellpA p) :
    IsPInner p f ↔
      f ≠ 0 ∧
        ∀ k : ℕ, 0 < k →
          pairing (AnalyticEllpSpace.forwardShiftPow k f)
            (funcConjPowHolder (q := q) hp1 hp_top f) = 0 := by
  rw [isPInner_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ ?_
  exact birkhoffOrthogonal_iff_pairing (q := q) hp1 hp_top f
    (AnalyticEllpSpace.forwardShiftPow k f)

/-- Every monomial $z^k$ ($k \in \mathbb{N}$) is $p$-inner in $\ell^p_A$ for
$1 \le p \le \infty$. -/
theorem isPInner_monomial {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) :
    IsPInner p (AnalyticEllpSpace.monomial p k) := by
  rw [isPInner_iff]
  refine ⟨AnalyticEllpSpace.monomial_ne_zero k, fun m hm ↦
    NormedSpace.isBirkhoffOrthogonal_def.mpr fun c ↦ ?_⟩
  rw [AnalyticEllpSpace.norm_monomial, AnalyticEllpSpace.forwardShiftPow_monomial]
  have hc : (AnalyticEllpSpace.monomial p k + c • AnalyticEllpSpace.monomial p (k + m)).coeff k =
      1 := by
    simp [hm.ne']
  calc
    (1 : ℝ) = ‖(AnalyticEllpSpace.monomial p k +
        c • AnalyticEllpSpace.monomial p (k + m)).coeff k‖ := by rw [hc, norm_one]
    _ ≤ ‖AnalyticEllpSpace.monomial p k + c • AnalyticEllpSpace.monomial p (k + m)‖ :=
        AnalyticEllpSpace.norm_coeff_le _ k

end ConjPowAndOrthogonality

/-! ### Section 3: Functional Sequences Induced by $\ell^{p'}_A$ and Conjugate Powers -/

namespace FunctionalSeq

private def toEllpACLM (p : ℝ≥0∞) [Fact (1 ≤ p)] : MultiplierSpace p →L[ℂ] ellpA p :=
  LinearMap.mkContinuous
    { toFun := MultiplierSpace.toEllpA
      map_add' := MultiplierSpace.toEllpA_add
      map_smul' := MultiplierSpace.toEllpA_smul }
    1 fun φ ↦ by
      change ‖φ.toEllpA‖ ≤ 1 * ‖φ‖
      rw [one_mul]
      exact φ.norm_toEllpA_le

private lemma norm_toEllpACLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖toEllpACLM p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Construct a `FunctionalSeq p` from an element $g \in \ell^q_A$ when $q$ is Hölder conjugate
to $p$ ($1 \le p < \infty$). -/
def ofHolder {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (hp_top : p ≠ ∞) (g : ellpA q) : FunctionalSeq p where
  coeff := g.coeff
  toDual := (AnalyticEllpSpace.dualEquiv (q := q) hp_top g).comp (toEllpACLM p)
  tendsto_pairing φ := by
    have hsumm : Summable fun k : ℕ ↦ g.coeff k * φ.coeff k := by
      by_cases hp_one : p = 1
      · have hcoeff : φ.toEllpA.coeff = φ.coeff := funext (MultiplierSpace.coeff_toEllpA φ)
        have hmem : Memℓp φ.coeff 1 := by
          rw [← hcoeff, ← hp_one]
          exact φ.toEllpA.memℓp_coeff
        have hsum_norm : Summable fun k : ℕ ↦ ‖φ.coeff k‖ := by
          simpa only [ENNReal.toReal_one, Real.rpow_one] using (memℓp_gen_iff one_pos).mp hmem
        refine Summable.of_norm_bounded (hsum_norm.mul_left ‖g‖) fun k ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (g.norm_coeff_le k) (norm_nonneg _)
      · have hp_gt : (1 : ℝ≥0∞) < p := lt_of_le_of_ne Fact.out (Ne.symm hp_one)
        have hp1 : 1 < p.toReal := by
          simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp_gt
        have _ : p.HolderConjugate q := holderConjugate_symm inferInstance
        have hq1 : 1 < q.toReal := conj_toReal_gt_one (p := p) (q := q) hp1
        have hqp : q.toReal.HolderConjugate p.toReal :=
          toReal_holderConjugate (p := q) (q := p) hq1
        have hholder := lp.tsum_mul_le_mul_norm hqp
          (AnalyticEllpSpace.toLp g) (AnalyticEllpSpace.toLp φ.toEllpA)
        have hsum_norm : Summable fun k : ℕ ↦ ‖g.coeff k * φ.coeff k‖ := by
          refine hholder.1.congr fun k ↦ ?_
          rw [AnalyticEllpSpace.toLp_apply, AnalyticEllpSpace.toLp_apply,
            MultiplierSpace.coeff_toEllpA, norm_mul]
        exact hsum_norm.of_norm
    have hval : ((AnalyticEllpSpace.dualEquiv (q := q) hp_top g).comp (toEllpACLM p)) φ =
        ∑' k : ℕ, g.coeff k * φ.coeff k := by
      simp only [ContinuousLinearMap.comp_apply, toEllpACLM, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [AnalyticEllpSpace.dualEquiv_apply]
      exact tsum_congr fun k ↦ by rw [MultiplierSpace.coeff_toEllpA]
    rw [hval]
    exact hsumm.hasSum.tendsto_sum_nat

@[simp, grind =] theorem coeff_ofHolder {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [q.HolderConjugate p] (hp_top : p ≠ ∞) (g : ellpA q) (k : ℕ) :
    (ofHolder hp_top g).coeff k = g.coeff k := by
  rfl

theorem ofHolder_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (hp_top : p ≠ ∞) (g : ellpA q) (φ : MultiplierSpace p) :
    ofHolder hp_top g φ = pairing φ.toEllpA g := by
  change ((AnalyticEllpSpace.dualEquiv (q := q) hp_top g).comp (toEllpACLM p)) φ = _
  simp only [ContinuousLinearMap.comp_apply, toEllpACLM, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [AnalyticEllpSpace.dualEquiv_apply, pairing_def]
  exact tsum_congr fun k ↦ mul_comm _ _

theorem norm_ofHolder_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (hp_top : p ≠ ∞) (g : ellpA q) : ‖ofHolder hp_top g‖ ≤ ‖g‖ := by
  rw [norm_def]
  calc
    ‖(ofHolder hp_top g).toDual‖
      = ‖(AnalyticEllpSpace.dualEquiv (q := q) hp_top g).comp (toEllpACLM p)‖ := by rfl
    _ ≤ ‖AnalyticEllpSpace.dualEquiv (q := q) hp_top g‖ * ‖toEllpACLM p‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖g‖ * ‖toEllpACLM p‖ := by rw [(AnalyticEllpSpace.dualEquiv (q := q) hp_top).norm_map]
    _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left (norm_toEllpACLM_le p) (norm_nonneg g)
    _ = ‖g‖ := mul_one _

/-- For $1 < p < \infty$ with Hölder conjugate $q$ and $\varphi \in \mathscr{M}_p$, the
functional $\varphi^{\langle p - 1 \rangle} \in \mathscr{S}_p$. -/
def ofFuncConjPow {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (φ : MultiplierSpace p) : FunctionalSeq p :=
  have : q.HolderConjugate p := holderConjugate_symm inferInstance
  ofHolder (q := q) hp_top (funcConjPowHolder (q := q) hp1 hp_top φ.toEllpA)

@[simp, grind =] theorem coeff_ofFuncConjPow {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (φ : MultiplierSpace p)
    (k : ℕ) :
    (ofFuncConjPow (q := q) hp1 hp_top φ).coeff k = conjPow (p.toReal - 1) (φ.coeff k) := by
  have : q.HolderConjugate p := holderConjugate_symm inferInstance
  change (ofHolder (q := q) hp_top
    (funcConjPowHolder (q := q) hp1 hp_top φ.toEllpA)).coeff k = _
  rw [coeff_ofHolder, coeff_funcConjPowHolder, MultiplierSpace.coeff_toEllpA]

theorem ofFuncConjPow_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (φ ψ : MultiplierSpace p) :
    ofFuncConjPow (q := q) hp1 hp_top φ ψ =
      pairing ψ.toEllpA (funcConjPowHolder (q := q) hp1 hp_top φ.toEllpA) := by
  have : q.HolderConjugate p := holderConjugate_symm inferInstance
  exact ofHolder_apply (q := q) hp_top (funcConjPowHolder (q := q) hp1 hp_top φ.toEllpA) ψ

theorem norm_ofFuncConjPow_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (φ : MultiplierSpace p) :
    ‖ofFuncConjPow (q := q) hp1 hp_top φ‖ ≤ ‖φ‖ ^ (p.toReal - 1) := by
  have : q.HolderConjugate p := holderConjugate_symm inferInstance
  calc
    ‖ofFuncConjPow (q := q) hp1 hp_top φ‖
      ≤ ‖funcConjPowHolder (q := q) hp1 hp_top φ.toEllpA‖ :=
        norm_ofHolder_le (q := q) hp_top _
    _ = ‖φ.toEllpA‖ ^ (p.toReal - 1) :=
        norm_funcConjPowHolder (q := q) hp1 hp_top φ.toEllpA
    _ ≤ ‖φ‖ ^ (p.toReal - 1) :=
        Real.rpow_le_rpow (norm_nonneg _) φ.norm_toEllpA_le (sub_pos.mpr hp1).le

theorem ofFuncConjPow_self {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (φ : MultiplierSpace p) :
    ofFuncConjPow (q := q) hp1 hp_top φ φ = ((‖φ.toEllpA‖ ^ p.toReal : ℝ) : ℂ) := by
  rw [ofFuncConjPow_apply, pairing_funcConjPowHolder_self]

end FunctionalSeq

/-! ### Section 4: Bounded Holomorphic Bound, Multiplier Duality, and $\ell^1_A$ Properties -/

namespace MultiplierSpace

section BoundedHolomorphicAndDuality

/-- Pointwise $H^\infty$ bound `‖\varphi(z)‖ \le ‖\varphi‖_{\mathscr{M}_p}` on the unit disc
for all $1 \le p \le \infty$. -/
theorem norm_apply_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : MultiplierSpace p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖φ z‖ ≤ ‖φ‖ := by
  let Ew : ellpA p →L[ℂ] ℂ := AnalyticEllpSpace.evalCLM p hz
  have hcomp : Ew.comp φ.mulCLM = φ z • Ew := by
    ext f
    simp only [ContinuousLinearMap.comp_apply, mulCLM_apply, _root_.smul_apply,
      smul_eq_mul, Ew, AnalyticEllpSpace.evalCLM_apply, φ.mul_apply_of_mem f hz]
  have hEw_pos : 0 < ‖Ew‖ := by
    have h1 : (1 : ℝ) = ‖Ew (AnalyticEllpSpace.monomial p 0)‖ := by simp [Ew, hz]
    have hle := Ew.le_opNorm (AnalyticEllpSpace.monomial p 0)
    rw [← h1, AnalyticEllpSpace.norm_monomial, mul_one] at hle
    exact lt_of_lt_of_le zero_lt_one hle
  have hmul : ‖φ z‖ * ‖Ew‖ ≤ ‖φ‖ * ‖Ew‖ := by
    calc
      ‖φ z‖ * ‖Ew‖ = ‖φ z • Ew‖ := (norm_smul (φ z) Ew).symm
      _ = ‖Ew.comp φ.mulCLM‖ := by rw [hcomp]
      _ ≤ ‖Ew‖ * ‖φ.mulCLM‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖φ‖ * ‖Ew‖ := by rw [← norm_def, mul_comm]
  exact le_of_mul_le_mul_right hmul hEw_pos

/-- Every multiplier $\varphi \in \mathscr{M}_p$ ($1 \le p \le \infty$) lies in
$H^\infty(\mathbb{D})$. -/
theorem isBoundedHolomorphicOn {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : MultiplierSpace p) :
    Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) φ :=
  ⟨φ.differentiableOn, ‖φ‖, norm_nonneg φ, fun _ hz ↦ φ.norm_apply_le hz⟩

/-- The $H^\infty(\mathbb{D})$ supremum norm of a multiplier $\varphi \in \mathscr{M}_p$ is
bounded by its multiplier norm. -/
theorem supNorm_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : MultiplierSpace p) :
    Complex.BoundedHolomorphicAlg.supNorm (Metric.ball (0 : ℂ) 1) φ ≤ ‖φ‖ :=
  Complex.BoundedHolomorphicAlg.supNorm_le_of_forall_norm_le (norm_nonneg φ)
    fun _ hz ↦ φ.norm_apply_le hz

private lemma mul_monomial_eq_forwardShiftPow {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : MultiplierSpace p)
    (m : ℕ) :
    φ.mul (AnalyticEllpSpace.monomial p m) = AnalyticEllpSpace.forwardShiftPow m φ.toEllpA :=
  AnalyticEllpSpace.ext fun z hz ↦ by
    rw [φ.mul_apply_of_mem _ hz, AnalyticEllpSpace.monomial_apply_of_mem p m hz,
      AnalyticEllpSpace.forwardShiftPow_apply_of_mem m φ.toEllpA hz, toEllpA_apply_of_mem _ hz,
      mul_comm]

private lemma tsum_eq_sum_range_add_one {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (K : ℕ) (f : ℕ → α) (hf : ∀ n : ℕ, K < n → f n = 0) :
    ∑' n : ℕ, f n = ∑ n ∈ Finset.range (K + 1), f n :=
  tsum_eq_sum fun n hn ↦ hf n (by rw [Finset.mem_range, not_lt] at hn; omega)

private lemma memℓp_finTrunc {r : ℝ≥0∞} (K : ℕ) (a : ℕ → ℂ) :
    Memℓp (fun n : ℕ ↦ if n ≤ K then a n else 0) r := by
  refine (memℓp_zero ((Set.finite_Iic K).subset fun n hn ↦ ?_)).of_exponent_ge zero_le
  simp only [Set.mem_Iic, Set.mem_ofPred_eq] at hn ⊢
  by_contra hnk
  exact hn (ite_eq_right_iff.mpr fun h ↦ absurd h hnk)

private noncomputable def finTrunc {r : ℝ≥0∞} (K : ℕ) (a : ℕ → ℂ) : ellpA r :=
  AnalyticEllpSpace.ofCoeff (fun n : ℕ ↦ if n ≤ K then a n else 0) (memℓp_finTrunc K a)

private lemma coeff_finTrunc {r : ℝ≥0∞} (K : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    (finTrunc (r := r) K a).coeff n = if n ≤ K then a n else 0 := by
  rw [finTrunc, AnalyticEllpSpace.coeff_ofCoeff]

private noncomputable def revFin {r : ℝ≥0∞} (K : ℕ) (a : ℕ → ℂ) : ellpA r :=
  finTrunc K (fun m : ℕ ↦ a (K - m))

private lemma coeff_revFin {r : ℝ≥0∞} (K : ℕ) (a : ℕ → ℂ) (m : ℕ) :
    (revFin (r := r) K a).coeff m = if m ≤ K then a (K - m) else 0 :=
  coeff_finTrunc K (fun k : ℕ ↦ a (K - k)) m

private lemma norm_revFin_eq_of_supp {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr_pos : 0 < r.toReal)
    (hr_top : r ≠ ∞) (K : ℕ) (g : ellpA r) (hsupp : ∀ n : ℕ, K < n → g.coeff n = 0) :
    ‖revFin (r := r) K g.coeff‖ = ‖g‖ := by
  refine Real.rpow_left_injOn hr_pos.ne' (norm_nonneg _) (norm_nonneg _) ?_
  dsimp only
  rw [AnalyticEllpSpace.norm_rpow_eq_tsum hr_top, AnalyticEllpSpace.norm_rpow_eq_tsum hr_top,
    tsum_eq_sum_range_add_one K _ fun m hm ↦ by
      rw [coeff_revFin, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), norm_zero,
        Real.zero_rpow hr_pos.ne'],
    tsum_eq_sum_range_add_one K _ fun n hn ↦ by
      rw [hsupp n hn, norm_zero, Real.zero_rpow hr_pos.ne']]
  rw [Finset.sum_congr rfl fun m hm ↦ by
    rw [coeff_revFin, ite_eq_left_iff.mpr fun h ↦
      absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) h]]
  simpa only [Nat.add_sub_cancel] using
    Finset.sum_range_reflect (fun n ↦ ‖g.coeff n‖ ^ r.toReal) (K + 1)

private lemma norm_revFin_le {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr_pos : 0 < r.toReal)
    (hr_top : r ≠ ∞) (K : ℕ) (f : ellpA r) :
    ‖revFin (r := r) K f.coeff‖ ≤ ‖f‖ := by
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hr_pos).mp ?_
  rw [AnalyticEllpSpace.norm_rpow_eq_tsum hr_top, AnalyticEllpSpace.norm_rpow_eq_tsum hr_top,
    tsum_eq_sum_range_add_one K _ fun b hb ↦ by
      rw [coeff_revFin, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), norm_zero,
        Real.zero_rpow hr_pos.ne']]
  rw [Finset.sum_congr rfl fun b hb ↦ by
    rw [coeff_revFin, ite_eq_left_iff.mpr fun h ↦
      absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) h]]
  have href := Finset.sum_range_reflect (fun a ↦ ‖f.coeff a‖ ^ r.toReal) (K + 1)
  simp only [Nat.add_sub_cancel] at href
  rw [href]
  exact ((f.hasSum_norm hr_top).summable).sum_le_tsum (Finset.range (K + 1))
    fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

private lemma mul_revFin_coeff {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : MultiplierSpace p) (K : ℕ)
    (a : ℕ → ℂ) {b : ℕ} (hb : b ≤ K) :
    (φ.mul (revFin (r := p) K a)).coeff b =
      ∑ m ∈ Finset.range (b + 1), φ.coeff (b - m) * (revFin (r := p) K a).coeff m := by
  have hdecomp : revFin (r := p) K a =
      ∑ m ∈ Finset.range (K + 1),
        (revFin (r := p) K a).coeff m • AnalyticEllpSpace.monomial p m := by
    refine AnalyticEllpSpace.ext_coeff fun n ↦ Eq.symm ?_
    rw [← AnalyticEllpSpace.coeffCLM_apply p n, map_sum]
    simp_rw [map_smul, AnalyticEllpSpace.coeffCLM_apply, smul_eq_mul,
      AnalyticEllpSpace.coeff_monomial, mul_ite, mul_one, mul_zero]
    by_cases hn : n ≤ K
    · rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn; simp [hmn.symm]
      · intro hn'; exact absurd (Finset.mem_range.mpr (by omega)) hn'
    · rw [coeff_revFin, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp [show n ≠ m by omega]
  have hmul : φ.mul (revFin (r := p) K a) =
      ∑ m ∈ Finset.range (K + 1),
        (revFin (r := p) K a).coeff m • AnalyticEllpSpace.forwardShiftPow m φ.toEllpA := by
    conv_lhs => rw [← mulCLM_apply, hdecomp, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [map_smul, mulCLM_apply, mul_monomial_eq_forwardShiftPow]
  rw [hmul, ← AnalyticEllpSpace.coeffCLM_apply p b, map_sum]
  simp_rw [map_smul, AnalyticEllpSpace.coeffCLM_apply, smul_eq_mul,
    AnalyticEllpSpace.coeff_forwardShiftPow, coeff_toEllpA]
  have hsplit : ∑ m ∈ Finset.range (K + 1),
      (revFin (r := p) K a).coeff m * (if m ≤ b then φ.coeff (b - m) else 0) =
      ∑ m ∈ Finset.range (b + 1),
        (revFin (r := p) K a).coeff m * (if m ≤ b then φ.coeff (b - m) else 0) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hb)) fun m _ hmb ↦ ?_
    rw [Finset.mem_range, not_lt] at hmb
    simp [show ¬ m ≤ b by omega]
  rw [hsplit]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hmb h, mul_comm]

private lemma sum_range_ite_le (K : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ n ∈ Finset.range (K + 1), ∑ a ∈ Finset.range (n + 1), f n a =
      ∑ n ∈ Finset.range (K + 1), ∑ a ∈ Finset.range (K + 1), if a ≤ n then f n a else 0 :=
  Finset.sum_congr rfl fun n hn ↦ by
    have hnK : n ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    trans ∑ a ∈ Finset.range (n + 1), if a ≤ n then f n a else 0
    · exact (Finset.sum_congr rfl fun a ha ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) h).symm
    · exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnK)) fun a _ han ↦ by
        rw [Finset.mem_range, not_lt] at han
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

private lemma double_sum_rev_eq (K : ℕ) (φc fc gc : ℕ → ℂ) :
    ∑ n ∈ Finset.range (K + 1),
      (∑ a ∈ Finset.range (n + 1), φc (n - a) * fc a) * gc n =
    ∑ b ∈ Finset.range (K + 1),
      (∑ m ∈ Finset.range (b + 1), φc (b - m) * gc (K - m)) * fc (K - b) := by
  have hL : ∑ n ∈ Finset.range (K + 1),
      (∑ a ∈ Finset.range (n + 1), φc (n - a) * fc a) * gc n =
      ∑ n ∈ Finset.range (K + 1), ∑ a ∈ Finset.range (K + 1),
        if a ≤ n then φc (n - a) * fc a * gc n else 0 := by
    simp_rw [Finset.sum_mul]
    exact sum_range_ite_le K fun n a ↦ φc (n - a) * fc a * gc n
  have hR : ∑ b ∈ Finset.range (K + 1),
      (∑ m ∈ Finset.range (b + 1), φc (b - m) * gc (K - m)) * fc (K - b) =
      ∑ b ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
        if m ≤ b then φc (b - m) * gc (K - m) * fc (K - b) else 0 := by
    simp_rw [Finset.sum_mul]
    exact sum_range_ite_le K fun b m ↦ φc (b - m) * gc (K - m) * fc (K - b)
  rw [hL, hR, Finset.sum_comm]
  symm
  rw [← Finset.sum_range_reflect (fun b ↦ ∑ m ∈ Finset.range (K + 1),
    if m ≤ b then φc (b - m) * gc (K - m) * fc (K - b) else 0) (K + 1)]
  simp only [Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have haK : a ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [← Finset.sum_range_reflect (fun m ↦
    if m ≤ K - a then φc (K - a - m) * gc (K - m) * fc (K - (K - a)) else 0) (K + 1)]
  simp only [Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnK : n ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have h1 : K - n ≤ K - a ↔ a ≤ n := by omega
  split_ifs with hR_if hL_if hL_if2
  · rw [Nat.sub_sub_self hnK, Nat.sub_sub_self haK, show K - a - (K - n) = n - a by omega]
    ring
  · exact absurd (h1.mp hR_if) hL_if
  · exact absurd (h1.mpr hL_if2) hR_if
  · rfl

private lemma cauchy_memℓp_and_norm_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (φ : MultiplierSpace p)
    (f : ellpA q) :
    ∃ g : ellpA q,
      (∀ n : ℕ, g.coeff n = ∑ a ∈ Finset.range (n + 1), φ.coeff (n - a) * f.coeff a) ∧
        ‖g‖ ≤ ‖φ‖ * ‖f‖ := by
  have hq1 : 1 < q.toReal := conj_toReal_gt_one (p := p) (q := q) hp1
  have hq_top : q ≠ ∞ := conj_ne_top (p := p) (q := q) hp1
  have hq_pos : 0 < q.toReal := zero_lt_one.trans hq1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp1
  let h : ℕ → ℂ := fun n ↦ ∑ a ∈ Finset.range (n + 1), φ.coeff (n - a) * f.coeff a
  have htrunc_le : ∀ K : ℕ, ‖finTrunc (r := q) K h‖ ≤ ‖φ‖ * ‖f‖ := by
    intro K
    let hK : ellpA q := finTrunc K h
    let gK : ellpA p := AnalyticEllpSpace.conjPowMap (q := p) hq1 hq_top hK
    have hgK_supp : ∀ n : ℕ, K < n → gK.coeff n = 0 := fun n hn ↦ by
      rw [AnalyticEllpSpace.coeff_conjPowMap, coeff_finTrunc,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega), RCLike.conjPow_zero]
    let rgK : ellpA p := revFin K gK.coeff
    let rfK : ellpA q := revFin K f.coeff
    have hnorm_rgK : ‖rgK‖ = ‖hK‖ ^ (q.toReal - 1) := by
      rw [norm_revFin_eq_of_supp hp_pos hp_top K gK hgK_supp,
        AnalyticEllpSpace.norm_conjPowMap (q := p) hq1 hq_top hK]
    have hnorm_rfK : ‖rfK‖ ≤ ‖f‖ := norm_revFin_le hq_pos hq_top K f
    have hpow_eq : ((‖hK‖ ^ q.toReal : ℝ) : ℂ) =
        ∑ n ∈ Finset.range (K + 1), h n * gK.coeff n := by
      rw [← AnalyticEllpSpace.tsum_conjPowMap_mul_self (q := p) hq1 hq_top hK,
        tsum_eq_sum_range_add_one K _ fun n hn ↦ by
          rw [coeff_finTrunc, ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega), mul_zero]]
      exact Finset.sum_congr rfl fun n hn ↦ by
        have hnK : n ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        rw [mul_comm, coeff_finTrunc, ite_eq_left_iff.mpr fun hc ↦ absurd hnK hc]
    have hdual_eq : ((‖hK‖ ^ q.toReal : ℝ) : ℂ) =
        AnalyticEllpSpace.dualEquiv (p := q) (q := p) hq_top (φ.mul rgK) rfK := by
      rw [hpow_eq, double_sum_rev_eq K φ.coeff f.coeff gK.coeff,
        AnalyticEllpSpace.dualEquiv_apply, tsum_eq_sum_range_add_one K _ fun b hb ↦ by
          rw [coeff_revFin, ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega), mul_zero]]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hbK : b ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      rw [mul_revFin_coeff φ K gK.coeff hbK, coeff_revFin,
        ite_eq_left_iff.mpr fun hc ↦ absurd hbK hc]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmK : m ≤ K := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hbK
      rw [coeff_revFin, ite_eq_left_iff.mpr fun hc ↦ absurd hmK hc]
    have hnorm_bound : ‖hK‖ ^ q.toReal ≤ ‖φ‖ * ‖hK‖ ^ (q.toReal - 1) * ‖f‖ := by
      calc
        ‖hK‖ ^ q.toReal = ‖((‖hK‖ ^ q.toReal : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        _ = ‖AnalyticEllpSpace.dualEquiv (p := q) (q := p) hq_top (φ.mul rgK) rfK‖ := by
            rw [hdual_eq]
        _ ≤ ‖AnalyticEllpSpace.dualEquiv (p := q) (q := p) hq_top (φ.mul rgK)‖ * ‖rfK‖ :=
            (AnalyticEllpSpace.dualEquiv (p := q) (q := p) hq_top (φ.mul rgK)).le_opNorm rfK
        _ = ‖φ.mul rgK‖ * ‖rfK‖ := by
            rw [(AnalyticEllpSpace.dualEquiv (p := q) (q := p) hq_top).norm_map]
        _ ≤ (‖φ‖ * ‖rgK‖) * ‖f‖ :=
            mul_le_mul (φ.mul_norm_le rgK) hnorm_rfK (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖φ‖ * ‖hK‖ ^ (q.toReal - 1) * ‖f‖ := by rw [hnorm_rgK]
    rcases eq_or_lt_of_le (norm_nonneg hK) with h0 | hpos
    · exact h0 ▸ mul_nonneg (norm_nonneg φ) (norm_nonneg f)
    · have hq1_pos : 0 < ‖hK‖ ^ (q.toReal - 1) := Real.rpow_pos_of_pos hpos _
      have hsplit : ‖hK‖ ^ q.toReal = ‖hK‖ * ‖hK‖ ^ (q.toReal - 1) := by
        rw [mul_comm, ← Real.rpow_add_one hpos.ne' (q.toReal - 1), sub_add_cancel]
      rw [hsplit, show ‖φ‖ * ‖hK‖ ^ (q.toReal - 1) * ‖f‖ =
          (‖φ‖ * ‖f‖) * ‖hK‖ ^ (q.toReal - 1) by ring] at hnorm_bound
      exact le_of_mul_le_mul_right hnorm_bound hq1_pos
  have hsum_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖h n‖ ^ q.toReal ≤ (‖φ‖ * ‖f‖) ^ q.toReal := by
    intro N
    cases N with
    | zero =>
      simpa using Real.rpow_nonneg (mul_nonneg (norm_nonneg φ) (norm_nonneg f)) q.toReal
    | succ K =>
      have hK := Real.rpow_le_rpow (norm_nonneg _) (htrunc_le K) hq_pos.le
      rw [AnalyticEllpSpace.norm_rpow_eq_tsum hq_top, tsum_eq_sum_range_add_one K _ fun n hn ↦ by
        rw [coeff_finTrunc, ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega), norm_zero,
          Real.zero_rpow hq_pos.ne']] at hK
      rwa [Finset.sum_congr rfl fun n hn ↦ by
        have hnK : n ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        rw [coeff_finTrunc, ite_eq_left_iff.mpr fun hc ↦ absurd hnK hc]] at hK
  have hmem : Memℓp h q := (memℓp_gen_iff hq_pos).mpr
    (summable_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum_le)
  refine ⟨AnalyticEllpSpace.ofCoeff h hmem, fun n ↦ AnalyticEllpSpace.coeff_ofCoeff h hmem n, ?_⟩
  refine (Real.rpow_le_rpow_iff (norm_nonneg _)
    (mul_nonneg (norm_nonneg φ) (norm_nonneg f)) hq_pos).mp ?_
  rw [AnalyticEllpSpace.norm_rpow_eq_tsum hq_top]
  refine Real.tsum_le_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun s ↦ ?_
  let N : ℕ := s.sup id + 1
  have hs_sub : s ⊆ Finset.range N := fun n hn ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  have hmono : ∑ n ∈ s, ‖h n‖ ^ q.toReal ≤ ∑ n ∈ Finset.range N, ‖h n‖ ^ q.toReal :=
    Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  exact (Finset.sum_congr rfl fun n _ ↦ by
    rw [AnalyticEllpSpace.coeff_ofCoeff]).trans_le (hmono.trans (hsum_le N))

private lemma cauchy_tsum_mul_eq {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (φ : MultiplierSpace p) (f g : ellpA r)
    (hg : ∀ n : ℕ, g.coeff n = ∑ a ∈ Finset.range (n + 1), φ.coeff (n - a) * f.coeff a)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    g z = φ z * f z := by
  have hφ_abs : Summable fun n : ℕ ↦ ‖φ.coeff n * z ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (φ.norm_coeff_le n) (pow_nonneg (norm_nonneg z) n))
      ((summable_geometric_of_lt_one (norm_nonneg z) (mem_ball_zero_iff.mp hz)).mul_left ‖φ‖)
  have hf_abs : Summable fun n : ℕ ↦ ‖f.coeff n * z ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (f.norm_coeff_le n) (pow_nonneg (norm_nonneg z) n))
      ((summable_geometric_of_lt_one (norm_nonneg z) (mem_ball_zero_iff.mp hz)).mul_left ‖f‖)
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hφ_abs hf_abs
  rw [← φ.apply_of_mem hz, ← f.apply_of_mem hz] at hcauchy
  rw [g.apply_of_mem hz, hcauchy]
  refine tsum_congr fun n ↦ ?_
  rw [hg n, Finset.sum_mul]
  have href := Finset.sum_range_reflect (fun a ↦ φ.coeff (n - a) * f.coeff a * z ^ n) (n + 1)
  simp only [Nat.add_sub_cancel] at href
  rw [← href]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.sub_sub_self hkn, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' hkn]

/-- Every multiplier $\varphi \in \mathscr{M}_p$ ($1 < p < \infty$) is also a multiplier of the
Hölder conjugate space $\ell^{p'}_A$. -/
theorem isMultiplier_conj {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (φ : MultiplierSpace p) : IsMultiplier q φ := by
  refine isMultiplier_iff.mpr ⟨φ.differentiableOn, fun f ↦ ?_⟩
  obtain ⟨g, hg_coeff, _⟩ := cauchy_memℓp_and_norm_le (q := q) hp1 hp_top φ f
  exact ⟨g, fun _ hz ↦ cauchy_tsum_mul_eq φ f g hg_coeff hz⟩

private lemma norm_ofMultiplier_conj_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (φ : MultiplierSpace p) :
    ‖ofMultiplier φ (isMultiplier_conj (q := q) hp1 hp_top φ)‖ ≤ ‖φ‖ := by
  refine norm_le_of_bound (norm_nonneg φ) fun f ↦ ?_
  obtain ⟨g, hg_coeff, hg_norm⟩ := cauchy_memℓp_and_norm_le (q := q) hp1 hp_top φ f
  have hmul : (ofMultiplier φ (isMultiplier_conj (q := q) hp1 hp_top φ)).mul f = g :=
    AnalyticEllpSpace.ext fun z hz ↦ by
      rw [mul_apply_of_mem _ _ hz, ofMultiplier_apply_of_mem _ _ hz]
      exact (cauchy_tsum_mul_eq φ f g hg_coeff hz).symm
  rwa [hmul]

/-- Isometric linear equivalence $\mathscr{M}_p \simeq \mathscr{M}_{p'}$ for Hölder conjugate
exponents $1 < p, p' < \infty$. -/
def dualIso {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) : MultiplierSpace p ≃ₗᵢ[ℂ] MultiplierSpace q :=
  have _ : q.HolderConjugate p := holderConjugate_symm inferInstance
  have hq1 : 1 < q.toReal := conj_toReal_gt_one (p := p) (q := q) hp1
  have hq_top : q ≠ ∞ := conj_ne_top (p := p) (q := q) hp1
  { toFun := fun φ ↦ ofMultiplier φ (isMultiplier_conj (q := q) hp1 hp_top φ)
    map_add' := fun φ ψ ↦ ext fun z hz ↦ by simp [hz]
    map_smul' := fun c φ ↦ ext fun z hz ↦ by simp [hz]
    invFun := fun ψ ↦ ofMultiplier ψ (isMultiplier_conj (q := p) hq1 hq_top ψ)
    left_inv := fun φ ↦ ext fun z hz ↦ by simp [hz]
    right_inv := fun ψ ↦ ext fun z hz ↦ by simp [hz]
    norm_map' := fun φ ↦ by
      refine le_antisymm (norm_ofMultiplier_conj_le (q := q) hp1 hp_top φ) ?_
      have hback := norm_ofMultiplier_conj_le (q := p) hq1 hq_top
        (ofMultiplier φ (isMultiplier_conj (q := q) hp1 hp_top φ))
      have heq : ofMultiplier (ofMultiplier φ (isMultiplier_conj (q := q) hp1 hp_top φ))
          (isMultiplier_conj (q := p) hq1 hq_top _) = φ := ext fun z hz ↦ by simp [hz]
      rwa [heq] at hback }

@[simp, grind =] theorem dualIso_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (φ : MultiplierSpace p)
    (z : ℂ) : dualIso (q := q) hp1 hp_top φ z = φ z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · change ofMultiplier φ _ z = φ z
    rw [ofMultiplier_apply_of_mem _ _ hz]
  · change ofMultiplier φ _ z = φ z
    rw [ofMultiplier_apply_of_notMem _ _ hz, φ.eq_zero_of_notMem hz]

@[simp, grind =] theorem coeff_dualIso {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (φ : MultiplierSpace p)
    (n : ℕ) : (dualIso (q := q) hp1 hp_top φ).coeff n = φ.coeff n := by
  have h : AnalyticEllpSpace.inclusionCLM (p₂ := ∞) le_top
      (dualIso (q := q) hp1 hp_top φ).toEllpA =
      AnalyticEllpSpace.inclusionCLM (p₂ := ∞) le_top φ.toEllpA :=
    AnalyticEllpSpace.ext fun z hz ↦ by
      simp [AnalyticEllpSpace.inclusionCLM_apply, dualIso_apply, hz]
  have hn := congrArg (fun g : ellpA ∞ ↦ g.coeff n) h
  simpa [AnalyticEllpSpace.coeff_inclusionCLM, coeff_toEllpA] using hn

/-- Every multiplier $\varphi \in \mathscr{M}_p$ ($1 < p < \infty$) has coefficient sequence in
$\ell^{p'}$. -/
theorem memℓp_conj_of_multiplier {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (φ : MultiplierSpace p) : Memℓp φ.coeff q := by
  have hmem : φ.coeff = (dualIso (q := q) hp1 hp_top φ).toEllpA.coeff :=
    funext fun n ↦ by rw [coeff_toEllpA, coeff_dualIso]
  rw [hmem]
  exact (dualIso (q := q) hp1 hp_top φ).toEllpA.memℓp_coeff

/-- For $1 < p < \infty$, every multiplier $\varphi \in \mathscr{M}_p$ lies in
$H^\infty \cap \ell^p_A \cap \ell^{p'}_A$, is a multiplier of $\ell^{p'}_A$, and has equal
multiplier norms $\|\varphi\|_{\mathscr{M}_p} = \|\varphi\|_{\mathscr{M}_{p'}}$. -/
theorem boundedHolomorphic_and_ellpA_of_multiplier {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (φ : MultiplierSpace p) :
    Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) φ ∧
      Memℓp φ.coeff p ∧ Memℓp φ.coeff q ∧ IsMultiplier q φ ∧
        ‖dualIso (q := q) hp1 hp_top φ‖ = ‖φ‖ := by
  have hmem_p : Memℓp φ.coeff p := by
    have h : φ.coeff = φ.toEllpA.coeff := funext fun n ↦ (coeff_toEllpA φ n).symm
    rw [h]
    exact φ.toEllpA.memℓp_coeff
  exact ⟨φ.isBoundedHolomorphicOn, hmem_p, memℓp_conj_of_multiplier (q := q) hp1 hp_top φ,
    isMultiplier_conj (q := q) hp1 hp_top φ, (dualIso (q := q) hp1 hp_top).norm_map φ⟩

end BoundedHolomorphicAndDuality

section ElementaryProperties

/-- Partial coefficient $\ell^1$ bound for multipliers: for $1 < p < \infty$ with Hölder
conjugate $q$, $\sum_{k=0}^n |\varphi_k| \le \|\varphi\|_{\mathscr{M}_p} (n + 1)^{1/q}$. -/
theorem sum_norm_coeff_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (φ : MultiplierSpace p) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ‖φ.coeff k‖ ≤ ‖φ‖ * ((n + 1 : ℝ) ^ (1 / q.toReal)) := by
  have hpq : p.toReal.HolderConjugate q.toReal := toReal_holderConjugate hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp1
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.range (n + 1))
    (f := fun k ↦ ‖φ.coeff k‖) (g := fun _ ↦ (1 : ℝ)) hpq
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ zero_le_one)
  simp only [mul_one, Real.one_rpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hholder
  have hL : (∑ k ∈ Finset.range (n + 1), ‖φ.coeff k‖ ^ p.toReal) ^ (1 / p.toReal) ≤ ‖φ‖ := by
    have hsum_le :
        ∑ k ∈ Finset.range (n + 1), ‖φ.coeff k‖ ^ p.toReal ≤ ‖φ.toEllpA‖ ^ p.toReal := by
      rw [AnalyticEllpSpace.norm_rpow_eq_tsum hp_top]
      simp_rw [← coeff_toEllpA]
      exact (φ.toEllpA.hasSum_norm hp_top).summable.sum_le_tsum (Finset.range (n + 1))
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hrpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hsum_le (one_div_nonneg.mpr hp_pos.le)
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne',
      Real.rpow_one] at hrpow
    exact hrpow.trans φ.norm_toEllpA_le
  exact hholder.trans (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (by positivity) _))

private lemma sum_range_norm_coeff_le_of_nonneg {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : MultiplierSpace p)
    (hnn : ∀ k : ℕ, 0 ≤ (φ.coeff k).re ∧ (φ.coeff k).im = 0) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖φ.coeff k‖ ≤ ‖φ‖ := by
  have hbound : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      ∑ k ∈ Finset.range N, (φ.coeff k).re * r ^ k ≤ ‖φ‖ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact hr.2
    have hhas := Complex.reCLM.hasSum (φ.hasSum_coeff_mul_pow hr_ball)
    have hterm : (fun k : ℕ ↦ Complex.reCLM (φ.coeff k * (r : ℂ) ^ k)) =
        fun k : ℕ ↦ (φ.coeff k).re * r ^ k := funext fun k ↦ by
      rw [← Complex.ofReal_pow, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    rw [hterm] at hhas
    have hle_tsum : ∑ k ∈ Finset.range N, (φ.coeff k).re * r ^ k ≤
        Complex.reCLM (φ (r : ℂ)) := by
      rw [← hhas.tsum_eq]
      exact hhas.summable.sum_le_tsum (Finset.range N)
        fun k _ ↦ mul_nonneg (hnn k).1 (pow_nonneg hr.1.le k)
    exact hle_tsum.trans ((Complex.re_le_norm (φ (r : ℂ))).trans (φ.norm_apply_le hr_ball))
  have htend_s : ∀ s : Finset ℕ,
      Tendsto (fun r : ℝ ↦ ∑ k ∈ s, (φ.coeff k).re * r ^ k) (𝓝 (1 : ℝ))
        (𝓝 (∑ k ∈ s, (φ.coeff k).re)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
      have hk : Tendsto (fun r : ℝ ↦ (φ.coeff k).re * r ^ k) (𝓝 (1 : ℝ))
          (𝓝 ((φ.coeff k).re)) := by
        simpa using ((tendsto_id (x := 𝓝 (1 : ℝ))).pow k).const_mul (φ.coeff k).re
      simpa [Finset.sum_insert hks] using hk.add ih
  have hsum_re : ∑ k ∈ Finset.range N, (φ.coeff k).re ≤ ‖φ‖ :=
    le_of_tendsto ((htend_s (Finset.range N)).mono_left nhdsWithin_le_nhds) hbound
  have heq : ∑ k ∈ Finset.range N, ‖φ.coeff k‖ = ∑ k ∈ Finset.range N, (φ.coeff k).re :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hk : φ.coeff k = ((φ.coeff k).re : ℂ) := Complex.ext rfl (by simp [(hnn k).2])
      conv_lhs => rw [hk]
      rw [Complex.norm_real, Real.norm_of_nonneg (hnn k).1]
  exact heq.trans_le hsum_re

/-- If $\varphi \in \mathscr{M}_p$ ($1 \le p \le \infty$) has nonnegative real Taylor
coefficients, then $(\varphi_k) \in \ell^1$. -/
theorem memℓp_one_of_nonneg_coeff {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : MultiplierSpace p)
    (hnn : ∀ k : ℕ, 0 ≤ (φ.coeff k).re ∧ (φ.coeff k).im = 0) :
    Memℓp φ.coeff 1 := by
  rw [memℓp_gen_iff one_pos]
  simpa only [ENNReal.toReal_one, Real.rpow_one] using
    summable_of_sum_range_le (fun _ ↦ norm_nonneg _)
      (sum_range_norm_coeff_le_of_nonneg φ hnn)

/-- If $\varphi \in \mathscr{M}_p$ ($1 \le p \le \infty$) has nonnegative real coefficients, then
$\varphi \in \ell^1_A$ with $\|\varphi\|_1 = \|\varphi\|_{\mathscr{M}_p}$. -/
theorem norm_eq_ellOne_of_nonneg_coeff {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : MultiplierSpace p)
    (hnn : ∀ k : ℕ, 0 ≤ (φ.coeff k).re ∧ (φ.coeff k).im = 0) :
    ∃ a : ellpA 1, ofEllOne p a = φ ∧ ‖a‖ = ‖φ‖ := by
  let a : ellpA 1 := AnalyticEllpSpace.ofCoeff φ.coeff (memℓp_one_of_nonneg_coeff φ hnn)
  have ha_eq : ofEllOne p a = φ := ext_coeff fun k ↦ by
    rw [coeff_ofEllOne, AnalyticEllpSpace.coeff_ofCoeff]
  refine ⟨a, ha_eq, le_antisymm ?_ (ha_eq ▸ norm_ofEllOne_le a)⟩
  have hnorm_a : ‖a‖ = ∑' k : ℕ, ‖φ.coeff k‖ := by
    have h := AnalyticEllpSpace.norm_rpow_eq_tsum ENNReal.one_ne_top a
    simpa only [ENNReal.toReal_one, Real.rpow_one, AnalyticEllpSpace.coeff_ofCoeff, a] using h
  rw [hnorm_a]
  refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  let N : ℕ := s.sup id + 1
  have hs_sub : s ⊆ Finset.range N := fun n hn ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ norm_nonneg _).trans
    (sum_range_norm_coeff_le_of_nonneg φ hnn N)

/-- For $\varphi \in \mathscr{M}_p$ ($1 \le p \le \infty$) with nonnegative real coefficients,
$\|\varphi\|_{\mathscr{M}_p} = \sum_{k=0}^\infty |\varphi_k|$. -/
theorem norm_eq_tsum_norm_coeff_of_nonneg_coeff {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : MultiplierSpace p)
    (hnn : ∀ k : ℕ, 0 ≤ (φ.coeff k).re ∧ (φ.coeff k).im = 0) :
    ‖φ‖ = ∑' k : ℕ, ‖φ.coeff k‖ := by
  obtain ⟨a, ha_eq, ha_norm⟩ := norm_eq_ellOne_of_nonneg_coeff φ hnn
  have h := AnalyticEllpSpace.norm_rpow_eq_tsum ENNReal.one_ne_top a
  simp only [ENNReal.toReal_one, Real.rpow_one] at h
  rw [← ha_norm, h]
  exact tsum_congr fun k ↦ by rw [← ha_eq, coeff_ofEllOne]

private noncomputable def rudinShapiroPair : ℕ → MultiplierSpace 2 × MultiplierSpace 2
  | 0 => (1, 1)
  | n + 1 =>
    let pq := rudinShapiroPair n
    (pq.1 + forwardShiftPowMul 2 (2 ^ n) pq.2, pq.1 - forwardShiftPowMul 2 (2 ^ n) pq.2)

private lemma rudinShapiroPair_coeff (n k : ℕ) :
    (k < 2 ^ n →
      ‖(rudinShapiroPair n).1.coeff k‖ = 1 ∧ ‖(rudinShapiroPair n).2.coeff k‖ = 1) ∧
    (2 ^ n ≤ k →
      (rudinShapiroPair n).1.coeff k = 0 ∧ (rudinShapiroPair n).2.coeff k = 0) := by
  induction n generalizing k with
  | zero =>
    constructor
    · intro hk
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      simp [rudinShapiroPair]
    · intro hk
      have hk0 : k ≠ 0 := by simpa using Nat.ne_of_gt hk
      simp [rudinShapiroPair, hk0]
  | succ n ih =>
    simp only [rudinShapiroPair, coeff_add, coeff_sub, coeff_forwardShiftPowMul]
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    constructor
    · intro hk
      by_cases hkn : k < 2 ^ n
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hkn), add_zero, sub_zero]
        exact ⟨((ih k).1 hkn).1, ((ih k).1 hkn).1⟩
      · have hk_ge : 2 ^ n ≤ k := le_of_not_gt hkn
        have hsub : k - 2 ^ n < 2 ^ n := by rw [hpow] at hk; omega
        have hp0 := ((ih k).2 hk_ge).1
        have hq := ((ih (k - 2 ^ n)).1 hsub).2
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_ge h, hp0, zero_add, zero_sub, norm_neg]
        exact ⟨hq, hq⟩
    · intro hk
      have hpow2 : 2 ^ n ≤ 2 ^ (n + 1) := by rw [hpow]; exact Nat.le_add_right _ _
      have hk_ge : 2 ^ n ≤ k := hpow2.trans hk
      have hsub_ge : 2 ^ n ≤ k - 2 ^ n := Nat.le_sub_of_add_le (by rw [← hpow]; exact hk)
      have hp0 := ((ih k).2 hk_ge).1
      have hq0 := ((ih (k - 2 ^ n)).2 hsub_ge).2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_ge h, hp0, hq0, add_zero, sub_zero]
      exact ⟨rfl, rfl⟩

private lemma rudinShapiroPair_mul_norm_sq (n : ℕ) (f : ellpA 2) :
    ‖(rudinShapiroPair n).1.mul f‖ ^ 2 + ‖(rudinShapiroPair n).2.mul f‖ ^ 2 =
      2 ^ (n + 1) * ‖f‖ ^ 2 := by
  induction n with
  | zero =>
    simp only [rudinShapiroPair, mul_one_left, zero_add, pow_one]
    ring
  | succ n ih =>
    let u : ellpA 2 := (rudinShapiroPair n).1.mul f
    let v : ellpA 2 := AnalyticEllpSpace.forwardShiftPow (2 ^ n) ((rudinShapiroPair n).2.mul f)
    have hv_eq : (forwardShiftPowMul 2 (2 ^ n) (rudinShapiroPair n).2).mul f = v :=
      AnalyticEllpSpace.ext fun z hz ↦ by
        rw [mul_apply_of_mem _ _ hz, forwardShiftPowMul_apply_of_mem _ _ hz,
          AnalyticEllpSpace.forwardShiftPow_apply_of_mem _ _ hz, mul_apply_of_mem _ _ hz,
          mul_assoc]
    have h1 : (rudinShapiroPair (n + 1)).1.mul f = u + v := by
      change ((rudinShapiroPair n).1 +
        forwardShiftPowMul 2 (2 ^ n) (rudinShapiroPair n).2).mul f = u + v
      rw [mul_add_left, hv_eq]
    have h2 : (rudinShapiroPair (n + 1)).2.mul f = u - v := by
      change ((rudinShapiroPair n).1 -
        forwardShiftPowMul 2 (2 ^ n) (rudinShapiroPair n).2).mul f = u - v
      rw [mul_sub_left, hv_eq]
    have hpara := parallelogram_law_with_norm ℂ
      (AnalyticEllpSpace.toLp u) (AnalyticEllpSpace.toLp v)
    simp only [← map_add, ← map_sub, LinearIsometryEquiv.norm_map] at hpara
    rw [h1, h2, hpara, (AnalyticEllpSpace.forwardShiftPow (2 ^ n)).norm_map]
    change 2 * (‖(rudinShapiroPair n).1.mul f‖ ^ 2 + ‖(rudinShapiroPair n).2.mul f‖ ^ 2) = _
    rw [ih]
    ring

private lemma rudinShapiroPair_norm_le (n : ℕ) :
    ‖(rudinShapiroPair n).1‖ ≤ Real.sqrt 2 ^ (n + 1) := by
  refine norm_le_of_bound (pow_nonneg (Real.sqrt_nonneg 2) _) fun f ↦ ?_
  have hsq : ‖(rudinShapiroPair n).1.mul f‖ ^ 2 ≤ (Real.sqrt 2 ^ (n + 1) * ‖f‖) ^ 2 := by
    have h1 : ‖(rudinShapiroPair n).1.mul f‖ ^ 2 ≤ 2 ^ (n + 1) * ‖f‖ ^ 2 := by
      linarith [rudinShapiroPair_mul_norm_sq n f, sq_nonneg ‖(rudinShapiroPair n).2.mul f‖]
    have h2 : (Real.sqrt 2 ^ (n + 1) * ‖f‖) ^ 2 = 2 ^ (n + 1) * ‖f‖ ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul, Real.sq_sqrt (by norm_num)]
    rwa [h2]
  exact le_of_sq_le_sq hsq (mul_nonneg (pow_nonneg (Real.sqrt_nonneg 2) _) (norm_nonneg f))

/-- There exists a multiplier $\varphi \in \mathscr{M}_2$ whose Taylor coefficients do not belong
to $\ell^1$ (`‖φ‖_1 = ∞`), constructed via Rudin--Shapiro polynomials. -/
theorem exists_multiplier_not_mem_ellOne :
    ∃ φ : MultiplierSpace 2, ¬ Memℓp φ.coeff 1 := by
  let T : ℕ → MultiplierSpace 2 := fun n ↦
    ((2⁻¹ : ℝ) : ℂ) ^ n • forwardShiftPowMul 2 (2 ^ n) (rudinShapiroPair n).1
  have hnorm_le : ∀ n : ℕ, ‖T n‖ ≤ Real.sqrt 2 * (Real.sqrt 2 / 2) ^ n := fun n ↦ by
    dsimp only [T]
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      (forwardShiftPowMul 2 (2 ^ n)).norm_map]
    calc
      (2⁻¹ : ℝ) ^ n * ‖(rudinShapiroPair n).1‖
        ≤ (2⁻¹ : ℝ) ^ n * Real.sqrt 2 ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (rudinShapiroPair_norm_le n) (by positivity)
      _ = Real.sqrt 2 * (Real.sqrt 2 / 2) ^ n := by
          rw [pow_succ', div_eq_mul_inv, mul_pow, mul_comm (Real.sqrt 2 ^ n) ((2⁻¹ : ℝ) ^ n)]
          ring
  have hlt : Real.sqrt 2 / 2 < 1 := by
    have hs : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hsum_T : Summable T := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by positivity) hlt).mul_left (Real.sqrt 2)) hnorm_le
  let φ : MultiplierSpace 2 := ∑' n : ℕ, T n
  have hφ_coeff : ∀ k : ℕ, φ.coeff k = ∑' n : ℕ, (T n).coeff k := fun k ↦ by
    let L : MultiplierSpace 2 →L[ℂ] ℂ := LinearMap.mkContinuous
      { toFun := fun ψ ↦ ψ.coeff k
        map_add' := fun _ _ ↦ coeff_add _ _ k
        map_smul' := fun c ψ ↦ coeff_smul c ψ k }
      1 fun ψ ↦ by simpa using ψ.norm_coeff_le k
    simpa [L, φ] using (L.hasSum hsum_T.hasSum).tsum_eq.symm
  have hblock : ∀ n : ℕ, ∑ k ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), ‖φ.coeff k‖ = 1 := by
    intro n
    have hterm : ∀ k ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), ‖φ.coeff k‖ = (2⁻¹ : ℝ) ^ n := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have huniq : φ.coeff k = (T n).coeff k := by
        rw [hφ_coeff k, tsum_eq_single n]
        intro m hm
        dsimp only [T]
        rw [coeff_smul, coeff_forwardShiftPowMul]
        rcases lt_or_gt_of_ne hm with hmn | hnm
        · have hmk : 2 ^ m ≤ k := le_trans (Nat.pow_le_pow_right (by norm_num) hmn.le) hk.1
          have hsub : 2 ^ m ≤ k - 2 ^ m := by
            have hm2 : 2 ^ (m + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hmn
            have h2m : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by ring
            omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hmk h,
            ((rudinShapiroPair_coeff m (k - 2 ^ m)).2 hsub).1, mul_zero]
        · have hkm : k < 2 ^ m := lt_of_lt_of_le hk.2 (Nat.pow_le_pow_right (by norm_num) hnm)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hkm), mul_zero]
      rw [huniq]
      dsimp only [T]
      rw [coeff_smul, coeff_forwardShiftPowMul, ite_eq_left_iff.mpr fun h ↦ absurd hk.1 h,
        norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      have hsub : k - 2 ^ n < 2 ^ n := by
        have h2n : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega
      rw [((rudinShapiroPair_coeff n (k - 2 ^ n)).1 hsub).1, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
      show 2 ^ (n + 1) - 2 ^ n = 2 ^ n by rw [pow_succ']; omega, nsmul_eq_mul]
    push_cast
    rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
  refine ⟨φ, fun hmem ↦ ?_⟩
  rw [memℓp_gen_iff one_pos] at hmem
  simp only [ENNReal.toReal_one, Real.rpow_one] at hmem
  obtain ⟨N, hN⟩ := exists_nat_gt (∑' k : ℕ, ‖φ.coeff k‖)
  have hdisj : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N, a ≠ b →
      Disjoint (Finset.Ico (2 ^ a) (2 ^ (a + 1))) (Finset.Ico (2 ^ b) (2 ^ (b + 1))) := by
    intro a _ b _ hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.mem_Ico] at hxa hxb
    rcases lt_or_gt_of_ne hab with h | h
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h; omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h; omega
  have hsub : (Finset.range N).biUnion (fun n ↦ Finset.Ico (2 ^ n) (2 ^ (n + 1))) ⊆
      Finset.range (2 ^ N) := fun x hx ↦ by
    rcases Finset.mem_biUnion.mp hx with ⟨n, hn, hxn⟩
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hxn).2
      (Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.mp hn)))
  have hsum_N : (N : ℝ) ≤ ∑ k ∈ Finset.range (2 ^ N), ‖φ.coeff k‖ := calc
    (N : ℝ) = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), ‖φ.coeff k‖ := by
        simp [hblock]
    _ = ∑ k ∈ (Finset.range N).biUnion (fun n ↦ Finset.Ico (2 ^ n) (2 ^ (n + 1))),
          ‖φ.coeff k‖ := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ k ∈ Finset.range (2 ^ N), ‖φ.coeff k‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
  have hle_tsum : ∑ k ∈ Finset.range (2 ^ N), ‖φ.coeff k‖ ≤ ∑' k : ℕ, ‖φ.coeff k‖ :=
    hmem.sum_le_tsum (Finset.range (2 ^ N)) fun _ _ ↦ norm_nonneg _
  linarith

end ElementaryProperties

section DiffQuotCounterexample

private lemma norm_sub_one_add_monomial_one_add_two_lt_three_ge_two {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 ≤ p.toReal) (hp_top : p ≠ ∞) :
    ‖(-1 : MultiplierSpace p) + monomial p 1 + monomial p 2‖ < 3 := by
  have hp_pos : 0 < p.toReal := by linarith
  let φ : MultiplierSpace p := -1 + monomial p 1 + monomial p 2
  have hmul_bound : ∀ f : ellpA p,
      ‖φ.mul f‖ ≤ (1 + (2 : ℝ) ^ (1 - 1 / p.toReal)) * ‖f‖ := by
    intro f
    let Sf : ellpA p := AnalyticEllpSpace.forwardShift f
    have heq1 : φ.mul f = AnalyticEllpSpace.forwardShift (f + Sf) - f :=
      AnalyticEllpSpace.ext fun z hz ↦ by
        simp only [φ, mul_apply_of_mem _ _ hz, add_apply, neg_apply, one_apply_of_mem hz,
          monomial_apply_of_mem _ hz, AnalyticEllpSpace.sub_apply,
          AnalyticEllpSpace.forwardShift_apply_of_mem _ hz, AnalyticEllpSpace.add_apply, Sf]
        ring
    have heq2 : φ.mul f = AnalyticEllpSpace.forwardShiftPow 2 f - (f - Sf) :=
      AnalyticEllpSpace.ext fun z hz ↦ by
        simp only [φ, mul_apply_of_mem _ _ hz, add_apply, neg_apply, one_apply_of_mem hz,
          monomial_apply_of_mem _ hz, AnalyticEllpSpace.sub_apply,
          AnalyticEllpSpace.forwardShiftPow_apply_of_mem _ _ hz,
          AnalyticEllpSpace.forwardShift_apply_of_mem _ hz, Sf]
        ring
    have hle1 : ‖φ.mul f‖ ≤ ‖f + Sf‖ + ‖f‖ := by
      rw [heq1]
      exact (norm_sub_le _ _).trans_eq (by rw [AnalyticEllpSpace.forwardShift.norm_map])
    have hle2 : ‖φ.mul f‖ ≤ ‖f - Sf‖ + ‖f‖ := by
      rw [heq2]
      exact (norm_sub_le _ _).trans_eq
        (by rw [(AnalyticEllpSpace.forwardShiftPow 2).norm_map, add_comm])
    have hclark_pw : ∀ k : ℕ,
        ‖(f + Sf).coeff k‖ ^ p.toReal + ‖(f - Sf).coeff k‖ ^ p.toReal ≤
          (2 : ℝ) ^ (p.toReal - 1) * (‖f.coeff k‖ ^ p.toReal + ‖Sf.coeff k‖ ^ p.toReal) :=
      fun k ↦ by
        rw [AnalyticEllpSpace.coeff_add, AnalyticEllpSpace.coeff_sub]
        exact TauCeti.norm_add_rpow_add_norm_sub_rpow_le hp2 (f.coeff k) (Sf.coeff k)
    have hsum_clark : ‖f + Sf‖ ^ p.toReal + ‖f - Sf‖ ^ p.toReal ≤
        (2 : ℝ) ^ p.toReal * ‖f‖ ^ p.toReal := by
      have hs_add := (f + Sf).hasSum_norm hp_top |>.summable
      have hs_sub := (f - Sf).hasSum_norm hp_top |>.summable
      have hs_f := f.hasSum_norm hp_top |>.summable
      have hs_Sf := Sf.hasSum_norm hp_top |>.summable
      have hts := (hs_add.add hs_sub).tsum_le_tsum hclark_pw ((hs_f.add hs_Sf).mul_left _)
      rw [hs_add.tsum_add hs_sub, ((hs_f.add hs_Sf).tsum_mul_left _), hs_f.tsum_add hs_Sf,
        ← AnalyticEllpSpace.norm_rpow_eq_tsum hp_top,
        ← AnalyticEllpSpace.norm_rpow_eq_tsum hp_top,
        ← AnalyticEllpSpace.norm_rpow_eq_tsum hp_top,
        ← AnalyticEllpSpace.norm_rpow_eq_tsum hp_top,
        AnalyticEllpSpace.forwardShift.norm_map] at hts
      have hpow : (2 : ℝ) ^ (p.toReal - 1) * (‖f‖ ^ p.toReal + ‖f‖ ^ p.toReal) =
          (2 : ℝ) ^ p.toReal * ‖f‖ ^ p.toReal := by
        rw [← two_mul, ← mul_assoc, ← Real.rpow_add_one (by positivity) (p.toReal - 1),
          sub_add_cancel]
      rwa [hpow] at hts
    let m : ℝ := min ‖f + Sf‖ ‖f - Sf‖
    have hm_nn : 0 ≤ m := le_min (norm_nonneg _) (norm_nonneg _)
    have hm_pow : 2 * m ^ p.toReal ≤ (2 : ℝ) ^ p.toReal * ‖f‖ ^ p.toReal := by
      have h1 : m ^ p.toReal ≤ ‖f + Sf‖ ^ p.toReal :=
        Real.rpow_le_rpow hm_nn (min_le_left _ _) hp_pos.le
      have h2 : m ^ p.toReal ≤ ‖f - Sf‖ ^ p.toReal :=
        Real.rpow_le_rpow hm_nn (min_le_right _ _) hp_pos.le
      linarith
    have hm_rpow : m ^ p.toReal ≤ ((2 : ℝ) ^ (1 - 1 / p.toReal) * ‖f‖) ^ p.toReal := by
      have hdiv : (2 : ℝ) ^ p.toReal = 2 * (2 : ℝ) ^ (p.toReal - 1) := by
        rw [mul_comm, ← Real.rpow_add_one (by positivity) (p.toReal - 1), sub_add_cancel]
      rw [hdiv, mul_assoc] at hm_pow
      have h2m : m ^ p.toReal ≤ (2 : ℝ) ^ (p.toReal - 1) * ‖f‖ ^ p.toReal := by linarith
      have hpow_eq : ((2 : ℝ) ^ (1 - 1 / p.toReal) * ‖f‖) ^ p.toReal =
          (2 : ℝ) ^ (p.toReal - 1) * ‖f‖ ^ p.toReal := by
        rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (norm_nonneg _),
          ← Real.rpow_mul (by positivity)]
        congr 2; field_simp
      rwa [hpow_eq]
    have hm_le : m ≤ (2 : ℝ) ^ (1 - 1 / p.toReal) * ‖f‖ :=
      (Real.rpow_le_rpow_iff hm_nn
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)) hp_pos).mp hm_rpow
    have hmin_le : ‖φ.mul f‖ ≤ m + ‖f‖ := by
      rcases le_total ‖f + Sf‖ ‖f - Sf‖ with h | h <;> simp [m, h, hle1, hle2]
    linarith [show (1 + (2 : ℝ) ^ (1 - 1 / p.toReal)) * ‖f‖ =
      (2 : ℝ) ^ (1 - 1 / p.toReal) * ‖f‖ + ‖f‖ by ring]
  have hnorm_le : ‖φ‖ ≤ 1 + (2 : ℝ) ^ (1 - 1 / p.toReal) :=
    norm_le_of_bound (by positivity) hmul_bound
  have hexp_lt : 1 - 1 / p.toReal < 1 := sub_lt_self 1 (one_div_pos.mpr hp_pos)
  have hpow_lt : (2 : ℝ) ^ (1 - 1 / p.toReal) < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_lt
  linarith

private lemma norm_sub_one_add_monomial_one_add_two_lt_three {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) :
    ‖(-1 : MultiplierSpace p) + monomial p 1 + monomial p 2‖ < 3 := by
  by_cases hp2 : 2 ≤ p.toReal
  · exact norm_sub_one_add_monomial_one_add_two_lt_three_ge_two hp2 hp_top
  · have hp_lt2 : p.toReal < 2 := lt_of_not_ge hp2
    let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
    have hpq : p.HolderConjugate q := by
      rw [ENNReal.holderConjugate_iff, _root_.inv_inv]
      exact add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr Fact.out)
    have _ : Fact (1 ≤ q) := ⟨hpq.symm.one_le⟩
    have hq_top : q ≠ ∞ := conj_ne_top (p := p) (q := q) hp1
    have hpq_real := toReal_holderConjugate (p := p) (q := q) hp1
    have hq2 : 2 ≤ q.toReal := by
      have hinv := hpq_real.inv_add_inv_eq_one
      have hpinv : (2 : ℝ)⁻¹ < p.toReal⁻¹ := inv_strictAnti₀ (by positivity) hp_lt2
      have hqinv : q.toReal⁻¹ < (2 : ℝ)⁻¹ := by linarith
      have hq_pos : 0 < q.toReal := zero_lt_one.trans hpq_real.symm.lt
      exact (inv_lt_inv₀ hq_pos (by norm_num)).mp hqinv |>.le
    let φ : MultiplierSpace p := -1 + monomial p 1 + monomial p 2
    let ψ : MultiplierSpace q := -1 + monomial q 1 + monomial q 2
    have hiso : dualIso (q := q) hp1 hp_top φ = ψ := ext_coeff fun n ↦ by
      rw [coeff_dualIso]; simp [φ, ψ]
    have hnorm : ‖φ‖ = ‖ψ‖ := by rw [← (dualIso (q := q) hp1 hp_top).norm_map φ, hiso]
    rw [hnorm]
    exact norm_sub_one_add_monomial_one_add_two_lt_three_ge_two hq2 hq_top

/-- Explicit counterexample to the difference-quotient inequality without modulus on $\varphi(w)$:
for $1 < p < \infty$, $\varphi(z) = -1 + z + z^2$ and $w = 0$ satisfy
$\varphi(0) = -1 \in \mathbb{R}$ and
$(1 - |0|)^{-1}(\|\varphi\|_{\mathscr{M}_p} + \mathrm{Re}\,\varphi(0)) <
\|Q_0 \varphi\|_{\mathscr{M}_p}$. -/
theorem exists_diffQuotMultiplier_norm_gt_re {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p.toReal)
    (hp_top : p ≠ ∞) :
    ∃ (φ : MultiplierSpace p) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1),
      (φ w).im = 0 ∧ (1 - ‖w‖)⁻¹ * (‖φ‖ + (φ w).re) < ‖diffQuotMultiplier hw φ‖ := by
  let φ : MultiplierSpace p := -1 + monomial p 1 + monomial p 2
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hφ0 : φ (0 : ℂ) = -1 := by simp [φ]
  have him : (φ (0 : ℂ)).im = 0 := by simp [hφ0]
  have hQ0 : diffQuotMultiplier h0 φ = 1 + monomial p 1 := by
    refine ext_coeff fun j ↦ ?_
    rw [coeff_diffQuotMultiplier, tsum_eq_single 0 fun n hn ↦ by simp [hn]]
    simp [φ]
  have hQ_norm : ‖diffQuotMultiplier h0 φ‖ = 2 := by
    rw [hQ0, norm_eq_tsum_norm_coeff_of_nonneg_coeff _ fun k ↦ by
      simp only [coeff_add, coeff_one, coeff_monomial]
      rcases k with _ | _ | k <;> norm_num,
      tsum_eq_sum_range_add_one 1 _ fun k hk ↦ by
        simp [show k ≠ 0 by omega, show k ≠ 1 by omega]]
    simp [Finset.sum_range_succ]
    norm_num
  have hlt : ‖φ‖ < 3 := norm_sub_one_add_monomial_one_add_two_lt_three hp1 hp_top
  refine ⟨φ, 0, h0, him, ?_⟩
  rw [hφ0, hQ_norm]
  simp only [norm_zero, sub_zero, inv_one, one_mul, Complex.neg_re, Complex.one_re]
  linarith

/-- Refutation of the un-modulused difference-quotient bound from the source: for every
$1 < p < \infty$, the estimate $\|Q_w \varphi\|_{\mathscr{M}_p} \le
(1 - |w|)^{-1}(\|\varphi\|_{\mathscr{M}_p} + \varphi(w))$ fails even when
$\varphi(w) \in \mathbb{R}$. -/
theorem not_diffQuotMultiplier_bound_without_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p.toReal)
    (hp_top : p ≠ ∞) :
    ¬ (∀ (φ : MultiplierSpace p) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1),
      (φ w).im = 0 → ‖diffQuotMultiplier hw φ‖ ≤ (1 - ‖w‖)⁻¹ * (‖φ‖ + (φ w).re)) := by
  intro h
  obtain ⟨φ, w, hw, him, hlt⟩ := exists_diffQuotMultiplier_norm_gt_re (p := p) hp1 hp_top
  exact absurd (h φ w hw him) (not_le.mpr hlt)

end DiffQuotCounterexample

section RotationAndLinearMultipliers

private lemma isMultiplier_rotationIso {p : ℝ≥0∞} [Fact (1 ≤ p)] (v : Circle)
    (ψ : MultiplierSpace p) :
    IsMultiplier p (AnalyticEllpSpace.rotationIso v ψ.toEllpA) :=
  isMultiplier_iff.mpr
    ⟨(AnalyticEllpSpace.rotationIso v ψ.toEllpA).differentiableOn, fun f ↦
      ⟨AnalyticEllpSpace.rotationIso v (ψ.mul (AnalyticEllpSpace.rotationIso v⁻¹ f)),
        fun z hz ↦ by
        have hmem : (v : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
          simpa [mem_ball_zero_iff, norm_mul, Circle.norm_coe] using hz
        rw [AnalyticEllpSpace.rotationIso_apply, AnalyticEllpSpace.rotationIso_apply,
          ψ.mul_apply_of_mem _ hmem, AnalyticEllpSpace.rotationIso_apply, toEllpA_apply,
          ← mul_assoc, Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero v), one_mul]⟩⟩

private lemma norm_ofMultiplier_rotationIso_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (v : Circle)
    (ψ : MultiplierSpace p) :
    ‖ofMultiplier (AnalyticEllpSpace.rotationIso v ψ.toEllpA)
        (isMultiplier_rotationIso v ψ)‖ ≤ ‖ψ‖ := by
  refine norm_le_of_bound (norm_nonneg ψ) fun f ↦ ?_
  have hmul :
      (ofMultiplier (AnalyticEllpSpace.rotationIso v ψ.toEllpA)
          (isMultiplier_rotationIso v ψ)).mul f =
        AnalyticEllpSpace.rotationIso v (ψ.mul (AnalyticEllpSpace.rotationIso v⁻¹ f)) :=
    AnalyticEllpSpace.ext fun z hz ↦ by
      have hmem : (v : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
        simpa [mem_ball_zero_iff, norm_mul, Circle.norm_coe] using hz
      rw [mul_apply_of_mem _ _ hz, ofMultiplier_apply_of_mem _ _ hz,
        AnalyticEllpSpace.rotationIso_apply, AnalyticEllpSpace.rotationIso_apply,
        ψ.mul_apply_of_mem _ hmem, AnalyticEllpSpace.rotationIso_apply, toEllpA_apply,
        ← mul_assoc, Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero v), one_mul]
  rw [hmul, (AnalyticEllpSpace.rotationIso v).norm_map]
  simpa only [(AnalyticEllpSpace.rotationIso v⁻¹).norm_map] using
    ψ.mul_norm_le (AnalyticEllpSpace.rotationIso v⁻¹ f)

private lemma rotationIso_cancel {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Circle)
    (φ : MultiplierSpace p) :
    ofMultiplier (AnalyticEllpSpace.rotationIso u⁻¹
      (ofMultiplier (AnalyticEllpSpace.rotationIso u φ.toEllpA)
        (isMultiplier_rotationIso u φ)).toEllpA)
      (isMultiplier_rotationIso u⁻¹ _) = φ :=
  ext fun z hz ↦ by
    have hmem : ((u⁻¹ : Circle) : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff, norm_mul, Circle.norm_coe] using hz
    rw [ofMultiplier_apply_of_mem _ _ hz, AnalyticEllpSpace.rotationIso_apply, toEllpA_apply,
      ofMultiplier_apply_of_mem _ _ hmem, AnalyticEllpSpace.rotationIso_apply, toEllpA_apply,
      ← mul_assoc, Circle.coe_inv, mul_inv_cancel₀ (Circle.coe_ne_zero u), one_mul]

/-- Isometric circle rotation operator `φ ↦ (z ↦ φ (u * z))` on `MultiplierSpace p`. -/
def rotationIso {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Circle) :
    MultiplierSpace p ≃ₗᵢ[ℂ] MultiplierSpace p where
  toFun φ := ofMultiplier (AnalyticEllpSpace.rotationIso u φ.toEllpA)
    (isMultiplier_rotationIso u φ)
  map_add' φ ψ := ext fun z hz ↦ by simp [hz, AnalyticEllpSpace.rotationIso_apply]
  map_smul' c φ := ext fun z hz ↦ by simp [hz, AnalyticEllpSpace.rotationIso_apply]
  invFun ψ := ofMultiplier (AnalyticEllpSpace.rotationIso u⁻¹ ψ.toEllpA)
    (isMultiplier_rotationIso u⁻¹ ψ)
  left_inv := rotationIso_cancel u
  right_inv ψ := ext fun z hz ↦ by
    have hmem : (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff, norm_mul, Circle.norm_coe] using hz
    rw [ofMultiplier_apply_of_mem _ _ hz, AnalyticEllpSpace.rotationIso_apply, toEllpA_apply,
      ofMultiplier_apply_of_mem _ _ hmem, AnalyticEllpSpace.rotationIso_apply, toEllpA_apply,
      ← mul_assoc, Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero u), one_mul]
  norm_map' φ := by
    refine le_antisymm (norm_ofMultiplier_rotationIso_le u φ) ?_
    have hback := norm_ofMultiplier_rotationIso_le u⁻¹
      (ofMultiplier (AnalyticEllpSpace.rotationIso u φ.toEllpA) (isMultiplier_rotationIso u φ))
    rwa [rotationIso_cancel u φ] at hback

@[simp, grind =] theorem rotationIso_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Circle)
    (φ : MultiplierSpace p) (z : ℂ) : rotationIso u φ z = φ ((u : ℂ) * z) := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · change ofMultiplier (AnalyticEllpSpace.rotationIso u φ.toEllpA) _ z = φ ((u : ℂ) * z)
    rw [ofMultiplier_apply_of_mem _ _ hz, AnalyticEllpSpace.rotationIso_apply, toEllpA_apply]
  · have hmem : (u : ℂ) * z ∉ Metric.ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff, norm_mul, Circle.norm_coe] using hz
    change ofMultiplier (AnalyticEllpSpace.rotationIso u φ.toEllpA) _ z = φ ((u : ℂ) * z)
    rw [ofMultiplier_apply_of_notMem _ _ hz, φ.eq_zero_of_notMem hmem]

@[simp, grind =] theorem coeff_rotationIso {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Circle)
    (φ : MultiplierSpace p) (n : ℕ) : (rotationIso u φ).coeff n = (u : ℂ) ^ n * φ.coeff n := by
  have h : (rotationIso u φ).toEllpA = AnalyticEllpSpace.rotationIso u φ.toEllpA :=
    AnalyticEllpSpace.ext fun z hz ↦ by
      rw [toEllpA_apply_of_mem _ hz, rotationIso_apply, AnalyticEllpSpace.rotationIso_apply,
        toEllpA_apply]
  rw [← coeff_toEllpA, h, AnalyticEllpSpace.coeff_rotationIso, coeff_toEllpA]

/-- Linear multiplier norm formula: for all $1 \le p \le \infty$ and
$\alpha, \beta \in \mathbb{C}$, $\|\alpha + \beta z\|_{\mathscr{M}_p} = |\alpha| + |\beta|$. -/
theorem norm_add_smul_monomial {p : ℝ≥0∞} [Fact (1 ≤ p)] (α β : ℂ) :
    ‖α • (1 : MultiplierSpace p) + β • monomial p 1‖ = ‖α‖ + ‖β‖ := by
  by_cases hα : α = 0
  · subst hα; simp [norm_smul, norm_monomial]
  by_cases hβ : β = 0
  · subst hβ; simp [norm_smul, norm_one]
  let w : ℂ := α * starRingEnd ℂ β
  have hw0 : w ≠ 0 := mul_ne_zero hα ((map_ne_zero (starRingEnd ℂ)).mpr hβ)
  have hwnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  let u : Circle := ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w), div_self hwnorm]⟩
  let φ : MultiplierSpace p := α • 1 + β • monomial p 1
  let ψ : MultiplierSpace p := (starRingEnd ℂ α) • rotationIso u φ
  have hnn : ∀ k : ℕ, 0 ≤ (ψ.coeff k).re ∧ (ψ.coeff k).im = 0 := fun k ↦ by
    rcases k with _ | _ | k
    · have hc0 : ψ.coeff 0 = ((‖α‖ ^ 2 : ℝ) : ℂ) := by simp [ψ, φ, Complex.conj_mul']
      rw [hc0]
      exact ⟨sq_nonneg _, Complex.ofReal_im _⟩
    · have hc1 : ψ.coeff 1 = ((‖w‖ : ℝ) : ℂ) := by
        have hmul : starRingEnd ℂ α * (β * (w / (‖w‖ : ℂ))) = ((‖w‖ : ℝ) : ℂ) := by
          have h1 : starRingEnd ℂ α * (β * (w / (‖w‖ : ℂ))) =
              starRingEnd ℂ w * w / (‖w‖ : ℂ) := by
            dsimp only [w]
            rw [map_mul, Complex.conj_conj]
            ring
          rw [h1, Complex.conj_mul', sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hwnorm)]
        simpa [ψ, φ] using hmul
      rw [hc1]
      exact ⟨norm_nonneg w, Complex.ofReal_im _⟩
    · simp [ψ, φ]
  have hnorm_ψ : ‖ψ‖ = ‖α‖ * (‖α‖ + ‖β‖) := by
    rw [norm_eq_tsum_norm_coeff_of_nonneg_coeff ψ hnn,
      tsum_eq_sum_range_add_one 1 _ fun k hk ↦ by
        simp [ψ, φ, show k ≠ 0 by omega, show k ≠ 1 by omega],
      Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : ‖ψ.coeff 0‖ = ‖α‖ * ‖α‖ := by simp [ψ, φ]
    have h1 : ‖ψ.coeff 1‖ = ‖α‖ * ‖β‖ := by simp [ψ, φ, Circle.norm_coe]
    rw [h0, h1]
    ring
  have hnorm_ψ' : ‖ψ‖ = ‖α‖ * ‖φ‖ := by
    dsimp only [ψ]
    rw [norm_smul, Complex.norm_conj, (rotationIso u).norm_map]
  exact mul_left_cancel₀ (norm_pos_iff.mpr hα).ne' (hnorm_ψ'.symm.trans hnorm_ψ)

/-- Linear multiplier norm equals the $\ell^1_A$ norm:
$\|\alpha + \beta z\|_{\mathscr{M}_p} = \|\alpha + \beta z\|_1 = |\alpha| + |\beta|$. -/
theorem norm_add_smul_monomial_eq_ellOne {p : ℝ≥0∞} [Fact (1 ≤ p)] (α β : ℂ) :
    ‖α • (1 : MultiplierSpace p) + β • monomial p 1‖ =
      ‖α • AnalyticEllpSpace.monomial 1 0 + β • AnalyticEllpSpace.monomial 1 1‖ ∧
    ‖α • (1 : MultiplierSpace p) + β • monomial p 1‖ = ‖α‖ + ‖β‖ := by
  have hmul : ‖α • (1 : MultiplierSpace p) + β • monomial p 1‖ = ‖α‖ + ‖β‖ :=
    norm_add_smul_monomial α β
  have hell : ‖α • AnalyticEllpSpace.monomial 1 0 + β • AnalyticEllpSpace.monomial 1 1‖ =
      ‖α‖ + ‖β‖ := by
    have h := AnalyticEllpSpace.norm_rpow_eq_tsum ENNReal.one_ne_top
      (α • AnalyticEllpSpace.monomial 1 0 + β • AnalyticEllpSpace.monomial 1 1)
    simp only [ENNReal.toReal_one, Real.rpow_one] at h
    rw [h, tsum_eq_sum_range_add_one 1 _ fun k hk ↦ by
        simp [show k ≠ 0 by omega, show k ≠ 1 by omega],
      Finset.sum_range_succ, Finset.sum_range_one]
    simp
  exact ⟨hmul.trans hell.symm, hmul⟩

/-- For every $1 \le p \le \infty$, the multiplier space $\mathscr{M}_p$ fails to be strictly
convex. -/
theorem not_strictConvexSpace_multiplierSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ StrictConvexSpace ℝ (MultiplierSpace p) := by
  intro _
  let x : MultiplierSpace p := 1
  let y : MultiplierSpace p := monomial p 1
  have hxy : x ≠ y := fun h ↦ by
    have hc := congrArg (fun φ : MultiplierSpace p ↦ φ.coeff 0) h
    simp [x, y] at hc
  have hnorm_eq : ‖x‖ = ‖y‖ := by simp [x, y]
  have hlt := (norm_midpoint_lt_iff hnorm_eq).mpr hxy
  have hmid : (1 / 2 : ℝ) • (x + y) =
      ((1 / 2 : ℝ) : ℂ) • (1 : MultiplierSpace p) + ((1 / 2 : ℝ) : ℂ) • monomial p 1 := by
    rw [smul_add]; rfl
  have hmid_norm : ‖(1 / 2 : ℝ) • (x + y)‖ = 1 := by
    rw [hmid, norm_add_smul_monomial]; norm_num
  rw [hmid_norm, show ‖x‖ = 1 by simp [x]] at hlt
  exact lt_irrefl (1 : ℝ) hlt

end RotationAndLinearMultipliers

end MultiplierSpace

end Papers.arxiv_2111_02558
