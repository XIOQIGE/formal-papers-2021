module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Zhang, Xianzheng Jia, Gongsheng Li,
   "Uniqueness in determination of the fractional order in the TFDE using one measurement",
   arXiv:2111.13017 (v1), https://arxiv.org/abs/2111.13017. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Local Homeomorphism Results for Nonlinear Algebraic Equations

This module formalizes Section 2.2 of Yi Zhang, Xianzheng Jia, and Gongsheng Li,
*Uniqueness in determination of the fractional order in the TFDE using one measurement*
(`arXiv:2111.13017v1`).

## Main declarations

- `Papers.arxiv_2111_13017.homeomorph_closedBall_of_lip_sub_equiv`: Perturbation of an
  invertible continuous linear map on a closed ball in a real normed space is a homeomorphism
  onto its image.
- `Papers.arxiv_2111_13017.homeomorph_closedBall_euclidean`: Specialization to
  `EuclideanSpace ℝ (Fin N)` (Lemma 4).
- `Papers.arxiv_2111_13017.not_corollary_one_forall_delta`: Counterexample to the literal
  universal quantifier over all $\delta > 0$ in Corollary 1.
- `Papers.arxiv_2111_13017.exists_closedBall_homeomorph_of_contDiffOn`: Sharp 1D local
  homeomorphism theorem with existential radius $\delta > 0$, deduced from Lemma 4 (repaired
  Corollary 1).

## Source correspondence

- Lemma 4 (`Identification_orders_one-data.tex:177-183`): `homeomorph_closedBall_euclidean`.
- Corollary 1 (`Identification_orders_one-data.tex:190-192`):
  `not_corollary_one_forall_delta` (disproof of literal $\forall \delta > 0$),
  `exists_closedBall_homeomorph_of_contDiffOn` (repaired existential statement).

## Formalization Notes

In Corollary 1 (`Identification_orders_one-data.tex:191`), the statement writes
"$V_0 = \{x : |x - x_0| \le \delta\}$ for any $\delta > 0$" instead of "for some $\delta > 0$".
`not_corollary_one_forall_delta` refutes the literal universal statement using $g(x) = x^2$ on
$(-3, 3)$ at $x_0 = 1$ with $\delta = 3/2$, and `exists_closedBall_homeomorph_of_contDiffOn` proves
the sharp repaired version from Lemma 4.
-/

public section

namespace Papers.arxiv_2111_13017

open Metric Set Topology

/-- General normed-space version of the perturbation homeomorphism lemma: if $B$ is an invertible
continuous linear operator on a real normed space $E$ and $F : E \to E$ satisfies
$\|F(x) - F(y) - B(x - y)\| \le \beta \|x - y\|$ on $S_0 = \overline{B}(x_0, \delta)$ with
$0 < \beta < \|B^{-1}\|^{-1}$, then $F$ restricts to a homeomorphism from $S_0$ onto $F(S_0)$. -/
theorem homeomorph_closedBall_of_lip_sub_equiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {B : E ≃L[ℝ] E} {x₀ : E} {δ β : ℝ}
    (hβ₀ : 0 < β) (hβ : β < ‖(B.symm : E →L[ℝ] E)‖⁻¹)
    (hF : ∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
      ‖F x - F y - B (x - y)‖ ≤ β * ‖x - y‖) :
    ∃ e : closedBall x₀ δ ≃ₜ (F '' closedBall x₀ δ), ∀ x, (e x).1 = F x.1 := by
  have hBinv_pos : 0 < ‖(B.symm : E →L[ℝ] E)‖ :=
    inv_pos.mp (hβ₀.trans hβ)
  have hc_pos : 0 < ‖(B.symm : E →L[ℝ] E)‖⁻¹ - β := sub_pos.mpr hβ
  have hlower : ∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
      (‖(B.symm : E →L[ℝ] E)‖⁻¹ - β) * ‖x - y‖ ≤ ‖F x - F y‖ := by
    intro x hx y hy
    have h1 : ‖x - y‖ ≤ ‖(B.symm : E →L[ℝ] E)‖ * ‖B (x - y)‖ := by
      simpa using (B.symm : E →L[ℝ] E).le_opNorm (B (x - y))
    have h2 : ‖(B.symm : E →L[ℝ] E)‖⁻¹ * ‖x - y‖ ≤ ‖B (x - y)‖ := by
      rw [inv_mul_le_iff₀ hBinv_pos]
      exact h1
    have h3 : ‖B (x - y)‖ - ‖F x - F y - B (x - y)‖ ≤ ‖F x - F y‖ := by
      have htri := norm_sub_norm_le (B (x - y)) (-(F x - F y - B (x - y)))
      have heq : B (x - y) - -(F x - F y - B (x - y)) = F x - F y := by abel
      rw [heq, norm_neg] at htri
      exact htri
    have h4 := hF x hx y hy
    linarith [mul_sub (‖(B.symm : E →L[ℝ] E)‖⁻¹) β (‖x - y‖),
      sub_mul (‖(B.symm : E →L[ℝ] E)‖⁻¹) β (‖x - y‖)]
  have hupper : ∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
      ‖F x - F y‖ ≤ (β + ‖(B : E →L[ℝ] E)‖) * ‖x - y‖ := by
    intro x hx y hy
    have h1 : F x - F y = (F x - F y - B (x - y)) + B (x - y) := by abel
    rw [h1]
    calc ‖(F x - F y - B (x - y)) + B (x - y)‖
        ≤ ‖F x - F y - B (x - y)‖ + ‖B (x - y)‖ := norm_add_le _ _
      _ ≤ β * ‖x - y‖ + ‖(B : E →L[ℝ] E)‖ * ‖x - y‖ :=
          add_le_add (hF x hx y hy) ((B : E →L[ℝ] E).le_opNorm (x - y))
      _ = (β + ‖(B : E →L[ℝ] E)‖) * ‖x - y‖ := by ring
  have hinj : InjOn F (closedBall x₀ δ) := by
    intro x hx y hy hxy
    have h0 : (‖(B.symm : E →L[ℝ] E)‖⁻¹ - β) * ‖x - y‖ ≤ 0 := by
      have h := hlower x hx y hy
      rw [hxy, sub_self, norm_zero] at h
      exact h
    have hnorm : ‖x - y‖ ≤ 0 := nonpos_of_mul_nonpos_right h0 hc_pos
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
  let eqv : closedBall x₀ δ ≃ (F '' closedBall x₀ δ) :=
    Equiv.Set.imageOfInjOn F (closedBall x₀ δ) hinj
  have hcont_to : Continuous eqv := by
    rw [Metric.continuous_iff]
    intro x ε hε
    let L : ℝ := β + ‖(B : E →L[ℝ] E)‖ + 1
    have hL : 0 < L := by
      have := norm_nonneg (B : E →L[ℝ] E)
      linarith
    refine ⟨ε / L, div_pos hε hL, fun y hy ↦ ?_⟩
    change dist (F y.1) (F x.1) < ε
    rw [dist_eq_norm]
    calc ‖F y.1 - F x.1‖
        ≤ (β + ‖(B : E →L[ℝ] E)‖) * ‖y.1 - x.1‖ := hupper y.1 y.2 x.1 x.2
      _ ≤ L * ‖y.1 - x.1‖ := by
          gcongr
          linarith
      _ < L * (ε / L) := by
          gcongr
          simpa [Subtype.dist_eq, dist_eq_norm] using hy
      _ = ε := mul_div_cancel₀ ε hL.ne'
  have hcont_inv : Continuous eqv.symm := by
    rw [Metric.continuous_iff]
    intro y ε hε
    let c : ℝ := ‖(B.symm : E →L[ℝ] E)‖⁻¹ - β
    refine ⟨c * ε, mul_pos hc_pos hε, fun z hz ↦ ?_⟩
    have hlow := hlower (eqv.symm z).1 (eqv.symm z).2 (eqv.symm y).1 (eqv.symm y).2
    have hfz : F (eqv.symm z).1 = z.1 := congr_arg Subtype.val (eqv.apply_symm_apply z)
    have hfy : F (eqv.symm y).1 = y.1 := congr_arg Subtype.val (eqv.apply_symm_apply y)
    rw [hfz, hfy] at hlow
    have hdist : ‖z.1 - y.1‖ < c * ε := by simpa [Subtype.dist_eq, dist_eq_norm] using hz
    change dist (eqv.symm z).1 (eqv.symm y).1 < ε
    rw [dist_eq_norm]
    have hmul : c * ‖(eqv.symm z).1 - (eqv.symm y).1‖ < c * ε := lt_of_le_of_lt hlow hdist
    exact lt_of_mul_lt_mul_left hmul hc_pos.le
  exact ⟨{ toEquiv := eqv, continuous_toFun := hcont_to, continuous_invFun := hcont_inv },
    fun _ ↦ rfl⟩

/-- Perturbation homeomorphism theorem on $\mathbb{R}^N$ (`EuclideanSpace ℝ (Fin N)`):
if $B \in \mathcal{L}(\mathbb{R}^N)$ is invertible and
$\|F(x) - F(y) - B(x - y)\| \le \beta \|x - y\|$ on $S_0 = \overline{B}(x_0, \delta)$ with
$0 < \beta < \|B^{-1}\|^{-1}$, then $F$ restricts to a homeomorphism from $S_0$ onto $F(S_0)$. -/
theorem homeomorph_closedBall_euclidean {N : ℕ} {F : EuclideanSpace ℝ (Fin N) →
    EuclideanSpace ℝ (Fin N)} {B : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N)}
    {x₀ : EuclideanSpace ℝ (Fin N)} {δ β : ℝ}
    (hβ₀ : 0 < β) (hβ : β < ‖(B.symm : EuclideanSpace ℝ (Fin N) →L[ℝ]
      EuclideanSpace ℝ (Fin N))‖⁻¹)
    (hF : ∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
      ‖F x - F y - B (x - y)‖ ≤ β * ‖x - y‖) :
    ∃ e : closedBall x₀ δ ≃ₜ (F '' closedBall x₀ δ), ∀ x, (e x).1 = F x.1 :=
  homeomorph_closedBall_of_lip_sub_equiv hβ₀ hβ hF

/-- Counterexample refuting the literal universal quantifier "for any $\delta > 0$" in the
one-dimensional local homeomorphism statement on an open bounded interval: for $g(x) = x^2$ on
$D = (-3, 3)$, $g$ is $C^1$ with $g'(1) = 2 \neq 0$, yet on $V_0 = \overline{B}(1, 3/2) =
[-1/2, 5/2] \subseteq (-3, 3)$ the map $g$ is not injective since $g(1/2) = g(-1/2)$. -/
theorem not_corollary_one_forall_delta :
    ¬ (∀ (a b : ℝ) (g : ℝ → ℝ) (x₀ : ℝ),
        a < b → ContDiffOn ℝ 1 g (Ioo a b) → x₀ ∈ Ioo a b → deriv g x₀ ≠ 0 →
        ∀ δ > 0, closedBall x₀ δ ⊆ Ioo a b →
          ∃ e : closedBall x₀ δ ≃ₜ (g '' closedBall x₀ δ), ∀ x, (e x).1 = g x.1) := by
  intro h
  have hab : (-3 : ℝ) < 3 := by norm_num
  have hg : ContDiffOn ℝ 1 (fun x : ℝ ↦ x ^ 2) (Ioo (-3 : ℝ) 3) :=
    (contDiff_id.pow 2).contDiffOn
  have hx₀ : (1 : ℝ) ∈ Ioo (-3 : ℝ) 3 := by norm_num
  have hderiv : deriv (fun x : ℝ ↦ x ^ 2) 1 ≠ 0 := by
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * (1 : ℝ)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ))
    rw [hd.deriv]
    norm_num
  have hsub : closedBall (1 : ℝ) (3 / 2) ⊆ Ioo (-3 : ℝ) 3 := by
    intro x hx
    rw [mem_closedBall, Real.dist_eq, abs_le] at hx
    constructor <;> linarith
  obtain ⟨e, he⟩ := h (-3) 3 (fun x ↦ x ^ 2) 1 hab hg hx₀ hderiv (3 / 2)
    (by norm_num) hsub
  have hmem1 : (1 / 2 : ℝ) ∈ closedBall (1 : ℝ) (3 / 2) := by
    rw [mem_closedBall, Real.dist_eq]; norm_num
  have hmem2 : (-1 / 2 : ℝ) ∈ closedBall (1 : ℝ) (3 / 2) := by
    rw [mem_closedBall, Real.dist_eq]; norm_num
  have heq : e ⟨1 / 2, hmem1⟩ = e ⟨-1 / 2, hmem2⟩ := by
    ext
    rw [he, he]
    norm_num
  have hinj := e.injective heq
  have hval : (1 / 2 : ℝ) = -1 / 2 := congr_arg Subtype.val hinj
  norm_num at hval

/-- Sharp one-dimensional local homeomorphism theorem deduced from the perturbation lemma:
if $g : \mathbb{R} \to \mathbb{R}$ is $C^1$ on an open set $D$ with $x_0 \in D$ and
$g'(x_0) \neq 0$, then there exists $\delta > 0$ such that $V_0 = \overline{B}(x_0, \delta)
\subseteq D$, $g$ restricts to a homeomorphism from $V_0$ onto $g(V_0)$, and consequently
$g(x) = y$ has a unique solution in $V_0$ for every $y \in g(V_0)$ with continuous inverse. -/
theorem exists_closedBall_homeomorph_of_contDiffOn {D : Set ℝ} {g : ℝ → ℝ} {x₀ : ℝ}
    (hD : IsOpen D) (hg : ContDiffOn ℝ 1 g D) (hx₀ : x₀ ∈ D) (hg' : deriv g x₀ ≠ 0) :
    ∃ δ > 0, closedBall x₀ δ ⊆ D ∧
      (∃ e : closedBall x₀ δ ≃ₜ (g '' closedBall x₀ δ), ∀ x, (e x).1 = g x.1) ∧
      (∀ y ∈ g '' closedBall x₀ δ, ∃! x ∈ closedBall x₀ δ, g x = y) := by
  let a : ℝ := deriv g x₀
  have ha : a ≠ 0 := hg'
  have hβ₀ : 0 < |a| / 2 := half_pos (abs_pos.mpr ha)
  have hcont_deriv : ContinuousOn (deriv g) D := by
    have hcw : ContinuousOn (derivWithin g D) D :=
      hg.continuousOn_derivWithin hD.uniqueDiffOn le_rfl
    exact hcw.congr fun x hx ↦ (derivWithin_of_isOpen hD hx).symm
  have hca : ContinuousAt (deriv g) x₀ := hcont_deriv.continuousAt (hD.mem_nhds hx₀)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hD x₀ hx₀
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hca (|a| / 2) hβ₀
  let δ : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hsub : closedBall x₀ δ ⊆ D := by
    intro x hx
    apply hball₁
    rw [mem_ball]
    have hle : dist x x₀ ≤ δ := mem_closedBall.mp hx
    have h1 : δ ≤ δ₁ / 2 := min_le_left _ _
    linarith
  have hderiv_bound : ∀ z ∈ closedBall x₀ δ, ‖deriv g z - a‖ ≤ |a| / 2 := by
    intro z hz
    have hdist : dist z x₀ < δ₂ := by
      have hle : dist z x₀ ≤ δ := mem_closedBall.mp hz
      have h2 : δ ≤ δ₂ / 2 := min_le_right _ _
      linarith
    have hlt := hball₂ hdist
    simpa [Real.dist_eq, Real.norm_eq_abs] using hlt.le
  have hlip : ∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
      ‖g x - g y - a * (x - y)‖ ≤ (|a| / 2) * ‖x - y‖ := by
    intro x hx y hy
    let h : ℝ → ℝ := fun z ↦ g z - a * z
    have hdiff : ∀ z ∈ closedBall x₀ δ, HasDerivWithinAt h (deriv g z - a) (closedBall x₀ δ) z := by
      intro z hz
      have hgz : DifferentiableAt ℝ g z :=
        (hg.differentiableOn one_ne_zero).differentiableAt (hD.mem_nhds (hsub hz))
      have hd1 : HasDerivAt g (deriv g z) z := hgz.hasDerivAt
      have hd2 : HasDerivAt (fun w : ℝ ↦ a * w) a z := by
        simpa using (hasDerivAt_id z).const_mul a
      exact (hd1.sub hd2).hasDerivWithinAt
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h) (f' := fun z ↦ deriv g z - a) (s := closedBall x₀ δ)
      (C := |a| / 2) hdiff hderiv_bound (convex_closedBall x₀ δ) hy hx
    have hsub_eq : h x - h y = g x - g y - a * (x - y) := by
      simp only [h]; ring
    rwa [hsub_eq] at hmv
  let B : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)
  have hB_apply : ∀ v : ℝ, B v = a * v := fun v ↦ by
    change (Units.mk0 a ha : ℝ) • v = a * v
    simp
  have hBsymm_norm : ‖(B.symm : ℝ →L[ℝ] ℝ)‖ = |a|⁻¹ := by
    have hsymm_apply : ∀ v : ℝ, (B.symm : ℝ →L[ℝ] ℝ) v = a⁻¹ * v := fun v ↦ by
      change ((Units.mk0 a ha)⁻¹ : ℝ) • v = a⁻¹ * v
      simp
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (abs_nonneg a)) fun v ↦ ?_
      rw [hsymm_apply, Real.norm_eq_abs, abs_mul, abs_inv, Real.norm_eq_abs]
    · have h1 := (B.symm : ℝ →L[ℝ] ℝ).le_opNorm 1
      rw [hsymm_apply, mul_one, norm_one, mul_one, Real.norm_eq_abs, abs_inv] at h1
      exact h1
  have hβ : |a| / 2 < ‖(B.symm : ℝ →L[ℝ] ℝ)‖⁻¹ := by
    rw [hBsymm_norm, inv_inv]
    linarith [abs_pos.mpr ha]
  have hF : ∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
      ‖g x - g y - B (x - y)‖ ≤ (|a| / 2) * ‖x - y‖ := by
    intro x hx y hy
    rw [hB_apply]
    exact hlip x hx y hy
  obtain ⟨e, he⟩ := homeomorph_closedBall_of_lip_sub_equiv (B := B) hβ₀ hβ hF
  refine ⟨δ, hδ, hsub, ⟨e, he⟩, fun y hy ↦ ?_⟩
  refine ⟨(e.symm ⟨y, hy⟩).1, ⟨(e.symm ⟨y, hy⟩).2, ?_⟩, ?_⟩
  · have h1 := he (e.symm ⟨y, hy⟩)
    have h2 : (e (e.symm ⟨y, hy⟩)).1 = y := congr_arg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    linarith
  · intro x ⟨hxmem, hxg⟩
    have heq : e ⟨x, hxmem⟩ = ⟨y, hy⟩ := by
      ext
      rw [he]
      exact hxg
    have hsym := congr_arg (fun z ↦ (e.symm z).1) heq
    simpa using hsym

end Papers.arxiv_2111_13017
