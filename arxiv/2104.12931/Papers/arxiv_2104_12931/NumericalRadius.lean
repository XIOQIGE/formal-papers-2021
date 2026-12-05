module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Moradi, Shigeru Furuichi,
   Mohammad Sababheh, "Some Operator Inequalities via Convexity", arXiv:2104.12931,
   https://arxiv.org/abs/2104.12931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.HolderMcCarthy
public import PaperLib.Analysis.InnerProductSpace.KatoInequality
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Papers.arxiv_2104_12931.ConvexityAndMeans

/-!
# Subsection 2.2: Numerical Radius Inequalities

This module formalizes Subsection 2.2 (*Numerical Radius Inequalities*) of *Some operator
inequalities via convexity* by Hamid Reza Moradi, Shigeru Furuichi, and Mohammad Sababheh
(`arXiv:2104.12931v1`):

* **Multiplicative convexity for arbitrary positive operators**
  (`re_inner_rpow_convex_comb_le_of_nonneg`, `convexOn_re_inner_rpow_modulus_mul`): for any
  positive bounded operator $P \ge 0$ on a complex Hilbert space $\mathcal{H}$ (without requiring
  strict positivity or invertibility) and any $x \in \mathcal{H}$, the map
  $s \mapsto \mathrm{Re}\langle P^s x, x \rangle$ satisfies multiplicative convexity on
  $[0, \infty)$; consequently, for any $A \in \mathcal{B}(\mathcal{H})$ and $p \ge 0$, the function
  $t \mapsto \mathrm{Re}\langle |A|^{2pt} x, x \rangle
  \mathrm{Re}\langle |A^*|^{2p(1-t)} x, x \rangle$ is convex on $[0, 1]$.
* **Theorem 2.6** (`theorem_2_6`): Dragomir-type refinement of the El-Haddad–Kittaneh numerical
  radius power inequality for every $A \in \mathcal{B}(\mathcal{H})$, $t \in [0, 1]$, and
  $p \ge 1$, together with the positivity of the subtracted correction term
  (`theorem_2_6_refines_el_haddad_kittaneh`) and the El-Haddad–Kittaneh baseline inequality
  (`el_haddad_kittaneh_bound`).
* **Remark 2.2** (`remark_2_2_pow`, `remark_2_2`): setting $t = 1 / 2$ in Theorem 2.6 yields
  $\omega(A)^p \le \frac{1}{2} \||A|^p + |A^*|^p\|$ for all $p \ge 1$, and specializing further
  to $p = 1$ recovers Kittaneh's inequality
  $\omega(A) \le \frac{1}{2} \||A^*| + |A|\|$.
* **Non-vacuity and strict-refinement witness** (`exists_theorem_2_6_sharp_and_strict_refinement`):
  on `EuclideanSpace ℂ (Fin 2)`, the non-normal Jordan shift operator $J = e_0 \otimes e_1^*$
  achieves exact equality in Theorem 2.6 at $t = 1 / 2, p = 1$ while strictly improving the
  El-Haddad–Kittaneh bound ($1 / 4 < 1 / 2$).

All proofs proceed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Complex ContinuousLinearMap InnerProductSpace Set
open scoped InnerProduct InnerProductSpace

namespace Papers.arxiv_2104_12931

/-! ### Auxiliary operator-order and functional-calculus helpers -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma re_inner_nonneg_of_nonneg {P : E →L[ℂ] E} (hP : 0 ≤ P) (x : E) :
    0 ≤ RCLike.re ⟪P x, x⟫_ℂ := by
  rw [inner_re_symm]; exact (nonneg_iff_isPositive.mp hP).re_inner_nonneg_right x

private lemma re_inner_mono_of_le_left {A B : E →L[ℂ] E} (hAB : A ≤ B) (x : E) :
    RCLike.re ⟪A x, x⟫_ℂ ≤ RCLike.re ⟪B x, x⟫_ℂ := by
  have h := re_inner_nonneg_of_nonneg (sub_nonneg.mpr hAB) x
  rw [sub_apply, inner_sub_left, map_sub] at h; linarith

private lemma re_inner_real_smul_left (c : ℝ) (T : E →L[ℂ] E) (x : E) :
    RCLike.re ⟪(c • T) x, x⟫_ℂ = c * RCLike.re ⟪T x, x⟫_ℂ := by
  rw [smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, RCLike.conj_ofReal,
    RCLike.re_ofReal_mul]

private lemma re_inner_le_opNorm_of_norm_one (T : E →L[ℂ] E) {x : E} (hx : ‖x‖ = 1) :
    RCLike.re ⟪T x, x⟫_ℂ ≤ ‖T‖ := by
  calc RCLike.re ⟪T x, x⟫_ℂ
      ≤ ‖⟪T x, x⟫_ℂ‖ := RCLike.re_le_norm _
    _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg x)
    _ = ‖T‖ := by rw [hx, mul_one, mul_one]

variable [CompleteSpace E]

private lemma re_inner_rpow_nonneg (P : E →L[ℂ] E) (s : ℝ) (x : E) :
    0 ≤ RCLike.re ⟪(P ^ s) x, x⟫_ℂ :=
  re_inner_nonneg_of_nonneg CFC.rpow_nonneg x

private lemma modulus_eq_self_of_nonneg {P : E →L[ℂ] E} (hP : 0 ≤ P) : P = P.modulus := by
  have hP_pos := nonneg_iff_isPositive.mp hP
  exact eq_modulus_iff.mpr ⟨hP_pos, by rw [hP_pos.isSelfAdjoint.adjoint_eq]⟩

private lemma rpow_apply_eq_zero_of_re_inner_rpow_eq_zero {P : E →L[ℂ] E} (hP : 0 ≤ P)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) {x : E} (h0 : RCLike.re ⟪(P ^ s) x, x⟫_ℂ = 0) :
    (P ^ t) x = 0 := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have h1 : RCLike.re ⟪(P ^ (0 : ℝ)) x, x⟫_ℂ = ‖x‖ ^ 2 := by
      rw [CFC.rpow_zero P hP]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    rw [norm_eq_zero.mp (sq_eq_zero_iff.mp (h1.symm.trans h0)), map_zero]
  · have hsq : ‖(P ^ (s / 2)) x‖ ^ 2 = 0 := by
      rw [norm_rpow_apply_sq hP (by positivity : (0 : ℝ) ≤ s / 2)]
      rwa [show 2 * (s / 2) = s by ring]
    have hhalf : (P ^ (s / 2)) x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hmod := modulus_eq_self_of_nonneg hP
    have hPx : P x = 0 := by
      rw [hmod] at hhalf; exact (rpow_modulus_apply_eq_zero_iff P (half_pos hs_pos) x).mp hhalf
    rw [hmod]; exact (rpow_modulus_apply_eq_zero_iff P ht x).mpr hPx

private lemma cfc_rpow_le_smul_add {P : E →L[ℂ] E} (hP : 0 ≤ P)
    {s₁ s₂ s c₁ c₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs : 0 ≤ s)
    (hspec : ∀ r ∈ spectrum ℝ P, r ^ s ≤ c₁ * r ^ s₁ + c₂ * r ^ s₂) :
    P ^ s ≤ c₁ • (P ^ s₁) + c₂ • (P ^ s₂) := by
  have hcont₁ : ContinuousOn (fun r : ℝ ↦ r ^ s₁) (spectrum ℝ P) :=
    (Real.continuous_rpow_const hs₁).continuousOn
  have hcont₂ : ContinuousOn (fun r : ℝ ↦ r ^ s₂) (spectrum ℝ P) :=
    (Real.continuous_rpow_const hs₂).continuousOn
  have hcfc_le : cfc (fun r : ℝ ↦ r ^ s) P ≤ cfc (fun r : ℝ ↦ c₁ * r ^ s₁ + c₂ * r ^ s₂) P :=
    cfc_mono (hf := (Real.continuous_rpow_const hs).continuousOn)
      (hg := (continuousOn_const.mul hcont₁).add (continuousOn_const.mul hcont₂)) hspec
  have hcfc_rhs : cfc (fun r : ℝ ↦ c₁ * r ^ s₁ + c₂ * r ^ s₂) P =
      c₁ • (P ^ s₁) + c₂ • (P ^ s₂) := by
    rw [CFC.rpow_eq_cfc_real hP, CFC.rpow_eq_cfc_real hP,
      ← cfc_const_mul c₁ _ P hcont₁, ← cfc_const_mul c₂ _ P hcont₂,
      ← cfc_add (f := fun r : ℝ ↦ c₁ * r ^ s₁) (g := fun r : ℝ ↦ c₂ * r ^ s₂)
        (hf := continuousOn_const.mul hcont₁) (hg := continuousOn_const.mul hcont₂)]
  rwa [← CFC.rpow_eq_cfc_real hP, hcfc_rhs] at hcfc_le

private lemma re_inner_rpow_mul_le {P : E →L[ℂ] E} (hP : 0 ≤ P)
    {s p : ℝ} (hs : 0 ≤ s) (hp : 1 ≤ p) {x : E} (hx : ‖x‖ = 1) :
    (RCLike.re ⟪(P ^ s) x, x⟫_ℂ) ^ p ≤ RCLike.re ⟪(P ^ (s * p)) x, x⟫_ℂ := by
  have h := re_inner_rpow_le (P := P ^ s) CFC.rpow_nonneg hp hx
  rw [CFC.rpow_rpow_of_exponent_nonneg P s p hs (zero_le_one.trans hp) hP] at h
  rw [inner_re_symm ((P ^ s) x) x, inner_re_symm ((P ^ (s * p)) x) x]; exact h

private lemma opNorm_le_of_nonneg_le {S U : E →L[ℂ] E} (hS : 0 ≤ S) (hSU : S ≤ U) :
    ‖S‖ ≤ ‖U‖ := by
  have hS_sa : IsSelfAdjoint S := (nonneg_iff_isPositive.mp hS).isSelfAdjoint
  have hU_sa : IsSelfAdjoint U := (nonneg_iff_isPositive.mp (hS.trans hSU)).isSelfAdjoint
  rw [← hS_sa.numericalRadius_eq_opNorm, ← hU_sa.numericalRadius_eq_opNorm]
  refine (numericalRadius_le_iff (numericalRadius_nonneg U)).mpr fun x hx ↦ ?_
  have hS_im : (⟪x, S x⟫_ℂ).im = 0 :=
    ((isPositive_iff_numericalRange S).mp (nonneg_iff_isPositive.mp hS) ⟪x, S x⟫_ℂ
      ⟨x, mem_sphere_zero_iff_norm.mpr hx, rfl⟩).1
  have hS_re : 0 ≤ (⟪x, S x⟫_ℂ).re := (nonneg_iff_isPositive.mp hS).re_inner_nonneg_right x
  have hnorm_eq : ‖⟪x, S x⟫_ℂ‖ = RCLike.re ⟪x, S x⟫_ℂ := by
    have hcoe : (⟪x, S x⟫_ℂ : ℂ) = ((⟪x, S x⟫_ℂ).re : ℂ) := by
      apply Complex.ext <;> simp [hS_im]
    calc ‖⟪x, S x⟫_ℂ‖
        = ‖((⟪x, S x⟫_ℂ).re : ℂ)‖ := congrArg norm hcoe
      _ = (⟪x, S x⟫_ℂ).re := by rw [Complex.norm_real, Real.norm_of_nonneg hS_re]
      _ = RCLike.re ⟪x, S x⟫_ℂ := rfl
  rw [hnorm_eq, inner_re_symm]
  exact (re_inner_mono_of_le_left hSU x).trans <| by
    rw [hU_sa.numericalRadius_eq_opNorm]; exact re_inner_le_opNorm_of_norm_one U hx

private lemma isSelfAdjoint_smul_real {T : E →L[ℂ] E} (c : ℝ) (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (c • T) := by
  rw [IsSelfAdjoint, star_smul, star_trivial, hT.star_eq]

private lemma sq_nonneg_of_isSelfAdjoint {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) :
    0 ≤ T ^ 2 := by
  rw [sq, show T * T = star T * T by rw [hT.star_eq]]; exact star_mul_self_nonneg T

end Helpers

/-! ### Multiplicative convexity of `s ↦ Re⟨P^s x, x⟩` for arbitrary positive operators -/

/-- **Multiplicative convexity for arbitrary positive operators**: for any positive bounded
operator $P \ge 0$ on a complex Hilbert space $\mathcal{H}$, any $s_1, s_2 \ge 0$, any convex
weights $a, b \ge 0$ with $a + b = 1$, and any $x \in \mathcal{H}$,
$$\mathrm{Re}\langle P^{a s_1 + b s_2} x, x \rangle
  \le \left(\mathrm{Re}\langle P^{s_1} x, x \rangle\right)^a
    \left(\mathrm{Re}\langle P^{s_2} x, x \rangle\right)^b.$$ -/
theorem re_inner_rpow_convex_comb_le_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P : E →L[ℂ] E} (hP : 0 ≤ P)
    {s₁ s₂ a b : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (x : E) :
    RCLike.re ⟪(P ^ (a * s₁ + b * s₂)) x, x⟫_ℂ ≤
      (RCLike.re ⟪(P ^ s₁) x, x⟫_ℂ) ^ a * (RCLike.re ⟪(P ^ s₂) x, x⟫_ℂ) ^ b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp only [zero_mul, one_mul, zero_add, Real.rpow_zero, Real.rpow_one, le_rfl]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp only [zero_mul, one_mul, add_zero, Real.rpow_zero, Real.rpow_one, mul_one, le_rfl]
  set u₁ : ℝ := RCLike.re ⟪(P ^ s₁) x, x⟫_ℂ
  set u₂ : ℝ := RCLike.re ⟪(P ^ s₂) x, x⟫_ℂ
  have hu₁_nn : 0 ≤ u₁ := re_inner_rpow_nonneg P s₁ x
  have hu₂_nn : 0 ≤ u₂ := re_inner_rpow_nonneg P s₂ x
  by_cases hs_zero : s₁ = 0 ∧ s₂ = 0
  · rcases hs_zero with ⟨rfl, rfl⟩
    rw [show a * (0 : ℝ) + b * 0 = 0 by ring]
    change u₁ ≤ u₁ ^ a * u₁ ^ b
    rw [← Real.rpow_add' hu₁_nn (by linarith : a + b ≠ 0), hab, Real.rpow_one]
  have hs_pos : 0 < a * s₁ + b * s₂ := by
    by_cases h1 : s₁ = 0
    · have h2 : 0 < s₂ := lt_of_le_of_ne hs₂ (fun h ↦ hs_zero ⟨h1, h.symm⟩)
      nlinarith
    · have h1' : 0 < s₁ := lt_of_le_of_ne hs₁ (Ne.symm h1)
      nlinarith
  rcases eq_or_lt_of_le hu₁_nn with hu₁_eq | hu₁_pos
  · rw [rpow_apply_eq_zero_of_re_inner_rpow_eq_zero hP hs₁ hs_pos hu₁_eq.symm,
      inner_zero_left, map_zero]
    exact mul_nonneg (Real.rpow_nonneg hu₁_nn a) (Real.rpow_nonneg hu₂_nn b)
  rcases eq_or_lt_of_le hu₂_nn with hu₂_eq | hu₂_pos
  · rw [rpow_apply_eq_zero_of_re_inner_rpow_eq_zero hP hs₂ hs_pos hu₂_eq.symm,
      inner_zero_left, map_zero]
    exact mul_nonneg (Real.rpow_nonneg hu₁_nn a) (Real.rpow_nonneg hu₂_nn b)
  have hP_spec : ∀ r ∈ spectrum ℝ P, 0 ≤ r :=
    (StarOrderedRing.nonneg_iff_spectrum_nonneg P
      (nonneg_iff_isPositive.mp hP).isSelfAdjoint).mp hP
  set c₁ : ℝ := u₁ ^ a * u₂ ^ b * (a / u₁)
  set c₂ : ℝ := u₁ ^ a * u₂ ^ b * (b / u₂)
  have hprod_pos : 0 < u₁ ^ a * u₂ ^ b :=
    mul_pos (Real.rpow_pos_of_pos hu₁_pos a) (Real.rpow_pos_of_pos hu₂_pos b)
  have hc₁_nn : 0 ≤ c₁ := by positivity
  have hc₂_nn : 0 ≤ c₂ := by positivity
  have hspec_ineq : ∀ r ∈ spectrum ℝ P,
      r ^ (a * s₁ + b * s₂) ≤ c₁ * r ^ s₁ + c₂ * r ^ s₂ := by
    intro r hr
    rcases eq_or_lt_of_le (hP_spec r hr) with rfl | hr_pos
    · rw [Real.zero_rpow hs_pos.ne']
      exact add_nonneg (mul_nonneg hc₁_nn (Real.rpow_nonneg le_rfl s₁))
        (mul_nonneg hc₂_nn (Real.rpow_nonneg le_rfl s₂))
    · have hamgm := Real.geom_mean_le_arith_mean2_weighted ha hb
        (div_nonneg (Real.rpow_nonneg hr_pos.le s₁) hu₁_pos.le)
        (div_nonneg (Real.rpow_nonneg hr_pos.le s₂) hu₂_pos.le) hab
      rw [Real.div_rpow (Real.rpow_nonneg hr_pos.le s₁) hu₁_pos.le,
        Real.div_rpow (Real.rpow_nonneg hr_pos.le s₂) hu₂_pos.le,
        div_mul_div_comm, ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hr_pos.le,
        ← Real.rpow_add hr_pos, mul_comm s₁ a, mul_comm s₂ b] at hamgm
      have hmul := mul_le_mul_of_nonneg_left hamgm hprod_pos.le
      rw [mul_div_cancel₀ _ hprod_pos.ne'] at hmul
      calc r ^ (a * s₁ + b * s₂)
          ≤ u₁ ^ a * u₂ ^ b * (a * (r ^ s₁ / u₁) + b * (r ^ s₂ / u₂)) := hmul
        _ = c₁ * r ^ s₁ + c₂ * r ^ s₂ := by
            dsimp [c₁, c₂]
            ring
  have hcfc_le := cfc_rpow_le_smul_add hP hs₁ hs₂ hs_pos.le hspec_ineq
  have hinner_le := re_inner_mono_of_le_left hcfc_le x
  rw [add_apply, inner_add_left, map_add,
    re_inner_real_smul_left, re_inner_real_smul_left] at hinner_le
  have hrhs_eq : c₁ * u₁ + c₂ * u₂ = u₁ ^ a * u₂ ^ b := by
    dsimp [c₁, c₂]
    calc u₁ ^ a * u₂ ^ b * (a / u₁) * u₁ + u₁ ^ a * u₂ ^ b * (b / u₂) * u₂
        = u₁ ^ a * u₂ ^ b * (a / u₁ * u₁ + b / u₂ * u₂) := by ring
      _ = u₁ ^ a * u₂ ^ b * (a + b) := by
          rw [div_mul_cancel₀ a hu₁_pos.ne', div_mul_cancel₀ b hu₂_pos.ne']
      _ = u₁ ^ a * u₂ ^ b := by rw [hab, mul_one]
  exact hinner_le.trans_eq hrhs_eq

/-- **Convexity of the modulus-power quadratic-form product**: for any bounded linear operator
$A \in \mathcal{B}(\mathcal{H})$, any $p \ge 0$, and any $x \in \mathcal{H}$, the function
$$t \longmapsto \mathrm{Re}\langle |A|^{2pt} x, x \rangle
  \mathrm{Re}\langle |A^*|^{2p(1 - t)} x, x \rangle$$
is convex on $[0, 1]$. -/
theorem convexOn_re_inner_rpow_modulus_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) {p : ℝ} (hp : 0 ≤ p) (x : E) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ ↦
      RCLike.re ⟪(A.modulus ^ (2 * p * t)) x, x⟫_ℂ *
        RCLike.re ⟪((A†).modulus ^ (2 * p * (1 - t))) x, x⟫_ℂ) := by
  have hA_nn : 0 ≤ A.modulus := nonneg_iff_isPositive.mpr (isPositive_modulus A)
  have hAs_nn : 0 ≤ (A†).modulus := nonneg_iff_isPositive.mpr (isPositive_modulus (A†))
  refine ⟨convex_Icc (0 : ℝ) 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have harg1 : 2 * p * (a * t₁ + b * t₂) = a * (2 * p * t₁) + b * (2 * p * t₂) := by ring
  have harg2 : 2 * p * (1 - (a * t₁ + b * t₂)) =
      a * (2 * p * (1 - t₁)) + b * (2 * p * (1 - t₂)) := by
    linear_combination (2 * p) * hab.symm
  have hle1 := re_inner_rpow_convex_comb_le_of_nonneg hA_nn
    (mul_nonneg (mul_nonneg zero_le_two hp) ht₁.1)
    (mul_nonneg (mul_nonneg zero_le_two hp) ht₂.1) ha hb hab x
  have hle2 := re_inner_rpow_convex_comb_le_of_nonneg hAs_nn
    (mul_nonneg (mul_nonneg zero_le_two hp) (sub_nonneg.mpr ht₁.2))
    (mul_nonneg (mul_nonneg zero_le_two hp) (sub_nonneg.mpr ht₂.2)) ha hb hab x
  rw [← harg1] at hle1; rw [← harg2] at hle2
  have hu1 := re_inner_rpow_nonneg A.modulus (2 * p * t₁) x
  have hu2 := re_inner_rpow_nonneg A.modulus (2 * p * t₂) x
  have hv1 := re_inner_rpow_nonneg (A†).modulus (2 * p * (1 - t₁)) x
  have hv2 := re_inner_rpow_nonneg (A†).modulus (2 * p * (1 - t₂)) x
  have hprod : RCLike.re ⟪(A.modulus ^ (2 * p * (a * t₁ + b * t₂))) x, x⟫_ℂ *
        RCLike.re ⟪((A†).modulus ^ (2 * p * (1 - (a * t₁ + b * t₂)))) x, x⟫_ℂ ≤
      (RCLike.re ⟪(A.modulus ^ (2 * p * t₁)) x, x⟫_ℂ *
          RCLike.re ⟪((A†).modulus ^ (2 * p * (1 - t₁))) x, x⟫_ℂ) ^ a *
        (RCLike.re ⟪(A.modulus ^ (2 * p * t₂)) x, x⟫_ℂ *
          RCLike.re ⟪((A†).modulus ^ (2 * p * (1 - t₂))) x, x⟫_ℂ) ^ b := by
    have hmul := mul_le_mul hle1 hle2 (re_inner_rpow_nonneg _ _ x)
      (mul_nonneg (Real.rpow_nonneg hu1 a) (Real.rpow_nonneg hu2 b))
    rw [Real.mul_rpow hu1 hv1, Real.mul_rpow hu2 hv2]; linarith
  exact hprod.trans <| Real.geom_mean_le_arith_mean2_weighted ha hb
    (mul_nonneg hu1 hv1) (mul_nonneg hu2 hv2) hab

/-! ### Theorem 2.6 and comparison with the El-Haddad–Kittaneh bound -/

/-- **Theorem 2.6** (numerical radius power refinement): for any bounded linear operator
$A \in \mathcal{B}(\mathcal{H})$ on a complex Hilbert space $\mathcal{H}$, any $t \in [0, 1]$
with $r = \min\{t, 1 - t\}$, and any $p \ge 1$,
$$\omega^{2p}(A) \le \left\|(1 - t)|A^*|^{2p} + t|A|^{2p}
  - 2 r \left(\frac{|A|^{2p} + |A^*|^{2p}}{2}
    - \left(\frac{|A|^p + |A^*|^p}{2}\right)^2\right)\right\|.$$ -/
theorem theorem_2_6 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ} (hp : 1 ≤ p) :
    A.numericalRadius ^ (2 * p) ≤
      ‖(1 - t) • ((A†).modulus ^ (2 * p)) + t • (A.modulus ^ (2 * p)) -
        (2 * min t (1 - t)) •
          ((1 / 2 : ℝ) • (A.modulus ^ (2 * p) + (A†).modulus ^ (2 * p)) -
            ((1 / 2 : ℝ) • (A.modulus ^ p + (A†).modulus ^ p)) ^ 2)‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h2p_pos : 0 < 2 * p := by positivity
  have hA_nn : 0 ≤ A.modulus := nonneg_iff_isPositive.mpr (isPositive_modulus A)
  have hAs_nn : 0 ≤ (A†).modulus := nonneg_iff_isPositive.mpr (isPositive_modulus (A†))
  set r : ℝ := min t (1 - t)
  set M : E →L[ℂ] E := (1 / 2 : ℝ) • (A.modulus ^ p + (A†).modulus ^ p)
  set T : E →L[ℂ] E :=
    (1 - t) • ((A†).modulus ^ (2 * p)) + t • (A.modulus ^ (2 * p)) -
      (2 * r) • ((1 / 2 : ℝ) • (A.modulus ^ (2 * p) + (A†).modulus ^ (2 * p)) - M ^ 2)
  have hM_nn : 0 ≤ M := smul_nonneg (by positivity) (add_nonneg CFC.rpow_nonneg CFC.rpow_nonneg)
  have hr_nn : 0 ≤ r := le_min ht.1 (sub_nonneg.mpr ht.2)
  have hunit_bound : ∀ x : E, ‖x‖ = 1 → ‖⟪x, A x⟫_ℂ‖ ^ (2 * p) ≤ ‖T‖ := by
    intro x hx
    have hx_inner : RCLike.re ⟪x, x⟫_ℂ = 1 := by
      rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hx, one_pow]
    have hdrag := lemma_1_1_lower (convexOn_re_inner_rpow_modulus_mul A hp_pos.le x)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ht
    rw [show (1 - t) * (0 : ℝ) + t * 1 = t by ring, show ((0 : ℝ) + 1) / 2 = 1 / 2 by ring,
      mul_zero, sub_zero, mul_one, sub_self, mul_zero, CFC.rpow_zero _ hA_nn,
      CFC.rpow_zero _ hAs_nn, show 2 * p * (1 / 2 : ℝ) = p by ring,
      show 2 * p * (1 - 1 / 2 : ℝ) = p by ring] at hdrag
    have h1x : RCLike.re ⟪(1 : E →L[ℂ] E) x, x⟫_ℂ = 1 := hx_inner
    rw [h1x, one_mul, mul_one] at hdrag
    have hamgm : RCLike.re ⟪(A.modulus ^ p) x, x⟫_ℂ * RCLike.re ⟪((A†).modulus ^ p) x, x⟫_ℂ ≤
        (RCLike.re ⟪M x, x⟫_ℂ) ^ 2 := by
      have hM_in : RCLike.re ⟪M x, x⟫_ℂ =
          (RCLike.re ⟪(A.modulus ^ p) x, x⟫_ℂ + RCLike.re ⟪((A†).modulus ^ p) x, x⟫_ℂ) / 2 := by
        simp only [M, re_inner_real_smul_left, add_apply, inner_add_left, map_add]; ring
      rw [hM_in]; nlinarith [sq_nonneg (RCLike.re ⟪(A.modulus ^ p) x, x⟫_ℂ -
        RCLike.re ⟪((A†).modulus ^ p) x, x⟫_ℂ)]
    have hhm_M : (RCLike.re ⟪M x, x⟫_ℂ) ^ 2 ≤ RCLike.re ⟪(M ^ 2) x, x⟫_ℂ := by
      rw [inner_re_symm (M x) x, inner_re_symm ((M ^ 2) x) x]
      exact re_inner_pow_le hM_nn (n := 2) (by norm_num) hx
    have hT_inner : RCLike.re ⟪T x, x⟫_ℂ =
        (1 - t) * RCLike.re ⟪((A†).modulus ^ (2 * p)) x, x⟫_ℂ +
        t * RCLike.re ⟪(A.modulus ^ (2 * p)) x, x⟫_ℂ -
        (2 * r) * ((RCLike.re ⟪(A.modulus ^ (2 * p)) x, x⟫_ℂ +
          RCLike.re ⟪((A†).modulus ^ (2 * p)) x, x⟫_ℂ) / 2 - RCLike.re ⟪(M ^ 2) x, x⟫_ℂ) := by
      simp only [T, sub_apply, add_apply, inner_sub_left, inner_add_left, map_sub, map_add,
        re_inner_real_smul_left]; ring
    have hft_le_T : RCLike.re ⟪(A.modulus ^ (2 * p * t)) x, x⟫_ℂ *
        RCLike.re ⟪((A†).modulus ^ (2 * p * (1 - t))) x, x⟫_ℂ ≤ RCLike.re ⟪T x, x⟫_ℂ := by
      have hmid_le := hamgm.trans hhm_M; rw [hT_inner]; nlinarith
    have hkato_p := Real.rpow_le_rpow (sq_nonneg _)
      (norm_inner_sq_le_re_inner_rpow_modulus_mul A ht x x) hp_pos.le
    have hlhs_eq : (‖⟪A x, x⟫_ℂ‖ ^ 2) ^ p = ‖⟪x, A x⟫_ℂ‖ ^ (2 * p) := by
      rw [norm_inner_symm, ← Real.rpow_natCast ‖⟪x, A x⟫_ℂ‖ 2,
        ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
    have hhm1 : (RCLike.re ⟪(A.modulus ^ (2 * t)) x, x⟫_ℂ) ^ p ≤
        RCLike.re ⟪(A.modulus ^ (2 * p * t)) x, x⟫_ℂ := by
      simpa only [show 2 * t * p = 2 * p * t by ring] using
        re_inner_rpow_mul_le hA_nn (s := 2 * t) (by linarith [ht.1]) hp hx
    have hhm2 : (RCLike.re ⟪((A†).modulus ^ (2 * (1 - t))) x, x⟫_ℂ) ^ p ≤
        RCLike.re ⟪((A†).modulus ^ (2 * p * (1 - t))) x, x⟫_ℂ := by
      simpa only [show 2 * (1 - t) * p = 2 * p * (1 - t) by ring] using
        re_inner_rpow_mul_le hAs_nn (s := 2 * (1 - t)) (by linarith [ht.2]) hp hx
    have hu_nn := re_inner_rpow_nonneg A.modulus (2 * t) x
    have hv_nn := re_inner_rpow_nonneg (A†).modulus (2 * (1 - t)) x
    have hprod_le : ‖⟪x, A x⟫_ℂ‖ ^ (2 * p) ≤
        RCLike.re ⟪(A.modulus ^ (2 * p * t)) x, x⟫_ℂ *
          RCLike.re ⟪((A†).modulus ^ (2 * p * (1 - t))) x, x⟫_ℂ := by
      rw [← hlhs_eq]; refine hkato_p.trans ?_
      rw [Real.mul_rpow hu_nn hv_nn]
      exact mul_le_mul hhm1 hhm2 (Real.rpow_nonneg hv_nn p) (re_inner_rpow_nonneg _ _ x)
    exact hprod_le.trans (hft_le_T.trans (re_inner_le_opNorm_of_norm_one T hx))
  have hw_le : A.numericalRadius ≤ ‖T‖ ^ (1 / (2 * p)) := by
    refine (numericalRadius_le_iff (Real.rpow_nonneg (norm_nonneg T) _)).mpr fun x hx ↦ ?_
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hunit_bound x hx)
      (by positivity : (0 : ℝ) ≤ 1 / (2 * p))
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel h2p_pos.ne', Real.rpow_one] at h1
  have hw_pow := Real.rpow_le_rpow (numericalRadius_nonneg A) hw_le h2p_pos.le
  rwa [← Real.rpow_mul (norm_nonneg T), one_div_mul_cancel h2p_pos.ne', Real.rpow_one] at hw_pow

/-- **Refinement over the El-Haddad–Kittaneh bound**: for every bounded linear operator
$A \in \mathcal{B}(\mathcal{H})$, $t \in [0, 1]$, and $p \ge 0$, the subtracted correction term
in Theorem 2.6 is positive (`0 ≤ ((1/2) • (|A|^p - |A*|^p))^2`), the resulting operator inside
the norm is positive, and its operator norm is bounded above by the El-Haddad–Kittaneh norm
$\|(1 - t) |A^*|^{2p} + t |A|^{2p}\|$. -/
theorem theorem_2_6_refines_el_haddad_kittaneh {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {p : ℝ} (hp : 0 ≤ p) :
    ‖(1 - t) • ((A†).modulus ^ (2 * p)) + t • (A.modulus ^ (2 * p)) -
        (2 * min t (1 - t)) •
          ((1 / 2 : ℝ) • (A.modulus ^ (2 * p) + (A†).modulus ^ (2 * p)) -
            ((1 / 2 : ℝ) • (A.modulus ^ p + (A†).modulus ^ p)) ^ 2)‖ ≤
      ‖(1 - t) • ((A†).modulus ^ (2 * p)) + t • (A.modulus ^ (2 * p))‖ := by
  have hA_nn : 0 ≤ A.modulus := nonneg_iff_isPositive.mpr (isPositive_modulus A)
  have hAs_nn : 0 ≤ (A†).modulus := nonneg_iff_isPositive.mpr (isPositive_modulus (A†))
  set X : E →L[ℂ] E := A.modulus ^ p
  set Y : E →L[ℂ] E := (A†).modulus ^ p
  have hX_sq : A.modulus ^ (2 * p) = X ^ 2 := by
    rw [show (2 * p : ℝ) = p + p by ring, rpow_add_of_nonneg hA_nn hp hp, sq]; rfl
  have hY_sq : (A†).modulus ^ (2 * p) = Y ^ 2 := by
    rw [show (2 * p : ℝ) = p + p by ring, rpow_add_of_nonneg hAs_nn hp hp, sq]; rfl
  have hX_sa : IsSelfAdjoint X := (nonneg_iff_isPositive.mp (CFC.rpow_nonneg : 0 ≤ X)).isSelfAdjoint
  have hY_sa : IsSelfAdjoint Y := (nonneg_iff_isPositive.mp (CFC.rpow_nonneg : 0 ≤ Y)).isSelfAdjoint
  have hM_nn : 0 ≤ ((1 / 2 : ℝ) • (X + Y)) ^ 2 :=
    sq_nonneg_of_isSelfAdjoint (isSelfAdjoint_smul_real (1 / 2 : ℝ) (hX_sa.add hY_sa))
  have hD_nn : 0 ≤ (1 / 2 : ℝ) • (A.modulus ^ (2 * p) + (A†).modulus ^ (2 * p)) -
      ((1 / 2 : ℝ) • (X + Y)) ^ 2 := by
    rw [hX_sq, hY_sq, show (1 / 2 : ℝ) • (X ^ 2 + Y ^ 2) - ((1 / 2 : ℝ) • (X + Y)) ^ 2 =
      ((1 / 2 : ℝ) • (X - Y)) ^ 2 by
      simp only [sq, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]; module]
    exact sq_nonneg_of_isSelfAdjoint (isSelfAdjoint_smul_real (1 / 2 : ℝ) (hX_sa.sub hY_sa))
  have hr_nn : 0 ≤ 2 * min t (1 - t) :=
    mul_nonneg zero_le_two (le_min ht.1 (sub_nonneg.mpr ht.2))
  set S : E →L[ℂ] E :=
    (1 - t) • ((A†).modulus ^ (2 * p)) + t • (A.modulus ^ (2 * p)) -
      (2 * min t (1 - t)) •
        ((1 / 2 : ℝ) • (A.modulus ^ (2 * p) + (A†).modulus ^ (2 * p)) -
          ((1 / 2 : ℝ) • (X + Y)) ^ 2)
  have hS_nn : 0 ≤ S := by
    rcases le_total t (1 / 2 : ℝ) with hle | hge
    · rw [show S = (1 - 2 * t) • ((A†).modulus ^ (2 * p)) +
          (2 * t) • (((1 / 2 : ℝ) • (X + Y)) ^ 2) by
        simp only [S, min_eq_left (by linarith : t ≤ 1 - t)]; module]
      exact add_nonneg (smul_nonneg (by linarith) CFC.rpow_nonneg)
        (smul_nonneg (by linarith [ht.1]) hM_nn)
    · rw [show S = (2 * t - 1) • (A.modulus ^ (2 * p)) +
          (2 * (1 - t)) • (((1 / 2 : ℝ) • (X + Y)) ^ 2) by
        simp only [S, min_eq_right (by linarith : 1 - t ≤ t)]; module]
      exact add_nonneg (smul_nonneg (by linarith) CFC.rpow_nonneg)
        (smul_nonneg (by linarith [ht.2]) hM_nn)
  exact opNorm_le_of_nonneg_le hS_nn (sub_le_self _ (smul_nonneg hr_nn hD_nn))

/-- **El-Haddad–Kittaneh numerical radius power bound**: for any bounded linear operator
$A \in \mathcal{B}(\mathcal{H})$, $t \in [0, 1]$, and $p \ge 1$,
$$\omega^{2p}(A) \le \left\|(1 - t) |A^*|^{2p} + t |A|^{2p}\right\|.$$ -/
theorem el_haddad_kittaneh_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ} (hp : 1 ≤ p) :
    A.numericalRadius ^ (2 * p) ≤
      ‖(1 - t) • ((A†).modulus ^ (2 * p)) + t • (A.modulus ^ (2 * p))‖ :=
  (theorem_2_6 A ht hp).trans
    (theorem_2_6_refines_el_haddad_kittaneh A ht (zero_le_one.trans hp))

/-! ### Remark 2.2: Specialization at `t = 1 / 2` and Kittaneh's inequality -/

/-- **Remark 2.2 (general power $p \ge 1$)**: setting $t = 1 / 2$ in Theorem 2.6 yields
$$\omega^{2p}(A) \le \left\|\left(\frac{|A|^p + |A^*|^p}{2}\right)^2\right\|
  \quad\text{and}\quad
  \omega^p(A) \le \frac{1}{2} \left\||A|^p + |A^*|^p\right\|.$$ -/
theorem remark_2_2_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) {p : ℝ} (hp : 1 ≤ p) :
    A.numericalRadius ^ (2 * p) ≤
        ‖((1 / 2 : ℝ) • (A.modulus ^ p + (A†).modulus ^ p)) ^ 2‖ ∧
      A.numericalRadius ^ p ≤ (1 / 2 : ℝ) * ‖A.modulus ^ p + (A†).modulus ^ p‖ := by
  have h1 := theorem_2_6 A (t := 1 / 2) (by constructor <;> norm_num) hp
  rw [show (1 - (1 / 2 : ℝ)) • ((A†).modulus ^ (2 * p)) + (1 / 2 : ℝ) • (A.modulus ^ (2 * p)) -
        (2 * min (1 / 2 : ℝ) (1 - 1 / 2)) •
          ((1 / 2 : ℝ) • (A.modulus ^ (2 * p) + (A†).modulus ^ (2 * p)) -
            ((1 / 2 : ℝ) • (A.modulus ^ p + (A†).modulus ^ p)) ^ 2) =
      ((1 / 2 : ℝ) • (A.modulus ^ p + (A†).modulus ^ p)) ^ 2 by
    rw [show min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 by norm_num]; module] at h1
  refine ⟨h1, ?_⟩
  have hnorm_sq : ‖((1 / 2 : ℝ) • (A.modulus ^ p + (A†).modulus ^ p)) ^ 2‖ ≤
      ((1 / 2 : ℝ) * ‖A.modulus ^ p + (A†).modulus ^ p‖) ^ 2 := by
    rw [sq, sq]; refine (norm_mul_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hwp_sq : (A.numericalRadius ^ p) ^ 2 = A.numericalRadius ^ (2 * p) := by
    rw [← Real.rpow_natCast (A.numericalRadius ^ p) 2,
      ← Real.rpow_mul (numericalRadius_nonneg A), Nat.cast_ofNat, mul_comm]
  have hsq := hwp_sq.trans_le (h1.trans hnorm_sq)
  have hrhs_nn : 0 ≤ (1 / 2 : ℝ) * ‖A.modulus ^ p + (A†).modulus ^ p‖ := by positivity
  nlinarith [Real.rpow_nonneg (numericalRadius_nonneg A) p]

/-- **Remark 2.2 (Kittaneh's inequality)**: setting $t = 1 / 2$ and $p = 1$ in Theorem 2.6
recovers Kittaneh's numerical radius bound
$$\omega(A) \le \frac{1}{2} \left\||A^*| + |A|\right\|.$$ -/
theorem remark_2_2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) :
    A.numericalRadius ≤ (1 / 2 : ℝ) * ‖(A†).modulus + A.modulus‖ := by
  have h := (remark_2_2_pow A (p := 1) le_rfl).2
  rwa [Real.rpow_one, CFC.rpow_one _ (nonneg_iff_isPositive.mpr (isPositive_modulus A)),
    CFC.rpow_one _ (nonneg_iff_isPositive.mpr (isPositive_modulus (A†))), add_comm] at h

/-! ### Non-vacuity and strict-refinement witness on `EuclideanSpace ℂ (Fin 2)` -/

/-- **Non-vacuity, exact sharpness, and strict-refinement witness**: on
`EuclideanSpace ℂ (Fin 2)`, the non-normal Jordan shift $A = e_0 \otimes e_1^*$ satisfies
$A \ne 0$, $A^* A \ne A A^*$, exact equality in Theorem 2.6 at $t = 1 / 2, p = 1$
($\omega(A)^2 = 1 / 4$), and strict improvement over the El-Haddad–Kittaneh bound
($1 / 4 < 1 / 2$). -/
theorem exists_theorem_2_6_sharp_and_strict_refinement :
    ∃ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      A ≠ 0 ∧ A† ∘L A ≠ A ∘L A† ∧
        A.numericalRadius ^ (2 * (1 : ℝ)) =
          ‖(1 - (1 / 2 : ℝ)) • ((A†).modulus ^ (2 * (1 : ℝ))) +
            (1 / 2 : ℝ) • (A.modulus ^ (2 * (1 : ℝ))) -
            (2 * min (1 / 2 : ℝ) (1 - 1 / 2)) •
              ((1 / 2 : ℝ) • (A.modulus ^ (2 * (1 : ℝ)) + (A†).modulus ^ (2 * (1 : ℝ))) -
                ((1 / 2 : ℝ) • (A.modulus ^ (1 : ℝ) + (A†).modulus ^ (1 : ℝ))) ^ 2)‖ ∧
        ‖(1 - (1 / 2 : ℝ)) • ((A†).modulus ^ (2 * (1 : ℝ))) +
            (1 / 2 : ℝ) • (A.modulus ^ (2 * (1 : ℝ))) -
            (2 * min (1 / 2 : ℝ) (1 - 1 / 2)) •
              ((1 / 2 : ℝ) • (A.modulus ^ (2 * (1 : ℝ)) + (A†).modulus ^ (2 * (1 : ℝ))) -
                ((1 / 2 : ℝ) • (A.modulus ^ (1 : ℝ) + (A†).modulus ^ (1 : ℝ))) ^ 2)‖ <
          ‖(1 - (1 / 2 : ℝ)) • ((A†).modulus ^ (2 * (1 : ℝ))) +
            (1 / 2 : ℝ) • (A.modulus ^ (2 * (1 : ℝ)))‖ := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := jordanShiftFinTwo
  let P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  let P₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₁ e₁
  have he₀ : ∀ x : EuclideanSpace ℂ (Fin 2), ⟪e₀, x⟫_ℂ = x.ofLp 0 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e₀]
  have he₁ : ∀ x : EuclideanSpace ℂ (Fin 2), ⟪e₁, x⟫_ℂ = x.ofLp 1 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e₁]
  have hP₁_sq : P₁ ∘L P₁ = P₁ := by
    ext x i; fin_cases i <;> simp [P₁, InnerProductSpace.rankOne_apply, he₁, e₁]
  have hP₀_sq : P₀ ∘L P₀ = P₀ := by
    ext x i; fin_cases i <;> simp [P₀, InnerProductSpace.rankOne_apply, he₀, e₀]
  have hAtA : A† ∘L A = P₁ := by
    ext x i; fin_cases i <;>
      simp [A, jordanShiftFinTwo_def, P₁, InnerProductSpace.rankOne_apply, he₁, e₁]
  have hAAt : A ∘L A† = P₀ := by
    ext x i; fin_cases i <;>
      simp [A, jordanShiftFinTwo_def, P₀, InnerProductSpace.rankOne_apply, he₀, e₀]
  have hmodA : P₁ = A.modulus :=
    eq_modulus_iff.mpr ⟨InnerProductSpace.isPositive_rankOne_self e₁, hP₁_sq.trans hAtA.symm⟩
  have hmodAs : P₀ = (A†).modulus := eq_modulus_iff.mpr
    ⟨InnerProductSpace.isPositive_rankOne_self e₀, by
      rw [adjoint_adjoint]; exact hP₀_sq.trans hAAt.symm⟩
  have hsum_one : P₀ + P₁ = (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    ext x i; fin_cases i <;> simp [P₀, P₁, InnerProductSpace.rankOne_apply, he₀, he₁, e₀, e₁]
  have hP₁_nn : 0 ≤ P₁ := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₁)
  have hP₀_nn : 0 ≤ P₀ := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hP₁_rpow2 : P₁ ^ (2 * (1 : ℝ)) = P₁ := by
    rw [mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast P₁ 2 hP₁_nn, sq]
    exact hP₁_sq
  have hP₀_rpow2 : P₀ ^ (2 * (1 : ℝ)) = P₀ := by
    rw [mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast P₀ 2 hP₀_nn, sq]
    exact hP₀_sq
  have hnonnormal : A† ∘L A ≠ A ∘L A† := by
    rw [hAtA, hAAt]; intro h
    have hv := congrArg (fun S : _ →L[ℂ] _ ↦ (S e₀).ofLp 0) h
    simp [P₀, P₁, InnerProductSpace.rankOne_apply, he₁, e₀, e₁] at hv
  have hT_eq :
      (1 - (1 / 2 : ℝ)) • ((A†).modulus ^ (2 * (1 : ℝ))) +
        (1 / 2 : ℝ) • (A.modulus ^ (2 * (1 : ℝ))) -
        (2 * min (1 / 2 : ℝ) (1 - 1 / 2)) •
          ((1 / 2 : ℝ) • (A.modulus ^ (2 * (1 : ℝ)) + (A†).modulus ^ (2 * (1 : ℝ))) -
            ((1 / 2 : ℝ) • (A.modulus ^ (1 : ℝ) + (A†).modulus ^ (1 : ℝ))) ^ 2) =
      (1 / 4 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [show min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 by norm_num, ← hmodA, ← hmodAs,
      CFC.rpow_one P₁ hP₁_nn, CFC.rpow_one P₀ hP₀_nn, add_comm P₁ P₀, hsum_one]
    rw [show (1 - (1 / 2 : ℝ)) • (P₀ ^ (2 * (1 : ℝ))) + (1 / 2 : ℝ) • (P₁ ^ (2 * (1 : ℝ))) -
          (2 * (1 / 2 : ℝ)) • ((1 / 2 : ℝ) • (P₁ ^ (2 * (1 : ℝ)) + P₀ ^ (2 * (1 : ℝ))) -
            ((1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ^ 2) =
        ((1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ^ 2 by
      module, sq, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one]
    norm_num
  have hEK_eq :
      (1 - (1 / 2 : ℝ)) • ((A†).modulus ^ (2 * (1 : ℝ))) +
        (1 / 2 : ℝ) • (A.modulus ^ (2 * (1 : ℝ))) =
      (1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [← hmodA, ← hmodAs, hP₀_rpow2, hP₁_rpow2,
      show (1 - (1 / 2 : ℝ)) • P₀ + (1 / 2 : ℝ) • P₁ = (1 / 2 : ℝ) • (P₀ + P₁) by module, hsum_one]
  refine ⟨A, jordanShiftFinTwo_ne_zero, hnonnormal, ?_, ?_⟩
  · rw [hT_eq, norm_smul, Real.norm_of_nonneg (by positivity), norm_one, mul_one,
      show A.numericalRadius = 1 / 2 from numericalRadius_jordanShiftFinTwo]; norm_num
  · rw [hT_eq, hEK_eq, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), norm_one]; norm_num

end Papers.arxiv_2104_12931

end
