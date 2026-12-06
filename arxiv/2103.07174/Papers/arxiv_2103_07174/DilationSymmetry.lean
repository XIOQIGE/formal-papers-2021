module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Zhang, Zhiqing Han, "Normalized
   ground states for Kirchhoff equations in R3 with a critical nonlinearity", arXiv:2103.07174,
   https://arxiv.org/abs/2103.07174, DOI: https://doi.org/10.1063/5.0067520. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07174.VariationalCalculus

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Dilation Chain Rule and $O(3)$ Orthogonal Symmetry on $H^1(\mathbb{R}^3)$

Establishes the inverse fiber dilation map, the explicit dilation chain rule for $I'(u, s)$ along
horizontal and vertical directions, isometric $O(3)$ equivariance on $H^1(\mathbb{R}^3)$ and
$\mathbb{H} = H^1(\mathbb{R}^3) \times \mathbb{R}$, and orthogonal-projection norm transfer from
radial tangent directions to full tangent spaces.

## Main declarations

* `invFiberMap`, `auxiliaryFunctionalIDeriv_invFiberMap_zero`,
  `auxiliaryFunctionalIDeriv_zero_one`: inverse fiber map and explicit dilation chain rule.
* `o3Action`, `o3ProdAction`, `radialSubmodule_eq_isometricFixedSubspace`: isometric $O(3)$
  actions and fixed-point subspace identification.
* `radialProj`, `auxTangentProj`, `kirchhoffEnergyDeriv_radialProj_eq`,
  `auxiliaryFunctionalIDeriv_auxTangentProj_eq`, `abs_kirchhoffEnergyDeriv_le_of_radial`,
  `abs_auxiliaryFunctionalIDeriv_le_of_radial`: orthogonal projections and tangent norm transfer.

## Source correspondence

Corresponds to `main.tex`:
* Section 3, Proof of Proposition 3.5 (`ll. 355-394`): `I'(u, s)(0, 1) = P(H(u, s))` and
  `I'(u, s)(\hat{h}, 0) = E'(H(u, s))(h)`.
* Section 2 (`l. 173`): natural constraint $H_r^1(\mathbb{R}^3) \cap S(c)$ via $O(3)$ symmetric
  criticality.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_07174

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma ae_eq_top_iff {F : Type*} {f g : R3 → F} :
    (f =ᵐ[(volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3)] g) ↔ (f =ᵐ[volume] g) := by
  simp only [Opens.coe_top, Measure.restrict_univ]

/-! ### Inverse fiber map and explicit dilation chain rule -/

section DilationChainRule

/-- Inverse fiber dilation $\hat{h}(x) = H(h, -s)(x) = e^{-3s/2} h(e^{-s} x)$. -/
def invFiberMap (h : H1R3) (s : ℝ) : H1R3 := fiberMap h (-s)
theorem invFiberMap_def (h : H1R3) (s : ℝ) : invFiberMap h s = fiberMap h (-s) := by rfl
@[simp, grind =]
theorem fiberMap_invFiberMap (h : H1R3) (s : ℝ) : fiberMap (invFiberMap h s) s = h := by
  rw [invFiberMap_def, fiberMap_add_s, neg_add_cancel, fiberMap_zero_s]
@[simp, grind =]
theorem invFiberMap_fiberMap (h : H1R3) (s : ℝ) : invFiberMap (fiberMap h s) s = h := by
  rw [invFiberMap_def, fiberMap_neg_s_inv]
private lemma inner_eq_of_scaled_norm_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {c : ℝ} {x y x' y' : F}
    (hx : ‖x'‖ ^ 2 = c * ‖x‖ ^ 2) (hy : ‖y'‖ ^ 2 = c * ‖y‖ ^ 2)
    (hxy : ‖x' + y'‖ ^ 2 = c * ‖x + y‖ ^ 2) : ⟪x', y'⟫_ℝ = c * ⟪x, y⟫_ℝ := by
  rw [norm_add_sq_real, norm_add_sq_real, hx, hy] at hxy; linarith
private lemma inner_value_fiberMap_eq (u v : H1R3) (s : ℝ) :
    ⟪TauCeti.W1p.value (fiberMap u s).1, TauCeti.W1p.value (fiberMap v s).1⟫_ℝ =
      ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value v.1⟫_ℝ := by
  simpa only [one_mul] using inner_eq_of_scaled_norm_sq (c := 1)
    (by rw [one_mul, ← l2NormSq_def, fiberMap_l2NormSq, l2NormSq_def])
    (by rw [one_mul, ← l2NormSq_def, fiberMap_l2NormSq, l2NormSq_def])
    (by rw [one_mul, ← TauCeti.W1p.value_add, ← Submodule.coe_add, ← fiberMap_add_u,
      ← l2NormSq_def, fiberMap_l2NormSq, l2NormSq_def, Submodule.coe_add, TauCeti.W1p.value_add])
private lemma inner_gradient_fiberMap_eq (u v : H1R3) (s : ℝ) :
    ⟪TauCeti.W1p.gradient (fiberMap u s).1, TauCeti.W1p.gradient (fiberMap v s).1⟫_ℝ =
      Real.exp (2 * s) * ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient v.1⟫_ℝ :=
  inner_eq_of_scaled_norm_sq (c := Real.exp (2 * s))
    (by rw [← gradNormSq_def, fiberMap_gradNormSq, gradNormSq_def])
    (by rw [← gradNormSq_def, fiberMap_gradNormSq, gradNormSq_def])
    (by rw [← TauCeti.W1p.gradient_add, ← Submodule.coe_add, ← fiberMap_add_u,
      ← gradNormSq_def, fiberMap_gradNormSq, gradNormSq_def, Submodule.coe_add,
      TauCeti.W1p.gradient_add])
theorem invFiberMap_mem_tangentSpace_iff {u h : H1R3} {s : ℝ} :
    invFiberMap h s ∈ tangentSpace u ↔ h ∈ tangentSpace (fiberMap u s) := by
  rw [mem_tangentSpace_iff, mem_tangentSpace_iff]
  have heq : ⟪TauCeti.W1p.value (fiberMap u s).1, TauCeti.W1p.value h.1⟫_ℝ =
      ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value (invFiberMap h s).1⟫_ℝ := by
    conv_lhs => rw [← fiberMap_invFiberMap h s]
    exact inner_value_fiberMap_eq u (invFiberMap h s) s
  rw [heq]
theorem invFiberMap_isRadial_iff {h : H1R3} {s : ℝ} :
    TauCeti.IsRadialW1p (invFiberMap h s).1 ↔ TauCeti.IsRadialW1p h.1 := by
  rw [invFiberMap_def, fiberMap_isRadial_iff]
theorem norm_invFiberMap_sq_le (h : H1R3) (s : ℝ) :
    ‖invFiberMap h s‖ ^ 2 ≤ max 1 (Real.exp (-2 * s)) * ‖h‖ ^ 2 := by
  rw [invFiberMap_def, norm_sq_eq_l2NormSq_add_gradNormSq, fiberMap_l2NormSq,
    fiberMap_gradNormSq, norm_sq_eq_l2NormSq_add_gradNormSq, show 2 * (-s) = -2 * s by ring]
  nlinarith [le_max_left (1 : ℝ) (Real.exp (-2 * s)), le_max_right (1 : ℝ) (Real.exp (-2 * s)),
    l2NormSq_nonneg h, gradNormSq_nonneg h]
private lemma lpIntegralDeriv_fiberMap_invFiberMap {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6)
    (u h : H1R3) (s : ℝ) :
    lpIntegralDeriv p (fiberMap u s) h =
      Real.exp (p * betaP p * s) * lpIntegralDeriv p u (invFiberMap h s) := by
  have hp0 : p ≠ 0 := by linarith
  let uf : R3 → ℝ := TauCeti.W1p.value u.1
  let vuf : R3 → ℝ := TauCeti.W1p.value (fiberMap u s).1
  let hf : R3 → ℝ := TauCeti.W1p.value h.1
  let ihf : R3 → ℝ := TauCeti.W1p.value (invFiberMap h s).1
  have hh : hf =ᵐ[volume] fun x ↦ Real.exp (3 * s / 2) * ihf (Real.exp s • x) := by
    have h1 := fiberMap_value_ae (invFiberMap h s) s
    rwa [fiberMap_invFiberMap] at h1
  have hae : (fun x : R3 ↦ |vuf x| ^ (p - 2) * vuf x * hf x) =ᵐ[volume]
      fun x ↦ Real.exp (3 * p * s / 2) *
        (|uf (Real.exp s • x)| ^ (p - 2) * uf (Real.exp s • x) * ihf (Real.exp s • x)) := by
    filter_upwards [fiberMap_value_ae u s, hh] with x hux hhx
    change vuf x = Real.exp (3 * s / 2) * uf (Real.exp s • x) at hux
    rw [hux, hhx, abs_mul, abs_of_pos (Real.exp_pos _),
      Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _)]
    have hexp : Real.exp (3 * s / 2) ^ (p - 2) * Real.exp (3 * s / 2) * Real.exp (3 * s / 2) =
        Real.exp (3 * p * s / 2) := by
      rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (3 * s / 2) ^ (p - 2) * |uf (Real.exp s • x)| ^ (p - 2) *
          (Real.exp (3 * s / 2) * uf (Real.exp s • x)) *
          (Real.exp (3 * s / 2) * ihf (Real.exp s • x))
        = (Real.exp (3 * s / 2) ^ (p - 2) * Real.exp (3 * s / 2) * Real.exp (3 * s / 2)) *
          (|uf (Real.exp s • x)| ^ (p - 2) * uf (Real.exp s • x) * ihf (Real.exp s • x)) := by ring
      _ = _ := by rw [hexp]
  have hint_eq : (∫ x : R3, |vuf x| ^ (p - 2) * vuf x * hf x) =
      Real.exp (p * betaP p * s) * ∫ x : R3, |uf x| ^ (p - 2) * uf x * ihf x := by
    rw [integral_congr_ae hae, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume
        (fun x : R3 ↦ |uf x| ^ (p - 2) * uf x * ihf x) (Real.exp s) (hR := (Real.exp_pos s).le),
      finrank_euclideanSpace_fin, smul_eq_mul, ← Real.rpow_natCast (Real.exp s) 3, ← Real.exp_mul,
      Nat.cast_ofNat, ← Real.exp_neg, ← mul_assoc, ← Real.exp_add]
    congr 2; rw [betaP_def]; field_simp [hp0]; ring
  have hl1 : lpIntegralDeriv p (fiberMap u s) h =
      p * ∫ x : R3, |vuf x| ^ (p - 2) * vuf x * hf x := lpIntegralDeriv_apply hp2 hp6 _ _
  have hl2 : lpIntegralDeriv p u (invFiberMap h s) =
      p * ∫ x : R3, |uf x| ^ (p - 2) * uf x * ihf x := lpIntegralDeriv_apply hp2 hp6 _ _
  rw [hl1, hl2, hint_eq]; ring
/-- Explicit dilation chain rule (Section 3, Proof of Proposition 3.5):
$I'(u, s)(\hat{h}, 0) = E'(H(u, s))(h)$ for $\hat{h} = H(h, -s)$. -/
theorem auxiliaryFunctionalIDeriv_invFiberMap_zero (a b p : ℝ) (u h : H1R3) (s : ℝ) :
    auxiliaryFunctionalIDeriv a b p (WithLp.toLp 2 (u, s)) (WithLp.toLp 2 (invFiberMap h s, 0)) =
      kirchhoffEnergyDeriv a b p (fiberMap u s) h := by
  let z : ProductH := WithLp.toLp 2 (u, s)
  let w : ProductH := WithLp.toLp 2 (invFiberMap h s, 0)
  have lhs_eq : auxiliaryFunctionalIDeriv a b p z w =
      (a / 2 * Real.exp (2 * s) + b / 2 * Real.exp (4 * s) * gradNormSq u) *
        gradNormSqDeriv u (invFiberMap h s) -
      (Real.exp (p * betaP p * s) / p) * lpIntegralDeriv p u (invFiberMap h s) -
      (Real.exp (6 * s) / 6) * lpIntegralDeriv 6 u (invFiberMap h s) := by
    have hev := auxiliaryFunctionalIDeriv_apply a b p z w
    change auxiliaryFunctionalIDeriv a b p z w =
      (a * Real.exp (2 * s) * gradNormSq u + b * Real.exp (4 * s) * (gradNormSq u) ^ 2 -
        betaP p * Real.exp (p * betaP p * s) * lpIntegral p u -
        Real.exp (6 * s) * lpIntegral 6 u) * (0 : ℝ) +
      (a / 2 * Real.exp (2 * s) + b / 2 * Real.exp (4 * s) * gradNormSq u) *
        gradNormSqDeriv u (invFiberMap h s) -
      (Real.exp (p * betaP p * s) / p) * lpIntegralDeriv p u (invFiberMap h s) -
      (Real.exp (6 * s) / 6) * lpIntegralDeriv 6 u (invFiberMap h s) at hev
    linarith
  have rhs_eq : kirchhoffEnergyDeriv a b p (fiberMap u s) h =
      (a / 2 + b / 2 * (Real.exp (2 * s) * gradNormSq u)) *
        gradNormSqDeriv (fiberMap u s) h -
      (1 / p) * lpIntegralDeriv p (fiberMap u s) h -
      (1 / 6) * lpIntegralDeriv 6 (fiberMap u s) h := by
    have hd : kirchhoffEnergyDeriv a b p (fiberMap u s) h =
        (a / 2 + b / 2 * gradNormSq (fiberMap u s)) * gradNormSqDeriv (fiberMap u s) h -
          (1 / p) * lpIntegralDeriv p (fiberMap u s) h -
          (1 / 6) * lpIntegralDeriv 6 (fiberMap u s) h := by
      rw [kirchhoffEnergyDeriv_def]
      simp only [sub_apply, smul_apply, smul_eq_mul]
    exact hd.trans (congrArg (fun x ↦
      (a / 2 + b / 2 * x) * gradNormSqDeriv (fiberMap u s) h -
        (1 / p) * lpIntegralDeriv p (fiberMap u s) h -
        (1 / 6) * lpIntegralDeriv 6 (fiberMap u s) h) (fiberMap_gradNormSq u s))
  have hg_eq : gradNormSqDeriv (fiberMap u s) h =
      Real.exp (2 * s) * gradNormSqDeriv u (invFiberMap h s) := by
    rw [gradNormSqDeriv_apply, gradNormSqDeriv_apply]
    have hgrad : ⟪TauCeti.W1p.gradient (fiberMap u s).1, TauCeti.W1p.gradient h.1⟫_ℝ =
        Real.exp (2 * s) * ⟪TauCeti.W1p.gradient u.1,
          TauCeti.W1p.gradient (invFiberMap h s).1⟫_ℝ := by
      conv_lhs => rw [← fiberMap_invFiberMap h s]
      exact inner_gradient_fiberMap_eq u (invFiberMap h s) s
    rw [hgrad]; ring
  have h4 : Real.exp (4 * s) = Real.exp (2 * s) * Real.exp (2 * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have h6_term : (1 / 6) * lpIntegralDeriv 6 (fiberMap u s) h =
      (Real.exp (6 * s) / 6) * lpIntegralDeriv 6 u (invFiberMap h s) := by
    have h6 := lpIntegralDeriv_fiberMap_invFiberMap (by norm_num : (2 : ℝ) ≤ 6) le_rfl u h s
    rw [show (6 : ℝ) * betaP 6 * s = 6 * s by rw [betaP_def]; norm_num] at h6
    exact (congrArg ((1 / 6 : ℝ) * ·) h6).trans (by ring)
  have hp_term : (1 / p) * lpIntegralDeriv p (fiberMap u s) h =
      (Real.exp (p * betaP p * s) / p) * lpIntegralDeriv p u (invFiberMap h s) := by
    by_cases hp : 2 ≤ p ∧ p ≤ 6
    · exact (congrArg ((1 / p) * ·) (lpIntegralDeriv_fiberMap_invFiberMap hp.1 hp.2 u h s)).trans
        (by ring)
    · have z1 : lpIntegralDeriv p (fiberMap u s) h = 0 :=
        (lpIntegralDeriv_def p _ h).trans (ite_eq_right hp)
      have z2 : lpIntegralDeriv p u (invFiberMap h s) = 0 :=
        (lpIntegralDeriv_def p u _).trans (ite_eq_right hp)
      rw [z1, z2, mul_zero, mul_zero]
  have hmain : (a / 2 + b / 2 * (Real.exp (2 * s) * gradNormSq u)) *
      (Real.exp (2 * s) * gradNormSqDeriv u (invFiberMap h s)) =
      (a / 2 * Real.exp (2 * s) + b / 2 * Real.exp (4 * s) * gradNormSq u) *
      gradNormSqDeriv u (invFiberMap h s) := by rw [h4]; ring
  have hrhs2 : kirchhoffEnergyDeriv a b p (fiberMap u s) h =
      (a / 2 * Real.exp (2 * s) + b / 2 * Real.exp (4 * s) * gradNormSq u) *
        gradNormSqDeriv u (invFiberMap h s) -
      (Real.exp (p * betaP p * s) / p) * lpIntegralDeriv p u (invFiberMap h s) -
      (Real.exp (6 * s) / 6) * lpIntegralDeriv 6 u (invFiberMap h s) := by
    have h1 := congrArg (fun x ↦ (a / 2 + b / 2 * (Real.exp (2 * s) * gradNormSq u)) * x) hg_eq
    linarith [rhs_eq, h1, hmain, hp_term, h6_term]
  exact lhs_eq.trans hrhs2.symm
/-- Partial $s$-derivative identity (Section 3, Proof of Proposition 3.5):
$I'(u, s)(0, 1) = P(H(u, s))$. -/
theorem auxiliaryFunctionalIDeriv_zero_one (a b : ℝ) {p : ℝ} (hp : p ≠ 0) (u : H1R3) (s : ℝ) :
    auxiliaryFunctionalIDeriv a b p (WithLp.toLp 2 (u, s)) (WithLp.toLp 2 (0, 1)) =
      kirchhoffP a b p (fiberMap u s) := by
  let z : ProductH := WithLp.toLp 2 (u, s)
  let w : ProductH := WithLp.toLp 2 (0, 1)
  have lhs_eq : auxiliaryFunctionalIDeriv a b p z w =
      a * Real.exp (2 * s) * gradNormSq u +
        b * Real.exp (4 * s) * (gradNormSq u) ^ 2 -
        betaP p * Real.exp (p * betaP p * s) * lpIntegral p u -
        Real.exp (6 * s) * lpIntegral 6 u := by
    have hev := auxiliaryFunctionalIDeriv_apply a b p z w
    change auxiliaryFunctionalIDeriv a b p z w =
      (a * Real.exp (2 * s) * gradNormSq u + b * Real.exp (4 * s) * (gradNormSq u) ^ 2 -
        betaP p * Real.exp (p * betaP p * s) * lpIntegral p u -
        Real.exp (6 * s) * lpIntegral 6 u) * (1 : ℝ) +
      (a / 2 * Real.exp (2 * s) + b / 2 * Real.exp (4 * s) * gradNormSq u) *
        gradNormSqDeriv u 0 -
      (Real.exp (p * betaP p * s) / p) * lpIntegralDeriv p u 0 -
      (Real.exp (6 * s) / 6) * lpIntegralDeriv 6 u 0 at hev
    rw [map_zero, map_zero, map_zero] at hev
    linarith
  change auxiliaryFunctionalIDeriv a b p z w = _
  rw [lhs_eq, kirchhoffP_def, fiberMap_gradNormSq, fiberMap_lpIntegral p u s,
    fiberMap_lpIntegral 6 u s]
  have hp_exp : 3 * (p - 2) / 2 * s = p * betaP p * s := by rw [betaP_def]; field_simp [hp]
  have h6_exp : 3 * ((6 : ℝ) - 2) / 2 * s = 6 * s := by ring
  have h4_exp : (Real.exp (2 * s) * gradNormSq u) ^ 2 =
      Real.exp (4 * s) * (gradNormSq u) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (Real.exp (2 * s)) 2, ← Real.exp_mul]
    congr 2; push_cast; ring
  rw [hp_exp, h6_exp, h4_exp]; ring

end DilationChainRule

/-! ### $O(3)$ equivariance and tangent-space radial transfer -/

section OrthogonalSymmetry

/-- Orthogonal group $O(3)$ action on $H^1(\mathbb{R}^3)$ by linear isometries. -/
def o3Action (Q : R3 ≃ₗᵢ[ℝ] R3) : H1R3 ≃ₗᵢ[ℝ] H1R3 :=
  (h1R3EquivW1p.trans (TauCeti.w1pLinearIsometryEquiv Q)).trans h1R3EquivW1p.symm
theorem o3Action_def (Q : R3 ≃ₗᵢ[ℝ] R3) :
    o3Action Q = (h1R3EquivW1p.trans (TauCeti.w1pLinearIsometryEquiv Q)).trans h1R3EquivW1p.symm :=
  by rfl
@[simp, grind =]
theorem o3Action_coe (Q : R3 ≃ₗᵢ[ℝ] R3) (u : H1R3) :
    (o3Action Q u).1 = TauCeti.w1pLinearIsometryEquiv Q u.1 := by
  simp only [o3Action_def, LinearIsometryEquiv.trans_apply, h1R3EquivW1p_symm_coe,
    h1R3EquivW1p_apply]
@[simp]
theorem o3Action_symm (Q : R3 ≃ₗᵢ[ℝ] R3) : (o3Action Q).symm = o3Action Q.symm := by
  refine LinearIsometryEquiv.ext fun u ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact Subtype.ext (by
    rw [o3Action_coe, o3Action_coe, ← TauCeti.w1pLinearIsometryEquiv_symm,
      LinearIsometryEquiv.apply_symm_apply])
theorem o3Action_value_ae (Q : R3 ≃ₗᵢ[ℝ] R3) (u : H1R3) :
    (TauCeti.W1p.value (o3Action Q u).1 : R3 → ℝ) =ᵐ[volume]
      fun x ↦ TauCeti.W1p.value u.1 (Q x) := by
  rw [o3Action_coe]; exact ae_eq_top_iff.mp (TauCeti.value_w1pLinearIsometryEquiv_ae Q u.1)
theorem o3Action_gradient_ae (Q : R3 ≃ₗᵢ[ℝ] R3) (u : H1R3) :
    (TauCeti.W1p.gradient (o3Action Q u).1 : R3 → R3) =ᵐ[volume]
      fun x ↦ Q.symm (TauCeti.W1p.gradient u.1 (Q x)) := by
  rw [o3Action_coe]; exact ae_eq_top_iff.mp (TauCeti.gradient_w1pLinearIsometryEquiv_ae Q u.1)
theorem radialSubmodule_eq_isometricFixedSubspace :
    radialSubmodule.toSubmodule = TauCeti.isometricFixedSubspace o3Action := by
  ext u
  rw [ClosedSubmodule.mem_toSubmodule_iff, mem_radialSubmodule_iff,
    TauCeti.isRadialW1p_def, TauCeti.mem_isometricFixedSubspace_iff]
  refine forall_congr' fun Q ↦ ?_
  rw [← TauCeti.w1pLinearIsometryEquiv_def Q u.1, ← o3Action_coe Q u]
  exact Subtype.ext_iff.symm
/-- Orthogonal group $O(3)$ action on $\mathbb{H} = H^1(\mathbb{R}^3) \times \mathbb{R}$. -/
def o3ProdAction (Q : R3 ≃ₗᵢ[ℝ] R3) : ProductH ≃ₗᵢ[ℝ] ProductH where
  toFun z := WithLp.toLp 2 (o3Action Q z.fst, z.snd)
  invFun z := WithLp.toLp 2 ((o3Action Q).symm z.fst, z.snd)
  left_inv z := by
    rw [WithLp.ext_iff]; exact Prod.ext ((o3Action Q).symm_apply_apply z.fst) rfl
  right_inv z := by
    rw [WithLp.ext_iff]; exact Prod.ext ((o3Action Q).apply_symm_apply z.fst) rfl
  map_add' z₁ z₂ := by rw [WithLp.ext_iff]; exact Prod.ext (by simp) rfl
  map_smul' c z := by rw [WithLp.ext_iff]; exact Prod.ext (by simp) rfl
  norm_map' z := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    have h1 := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (o3Action Q z.fst, z.snd))
    have h2 := WithLp.prod_norm_sq_eq_of_L2 z
    have hf : (WithLp.toLp 2 (o3Action Q z.fst, z.snd)).fst = o3Action Q z.fst := rfl
    have hs : (WithLp.toLp 2 (o3Action Q z.fst, z.snd)).snd = z.snd := rfl
    rw [hf, hs, (o3Action Q).norm_map] at h1
    exact h1.trans h2.symm
theorem o3ProdAction_def (Q : R3 ≃ₗᵢ[ℝ] R3) (z : ProductH) :
    o3ProdAction Q z = WithLp.toLp 2 (o3Action Q z.fst, z.snd) := by rfl
@[simp, grind =]
theorem o3ProdAction_fst (Q : R3 ≃ₗᵢ[ℝ] R3) (z : ProductH) :
    (o3ProdAction Q z).fst = o3Action Q z.fst := by rfl
@[simp, grind =]
theorem o3ProdAction_snd (Q : R3 ≃ₗᵢ[ℝ] R3) (z : ProductH) :
    (o3ProdAction Q z).snd = z.snd := by rfl
@[simp]
theorem o3ProdAction_symm (Q : R3 ≃ₗᵢ[ℝ] R3) : (o3ProdAction Q).symm = o3ProdAction Q.symm := by
  refine LinearIsometryEquiv.ext fun z ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq, WithLp.ext_iff]
  refine Prod.ext ?_ rfl
  change z.fst = (o3ProdAction Q (o3ProdAction Q.symm z)).fst
  rw [o3ProdAction_fst, o3ProdAction_fst, ← o3Action_symm, (o3Action Q).apply_symm_apply]
@[simp, grind =]
theorem lpIntegral_o3Action (p : ℝ) (Q : R3 ≃ₗᵢ[ℝ] R3) (u : H1R3) :
    lpIntegral p (o3Action Q u) = lpIntegral p u := by
  rw [lpIntegral_def, lpIntegral_def]
  have hcongr : (∫ x : R3, |TauCeti.W1p.value (o3Action Q u).1 x| ^ p) =
      ∫ x : R3, |TauCeti.W1p.value u.1 (Q x)| ^ p :=
    integral_congr_ae ((o3Action_value_ae Q u).mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hcongr]
  exact Q.measurePreserving.integral_comp Q.toHomeomorph.measurableEmbedding
    (fun x ↦ |TauCeti.W1p.value u.1 x| ^ p)
@[simp, grind =]
theorem l2NormSq_o3Action (Q : R3 ≃ₗᵢ[ℝ] R3) (u : H1R3) :
    l2NormSq (o3Action Q u) = l2NormSq u := by
  rw [l2NormSq_eq_lpIntegral_two, l2NormSq_eq_lpIntegral_two, lpIntegral_o3Action]
@[simp, grind =]
theorem gradNormSq_o3Action (Q : R3 ≃ₗᵢ[ℝ] R3) (u : H1R3) :
    gradNormSq (o3Action Q u) = gradNormSq u := by
  have hn : ‖o3Action Q u‖ ^ 2 = ‖u‖ ^ 2 := by rw [(o3Action Q).norm_map]
  rw [norm_sq_eq_l2NormSq_add_gradNormSq, norm_sq_eq_l2NormSq_add_gradNormSq,
    l2NormSq_o3Action] at hn
  linarith
@[simp, grind =]
theorem kirchhoffEnergy_o3Action (a b p : ℝ) (Q : R3 ≃ₗᵢ[ℝ] R3) (u : H1R3) :
    kirchhoffEnergy a b p (o3Action Q u) = kirchhoffEnergy a b p u := by
  simp only [kirchhoffEnergy_def, gradNormSq_o3Action, lpIntegral_o3Action]
@[simp, grind =]
theorem massFunctional_o3Action (Q : R3 ≃ₗᵢ[ℝ] R3) (u : H1R3) :
    massFunctional (o3Action Q u) = massFunctional u := by
  simp only [massFunctional_def, l2NormSq_o3Action]
@[simp, grind =]
theorem kirchhoffP_o3Action (a b p : ℝ) (Q : R3 ≃ₗᵢ[ℝ] R3) (u : H1R3) :
    kirchhoffP a b p (o3Action Q u) = kirchhoffP a b p u := by
  simp only [kirchhoffP_def, gradNormSq_o3Action, lpIntegral_o3Action]
@[simp, grind =]
theorem auxiliaryFunctionalI_o3ProdAction (a b p : ℝ) (Q : R3 ≃ₗᵢ[ℝ] R3) (z : ProductH) :
    auxiliaryFunctionalI a b p (o3ProdAction Q z) = auxiliaryFunctionalI a b p z := by
  simp only [auxiliaryFunctionalI_def, o3ProdAction_fst, o3ProdAction_snd, gradNormSq_o3Action,
    lpIntegral_o3Action]
/-- Orthogonal projection $H^1(\mathbb{R}^3) \to H^1(\mathbb{R}^3)$ onto the closed radial
subspace $H_r^1(\mathbb{R}^3)$. -/
def radialProj : H1R3 →L[ℝ] H1R3 := Submodule.starProjection radialSubmodule.toSubmodule
theorem radialProj_def :
    radialProj = Submodule.starProjection radialSubmodule.toSubmodule := by rfl
theorem radialProj_mem_radialSubmodule (h : H1R3) : radialProj h ∈ radialSubmodule := by
  rw [radialProj_def, ← ClosedSubmodule.mem_toSubmodule_iff]
  exact Submodule.starProjection_apply_mem radialSubmodule.toSubmodule h
theorem norm_radialProj_le (h : H1R3) : ‖radialProj h‖ ≤ ‖h‖ := by
  rw [radialProj_def]; exact Submodule.norm_starProjection_apply_le radialSubmodule.toSubmodule h
private lemma deriv_radialProj_eq_of_o3Invariant {I : H1R3 → ℝ} {f' : H1R3 →L[ℝ] ℝ} {v : H1R3}
    (hinv : ∀ Q y, I (o3Action Q y) = I y) (hv : v ∈ radialSubmodule) (hf' : HasFDerivAt I f' v)
    (h : H1R3) : f' (radialProj h) = f' h := by
  have hv_fix : v ∈ TauCeti.isometricFixedSubspace o3Action := by
    rwa [← radialSubmodule_eq_isometricFixedSubspace, ClosedSubmodule.mem_toSubmodule_iff]
  have hg_rad : (InnerProductSpace.toDual ℝ H1R3).symm f' ∈ radialSubmodule.toSubmodule := by
    rw [radialSubmodule_eq_isometricFixedSubspace]
    exact TauCeti.toDual_symm_mem_isometricFixedSubspace hinv hv_fix hf'
  have h_orth : ⟪h - radialProj h, (InnerProductSpace.toDual ℝ H1R3).symm f'⟫_ℝ = 0 := by
    rw [radialProj_def]; exact Submodule.starProjection_inner_eq_zero h _ hg_rad
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, map_sub, sub_eq_zero] at h_orth
  exact h_orth.symm
theorem radialProj_mem_tangentSpace {v h : H1R3} (hv : v ∈ radialSubmodule)
    (hh : h ∈ tangentSpace v) : radialProj h ∈ tangentSpace v := by
  rw [mem_tangentSpace_iff_massFunctionalDeriv] at hh ⊢
  rw [deriv_radialProj_eq_of_o3Invariant massFunctional_o3Action hv
    (hasFDerivAt_massFunctional v) h, hh]
theorem kirchhoffEnergyDeriv_radialProj_eq {p : ℝ} (hp2 : 2 < p) (hp6 : p ≤ 6) (a b : ℝ)
    {v : H1R3} (hv : v ∈ radialSubmodule) (h : H1R3) :
    kirchhoffEnergyDeriv a b p v (radialProj h) = kirchhoffEnergyDeriv a b p v h :=
  deriv_radialProj_eq_of_o3Invariant (kirchhoffEnergy_o3Action a b p) hv
    (hasFDerivAt_kirchhoffEnergy hp2 hp6 a b v) h
/-- Closed radial fixed-point subspace of $\mathbb{H} = H^1(\mathbb{R}^3) \times \mathbb{R}$. -/
def auxRadialSubmodule : ClosedSubmodule ℝ ProductH where
  toSubmodule := TauCeti.isometricFixedSubspace o3ProdAction
  isClosed' := TauCeti.isClosed_isometricFixedSubspace o3ProdAction
theorem auxRadialSubmodule_def :
    auxRadialSubmodule.toSubmodule = TauCeti.isometricFixedSubspace o3ProdAction := by rfl
@[simp, grind =]
theorem mem_auxRadialSubmodule_iff {z : ProductH} :
    z ∈ auxRadialSubmodule ↔ z.fst ∈ radialSubmodule := by
  rw [← ClosedSubmodule.mem_toSubmodule_iff, auxRadialSubmodule_def,
    TauCeti.mem_isometricFixedSubspace_iff, ← ClosedSubmodule.mem_toSubmodule_iff,
    radialSubmodule_eq_isometricFixedSubspace, TauCeti.mem_isometricFixedSubspace_iff]
  refine forall_congr' fun Q ↦ ?_
  rw [o3ProdAction_def, WithLp.ext_iff]; simp [Prod.ext_iff]
/-- Orthogonal projection $\mathbb{H} \to \mathbb{H}$ onto `auxRadialSubmodule`. -/
def auxTangentProj : ProductH →L[ℝ] ProductH :=
  Submodule.starProjection auxRadialSubmodule.toSubmodule
theorem auxTangentProj_def :
    auxTangentProj = Submodule.starProjection auxRadialSubmodule.toSubmodule := by rfl
@[simp, grind =]
theorem auxTangentProj_apply (z : ProductH) :
    auxTangentProj z = WithLp.toLp 2 (radialProj z.fst, z.snd) := by
  rw [auxTangentProj_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (by
    rw [ClosedSubmodule.mem_toSubmodule_iff, mem_auxRadialSubmodule_iff, WithLp.toLp_fst]
    exact radialProj_mem_radialSubmodule z.fst) fun w hw ↦ ?_
  rw [ClosedSubmodule.mem_toSubmodule_iff, mem_auxRadialSubmodule_iff,
    ← ClosedSubmodule.mem_toSubmodule_iff] at hw
  have h1 : ⟪z.fst - radialProj z.fst, w.fst⟫_ℝ = 0 := by
    rw [radialProj_def]; exact Submodule.starProjection_inner_eq_zero z.fst w.fst hw
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
    WithLp.ofLp_fst, WithLp.ofLp_snd, sub_self, inner_zero_left, add_zero]
  exact h1
theorem norm_auxTangentProj_le (z : ProductH) : ‖auxTangentProj z‖ ≤ ‖z‖ := by
  rw [auxTangentProj_def]
  exact Submodule.norm_starProjection_apply_le auxRadialSubmodule.toSubmodule z
theorem auxTangentProj_mem_auxTangentSpace {u : H1R3} (hu : u ∈ radialSubmodule) {z : ProductH}
    (hz : z ∈ auxTangentSpace u) : auxTangentProj z ∈ auxTangentSpace u := by
  rw [mem_auxTangentSpace_iff, auxTangentProj_apply, WithLp.toLp_fst]
  exact radialProj_mem_tangentSpace hu (mem_auxTangentSpace_iff.mp hz)
theorem auxiliaryFunctionalIDeriv_auxTangentProj_eq {p : ℝ} (hp2 : 2 < p) (hp6 : p ≤ 6)
    (a b : ℝ) {u : H1R3} (hu : u ∈ radialSubmodule) (s : ℝ) (z : ProductH) :
    auxiliaryFunctionalIDeriv a b p (WithLp.toLp 2 (u, s)) (auxTangentProj z) =
      auxiliaryFunctionalIDeriv a b p (WithLp.toLp 2 (u, s)) z := by
  have hus_fix : WithLp.toLp 2 (u, s) ∈ TauCeti.isometricFixedSubspace o3ProdAction := by
    rw [← auxRadialSubmodule_def, ClosedSubmodule.mem_toSubmodule_iff, mem_auxRadialSubmodule_iff]
    exact hu
  have hg_rad : (InnerProductSpace.toDual ℝ ProductH).symm
      (auxiliaryFunctionalIDeriv a b p (WithLp.toLp 2 (u, s))) ∈
        auxRadialSubmodule.toSubmodule := by
    rw [auxRadialSubmodule_def]
    exact TauCeti.toDual_symm_mem_isometricFixedSubspace
      (auxiliaryFunctionalI_o3ProdAction a b p) hus_fix
      (hasFDerivAt_auxiliaryFunctionalI hp2 hp6 a b (WithLp.toLp 2 (u, s)))
  have h_orth : ⟪z - auxTangentProj z,
      (InnerProductSpace.toDual ℝ ProductH).symm
        (auxiliaryFunctionalIDeriv a b p (WithLp.toLp 2 (u, s)))⟫_ℝ = 0 := by
    rw [auxTangentProj_def]; exact Submodule.starProjection_inner_eq_zero z _ hg_rad
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, map_sub, sub_eq_zero] at h_orth
  exact h_orth.symm
/-- **Tangent-space radial norm transfer for $E'$**: at any radial point $v \in H_r^1$,
bounding $|E'(v) h| \le \varepsilon \|h\|$ on radial tangent directions $h \in T_v \cap H_r^1$
implies the same bound on all tangent directions $h \in T_v$. -/
theorem abs_kirchhoffEnergyDeriv_le_of_radial {a b p ε : ℝ} (hp2 : 2 < p) (hp6 : p ≤ 6)
    (hε : 0 ≤ ε) {v : H1R3} (hv : v ∈ radialSubmodule)
    (hbd : ∀ h ∈ (tangentSpace v : Set H1R3) ∩ (radialSubmodule : Set H1R3),
      |kirchhoffEnergyDeriv a b p v h| ≤ ε * ‖h‖)
    {h : H1R3} (hh : h ∈ tangentSpace v) : |kirchhoffEnergyDeriv a b p v h| ≤ ε * ‖h‖ := by
  rw [← kirchhoffEnergyDeriv_radialProj_eq hp2 hp6 a b hv h]
  exact (hbd (radialProj h) ⟨radialProj_mem_tangentSpace hv hh,
    radialProj_mem_radialSubmodule h⟩).trans (mul_le_mul_of_nonneg_left (norm_radialProj_le h) hε)
/-- **Tangent-space radial norm transfer for $I'$**: at any radial point $(u, s)$ with
$u \in H_r^1$, bounding $|I'(u, s) z| \le \varepsilon \|z\|$ on radial tangent directions
$z \in \widetilde{T}_{(u, s)}$ with $z_1 \in H_r^1$ implies the same bound on all
$z \in \widetilde{T}_{(u, s)}$. -/
theorem abs_auxiliaryFunctionalIDeriv_le_of_radial {a b p ε : ℝ} (hp2 : 2 < p) (hp6 : p ≤ 6)
    (hε : 0 ≤ ε) {u : H1R3} (hu : u ∈ radialSubmodule) (s : ℝ)
    (hbd : ∀ z ∈ (auxTangentSpace u : Set ProductH) ∩ (auxRadialSubmodule : Set ProductH),
      |auxiliaryFunctionalIDeriv a b p (WithLp.toLp 2 (u, s)) z| ≤ ε * ‖z‖)
    {z : ProductH} (hz : z ∈ auxTangentSpace u) :
    |auxiliaryFunctionalIDeriv a b p (WithLp.toLp 2 (u, s)) z| ≤ ε * ‖z‖ := by
  rw [← auxiliaryFunctionalIDeriv_auxTangentProj_eq hp2 hp6 a b hu s z]
  have hmem : auxTangentProj z ∈
      (auxTangentSpace u : Set ProductH) ∩ (auxRadialSubmodule : Set ProductH) := by
    refine ⟨auxTangentProj_mem_auxTangentSpace hu hz, ?_⟩
    rw [SetLike.mem_coe, mem_auxRadialSubmodule_iff, auxTangentProj_apply, WithLp.toLp_fst]
    exact radialProj_mem_radialSubmodule z.fst
  exact (hbd (auxTangentProj z) hmem).trans
    (mul_le_mul_of_nonneg_left (norm_auxTangentProj_le z) hε)

end OrthogonalSymmetry

end Papers.arxiv_2103_07174
