module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Younus Bhat, Aamir Hamid Dar,
   "Uncertainty Principles for Quaternion Linear Canonical S Transform", arXiv:2110.02170 (v1),
   https://arxiv.org/abs/2110.02170. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LinearCanonicalTransform.QuaternionTwoSided
public import Papers.arxiv_2110_02170.Defs

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Orthogonality Relation and Reconstruction Formula for the Quaternion Linear Canonical S-Transform

This module formalizes Section 3.3 of Bhat and Dar,
*Uncertainty Principles for Quaternion Linear Canonical S-Transform* (`arXiv:2110.02170v1`),
covering the joint `L²` regularity, Plancherel energy identity, orthogonality relation, and
reconstruction formulas for the 2D quaternion linear canonical S-transform (`qLCST`), together with
smooth Gaussian counterexamples for the noncommutative quaternionic subtleties:

* **Window energy & joint `L²` structure (eq. (3.16))**: `windowEnergy_pos_iff`,
  `windowEnergy_coe_real`, `ae_memLp_mul_star_sub_of_memLp`, `integrable_norm_qLCST_sq_prod`,
  `memLp_qLCST_prod`.
* **Remark 3.1 (eq. (3.18))**: Plancherel/energy identity `plancherel_qLCST`.
* **Theorem 3.1 (eq. (3.17))**: cross-product integrability `integrable_qLCST_mul_star_prod`,
  real-part orthogonality `re_orthogonality_qLCST` and `re_integral_orthogonality_qLCST`, full
  `ℍ`-valued diagonal identity `orthogonality_qLCST_self`, and Gaussian counterexample
  `orthogonality_qLCST_quat_ne_example` when `f ≠ g`.
* **Theorem 3.2 (eq. (3.19))**: weak `L²` reconstruction `reconstruct_qLCST_weak`, general
  quaternionic-window reconstruction (`reconstruct_qLCST_ae`, `reconstruct_qLCST_of_continuous`,
  `reconstruct_qLCST_schwartz`), literal eq. (3.19) ordering for commuting and real windows
  (`reconstruct_qLCST_of_commute`, `reconstruct_qLCST_real_window`), and Schwartz counterexample
  `reconstruct_qLCST_swapped_window_ne_example`.

## Main declarations

* `Papers.arxiv_2110_02170.windowEnergy_pos_iff`,
  `Papers.arxiv_2110_02170.windowEnergy_coe_real`.
* `Papers.arxiv_2110_02170.ae_memLp_mul_star_sub_of_memLp`,
  `Papers.arxiv_2110_02170.integrable_norm_qLCST_sq_prod`,
  `Papers.arxiv_2110_02170.memLp_qLCST_prod`,
  `Papers.arxiv_2110_02170.plancherel_qLCST`.
* `Papers.arxiv_2110_02170.integrable_qLCST_mul_star_prod`,
  `Papers.arxiv_2110_02170.re_orthogonality_qLCST`,
  `Papers.arxiv_2110_02170.re_integral_orthogonality_qLCST`,
  `Papers.arxiv_2110_02170.orthogonality_qLCST_self`,
  `Papers.arxiv_2110_02170.orthogonality_qLCST_quat_ne_example`.
* `Papers.arxiv_2110_02170.reconstruct_qLCST_weak`,
  `Papers.arxiv_2110_02170.reconstruct_qLCST_ae`,
  `Papers.arxiv_2110_02170.reconstruct_qLCST_of_continuous`,
  `Papers.arxiv_2110_02170.reconstruct_qLCST_schwartz`,
  `Papers.arxiv_2110_02170.reconstruct_qLCST_of_commute`,
  `Papers.arxiv_2110_02170.reconstruct_qLCST_real_window`,
  `Papers.arxiv_2110_02170.reconstruct_qLCST_swapped_window_ne_example`.

## Source correspondence

Corresponds to `main.tex`, Section 3.3 (lines 386–456):
* Eq. (3.16): `windowEnergy_pos_iff`, `windowEnergy_coe_real`.
* Theorem 3.1, eq. (3.17): `integrable_qLCST_mul_star_prod`, `re_orthogonality_qLCST`,
  `re_integral_orthogonality_qLCST`, `orthogonality_qLCST_self`,
  `orthogonality_qLCST_quat_ne_example`.
* Remark 3.1, eq. (3.18): `integrable_norm_qLCST_sq_prod`, `memLp_qLCST_prod`, `plancherel_qLCST`.
* Theorem 3.2, eq. (3.19): `reconstruct_qLCST_weak`, `reconstruct_qLCST_ae`,
  `reconstruct_qLCST_of_continuous`, `reconstruct_qLCST_schwartz`, `reconstruct_qLCST_of_commute`,
  `reconstruct_qLCST_real_window`, `reconstruct_qLCST_swapped_window_ne_example`.

## Formalization Notes

* Theorem 3.1 (eq. 3.17): `main.tex` claims equality of the full `ℍ`-valued double integral with
  `⟨Λ_Ψ f, g⟩` by commuting quaternion factors across `K_{M_1}^{\mu_1}` and `K_{M_2}^{\mu_2}`.
  Because `twoSidedQLCT` preserves the real inner product `Re ⟨·, ·⟩` rather than the full
  `ℍ`-valued inner product when `f ≠ g`, eq. (3.17) holds in real part (`re_orthogonality_qLCST`,
  `re_integral_orthogonality_qLCST`) and on the diagonal `f = g` (`orthogonality_qLCST_self`),
  while failing in full `ℍ` on smooth Gaussians (`orthogonality_qLCST_quat_ne_example`).
* Theorem 3.2 (eq. 3.19): `main.tex` places `\Psi(\mathbf{u} - \mathbf{x}, \mathbf{w})` inside the
  inverse-kernel product to the left of `K_{M_2}^{-\mu_2}(x_2, w_2)`. General quaternionic-window
  inversion holds when `ψ (u - x)` multiplies `twoSidedQLCTInv` on the right
  (`reconstruct_qLCST_ae`, `reconstruct_qLCST_of_continuous`, `reconstruct_qLCST_schwartz`); the
  literal ordering of (3.19) holds when `ψ (u - x)` commutes with `K_{M_2}^{-\mu_2}`
  (`reconstruct_qLCST_of_commute`, `reconstruct_qLCST_real_window`) and fails in general for
  quaternion-valued Schwartz windows (`reconstruct_qLCST_swapped_window_ne_example`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_02170

open MeasureTheory Quaternion Filter
open scoped Quaternion Topology ENNReal SchwartzMap

/-! ### 1. Continuous linear helpers and window-energy characterizations -/

private lemma abs_quat_coord_le (q : ℍ) :
    |q.re| ≤ ‖q‖ ∧ |q.imI| ≤ ‖q‖ ∧ |q.imJ| ≤ ‖q‖ ∧ |q.imK| ≤ ‖q‖ := by
  have h (a : ℝ) (ha : a ^ 2 ≤ q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) : |a| ≤ ‖q‖ := by
    rw [← Real.sqrt_sq_eq_abs, norm_eq_sqrt_real_inner, inner_self, normSq_def']
    exact Real.sqrt_le_sqrt ha
  exact ⟨h _ (by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]),
    h _ (by nlinarith [sq_nonneg q.re, sq_nonneg q.imJ, sq_nonneg q.imK]),
    h _ (by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imK]),
    h _ (by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ])⟩

private def mkQuatCoordCLM (f : ℍ →ₗ[ℝ] ℝ) (hf : ∀ q : ℍ, |f q| ≤ ‖q‖) : ℍ →L[ℝ] ℝ :=
  f.mkContinuous 1 fun q ↦ by rw [one_mul, Real.norm_eq_abs]; exact hf q

private def reQuatCLM : ℍ →L[ℝ] ℝ :=
  mkQuatCoordCLM
    { toFun := QuaternionAlgebra.re
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun q ↦ (abs_quat_coord_le q).1

private def imIQuatCLM : ℍ →L[ℝ] ℝ :=
  mkQuatCoordCLM
    { toFun := QuaternionAlgebra.imI
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun q ↦ (abs_quat_coord_le q).2.1

private def imJQuatCLM : ℍ →L[ℝ] ℝ :=
  mkQuatCoordCLM
    { toFun := QuaternionAlgebra.imJ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun q ↦ (abs_quat_coord_le q).2.2.1

private def imKQuatCLM : ℍ →L[ℝ] ℝ :=
  mkQuatCoordCLM
    { toFun := QuaternionAlgebra.imK
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun q ↦ (abs_quat_coord_le q).2.2.2

private lemma reQuatCLM_apply (q : ℍ) : reQuatCLM q = q.re := rfl
private lemma imJQuatCLM_apply (q : ℍ) : imJQuatCLM q = q.imJ := rfl

private def coeRealQuatCLM : ℝ →L[ℝ] ℍ :=
  LinearMap.mkContinuous (Algebra.linearMap ℝ ℍ) 1 fun r ↦ by simp [Algebra.linearMap_apply]

private lemma coeRealQuatCLM_apply (r : ℝ) : coeRealQuatCLM r = (r : ℍ) := rfl

private def starQuatCLM : ℍ →L[ℝ] ℍ where
  toFun := star
  map_add' := star_add
  map_smul' r q := Quaternion.star_smul r q
  cont := continuous_star

private def rightMulQuatCLM (c : ℍ) : ℍ →L[ℝ] ℍ where
  toFun q := q * c
  map_add' p q := add_mul p q c
  map_smul' r q := by simp only [RingHom.id_apply, smul_mul_assoc]
  cont := continuous_id.mul continuous_const

private lemma rightMulQuatCLM_apply (c q : ℍ) : rightMulQuatCLM c q = q * c := rfl

private def rightMulInvCLE (c cinv : ℍ) (h1 : c * cinv = 1) (h2 : cinv * c = 1) : ℍ ≃L[ℝ] ℍ where
  toFun q := q * c
  invFun q := q * cinv
  map_add' p q := add_mul p q c
  map_smul' r q := by simp only [RingHom.id_apply, smul_mul_assoc]
  left_inv q := by dsimp only; rw [mul_assoc, h1, mul_one]
  right_inv q := by dsimp only; rw [mul_assoc, h2, mul_one]
  continuous_toFun := continuous_id.mul continuous_const
  continuous_invFun := continuous_id.mul continuous_const

private lemma rightMulInvCLE_apply (c cinv : ℍ) (h1 : c * cinv = 1) (h2 : cinv * c = 1) (q : ℍ) :
    rightMulInvCLE c cinv h1 h2 q = q * c := rfl

private lemma rightMulInvCLE_symm_apply (c cinv : ℍ) (h1 : c * cinv = 1) (h2 : cinv * c = 1)
    (q : ℍ) : (rightMulInvCLE c cinv h1 h2).symm q = q * cinv := rfl

private lemma mul_coe_eq_smul (q : ℍ) (r : ℝ) : q * (r : ℍ) = r • q := by ext <;> simp [mul_comm]

private lemma star_mul_self_eq_coe_norm_sq (q : ℍ) : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ) := by
  rw [star_mul_self, normSq_eq_norm_mul_self, sq]

private lemma mul_star_sub_mul_star_eq (a b c : ℍ) :
    (a * star c) * star (b * star c) = ‖c‖ ^ 2 • (a * star b) := by
  rw [star_mul, star_star, mul_assoc a (star c), ← mul_assoc (star c) c,
    star_mul_self_eq_coe_norm_sq, coe_mul_eq_smul, mul_smul_comm]

/-- Equivalence of strict window-energy positivity `0 < windowEnergy ψ` with
`¬ (ψ =ᵐ[volume] 0)` for `ψ ∈ L²(ℝ², ℍ)`. -/
theorem windowEnergy_pos_iff {ψ : EuclideanSpace ℝ (Fin 2) → ℍ} (hψ : MemLp ψ 2 volume) :
    0 < windowEnergy ψ ↔ ¬ (ψ =ᵐ[volume] 0) := by
  refine ⟨fun hpos h0 ↦ hpos.ne' ?_, windowEnergy_pos hψ⟩
  rw [windowEnergy_def]
  exact integral_eq_zero_of_ae (h0.mono fun u hu ↦ by dsimp only at hu ⊢; simp [hu])

/-- Window energy of a real-valued window `ψ : ℝ² → ℝ` coerced to `ℍ`. -/
theorem windowEnergy_coe_real (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    windowEnergy (fun u ↦ (ψ u : ℍ)) = ∫ u : EuclideanSpace ℝ (Fin 2), ψ u ^ 2 := by
  rw [windowEnergy_def]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by
    dsimp only; rw [norm_coe, Real.norm_eq_abs, sq_abs])

/-! ### 2. Joint `L²` integrability of `qLCST` and Plancherel identity (Remark 3.1) -/

private lemma integrable_mul_sub_prod {g h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : Integrable g volume) (hh : Integrable h volume) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      h (p.1 - p.2) * g p.2) (volume.prod volume) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hprod : Integrable (fun q : E × E ↦ h q.1 * g q.2) (volume.prod volume) := hh.mul_prod hg
  exact ((measurePreserving_sub_prod (volume : Measure E) (volume : Measure E)).integrable_comp
    hprod.aestronglyMeasurable).mpr hprod

/-- For `f, ψ ∈ L²(ℝ², ℍ)`, the windowed product `x ↦ f x * star (ψ (u - x))` lies in `L²(ℝ², ℍ)`
for almost every translation parameter `u ∈ ℝ²`. -/
theorem ae_memLp_mul_star_sub_of_memLp {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) :
    ∀ᵐ u ∂volume, MemLp (fun x ↦ f x * star (ψ (u - x))) 2 volume := by
  have hjoint := integrable_mul_sub_prod
    (hf.integrable_norm_pow two_ne_zero) (hψ.integrable_norm_pow two_ne_zero)
  filter_upwards [((integrable_prod_iff hjoint.aestronglyMeasurable).mp hjoint).1] with u hu
  have hψ_sub : MemLp (fun x ↦ ψ (u - x)) 2 volume :=
    hψ.comp_measurePreserving (Measure.measurePreserving_sub_left volume u)
  have hmeas : AEStronglyMeasurable (fun x ↦ f x * star (ψ (u - x))) volume :=
    hf.aestronglyMeasurable.mul hψ_sub.aestronglyMeasurable.star
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr (hu.congr (Eventually.of_forall fun x ↦ ?_))
  dsimp only; rw [norm_mul, Quaternion.norm_star, mul_pow, mul_comm]

/-- Joint integrability of `(u, w) ↦ ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2` on
`ℝ² × ℝ²` for `f, ψ ∈ L²(ℝ², ℍ)` and `M₁ 0 1 ≠ 0`, `M₂ 0 1 ≠ 0`. -/
theorem integrable_norm_qLCST_sq_prod {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2) (volume.prod volume) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hcont :
      Continuous (fun p : E × E ↦ ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2) :=
    (continuous_pow 2).comp (continuous_qLCST_of_memLp M₁ M₂ h₁ h₂ hf hψ).norm
  have hjoint := integrable_mul_sub_prod
    (hf.integrable_norm_pow two_ne_zero) (hψ.integrable_norm_pow two_ne_zero)
  have hae_mem := ae_memLp_mul_star_sub_of_memLp hf hψ
  rw [integrable_prod_iff hcont.aestronglyMeasurable]
  refine ⟨?_, hjoint.integral_prod_left.congr ?_⟩
  · filter_upwards [hae_mem] with u hu
    have hq (w) := qLCST_eq_twoSidedQLCT (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w
    simp_rw [hq]
    exact (memLp_twoSidedQLCT_two h₁ h₂
      (integrable_mul_star_sub_of_memLp hf hψ u) hu).integrable_norm_pow two_ne_zero
  · filter_upwards [hae_mem] with u hu
    have hq (w) := qLCST_eq_twoSidedQLCT (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w
    calc ∫ x, ‖ψ (u - x)‖ ^ 2 * ‖f x‖ ^ 2
        = ∫ x, ‖f x * star (ψ (u - x))‖ ^ 2 :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only; rw [norm_mul, Quaternion.norm_star, mul_pow, mul_comm])
      _ = ∫ w, ‖twoSidedQLCT M₁ M₂ h₁ h₂ (fun x ↦ f x * star (ψ (u - x))) w‖ ^ 2 :=
          (integral_norm_twoSidedQLCT_sq h₁ h₂ (integrable_mul_star_sub_of_memLp hf hψ u) hu).symm
      _ = ∫ w, ‖‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2‖ := by
          simp_rw [hq]
          exact integral_congr_ae (Eventually.of_forall fun w ↦ by
            dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)])

/-- Joint `L²(ℝ² × ℝ², ℍ)` membership of `qLCST` for `f, ψ ∈ L²(ℝ², ℍ)`. -/
theorem memLp_qLCST_prod {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2) 2 (volume.prod volume) :=
  (memLp_two_iff_integrable_sq_norm
    (continuous_qLCST_of_memLp M₁ M₂ h₁ h₂ hf hψ).aestronglyMeasurable).mpr
    (integrable_norm_qLCST_sq_prod h₁ h₂ hf hψ)

/-- **Plancherel / energy identity**: the total `L²(ℝ² × ℝ²)` energy of `qLCST` equals
`windowEnergy ψ * ∫ x, ‖f x‖ ^ 2`. -/
theorem plancherel_qLCST {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) :
    (∫ u : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
      ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2) =
      windowEnergy ψ * ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 := by
  have hjoint := integrable_mul_sub_prod
    (hf.integrable_norm_pow two_ne_zero) (hψ.integrable_norm_pow two_ne_zero)
  have hslice : (fun u ↦ ∫ w, ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2) =ᵐ[volume]
      fun u ↦ ∫ x, ‖ψ (u - x)‖ ^ 2 * ‖f x‖ ^ 2 := by
    filter_upwards [ae_memLp_mul_star_sub_of_memLp hf hψ] with u hu
    have hq (w) := qLCST_eq_twoSidedQLCT (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w
    simp_rw [hq]
    rw [integral_norm_twoSidedQLCT_sq h₁ h₂ (integrable_mul_star_sub_of_memLp hf hψ u) hu]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [norm_mul, Quaternion.norm_star, mul_pow, mul_comm])
  rw [integral_congr_ae hslice, integral_integral_swap hjoint]
  calc ∫ x, ∫ u, ‖ψ (u - x)‖ ^ 2 * ‖f x‖ ^ 2
      = ∫ x, windowEnergy ψ * ‖f x‖ ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only
          rw [integral_mul_const, integral_sub_right_eq_self (fun u ↦ ‖ψ u‖ ^ 2) x,
            ← windowEnergy_def])
    _ = windowEnergy ψ * ∫ x, ‖f x‖ ^ 2 := integral_const_mul _ _

/-! ### 3. Theorem 3.1: Orthogonality relation and quaternionic counterexample -/

private lemma integrable_mul_star_of_memLp {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x ↦ f x * star (g x)) volume := by
  refine ((hf.integrable_norm_pow two_ne_zero).add
    (hg.integrable_norm_pow two_ne_zero)).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable.star)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Quaternion.norm_star]; dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖), sq_nonneg ‖f x‖, sq_nonneg ‖g x‖]

/-- Joint product integrability of `(u, w) ↦ qLCST ... f u w * star (qLCST ... g u w)` on
`ℝ² × ℝ²` for `f, g, ψ ∈ L²(ℝ², ℍ)`. -/
theorem integrable_qLCST_mul_star_prod {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f g ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hψ : MemLp ψ 2 volume) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2 *
        star (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ g p.1 p.2)) (volume.prod volume) := by
  have hf_int := integrable_norm_qLCST_sq_prod h₁ h₂ hf hψ
  have hg_int := integrable_norm_qLCST_sq_prod h₁ h₂ hg hψ
  have hcont := (continuous_qLCST_of_memLp M₁ M₂ h₁ h₂ hf hψ).mul
    (continuous_qLCST_of_memLp M₁ M₂ h₁ h₂ hg hψ).star
  refine (hf_int.add hg_int).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, Quaternion.norm_star]; dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ -
      ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ g p.1 p.2‖),
    sq_nonneg ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖,
    sq_nonneg ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ g p.1 p.2‖]

private lemma re_quatL2Inner_smul_left {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (c : ℝ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (quatL2Inner volume (c • f) g).re = c * (quatL2Inner volume f g).re := by
  have hprod := integrable_mul_star_of_memLp hf hg
  have hcprod : Integrable (fun x ↦ (c • f) x * star (g x)) volume :=
    (hprod.smul c).congr (Eventually.of_forall fun x ↦ by
      dsimp only [Pi.smul_apply]; rw [smul_mul_assoc])
  rw [quatL2Inner_def, quatL2Inner_def, ← reQuatCLM_apply, ← reQuatCLM_apply,
    ← reQuatCLM.integral_comp_comm hcprod, ← reQuatCLM.integral_comp_comm hprod,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only [Pi.smul_apply, reQuatCLM_apply]; rw [smul_mul_assoc, re_smul, smul_eq_mul])

/-- **Orthogonality relation (real-part integrand form)**: for any `f, g, ψ ∈ L²(ℝ², ℍ)` and
`M₁ 0 1 ≠ 0`, `M₂ 0 1 ≠ 0`, the integrated real inner product of the Q-LCST transforms equals
`(quatL2Inner volume (windowEnergy ψ • f) g).re`. -/
theorem re_orthogonality_qLCST {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f g ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hψ : MemLp ψ 2 volume) :
    (∫ u : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
      (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w *
        star (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ g u w)).re) =
      (quatL2Inner volume (windowEnergy ψ • f) g).re := by
  have hfg_int := integrable_mul_star_of_memLp hf hg
  have hjoint := integrable_mul_sub_prod (reQuatCLM.integrable_comp hfg_int)
    (hψ.integrable_norm_pow two_ne_zero)
  have hprod_S := integrable_qLCST_mul_star_prod h₁ h₂ hf hg hψ
  have hslice : (fun u ↦ ∫ w,
      (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w *
        star (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ g u w)).re) =ᵐ[volume]
      fun u ↦ ∫ x, ‖ψ (u - x)‖ ^ 2 * (f x * star (g x)).re := by
    filter_upwards [ae_memLp_mul_star_sub_of_memLp hf hψ, ae_memLp_mul_star_sub_of_memLp hg hψ,
      ((integrable_prod_iff hprod_S.aestronglyMeasurable).mp hprod_S).1] with u hfu hgu hSu
    have hqf : qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u =
        twoSidedQLCT M₁ M₂ h₁ h₂ (fun x ↦ f x * star (ψ (u - x))) :=
      funext (qLCST_eq_twoSidedQLCT (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u)
    have hqg : qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ g u =
        twoSidedQLCT M₁ M₂ h₁ h₂ (fun x ↦ g x * star (ψ (u - x))) :=
      funext (qLCST_eq_twoSidedQLCT (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ g u)
    have hcomm1 : (∫ w, (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w *
        star (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ g u w)).re) =
        (quatL2Inner volume (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u)
          (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ g u)).re := by
      rw [quatL2Inner_def, ← reQuatCLM_apply]; exact reQuatCLM.integral_comp_comm hSu
    rw [hcomm1, hqf, hqg,
      re_quatL2Inner_twoSidedQLCT_eq h₁ h₂
        (integrable_mul_star_sub_of_memLp hf hψ u) hfu
        (integrable_mul_star_sub_of_memLp hg hψ u) hgu,
      quatL2Inner_def, ← reQuatCLM_apply,
      ← reQuatCLM.integral_comp_comm (integrable_mul_star_of_memLp hfu hgu)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [reQuatCLM_apply]; rw [mul_star_sub_mul_star_eq, re_smul, smul_eq_mul])
  rw [integral_congr_ae hslice, integral_integral_swap hjoint]
  calc ∫ x, ∫ u, ‖ψ (u - x)‖ ^ 2 * (f x * star (g x)).re
      = ∫ x, windowEnergy ψ * (f x * star (g x)).re :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only
          rw [integral_mul_const, integral_sub_right_eq_self (fun u ↦ ‖ψ u‖ ^ 2) x,
            ← windowEnergy_def])
    _ = windowEnergy ψ * (quatL2Inner volume f g).re := by
        rw [integral_const_mul, quatL2Inner_def, ← reQuatCLM_apply,
          ← reQuatCLM.integral_comp_comm hfg_int]; rfl
    _ = (quatL2Inner volume (windowEnergy ψ • f) g).re :=
        (re_quatL2Inner_smul_left (windowEnergy ψ) hf hg).symm

/-- **Orthogonality relation (outer real-part form)**: the real part of the `ℍ`-valued double
integral of `qLCST ... f * star (qLCST ... g)` equals
`windowEnergy ψ * (quatL2Inner volume f g).re`. -/
theorem re_integral_orthogonality_qLCST {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f g ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hψ : MemLp ψ 2 volume) :
    (∫ u : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
      qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w *
        star (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ g u w)).re =
      windowEnergy ψ * (quatL2Inner volume f g).re := by
  let E := EuclideanSpace ℝ (Fin 2)
  let F : E × E → ℍ := fun p ↦
    qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2 *
      star (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ g p.1 p.2)
  have hprod : Integrable F (volume.prod volume) := integrable_qLCST_mul_star_prod h₁ h₂ hf hg hψ
  have hre_prod : Integrable (fun p : E × E ↦ (F p).re) (volume.prod volume) :=
    reQuatCLM.integrable_comp hprod
  rw [← integral_prod F hprod, ← reQuatCLM_apply, ← reQuatCLM.integral_comp_comm hprod,
    show (fun p : E × E ↦ reQuatCLM (F p)) = fun p ↦ (F p).re from rfl,
    integral_prod (fun p : E × E ↦ (F p).re) hre_prod,
    re_orthogonality_qLCST h₁ h₂ hf hg hψ, re_quatL2Inner_smul_left (windowEnergy ψ) hf hg]

/-- **Full `ℍ`-valued diagonal orthogonality**: when `f = g`, the full `ℍ`-valued orthogonality
identity holds unconditionally on `L²(ℝ², ℍ)`. -/
theorem orthogonality_qLCST_self {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) :
    (∫ u : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
      qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w *
        star (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w)) =
      quatL2Inner volume (windowEnergy ψ • f) f := by
  let E := EuclideanSpace ℝ (Fin 2)
  let F : E × E → ℍ := fun p ↦
    qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2 *
      star (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2)
  have hsq_prod := integrable_norm_qLCST_sq_prod h₁ h₂ hf hψ
  have hpt : F = fun p : E × E ↦
      coeRealQuatCLM (‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2) :=
    funext fun p ↦ by
      dsimp only [F, coeRealQuatCLM_apply]; rw [self_mul_star, normSq_eq_norm_mul_self, sq]
  have hF_int : Integrable F (volume.prod volume) := hpt ▸ coeRealQuatCLM.integrable_comp hsq_prod
  have hrhs : quatL2Inner volume (windowEnergy ψ • f) f =
      coeRealQuatCLM (windowEnergy ψ * ∫ x, ‖f x‖ ^ 2) := by
    have hf_sq := hf.integrable_norm_pow two_ne_zero
    rw [quatL2Inner_def, show (fun x ↦ (windowEnergy ψ • f) x * star (f x)) =
        fun x ↦ coeRealQuatCLM (windowEnergy ψ * ‖f x‖ ^ 2) from funext fun x ↦ by
          dsimp only [Pi.smul_apply, coeRealQuatCLM_apply]
          rw [smul_mul_assoc, self_mul_star, normSq_eq_norm_mul_self, ← sq, ← coe_mul_eq_smul,
            ← coe_mul],
      coeRealQuatCLM.integral_comp_comm (hf_sq.const_mul (windowEnergy ψ)), integral_const_mul]
  rw [← integral_prod F hF_int, hpt, coeRealQuatCLM.integral_comp_comm hsq_prod,
    integral_prod _ hsq_prod, plancherel_qLCST h₁ h₂ hf hψ, hrhs]

private def gaussianSchwartz : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  (SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)).postcompCLM
    (coeRealQuatCLM.comp Complex.reCLM)

private lemma gaussianSchwartz_apply (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianSchwartz x = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) := by
  change coeRealQuatCLM (Complex.reCLM (SchwartzMap.gaussian (b := (Real.pi : ℂ)) _ x)) = _
  rw [SchwartzMap.gaussian_apply, Complex.reCLM_apply,
    show (-↑Real.pi * ↑‖x‖ ^ 2 : ℂ) = ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_re, coeRealQuatCLM_apply]

private lemma integral_gaussianSchwartz :
    (∫ x : EuclideanSpace ℝ (Fin 2), (gaussianSchwartz x : ℍ)) = 1 := by
  have h0 := twoSidedQFT_gaussian (0 : EuclideanSpace ℝ (Fin 2))
  rw [norm_zero, sq, mul_zero, mul_zero, Real.exp_zero, coe_one] at h0
  rw [← h0, twoSidedQFT_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [gaussianSchwartz_apply])

private lemma imJ_mul_star_mul_quatJ (q : ℍ) :
    (q * star (q * quatJ)).imJ = -‖q‖ ^ 2 + 2 * (q.imI ^ 2 + q.imK ^ 2) := by
  rw [sq ‖q‖, ← normSq_eq_norm_mul_self, normSq_def']; cases q; simp [quatJ_def]; ring

private lemma imJ_smul_coe_mul_star_mul_quatJ (c r : ℝ) :
    ((c • (r : ℍ)) * star ((r : ℍ) * quatJ)).imJ = -(c * ‖(r : ℍ)‖ ^ 2) := by
  rw [norm_coe, Real.norm_eq_abs, sq_abs, star_mul, star_quatJ, star_coe, neg_mul, mul_neg,
    smul_mul_assoc, coe_mul_eq_smul, mul_coe_eq_smul, smul_smul, imJ_neg, imJ_smul, imJ_smul,
    imJ_quatJ, smul_eq_mul, smul_eq_mul, mul_one]
  ring

private lemma commute_lctKernel_quatJ (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : M 0 1 ≠ 0) (x w : ℝ) : Commute (lctKernel M hB quatJ x w) quatJ := by
  rw [Commute, SemiconjBy, lctKernel_def, exp_smul_quatJ]; ext <;> simp

/-- **Counterexample to full `ℍ`-valued orthogonality**: there exist unimodular matrices
`M₁ = M₂ = Matrix.SpecialLinearGroup.fourierMatrix` (`M_s 0 1 ≠ 0`) and smooth Gaussian signals
and window `f, g, ψ ∈ L¹(ℝ², ℍ) ∩ L²(ℝ², ℍ)` satisfying all standing assumptions (`¬ (ψ =ᵐ 0)`,
`∫ ψ = 1`, `0 < windowEnergy ψ`) for which the full `ℍ`-valued orthogonality equality fails. -/
theorem orthogonality_qLCST_quat_ne_example :
    ∃ (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
      (f g ψ : EuclideanSpace ℝ (Fin 2) → ℍ),
      Continuous f ∧ Integrable f volume ∧ MemLp f 2 volume ∧
      Continuous g ∧ Integrable g volume ∧ MemLp g 2 volume ∧
      Continuous ψ ∧ Integrable ψ volume ∧ MemLp ψ 2 volume ∧
      ¬ (ψ =ᵐ[volume] 0) ∧ (∫ x, ψ x) = 1 ∧ 0 < windowEnergy ψ ∧
      (∫ u, ∫ w, qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w *
        star (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ g u w)) ≠
        quatL2Inner volume (windowEnergy ψ • f) g := by
  let FM := Matrix.SpecialLinearGroup.fourierMatrix
  let ψ : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑gaussianSchwartz
  let f : EuclideanSpace ℝ (Fin 2) → ℍ := ψ
  let g : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ ψ x * quatJ
  have hψ_cont : Continuous ψ := gaussianSchwartz.continuous
  have hψ_int : Integrable ψ volume := gaussianSchwartz.integrable
  have hψ_mem : MemLp ψ 2 volume := gaussianSchwartz.memLp 2
  have hg_cont : Continuous g := hψ_cont.mul continuous_const
  have hg_int : Integrable g volume := (rightMulQuatCLM quatJ).integrable_comp hψ_int
  have hg_mem : MemLp g 2 volume :=
    hψ_mem.norm.mono' hg_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      dsimp only [g]; rw [norm_mul, norm_quatJ, mul_one])
  have hint1 : (∫ x, ψ x) = 1 := integral_gaussianSchwartz
  have hψ_ne : ¬ (ψ =ᵐ[volume] 0) := fun h0 ↦
    zero_ne_one ((integral_eq_zero_of_ae h0).symm.trans hint1)
  have hΛ : 0 < windowEnergy ψ := windowEnergy_pos hψ_mem hψ_ne
  have h1 : FM 0 1 ≠ 0 := by simp [FM]
  have hSg (u w : EuclideanSpace ℝ (Fin 2)) :
      qLCST (fun t _ ↦ ψ t) FM FM h1 h1 g u w =
        qLCST (fun t _ ↦ ψ t) FM FM h1 h1 f u w * quatJ := by
    let R := rightMulInvCLE quatJ (-quatJ) (by simp) (by simp)
    rw [qLCST_def, qLCST_def]; change _ = R (∫ x, _); rw [← R.integral_comp_comm (μ := volume)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [R, g, f, ψ]
    rw [rightMulInvCLE_apply, gaussianSchwartz_apply, gaussianSchwartz_apply, star_coe]
    have hc1 : quatJ * (Real.exp (-Real.pi * ‖u - x‖ ^ 2) : ℍ) =
        (Real.exp (-Real.pi * ‖u - x‖ ^ 2) : ℍ) * quatJ := by ext <;> simp
    have hc2 := (commute_lctKernel_quatJ FM h1 (x 1) (w 1)).symm
    calc lctKernel FM h1 quatI (x 0) (w 0) *
          (↑(Real.exp (-Real.pi * ‖x‖ ^ 2)) * quatJ) *
          ↑(Real.exp (-Real.pi * ‖u - x‖ ^ 2)) * lctKernel FM h1 quatJ (x 1) (w 1)
        = lctKernel FM h1 quatI (x 0) (w 0) * ↑(Real.exp (-Real.pi * ‖x‖ ^ 2)) *
            (quatJ * ↑(Real.exp (-Real.pi * ‖u - x‖ ^ 2))) *
            lctKernel FM h1 quatJ (x 1) (w 1) := by simp only [mul_assoc]
      _ = lctKernel FM h1 quatI (x 0) (w 0) * ↑(Real.exp (-Real.pi * ‖x‖ ^ 2)) *
            ↑(Real.exp (-Real.pi * ‖u - x‖ ^ 2)) *
            (quatJ * lctKernel FM h1 quatJ (x 1) (w 1)) := by
          rw [hc1]; simp only [mul_assoc]
      _ = lctKernel FM h1 quatI (x 0) (w 0) * ↑(Real.exp (-Real.pi * ‖x‖ ^ 2)) *
            ↑(Real.exp (-Real.pi * ‖u - x‖ ^ 2)) *
            lctKernel FM h1 quatJ (x 1) (w 1) * quatJ := by
          rw [hc2.eq]; simp only [mul_assoc]
  let S : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℍ :=
    fun p ↦ qLCST (fun t _ ↦ ψ t) FM FM h1 h1 f p.1 p.2
  have hS_cont : Continuous S := continuous_qLCST_of_memLp FM FM h1 h1 hψ_mem hψ_mem
  have hprod := integrable_qLCST_mul_star_prod h1 h1 hψ_mem hg_mem hψ_mem
  have hsq_prod := integrable_norm_qLCST_sq_prod h1 h1 hψ_mem hψ_mem
  let φ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ 2 * ((S p).imI ^ 2 + (S p).imK ^ 2)
  have hφ_cont : Continuous φ := by
    have hi : Continuous fun p ↦ (S p).imI := imIQuatCLM.continuous.comp hS_cont
    have hk : Continuous fun p ↦ (S p).imK := imKQuatCLM.continuous.comp hS_cont
    exact continuous_const.mul ((hi.pow 2).add (hk.pow 2))
  have hφ_int : Integrable φ (volume.prod volume) :=
    (hsq_prod.const_mul 2).mono' hφ_cont.aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      dsimp only [φ]
      rw [Real.norm_of_nonneg (by positivity), sq ‖S p‖, ← normSq_eq_norm_mul_self, normSq_def']
      nlinarith [sq_nonneg (S p).re, sq_nonneg (S p).imJ])
  have hφ0_pos : 0 < φ (0, 0) := by
    have hqft0 : twoSidedQFT (fun x ↦ f x * star (ψ (0 - x))) 0 = (windowEnergy ψ : ℍ) := by
      rw [twoSidedQFT_def, windowEnergy_def, ← coeRealQuatCLM_apply,
        ← coeRealQuatCLM.integral_comp_comm (hψ_mem.integrable_norm_pow two_ne_zero)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [coeRealQuatCLM_apply, f, ψ]
      rw [zero_sub, gaussianSchwartz_apply, gaussianSchwartz_apply, norm_neg, star_coe, norm_coe,
        Real.norm_eq_abs, sq_abs, coe_pow]
      simp [sq]
    have hS0 : S (0, 0) = (windowEnergy ψ / (2 * Real.pi)) •
        (NormedSpace.exp (-(Real.pi / 4) • quatI) *
          NormedSpace.exp (-(Real.pi / 4) • quatJ)) := by
      dsimp only [S, FM]
      rw [qLCST_fourierMatrix_eq, smul_zero, hqft0, mul_coe_eq_smul, smul_mul_assoc, smul_smul,
        one_div_mul_eq_div]
    have himI0 : (S (0, 0)).imI = -(windowEnergy ψ / (4 * Real.pi)) := by
      have h1_coe : (↑(Real.sqrt 2 / 2) : ℍ) = ⟨Real.sqrt 2 / 2, 0, 0, 0⟩ := rfl
      have heI : NormedSpace.exp (-(Real.pi / 4) • quatI) =
          ⟨Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), 0, 0⟩ := by
        rw [exp_smul_quatI, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
          Real.sin_pi_div_four, h1_coe, quatI_def]; ext <;> simp
      have heJ : NormedSpace.exp (-(Real.pi / 4) • quatJ) =
          ⟨Real.sqrt 2 / 2, 0, -(Real.sqrt 2 / 2), 0⟩ := by
        rw [exp_smul_quatJ, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
          Real.sin_pi_div_four, h1_coe, quatJ_def]; ext <;> simp
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
      rw [hS0, heI, heJ]
      simp only [imI_smul, QuaternionAlgebra.mk_mul_mk, smul_eq_mul]
      linear_combination -(windowEnergy ψ / (8 * Real.pi)) * hsq2
    have hne : (S (0, 0)).imI ≠ 0 := by rw [himI0]; exact neg_ne_zero.mpr (by positivity)
    dsimp only [φ]; positivity
  have hφ_int_pos : 0 < ∫ p, φ p ∂(volume.prod volume) := by
    rw [integral_pos_iff_support_of_nonneg (fun p ↦ by dsimp only [φ]; positivity) hφ_int]
    exact (isOpen_ne_fun hφ_cont continuous_const).measure_pos (volume.prod volume)
      ⟨(0, 0), hφ0_pos.ne'⟩
  have hlhs_imJ : (∫ u, ∫ w, qLCST (fun t _ ↦ ψ t) FM FM h1 h1 f u w *
      star (qLCST (fun t _ ↦ ψ t) FM FM h1 h1 g u w)).imJ =
      -(windowEnergy ψ * ∫ x, ‖f x‖ ^ 2) + ∫ p, φ p ∂(volume.prod volume) := by
    rw [← integral_prod _ hprod, ← imJQuatCLM_apply, ← imJQuatCLM.integral_comp_comm hprod]
    have hpt : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        imJQuatCLM (qLCST (fun t _ ↦ ψ t) FM FM h1 h1 f p.1 p.2 *
          star (qLCST (fun t _ ↦ ψ t) FM FM h1 h1 g p.1 p.2))) =
        fun p ↦ -‖S p‖ ^ 2 + φ p :=
      funext fun p ↦ by
        dsimp only [imJQuatCLM_apply, S, φ]; rw [hSg p.1 p.2, imJ_mul_star_mul_quatJ]
    have hneg_sq : Integrable (fun p ↦ -‖S p‖ ^ 2) (volume.prod volume) := hsq_prod.neg
    rw [hpt, integral_add hneg_sq hφ_int, integral_neg, integral_prod _ hsq_prod,
      plancherel_qLCST h1 h1 hψ_mem hψ_mem]
  have hrhs_imJ : (quatL2Inner volume (windowEnergy ψ • f) g).imJ =
      -(windowEnergy ψ * ∫ x, ‖f x‖ ^ 2) := by
    have hfg := integrable_mul_star_of_memLp (hψ_mem.const_smul (windowEnergy ψ)) hg_mem
    rw [quatL2Inner_def, ← imJQuatCLM_apply, ← imJQuatCLM.integral_comp_comm hfg,
      show (fun x ↦ imJQuatCLM ((windowEnergy ψ • f) x * star (g x))) =
        fun x ↦ -(windowEnergy ψ * ‖f x‖ ^ 2) from funext fun x ↦ by
          dsimp only [imJQuatCLM_apply, Pi.smul_apply, f, g, ψ]
          rw [gaussianSchwartz_apply]
          exact imJ_smul_coe_mul_star_mul_quatJ (windowEnergy ψ) (Real.exp (-Real.pi * ‖x‖ ^ 2)),
      integral_neg, integral_const_mul]
  refine ⟨FM, FM, h1, h1, f, g, ψ, hψ_cont, hψ_int, hψ_mem,
    hg_cont, hg_int, hg_mem, hψ_cont, hψ_int, hψ_mem, hψ_ne, hint1, hΛ, fun hcontra ↦ ?_⟩
  have him := congrArg QuaternionAlgebra.imJ hcontra; linarith

/-! ### 4. Theorem 3.2: Reconstruction formulas and window-ordering counterexample -/

/-- **Weak `L²` reconstruction**: for any `f, g, ψ ∈ L²(ℝ², ℍ)` with `0 < windowEnergy ψ` and
`M₁ 0 1 ≠ 0`, `M₂ 0 1 ≠ 0`, the real `L²` inner product `(quatL2Inner volume f g).re` is recovered
from the Q-LCST cross-correlation. -/
theorem reconstruct_qLCST_weak {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f g ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hψ : MemLp ψ 2 volume)
    (hΛ : 0 < windowEnergy ψ) :
    (quatL2Inner volume f g).re =
      (1 / windowEnergy ψ) * ∫ u : EuclideanSpace ℝ (Fin 2),
        ∫ w : EuclideanSpace ℝ (Fin 2),
          (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w *
            star (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ g u w)).re := by
  rw [re_orthogonality_qLCST h₁ h₂ hf hg hψ, re_quatL2Inner_smul_left (windowEnergy ψ) hf hg,
    ← mul_assoc, one_div_mul_cancel hΛ.ne', one_mul]

private lemma stronglyMeasurable_twoSidedQLCTInv_qLCST
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) :
    StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      twoSidedQLCTInv M₁ M₂ h₁ h₂ (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1) p.2) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hS : Continuous fun q : (E × E) × E ↦ qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f q.1.1 q.2 :=
    (continuous_qLCST_of_memLp M₁ M₂ h₁ h₂ hf hψ).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hp (i : Fin 2) : Continuous fun q : (E × E) × E ↦ (q.1.2 i, q.2 i) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp
      (continuous_snd.comp continuous_fst)).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp continuous_snd)
  have hK1 : Continuous fun q : (E × E) × E ↦ lctKernel M₁ h₁ (-quatI) (q.1.2 0) (q.2 0) :=
    (continuous_lctKernel M₁ h₁ (-quatI)).comp (hp 0)
  have hK2 : Continuous fun q : (E × E) × E ↦ lctKernel M₂ h₂ (-quatJ) (q.1.2 1) (q.2 1) :=
    (continuous_lctKernel M₂ h₂ (-quatJ)).comp (hp 1)
  have hF : Continuous fun q : (E × E) × E ↦
      lctKernel M₁ h₁ (-quatI) (q.1.2 0) (q.2 0) *
        qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f q.1.1 q.2 *
        lctKernel M₂ h₂ (-quatJ) (q.1.2 1) (q.2 1) := (hK1.mul hS).mul hK2
  rw [show (fun p : E × E ↦
        twoSidedQLCTInv M₁ M₂ h₁ h₂ (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1) p.2) =
      fun p ↦ ∫ w, lctKernel M₁ h₁ (-quatI) (p.2 0) (w 0) *
        qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 w *
        lctKernel M₂ h₂ (-quatJ) (p.2 1) (w 1) from
      funext fun p ↦ twoSidedQLCTInv_def M₁ M₂ h₁ h₂ _ p.2]
  exact hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure E))

/-- **Almost-everywhere `L²` reconstruction for general quaternion windows**: for any
`f, ψ ∈ L²(ℝ², ℍ)` with `0 < windowEnergy ψ` and slicewise integrable `qLCST` for a.e. `u`,
right-multiplying `twoSidedQLCTInv` by `ψ (u - x)` and integrating over `u` recovers `f` almost
everywhere. -/
theorem reconstruct_qLCST_ae {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) (hΛ : 0 < windowEnergy ψ)
    (hInt : ∀ᵐ u ∂volume,
      Integrable (fun w ↦ qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w) volume) :
    (fun x ↦ (1 / windowEnergy ψ) •
      ∫ u : EuclideanSpace ℝ (Fin 2),
        twoSidedQLCTInv M₁ M₂ h₁ h₂ (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) x * ψ (u - x))
      =ᵐ[volume] f := by
  let E := EuclideanSpace ℝ (Fin 2)
  let f₀ := hf.aestronglyMeasurable.mk f
  let ψ₀ := hψ.aestronglyMeasurable.mk ψ
  have hf₀_ae : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hψ₀_ae : ψ =ᵐ[volume] ψ₀ := hψ.aestronglyMeasurable.ae_eq_mk
  have hsm_lhs := stronglyMeasurable_twoSidedQLCTInv_qLCST M₁ M₂ h₁ h₂ hf hψ
  have hsm_rhs : StronglyMeasurable (fun p : E × E ↦ f₀ p.2 * star (ψ₀ (p.1 - p.2))) :=
    (hf.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd).mul
      (hψ.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
        (measurable_fst.sub measurable_snd)).star
  have hae_ux : ∀ᵐ u ∂volume, ∀ᵐ x ∂volume,
      twoSidedQLCTInv M₁ M₂ h₁ h₂ (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) x =
        f₀ x * star (ψ₀ (u - x)) := by
    filter_upwards [hInt] with u hu
    filter_upwards [twoSidedQLCTInv_qLCST_ae h₁ h₂ hf hψ u hu, hf₀_ae,
      (Measure.measurePreserving_sub_left volume u).quasiMeasurePreserving.ae_eq_comp hψ₀_ae]
      with x hx hfx hψx
    dsimp only [Function.comp_apply] at hψx
    rw [hx, hfx, hψx]
  have hae_xu := (Measure.ae_ae_comm (μ := (volume : Measure E)) (ν := (volume : Measure E))
    (hsm_lhs.measurableSet_eq_fun hsm_rhs)).mp hae_ux
  filter_upwards [hae_xu, hf₀_ae] with x hx hfx
  have hcongr : (fun u ↦
      twoSidedQLCTInv M₁ M₂ h₁ h₂
        (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) x * ψ (u - x)) =ᵐ[volume]
      fun u ↦ ‖ψ (u - x)‖ ^ 2 • f x := by
    filter_upwards [hx,
      (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae_eq_comp hψ₀_ae.symm]
      with u hu hψu
    dsimp only [Function.comp_apply] at hψu
    rw [hu, ← hfx, hψu, mul_assoc, star_mul_self_eq_coe_norm_sq, mul_coe_eq_smul]
  rw [integral_congr_ae hcongr, integral_smul_const,
    integral_sub_right_eq_self (fun u ↦ ‖ψ u‖ ^ 2) x, ← windowEnergy_def, smul_smul,
    one_div_mul_cancel hΛ.ne', one_smul]

/-- **Pointwise reconstruction for continuous `L²` signals and quaternion windows**: for
continuous `f, ψ ∈ L²(ℝ², ℍ)` with `0 < windowEnergy ψ` and slicewise integrable `qLCST`,
`f x` is reconstructed pointwise at every `x ∈ ℝ²`. -/
theorem reconstruct_qLCST_of_continuous {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf_cont : Continuous f) (hψ_cont : Continuous ψ)
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) (hΛ : 0 < windowEnergy ψ)
    (hInt : ∀ u, Integrable (fun w ↦ qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w) volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (1 / windowEnergy ψ) •
      (∫ u : EuclideanSpace ℝ (Fin 2),
        twoSidedQLCTInv M₁ M₂ h₁ h₂ (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) x * ψ (u - x)) =
      f x := by
  have hcongr : (fun u ↦
      twoSidedQLCTInv M₁ M₂ h₁ h₂ (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) x * ψ (u - x)) =
      fun u ↦ ‖ψ (u - x)‖ ^ 2 • f x :=
    funext fun u ↦ by
      rw [twoSidedQLCTInv_qLCST_of_continuous h₁ h₂ hf_cont hψ_cont hf hψ u (hInt u) x,
        mul_assoc, star_mul_self_eq_coe_norm_sq, mul_coe_eq_smul]
  rw [hcongr, integral_smul_const, integral_sub_right_eq_self (fun u ↦ ‖ψ u‖ ^ 2) x,
    ← windowEnergy_def, smul_smul, one_div_mul_cancel hΛ.ne', one_smul]

private lemma integrable_qLCST_of_schwartz {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) (u : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun w ↦ qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w) volume := by
  have hψ_tg : (fun x : EuclideanSpace ℝ (Fin 2) ↦ star (ψ (u - x))).HasTemperateGrowth :=
    (ψ.postcompCLM starQuatCLM).hasTemperateGrowth.comp
      ((Function.HasTemperateGrowth.const u).sub Function.HasTemperateGrowth.id)
  let Fu : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
    SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ) hψ_tg f
  have hq : (fun w ↦ qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w) =
      ⇑(twoSidedQLCTSchwartz M₁ M₂ h₁ h₂ Fu) :=
    funext fun w ↦ by rw [twoSidedQLCTSchwartz_apply, qLCST_eq_twoSidedQLCT]; rfl
  rw [hq]; exact (twoSidedQLCTSchwartz M₁ M₂ h₁ h₂ Fu).integrable

/-- **Unconditional Schwartz reconstruction**: for any Schwartz signal `f : 𝓢(ℝ², ℍ)` and
non-zero Schwartz window `ψ : 𝓢(ℝ², ℍ)` (`M₁ 0 1 ≠ 0`, `M₂ 0 1 ≠ 0`), pointwise reconstruction
holds at every `x ∈ ℝ²` without auxiliary integrability hypotheses. -/
theorem reconstruct_qLCST_schwartz {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) (hψ_ne : ψ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (1 / windowEnergy ψ) •
      (∫ u : EuclideanSpace ℝ (Fin 2),
        twoSidedQLCTInv M₁ M₂ h₁ h₂ (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) x * ψ (u - x)) =
      f x := by
  have hne_ae : ¬ ((ψ : EuclideanSpace ℝ (Fin 2) → ℍ) =ᵐ[volume] 0) := fun h0 ↦
    hψ_ne (SchwartzMap.ext (congrFun ((ψ.continuous.ae_eq_iff_eq volume continuous_const).mp h0)))
  exact reconstruct_qLCST_of_continuous h₁ h₂ f.continuous ψ.continuous (f.memLp 2) (ψ.memLp 2)
    (windowEnergy_pos (ψ.memLp 2) hne_ae) (integrable_qLCST_of_schwartz h₁ h₂ f ψ) x

private lemma integrable_qlctInv_integrand (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {g : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : Integrable g volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦
      lctKernel M₁ h₁ (-quatI) (x 0) (w 0) * g w *
        lctKernel M₂ h₂ (-quatJ) (x 1) (w 1)) volume := by
  have hL := (continuous_lctKernel_right M₁ h₁ (-quatI) (x 0)).comp
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have hR := (continuous_lctKernel_right M₂ h₂ (-quatJ) (x 1)).comp
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  let c := (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * (1 / Real.sqrt (2 * Real.pi * |M₂ 0 1|))
  refine (hg.norm.const_mul c).mono'
    ((hL.aestronglyMeasurable.mul hg.aestronglyMeasurable).mul hR.aestronglyMeasurable)
    (Eventually.of_forall fun w ↦ ?_)
  rw [norm_mul, norm_mul, norm_lctKernel (by simp) (by simp) h₁,
    norm_lctKernel (by simp) (by simp) h₂]
  dsimp only [c]; ring_nf; rfl

/-- **Left-placed window reconstruction for commuting windows**: whenever `ψ (u - x)` commutes
with `lctKernel M₂ h₂ (-quatJ) (x 1) (w 1)` for all `u, w`, placing `ψ (u - x)` to the left of
the second inverse kernel inside the double integral reconstructs `f x`. -/
theorem reconstruct_qLCST_of_commute {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf_cont : Continuous f) (hψ_cont : Continuous ψ)
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) (hΛ : 0 < windowEnergy ψ)
    (hInt : ∀ u, Integrable (fun w ↦ qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w) volume)
    (x : EuclideanSpace ℝ (Fin 2))
    (hcomm : ∀ u w : EuclideanSpace ℝ (Fin 2),
      Commute (ψ (u - x)) (lctKernel M₂ h₂ (-quatJ) (x 1) (w 1))) :
    (1 / windowEnergy ψ) •
      (∫ u : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
        lctKernel M₁ h₁ (-quatI) (x 0) (w 0) * qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w *
          ψ (u - x) * lctKernel M₂ h₂ (-quatJ) (x 1) (w 1)) = f x := by
  have Dinner (u : EuclideanSpace ℝ (Fin 2)) :
      (∫ w : EuclideanSpace ℝ (Fin 2),
        lctKernel M₁ h₁ (-quatI) (x 0) (w 0) * qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w *
          ψ (u - x) * lctKernel M₂ h₂ (-quatJ) (x 1) (w 1)) =
        twoSidedQLCTInv M₁ M₂ h₁ h₂ (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) x * ψ (u - x) := by
    have hinv_int := integrable_qlctInv_integrand M₁ M₂ h₁ h₂ (hInt u) x
    rw [twoSidedQLCTInv_def, ← rightMulQuatCLM_apply,
      ← (rightMulQuatCLM (ψ (u - x))).integral_comp_comm hinv_int]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by
      dsimp only [rightMulQuatCLM_apply]; rw [mul_assoc _ (ψ (u - x)), (hcomm u w).eq, ← mul_assoc])
  simp only [Dinner]
  exact reconstruct_qLCST_of_continuous h₁ h₂ hf_cont hψ_cont hf hψ hΛ hInt x

/-- **Left-placed window reconstruction for real-valued windows**: for any real-valued continuous
`L²` window `ψ : ℝ² → ℝ` with `0 < windowEnergy (fun t ↦ (ψ t : ℍ))`, reconstruction holds with
`(ψ (u - x) : ℍ)` placed to the left of `lctKernel M₂ h₂ (-quatJ)`. -/
theorem reconstruct_qLCST_real_window {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_cont : Continuous f) (hψ_cont : Continuous ψ)
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume)
    (hΛ : 0 < windowEnergy (fun t ↦ (ψ t : ℍ)))
    (hInt : ∀ u, Integrable (fun w ↦ qLCST (fun t _ ↦ (ψ t : ℍ)) M₁ M₂ h₁ h₂ f u w) volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (1 / windowEnergy (fun t ↦ (ψ t : ℍ))) •
      (∫ u : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
        lctKernel M₁ h₁ (-quatI) (x 0) (w 0) *
          qLCST (fun t _ ↦ (ψ t : ℍ)) M₁ M₂ h₁ h₂ f u w *
          (ψ (u - x) : ℍ) * lctKernel M₂ h₂ (-quatJ) (x 1) (w 1)) = f x := by
  have hψ_quat_mem : MemLp (fun t ↦ (ψ t : ℍ)) 2 volume :=
    hψ.norm.mono' (coeRealQuatCLM.continuous.comp hψ_cont).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by rw [norm_coe])
  exact reconstruct_qLCST_of_commute h₁ h₂ hf_cont (coeRealQuatCLM.continuous.comp hψ_cont)
    hf hψ_quat_mem hΛ hInt x fun u w ↦ Algebra.commutes (ψ (u - x)) _

private lemma imJ_star_add_quatI_mul_add_quatK (r s : ℝ) :
    (star ((r : ℍ) + s • quatI) * ((r : ℍ) + s • quatK)).imJ = s ^ 2 := by
  simp [quatI_def, quatK_def]; ring

/-- **Counterexample to left-placed quaternion window factor ordering**: there exist
`M₁ = M₂ = Matrix.SpecialLinearGroup.fourierMatrix`, a real Gaussian Schwartz signal `f`, and a
quaternion-valued Schwartz window `ψ` satisfying all standing hypotheses (`∫ ψ = 1`,
`0 < windowEnergy ψ`, and slicewise integrability `∀ u, Integrable (qLCST ... u)`) such that
placing `ψ (u - x)` to the left of `lctKernel M₂ h₂ (-quatJ)` does not recover `f x` at `x = 0`.
-/
theorem reconstruct_qLCST_swapped_window_ne_example :
    ∃ (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
      (f ψ : EuclideanSpace ℝ (Fin 2) → ℍ) (x : EuclideanSpace ℝ (Fin 2)),
      Continuous f ∧ Integrable f volume ∧ MemLp f 2 volume ∧
      Continuous ψ ∧ Integrable ψ volume ∧ MemLp ψ 2 volume ∧
      ¬ (ψ =ᵐ[volume] 0) ∧ (∫ t, ψ t) = 1 ∧ 0 < windowEnergy ψ ∧
      (∀ u, Integrable (fun w ↦ qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w) volume) ∧
      Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦ ∫ w : EuclideanSpace ℝ (Fin 2),
        lctKernel M₁ h₁ (-quatI) (x 0) (w 0) * qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w *
          ψ (u - x) * lctKernel M₂ h₂ (-quatJ) (x 1) (w 1)) volume ∧
      (1 / windowEnergy ψ) •
        (∫ u : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
          lctKernel M₁ h₁ (-quatI) (x 0) (w 0) * qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w *
            ψ (u - x) * lctKernel M₂ h₂ (-quatJ) (x 1) (w 1)) ≠ f x := by
  let FM := Matrix.SpecialLinearGroup.fourierMatrix
  have hlin_tg : (fun t : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℍ) + t 0 • quatI).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (1 : ℍ)).add
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).hasTemperateGrowth.smul
        (Function.HasTemperateGrowth.const quatI))
  let ψS : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
    SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ) hlin_tg gaussianSchwartz
  let f : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑gaussianSchwartz
  let ψ : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑ψS
  have hψ_apply (t : EuclideanSpace ℝ (Fin 2)) :
      ψ t = (Real.exp (-Real.pi * ‖t‖ ^ 2) : ℍ) +
        (t 0 * Real.exp (-Real.pi * ‖t‖ ^ 2)) • quatI := by
    change gaussianSchwartz t * ((1 : ℍ) + t 0 • quatI) = _
    rw [gaussianSchwartz_apply, mul_add, mul_one, mul_smul_comm, coe_mul_eq_smul, smul_smul,
      mul_comm]
  have h1 : FM 0 1 ≠ 0 := by simp [FM]
  have hf_cont : Continuous f := gaussianSchwartz.continuous
  have hf_int : Integrable f volume := gaussianSchwartz.integrable
  have hf_mem : MemLp f 2 volume := gaussianSchwartz.memLp 2
  have hψ_cont : Continuous ψ := ψS.continuous
  have hψ_int : Integrable ψ volume := ψS.integrable
  have hψ_mem : MemLp ψ 2 volume := ψS.memLp 2
  have hInt : ∀ u, Integrable
      (fun w ↦ qLCST (fun t _ ↦ ψ t) FM FM h1 h1 f u w) volume :=
    integrable_qLCST_of_schwartz h1 h1 gaussianSchwartz ψS
  have hodd_int : (∫ t : EuclideanSpace ℝ (Fin 2),
      (t 0 * Real.exp (-Real.pi * ‖t‖ ^ 2)) • quatI) = 0 := by
    let h : EuclideanSpace ℝ (Fin 2) → ℍ :=
      fun t ↦ (t 0 * Real.exp (-Real.pi * ‖t‖ ^ 2)) • quatI
    have hneg := integral_neg_eq_self h volume
    have hpt (t : EuclideanSpace ℝ (Fin 2)) : h (-t) = -h t := by
      dsimp only [h]; rw [PiLp.neg_apply, norm_neg, neg_mul, neg_smul]
    simp_rw [hpt, integral_neg] at hneg
    have h2 : (2 : ℝ) • ∫ t, h t = 0 := by
      rw [two_smul]; nth_rw 2 [← hneg]; exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hint1 : (∫ t, ψ t) = 1 := by
    have hsub : Integrable (fun t : EuclideanSpace ℝ (Fin 2) ↦
        (t 0 * Real.exp (-Real.pi * ‖t‖ ^ 2)) • quatI) volume :=
      (hψ_int.sub hf_int).congr (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.sub_apply]; rw [hψ_apply]; dsimp only [f]
        rw [gaussianSchwartz_apply, add_sub_cancel_left])
    rw [show ψ = fun t ↦ f t + (t 0 * Real.exp (-Real.pi * ‖t‖ ^ 2)) • quatI from
        funext fun t ↦ by dsimp only [f]; rw [hψ_apply, gaussianSchwartz_apply],
      integral_add hf_int hsub, integral_gaussianSchwartz, hodd_int, add_zero]
  have hψ_ne : ¬ (ψ =ᵐ[volume] 0) := fun h0 ↦
    zero_ne_one ((integral_eq_zero_of_ae h0).symm.trans hint1)
  have hΛ : 0 < windowEnergy ψ := windowEnergy_pos hψ_mem hψ_ne
  let c : ℝ := 1 / Real.sqrt (2 * Real.pi)
  have hc_ne : c ≠ 0 := by dsimp only [c]; positivity
  let Eplus : ℍ := NormedSpace.exp ((Real.pi / 4) • quatJ)
  let Eminus : ℍ := NormedSpace.exp (-(Real.pi / 4) • quatJ)
  have hE1 : (c • Eplus) * (c⁻¹ • Eminus) = 1 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
    dsimp only [Eplus, Eminus]
    rw [← exp_smul_quatJ_add, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hE2 : (c⁻¹ • Eminus) * (c • Eplus) = 1 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    dsimp only [Eplus, Eminus]
    rw [← exp_smul_quatJ_add, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hK2_zero (w : ℝ) : lctKernel FM h1 (-quatJ) 0 w = c • Eplus := by
    dsimp only [FM]
    rw [lctKernel_fourierMatrix, zero_mul, zero_add, smul_neg, ← neg_smul, neg_neg]
  have Dinner (u : EuclideanSpace ℝ (Fin 2)) :
      (∫ w : EuclideanSpace ℝ (Fin 2),
        lctKernel FM h1 (-quatI) ((0 : EuclideanSpace ℝ (Fin 2)) 0) (w 0) *
          qLCST (fun t _ ↦ ψ t) FM FM h1 h1 f u w * ψ (u - 0) *
          lctKernel FM h1 (-quatJ) ((0 : EuclideanSpace ℝ (Fin 2)) 1) (w 1)) =
        star (ψ u) * (Eminus * ψ u * Eplus) := by
    let R := rightMulInvCLE (c • Eplus) (c⁻¹ • Eminus) hE1 hE2
    have hinv0 := twoSidedQLCTInv_qLCST_of_continuous h1 h1 hf_cont hψ_cont hf_mem hψ_mem u
      (hInt u) 0
    have hf0 : f 0 = 1 := by
      dsimp only [f]; rw [gaussianSchwartz_apply, norm_zero, sq, mul_zero, mul_zero,
        Real.exp_zero, coe_one]
    rw [hf0, one_mul, sub_zero] at hinv0
    have hR_eq : R (∫ w : EuclideanSpace ℝ (Fin 2), lctKernel FM h1 (-quatI) 0 (w 0) *
        qLCST (fun t _ ↦ ψ t) FM FM h1 h1 f u w) = star (ψ u) := by
      rw [← R.integral_comp_comm (μ := volume), ← hinv0, twoSidedQLCTInv_def]
      exact integral_congr_ae (Eventually.of_forall fun w ↦ by
        dsimp only [R]; rw [rightMulInvCLE_apply]; simp only [PiLp.zero_apply, hK2_zero])
    have hI_eq : (∫ w : EuclideanSpace ℝ (Fin 2), lctKernel FM h1 (-quatI) 0 (w 0) *
        qLCST (fun t _ ↦ ψ t) FM FM h1 h1 f u w) =
        star (ψ u) * (c⁻¹ • Eminus) := by
      have hI := congrArg R.symm hR_eq
      rwa [R.symm_apply_apply, rightMulInvCLE_symm_apply] at hI
    have hIntL : Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦
        lctKernel FM h1 (-quatI) 0 (w 0) *
          qLCST (fun t _ ↦ ψ t) FM FM h1 h1 f u w) volume := by
      have hinv_int := integrable_qlctInv_integrand FM FM h1 h1 (hInt u) 0
      exact (R.symm.toContinuousLinearMap.integrable_comp hinv_int).congr
        (Eventually.of_forall fun w ↦ by
          dsimp only [Function.comp_apply, R]
          rw [ContinuousLinearEquiv.coe_coe, rightMulInvCLE_symm_apply]
          simp only [PiLp.zero_apply, hK2_zero, mul_assoc, hE1, mul_one])
    simp only [PiLp.zero_apply, sub_zero, hK2_zero]
    have hpull := (rightMulQuatCLM (ψ u * (c • Eplus))).integral_comp_comm hIntL
    dsimp only [rightMulQuatCLM_apply] at hpull
    have hassoc : (fun w : EuclideanSpace ℝ (Fin 2) ↦
        lctKernel FM h1 (-quatI) 0 (w 0) *
          qLCST (fun t _ ↦ ψ t) FM FM h1 h1 f u w * ψ u * (c • Eplus)) =
        fun w ↦ lctKernel FM h1 (-quatI) 0 (w 0) *
          qLCST (fun t _ ↦ ψ t) FM FM h1 h1 f u w * (ψ u * (c • Eplus)) :=
      funext fun _ ↦ mul_assoc _ _ _
    rw [hassoc, hpull, hI_eq]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hc_ne, one_smul, mul_assoc]
  have himJ_pt (u : EuclideanSpace ℝ (Fin 2)) :
      (star (ψ u) * (Eminus * ψ u * Eplus)).imJ = (u 0 * Real.exp (-Real.pi * ‖u‖ ^ 2)) ^ 2 := by
    have h1_coe : (↑(Real.sqrt 2 / 2) : ℍ) = (Real.sqrt 2 / 2) • (1 : ℍ) :=
      (mul_one _).symm.trans (coe_mul_eq_smul _ 1)
    have hEm : Eminus = (Real.sqrt 2 / 2) • (1 - quatJ) := by
      dsimp only [Eminus]
      rw [exp_smul_quatJ, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
        Real.sin_pi_div_four, h1_coe, neg_smul, smul_sub, sub_eq_add_neg]
    have hEp : Eplus = (Real.sqrt 2 / 2) • (1 + quatJ) := by
      dsimp only [Eplus]
      rw [exp_smul_quatJ, Real.cos_pi_div_four, Real.sin_pi_div_four, h1_coe, smul_add]
    have hconjI : Eminus * quatI * Eplus = quatK := by
      have hsq : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
        rw [show Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 ^ 2 / 4 by ring,
          Real.sq_sqrt (by positivity)]; norm_num
      have hprod : (1 - quatJ) * quatI * (1 + quatJ) = (2 : ℝ) • quatK := by ext <;> simp; norm_num
      rw [hEm, hEp, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, hsq, hprod,
        smul_smul]; norm_num
    have hE0 : Eminus * Eplus = 1 := by
      dsimp only [Eminus, Eplus]
      rw [← exp_smul_quatJ_add, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    set r := Real.exp (-Real.pi * ‖u‖ ^ 2)
    set s := u 0 * Real.exp (-Real.pi * ‖u‖ ^ 2)
    have hmid : Eminus * ψ u * Eplus = (r : ℍ) + s • quatK := by
      rw [hψ_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hconjI,
        mul_coe_eq_smul, smul_mul_assoc, hE0, ← coe_mul_eq_smul, mul_one]
    rw [hmid, hψ_apply, imJ_star_add_quatI_mul_add_quatK]
  let s_sq : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (u 0 * Real.exp (-Real.pi * ‖u‖ ^ 2)) ^ 2
  have hs_cont : Continuous s_sq := by
    dsimp only [s_sq]; have := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0; fun_prop
  have hs_int : Integrable s_sq volume :=
    (hψ_mem.integrable_norm_pow two_ne_zero).mono' hs_cont.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        dsimp only [s_sq]
        rw [Real.norm_of_nonneg (sq_nonneg _), sq ‖ψ u‖, ← normSq_eq_norm_mul_self, hψ_apply,
          normSq_def']
        simp only [re_add, re_coe, re_smul, re_quatI, smul_eq_mul, mul_zero, add_zero,
          imI_add, imI_coe, imI_smul, imI_quatI, mul_one, zero_add]
        nlinarith [sq_nonneg (Real.exp (-Real.pi * ‖u‖ ^ 2)), sq_nonneg (ψ u).imJ,
          sq_nonneg (ψ u).imK])
  have houter_int : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
      star (ψ u) * (Eminus * ψ u * Eplus)) volume := by
    have hc : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
        star (ψ u) * (Eminus * ψ u * Eplus)) := by fun_prop
    refine (hψ_mem.integrable_norm_pow two_ne_zero).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    have hn1 : ‖Eminus‖ = 1 := by dsimp only [Eminus]; rw [norm_exp_smul_quatJ]
    have hn2 : ‖Eplus‖ = 1 := by dsimp only [Eplus]; rw [norm_exp_smul_quatJ]
    rw [norm_mul, Quaternion.norm_star, norm_mul, norm_mul, hn1, hn2, one_mul, mul_one, sq]
  have hs_pos : 0 < ∫ u, s_sq u := by
    rw [integral_pos_iff_support_of_nonneg (fun u ↦ sq_nonneg _) hs_int]
    refine (isOpen_ne_fun hs_cont continuous_const).measure_pos volume
      ⟨WithLp.toLp 2 ![1, 0], ?_⟩
    change (1 * Real.exp _) ^ 2 ≠ 0
    rw [one_mul]
    exact (pow_pos (Real.exp_pos _) 2).ne'
  refine ⟨FM, FM, h1, h1, f, ψ, 0, hf_cont, hf_int, hf_mem,
    hψ_cont, hψ_int, hψ_mem, hψ_ne, hint1, hΛ, hInt,
    houter_int.congr (Eventually.of_forall fun u ↦ (Dinner u).symm), fun hcontra ↦ ?_⟩
  have him := congrArg QuaternionAlgebra.imJ hcontra
  simp_rw [Dinner] at him
  rw [imJ_smul, ← imJQuatCLM_apply, ← imJQuatCLM.integral_comp_comm houter_int,
    show (fun x ↦ imJQuatCLM (star (ψ x) * (Eminus * ψ x * Eplus))) = s_sq from
      funext himJ_pt] at him
  have hf0_imJ : (f 0).imJ = 0 := by dsimp only [f]; rw [gaussianSchwartz_apply, imJ_coe]
  rw [hf0_imJ, smul_eq_mul] at him
  have hlhs_pos : 0 < 1 / windowEnergy ψ * ∫ u, s_sq u := mul_pos (by positivity) hs_pos
  linarith

end Papers.arxiv_2110_02170
