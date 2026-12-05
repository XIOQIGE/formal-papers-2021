module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Silva Botelho, "A convex dual
   formulation for a large class of non-convex models in variational optimization",
   arXiv:2110.00994 (v2), https://arxiv.org/abs/2110.00994. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00994.PolarDuality

/-!
# Three-Dimensional Sobolev–Poincaré Inequality and Origin Stability (`v2`)

This module establishes the quantitative Sobolev–Poincaré estimate on $W_0^{1,2}(\Omega)$ for
bounded open domains $\Omega \subset \mathbb{R}^3$ and deduces strict origin stability
$0 \in (A^+)^0 \subseteq A^+$ (and $0 \in (A_h^+)^0 \subseteq A_h^+$ on any subspace $U_h$):

1. `Papers.arxiv_2110_00994.primalGradient_ne_zero_of_ne_zero`: strict positivity of
   $\int_\Omega |\nabla \phi|^2\,dx$ for nonzero $\phi \in W_0^{1,2}(\Omega)$ via the 3D critical
   Sobolev embedding.
2. `Papers.arxiv_2110_00994.poincareConstant`,
   `Papers.arxiv_2110_00994.integral_primalValue_sq_le_poincareConstant_mul_gradient_sq`:
   3D Sobolev–Poincaré inequality on bounded $\Omega \subset \mathbb{R}^3$.
3. `Papers.arxiv_2110_00994.zero_mem_stabilitySetAPlusInterior_of_gt_poincareConstant` and
   `Papers.arxiv_2110_00994.zero_mem_stabilitySetAPlusSub_of_gt_poincareConstant`: strict origin
   stability whenever $2\alpha\beta C_P(\Omega) < \gamma$.
-/

public section

namespace Papers.arxiv_2110_00994

open Filter MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

private theorem sobolev_exp_three_six :
    (6 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ Euclidean3 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat]
  have h6 : (6 : ℝ≥0∞) = ↑(6 : ℝ≥0) := rfl
  have h3 : (3 : ℝ≥0∞) = ↑(3 : ℝ≥0) := rfl
  have h2 : (2 : ℝ≥0∞) = ↑(2 : ℝ≥0) := rfl
  rw [h6, h3, h2, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
    ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
  exact congrArg ENNReal.ofNNReal (by norm_num)

/-- Every nonzero $\phi \in W_0^{1,2}(\Omega)$ has strictly positive weak-gradient $L^2(\Omega)$
norm and strictly positive Dirichlet energy $\int_\Omega |\nabla \phi|^2\,dx > 0$. -/
theorem primalGradient_ne_zero_of_ne_zero {Omega : Opens Euclidean3}
    {φ : PrimalSpace Omega} (hφ : φ ≠ 0) :
    ‖primalGradient φ‖ ≠ 0 ∧ 0 < ∫ x, ‖primalGradient φ x‖ ^ 2 ∂(domainMeasure Omega) := by
  have hp6 : (6 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hexp := sobolev_exp_three_six
  have : Fact (1 ≤ (6 : ℝ≥0∞)) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hne : ‖primalGradient φ‖ ≠ 0 := fun hzero ↦ hφ <| by
    apply W1p0.sobolevEmbeddingL_injective hp6 hexp
    rw [map_zero]
    have hle := W1p0.norm_sobolevEmbeddingL_le hp6 hexp φ
    rw [← primalGradient_def, hzero, mul_zero] at hle
    exact norm_le_zero_iff.mp hle
  refine ⟨hne, ?_⟩
  rw [primalGradient_def,
    W1p.integral_norm_gradient_sq_eq_norm_gradient_sq
      (φ : W1p (volume : Measure Euclidean3) Omega 2),
    ← primalGradient_def]
  exact sq_pos_of_ne_zero hne

/-- Sobolev–Poincaré constant $C_P(\Omega) = S_2^2 |\Omega|^{2/3}$ for $W_0^{1,2}(\Omega)$ on an
open domain $\Omega \subset \mathbb{R}^3$, obtained by combining the 3D critical Sobolev embedding
$W_0^{1,2}(\Omega) \hookrightarrow L^6(\Omega)$ with Hölder's inequality on $\Omega$. -/
noncomputable def poincareConstant (Omega : Opens Euclidean3) : ℝ :=
  (SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euclidean3) (2 : ℝ≥0∞).toReal : ℝ) ^ 2 *
    (volume : Measure Euclidean3).real ((Omega : Set Euclidean3) ∩ Set.univ) ^
      (1 - 2 / (6 : ℝ≥0∞).toReal)

theorem poincareConstant_def (Omega : Opens Euclidean3) :
    poincareConstant Omega =
      (SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euclidean3) (2 : ℝ≥0∞).toReal : ℝ) ^ 2 *
        (volume : Measure Euclidean3).real ((Omega : Set Euclidean3) ∩ Set.univ) ^
          (1 - 2 / (6 : ℝ≥0∞).toReal) := by
  rfl

/-- Three-dimensional Sobolev–Poincaré inequality on $W_0^{1,2}(\Omega)$ for a bounded open domain
$\Omega \subset \mathbb{R}^3$: for every $\phi \in W_0^{1,2}(\Omega)$,
$$\int_\Omega \phi(x)^2\,dx \le C_P(\Omega) \int_\Omega |\nabla \phi(x)|^2\,dx.$$ -/
theorem integral_primalValue_sq_le_poincareConstant_mul_gradient_sq {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) :
    0 ≤ poincareConstant Omega ∧
      ∀ φ : PrimalSpace Omega,
        ∫ x, (primalValue φ x) ^ 2 ∂(domainMeasure Omega) ≤
          poincareConstant Omega * ∫ x, ‖primalGradient φ x‖ ^ 2 ∂(domainMeasure Omega) := by
  refine ⟨by rw [poincareConstant_def]; positivity, fun φ ↦ ?_⟩
  have hp6 : (6 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hq : (2 : ℝ≥0∞) ≤ 6 := by norm_num
  have hexp := sobolev_exp_three_six
  have hS := W1p.eLpNorm_value_le_mul_enorm_gradient hp6 hexp
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 φ.2)
  have hAfin : (volume : Measure Euclidean3) ((Omega : Set Euclidean3) ∩ Set.univ) ≠ ⊤ := by
    rw [Set.inter_univ]; exact hOmega.measure_lt_top.ne
  have hvA : ∀ᵐ x ∂(volume : Measure Euclidean3).restrict (Omega : Set Euclidean3),
      x ∉ (Set.univ : Set Euclidean3) →
        W1p.value (φ : W1p (volume : Measure Euclidean3) Omega 2) x = 0 :=
    Filter.Eventually.of_forall fun x hx ↦ False.elim (hx (Set.mem_univ x))
  have hle := W1p.integral_value_sq_le_of_eLpNorm_le hq hS hAfin hvA
  rw [primalValue_def, primalGradient_def,
    W1p.integral_norm_gradient_sq_eq_norm_gradient_sq
      (φ : W1p (volume : Measure Euclidean3) Omega 2),
    poincareConstant_def]
  linarith

/-- On a bounded open domain $\Omega \subset \mathbb{R}^3$, if $0 \le 2\alpha\beta$ and
$2\alpha\beta C_P(\Omega) < \gamma$, then the zero state $0 \in W_0^{1,2}(\Omega)$ lies in the
strict stability domain $(A^+)^0$. -/
theorem zero_mem_stabilitySetAPlusInterior_of_gt_poincareConstant {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β : ℝ}
    (hαβ : 0 ≤ 2 * α * β) (hγ : 2 * α * β * poincareConstant Omega < γ) :
    (0 : PrimalSpace Omega) ∈ stabilitySetAPlusInterior γ α β := by
  rw [mem_stabilitySetAPlusInterior_iff]
  intro φ hφ
  rw [secondVarJ_def, primalValue_zero]
  have hcongr :
      ∫ x, (6 * α * ((0 : DualSpace Omega) x) ^ 2 - 2 * α * β) * (primalValue φ x) ^ 2
        ∂(domainMeasure Omega) =
      -(2 * α * β) * ∫ x, (primalValue φ x) ^ 2 ∂(domainMeasure Omega) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (domainMeasure Omega)] with x hx
    rw [hx, Pi.zero_apply]
    ring
  rw [hcongr]
  have hpoin := (integral_primalValue_sq_le_poincareConstant_mul_gradient_sq hOmega).2 φ
  have hmul : (2 * α * β) * ∫ x, (primalValue φ x) ^ 2 ∂(domainMeasure Omega) ≤
      (2 * α * β * poincareConstant Omega) *
        ∫ x, ‖primalGradient φ x‖ ^ 2 ∂(domainMeasure Omega) := by
    calc
      (2 * α * β) * ∫ x, (primalValue φ x) ^ 2 ∂(domainMeasure Omega) ≤
          (2 * α * β) * (poincareConstant Omega *
            ∫ x, ‖primalGradient φ x‖ ^ 2 ∂(domainMeasure Omega)) :=
        mul_le_mul_of_nonneg_left hpoin hαβ
      _ = (2 * α * β * poincareConstant Omega) *
          ∫ x, ‖primalGradient φ x‖ ^ 2 ∂(domainMeasure Omega) := by ring
  have hgrad_pos := (primalGradient_ne_zero_of_ne_zero hφ).2
  have hstrict : (2 * α * β * poincareConstant Omega) *
      ∫ x, ‖primalGradient φ x‖ ^ 2 ∂(domainMeasure Omega) <
      γ * ∫ x, ‖primalGradient φ x‖ ^ 2 ∂(domainMeasure Omega) :=
    mul_lt_mul_of_pos_right hγ hgrad_pos
  linarith

/-- On any subspace $U_h \subseteq W_0^{1,2}(\Omega)$, if $0 \le 2\alpha\beta$ and
$2\alpha\beta C_P(\Omega) < \gamma$, then $0 \in (A_h^+)^0 \subseteq A_h^+$. -/
theorem zero_mem_stabilitySetAPlusInteriorSub_of_gt_poincareConstant {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β : ℝ}
    (hαβ : 0 ≤ 2 * α * β) (hγ : 2 * α * β * poincareConstant Omega < γ)
    (Uh : Submodule ℝ (PrimalSpace Omega)) :
    (0 : Uh) ∈ stabilitySetAPlusInteriorSub γ α β Uh := by
  have h0 := zero_mem_stabilitySetAPlusInterior_of_gt_poincareConstant hOmega hαβ hγ
  rw [mem_stabilitySetAPlusInteriorSub_iff]
  intro φ hφ
  exact (mem_stabilitySetAPlusInterior_iff.mp h0) φ.1 (fun h ↦ hφ (Subtype.ext h))

end Papers.arxiv_2110_00994
