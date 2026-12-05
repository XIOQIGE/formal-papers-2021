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

public import Papers.arxiv_2110_00994.DualConvexity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Section 1: Closedness of $A_h^+$, Openness of $(A_h^+)^0$, and Attainment of $G^*$ (`v2`)

Part 4 of the Section 1 finite-dimensional convex duality theory on $U_h \subseteq
W_0^{1,2}(\Omega)$ from Fabio Silva Botelho (`arXiv:2110.00994v2`, `main.tex`, lines 72--93):
closedness of $A_h^+$, directional openness of $(A_h^+)^0$, upper boundedness and attainment of
the Legendre conjugate $G^*$, and identification of maximizers via Gateaux differentiability.
-/

public section

namespace Papers.arxiv_2110_00994

open Filter MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

/-! ### Part 4: Closedness of $A_h^+$, Openness of $(A_h^+)^0$, and Attainment of $G^*$ -/

private theorem coe_add_uh {Omega : Opens Euclidean3} {Uh : Submodule ℝ (PrimalSpace Omega)}
    (u v : Uh) : (u + v).1 = u.1 + v.1 := rfl

private theorem coe_smul_uh {Omega : Opens Euclidean3} {Uh : Submodule ℝ (PrimalSpace Omega)}
    (c : ℝ) (u : Uh) : (c • u).1 = c • u.1 := rfl

private noncomputable def primalValueLinear {Omega : Opens Euclidean3} :
    PrimalSpace Omega →ₗ[ℝ] DualSpace Omega where
  toFun u := primalValue u
  map_add' u v := primalValue_add u v
  map_smul' c u := by rw [primalValue_smul, RingHom.id_apply]

private noncomputable def primalGradientLinear {Omega : Opens Euclidean3} :
    PrimalSpace Omega →ₗ[ℝ] Lp Euclidean3 2 (domainMeasure Omega) where
  toFun u := primalGradient u
  map_add' u v := primalGradient_add u v
  map_smul' c u := by rw [primalGradient_smul, RingHom.id_apply]

private noncomputable def toL4Linear {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) :
    PrimalSpace Omega →ₗ[ℝ] Lp ℝ 4 (domainMeasure Omega) where
  toFun u := (memLp_primalValue_four hOmega u).toLp (primalValue u)
  map_add' u v := Lp.ext <| by
    filter_upwards [(memLp_primalValue_four hOmega (u + v)).coeFn_toLp,
      Lp.coeFn_add ((memLp_primalValue_four hOmega u).toLp (primalValue u))
        ((memLp_primalValue_four hOmega v).toLp (primalValue v)),
      (memLp_primalValue_four hOmega u).coeFn_toLp, (memLp_primalValue_four hOmega v).coeFn_toLp,
      Lp.coeFn_add (primalValue u) (primalValue v)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, primalValue_add, h5, Pi.add_apply]
  map_smul' c u := Lp.ext <| by
    filter_upwards [(memLp_primalValue_four hOmega (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_primalValue_four hOmega u).toLp (primalValue u)),
      (memLp_primalValue_four hOmega u).coeFn_toLp,
      Lp.coeFn_smul c (primalValue u)] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, primalValue_smul, h4, Pi.smul_apply]

private theorem norm_toL4Linear_pow4 {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (u : PrimalSpace Omega) :
    ‖toL4Linear hOmega u‖ ^ 4 = ∫ x, (primalValue u x) ^ 4 ∂(domainMeasure Omega) := by
  have hnorm := Lp.integral_norm_rpow_eq_norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0)
    (by norm_num : (4 : ℝ≥0∞) ≠ ∞) (toL4Linear hOmega u)
  rw [show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast] at hnorm
  rw [← hnorm]; refine integral_congr_ae ?_
  filter_upwards [(memLp_primalValue_four hOmega u).coeFn_toLp] with x hx
  have hx' : (toL4Linear hOmega u) x = primalValue u x := hx
  rw [hx', Real.rpow_natCast, Real.norm_eq_abs, (by decide : Even 4).pow_abs]

private noncomputable def toMulL2Linear {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (φ : PrimalSpace Omega) :
    PrimalSpace Omega →ₗ[ℝ] DualSpace Omega where
  toFun u := (memLp_primalValue_mul hOmega u φ).toLp (fun x ↦ primalValue u x * primalValue φ x)
  map_add' u v := Lp.ext <| by
    filter_upwards [(memLp_primalValue_mul hOmega (u + v) φ).coeFn_toLp,
      Lp.coeFn_add
        ((memLp_primalValue_mul hOmega u φ).toLp (fun x ↦ primalValue u x * primalValue φ x))
        ((memLp_primalValue_mul hOmega v φ).toLp (fun x ↦ primalValue v x * primalValue φ x)),
      (memLp_primalValue_mul hOmega u φ).coeFn_toLp, (memLp_primalValue_mul hOmega v φ).coeFn_toLp,
      Lp.coeFn_add (primalValue u) (primalValue v)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, primalValue_add, h5, Pi.add_apply]; ring
  map_smul' c u := Lp.ext <| by
    filter_upwards [(memLp_primalValue_mul hOmega (c • u) φ).coeFn_toLp,
      Lp.coeFn_smul c
        ((memLp_primalValue_mul hOmega u φ).toLp (fun x ↦ primalValue u x * primalValue φ x)),
      (memLp_primalValue_mul hOmega u φ).coeFn_toLp,
      Lp.coeFn_smul c (primalValue u)] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, primalValue_smul, h4, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]; ring

private theorem norm_toMulL2Linear_sq {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (φ u : PrimalSpace Omega) :
    ‖toMulL2Linear hOmega φ u‖ ^ 2 =
      ∫ x, (primalValue u x) ^ 2 * (primalValue φ x) ^ 2 ∂(domainMeasure Omega) := by
  change ‖(memLp_primalValue_mul hOmega u φ).toLp
    (fun x ↦ primalValue u x * primalValue φ x)‖ ^ 2 = _
  rw [(memLp_primalValue_mul hOmega u φ).norm_toLp_sq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [Real.norm_eq_abs, sq_abs, mul_pow])

private theorem norm_toL4Linear_le_sobolev {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (u : PrimalSpace Omega) :
    ‖toL4Linear hOmega u‖ ≤
      (eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure Euclidean3) (Omega : Set Euclidean3)
        (2 : ℝ≥0∞).toNNReal (4 : ℝ≥0) : ℝ) * ‖u‖ := by
  have hpn : (2 : ℝ≥0∞) < (Module.finrank ℝ Euclidean3 : ℝ≥0∞) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hpq : ((2 : ℝ≥0∞).toReal)⁻¹ - (Module.finrank ℝ Euclidean3 : ℝ)⁻¹ ≤ ((4 : ℝ≥0) : ℝ)⁻¹ := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have heb := W1p.eLpNorm_value_le_mul_enorm_gradient_of_isBounded hpn hpq hOmega u.2
  have hmul_ne : eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure Euclidean3)
      (Omega : Set Euclidean3) (2 : ℝ≥0∞).toNNReal (4 : ℝ≥0) *
      ‖W1p.gradient (u : W1p (volume : Measure Euclidean3) Omega 2)‖ₑ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top
  have hnorm_eq : ‖toL4Linear hOmega u‖ =
      (eLpNorm (W1p.value (u : W1p (volume : Measure Euclidean3) Omega 2) : Euclidean3 → ℝ)
        (4 : ℝ≥0) (domainMeasure Omega)).toReal := by
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [(memLp_primalValue_four hOmega u).coeFn_toLp] with x hx
    rw [show (toL4Linear hOmega u) x = primalValue u x from hx, primalValue_def]
  rw [hnorm_eq]
  have htr := ENNReal.toReal_mono hmul_ne heb
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] at htr
  exact htr.trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le _) (NNReal.coe_nonneg _))

private theorem continuous_integral_sq_mul_primal {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (φ : PrimalSpace Omega) :
    Continuous (fun u : PrimalSpace Omega ↦
      ∫ x, (primalValue u x) ^ 2 * (primalValue φ x) ^ 2 ∂(domainMeasure Omega)) := by
  let C : ℝ := (eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure Euclidean3)
    (Omega : Set Euclidean3) (2 : ℝ≥0∞).toNNReal (4 : ℝ≥0) : ℝ) * ‖toL4Linear hOmega φ‖
  have hbound : ∀ u : PrimalSpace Omega, ‖toMulL2Linear hOmega φ u‖ ≤ C * ‖u‖ := fun u ↦ by
    let u2 : DualSpace Omega :=
      (memLp_primalValue_sq_two hOmega u).toLp (fun x ↦ (primalValue u x) ^ 2)
    let φ2 : DualSpace Omega :=
      (memLp_primalValue_sq_two hOmega φ).toLp (fun x ↦ (primalValue φ x) ^ 2)
    have hsq : ‖toMulL2Linear hOmega φ u‖ ^ 2 ≤ ‖u2‖ * ‖φ2‖ := by
      rw [norm_toMulL2Linear_sq]
      have hin : ∫ x, (primalValue u x) ^ 2 * (primalValue φ x) ^ 2 ∂(domainMeasure Omega) =
          inner ℝ u2 φ2 := by
        rw [inner_dualSpace_eq_integral]; refine integral_congr_ae ?_
        filter_upwards [(memLp_primalValue_sq_two hOmega u).coeFn_toLp,
          (memLp_primalValue_sq_two hOmega φ).coeFn_toLp] with x hx1 hx2
        rw [show u2 x = _ from hx1, show φ2 x = _ from hx2]
      rw [hin]; exact real_inner_le_norm u2 φ2
    have hu2 : ‖u2‖ = ‖toL4Linear hOmega u‖ ^ 2 := by
      have h1 : ‖u2‖ ^ 2 = (‖toL4Linear hOmega u‖ ^ 2) ^ 2 := by
        rw [(memLp_primalValue_sq_two hOmega u).norm_toLp_sq, ← pow_mul, norm_toL4Linear_pow4]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only; rw [Real.norm_eq_abs, sq_abs]; ring)
      exact (sq_eq_sq₀ (norm_nonneg u2) (sq_nonneg _)).mp h1
    have hφ2 : ‖φ2‖ = ‖toL4Linear hOmega φ‖ ^ 2 := by
      have h1 : ‖φ2‖ ^ 2 = (‖toL4Linear hOmega φ‖ ^ 2) ^ 2 := by
        rw [(memLp_primalValue_sq_two hOmega φ).norm_toLp_sq, ← pow_mul, norm_toL4Linear_pow4]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only; rw [Real.norm_eq_abs, sq_abs]; ring)
      exact (sq_eq_sq₀ (norm_nonneg φ2) (sq_nonneg _)).mp h1
    have hL4_nn : 0 ≤ ‖toL4Linear hOmega u‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
    have hL4φ_nn : 0 ≤ ‖toL4Linear hOmega φ‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
    have hprod : ‖toMulL2Linear hOmega φ u‖ ≤ ‖toL4Linear hOmega u‖ * ‖toL4Linear hOmega φ‖ := by
      rw [hu2, hφ2] at hsq
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL4_nn hL4φ_nn)).mp ?_
      rw [mul_pow]; exact hsq
    exact hprod.trans <| (mul_le_mul_of_nonneg_right (norm_toL4Linear_le_sobolev hOmega u)
      hL4φ_nn).trans_eq (by dsimp only [C]; ring)
  have hcont := ((toMulL2Linear hOmega φ).mkContinuous C hbound).continuous.norm.pow 2
  have heq : (fun u : PrimalSpace Omega ↦
      ∫ x, (primalValue u x) ^ 2 * (primalValue φ x) ^ 2 ∂(domainMeasure Omega)) =
      fun u : PrimalSpace Omega ↦ ‖((toMulL2Linear hOmega φ).mkContinuous C hbound) u‖ ^ 2 :=
    funext fun u ↦ (norm_toMulL2Linear_sq hOmega φ u).symm
  rw [heq]; exact hcont

private theorem secondVarJ_eq_split {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (γ α β : ℝ)
    (u φ : PrimalSpace Omega) :
    secondVarJ γ α β u φ =
      γ * ‖primalGradient φ‖ ^ 2 +
        6 * α * ∫ x, (primalValue u x) ^ 2 * (primalValue φ x) ^ 2 ∂(domainMeasure Omega) -
        2 * α * β * ‖primalValue φ‖ ^ 2 := by
  have : IsFiniteMeasure (domainMeasure Omega) := isFiniteMeasure_domainMeasure_of_isBounded hOmega
  have h1 : Integrable (fun x ↦ 6 * α * ((primalValue u x) ^ 2 * (primalValue φ x) ^ 2))
      (domainMeasure Omega) :=
    ((memLp_primalValue_sq_two hOmega u).integrable_mul
      (memLp_primalValue_sq_two hOmega φ)).const_mul (6 * α)
  have h2 : Integrable (fun x ↦ (-2 * α * β) * (primalValue φ x) ^ 2) (domainMeasure Omega) :=
    ((memLp_primalValue_sq_two hOmega φ).integrable (by norm_num)).const_mul (-2 * α * β)
  have hcongr : ∫ x, (6 * α * (primalValue u x) ^ 2 - 2 * α * β) * (primalValue φ x) ^ 2
        ∂(domainMeasure Omega) =
      ∫ x, (6 * α * ((primalValue u x) ^ 2 * (primalValue φ x) ^ 2) +
        (-2 * α * β) * (primalValue φ x) ^ 2) ∂(domainMeasure Omega) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [secondVarJ_def, integral_norm_primalGradient_sq, hcongr, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_primalValue_sq]; ring

/-- On a bounded open domain $\Omega \subset \mathbb{R}^3$ and a subspace
$U_h \subseteq W_0^{1,2}(\Omega)$, the stability set $A_h^+$ is closed in $U_h$. -/
theorem isClosed_stabilitySetAPlusSub {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (γ α β : ℝ)
    (Uh : Submodule ℝ (PrimalSpace Omega)) :
    IsClosed (stabilitySetAPlusSub γ α β Uh) := by
  have heq : stabilitySetAPlusSub γ α β Uh = ⋂ φ : Uh, {u : Uh | 0 ≤ secondVarJ γ α β u.1 φ.1} := by
    ext u; simp [mem_stabilitySetAPlusSub_iff]
  rw [heq]; refine isClosed_iInter fun φ ↦ isClosed_le continuous_const ?_
  rw [show (fun u : Uh ↦ secondVarJ γ α β u.1 φ.1) = _ from
    funext fun u ↦ secondVarJ_eq_split hOmega γ α β u.1 φ.1]
  exact (continuous_const.add (continuous_const.mul
    ((continuous_integral_sq_mul_primal hOmega φ.1).comp continuous_subtype_val))).sub
    continuous_const

private theorem secondVarJ_smul_right {Omega : Opens Euclidean3} (γ α β c : ℝ)
    (u v : PrimalSpace Omega) : secondVarJ γ α β u (c • v) = c ^ 2 * secondVarJ γ α β u v := by
  rw [secondVarJ_def, secondVarJ_def, integral_norm_primalGradient_sq,
    integral_norm_primalGradient_sq, primalGradient_smul, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  have hpot : ∫ x, (6 * α * (primalValue u x) ^ 2 - 2 * α * β) * (primalValue (c • v) x) ^ 2
        ∂(domainMeasure Omega) =
      c ^ 2 * ∫ x, (6 * α * (primalValue u x) ^ 2 - 2 * α * β) * (primalValue v x) ^ 2
        ∂(domainMeasure Omega) := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (primalValue v)] with x hx
    rw [primalValue_smul, hx, Pi.smul_apply, smul_eq_mul]; ring
  rw [hpot]; ring

private theorem secondVarJ_add_smul_arith {α gw vw I0 I1 t ip m l : ℝ}
    (hstep : 6 * α * (2 * t * ip) ≤ 6 * α * (I1 - I0))
    (hneg : 12 * α * -(|t| * (m * l ^ 2)) ≤ 12 * α * (t * ip)) :
    gw + 6 * α * I0 - vw - 12 * α * |t| * m * l ^ 2 ≤ gw + 6 * α * I1 - vw := by
  linarith

private theorem secondVarJ_add_smul_ge {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β : ℝ} (hα : 0 ≤ α)
    (t : ℝ) (u0 φ w : PrimalSpace Omega) :
    secondVarJ γ α β u0 w - 12 * α * |t| * ‖toMulL2Linear hOmega φ u0‖ * ‖toL4Linear hOmega w‖ ^ 2 ≤
      secondVarJ γ α β (u0 + t • φ) w := by
  have : IsFiniteMeasure (domainMeasure Omega) := isFiniteMeasure_domainMeasure_of_isBounded hOmega
  have h1 : Integrable (fun x ↦ (primalValue (u0 + t • φ) x) ^ 2 * (primalValue w x) ^ 2)
      (domainMeasure Omega) :=
    (memLp_primalValue_sq_two hOmega (u0 +
      t • φ)).integrable_mul (memLp_primalValue_sq_two hOmega w)
  have h2 : Integrable (fun x ↦ (primalValue u0 x) ^ 2 * (primalValue w x) ^ 2)
      (domainMeasure Omega) :=
    (memLp_primalValue_sq_two hOmega u0).integrable_mul (memLp_primalValue_sq_two hOmega w)
  have hlin : Integrable (fun x ↦ (2 * t) * (primalValue u0 x * primalValue φ x *
      (primalValue w x) ^ 2)) (domainMeasure Omega) :=
    ((memLp_primalValue_mul hOmega u0 φ).integrable_mul
      (memLp_primalValue_sq_two hOmega w)).const_mul (2 * t)
  have hmono : ∫ x, (2 * t) * (primalValue u0 x * primalValue φ x * (primalValue w x) ^ 2)
        ∂(domainMeasure Omega) ≤
      ∫ x, ((primalValue (u0 + t • φ) x) ^ 2 * (primalValue w x) ^ 2 -
        (primalValue u0 x) ^ 2 * (primalValue w x) ^ 2) ∂(domainMeasure Omega) := by
    refine integral_mono_ae hlin (h1.sub h2) ?_
    filter_upwards [Lp.coeFn_add (primalValue u0) (t • primalValue φ),
      Lp.coeFn_smul t (primalValue φ)] with x hadd hsm
    rw [primalValue_add, primalValue_smul, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
    have hid : (primalValue u0 x + t * primalValue φ x) ^ 2 * (primalValue w x) ^ 2 -
        (primalValue u0 x) ^ 2 * (primalValue w x) ^ 2 -
        (2 * t) * (primalValue u0 x * primalValue φ x * (primalValue w x) ^ 2) =
        (t * primalValue φ x * primalValue w x) ^ 2 := by ring
    rw [← sub_nonneg, hid]; positivity
  rw [integral_const_mul, integral_sub h1 h2] at hmono
  let w2 : DualSpace Omega :=
    (memLp_primalValue_sq_two hOmega w).toLp (fun x ↦ (primalValue w x) ^ 2)
  have hinner : ∫ x, primalValue u0 x * primalValue φ x * (primalValue w x) ^ 2
      ∂(domainMeasure Omega) = inner ℝ (toMulL2Linear hOmega φ u0) w2 := by
    rw [inner_dualSpace_eq_integral]; refine integral_congr_ae ?_
    filter_upwards [(memLp_primalValue_mul hOmega u0 φ).coeFn_toLp,
      (memLp_primalValue_sq_two hOmega w).coeFn_toLp] with x hx1 hx2
    rw [show (toMulL2Linear hOmega φ u0) x = _ from hx1, show w2 x = _ from hx2]
  have hw2 : ‖w2‖ = ‖toL4Linear hOmega w‖ ^ 2 := by
    have hsq : ‖w2‖ ^ 2 = (‖toL4Linear hOmega w‖ ^ 2) ^ 2 := by
      have hsq1 : ‖w2‖ ^ 2 = ∫ x, ‖(primalValue w x) ^ 2‖ ^ 2 ∂(domainMeasure Omega) :=
        (memLp_primalValue_sq_two hOmega w).norm_toLp_sq
      rw [hsq1, ← pow_mul, norm_toL4Linear_pow4 hOmega w]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; rw [Real.norm_eq_abs, sq_abs]; ring)
    exact (sq_eq_sq₀ (norm_nonneg w2) (sq_nonneg _)).mp hsq
  have habs : |t * inner ℝ (toMulL2Linear hOmega φ u0) w2| ≤
      |t| * (‖toMulL2Linear hOmega φ u0‖ * ‖toL4Linear hOmega w‖ ^ 2) := by
    rw [abs_mul, ← hw2]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg t)
  rw [secondVarJ_eq_split hOmega, secondVarJ_eq_split hOmega]
  have hstep := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 6 * α)
  have hneg := mul_le_mul_of_nonneg_left ((neg_le_neg habs).trans (neg_abs_le _))
    (by positivity : 0 ≤ 12 * α)
  rw [hinner] at hstep
  exact secondVarJ_add_smul_arith hstep hneg

private theorem continuous_coord_secondVarJ {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (γ α β : ℝ)
    {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] PrimalSpace Omega) (u0 : PrimalSpace Omega) :
    Continuous (fun v : Fin n → ℝ ↦ secondVarJ γ α β u0 (L v)) := by
  have hfn : (fun v : Fin n → ℝ ↦ secondVarJ γ α β u0 (L v)) = fun v : Fin n → ℝ ↦
      γ * ‖(primalGradientLinear.comp L) v‖ ^ 2 +
        6 * α * ‖((toMulL2Linear hOmega u0).comp L) v‖ ^ 2 -
        2 * α * β * ‖(primalValueLinear.comp L) v‖ ^ 2 := by
    ext v; rw [secondVarJ_eq_split hOmega, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, norm_toMulL2Linear_sq]
    have hcomm : ∫ x, (primalValue u0 x) ^ 2 * (primalValue (L v) x) ^ 2 ∂(domainMeasure Omega) =
        ∫ x, (primalValue (L v) x) ^ 2 * (primalValue u0 x) ^ 2 ∂(domainMeasure Omega) :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [hcomm]; rfl
  rw [hfn]
  have hg := (primalGradientLinear.comp L).continuous_of_finiteDimensional.norm.pow 2
  have hm := ((toMulL2Linear hOmega u0).comp L).continuous_of_finiteDimensional.norm.pow 2
  have hv := (primalValueLinear.comp L).continuous_of_finiteDimensional.norm.pow 2
  exact ((continuous_const.mul hg).add (continuous_const.mul hm)).sub (continuous_const.mul hv)

private theorem mem_stabilitySetAPlusSub_of_coord_sphere {Omega : Opens Euclidean3} {γ α β : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] Uh) {u : Uh}
    (hs : ∀ v ∈ Metric.sphere (0 : Fin n → ℝ) 1, 0 ≤ secondVarJ γ α β u.1 (e v).1) :
    u ∈ stabilitySetAPlusSub γ α β Uh := by
  let L : (Fin n → ℝ) →ₗ[ℝ] PrimalSpace Omega := Uh.subtype.comp e.toLinearMap
  rw [mem_stabilitySetAPlusSub_iff]; intro w
  let v := e.symm w
  have hLv : L v = w.1 := congrArg Subtype.val (e.apply_symm_apply w)
  by_cases hv : v = 0
  · rw [← hLv, hv, map_zero, secondVarJ_zero_right]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hvS : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hvn, inv_mul_cancel₀ hvn.ne']
    have h1 : ‖v‖ • (‖v‖⁻¹ • v) = v := by rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
    have hsc : L v = ‖v‖ • L (‖v‖⁻¹ • v) := (congrArg L h1.symm).trans (L.map_smul ‖v‖ (‖v‖⁻¹ • v))
    rw [← hLv, hsc, secondVarJ_smul_right]
    exact mul_nonneg (sq_nonneg ‖v‖) (hs _ hvS)

private theorem exists_pos_mem_of_coord_bounds {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β : ℝ} (hα : 0 ≤ α)
    {Uh : Submodule ℝ (PrimalSpace Omega)} {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] Uh)
    {u0 φ : Uh} {m cMax : ℝ} (hm : 0 < m)
    (hmin : ∀ v ∈ Metric.sphere (0 : Fin n → ℝ) 1, m ≤ secondVarJ γ α β u0.1 (e v).1)
    (hmax : ∀ v ∈ Metric.sphere (0 : Fin n → ℝ) 1, ‖toL4Linear hOmega (e v).1‖ ≤ cMax) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → u0 + t • φ ∈ stabilitySetAPlusSub γ α β Uh := by
  let M : ℝ := 12 * α * ‖toMulL2Linear hOmega φ.1 u0.1‖ * cMax ^ 2
  have hM_nn : 0 ≤ M :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα) (norm_nonneg _)) (sq_nonneg _)
  have hM1_pos : 0 < M + 1 := add_pos_of_nonneg_of_pos hM_nn one_pos
  refine ⟨m / (M + 1), div_pos hm hM1_pos, fun t ht ↦
    mem_stabilitySetAPlusSub_of_coord_sphere e fun v hvS ↦ ?_⟩
  rw [coe_add_uh, coe_smul_uh]
  have hge := secondVarJ_add_smul_ge hOmega (γ := γ) (β := β) hα t u0.1 φ.1 (e v).1
  have hL4_nn : 0 ≤ ‖toL4Linear hOmega (e v).1‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
  have hsq : ‖toL4Linear hOmega (e v).1‖ ^ 2 ≤ cMax ^ 2 := pow_le_pow_left₀ hL4_nn (hmax v hvS) 2
  have hterm : 12 * α * |t| * ‖toMulL2Linear hOmega φ.1 u0.1‖ * ‖toL4Linear hOmega (e v).1‖ ^ 2 ≤
      |t| * M :=
    (mul_le_mul_of_nonneg_left hsq (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα)
      (abs_nonneg t)) (norm_nonneg _))).trans_eq (by dsimp only [M]; ring)
  have htM_lt : |t| * M < m :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg t)).trans_lt
      ((lt_div_iff₀ hM1_pos).mp ht)
  exact le_trans (sub_nonneg.mpr htM_lt.le) (le_trans (sub_le_sub (hmin v hvS) hterm) hge)

/-- Every point $u_0 \in (A_h^+)^0$ admits a symmetric open interval around $0$ along any
direction $\phi \in U_h$ contained in $A_h^+$. -/
theorem exists_pos_mem_stabilitySetAPlusSub_add_smul {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β : ℝ} (hα : 0 ≤ α)
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh] {u0 : Uh}
    (hu0 : u0 ∈ stabilitySetAPlusInteriorSub γ α β Uh) (φ : Uh) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → u0 + t • φ ∈ stabilitySetAPlusSub γ α β Uh := by
  let e : (Fin (Module.finrank ℝ Uh) → ℝ) ≃ₗ[ℝ] Uh := (Module.finBasis ℝ Uh).equivFun.symm
  let L : (Fin (Module.finrank ℝ Uh) → ℝ) →ₗ[ℝ] PrimalSpace Omega := Uh.subtype.comp e.toLinearMap
  let S : Set (Fin (Module.finrank ℝ Uh) → ℝ) := Metric.sphere 0 1
  by_cases hSne : S.Nonempty
  · have hScomp : IsCompact S := isCompact_sphere 0 1
    rcases hScomp.exists_isMinOn hSne
      (continuous_coord_secondVarJ hOmega γ α β L u0.1).continuousOn with ⟨vMin, hvMinS, hvMin⟩
    have hvMin_ne : e vMin ≠ 0 := fun h0 ↦ by
      have hv0 : vMin = 0 := e.injective (h0.trans (map_zero e).symm)
      have h1 : ‖vMin‖ = 1 := by simpa only [S, Metric.mem_sphere, dist_zero_right] using hvMinS
      rw [hv0, norm_zero] at h1; norm_num at h1
    have hcontL4 : Continuous (fun v : Fin (Module.finrank ℝ Uh) → ℝ ↦
        ‖toL4Linear hOmega (L v)‖) := by
      have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
      exact ((toL4Linear hOmega).comp L).continuous_of_finiteDimensional.norm
    rcases hScomp.exists_isMaxOn hSne hcontL4.continuousOn with ⟨vMax, _, hvMax⟩
    exact exists_pos_mem_of_coord_bounds hOmega hα e
      ((mem_stabilitySetAPlusInteriorSub_iff.mp hu0) (e vMin) hvMin_ne)
      (fun v hvS ↦ hvMin hvS) (fun v hvS ↦ hvMax hvS)
  · exact ⟨1, zero_lt_one, fun _ _ ↦
      mem_stabilitySetAPlusSub_of_coord_sphere e fun v hvS ↦ False.elim (hSne ⟨v, hvS⟩)⟩

private theorem continuous_coord_primalG {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (α β K : ℝ)
    {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] PrimalSpace Omega) :
    Continuous (fun v : Fin n → ℝ ↦ primalG α β K (L v)) := by
  have : IsFiniteMeasure (domainMeasure Omega) := isFiniteMeasure_domainMeasure_of_isBounded hOmega
  have hformula : ∀ v : Fin n → ℝ, primalG α β K (L v) =
      (α / 2) * (‖toL4Linear hOmega (L v)‖ ^ 4 - 2 * β * ‖primalValue (L v)‖ ^ 2 +
        ∫ _ : Euclidean3, β ^ 2 ∂(domainMeasure Omega)) + (K / 2) * ‖primalValue (L v)‖ ^ 2 := by
    intro v
    have hu4 : Integrable (fun x ↦ (primalValue (L v) x) ^ 4) (domainMeasure Omega) :=
      ((memLp_primalValue_sq_two hOmega (L v)).integrable_sq).congr
        (Filter.Eventually.of_forall fun _ ↦ by ring)
    have hu2 : Integrable (fun x ↦ (-2 * β) * (primalValue (L v) x) ^ 2) (domainMeasure Omega) :=
      ((memLp_primalValue_sq_two hOmega (L v)).integrable (by norm_num)).const_mul (-2 * β)
    have hc : Integrable (fun _ : Euclidean3 ↦ β ^ 2) (domainMeasure Omega) := integrable_const _
    have hu2c : Integrable (fun x ↦ (-2 * β) * (primalValue (L v) x) ^ 2 + β ^ 2)
        (domainMeasure Omega) := hu2.add hc
    have hcongr : ∫ x, ((primalValue (L v) x) ^ 2 - β) ^ 2 ∂(domainMeasure Omega) =
        ∫ x, ((primalValue (L v) x) ^ 4 + ((-2 * β) * (primalValue (L v) x) ^ 2 + β ^ 2))
          ∂(domainMeasure Omega) := integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    rw [primalG_def, hcongr, integral_add hu4 hu2c, integral_add hu2 hc, integral_const_mul,
      integral_primalValue_sq, norm_toL4Linear_pow4 hOmega (L v)]; ring
  rw [funext hformula]
  have h4 : Continuous (fun v : Fin n → ℝ ↦ ‖toL4Linear hOmega (L v)‖ ^ 4) := by
    have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
    exact ((toL4Linear hOmega).comp L).continuous_of_finiteDimensional.norm.pow 4
  have h2 : Continuous (fun v : Fin n → ℝ ↦ ‖primalValue (L v)‖ ^ 2) :=
    (primalValueLinear.comp L).continuous_of_finiteDimensional.norm.pow 2
  exact (continuous_const.mul ((h4.sub (continuous_const.mul h2)).add continuous_const)).add
    (continuous_const.mul h2)

private theorem primalG_ge_quad {Omega : Opens Euclidean3} {α β K : ℝ} (hα : 0 ≤ α)
    (u : PrimalSpace Omega) : (K / 2) * ‖primalValue u‖ ^ 2 ≤ primalG α β K u := by
  rw [primalG_def, integral_primalValue_sq]
  exact le_add_of_nonneg_left
    (mul_nonneg (div_nonneg hα zero_le_two) (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Boundedness from above of the supremum defining $G^*(v_1^*)$ over $A_h^+$. -/
theorem bddAbove_conjugateGStar_image {Omega : Opens Euclidean3} (γ α β : ℝ) {K : ℝ}
    (hα : 0 ≤ α) (hK : 0 < K) (Uh : Submodule ℝ (PrimalSpace Omega)) (v1Star : DualSpace Omega) :
    BddAbove ((fun u : Uh ↦ inner ℝ (primalValue u.1) v1Star - primalG α β K u.1) ''
      stabilitySetAPlusSub γ α β Uh) := by
  refine ⟨‖v1Star‖ ^ 2 / (2 * K), ?_⟩
  rintro _ ⟨u, _, rfl⟩
  set x : ℝ := ‖primalValue u.1‖
  set y : ℝ := ‖v1Star‖
  have hle_div : x * y - (K / 2) * x ^ 2 ≤ y ^ 2 / (2 * K) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * K)]
    have hsq : 0 ≤ (K * x - y) ^ 2 := sq_nonneg _
    linarith [show (2 * K) * (x * y - (K / 2) * x ^ 2) = y ^ 2 - (K * x - y) ^ 2 by ring]
  exact (sub_le_sub (real_inner_le_norm _ _) (primalG_ge_quad hα u.1)).trans hle_div

private theorem norm_bound_of_quad_le {K r w a0 x : ℝ} (hK : 0 < K)
    (hx0 : a0 ≤ x) (hx : x ≤ r * w - (K / 2) * r ^ 2) :
    r ≤ max 1 (max (4 * w / K + 1) (4 * |a0| / K + 1)) := by
  by_contra hgt
  rw [not_le] at hgt
  have hr1 : 1 < r := lt_of_le_of_lt (le_max_left _ _) hgt
  have hw_lt : 4 * w / K < r :=
    (lt_add_one _).trans_le ((le_max_left _ _).trans ((le_max_right _ _).trans hgt.le))
  have ha_lt : 4 * |a0| / K < r :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans hgt.le))
  have h1 : r * w < (K / 4) * r ^ 2 := by
    have hKw : 4 * w < r * K := (div_lt_iff₀ hK).mp hw_lt
    have hr0 : 0 < r := zero_lt_one.trans hr1
    nlinarith
  have h2 : |a0| < (K / 4) * r ^ 2 := by
    have hKa : 4 * |a0| < r * K := (div_lt_iff₀ hK).mp ha_lt
    have hrr : r < r ^ 2 := by nlinarith
    have h1' : 4 * |a0| < K * r ^ 2 := by nlinarith
    linarith
  have ha0 : -|a0| ≤ a0 := neg_abs_le a0
  linarith

private theorem exists_isMax_conjugateGStar_of_equiv {Omega : Opens Euclidean3} {γ α β K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] Uh)
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hK : 0 < K) (hpos : HasPosDefQuadF γ K Uh)
    (hne : (stabilitySetAPlusSub γ α β Uh).Nonempty) (v1Star : DualSpace Omega) :
    ∃ uMax ∈ stabilitySetAPlusSub γ α β Uh,
      conjugateGStar γ α β K Uh v1Star =
        inner ℝ (primalValue uMax.1) v1Star - primalG α β K uMax.1 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] PrimalSpace Omega := Uh.subtype.comp e.toLinearMap
  let Lval : (Fin n → ℝ) →ₗ[ℝ] DualSpace Omega := primalValueLinear.comp L
  let Φ : (Fin n → ℝ) → ℝ := fun v ↦
    inner ℝ (primalValue (L v)) v1Star - primalG α β K (L v)
  have hcontΦ : Continuous Φ :=
    (Lval.continuous_of_finiteDimensional.inner continuous_const).sub
      (continuous_coord_primalG hOmega α β K L)
  rcases hne with ⟨uInit, huInit⟩
  let vInit := e.symm uInit
  have hInit_eq : e vInit = uInit := e.apply_symm_apply uInit
  have hvInit_mem : e vInit ∈ stabilitySetAPlusSub γ α β Uh := by rw [hInit_eq]; exact huInit
  have hinj : Function.Injective Lval := fun _ _ hab ↦
    e.injective (primalValue_injective_of_hasPosDefQuadF hγ hpos hab)
  rcases LinearMap.exists_antilipschitzWith Lval (LinearMap.ker_eq_bot.mpr hinj) with ⟨C, _, hanti⟩
  let Rval : ℝ := max 1 (max (4 * ‖v1Star‖ / K + 1) (4 * |Φ vInit| / K + 1))
  have hΦ_bound : ∀ v : Fin n → ℝ, Φ vInit ≤ Φ v → ‖v‖ ≤ (C : ℝ) * Rval := fun v hv ↦ by
    have hΦ_le : Φ v ≤ ‖primalValue (L v)‖ * ‖v1Star‖ - (K / 2) * ‖primalValue (L v)‖ ^ 2 :=
      sub_le_sub (real_inner_le_norm (primalValue (L v)) v1Star)
        (primalG_ge_quad (β := β) (K := K) hα (L v))
    have hr_le : ‖primalValue (L v)‖ ≤ Rval := norm_bound_of_quad_le hK hv hΦ_le
    have hLval : Lval v = primalValue (L v) := rfl
    have hnorm_v : ‖v‖ ≤ (C : ℝ) * ‖primalValue (L v)‖ := by
      rw [← hLval]
      simpa only [dist_zero_right, map_zero] using hanti.le_mul_dist v 0
    exact hnorm_v.trans (mul_le_mul_of_nonneg_left hr_le C.coe_nonneg)
  have hA_closed : IsClosed {v : Fin n → ℝ | e v ∈ stabilitySetAPlusSub γ α β Uh} := by
    have heq : {v : Fin n → ℝ | e v ∈ stabilitySetAPlusSub γ α β Uh} =
        ⋂ φ : Uh, {v | 0 ≤ secondVarJ γ α β (L v) φ.1} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, mem_stabilitySetAPlusSub_iff]
      rfl
    rw [heq]; refine isClosed_iInter fun φ ↦ isClosed_le continuous_const ?_
    rw [show (fun v ↦ secondVarJ γ α β (L v) φ.1) = _ from
      funext fun v ↦ secondVarJ_eq_split hOmega γ α β (L v) φ.1]
    have hmul : Continuous (fun v : Fin n → ℝ ↦
        ∫ x, (primalValue (L v) x) ^ 2 * (primalValue φ.1 x) ^ 2 ∂(domainMeasure Omega)) := by
      rw [show (fun v ↦ ∫ x, (primalValue (L v) x) ^ 2 * (primalValue φ.1 x) ^ 2
        ∂(domainMeasure Omega)) = fun v ↦ ‖((toMulL2Linear hOmega φ.1).comp L) v‖ ^ 2 from
        funext fun v ↦ (norm_toMulL2Linear_sq hOmega φ.1 (L v)).symm]
      exact ((toMulL2Linear hOmega φ.1).comp L).continuous_of_finiteDimensional.norm.pow 2
    exact (continuous_const.add (continuous_const.mul hmul)).sub continuous_const
  let Kset : Set (Fin n → ℝ) := {v | e v ∈ stabilitySetAPlusSub γ α β Uh ∧ Φ vInit ≤ Φ v}
  have hK_compact : IsCompact Kset :=
    (isCompact_closedBall (0 : Fin n → ℝ) ((C : ℝ) * Rval)).of_isClosed_subset
      (hA_closed.inter (isClosed_le continuous_const hcontΦ))
      (fun v hv ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hΦ_bound v hv.2)
  rcases hK_compact.exists_isMaxOn ⟨vInit, hvInit_mem, le_rfl⟩ hcontΦ.continuousOn with
    ⟨vMax, hvMaxK, hvMax⟩
  refine ⟨e vMax, hvMaxK.1, ?_⟩
  rw [conjugateGStar_def]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨Φ vMax, ⟨e vMax, hvMaxK.1, rfl⟩⟩ ?_
    (fun r hr ↦ ⟨Φ vMax, ⟨e vMax, hvMaxK.1, rfl⟩, hr⟩)
  rintro _ ⟨u, hu, rfl⟩
  have hL : L (e.symm u) = u.1 := congrArg Subtype.val (e.apply_symm_apply u)
  have hu' : Φ (e.symm u) = inner ℝ (primalValue u.1) v1Star - primalG α β K u.1 := by
    dsimp only [Φ]
    rw [hL]
  dsimp only
  change inner ℝ (primalValue u.1) v1Star - primalG α β K u.1 ≤ Φ vMax
  rw [← hu']
  by_cases hle : Φ vInit ≤ Φ (e.symm u)
  · exact hvMax ⟨by rw [e.apply_symm_apply]; exact hu, hle⟩
  · exact (le_of_lt (not_le.mp hle)).trans (hvMax ⟨hvInit_mem, le_rfl⟩)

/-- Existence of a maximizer $u_{\max} \in A_h^+$ attaining $G^*(v_1^*)$. -/
theorem exists_isMax_conjugateGStar {Omega : Opens Euclidean3} {γ α β K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hK : 0 < K) (hpos : HasPosDefQuadF γ K Uh)
    (hne : (stabilitySetAPlusSub γ α β Uh).Nonempty) (v1Star : DualSpace Omega) :
    ∃ uMax ∈ stabilitySetAPlusSub γ α β Uh,
      conjugateGStar γ α β K Uh v1Star =
        inner ℝ (primalValue uMax.1) v1Star - primalG α β K uMax.1 :=
  exists_isMax_conjugateGStar_of_equiv (Module.finBasis ℝ Uh).equivFun.symm hOmega hγ hα hK hpos
    hne v1Star

/-- If $G^*$ has Gateaux derivative $\langle u_0, \cdot\rangle_{L^2}$ at $\hat{v}_1^*$, then
every maximizer $u_{\max} \in A_h^+$ attaining $G^*(\hat{v}_1^*)$ must equal $u_0$. -/
theorem eq_of_attains_conjugateGStar_of_hasDerivAt {Omega : Opens Euclidean3} {γ α β K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hK : 0 < K)
    (hpos : HasPosDefQuadF γ K Uh) {v1Hat : DualSpace Omega} {u0 uMax : Uh}
    (huMax : uMax ∈ stabilitySetAPlusSub γ α β Uh)
    (hatt : conjugateGStar γ α β K Uh v1Hat =
      inner ℝ (primalValue uMax.1) v1Hat - primalG α β K uMax.1)
    (hderiv : ∀ ψ : DualSpace Omega,
      HasDerivAt (fun t : ℝ ↦ conjugateGStar γ α β K Uh (v1Hat + t • ψ))
        (inner ℝ (primalValue u0.1) ψ) 0) :
    uMax = u0 := by
  have hle_inner : ∀ ψ : DualSpace Omega,
      inner ℝ (primalValue uMax.1) ψ ≤ inner ℝ (primalValue u0.1) ψ := fun ψ ↦ by
    refine ge_of_tendsto (hderiv ψ).tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hge : conjugateGStar γ α β K Uh v1Hat + t * inner ℝ (primalValue uMax.1) ψ ≤
        conjugateGStar γ α β K Uh (v1Hat + t • ψ) := by
      have hle := le_csSup (bddAbove_conjugateGStar_image γ α β hα hK Uh (v1Hat + t • ψ))
        ⟨uMax, huMax, rfl⟩
      rw [← conjugateGStar_def] at hle
      have hadd : inner ℝ (primalValue uMax.1) (v1Hat + t • ψ) - primalG α β K uMax.1 =
          conjugateGStar γ α β K Uh v1Hat + t * inner ℝ (primalValue uMax.1) ψ := by
        rw [inner_add_right, real_inner_smul_right, hatt]; ring
      exact hadd ▸ hle
    simp only [smul_eq_mul, zero_add, zero_smul, add_zero]
    rw [← inv_mul_cancel_left₀ ht.ne' (inner ℝ (primalValue uMax.1) ψ)]
    exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr hge) (inv_nonneg.mpr ht.le)
  have heq_inner : ∀ ψ : DualSpace Omega,
      inner ℝ (primalValue uMax.1) ψ = inner ℝ (primalValue u0.1) ψ := fun ψ ↦ by
    have h2 := hle_inner (-ψ); rw [inner_neg_right, inner_neg_right] at h2
    exact le_antisymm (hle_inner ψ) (neg_le_neg_iff.mp h2)
  have hval_eq : primalValue uMax.1 = primalValue u0.1 := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left]
    exact sub_eq_zero.mpr (heq_inner (primalValue uMax.1 - primalValue u0.1))
  exact primalValue_injective_of_hasPosDefQuadF hγ hpos hval_eq

/-- If $G^*$ has Gateaux derivative $\langle u_0, \cdot\rangle_{L^2}$ at $\hat{v}_1^*$ and
$A_h^+ \ne \emptyset$, then $u_0 \in A_h^+$ and $u_0$ attains $G^*(\hat{v}_1^*)$. -/
theorem conjugateGStar_attained_of_hasDerivAt {Omega : Opens Euclidean3} {γ α β K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hK : 0 < K) (hpos : HasPosDefQuadF γ K Uh)
    (hne : (stabilitySetAPlusSub γ α β Uh).Nonempty) {v1Hat : DualSpace Omega} {u0 : Uh}
    (hderiv : ∀ ψ : DualSpace Omega,
      HasDerivAt (fun t : ℝ ↦ conjugateGStar γ α β K Uh (v1Hat + t • ψ))
        (inner ℝ (primalValue u0.1) ψ) 0) :
    u0 ∈ stabilitySetAPlusSub γ α β Uh ∧
      conjugateGStar γ α β K Uh v1Hat =
        inner ℝ (primalValue u0.1) v1Hat - primalG α β K u0.1 := by
  rcases exists_isMax_conjugateGStar hOmega hγ hα hK hpos hne v1Hat with ⟨uMax, huMax, hatt⟩
  obtain rfl := eq_of_attains_conjugateGStar_of_hasDerivAt hγ hα hK hpos huMax hatt hderiv
  exact ⟨huMax, hatt⟩

end Papers.arxiv_2110_00994
