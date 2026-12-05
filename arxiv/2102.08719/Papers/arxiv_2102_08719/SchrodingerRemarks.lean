module

/- Source paper provenance: Formalization adapted from Fatemeh Esmaeelzadeh,
"The square integrable representations on generalized Weyl-Heisenberg groups", arXiv:2102.08719
(arXiv:2102.08719v1, https://arxiv.org/abs/2102.08719), dedicated to the public domain under
CC0 1.0 Universal (https://creativecommons.org/publicdomain/zero/1.0/). -/

public import Papers.arxiv_2102_08719.SchrodingerRep
public import PaperLib.Analysis.Fourier.PontryaginPlancherel
public import PaperLib.Topology.Algebra.Group.PontryaginDuality
public import PaperLib.MeasureTheory.Group.SemidirectProduct

import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Remarks 3.4 and 3.5: Dual Schrödinger Representation and Non-Compact Irreducible Examples

Formalization of Remarks 3.4 and 3.5 of Fatemeh Esmaeelzadeh,
*The square integrable representations on generalized Weyl-Heisenberg groups*
(`arXiv:2102.08719v1`, `ssquar.int._GWH.tex` lines 166–198), under standard Lean axioms:

1. Unitary-equivalence invariance for `IsIrreducibleUnitaryRep`, `IsWaveletVector`, and
   `IsSquareIntegrableRep` along any intertwining `LinearIsometryEquiv`.
2. Remark 3.4 (`ssquar.int._GWH.tex` line 169): `dualSchrodingerRep` ($\tilde{\pi}$) on
   $L^2(K, \mu_K)$, pointwise formula, unitarity, strong continuity, Plancherel intertwining
   (`plancherelEquiv_dualSchrodingerRep`), and square-integrability equivalence.
3. Unconditional irreducibility (`isIrreducible_schrodingerRep`,
   `isIrreducible_dualSchrodingerRep`) via restriction to $h = 1$, Plancherel, and Tonelli's
   theorem without compactness of $H$.
4. Remark 3.5 counterexamples to the converse of Corollary 3.2:
   - Trivial-$K$: $H = \mathrm{Multiplicative}\ \mathbb{R}$, $K = \mathrm{PUnit}$, 1-dimensional
     $L^2(\widehat{K}) \simeq \mathbb{C}$.
   - Nontrivial affine: $H = \mathbb{R}^+$ (`NNRealˣ`), $K = \mathrm{Multiplicative}\ \mathbb{R}$,
     $\tau_a(x) = a \cdot x$, $\delta_H(a) = a^{-1}$, explicit `affineSchrodingerRep` on
     $L^2(\mathbb{R})$ matching line 191, and irreducibility without compactness of $H$.

## Source correspondence & formalization notes

- `ssquar.int._GWH.tex` lines 166–198.
- Notes: None in Remarks 3.4–3.5 (`isIrreducible_schrodingerRep` uses the $h = 1$
  Fourier–Tonelli identity, avoiding a measure-zero null-set subtlety on lines 196–197).
-/

public section

namespace Papers.arxiv_2102_08719

open Filter Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Unitary-Equivalence Invariance of Representation Properties -/

section UnitaryEquivalence

variable {G E₁ E₂ : Type*} [Group G]
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]

/-- Irreducibility transfers forward along an intertwining `LinearIsometryEquiv`. -/
theorem isIrreducibleUnitaryRep_of_linearIsometryEquiv
    (π₁ : G →* unitary (E₁ →L[ℂ] E₁)) (π₂ : G →* unitary (E₂ →L[ℂ] E₂)) (U : E₁ ≃ₗᵢ[ℂ] E₂)
    (hU : ∀ (g : G) (v : E₁), U ((π₁ g : E₁ →L[ℂ] E₁) v) = (π₂ g : E₂ →L[ℂ] E₂) (U v))
    (hπ₁ : IsIrreducibleUnitaryRep π₁) : IsIrreducibleUnitaryRep π₂ := by
  rw [isIrreducibleUnitaryRep_def] at hπ₁ ⊢
  intro M₂ hM₂_closed hM₂_inv
  let M₁ : Submodule ℂ E₁ := M₂.comap U.toLinearMap
  have hM₁_inv : ∀ g : G, ∀ v ∈ M₁, (π₁ g : E₁ →L[ℂ] E₁) v ∈ M₁ := fun g v hv ↦ by
    change U ((π₁ g : E₁ →L[ℂ] E₁) v) ∈ M₂; rw [hU g v]; exact hM₂_inv g (U v) hv
  rcases hπ₁ M₁ (hM₂_closed.preimage U.continuous) hM₁_inv with hbot | htop
  · left; rw [Submodule.eq_bot_iff]; intro w hw
    have hw1 : U.symm w ∈ M₁ := by change U (U.symm w) ∈ M₂; simpa using hw
    rw [hbot, Submodule.mem_bot] at hw1; simpa [hw1] using (U.apply_symm_apply w).symm
  · right; rw [Submodule.eq_top_iff']; intro w
    have hw1 : U.symm w ∈ M₁ := by rw [htop]; exact Submodule.mem_top
    change U (U.symm w) ∈ M₂ at hw1; simpa using hw1

/-- Irreducibility is invariant under unitary equivalence of unitary representations. -/
theorem isIrreducibleUnitaryRep_iff_of_linearIsometryEquiv
    (π₁ : G →* unitary (E₁ →L[ℂ] E₁)) (π₂ : G →* unitary (E₂ →L[ℂ] E₂)) (U : E₁ ≃ₗᵢ[ℂ] E₂)
    (hU : ∀ (g : G) (v : E₁), U ((π₁ g : E₁ →L[ℂ] E₁) v) = (π₂ g : E₂ →L[ℂ] E₂) (U v)) :
    IsIrreducibleUnitaryRep π₁ ↔ IsIrreducibleUnitaryRep π₂ :=
  ⟨isIrreducibleUnitaryRep_of_linearIsometryEquiv π₁ π₂ U hU,
    isIrreducibleUnitaryRep_of_linearIsometryEquiv π₂ π₁ U.symm fun g w ↦
      U.injective (by rw [U.apply_symm_apply, hU, U.apply_symm_apply])⟩

/-- Wavelet vectors correspond bijectively under unitary equivalence. -/
theorem isWaveletVector_iff_of_linearIsometryEquiv [MeasurableSpace G]
    (π₁ : G →* unitary (E₁ →L[ℂ] E₁)) (π₂ : G →* unitary (E₂ →L[ℂ] E₂)) (U : E₁ ≃ₗᵢ[ℂ] E₂)
    (hU : ∀ (g : G) (v : E₁), U ((π₁ g : E₁ →L[ℂ] E₁) v) = (π₂ g : E₂ →L[ℂ] E₂) (U v))
    (μG : Measure G) (ψ : E₁) : IsWaveletVector π₁ μG ψ ↔ IsWaveletVector π₂ μG (U ψ) := by
  rw [isWaveletVector_def, isWaveletVector_def]
  refine ⟨fun ⟨hψ, hmem⟩ ↦ ⟨fun h0 ↦ hψ (U.injective (by simpa using h0)), fun f ↦ ?_⟩,
    fun ⟨hψ, hmem⟩ ↦ ⟨fun h0 ↦ hψ (by simp [h0]), fun f₁ ↦ ?_⟩⟩
  · rw [show (fun g : G ↦ ⟪(π₂ g : E₂ →L[ℂ] E₂) (U ψ), f⟫_ℂ) =
        fun g : G ↦ ⟪(π₁ g : E₁ →L[ℂ] E₁) ψ, U.symm f⟫_ℂ from funext fun g ↦ by
      rw [← hU g ψ, ← U.apply_symm_apply f, U.inner_map_map, U.apply_symm_apply]]
    exact hmem (U.symm f)
  · rw [show (fun g : G ↦ ⟪(π₁ g : E₁ →L[ℂ] E₁) ψ, f₁⟫_ℂ) =
        fun g : G ↦ ⟪(π₂ g : E₂ →L[ℂ] E₂) (U ψ), U f₁⟫_ℂ from funext fun g ↦ by
      rw [← U.inner_map_map, hU g ψ]]
    exact hmem (U f₁)

/-- Square-integrability is invariant under unitary equivalence of unitary representations. -/
theorem isSquareIntegrableRep_iff_of_linearIsometryEquiv [MeasurableSpace G]
    (π₁ : G →* unitary (E₁ →L[ℂ] E₁)) (π₂ : G →* unitary (E₂ →L[ℂ] E₂)) (U : E₁ ≃ₗᵢ[ℂ] E₂)
    (hU : ∀ (g : G) (v : E₁), U ((π₁ g : E₁ →L[ℂ] E₁) v) = (π₂ g : E₂ →L[ℂ] E₂) (U v))
    (μG : Measure G) : IsSquareIntegrableRep π₁ μG ↔ IsSquareIntegrableRep π₂ μG := by
  rw [isSquareIntegrableRep_def, isSquareIntegrableRep_def]
  refine and_congr (isIrreducibleUnitaryRep_iff_of_linearIsometryEquiv π₁ π₂ U hU) ?_
  exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨U ψ, (isWaveletVector_iff_of_linearIsometryEquiv π₁ π₂ U hU μG ψ).mp hψ⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨U.symm ψ, (isWaveletVector_iff_of_linearIsometryEquiv π₁ π₂ U hU μG
      (U.symm ψ)).mpr (by simpa using hψ)⟩⟩

end UnitaryEquivalence

/-! ### 2. Remark 3.4: The Dual Schrödinger Representation $\tilde{\pi}$ on $L^2(K)$ -/

section DualSchrodingerRep

private theorem qmp_dualActionWarp {H K : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [LocallyCompactSpace K] (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (ν : Measure (PontryaginDual K)) [ν.IsHaarMeasure] [ν.Regular]
    (h : H) (ω : PontryaginDual K) :
    QuasiMeasurePreserving (fun ξ : PontryaginDual K ↦ dualAction τ h⁻¹ (ξ * ω⁻¹)) ν ν := by
  let e := SemidirectProduct.continuousMulEquivOfContinuousAction (dualAction τ) h⁻¹
  refine ⟨((SemidirectProduct.ContinuousAction.continuous_mulAut h⁻¹).comp
    (continuous_id.mul continuous_const)).measurable.aemeasurable, ?_⟩
  have hc : (fun ξ : PontryaginDual K ↦ dualAction τ h⁻¹ (ξ * ω⁻¹)) =
      e ∘ (fun ξ : PontryaginDual K ↦ ω⁻¹ * ξ) := funext fun ξ ↦ by
    dsimp only [Function.comp_apply, e]
    rw [SemidirectProduct.continuousMulEquivOfContinuousAction_apply, mul_comm]
  rw [hc, ← Measure.map_map (map_continuous e).measurable (measurable_const_mul _),
    map_mul_left_eq_self ν ω⁻¹, MeasureTheory.map_mulEquiv_eq_smul ν e]
  exact Measure.AbsolutelyContinuous.smul_left .rfl _

variable {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]

private noncomputable def dualSchrodingerWarp (x : GWHGroup H K τ) : K ≃ₜ K :=
  (Homeomorph.mulRight (gwhK x)).trans
    (SemidirectProduct.homeomorphOfContinuousAction τ (gwhH x)⁻¹)

private theorem dualSchrodingerWarp_apply (x : GWHGroup H K τ) (k' : K) :
    dualSchrodingerWarp τ x k' = τ (gwhH x)⁻¹ (k' * gwhK x) :=
  SemidirectProduct.homeomorphOfContinuousAction_apply τ (gwhH x)⁻¹ (k' * gwhK x)

variable [MeasurableSpace K] [BorelSpace K]

private noncomputable def dualSchrodingerCoeff (x : GWHGroup H K τ) (k' : K) : ℂ :=
  ((((deltaH τ (gwhH x) : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (gwhZ x : ℂ) *
    ((gwhOmega x k' : Circle) : ℂ)

private noncomputable def dualSchrodingerFun (x : GWHGroup H K τ) (g : K → ℂ) (k' : K) : ℂ :=
  dualSchrodingerCoeff τ x k' * g (dualSchrodingerWarp τ x k')

private theorem continuous_dualSchrodingerCoeff (x : GWHGroup H K τ) :
    Continuous (dualSchrodingerCoeff τ x) :=
  continuous_const.mul (continuous_subtype_val.comp (map_continuous (gwhOmega x)))

private theorem dualSchrodingerFun_mul (x y : GWHGroup H K τ) (g : K → ℂ) (k' : K) :
    dualSchrodingerFun τ (x * y) g k' = dualSchrodingerFun τ x (dualSchrodingerFun τ y g) k' := by
  rw [← mkGWH_eta x, ← mkGWH_eta y, mkGWH_mul]
  set h₁ := gwhH x; set k₁ := gwhK x; set ω₁ := gwhOmega x
  set h₂ := gwhH y; set k₂ := gwhK y; set ω₂ := gwhOmega y
  dsimp only [dualSchrodingerFun, dualSchrodingerCoeff]
  simp only [dualSchrodingerWarp_apply, gwhH_mkGWH, gwhK_mkGWH, gwhOmega_mkGWH, gwhZ_mkGWH]
  have hδ : (((deltaH τ (h₁ * h₂) : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ)) =
      ((deltaH τ h₁ : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) * ((deltaH τ h₂ : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) := by
    rw [map_mul, Units.val_mul, NNReal.coe_mul,
      Real.mul_rpow (deltaH τ h₁ : ℝ≥0).coe_nonneg (deltaH τ h₂ : ℝ≥0).coe_nonneg]
  have hchar : ((dualAction τ h₁ ω₂ k₁ : Circle) : ℂ) *
      (((ω₁ * dualAction τ h₁ ω₂) k' : Circle) : ℂ) =
      ((ω₁ k' : Circle) : ℂ) * ((ω₂ (τ h₁⁻¹ (k' * k₁)) : Circle) : ℂ) := by
    rw [PontryaginDual.mul_apply, Circle.coe_mul,
      mul_left_comm ((dualAction τ h₁ ω₂ k₁ : Circle) : ℂ),
      ← Circle.coe_mul, mul_comm (dualAction τ h₁ ω₂ k₁) _, ← map_mul (dualAction τ h₁ ω₂),
      dualAction_apply_apply]
  have hwarp : τ (h₁ * h₂)⁻¹ (k' * (k₁ * τ h₁ k₂)) = τ h₂⁻¹ (τ h₁⁻¹ (k' * k₁) * k₂) := by
    rw [mul_inv_rev, map_mul τ, MulAut.mul_apply, map_mul (τ h₁⁻¹), map_mul (τ h₁⁻¹),
      show τ h₁⁻¹ (τ h₁ k₂) = k₂ from by
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply],
      ← mul_assoc, ← map_mul (τ h₁⁻¹) k' k₁]
  rw [hδ, Complex.ofReal_mul, hwarp, mul_assoc _ _ (((ω₁ * dualAction τ h₁ ω₂) k' : Circle) : ℂ),
    Circle.coe_mul, Circle.coe_mul]
  linear_combination ((((deltaH τ h₁ : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
    ((((deltaH τ h₂ : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (gwhZ x : ℂ) * (gwhZ y : ℂ) *
    g (τ h₂⁻¹ (τ h₁⁻¹ (k' * k₁) * k₂)) * hchar

private theorem map_dualSchrodingerWarp (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) :
    μK.map (dualSchrodingerWarp τ x) = (deltaH τ (gwhH x) : ℝ≥0)⁻¹ • μK := by
  let e := SemidirectProduct.continuousMulEquivOfContinuousAction τ (gwhH x)⁻¹
  have hcomp : (⇑(dualSchrodingerWarp τ x) : K → K) = e ∘ (fun k' : K ↦ gwhK x * k') :=
    funext fun k' ↦ by
      rw [dualSchrodingerWarp_apply, Function.comp_apply,
        SemidirectProduct.continuousMulEquivOfContinuousAction_apply, mul_comm]
  rw [hcomp, ← Measure.map_map (map_continuous e).measurable (measurable_const_mul (gwhK x)),
    map_mul_left_eq_self μK (gwhK x), MeasureTheory.map_mulEquiv_eq_smul μK e,
    ← val_deltaH_apply, map_inv, Units.val_inv_eq_inv_val]

private theorem qmp_dualSchrodingerWarp (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) : QuasiMeasurePreserving (dualSchrodingerWarp τ x) μK μK :=
  ⟨(dualSchrodingerWarp τ x).continuous.measurable.aemeasurable, by
    rw [map_dualSchrodingerWarp τ μK x]; exact Measure.AbsolutelyContinuous.smul_left .rfl _⟩

private theorem eLpNorm_dualSchrodingerFun (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) {g : K → ℂ} (hg : AEStronglyMeasurable g μK) :
    eLpNorm (dualSchrodingerFun τ x g) 2 μK = eLpNorm g 2 μK := by
  have hae : AEStronglyMeasurable (dualSchrodingerFun τ x g) μK :=
    (continuous_dualSchrodingerCoeff τ x).aestronglyMeasurable.mul
      (hg.comp_quasiMeasurePreserving (qmp_dualSchrodingerWarp τ μK x))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hae,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg,
    ENNReal.toReal_ofNat]
  congr 1; set c : ℝ≥0 := (deltaH τ (gwhH x) : ℝ≥0)
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  have hpt : (fun k' : K ↦ ‖dualSchrodingerFun τ x g k'‖ₑ ^ (2 : ℝ)) =
      fun k' ↦ (c : ℝ≥0∞) * ‖g (dualSchrodingerWarp τ x k')‖ₑ ^ (2 : ℝ) := funext fun k' ↦ by
    rw [dualSchrodingerFun, eNorm_mul, dualSchrodingerCoeff, eNorm_mul, eNorm_mul, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hc_pos.le _)]
    simp [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hc_pos.le _) (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul hc_pos.le]
  have hac : μK.map (dualSchrodingerWarp τ x) ≪ μK := by
    rw [map_dualSchrodingerWarp τ μK x]; exact Measure.AbsolutelyContinuous.smul_left .rfl _
  rw [hpt, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    (lintegral_map' ((hg.eNorm.pow_const (2 : ℝ)).mono_ac hac)
      (dualSchrodingerWarp τ x).continuous.measurable.aemeasurable).symm,
    map_dualSchrodingerWarp τ μK x, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ (Units.ne_zero _), ENNReal.coe_one, one_mul]

private theorem memLp_dualSchrodingerFun (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) {g : K → ℂ} (hg : MemLp g 2 μK) :
    MemLp (dualSchrodingerFun τ x g) 2 μK :=
  memLp_iff.mpr <| by
    rw [eLpNorm_dualSchrodingerFun τ μK x hg.aestronglyMeasurable]; exact hg.eLpNorm_lt_top

private noncomputable def dualSchrodingerOp (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) : Lp ℂ 2 μK →ₗᵢ[ℂ] Lp ℂ 2 μK where
  toFun f := (memLp_dualSchrodingerFun τ μK x (Lp.memLp f)).toLp (dualSchrodingerFun τ x f)
  map_add' f g := Lp.ext <| by
    have hf := memLp_dualSchrodingerFun τ μK x (Lp.memLp f)
    have hg := memLp_dualSchrodingerFun τ μK x (Lp.memLp g)
    filter_upwards [(memLp_dualSchrodingerFun τ μK x (Lp.memLp (f + g))).coeFn_toLp,
      Lp.coeFn_add (hf.toLp _) (hg.toLp _), hf.coeFn_toLp, hg.coeFn_toLp,
      (qmp_dualSchrodingerWarp τ μK x).ae_eq_comp (Lp.coeFn_add f g)] with k' h1 h2 h3 h4 h5
    dsimp only [Function.comp_apply] at h5
    rw [h1, h2, Pi.add_apply, h3, h4]; dsimp only [dualSchrodingerFun]; rw [h5]; simp; ring
  map_smul' c f := Lp.ext <| by
    have hf := memLp_dualSchrodingerFun τ μK x (Lp.memLp f)
    filter_upwards [(memLp_dualSchrodingerFun τ μK x (Lp.memLp (c • f))).coeFn_toLp,
      Lp.coeFn_smul c (hf.toLp _), hf.coeFn_toLp,
      (qmp_dualSchrodingerWarp τ μK x).ae_eq_comp (Lp.coeFn_smul c f)] with k' h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, smul_eq_mul]
    dsimp only [dualSchrodingerFun]; rw [h4]; simp; ring
  norm_map' f := by
    change ‖(memLp_dualSchrodingerFun τ μK x (Lp.memLp f)).toLp (dualSchrodingerFun τ x f)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_dualSchrodingerFun τ μK x (Lp.aestronglyMeasurable f)]

private theorem dualSchrodingerOp_one (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] :
    dualSchrodingerOp τ μK 1 = LinearIsometry.id := by
  ext1 f; refine Lp.ext ?_
  have hm := memLp_dualSchrodingerFun τ μK (1 : GWHGroup H K τ) (Lp.memLp f)
  filter_upwards [hm.coeFn_toLp] with k' hk'
  change (hm.toLp _ : K → ℂ) k' = (f : K → ℂ) k'
  rw [hk', dualSchrodingerFun, dualSchrodingerCoeff, dualSchrodingerWarp_apply, mkGWH_one]; simp

private theorem dualSchrodingerOp_mul (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x y : GWHGroup H K τ) :
    dualSchrodingerOp τ μK (x * y) =
      (dualSchrodingerOp τ μK x).comp (dualSchrodingerOp τ μK y) := by
  ext1 f; refine Lp.ext ?_
  have hy := memLp_dualSchrodingerFun τ μK y (Lp.memLp f)
  have hxy := memLp_dualSchrodingerFun τ μK (x * y) (Lp.memLp f)
  have hx := memLp_dualSchrodingerFun τ μK x (Lp.memLp (dualSchrodingerOp τ μK y f))
  filter_upwards [hxy.coeFn_toLp, hx.coeFn_toLp,
    (qmp_dualSchrodingerWarp τ μK x).ae_eq_comp hy.coeFn_toLp] with k' h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  change (hxy.toLp _ : K → ℂ) k' = (hx.toLp _ : K → ℂ) k'
  rw [h1, h2, dualSchrodingerFun_mul]; dsimp only [dualSchrodingerFun]
  change _ = dualSchrodingerCoeff τ x k' * ((hy.toLp _ : K → ℂ) (dualSchrodingerWarp τ x k'))
  rw [h3]; rfl

/-- The **dual Schrödinger unitary representation** (`ssquar.int._GWH.tex` line 169, Remark 3.4)
$\tilde{\pi}(h,k,\omega,z)f(k') = \delta_H(h)^{1/2} z\,\omega(k')\,f(\tau_{h^{-1}}(k'k))$. -/
noncomputable def dualSchrodingerRep (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] :
    GWHGroup H K τ →* unitary (Lp ℂ 2 μK →L[ℂ] Lp ℂ 2 μK) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp
    { toFun := fun x ↦
        { toLinearMap := (dualSchrodingerOp τ μK x).toLinearMap
          invFun := dualSchrodingerOp τ μK x⁻¹
          left_inv := fun f ↦ by
            simpa [dualSchrodingerOp_one] using
              (congrArg (· f) (dualSchrodingerOp_mul τ μK x⁻¹ x)).symm
          right_inv := fun f ↦ by
            simpa [dualSchrodingerOp_one] using
              (congrArg (· f) (dualSchrodingerOp_mul τ μK x x⁻¹)).symm
          norm_map' := (dualSchrodingerOp τ μK x).norm_map }
      map_one' := LinearIsometryEquiv.ext fun f ↦ congrArg (· f) (dualSchrodingerOp_one τ μK)
      map_mul' := fun x y ↦ LinearIsometryEquiv.ext fun f ↦
        congrArg (· f) (dualSchrodingerOp_mul τ μK x y) }

/-- Almost-everywhere pointwise formula for `dualSchrodingerRep τ μK x f`. -/
theorem coeFn_dualSchrodingerRep_apply (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) (f : Lp ℂ 2 μK) :
    (⇑((dualSchrodingerRep τ μK x : Lp ℂ 2 μK →L[ℂ] Lp ℂ 2 μK) f) : K → ℂ) =ᵐ[μK]
      fun k' ↦ ((((deltaH τ (gwhH x) : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (gwhZ x : ℂ) *
        ((gwhOmega x k' : Circle) : ℂ) * (f : K → ℂ) (τ (gwhH x)⁻¹ (k' * gwhK x)) :=
  (memLp_dualSchrodingerFun τ μK x (Lp.memLp f)).coeFn_toLp.trans <| Eventually.of_forall fun _ ↦
    by dsimp only [dualSchrodingerFun, dualSchrodingerCoeff]; rw [dualSchrodingerWarp_apply]

/-- Square-integrability of the pointwise dual Schrödinger formula for $f \in L^2(K)$. -/
theorem memLp_dualSchrodingerRepFun (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) (f : Lp ℂ 2 μK) :
    MemLp (fun k' : K ↦
        ((((deltaH τ (gwhH x) : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (gwhZ x : ℂ) *
          ((gwhOmega x k' : Circle) : ℂ) * (f : K → ℂ) (τ (gwhH x)⁻¹ (k' * gwhK x))) 2 μK :=
  (Lp.memLp ((dualSchrodingerRep τ μK x : Lp ℂ 2 μK →L[ℂ] Lp ℂ 2 μK) f)).ae_eq
    (coeFn_dualSchrodingerRep_apply τ μK x f)

/-- Exact `MemLp.toLp` representation of `dualSchrodingerRep τ μK x f`. -/
theorem dualSchrodingerRep_apply_eq_toLp (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) (f : Lp ℂ 2 μK) :
    (dualSchrodingerRep τ μK x : Lp ℂ 2 μK →L[ℂ] Lp ℂ 2 μK) f =
      (memLp_dualSchrodingerRepFun τ μK x f).toLp _ :=
  Lp.ext ((coeFn_dualSchrodingerRep_apply τ μK x f).trans
    (memLp_dualSchrodingerRepFun τ μK x f).coeFn_toLp.symm)

/-- Identity action of `dualSchrodingerRep`. -/
theorem dualSchrodingerRep_one_apply (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (f : Lp ℂ 2 μK) : (dualSchrodingerRep τ μK 1 : Lp ℂ 2 μK →L[ℂ] Lp ℂ 2 μK) f = f := by simp

/-- Multiplicative homomorphism law for `dualSchrodingerRep`. -/
theorem dualSchrodingerRep_mul_apply (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x y : GWHGroup H K τ) (f : Lp ℂ 2 μK) :
    (dualSchrodingerRep τ μK (x * y) : Lp ℂ 2 μK →L[ℂ] Lp ℂ 2 μK) f =
      (dualSchrodingerRep τ μK x : Lp ℂ 2 μK →L[ℂ] Lp ℂ 2 μK)
        ((dualSchrodingerRep τ μK y : Lp ℂ 2 μK →L[ℂ] Lp ℂ 2 μK) f) := by simp

/-- Unitarity (norm preservation) of `dualSchrodingerRep τ μK x` on $L^2(K)$. -/
theorem norm_dualSchrodingerRep_apply (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) (f : Lp ℂ 2 μK) :
    ‖(dualSchrodingerRep τ μK x : Lp ℂ 2 μK →L[ℂ] Lp ℂ 2 μK) f‖ = ‖f‖ :=
  (Unitary.linearIsometryEquiv (dualSchrodingerRep τ μK x)).norm_map f

/-- Adjoint identity for `dualSchrodingerRep`. -/
theorem inner_dualSchrodingerRep_adjoint (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) (ψ φ : Lp ℂ 2 μK) :
    ⟪(dualSchrodingerRep τ μK x : Lp ℂ 2 μK →L[ℂ] Lp ℂ 2 μK) ψ, φ⟫_ℂ =
      ⟪ψ, (dualSchrodingerRep τ μK x⁻¹ : Lp ℂ 2 μK →L[ℂ] Lp ℂ 2 μK) φ⟫_ℂ := by
  let e := Unitary.linearIsometryEquiv (dualSchrodingerRep τ μK x)
  have hs : e.symm = Unitary.linearIsometryEquiv (dualSchrodingerRep τ μK x⁻¹) := by
    change e⁻¹ = _; rw [map_inv, map_inv]
  calc ⟪e ψ, φ⟫_ℂ = ⟪e ψ, e (e.symm φ)⟫_ℂ := by rw [e.apply_symm_apply]
    _ = ⟪ψ, e.symm φ⟫_ℂ := e.inner_map_map ψ (e.symm φ)
    _ = _ := by rw [hs]; rfl

private theorem l1FourierTransform_dualSchrodingerFun (μK : Measure K) [μK.IsHaarMeasure]
    [μK.Regular] (x : GWHGroup H K τ) (g : K → ℂ) (ξ : PontryaginDual K) :
    PontryaginDual.l1FourierTransform μK (dualSchrodingerFun τ x g) ξ =
      ((((deltaH τ (gwhH x) : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * (gwhZ x : ℂ) *
        ((ξ (gwhK x) : Circle) : ℂ) * star ((gwhOmega x (gwhK x) : Circle) : ℂ) *
        PontryaginDual.l1FourierTransform μK g
          (dualAction τ (gwhH x)⁻¹ (ξ * (gwhOmega x)⁻¹)) := by
  set h := gwhH x; set k := gwhK x; set ω := gwhOmega x; set z := gwhZ x
  have hδ_pos : (0 : ℝ) < (deltaH τ h : ℝ≥0) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  rw [PontryaginDual.l1FourierTransform_def,
    show (fun k' : K ↦ dualSchrodingerFun τ x g k' * star (ξ k' : ℂ)) =
      fun k' : K ↦ ((((deltaH τ h : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (z : ℂ) *
        (((ω k' : Circle) : ℂ) * star (ξ k' : ℂ) * g (τ h⁻¹ (k' * k))) from funext fun k' ↦ by
      dsimp only [dualSchrodingerFun, dualSchrodingerCoeff]; rw [dualSchrodingerWarp_apply]; ring,
    integral_const_mul, ← integral_mul_left_eq_self _ k⁻¹]
  have hstep2 : (fun k' : K ↦
      ((ω (k⁻¹ * k') : Circle) : ℂ) * star (ξ (k⁻¹ * k') : ℂ) * g (τ h⁻¹ ((k⁻¹ * k') * k))) =
      fun k' : K ↦ (((ξ k : Circle) : ℂ) * star ((ω k : Circle) : ℂ)) *
        (g (τ h⁻¹ k') * star (((ξ * ω⁻¹) k' : Circle) : ℂ)) := funext fun k' ↦ by
    have hkk' : (k⁻¹ * k') * k = k' := by rw [mul_comm k⁻¹ k', mul_assoc, inv_mul_cancel, mul_one]
    have hω : ((ω (k⁻¹ * k') : Circle) : ℂ) = star ((ω k : Circle) : ℂ) * ((ω k' : Circle) : ℂ) :=
      by rw [map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, RCLike.star_def]
    have hξ : star ((ξ (k⁻¹ * k') : Circle) : ℂ) =
        ((ξ k : Circle) : ℂ) * star ((ξ k' : Circle) : ℂ) := by
      rw [map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
        RCLike.star_def, _root_.map_mul, Complex.conj_conj]
    have hξω : star (((ξ * ω⁻¹) k' : Circle) : ℂ) =
        ((ω k' : Circle) : ℂ) * star ((ξ k' : Circle) : ℂ) := by
      rw [PontryaginDual.mul_apply, PontryaginDual.inv_apply, Circle.coe_mul,
        Circle.coe_inv_eq_conj, RCLike.star_def, _root_.map_mul, Complex.conj_conj, mul_comm]
    rw [hkk', hω, hξ, hξω]; ring
  let F : K → ℂ := fun v ↦ g v * star ((dualAction τ h⁻¹ (ξ * ω⁻¹) v : Circle) : ℂ)
  have hcomp : (fun k' : K ↦ g (τ h⁻¹ k') * star (((ξ * ω⁻¹) k' : Circle) : ℂ)) =
      fun k' ↦ F (τ h⁻¹ k') := funext fun k' ↦
    congrArg (fun u : Circle ↦ g (τ h⁻¹ k') * star (u : ℂ))
      (by rw [dualAction_apply_apply, inv_inv, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel,
        map_one, MulAut.one_apply])
  rw [hstep2, integral_const_mul, hcomp, integral_comp_tau_inv_eq τ μK h F, Complex.real_smul,
    ← PontryaginDual.l1FourierTransform_def]
  have hpow : ((((deltaH τ h : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      ((((deltaH τ h : ℝ≥0) : ℝ)⁻¹ : ℝ) : ℂ) =
      ((((deltaH τ h : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [← Real.rpow_neg_one, ← Real.rpow_add hδ_pos]; norm_num
  linear_combination (z : ℂ) * ((ξ k : Circle) : ℂ) * star ((ω k : Circle) : ℂ) *
    PontryaginDual.l1FourierTransform μK g (dualAction τ h⁻¹ (ξ * ω⁻¹)) * hpow

variable [T2Space K]

/-- **Plancherel unitary intertwining** (Remark 3.4): `PontryaginDual.plancherelEquiv μK`
intertwines `dualSchrodingerRep τ μK` with `schrodingerRep τ μK`. -/
theorem plancherelEquiv_dualSchrodingerRep
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] (x : GWHGroup H K τ) (f : Lp ℂ 2 μK) :
    PontryaginDual.plancherelEquiv μK
        ((dualSchrodingerRep τ μK x : Lp ℂ 2 μK →L[ℂ] Lp ℂ 2 μK) f) =
      (schrodingerRep τ μK x :
          Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
          Lp ℂ 2 (PontryaginDual.dualMeasure μK))
        (PontryaginDual.plancherelEquiv μK f) := by
  let ν := PontryaginDual.dualMeasure μK; let E₁ := Lp ℂ 2 μK; let E₂ := Lp ℂ 2 ν
  have hd : Dense {u : E₁ | ∃ g : K → ℂ, Continuous g ∧ HasCompactSupport g ∧ u =ᵐ[μK] g} :=
    Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := μK) (p := 2) ENNReal.ofNat_ne_top
  refine congrFun (((PontryaginDual.plancherelEquiv μK).continuous.comp
    (dualSchrodingerRep τ μK x : E₁ →L[ℂ] E₁).continuous).ext_on hd
    ((schrodingerRep τ μK x : E₂ →L[ℂ] E₂).continuous.comp
      (PontryaginDual.plancherelEquiv μK).continuous) ?_) f
  rintro u ⟨g, hg_cont, hg_supp, hu_ae⟩
  have hg_mem : MemLp g 2 μK := hg_cont.memLp_of_hasCompactSupport hg_supp
  have hg_int : Integrable g μK := hg_cont.integrable_of_hasCompactSupport hg_supp
  let g1 : K → ℂ := dualSchrodingerFun τ x g
  have hg1_cont : Continuous g1 := (continuous_dualSchrodingerCoeff τ x).mul
    (hg_cont.comp (dualSchrodingerWarp τ x).continuous)
  have hg1_supp : HasCompactSupport g1 :=
    (hg_supp.comp_homeomorph (dualSchrodingerWarp τ x)).mul_left
  have hg1_mem : MemLp g1 2 μK := hg1_cont.memLp_of_hasCompactSupport hg1_supp
  have hg1_int : Integrable g1 μK := hg1_cont.integrable_of_hasCompactSupport hg1_supp
  have hdual_u : (dualSchrodingerRep τ μK x : E₁ →L[ℂ] E₁) u = hg1_mem.toLp g1 := Lp.ext <| by
    filter_upwards [coeFn_dualSchrodingerRep_apply τ μK x u,
      (qmp_dualSchrodingerWarp τ μK x).ae_eq_comp hu_ae, hg1_mem.coeFn_toLp] with k' h1 h2 h3
    dsimp only [Function.comp_apply] at h2; rw [h1, h3]
    dsimp only [g1, dualSchrodingerFun, dualSchrodingerCoeff]
    rw [dualSchrodingerWarp_apply] at h2 ⊢; rw [h2]
  have h1 : (⇑(PontryaginDual.plancherelEquiv μK
      ((dualSchrodingerRep τ μK x : E₁ →L[ℂ] E₁) u)) : PontryaginDual K → ℂ) =ᵐ[ν]
      PontryaginDual.l1FourierTransform μK g1 := by
    rw [hdual_u]; exact PontryaginDual.coeFn_plancherelEquiv_toLp_of_integrable μK hg1_int hg1_mem
  have hhat := PontryaginDual.coeFn_plancherelEquiv_toLp_of_integrable μK hg_int hg_mem
  rw [← Lp.ext (hu_ae.trans hg_mem.coeFn_toLp.symm)] at hhat
  have h2 : (⇑((schrodingerRep τ μK x : E₂ →L[ℂ] E₂)
        (PontryaginDual.plancherelEquiv μK u)) : PontryaginDual K → ℂ) =ᵐ[ν]
      fun ξ ↦ ((((deltaH τ (gwhH x) : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * (gwhZ x : ℂ) *
        ((ξ (gwhK x) : Circle) : ℂ) * star ((gwhOmega x (gwhK x) : Circle) : ℂ) *
        PontryaginDual.l1FourierTransform μK g
          (dualAction τ (gwhH x)⁻¹ (ξ * (gwhOmega x)⁻¹)) := by
    filter_upwards [coeFn_schrodingerRep_apply τ μK x (PontryaginDual.plancherelEquiv μK u),
      (qmp_dualActionWarp τ ν (gwhH x) (gwhOmega x)).ae_eq_comp hhat] with ξ ha hb
    dsimp only [Function.comp_apply] at hb; rw [ha]; congr 1
  exact Lp.ext (h1.trans (EventuallyEq.trans (Eventually.of_forall fun ξ ↦
    l1FourierTransform_dualSchrodingerFun τ μK x g ξ) h2.symm))

/-- Strong continuity of `dualSchrodingerRep`: $x \mapsto \tilde{\pi}(x)f$ is continuous on
$\mathbb{H}(G_\tau)$ for every $f \in L^2(K, \mu_K)$. -/
theorem continuous_dualSchrodingerRep_apply (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (f : Lp ℂ 2 μK) :
    Continuous (fun x : GWHGroup H K τ ↦
      (dualSchrodingerRep τ μK x : Lp ℂ 2 μK →L[ℂ] Lp ℂ 2 μK) f) := by
  let _ : MeasurableSpace (PontryaginDual K) := borel _
  have _ : BorelSpace (PontryaginDual K) := ⟨rfl⟩
  rw [show (fun x : GWHGroup H K τ ↦
      (dualSchrodingerRep τ μK x : Lp ℂ 2 μK →L[ℂ] Lp ℂ 2 μK) f) =
      fun x ↦ (PontryaginDual.plancherelEquiv μK).symm
        ((schrodingerRep τ μK x :
            Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
            Lp ℂ 2 (PontryaginDual.dualMeasure μK))
          (PontryaginDual.plancherelEquiv μK f)) from funext fun x ↦
    (PontryaginDual.plancherelEquiv μK).eq_symm_apply.mpr
      (plancherelEquiv_dualSchrodingerRep τ μK x f)]
  exact (PontryaginDual.plancherelEquiv μK).symm.continuous.comp
    (continuous_schrodingerRep_apply τ μK (PontryaginDual.plancherelEquiv μK f))

/-- **Remark 3.4** (`ssquar.int._GWH.tex` lines 166–186): whenever $H$ is compact,
`dualSchrodingerRep τ μK` is irreducible. -/
theorem isIrreducible_dualSchrodingerRep_of_compactSpace [CompactSpace H]
    [SecondCountableTopology K] (μK : Measure K) [μK.IsHaarMeasure] :
    IsIrreducibleUnitaryRep (dualSchrodingerRep τ μK) := by
  let _ : MeasurableSpace (PontryaginDual K) := borel _
  have _ : BorelSpace (PontryaginDual K) := ⟨rfl⟩
  exact (isIrreducibleUnitaryRep_iff_of_linearIsometryEquiv (dualSchrodingerRep τ μK)
    (schrodingerRep τ μK) (PontryaginDual.plancherelEquiv μK)
    (plancherelEquiv_dualSchrodingerRep τ μK)).mpr
    (isIrreducible_schrodingerRep_of_compactSpace τ μK)

/-- **Remark 3.4**: $\tilde{\pi}$ is square-integrable if and only if $\pi$ is square-integrable.
-/
theorem isSquareIntegrable_dualSchrodingerRep_iff_isSquareIntegrable_schrodingerRep
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    [MeasurableSpace (GWHGroup H K τ)]
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] (μG : Measure (GWHGroup H K τ)) :
    IsSquareIntegrableRep (dualSchrodingerRep τ μK) μG ↔
      IsSquareIntegrableRep (schrodingerRep τ μK) μG :=
  isSquareIntegrableRep_iff_of_linearIsometryEquiv (dualSchrodingerRep τ μK)
    (schrodingerRep τ μK) (PontryaginDual.plancherelEquiv μK)
    (plancherelEquiv_dualSchrodingerRep τ μK) μG

/-- **Remark 3.4** combined with Corollary 3.3: `dualSchrodingerRep τ μK` is square-integrable
on $\mathbb{H}(G_\tau)$ if and only if $H$ is compact. -/
theorem isSquareIntegrable_dualSchrodingerRep_iff_compactSpace
    [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    [MeasurableSpace (GWHGroup H K τ)] [BorelSpace (GWHGroup H K τ)]
    (μK : Measure K) [μK.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure] [SigmaFinite μH] :
    IsSquareIntegrableRep (dualSchrodingerRep τ μK)
        (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) ↔ CompactSpace H :=
  (isSquareIntegrable_dualSchrodingerRep_iff_isSquareIntegrable_schrodingerRep τ μK
    (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH)).trans
    (isSquareIntegrable_schrodingerRep_iff_compactSpace τ μK μH)

end DualSchrodingerRep

/-! ### 3. Unconditional Irreducibility via $h = 1$ Plancherel and Tonelli -/

section GeneralIrreducibility

private theorem lp_enorm_sq_lintegral' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (φ : Lp ℂ 2 μ) : ENNReal.ofReal (‖φ‖ ^ 2) = ∫⁻ ξ : α, ‖(φ : α → ℂ) ξ‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [Lp.norm_def, ← ENNReal.toReal_pow,
    ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_lt_top φ).ne),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable φ), ENNReal.toReal_ofNat, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- **Unconditional irreducibility of `schrodingerRep`**: `schrodingerRep τ μK` is irreducible
without assuming compactness of $H$. -/
theorem isIrreducible_schrodingerRep
    {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]
    (μK : Measure K) [μK.IsHaarMeasure] : IsIrreducibleUnitaryRep (schrodingerRep τ μK) := by
  rw [isIrreducibleUnitaryRep_def]
  let ν := PontryaginDual.dualMeasure μK; let E := Lp ℂ 2 ν
  intro M hM_closed hM_inv
  by_cases hbot : M = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have _ : CompleteSpace M := hM_closed.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro ψ hψ_orth; rw [Submodule.mem_bot]
    have hvanish : ∀ ω : PontryaginDual K, ∫⁻ ξ : PontryaginDual K,
        ‖(ψ : PontryaginDual K → ℂ) ξ‖ₑ ^ (2 : ℝ) *
          ‖(φ : PontryaginDual K → ℂ) (ξ * ω⁻¹)‖ₑ ^ (2 : ℝ) ∂ν = 0 := fun ω ↦ by
      let gω : PontryaginDual K → ℂ := fun ξ ↦
        (ψ : PontryaginDual K → ℂ) ξ * star ((φ : PontryaginDual K → ℂ) (ξ * ω⁻¹))
      have hmp : MeasurePreserving (fun ξ : PontryaginDual K ↦ ξ * ω⁻¹) ν ν :=
        ⟨measurable_mul_const ω⁻¹, by simpa [mul_comm] using map_mul_left_eq_self ν ω⁻¹⟩
      have hφ_mem' : MemLp (fun ξ : PontryaginDual K ↦
          star ((φ : PontryaginDual K → ℂ) (ξ * ω⁻¹))) 2 ν :=
        ((Lp.memLp φ).comp_measurePreserving hmp).congr_norm
          (continuous_star.measurable.comp
            ((Lp.stronglyMeasurable φ).measurable.comp hmp.measurable)).aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ (norm_star _).symm)
      have hgω_int : Integrable gω ν := (Lp.memLp ψ).integrable_mul hφ_mem'
      have hft0 : ∀ Φ : PontryaginDual (PontryaginDual K),
          PontryaginDual.l1FourierTransform ν gω Φ = 0 := fun Φ ↦ by
        obtain ⟨k, rfl⟩ := (PontryaginDual.evalEquiv K).surjective Φ
        have hzero : ⟪(schrodingerRep τ μK (mkGWH (τ := τ) 1 k ω 1) : E →L[ℂ] E) φ, ψ⟫_ℂ = 0 :=
          Submodule.inner_right_of_mem_orthogonal (hM_inv _ φ hφ_mem) hψ_orth
        rw [inner_schrodingerRep_apply] at hzero
        simp only [gwhH_mkGWH, gwhK_mkGWH, gwhOmega_mkGWH, gwhZ_mkGWH, map_one, Units.val_one,
          NNReal.coe_one, Real.one_rpow, Complex.ofReal_one, Circle.coe_one, mul_one, one_mul,
          inv_one, MulAut.one_apply] at hzero
        have hint_eq : (∫ ξ : PontryaginDual K,
            star (((ξ k : Circle) : ℂ) * star ((ω k : Circle) : ℂ) *
                (φ : PontryaginDual K → ℂ) (ξ * ω⁻¹)) *
              (ψ : PontryaginDual K → ℂ) ξ ∂ν) =
            ((ω k : Circle) : ℂ) * PontryaginDual.l1FourierTransform ν gω
              (PontryaginDual.evalEquiv K k) := by
          rw [PontryaginDual.l1FourierTransform_def, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
          dsimp only [gω]; rw [PontryaginDual.evalEquiv_apply]
          simp only [star_mul', star_star]; ring
        rw [hint_eq] at hzero
        exact (mul_eq_zero.mp hzero).resolve_left (Circle.coe_ne_zero (ω k))
      let _ : MeasurableSpace (PontryaginDual (PontryaginDual K)) := borel _
      have _ : BorelSpace (PontryaginDual (PontryaginDual K)) := ⟨rfl⟩
      have hpl := PontryaginDual.lintegral_enorm_sq_l1FourierTransform_eq ν hgω_int
      rw [show (∫⁻ Φ : PontryaginDual (PontryaginDual K),
            ‖PontryaginDual.l1FourierTransform ν gω Φ‖ₑ ^ (2 : ℝ)
            ∂(PontryaginDual.dualMeasure ν)) = 0 by simp_rw [hft0]; simp] at hpl
      calc ∫⁻ ξ : PontryaginDual K, ‖(ψ : PontryaginDual K → ℂ) ξ‖ₑ ^ (2 : ℝ) *
            ‖(φ : PontryaginDual K → ℂ) (ξ * ω⁻¹)‖ₑ ^ (2 : ℝ) ∂ν
          = ∫⁻ ξ : PontryaginDual K, ‖gω ξ‖ₑ ^ (2 : ℝ) ∂ν := lintegral_congr fun ξ ↦ by
            dsimp only [gω]; rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
            congr 2; rw [← ofReal_norm (star _), norm_star, ofReal_norm]
        _ = 0 := hpl.symm
    have hton : (∫⁻ ω : PontryaginDual K, ∫⁻ ξ : PontryaginDual K,
          ‖(ψ : PontryaginDual K → ℂ) ξ‖ₑ ^ (2 : ℝ) *
            ‖(φ : PontryaginDual K → ℂ) (ξ * ω⁻¹)‖ₑ ^ (2 : ℝ) ∂ν ∂ν) = 0 := by
      simp_rw [hvanish]; simp
    have hm_prod : Measurable (fun p : PontryaginDual K × PontryaginDual K ↦
        ‖(ψ : PontryaginDual K → ℂ) p.2‖ₑ ^ (2 : ℝ) *
          ‖(φ : PontryaginDual K → ℂ) (p.2 * p.1⁻¹)‖ₑ ^ (2 : ℝ)) :=
      (((Lp.stronglyMeasurable ψ).measurable.comp measurable_snd).eNorm.pow_const (2 : ℝ)).mul
        (((Lp.stronglyMeasurable φ).measurable.comp
          (measurable_snd.mul measurable_fst.inv)).eNorm.pow_const (2 : ℝ))
    rw [lintegral_lintegral_swap hm_prod.aemeasurable] at hton
    have _ : ν.IsInvInvariant := Measure.IsHaarMeasure.isInvInvariant_of_regular ν
    have hinner : ∀ ξ : PontryaginDual K,
        (∫⁻ ω : PontryaginDual K, ‖(ψ : PontryaginDual K → ℂ) ξ‖ₑ ^ (2 : ℝ) *
            ‖(φ : PontryaginDual K → ℂ) (ξ * ω⁻¹)‖ₑ ^ (2 : ℝ) ∂ν) =
          ‖(ψ : PontryaginDual K → ℂ) ξ‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖φ‖ ^ 2) := fun ξ ↦ by
      have hm : Measurable (fun ω : PontryaginDual K ↦
          ‖(φ : PontryaginDual K → ℂ) (ξ * ω⁻¹)‖ₑ ^ (2 : ℝ)) :=
        ((Lp.stronglyMeasurable φ).measurable.comp
          ((measurable_const_mul ξ).comp measurable_inv)).eNorm.pow_const (2 : ℝ)
      rw [lintegral_const_mul _ hm,
        lintegral_inv_eq_self (μ := ν)
          (fun u : PontryaginDual K ↦ ‖(φ : PontryaginDual K → ℂ) (ξ * u)‖ₑ ^ (2 : ℝ)),
        lintegral_mul_left_eq_self (μ := ν)
          (fun u : PontryaginDual K ↦ ‖(φ : PontryaginDual K → ℂ) u‖ₑ ^ (2 : ℝ)) ξ,
        ← lp_enorm_sq_lintegral']
    simp_rw [hinner] at hton
    rw [lintegral_mul_const _ ((Lp.stronglyMeasurable ψ).measurable.eNorm.pow_const (2 : ℝ)),
      ← lp_enorm_sq_lintegral'] at hton
    have hψ_zero : ENNReal.ofReal (‖ψ‖ ^ 2) = 0 := (mul_eq_zero.mp hton).resolve_right
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hφ_ne))).ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((ENNReal.ofReal_eq_zero.mp hψ_zero).antisymm
      (sq_nonneg _)))

/-- Unconditional irreducibility of `dualSchrodingerRep` without compactness of $H$. -/
theorem isIrreducible_dualSchrodingerRep
    {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]
    (μK : Measure K) [μK.IsHaarMeasure] : IsIrreducibleUnitaryRep (dualSchrodingerRep τ μK) := by
  let _ : MeasurableSpace (PontryaginDual K) := borel _
  have _ : BorelSpace (PontryaginDual K) := ⟨rfl⟩
  exact (isIrreducibleUnitaryRep_iff_of_linearIsometryEquiv (dualSchrodingerRep τ μK)
    (schrodingerRep τ μK) (PontryaginDual.plancherelEquiv μK)
    (plancherelEquiv_dualSchrodingerRep τ μK)).mpr (isIrreducible_schrodingerRep τ μK)

end GeneralIrreducibility

/-! ### 4. Remark 3.5 (Part 1): Trivial-$K$ Counterexample -/

section TrivialKCounterexample

/-- `Multiplicative ℝ` is not compact. -/
theorem not_compactSpace_multiplicative_real : ¬ CompactSpace (Multiplicative ℝ) := by
  intro hcomp
  have _ : CompactSpace ℝ := (PontryaginDual.toMultiplicativeHomeomorph ℝ).symm.compactSpace
  exact not_bddAbove_univ (isCompact_univ : IsCompact (Set.univ : Set ℝ)).bddAbove

/-- For trivial $K = \mathrm{PUnit}$ and arbitrary $H$, $L^2(\widehat{K}, \mu_{\widehat{K}})$ is
unitarily isomorphic to $\mathbb{C}$ and `schrodingerRep` is irreducible. -/
theorem isIrreducible_trivialRight_schrodingerRep
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] :
    let _ : TopologicalSpace PUnit := ⊥; let _ : DiscreteTopology PUnit := ⟨rfl⟩
    let _ : MeasurableSpace PUnit := borel PUnit; let _ : BorelSpace PUnit := ⟨rfl⟩
    let _ : MeasurableSpace (PontryaginDual PUnit) := borel _
    have _ : BorelSpace (PontryaginDual PUnit) := ⟨rfl⟩
    have _ : SemidirectProduct.ContinuousAction (1 : H →* MulAut PUnit) := ⟨continuous_snd⟩
    let μK : Measure PUnit := Measure.haar
    Nonempty (Lp ℂ 2 (PontryaginDual.dualMeasure μK) ≃ₗᵢ[ℂ] ℂ) ∧
      IsIrreducibleUnitaryRep (schrodingerRep (1 : H →* MulAut PUnit) μK) := by
  intro _ _ _ _ _ _ _ μK
  let ν := PontryaginDual.dualMeasure μK
  have _ : Subsingleton (PontryaginDual PUnit) :=
    ⟨fun χ₁ χ₂ ↦ PontryaginDual.ext fun ⟨⟩ ↦ by rw [map_one, map_one]⟩
  have _ : Inhabited (PontryaginDual PUnit) := ⟨1⟩
  have hν_pos : 0 < ν Set.univ := isOpen_univ.measure_pos ν Set.univ_nonempty
  have hν_lt_top : ν Set.univ < ⊤ := (Set.Finite.isCompact (Set.toFinite Set.univ)).measure_lt_top
  let m : ℝ := (ν Set.univ).toReal
  have hm_pos : 0 < m := ENNReal.toReal_pos hν_pos.ne' hν_lt_top.ne
  let c : ℝ := Real.sqrt m
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hm_pos
  have hcC_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hae_pt (u v : PontryaginDual PUnit → ℂ) (h : u =ᵐ[ν] v) : u 1 = v 1 := by
    by_contra hne
    have hs : {χ : PontryaginDual PUnit | u χ ≠ v χ} = Set.univ :=
      Set.eq_univ_of_forall fun χ ↦ by rwa [Subsingleton.elim χ 1]
    rw [EventuallyEq, ae_iff, hs] at h; exact hν_pos.ne' h
  have hconst_mem : ∀ z : ℂ, MemLp (fun _ : PontryaginDual PUnit ↦ z) 2 ν := fun z ↦ memLp_const z
  let equivC : Lp ℂ 2 ν ≃ₗᵢ[ℂ] ℂ :=
    { toFun := fun f ↦ (c : ℂ) * (f : PontryaginDual PUnit → ℂ) 1
      invFun := fun z ↦ (hconst_mem (z / (c : ℂ))).toLp _
      map_add' := fun f g ↦ by rw [hae_pt _ _ (Lp.coeFn_add f g), Pi.add_apply, mul_add]
      map_smul' := fun a f ↦ by
        rw [hae_pt _ _ (Lp.coeFn_smul a f), Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun f ↦ Lp.ext <| Eventually.of_forall fun χ ↦ by
        dsimp only
        rw [Subsingleton.elim χ 1, hae_pt _ _ (hconst_mem _).coeFn_toLp,
          mul_div_cancel_left₀ _ hcC_ne]
      right_inv := fun z ↦ by
        dsimp only; rw [hae_pt _ _ (hconst_mem _).coeFn_toLp, mul_div_cancel₀ _ hcC_ne]
      norm_map' := fun f ↦ by
        change ‖(c : ℂ) * (f : PontryaginDual PUnit → ℂ) 1‖ = ‖f‖
        have hlin := lp_enorm_sq_lintegral' f
        rw [show (fun χ : PontryaginDual PUnit ↦ ‖(f : _ → ℂ) χ‖ₑ ^ (2 : ℝ)) =
              fun _ ↦ ‖(f : _ → ℂ) 1‖ₑ ^ (2 : ℝ) from
                funext fun χ ↦ by rw [Subsingleton.elim χ 1],
          lintegral_const,
          show ν Set.univ = ENNReal.ofReal m from (ENNReal.ofReal_toReal hν_lt_top.ne).symm,
          ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          Real.rpow_two, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm] at hlin
        have hnorm_f : ‖f‖ ^ 2 = m * ‖(f : PontryaginDual PUnit → ℂ) 1‖ ^ 2 :=
          (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
            (mul_nonneg hm_pos.le (sq_nonneg _))).mp hlin
        have hsq : ‖(c : ℂ) * (f : PontryaginDual PUnit → ℂ) 1‖ ^ 2 = ‖f‖ ^ 2 := by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
            Real.sq_sqrt hm_pos.le, hnorm_f]
        nlinarith [norm_nonneg ((c : ℂ) * (f : PontryaginDual PUnit → ℂ) 1), norm_nonneg f] }
  exact ⟨⟨equivC⟩, isIrreducible_schrodingerRep (1 : H →* MulAut PUnit) μK⟩

/-- **Remark 3.5 (first counterexample to converse of Corollary 3.2)**:
$H = \mathrm{Multiplicative}\ \mathbb{R}$ (noncompact) and $K = \mathrm{PUnit}$ give irreducible
`schrodingerRep` on $L^2(\widehat{K}) \simeq \mathbb{C}$. -/
theorem exists_noncompact_trivialRight_isIrreducible_schrodingerRep :
    ∃ (H K : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
      (_ : CommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
      (_ : LocallyCompactSpace K) (_ : T2Space K) (_ : MeasurableSpace K) (_ : BorelSpace K)
      (_ : SecondCountableTopology K)
      (_ : MeasurableSpace (PontryaginDual K)) (_ : BorelSpace (PontryaginDual K))
      (τ : H →* MulAut K) (_ : SemidirectProduct.ContinuousAction τ)
      (μK : Measure K) (_ : μK.IsHaarMeasure),
      ¬ CompactSpace H ∧
        Nonempty (Lp ℂ 2 (PontryaginDual.dualMeasure μK) ≃ₗᵢ[ℂ] ℂ) ∧
        IsIrreducibleUnitaryRep (schrodingerRep τ μK) := by
  let _ : TopologicalSpace PUnit := ⊥; have _ : DiscreteTopology PUnit := ⟨rfl⟩
  let _ : MeasurableSpace PUnit := borel PUnit; have _ : BorelSpace PUnit := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual PUnit) := borel _
  have _ : BorelSpace (PontryaginDual PUnit) := ⟨rfl⟩
  have _ : SemidirectProduct.ContinuousAction (1 : Multiplicative ℝ →* MulAut PUnit) :=
    ⟨continuous_snd⟩
  obtain ⟨hequiv, hirr⟩ := isIrreducible_trivialRight_schrodingerRep (H := Multiplicative ℝ)
  exact ⟨Multiplicative ℝ, PUnit, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (1 : Multiplicative ℝ →* MulAut PUnit), inferInstance,
    (Measure.haar : Measure PUnit), inferInstance,
    not_compactSpace_multiplicative_real, hequiv, hirr⟩

end TrivialKCounterexample

/-! ### 5. Remark 3.5 (Part 2): Affine Counterexample on $\mathbb{R}^+ \times_\tau \mathbb{R}$ -/

section AffineCounterexample

/-- The positive multiplicative group `NNRealˣ` ($\mathbb{R}^+$) is not compact. -/
theorem not_compactSpace_nnrealUnits : ¬ CompactSpace NNRealˣ := by
  intro hcomp
  obtain ⟨M, hM⟩ := (isCompact_range (NNReal.continuous_coe.comp Units.continuous_val :
    Continuous fun a : NNRealˣ ↦ ((a : ℝ≥0) : ℝ))).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hle : ((Units.mk0 ((n : ℝ≥0) + 1) (by positivity) : NNRealˣ) : ℝ≥0) ≤ M := by
    exact_mod_cast hM (Set.mem_range_self _)
  linarith [(by simpa using hle : (n : ℝ) + 1 ≤ M)]

/-- Continuous additive dilation automorphism $x \mapsto a x$ on $\mathbb{R}$ for
$a \in \mathbb{R}^+$. -/
@[expose] noncomputable def affinePosScaleEquiv (a : NNRealˣ) : ℝ ≃ₜ+ ℝ where
  toFun x := ((a : ℝ≥0) : ℝ) * x
  invFun x := ((a : ℝ≥0) : ℝ)⁻¹ * x
  left_inv x := by
    have ha : ((a : ℝ≥0) : ℝ) ≠ 0 :=
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero a))).ne'
    dsimp only; rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  right_inv x := by
    have ha : ((a : ℝ≥0) : ℝ) ≠ 0 :=
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero a))).ne'
    dsimp only; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  map_add' x y := mul_add ((a : ℝ≥0) : ℝ) x y
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

/-- Definitional unfolding of `affinePosScaleEquiv`. -/
theorem affinePosScaleEquiv_def (a : NNRealˣ) :
    (⇑(affinePosScaleEquiv a) : ℝ → ℝ) = fun x ↦ ((a : ℝ≥0) : ℝ) * x := rfl

/-- Pointwise evaluation of `affinePosScaleEquiv`. -/
@[simp]
theorem affinePosScaleEquiv_apply (a : NNRealˣ) (x : ℝ) :
    affinePosScaleEquiv a x = ((a : ℝ≥0) : ℝ) * x := rfl

/-- Twisting action $\tau : \mathbb{R}^+ \to* \mathrm{MulAut}(\mathrm{Multiplicative}\
\mathbb{R})$ given by $\tau_a(x) = a \cdot x$. -/
@[expose] noncomputable def affinePosAction : NNRealˣ →* MulAut (Multiplicative ℝ) where
  toFun a := (affinePosScaleEquiv a).toAddEquiv.toMultiplicative
  map_one' := by
    ext x; change Multiplicative.ofAdd (((1 : ℝ≥0) : ℝ) * Multiplicative.toAdd x) = x; simp
  map_mul' a b := by
    ext x
    change Multiplicative.ofAdd (((((a * b : NNRealˣ) : ℝ≥0) : ℝ) * Multiplicative.toAdd x)) =
      Multiplicative.ofAdd (((a : ℝ≥0) : ℝ) * (((b : ℝ≥0) : ℝ) * Multiplicative.toAdd x))
    simp [mul_assoc]

/-- Definitional unfolding of `affinePosAction`. -/
theorem affinePosAction_def (a : NNRealˣ) :
    affinePosAction a = (affinePosScaleEquiv a).toAddEquiv.toMultiplicative := rfl

/-- Evaluation of `affinePosAction` in additive coordinates. -/
@[simp]
theorem toAdd_affinePosAction_apply (a : NNRealˣ) (x : Multiplicative ℝ) :
    Multiplicative.toAdd (affinePosAction a x) = ((a : ℝ≥0) : ℝ) * Multiplicative.toAdd x := rfl

/-- Pointwise evaluation of `affinePosAction`. -/
@[simp]
theorem affinePosAction_apply (a : NNRealˣ) (x : Multiplicative ℝ) :
    affinePosAction a x = Multiplicative.ofAdd (((a : ℝ≥0) : ℝ) * Multiplicative.toAdd x) := rfl

/-- Joint continuity of `affinePosAction` on $\mathbb{R}^+ \times \mathbb{R}$. -/
instance instContinuousActionAffinePosAction :
    SemidirectProduct.ContinuousAction affinePosAction where
  continuous_apply :=
    continuous_ofAdd.comp ((NNReal.continuous_coe.comp (Units.continuous_val.comp
      continuous_fst)).mul (continuous_toAdd.comp continuous_snd))

/-- **Haar scaling modulus** (`ssquar.int._GWH.tex` line 193): $\delta_H(a) = a^{-1}$ for
`affinePosAction`. -/
@[simp]
theorem deltaH_affinePosAction (a : NNRealˣ) : deltaH affinePosAction a = a⁻¹ := by
  let A := affinePosScaleEquiv a
  let φa := SemidirectProduct.continuousMulEquivOfContinuousAction affinePosAction a
  let μR : Measure ℝ := volume; let μM : Measure (Multiplicative ℝ) := μR
  have _ : μM.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative μR
  have _ : μM.Regular := (inferInstance : μR.Regular)
  have h1 := measure_preimage_mulEquiv μM φa
    (Set.Ioo (Multiplicative.ofAdd (0 : ℝ)) (Multiplicative.ofAdd (1 : ℝ)))
  have h2 := measure_preimage_addEquiv μR A (Set.Ioo (0 : ℝ) 1)
  have hsame : μM (φa ⁻¹' Set.Ioo (Multiplicative.ofAdd (0 : ℝ)) (Multiplicative.ofAdd (1 : ℝ))) =
      μR (A ⁻¹' Set.Ioo (0 : ℝ) 1) := by
    rw [show (⇑φa : Multiplicative ℝ → Multiplicative ℝ) = fun x ↦ affinePosAction a x from
      funext fun x ↦ SemidirectProduct.continuousMulEquivOfContinuousAction_apply
        affinePosAction a x]
    rfl
  have hIoo : μM (Set.Ioo (Multiplicative.ofAdd (0 : ℝ)) (Multiplicative.ofAdd (1 : ℝ))) =
      μR (Set.Ioo (0 : ℝ) 1) := rfl
  rw [h1, h2, hIoo, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.smul_def, smul_eq_mul,
    mul_one, ENNReal.smul_def, smul_eq_mul, mul_one] at hsame
  have hchar : mulEquivHaarChar φa = addEquivAddHaarChar A :=
    inv_injective (ENNReal.coe_injective hsame)
  have hadd : addEquivAddHaarChar A = (a : ℝ≥0) := by
    rw [addEquivAddHaarChar_continuousAddEquiv_real A]; ext
    change ‖((a : ℝ≥0) : ℝ) * 1‖ = ((a : ℝ≥0) : ℝ)
    rw [mul_one, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  rw [Units.ext_iff, val_deltaH_apply, hchar, hadd, Units.val_inv_eq_inv_val]

/-- Lebesgue Haar measure on `Multiplicative ℝ`, pushing `volume : Measure ℝ` along `ofAdd`. -/
@[expose] noncomputable def realMulVolume : Measure (Multiplicative ℝ) :=
  (volume : Measure ℝ).map (PontryaginDual.toMultiplicativeHomeomorph ℝ)

/-- Definitional unfolding of `realMulVolume`. -/
theorem realMulVolume_def :
    realMulVolume = (volume : Measure ℝ).map (PontryaginDual.toMultiplicativeHomeomorph ℝ) := rfl

instance isHaarMeasure_realMulVolume : realMulVolume.IsHaarMeasure :=
  PontryaginDual.isHaarMeasure_map_ofAdd (volume : Measure ℝ)

instance regular_realMulVolume : realMulVolume.Regular :=
  Measure.Regular.map (PontryaginDual.toMultiplicativeHomeomorph ℝ)

/-- **Euclidean Plancherel dual measure on $\mathbb{R}$**: pushing `realMulVolume` along
`PontryaginDual.realMulEquiv` equals `PontryaginDual.dualMeasure realMulVolume`. -/
theorem dualMeasure_multiplicative_real :
    let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)) := borel _
    have _ : BorelSpace (PontryaginDual (Multiplicative ℝ)) := ⟨rfl⟩
    PontryaginDual.dualMeasure realMulVolume = realMulVolume.map PontryaginDual.realMulEquiv := by
  intro _ _
  let μFin : Measure (Fin 1 → ℝ) := volume
  have hfunU : μFin.map (MeasurableEquiv.funUnique (Fin 1) ℝ) = (volume : Measure ℝ) :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).map_eq
  let e1 : Multiplicative (Fin 1 → ℝ) ≃ₜ* Multiplicative ℝ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd x 0)
      invFun := fun t ↦ Multiplicative.ofAdd (fun _ ↦ Multiplicative.toAdd t)
      left_inv := fun x ↦ by ext i; rw [Fin.eq_zero i]; rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun :=
        continuous_ofAdd.comp ((continuous_apply (0 : Fin 1)).comp continuous_toAdd)
      continuous_invFun := continuous_ofAdd.comp (continuous_pi fun _ ↦ continuous_toAdd) }
  let _ : MeasurableSpace (Multiplicative (Fin 1 → ℝ)) := borel _
  have _ : BorelSpace (Multiplicative (Fin 1 → ℝ)) := ⟨rfl⟩
  let _ : MeasureSpace (Multiplicative (Fin 1 → ℝ)) :=
    ⟨μFin.map (PontryaginDual.toMultiplicativeHomeomorph (Fin 1 → ℝ))⟩
  let _ : MeasurableSpace (PontryaginDual (Multiplicative (Fin 1 → ℝ))) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative (Fin 1 → ℝ))) := ⟨rfl⟩
  have _ : (volume : Measure (Multiplicative (Fin 1 → ℝ))).IsHaarMeasure :=
    PontryaginDual.isHaarMeasure_map_ofAdd μFin
  have _ : (volume : Measure (Multiplicative (Fin 1 → ℝ))).Regular :=
    Measure.Regular.map (PontryaginDual.toMultiplicativeHomeomorph (Fin 1 → ℝ))
  let μ₁ : Measure (Multiplicative (Fin 1 → ℝ)) := volume
  have hpi := PontryaginDual.dualMeasure_multiplicative_pi_real 1
  have hmap_vol : μ₁.map e1 = realMulVolume := by
    change (μFin.map (PontryaginDual.toMultiplicativeHomeomorph (Fin 1 → ℝ))).map e1 = _
    rw [Measure.map_map (map_continuous e1).measurable
        (PontryaginDual.toMultiplicativeHomeomorph (Fin 1 → ℝ)).continuous.measurable,
      show (⇑e1 ∘ ⇑(PontryaginDual.toMultiplicativeHomeomorph (Fin 1 → ℝ))) =
        ⇑(PontryaginDual.toMultiplicativeHomeomorph ℝ) ∘
          ⇑(MeasurableEquiv.funUnique (Fin 1) ℝ) from rfl,
      ← Measure.map_map (PontryaginDual.toMultiplicativeHomeomorph ℝ).continuous.measurable
        (MeasurableEquiv.funUnique (Fin 1) ℝ).measurable, hfunU, ← realMulVolume_def]
  have hcongr_comp : (⇑(PontryaginDual.congr e1) ∘ ⇑(PontryaginDual.piRealMulEquiv 1)) =
      ⇑PontryaginDual.realMulEquiv ∘ ⇑e1 := by
    funext x; refine PontryaginDual.ext fun t ↦ ?_
    rw [Function.comp_apply, PontryaginDual.congr_apply, PontryaginDual.piRealMulEquiv_apply,
      Function.comp_apply, PontryaginDual.realMulEquiv_apply, Fintype.sum_unique]; rfl
  have _ : (μ₁.map e1).IsHaarMeasure := e1.isHaarMeasure_map μ₁
  have _ : (μ₁.map e1).Regular := Measure.Regular.map e1.toHomeomorph
  have hdm := PontryaginDual.dualMeasure_map_continuousMulEquiv e1 μ₁
  have hcongr_lhs : PontryaginDual.dualMeasure realMulVolume =
      PontryaginDual.dualMeasure (μ₁.map e1) := by
    refine PontryaginDual.dualMeasure_unique (μ₁.map e1)
      (PontryaginDual.dualMeasure realMulVolume) fun f ↦ ?_
    simpa [hmap_vol] using PontryaginDual.integral_norm_sq_l1FourierTransform_of_integrable
      realMulVolume f.integrable (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)
  rw [hcongr_lhs, hdm, hpi,
    Measure.map_map (map_continuous (PontryaginDual.congr e1)).measurable
      (map_continuous (PontryaginDual.piRealMulEquiv 1)).measurable, hcongr_comp,
    ← Measure.map_map (map_continuous PontryaginDual.realMulEquiv).measurable
      (map_continuous e1).measurable, hmap_vol]

private noncomputable def lpRealDualEquiv :
    let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)) := borel _
    have _ : BorelSpace (PontryaginDual (Multiplicative ℝ)) := ⟨rfl⟩
    Lp ℂ 2 realMulVolume ≃ₗᵢ[ℂ] Lp ℂ 2 (PontryaginDual.dualMeasure realMulVolume) :=
  let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative ℝ)) := ⟨rfl⟩
  let ν := PontryaginDual.dualMeasure realMulVolume
  let e : Multiplicative ℝ ≃ᵐ PontryaginDual (Multiplicative ℝ) :=
    PontryaginDual.realMulEquiv.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e realMulVolume ν :=
    ⟨(map_continuous PontryaginDual.realMulEquiv).measurable,
      dualMeasure_multiplicative_real.symm⟩
  let fwd := Lp.compMeasurePreservingₗᵢ ℂ (⇑e.symm) (hmp.symm e)
  { toLinearMap := fwd.toLinearMap
    invFun := Lp.compMeasurePreservingₗᵢ ℂ (⇑e) hmp
    norm_map' := fwd.norm_map
    left_inv := fun f ↦ Lp.ext <| by
      filter_upwards [Lp.coeFn_compMeasurePreserving (fwd f) hmp,
        hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f (hmp.symm e))]
        with x h1 h2
      simpa using h1.trans h2
    right_inv := fun g ↦ Lp.ext <| by
      filter_upwards [Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreservingₗᵢ ℂ (⇑e) hmp g) (hmp.symm e),
        (hmp.symm e).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving g hmp)]
        with ξ h1 h2
      simpa [fwd] using h1.trans h2 }

/-- The explicit affine Schrödinger representation on $L^2(\mathbb{R})$ (`ssquar.int._GWH.tex`
line 191), obtained by transporting `schrodingerRep affinePosAction realMulVolume` along
`PontryaginDual.realMulEquiv`. -/
noncomputable def affineSchrodingerRep :
    GWHGroup NNRealˣ (Multiplicative ℝ) affinePosAction →*
      unitary (Lp ℂ 2 realMulVolume →L[ℂ] Lp ℂ 2 realMulVolume) :=
  let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative ℝ)) := ⟨rfl⟩
  let U : Lp ℂ 2 realMulVolume ≃ₗᵢ[ℂ] Lp ℂ 2 (PontryaginDual.dualMeasure realMulVolume) :=
    lpRealDualEquiv
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp
    { toFun := fun x ↦
        (U.trans (Unitary.linearIsometryEquiv
          (schrodingerRep affinePosAction realMulVolume x))).trans U.symm
      map_one' := LinearIsometryEquiv.ext fun f ↦ by simp
      map_mul' := fun x y ↦ LinearIsometryEquiv.ext fun f ↦ by simp }

private theorem lpRealDualEquiv_affineSchrodingerRep
    (x : GWHGroup NNRealˣ (Multiplicative ℝ) affinePosAction) (f : Lp ℂ 2 realMulVolume) :
    let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)) := borel _
    have _ : BorelSpace (PontryaginDual (Multiplicative ℝ)) := ⟨rfl⟩
    lpRealDualEquiv ((affineSchrodingerRep x :
        Lp ℂ 2 realMulVolume →L[ℂ] Lp ℂ 2 realMulVolume) f) =
      (schrodingerRep affinePosAction realMulVolume x :
          Lp ℂ 2 (PontryaginDual.dualMeasure realMulVolume) →L[ℂ]
          Lp ℂ 2 (PontryaginDual.dualMeasure realMulVolume))
        (lpRealDualEquiv f) := by
  intro _ _
  let U : Lp ℂ 2 realMulVolume ≃ₗᵢ[ℂ] Lp ℂ 2 (PontryaginDual.dualMeasure realMulVolume) :=
    lpRealDualEquiv
  change U (U.symm _) = _; exact U.apply_symm_apply _

/-- **Explicit formula for $\pi$ on $L^2(\mathbb{R})$** (`ssquar.int._GWH.tex` line 191):
$\pi(a,x,\omega,z)f(\xi) = a^{1/2} z\,e^{2\pi i x(\xi - \omega)}\,f(a(\xi - \omega))$. -/
theorem coeFn_affineSchrodingerRep_apply (a : NNRealˣ) (x ω : ℝ) (z : Circle)
    (f : Lp ℂ 2 realMulVolume) :
    (⇑((affineSchrodingerRep (mkGWH a (Multiplicative.ofAdd x)
          (PontryaginDual.realMulEquiv (Multiplicative.ofAdd ω)) z) :
        Lp ℂ 2 realMulVolume →L[ℂ] Lp ℂ 2 realMulVolume) f) : Multiplicative ℝ → ℂ)
      =ᵐ[realMulVolume]
      fun ξ : Multiplicative ℝ ↦
        ((((a : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (z : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((x * (Multiplicative.toAdd ξ - ω) : ℝ) : ℂ)) *
          (f : Multiplicative ℝ → ℂ)
            (Multiplicative.ofAdd (((a : ℝ≥0) : ℝ) * (Multiplicative.toAdd ξ - ω))) := by
  let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative ℝ)) := ⟨rfl⟩
  let ν := PontryaginDual.dualMeasure realMulVolume
  let g := mkGWH (τ := affinePosAction) a (Multiplicative.ofAdd x)
    (PontryaginDual.realMulEquiv (Multiplicative.ofAdd ω)) z
  let e : Multiplicative ℝ ≃ᵐ PontryaginDual (Multiplicative ℝ) :=
    PontryaginDual.realMulEquiv.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e realMulVolume ν :=
    ⟨(map_continuous PontryaginDual.realMulEquiv).measurable,
      dualMeasure_multiplicative_real.symm⟩
  let warp : PontryaginDual (Multiplicative ℝ) → PontryaginDual (Multiplicative ℝ) := fun η ↦
    dualAction affinePosAction a⁻¹ (η * (PontryaginDual.realMulEquiv (Multiplicative.ofAdd ω))⁻¹)
  have hqmp_warp : QuasiMeasurePreserving warp ν ν :=
    qmp_dualActionWarp affinePosAction ν a (PontryaginDual.realMulEquiv (Multiplicative.ofAdd ω))
  have hwarp_eq : ∀ ξ : Multiplicative ℝ, warp (e ξ) =
      e (Multiplicative.ofAdd (((a : ℝ≥0) : ℝ) * (Multiplicative.toAdd ξ - ω))) := fun ξ ↦ by
    refine PontryaginDual.ext fun y ↦ ?_
    change dualAction affinePosAction a⁻¹ (PontryaginDual.realMulEquiv ξ *
      (PontryaginDual.realMulEquiv (Multiplicative.ofAdd ω))⁻¹) y =
      PontryaginDual.realMulEquiv
        (Multiplicative.ofAdd (((a : ℝ≥0) : ℝ) * (Multiplicative.toAdd ξ - ω))) y
    rw [← map_inv PontryaginDual.realMulEquiv, ← map_mul PontryaginDual.realMulEquiv,
      dualAction_apply_apply, inv_inv, PontryaginDual.realMulEquiv_apply,
      PontryaginDual.realMulEquiv_apply, toAdd_affinePosAction_apply, toAdd_mul, toAdd_inv,
      toAdd_ofAdd, toAdd_ofAdd]
    congr 2; ring
  let U : Lp ℂ 2 realMulVolume ≃ₗᵢ[ℂ] Lp ℂ 2 ν := lpRealDualEquiv
  have h1 := hmp.quasiMeasurePreserving.ae_eq_comp
    (coeFn_schrodingerRep_apply affinePosAction realMulVolume g (U f))
  have h2 := Lp.coeFn_compMeasurePreserving
    ((schrodingerRep affinePosAction realMulVolume g : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (U f)) hmp
  have h3 := (hqmp_warp.comp hmp.quasiMeasurePreserving).ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f (hmp.symm e))
  filter_upwards [h2, h1, h3] with ξ ha hb hc
  have heq_s : (affineSchrodingerRep g : _ →L[ℂ] _) f =
      Lp.compMeasurePreservingₗᵢ ℂ (⇑e) hmp
        ((schrodingerRep affinePosAction realMulVolume g : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (U f)) :=
    U.eq_symm_apply.mpr (lpRealDualEquiv_affineSchrodingerRep g f)
  rw [heq_s]
  change (⇑(Lp.compMeasurePreserving (⇑e) hmp
    ((schrodingerRep affinePosAction realMulVolume g : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (U f))) :
    Multiplicative ℝ → ℂ) ξ = _
  rw [ha, hb]
  simp only [Function.comp_apply, g, gwhH_mkGWH, gwhK_mkGWH, gwhOmega_mkGWH, gwhZ_mkGWH,
    deltaH_affinePosAction, Units.val_inv_eq_inv_val, NNReal.coe_inv]
  have hrpow : (((((a : ℝ≥0) : ℝ)⁻¹) : ℝ) ^ (-1 / 2 : ℝ)) = ((a : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) := by
    have ha_pos : (0 : ℝ) < (a : ℝ≥0) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero a))
    rw [Real.inv_rpow ha_pos.le, ← Real.rpow_neg ha_pos.le]; norm_num
  have harg : (U f : PontryaginDual (Multiplicative ℝ) → ℂ) (warp (e ξ)) =
      (f : Multiplicative ℝ → ℂ)
        (Multiplicative.ofAdd (((a : ℝ≥0) : ℝ) * (Multiplicative.toAdd ξ - ω))) := by
    change (⇑(Lp.compMeasurePreserving (⇑e.symm) (hmp.symm e) f) : _ → ℂ) (warp (e ξ)) = _
    dsimp only [Function.comp_apply] at hc; rw [hc, hwarp_eq, e.symm_apply_apply]
  have hchar : ((e ξ (Multiplicative.ofAdd x) : Circle) : ℂ) *
      star ((PontryaginDual.realMulEquiv (Multiplicative.ofAdd ω)
        (Multiplicative.ofAdd x) : Circle) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((x * (Multiplicative.toAdd ξ - ω) : ℝ) : ℂ)) := by
    change ((PontryaginDual.realMulEquiv ξ (Multiplicative.ofAdd x) : Circle) : ℂ) * _ = _
    rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← PontryaginDual.inv_apply,
      ← PontryaginDual.mul_apply, ← map_inv PontryaginDual.realMulEquiv,
      ← map_mul PontryaginDual.realMulEquiv, PontryaginDual.realMulEquiv_apply, toAdd_mul,
      toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
    congr 1; push_cast; ring
  change ((((a : ℝ≥0) : ℝ)⁻¹ ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * (z : ℂ) *
      ((e ξ (Multiplicative.ofAdd x) : Circle) : ℂ) *
      star ((PontryaginDual.realMulEquiv (Multiplicative.ofAdd ω)
        (Multiplicative.ofAdd x) : Circle) : ℂ) * (U f : _ → ℂ) (warp (e ξ)) = _
  rw [hrpow, harg, mul_assoc _ ((e ξ (Multiplicative.ofAdd x) : Circle) : ℂ), hchar]

/-- Irreducibility of `schrodingerRep` on $\mathbb{R}^+ \times_\tau \mathbb{R}$. -/
theorem isIrreducible_affinePos_schrodingerRep :
    let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)) := borel _
    have _ : BorelSpace (PontryaginDual (Multiplicative ℝ)) := ⟨rfl⟩
    IsIrreducibleUnitaryRep (schrodingerRep affinePosAction realMulVolume) := by
  intro _ _; exact isIrreducible_schrodingerRep affinePosAction realMulVolume

/-- **Remark 3.5 (nontrivial affine counterexample)**: `affineSchrodingerRep` on
$L^2(\mathbb{R})$ is irreducible, even though $H = \mathbb{R}^+$ (`NNRealˣ`) is not compact. -/
theorem isIrreducible_affineSchrodingerRep : IsIrreducibleUnitaryRep affineSchrodingerRep := by
  let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative ℝ)) := ⟨rfl⟩
  exact (isIrreducibleUnitaryRep_iff_of_linearIsometryEquiv affineSchrodingerRep
    (schrodingerRep affinePosAction realMulVolume)
    lpRealDualEquiv lpRealDualEquiv_affineSchrodingerRep).mpr
    isIrreducible_affinePos_schrodingerRep

/-- **Remark 3.5 witness**: $H = \mathbb{R}^+$ (`NNRealˣ`), $K = \mathrm{Multiplicative}\
\mathbb{R}$, $\tau_a(x) = a \cdot x$ satisfies $\neg\,\mathrm{CompactSpace}\ H$,
$\delta_H(a) = a^{-1}$, and both `schrodingerRep` and `affineSchrodingerRep` are irreducible
unitary representations. -/
theorem witness_affinePos_counterexample_converse_cor32 :
    let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)) := borel _
    have _ : BorelSpace (PontryaginDual (Multiplicative ℝ)) := ⟨rfl⟩
    ¬ CompactSpace NNRealˣ ∧ (∀ a : NNRealˣ, deltaH affinePosAction a = a⁻¹) ∧
      IsIrreducibleUnitaryRep (schrodingerRep affinePosAction realMulVolume) ∧
      IsIrreducibleUnitaryRep affineSchrodingerRep := by
  intro _ _
  exact ⟨not_compactSpace_nnrealUnits, deltaH_affinePosAction,
    isIrreducible_affinePos_schrodingerRep, isIrreducible_affineSchrodingerRep⟩

end AffineCounterexample

end Papers.arxiv_2102_08719
