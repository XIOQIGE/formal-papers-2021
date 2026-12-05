module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Waruszewski, Jeremy E. Kozdon, Lucas
   C. Wilcox, Thomas H. Gibson, Francis X. Giraldo, "Entropy Stable Discontinuous Galerkin
   Methods for Balance Laws in Non-Conservative Form: Applications to the Euler Equations with
   Gravity", arXiv:2110.15920, https://arxiv.org/abs/2110.15920, DOI:
   https://doi.org/10.1016/j.jcp.2022.111507. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_15920.AtmosphericEntropy

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Atmospheric Entropy-Flux Compatibility and Zero Coriolis Production (`arXiv:2110.15920v2`)

Entropy-flux compatibility, vanishing spatial geopotential entropy residual, skew-symmetric
vanishing of Coriolis entropy production, continuous companion entropy conservation, and 3D
intended-domain witnesses (`γ = 7 / 5`) from Section 3.2 of Waruszewski et al.
(`arXiv:2110.15920v2`, `blesdg.tex`, ll. 554–610).

## Main declarations

- `Papers.arxiv_2110_15920`: `isEntropyFluxCompatibleAt_atmos`,
  `spatialEntropyResidual_atmos_eq_zero`, `atmosEntropyVars_dot_atmosSource_eq_zero`,
  `entropyProduction_atmos_eq_zero`, `companion_balance_law_atmos`,
  `integral_entropy_balance_box_atmos`, `sampleAtmosState`, `sampleAtmosGeopotential`,
  `sampleAtmosRotation`, `witness_atmos_state_nonvacuity`,
  `witness_atmos_pde_solution_nonvacuity`, `witness_atmos_entropyVars_sharpness_neg`.

## Source correspondence (`blesdg.tex`, ll. 554–610)

- Eqs. (8), (11)–(13) specialized in Sec. 3.2: `isEntropyFluxCompatibleAt_atmos`,
  `spatialEntropyResidual_atmos_eq_zero`, `atmosEntropyVars_dot_atmosSource_eq_zero`,
  `entropyProduction_atmos_eq_zero`, `companion_balance_law_atmos`,
  `integral_entropy_balance_box_atmos`.

## Formalization notes

Line 607 omits a factor of `2` in the intermediate zero-product `-2 b ε_{ijk} ω_j u_i u_k`, while
the stated identity `Π = βᵀ g = 0` holds unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2110_15920

open MeasureTheory Set Filter Topology
open scoped Matrix

noncomputable section

private lemma differentiableAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hgx : g x ≠ 0) : DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
  simp_rw [div_eq_mul_inv]; exact hf.fun_mul (hg.fun_inv hgx)

private lemma differentiableAt_coord5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Fin 5 → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (k : Fin 5) :
    DifferentiableAt ℝ (fun y ↦ f y k) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k).differentiableAt.comp x hf


/-! ### 6. Entropy-Flux Compatibility, Zero Spatial Residual, Zero Coriolis Production -/

section CompatibilityAndConservation

private lemma differentiableAt_atmosEntropyFlux_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ} (hγ : 1 < γ) {φ : (Fin 3 → ℝ) → ℝ} {f : E → Fin 5 → ℝ}
    {g : E → Fin 3 → ℝ} {z : E} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hq : f z ∈ atmosAdmissibleSet (φ (g z))) (hφ : DifferentiableAt ℝ φ (g z)) (j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ atmosEntropyFlux γ φ j (f y) (g y)) z := by
  have hρ : 0 < f z 0 := (mem_atmosAdmissibleSet_iff.mp hq).1
  have hpress : 0 < atmosPressure γ (φ (g z)) (f z) := atmosPressure_pos hγ hq
  have hp0 := differentiableAt_coord5 hf 0
  have hpmj := differentiableAt_coord5 hf (momIdx j)
  have hu : DifferentiableAt ℝ (fun y ↦ atmosVelocity (f y) j) z :=
    differentiableAt_fun_div hpmj hp0 hρ.ne'
  have hp := differentiableAt_atmosPressure_comp (γ := γ) hf hg hρ hφ
  have hrpow : DifferentiableAt ℝ (fun y ↦ f y 0 ^ γ) z := hp0.rpow_const (Or.inl hρ.ne')
  have harg := differentiableAt_fun_div hp hrpow (Real.rpow_pos_of_pos hρ γ).ne'
  have hlog := harg.log (div_pos hpress (Real.rpow_pos_of_pos hρ γ)).ne'
  have heq : (fun y ↦ atmosEntropyFlux γ φ j (f y) (g y)) =
      fun y ↦ atmosVelocity (f y) j * ((-f y 0 * atmosSpecificEntropy γ (φ (g y)) (f y)) *
        (γ - 1)⁻¹) := funext fun y ↦ by rw [atmosEntropyFlux_def, atmosEntropy_def, div_eq_mul_inv]
  rw [heq]
  exact hu.fun_mul ((hp0.fun_neg.fun_mul hlog).mul_const (γ - 1)⁻¹)

private lemma atmosH_eq_shift_eulerFlux (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3)
    {q : Fin 5 → ℝ} (hρ : q 0 ≠ 0) (x : Fin 3 → ℝ) :
    let U := atmosConsToEulerShift (φ x) q
    let F := CompressibleEuler.eulerFlux γ k U
    atmosH γ φ k q x = ![F.1, F.2.1 0, F.2.1 1, F.2.1 2, F.2.2 + φ x * F.1, φ x] := by
  have h0 : (CompressibleEuler.eulerFlux γ k (atmosConsToEulerShift (φ x) q)).1 = q (momIdx k) := by
    rw [CompressibleEuler.eulerFlux_fst, atmosConsToEulerShift_momentum]
  have hm : ∀ i : Fin 3,
      (CompressibleEuler.eulerFlux γ k (atmosConsToEulerShift (φ x) q)).2.1 i =
        q (momIdx i) * atmosVelocity q k + (if i = k then atmosPressure γ (φ x) q else 0) := by
    intro i
    rw [CompressibleEuler.eulerFlux_momentum, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, atmosConsToEulerShift_momentum, atmosConsToEulerShift_momentum,
      atmosConsToEulerShift_fst, eulerPressureOfCons_atmosConsToEulerShift,
      PiLp.single_apply, atmosVelocity_apply]
    by_cases hik : i = k <;> simp [hik] <;> ring
  have h4 : (CompressibleEuler.eulerFlux γ k (atmosConsToEulerShift (φ x) q)).2.2 +
      φ x * (CompressibleEuler.eulerFlux γ k (atmosConsToEulerShift (φ x) q)).1 =
      atmosVelocity q k * (q 4 + atmosPressure γ (φ x) q) := by
    rw [CompressibleEuler.eulerFlux_energy, CompressibleEuler.eulerFlux_fst,
      atmosConsToEulerShift_energy, atmosConsToEulerShift_momentum, atmosConsToEulerShift_fst,
      eulerPressureOfCons_atmosConsToEulerShift, atmosVelocity_apply]
    field_simp [hρ]; ring
  refine fin6_ext h0.symm (fun i ↦ ?_) h4.symm rfl
  rw [atmosH_momIdx, ← hm i]; fin_cases i <;> rfl

/-- For `1 < γ` and
`q ∈ atmosAdmissibleSet (φ x)`, `∂ζ_j/∂q_α = βᵀ A_j ∂h_j/∂q_α`. -/
theorem isEntropyFluxCompatibleAt_atmos {γ : ℝ} (hγ : 1 < γ) (φ : (Fin 3 → ℝ) → ℝ)
    {q : Fin 5 → ℝ} {x : Fin 3 → ℝ} (hq : q ∈ atmosAdmissibleSet (φ x)) :
    IsEntropyFluxCompatibleAt (atmosEntropyVars γ φ) atmosA (atmosH γ φ)
      (atmosEntropyFlux γ φ) q x := by
  have hρ : 0 < q 0 := (mem_atmosAdmissibleSet_iff.mp hq).1
  intro j
  have hζ_diff : DifferentiableAt ℝ (fun q' ↦ atmosEntropyFlux γ φ j q' x) q :=
    differentiableAt_atmosEntropyFlux_comp (φ := fun _ ↦ φ x) hγ differentiableAt_id
      (differentiableAt_const x) hq (differentiableAt_const (φ x)) j
  have hh_diff : DifferentiableAt ℝ (fun q' ↦ atmosH γ φ j q' x) q :=
    differentiableAt_atmosH_comp (φ := fun _ ↦ φ x) differentiableAt_id
      (differentiableAt_const x) hρ (differentiableAt_const (φ x)) j
  refine ⟨hζ_diff, hh_diff, fun α ↦ ?_⟩
  have hU := (mem_eulerAdmissibleSet_atmosConsToEulerShift (φ x) q).mpr hq
  rcases CompressibleEuler.hasFDerivAt_tadmorEntropyFlux (d := 3) (γ := γ) (ρRef := 1)
    (pRef := 1) hγ zero_lt_one zero_lt_one j hU with ⟨DF, hDF, hFlux⟩
  have hDF_comp := hDF.comp q (atmosConsToEulerShiftCLM (φ x)).hasFDerivAt
  have hFlux_comp := hFlux.comp q (atmosConsToEulerShiftCLM (φ x)).hasFDerivAt
  have hev_ζ : (fun q' ↦ CompressibleEuler.tadmorEntropyFlux γ 1 1 j
      (atmosConsToEulerShiftCLM (φ x) q')) =ᶠ[𝓝 q] (fun q' ↦ atmosEntropyFlux γ φ j q' x) := by
    filter_upwards [(isOpen_atmosAdmissibleSet (φ x)).mem_nhds hq] with q' hq'
    rw [atmosEntropyFlux_def, atmosEntropy_eq_tadmorEntropy hγ φ hq',
      CompressibleEuler.tadmorEntropyFlux_def, atmosConsToEulerShiftCLM_apply,
      CompressibleEuler.velocityOfCons_apply, atmosConsToEulerShift_momentum,
      atmosConsToEulerShift_fst, atmosVelocity_apply]
    ring
  have hζ_fd := (hFlux_comp.congr_of_eventuallyEq hev_ζ.symm).fderiv
  let fstE := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)
  let sndE := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)
  let momE := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
  let eneE := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
  let L_H : (ℝ × EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] (Fin 6 → ℝ) :=
    ContinuousLinearMap.pi ![
      fstE,
      (innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))).comp (momE.comp sndE),
      (innerSL ℝ (EuclideanSpace.single 1 (1 : ℝ))).comp (momE.comp sndE),
      (innerSL ℝ (EuclideanSpace.single 2 (1 : ℝ))).comp (momE.comp sndE),
      eneE.comp sndE + φ x • fstE,
      0]
  have hH_fd : HasFDerivAt (fun q' ↦ atmosH γ φ j q' x)
      (L_H.comp (DF.comp (atmosConsToEulerShiftCLM (φ x)))) q := by
    have hcomp := (L_H.hasFDerivAt.comp q hDF_comp).add_const (![0, 0, 0, 0, 0, φ x] : Fin 6 → ℝ)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_atmosAdmissibleSet (φ x)).mem_nhds hq] with q' hq'
    rw [atmosH_eq_shift_eulerFlux γ φ j (mem_atmosAdmissibleSet_iff.mp hq').1.ne' x]
    ext idx; fin_cases idx <;>
      simp [L_H, fstE, sndE, momE, eneE, Function.comp_def, EuclideanSpace.inner_single_left,
        smul_eq_mul]
  let F' := DF (atmosConsToEulerShift (φ x) (Pi.single α 1))
  have hDh_eq : fderiv ℝ (fun q' ↦ atmosH γ φ j q' x) q (Pi.single α 1) =
      ![F'.1, F'.2.1 0, F'.2.1 1, F'.2.1 2, F'.2.2 + φ x * F'.1, 0] := by
    rw [hH_fd.fderiv]; ext idx; fin_cases idx <;>
      simp [L_H, fstE, sndE, momE, eneE, F', atmosConsToEulerShiftCLM_apply,
        EuclideanSpace.inner_single_left, smul_eq_mul]
  rw [hζ_fd, hDh_eq]
  simp only [ContinuousLinearMap.comp_apply, CompressibleEuler.consInnerCLM_apply,
    atmosConsToEulerShiftCLM_apply]
  let w : Fin 5 → ℝ := ![F'.1, F'.2.1 0, F'.2.1 1, F'.2.1 2, F'.2.2 + φ x * F'.1]
  have hshift : F' = atmosConsToEulerShift (φ x) w := by
    refine Prod.ext rfl (Prod.ext (by ext i; fin_cases i <;> rfl) ?_)
    simp [w, atmosConsToEulerShift_energy]; ring
  have hAvec : atmosA j q x *ᵥ ![F'.1, F'.2.1 0, F'.2.1 1, F'.2.1 2, F'.2.2 + φ x * F'.1, 0] = w :=
    fin5_ext (by simp [w]) (fun i ↦ by rw [atmosA_mulVec_momIdx]; fin_cases i <;> simp [w])
      (by simp [w])
  change CompressibleEuler.consInner
      (CompressibleEuler.tadmorEntropyVar γ 1 1 (atmosConsToEulerShift (φ x) q)) F' = _
  rw [hAvec, hshift, consInner_tadmorEntropyVar_shift_eq_dotProduct hγ φ hq w]

/-- **Vanishing Spatial Entropy Residual**: when `q ∈ atmosAdmissibleSet (φ x)` and `φ` is
differentiable at `x`, `spatialEntropyResidual` vanishes identically. -/
theorem spatialEntropyResidual_atmos_eq_zero {γ : ℝ} (hγ : 1 < γ) (φ : (Fin 3 → ℝ) → ℝ)
    {q : Fin 5 → ℝ} {x : Fin 3 → ℝ} (hq : q ∈ atmosAdmissibleSet (φ x))
    (hφ : DifferentiableAt ℝ φ x) :
    spatialEntropyResidual (atmosEntropyVars γ φ) atmosA (atmosH γ φ)
      (atmosEntropyFlux γ φ) q x = 0 := by
  have hρ : 0 < q 0 := (mem_atmosAdmissibleSet_iff.mp hq).1
  have hp : 0 < atmosPressure γ (φ x) q := atmosPressure_pos hγ hq
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hρg : 0 < q 0 ^ γ := Real.rpow_pos_of_pos hρ γ
  have hterm : ∀ i : Fin 3,
      fderiv ℝ (fun y ↦ atmosEntropyFlux γ φ i q y) x (Pi.single i 1) -
        atmosEntropyVars γ φ q x ⬝ᵥ
          (atmosA i q x *ᵥ fderiv ℝ (fun y ↦ atmosH γ φ i q y) x (Pi.single i 1)) = 0 := by
    intro i
    have hp_fd : HasFDerivAt (fun y ↦ atmosPressure γ (φ y) q)
        ((-(γ - 1) * q 0) • fderiv ℝ φ x) x := by
      have heq : (fun y ↦ atmosPressure γ (φ y) q) = fun y ↦
          (γ - 1) * (q 4 - 2⁻¹ * (∑ j : Fin 3, q (momIdx j) ^ 2) / q 0) +
            (-(γ - 1) * q 0) * φ y := funext fun y ↦ by rw [atmosPressure_def]; ring
      rw [heq]
      exact ((hasFDerivAt_const _ x).fun_add
        (hφ.hasFDerivAt.const_mul (-(γ - 1) * q 0))).congr_fderiv (zero_add _)
    have hζ_fd : HasFDerivAt (fun y ↦ atmosEntropyFlux γ φ i q y)
        ((q 0 ^ 2 / atmosPressure γ (φ x) q * atmosVelocity q i) • fderiv ℝ φ x) x := by
      have harg : HasFDerivAt (fun y ↦ atmosPressure γ (φ y) q / q 0 ^ γ)
          ((-(γ - 1) * q 0 / q 0 ^ γ) • fderiv ℝ φ x) x :=
        (hp_fd.mul_const (q 0 ^ γ)⁻¹).congr_fderiv (by
          ext v; simp only [smul_apply, smul_eq_mul]; ring)
      have hscaled := ((harg.log (div_pos hp hρg).ne').const_mul (-q 0 / (γ - 1))).const_mul
        (atmosVelocity q i)
      refine (hscaled.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
      · rw [atmosEntropyFlux_def, atmosEntropy_def, atmosSpecificEntropy_def]; ring
      · ext v; simp only [smul_apply, smul_eq_mul]; field_simp [hp.ne', hγ1.ne', hρg.ne']
    let L : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun k ↦
      if i = k then (-(γ - 1) * q 0) • fderiv ℝ φ x else 0
    have hh_k : ∀ k : Fin 3, HasFDerivAt (fun y ↦ atmosH γ φ i q y (momIdx k).castSucc) (L k) x :=
      fun k ↦ by
      by_cases hik : i = k
      · subst hik
        have heq : (fun y ↦ atmosH γ φ i q y (momIdx i).castSucc) =
            fun y ↦ q (momIdx i) * atmosVelocity q i + atmosPressure γ (φ y) q :=
          funext fun y ↦ by simp
        rw [heq]
        simpa [L] using ((hasFDerivAt_const (q (momIdx i) * atmosVelocity q i) x).fun_add
          hp_fd).congr_fderiv (zero_add _)
      · have heq : (fun y ↦ atmosH γ φ i q y (momIdx k).castSucc) =
            fun _ ↦ q (momIdx k) * atmosVelocity q i := funext fun y ↦ by simp [Ne.symm hik]
        rw [heq]; simpa [L, hik] using hasFDerivAt_const _ x
    have hh_fd : HasFDerivAt (fun y ↦ atmosH γ φ i q y) (ContinuousLinearMap.pi ![0, L 0, L 1,
        L 2, (atmosVelocity q i * (-(γ - 1) * q 0)) • fderiv ℝ φ x, fderiv ℝ φ x]) x := by
      rw [hasFDerivAt_pi]; intro idx; fin_cases idx
      · exact hasFDerivAt_const _ x
      · exact hh_k 0
      · exact hh_k 1
      · exact hh_k 2
      · have h4 := ((hasFDerivAt_const (q 4) x).fun_add hp_fd).congr_fderiv (zero_add _)
        simpa [atmosH_four, smul_smul] using h4.const_mul (atmosVelocity q i)
      · exact hφ.hasFDerivAt
    have hL_eval : ∀ k : Fin 3,
        (fderiv ℝ (fun y ↦ atmosH γ φ i q y) x (Pi.single i 1)) (momIdx k).castSucc =
          L k (Pi.single i 1) := fun k ↦ by rw [hh_fd.fderiv]; fin_cases k <;> rfl
    rw [hζ_fd.fderiv, dotProduct_fin5]
    simp only [atmosA_mulVec_zero, atmosA_mulVec_momIdx, atmosA_mulVec_four,
      atmosEntropyVars_momIdx, atmosEntropyVars_four, atmosInvTemp_def, hL_eval]
    rw [show (fderiv ℝ (fun y ↦ atmosH γ φ i q y) x (Pi.single i 1)) 0 = 0 from by
        rw [hh_fd.fderiv]; rfl,
      show (fderiv ℝ (fun y ↦ atmosH γ φ i q y) x (Pi.single i 1)) 4 =
          (atmosVelocity q i * (-(γ - 1) * q 0)) * fderiv ℝ φ x (Pi.single i 1) from by
        rw [hh_fd.fderiv]; rfl,
      show (fderiv ℝ (fun y ↦ atmosH γ φ i q y) x (Pi.single i 1)) 5 =
          fderiv ℝ φ x (Pi.single i 1) from by rw [hh_fd.fderiv]; rfl,
      show (∑ k : Fin 3, 2 * (q 0 / (2 * atmosPressure γ (φ x) q)) * atmosVelocity q k *
          (L k (Pi.single i 1) + if k = i then q 0 * fderiv ℝ φ x (Pi.single i 1) else 0)) =
          2 * (q 0 / (2 * atmosPressure γ (φ x) q)) * atmosVelocity q i *
            (-(γ - 1) * q 0 + q 0) * fderiv ℝ φ x (Pi.single i 1) from by
        rw [Fin.sum_univ_three]; fin_cases i <;> simp [L] <;> ring]
    rw [smul_apply, smul_eq_mul, mul_zero, zero_add]; field_simp [hp.ne']; ring
  rw [spatialEntropyResidual_def]
  exact Finset.sum_eq_zero fun i _ ↦ hterm i

/-- **Zero Coriolis Entropy Production**: `βᵀ g = 0` unconditionally via skew-symmetry of
`Matrix.leviCivita3` (even for arbitrary spatially varying rotation `ω`). -/
@[simp, grind =]
theorem atmosEntropyVars_dot_atmosSource_eq_zero (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    (ω : (Fin 3 → ℝ) → Fin 3 → ℝ) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) :
    atmosEntropyVars γ φ q x ⬝ᵥ atmosSource ω q x = 0 := by
  rw [dotProduct_fin5]
  simp only [atmosSource_zero, atmosSource_momIdx, atmosSource_four, atmosEntropyVars_momIdx,
    mul_zero, zero_add, add_zero]
  have hsum : (∑ i : Fin 3, 2 * atmosInvTemp γ (φ x) q * atmosVelocity q i *
        atmosCoriolis (ω x) (atmosVelocity q) i) =
      2 * atmosInvTemp γ (φ x) q * (atmosVelocity q ⬝ᵥ atmosCoriolis (ω x) (atmosVelocity q)) := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, dotProduct_atmosCoriolis, mul_zero]

/-- Vanishing total entropy production `Π(q, x) = 0` on `atmosAdmissibleSet (φ x)` when `1 < γ`
and `φ` is differentiable at `x`. -/
theorem entropyProduction_atmos_eq_zero {γ : ℝ} (hγ : 1 < γ) (φ : (Fin 3 → ℝ) → ℝ)
    (ω : (Fin 3 → ℝ) → Fin 3 → ℝ) {q : Fin 5 → ℝ} {x : Fin 3 → ℝ}
    (hq : q ∈ atmosAdmissibleSet (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    entropyProduction (atmosEntropyVars γ φ) atmosA (atmosH γ φ) (atmosSource ω)
      (atmosEntropyFlux γ φ) q x = 0 := by
  rw [entropyProduction_eq_dotProduct_of_residual_zero
    (spatialEntropyResidual_atmos_eq_zero hγ φ hq hφ),
    atmosEntropyVars_dot_atmosSource_eq_zero]

/-- **Classical Entropy Conservation for Atmospheric Euler**: every classical solution of
`IsAtmosEulerAt γ φ ω` in `atmosAdmissibleSet (φ x)` satisfies exact local entropy conservation
`∂_t η(q(x, t), x) + ∑ j, ∂_{x_j} ζ_j(q(x, t), x) = 0`. -/
theorem companion_balance_law_atmos {γ : ℝ} (hγ : 1 < γ) {φ : (Fin 3 → ℝ) → ℝ}
    {ω : (Fin 3 → ℝ) → Fin 3 → ℝ} {q : (Fin 3 → ℝ) → ℝ → Fin 5 → ℝ} {x : Fin 3 → ℝ}
    {t : ℝ} {qt : Fin 5 → ℝ} (hsol : IsAtmosEulerAt γ φ ω q x t qt)
    (hadm : q x t ∈ atmosAdmissibleSet (φ x)) :
    HasDerivAt (fun τ ↦ atmosEntropy γ φ (q x τ) x)
      (-∑ j : Fin 3, fderiv ℝ (fun y ↦ atmosEntropyFlux γ φ j (q y t) y) x (Pi.single j 1)) t := by
  have hφ := hsol.2.2.2.1
  have hlaw := companion_balance_law_of_residual_zero hsol.isBalanceLawAt
    (isEntropyVarsAt_atmos hγ φ hadm) hsol.2.2.1.hasFDerivAt
    (fun i ↦ differentiableAt_atmosH_comp (f := Prod.fst) (g := Prod.snd) differentiableAt_fst
      differentiableAt_snd hsol.1 hφ i)
    (fun i ↦ differentiableAt_atmosEntropyFlux_comp (f := Prod.fst) (g := Prod.snd) hγ
      differentiableAt_fst differentiableAt_snd hadm hφ i)
    (isEntropyFluxCompatibleAt_atmos hγ φ hadm)
    (spatialEntropyResidual_atmos_eq_zero hγ φ hadm hφ)
  rwa [atmosEntropyVars_dot_atmosSource_eq_zero, zero_sub] at hlaw

/-- **Box Integral Entropy Conservation for Atmospheric Euler**: on any box `Set.Icc a b` in `ℝ³`,
a classical solution of `IsAtmosEulerAt γ φ ω` in `atmosAdmissibleSet (φ x)` off a countable
interior set `s` satisfies zero net entropy production. -/
theorem integral_entropy_balance_box_atmos {γ : ℝ} (hγ : 1 < γ) {φ : (Fin 3 → ℝ) → ℝ}
    {ω : (Fin 3 → ℝ) → Fin 3 → ℝ} {q : (Fin 3 → ℝ) → ℝ → Fin 5 → ℝ} {a b : Fin 3 → ℝ}
    (hle : a ≤ b) (t : ℝ) {s : Set (Fin 3 → ℝ)} (hs : s.Countable)
    (hsol : ∀ x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s,
      ∃ qt : Fin 5 → ℝ, IsAtmosEulerAt γ φ ω q x t qt ∧ q x t ∈ atmosAdmissibleSet (φ x))
    (Hζ_cont : ∀ j : Fin 3, ContinuousOn (fun y ↦ atmosEntropyFlux γ φ j (q y t) y) (Set.Icc a b))
    (Hi_ηt : IntegrableOn (fun x ↦ deriv (fun τ ↦ atmosEntropy γ φ (q x τ) x) t) (Set.Icc a b))
    (Hi_div : IntegrableOn
      (fun x ↦ ∑ j : Fin 3, fderiv ℝ (fun y ↦ atmosEntropyFlux γ φ j (q y t) y) x (Pi.single j 1))
      (Set.Icc a b)) :
    (∫ x in Set.Icc a b, deriv (fun τ ↦ atmosEntropy γ φ (q x τ) x) t) +
        boxBoundaryEntropyFlux (atmosEntropyFlux γ φ) q a b t = 0 := by
  have hbox := integral_entropy_balance_box (n := 2) (nc := 5) (nd := 6) (A := atmosA)
    (h := atmosH γ φ) (g := atmosSource ω) (η := atmosEntropy γ φ)
    (β := atmosEntropyVars γ φ) (ζ := atmosEntropyFlux γ φ) (q := q) hle t hs
    (fun x hx ↦ let ⟨qt, hsx, _⟩ := hsol x hx; ⟨qt, hsx.isBalanceLawAt⟩)
    (fun x hx ↦ let ⟨_, _, hadmx⟩ := hsol x hx; isEntropyVarsAt_atmos hγ φ hadmx)
    (fun x hx ↦ let ⟨_, hsx, _⟩ := hsol x hx; hsx.2.2.1)
    (fun x hx i ↦ let ⟨_, hsx, _⟩ := hsol x hx
      differentiableAt_atmosH_comp (f := Prod.fst) (g := Prod.snd) differentiableAt_fst
        differentiableAt_snd hsx.1 hsx.2.2.2.1 i)
    (fun x hx i ↦ let ⟨_, hsx, hadmx⟩ := hsol x hx
      differentiableAt_atmosEntropyFlux_comp (f := Prod.fst) (g := Prod.snd) hγ
        differentiableAt_fst differentiableAt_snd hadmx hsx.2.2.2.1 i)
    (fun x hx ↦ let ⟨_, _, hadmx⟩ := hsol x hx
      isEntropyFluxCompatibleAt_atmos hγ φ hadmx)
    Hζ_cont Hi_ηt Hi_div
  have h1 : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
      x ∈ Set.pi Set.univ fun i : Fin 3 ↦ Set.Ioo (a i) (b i) := by
    have h_ae : (Set.pi Set.univ fun i : Fin 3 ↦ Set.Ioo (a i) (b i)) =ᵐ[volume] Set.Icc a b :=
      Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin 3 ↦ (volume : Measure ℝ))
    rw [Measure.restrict_congr_set h_ae.symm]
    exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  have hzero : ∫ x in Set.Icc a b, entropyProduction (atmosEntropyVars γ φ) atmosA (atmosH γ φ)
      (atmosSource ω) (atmosEntropyFlux γ φ) (q x t) x = 0 := by
    have hae : (fun x ↦ entropyProduction (atmosEntropyVars γ φ) atmosA (atmosH γ φ)
        (atmosSource ω) (atmosEntropyFlux γ φ) (q x t) x) =ᵐ[volume.restrict (Set.Icc a b)]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [h1, ae_restrict_of_ae (hs.ae_notMem volume)] with x hx1 hx2
      obtain ⟨_, hsx, hadmx⟩ := hsol x ⟨hx1, hx2⟩
      exact entropyProduction_atmos_eq_zero hγ φ ω hadmx hsx.2.2.2.1
    rw [integral_congr_ae hae, integral_zero]
  rwa [hzero] at hbox

end CompatibilityAndConservation

/-! ### 7. Joint Non-Vacuity (`γ = 7 / 5`, `ω ≠ 0`, `∇φ ≠ 0`, `u ≠ 0`) and Sharpness Witnesses -/

section Witnesses

/-- Concrete 3D atmospheric flow state (`ρ = 1`, `m = (1, 2, 3)`, `E = 20`). -/
def sampleAtmosState : Fin 5 → ℝ := ![1, 1, 2, 3, 20]
theorem sampleAtmosState_def : sampleAtmosState = ![1, 1, 2, 3, 20] := rfl

/-- Linear vertical geopotential field `φ(x) = 9.81 x₃`. -/
def sampleAtmosGeopotential (x : Fin 3 → ℝ) : ℝ := (981 / 100 : ℝ) * x 2
theorem sampleAtmosGeopotential_def (x : Fin 3 → ℝ) :
    sampleAtmosGeopotential x = (981 / 100 : ℝ) * x 2 := rfl

/-- Planetary rotation vector `ω(x) = (0, 0, 1)`. -/
def sampleAtmosRotation (_ : Fin 3 → ℝ) : Fin 3 → ℝ := ![0, 0, 1]
theorem sampleAtmosRotation_def (x : Fin 3 → ℝ) : sampleAtmosRotation x = ![0, 0, 1] := rfl

private lemma differentiable_sampleAtmosGeopotential :
    Differentiable ℝ sampleAtmosGeopotential :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).differentiable).const_mul _

/-- Joint non-vacuity witness at `γ = 7 / 5` on a non-degenerate rotating gravitating 3D state
(`ω ≠ 0`, `∇φ ≠ 0`, `u ≠ 0`, `Coriolis ≠ 0`, positive pressure & density). -/
theorem witness_atmos_state_nonvacuity :
    let γ : ℝ := 7 / 5
    let φ := sampleAtmosGeopotential
    let ω := sampleAtmosRotation
    let x : Fin 3 → ℝ := ![0, 0, 1]
    let q₁ : Fin 5 → ℝ := sampleAtmosState
    let q₂ : Fin 5 → ℝ := ![1, 1, 2, 3, 25]
    1 < γ ∧ ω x ≠ 0 ∧ fderiv ℝ φ x ≠ 0 ∧ atmosVelocity q₁ ≠ 0 ∧
      atmosCoriolis (ω x) (atmosVelocity q₁) ≠ 0 ∧ q₁ ∈ atmosAdmissibleSet (φ x) ∧
      0 < atmosPressure γ (φ x) q₁ ∧
      atmosEntropy γ φ ((1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂) x <
        (1 / 2 : ℝ) * atmosEntropy γ φ q₁ x + (1 / 2 : ℝ) * atmosEntropy γ φ q₂ x ∧
      IsEntropyVarsAt (atmosEntropy γ φ) (atmosEntropyVars γ φ) q₁ x ∧
      IsEntropyFluxCompatibleAt (atmosEntropyVars γ φ) atmosA (atmosH γ φ)
        (atmosEntropyFlux γ φ) q₁ x ∧
      spatialEntropyResidual (atmosEntropyVars γ φ) atmosA (atmosH γ φ)
        (atmosEntropyFlux γ φ) q₁ x = 0 ∧
      entropyProduction (atmosEntropyVars γ φ) atmosA (atmosH γ φ) (atmosSource ω)
        (atmosEntropyFlux γ φ) q₁ x = 0 ∧
      atmosConsOfEntropyVars γ (φ x) (atmosEntropyVars γ (fun _ ↦ φ x) q₁ x) = q₁ := by
  intro γ φ ω x q₁ q₂
  have hγ : 1 < γ := by norm_num [γ]
  have hφ_diff : DifferentiableAt ℝ φ x := differentiable_sampleAtmosGeopotential x
  have hgradφ : fderiv ℝ φ x ≠ 0 := fun hzero ↦ by
    have hval := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single 2 1)) hzero
    have hφ_eq : φ = fun y : Fin 3 → ℝ ↦
        (981 / 100 : ℝ) * ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2 y := rfl
    rw [hφ_eq,
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt).const_mul
        (981 / 100 : ℝ)).fderiv] at hval
    norm_num at hval
  have hω : ω x ≠ 0 := fun hz ↦ by
    have h2 := congrFun hz 2; norm_num [ω, sampleAtmosRotation_def] at h2
  have hu : atmosVelocity q₁ ≠ 0 := fun hz ↦ by
    have h0 := congrFun hz 0; norm_num [atmosVelocity_apply, q₁, sampleAtmosState_def] at h0
  have hcor : atmosCoriolis (ω x) (atmosVelocity q₁) ≠ 0 := fun hz ↦ by
    have h0 := congrFun hz 0
    simp [atmosCoriolis_apply, Fin.sum_univ_three, ω, sampleAtmosRotation_def,
      atmosVelocity_apply, q₁, sampleAtmosState_def] at h0
  have hq₁ : q₁ ∈ atmosAdmissibleSet (φ x) := by
    rw [mem_atmosAdmissibleSet_iff, Fin.sum_univ_three]
    norm_num [q₁, sampleAtmosState_def, φ, sampleAtmosGeopotential_def, x]
  have hq₂ : q₂ ∈ atmosAdmissibleSet (φ x) := by
    rw [mem_atmosAdmissibleSet_iff, Fin.sum_univ_three]
    norm_num [q₂, φ, sampleAtmosGeopotential_def, x]
  have hne : q₁ ≠ q₂ := fun heq ↦ by
    have h4 := congrFun heq 4; norm_num [q₁, q₂, sampleAtmosState_def] at h4
  have hconv := (strictConvexOn_atmosEntropy hγ φ x).2 hq₁ hq₂ hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨hγ, hω, hgradφ, hu, hcor, hq₁, atmosPressure_pos hγ hq₁,
    by simpa [smul_eq_mul] using hconv, isEntropyVarsAt_atmos hγ φ hq₁,
    isEntropyFluxCompatibleAt_atmos hγ φ hq₁,
    spatialEntropyResidual_atmos_eq_zero hγ φ hq₁ hφ_diff,
    entropyProduction_atmos_eq_zero hγ φ ω hq₁ hφ_diff,
    atmosConsOfEntropyVars_atmosEntropyVars hγ hq₁ x⟩

/-- Non-vacuity witness for `IsAtmosEulerAt` and `companion_balance_law_atmos` at `γ = 7 / 5` on
a steady rotating geostrophic–hydrostatic solution (`ω ≠ 0`, `∇φ ≠ 0`, `u ≠ 0`, `∇p ≠ 0`). -/
theorem witness_atmos_pde_solution_nonvacuity :
    let γ : ℝ := 7 / 5
    let φ := sampleAtmosGeopotential
    let ω := sampleAtmosRotation
    let x : Fin 3 → ℝ := ![0, 0, 1]
    let qSol : (Fin 3 → ℝ) → ℝ → Fin 5 → ℝ := fun y _ ↦
      ![1, 1, 0, 0, (5 / 2 : ℝ) * (100 - 2 * y 1 - (981 / 100 : ℝ) * y 2) +
        (981 / 100 : ℝ) * y 2 + 1 / 2]
    IsAtmosEulerAt γ φ ω qSol x 0 0 ∧
      IsBalanceLawAt atmosA (atmosH γ φ) (atmosSource ω) qSol x 0 0 ∧
      qSol x 0 ∈ atmosAdmissibleSet (φ x) ∧
      HasDerivAt (fun τ ↦ atmosEntropy γ φ (qSol x τ) x)
        (-∑ j : Fin 3, fderiv ℝ (fun y ↦ atmosEntropyFlux γ φ j (qSol y 0) y) x (Pi.single j 1))
        0 := by
  intro γ φ ω x qSol
  have hγ : 1 < γ := by norm_num [γ]
  let π₁ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let π₂ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hE_fd : HasFDerivAt (fun y : Fin 3 → ℝ ↦ qSol y 0 4)
      ((-5 : ℝ) • π₁ + (-(981 / 100 : ℝ) * (3 / 2 : ℝ)) • π₂) x := by
    rw [show (fun y : Fin 3 → ℝ ↦ qSol y 0 4) = fun y ↦
        (250 + 1 / 2 : ℝ) + (-5 : ℝ) * π₁ y + (-(981 / 100 : ℝ) * (3 / 2 : ℝ)) * π₂ y from
      funext fun y ↦ by simp [qSol, π₁, π₂]; ring]
    exact (((hasFDerivAt_const _ x).fun_add (π₁.hasFDerivAt.const_mul (-5 : ℝ))).fun_add
      (π₂.hasFDerivAt.const_mul (-(981 / 100 : ℝ) * (3 / 2 : ℝ)))).congr_fderiv (by ext v; simp)
  have hqx_fd : HasFDerivAt (fun y ↦ qSol y 0)
      (ContinuousLinearMap.pi ![0, 0, 0, 0,
        (-5 : ℝ) • π₁ + (-(981 / 100 : ℝ) * (3 / 2 : ℝ)) • π₂]) x := by
    rw [hasFDerivAt_pi]; intro k; fin_cases k
    · exact hasFDerivAt_const _ x
    · exact hasFDerivAt_const _ x
    · exact hasFDerivAt_const _ x
    · exact hasFDerivAt_const _ x
    · exact hE_fd
  have hp_eq : ∀ y, atmosPressure γ (φ y) (qSol y 0) =
      100 - 2 * π₁ y - (981 / 100 : ℝ) * π₂ y := fun y ↦ by
    rw [atmosPressure_def, Fin.sum_univ_three]
    simp [qSol, γ, φ, sampleAtmosGeopotential_def, π₁, π₂]; ring
  have hp_fd : HasFDerivAt (fun y ↦ atmosPressure γ (φ y) (qSol y 0))
      ((-2 : ℝ) • π₁ - (981 / 100 : ℝ) • π₂) x := by
    simp_rw [hp_eq]
    exact (((hasFDerivAt_const (100 : ℝ) x).fun_sub (π₁.hasFDerivAt.const_mul 2)).fun_sub
      (π₂.hasFDerivAt.const_mul (981 / 100 : ℝ))).congr_fderiv (by ext v; simp)
  have hφ_fd : HasFDerivAt φ ((981 / 100 : ℝ) • π₂) x :=
    π₂.hasFDerivAt.const_mul (981 / 100 : ℝ)
  have hene_fun : ∀ k : Fin 3, (fun y ↦ atmosVelocity (qSol y 0) k *
        (atmosTotalEnergy (qSol y 0) + atmosPressure γ (φ y) (qSol y 0))) =
      fun y ↦ if k = 0 then (7 / 2 : ℝ) * (100 - 2 * π₁ y - (981 / 100 : ℝ) * π₂ y) +
        (981 / 100 : ℝ) * π₂ y + 1 / 2 else 0 := fun k ↦ by
    funext y; fin_cases k
    · simp only [atmosVelocity_apply, atmosTotalEnergy_def, hp_eq]; simp [qSol, π₁, π₂]; ring
    · simp [atmosVelocity_apply, qSol]
    · simp [atmosVelocity_apply, qSol]
  have hene_fd0 : HasFDerivAt (fun y ↦ atmosVelocity (qSol y 0) 0 *
        (atmosTotalEnergy (qSol y 0) + atmosPressure γ (φ y) (qSol y 0)))
      ((-(7 : ℝ)) • π₁ + (-(981 / 100 : ℝ) * (5 / 2 : ℝ)) • π₂) x := by
    rw [hene_fun 0, show (fun y ↦ if (0 : Fin 3) = 0 then (7 / 2 : ℝ) *
          (100 - 2 * π₁ y - (981 / 100 : ℝ) * π₂ y) + (981 / 100 : ℝ) * π₂ y + 1 / 2 else 0) =
        fun y ↦ (350 + 1 / 2 : ℝ) + (-7 : ℝ) * π₁ y + (-(981 / 100 : ℝ) * (5 / 2 : ℝ)) * π₂ y
      from funext fun y ↦ by simp; ring]
    exact (((hasFDerivAt_const _ x).fun_add (π₁.hasFDerivAt.const_mul (-7 : ℝ))).fun_add
      (π₂.hasFDerivAt.const_mul (-(981 / 100 : ℝ) * (5 / 2 : ℝ)))).congr_fderiv
      (by ext v; simp)
  have hsol : IsAtmosEulerAt γ φ ω qSol x 0 0 := by
    rw [isAtmosEulerAt_iff]
    refine ⟨by norm_num [qSol], hasDerivAt_const 0 (qSol x 0), hqx_fd.differentiableAt,
      differentiable_sampleAtmosGeopotential x, ?_, fun i ↦ ?_, ?_⟩
    · have h0 : ∀ k : Fin 3, (fun y ↦ atmosMomentum (qSol y 0) k) =
          fun _ ↦ atmosMomentum (qSol x 0) k := fun k ↦ funext fun y ↦ by
        fin_cases k <;> simp [atmosMomentum_apply, qSol]
      simp_rw [h0]; simp
    · have hm : ∀ k : Fin 3, (fun y ↦ atmosMomentum (qSol y 0) i * atmosVelocity (qSol y 0) k) =
          fun _ ↦ atmosMomentum (qSol x 0) i * atmosVelocity (qSol x 0) k := fun k ↦ funext fun y ↦
        by fin_cases i <;> fin_cases k <;> simp [atmosMomentum_apply, atmosVelocity_apply, qSol]
      simp_rw [hm]; rw [hp_fd.fderiv, hφ_fd.fderiv]
      fin_cases i <;> simp [π₁, π₂, atmosCoriolis_apply, Fin.sum_univ_three, ω,
        sampleAtmosRotation_def, atmosVelocity_apply, qSol]
    · rw [Fin.sum_univ_three, hene_fd0.fderiv,
        show (fun y ↦ atmosVelocity (qSol y 0) 1 *
          (atmosTotalEnergy (qSol y 0) + atmosPressure γ (φ y) (qSol y 0))) = fun _ ↦ 0 from by
          simpa using hene_fun 1,
        show (fun y ↦ atmosVelocity (qSol y 0) 2 *
          (atmosTotalEnergy (qSol y 0) + atmosPressure γ (φ y) (qSol y 0))) = fun _ ↦ 0 from by
          simpa using hene_fun 2]
      simp [π₁, π₂]
  have hadm : qSol x 0 ∈ atmosAdmissibleSet (φ x) := by
    rw [mem_atmosAdmissibleSet_iff, Fin.sum_univ_three]
    norm_num [qSol, φ, sampleAtmosGeopotential_def, x]
  exact ⟨hsol, hsol.isBalanceLawAt, hadm, companion_balance_law_atmos hγ hsol hadm⟩

/-- Negative sharpness witness: `β_bad = ![0, 0, 0, 0, 0]` (`0 ≤ β_bad 4`) lies outside the
image of `atmosAdmissibleSet φx` under `atmosEntropyVars (7 / 5) (fun _ ↦ φx) · x`. -/
theorem witness_atmos_entropyVars_sharpness_neg (φx : ℝ) (x : Fin 3 → ℝ) :
    let β_bad : Fin 5 → ℝ := ![0, 0, 0, 0, 0]
    ∀ q ∈ atmosAdmissibleSet φx, atmosEntropyVars (7 / 5) (fun _ ↦ φx) q x ≠ β_bad :=
  notMem_range_atmosEntropyVars_of_nonneg (by norm_num) (fun _ ↦ φx) x (by norm_num)

end Witnesses

end

end Papers.arxiv_2110_15920
