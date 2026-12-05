module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Kanchev, Ognian Kassabov, Velichka
   Milousheva, "Explicit Solving of the System of Natural PDEs of Minimal Lorentz Surfaces in
   $\mathbb R^4_2$", arXiv:2108.00585v1, https://arxiv.org/abs/2108.00585. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2108_00585.SpinorAction

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Preliminaries: Minimal Lorentz Surfaces, Hyperbolic Harmonic Splitting, and Null Curves

## Main declarations

- `partialU`, `partialV`, `partialUU`, `partialUV`, `partialVV`, `hypLaplacian`: partial
  derivatives and hyperbolic Laplacian `Δ^h x = x_{uu} - x_{vv}` on `ℝ × ℝ → E`.
- `uvToIsotrop`, `isotropToUv`, `isotropDiamond`, `isoSplitting`,
  `exists_isoSplitting_on_isotropDiamond`, `exists_isoSplitting_local`: isotropic coordinates
  `t₁ = u + v, t₂ = u - v` and the hyperbolic harmonic splitting theorem.
- `IsLorentzianAt`, `IsIsothermalAt`, `meanCurvatureVec`, `IsMinimalSurfaceOn`,
  `hypLaplacian_eq_two_mul_coeffE_smul_meanCurvatureVec`: Lorentz surfaces in `ℝ⁴₂` and the
  identity `Δ^h x = 2 E H` in isothermal coordinates.
- `IsNullCurveOn`, `IsNonDegenerateNullCurveOn`, `IsNaturalParamOn`, `natParam`,
  `exists_natParam_reparam`, `eq_add_or_neg_add_of_isNaturalParamOn`: null curves, the
  quartic reparametrization law, and natural-parameter existence and uniqueness up to `±s + c`.

## Source correspondence

Formalizes §2 (first part) of Krasimir Kanchev, Ognian Kassabov, and Velichka Milousheva,
*Explicit Solving of the System of Natural PDEs of Minimal Lorentz Surfaces in $\mathbb R^4_2$*,
`arXiv:2108.00585v1` (`main.tex`, lines 181–238):
equations `(2.1)`–`(2.5)`, Lorentz surfaces, mean curvature, null curves, and natural parameters.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ContDiff Topology Interval
open Filter Set

namespace Papers.arxiv_2108_00585

/-! ### 1. Differential Operators and Hyperbolic Laplacian on `ℝ × ℝ` -/

section DifferentialOperators

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- First coordinate partial derivative `∂_u f` on `ℝ × ℝ → E`. -/
noncomputable def partialU (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E := deriv (fun u ↦ f (u, p.2)) p.1
/-- Second coordinate partial derivative `∂_v f` on `ℝ × ℝ → E`. -/
noncomputable def partialV (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E := deriv (fun v ↦ f (p.1, v)) p.2
/-- Second partial derivative `∂_u² f` on `ℝ × ℝ → E`. -/
noncomputable def partialUU (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E := partialU (partialU f) p
/-- Mixed partial derivative `∂_u ∂_v f` on `ℝ × ℝ → E`. -/
noncomputable def partialUV (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E := partialU (partialV f) p
/-- Mixed partial derivative `∂_v ∂_u f` on `ℝ × ℝ → E`. -/
noncomputable def partialVU (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E := partialV (partialU f) p
/-- Second partial derivative `∂_v² f` on `ℝ × ℝ → E`. -/
noncomputable def partialVV (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E := partialV (partialV f) p
/-- Hyperbolic Laplacian `Δ^h f = ∂_u² f - ∂_v² f` on `ℝ × ℝ → E`. -/
noncomputable def hypLaplacian (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E := partialUU f p - partialVV f p

theorem partialU_def (f : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialU f p = deriv (fun u ↦ f (u, p.2)) p.1 := rfl
theorem partialV_def (f : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialV f p = deriv (fun v ↦ f (p.1, v)) p.2 := rfl
theorem partialUU_def (f : ℝ × ℝ → E) (p : ℝ × ℝ) : partialUU f p = partialU (partialU f) p := rfl
theorem partialUV_def (f : ℝ × ℝ → E) (p : ℝ × ℝ) : partialUV f p = partialU (partialV f) p := rfl
theorem partialVU_def (f : ℝ × ℝ → E) (p : ℝ × ℝ) : partialVU f p = partialV (partialU f) p := rfl
theorem partialVV_def (f : ℝ × ℝ → E) (p : ℝ × ℝ) : partialVV f p = partialV (partialV f) p := rfl
theorem hypLaplacian_def (f : ℝ × ℝ → E) (p : ℝ × ℝ) :
    hypLaplacian f p = partialUU f p - partialVV f p := rfl

private lemma prod_nhds_fst {p : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 p) :
    ∀ᶠ u in 𝓝 p.1, (u, p.2) ∈ U :=
  (continuous_id.prodMk continuous_const).continuousAt.eventually_mem hU

private lemma prod_nhds_snd {p : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 p) :
    ∀ᶠ v in 𝓝 p.2, (p.1, v) ∈ U :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually_mem hU

/-- Congruence of `partialU` on an open set. -/
theorem partialU_congr {f g : ℝ × ℝ → E} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hfg : Set.EqOn f g D) {p : ℝ × ℝ} (hp : p ∈ D) : partialU f p = partialU g p :=
  Filter.EventuallyEq.deriv_eq
    (Filter.Eventually.mono (prod_nhds_fst (hD.mem_nhds hp)) fun _ h ↦ hfg h)

/-- Congruence of `partialV` on an open set. -/
theorem partialV_congr {f g : ℝ × ℝ → E} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hfg : Set.EqOn f g D) {p : ℝ × ℝ} (hp : p ∈ D) : partialV f p = partialV g p :=
  Filter.EventuallyEq.deriv_eq
    (Filter.Eventually.mono (prod_nhds_snd (hD.mem_nhds hp)) fun _ h ↦ hfg h)

theorem hypLaplacian_congr {f g : ℝ × ℝ → E} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hfg : Set.EqOn f g D) {p : ℝ × ℝ} (hp : p ∈ D) : hypLaplacian f p = hypLaplacian g p := by
  simp only [hypLaplacian_def, partialUU_def, partialVV_def,
    partialU_congr hD (fun _ hq ↦ partialU_congr hD hfg hq) hp,
    partialV_congr hD (fun _ hq ↦ partialV_congr hD hfg hq) hp]

private lemma hasDerivAt_slice_u {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun u ↦ f (u, p.2)) (fderiv ℝ f p (1, 0)) p.1 := TauCeti.hasDerivAt_slice_left hf
private lemma hasDerivAt_slice_v {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun v ↦ f (p.1, v)) (fderiv ℝ f p (0, 1)) p.2 := TauCeti.hasDerivAt_slice_right hf
theorem partialU_eq_fderiv {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialU f p = fderiv ℝ f p (1, 0) := (hasDerivAt_slice_u hf).deriv
theorem partialV_eq_fderiv {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialV f p = fderiv ℝ f p (0, 1) := (hasDerivAt_slice_v hf).deriv

theorem contDiffOn_partialU {f : ℝ × ℝ → E} {D : Set (ℝ × ℝ)} {m n : ℕ∞ω}
    (hD : IsOpen D) (hf : ContDiffOn ℝ n f D) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (partialU f) D := by
  have happ : ContDiffOn ℝ m (fun q ↦ fderivWithin ℝ f D q ((1 : ℝ), (0 : ℝ))) D :=
    (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      (hf.fderivWithin hD.uniqueDiffOn hmn)
  refine happ.congr fun q hq ↦ ?_
  have hd := ((hf.of_le (le_trans le_add_self hmn)).contDiffAt
    (hD.mem_nhds hq)).differentiableAt one_ne_zero
  rw [partialU_eq_fderiv hd, fderivWithin_of_isOpen hD hq]

theorem contDiffOn_partialV {f : ℝ × ℝ → E} {D : Set (ℝ × ℝ)} {m n : ℕ∞ω}
    (hD : IsOpen D) (hf : ContDiffOn ℝ n f D) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (partialV f) D := by
  have happ : ContDiffOn ℝ m (fun q ↦ fderivWithin ℝ f D q ((0 : ℝ), (1 : ℝ))) D :=
    (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
      (hf.fderivWithin hD.uniqueDiffOn hmn)
  refine happ.congr fun q hq ↦ ?_
  have hd := ((hf.of_le (le_trans le_add_self hmn)).contDiffAt
    (hD.mem_nhds hq)).differentiableAt one_ne_zero
  rw [partialV_eq_fderiv hd, fderivWithin_of_isOpen hD hq]

private lemma eventually_diffAt_nhds {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q := by
  obtain ⟨U, hU, hfU⟩ := hf.contDiffOn le_rfl (by simp)
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hpV⟩
  filter_upwards [hVo.mem_nhds hpV] with _ hq
  exact ((hfU.mono hVU).contDiffAt (hVo.mem_nhds hq)).differentiableAt two_ne_zero

theorem partialUU_eq_fderiv {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    partialUU f p = fderiv ℝ (fderiv ℝ f) p (1, 0) (1, 0) := by
  rw [partialUU_def, partialU_def, Filter.EventuallyEq.deriv_eq
    (Filter.Eventually.mono (prod_nhds_fst (eventually_diffAt_nhds hf))
      fun _ h ↦ partialU_eq_fderiv h)]
  exact (TauCeti.hasDerivAt_fderiv_apply_fst
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero) (1, 0)).deriv

theorem partialUV_eq_fderiv {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    partialUV f p = fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1) := by
  rw [partialUV_def, partialU_def, Filter.EventuallyEq.deriv_eq
    (Filter.Eventually.mono (prod_nhds_fst (eventually_diffAt_nhds hf))
      fun _ h ↦ partialV_eq_fderiv h)]
  exact (TauCeti.hasDerivAt_fderiv_apply_fst
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero) (0, 1)).deriv

theorem partialVU_eq_fderiv {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    partialVU f p = fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0) := by
  rw [partialVU_def, partialV_def, Filter.EventuallyEq.deriv_eq
    (Filter.Eventually.mono (prod_nhds_snd (eventually_diffAt_nhds hf))
      fun _ h ↦ partialU_eq_fderiv h)]
  exact (TauCeti.hasDerivAt_fderiv_apply_snd
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero) (1, 0)).deriv

theorem partialVV_eq_fderiv {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    partialVV f p = fderiv ℝ (fderiv ℝ f) p (0, 1) (0, 1) := by
  rw [partialVV_def, partialV_def, Filter.EventuallyEq.deriv_eq
    (Filter.Eventually.mono (prod_nhds_snd (eventually_diffAt_nhds hf))
      fun _ h ↦ partialV_eq_fderiv h)]
  exact (TauCeti.hasDerivAt_fderiv_apply_snd
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero) (0, 1)).deriv

/-- Symmetry of mixed partial derivatives `∂_u ∂_v f = ∂_v ∂_u f` on a `C²` open set. -/
theorem partialUV_eq_partialVU_at {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    partialUV f p = partialVU f p := by
  rw [partialUV_eq_fderiv hf, partialVU_eq_fderiv hf]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

theorem partialUV_eq_partialVU {f : ℝ × ℝ → E} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ D) : partialUV f p = partialVU f p :=
  partialUV_eq_partialVU_at (hf.contDiffAt (hD.mem_nhds hp))

theorem partialU_clm (L : E →L[ℝ] G) {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialU (fun q ↦ L (f q)) p = L (partialU f p) :=
  (L.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_slice_u hf)).deriv.trans
    (by simp [partialU_eq_fderiv hf])

theorem partialV_clm (L : E →L[ℝ] G) {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialV (fun q ↦ L (f q)) p = L (partialV f p) :=
  (L.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_slice_v hf)).deriv.trans
    (by simp [partialV_eq_fderiv hf])

theorem hasDerivAt_r42Inner_u {x y : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hx : DifferentiableAt ℝ x p) (hy : DifferentiableAt ℝ y p) :
    HasDerivAt (fun u ↦ r42Inner (x (u, p.2)) (y (u, p.2)))
      (r42Inner (partialU x p) (y p) + r42Inner (x p) (partialU y p)) p.1 := by
  rw [partialU_eq_fderiv hx, partialU_eq_fderiv hy]
  exact hasDerivAt_r42Inner (hasDerivAt_slice_u hx) (hasDerivAt_slice_u hy)

theorem hasDerivAt_r42Inner_v {x y : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hx : DifferentiableAt ℝ x p) (hy : DifferentiableAt ℝ y p) :
    HasDerivAt (fun v ↦ r42Inner (x (p.1, v)) (y (p.1, v)))
      (r42Inner (partialV x p) (y p) + r42Inner (x p) (partialV y p)) p.2 := by
  rw [partialV_eq_fderiv hx, partialV_eq_fderiv hy]
  exact hasDerivAt_r42Inner (hasDerivAt_slice_v hx) (hasDerivAt_slice_v hy)

end DifferentialOperators

/-! ### 2. Hyperbolic Harmonic Splitting `(2.1)` and Isotropic Coordinates `(2.3)` -/

section HyperbolicHarmonic

/-- Linear change of coordinates `(u, v) ↦ (u + v, u - v)` to isotropic coordinates `(2.3)`. -/
noncomputable def uvToIsotrop : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun t := ((2⁻¹ : ℝ) * (t.1 + t.2), (2⁻¹ : ℝ) * (t.1 - t.2))
  map_add' _ _ := by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' _ _ := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring
  left_inv _ := by ext <;> dsimp <;> ring
  right_inv _ := by ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Inverse continuous linear equivalence `(t₁, t₂) ↦ ((t₁ + t₂)/2, (t₁ - t₂)/2)`. -/
noncomputable def isotropToUv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := uvToIsotrop.symm

theorem isotropToUv_def : isotropToUv = uvToIsotrop.symm := rfl
@[simp, grind =] theorem uvToIsotrop_apply (p : ℝ × ℝ) :
    uvToIsotrop p = (p.1 + p.2, p.1 - p.2) := rfl
@[simp, grind =] theorem isotropToUv_apply (t : ℝ × ℝ) :
    isotropToUv t = ((2⁻¹ : ℝ) * (t.1 + t.2), (2⁻¹ : ℝ) * (t.1 - t.2)) := rfl
@[grind =] theorem uvToIsotrop_isotropToUv (t : ℝ × ℝ) :
    uvToIsotrop (isotropToUv t) = t := uvToIsotrop.apply_symm_apply t
@[grind =] theorem isotropToUv_uvToIsotrop (p : ℝ × ℝ) :
    isotropToUv (uvToIsotrop p) = p := uvToIsotrop.symm_apply_apply p

/-- Open diamond in `(u, v)`-coordinates corresponding to `I₁ ×ˢ I₂`. -/
noncomputable def isotropDiamond (I₁ I₂ : Set ℝ) : Set (ℝ × ℝ) := uvToIsotrop ⁻¹' (I₁ ×ˢ I₂)

theorem isotropDiamond_def (I₁ I₂ : Set ℝ) :
    isotropDiamond I₁ I₂ = uvToIsotrop ⁻¹' (I₁ ×ˢ I₂) := rfl
@[simp, grind =] theorem mem_isotropDiamond_iff {I₁ I₂ : Set ℝ} {p : ℝ × ℝ} :
    p ∈ isotropDiamond I₁ I₂ ↔ p.1 + p.2 ∈ I₁ ∧ p.1 - p.2 ∈ I₂ := Iff.rfl

theorem isOpen_isotropDiamond {I₁ I₂ : Set ℝ} (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) :
    IsOpen (isotropDiamond I₁ I₂) := (hI₁.prod hI₂).preimage uvToIsotrop.continuous

theorem isotropToUv_mem_isotropDiamond_iff {I₁ I₂ : Set ℝ} {t : ℝ × ℝ} :
    isotropToUv t ∈ isotropDiamond I₁ I₂ ↔ t ∈ I₁ ×ˢ I₂ := by simp [isotropDiamond_def, isotropToUv]

section IsotropMap
variable {E : Type*}

/-- Pullback of `x : ℝ × ℝ → E` from isothermal `(u, v)` to isotropic `(t₁, t₂)` coordinates. -/
noncomputable def toIsotropCoord (x : ℝ × ℝ → E) (t : ℝ × ℝ) : E := x (isotropToUv t)
theorem toIsotropCoord_def (x : ℝ × ℝ → E) (t : ℝ × ℝ) :
    toIsotropCoord x t = x (isotropToUv t) := rfl

end IsotropMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem partialU_toIsotropCoord {x : ℝ × ℝ → E} {t : ℝ × ℝ}
    (hx : DifferentiableAt ℝ x (isotropToUv t)) :
    partialU (toIsotropCoord x) t =
      (2⁻¹ : ℝ) • (partialU x (isotropToUv t) + partialV x (isotropToUv t)) := by
  have hd : deriv (fun u ↦ toIsotropCoord x (u, t.2)) t.1 =
      fderiv ℝ x (isotropToUv t) (isotropToUv (1, 0)) :=
    (hx.hasFDerivAt.comp_hasDerivAt t.1
      (isotropToUv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t.1
        ((hasDerivAt_id t.1).prodMk (hasDerivAt_const t.1 t.2)))).deriv
  rw [partialU_def, hd, partialU_eq_fderiv hx, partialV_eq_fderiv hx,
    show isotropToUv ((1 : ℝ), (0 : ℝ)) = (2⁻¹ : ℝ) • ((1, 0) + (0, 1)) by
      ext <;> simp [isotropToUv_apply], ContinuousLinearMap.map_smul, ContinuousLinearMap.map_add]

theorem partialV_toIsotropCoord {x : ℝ × ℝ → E} {t : ℝ × ℝ}
    (hx : DifferentiableAt ℝ x (isotropToUv t)) :
    partialV (toIsotropCoord x) t =
      (2⁻¹ : ℝ) • (partialU x (isotropToUv t) - partialV x (isotropToUv t)) := by
  have hd : deriv (fun v ↦ toIsotropCoord x (t.1, v)) t.2 =
      fderiv ℝ x (isotropToUv t) (isotropToUv (0, 1)) :=
    (hx.hasFDerivAt.comp_hasDerivAt t.2
      (isotropToUv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t.2
        ((hasDerivAt_const t.2 t.1).prodMk (hasDerivAt_id t.2)))).deriv
  rw [partialV_def, hd, partialU_eq_fderiv hx, partialV_eq_fderiv hx,
    show isotropToUv ((0 : ℝ), (1 : ℝ)) = (2⁻¹ : ℝ) • ((1, 0) - (0, 1)) by
      ext <;> simp [isotropToUv_apply], ContinuousLinearMap.map_smul, ContinuousLinearMap.map_sub]

/-- Mixed isotropic second partial equals `(1/4) Δ^h x`. -/
theorem partialVU_toIsotropCoord {x : ℝ × ℝ → E} {t : ℝ × ℝ}
    (hx : ContDiffAt ℝ 2 x (isotropToUv t)) :
    partialVU (toIsotropCoord x) t = (4⁻¹ : ℝ) • hypLaplacian x (isotropToUv t) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := isotropToUv
  have heq : fderiv ℝ (toIsotropCoord x) =ᶠ[𝓝 t] fun r ↦ (fderiv ℝ x (L r)).comp L :=
    Filter.Eventually.mono (L.continuous.continuousAt.eventually_mem (eventually_diffAt_nhds hx))
      fun r hr ↦ (hr.hasFDerivAt.comp r L.hasFDerivAt).fderiv
  have hfd_eq : fderiv ℝ (fderiv ℝ (toIsotropCoord x)) t =
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) E).flip L).comp
        ((fderiv ℝ (fderiv ℝ x) (L t)).comp L) := by
    rw [heq.fderiv_eq]
    exact (((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) E).flip L).hasFDerivAt.comp t
      (((hx.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.comp t
        L.hasFDerivAt)).fderiv
  have hxt : ContDiffAt ℝ 2 (toIsotropCoord x) t := hx.comp t isotropToUv.contDiff.contDiffAt
  rw [partialVU_eq_fderiv hxt, hfd_eq]
  change fderiv ℝ (fderiv ℝ x) (isotropToUv t) (isotropToUv (0, 1)) (isotropToUv (1, 0)) =
    (4⁻¹ : ℝ) • hypLaplacian x (isotropToUv t)
  rw [show isotropToUv ((0 : ℝ), (1 : ℝ)) = (2⁻¹ : ℝ) • (((1 : ℝ), (0 : ℝ)) - (0, 1)) by
      ext <;> simp [isotropToUv_apply],
    show isotropToUv ((1 : ℝ), (0 : ℝ)) = (2⁻¹ : ℝ) • (((1 : ℝ), (0 : ℝ)) + (0, 1)) by
      ext <;> simp [isotropToUv_apply] ]
  simp only [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_sub,
    ContinuousLinearMap.map_add, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply]
  rw [hypLaplacian_def, partialUU_eq_fderiv hx, partialVV_eq_fderiv hx,
    (hx.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)]
  module

/-- Hyperbolic harmonic splitting `(2.1)`: `x(u, v) = (1/2) (α₁(u + v) + α₂(u - v))`. -/
noncomputable def isoSplitting (α₁ α₂ : ℝ → E) (p : ℝ × ℝ) : E :=
  (2⁻¹ : ℝ) • (α₁ (p.1 + p.2) + α₂ (p.1 - p.2))

/-- Conjugate hyperbolic harmonic splitting: `y(u, v) = (1/2) (α₁(u + v) - α₂(u - v))`. -/
noncomputable def conjIsoSplitting (α₁ α₂ : ℝ → E) (p : ℝ × ℝ) : E :=
  (2⁻¹ : ℝ) • (α₁ (p.1 + p.2) - α₂ (p.1 - p.2))

theorem isoSplitting_def (α₁ α₂ : ℝ → E) (p : ℝ × ℝ) :
    isoSplitting α₁ α₂ p = (2⁻¹ : ℝ) • (α₁ (p.1 + p.2) + α₂ (p.1 - p.2)) := rfl
theorem conjIsoSplitting_def (α₁ α₂ : ℝ → E) (p : ℝ × ℝ) :
    conjIsoSplitting α₁ α₂ p = (2⁻¹ : ℝ) • (α₁ (p.1 + p.2) - α₂ (p.1 - p.2)) := rfl
lemma conjIsoSplitting_eq_isoSplitting (α₁ α₂ : ℝ → E) :
    conjIsoSplitting α₁ α₂ = isoSplitting α₁ (-α₂) := by
  ext p; simp [conjIsoSplitting_def, isoSplitting_def, sub_eq_add_neg]

@[simp] theorem toIsotropCoord_isoSplitting (α₁ α₂ : ℝ → E) (t : ℝ × ℝ) :
    toIsotropCoord (isoSplitting α₁ α₂) t = (2⁻¹ : ℝ) • (α₁ t.1 + α₂ t.2) := by
  simp only [toIsotropCoord_def, isoSplitting_def, isotropToUv_apply]
  rw [show (2⁻¹ : ℝ) * (t.1 + t.2) + (2⁻¹ : ℝ) * (t.1 - t.2) = t.1 by ring,
    show (2⁻¹ : ℝ) * (t.1 + t.2) - (2⁻¹ : ℝ) * (t.1 - t.2) = t.2 by ring]

theorem partialU_isoSplitting {α₁ α₂ : ℝ → E} {u v : ℝ}
    (h₁ : DifferentiableAt ℝ α₁ (u + v)) (h₂ : DifferentiableAt ℝ α₂ (u - v)) :
    partialU (isoSplitting α₁ α₂) (u, v) = (2⁻¹ : ℝ) • (deriv α₁ (u + v) + deriv α₂ (u - v)) :=
  (((by simpa using h₁.hasDerivAt.comp_add_const u v :
      HasDerivAt (fun s ↦ α₁ (s + v)) _ u).add
    (by simpa using h₂.hasDerivAt.comp_sub_const u v :
      HasDerivAt (fun s ↦ α₂ (s - v)) _ u)).const_smul (2⁻¹ : ℝ)).deriv

theorem partialV_isoSplitting {α₁ α₂ : ℝ → E} {u v : ℝ}
    (h₁ : DifferentiableAt ℝ α₁ (u + v)) (h₂ : DifferentiableAt ℝ α₂ (u - v)) :
    partialV (isoSplitting α₁ α₂) (u, v) = (2⁻¹ : ℝ) • (deriv α₁ (u + v) - deriv α₂ (u - v)) := by
  have hd := (((by simpa using h₁.hasDerivAt.comp_const_add u v :
      HasDerivAt (fun s ↦ α₁ (u + s)) _ v).add
    (by simpa using h₂.hasDerivAt.comp_const_sub u v :
      HasDerivAt (fun s ↦ α₂ (u - s)) _ v)).const_smul (2⁻¹ : ℝ)).deriv
  change partialV (isoSplitting α₁ α₂) (u, v) = _ at hd; rw [hd]; simp only [sub_eq_add_neg]

theorem partialU_conjIsoSplitting {α₁ α₂ : ℝ → E} {u v : ℝ}
    (h₁ : DifferentiableAt ℝ α₁ (u + v)) (h₂ : DifferentiableAt ℝ α₂ (u - v)) :
    partialU (conjIsoSplitting α₁ α₂) (u, v) =
      (2⁻¹ : ℝ) • (deriv α₁ (u + v) - deriv α₂ (u - v)) := by
  rw [conjIsoSplitting_eq_isoSplitting, partialU_isoSplitting h₁ h₂.neg, deriv.neg]; module

theorem partialV_conjIsoSplitting {α₁ α₂ : ℝ → E} {u v : ℝ}
    (h₁ : DifferentiableAt ℝ α₁ (u + v)) (h₂ : DifferentiableAt ℝ α₂ (u - v)) :
    partialV (conjIsoSplitting α₁ α₂) (u, v) =
      (2⁻¹ : ℝ) • (deriv α₁ (u + v) + deriv α₂ (u - v)) := by
  rw [conjIsoSplitting_eq_isoSplitting, partialV_isoSplitting h₁ h₂.neg, deriv.neg, sub_neg_eq_add]

private lemma eventually_diffAt_of_cd2 {α : ℝ → E} {t₀ : ℝ} (hα : ContDiffAt ℝ 2 α t₀) :
    ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ α t := by
  obtain ⟨U, hU, hαU⟩ := hα.contDiffOn le_rfl (by simp)
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, htV⟩
  filter_upwards [hVo.mem_nhds htV] with _ ht
  exact ((hαU.mono hVU).contDiffAt (hVo.mem_nhds ht)).differentiableAt two_ne_zero

private lemma diffAt_deriv_of_cd2 {α : ℝ → E} {t₀ : ℝ} (hα : ContDiffAt ℝ 2 α t₀) :
    DifferentiableAt ℝ (deriv α) t₀ :=
  (hα.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero

private lemma isoSplitting_ev_u {α₁ α₂ : ℝ → E} {u v : ℝ}
    (h₁ : ContDiffAt ℝ 2 α₁ (u + v)) (h₂ : ContDiffAt ℝ 2 α₂ (u - v)) :
    ∀ᶠ s in 𝓝 u, DifferentiableAt ℝ α₁ (s + v) ∧ DifferentiableAt ℝ α₂ (s - v) :=
  ((continuous_id.add continuous_const).continuousAt.eventually
      (eventually_diffAt_of_cd2 h₁)).and
    ((continuous_id.sub continuous_const).continuousAt.eventually (eventually_diffAt_of_cd2 h₂))

theorem partialUU_isoSplitting {α₁ α₂ : ℝ → E} {u v : ℝ}
    (h₁ : ContDiffAt ℝ 2 α₁ (u + v)) (h₂ : ContDiffAt ℝ 2 α₂ (u - v)) :
    partialUU (isoSplitting α₁ α₂) (u, v) =
      (2⁻¹ : ℝ) • (deriv (deriv α₁) (u + v) + deriv (deriv α₂) (u - v)) := by
  have heq : (fun s ↦ partialU (isoSplitting α₁ α₂) (s, v)) =ᶠ[𝓝 u]
      fun s ↦ (2⁻¹ : ℝ) • (deriv α₁ (s + v) + deriv α₂ (s - v)) :=
    (isoSplitting_ev_u h₁ h₂).mono fun _ h ↦ partialU_isoSplitting h.1 h.2
  rw [partialUU_def, partialU_def, heq.deriv_eq]
  exact (((by simpa using (diffAt_deriv_of_cd2 h₁).hasDerivAt.comp_add_const u v :
      HasDerivAt (fun s ↦ deriv α₁ (s + v)) _ u).add
    (by simpa using (diffAt_deriv_of_cd2 h₂).hasDerivAt.comp_sub_const u v :
      HasDerivAt (fun s ↦ deriv α₂ (s - v)) _ u)).const_smul (2⁻¹ : ℝ)).deriv

theorem partialVV_isoSplitting {α₁ α₂ : ℝ → E} {u v : ℝ}
    (h₁ : ContDiffAt ℝ 2 α₁ (u + v)) (h₂ : ContDiffAt ℝ 2 α₂ (u - v)) :
    partialVV (isoSplitting α₁ α₂) (u, v) =
      (2⁻¹ : ℝ) • (deriv (deriv α₁) (u + v) + deriv (deriv α₂) (u - v)) := by
  have heq : (fun s ↦ partialV (isoSplitting α₁ α₂) (u, s)) =ᶠ[𝓝 v]
      fun s ↦ (2⁻¹ : ℝ) • (deriv α₁ (u + s) - deriv α₂ (u - s)) :=
    (((continuous_const.add continuous_id).continuousAt.eventually
        (eventually_diffAt_of_cd2 h₁)).and
      ((continuous_const.sub continuous_id).continuousAt.eventually
        (eventually_diffAt_of_cd2 h₂))).mono fun _ h ↦ partialV_isoSplitting h.1 h.2
  have hder : HasDerivAt (fun s ↦ (2⁻¹ : ℝ) • (deriv α₁ (u + s) - deriv α₂ (u - s)))
      ((2⁻¹ : ℝ) • (deriv (deriv α₁) (u + v) - -deriv (deriv α₂) (u - v))) v := by
    convert ((by simpa using (diffAt_deriv_of_cd2 h₁).hasDerivAt.comp_const_add u v :
        HasDerivAt (fun s ↦ deriv α₁ (u + s)) _ v).sub
      (by simpa using (diffAt_deriv_of_cd2 h₂).hasDerivAt.comp_const_sub u v :
        HasDerivAt (fun s ↦ deriv α₂ (u - s)) _ v)).const_smul (2⁻¹ : ℝ) using 1
  rw [partialVV_def, partialV_def, heq.deriv_eq, hder.deriv, sub_neg_eq_add]

theorem partialUV_isoSplitting {α₁ α₂ : ℝ → E} {u v : ℝ}
    (h₁ : ContDiffAt ℝ 2 α₁ (u + v)) (h₂ : ContDiffAt ℝ 2 α₂ (u - v)) :
    partialUV (isoSplitting α₁ α₂) (u, v) =
      (2⁻¹ : ℝ) • (deriv (deriv α₁) (u + v) - deriv (deriv α₂) (u - v)) := by
  have heq : (fun s ↦ partialV (isoSplitting α₁ α₂) (s, v)) =ᶠ[𝓝 u]
      fun s ↦ (2⁻¹ : ℝ) • (deriv α₁ (s + v) - deriv α₂ (s - v)) :=
    (isoSplitting_ev_u h₁ h₂).mono fun _ h ↦ partialV_isoSplitting h.1 h.2
  rw [partialUV_def, partialU_def, heq.deriv_eq]
  exact (((by simpa using (diffAt_deriv_of_cd2 h₁).hasDerivAt.comp_add_const u v :
      HasDerivAt (fun s ↦ deriv α₁ (s + v)) _ u).sub
    (by simpa using (diffAt_deriv_of_cd2 h₂).hasDerivAt.comp_sub_const u v :
      HasDerivAt (fun s ↦ deriv α₂ (s - v)) _ u)).const_smul (2⁻¹ : ℝ)).deriv

/-- Any hyperbolic harmonic splitting `isoSplitting α₁ α₂` of `C²` curves solves `Δ^h x = 0`. -/
theorem hypLaplacian_isoSplitting {α₁ α₂ : ℝ → E} {u v : ℝ}
    (h₁ : ContDiffAt ℝ 2 α₁ (u + v)) (h₂ : ContDiffAt ℝ 2 α₂ (u - v)) :
    hypLaplacian (isoSplitting α₁ α₂) (u, v) = 0 := by
  rw [hypLaplacian_def, partialUU_isoSplitting h₁ h₂, partialVV_isoSplitting h₁ h₂, sub_self]

theorem hypLaplacian_conjIsoSplitting {α₁ α₂ : ℝ → E} {u v : ℝ}
    (h₁ : ContDiffAt ℝ 2 α₁ (u + v)) (h₂ : ContDiffAt ℝ 2 α₂ (u - v)) :
    hypLaplacian (conjIsoSplitting α₁ α₂) (u, v) = 0 := by
  rw [conjIsoSplitting_eq_isoSplitting]; exact hypLaplacian_isoSplitting h₁ h₂.neg

theorem contDiffOn_isoSplitting {α₁ α₂ : ℝ → E} {I₁ I₂ : Set ℝ} {n : ℕ∞ω}
    (h₁ : ContDiffOn ℝ n α₁ I₁) (h₂ : ContDiffOn ℝ n α₂ I₂) :
    ContDiffOn ℝ n (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂) := by
  have ha1 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ α₁ (p.1 + p.2)) (isotropDiamond I₁ I₂) :=
    h₁.comp (contDiff_fst.add contDiff_snd).contDiffOn fun _ hp ↦ hp.1
  have ha2 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ α₂ (p.1 - p.2)) (isotropDiamond I₁ I₂) :=
    h₂.comp (contDiff_fst.sub contDiff_snd).contDiffOn fun _ hp ↦ hp.2
  exact (ha1.add ha2).const_smul (2⁻¹ : ℝ)

/-- **Hyperbolic harmonic splitting `(2.1)` on an open diamond**. -/
theorem exists_isoSplitting_on_isotropDiamond {x : ℝ × ℝ → E} {I₁ I₂ : Set ℝ} {n : ℕ∞ω}
    (hI₁ : IsOpen I₁) (hI₁c : IsPreconnected I₁) (hI₁ne : I₁.Nonempty)
    (hI₂ : IsOpen I₂) (hI₂c : IsPreconnected I₂) (hI₂ne : I₂.Nonempty)
    (hn : 2 ≤ n) (hx : ContDiffOn ℝ n x (isotropDiamond I₁ I₂))
    (hharm : ∀ p ∈ isotropDiamond I₁ I₂, hypLaplacian x p = 0) :
    ∃ α₁ α₂ : ℝ → E, ContDiffOn ℝ n α₁ I₁ ∧ ContDiffOn ℝ n α₂ I₂ ∧
      ∀ p ∈ isotropDiamond I₁ I₂, x p = isoSplitting α₁ α₂ p := by
  obtain ⟨t₁₀, ht₁₀⟩ := hI₁ne; obtain ⟨t₂₀, ht₂₀⟩ := hI₂ne
  let xt := toIsotropCoord x
  have hxt : ContDiffOn ℝ n xt (I₁ ×ˢ I₂) :=
    hx.comp isotropToUv.contDiff.contDiffOn fun _ ht ↦ isotropToUv_mem_isotropDiamond_iff.mpr ht
  have hxt2 := hxt.of_le hn; have hD := hI₁.prod hI₂
  have hdu1 : ContDiffOn ℝ 1 (partialU xt) (I₁ ×ˢ I₂) := contDiffOn_partialU hD hxt2 (by norm_num)
  have hxt_d : ∀ a ∈ I₁, ∀ b ∈ I₂, DifferentiableAt ℝ (fun r ↦ xt (r, b)) a := fun a ha b hb ↦
    ((hxt2.contDiffAt (hD.mem_nhds ⟨ha, hb⟩)).differentiableAt two_ne_zero).comp a
      (differentiableAt_id.prodMk (differentiableAt_const b))
  have hconst_u : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, partialU xt (t₁, t₂) = partialU xt (t₁, t₂₀) :=
    fun t₁ ht₁ t₂ ht₂ ↦
      hI₂.is_const_of_deriv_eq_zero hI₂c (fun s hs ↦
        (((hdu1.contDiffAt (hD.mem_nhds ⟨ht₁, hs⟩)).differentiableAt one_ne_zero).comp s
          ((differentiableAt_const t₁).prodMk differentiableAt_id)).differentiableWithinAt)
        (fun s hs ↦ by
          change partialVU xt (t₁, s) = 0
          rw [partialVU_toIsotropCoord ((hx.of_le hn).contDiffAt
              ((isOpen_isotropDiamond hI₁ hI₂).mem_nhds
                (isotropToUv_mem_isotropDiamond_iff.mpr ⟨ht₁, hs⟩))),
            hharm _ (isotropToUv_mem_isotropDiamond_iff.mpr ⟨ht₁, hs⟩), smul_zero]) ht₂ ht₂₀
  have hconst_x : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂,
      xt (t₁, t₂) - xt (t₁, t₂₀) = xt (t₁₀, t₂) - xt (t₁₀, t₂₀) := fun t₁ ht₁ t₂ ht₂ ↦ by
    have hdiff : DifferentiableOn ℝ (fun s ↦ xt (s, t₂) - xt (s, t₂₀)) I₁ := fun s hs ↦
      ((hxt_d s hs t₂ ht₂).sub (hxt_d s hs t₂₀ ht₂₀)).differentiableWithinAt
    refine hI₁.is_const_of_deriv_eq_zero hI₁c hdiff (fun s hs ↦ ?_) ht₁ ht₁₀
    have hsub_d : deriv (fun r ↦ xt (r, t₂) - xt (r, t₂₀)) s =
        partialU xt (s, t₂) - partialU xt (s, t₂₀) :=
      ((hxt_d s hs t₂ ht₂).hasDerivAt.sub (hxt_d s hs t₂₀ ht₂₀).hasDerivAt).deriv
    rw [hsub_d, hconst_u s hs t₂ ht₂, sub_self]; rfl
  let α₁ : ℝ → E := fun t₁ ↦ (2 : ℝ) • (xt (t₁, t₂₀) - xt (t₁₀, t₂₀))
  let α₂ : ℝ → E := fun t₂ ↦ (2 : ℝ) • xt (t₁₀, t₂)
  refine ⟨α₁, α₂, ((hxt.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun t₁ ht₁ ↦ ⟨ht₁, ht₂₀⟩).sub contDiffOn_const).const_smul (2 : ℝ),
    (hxt.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun t₂ ht₂ ↦ ⟨ht₁₀, ht₂⟩).const_smul (2 : ℝ), fun p hp ↦ ?_⟩
  have hxt_eq := hconst_x (p.1 + p.2) hp.1 (p.1 - p.2) hp.2
  rw [show xt (p.1 + p.2, p.1 - p.2) = x p from
    congrArg x (uvToIsotrop.symm_apply_apply p)] at hxt_eq
  have hsub : (xt (p.1 + p.2, t₂₀) - xt (t₁₀, t₂₀)) + xt (t₁₀, p.1 - p.2) = x p := by
    rw [show (xt (p.1 + p.2, t₂₀) - xt (t₁₀, t₂₀)) + xt (t₁₀, p.1 - p.2) =
        xt (p.1 + p.2, t₂₀) + (xt (t₁₀, p.1 - p.2) - xt (t₁₀, t₂₀)) by module, ← hxt_eq]
    module
  rw [isoSplitting_def]; dsimp only [α₁, α₂]; rw [← smul_add, hsub, smul_smul]; norm_num

/-- Local hyperbolic harmonic splitting `(2.1)` around any point `p₀ ∈ D` of an open domain. -/
theorem exists_isoSplitting_local {x : ℝ × ℝ → E} {D : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ} {n : ℕ∞ω}
    (hD : IsOpen D) (hp₀ : p₀ ∈ D) (hn : 2 ≤ n) (hx : ContDiffOn ℝ n x D)
    (hharm : ∀ p ∈ D, hypLaplacian x p = 0) :
    ∃ δ > 0, let I₁ := Set.Ioo (p₀.1 + p₀.2 - δ) (p₀.1 + p₀.2 + δ)
      let I₂ := Set.Ioo (p₀.1 - p₀.2 - δ) (p₀.1 - p₀.2 + δ)
      isotropDiamond I₁ I₂ ⊆ D ∧ ∃ α₁ α₂ : ℝ → E, ContDiffOn ℝ n α₁ I₁ ∧ ContDiffOn ℝ n α₂ I₂ ∧
        ∀ p ∈ isotropDiamond I₁ I₂, x p = isoSplitting α₁ α₂ p := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hD p₀ hp₀
  let I₁ := Set.Ioo (p₀.1 + p₀.2 - δ) (p₀.1 + p₀.2 + δ)
  let I₂ := Set.Ioo (p₀.1 - p₀.2 - δ) (p₀.1 - p₀.2 + δ)
  have hsub : isotropDiamond I₁ I₂ ⊆ D := fun p ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ ↦ hball <| by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    simp only [uvToIsotrop_apply] at h1a h1b h2a h2b
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  obtain ⟨α₁, α₂, hα₁, hα₂, hsplit⟩ := exists_isoSplitting_on_isotropDiamond
    isOpen_Ioo isPreconnected_Ioo ⟨p₀.1 + p₀.2, by constructor <;> linarith⟩
    isOpen_Ioo isPreconnected_Ioo ⟨p₀.1 - p₀.2, by constructor <;> linarith⟩
    hn (hx.mono hsub) (fun p hp ↦ hharm p (hsub hp))
  exact ⟨δ, hδ, hsub, α₁, α₂, hα₁, hα₂, hsplit⟩

/-- Uniqueness up to additive constant `(α₁ + c, α₂ - c)` in `(2.1)` on an open diamond. -/
theorem eq_add_const_of_isoSplitting_eq {α₁ α₂ β₁ β₂ : ℝ → E} {I₁ I₂ : Set ℝ}
    (hI₁ne : I₁.Nonempty) (hI₂ne : I₂.Nonempty)
    (heq : ∀ p ∈ isotropDiamond I₁ I₂, isoSplitting α₁ α₂ p = isoSplitting β₁ β₂ p) :
    ∃ c : E, (∀ t₁ ∈ I₁, α₁ t₁ - β₁ t₁ = c) ∧ (∀ t₂ ∈ I₂, α₂ t₂ - β₂ t₂ = -c) := by
  obtain ⟨t₁₀, ht₁₀⟩ := hI₁ne; obtain ⟨t₂₀, ht₂₀⟩ := hI₂ne
  have hsum : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, (α₁ t₁ - β₁ t₁) + (α₂ t₂ - β₂ t₂) = 0 := fun t₁ ht₁ t₂ ht₂ ↦ by
    have hp := heq (isotropToUv (t₁, t₂)) (isotropToUv_mem_isotropDiamond_iff.mpr ⟨ht₁, ht₂⟩)
    rw [isoSplitting_def, isoSplitting_def,
      show (isotropToUv (t₁, t₂)).1 + (isotropToUv (t₁, t₂)).2 = t₁ by
        simp [isotropToUv_apply]; ring,
      show (isotropToUv (t₁, t₂)).1 - (isotropToUv (t₁, t₂)).2 = t₂ by
        simp [isotropToUv_apply]; ring] at hp
    have hp2 := congrArg ((2 : ℝ) • ·) hp
    simp only [smul_smul, show (2 : ℝ) * (2⁻¹ : ℝ) = 1 by norm_num, one_smul] at hp2
    rw [show (α₁ t₁ - β₁ t₁) + (α₂ t₂ - β₂ t₂) = (α₁ t₁ + α₂ t₂) - (β₁ t₁ + β₂ t₂) by module,
      sub_eq_zero.mpr hp2]
  refine ⟨-(α₂ t₂₀ - β₂ t₂₀), fun t₁ ht₁ ↦ eq_neg_of_add_eq_zero_left (hsum t₁ ht₁ t₂₀ ht₂₀),
    fun t₂ ht₂ ↦ ?_⟩
  have h0 := hsum t₁₀ ht₁₀ t₂ ht₂; have h1 := hsum t₁₀ ht₁₀ t₂₀ ht₂₀; rw [neg_neg]
  rw [show α₂ t₂ - β₂ t₂ = ((α₁ t₁₀ - β₁ t₁₀) + (α₂ t₂ - β₂ t₂)) -
    ((α₁ t₁₀ - β₁ t₁₀) + (α₂ t₂₀ - β₂ t₂₀)) + (α₂ t₂₀ - β₂ t₂₀) by module, h0, h1]; module

end HyperbolicHarmonic

/-! ### 3. Lorentz Surfaces, Mean Curvature, and Null Curves (`(2.2)`, `(2.4)`, `(2.5)`) -/

section LorentzSurfaces

/-- First fundamental form coefficient `E = ⟨x_u, x_u⟩`. -/
noncomputable def coeffE (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : ℝ :=
  r42Inner (partialU x p) (partialU x p)

/-- First fundamental form coefficient `F = ⟨x_u, x_v⟩`. -/
noncomputable def coeffF (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : ℝ :=
  r42Inner (partialU x p) (partialV x p)

/-- First fundamental form coefficient `G = ⟨x_v, x_v⟩`. -/
noncomputable def coeffG (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : ℝ :=
  r42Inner (partialV x p) (partialV x p)

theorem coeffE_def (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    coeffE x p = r42Inner (partialU x p) (partialU x p) := rfl
theorem coeffF_def (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    coeffF x p = r42Inner (partialU x p) (partialV x p) := rfl
theorem coeffG_def (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    coeffG x p = r42Inner (partialV x p) (partialV x p) := rfl

/-- The induced metric at `p` is Lorentzian (`EG - F² < 0`). -/
def IsLorentzianAt (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : Prop :=
  coeffE x p * coeffG x p - coeffF x p ^ 2 < 0

/-- Isothermal coordinates at `p`: `I = E(du² - dv²)` (`E + G = 0`, `F = 0`, `E ≠ 0`). -/
def IsIsothermalAt (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : Prop :=
  coeffE x p + coeffG x p = 0 ∧ coeffF x p = 0 ∧ coeffE x p ≠ 0

theorem isLorentzianAt_def (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    IsLorentzianAt x p ↔ coeffE x p * coeffG x p - coeffF x p ^ 2 < 0 := Iff.rfl
theorem isIsothermalAt_def (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    IsIsothermalAt x p ↔ coeffE x p + coeffG x p = 0 ∧ coeffF x p = 0 ∧ coeffE x p ≠ 0 := Iff.rfl

theorem isLorentzianAt_of_isIsothermalAt {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (h : IsIsothermalAt x p) : IsLorentzianAt x p := by
  rcases h with ⟨hEG, hF, hE⟩
  rw [isLorentzianAt_def, show coeffG x p = -coeffE x p by linarith, hF]
  nlinarith [sq_pos_of_ne_zero hE]

theorem isLorentzianAt_det_ne_zero {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (h : IsLorentzianAt x p) : coeffE x p * coeffG x p - coeffF x p ^ 2 ≠ 0 := ne_of_lt h

theorem partialU_ne_zero_of_isIsothermalAt {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (h : IsIsothermalAt x p) : partialU x p ≠ 0 := fun hu ↦ h.2.2 (by simp [coeffE_def, hu])

theorem partialV_ne_zero_of_isIsothermalAt {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (h : IsIsothermalAt x p) : partialV x p ≠ 0 := fun hv ↦ by
  have hG : coeffG x p = 0 := by simp [coeffG_def, hv]
  exact h.2.2 (by linarith [h.1])

/-- Tangential projection coordinates in the `(x_u, x_v)` basis at a nondegenerate point. -/
noncomputable def tangentCoords (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) (w : Fin 4 → ℝ) : ℝ × ℝ :=
  let det := coeffE x p * coeffG x p - coeffF x p ^ 2
  ((coeffG x p * r42Inner w (partialU x p) - coeffF x p * r42Inner w (partialV x p)) / det,
    (coeffE x p * r42Inner w (partialV x p) - coeffF x p * r42Inner w (partialU x p)) / det)

theorem tangentCoords_def (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) (w : Fin 4 → ℝ) :
    tangentCoords x p w =
      ((coeffG x p * r42Inner w (partialU x p) - coeffF x p * r42Inner w (partialV x p)) /
          (coeffE x p * coeffG x p - coeffF x p ^ 2),
        (coeffE x p * r42Inner w (partialV x p) - coeffF x p * r42Inner w (partialU x p)) /
          (coeffE x p * coeffG x p - coeffF x p ^ 2)) := rfl

/-- Tangential projection onto `span(x_u, x_v)` in `ℝ⁴₂` at a nondegenerate point. -/
noncomputable def tangentProj (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let det := coeffE x p * coeffG x p - coeffF x p ^ 2
  ((coeffG x p * r42Inner w (partialU x p) - coeffF x p * r42Inner w (partialV x p)) / det) •
      partialU x p +
    ((coeffE x p * r42Inner w (partialV x p) - coeffF x p * r42Inner w (partialU x p)) / det) •
      partialV x p

/-- Normal projection onto the orthogonal complement `(T_p M)^⊥` in `ℝ⁴₂`. -/
noncomputable def normalProj (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  w - tangentProj x p w

theorem tangentProj_def (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) (w : Fin 4 → ℝ) :
    tangentProj x p w =
      ((coeffG x p * r42Inner w (partialU x p) - coeffF x p * r42Inner w (partialV x p)) /
        (coeffE x p * coeffG x p - coeffF x p ^ 2)) • partialU x p +
      ((coeffE x p * r42Inner w (partialV x p) - coeffF x p * r42Inner w (partialU x p)) /
        (coeffE x p * coeffG x p - coeffF x p ^ 2)) • partialV x p := rfl

theorem tangentCoords_smul_add (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) (w : Fin 4 → ℝ) :
    (tangentCoords x p w).1 • partialU x p + (tangentCoords x p w).2 • partialV x p =
      tangentProj x p w := rfl

theorem normalProj_def (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) (w : Fin 4 → ℝ) :
    normalProj x p w = w - tangentProj x p w := rfl

theorem normalProj_sub (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) (u v : Fin 4 → ℝ) :
    normalProj x p (u - v) = normalProj x p u - normalProj x p v := by
  simp only [normalProj_def, tangentProj_def, r42Inner_sub_left]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem r42Inner_partialU_normalProj {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hdet : coeffE x p * coeffG x p - coeffF x p ^ 2 ≠ 0) (w : Fin 4 → ℝ) :
    r42Inner (partialU x p) (normalProj x p w) = 0 := by
  rw [normalProj_def, tangentProj_def, r42Inner_sub_right, r42Inner_add_right,
    r42Inner_smul_right, r42Inner_smul_right, ← coeffE_def, ← coeffF_def,
    r42Inner_comm w (partialU x p)]
  set d := coeffE x p * coeffG x p - coeffF x p ^ 2
  field_simp [show d ≠ 0 from hdet]; ring

theorem r42Inner_partialV_normalProj {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hdet : coeffE x p * coeffG x p - coeffF x p ^ 2 ≠ 0) (w : Fin 4 → ℝ) :
    r42Inner (partialV x p) (normalProj x p w) = 0 := by
  rw [normalProj_def, tangentProj_def, r42Inner_sub_right, r42Inner_add_right,
    r42Inner_smul_right, r42Inner_smul_right, r42Inner_comm (partialV x p) (partialU x p),
    ← coeffF_def, ← coeffG_def, r42Inner_comm w (partialV x p)]
  set d := coeffE x p * coeffG x p - coeffF x p ^ 2
  field_simp [show d ≠ 0 from hdet]; ring

theorem normalProj_eq_self_iff {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hdet : coeffE x p * coeffG x p - coeffF x p ^ 2 ≠ 0) {w : Fin 4 → ℝ} :
    normalProj x p w = w ↔ r42Inner (partialU x p) w = 0 ∧ r42Inner (partialV x p) w = 0 := by
  refine ⟨fun hw ↦ hw ▸ ⟨r42Inner_partialU_normalProj hdet w,
    r42Inner_partialV_normalProj hdet w⟩, fun ⟨hu, hv⟩ ↦ ?_⟩
  rw [normalProj_def, tangentProj_def, r42Inner_comm w, r42Inner_comm w, hu, hv]; simp

theorem tangentProj_eq_of_isIsothermalAt {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (h : IsIsothermalAt x p) (w : Fin 4 → ℝ) :
    tangentProj x p w = (r42Inner w (partialU x p) / coeffE x p) • partialU x p -
      (r42Inner w (partialV x p) / coeffE x p) • partialV x p := by
  rcases h with ⟨_, hF, hE⟩
  rw [tangentProj_def, show coeffG x p = -coeffE x p by linarith, hF]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hE]; ring

/-- Second fundamental form `σ(dx(a), dx(b))` in coordinate tangent directions `a, b : ℝ × ℝ`. -/
noncomputable def secondFF (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) (a b : ℝ × ℝ) : Fin 4 → ℝ :=
  normalProj x p ((a.1 * b.1) • partialUU x p + (a.1 * b.2 + a.2 * b.1) • partialUV x p +
    (a.2 * b.2) • partialVV x p)

theorem secondFF_def (x : ℝ × ℝ → Fin 4 → ℝ) (p a b : ℝ × ℝ) :
    secondFF x p a b = normalProj x p ((a.1 * b.1) • partialUU x p +
      (a.1 * b.2 + a.2 * b.1) • partialUV x p + (a.2 * b.2) • partialVV x p) := rfl
theorem secondFF_symm (x : ℝ × ℝ → Fin 4 → ℝ) (p a b : ℝ × ℝ) :
    secondFF x p a b = secondFF x p b a := by simp only [secondFF, mul_comm, add_comm]
@[simp] theorem secondFF_uu (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    secondFF x p (1, 0) (1, 0) = normalProj x p (partialUU x p) := by simp [secondFF]
@[simp] theorem secondFF_uv (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    secondFF x p (1, 0) (0, 1) = normalProj x p (partialUV x p) := by simp [secondFF]
@[simp] theorem secondFF_vv (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    secondFF x p (0, 1) (0, 1) = normalProj x p (partialVV x p) := by simp [secondFF]

/-- Mean curvature vector field `H = (1/2) tr_I(σ)` of a Lorentz surface in `ℝ⁴₂`. -/
noncomputable def meanCurvatureVec (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : Fin 4 → ℝ :=
  let E := coeffE x p; let F := coeffF x p; let G := coeffG x p
  (2 * (E * G - F ^ 2))⁻¹ • (G • normalProj x p (partialUU x p) -
    (2 * F) • normalProj x p (partialUV x p) + E • normalProj x p (partialVV x p))

theorem meanCurvatureVec_def (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    meanCurvatureVec x p =
      (2 * (coeffE x p * coeffG x p - coeffF x p ^ 2))⁻¹ •
        (coeffG x p • normalProj x p (partialUU x p) -
          (2 * coeffF x p) • normalProj x p (partialUV x p) +
          coeffE x p • normalProj x p (partialVV x p)) := rfl

theorem meanCurvatureVec_eq_of_isIsothermalAt {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (h : IsIsothermalAt x p) :
    meanCurvatureVec x p = (2 * coeffE x p)⁻¹ • normalProj x p (hypLaplacian x p) := by
  rcases h with ⟨_, hF, hE⟩
  rw [meanCurvatureVec, show coeffG x p = -coeffE x p by linarith, hF, hypLaplacian_def,
    normalProj_sub]
  ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; field_simp [hE]; ring

/-- Differentiability of `partialU x` on an open `C²` domain. -/
theorem diffAt_partialU {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hx : ContDiffOn ℝ 2 x D) {p : ℝ × ℝ} (hp : p ∈ D) :
    DifferentiableAt ℝ (partialU x) p :=
  ((contDiffOn_partialU hD hx (by norm_num)).contDiffAt (hD.mem_nhds hp)).differentiableAt
    one_ne_zero

/-- Differentiability of `partialV x` on an open `C²` domain. -/
theorem diffAt_partialV {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hx : ContDiffOn ℝ 2 x D) {p : ℝ × ℝ} (hp : p ∈ D) :
    DifferentiableAt ℝ (partialV x) p :=
  ((contDiffOn_partialV hD hx (by norm_num)).contDiffAt (hD.mem_nhds hp)).differentiableAt
    one_ne_zero

private lemma deriv_u_eq_zero {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hD : IsOpen D) (hp : p ∈ D) (h0 : ∀ q ∈ D, f q = 0) {d : ℝ}
    (hd : HasDerivAt (fun u ↦ f (u, p.2)) d p.1) : d = 0 := by
  have hz : (fun u ↦ f (u, p.2)) =ᶠ[𝓝 p.1] fun _ ↦ 0 :=
    Filter.Eventually.mono (prod_nhds_fst (hD.mem_nhds hp)) fun _ h ↦ h0 _ h
  rw [← hd.deriv, hz.deriv_eq, deriv_const']

private lemma deriv_v_eq_zero {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hD : IsOpen D) (hp : p ∈ D) (h0 : ∀ q ∈ D, f q = 0) {d : ℝ}
    (hd : HasDerivAt (fun v ↦ f (p.1, v)) d p.2) : d = 0 := by
  have hz : (fun v ↦ f (p.1, v)) =ᶠ[𝓝 p.2] fun _ ↦ 0 :=
    Filter.Eventually.mono (prod_nhds_snd (hD.mem_nhds hp)) fun _ h ↦ h0 _ h
  rw [← hd.deriv, hz.deriv_eq, deriv_const']

/-- First-order derivative identities of the isothermal metric conditions `E + G = 0`, `F = 0`. -/
theorem isIsothermalAt_derivs {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hx : ContDiffOn ℝ 2 x D) (hiso : ∀ q ∈ D, IsIsothermalAt x q)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    (r42Inner (partialUU x p) (partialU x p) + r42Inner (partialUV x p) (partialV x p) = 0) ∧
    (r42Inner (partialUU x p) (partialV x p) + r42Inner (partialUV x p) (partialU x p) = 0) ∧
    (r42Inner (partialUV x p) (partialU x p) + r42Inner (partialVV x p) (partialV x p) = 0) ∧
    (r42Inner (partialUV x p) (partialV x p) + r42Inner (partialVV x p) (partialU x p) = 0) := by
  have du := diffAt_partialU hD hx hp; have dv := diffAt_partialV hD hx hp
  have hu1 := deriv_u_eq_zero (f := fun q ↦ coeffE x q + coeffG x q) hD hp (fun _ h ↦ (hiso _ h).1)
    ((hasDerivAt_r42Inner_u du du).add (hasDerivAt_r42Inner_u dv dv))
  have hu2 := deriv_u_eq_zero (f := coeffF x) hD hp (fun _ h ↦ (hiso _ h).2.1)
    (hasDerivAt_r42Inner_u du dv)
  have hv1 := deriv_v_eq_zero (f := fun q ↦ coeffE x q + coeffG x q) hD hp (fun _ h ↦ (hiso _ h).1)
    ((hasDerivAt_r42Inner_v du du).add (hasDerivAt_r42Inner_v dv dv))
  have hv2 := deriv_v_eq_zero (f := coeffF x) hD hp (fun _ h ↦ (hiso _ h).2.1)
    (hasDerivAt_r42Inner_v du dv)
  change (r42Inner (partialUU x p) (partialU x p) + r42Inner (partialU x p) (partialUU x p)) +
      (r42Inner (partialUV x p) (partialV x p) + r42Inner (partialV x p) (partialUV x p)) = 0
    at hu1
  change r42Inner (partialUU x p) (partialV x p) + r42Inner (partialU x p) (partialUV x p) = 0
    at hu2
  change (r42Inner (partialVU x p) (partialU x p) + r42Inner (partialU x p) (partialVU x p)) +
      (r42Inner (partialVV x p) (partialV x p) + r42Inner (partialV x p) (partialVV x p)) = 0
    at hv1
  change r42Inner (partialVU x p) (partialV x p) + r42Inner (partialU x p) (partialVV x p) = 0
    at hv2
  rw [r42Inner_comm (partialU x p) (partialUU x p), r42Inner_comm (partialV x p) (partialUV x p)]
    at hu1
  rw [r42Inner_comm (partialU x p) (partialUV x p)] at hu2
  rw [← partialUV_eq_partialVU hD hx hp, r42Inner_comm (partialU x p) (partialUV x p),
    r42Inner_comm (partialV x p) (partialVV x p)] at hv1
  rw [← partialUV_eq_partialVU hD hx hp, r42Inner_comm (partialU x p) (partialVV x p)] at hv2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem r42Inner_partialU_hypLaplacian_eq_zero {x : ℝ × ℝ → Fin 4 → ℝ}
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hx : ContDiffOn ℝ 2 x D)
    (hiso : ∀ q ∈ D, IsIsothermalAt x q) {p : ℝ × ℝ} (hp : p ∈ D) :
    r42Inner (partialU x p) (hypLaplacian x p) = 0 := by
  have hd := isIsothermalAt_derivs hD hx hiso hp
  rw [hypLaplacian_def, r42Inner_sub_right, r42Inner_comm (partialU x p) (partialUU x p),
    r42Inner_comm (partialU x p) (partialVV x p)]
  linarith [hd.1, hd.2.2.2]

theorem r42Inner_partialV_hypLaplacian_eq_zero {x : ℝ × ℝ → Fin 4 → ℝ}
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hx : ContDiffOn ℝ 2 x D)
    (hiso : ∀ q ∈ D, IsIsothermalAt x q) {p : ℝ × ℝ} (hp : p ∈ D) :
    r42Inner (partialV x p) (hypLaplacian x p) = 0 := by
  have hd := isIsothermalAt_derivs hD hx hiso hp
  rw [hypLaplacian_def, r42Inner_sub_right, r42Inner_comm (partialV x p) (partialUU x p),
    r42Inner_comm (partialV x p) (partialVV x p)]
  linarith [hd.2.1, hd.2.2.1]

/-- In isothermal coordinates on an open `C²` set, `Δ^h x` lies purely in the normal space. -/
theorem normalProj_hypLaplacian_eq_self {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hx : ContDiffOn ℝ 2 x D)
    (hiso : ∀ q ∈ D, IsIsothermalAt x q) {p : ℝ × ℝ} (hp : p ∈ D) :
    normalProj x p (hypLaplacian x p) = hypLaplacian x p :=
  (normalProj_eq_self_iff (isLorentzianAt_det_ne_zero (isLorentzianAt_of_isIsothermalAt
    (hiso p hp)))).mpr
    ⟨r42Inner_partialU_hypLaplacian_eq_zero hD hx hiso hp,
      r42Inner_partialV_hypLaplacian_eq_zero hD hx hiso hp⟩

/-- Fundamental identity in isothermal coordinates: `Δ^h x = 2 E H`. -/
theorem hypLaplacian_eq_two_mul_coeffE_smul_meanCurvatureVec {x : ℝ × ℝ → Fin 4 → ℝ}
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hx : ContDiffOn ℝ 2 x D)
    (hiso : ∀ q ∈ D, IsIsothermalAt x q) {p : ℝ × ℝ} (hp : p ∈ D) :
    hypLaplacian x p = (2 * coeffE x p) • meanCurvatureVec x p := by
  rw [meanCurvatureVec_eq_of_isIsothermalAt (hiso p hp),
    normalProj_hypLaplacian_eq_self hD hx hiso hp, smul_smul,
    mul_inv_cancel₀ (mul_ne_zero two_ne_zero (hiso p hp).2.2), one_smul]

theorem meanCurvatureVec_eq_zero_iff_hypLaplacian_eq_zero {x : ℝ × ℝ → Fin 4 → ℝ}
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hx : ContDiffOn ℝ 2 x D)
    (hiso : ∀ q ∈ D, IsIsothermalAt x q) {p : ℝ × ℝ} (hp : p ∈ D) :
    meanCurvatureVec x p = 0 ↔ hypLaplacian x p = 0 := by
  rw [hypLaplacian_eq_two_mul_coeffE_smul_meanCurvatureVec hD hx hiso hp, smul_eq_zero]
  simp [mul_ne_zero two_ne_zero (hiso p hp).2.2]

/-- A `C²` Lorentz surface parametrized by isothermal coordinates on an open set `D`. -/
def IsIsothermalSurfaceOn (x : ℝ × ℝ → Fin 4 → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  IsOpen D ∧ ContDiffOn ℝ 2 x D ∧ ∀ p ∈ D, IsIsothermalAt x p

/-- Minimality (`H = 0`) for an arbitrary `C²` Lorentz surface on an open set `D`. -/
def IsMinimalLorentzOn (x : ℝ × ℝ → Fin 4 → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  IsOpen D ∧ ContDiffOn ℝ 2 x D ∧ ∀ p ∈ D, IsLorentzianAt x p ∧ meanCurvatureVec x p = 0

/-- Minimal Lorentz surface parametrized by isothermal coordinates (`Δ^h x = 0`). -/
def IsMinimalSurfaceOn (x : ℝ × ℝ → Fin 4 → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  IsIsothermalSurfaceOn x D ∧ ∀ p ∈ D, hypLaplacian x p = 0

theorem isMinimalSurfaceOn_iff_isMinimalLorentzOn {x : ℝ × ℝ → Fin 4 → ℝ}
    {D : Set (ℝ × ℝ)} (hiso : IsIsothermalSurfaceOn x D) :
    IsMinimalSurfaceOn x D ↔ IsMinimalLorentzOn x D := by
  rcases hiso with ⟨hD, hx, hiso_pt⟩
  exact ⟨fun ⟨_, hharm⟩ ↦ ⟨hD, hx, fun p hp ↦ ⟨isLorentzianAt_of_isIsothermalAt (hiso_pt p hp),
    (meanCurvatureVec_eq_zero_iff_hypLaplacian_eq_zero hD hx hiso_pt hp).mpr (hharm p hp)⟩⟩,
    fun ⟨_, _, hH⟩ ↦ ⟨⟨hD, hx, hiso_pt⟩, fun p hp ↦
      (meanCurvatureVec_eq_zero_iff_hypLaplacian_eq_zero hD hx hiso_pt hp).mp (hH p hp).2⟩⟩

end LorentzSurfaces

section NullCurves

/-- A `C²` null (isotropic) curve in `ℝ⁴₂` on an open interval `I`: `(α')² = 0` and `α' ≠ 0`. -/
def IsNullCurveOn (α : ℝ → Fin 4 → ℝ) (I : Set ℝ) : Prop :=
  IsOpen I ∧ ContDiffOn ℝ 2 α I ∧ ∀ t ∈ I, r42Quad (deriv α t) = 0 ∧ deriv α t ≠ 0

/-- A non-degenerate `C²` null curve in `ℝ⁴₂`: additionally `(α'')² ≠ 0` everywhere on `I`. -/
def IsNonDegenerateNullCurveOn (α : ℝ → Fin 4 → ℝ) (I : Set ℝ) : Prop :=
  IsNullCurveOn α I ∧ ∀ t ∈ I, r42Quad (deriv (deriv α) t) ≠ 0

/-- A natural-parameter null curve in `ℝ⁴₂`: `|(α'')²| = 1` (`(α'')² = ±1`) on `I`. -/
def IsNaturalParamOn (α : ℝ → Fin 4 → ℝ) (I : Set ℝ) : Prop :=
  IsNonDegenerateNullCurveOn α I ∧ ∀ t ∈ I, |r42Quad (deriv (deriv α) t)| = 1

theorem isNullCurveOn_def (α : ℝ → Fin 4 → ℝ) (I : Set ℝ) : IsNullCurveOn α I ↔
    IsOpen I ∧ ContDiffOn ℝ 2 α I ∧ ∀ t ∈ I, r42Quad (deriv α t) = 0 ∧ deriv α t ≠ 0 := Iff.rfl
theorem isNonDegenerateNullCurveOn_def (α : ℝ → Fin 4 → ℝ) (I : Set ℝ) :
    IsNonDegenerateNullCurveOn α I ↔
      IsNullCurveOn α I ∧ ∀ t ∈ I, r42Quad (deriv (deriv α) t) ≠ 0 := Iff.rfl
theorem isNaturalParamOn_def (α : ℝ → Fin 4 → ℝ) (I : Set ℝ) : IsNaturalParamOn α I ↔
    IsNonDegenerateNullCurveOn α I ∧ ∀ t ∈ I, |r42Quad (deriv (deriv α) t)| = 1 := Iff.rfl

theorem isNaturalParamOn_iff_eq_one_or_neg_one {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} :
    IsNaturalParamOn α I ↔ IsNonDegenerateNullCurveOn α I ∧
      ∀ t ∈ I, r42Quad (deriv (deriv α) t) = 1 ∨ r42Quad (deriv (deriv α) t) = -1 := by
  simp only [isNaturalParamOn_def, abs_eq zero_le_one]

/-- Pointwise isothermal splitting condition at `(u, v)`. -/
theorem isIsothermalAt_isoSplitting_iff {α₁ α₂ : ℝ → Fin 4 → ℝ} {u v : ℝ}
    (h₁ : DifferentiableAt ℝ α₁ (u + v)) (h₂ : DifferentiableAt ℝ α₂ (u - v)) :
    IsIsothermalAt (isoSplitting α₁ α₂) (u, v) ↔
      r42Quad (deriv α₁ (u + v)) = 0 ∧ r42Quad (deriv α₂ (u - v)) = 0 ∧
        r42Inner (deriv α₁ (u + v)) (deriv α₂ (u - v)) ≠ 0 := by
  let a₁ := deriv α₁ (u + v); let a₂ := deriv α₂ (u - v)
  have hE : coeffE (isoSplitting α₁ α₂) (u, v) =
      (4⁻¹ : ℝ) * (r42Quad a₁ + 2 * r42Inner a₁ a₂ + r42Quad a₂) := by
    rw [coeffE_def, partialU_isoSplitting h₁ h₂]
    simp only [r42Inner_smul_left, r42Inner_smul_right, r42Inner_add_left, r42Inner_add_right,
      r42Inner_comm a₂ a₁, r42Quad_def, a₁, a₂]; ring
  have hG : coeffG (isoSplitting α₁ α₂) (u, v) =
      (4⁻¹ : ℝ) * (r42Quad a₁ - 2 * r42Inner a₁ a₂ + r42Quad a₂) := by
    rw [coeffG_def, partialV_isoSplitting h₁ h₂]
    simp only [r42Inner_smul_left, r42Inner_smul_right, r42Inner_sub_left, r42Inner_sub_right,
      r42Inner_comm a₂ a₁, r42Quad_def, a₁, a₂]; ring
  have hF : coeffF (isoSplitting α₁ α₂) (u, v) = (4⁻¹ : ℝ) * (r42Quad a₁ - r42Quad a₂) := by
    rw [coeffF_def, partialU_isoSplitting h₁ h₂, partialV_isoSplitting h₁ h₂]
    simp only [r42Inner_smul_left, r42Inner_smul_right, r42Inner_add_left, r42Inner_sub_right,
      r42Inner_comm a₂ a₁, r42Quad_def, a₁, a₂]; ring
  rw [isIsothermalAt_def, hE, hG, hF]
  refine ⟨fun ⟨hEG, hF0, hEnz⟩ ↦ ⟨by linarith, by linarith,
      fun h0 ↦ hEnz (by
        rw [show r42Quad a₁ = 0 by linarith, show r42Quad a₂ = 0 by linarith, h0]; ring)⟩,
    fun ⟨hq1, hq2, hinn⟩ ↦ ⟨by rw [hq1, hq2]; ring, by rw [hq1, hq2]; ring,
      fun h0 ↦ hinn (by rw [hq1, hq2] at h0; linarith)⟩⟩

theorem coeffE_isoSplitting_of_null {α₁ α₂ : ℝ → Fin 4 → ℝ} {u v : ℝ}
    (h₁ : DifferentiableAt ℝ α₁ (u + v)) (h₂ : DifferentiableAt ℝ α₂ (u - v))
    (hn₁ : r42Quad (deriv α₁ (u + v)) = 0) (hn₂ : r42Quad (deriv α₂ (u - v)) = 0) :
    coeffE (isoSplitting α₁ α₂) (u, v) =
      (2⁻¹ : ℝ) * r42Inner (deriv α₁ (u + v)) (deriv α₂ (u - v)) := by
  rw [coeffE_def, partialU_isoSplitting h₁ h₂, r42Inner_smul_left, r42Inner_smul_right,
    r42Inner_add_left, r42Inner_add_right, r42Inner_add_right, r42Inner_comm (deriv α₂ (u - v)),
    ← r42Quad_def, ← r42Quad_def, hn₁, hn₂]; ring

theorem isMinimalSurfaceOn_isoSplitting_iff {α₁ α₂ : ℝ → Fin 4 → ℝ} {I₁ I₂ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hI₁ne : I₁.Nonempty) (hI₂ne : I₂.Nonempty)
    (h₁ : ContDiffOn ℝ 2 α₁ I₁) (h₂ : ContDiffOn ℝ 2 α₂ I₂) :
    IsMinimalSurfaceOn (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂) ↔
      IsNullCurveOn α₁ I₁ ∧ IsNullCurveOn α₂ I₂ ∧
        ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, r42Inner (deriv α₁ t₁) (deriv α₂ t₂) ≠ 0 := by
  obtain ⟨t₁₀, ht₁₀⟩ := hI₁ne; obtain ⟨t₂₀, ht₂₀⟩ := hI₂ne
  have d₁ : ∀ t ∈ I₁, DifferentiableAt ℝ α₁ t :=
    fun t ht ↦ (h₁.contDiffAt (hI₁.mem_nhds ht)).differentiableAt two_ne_zero
  have d₂ : ∀ t ∈ I₂, DifferentiableAt ℝ α₂ t :=
    fun t ht ↦ (h₂.contDiffAt (hI₂.mem_nhds ht)).differentiableAt two_ne_zero
  constructor
  · rintro ⟨⟨_, _, hiso⟩, _⟩
    have hpt : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, r42Quad (deriv α₁ t₁) = 0 ∧ r42Quad (deriv α₂ t₂) = 0 ∧
        r42Inner (deriv α₁ t₁) (deriv α₂ t₂) ≠ 0 := fun t₁ ht₁ t₂ ht₂ ↦ by
      let p := isotropToUv (t₁, t₂)
      have huv1 : p.1 + p.2 = t₁ := by simp [p, isotropToUv_apply]; ring
      have huv2 : p.1 - p.2 = t₂ := by simp [p, isotropToUv_apply]; ring
      have hiff := (isIsothermalAt_isoSplitting_iff (by rw [huv1]; exact d₁ t₁ ht₁ :
          DifferentiableAt ℝ α₁ (p.1 + p.2))
        (by rw [huv2]; exact d₂ t₂ ht₂ : DifferentiableAt ℝ α₂ (p.1 - p.2))).mp
        (hiso p (isotropToUv_mem_isotropDiamond_iff.mpr ⟨ht₁, ht₂⟩))
      rwa [huv1, huv2] at hiff
    exact ⟨⟨hI₁, h₁, fun t₁ ht₁ ↦ ⟨(hpt t₁ ht₁ t₂₀ ht₂₀).1, fun h0 ↦
      (hpt t₁ ht₁ t₂₀ ht₂₀).2.2 (by simp [h0])⟩⟩, ⟨hI₂, h₂, fun t₂ ht₂ ↦
      ⟨(hpt t₁₀ ht₁₀ t₂ ht₂).2.1, fun h0 ↦ (hpt t₁₀ ht₁₀ t₂ ht₂).2.2 (by simp [h0])⟩⟩,
      fun t₁ ht₁ t₂ ht₂ ↦ (hpt t₁ ht₁ t₂ ht₂).2.2⟩
  · rintro ⟨⟨_, _, hn₁⟩, ⟨_, _, hn₂⟩, hinn⟩
    exact ⟨⟨isOpen_isotropDiamond hI₁ hI₂, contDiffOn_isoSplitting h₁ h₂, fun p hp ↦
      (isIsothermalAt_isoSplitting_iff (d₁ _ hp.1) (d₂ _ hp.2)).mpr
        ⟨(hn₁ _ hp.1).1, (hn₂ _ hp.2).1, hinn _ hp.1 _ hp.2⟩⟩, fun p hp ↦
      hypLaplacian_isoSplitting (h₁.contDiffAt (hI₁.mem_nhds hp.1))
        (h₂.contDiffAt (hI₂.mem_nhds hp.2))⟩

theorem r42Inner_deriv_secondDeriv_eq_zero {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hα : ContDiffOn ℝ 2 α I)
    (hnull : ∀ t ∈ I, r42Quad (deriv α t) = 0) {t : ℝ} (ht : t ∈ I) :
    r42Inner (deriv α t) (deriv (deriv α) t) = 0 := by
  have hd := ((hα.contDiffAt (hI.mem_nhds ht)).derivWithin (m := 1) (by norm_num)).differentiableAt
    one_ne_zero
  have hev : (fun τ ↦ r42Inner (deriv α τ) (deriv α τ)) =ᶠ[𝓝 t] fun _ ↦ 0 :=
    Filter.Eventually.mono (hI.mem_nhds ht) fun τ hτ ↦
      (r42Quad_def (deriv α τ)).symm.trans (hnull τ hτ)
  have hder := (hasDerivAt_r42Inner hd.hasDerivAt hd.hasDerivAt).deriv
  rw [hev.deriv_eq, deriv_const', r42Inner_comm (deriv (deriv α) t)] at hder
  change 0 = _ at hder; linarith

/-- Quartic reparametrization law along a null curve: `((α ∘ φ)'')² = (α'')² ∘ φ · (φ')⁴`. -/
theorem r42Quad_secondDeriv_comp {α : ℝ → Fin 4 → ℝ} {φ : ℝ → ℝ} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hα : ContDiffOn ℝ 2 α I) (hnull : ∀ t ∈ I, r42Quad (deriv α t) = 0)
    (hφ : ContDiffAt ℝ 2 φ s) (hs : φ s ∈ I) :
    r42Quad (deriv (deriv (α ∘ φ)) s) = r42Quad (deriv (deriv α) (φ s)) * deriv φ s ^ 4 := by
  have hα_at := hα.contDiffAt (hI.mem_nhds hs)
  have hfd_eq : deriv (α ∘ φ) =ᶠ[𝓝 s] fun r ↦ deriv φ r • deriv α (φ r) := by
    filter_upwards [hφ.continuousAt.eventually_mem (hI.mem_nhds hs) |>.mono fun r hr ↦
      (hα.contDiffAt (hI.mem_nhds hr)).differentiableAt two_ne_zero,
      eventually_diffAt_of_cd2 hφ] with r hra hrp
    exact (hra.hasDerivAt.scomp r hrp.hasDerivAt).deriv
  have hsm := ((diffAt_deriv_of_cd2 hφ).hasDerivAt.smul
    ((diffAt_deriv_of_cd2 hα_at).hasDerivAt.scomp s
      (hφ.differentiableAt two_ne_zero).hasDerivAt)).deriv
  change deriv (fun r ↦ deriv φ r • deriv α (φ r)) s = _ at hsm
  dsimp only [Function.comp_def] at hsm
  rw [show deriv (deriv (α ∘ φ)) s = deriv (deriv φ) s • deriv α (φ s) +
      (deriv φ s ^ 2) • deriv (deriv α) (φ s) by
    rw [hfd_eq.deriv_eq, hsm, smul_smul, sq]; module, r42Quad_def]
  simp only [r42Inner_add_left, r42Inner_add_right, r42Inner_smul_left, r42Inner_smul_right]
  have h01 := r42Inner_deriv_secondDeriv_eq_zero hI hα hnull hs
  rw [show r42Inner (deriv α (φ s)) (deriv α (φ s)) = 0 by rw [← r42Quad_def]; exact hnull (φ s) hs,
    h01, (r42Inner_comm _ _).trans h01, ← r42Quad_def]; ring

/-- Natural parameter `(2.5)`: `s(t) = ∫ τ in t₀..t, |α''(τ)²| ^ (1/4)`. -/
noncomputable def natParam (α : ℝ → Fin 4 → ℝ) (t₀ t : ℝ) : ℝ :=
  ∫ τ in t₀..t, |r42Quad (deriv (deriv α) τ)| ^ ((1 : ℝ) / 4)

theorem natParam_def (α : ℝ → Fin 4 → ℝ) (t₀ t : ℝ) :
    natParam α t₀ t = ∫ τ in t₀..t, |r42Quad (deriv (deriv α) τ)| ^ ((1 : ℝ) / 4) := rfl
@[simp] theorem natParam_self (α : ℝ → Fin 4 → ℝ) (t₀ : ℝ) : natParam α t₀ t₀ = 0 := by
  simp [natParam_def]

private lemma contDiffOn_natParamIntegrand {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hα : ContDiffOn ℝ 3 α I)
    (hnd : ∀ t ∈ I, r42Quad (deriv (deriv α) t) ≠ 0) :
    ContDiffOn ℝ 1 (fun τ ↦ |r42Quad (deriv (deriv α) τ)| ^ ((1 : ℝ) / 4)) I := by
  have hα' : ContDiffOn ℝ 2 (deriv α) I :=
    (contDiffOn_succ_iff_deriv_of_isOpen hI).mp (by rwa [show (2 : ℕ∞ω) + 1 = 3 by norm_num]) |>.2.2
  have hα'' : ContDiffOn ℝ 1 (deriv (deriv α)) I :=
    (contDiffOn_succ_iff_deriv_of_isOpen hI).mp (by rwa [show (1 : ℕ∞ω) + 1 = 2 by norm_num]) |>.2.2
  have hc : ∀ i : Fin 4, ContDiffOn ℝ 1 (fun τ ↦ deriv (deriv α) τ i) I := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) i).contDiff.comp_contDiffOn
      hα''
  have hq : ContDiffOn ℝ 1 (fun τ ↦ r42Quad (deriv (deriv α) τ)) I := by
    rw [show (fun τ ↦ r42Quad (deriv (deriv α) τ)) = fun τ ↦ -(deriv (deriv α) τ 0 ^ 2) +
        deriv (deriv α) τ 1 ^ 2 - deriv (deriv α) τ 2 ^ 2 + deriv (deriv α) τ 3 ^ 2
      by ext τ; simp]
    exact (((((hc 0).pow 2).neg.add ((hc 1).pow 2)).sub ((hc 2).pow 2)).add ((hc 3).pow 2))
  intro t ht; have hq_at := hq.contDiffAt (hI.mem_nhds ht)
  rcases ne_iff_lt_or_gt.mp (hnd t ht) with hneg | hpos
  · exact ((hq_at.neg.rpow_const_of_ne (by linarith)).congr_of_eventuallyEq (by
      filter_upwards [hq_at.continuousAt.eventually (gt_mem_nhds hneg)] with τ hτ
      rw [abs_of_neg hτ])).contDiffWithinAt
  · exact ((hq_at.rpow_const_of_ne (by linarith)).congr_of_eventuallyEq (by
      filter_upwards [hq_at.continuousAt.eventually (lt_mem_nhds hpos)] with τ hτ
      rw [abs_of_pos hτ])).contDiffWithinAt

theorem hasStrictDerivAt_natParam {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} {t₀ t : ℝ}
    (hI : IsOpen I) (hIc : IsPreconnected I) (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    (hα : ContDiffOn ℝ 3 α I) (hnd : ∀ τ ∈ I, r42Quad (deriv (deriv α) τ) ≠ 0) :
    HasStrictDerivAt (natParam α t₀) (|r42Quad (deriv (deriv α) t)| ^ ((1 : ℝ) / 4)) t := by
  have hg := (contDiffOn_natParamIntegrand hI hα hnd).continuousOn
  exact intervalIntegral.integral_hasStrictDerivAt_right
    ((hg.mono (hIc.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
    (hg.stronglyMeasurableAtFilter hI t ht) (hg.continuousAt (hI.mem_nhds ht))

/-- Existence of a `C²` orientation-preserving natural-parameter reparametrization anchored at
`t₀` (`τ 0 = t₀`). -/
theorem exists_natParam_reparam {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} {t₀ : ℝ}
    (hI : IsOpen I) (hIc : IsPreconnected I) (ht₀ : t₀ ∈ I)
    (hα3 : ContDiffOn ℝ 3 α I) (hα : IsNonDegenerateNullCurveOn α I) :
    ∃ (J : Set ℝ) (τ : ℝ → ℝ), IsOpen J ∧ IsPreconnected J ∧ (0 : ℝ) ∈ J ∧ τ 0 = t₀ ∧
      ContDiffOn ℝ 2 τ J ∧ (∀ σ ∈ J, τ σ ∈ I ∧ 0 < deriv τ σ) ∧
      IsNaturalParamOn (α ∘ τ) J := by
  let g := fun r ↦ |r42Quad (deriv (deriv α) r)| ^ ((1 : ℝ) / 4); let s := natParam α t₀
  have hg_cd := contDiffOn_natParamIntegrand hI hα3 hα.2
  have hg_pos : ∀ r ∈ I, 0 < g r := fun r hr ↦ Real.rpow_pos_of_pos (abs_pos.mpr (hα.2 r hr)) _
  have hs_str : ∀ r ∈ I, HasStrictDerivAt s (g r) r :=
    fun r hr ↦ hasStrictDerivAt_natParam hI hIc ht₀ hr hα3 hα.2
  have hs_diff : DifferentiableOn ℝ s I :=
    fun r hr ↦ (hs_str r hr).hasDerivAt.differentiableAt.differentiableWithinAt
  have hs_mono : StrictMonoOn s I :=
    strictMonoOn_of_deriv_pos hIc.ordConnected.convex hs_diff.continuousOn fun r hr ↦ by
      rw [hI.interior_eq] at hr; rw [(hs_str r hr).hasDerivAt.deriv]; exact hg_pos r hr
  let J := s '' I; let τ := _root_.Function.invFunOn s I
  have hJ_open : IsOpen J := isOpen_iff_mem_nhds.mpr fun σ ⟨r, hr, hsr⟩ ↦ by
    rw [← hsr, ← (hs_str r hr).map_nhds_eq (hg_pos r hr).ne']; exact image_mem_map (hI.mem_nhds hr)
  have hτ_in : ∀ σ ∈ J, τ σ ∈ I := fun σ ⟨r, hr, hsr⟩ ↦ _root_.Function.invFunOn_mem ⟨r, hr, hsr⟩
  have hτ_left : ∀ r ∈ I, τ (s r) = r := fun r hr ↦ hs_mono.injOn.leftInvOn_invFunOn hr
  have hτ_right : ∀ σ ∈ J, s (τ σ) = σ := fun σ ⟨r, hr, hsr⟩ ↦ hsr ▸ by rw [hτ_left r hr]
  have hτ_cont : ContinuousOn τ J := fun σ hσ ↦ by
    rw [ContinuousWithinAt]; intro U hU; rw [Filter.mem_map]
    have himg : s '' (U ∩ I) ∈ 𝓝 σ := by
      rw [← hτ_right σ hσ, ← (hs_str (τ σ) (hτ_in σ hσ)).map_nhds_eq
        (hg_pos (τ σ) (hτ_in σ hσ)).ne']
      exact image_mem_map (Filter.inter_mem hU (hI.mem_nhds (hτ_in σ hσ)))
    filter_upwards [nhdsWithin_le_nhds himg] with w hw
    rcases hw with ⟨z, ⟨hzU, hzI⟩, rfl⟩; rwa [Set.mem_preimage, hτ_left z hzI]
  have hτ_hd : ∀ σ ∈ J, HasDerivAt τ (g (τ σ))⁻¹ σ := fun σ hσ ↦
    HasDerivAt.of_local_left_inverse (hτ_cont.continuousAt (hJ_open.mem_nhds hσ))
      (hs_str (τ σ) (hτ_in σ hσ)).hasDerivAt (hg_pos (τ σ) (hτ_in σ hσ)).ne' (by
        simpa [hτ_right σ hσ] using show ∀ᶠ w in 𝓝 σ, s (τ w) = w from
          Filter.Eventually.mono (hJ_open.mem_nhds hσ) hτ_right)
  have hτ_deriv : Set.EqOn (deriv τ) (fun σ ↦ (g (τ σ))⁻¹) J := fun σ hσ ↦ (hτ_hd σ hσ).deriv
  have hτ_diff : DifferentiableOn ℝ τ J :=
    fun σ hσ ↦ (hτ_hd σ hσ).differentiableAt.differentiableWithinAt
  have hτ_pos : ∀ σ ∈ J, 0 < deriv τ σ :=
    fun σ hσ ↦ by rw [hτ_deriv hσ]; exact inv_pos.mpr (hg_pos (τ σ) (hτ_in σ hσ))
  have hτ_cd1 : ContDiffOn ℝ 1 τ J := by
    rw [← show (0 : ℕ∞ω) + 1 = 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hJ_open]
    exact ⟨hτ_diff, fun h0 ↦ absurd h0 (by simp), (contDiffOn_zero.mpr
      ((hg_cd.continuousOn.comp hτ_cont hτ_in).inv₀
        fun σ hσ ↦ (hg_pos _ (hτ_in σ hσ)).ne')).congr hτ_deriv⟩
  have hτ_cd2 : ContDiffOn ℝ 2 τ J := by
    rw [← show (1 : ℕ∞ω) + 1 = 2 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hJ_open]
    exact ⟨hτ_diff, fun h1 ↦ absurd h1 (by simp), ((hg_cd.comp hτ_cd1 hτ_in).inv
      fun σ hσ ↦ (hg_pos _ (hτ_in σ hσ)).ne').congr hτ_deriv⟩
  have hcomp_q : ∀ σ ∈ J, |r42Quad (deriv (deriv (α ∘ τ)) σ)| = 1 := fun σ hσ ↦ by
    rw [r42Quad_secondDeriv_comp hI hα.1.2.1 (fun t ht ↦ (hα.1.2.2 t ht).1)
      (hτ_cd2.contDiffAt (hJ_open.mem_nhds hσ)) (hτ_in σ hσ),
      abs_mul, abs_pow, abs_of_pos (hτ_pos σ hσ), hτ_deriv hσ,
      show (g (τ σ))⁻¹ ^ 4 = |r42Quad (deriv (deriv α) (τ σ))|⁻¹ by
        dsimp only [g]; rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num,
      mul_inv_cancel₀ (abs_ne_zero.mpr (hα.2 _ (hτ_in σ hσ)))]
  have hτ_zero : τ 0 = t₀ := by rw [← natParam_self α t₀]; exact hτ_left t₀ ht₀
  refine ⟨J, τ, hJ_open, hIc.image s hs_diff.continuousOn, ⟨t₀, ht₀, natParam_self α t₀⟩,
    hτ_zero, hτ_cd2, fun σ hσ ↦ ⟨hτ_in σ hσ, hτ_pos σ hσ⟩,
    ⟨⟨hJ_open, hα.1.2.1.comp hτ_cd2 hτ_in, fun σ hσ ↦ ?_⟩, fun σ hσ h0 ↦ ?_⟩, hcomp_q⟩
  · have hdα := (hα.1.2.1.contDiffAt (hI.mem_nhds (hτ_in σ hσ))).differentiableAt two_ne_zero
    rw [(hdα.hasDerivAt.scomp σ (hτ_hd σ hσ)).deriv.trans
        (congrArg (· • deriv α (τ σ)) (hτ_deriv hσ).symm),
      r42Quad_smul, (hα.1.2.2 _ (hτ_in σ hσ)).1, mul_zero]
    exact ⟨rfl, smul_ne_zero (hτ_pos σ hσ).ne' (hα.1.2.2 _ (hτ_in σ hσ)).2⟩
  · have h1 := hcomp_q σ hσ; rw [h0, abs_zero] at h1; exact zero_ne_one h1

/-- Uniqueness of the natural parameter `(2.5)` up to `t = ±s + c`. -/
theorem eq_add_or_neg_add_of_isNaturalParamOn {α : ℝ → Fin 4 → ℝ} {φ : ℝ → ℝ}
    {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J) (hJc : IsPreconnected J)
    (hα : IsNaturalParamOn α I) (hφ : ContDiffOn ℝ 2 φ J) (hφI : ∀ s ∈ J, φ s ∈ I)
    (hcomp : IsNaturalParamOn (α ∘ φ) J) :
    (∃ c : ℝ, ∀ s ∈ J, φ s = s + c) ∨ (∃ c : ℝ, ∀ s ∈ J, φ s = -s + c) := by
  by_cases hJne : J.Nonempty
  swap; · exact Or.inl ⟨0, fun s hs ↦ False.elim (hJne ⟨s, hs⟩)⟩
  have hderiv_pm : ∀ s ∈ J, deriv φ s = 1 ∨ deriv φ s = -1 := fun s hs ↦ by
    have h1 := hcomp.2 s hs
    rw [r42Quad_secondDeriv_comp hI hα.1.1.2.1 (fun t ht ↦ (hα.1.1.2.2 t ht).1)
        (hφ.contDiffAt (hJ.mem_nhds hs)) (hφI s hs),
      abs_mul, hα.2 (φ s) (hφI s hs), one_mul, abs_pow] at h1
    exact (abs_eq zero_le_one).mp
      ((pow_left_inj₀ (abs_nonneg _) zero_le_one (n := 4) (by norm_num)).mp (by simpa using h1))
  have hd_cd : ContinuousOn (deriv φ) J := by
    rw [← show (1 : ℕ∞ω) + 1 = 2 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hJ] at hφ
    exact hφ.2.2.continuousOn
  have hconst_sign : (∀ s ∈ J, deriv φ s = 1) ∨ (∀ s ∈ J, deriv φ s = -1) := by
    by_cases h1 : ∃ s₁ ∈ J, deriv φ s₁ = 1
    · left; obtain ⟨s₁, hs₁, hs1_eq⟩ := h1; intro s₂ hs₂
      refine (hderiv_pm s₂ hs₂).resolve_right fun hneg ↦ ?_
      obtain ⟨s₀, hs₀_mem, hs₀⟩ := intermediate_value_uIcc
        (hd_cd.mono (hJc.ordConnected.uIcc_subset hs₂ hs₁))
        (by rw [hneg, hs1_eq]; exact Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩) :
          (0 : ℝ) ∈ Set.uIcc (deriv φ s₂) (deriv φ s₁))
      rcases hderiv_pm s₀ (hJc.ordConnected.uIcc_subset hs₂ hs₁ hs₀_mem) with hp | hn <;> linarith
    · right; exact fun s hs ↦ (hderiv_pm s hs).resolve_left fun hpos ↦ h1 ⟨s, hs, hpos⟩
  obtain ⟨s₀, hs₀⟩ := hJne
  have hdiff : ∀ (k : ℝ), (∀ s ∈ J, deriv φ s = k) → ∃ c : ℝ, ∀ s ∈ J, φ s = k * s + c :=
    fun k hk ↦ ⟨φ s₀ - k * s₀, fun s hs ↦ by
      have hd : DifferentiableOn ℝ (fun r ↦ φ r - k * r) J := fun r hr ↦
        ((hφ.contDiffAt (hJ.mem_nhds hr)).differentiableAt two_ne_zero).sub
          (differentiableAt_id.const_mul k) |>.differentiableWithinAt
      have hconst := hJ.is_const_of_deriv_eq_zero hJc hd (fun r hr ↦ by
        have hdr : HasDerivAt (fun r ↦ φ r - k * r) (deriv φ r - k) r :=
          ((hφ.contDiffAt (hJ.mem_nhds hr)).differentiableAt two_ne_zero).hasDerivAt.sub
            (by simpa using (hasDerivAt_id r).const_mul k)
        rw [hdr.deriv, hk r hr, sub_self]; rfl) hs hs₀
      linarith⟩
  rcases hconst_sign with hpos | hneg
  · left; obtain ⟨c, hc⟩ := hdiff 1 hpos; exact ⟨c, fun s hs ↦ by simpa using hc s hs⟩
  · right; obtain ⟨c, hc⟩ := hdiff (-1) hneg; exact ⟨c, fun s hs ↦ by linarith [hc s hs]⟩

end NullCurves


end Papers.arxiv_2108_00585
