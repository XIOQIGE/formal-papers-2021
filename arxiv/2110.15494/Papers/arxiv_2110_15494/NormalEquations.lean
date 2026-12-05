module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William W Symes, "Error bounds for extended
   source inversion applied to an acoustic transmission inverse problem", arXiv:2110.15494,
   https://arxiv.org/abs/2110.15494, DOI: https://doi.org/10.1088/1361-6420/ac8cac. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15494.Setup
import Mathlib.MeasureTheory.Group.Integral

/-!
# Normal Equations and Variable Projection Reduction (`arXiv:2110.15494`)

Formalization of Section 4a (`paper.ltx`, lines 402–640) of
William W. Symes, *Error Bounds for Extended Source Inversion applied to an Acoustic Transmission
Inverse Problem* (`arXiv:2110.15494`):
- normal operator `F[m]^T F[m] + α² A^T A` (`normalOp`), self-adjointness, energy identity, and
  pointwise multiplier formula for `A = multOp a`;
- closed-form normal solution `w_α[m; d]` (`normalSol`), unconditional `L∞` gain multiplier
  (`normalGainFun`, `normalGainLInfty`), pointwise formula, and continuity
  with respect to slowness `m`;
- coercivity, explicit `ContinuousLinearEquiv` invertibility (`normalOpEquiv`, `IsUnit`,
  `Function.Bijective`, `IsCoercive`), existence and uniqueness of normal-equation solutions, and
  the noise-free formula (`\label{thm:norminvexp}` Items 1–3);
- quadratic completion and Variable Projection equivalence between local minimizers of `J_α` and
  `\tilde{J}_α`, with counterexample at `α = 0`
  (`normInv_zero_alpha_false`);
- explicit integral representations of `e[m, w_α[m; d]; d]`, `g[w_α[m; d]; d]`, and
  `\tilde{J}_α[m; d]` with verified `IntegrableOn` hypotheses.

## Main declarations

- **Normal operator**: `normalOp`, `normalOp_def`, `normalOp_apply`,
  `inner_normalOp_left_eq_right`, `adjoint_normalOp`, `inner_normalOp_self`,
  `normalOp_eq_intervalCutoffL_add`, `normalOp_multOp_eq`, `coeFn_normalOp_multOp`.
- **Normal solution**: `normalGainFun`, `abs_normalGainFun_le`, `memLp_normalGainFun`,
  `normalGainLInfty`, `normalSol`, `normalSol_def`, `coeFn_normalSol`,
  `continuous_normalSol_slowness`.
- **Coercivity & invertibility**: `coercive_normalOp`, `isCoercive_normalOp`, `normalOpEquiv`,
  `normalOp_isUnit`, `bijective_normalOp`, `injective_normalOp`, `surjective_normalOp`,
  `normalOp_normalSol_eq`, `eq_normalSol_of_normalOp_eq`, `existsUnique_normalOp_eq`,
  `coeFn_normalSol_noiseFree`.
- **Variable Projection & errata**: `extObj_eq_add_of_normalOp_eq`,
  `extObj_eq_extObj_normalSol_add`, `extObj_normalSol_le`, `vpmObj_eq_extObj_normalSol`,
  `eq_normalSol_of_extObj_le`, `unique_minimizer_extObj`, `isLocalMin_extObj_iff_vpmObj`,
  `isLocalMinOn_extObj_iff_vpmObj`, `normInv_zero_alpha_false`.
- **Explicit integrals**: `tMin_lt_tMax_of_data_ne_zero`, `coeFn_forwardOp_normalSol`,
  `coeFn_multOp_normalSol`, `integrableOn_relError_normalSol`, `integrableOn_extPenalty_normalSol`,
  `integrableOn_vpmObj_integrand`, `relError_normalSol_eq_setIntegral`,
  `extPenalty_normalSol_eq_setIntegral`, `vpmObj_eq_setIntegral`, `relError_normalSol_eq`,
  `extPenalty_normalSol_eq`, `vpmObj_eq_integral`.

## Source correspondence

`paper.ltx`:
- `\label{eqn:norm}` (ll. 412–415): `normalOp`, `normalOp_normalSol_eq`.
- `\label{eqn:norm1}`, `\label{eqn:norm2}` (ll. 444–455): `normalOp_eq_intervalCutoffL_add`,
  `normalOp_multOp_eq`, `coeFn_normalOp_multOp`.
- `\label{thm:norminvexp}` Item 1 (ll. 465–483): `coercive_normalOp`, `isCoercive_normalOp`,
  `normalOpEquiv`, `normalOp_isUnit`, `bijective_normalOp`.
- `\label{thm:norminvexp}` Item 2, `\label{eqn:normsol}` (ll. 484–496): `normalSol`,
  `coeFn_normalSol`, `normalOp_normalSol_eq`, `eq_normalSol_of_normalOp_eq`,
  `existsUnique_normalOp_eq`.
- `\label{thm:norminvexp}` Item 3, `\label{eqn:solnonoise}` (ll. 497–502):
  `coeFn_normalSol_noiseFree`.
- `\label{thm:norminv}`, `\label{eqn:redexp1}` (ll. 546–567): `extObj_eq_extObj_normalSol_add`,
  `vpmObj_eq_extObj_normalSol`, `unique_minimizer_extObj`, `isLocalMin_extObj_iff_vpmObj`,
  `isLocalMinOn_extObj_iff_vpmObj`.
- `\label{thm:epjgen}`,
  `\label{eqn:expjgen}` (ll. 585–604): `relError_normalSol_eq`, `extPenalty_normalSol_eq`,
  `vpmObj_eq_integral`.

## Formalization Notes

- `paper.ltx`, ll. 546–567: omits `α > 0`
  (while appealing to `\label{thm:norminvexp}`, which assumes `α > 0`). When `α = 0` (even with
  `d ≠ 0`), uniqueness of the normal-equation solution and `w = w_α[m; d]` fail
  (`normInv_zero_alpha_false`). Formalized with explicit `0 < alpha` (and standing `d ≠ 0` guard).
- `paper.ltx`, l. 516: prints `min{(4πr)², ...}` inside the
  coercivity bound of `\label{thm:norminvexp}`, a typo for `(4πr)⁻²` (`coercive_normalOp`).
- `paper.ltx`, ll. 595, 625: prints
  `p[m, w_α[m, d]; d]` for `g[w_α[m; d]; d]` (`extPenalty`).
- Generality: `0 < λ_max` and `a ≥ 0` everywhere are redundant in `\label{thm:norminvexp}` and
  `\label{thm:norminv}` once `C > 0` and `C ≤ a(t)` for `|t| ≥ λ_max`; `\label{thm:epjgen}` only
  needs `0 < r` and `d ≠ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_15494

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### 1. Normal Operator and Normal Equation -/

/-- Normal operator `N_α[m] = F[m]^T F[m] + α² A^T A` on `L²(ℝ)`. -/
def normalOp (tMin tMax r : ℝ)
    (A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) (alpha m : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (forwardAdjointOp tMin tMax r m).comp (forwardOp tMin tMax r m) +
    alpha ^ 2 • ((ContinuousLinearMap.adjoint A).comp A)

theorem normalOp_def (tMin tMax r : ℝ)
    (A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) (alpha m : ℝ) :
    normalOp tMin tMax r A alpha m =
      (forwardAdjointOp tMin tMax r m).comp (forwardOp tMin tMax r m) +
        alpha ^ 2 • ((ContinuousLinearMap.adjoint A).comp A) := by rfl

theorem normalOp_apply (tMin tMax r : ℝ)
    (A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (alpha m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    normalOp tMin tMax r A alpha m w =
      forwardAdjointOp tMin tMax r m (forwardOp tMin tMax r m w) +
        alpha ^ 2 • ContinuousLinearMap.adjoint A (A w) := by rfl

/-- Symmetry of `normalOp` with respect to the `L²(ℝ)` inner product. -/
theorem inner_normalOp_left_eq_right (tMin tMax r : ℝ)
    (A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (alpha m : ℝ) (u v : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪normalOp tMin tMax r A alpha m u, v⟫_ℝ = ⟪u, normalOp tMin tMax r A alpha m v⟫_ℝ := by
  rw [normalOp_apply, normalOp_apply, inner_add_left, inner_add_right]
  have hf :
      ⟪forwardAdjointOp tMin tMax r m (forwardOp tMin tMax r m u), v⟫_ℝ =
        ⟪u, forwardAdjointOp tMin tMax r m (forwardOp tMin tMax r m v)⟫_ℝ := by
    rw [real_inner_comm, ← inner_forwardOp_eq_inner_forwardAdjointOp, real_inner_comm,
      inner_forwardOp_eq_inner_forwardAdjointOp]
  have hA :
      ⟪alpha ^ 2 • ContinuousLinearMap.adjoint A (A u), v⟫_ℝ =
        ⟪u, alpha ^ 2 • ContinuousLinearMap.adjoint A (A v)⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.adjoint_inner_right]
  rw [hf, hA]

@[simp]
theorem adjoint_normalOp (tMin tMax r : ℝ)
    (A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) (alpha m : ℝ) :
    ContinuousLinearMap.adjoint (normalOp tMin tMax r A alpha m) =
      normalOp tMin tMax r A alpha m :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v ↦
    inner_normalOp_left_eq_right tMin tMax r A alpha m u v).symm

/-- Energy identity `⟪N_α[m] w, w⟫_ℝ = ‖F[m] w‖² + α² ‖A w‖²`. -/
theorem inner_normalOp_self (tMin tMax r : ℝ)
    (A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (alpha m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪normalOp tMin tMax r A alpha m w, w⟫_ℝ =
      ‖forwardOp tMin tMax r m w‖ ^ 2 + alpha ^ 2 * ‖A w‖ ^ 2 := by
  rw [normalOp_apply, inner_add_left, real_inner_smul_left, real_inner_comm,
    ← inner_forwardOp_eq_inner_forwardAdjointOp, real_inner_self_eq_norm_sq,
    ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- Normal operator identity `N_α[m] = (4πr)⁻² 1_{[tMin - mr, tMax - mr]} + α² A^T A`. -/
theorem normalOp_eq_intervalCutoffL_add {tMin tMax r : ℝ} (hr : 0 < r)
    (A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) (alpha m : ℝ) :
    normalOp tMin tMax r A alpha m =
      ((4 * Real.pi * r)⁻¹ ^ 2) • intervalCutoffL (tMin - m * r) (tMax - m * r) +
        alpha ^ 2 • ((ContinuousLinearMap.adjoint A).comp A) := by
  ext w
  rw [normalOp_apply, add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
    forwardAdjointOp_comp_forwardOp hr]

/-- Normal operator identity specialized to `A = multOp a`. -/
theorem normalOp_multOp_eq {tMin tMax r : ℝ} (hr : 0 < r)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ) :
    normalOp tMin tMax r (multOp a) alpha m =
      ((4 * Real.pi * r)⁻¹ ^ 2) • intervalCutoffL (tMin - m * r) (tMax - m * r) +
        alpha ^ 2 • ((multOp a).comp (multOp a)) := by
  rw [normalOp_eq_intervalCutoffL_add hr, adjoint_multOp]

/-- Pointwise a.e. formula for `N_α[m] w` when `A = multOp a`. -/
theorem coeFn_normalOp_multOp {tMin tMax r : ℝ} (hr : 0 < r)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    (normalOp tMin tMax r (multOp a) alpha m w : ℝ → ℝ) =ᵐ[volume]
      fun t ↦
        ((if t ∈ Set.Icc (tMin - m * r) (tMax - m * r) then (4 * Real.pi * r)⁻¹ ^ 2 else 0) +
          alpha ^ 2 * a t ^ 2) * w t := by
  have hf := coeFn_forwardAdjointOp_comp_forwardOp (tMin := tMin) (tMax := tMax) hr m w
  have ha :
      ((alpha ^ 2 • ContinuousLinearMap.adjoint (multOp a) (multOp a w) :
          Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
        fun t ↦ alpha ^ 2 * a t ^ 2 * w t := by
    rw [adjoint_multOp]
    filter_upwards [Lp.coeFn_smul (alpha ^ 2) (multOp a (multOp a w)),
      coeFn_multOp a (multOp a w), coeFn_multOp a w] with t hs hm1 hm2
    rw [hs, Pi.smul_apply, smul_eq_mul, hm1, hm2]
    ring
  rw [normalOp_apply]
  filter_upwards [Lp.coeFn_add (forwardAdjointOp tMin tMax r m (forwardOp tMin tMax r m w))
    (alpha ^ 2 • ContinuousLinearMap.adjoint (multOp a) (multOp a w)), hf, ha] with t hadd hft hat
  rw [hadd, Pi.add_apply, hft, hat]
  by_cases htm : t ∈ Set.Icc (tMin - m * r) (tMax - m * r)
  · simp only [htm, ↓reduceIte]; ring
  · simp [htm]

/-! ### 2. Closed-Form Normal Solution `w_α[m; d]` -/

/-- Pointwise gain factor `(4πr)⁻¹ ((4πr)⁻² + α² a(t)²)⁻¹` for the normal solution. -/
def normalGainFun (r : ℝ) (a : ℝ → ℝ) (alpha t : ℝ) : ℝ :=
  (4 * Real.pi * r)⁻¹ * ((4 * Real.pi * r)⁻¹ ^ 2 + alpha ^ 2 * a t ^ 2)⁻¹

theorem normalGainFun_def (r : ℝ) (a : ℝ → ℝ) (alpha t : ℝ) :
    normalGainFun r a alpha t =
      (4 * Real.pi * r)⁻¹ * ((4 * Real.pi * r)⁻¹ ^ 2 + alpha ^ 2 * a t ^ 2)⁻¹ := by rfl

/-- Unconditional pointwise bound `|normalGainFun r a alpha t| ≤ |4πr|` across all `r, α, a, t`. -/
theorem abs_normalGainFun_le (r : ℝ) (a : ℝ → ℝ) (alpha t : ℝ) :
    |normalGainFun r a alpha t| ≤ |4 * Real.pi * r| := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [normalGainFun_def]
  · let c : ℝ := (4 * Real.pi * r)⁻¹
    have hc_ne : c ≠ 0 := inv_ne_zero (mul_ne_zero (by positivity) hr)
    have hc_sq : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
    have hden : c ^ 2 ≤ c ^ 2 + alpha ^ 2 * a t ^ 2 := le_add_of_nonneg_right (by positivity)
    rw [normalGainFun_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hc_sq.le.trans hden))]
    calc
      |c| * (c ^ 2 + alpha ^ 2 * a t ^ 2)⁻¹ ≤ |c| * (c ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hc_sq hden) (abs_nonneg c)
      _ = |4 * Real.pi * r| := by
        rw [← sq_abs, sq, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hc_ne),
          one_mul, abs_inv, inv_inv]

/-- `normalGainFun r a alpha` belongs unconditionally to `L∞(ℝ)` for any `a ∈ L∞(ℝ)`. -/
theorem memLp_normalGainFun (r : ℝ) (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha : ℝ) :
    MemLp (normalGainFun r a alpha) ⊤ (volume : Measure ℝ) := by
  have ha : AEMeasurable (a : ℝ → ℝ) (volume : Measure ℝ) :=
    (Lp.aestronglyMeasurable a).aemeasurable
  have hmeas : AEStronglyMeasurable (normalGainFun r a alpha) (volume : Measure ℝ) :=
    (by fun_prop : AEMeasurable
      (fun t ↦ (4 * Real.pi * r)⁻¹ * ((4 * Real.pi * r)⁻¹ ^ 2 + alpha ^ 2 * a t ^ 2)⁻¹)
      (volume : Measure ℝ)).aestronglyMeasurable
  refine memLp_top_of_bound hmeas |4 * Real.pi * r| (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_normalGainFun_le r a alpha t

/-- The normal-solution gain multiplier as an element of `L∞(ℝ)`. -/
def normalGainLInfty (r : ℝ) (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha : ℝ) :
    Lp ℝ ⊤ (volume : Measure ℝ) :=
  (memLp_normalGainFun r a alpha).toLp (normalGainFun r a alpha)

theorem normalGainLInfty_def (r : ℝ) (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha : ℝ) :
    normalGainLInfty r a alpha =
      (memLp_normalGainFun r a alpha).toLp (normalGainFun r a alpha) := by rfl

/-- Almost-everywhere equality between `normalGainLInfty` and `normalGainFun`. -/
theorem coeFn_normalGainLInfty (r : ℝ) (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha : ℝ) :
    (normalGainLInfty r a alpha : ℝ → ℝ) =ᵐ[volume] normalGainFun r a alpha :=
  (memLp_normalGainFun r a alpha).coeFn_toLp

/-- `L∞` norm bound `‖normalGainLInfty r a alpha‖ ≤ |4πr|`. -/
theorem norm_normalGainLInfty_le (r : ℝ) (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha : ℝ) :
    ‖normalGainLInfty r a alpha‖ ≤ |4 * Real.pi * r| := by
  refine Lp.norm_top_le_of_ae_bound (abs_nonneg _) ?_
  filter_upwards [coeFn_normalGainLInfty r a alpha] with t ht
  rw [ht, Real.norm_eq_abs]
  exact abs_normalGainFun_le r a alpha t

private def trExtData (tMin tMax r m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  Measure.translateLp (volume : Measure ℝ) 2 (m * r)
    ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_univ (μ := (volume : Measure ℝ))))
      (TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure ℝ) measurableSet_Icc.nullMeasurableSet
        (Set.subset_univ _) d))

private lemma coeFn_trExtData (tMin tMax r m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    (trExtData tMin tMax r m d : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ (Set.Icc tMin tMax).indicator d (t + m * r) := by
  let ext := TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure ℝ) measurableSet_Icc.nullMeasurableSet
    (Set.subset_univ _) d
  let cst := TauCeti.castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_univ (μ := (volume : Measure ℝ))) ext
  have hext : (ext : ℝ → ℝ) =ᵐ[volume] (Set.Icc tMin tMax).indicator d := by
    simpa only [Measure.restrict_univ] using
      TauCeti.coeFn_extendByZeroLpₗᵢ ℝ measurableSet_Icc.nullMeasurableSet (Set.subset_univ _) d
  have hcst : (cst : ℝ → ℝ) =ᵐ[volume] (Set.Icc tMin tMax).indicator d :=
    (Filter.EventuallyEq.of_eq (funext fun t ↦ TauCeti.coeFn_castLpₗᵢ _ ext t)).trans hext
  have htr := (measurePreserving_add_right (volume : Measure ℝ)
    (m * r)).quasiMeasurePreserving.ae_eq_comp hcst
  exact (Measure.coeFn_translateLp (m * r) cst).trans (by simpa only [Function.comp_def] using htr)

private lemma norm_trExtData (tMin tMax r m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    ‖trExtData tMin tMax r m d‖ = ‖d‖ := by
  dsimp only [trExtData]; rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    LinearIsometry.norm_map]

/-- Closed-form normal solution `w_α[m; d] ∈ L²(ℝ)`. -/
def normalSol (tMin tMax r : ℝ) (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  multOp (normalGainLInfty r a alpha) (trExtData tMin tMax r m d)

theorem normalSol_def (tMin tMax r : ℝ) (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    normalSol tMin tMax r a alpha m d =
      multOp (normalGainLInfty r a alpha)
        (Measure.translateLp (volume : Measure ℝ) 2 (m * r)
          ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_univ (μ := (volume : Measure ℝ))))
            (TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure ℝ) measurableSet_Icc.nullMeasurableSet
              (Set.subset_univ _) d))) := by rfl

/-- Pointwise a.e. formula for `w_α[m; d]` on `ℝ`. -/
theorem coeFn_normalSol {tMin tMax r : ℝ} (hr : 0 < r) (a : Lp ℝ ⊤ (volume : Measure ℝ))
    (alpha m : ℝ) (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    (normalSol tMin tMax r a alpha m d : ℝ → ℝ) =ᵐ[volume]
      fun t ↦
        if t ∈ Set.Icc (tMin - m * r) (tMax - m * r)
        then ((4 * Real.pi * r)⁻¹ ^ 2 + alpha ^ 2 * a t ^ 2)⁻¹ * (4 * Real.pi * r)⁻¹ *
          d (t + m * r)
        else 0 := by
  dsimp only [normalSol]
  filter_upwards [coeFn_multOp (normalGainLInfty r a alpha) (trExtData tMin tMax r m d),
    coeFn_normalGainLInfty r a alpha, coeFn_trExtData tMin tMax r m d] with t hm hg ht
  rw [hm, hg, ht, normalGainFun_def]
  by_cases htm : t ∈ Set.Icc (tMin - m * r) (tMax - m * r)
  · have hts : t + m * r ∈ Set.Icc tMin tMax := ⟨by linarith [htm.1], by linarith [htm.2]⟩
    have hpi : 4 * Real.pi * r ≠ 0 := by positivity
    have hden : (4 * Real.pi * r)⁻¹ ^ 2 + alpha ^ 2 * a t ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (inv_ne_zero hpi)) (by positivity)).ne'
    simp only [htm, ↓reduceIte, Set.indicator_of_mem hts]; field_simp [hpi, hden]
  · have hts : t + m * r ∉ Set.Icc tMin tMax := fun h ↦ htm ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [htm, hts]

/-- Continuity of `m ↦ w_α[m; d]` in `L²(ℝ)` (`Measure.continuous_translateLp`). -/
theorem continuous_normalSol_slowness (tMin tMax r : ℝ) (a : Lp ℝ ⊤ (volume : Measure ℝ))
    (alpha : ℝ) (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    Continuous fun m ↦ normalSol tMin tMax r a alpha m d := by
  let cst := (TauCeti.castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_univ (μ := (volume : Measure ℝ))))
    (TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure ℝ) measurableSet_Icc.nullMeasurableSet
      (Set.subset_univ _) d)
  have htr : Continuous fun m : ℝ ↦ Measure.translateLp (volume : Measure ℝ) 2 (m * r) cst :=
    (Measure.continuous_translateLp (by norm_num) cst).comp (continuous_id.mul continuous_const)
  exact (multOp (normalGainLInfty r a alpha)).continuous.comp htr

@[simp]
theorem normalSol_zero (tMin tMax r : ℝ) (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ) :
    normalSol tMin tMax r a alpha m 0 = 0 := by
  dsimp only [normalSol, trExtData]; simp only [map_zero]

/-- Additivity of `d ↦ w_α[m; d]`. -/
theorem normalSol_add (tMin tMax r : ℝ) (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d₁ d₂ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    normalSol tMin tMax r a alpha m (d₁ + d₂) =
      normalSol tMin tMax r a alpha m d₁ + normalSol tMin tMax r a alpha m d₂ := by
  dsimp only [normalSol, trExtData]; simp only [map_add]

/-- Subtracting data traces commutes with `d ↦ w_α[m; d]`. -/
theorem normalSol_sub (tMin tMax r : ℝ) (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d₁ d₂ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    normalSol tMin tMax r a alpha m (d₁ - d₂) =
      normalSol tMin tMax r a alpha m d₁ - normalSol tMin tMax r a alpha m d₂ := by
  dsimp only [normalSol, trExtData]; simp only [map_sub]

/-- Homogeneity of `d ↦ w_α[m; d]` under scalar multiplication. -/
theorem normalSol_smul (tMin tMax r : ℝ) (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m c : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    normalSol tMin tMax r a alpha m (c • d) = c • normalSol tMin tMax r a alpha m d := by
  dsimp only [normalSol, trExtData]; simp only [map_smul]

/-- Operator norm bound `‖w_α[m; d]‖ ≤ |4πr| * ‖d‖`. -/
theorem norm_normalSol_le (tMin tMax r : ℝ) (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    ‖normalSol tMin tMax r a alpha m d‖ ≤ |4 * Real.pi * r| * ‖d‖ := by
  dsimp only [normalSol]
  calc
    ‖multOp (normalGainLInfty r a alpha) (trExtData tMin tMax r m d)‖ ≤
        ‖normalGainLInfty r a alpha‖ * ‖trExtData tMin tMax r m d‖ := norm_multOp_apply_le _ _
    _ ≤ |4 * Real.pi * r| * ‖d‖ := by
      rw [norm_trExtData]; gcongr; exact norm_normalGainLInfty_le r a alpha

/-! ### 3. Coercivity and Invertibility of `N_α[m]` -/

private def normalOpSymbol (tMin tMax r : ℝ) (a : ℝ → ℝ) (alpha m t : ℝ) : ℝ :=
  (if t ∈ Set.Icc (tMin - m * r) (tMax - m * r) then (4 * Real.pi * r)⁻¹ ^ 2 else 0) +
    alpha ^ 2 * a t ^ 2

private lemma ae_le_normalOpSymbol {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 ≤ r) (hm : m ∈ Set.Icc mMin mMax) (hC : 0 ≤ C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t) :
    ∀ᵐ t ∂volume,
      min ((4 * Real.pi * r)⁻¹ ^ 2) (alpha ^ 2 * C ^ 2) ≤
        normalOpSymbol tMin tMax r a alpha m t := by
  have hsub := Icc_neg_lamMax_subset_shift_of_fullRecordCondition hrec hr hm
  filter_upwards [ha_bdd] with t ht
  dsimp only [normalOpSymbol]
  rcases le_or_gt |t| lamMax with hle | hgt
  · have hmem : t ∈ Set.Icc (tMin - m * r) (tMax - m * r) := hsub (abs_le.mp hle)
    simp only [hmem, ↓reduceIte]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity))
  · have hCa : C ≤ a t := ht hgt.le
    have hmul : alpha ^ 2 * C ^ 2 ≤ alpha ^ 2 * a t ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg alpha)
    have hif_nonneg :
        0 ≤ if t ∈ Set.Icc (tMin - m * r) (tMax - m * r) then (4 * Real.pi * r)⁻¹ ^ 2 else 0 := by
      split_ifs <;> positivity
    exact (min_le_right _ _).trans (le_add_of_nonneg_of_le hif_nonneg hmul)

/-- Explicit quadratic coercivity of `N_α[m]` for `A = multOp a`. -/
theorem coercive_normalOp {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (hC : 0 ≤ C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t)
    (w : Lp ℝ 2 (volume : Measure ℝ)) :
    min ((4 * Real.pi * r)⁻¹ ^ 2) (alpha ^ 2 * C ^ 2) * ‖w‖ ^ 2 ≤
      ⟪normalOp tMin tMax r (multOp a) alpha m w, w⟫_ℝ := by
  let c : ℝ := min ((4 * Real.pi * r)⁻¹ ^ 2) (alpha ^ 2 * C ^ 2)
  have hnorm_int : ∫ t, c * w t ^ 2 ∂volume = c * ‖w‖ ^ 2 := by
    rw [integral_const_mul, ← Lp.integral_norm_sq_eq_norm_sq w]
    refine congrArg (c * ·) (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_))
    dsimp only
    rw [Real.norm_eq_abs, sq_abs]
  have hinner_int :
      ⟪normalOp tMin tMax r (multOp a) alpha m w, w⟫_ℝ =
        ∫ t, normalOpSymbol tMin tMax r a alpha m t * w t ^ 2 ∂volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_normalOp_multOp (tMin := tMin) (tMax := tMax) hr a alpha m w] with t ht
    simp only [RCLike.inner_apply, conj_trivial, ht, normalOpSymbol]; ring
  have hintL : Integrable (fun t ↦ c * w t ^ 2) (volume : Measure ℝ) :=
    (((Lp.memLp w).integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (Filter.Eventually.of_forall fun t ↦ by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs])).const_mul c
  have hintR :
      Integrable (fun t ↦ normalOpSymbol tMin tMax r a alpha m t * w t ^ 2)
        (volume : Measure ℝ) := by
    refine (L2.integrable_inner (normalOp tMin tMax r (multOp a) alpha m w) w).congr ?_
    filter_upwards [coeFn_normalOp_multOp (tMin := tMin) (tMax := tMax) hr a alpha m w] with t ht
    simp only [RCLike.inner_apply, conj_trivial, ht, normalOpSymbol]; ring
  rw [← hnorm_int, hinner_int]
  refine integral_mono_ae hintL hintR ?_
  filter_upwards [ae_le_normalOpSymbol hrec hr.le hm hC ha_bdd] with t ht
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

/-- `IsCoercive` bilinear form for `N_α[m]` with `A = multOp a` (`\label{thm:norminvexp}`
Item 1). -/
theorem isCoercive_normalOp {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t) :
    IsCoercive ((innerSL ℝ).bilinearComp
      (normalOp tMin tMax r (multOp a) alpha m)
      (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure ℝ)))) := by
  have hc_pos : 0 < min ((4 * Real.pi * r)⁻¹ ^ 2) (alpha ^ 2 * C ^ 2) :=
    lt_min (sq_pos_of_ne_zero (inv_ne_zero (by positivity))) (by positivity)
  refine ⟨min ((4 * Real.pi * r)⁻¹ ^ 2) (alpha ^ 2 * C ^ 2), hc_pos, fun w ↦ ?_⟩
  simp only [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply]
  rw [mul_assoc, ← sq]
  exact coercive_normalOp hrec hr hm hC.le ha_bdd w

private lemma memLp_inv_normalOpSymbol {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t) :
    MemLp (fun t ↦ (normalOpSymbol tMin tMax r a alpha m t)⁻¹) ⊤ (volume : Measure ℝ) := by
  let c : ℝ := min ((4 * Real.pi * r)⁻¹ ^ 2) (alpha ^ 2 * C ^ 2)
  have hc_pos : 0 < c := lt_min (sq_pos_of_ne_zero (inv_ne_zero (by positivity))) (by positivity)
  have hsym_meas : AEStronglyMeasurable
      (fun t ↦ (normalOpSymbol tMin tMax r a alpha m t)⁻¹) (volume : Measure ℝ) := by
    have heq : (fun t ↦ (normalOpSymbol tMin tMax r a alpha m t)⁻¹) =
        fun t ↦ ((Set.Icc (tMin - m * r) (tMax - m * r)).indicator
          (fun _ : ℝ ↦ (4 * Real.pi * r)⁻¹ ^ 2) t + alpha ^ 2 * a t ^ 2)⁻¹ := by
      ext t; simp [normalOpSymbol, Set.indicator]
    rw [heq]
    have ha : AEMeasurable (a : ℝ → ℝ) (volume : Measure ℝ) :=
      (Lp.aestronglyMeasurable a).aemeasurable
    have hind : AEMeasurable
        (fun t ↦ (Set.Icc (tMin - m * r) (tMax - m * r)).indicator
          (fun _ : ℝ ↦ (4 * Real.pi * r)⁻¹ ^ 2) t) (volume : Measure ℝ) :=
      (measurable_const.indicator measurableSet_Icc).aemeasurable
    exact (by fun_prop : AEMeasurable
      (fun t ↦ ((Set.Icc (tMin - m * r) (tMax - m * r)).indicator
        (fun _ : ℝ ↦ (4 * Real.pi * r)⁻¹ ^ 2) t + alpha ^ 2 * a t ^ 2)⁻¹)
      (volume : Measure ℝ)).aestronglyMeasurable
  refine memLp_top_of_bound hsym_meas c⁻¹ ?_
  filter_upwards [ae_le_normalOpSymbol hrec hr.le hm hC.le ha_bdd] with t ht
  have hpos : 0 < normalOpSymbol tMin tMax r a alpha m t := hc_pos.trans_le ht
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact inv_anti₀ hc_pos ht

private def normalOpInvCLM {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  multOp ((memLp_inv_normalOpSymbol hrec hr hm halpha hC ha_bdd).toLp
    (fun t ↦ (normalOpSymbol tMin tMax r a alpha m t)⁻¹))

private lemma normalOpInvCLM_comp_normalOp {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t)
    (w : Lp ℝ 2 (volume : Measure ℝ)) :
    normalOpInvCLM hrec hr hm halpha hC ha_bdd
        (normalOp tMin tMax r (multOp a) alpha m w) = w := by
  let invL := (memLp_inv_normalOpSymbol hrec hr hm halpha hC ha_bdd).toLp
    (fun t ↦ (normalOpSymbol tMin tMax r a alpha m t)⁻¹)
  have hc_pos : 0 < min ((4 * Real.pi * r)⁻¹ ^ 2) (alpha ^ 2 * C ^ 2) :=
    lt_min (sq_pos_of_ne_zero (inv_ne_zero (by positivity))) (by positivity)
  change multOp invL (normalOp tMin tMax r (multOp a) alpha m w) = w
  refine Lp.ext ?_
  filter_upwards [coeFn_multOp invL (normalOp tMin tMax r (multOp a) alpha m w),
    (memLp_inv_normalOpSymbol hrec hr hm halpha hC ha_bdd).coeFn_toLp,
    coeFn_normalOp_multOp hr a alpha m w,
    ae_le_normalOpSymbol hrec hr.le hm hC.le ha_bdd] with t hm1 hi hn hle
  have hne : normalOpSymbol tMin tMax r a alpha m t ≠ 0 := (hc_pos.trans_le hle).ne'
  dsimp only [normalOpSymbol] at hne
  rw [hm1, hi, hn]; dsimp only [normalOpSymbol]; rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private lemma normalOp_comp_normalOpInvCLM {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t)
    (w : Lp ℝ 2 (volume : Measure ℝ)) :
    normalOp tMin tMax r (multOp a) alpha m
        (normalOpInvCLM hrec hr hm halpha hC ha_bdd w) = w := by
  let invL := (memLp_inv_normalOpSymbol hrec hr hm halpha hC ha_bdd).toLp
    (fun t ↦ (normalOpSymbol tMin tMax r a alpha m t)⁻¹)
  have hc_pos : 0 < min ((4 * Real.pi * r)⁻¹ ^ 2) (alpha ^ 2 * C ^ 2) :=
    lt_min (sq_pos_of_ne_zero (inv_ne_zero (by positivity))) (by positivity)
  change normalOp tMin tMax r (multOp a) alpha m (multOp invL w) = w
  refine Lp.ext ?_
  filter_upwards [coeFn_normalOp_multOp hr a alpha m (multOp invL w),
    coeFn_multOp invL w, (memLp_inv_normalOpSymbol hrec hr hm halpha hC ha_bdd).coeFn_toLp,
    ae_le_normalOpSymbol hrec hr.le hm hC.le ha_bdd] with t hn hm1 hi hle
  have hne : normalOpSymbol tMin tMax r a alpha m t ≠ 0 := (hc_pos.trans_le hle).ne'
  dsimp only [normalOpSymbol] at hne
  rw [hn, hm1, hi]; dsimp only [normalOpSymbol]; rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Continuous linear equivalence `N_α[m] : L²(ℝ) ≃L[ℝ] L²(ℝ)` (`\label{thm:norminvexp}` Item 1). -/
def normalOpEquiv {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t) :
    Lp ℝ 2 (volume : Measure ℝ) ≃L[ℝ] Lp ℝ 2 (volume : Measure ℝ) where
  toLinearEquiv :=
    { toLinearMap := (normalOp tMin tMax r (multOp a) alpha m).toLinearMap
      invFun := normalOpInvCLM hrec hr hm halpha hC ha_bdd
      left_inv := normalOpInvCLM_comp_normalOp hrec hr hm halpha hC ha_bdd
      right_inv := normalOp_comp_normalOpInvCLM hrec hr hm halpha hC ha_bdd }
  continuous_toFun := (normalOp tMin tMax r (multOp a) alpha m).continuous
  continuous_invFun := (normalOpInvCLM hrec hr hm halpha hC ha_bdd).continuous

@[simp]
theorem normalOpEquiv_toContinuousLinearMap {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t) :
    (normalOpEquiv hrec hr hm halpha hC ha_bdd :
        Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) =
      normalOp tMin tMax r (multOp a) alpha m := by rfl

@[simp]
theorem normalOpEquiv_apply {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    normalOpEquiv hrec hr hm halpha hC ha_bdd w = normalOp tMin tMax r (multOp a) alpha m w := by
  rfl

/-- Invertibility of `N_α[m]` as a unit in `B(L²(ℝ))` (`\label{thm:norminvexp}` Item 1). -/
theorem normalOp_isUnit {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t) :
    IsUnit (normalOp tMin tMax r (multOp a) alpha m) :=
  ⟨⟨normalOp tMin tMax r (multOp a) alpha m, normalOpInvCLM hrec hr hm halpha hC ha_bdd,
    ContinuousLinearMap.ext (normalOp_comp_normalOpInvCLM hrec hr hm halpha hC ha_bdd),
    ContinuousLinearMap.ext (normalOpInvCLM_comp_normalOp hrec hr hm halpha hC ha_bdd)⟩, rfl⟩

/-- Bijectivity of `N_α[m]` on `L²(ℝ)` (`\label{thm:norminvexp}` Item 1). -/
theorem bijective_normalOp {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t) :
    Function.Bijective (normalOp tMin tMax r (multOp a) alpha m) :=
  (normalOpEquiv hrec hr hm halpha hC ha_bdd).bijective

/-- Injectivity of `N_α[m]` on `L²(ℝ)`. -/
theorem injective_normalOp {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t) :
    Function.Injective (normalOp tMin tMax r (multOp a) alpha m) :=
  (bijective_normalOp hrec hr hm halpha hC ha_bdd).1

/-- Surjectivity of `N_α[m]` on `L²(ℝ)`. -/
theorem surjective_normalOp {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t) :
    Function.Surjective (normalOp tMin tMax r (multOp a) alpha m) :=
  (bijective_normalOp hrec hr hm halpha hC ha_bdd).2

/-- For `0 < r`, `w_α[m; d]` solves the normal equation `N_α[m] w_α[m; d] = F[m]^T d`
(`\label{eqn:norm}`, `\label{thm:norminvexp}` Item 2). -/
theorem normalOp_normalSol_eq {tMin tMax r : ℝ} (hr : 0 < r)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    normalOp tMin tMax r (multOp a) alpha m (normalSol tMin tMax r a alpha m d) =
      forwardAdjointOp tMin tMax r m d := by
  refine Lp.ext ?_
  filter_upwards [coeFn_normalOp_multOp hr a alpha m (normalSol tMin tMax r a alpha m d),
    coeFn_normalSol hr a alpha m d, coeFn_forwardAdjointOp tMin tMax r m d]
    with t hn hs hf
  rw [hn, hs, hf]
  by_cases htm : t ∈ Set.Icc (tMin - m * r) (tMax - m * r)
  · simp only [htm, ↓reduceIte]
    have hc_ne : (4 * Real.pi * r)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (by positivity) hr.ne')
    have hden_pos : 0 < (4 * Real.pi * r)⁻¹ ^ 2 + alpha ^ 2 * a t ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc_ne) (by positivity)
    field_simp [hden_pos.ne']
  · simp [htm]

/-- Any solution of the normal equation under the coercivity hypotheses equals `w_α[m; d]`
(`\label{thm:norminvexp}` Item 2). -/
theorem eq_normalSol_of_normalOp_eq {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    {w : Lp ℝ 2 (volume : Measure ℝ)}
    (hw : normalOp tMin tMax r (multOp a) alpha m w = forwardAdjointOp tMin tMax r m d) :
    w = normalSol tMin tMax r a alpha m d :=
  injective_normalOp hrec hr hm halpha hC ha_bdd
    (hw.trans (normalOp_normalSol_eq hr a alpha m d).symm)

/-- Existence and uniqueness of the normal-equation solution (`\label{thm:norminvexp}` Item 2). -/
theorem existsUnique_normalOp_eq {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    ∃! w, normalOp tMin tMax r (multOp a) alpha m w = forwardAdjointOp tMin tMax r m d :=
  ⟨normalSol tMin tMax r a alpha m d, normalOp_normalSol_eq hr a alpha m d,
    fun _ hw ↦ eq_normalSol_of_normalOp_eq hrec hr hm halpha hC ha_bdd hw⟩

@[simp]
theorem normalOpEquiv_symm_apply_forwardAdjointOp {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    (normalOpEquiv hrec hr hm halpha hC ha_bdd).symm (forwardAdjointOp tMin tMax r m d) =
      normalSol tMin tMax r a alpha m d := by
  apply (normalOpEquiv hrec hr hm halpha hC ha_bdd).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, normalOpEquiv_apply, normalOp_normalSol_eq hr]

/-- Noise-free normal solution formula `\label{eqn:solnonoise}` (`\label{thm:norminvexp}` Item 3):
under the full-record condition for `d = F[m_*] w_*` with `w_* ∈ W_λ`, `λ ∈ (0, λ_max]`, and
`m_* ∈ (mMin, mMax)`, `w_α[m; d](t) = (1 + (4πr)² α² a(t)²)⁻¹ w_*(t + (m - m_*) r)` a.e. -/
theorem coeFn_normalSol_noiseFree {tMin tMax r mMin mMax lamMax lam mStar : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule lam) (alpha m : ℝ) :
    (normalSol tMin tMax r a alpha m (forwardOp tMin tMax r mStar wStar) : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ (1 + (4 * Real.pi * r) ^ 2 * alpha ^ 2 * a t ^ 2)⁻¹ *
        wStar (t + (m - mStar) * r) := by
  have hsub := Icc_neg_lam_subset_shift_of_fullRecordCondition hrec hr.le hlam hmStar
  have hF :
      ∀ᵐ t ∂volume, t + m * r ∈ Set.Icc tMin tMax →
        (forwardOp tMin tMax r mStar wStar : ℝ → ℝ) (t + m * r) =
          (4 * Real.pi * r)⁻¹ * wStar (t + m * r - mStar * r) := by
    have h0 : ∀ᵐ u ∂volume, u ∈ Set.Icc tMin tMax →
        (forwardOp tMin tMax r mStar wStar : ℝ → ℝ) u =
          (4 * Real.pi * r)⁻¹ * wStar (u - mStar * r) :=
      (ae_restrict_iff' measurableSet_Icc).mp (coeFn_forwardOp tMin tMax r mStar wStar)
    exact (measurePreserving_add_right (volume : Measure ℝ)
      (m * r)).quasiMeasurePreserving.tendsto_ae.eventually h0
  have hw_zero :
      ∀ᵐ t ∂volume, t + (m - mStar) * r ∉ Set.Icc (-lam) lam →
        wStar (t + (m - mStar) * r) = 0 := by
    rw [mem_waveletSuppSubmodule_iff] at hwStar
    exact (measurePreserving_add_right (volume : Measure ℝ)
      ((m - mStar) * r)).quasiMeasurePreserving.tendsto_ae.eventually hwStar
  filter_upwards [coeFn_normalSol hr a alpha m (forwardOp tMin tMax r mStar wStar),
    hF, hw_zero] with t hsol hf hzero
  rw [hsol]
  by_cases htm : t ∈ Set.Icc (tMin - m * r) (tMax - m * r)
  · have hts : t + m * r ∈ Set.Icc tMin tMax := ⟨by linarith [htm.1], by linarith [htm.2]⟩
    simp only [htm, ↓reduceIte, hf hts]
    rw [show t + m * r - mStar * r = t + (m - mStar) * r by ring]
    have hc_ne : 4 * Real.pi * r ≠ 0 := by positivity
    have hden1 : (4 * Real.pi * r)⁻¹ ^ 2 + alpha ^ 2 * a t ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (inv_ne_zero hc_ne)) (by positivity)).ne'
    have hden2 : 1 + (4 * Real.pi * r) ^ 2 * alpha ^ 2 * a t ^ 2 ≠ 0 := by positivity
    calc
      ((4 * Real.pi * r)⁻¹ ^ 2 + alpha ^ 2 * a t ^ 2)⁻¹ * (4 * Real.pi * r)⁻¹ *
          ((4 * Real.pi * r)⁻¹ * wStar (t + (m - mStar) * r)) =
          (((4 * Real.pi * r)⁻¹ ^ 2 + alpha ^ 2 * a t ^ 2)⁻¹ * (4 * Real.pi * r)⁻¹ ^ 2) *
            wStar (t + (m - mStar) * r) := by ring
      _ = (1 + (4 * Real.pi * r) ^ 2 * alpha ^ 2 * a t ^ 2)⁻¹ * wStar (t + (m - mStar) * r) := by
        congr 1; field_simp [hc_ne, hden1, hden2]
  · have hnot : t + (m - mStar) * r ∉ Set.Icc (-lam) lam := fun hmem ↦
      htm ⟨by linarith [(hsub hmem).1], by linarith [(hsub hmem).2]⟩
    simp [htm, hzero hnot]

/-! ### 4. Variable Projection Equivalence and Errata Disproofs -/

/-- Exact quadratic completion identity for `J_α[m, w; d]` around any solution `w₀` of the
normal equation `N_α[m] w₀ = F[m]^T d` for `d ≠ 0`. -/
theorem extObj_eq_add_of_normalOp_eq {tMin tMax r : ℝ}
    {A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)}
    {alpha m : ℝ} {w₀ : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hnorm : normalOp tMin tMax r A alpha m w₀ = forwardAdjointOp tMin tMax r m d)
    (hd : d ≠ 0) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    extObj tMin tMax r A alpha m w d =
      extObj tMin tMax r A alpha m w₀ d +
        (1 / 2) / ‖d‖ ^ 2 * ⟪normalOp tMin tMax r A alpha m (w - w₀), w - w₀⟫_ℝ := by
  let v := w - w₀
  have hw_eq : w = w₀ + v := (add_sub_cancel w₀ w).symm
  have hF_sq : ‖forwardOp tMin tMax r m w - d‖ ^ 2 =
      ‖forwardOp tMin tMax r m w₀ - d‖ ^ 2 +
        2 * ⟪forwardOp tMin tMax r m w₀ - d, forwardOp tMin tMax r m v⟫_ℝ +
        ‖forwardOp tMin tMax r m v‖ ^ 2 := by
    rw [show forwardOp tMin tMax r m w - d =
      (forwardOp tMin tMax r m w₀ - d) + forwardOp tMin tMax r m v by rw [hw_eq, map_add]; abel,
      norm_add_sq_real]
  have hA_sq : ‖A w‖ ^ 2 = ‖A w₀‖ ^ 2 + 2 * ⟪A w₀, A v⟫_ℝ + ‖A v‖ ^ 2 := by
    rw [hw_eq, map_add, norm_add_sq_real]
  have hcross : ⟪forwardOp tMin tMax r m w₀ - d, forwardOp tMin tMax r m v⟫_ℝ +
      alpha ^ 2 * ⟪A w₀, A v⟫_ℝ = 0 := by
    have h1 : ⟪forwardOp tMin tMax r m w₀ - d, forwardOp tMin tMax r m v⟫_ℝ =
        ⟪forwardAdjointOp tMin tMax r m (forwardOp tMin tMax r m w₀) -
          forwardAdjointOp tMin tMax r m d, v⟫_ℝ := by
      rw [real_inner_comm, inner_forwardOp_eq_inner_forwardAdjointOp, real_inner_comm, map_sub]
    have h2 : alpha ^ 2 * ⟪A w₀, A v⟫_ℝ =
        ⟪alpha ^ 2 • ContinuousLinearMap.adjoint A (A w₀), v⟫_ℝ := by
      rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    have hzero : forwardAdjointOp tMin tMax r m (forwardOp tMin tMax r m w₀) -
        forwardAdjointOp tMin tMax r m d +
        alpha ^ 2 • ContinuousLinearMap.adjoint A (A w₀) = 0 := by
      rw [← sub_eq_zero.mpr hnorm, normalOp_apply]; abel
    rw [h1, h2, ← inner_add_left, hzero, inner_zero_left]
  have hd_ne : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  rw [extObj_def, extObj_def, relError_def, relError_def, extPenalty_def, extPenalty_def,
    inner_normalOp_self, hF_sq, hA_sq]
  calc
    _ = 1 / 2 * ‖forwardOp tMin tMax r m w₀ - d‖ ^ 2 / ‖d‖ ^ 2 +
          alpha ^ 2 * (1 / 2 * ‖A w₀‖ ^ 2 / ‖d‖ ^ 2) +
          (1 / 2) / ‖d‖ ^ 2 * (‖forwardOp tMin tMax r m v‖ ^ 2 + alpha ^ 2 * ‖A v‖ ^ 2) +
          (⟪forwardOp tMin tMax r m w₀ - d, forwardOp tMin tMax r m v⟫_ℝ +
            alpha ^ 2 * ⟪A w₀, A v⟫_ℝ) / ‖d‖ ^ 2 := by field_simp [hd_ne]; ring
    _ = _ := by rw [hcross, zero_div, add_zero]

/-- Exact quadratic completion identity for `J_α[m, w; d]` around `w_α[m; d]` for `0 < r` and
`d ≠ 0`. -/
theorem extObj_eq_extObj_normalSol_add {tMin tMax r : ℝ} (hr : 0 < r)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ))
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    extObj tMin tMax r (multOp a) alpha m w d =
      extObj tMin tMax r (multOp a) alpha m (normalSol tMin tMax r a alpha m d) d +
        (1 / 2) / ‖d‖ ^ 2 *
          ⟪normalOp tMin tMax r (multOp a) alpha m (w - normalSol tMin tMax r a alpha m d),
            w - normalSol tMin tMax r a alpha m d⟫_ℝ :=
  extObj_eq_add_of_normalOp_eq (normalOp_normalSol_eq hr a alpha m d) hd w

/-- `w_α[m; d]` globally minimizes `w ↦ J_α[m, w; d]` for `0 < r` and `d ≠ 0`. -/
theorem extObj_normalSol_le {tMin tMax r : ℝ} (hr : 0 < r)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ))
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    extObj tMin tMax r (multOp a) alpha m (normalSol tMin tMax r a alpha m d) d ≤
      extObj tMin tMax r (multOp a) alpha m w d := by
  rw [extObj_eq_extObj_normalSol_add hr _ _ _ w hd, inner_normalOp_self]
  have hnn : 0 ≤ (1 / 2 : ℝ) / ‖d‖ ^ 2 *
      (‖forwardOp tMin tMax r m (w - normalSol tMin tMax r a alpha m d)‖ ^ 2 +
        alpha ^ 2 * ‖multOp a (w - normalSol tMin tMax r a alpha m d)‖ ^ 2) := by positivity
  exact le_add_of_nonneg_right hnn

/-- Variable Projection evaluation identity `\tilde{J}_α[m; d] = J_α[m, w_α[m; d]; d]`
(`\label{eqn:redexp1}`, `\label{thm:norminv}` Item 1). -/
theorem vpmObj_eq_extObj_normalSol {tMin tMax r : ℝ} (hr : 0 < r)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    vpmObj tMin tMax r (multOp a) alpha m d =
      extObj tMin tMax r (multOp a) alpha m (normalSol tMin tMax r a alpha m d) d :=
  le_antisymm
    (vpmObj_le_extObj tMin tMax r (multOp a) alpha m (normalSol tMin tMax r a alpha m d) d)
    (le_vpmObj fun w ↦ extObj_normalSol_le hr a alpha m w hd)

/-- Any wavelet achieving `J_α[m, w; d] ≤ J_α[m, w_α[m; d]; d]` under coercivity and `d ≠ 0`
must equal `w_α[m; d]`. -/
theorem eq_normalSol_of_extObj_le {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0)
    {w : Lp ℝ 2 (volume : Measure ℝ)}
    (hw : extObj tMin tMax r (multOp a) alpha m w d ≤
      extObj tMin tMax r (multOp a) alpha m (normalSol tMin tMax r a alpha m d) d) :
    w = normalSol tMin tMax r a alpha m d := by
  have hd_pos : 0 < (1 / 2 : ℝ) / ‖d‖ ^ 2 :=
    div_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hd))
  have hc_pos : 0 < min ((4 * Real.pi * r)⁻¹ ^ 2) (alpha ^ 2 * C ^ 2) :=
    lt_min (sq_pos_of_ne_zero (inv_ne_zero (by positivity))) (by positivity)
  have hcoerc := coercive_normalOp (alpha := alpha) hrec hr hm hC.le ha_bdd
    (w - normalSol tMin tMax r a alpha m d)
  rw [extObj_eq_extObj_normalSol_add hr _ _ _ _ hd] at hw
  have hinner_nonpos :
      ⟪normalOp tMin tMax r (multOp a) alpha m (w - normalSol tMin tMax r a alpha m d),
        w - normalSol tMin tMax r a alpha m d⟫_ℝ ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith) hd_pos
  have hnorm_zero : ‖w - normalSol tMin tMax r a alpha m d‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (hcoerc.trans hinner_nonpos) hc_pos
  have hnorm0 : ‖w - normalSol tMin tMax r a alpha m d‖ = 0 := by
    nlinarith [norm_nonneg (w - normalSol tMin tMax r a alpha m d)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Uniqueness of the inner minimizer of `w ↦ J_α[m, w; d]` (`\label{thm:norminv}` Item 1). -/
theorem unique_minimizer_extObj {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    ∃! w, extObj tMin tMax r (multOp a) alpha m w d = vpmObj tMin tMax r (multOp a) alpha m d := by
  refine ⟨normalSol tMin tMax r a alpha m d,
    (vpmObj_eq_extObj_normalSol hr a alpha m hd).symm, fun w hw ↦ ?_⟩
  rw [vpmObj_eq_extObj_normalSol hr _ _ _ hd] at hw
  exact eq_normalSol_of_extObj_le hrec hr hm halpha hC ha_bdd hd hw.le

/-- Equivalence between local minimizers of `J_α` on `ℝ × L²(ℝ)` and local minimizers of
`\tilde{J}_α` on `ℝ` (`\label{thm:norminv}` Item 2). -/
theorem isLocalMin_extObj_iff_vpmObj {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0)
    (w : Lp ℝ 2 (volume : Measure ℝ)) :
    IsLocalMin
        (fun p : ℝ × Lp ℝ 2 (volume : Measure ℝ) ↦
          extObj tMin tMax r (multOp a) alpha p.1 p.2 d)
        (m, w) ↔
      IsLocalMin (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' d) m ∧
        w = normalSol tMin tMax r a alpha m d := by
  constructor
  · intro hloc
    have hw_eq : w = normalSol tMin tMax r a alpha m d := by
      let w₀ := normalSol tMin tMax r a alpha m d
      have hcont0 : Continuous fun eps : ℝ ↦ (m, w + eps • (w₀ - w)) :=
        continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
      have htend : Filter.Tendsto (fun eps : ℝ ↦ (m, w + eps • (w₀ - w))) (nhds (0 : ℝ))
          (nhds (m, w)) := by
        simpa only [zero_smul, add_zero] using hcont0.tendsto (0 : ℝ)
      obtain ⟨delta, hdelta, hball⟩ := Metric.eventually_nhds_iff.mp (htend.eventually hloc)
      let eps : ℝ := min (delta / 2) (1 / 2)
      have heps_pos : 0 < eps := lt_min (half_pos hdelta) (by norm_num)
      have heps_lt_one : eps < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have hineq := hball (show dist eps 0 < delta by
        rw [Real.dist_eq, sub_zero, abs_of_pos heps_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hdelta))
      dsimp only at hineq
      have hL := extObj_eq_extObj_normalSol_add hr a alpha m w hd
      have hR := extObj_eq_extObj_normalSol_add hr a alpha m (w + eps • (w₀ - w)) hd
      have hdiff : (w + eps • (w₀ - w)) - w₀ = (1 - eps) • (w - w₀) := by
        rw [sub_smul, one_smul]; module
      rw [hL, hR] at hineq
      rw [show normalSol tMin tMax r a alpha m d = w₀ from rfl, hdiff, map_smul,
        real_inner_smul_left, real_inner_smul_right] at hineq
      have hd_pos : 0 < (1 / 2 : ℝ) / ‖d‖ ^ 2 :=
        div_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hd))
      have hle_inner : ⟪normalOp tMin tMax r (multOp a) alpha m (w - w₀), w - w₀⟫_ℝ ≤
          (1 - eps) * ((1 - eps) *
            ⟪normalOp tMin tMax r (multOp a) alpha m (w - w₀), w - w₀⟫_ℝ) :=
        le_of_mul_le_mul_left (by linarith) hd_pos
      have hcoef : 0 < 1 - (1 - eps) ^ 2 := by nlinarith
      have hinner_nonpos :
          ⟪normalOp tMin tMax r (multOp a) alpha m (w - w₀), w - w₀⟫_ℝ ≤ 0 := by nlinarith
      have hc_pos : 0 < min ((4 * Real.pi * r)⁻¹ ^ 2) (alpha ^ 2 * C ^ 2) :=
        lt_min (sq_pos_of_ne_zero (inv_ne_zero (by positivity))) (by positivity)
      have hcoerc := coercive_normalOp (alpha := alpha) hrec hr hm hC.le ha_bdd (w - w₀)
      have hv2 : ‖w - w₀‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (hcoerc.trans hinner_nonpos) hc_pos
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w - w₀)]))
    refine ⟨?_, hw_eq⟩
    rw [IsLocalMin, IsMinFilter] at hloc ⊢
    have hcont : Continuous fun m' : ℝ ↦ (m', normalSol tMin tMax r a alpha m' d) :=
      continuous_id.prodMk (continuous_normalSol_slowness tMin tMax r a alpha d)
    have hpull := hcont.continuousAt.tendsto.eventually (by simpa only [hw_eq] using hloc)
    exact hpull.mono fun m' hm' ↦ by simpa only [vpmObj_eq_extObj_normalSol hr _ _ _ hd] using hm'
  · rintro ⟨hm_loc, rfl⟩
    rw [IsLocalMin, IsMinFilter] at hm_loc ⊢
    have hpull := (continuous_fst.continuousAt
      (x := (m, normalSol tMin tMax r a alpha m d))).tendsto.eventually hm_loc
    refine hpull.mono fun p hp ↦ ?_
    dsimp only at hp ⊢
    rw [vpmObj_eq_extObj_normalSol hr _ _ _ hd] at hp
    exact hp.trans (vpmObj_le_extObj tMin tMax r (multOp a) alpha p.1 p.2 d)

/-- Equivalence between local minimizers of `J_α` on `(mMin, mMax) × L²(ℝ)` and local minimizers of
`\tilde{J}_α` on `(mMin, mMax)` (`\label{thm:norminv}` Item 2). -/
theorem isLocalMinOn_extObj_iff_vpmObj {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Ioo mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0)
    (w : Lp ℝ 2 (volume : Measure ℝ)) :
    IsLocalMinOn
        (fun p : ℝ × Lp ℝ 2 (volume : Measure ℝ) ↦
          extObj tMin tMax r (multOp a) alpha p.1 p.2 d)
        (Set.Ioo mMin mMax ×ˢ Set.univ) (m, w) ↔
      IsLocalMinOn (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' d) (Set.Ioo mMin mMax) m ∧
        w = normalSol tMin tMax r a alpha m d := by
  have hm_nhds : Set.Ioo mMin mMax ∈ nhds m := isOpen_Ioo.mem_nhds hm
  have hmw_nhds : Set.Ioo mMin mMax ×ˢ (Set.univ : Set (Lp ℝ 2 (volume : Measure ℝ))) ∈
      nhds (m, w) := (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hm, Set.mem_univ _⟩
  constructor
  · intro hloc
    have hloc' := (isLocalMin_extObj_iff_vpmObj hrec hr (Set.Ioo_subset_Icc_self hm)
      halpha hC ha_bdd hd w).1 (hloc.isLocalMin hmw_nhds)
    exact ⟨hloc'.1.isLocalMinOn _, hloc'.2⟩
  · rintro ⟨hm_loc, hw⟩
    have hloc' := (isLocalMin_extObj_iff_vpmObj hrec hr (Set.Ioo_subset_Icc_self hm)
      halpha hC ha_bdd hd w).2 ⟨hm_loc.isLocalMin hm_nhds, hw⟩
    exact hloc'.isLocalMinOn _

private lemma normInv_witness_ramp_bounds :
    (∀ᵐ t ∂volume, 0 ≤ (rampLInfty 1 : ℝ → ℝ) t) ∧
      (∀ᵐ t ∂volume, (1 : ℝ) ≤ |t| → (1 : ℝ) ≤ (rampLInfty 1 : ℝ → ℝ) t) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [coeFn_rampLInfty 1] with t ht
    rw [ht, rampFun_def]; exact le_min (abs_nonneg t) zero_le_one
  · filter_upwards [coeFn_rampLInfty 1] with t ht h1
    rw [ht, rampFun_def, min_eq_right h1]

private lemma normInv_witness_fullRecord : FullRecordCondition (-2) 6 1 1 5 1 := by
  rw [fullRecordCondition_iff_le (by norm_num)]; norm_num

private lemma indicatorConstLp_Icc_ne_zero {a b : ℝ} (hab : a < b)
    (hμ : (volume : Measure ℝ) (Set.Icc a b) ≠ ∞) :
    indicatorConstLp 2 measurableSet_Icc hμ (1 : ℝ) ≠ 0 := by
  intro h0
  have hnorm : ‖indicatorConstLp 2 measurableSet_Icc hμ (1 : ℝ)‖ = (b - a) ^ (1 / 2 : ℝ) := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
      ENNReal.toReal_ofNat, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  rw [h0, norm_zero] at hnorm
  exact (Real.rpow_pos_of_pos (sub_pos.mpr hab) _).ne hnorm

private lemma indicatorConstLp_restrict_Icc_ne_zero {a b : ℝ} (hab : a < b)
    (hμ : ((volume : Measure ℝ).restrict (Set.Icc a b)) (Set.Icc a b) ≠ ∞) :
    indicatorConstLp 2 measurableSet_Icc hμ (1 : ℝ) ≠ 0 := by
  intro h0
  have hnorm : ‖indicatorConstLp 2 measurableSet_Icc hμ (1 : ℝ)‖ = (b - a) ^ (1 / 2 : ℝ) := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
      ENNReal.toReal_ofNat, measureReal_def, Measure.restrict_apply measurableSet_Icc,
      Set.inter_self, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  rw [h0, norm_zero] at hnorm
  exact (Real.rpow_pos_of_pos (sub_pos.mpr hab) _).ne hnorm

/-- Compiling erratum disproof for `\label{thm:norminv}` when `α = 0` is permitted: even with
`0 < mMin`, `d ≠ 0`, and all remaining hypotheses satisfied, both uniqueness of the normal-equation
solution and the local-minimizer implication `w = w_α[m; d]` fail at `α = 0`. -/
theorem normInv_zero_alpha_false :
    (¬ ∀ (tMin tMax r mMin mMax lamMax C alpha m : ℝ)
        (a : Lp ℝ ⊤ (volume : Measure ℝ))
        (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))),
        FullRecordCondition tMin tMax r mMin mMax lamMax →
        0 < r → 0 < mMin → 0 < lamMax → m ∈ Set.Ioo mMin mMax → 0 ≤ alpha → 0 < C →
        (∀ᵐ t ∂volume, 0 ≤ a t) → (∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t) → d ≠ 0 →
        ∃! w, normalOp tMin tMax r (multOp a) alpha m w = forwardAdjointOp tMin tMax r m d) ∧
      (¬ ∀ (tMin tMax r mMin mMax lamMax C alpha m : ℝ)
        (a : Lp ℝ ⊤ (volume : Measure ℝ))
        (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)))
        (w : Lp ℝ 2 (volume : Measure ℝ)),
        FullRecordCondition tMin tMax r mMin mMax lamMax →
        0 < r → 0 < mMin → 0 < lamMax → m ∈ Set.Ioo mMin mMax → 0 ≤ alpha → 0 < C →
        (∀ᵐ t ∂volume, 0 ≤ a t) → (∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t) → d ≠ 0 →
        IsLocalMinOn
          (fun p : ℝ × Lp ℝ 2 (volume : Measure ℝ) ↦
            extObj tMin tMax r (multOp a) alpha p.1 p.2 d)
          (Set.Ioo mMin mMax ×ˢ Set.univ) (m, w) →
        w = normalSol tMin tMax r a alpha m d) := by
  have hμd : ((volume : Measure ℝ).restrict (Set.Icc (-2 : ℝ) 6)) (Set.Icc (-2 : ℝ) 6) ≠ ∞ := by
    simp [Measure.restrict_apply, Real.volume_Icc]
  let d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (-2 : ℝ) 6)) :=
    indicatorConstLp 2 measurableSet_Icc hμd (1 : ℝ)
  have hd_ne : d ≠ 0 := indicatorConstLp_restrict_Icc_ne_zero (by norm_num) hμd
  have hμu : (volume : Measure ℝ) (Set.Icc (10 : ℝ) 11) ≠ ∞ := by simp [Real.volume_Icc]
  let u : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμu (1 : ℝ)
  have hu_ne : u ≠ 0 := indicatorConstLp_Icc_ne_zero (by norm_num) hμu
  let a := rampLInfty 1
  let w₀ := normalSol (-2) 6 1 a 0 2 d
  let w' := w₀ + u
  have hw'_ne : w' ≠ w₀ := fun heq ↦
    hu_ne (by simpa [w', heq] using (add_sub_cancel_left w₀ u).symm)
  have hu_normOp : normalOp (-2) 6 1 (multOp a) 0 2 u = 0 := by
    refine Lp.ext ?_
    filter_upwards [coeFn_normalOp_multOp (tMin := -2) (tMax := 6) (r := (1 : ℝ)) (by norm_num)
        a 0 2 u,
      indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ)) (hs := measurableSet_Icc)
        (hμs := hμu) (c := (1 : ℝ)), Lp.coeFn_zero ℝ 2 volume] with t hn hu hz
    rw [hn, hu, hz, Pi.zero_apply]
    by_cases h10 : t ∈ Set.Icc (10 : ℝ) 11
    · have hnot : t ∉ Set.Icc (-2 - 2 * (1 : ℝ)) (6 - 2 * 1) :=
        fun hm ↦ by linarith [h10.1, hm.2]
      simp only [hnot, ↓reduceIte, zero_pow two_ne_zero, zero_mul, add_zero]
    · simp [h10]
  have hw'_normOp : normalOp (-2) 6 1 (multOp a) 0 2 w' = forwardAdjointOp (-2) 6 1 2 d := by
    dsimp only [w']; rw [map_add, hu_normOp, add_zero]
    exact normalOp_normalSol_eq (by norm_num) a 0 2 d
  have hramps := normInv_witness_ramp_bounds
  refine ⟨fun hclaim ↦ ?_, fun hclaim ↦ ?_⟩
  · obtain ⟨w_uniq, -, huniq⟩ := hclaim (-2) 6 1 1 5 1 1 0 2 a d
      normInv_witness_fullRecord (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
      (by norm_num) hramps.1 hramps.2 hd_ne
    exact hw'_ne ((huniq w' hw'_normOp).trans
      (huniq w₀ (normalOp_normalSol_eq (tMin := -2) (tMax := 6) (by norm_num) a 0 2 d)).symm)
  · have hFu : forwardOp (-2) 6 1 2 u = 0 := by
      refine Lp.ext ?_
      have hae : (fun t ↦ u (t - 2 * (1 : ℝ))) =ᵐ[volume]
          fun t ↦ (Set.Icc (10 : ℝ) 11).indicator (fun _ ↦ (1 : ℝ)) (t - 2 * 1) := by
        simpa only [sub_eq_add_neg, Function.comp_def] using
          (measurePreserving_add_right (volume : Measure ℝ)
            (-(2 * (1 : ℝ)))).quasiMeasurePreserving.ae_eq_comp
            (indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
              (hs := measurableSet_Icc) (hμs := hμu) (c := (1 : ℝ)))
      filter_upwards [coeFn_forwardOp (-2) 6 1 2 u, ae_restrict_of_ae hae,
        ae_restrict_mem measurableSet_Icc,
        Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Icc (-2 : ℝ) 6))] with t hf hs hmem hz
      have hnot : t - 2 * (1 : ℝ) ∉ Set.Icc (10 : ℝ) 11 := fun h10 ↦ by linarith [hmem.2, h10.1]
      rw [hf, hs, Set.indicator_of_notMem hnot, mul_zero, hz, Pi.zero_apply]
    have hloc_w0 : IsLocalMin
        (fun p : ℝ × Lp ℝ 2 (volume : Measure ℝ) ↦ extObj (-2) 6 1 (multOp a) 0 p.1 p.2 d)
        (2, w') := by
      refine Filter.Eventually.of_forall fun p ↦ ?_
      dsimp only
      have hval : extObj (-2) 6 1 (multOp a) 0 2 w' d = extObj (-2) 6 1 (multOp a) 0 2 w₀ d := by
        rw [extObj_def, extObj_def, relError_def, relError_def]
        rw [show forwardOp (-2) 6 1 2 w' = forwardOp (-2) 6 1 2 w₀ by
          dsimp only [w']; rw [map_add, hFu, add_zero]]
        ring
      have hw0_min : extObj (-2) 6 1 (multOp a) 0 2 w₀ d = 0 := by
        have hFw0 : forwardOp (-2) 6 1 2 w₀ = d := by
          refine Lp.ext ?_
          have hae := (measurePreserving_add_right (volume : Measure ℝ)
            (-(2 * (1 : ℝ)))).quasiMeasurePreserving.ae_eq_comp
            (coeFn_normalSol (tMin := -2) (tMax := 6) (r := (1 : ℝ)) (by norm_num) a 0 2 d)
          filter_upwards [coeFn_forwardOp (-2) 6 1 2 w₀, ae_restrict_of_ae hae,
            ae_restrict_mem measurableSet_Icc] with t hf hs hmem
          have hs' := hs
          simp only [Function.comp_apply, ← sub_eq_add_neg] at hs'
          have hts : t - 2 * (1 : ℝ) ∈ Set.Icc (-2 - 2 * (1 : ℝ)) (6 - 2 * 1) :=
            ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
          rw [hf, hs']
          simp only [hts, ↓reduceIte, sub_add_cancel, zero_pow two_ne_zero, zero_mul, add_zero]
          have hc : (4 * Real.pi * (1 : ℝ))⁻¹ ≠ 0 := by positivity
          field_simp [hc]
        rw [extObj_def, relError_def, hFw0, sub_self, norm_zero]; ring
      rw [hval, hw0_min]
      exact extObj_nonneg (-2) 6 1 (multOp a) 0 p.1 p.2 d
    exact hw'_ne (hclaim (-2) 6 1 1 5 1 1 0 2 a d w'
      normInv_witness_fullRecord (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
      (by norm_num) hramps.1 hramps.2 hd_ne (hloc_w0.isLocalMinOn _))

/-! ### 5. Explicit Reduced Objective Integrals -/

/-- Any nonzero data trace `d ∈ L²([tMin, tMax])` forces `tMin < tMax`. -/
theorem tMin_lt_tMax_of_data_ne_zero {tMin tMax : ℝ}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    tMin < tMax := by
  by_contra hle
  have hle' : tMax ≤ tMin := not_lt.mp hle
  have hres : (volume : Measure ℝ).restrict (Set.Icc tMin tMax) = 0 :=
    Measure.restrict_eq_zero.mpr (by simp [Real.volume_Icc, hle'])
  have he : eLpNorm (d : ℝ → ℝ) 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) = 0 := by
    rw [congrArg (fun μ : Measure ℝ ↦ eLpNorm (d : ℝ → ℝ) 2 μ) hres, eLpNorm_measure_zero]
  have hnorm : ‖d‖ = 0 := by rw [Lp.norm_def, he, ENNReal.toReal_zero]
  exact hd (norm_eq_zero.mp hnorm)

private lemma ae_shift_aestronglyMeasurable_and_bound
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (m r : ℝ) :
    AEStronglyMeasurable (fun t ↦ a (t - m * r)) (volume : Measure ℝ) ∧
      ∀ᵐ t ∂volume, |a (t - m * r)| ≤ ‖a‖ := by
  have ha_meas : AEStronglyMeasurable (fun t ↦ a (t - m * r)) (volume : Measure ℝ) := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (Lp.aestronglyMeasurable a).comp_quasiMeasurePreserving
        (measurePreserving_add_right (volume : Measure ℝ) (-(m * r))).quasiMeasurePreserving
  have hlt : eLpNorm (a : ℝ → ℝ) ⊤ (volume : Measure ℝ) ≠ ⊤ := (Lp.eLpNorm_lt_top a).ne
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable a)] at hlt
  have hbdd : ∀ᵐ u ∂volume, |a u| ≤ ‖a‖ := by
    filter_upwards [ae_le_eLpNormEssSup (f := (a : ℝ → ℝ)) (μ := (volume : Measure ℝ))]
      with u hu
    have h := ENNReal.toReal_mono hlt hu
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
      ← eLpNorm_exponent_top (Lp.aestronglyMeasurable a), ← Lp.norm_def] at h
  have hshift_bdd : ∀ᵐ t ∂volume, |a (t - m * r)| ≤ ‖a‖ := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ)
        (-(m * r))).quasiMeasurePreserving.tendsto_ae.eventually hbdd
  exact ⟨ha_meas, hshift_bdd⟩

private lemma integrable_data_sq {tMin tMax : ℝ}
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    IntegrableOn (fun t ↦ d t ^ 2) (Set.Icc tMin tMax) volume := by
  refine ((Lp.memLp d).integrable_norm_rpow (by norm_num) (by norm_num)).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma aeStronglyMeasurable_shift_rational (a : Lp ℝ ⊤ (volume : Measure ℝ))
    (m r c₁ c₂ : ℝ) (k l : ℕ) (s : Set ℝ) :
    AEStronglyMeasurable
      (fun t ↦ (c₁ * a (t - m * r)) ^ k / (1 + (c₂ * a (t - m * r)) ^ 2) ^ l)
      (volume.restrict s) := by
  have ha : AEMeasurable (fun t ↦ a (t - m * r)) (volume.restrict s) :=
    ((ae_shift_aestronglyMeasurable_and_bound a m r).1.mono_measure
      Measure.restrict_le_self).aemeasurable
  exact (by fun_prop : AEMeasurable
    (fun t ↦ (c₁ * a (t - m * r)) ^ k / (1 + (c₂ * a (t - m * r)) ^ 2) ^ l)
    (volume.restrict s)).aestronglyMeasurable

/-- `IntegrableOn` verification for the integrand in `\label{eqn:residnormgen}`. -/
theorem integrableOn_relError_normalSol (tMin tMax r : ℝ)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    IntegrableOn
      (fun t ↦ (4 * Real.pi * r * alpha * a (t - m * r)) ^ 4 /
        (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2)
      (Set.Icc tMin tMax) volume := by
  have hmeas := aeStronglyMeasurable_shift_rational a m r
    (4 * Real.pi * r * alpha) (4 * Real.pi * r * alpha) 4 2 (Set.Icc tMin tMax)
  refine (integrable_data_sq d).bdd_mul (c := 1) hmeas (Filter.Eventually.of_forall fun t ↦ ?_)
  let y := 4 * Real.pi * r * alpha * a (t - m * r)
  have hden : 0 < (1 + y ^ 2) ^ 2 := by positivity
  have hnonneg : 0 ≤ y ^ 4 / (1 + y ^ 2) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, div_le_one hden]
  nlinarith [sq_nonneg y]

/-- `IntegrableOn` verification for the integrand in `\label{eqn:anninormgen}`. -/
theorem integrableOn_extPenalty_normalSol (tMin tMax r : ℝ)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    IntegrableOn
      (fun t ↦ (4 * Real.pi * r * a (t - m * r)) ^ 2 /
        (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2)
      (Set.Icc tMin tMax) volume := by
  have ha := ae_shift_aestronglyMeasurable_and_bound a m r
  have hmeas := aeStronglyMeasurable_shift_rational a m r
    (4 * Real.pi * r) (4 * Real.pi * r * alpha) 2 2 (Set.Icc tMin tMax)
  refine (integrable_data_sq d).bdd_mul (c := (4 * Real.pi * r) ^ 2 * ‖a‖ ^ 2) hmeas ?_
  filter_upwards [ae_restrict_of_ae ha.2] with t ht
  have hnonneg : 0 ≤ (4 * Real.pi * r * a (t - m * r)) ^ 2 /
      (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hden : 1 ≤ (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 := by
    have h1 : 1 ≤ 1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    nlinarith
  calc
    _ ≤ (4 * Real.pi * r * a (t - m * r)) ^ 2 := div_le_self (sq_nonneg _) hden
    _ = (4 * Real.pi * r) ^ 2 * |a (t - m * r)| ^ 2 := by rw [sq_abs]; ring
    _ ≤ (4 * Real.pi * r) ^ 2 * ‖a‖ ^ 2 := by gcongr

/-- `IntegrableOn` verification for the integrand in `\label{eqn:expjgen}`. -/
theorem integrableOn_vpmObj_integrand (tMin tMax r : ℝ)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    IntegrableOn
      (fun t ↦ (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2 /
        (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) * d t ^ 2)
      (Set.Icc tMin tMax) volume := by
  have hmeas : AEStronglyMeasurable
      (fun t ↦ (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2 /
        (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2))
      (volume.restrict (Set.Icc tMin tMax)) := by
    simpa only [pow_one] using aeStronglyMeasurable_shift_rational a m r
      (4 * Real.pi * r * alpha) (4 * Real.pi * r * alpha) 2 1 (Set.Icc tMin tMax)
  refine (integrable_data_sq d).bdd_mul (c := 1) hmeas (Filter.Eventually.of_forall fun t ↦ ?_)
  let y := 4 * Real.pi * r * alpha * a (t - m * r)
  have hden : 0 < 1 + y ^ 2 := by positivity
  have hnonneg : 0 ≤ y ^ 2 / (1 + y ^ 2) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, div_le_one hden]
  linarith

/-- Pointwise a.e. formula for `F[m] w_α[m; d]` on `[tMin, tMax]`. -/
theorem coeFn_forwardOp_normalSol {tMin tMax r : ℝ} (hr : 0 < r)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    (forwardOp tMin tMax r m (normalSol tMin tMax r a alpha m d) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Icc tMin tMax)]
      fun t ↦ (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2)⁻¹ * d t := by
  have hae := (measurePreserving_add_right (volume : Measure ℝ)
    (-(m * r))).quasiMeasurePreserving.ae_eq_comp (coeFn_normalSol hr a alpha m d)
  filter_upwards [coeFn_forwardOp tMin tMax r m (normalSol tMin tMax r a alpha m d),
    ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with t hf hs hmem
  have hs' := hs
  simp only [Function.comp_apply, ← sub_eq_add_neg] at hs'
  have htm : t - m * r ∈ Set.Icc (tMin - m * r) (tMax - m * r) :=
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  rw [hf, hs']
  simp only [htm, ↓reduceIte, sub_add_cancel]
  have hpi : 4 * Real.pi * r ≠ 0 := by positivity
  have hden1 : (4 * Real.pi * r)⁻¹ ^ 2 + alpha ^ 2 * a (t - m * r) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (inv_ne_zero hpi)) (by positivity)).ne'
  have hden2 : 1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2 ≠ 0 := by positivity
  calc
    (4 * Real.pi * r)⁻¹ * (((4 * Real.pi * r)⁻¹ ^ 2 + alpha ^ 2 * a (t - m * r) ^ 2)⁻¹ *
        (4 * Real.pi * r)⁻¹ * d t) =
        (((4 * Real.pi * r)⁻¹ ^ 2 + alpha ^ 2 * a (t - m * r) ^ 2)⁻¹ *
          (4 * Real.pi * r)⁻¹ ^ 2) * d t := by ring
    _ = (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2)⁻¹ * d t := by
      congr 1; field_simp [hpi, hden1, hden2]

/-- Pointwise a.e. formula for `(multOp a) (w_α[m; d])` on `ℝ` for `0 < r`. -/
theorem coeFn_multOp_normalSol {tMin tMax r : ℝ} (hr : 0 < r) (a : Lp ℝ ⊤ (volume : Measure ℝ))
    (alpha m : ℝ) (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    (multOp a (normalSol tMin tMax r a alpha m d) : ℝ → ℝ) =ᵐ[volume]
      fun t ↦
        if t ∈ Set.Icc (tMin - m * r) (tMax - m * r)
        then (4 * Real.pi * r * a t) / (1 + (4 * Real.pi * r * alpha * a t) ^ 2) *
          d (t + m * r)
        else 0 := by
  filter_upwards [coeFn_multOp a (normalSol tMin tMax r a alpha m d),
    coeFn_normalSol hr a alpha m d] with t hm hs
  rw [hm, hs]
  by_cases htm : t ∈ Set.Icc (tMin - m * r) (tMax - m * r)
  · simp only [htm, ↓reduceIte]
    have hpi : 4 * Real.pi * r ≠ 0 := mul_ne_zero (by positivity) hr.ne'
    have hden1 : (4 * Real.pi * r)⁻¹ ^ 2 + alpha ^ 2 * a t ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (inv_ne_zero hpi)) (by positivity)).ne'
    have hden2 : 1 + (4 * Real.pi * r * alpha * a t) ^ 2 ≠ 0 := by positivity
    calc
      a t * (((4 * Real.pi * r)⁻¹ ^ 2 + alpha ^ 2 * a t ^ 2)⁻¹ *
          (4 * Real.pi * r)⁻¹ * d (t + m * r)) =
          (a t * ((4 * Real.pi * r)⁻¹ ^ 2 + alpha ^ 2 * a t ^ 2)⁻¹ *
            (4 * Real.pi * r)⁻¹) * d (t + m * r) := by ring
      _ = (4 * Real.pi * r * a t) / (1 + (4 * Real.pi * r * alpha * a t) ^ 2) *
          d (t + m * r) := by congr 1; field_simp [hpi, hden1, hden2]
  · simp [htm]

/-- Set-integral representation of `e[m, w_α[m; d]; d]` over `[tMin, tMax]`. -/
theorem relError_normalSol_eq_setIntegral {tMin tMax r : ℝ} (hr : 0 < r)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    relError tMin tMax r m (normalSol tMin tMax r a alpha m d) d =
      (1 / (2 * ‖d‖ ^ 2)) *
        ∫ t in Set.Icc tMin tMax,
          (4 * Real.pi * r * alpha * a (t - m * r)) ^ 4 /
            (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2 := by
  let f := forwardOp tMin tMax r m (normalSol tMin tMax r a alpha m d) - d
  have hnorm_sq : ‖f‖ ^ 2 = ∫ t in Set.Icc tMin tMax,
      (4 * Real.pi * r * alpha * a (t - m * r)) ^ 4 /
        (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq f]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (forwardOp tMin tMax r m (normalSol tMin tMax r a alpha m d)) d,
      coeFn_forwardOp_normalSol hr a alpha m d] with t hsub hF
    rw [hsub, Pi.sub_apply, hF, Real.norm_eq_abs, sq_abs]
    let y := 4 * Real.pi * r * alpha * a (t - m * r)
    have hden : 1 + y ^ 2 ≠ 0 := by positivity
    calc
      ((1 + y ^ 2)⁻¹ * d t - d t) ^ 2 = ((1 + y ^ 2)⁻¹ - 1) ^ 2 * d t ^ 2 := by ring
      _ = y ^ 4 / (1 + y ^ 2) ^ 2 * d t ^ 2 := by congr 1; field_simp [hden]; ring
  have hd_ne : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  rw [relError_def, show forwardOp tMin tMax r m (normalSol tMin tMax r a alpha m d) - d = f
    from rfl, hnorm_sq]; field_simp [hd_ne]

/-- Set-integral representation of `g[w_α[m; d]; d]` over `[tMin, tMax]`. -/
theorem extPenalty_normalSol_eq_setIntegral {tMin tMax r : ℝ} (hr : 0 < r)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    extPenalty (multOp a) (normalSol tMin tMax r a alpha m d) d =
      (1 / (2 * ‖d‖ ^ 2)) *
        ∫ t in Set.Icc tMin tMax,
          (4 * Real.pi * r * a (t - m * r)) ^ 2 /
            (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2 := by
  have hnorm_sq : ‖multOp a (normalSol tMin tMax r a alpha m d)‖ ^ 2 =
      ∫ t in Set.Icc tMin tMax,
        (4 * Real.pi * r * a (t - m * r)) ^ 2 /
          (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (multOp a (normalSol tMin tMax r a alpha m d))]
    have h1 :
        ∫ t, ‖(multOp a (normalSol tMin tMax r a alpha m d) : ℝ → ℝ) t‖ ^ 2 ∂volume =
          ∫ t, (Set.Icc tMin tMax).indicator
            (fun u ↦ (4 * Real.pi * r * a (u - m * r)) ^ 2 /
              (1 + (4 * Real.pi * r * alpha * a (u - m * r)) ^ 2) ^ 2 * d u ^ 2)
            (t + m * r) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_multOp_normalSol hr a alpha m d] with t ht
      rw [ht, Real.norm_eq_abs, sq_abs]
      by_cases htm : t ∈ Set.Icc (tMin - m * r) (tMax - m * r)
      · have hts : t + m * r ∈ Set.Icc tMin tMax := ⟨by linarith [htm.1], by linarith [htm.2]⟩
        simp only [htm, ↓reduceIte, Set.indicator_of_mem hts, add_sub_cancel_right,
          mul_pow, div_pow]
      · have hts : t + m * r ∉ Set.Icc tMin tMax :=
          fun h ↦ htm ⟨by linarith [h.1], by linarith [h.2]⟩
        simp [htm, hts]
    rw [h1, integral_add_right_eq_self _ (m * r), integral_indicator measurableSet_Icc]
  have hd_ne : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  rw [extPenalty_def, hnorm_sq]
  generalize ∫ t in Set.Icc tMin tMax,
      (4 * Real.pi * r * a (t - m * r)) ^ 2 /
        (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2 = I
  field_simp [hd_ne]

/-- Set-integral representation of `\tilde{J}_α[m; d]` over `[tMin, tMax]`. -/
theorem vpmObj_eq_setIntegral {tMin tMax r : ℝ} (hr : 0 < r)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    vpmObj tMin tMax r (multOp a) alpha m d =
      (1 / (2 * ‖d‖ ^ 2)) *
        ∫ t in Set.Icc tMin tMax,
          (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2 /
            (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) * d t ^ 2 := by
  rw [vpmObj_eq_extObj_normalSol hr _ _ _ hd, extObj_def,
    relError_normalSol_eq_setIntegral hr _ _ _ hd, extPenalty_normalSol_eq_setIntegral hr _ _ _ hd]
  have hint1 := integrableOn_relError_normalSol tMin tMax r a alpha m d
  have hint2 := (integrableOn_extPenalty_normalSol tMin tMax r a alpha m d).const_mul (alpha ^ 2)
  rw [mul_left_comm (alpha ^ 2), ← integral_const_mul (alpha ^ 2), ← mul_add,
    ← integral_add hint1 hint2]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  let y := 4 * Real.pi * r * alpha * a (t - m * r)
  have hden : 1 + y ^ 2 ≠ 0 := by positivity
  have hmul : alpha ^ 2 * (4 * Real.pi * r * a (t - m * r)) ^ 2 = y ^ 2 := by
    dsimp only [y]; ring
  calc
    y ^ 4 / (1 + y ^ 2) ^ 2 * d t ^ 2 +
        alpha ^ 2 * ((4 * Real.pi * r * a (t - m * r)) ^ 2 / (1 + y ^ 2) ^ 2 * d t ^ 2) =
        (y ^ 4 / (1 + y ^ 2) ^ 2 + y ^ 2 / (1 + y ^ 2) ^ 2) * d t ^ 2 := by rw [← hmul]; ring
    _ = y ^ 2 / (1 + y ^ 2) * d t ^ 2 := by congr 1; field_simp [hden]; ring

/-- Interval-integral representation of `e[m, w_α[m; d]; d]` for `tMin ≤ tMax`, `0 < r`, and
`d ≠ 0`. -/
theorem relError_normalSol_eq_of_le {tMin tMax r : ℝ} (hr : 0 < r) (ht : tMin ≤ tMax)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    relError tMin tMax r m (normalSol tMin tMax r a alpha m d) d =
      (1 / (2 * ‖d‖ ^ 2)) *
        ∫ t in tMin..tMax,
          (4 * Real.pi * r * alpha * a (t - m * r)) ^ 4 /
            (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2 := by
  rw [relError_normalSol_eq_setIntegral hr _ _ _ hd, intervalIntegral.integral_of_le ht,
    integral_Icc_eq_integral_Ioc]

/-- Interval-integral representation of `g[w_α[m; d]; d]` for `tMin ≤ tMax`, `0 < r`, and
`d ≠ 0`. -/
theorem extPenalty_normalSol_eq_of_le {tMin tMax r : ℝ} (hr : 0 < r) (ht : tMin ≤ tMax)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    extPenalty (multOp a) (normalSol tMin tMax r a alpha m d) d =
      (1 / (2 * ‖d‖ ^ 2)) *
        ∫ t in tMin..tMax,
          (4 * Real.pi * r * a (t - m * r)) ^ 2 /
            (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2 := by
  rw [extPenalty_normalSol_eq_setIntegral hr _ _ _ hd, intervalIntegral.integral_of_le ht,
    integral_Icc_eq_integral_Ioc]

/-- Interval-integral representation of `\tilde{J}_α[m; d]` for `tMin ≤ tMax`, `0 < r`, and
`d ≠ 0`. -/
theorem vpmObj_eq_integral_of_le {tMin tMax r : ℝ} (hr : 0 < r) (ht : tMin ≤ tMax)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    vpmObj tMin tMax r (multOp a) alpha m d =
      (1 / (2 * ‖d‖ ^ 2)) *
        ∫ t in tMin..tMax,
          (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2 /
            (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) * d t ^ 2 := by
  rw [vpmObj_eq_setIntegral hr _ _ _ hd, intervalIntegral.integral_of_le ht,
    integral_Icc_eq_integral_Ioc]

/-- Explicit integral formula for `e[m, w_α[m; d]; d]`. -/
theorem relError_normalSol_eq {tMin tMax r : ℝ} (hr : 0 < r)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    relError tMin tMax r m (normalSol tMin tMax r a alpha m d) d =
      (1 / (2 * ‖d‖ ^ 2)) *
        ∫ t in tMin..tMax,
          (4 * Real.pi * r * alpha * a (t - m * r)) ^ 4 /
            (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2 :=
  relError_normalSol_eq_of_le hr (tMin_lt_tMax_of_data_ne_zero hd).le a alpha m hd

/-- Explicit integral formula for `g[w_α[m; d]; d]`. -/
theorem extPenalty_normalSol_eq {tMin tMax r : ℝ} (hr : 0 < r)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    extPenalty (multOp a) (normalSol tMin tMax r a alpha m d) d =
      (1 / (2 * ‖d‖ ^ 2)) *
        ∫ t in tMin..tMax,
          (4 * Real.pi * r * a (t - m * r)) ^ 2 /
            (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2 :=
  extPenalty_normalSol_eq_of_le hr (tMin_lt_tMax_of_data_ne_zero hd).le a alpha m hd

/-- Explicit integral formula for `\tilde{J}_α[m; d]`. -/
theorem vpmObj_eq_integral {tMin tMax r : ℝ} (hr : 0 < r)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    vpmObj tMin tMax r (multOp a) alpha m d =
      (1 / (2 * ‖d‖ ^ 2)) *
        ∫ t in tMin..tMax,
          (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2 /
            (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) * d t ^ 2 :=
  vpmObj_eq_integral_of_le hr (tMin_lt_tMax_of_data_ne_zero hd).le a alpha m hd

end Papers.arxiv_2110_15494

end
