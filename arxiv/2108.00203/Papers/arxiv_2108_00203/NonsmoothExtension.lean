module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Aïcha Balhag, Zaki Chbani,
   and Hassan Riahi, "Damped inertial dynamics with vanishing Tikhonov regularization: strong
   asymptotic convergence towards the minimum norm solution", arXiv:2108.00203v1 (2021),
   https://arxiv.org/abs/2108.00203 (J. Differential Equations, 2022, DOI
   https://doi.org/10.1016/j.jde.2021.12.005). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md. -/

public import Papers.arxiv_2108_00203.CauchyWellPosed

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2108_00203.TikhonovTrajectory

/-!
# Nonsmooth Extension via Moreau–Yosida Regularization (`(TRIGS)_θ`)

Extension of the damped inertial Tikhonov regularization dynamics `(TRIGS)` from `C¹` convex
objectives to proper, lower semicontinuous, convex extended-real functionals `φ : H → EReal` on an
arbitrary real Hilbert space `H` by replacing `φ` with its Moreau–Yosida envelope
`TauCeti.moreauEnvelope φ θ` (`θ > 0`):

1. **Standing assumptions `(\mathcal{H}_0)` for `TauCeti.moreauEnvelope φ θ`**:
   - `Papers.arxiv_2108_00203.contDiff_moreauEnvelope`: `C¹` regularity of `TauCeti.moreauEnvelope
     φ θ`
     from its Fréchet gradient formula and `θ⁻¹`-Lipschitz gradient continuity.
   - `Papers.arxiv_2108_00203.isConvexC1Min_moreauEnvelope` and
     `Papers.arxiv_2108_00203.isLipschitzOnBounded_gradient_moreauEnvelope`: verification of all
     standing objective and gradient hypotheses of `(TRIGS)` for `TauCeti.moreauEnvelope φ θ`.
   - `Papers.arxiv_2108_00203.trigsMinNorm_moreauEnvelope`,
     `Papers.arxiv_2108_00203.moreauEnvelope_trigsMinNorm_eq`,
     `Papers.arxiv_2108_00203.toReal_proximalMap_sub_minNormArgmin_nonneg`, and
     `Papers.arxiv_2108_00203.moreauEnvelope_sub_minNormArgmin_eq`: preservation of the
     minimum-norm
     global minimizer `ConvexTikhonov.minNormArgmin φ` and decomposition of the Moreau envelope
     value gap
     into the proximal objective gap plus `(2 * θ)⁻¹ * ‖x - prox_{θ φ}(x)‖ ^ 2`.
2. **Global well-posedness of `(TRIGS)_θ`**:
   - `Papers.arxiv_2108_00203.existsUnique_trigsSol_moreauEnvelope`: global existence, uniqueness,
     energy monotonicity, and dissipation integrability on `[t₀, +∞)` for `(TRIGS)_θ` along any
     Tikhonov schedule `IsTikhonovSchedule ε t₀`.
3. **Asymptotic convergence rates and strong minimum-norm convergence for `ε(t) = t ^ (-p)`**:
   - `Papers.arxiv_2108_00203.trigs_moreauEnvelope_rpow_neg_convergence`: for `0 < p < 2`, `0 <
     θ`,
     `0 < δ`, and `0 < t₀`, every solution `x` of `(TRIGS)_θ` satisfies
     `(φ (prox_{θ φ}(x(t)))).toReal - (φ x^*).toReal = O(t ^ (-p))`,
     `‖x(t) - prox_{θ φ}(x(t))‖ ^ 2 = O(t ^ (-p))`,
     `‖x(t) - x_{ε(t)}‖ ^ 2 = O(t ^ (-((2 - p) / 2)))` (where `x_{ε(t)}` is the Tikhonov
     regularized point of `TauCeti.moreauEnvelope φ θ`), and both `x(t)` and `prox_{θ φ}(x(t))`
     converge strongly in `H` to `x^* = ConvexTikhonov.minNormArgmin φ`.
4. **Concrete nonsmooth witness**:
   - `Papers.arxiv_2108_00203.not_contDiff_abs_sub_one_real`,
     `Papers.arxiv_2108_00203.minNormArgmin_abs_sub_one_ereal`, and
     `Papers.arxiv_2108_00203.exists_trigsSol_moreauEnvelope_abs_sub_one_real`: explicit
     instantiation
     on `φ(x) = ((|x - 1| : ℝ) : EReal)` on `ℝ` (which is not `C¹`) with `θ = 1`, `p = 1`,
     `δ = 1`, `t₀ = 1`, and `(x₀, v₀) = (0, 0)`, yielding a global `(TRIGS)_1` trajectory with
     `O(1 / t)` proximal value and step rates, `O(1 / √t)` squared distance to the Tikhonov curve,
     and strong convergence of `x(t)` and `prox_{1 · φ}(x(t))` to `1`.

## Main declarations

* `Papers.arxiv_2108_00203.contDiff_moreauEnvelope`,
  `Papers.arxiv_2108_00203.isConvexC1Min_moreauEnvelope`,
  `Papers.arxiv_2108_00203.isLipschitzOnBounded_gradient_moreauEnvelope`,
  `Papers.arxiv_2108_00203.trigsMinNorm_moreauEnvelope`,
  `Papers.arxiv_2108_00203.moreauEnvelope_trigsMinNorm_eq`,
  `Papers.arxiv_2108_00203.toReal_proximalMap_sub_minNormArgmin_nonneg`,
  `Papers.arxiv_2108_00203.moreauEnvelope_sub_minNormArgmin_eq`,
  `Papers.arxiv_2108_00203.existsUnique_trigsSol_moreauEnvelope`,
  `Papers.arxiv_2108_00203.trigs_moreauEnvelope_rpow_neg_convergence`,
  `Papers.arxiv_2108_00203.not_contDiff_abs_sub_one_real`,
  `Papers.arxiv_2108_00203.minNormArgmin_abs_sub_one_ereal`,
  `Papers.arxiv_2108_00203.exists_trigsSol_moreauEnvelope_abs_sub_one_real`.

## Source correspondence

* `ABCR_Strong_Tikhonov_July_30_2021-JDE.tex`, Section 4
  (`\label{non-smooth}`, lines 1074–1132):
  - Moreau envelope regularity, gradient Lipschitz continuity, and minimizer preservation
    (`\eqref{def:prox}`, lines 1076–1100): `contDiff_moreauEnvelope`,
    `isConvexC1Min_moreauEnvelope`, `isLipschitzOnBounded_gradient_moreauEnvelope`,
    `trigsMinNorm_moreauEnvelope`, `moreauEnvelope_trigsMinNorm_eq`.
  - Global Cauchy well-posedness of `\mathrm{(TRIGS)}_\theta` (lines 1097–1100, Appendix A
    `\label{Cauchy-weel-posed}`): `existsUnique_trigsSol_moreauEnvelope`.
  - Value-gap decomposition and nonsmooth polynomial-schedule convergence theorem (lines 1104–1131):
    `toReal_proximalMap_sub_minNormArgmin_nonneg`, `moreauEnvelope_sub_minNormArgmin_eq`,
    `trigs_moreauEnvelope_rpow_neg_convergence`.

## Formalization Notes

None.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2108_00203

/-! ### 1. Standing assumptions `(ℋ₀)` and Moreau decomposition for `moreauEnvelope` -/

section MoreauStanding

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a proper, lower semicontinuous functional `φ : H → EReal` with convex real epigraph on a
real Hilbert space `H` and `0 < θ`, the Moreau–Yosida envelope `TauCeti.moreauEnvelope φ θ` is of
class `C¹`. -/
theorem contDiff_moreauEnvelope {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {θ : ℝ≥0} (hθ : 0 < θ) :
    ContDiff ℝ 1 (TauCeti.moreauEnvelope φ θ) := by
  have hdiff : Differentiable ℝ (TauCeti.moreauEnvelope φ θ) :=
    TauCeti.differentiable_moreauEnvelope hφ hconv hlsc hθ
  have hgrad_cont : Continuous (gradient (TauCeti.moreauEnvelope φ θ)) :=
    (TauCeti.lipschitzWith_gradient_moreauEnvelope hφ hconv hlsc hθ).continuous
  have hfderiv_eq : fderiv ℝ (TauCeti.moreauEnvelope φ θ) =
      fun x ↦ InnerProductSpace.toDual ℝ H (gradient (TauCeti.moreauEnvelope φ θ) x) := by
    ext x v
    rw [(hdiff x).hasGradientAt.hasFDerivAt.fderiv]
  refine contDiff_one_iff_fderiv.mpr ⟨hdiff, ?_⟩
  rw [hfderiv_eq]
  exact (InnerProductSpace.toDual ℝ H).continuous.comp hgrad_cont

/-- For a proper, lower semicontinuous functional `φ : H → EReal` with convex real epigraph,
nonempty global minimizer set, and `0 < θ`, the Moreau–Yosida envelope
`TauCeti.moreauEnvelope φ θ` satisfies `IsConvexC1Min`. -/
theorem isConvexC1Min_moreauEnvelope {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hne : (ConvexTikhonov.argminSet φ).Nonempty) {θ : ℝ≥0} (hθ : 0 < θ) :
    IsConvexC1Min (TauCeti.moreauEnvelope φ θ) := by
  refine isConvexC1Min_iff.mpr ⟨TauCeti.convexOn_moreauEnvelope hφ hconv hlsc hθ,
    contDiff_moreauEnvelope hφ hconv hlsc hθ, ?_⟩
  rwa [ConvexTikhonov.argminSet_coe_moreauEnvelope hφ hconv hlsc hθ]

/-- For a proper, lower semicontinuous functional `φ : H → EReal` with convex real epigraph and
`0 < θ`, `gradient (TauCeti.moreauEnvelope φ θ)` is globally `θ⁻¹`-Lipschitz and hence satisfies
`IsLipschitzOnBounded`. -/
theorem isLipschitzOnBounded_gradient_moreauEnvelope {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {θ : ℝ≥0} (hθ : 0 < θ) :
    IsLipschitzOnBounded (gradient (TauCeti.moreauEnvelope φ θ)) := by
  have hlip := TauCeti.lipschitzWith_gradient_moreauEnvelope hφ hconv hlsc hθ
  refine isLipschitzOnBounded_iff.mpr fun _ ↦ ⟨(θ⁻¹ : ℝ≥0), NNReal.coe_nonneg _, fun x _ y _ ↦ ?_⟩
  simpa only [dist_eq_norm] using hlip.dist_le_mul x y

/-- The minimum-norm global minimizer of `TauCeti.moreauEnvelope φ θ` coincides with
`ConvexTikhonov.minNormArgmin φ` whenever `φ` is proper and lower semicontinuous with convex real
epigraph
and `0 < θ`. -/
theorem trigsMinNorm_moreauEnvelope {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {θ : ℝ≥0} (hθ : 0 < θ) :
    trigsMinNorm (TauCeti.moreauEnvelope φ θ) = ConvexTikhonov.minNormArgmin φ := by
  rw [trigsMinNorm_def]
  exact ConvexTikhonov.minNormArgmin_coe_moreauEnvelope hφ hconv hlsc hθ

/-- At `ConvexTikhonov.minNormArgmin φ`, the Moreau–Yosida envelope `TauCeti.moreauEnvelope φ θ`
attains
the real minimal value `(φ (ConvexTikhonov.minNormArgmin φ)).toReal`. -/
theorem moreauEnvelope_trigsMinNorm_eq {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hne : (ConvexTikhonov.argminSet φ).Nonempty) {θ : ℝ≥0} (hθ : 0 < θ) :
    TauCeti.moreauEnvelope φ θ (ConvexTikhonov.minNormArgmin φ) =
      (φ (ConvexTikhonov.minNormArgmin φ)).toReal :=
  ConvexTikhonov.moreauEnvelope_eq_toReal_of_mem_argminSet hφ hconv hlsc hθ
    (ConvexTikhonov.minNormArgmin_mem hne (ConvexTikhonov.isComplete_argminSet hlsc)
      (ConvexTikhonov.convex_argminSet hconv))

/-- Nonnegativity of the real objective gap `(φ (prox_{θ φ}(x))).toReal - (φ x^*).toReal` at any
point `x : H`, where `x^* = ConvexTikhonov.minNormArgmin φ`. -/
theorem toReal_proximalMap_sub_minNormArgmin_nonneg {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hne : (ConvexTikhonov.argminSet φ).Nonempty) {θ : ℝ≥0} (hθ : 0 < θ) (x : H) :
    0 ≤ (φ (TauCeti.proximalMap φ θ x)).toReal - (φ (ConvexTikhonov.minNormArgmin φ)).toReal := by
  have hxStar : ConvexTikhonov.minNormArgmin φ ∈ ConvexTikhonov.argminSet φ :=
    ConvexTikhonov.minNormArgmin_mem hne (ConvexTikhonov.isComplete_argminSet hlsc)
      (ConvexTikhonov.convex_argminSet hconv)
  have hle : (φ (ConvexTikhonov.minNormArgmin φ)).toReal ≤ (φ (TauCeti.proximalMap φ θ x)).toReal :=
    EReal.toReal_le_toReal (ConvexTikhonov.apply_le_of_mem_argminSet hxStar _)
      (hφ.ne_bot _) (TauCeti.apply_proximalMap_ne_top hφ hconv hlsc hθ x)
  exact sub_nonneg.mpr hle

/-- Exact decomposition of the Moreau–Yosida envelope value gap:
`moreauEnvelope φ θ x - (φ x^*).toReal = ((φ (prox_{θ φ}(x))).toReal - (φ x^*).toReal) +`
`‖x - prox_{θ φ}(x)‖ ^ 2 / (2 * θ)`. -/
theorem moreauEnvelope_sub_minNormArgmin_eq {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {θ : ℝ≥0} (hθ : 0 < θ) (x : H) :
    TauCeti.moreauEnvelope φ θ x - (φ (ConvexTikhonov.minNormArgmin φ)).toReal =
      ((φ (TauCeti.proximalMap φ θ x)).toReal - (φ (ConvexTikhonov.minNormArgmin φ)).toReal) +
        ‖x - TauCeti.proximalMap φ θ x‖ ^ 2 / (2 * θ) := by
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hθ x]
  ring

end MoreauStanding

/-! ### 2. Global Cauchy well-posedness of `(TRIGS)_θ` -/

section MoreauWellPosed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Global existence, uniqueness, and energy dissipation for `(TRIGS)_θ`**: for any proper,
lower semicontinuous functional `φ : H → EReal` with convex real epigraph and nonempty minimizer
set, Moreau parameter `0 < θ`, Tikhonov schedule `IsTikhonovSchedule ε t₀`, damping `0 < δ`, and
initial state `(x₀, v₀) : H × H`, there exists a unique global classical solution on `[t₀, +∞)` of
`(TRIGS)` applied to `TauCeti.moreauEnvelope φ θ`, with nonincreasing global energy and integrable
viscous dissipation on `[t₀, +∞)`. -/
theorem existsUnique_trigsSol_moreauEnvelope {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hne : (ConvexTikhonov.argminSet φ).Nonempty) {θ : ℝ≥0} (hθ : 0 < θ)
    {ε : ℝ → ℝ} {δ t₀ : ℝ} (hε : IsTikhonovSchedule ε t₀) (hδ : 0 < δ) (x₀ v₀ : H) :
    ∃ x x' x'' : ℝ → H,
      x t₀ = x₀ ∧ x' t₀ = v₀ ∧ IsTrigsSol (TauCeti.moreauEnvelope φ θ) ε δ x x' x'' t₀ ∧
      AntitoneOn (trigsGlobalEnergy (TauCeti.moreauEnvelope φ θ) ε x x') (Set.Ici t₀) ∧
      IntegrableOn (fun t ↦ Real.sqrt (ε t) * ‖x' t‖ ^ 2) (Set.Ici t₀) volume ∧
      (∀ y y' y'' : ℝ → H, y t₀ = x₀ → y' t₀ = v₀ →
        IsTrigsSol (TauCeti.moreauEnvelope φ θ) ε δ y y' y'' t₀ →
        ∀ t ≥ t₀, y t = x t ∧ y' t = x' t ∧ y'' t = x'' t) :=
  existsUnique_trigsSol (isConvexC1Min_moreauEnvelope hφ hconv hlsc hne hθ)
    (isLipschitzOnBounded_gradient_moreauEnvelope hφ hconv hlsc hθ) hε hδ x₀ v₀

end MoreauWellPosed

/-! ### 3. Polynomial-schedule convergence rates and strong convergence for `(TRIGS)_θ` -/

section NonsmoothConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Convergence rates and strong minimum-norm convergence for `(TRIGS)_θ` under polynomial
Tikhonov schedules**: let `φ : H → EReal` be proper, lower semicontinuous, and have convex real
epigraph with `(ConvexTikhonov.argminSet φ).Nonempty`, let `0 < θ`, `0 < p < 2`, `0 < δ`, `0 < t₀`,
and
let `x` solve `(TRIGS)` for `TauCeti.moreauEnvelope φ θ` with `ε(t) = t ^ (-p)`. Then as
`t → +∞`:
1. `(φ (prox_{θ φ}(x(t)))).toReal - (φ x^*).toReal = O(t ^ (-p))`,
2. `‖x(t) - prox_{θ φ}(x(t))‖ ^ 2 = O(t ^ (-p))`,
3. `‖x(t) - x_{ε(t)}‖ ^ 2 = O(t ^ (-((2 - p) / 2)))`, where
   `x_{ε(t)} = trigsTikhonovPoint (TauCeti.moreauEnvelope φ θ) (fun s ↦ s ^ (-p)) t` is the
   Tikhonov regularized point of the Moreau envelope `TauCeti.moreauEnvelope φ θ`,
4. `x(t) → x^*` strongly in `H`, and
5. `prox_{θ φ}(x(t)) → x^*` strongly in `H`,
where `x^* = ConvexTikhonov.minNormArgmin φ`. -/
theorem trigs_moreauEnvelope_rpow_neg_convergence {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hne : (ConvexTikhonov.argminSet φ).Nonempty) {θ : ℝ≥0} (hθ : 0 < θ)
    {p δ t₀ : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2) (hδ : 0 < δ) (ht₀ : 0 < t₀)
    {x x' x'' : ℝ → H}
    (hsol : IsTrigsSol (TauCeti.moreauEnvelope φ θ) (fun t ↦ t ^ (-p)) δ x x' x'' t₀) :
    Asymptotics.IsBigO atTop
        (fun t ↦ (φ (TauCeti.proximalMap φ θ (x t))).toReal -
          (φ (ConvexTikhonov.minNormArgmin φ)).toReal) (fun t ↦ t ^ (-p)) ∧
      Asymptotics.IsBigO atTop
        (fun t ↦ ‖x t - TauCeti.proximalMap φ θ (x t)‖ ^ 2) (fun t ↦ t ^ (-p)) ∧
      Asymptotics.IsBigO atTop
        (fun t ↦ ‖x t - trigsTikhonovPoint (TauCeti.moreauEnvelope φ θ)
          (fun s ↦ s ^ (-p)) t‖ ^ 2) (fun t ↦ t ^ (-((2 - p) / 2))) ∧
      Tendsto x atTop (𝓝 (ConvexTikhonov.minNormArgmin φ)) ∧
      Tendsto (fun t ↦ TauCeti.proximalMap φ θ (x t)) atTop
        (𝓝 (ConvexTikhonov.minNormArgmin φ)) := by
  let f : H → ℝ := TauCeti.moreauEnvelope φ θ
  let ε : ℝ → ℝ := fun t ↦ t ^ (-p)
  have hf : IsConvexC1Min f := isConvexC1Min_moreauEnvelope hφ hconv hlsc hne hθ
  have hε : IsTikhonovSchedule ε t₀ := isTikhonovSchedule_rpow_neg hp₀ ht₀
  have hθ_pos : (0 : ℝ) < θ := NNReal.coe_pos.mpr hθ
  obtain ⟨a, c, lam, t₁, hH1⟩ := exists_h1_rpow_neg hδ hp₀ hp₂ ht₀
  let τ : ℝ → ℝ := fun s ↦ lam * Real.sqrt (ε s)
  have ht₀₁ : t₀ ≤ t₁ := hH1.le_start
  have he₁_nn : 0 ≤ lyapunovEnergy f ε τ x x' t₁ :=
    lyapunovEnergy_nonneg hf.convexOn hf.continuous τ x x' (hε.pos ht₀₁)
  obtain ⟨t₂, ht₁₂, C, hC, hRhs⟩ :=
    lyapEnergyRhs_rpow_neg_bound hp₀ hp₂ ht₀ hH1 (sq_nonneg ‖trigsMinNorm f‖) he₁_nn
  have hE_le : ∀ t ≥ t₂, lyapunovEnergy f ε τ x x' t ≤ C * t ^ (-(p + 2) / 2) := fun t ht ↦
    (trigs_lyapunov_bound hf hH1 hsol (ht₁₂.trans ht)).trans (hRhs t ht)
  have hf_min : f (trigsMinNorm f) = (φ (ConvexTikhonov.minNormArgmin φ)).toReal := by
    dsimp only [f]
    rw [trigsMinNorm_moreauEnvelope hφ hconv hlsc hθ,
      moreauEnvelope_trigsMinNorm_eq hφ hconv hlsc hne hθ]
  let K : ℝ := C + ‖trigsMinNorm f‖ ^ 2 / 2
  have hval_le : ∀ t ≥ max t₂ 1,
      f (x t) - (φ (ConvexTikhonov.minNormArgmin φ)).toReal ≤ K * t ^ (-p) := by
    intro t ht
    have ht₂ : t₂ ≤ t := (le_max_left _ _).trans ht
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
    have hsub := sub_min_le_lyapunovEnergy_add hf τ x x' (hε.pos (ht₀₁.trans (ht₁₂.trans ht₂)))
    rw [hf_min] at hsub
    have hrpow : t ^ (-(p + 2) / 2) ≤ t ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have hEt : lyapunovEnergy f ε τ x x' t ≤ C * t ^ (-p) :=
      (hE_le t ht₂).trans (mul_le_mul_of_nonneg_left hrpow hC.le)
    dsimp only [ε, K] at hsub ⊢
    linarith
  have hE_div : ∀ t ≥ max t₂ 1,
      lyapunovEnergy f ε τ x x' t / ε t ≤ C * t ^ (-((2 - p) / 2)) := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
    have hdiv := div_le_div_of_nonneg_right (hE_le t ((le_max_left _ _).trans ht))
      (Real.rpow_pos_of_pos ht_pos (-p)).le
    have hpow_eq : C * t ^ (-(p + 2) / 2) / t ^ (-p) = C * t ^ (-((2 - p) / 2)) := by
      rw [mul_div_assoc, ← Real.rpow_sub ht_pos]; congr 2; ring
    simpa only [ε, hpow_eq] using hdiv
  have hbigO_val : Asymptotics.IsBigO atTop
      (fun t ↦ (φ (TauCeti.proximalMap φ θ (x t))).toReal -
        (φ (ConvexTikhonov.minNormArgmin φ)).toReal) (fun t ↦ t ^ (-p)) := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [eventually_ge_atTop (max t₂ 1)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
    have hgap_nn := toReal_proximalMap_sub_minNormArgmin_nonneg hφ hconv hlsc hne hθ (x t)
    have hprox_nn : 0 ≤ ‖x t - TauCeti.proximalMap φ θ (x t)‖ ^ 2 / (2 * (θ : ℝ)) := by positivity
    have hdecomp := moreauEnvelope_sub_minNormArgmin_eq hφ hconv hlsc hθ (x t)
    rw [Real.norm_of_nonneg hgap_nn, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le (-p))]
    linarith [hval_le t ht]
  have hbigO_prox : Asymptotics.IsBigO atTop
      (fun t ↦ ‖x t - TauCeti.proximalMap φ θ (x t)‖ ^ 2) (fun t ↦ t ^ (-p)) := by
    refine Asymptotics.IsBigO.of_bound (2 * (θ : ℝ) * K) ?_
    filter_upwards [eventually_ge_atTop (max t₂ 1)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
    have hgap_nn := toReal_proximalMap_sub_minNormArgmin_nonneg hφ hconv hlsc hne hθ (x t)
    have hdecomp := moreauEnvelope_sub_minNormArgmin_eq hφ hconv hlsc hθ (x t)
    have hdiv_le : ‖x t - TauCeti.proximalMap φ θ (x t)‖ ^ 2 / (2 * (θ : ℝ)) ≤ K * t ^ (-p) := by
      linarith [hval_le t ht]
    have hmul := mul_le_mul_of_nonneg_left hdiv_le (by positivity : (0 : ℝ) ≤ 2 * θ)
    have hcancel : (2 * (θ : ℝ)) *
        (‖x t - TauCeti.proximalMap φ θ (x t)‖ ^ 2 / (2 * (θ : ℝ))) =
        ‖x t - TauCeti.proximalMap φ θ (x t)‖ ^ 2 := mul_div_cancel₀ _ (by positivity)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le (-p))]
    linarith
  have hbigO_tik : Asymptotics.IsBigO atTop
      (fun t ↦ ‖x t - trigsTikhonovPoint f ε t‖ ^ 2) (fun t ↦ t ^ (-((2 - p) / 2))) := by
    refine Asymptotics.IsBigO.of_bound (2 * C) ?_
    filter_upwards [eventually_ge_atTop (max t₂ 1)] with t ht
    have ht₀_le : t₀ ≤ t := ht₀₁.trans (ht₁₂.trans ((le_max_left _ _).trans ht))
    have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
    have hdist := norm_sub_trigsTikhonovPoint_sq_le hf.convexOn hf.continuous τ x x'
      (hε.pos ht₀_le)
    rw [mul_div_assoc] at hdist
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    linarith [hE_div t ht]
  have hlim_div : Tendsto (fun t ↦ lyapunovEnergy f ε τ x x' t / ε t) atTop (𝓝 0) := by
    have hrpow_zero : Tendsto (fun t : ℝ ↦ C * t ^ (-((2 - p) / 2))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by linarith : 0 < (2 - p) / 2)).const_mul C
    refine squeeze_zero' ?_ ?_ hrpow_zero
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      exact div_nonneg (lyapunovEnergy_nonneg hf.convexOn hf.continuous τ x x' (hε.pos ht))
        (hε.pos ht).le
    · filter_upwards [eventually_ge_atTop (max t₂ 1)] with t ht
      exact hE_div t ht
  have hx_tendsto : Tendsto x atTop (𝓝 (ConvexTikhonov.minNormArgmin φ)) := by
    have hx_f := tendsto_trigsMinNorm_of_tendsto_lyapunovEnergy_div hf hε hlim_div
    dsimp only [f] at hx_f
    rwa [trigsMinNorm_moreauEnvelope hφ hconv hlsc hθ] at hx_f
  have hprox_tendsto : Tendsto (fun t ↦ TauCeti.proximalMap φ θ (x t)) atTop
      (𝓝 (ConvexTikhonov.minNormArgmin φ)) := by
    have hprox_cont : Continuous (TauCeti.proximalMap φ θ) :=
      (TauCeti.lipschitzWith_proximalMap hφ hconv hlsc hθ).continuous
    have hxStar_mem : ConvexTikhonov.minNormArgmin φ ∈ ConvexTikhonov.argminSet φ :=
      ConvexTikhonov.minNormArgmin_mem hne (ConvexTikhonov.isComplete_argminSet hlsc)
        (ConvexTikhonov.convex_argminSet hconv)
    have hfix : TauCeti.proximalMap φ θ (ConvexTikhonov.minNormArgmin φ) =
        ConvexTikhonov.minNormArgmin φ :=
      (TauCeti.proximalMap_eq_self_iff_forall_le hφ hconv hlsc hθ _).mpr
        (ConvexTikhonov.mem_argminSet_iff.mp hxStar_mem)
    have hcomp := (hprox_cont.tendsto (ConvexTikhonov.minNormArgmin φ)).comp hx_tendsto
    rwa [hfix] at hcomp
  exact ⟨hbigO_val, hbigO_prox, hbigO_tik, hx_tendsto, hprox_tendsto⟩

end NonsmoothConvergence

/-! ### 4. Concrete nonsmooth witness (`φ(x) = |x - 1|` on `ℝ`) -/

section ConcreteNonsmoothWitness

/-- The shifted absolute-value function `x ↦ |x - 1|` on `ℝ` is not of class `C¹` (it fails to be
differentiable at `x = 1`), witnessing that `x ↦ ((|x - 1| : ℝ) : EReal)` lies strictly outside
the smooth `IsConvexC1Min` setting. -/
theorem not_contDiff_abs_sub_one_real : ¬ ContDiff ℝ 1 (fun x : ℝ ↦ |x - 1|) := by
  intro hc1
  have hdiff : DifferentiableAt ℝ (fun x : ℝ ↦ |x - 1|) 1 := hc1.differentiable_one 1
  have hL :=
    (((hasDerivAt_id (1 : ℝ)).sub_const 1).fun_neg.hasDerivWithinAt (s := Set.Iio 1)).congr
      (f₁ := fun x : ℝ ↦ |x - 1|) (fun x hx ↦ abs_of_neg (sub_neg.mpr hx))
      (by simp only [id_eq, sub_self, abs_zero, neg_zero])
  have hR :=
    (((hasDerivAt_id (1 : ℝ)).sub_const 1).hasDerivWithinAt (s := Set.Ioi 1)).congr
      (f₁ := fun x : ℝ ↦ |x - 1|) (fun x hx ↦ abs_of_pos (sub_pos.mpr hx))
      (by simp only [id_eq, sub_self, abs_zero])
  have hL_eq := hL.derivWithin (uniqueDiffWithinAt_Iio 1)
  have hR_eq := hR.derivWithin (uniqueDiffWithinAt_Ioi 1)
  have hL_deriv := hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 1)
  have hR_deriv := hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 1)
  linarith

private lemma argminSet_abs_sub_one_ereal :
    ConvexTikhonov.argminSet (fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal)) = {1} := by
  ext x
  rw [ConvexTikhonov.mem_argminSet_coe_iff, isMinOn_univ_iff, Set.mem_singleton_iff]
  constructor
  · intro hmin
    have hle : |x - 1| ≤ |1 - 1| := hmin 1
    rw [sub_self, abs_zero] at hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  · rintro rfl y
    rw [sub_self, abs_zero]
    exact abs_nonneg (y - 1)

private lemma convex_epigraph_abs_sub_one_ereal :
    Convex ℝ {p : ℝ × ℝ | ((|p.1 - 1| : ℝ) : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hlin : a * p₁.1 + b * p₂.1 - 1 = a * (p₁.1 - 1) + b * (p₂.1 - 1) := by
    calc a * p₁.1 + b * p₂.1 - 1
        = a * p₁.1 + b * p₂.1 - (a + b) * 1 := by rw [hab, mul_one]
      _ = a * (p₁.1 - 1) + b * (p₂.1 - 1) := by ring
  have htri : |a * p₁.1 + b * p₂.1 - 1| ≤ a * |p₁.1 - 1| + b * |p₂.1 - 1| := by
    rw [hlin]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  linarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

private lemma lowerSemicontinuous_abs_sub_one_ereal :
    LowerSemicontinuous (fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp
    (continuous_abs.comp (continuous_id.sub continuous_const))).lowerSemicontinuous

/-- The minimum-norm global minimizer of `x ↦ ((|x - 1| : ℝ) : EReal)` on `ℝ` is `1`. -/
theorem minNormArgmin_abs_sub_one_ereal :
    ConvexTikhonov.minNormArgmin (fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal)) = 1 :=
  ConvexTikhonov.minNormArgmin_eq_of_singleton argminSet_abs_sub_one_ereal

/-- **Concrete nonsmooth `(TRIGS)_1` witness on `ℝ`**: for the nonsmooth proper convex lower
semicontinuous functional `φ(x) = ((|x - 1| : ℝ) : EReal)` (whose underlying real function is not
`C¹`) with Moreau parameter `θ = 1`, polynomial schedule `ε(t) = t ^ (-1)`, damping `δ = 1`,
initial time `t₀ = 1`, and initial state `(0, 0)`, there exists a global classical `(TRIGS)_1`
trajectory `x` on `[1, +∞)` such that `x(t)` and `prox_{1 · φ}(x(t))` both converge strongly to
`1 = ConvexTikhonov.minNormArgmin φ` with `|prox_{1 · φ}(x(t)) - 1| = O(1 / t)`,
`‖x(t) - prox_{1 · φ}(x(t))‖ ^ 2 = O(1 / t)`, and
`‖x(t) - x_{ε(t)}‖ ^ 2 = O(1 / √t)`. -/
theorem exists_trigsSol_moreauEnvelope_abs_sub_one_real :
    let φ : ℝ → EReal := fun x ↦ ((|x - 1| : ℝ) : EReal)
    let ε : ℝ → ℝ := fun t ↦ t ^ (-(1 : ℝ))
    ¬ ContDiff ℝ 1 (fun x : ℝ ↦ |x - 1|) ∧
      ConvexTikhonov.minNormArgmin φ = 1 ∧
      ∃ x x' x'' : ℝ → ℝ,
        x 1 = 0 ∧ x' 1 = 0 ∧
        IsTrigsSol (TauCeti.moreauEnvelope φ 1) ε 1 x x' x'' 1 ∧
        Asymptotics.IsBigO atTop (fun t ↦ |TauCeti.proximalMap φ 1 (x t) - 1|)
          (fun t ↦ 1 / t) ∧
        Asymptotics.IsBigO atTop (fun t ↦ ‖x t - TauCeti.proximalMap φ 1 (x t)‖ ^ 2)
          (fun t ↦ 1 / t) ∧
        Asymptotics.IsBigO atTop
          (fun t ↦ ‖x t - trigsTikhonovPoint (TauCeti.moreauEnvelope φ 1) ε t‖ ^ 2)
          (fun t ↦ 1 / Real.sqrt t) ∧
        Tendsto x atTop (𝓝 1) ∧
        Tendsto (fun t ↦ TauCeti.proximalMap φ 1 (x t)) atTop (𝓝 1) := by
  let φ : ℝ → EReal := fun x ↦ ((|x - 1| : ℝ) : EReal)
  let ε : ℝ → ℝ := fun t ↦ t ^ (-(1 : ℝ))
  have hφ : TauCeti.IsProper φ := TauCeti.isProper_coe (fun x : ℝ ↦ |x - 1|)
  have hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2} := convex_epigraph_abs_sub_one_ereal
  have hlsc : LowerSemicontinuous φ := lowerSemicontinuous_abs_sub_one_ereal
  have hne : (ConvexTikhonov.argminSet φ).Nonempty := by
    rw [argminSet_abs_sub_one_ereal]
    exact Set.singleton_nonempty 1
  have hmin_eq : ConvexTikhonov.minNormArgmin φ = 1 := minNormArgmin_abs_sub_one_ereal
  have hε : IsTikhonovSchedule ε 1 := isTikhonovSchedule_rpow_neg zero_lt_one zero_lt_one
  obtain ⟨x, x', x'', hx₀, hv₀, hsol, -, -, -⟩ :=
    existsUnique_trigsSol_moreauEnvelope hφ hconv hlsc hne (zero_lt_one : (0 : ℝ≥0) < 1)
      hε zero_lt_one 0 0
  obtain ⟨hO_val, hO_prox, hO_tik, hx_lim, hprox_lim⟩ :=
    trigs_moreauEnvelope_rpow_neg_convergence hφ hconv hlsc hne (zero_lt_one : (0 : ℝ≥0) < 1)
      zero_lt_one one_lt_two zero_lt_one zero_lt_one hsol
  have hev_inv : (fun t : ℝ ↦ t ^ (-(1 : ℝ))) =ᶠ[atTop] fun t ↦ 1 / t := by
    filter_upwards with t
    rw [Real.rpow_neg_one, one_div]
  have hev_sqrt : (fun t : ℝ ↦ t ^ (-((2 - (1 : ℝ)) / 2))) =ᶠ[atTop]
      fun t ↦ 1 / Real.sqrt t := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    rw [show -((2 - (1 : ℝ)) / 2) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg ht_pos.le, ← Real.sqrt_eq_rpow, one_div]
  have hev_val : (fun t ↦ (φ (TauCeti.proximalMap φ 1 (x t))).toReal -
      (φ (ConvexTikhonov.minNormArgmin φ)).toReal) =ᶠ[atTop]
      fun t ↦ |TauCeti.proximalMap φ 1 (x t) - 1| := by
    filter_upwards with t
    rw [hmin_eq]
    simp only [φ, EReal.toReal_coe, sub_self, abs_zero, sub_zero]
  rw [hmin_eq] at hx_lim hprox_lim
  refine ⟨not_contDiff_abs_sub_one_real, hmin_eq, x, x', x'', hx₀, hv₀, hsol,
    hO_val.congr' hev_val hev_inv, hO_prox.congr' EventuallyEq.rfl hev_inv,
    hO_tik.congr' EventuallyEq.rfl hev_sqrt, hx_lim, hprox_lim⟩

end ConcreteNonsmoothWitness

end Papers.arxiv_2108_00203

end
