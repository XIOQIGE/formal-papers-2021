module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "An application of a nonuniform global stability problem to the study of
   parametrized polynomial automorphisms", arXiv:2108.06416 (v8),
   https://arxiv.org/abs/2108.06416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06416.CubicPolynomialMaps
public import Papers.arxiv_2108_06416.Defs

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.GlobalRay
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Norm Inequality, Sub-Threshold Existence, and Bernoulli Blow-Up (`arXiv:2108.06416v8` §4)

Formalization of the equilibrium check `(G2)`, the norm differential inequality
`deriv (fun s ↦ ‖x s‖) t ≤ λ ‖x t‖ + C a(t) ‖x t‖³`, sub-threshold forward completeness in the
Bernoulli invariant ball `‖x₀‖ < √(-λ / (C A_max))`, global `(G1)` when `a(t) ≤ 0`, the explicit
super-threshold finite-time blow-up counterexample for the scalar comparison equation
`\label{auxiliaire}`, and the genuine 2-dimensional polynomial counterexample `rotatingCubicH`
proving that `λ < 0` together with `(i)`–`(iii)` (`\label{M_t}`), `\eqref{est-cubica}` + `H2)`,
and `H3)` (`\label{robustez}`) — encoded by `SatisfiesPolyPropI`–`SatisfiesPolyPropIV` — do not
imply `(G1)` in Step 1 of Theorem 2 (`\label{FT}`).

## Main declarations

* `Papers.arxiv_2108_06416.realify_shiftedLinearCubicPoly_eq`,
  `Papers.arxiv_2108_06416.satisfiesG2_realify_shiftedLinearCubic`:
  realification formula and origin equilibrium condition `(G2)` under `(ii)`–`(iii)`
  (`SatisfiesPolyPropII`).
* `Papers.arxiv_2108_06416.deriv_norm_le_cubic`:
  radial norm derivative formula and cubic Bernoulli differential inequality.
* `Papers.arxiv_2108_06416.exists_forwardSol_shiftedLinearCubic_subthreshold`,
  `Papers.arxiv_2108_06416.satisfiesG1_realify_shiftedLinearCubic_of_nonpos`:
  global forward completeness inside the sub-threshold ball and unconditionally when `a(t) ≤ 0`.
* `Papers.arxiv_2108_06416.bernoulliBlowupTime`,
  `Papers.arxiv_2108_06416.bernoulliBlowupSol`,
  `Papers.arxiv_2108_06416.bernoulli_comparison_blowup_counterexample`:
  explicit finite-time blow-up of `v' = λ v + μ v³` above the Bernoulli threshold `√(-λ / μ)`.
* `Papers.arxiv_2108_06416.rotatingCubicH`,
  `Papers.arxiv_2108_06416.satisfiesPolyPropI_rotatingCubicH`,
  `Papers.arxiv_2108_06416.satisfiesPolyPropII_rotatingCubicH`,
  `Papers.arxiv_2108_06416.satisfiesPolyPropIII_rotatingCubicH`,
  `Papers.arxiv_2108_06416.satisfiesPolyPropIV_rotatingCubicH`,
  `Papers.arxiv_2108_06416.rotating_cubic_blowup_counterexample`,
  `Papers.arxiv_2108_06416.not_satisfiesG1_realify_rotatingCubic`:
  rotating rank-1 nilpotent cubic family on `ℂ²` satisfying `SatisfiesPolyPropI`–
  `SatisfiesPolyPropIV` at `λ = -1` whose realified system fails `(G1)` by finite-time blow-up
  from `x₀ = (10, 0, 0, 0)` before `t = 1/3`.

## Source correspondence

* `main.tex` (`arXiv:2108.06416v8`, §4, lines 885–1168):
  `\label{M_t}` (`(i)`–`(iii)`, lines 892–906), Remark 11 (`\label{L4}`, `\label{est-cubica}`,
  lines 987–1063), and Theorem 2 (`\label{FT}`, `H1)`–`H3)`, `\label{robustez}`, Step 1,
  `\label{ODE-Pol}`, `\label{auxiliaire}`, lines 1114–1167).

## Formalization Notes

* In §4 (`main.tex:892–906`, `1114–1126`), `SatisfiesPolyPropI` encodes `(i)` (`main.tex:901`),
  `SatisfiesPolyPropII` bundles `(ii)` (`main.tex:903`, nilpotency of `JH_t`) and `(iii)`
  (`main.tex:905`, each `(H_i)_t` zero or homogeneous of degree `3`), `SatisfiesPolyPropIII`
  combines `\eqref{est-cubica}` from Remark 11 (`\label{L4}`, `main.tex:987–992`) with `H2)`
  (upper boundedness of `a`, `main.tex:1119`), and `SatisfiesPolyPropIV` encodes the positive-rate
  (`ε > 0`) existential Jacobian decay form of `H3)` (`\label{robustez}`, `main.tex:1120–1125`,
  matching Step 2 and the `e^{-t}` decay of `rotatingCubicH` for `0 < ε < 1`).
* Step 1 of Theorem 2 (`\label{FT}`, `main.tex:1137–1167`) claims at line 1165 that every
  solution of the scalar Bernoulli comparison equation `\label{auxiliaire}`
  (`v' = λ v + C |a|_∞ v³`, `main.tex:1160–1161`) is defined on `[t₀, +∞)` and hence deduces
  `(G1)` for `M_bar` (`\label{ODE-Pol}`, `main.tex:1141`) for arbitrary initial state `x₀`.
  Whenever `μ = C |a|_∞ > 0` and `λ < 0`, solutions with `v(t₀) > √(-λ / μ)` blow up in finite
  time (`bernoulli_comparison_blowup_counterexample`), and the full polynomial family
  `rotatingCubicH` with `λ = -1` satisfies `SatisfiesPolyPropI`–`SatisfiesPolyPropIV` while
  failing `(G1)` via finite-time blow-up from `x₀ = (10, 0, 0, 0)` before `t = 1/3`
  (`rotating_cubic_blowup_counterexample`, `not_satisfiesG1_realify_rotatingCubic`).
* Sub-threshold forward existence holds on the invariant ball `‖x₀‖ < √(-λ / (C A_max))`
  (`exists_forwardSol_shiftedLinearCubic_subthreshold`), and global `(G1)` holds when
  `a(t) ≤ 0` on `[0, +∞)` (`satisfiesG1_realify_shiftedLinearCubic_of_nonpos`).
-/

public section

namespace Papers.arxiv_2108_06416

open Filter Function Set
open scoped NNReal Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "CEuc " n:arg => EuclideanSpace ℂ (Fin n)

/-! ### 1. Radial Norm Inequality, Sub-Threshold Completeness, and Bernoulli Blow-Up -/

section BernoulliAnalysis

/-- Splitting of the realified vector field
`realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))` into linear dilation `lam • x` and
cubic perturbation `realifyFamily (evalPolyFamily H) t x`. -/
theorem realify_shiftedLinearCubicPoly_eq {n : ℕ} (lam : ℝ)
    (H : ℝ → Fin n → MvPolynomial (Fin n) ℂ) (t : ℝ) (x : Euc (2 * n)) :
    realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H)) t x =
      lam • x + realifyFamily (evalPolyFamily H) t x := by
  rw [realifyFamily_apply, evalPolyFamily_shiftedLinearCubicPoly, map_add]
  have hsmul : complexToRealEuclidean n ((lam : ℂ) • (complexToRealEuclidean n).symm x) =
      lam • x := by
    rw [show (lam : ℂ) • (complexToRealEuclidean n).symm x =
        lam • (complexToRealEuclidean n).symm x from Complex.coe_smul _ _, map_smul,
      LinearIsometryEquiv.apply_symm_apply]
  rw [hsmul, realifyFamily_apply]

/-- Under `SatisfiesPolyPropII H` (which bundles `(ii)`–`(iii)` of `\label{M_t}`,
`main.tex:903–905`), the origin is an equilibrium of the realified vector field
`realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))` on `[0, +∞)` (`(G2)`,
`main.tex:1167`). -/
theorem satisfiesG2_realify_shiftedLinearCubic {n : ℕ} (lam : ℝ)
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hII : SatisfiesPolyPropII H) :
    SatisfiesG2 (realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))) := by
  rw [satisfiesG2_iff]
  intro t ht
  rw [realify_shiftedLinearCubicPoly_eq, smul_zero, zero_add, realifyFamily_apply, map_zero]
  have h0 : evalPolyFamily H t 0 = 0 := by
    ext i
    rw [evalPolyFamily_apply, PiLp.zero_apply]
    have hp : (H t i).IsHomogeneous 3 :=
      ((satisfiesPolyPropII_iff.mp hII t ht).2 i).elim
        (fun h0 ↦ h0 ▸ MvPolynomial.isHomogeneous_zero _ _ 3) id
    have hz : (fun j : Fin n ↦ (0 : CEuc n) j) = 0 := rfl
    rw [hz, MvPolynomial.eval_zero]
    exact hp.coeff_eq_zero (by simp)
  rw [h0, map_zero]

/-- Along any curve `x` with derivative
`realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H)) t (x t)` at `t` and `x t ≠ 0`,
`s ↦ ‖x s‖` is differentiable at `t` with derivative
`lam * ‖x t‖ + inner ℝ (x t) (realifyFamily (evalPolyFamily H) t (x t)) / ‖x t‖`, and any cubic
bound `‖evalPolyFamily H t z‖ ≤ C * a t * ‖z‖ ^ 3` yields
`deriv (fun s ↦ ‖x s‖) t ≤ lam * ‖x t‖ + C * a t * ‖x t‖ ^ 3` (`main.tex:1146–1155`). -/
theorem deriv_norm_le_cubic {n : ℕ} {lam C : ℝ} {a : ℝ → ℝ}
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} {x : ℝ → Euc (2 * n)} {t : ℝ}
    (hx_deriv : HasDerivAt x
      (realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H)) t (x t)) t)
    (hxt : x t ≠ 0)
    (hcubic : ∀ z : CEuc n, ‖evalPolyFamily H t z‖ ≤ C * a t * ‖z‖ ^ 3) :
    HasDerivAt (fun s ↦ ‖x s‖)
      (lam * ‖x t‖ + inner ℝ (x t) (realifyFamily (evalPolyFamily H) t (x t)) / ‖x t‖) t ∧
      deriv (fun s ↦ ‖x s‖) t ≤ lam * ‖x t‖ + C * a t * ‖x t‖ ^ 3 := by
  have hn_pos : 0 < ‖x t‖ := norm_pos_iff.mpr hxt
  have hd : HasDerivAt (fun s ↦ ‖x s‖)
      (lam * ‖x t‖ + inner ℝ (x t) (realifyFamily (evalPolyFamily H) t (x t)) / ‖x t‖) t := by
    refine ((TauCeti.hasFDerivAt_norm_of_ne hxt).comp_hasDerivAt t hx_deriv).congr_deriv ?_
    simp only [smul_apply, innerSL_apply_apply, realify_shiftedLinearCubicPoly_eq,
      inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul]
    field_simp [hn_pos.ne']
  refine ⟨hd, ?_⟩
  rw [hd.deriv]
  have hHbnd : ‖realifyFamily (evalPolyFamily H) t (x t)‖ ≤ C * a t * ‖x t‖ ^ 3 := by
    rw [realifyFamily_apply, LinearIsometryEquiv.norm_map]
    exact (hcubic ((complexToRealEuclidean n).symm (x t))).trans_eq
      (by rw [LinearIsometryEquiv.norm_map])
  have hin : inner ℝ (x t) (realifyFamily (evalPolyFamily H) t (x t)) / ‖x t‖ ≤
      C * a t * ‖x t‖ ^ 3 := by
    rw [div_le_iff₀ hn_pos]
    calc inner ℝ (x t) (realifyFamily (evalPolyFamily H) t (x t))
        ≤ ‖x t‖ * ‖realifyFamily (evalPolyFamily H) t (x t)‖ := real_inner_le_norm _ _
      _ ≤ ‖x t‖ * (C * a t * ‖x t‖ ^ 3) := mul_le_mul_of_nonneg_left hHbnd hn_pos.le
      _ = C * a t * ‖x t‖ ^ 3 * ‖x t‖ := by ring
  linarith

private noncomputable def radialRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (u : E) : E :=
  if ‖u‖ ≤ R then u else (R / ‖u‖) • u

private lemma radialRetract_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {u : E} (hu : ‖u‖ ≤ R) : radialRetract R u = u := by
  simp [radialRetract, hu]

private lemma norm_radialRetract_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (u : E) : ‖radialRetract R u‖ ≤ R := by
  dsimp only [radialRetract]
  split_ifs with hu
  · exact hu
  · have hu_pos : 0 < ‖u‖ := hR.trans (not_le.mp hu)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hu_pos.le), div_mul_cancel₀ _ hu_pos.ne']

private lemma norm_radialRetract_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (u v : E) : ‖radialRetract R u - radialRetract R v‖ ≤ 2 * ‖u - v‖ := by
  have hmixed : ∀ {a b : E}, ‖a‖ ≤ R → ¬ ‖b‖ ≤ R →
      ‖a - (R / ‖b‖) • b‖ ≤ 2 * ‖a - b‖ := fun {a b} ha hb ↦ by
    have hb_gt : R < ‖b‖ := not_le.mp hb
    have hb_pos : 0 < ‖b‖ := hR.trans hb_gt
    have hsplit : a - (R / ‖b‖) • b = (a - b) + (1 - R / ‖b‖) • b := by module
    have hc_nonneg : 0 ≤ 1 - R / ‖b‖ := sub_nonneg.mpr ((div_le_one hb_pos).mpr hb_gt.le)
    rw [hsplit]
    calc ‖(a - b) + (1 - R / ‖b‖) • b‖
        ≤ ‖a - b‖ + ‖(1 - R / ‖b‖) • b‖ := norm_add_le _ _
      _ = ‖a - b‖ + (1 - R / ‖b‖) * ‖b‖ := by rw [norm_smul, Real.norm_of_nonneg hc_nonneg]
      _ = ‖a - b‖ + (‖b‖ - R) := by
          congr 1; rw [sub_mul, one_mul, div_mul_cancel₀ _ hb_pos.ne']
      _ ≤ ‖a - b‖ + (‖b‖ - ‖a‖) := by linarith
      _ ≤ ‖a - b‖ + ‖a - b‖ := by
          gcongr; rw [norm_sub_rev]; exact norm_sub_norm_le b a
      _ = 2 * ‖a - b‖ := by ring
  dsimp only [radialRetract]
  by_cases hu : ‖u‖ ≤ R <;> by_cases hv : ‖v‖ ≤ R <;> simp only [hu, hv, ↓reduceIte]
  · linarith [norm_nonneg (u - v)]
  · exact hmixed hu hv
  · rw [norm_sub_rev, norm_sub_rev u v]; exact hmixed hv hu
  · have hu_gt : R < ‖u‖ := not_le.mp hu
    have hv_gt : R < ‖v‖ := not_le.mp hv
    have hu_pos : 0 < ‖u‖ := hR.trans hu_gt
    have hv_pos : 0 < ‖v‖ := hR.trans hv_gt
    have hsplit : (R / ‖u‖) • u - (R / ‖v‖) • v =
        (R / ‖u‖) • (u - v) + (R / ‖u‖ - R / ‖v‖) • v := by module
    rw [hsplit]
    have h1 : ‖(R / ‖u‖) • (u - v)‖ ≤ ‖u - v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hu_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hu_pos).mpr hu_gt.le)
    have h2 : ‖(R / ‖u‖ - R / ‖v‖) • v‖ ≤ ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hdiv : |R / ‖u‖ - R / ‖v‖| * ‖v‖ = (R / ‖u‖) * |‖v‖ - ‖u‖| := by
        have hsub : R / ‖u‖ - R / ‖v‖ = R * (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) := by
          field_simp [hu_pos.ne', hv_pos.ne']
        rw [hsub, abs_div, abs_mul, abs_mul, abs_of_pos hR, abs_of_pos hu_pos, abs_of_pos hv_pos]
        field_simp [hu_pos.ne', hv_pos.ne']
      rw [hdiv]
      calc (R / ‖u‖) * |‖v‖ - ‖u‖|
          ≤ 1 * |‖v‖ - ‖u‖| := mul_le_mul_of_nonneg_right
            ((div_le_one hu_pos).mpr hu_gt.le) (abs_nonneg _)
        _ = |‖u‖ - ‖v‖| := by rw [one_mul, abs_sub_comm]
        _ ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
    exact (norm_add_le _ _).trans (by linarith)

private lemma exists_forwardSol_of_radius_barrier {n : ℕ} {lam C R : ℝ} {a : ℝ → ℝ}
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hlam : lam < 0) (hC : 0 < C)
    (hI : SatisfiesPolyPropI lam H) (hII : SatisfiesPolyPropII H)
    (hcubic : ∀ t : ℝ, 0 ≤ t → ∀ z : CEuc n, ‖evalPolyFamily H t z‖ ≤ C * a t * ‖z‖ ^ 3)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {x₀ : Euc (2 * n)} (hR : 0 < R) (hx₀ : ‖x₀‖ < R)
    (hbarrier : ∀ t : ℝ, t₀ ≤ t → C * a t * R ^ 2 ≤ -lam) :
    ∃ x : ℝ → Euc (2 * n),
      IsForwardSol (realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))) t₀ x₀ x ∧
        ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ ‖x₀‖ := by
  let H_bar : ℝ → Euc (2 * n) → Euc (2 * n) := realifyFamily (evalPolyFamily H)
  let f_tr : ℝ → Euc (2 * n) → Euc (2 * n) :=
    fun s y ↦ lam • y + H_bar (t₀ + s) (radialRetract R y)
  obtain ⟨cSum, hcSum_cont, hcSum_nonneg, hcSum_lip⟩ := exists_cubic_lipschitz_bound hI hII
  let L : ℝ → ℝ := fun s ↦ |lam| + 6 * R ^ 2 * cSum (t₀ + s)
  have hshift_maps : MapsTo (fun s : ℝ ↦ t₀ + s) (Ici 0) (Ici 0) :=
    fun s hs ↦ add_nonneg ht₀ hs
  have hL_cont : ContinuousOn L (Ici 0) :=
    continuousOn_const.add (continuousOn_const.mul
      (hcSum_cont.comp (continuous_const.add continuous_id).continuousOn hshift_maps))
  have hHbar_cont : ContinuousOn (Function.uncurry H_bar) (Ici 0 ×ˢ univ) := by
    let ψ : ℝ × Euc (2 * n) → ℝ × CEuc n := fun q ↦ (q.1, (complexToRealEuclidean n).symm q.2)
    have hψ : Continuous ψ :=
      continuous_fst.prodMk ((complexToRealEuclidean n).symm.continuous.comp continuous_snd)
    have hmaps : MapsTo ψ (Ici 0 ×ˢ univ) (Ici 0 ×ˢ univ) := fun _ hq ↦ ⟨hq.1, trivial⟩
    exact ((complexToRealEuclidean n).continuous.comp_continuousOn
      ((continuousOn_uncurry_evalPolyFamily_of_satisfiesPolyProp hI hII).comp
        hψ.continuousOn hmaps)).congr fun q _ ↦ by simp [Function.uncurry, ψ, H_bar]
  have hf_cont : ∀ y : Euc (2 * n), ContinuousOn (fun s ↦ f_tr s y) (Ici 0) := fun y ↦ by
    have h1 : ContinuousOn (fun s : ℝ ↦ H_bar (t₀ + s) (radialRetract R y)) (Ici 0) :=
      (hHbar_cont.comp ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
        (fun s hs ↦ ⟨add_nonneg ht₀ hs, trivial⟩)).congr fun _ _ ↦ rfl
    exact continuousOn_const.add h1
  have hf_lip : ∀ s ∈ Ici 0, ∀ u v : Euc (2 * n), ‖f_tr s u - f_tr s v‖ ≤ L s * ‖u - v‖ := by
    intro s hs u v
    have hts : 0 ≤ t₀ + s := add_nonneg ht₀ hs
    let z₁ : CEuc n := (complexToRealEuclidean n).symm (radialRetract R u)
    let z₂ : CEuc n := (complexToRealEuclidean n).symm (radialRetract R v)
    have hz₁ : ‖z₁‖ ≤ R := by
      rw [LinearIsometryEquiv.norm_map]; exact norm_radialRetract_le hR u
    have hz₂ : ‖z₂‖ ≤ R := by
      rw [LinearIsometryEquiv.norm_map]; exact norm_radialRetract_le hR v
    have hH_diff : ‖H_bar (t₀ + s) (radialRetract R u) - H_bar (t₀ + s) (radialRetract R v)‖ ≤
        (6 * R ^ 2 * cSum (t₀ + s)) * ‖u - v‖ := by
      dsimp only [H_bar]
      rw [realifyFamily_apply, realifyFamily_apply, ← map_sub, LinearIsometryEquiv.norm_map]
      calc ‖evalPolyFamily H (t₀ + s) z₁ - evalPolyFamily H (t₀ + s) z₂‖
          ≤ (3 * R ^ 2 * cSum (t₀ + s)) * ‖z₁ - z₂‖ :=
            hcSum_lip (t₀ + s) R hts hR.le z₁ z₂ hz₁ hz₂
        _ = (3 * R ^ 2 * cSum (t₀ + s)) * ‖radialRetract R u - radialRetract R v‖ := by
            dsimp only [z₁, z₂]; rw [← map_sub, LinearIsometryEquiv.norm_map]
        _ ≤ (3 * R ^ 2 * cSum (t₀ + s)) * (2 * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left (norm_radialRetract_sub_le hR u v)
              (mul_nonneg (by positivity) (hcSum_nonneg (t₀ + s) hts))
        _ = (6 * R ^ 2 * cSum (t₀ + s)) * ‖u - v‖ := by ring
    have hsplit : f_tr s u - f_tr s v = lam • (u - v) +
        (H_bar (t₀ + s) (radialRetract R u) - H_bar (t₀ + s) (radialRetract R v)) := by
      dsimp only [f_tr]; module
    rw [hsplit]
    calc ‖lam • (u - v) +
            (H_bar (t₀ + s) (radialRetract R u) - H_bar (t₀ + s) (radialRetract R v))‖
        ≤ ‖lam • (u - v)‖ +
            ‖H_bar (t₀ + s) (radialRetract R u) - H_bar (t₀ + s) (radialRetract R v)‖ :=
          norm_add_le _ _
      _ ≤ |lam| * ‖u - v‖ + (6 * R ^ 2 * cSum (t₀ + s)) * ‖u - v‖ := by
          rw [norm_smul, Real.norm_eq_abs]; linarith
      _ = L s * ‖u - v‖ := by dsimp only [L]; ring
  obtain ⟨y, hy⟩ := ODE.exists_isGlobalODESolutionIci hL_cont hf_cont hf_lip x₀
  let V : ℝ → ℝ := fun s ↦ ‖y s‖ ^ 2
  let V' : ℝ → ℝ := fun s ↦ 2 * inner ℝ (y s) (f_tr s (y s))
  have hV_cont : ContinuousOn V (Ici 0) :=
    (continuous_pow 2).comp_continuousOn (continuous_norm.comp_continuousOn hy.continuousOn)
  have hVd : ∀ s ∈ Ici 0, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    ODE.hasDerivWithinAt_norm_sq ((hy.2.2 s hs).mono (Ici_subset_Ici.mpr hs))
  have hVa : V 0 < R ^ 2 := by
    dsimp only [V]; rw [hy.2.1]
    exact (sq_lt_sq₀ (norm_nonneg x₀) hR.le).mpr hx₀
  have hdec : ∀ s ∈ Ici 0, V s ≤ R ^ 2 → V' s ≤ 0 := fun s hs hVs ↦ by
    have hys_le : ‖y s‖ ≤ R := (sq_le_sq₀ (norm_nonneg (y s)) hR.le).mp hVs
    have hret : radialRetract R (y s) = y s := radialRetract_eq_self hys_le
    have hts0 : 0 ≤ t₀ + s := add_nonneg ht₀ hs
    have hts_ge : t₀ ≤ t₀ + s := le_add_of_nonneg_right hs
    have hHb : ‖H_bar (t₀ + s) (y s)‖ ≤ C * a (t₀ + s) * ‖y s‖ ^ 3 := by
      dsimp only [H_bar]
      rw [realifyFamily_apply, LinearIsometryEquiv.norm_map]
      exact (hcubic (t₀ + s) hts0 ((complexToRealEuclidean n).symm (y s))).trans_eq
        (by rw [LinearIsometryEquiv.norm_map])
    have hin : inner ℝ (y s) (f_tr s (y s)) ≤
        lam * ‖y s‖ ^ 2 + C * a (t₀ + s) * ‖y s‖ ^ 4 := by
      dsimp only [f_tr]
      rw [hret, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcs : inner ℝ (y s) (H_bar (t₀ + s) (y s)) ≤ C * a (t₀ + s) * ‖y s‖ ^ 4 :=
        (real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left hHb (norm_nonneg (y s))).trans_eq (by ring))
      linarith
    have hquad_nonpos : lam * ‖y s‖ ^ 2 + C * a (t₀ + s) * ‖y s‖ ^ 4 ≤ 0 := by
      by_cases ha_pos : 0 < a (t₀ + s)
      · have hCa_pos : 0 < C * a (t₀ + s) := mul_pos hC ha_pos
        have h1 : C * a (t₀ + s) * ‖y s‖ ^ 2 ≤ C * a (t₀ + s) * R ^ 2 :=
          mul_le_mul_of_nonneg_left hVs hCa_pos.le
        have h2 : C * a (t₀ + s) * ‖y s‖ ^ 2 ≤ -lam := h1.trans (hbarrier (t₀ + s) hts_ge)
        have h3 : (lam + C * a (t₀ + s) * ‖y s‖ ^ 2) * ‖y s‖ ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
        linarith
      · have ha_le : a (t₀ + s) ≤ 0 := not_lt.mp ha_pos
        have h1 : C * a (t₀ + s) * ‖y s‖ ^ 4 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC.le ha_le)
            (pow_nonneg (norm_nonneg _) 4)
        have h2 : lam * ‖y s‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam.le (sq_nonneg _)
        linarith
    dsimp only [V']
    linarith
  obtain ⟨hlt, hanti⟩ := ODE.antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier
    hV_cont hVd hVa hdec
  let x : ℝ → Euc (2 * n) := fun t ↦ y (t - t₀)
  refine ⟨x, isForwardSol_iff.mpr ⟨by simp [x, hy.2.1], fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · have hs : t - t₀ ∈ Ici (0 : ℝ) := sub_nonneg.mpr ht
    have hys_le : ‖y (t - t₀)‖ ≤ R :=
      (sq_le_sq₀ (norm_nonneg _) hR.le).mp (hlt (t - t₀) hs).le
    have hmaps : MapsTo (fun u : ℝ ↦ u - t₀) (Ici t₀) (Ici 0) := fun u hu ↦ sub_nonneg.mpr hu
    have hcomp := ((hy.2.2 (t - t₀) hs).scomp t
      ((hasDerivAt_id t).sub_const t₀).hasDerivWithinAt hmaps).congr_deriv (one_smul ℝ _)
    refine hcomp.congr_deriv ?_
    dsimp only [f_tr, x, H_bar]
    rw [radialRetract_eq_self hys_le, add_sub_cancel, realify_shiftedLinearCubicPoly_eq]
  · have hs : 0 ≤ t - t₀ := sub_nonneg.mpr ht
    have hle_sq : ‖y (t - t₀)‖ ^ 2 ≤ ‖x₀‖ ^ 2 := by
      simpa only [V, hy.2.1] using hanti le_rfl hs hs
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle_sq

/-- Sub-threshold global forward solution existence and norm contraction: if `lam < 0` and `H`
satisfies `SatisfiesPolyPropI lam H`, `SatisfiesPolyPropII H`, and `SatisfiesPolyPropIII H C a`
with `∀ t ≥ 0, a t ≤ A_max` (`0 < A_max`), then every initial state `x₀` in the Bernoulli
sub-threshold ball `‖x₀‖ < √(-lam / (C * A_max))` admits a forward solution on `[t₀, +∞)`
satisfying `‖x t‖ ≤ ‖x₀‖`. -/
theorem exists_forwardSol_shiftedLinearCubic_subthreshold {n : ℕ} {lam C A_max : ℝ} {a : ℝ → ℝ}
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hlam : lam < 0) (hI : SatisfiesPolyPropI lam H)
    (hII : SatisfiesPolyPropII H) (hIII : SatisfiesPolyPropIII H C a) (hA_pos : 0 < A_max)
    (ha_le : ∀ t : ℝ, 0 ≤ t → a t ≤ A_max) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {x₀ : Euc (2 * n)}
    (hx₀ : ‖x₀‖ < Real.sqrt (-lam / (C * A_max))) :
    ∃ x : ℝ → Euc (2 * n),
      IsForwardSol (realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))) t₀ x₀ x ∧
        ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ ‖x₀‖ := by
  obtain ⟨hC, _, _, hcubic⟩ := satisfiesPolyPropIII_iff.mp hIII
  have hCA_pos : 0 < C * A_max := mul_pos hC hA_pos
  have hdiv_pos : 0 < -lam / (C * A_max) := div_pos (neg_pos.mpr hlam) hCA_pos
  let S : ℝ := Real.sqrt (-lam / (C * A_max))
  let R : ℝ := (‖x₀‖ + S) / 2
  have hR_pos : 0 < R := by
    dsimp only [R, S]; linarith [norm_nonneg x₀, Real.sqrt_pos.mpr hdiv_pos]
  have hx₀_lt : ‖x₀‖ < R := by dsimp only [R]; linarith
  have hR_lt : R < S := by dsimp only [R]; linarith
  have hR_sq : R ^ 2 < -lam / (C * A_max) := by
    calc R ^ 2 < S ^ 2 := (sq_lt_sq₀ hR_pos.le (Real.sqrt_nonneg _)).mpr hR_lt
      _ = -lam / (C * A_max) := Real.sq_sqrt hdiv_pos.le
  refine exists_forwardSol_of_radius_barrier hlam hC hI hII hcubic ht₀ hR_pos hx₀_lt fun t ht ↦ ?_
  have ht0 : 0 ≤ t := ht₀.trans ht
  have h1 : C * a t * R ^ 2 ≤ C * A_max * R ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha_le t ht0) hC.le) (sq_nonneg R)
  have h2 : C * A_max * R ^ 2 < -lam := (lt_div_iff₀' hCA_pos).mp hR_sq
  linarith

/-- Global verification of `(G1)` for
`realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))` when `lam < 0`,
`SatisfiesPolyPropI lam H`, `SatisfiesPolyPropII H`, and `SatisfiesPolyPropIII H C a` hold, and
`a t ≤ 0` on `[0, +∞)`. -/
theorem satisfiesG1_realify_shiftedLinearCubic_of_nonpos {n : ℕ} {lam C : ℝ} {a : ℝ → ℝ}
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hlam : lam < 0) (hI : SatisfiesPolyPropI lam H)
    (hII : SatisfiesPolyPropII H) (hIII : SatisfiesPolyPropIII H C a)
    (ha_nonpos : ∀ t : ℝ, 0 ≤ t → a t ≤ 0) :
    SatisfiesG1 (realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))) := by
  obtain ⟨hC, _, _, hcubic⟩ := satisfiesPolyPropIII_iff.mp hIII
  refine satisfiesG1_iff.mpr ⟨continuousOn_uncurry_realify_shiftedLinearCubicPoly hI hII,
    fun t _ ↦ (contDiff_realify_evalPolyFamily _ t).of_le le_top,
    continuousOn_fderiv_realify_shiftedLinearCubicPoly hI hII, fun t₀ ht₀ x₀ ↦ ?_⟩
  let R : ℝ := ‖x₀‖ + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  obtain ⟨x, hx, _⟩ := exists_forwardSol_of_radius_barrier hlam hC hI hII hcubic ht₀ hR_pos
    (by dsimp only [R]; linarith) fun t ht ↦ by
      have ha0 : a t ≤ 0 := ha_nonpos t (ht₀.trans ht)
      have h1 : C * a t * R ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC.le ha0) (sq_nonneg R)
      linarith
  exact ⟨x, hx⟩

/-- Finite blow-up time `t₀ + (-2 * lam)⁻¹ * log ((μ / (-lam)) / (μ / (-lam) - v₀⁻¹ ^ 2))` of the
super-threshold scalar Bernoulli equation `v' = lam * v + μ * v ^ 3`. -/
noncomputable def bernoulliBlowupTime (lam μ t₀ v₀ : ℝ) : ℝ :=
  t₀ + (-2 * lam)⁻¹ * Real.log ((μ / (-lam)) / (μ / (-lam) - v₀⁻¹ ^ 2))

theorem bernoulliBlowupTime_def (lam μ t₀ v₀ : ℝ) :
    bernoulliBlowupTime lam μ t₀ v₀ =
      t₀ + (-2 * lam)⁻¹ * Real.log ((μ / (-lam)) / (μ / (-lam) - v₀⁻¹ ^ 2)) := by rfl

/-- Exact super-threshold solution
`((v₀⁻¹ ^ 2 + μ / lam) * exp (-2 * lam * (t - t₀)) - μ / lam)^(-1/2)` of
`v' = lam * v + μ * v ^ 3`. -/
noncomputable def bernoulliBlowupSol (lam μ t₀ v₀ t : ℝ) : ℝ :=
  ((v₀⁻¹ ^ 2 + μ / lam) * Real.exp (-2 * lam * (t - t₀)) - μ / lam) ^ (-(1 / 2 : ℝ))

theorem bernoulliBlowupSol_def (lam μ t₀ v₀ t : ℝ) :
    bernoulliBlowupSol lam μ t₀ v₀ t =
      ((v₀⁻¹ ^ 2 + μ / lam) * Real.exp (-2 * lam * (t - t₀)) - μ / lam) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Finite-time blow-up of the scalar Bernoulli comparison equation `v' = lam * v + μ * v ^ 3`
(`\label{auxiliaire}`, `main.tex:1160–1165`) above the threshold `√(-lam / μ)`: when `lam < 0`,
`0 < μ`, and `√(-lam / μ) < v₀`, we have `t₀ < bernoulliBlowupTime lam μ t₀ v₀`,
`bernoulliBlowupSol` solves `v(t₀) = v₀` and `v'(t) = lam * v(t) + μ * v(t) ^ 3` on
`(-∞, T_blow)` with `v(t) → +∞` as `t → T_blow⁻`, and no forward solution exists on
`[t₀, +∞)`. -/
theorem bernoulli_comparison_blowup_counterexample {lam μ t₀ v₀ : ℝ} (hlam : lam < 0)
    (hμ : 0 < μ) (hv₀ : Real.sqrt (-lam / μ) < v₀) :
    t₀ < bernoulliBlowupTime lam μ t₀ v₀ ∧
      bernoulliBlowupSol lam μ t₀ v₀ t₀ = v₀ ∧
      (∀ t < bernoulliBlowupTime lam μ t₀ v₀,
        HasDerivAt (bernoulliBlowupSol lam μ t₀ v₀)
          (lam * bernoulliBlowupSol lam μ t₀ v₀ t + μ * bernoulliBlowupSol lam μ t₀ v₀ t ^ 3) t) ∧
      Tendsto (bernoulliBlowupSol lam μ t₀ v₀) (𝓝[<] bernoulliBlowupTime lam μ t₀ v₀) atTop ∧
      ¬ ∃ w : ℝ → ℝ, w t₀ = v₀ ∧
        ∀ t ∈ Ici t₀, HasDerivWithinAt w (lam * w t + μ * w t ^ 3) (Ici t₀) t := by
  have hneg_lam : 0 < -lam := neg_pos.mpr hlam
  have h2lam : 0 < -2 * lam := by linarith
  have hv₀_pos : 0 < v₀ := (Real.sqrt_nonneg _).trans_lt hv₀
  have hsq_lt : -lam / μ < v₀ ^ 2 := by
    calc -lam / μ = (Real.sqrt (-lam / μ)) ^ 2 := (Real.sq_sqrt (div_pos hneg_lam hμ).le).symm
      _ < v₀ ^ 2 := (sq_lt_sq₀ (Real.sqrt_nonneg _) hv₀_pos.le).mpr hv₀
  have hinv_lt : v₀⁻¹ ^ 2 < μ / (-lam) := by
    rw [inv_pow]
    have h1 := (inv_lt_inv₀ (sq_pos_of_pos hv₀_pos) (div_pos hneg_lam hμ)).mpr hsq_lt
    simpa only [inv_div] using h1
  let c : ℝ := μ / (-lam) - v₀⁻¹ ^ 2
  have hc_pos : 0 < c := sub_pos.mpr hinv_lt
  have hc_lt : c < μ / (-lam) := by
    dsimp only [c]; linarith [sq_pos_of_pos (inv_pos.mpr hv₀_pos)]
  let q : ℝ := (μ / (-lam)) / c
  have hq_gt_one : 1 < q := (one_lt_div hc_pos).mpr hc_lt
  have hlog_pos : 0 < Real.log q := Real.log_pos hq_gt_one
  let T_blow := bernoulliBlowupTime lam μ t₀ v₀
  have hT_gt : t₀ < T_blow := by
    dsimp only [T_blow, bernoulliBlowupTime]
    exact lt_add_of_pos_right t₀ (mul_pos (inv_pos.mpr h2lam) hlog_pos)
  let g : ℝ → ℝ := fun t ↦ (v₀⁻¹ ^ 2 + μ / lam) * Real.exp (-2 * lam * (t - t₀)) - μ / lam
  have hg_eq : ∀ t : ℝ, g t = μ / (-lam) - c * Real.exp (-2 * lam * (t - t₀)) := fun t ↦ by
    dsimp only [g, c]
    have hdiv : μ / lam = -(μ / (-lam)) := by field_simp [hlam.ne]
    rw [hdiv]; ring
  have hg_pos : ∀ t < T_blow, 0 < g t := fun t ht ↦ by
    have hsub_lt : -2 * lam * (t - t₀) < Real.log q := by
      have ht' : t - t₀ < (-2 * lam)⁻¹ * Real.log q := by
        dsimp only [T_blow, bernoulliBlowupTime] at ht
        exact sub_lt_iff_lt_add'.mpr ht
      calc -2 * lam * (t - t₀) < -2 * lam * ((-2 * lam)⁻¹ * Real.log q) :=
            mul_lt_mul_of_pos_left ht' h2lam
        _ = Real.log q := mul_inv_cancel_left₀ h2lam.ne' (Real.log q)
    have hexp_lt : Real.exp (-2 * lam * (t - t₀)) < q := by
      rw [← Real.exp_log (zero_lt_one.trans hq_gt_one)]
      exact Real.exp_lt_exp.mpr hsub_lt
    have hmul_lt : c * Real.exp (-2 * lam * (t - t₀)) < μ / (-lam) := by
      calc c * Real.exp (-2 * lam * (t - t₀)) < c * q := mul_lt_mul_of_pos_left hexp_lt hc_pos
        _ = μ / (-lam) := mul_div_cancel₀ _ hc_pos.ne'
    rw [hg_eq t]; linarith
  have hv_init : bernoulliBlowupSol lam μ t₀ v₀ t₀ = v₀ := by
    rw [bernoulliBlowupSol_def]
    have hg0 : (v₀⁻¹ ^ 2 + μ / lam) * Real.exp (-2 * lam * (t₀ - t₀)) - μ / lam = v₀⁻¹ ^ 2 := by
      simp
    rw [hg0]
    have hrpow : v₀⁻¹ ^ 2 = v₀ ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hv₀_pos.le,
        Real.rpow_natCast, inv_pow]
    rw [hrpow, ← Real.rpow_mul hv₀_pos.le]
    norm_num
  have hv_deriv : ∀ t < T_blow,
      HasDerivAt (bernoulliBlowupSol lam μ t₀ v₀)
        (lam * bernoulliBlowupSol lam μ t₀ v₀ t + μ * bernoulliBlowupSol lam μ t₀ v₀ t ^ 3) t := by
    intro t ht
    have hgt : 0 < g t := hg_pos t ht
    have hg_deriv : HasDerivAt g (-2 * lam * g t - 2 * μ) t := by
      have hd1 : HasDerivAt (fun s ↦ -2 * lam * (s - t₀)) (-2 * lam) t := by
        simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-2 * lam)
      have hd2 := ((hd1.exp.const_mul (v₀⁻¹ ^ 2 + μ / lam)).sub_const (μ / lam))
      refine hd2.congr_deriv ?_
      dsimp only [g]
      field_simp [hlam.ne]; ring
    have hrp := hg_deriv.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hgt.ne')
    refine hrp.congr_deriv ?_
    change (-2 * lam * g t - 2 * μ) * (-(1 / 2 : ℝ)) * g t ^ (-(1 / 2 : ℝ) - 1) =
      lam * (g t ^ (-(1 / 2 : ℝ))) + μ * (g t ^ (-(1 / 2 : ℝ))) ^ 3
    have hp1 : g t ^ (-(1 / 2 : ℝ) - 1) * g t = g t ^ (-(1 / 2 : ℝ)) := by
      calc g t ^ (-(1 / 2 : ℝ) - 1) * g t
          = g t ^ (-(1 / 2 : ℝ) - 1) * g t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = g t ^ (-(1 / 2 : ℝ) - 1 + 1) := (Real.rpow_add hgt _ _).symm
        _ = g t ^ (-(1 / 2 : ℝ)) := by ring_nf
    have hp3 : g t ^ (-(1 / 2 : ℝ) - 1) = (g t ^ (-(1 / 2 : ℝ))) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hgt.le]
      congr 1; norm_num
    calc (-2 * lam * g t - 2 * μ) * (-(1 / 2 : ℝ)) * g t ^ (-(1 / 2 : ℝ) - 1)
        = lam * (g t ^ (-(1 / 2 : ℝ) - 1) * g t) + μ * g t ^ (-(1 / 2 : ℝ) - 1) := by ring
      _ = lam * g t ^ (-(1 / 2 : ℝ)) + μ * (g t ^ (-(1 / 2 : ℝ))) ^ 3 := by rw [hp1, hp3]
  have hv_tendsto : Tendsto (bernoulliBlowupSol lam μ t₀ v₀) (𝓝[<] T_blow) atTop := by
    have hg_cont : Continuous g :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).sub continuous_const)
    have hg_T : g T_blow = 0 := by
      rw [hg_eq T_blow]
      have hexp : -2 * lam * (T_blow - t₀) = Real.log q := by
        dsimp only [T_blow, bernoulliBlowupTime]
        rw [add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ h2lam.ne', one_mul]
      rw [hexp, Real.exp_log (zero_lt_one.trans hq_gt_one), mul_div_cancel₀ _ hc_pos.ne', sub_self]
    have hg_nhds : Tendsto g (𝓝[<] T_blow) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hg_T ▸ hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t (ht : t < T_blow) ↦ hg_pos t ht)
    have hsqrt_nhds : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds |>.trans_eq (by simp))
        (eventually_nhdsWithin_of_forall fun u (hu : 0 < u) ↦ Real.sqrt_pos.mpr hu)
    have hinv_sqrt : Tendsto (fun u : ℝ ↦ (Real.sqrt u)⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsqrt_nhds
    refine (hinv_sqrt.comp hg_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < T_blow)
    have hgt : 0 < g t := hg_pos t ht
    change (Real.sqrt (g t))⁻¹ = g t ^ (-(1 / 2 : ℝ))
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hgt.le]
  refine ⟨hT_gt, hv_init, hv_deriv, hv_tendsto, ?_⟩
  rintro ⟨w, hw0, hwd⟩
  have hw_eq : ∀ τ ∈ Ico t₀ T_blow, w τ = bernoulliBlowupSol lam μ t₀ v₀ τ := fun τ hτ ↦ by
    let v := bernoulliBlowupSol lam μ t₀ v₀
    have hw_c : ContinuousOn w (Icc t₀ τ) := fun s hs ↦
      ((hwd s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
    have hv_c : ContinuousOn v (Icc t₀ τ) := fun s hs ↦
      (hv_deriv s (hs.2.trans_lt hτ.2)).continuousAt.continuousWithinAt
    obtain ⟨Rw, hRw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_c
    obtain ⟨Rv, hRv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_c
    let R := max (max Rw Rv) 0
    let B_set := Metric.closedBall (0 : ℝ) R
    let F : ℝ → ℝ := fun u ↦ lam * u + μ * u ^ 3
    let Klip : ℝ≥0 := Real.toNNReal (|lam| + 3 * μ * R ^ 2)
    have hKL_nonneg : 0 ≤ |lam| + 3 * μ * R ^ 2 := by positivity
    have hlip : ∀ _ ∈ Ico t₀ τ, LipschitzOnWith Klip F B_set := fun _ _ ↦ by
      refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
        (fun u _ ↦ ((differentiableAt_id.const_mul lam).add
          ((differentiableAt_pow 3).const_mul μ)))
        (fun u hu ↦ ?_) (convex_closedBall 0 R)
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hKL_nonneg]
      have hdF : HasDerivAt F (lam + 3 * μ * u ^ 2) u := by
        refine ((hasDerivAt_id u).const_mul lam |>.add
          ((hasDerivAt_pow 3 u).const_mul μ)).congr_deriv ?_
        ring
      rw [hdF.deriv, Real.norm_eq_abs]
      have huR : |u| ≤ R := by simpa [B_set, Metric.mem_closedBall, dist_zero_right] using hu
      have hu2 : u ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg u) (le_max_right _ 0)).mpr huR
      calc |lam + 3 * μ * u ^ 2|
          ≤ |lam| + |3 * μ * u ^ 2| := abs_add_le _ _
        _ = |lam| + 3 * μ * u ^ 2 := by
            congr 1; exact abs_of_nonneg (by positivity)
        _ ≤ |lam| + 3 * μ * R ^ 2 := by gcongr
    have hw_mem : ∀ s ∈ Ico t₀ τ, w s ∈ B_set := fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hRw s ⟨hs.1, hs.2.le⟩).trans ((le_max_left Rw Rv).trans (le_max_left _ 0))
    have hv_mem : ∀ s ∈ Ico t₀ τ, v s ∈ B_set := fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hRv s ⟨hs.1, hs.2.le⟩).trans ((le_max_right Rw Rv).trans (le_max_left _ 0))
    have hdist := dist_le_of_trajectories_ODE_of_mem (δ := 0) hlip
      hw_c (fun s hs ↦ (hwd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) hw_mem
      hv_c (fun s hs ↦ (hv_deriv s (hs.2.trans hτ.2)).hasDerivWithinAt) hv_mem
      (by dsimp only [v]; rw [hw0, hv_init, dist_self]) τ ⟨hτ.1, le_rfl⟩
    rw [zero_mul] at hdist
    exact dist_le_zero.mp hdist
  have hw_cont_T : ContinuousAt w T_blow :=
    ((hwd T_blow hT_gt.le).continuousWithinAt).continuousAt (Ici_mem_nhds hT_gt)
  have hw_lim_finite : Tendsto w (𝓝[<] T_blow) (𝓝 (w T_blow)) :=
    hw_cont_T.tendsto.mono_left nhdsWithin_le_nhds
  have hw_lim_top : Tendsto w (𝓝[<] T_blow) atTop := by
    refine hv_tendsto.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hT_gt] with τ hτ
    exact (hw_eq τ ⟨hτ.1.le, hτ.2⟩).symm
  exact not_tendsto_nhds_of_tendsto_atTop hw_lim_top (w T_blow) hw_lim_finite

end BernoulliAnalysis

/-! ### 2. Polynomial Counterexample for Step 1 of Theorem 2 (`\label{FT}`) -/

section RotatingCubicCounterexample

/-- Two-dimensional rotating rank-1 nilpotent homogeneous cubic polynomial family
`H(t, z₀, z₁) = 100 e^{-t} (z₀ cos t + z₁ sin t)^3 (-sin t, cos t)`. -/
noncomputable def rotatingCubicH (t : ℝ) : Fin 2 → MvPolynomial (Fin 2) ℂ :=
  let L : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C ((Real.cos t : ℝ) : ℂ) * MvPolynomial.X 0 +
    MvPolynomial.C ((Real.sin t : ℝ) : ℂ) * MvPolynomial.X 1
  ![MvPolynomial.C ((100 * Real.exp (-t) * (-Real.sin t) : ℝ) : ℂ) * L ^ 3,
    MvPolynomial.C ((100 * Real.exp (-t) * Real.cos t : ℝ) : ℂ) * L ^ 3]

/-- Definitional equality for `rotatingCubicH`. -/
theorem rotatingCubicH_def (t : ℝ) :
    rotatingCubicH t =
      let L : MvPolynomial (Fin 2) ℂ :=
        MvPolynomial.C ((Real.cos t : ℝ) : ℂ) * MvPolynomial.X 0 +
        MvPolynomial.C ((Real.sin t : ℝ) : ℂ) * MvPolynomial.X 1
      ![MvPolynomial.C ((100 * Real.exp (-t) * (-Real.sin t) : ℝ) : ℂ) * L ^ 3,
        MvPolynomial.C ((100 * Real.exp (-t) * Real.cos t : ℝ) : ℂ) * L ^ 3] := by rfl

/-- First coordinate polynomial of `rotatingCubicH t`. -/
theorem rotatingCubicH_apply_zero (t : ℝ) :
    rotatingCubicH t 0 =
      MvPolynomial.C ((100 * Real.exp (-t) * (-Real.sin t) : ℝ) : ℂ) *
        (MvPolynomial.C ((Real.cos t : ℝ) : ℂ) * MvPolynomial.X 0 +
          MvPolynomial.C ((Real.sin t : ℝ) : ℂ) * MvPolynomial.X 1) ^ 3 := by rfl

/-- Second coordinate polynomial of `rotatingCubicH t`. -/
theorem rotatingCubicH_apply_one (t : ℝ) :
    rotatingCubicH t 1 =
      MvPolynomial.C ((100 * Real.exp (-t) * Real.cos t : ℝ) : ℂ) *
        (MvPolynomial.C ((Real.cos t : ℝ) : ℂ) * MvPolynomial.X 0 +
          MvPolynomial.C ((Real.sin t : ℝ) : ℂ) * MvPolynomial.X 1) ^ 3 := by rfl

private noncomputable def rotLin (t : ℝ) (z : Fin 2 → ℂ) : ℂ :=
  ((Real.cos t : ℝ) : ℂ) * z 0 + ((Real.sin t : ℝ) : ℂ) * z 1

private lemma eval_rotatingCubicH_zero (t : ℝ) (z : Fin 2 → ℂ) :
    MvPolynomial.eval z (rotatingCubicH t 0) =
      ((100 * Real.exp (-t) * (-Real.sin t) : ℝ) : ℂ) * rotLin t z ^ 3 := by
  simp [rotatingCubicH_apply_zero, rotLin]

private lemma eval_rotatingCubicH_one (t : ℝ) (z : Fin 2 → ℂ) :
    MvPolynomial.eval z (rotatingCubicH t 1) =
      ((100 * Real.exp (-t) * Real.cos t : ℝ) : ℂ) * rotLin t z ^ 3 := by
  simp [rotatingCubicH_apply_one, rotLin]

private lemma norm_rotLin_le (t : ℝ) (z : CEuc 2) :
    ‖rotLin t (WithLp.ofLp z)‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg z)
  have htri : ‖rotLin t (WithLp.ofLp z)‖ ≤
      |Real.cos t| * ‖z 0‖ + |Real.sin t| * ‖z 1‖ := by
    dsimp only [rotLin]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rfl
  have hsq_tri : ‖rotLin t (WithLp.ofLp z)‖ ^ 2 ≤
      (|Real.cos t| * ‖z 0‖ + |Real.sin t| * ‖z 1‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
  have hcs : (|Real.cos t| * ‖z 0‖ + |Real.sin t| * ‖z 1‖) ^ 2 ≤
      (Real.cos t ^ 2 + Real.sin t ^ 2) * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) := by
    nlinarith [sq_nonneg (|Real.cos t| * ‖z 1‖ - |Real.sin t| * ‖z 0‖),
      sq_abs (Real.cos t), sq_abs (Real.sin t)]
  rw [Real.cos_sq_add_sin_sq, one_mul, ← Fin.sum_univ_two (fun i ↦ ‖z i‖ ^ 2),
    ← EuclideanSpace.norm_sq_eq] at hcs
  exact hsq_tri.trans hcs

private lemma jacobiMatrixAt_rotatingCubicH (t : ℝ) (z : Fin 2 → ℂ) :
    TauCeti.jacobiMatrixAt (rotatingCubicH t) z =
      Matrix.of
        ![![((100 * Real.exp (-t) * (-Real.sin t) : ℝ) : ℂ) * (3 * rotLin t z ^ 2) *
              ((Real.cos t : ℝ) : ℂ),
            ((100 * Real.exp (-t) * (-Real.sin t) : ℝ) : ℂ) * (3 * rotLin t z ^ 2) *
              ((Real.sin t : ℝ) : ℂ)],
          ![((100 * Real.exp (-t) * Real.cos t : ℝ) : ℂ) * (3 * rotLin t z ^ 2) *
              ((Real.cos t : ℝ) : ℂ),
            ((100 * Real.exp (-t) * Real.cos t : ℝ) : ℂ) * (3 * rotLin t z ^ 2) *
              ((Real.sin t : ℝ) : ℂ)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.jacobiMatrixAt_apply, rotatingCubicH_apply_zero, rotatingCubicH_apply_one,
      rotLin, MvPolynomial.pderiv_X] <;> ring

/-- `rotatingCubicH` with `λ = -1` satisfies `(i)` (`SatisfiesPolyPropI`, `main.tex:901`). -/
theorem satisfiesPolyPropI_rotatingCubicH : SatisfiesPolyPropI (-1) rotatingCubicH := by
  refine satisfiesPolyPropI_iff.mpr fun z ↦ ?_
  have heq : (fun t ↦ evalPolyFamily (shiftedLinearCubicPoly (-1) rotatingCubicH) t z) =
      (EuclideanSpace.equiv (Fin 2) ℂ).symm ∘
        fun t i ↦ ((-1 : ℝ) : ℂ) * z i +
          MvPolynomial.eval (fun j ↦ z j) (rotatingCubicH t i) := by
    ext t i
    simp [evalPolyFamily_shiftedLinearCubicPoly]
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.continuousOn.comp
    (continuous_pi fun i ↦ ?_).continuousOn (mapsTo_univ _ _)
  have hL : Continuous fun t : ℝ ↦
      ((Real.cos t : ℝ) : ℂ) * z 0 + ((Real.sin t : ℝ) : ℂ) * z 1 :=
    ((Complex.continuous_ofReal.comp Real.continuous_cos).mul continuous_const).add
      ((Complex.continuous_ofReal.comp Real.continuous_sin).mul continuous_const)
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
  rcases hi with rfl | rfl
  · simp only [eval_rotatingCubicH_zero, rotLin]
    have hC : Continuous fun t : ℝ ↦ ((100 * Real.exp (-t) * (-Real.sin t) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_const.mul
        (Real.continuous_exp.comp continuous_neg)).mul Real.continuous_sin.neg)
    exact continuous_const.add (hC.mul (hL.pow 3))
  · simp only [eval_rotatingCubicH_one, rotLin]
    have hC : Continuous fun t : ℝ ↦ ((100 * Real.exp (-t) * Real.cos t : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_const.mul
        (Real.continuous_exp.comp continuous_neg)).mul Real.continuous_cos)
    exact continuous_const.add (hC.mul (hL.pow 3))

/-- `rotatingCubicH` satisfies `(ii)`–`(iii)` (`SatisfiesPolyPropII`, `main.tex:903–905`):
`JH_t(z)` is nilpotent (`J² = 0`) and every coordinate is homogeneous of degree `3`. -/
theorem satisfiesPolyPropII_rotatingCubicH : SatisfiesPolyPropII rotatingCubicH := by
  refine satisfiesPolyPropII_iff.mpr fun t _ ↦ ⟨fun z ↦ ⟨2, ?_⟩, fun i ↦ Or.inr ?_⟩
  · rw [jacobiMatrixAt_rotatingCubicH]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · have hL : (MvPolynomial.C ((Real.cos t : ℝ) : ℂ) * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C ((Real.sin t : ℝ) : ℂ) * MvPolynomial.X (1 : Fin 2)).IsHomogeneous 1 :=
      ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ 0)).add
        ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ 1))
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    rcases hi with rfl | rfl
    · rw [rotatingCubicH_apply_zero]
      exact (hL.pow 3).C_mul _
    · rw [rotatingCubicH_apply_one]
      exact (hL.pow 3).C_mul _

/-- `rotatingCubicH` satisfies `\eqref{est-cubica}` and `H2)` (`SatisfiesPolyPropIII`,
`main.tex:990–992, 1119`) with `C = 100` and `a(t) = exp(-t)`. -/
theorem satisfiesPolyPropIII_rotatingCubicH :
    SatisfiesPolyPropIII rotatingCubicH 100 (fun t ↦ Real.exp (-t)) := by
  refine satisfiesPolyPropIII_iff.mpr ⟨by norm_num,
    (Real.continuous_exp.comp continuous_neg).continuousOn,
    ⟨1, fun t ht ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩, fun t _ z ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, evalPolyFamily_apply, evalPolyFamily_apply,
    eval_rotatingCubicH_zero, eval_rotatingCubicH_one]
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 100), abs_of_pos (Real.exp_pos (-t))]
  have hid : (100 * Real.exp (-t) * |Real.sin t| * ‖rotLin t (WithLp.ofLp z)‖ ^ 3) ^ 2 +
      (100 * Real.exp (-t) * |Real.cos t| * ‖rotLin t (WithLp.ofLp z)‖ ^ 3) ^ 2 =
      (100 * Real.exp (-t) * ‖rotLin t (WithLp.ofLp z)‖ ^ 3) ^ 2 := by
    have hcs : |Real.sin t| ^ 2 + |Real.cos t| ^ 2 = 1 := by
      rw [sq_abs, sq_abs, add_comm, Real.cos_sq_add_sin_sq]
    calc _ = (100 * Real.exp (-t) * ‖rotLin t (WithLp.ofLp z)‖ ^ 3) ^ 2 *
          (|Real.sin t| ^ 2 + |Real.cos t| ^ 2) := by ring
      _ = _ := by rw [hcs, mul_one]
  change (100 * Real.exp (-t) * |Real.sin t| * ‖rotLin t (WithLp.ofLp z)‖ ^ 3) ^ 2 +
      (100 * Real.exp (-t) * |Real.cos t| * ‖rotLin t (WithLp.ofLp z)‖ ^ 3) ^ 2 ≤ _
  rw [hid]
  have hL : ‖rotLin t (WithLp.ofLp z)‖ ≤ ‖z‖ := norm_rotLin_le t z
  gcongr

private lemma norm_fderiv_rotatingCubicH_le (t : ℝ) (z : CEuc 2) :
    ‖fderiv ℂ (evalPolyFamily rotatingCubicH t) z‖ ≤ 300 * Real.exp (-t) * ‖z‖ ^ 2 := by
  rw [fderiv_evalPolyFamily_eq_jacobiMatrixAt, jacobiMatrixAt_rotatingCubicH]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  set J := Matrix.of
    ![![((100 * Real.exp (-t) * (-Real.sin t) : ℝ) : ℂ) * (3 * rotLin t z ^ 2) *
          ((Real.cos t : ℝ) : ℂ),
        ((100 * Real.exp (-t) * (-Real.sin t) : ℝ) : ℂ) * (3 * rotLin t z ^ 2) *
          ((Real.sin t : ℝ) : ℂ)],
      ![((100 * Real.exp (-t) * Real.cos t : ℝ) : ℂ) * (3 * rotLin t z ^ 2) *
          ((Real.cos t : ℝ) : ℂ),
        ((100 * Real.exp (-t) * Real.cos t : ℝ) : ℂ) * (3 * rotLin t z ^ 2) *
          ((Real.sin t : ℝ) : ℂ)]]
  change ‖(Matrix.toEuclideanLin J v) 0‖ ^ 2 + ‖(Matrix.toEuclideanLin J v) 1‖ ^ 2 ≤ _
  have hv0 : (Matrix.toEuclideanLin J v) 0 =
      ((300 * Real.exp (-t) * (-Real.sin t) : ℝ) : ℂ) * rotLin t z ^ 2 *
        rotLin t (WithLp.ofLp v) := by
    simp only [J, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, rotLin]
    push_cast; ring
  have hv1 : (Matrix.toEuclideanLin J v) 1 =
      ((300 * Real.exp (-t) * Real.cos t : ℝ) : ℂ) * rotLin t z ^ 2 *
        rotLin t (WithLp.ofLp v) := by
    simp only [J, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, rotLin]
    push_cast; ring
  rw [hv0, hv1]
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 300), abs_of_pos (Real.exp_pos (-t))]
  have hid : (300 * Real.exp (-t) * |Real.sin t| * ‖rotLin t (WithLp.ofLp z)‖ ^ 2 *
        ‖rotLin t (WithLp.ofLp v)‖) ^ 2 +
      (300 * Real.exp (-t) * |Real.cos t| * ‖rotLin t (WithLp.ofLp z)‖ ^ 2 *
        ‖rotLin t (WithLp.ofLp v)‖) ^ 2 =
      (300 * Real.exp (-t) * ‖rotLin t (WithLp.ofLp z)‖ ^ 2 *
        ‖rotLin t (WithLp.ofLp v)‖) ^ 2 := by
    have hcs : |Real.sin t| ^ 2 + |Real.cos t| ^ 2 = 1 := by
      rw [sq_abs, sq_abs, add_comm, Real.cos_sq_add_sin_sq]
    calc _ = (300 * Real.exp (-t) * ‖rotLin t (WithLp.ofLp z)‖ ^ 2 *
          ‖rotLin t (WithLp.ofLp v)‖) ^ 2 * (|Real.sin t| ^ 2 + |Real.cos t| ^ 2) := by ring
      _ = _ := by rw [hcs, mul_one]
  change (300 * Real.exp (-t) * |Real.sin t| * ‖rotLin t (WithLp.ofLp z)‖ ^ 2 *
        ‖rotLin t (WithLp.ofLp v)‖) ^ 2 +
      (300 * Real.exp (-t) * |Real.cos t| * ‖rotLin t (WithLp.ofLp z)‖ ^ 2 *
        ‖rotLin t (WithLp.ofLp v)‖) ^ 2 ≤ _
  rw [hid]
  have hzz : ‖rotLin t (WithLp.ofLp z)‖ ≤ ‖z‖ := norm_rotLin_le t z
  have hvv : ‖rotLin t (WithLp.ofLp v)‖ ≤ ‖v‖ := norm_rotLin_le t v
  gcongr

/-- `rotatingCubicH` with `λ = -1` satisfies `H3)` (`SatisfiesPolyPropIV`, `\label{robustez}`,
`main.tex:1120–1125`) with `ε = 1 / 2 > 0`. -/
theorem satisfiesPolyPropIV_rotatingCubicH : SatisfiesPolyPropIV (-1) rotatingCubicH := by
  refine satisfiesPolyPropIV_iff.mpr ⟨1 / 2, by norm_num, fun ω hω ↦ ?_⟩
  obtain ⟨_, B₀, hB₀⟩ := isBoundedPiecewiseContinuous_iff.mp hω
  let B : ℝ := max B₀ 0
  have hB : 0 ≤ B := le_max_right B₀ 0
  let T_ω : ℝ := 2 * Real.log (600 * B ^ 2 + 1)
  refine ⟨T_ω, 1 / 2, by norm_num, fun t ht0 htT ↦ ?_⟩
  have hω_le : ‖ω t‖ ≤ B := (hB₀ t ht0).trans (le_max_left B₀ 0)
  have hlog : Real.log (600 * B ^ 2 + 1) ≤ (1 / 2 : ℝ) * t := by
    dsimp only [T_ω] at htT; linarith
  have hexp_ge : 600 * B ^ 2 + 1 ≤ Real.exp ((1 / 2 : ℝ) * t) := by
    calc 600 * B ^ 2 + 1
        = Real.exp (Real.log (600 * B ^ 2 + 1)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((1 / 2 : ℝ) * t) := Real.exp_le_exp.mpr hlog
  have hexp_eq : Real.exp (-t) * Real.exp ((1 / 2 : ℝ) * t) = Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖fderiv ℂ (evalPolyFamily rotatingCubicH t) (ω t)‖
      ≤ 300 * Real.exp (-t) * ‖ω t‖ ^ 2 := norm_fderiv_rotatingCubicH_le t (ω t)
    _ ≤ 300 * Real.exp (-t) * B ^ 2 := by gcongr
    _ = (1 / 2 : ℝ) * Real.exp (-t) * (600 * B ^ 2) := by ring
    _ ≤ (1 / 2 : ℝ) * Real.exp (-t) * Real.exp ((1 / 2 : ℝ) * t) := by
        gcongr; linarith
    _ = (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t) := by rw [mul_assoc, hexp_eq]

private noncomputable def realProj4 (y : Euc 4) : Euc 4 :=
  WithLp.toLp 2 ![y 0, 0, y 2, 0]

private noncomputable def imagProj4 : Euc 4 →L[ℝ] Euc 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 ![0, y 1, 0, y 3]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp }

private lemma imagProj4_apply (y : Euc 4) (i : Fin 4) :
    imagProj4 y i = (![0, y 1, 0, y 3] : Fin 4 → ℝ) i := rfl

private lemma sub_realProj4_eq_imagProj4 (y : Euc 4) :
    y - realProj4 y = imagProj4 y := by
  ext i
  fin_cases i <;> simp [realProj4, imagProj4_apply]

private lemma norm_realProj4_le (y : Euc 4) : ‖realProj4 y‖ ≤ ‖y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg y)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [realProj4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.norm_eq_abs, sq_abs, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
  nlinarith [sq_nonneg (y 1), sq_nonneg (y 3)]

private lemma norm_imagProj4_le (y : Euc 4) : ‖imagProj4 y‖ ≤ ‖y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg y)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [imagProj4_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.norm_eq_abs, sq_abs, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add]
  nlinarith [sq_nonneg (y 0), sq_nonneg (y 2)]

private lemma realify_rotatingCubicH_of_imag_zero (t : ℝ) {v : Euc 4}
    (hv1 : v 1 = 0) (hv3 : v 3 = 0) :
    let M_bar := realifyFamily (evalPolyFamily (shiftedLinearCubicPoly (-1) rotatingCubicH))
    M_bar t v 0 = -v 0 - 100 * Real.exp (-t) * Real.sin t *
        (v 0 * Real.cos t + v 2 * Real.sin t) ^ 3 ∧
      M_bar t v 1 = 0 ∧
      M_bar t v 2 = -v 2 + 100 * Real.exp (-t) * Real.cos t *
        (v 0 * Real.cos t + v 2 * Real.sin t) ^ 3 ∧
      M_bar t v 3 = 0 := by
  let M := evalPolyFamily (shiftedLinearCubicPoly (-1) rotatingCubicH)
  let z : CEuc 2 := (complexToRealEuclidean 2).symm v
  have hz0 : z 0 = ((v 0 : ℝ) : ℂ) := by
    apply Complex.ext
    · change ((complexToRealEuclidean 2).symm v 0).re = v 0
      rw [complexToRealEuclidean_symm_apply]; rfl
    · change ((complexToRealEuclidean 2).symm v 0).im = 0
      rw [complexToRealEuclidean_symm_apply]; exact hv1
  have hz1 : z 1 = ((v 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · change ((complexToRealEuclidean 2).symm v 1).re = v 2
      rw [complexToRealEuclidean_symm_apply]; rfl
    · change ((complexToRealEuclidean 2).symm v 1).im = 0
      rw [complexToRealEuclidean_symm_apply]; exact hv3
  have hlin : rotLin t (WithLp.ofLp z) =
      ((v 0 * Real.cos t + v 2 * Real.sin t : ℝ) : ℂ) := by
    simp only [rotLin, hz0, hz1]
    push_cast; ring
  have hM0 : M t z 0 =
      ((-v 0 - 100 * Real.exp (-t) * Real.sin t *
        (v 0 * Real.cos t + v 2 * Real.sin t) ^ 3 : ℝ) : ℂ) := by
    simp only [M, evalPolyFamily_shiftedLinearCubicPoly, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, evalPolyFamily_apply, eval_rotatingCubicH_zero, hlin, hz0]
    push_cast; ring
  have hM1 : M t z 1 =
      ((-v 2 + 100 * Real.exp (-t) * Real.cos t *
        (v 0 * Real.cos t + v 2 * Real.sin t) ^ 3 : ℝ) : ℂ) := by
    simp only [M, evalPolyFamily_shiftedLinearCubicPoly, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, evalPolyFamily_apply, eval_rotatingCubicH_one, hlin, hz1]
    push_cast; ring
  have h0 : (0 : Fin 4) = ⟨2 * (0 : Fin 2).1, by omega⟩ := rfl
  have h1 : (1 : Fin 4) = ⟨2 * (0 : Fin 2).1 + 1, by omega⟩ := rfl
  have h2 : (2 : Fin 4) = ⟨2 * (1 : Fin 2).1, by omega⟩ := rfl
  have h3 : (3 : Fin 4) = ⟨2 * (1 : Fin 2).1 + 1, by omega⟩ := rfl
  dsimp only
  rw [realifyFamily_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [h0, complexToRealEuclidean_apply_two_mul]
    change (M t z 0).re = _
    rw [hM0, Complex.ofReal_re]
  · conv_lhs => rw [h1, complexToRealEuclidean_apply_two_mul_add_one]
    change (M t z 0).im = 0
    rw [hM0, Complex.ofReal_im]
  · conv_lhs => rw [h2, complexToRealEuclidean_apply_two_mul]
    change (M t z 1).re = _
    rw [hM1, Complex.ofReal_re]
  · conv_lhs => rw [h3, complexToRealEuclidean_apply_two_mul_add_one]
    change (M t z 1).im = 0
    rw [hM1, Complex.ofReal_im]

private lemma imag_zero_on_Icc_of_isForwardSol_rotatingCubic {x₀ : Euc 4}
    (hx₀1 : x₀ 1 = 0) (hx₀3 : x₀ 3 = 0) {x : ℝ → Euc 4}
    (hx : IsForwardSol
      (realifyFamily (evalPolyFamily (shiftedLinearCubicPoly (-1) rotatingCubicH))) 0 x₀ x) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 3), x t 1 = 0 ∧ x t 3 = 0 := by
  let M_bar := realifyFamily (evalPolyFamily (shiftedLinearCubicPoly (-1) rotatingCubicH))
  have hx_cont : ContinuousOn x (Icc 0 (1 / 3)) := hx.continuousOn.mono Icc_subset_Ici_self
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  obtain ⟨cSum, hcSum_cont, hcSum_nonneg, hcSum_lip⟩ :=
    exists_cubic_lipschitz_bound
      satisfiesPolyPropI_rotatingCubicH satisfiesPolyPropII_rotatingCubicH
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcSum_cont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) (1 / 3) ⊆ Ici 0))
  let L : ℝ := 1 + 3 * R ^ 2 * max C₀ 0
  have hL_nonneg : 0 ≤ L := by positivity
  let V : ℝ → ℝ := fun t ↦ ‖imagProj4 (x t)‖ ^ 2
  let V' : ℝ → ℝ := fun t ↦ 2 * inner ℝ (imagProj4 (x t)) (imagProj4 (M_bar t (x t)))
  have hV_cont : ContinuousOn V (Icc 0 (1 / 3)) :=
    ((imagProj4.continuous.comp_continuousOn hx_cont).norm).pow 2
  have hV_deriv : ∀ t ∈ Ico (0 : ℝ) (1 / 3), HasDerivWithinAt V (V' t) (Ici t) t := fun t ht ↦
    ODE.hasDerivWithinAt_norm_sq
      (imagProj4.hasFDerivAt.comp_hasDerivWithinAt t
        ((hx.hasDerivWithinAt ht.1).mono (Ici_subset_Ici.mpr ht.1)))
  have hV_le : ∀ t ∈ Ico (0 : ℝ) (1 / 3), V' t ≤ -(-(2 * L)) * V t := fun t ht ↦ by
    have ht_mem : t ∈ Icc (0 : ℝ) (1 / 3) := Ico_subset_Icc_self ht
    have hxt_le : ‖x t‖ ≤ R := (hR₀ t ht_mem).trans (le_max_left R₀ 0)
    have hxre_le : ‖realProj4 (x t)‖ ≤ R := (norm_realProj4_le (x t)).trans hxt_le
    have hre1 : (realProj4 (x t)) 1 = 0 := rfl
    have hre3 : (realProj4 (x t)) 3 = 0 := rfl
    have hMre := realify_rotatingCubicH_of_imag_zero t hre1 hre3
    have hPim0 : imagProj4 (M_bar t (realProj4 (x t))) = 0 := by
      ext i
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · simp [imagProj4_apply]
      · rw [imagProj4_apply]; exact hMre.2.1
      · simp [imagProj4_apply]
      · rw [imagProj4_apply]; exact hMre.2.2.2
    let z₁ : CEuc 2 := (complexToRealEuclidean 2).symm (x t)
    let z₂ : CEuc 2 := (complexToRealEuclidean 2).symm (realProj4 (x t))
    have hz₁_le : ‖z₁‖ ≤ R := by simpa [z₁, LinearIsometryEquiv.norm_map] using hxt_le
    have hz₂_le : ‖z₂‖ ≤ R := by simpa [z₂, LinearIsometryEquiv.norm_map] using hxre_le
    have hc_le : cSum t ≤ max C₀ 0 :=
      (le_abs_self (cSum t)).trans ((hC₀ t ht_mem).trans (le_max_left C₀ 0))
    have hH_lip : ‖realifyFamily (evalPolyFamily rotatingCubicH) t (x t) -
        realifyFamily (evalPolyFamily rotatingCubicH) t (realProj4 (x t))‖ ≤
        3 * R ^ 2 * max C₀ 0 * ‖imagProj4 (x t)‖ := by
      rw [realifyFamily_apply, realifyFamily_apply, ← map_sub, LinearIsometryEquiv.norm_map]
      calc ‖evalPolyFamily rotatingCubicH t z₁ - evalPolyFamily rotatingCubicH t z₂‖
          ≤ (3 * R ^ 2 * cSum t) * ‖z₁ - z₂‖ :=
            hcSum_lip t R ht.1 hR_nonneg z₁ z₂ hz₁_le hz₂_le
        _ = (3 * R ^ 2 * cSum t) * ‖imagProj4 (x t)‖ := by
            dsimp only [z₁, z₂]
            rw [← map_sub, LinearIsometryEquiv.norm_map, sub_realProj4_eq_imagProj4]
        _ ≤ (3 * R ^ 2 * max C₀ 0) * ‖imagProj4 (x t)‖ := by gcongr
    have hM_lip : ‖M_bar t (x t) - M_bar t (realProj4 (x t))‖ ≤ L * ‖imagProj4 (x t)‖ := by
      have hsplit : M_bar t (x t) - M_bar t (realProj4 (x t)) =
          (-1 : ℝ) • (x t - realProj4 (x t)) +
            (realifyFamily (evalPolyFamily rotatingCubicH) t (x t) -
              realifyFamily (evalPolyFamily rotatingCubicH) t (realProj4 (x t))) := by
        dsimp only [M_bar]
        rw [realify_shiftedLinearCubicPoly_eq, realify_shiftedLinearCubicPoly_eq]
        module
      rw [hsplit]
      calc ‖(-1 : ℝ) • (x t - realProj4 (x t)) +
            (realifyFamily (evalPolyFamily rotatingCubicH) t (x t) -
              realifyFamily (evalPolyFamily rotatingCubicH) t (realProj4 (x t)))‖
          ≤ ‖(-1 : ℝ) • (x t - realProj4 (x t))‖ +
            ‖realifyFamily (evalPolyFamily rotatingCubicH) t (x t) -
              realifyFamily (evalPolyFamily rotatingCubicH) t (realProj4 (x t))‖ :=
            norm_add_le _ _
        _ ≤ 1 * ‖imagProj4 (x t)‖ + 3 * R ^ 2 * max C₀ 0 * ‖imagProj4 (x t)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_one, sub_realProj4_eq_imagProj4]
            linarith
        _ = L * ‖imagProj4 (x t)‖ := by dsimp only [L]; ring
    have hPim_norm : ‖imagProj4 (M_bar t (x t))‖ ≤ L * ‖imagProj4 (x t)‖ := by
      rw [← sub_zero (imagProj4 (M_bar t (x t))), ← hPim0, ← map_sub]
      exact (norm_imagProj4_le _).trans hM_lip
    have hin : inner ℝ (imagProj4 (x t)) (imagProj4 (M_bar t (x t))) ≤ L * V t :=
      calc inner ℝ (imagProj4 (x t)) (imagProj4 (M_bar t (x t)))
          ≤ ‖imagProj4 (x t)‖ * ‖imagProj4 (M_bar t (x t))‖ := real_inner_le_norm _ _
        _ ≤ ‖imagProj4 (x t)‖ * (L * ‖imagProj4 (x t)‖) :=
            mul_le_mul_of_nonneg_left hPim_norm (norm_nonneg _)
        _ = L * V t := by dsimp only [V]; ring
    dsimp only [V']
    linarith
  have hV0 : V 0 = 0 := by
    have him0 : imagProj4 (x 0) = 0 := by
      ext i; fin_cases i <;> simp [imagProj4_apply, hx.initial, hx₀1, hx₀3]
    simp [V, him0]
  intro t ht
  have hVt_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_deriv hV_le ht
  rw [hV0, zero_mul] at hVt_le
  have hVt_zero : ‖imagProj4 (x t)‖ = 0 := by
    have hsq : ‖imagProj4 (x t)‖ ^ 2 = 0 := le_antisymm hVt_le (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq
  have him_t : imagProj4 (x t) = 0 := norm_eq_zero.mp hVt_zero
  exact ⟨by simpa [imagProj4_apply] using congrArg (fun u : Euc 4 ↦ u 1) him_t,
    by simpa [imagProj4_apply] using congrArg (fun u : Euc 4 ↦ u 3) him_t⟩

private lemma one_third_lt_exp_neg_three_mul {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 3)) :
    (1 / 3 : ℝ) < Real.exp (-3 * t) := by
  have hstep : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  have hpow : (9 / 10 : ℝ) ^ 10 ≤ Real.exp (-1) := by
    calc (9 / 10 : ℝ) ^ 10
        ≤ (Real.exp (-(1 / 10 : ℝ))) ^ 10 := by gcongr
      _ = Real.exp ((10 : ℕ) * (-(1 / 10 : ℝ))) := (Real.exp_nat_mul _ 10).symm
      _ = Real.exp (-1) := by congr 1; norm_num
  have hlt1 : (1 / 3 : ℝ) < Real.exp (-1) := lt_of_lt_of_le (by norm_num) hpow
  have hle2 : Real.exp (-1) ≤ Real.exp (-3 * t) := Real.exp_le_exp.mpr (by linarith [ht.2])
  exact hlt1.trans_le hle2

private lemma rot_PQ_gt_five {P Q : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Icc 0 (1 / 3))) (hQ_cont : ContinuousOn Q (Icc 0 (1 / 3)))
    (hP0 : P 0 = 10) (hQ0 : Q 0 = 0)
    (hPQ_deriv : ∀ t ∈ Ioo (0 : ℝ) (1 / 3),
      HasDerivAt P (Q t) t ∧ HasDerivAt Q (-P t + 100 * Real.exp (-3 * t) * P t ^ 3) t) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 3), 5 < P t := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₀, ht₀, hPt₀⟩ := hnot
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) (1 / 3) | P s ≤ 5}
  have hS_closed : IsClosed S := hP_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar : ℝ := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t₀, ht₀, hPt₀⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have htstar_pos : 0 < tstar :=
    lt_of_le_of_ne hmem.1.1 fun h ↦ by linarith [h ▸ hmem.2, hP0]
  have hP_ge5 : ∀ s ∈ Icc 0 tstar, 5 ≤ P s := fun s hs ↦ by
    rcases hs.2.eq_or_lt with rfl | hlt
    · have hIco : ∀ r ∈ Ico 0 tstar, 5 ≤ P r := fun r hr ↦ by
        by_contra hr_lt
        exact (not_le_of_gt hr.2) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
          ⟨⟨hr.1, hr.2.le.trans hmem.1.2⟩, (not_le.mp hr_lt).le⟩)
      have hcont_at : ContinuousWithinAt P (Ico 0 tstar) tstar :=
        (hP_cont tstar hmem.1).mono fun r hr ↦ ⟨hr.1, hr.2.le.trans hmem.1.2⟩
      have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
      exact ge_of_tendsto hcont_at (eventually_nhdsWithin_of_forall hIco)
    · by_contra hs_lt
      exact (not_le_of_gt hlt) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
        ⟨⟨hs.1, hlt.le.trans hmem.1.2⟩, (not_le.mp hs_lt).le⟩)
  have hQ_mono : MonotoneOn Q (Icc 0 tstar) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 tstar)
      (hQ_cont.mono (Icc_subset_Icc_right hmem.1.2))
      (f' := fun s ↦ -P s + 100 * Real.exp (-3 * s) * P s ^ 3)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact (hPQ_deriv s ⟨hs.1, hs.2.trans_le hmem.1.2⟩).2.hasDerivWithinAt
    · rw [interior_Icc] at hs
      have hs_sub : s ∈ Icc (0 : ℝ) (1 / 3) := ⟨hs.1.le, hs.2.le.trans hmem.1.2⟩
      have hPs := hP_ge5 s (Ioo_subset_Icc_self hs)
      have hexp := one_third_lt_exp_neg_three_mul hs_sub
      have hc : 33 * P s ^ 3 ≤ 100 * Real.exp (-3 * s) * P s ^ 3 := by
        nlinarith [pow_pos (by linarith : 0 < P s) 3]
      nlinarith [sq_nonneg (P s - 5)]
  have hQ_nn : ∀ s ∈ Icc 0 tstar, 0 ≤ Q s := fun s hs ↦ by
    rw [← hQ0]; exact hQ_mono ⟨le_rfl, htstar_pos.le⟩ hs hs.1
  have hP_mono : MonotoneOn P (Icc 0 tstar) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 tstar)
      (hP_cont.mono (Icc_subset_Icc_right hmem.1.2)) (f' := Q) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact (hPQ_deriv s ⟨hs.1, hs.2.trans_le hmem.1.2⟩).1.hasDerivWithinAt
    · rw [interior_Icc] at hs
      exact hQ_nn s (Ioo_subset_Icc_self hs)
  have hP_le : 10 ≤ P tstar := by
    rw [← hP0]; exact hP_mono ⟨le_rfl, htstar_pos.le⟩ ⟨htstar_pos.le, le_rfl⟩ htstar_pos.le
  linarith [hmem.2]

private lemma false_of_rot_PQ_system {P Q : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Icc 0 (1 / 3))) (hQ_cont : ContinuousOn Q (Icc 0 (1 / 3)))
    (hP0 : P 0 = 10) (hQ0 : Q 0 = 0)
    (hPQ_deriv : ∀ t ∈ Ioo (0 : ℝ) (1 / 3),
      HasDerivAt P (Q t) t ∧ HasDerivAt Q (-P t + 100 * Real.exp (-3 * t) * P t ^ 3) t) :
    False := by
  have hP_gt5 := rot_PQ_gt_five hP_cont hQ_cont hP0 hQ0 hPQ_deriv
  have hQ_mono : MonotoneOn Q (Icc 0 (1 / 3)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 3)) hQ_cont
      (f' := fun t ↦ -P t + 100 * Real.exp (-3 * t) * P t ^ 3)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht; exact (hPQ_deriv t ht).2.hasDerivWithinAt
    · rw [interior_Icc] at ht
      have ht_mem := Ioo_subset_Icc_self ht
      have hPt := hP_gt5 t ht_mem
      have hexp := one_third_lt_exp_neg_three_mul ht_mem
      nlinarith [pow_pos (by linarith : 0 < P t) 3, sq_nonneg (P t - 5)]
  have hQ_nn : ∀ t ∈ Icc (0 : ℝ) (1 / 3), 0 ≤ Q t := fun t ht ↦ by
    rw [← hQ0]; exact hQ_mono ⟨le_rfl, by norm_num⟩ ht ht.1
  have hP_mono : MonotoneOn P (Icc 0 (1 / 3)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 3)) hP_cont (f' := Q)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht; exact (hPQ_deriv t ht).1.hasDerivWithinAt
    · rw [interior_Icc] at ht; exact hQ_nn t (Ioo_subset_Icc_self ht)
  have hP_ge10 : ∀ t ∈ Icc (0 : ℝ) (1 / 3), 10 ≤ P t := fun t ht ↦ by
    rw [← hP0]; exact hP_mono ⟨le_rfl, by norm_num⟩ ht ht.1
  have hQ'_ge : ∀ t ∈ Icc (0 : ℝ) (1 / 3),
      30000 ≤ -P t + 100 * Real.exp (-3 * t) * P t ^ 3 := fun t ht ↦ by
    have hPt := hP_ge10 t ht
    have hexp := one_third_lt_exp_neg_three_mul ht
    have hP3 : 1000 ≤ P t ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num) hPt 3
      norm_num at h
      exact h
    have h33 : 33 * P t ^ 3 ≤ 100 * Real.exp (-3 * t) * P t ^ 3 := by nlinarith
    have hlin : P t + 30000 ≤ 33 * P t ^ 3 := by nlinarith [sq_nonneg (P t - 10)]
    linarith
  have hQ_lin : ∀ t ∈ Icc (0 : ℝ) (1 / 3), 30000 * t ≤ Q t := fun t ht ↦ by
    have hm : MonotoneOn (fun s ↦ Q s - 30000 * s) (Icc 0 (1 / 3)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 3))
        (hQ_cont.sub (continuousOn_const.mul continuousOn_id))
        (f' := fun s ↦ -P s + 100 * Real.exp (-3 * s) * P s ^ 3 - 30000)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        have hd : HasDerivAt (fun r ↦ Q r - 30000 * r)
            (-P s + 100 * Real.exp (-3 * s) * P s ^ 3 - 30000) s :=
          ((hPQ_deriv s hs).2.sub ((hasDerivAt_id s).const_mul 30000)).congr_deriv (by ring)
        exact hd.hasDerivWithinAt
      · rw [interior_Icc] at hs
        linarith [hQ'_ge s (Ioo_subset_Icc_self hs)]
    have h0le := hm ⟨le_rfl, by norm_num⟩ ht ht.1
    linarith [hQ0]
  have hP_quad : ∀ t ∈ Icc (0 : ℝ) (1 / 3), 10 + 15000 * t ^ 2 ≤ P t := fun t ht ↦ by
    have hm : MonotoneOn (fun s ↦ P s - 15000 * s ^ 2) (Icc 0 (1 / 3)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 3))
        (hP_cont.sub (continuousOn_const.mul (continuousOn_id.pow 2)))
        (f' := fun s ↦ Q s - 30000 * s)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        have hd : HasDerivAt (fun r ↦ P r - 15000 * r ^ 2) (Q s - 30000 * s) s :=
          ((hPQ_deriv s hs).1.sub ((hasDerivAt_pow 2 s).const_mul 15000)).congr_deriv (by ring)
        exact hd.hasDerivWithinAt
      · rw [interior_Icc] at hs
        linarith [hQ_lin s (Ioo_subset_Icc_self hs)]
    have h0le := hm ⟨le_rfl, by norm_num⟩ ht ht.1
    linarith [hP0]
  have hP_tenth : 160 ≤ P (1 / 10) := by
    have h := hP_quad (1 / 10) ⟨by norm_num, by norm_num⟩
    linarith
  have hP_ge160 : ∀ t ∈ Icc (1 / 10 : ℝ) (1 / 3), 160 ≤ P t := fun t ht ↦
    hP_tenth.trans (hP_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1)
  have hW_mono : MonotoneOn (fun t ↦ Q t ^ 2 - 15 * P t ^ 4) (Icc 0 (1 / 3)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 3))
      ((hQ_cont.pow 2).sub (continuousOn_const.mul (hP_cont.pow 4)))
      (f' := fun t ↦ 2 * Q t * (-P t + (100 * Real.exp (-3 * t) - 30) * P t ^ 3))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      obtain ⟨hPd, hQd⟩ := hPQ_deriv t ht
      have hW_d := ((hQd.pow 2).sub ((hPd.pow 4).const_mul 15)).congr_deriv (by
        change 2 * Q t ^ (2 - 1) * (-P t + 100 * Real.exp (-3 * t) * P t ^ 3) -
            15 * (4 * P t ^ (4 - 1) * Q t) =
          2 * Q t * (-P t + (100 * Real.exp (-3 * t) - 30) * P t ^ 3)
        ring)
      exact hW_d.hasDerivWithinAt
    · rw [interior_Icc] at ht
      have ht_mem := Ioo_subset_Icc_self ht
      have hQt := hQ_nn t ht_mem
      have hPt := hP_ge10 t ht_mem
      have hexp := one_third_lt_exp_neg_three_mul ht_mem
      have hterm : 0 ≤ -P t + (100 * Real.exp (-3 * t) - 30) * P t ^ 3 := by
        have hP3 : 1000 ≤ P t ^ 3 := by
          have h := pow_le_pow_left₀ (by norm_num) hPt 3
          norm_num at h
          exact h
        have h3 : 3 * P t ^ 3 ≤ (100 * Real.exp (-3 * t) - 30) * P t ^ 3 := by nlinarith
        have hlin : P t ≤ 3 * P t ^ 3 := by nlinarith [sq_nonneg (P t - 10)]
        linarith
      exact mul_nonneg (by linarith) hterm
  have hQ_ge_sq : ∀ t ∈ Icc (1 / 10 : ℝ) (1 / 3), 3 * P t ^ 2 ≤ Q t := fun t ht ↦ by
    have ht_mem : t ∈ Icc (0 : ℝ) (1 / 3) := ⟨by linarith [ht.1], ht.2⟩
    have hW : Q 0 ^ 2 - 15 * P 0 ^ 4 ≤ Q t ^ 2 - 15 * P t ^ 4 :=
      hW_mono ⟨le_rfl, by norm_num⟩ ht_mem ht_mem.1
    rw [hQ0, hP0] at hW
    have hPt := hP_ge160 t ht
    have h150 : (150000 : ℝ) ≤ 6 * P t ^ 4 := by
      have h160_4 : (160 : ℝ) ^ 4 ≤ P t ^ 4 := pow_le_pow_left₀ (by norm_num) hPt 4
      norm_num at h160_4
      linarith
    have hsq : (3 * P t ^ 2) ^ 2 ≤ Q t ^ 2 := by nlinarith
    exact le_of_sq_le_sq hsq (hQ_nn t ht_mem)
  have hR_mono : MonotoneOn (fun t ↦ -(P t)⁻¹ - 3 * t) (Icc (1 / 10) (1 / 3)) := by
    have hP_ne : ∀ t ∈ Icc (1 / 10 : ℝ) (1 / 3), P t ≠ 0 :=
      fun t ht ↦ by linarith [hP_ge160 t ht]
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (1 / 10) (1 / 3))
      (((hP_cont.mono (Icc_subset_Icc_left (by norm_num))).inv₀ hP_ne).neg.sub
        (continuousOn_const.mul continuousOn_id))
      (f' := fun t ↦ Q t / P t ^ 2 - 3)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      have ht_mem := Ioo_subset_Icc_self ht
      have hPd := (hPQ_deriv t ⟨by linarith [ht.1], ht.2⟩).1
      have hd : HasDerivAt (fun r ↦ -(P r)⁻¹ - 3 * r) (Q t / P t ^ 2 - 3) t :=
        (((hPd.inv (hP_ne t ht_mem)).neg).sub ((hasDerivAt_id t).const_mul 3)).congr_deriv
          (by ring)
      exact hd.hasDerivWithinAt
    · rw [interior_Icc] at ht
      have ht_mem := Ioo_subset_Icc_self ht
      have hPt := hP_ge160 t ht_mem
      have hP2_pos : 0 < P t ^ 2 := by positivity
      have hq := hQ_ge_sq t ht_mem
      rw [sub_nonneg, le_div_iff₀ hP2_pos]
      linarith
  have hR_le := hR_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  dsimp only at hR_le
  norm_num at hR_le
  have hP_third_pos : 0 < P (1 / 3) := by
    linarith [hP_ge160 (1 / 3) ⟨by norm_num, le_rfl⟩]
  have hinv_tenth : (P (1 / 10))⁻¹ ≤ 1 / 160 := by
    have hle := inv_anti₀ (by norm_num) hP_tenth
    linarith
  have hinv_third : 0 < (P (1 / 3))⁻¹ := inv_pos.mpr hP_third_pos
  linarith

private lemma not_exists_forwardSol_rotatingCubic :
    let M_bar := realifyFamily (evalPolyFamily (shiftedLinearCubicPoly (-1) rotatingCubicH))
    let x₀ : Euc 4 := complexToRealEuclidean 2 (WithLp.toLp 2 ![10, 0])
    ¬ ∃ x : ℝ → Euc 4, IsForwardSol M_bar 0 x₀ x := by
  intro M_bar x₀ ⟨x, hx⟩
  have h0 : (0 : Fin 4) = ⟨2 * (0 : Fin 2).1, by omega⟩ := rfl
  have h1 : (1 : Fin 4) = ⟨2 * (0 : Fin 2).1 + 1, by omega⟩ := rfl
  have h2 : (2 : Fin 4) = ⟨2 * (1 : Fin 2).1, by omega⟩ := rfl
  have h3 : (3 : Fin 4) = ⟨2 * (1 : Fin 2).1 + 1, by omega⟩ := rfl
  have hx₀0 : x₀ 0 = 10 := by
    dsimp only [x₀]; rw [h0, complexToRealEuclidean_apply_two_mul]; simp
  have hx₀1 : x₀ 1 = 0 := by
    dsimp only [x₀]; rw [h1, complexToRealEuclidean_apply_two_mul_add_one]; simp
  have hx₀2 : x₀ 2 = 0 := by
    dsimp only [x₀]; rw [h2, complexToRealEuclidean_apply_two_mul]; simp
  have hx₀3 : x₀ 3 = 0 := by
    dsimp only [x₀]; rw [h3, complexToRealEuclidean_apply_two_mul_add_one]; simp
  have him0 : ∀ t ∈ Icc (0 : ℝ) (1 / 3), x t 1 = 0 ∧ x t 3 = 0 :=
    imag_zero_on_Icc_of_isForwardSol_rotatingCubic hx₀1 hx₀3 hx
  let x₁ : ℝ → ℝ := fun t ↦ x t 0
  let x₂ : ℝ → ℝ := fun t ↦ x t 2
  let P : ℝ → ℝ := fun t ↦ Real.exp t * (x₁ t * Real.cos t + x₂ t * Real.sin t)
  let Q : ℝ → ℝ := fun t ↦ Real.exp t * (-x₁ t * Real.sin t + x₂ t * Real.cos t)
  have hP0 : P 0 = 10 := by simp [P, x₁, x₂, hx.initial, hx₀0, hx₀2]
  have hQ0 : Q 0 = 0 := by simp [Q, x₁, x₂, hx.initial, hx₀0, hx₀2]
  have hx1_cont : ContinuousOn x₁ (Icc 0 (1 / 3)) :=
    (EuclideanSpace.proj (0 : Fin 4)).continuous.comp_continuousOn
      (hx.continuousOn.mono Icc_subset_Ici_self)
  have hx2_cont : ContinuousOn x₂ (Icc 0 (1 / 3)) :=
    (EuclideanSpace.proj (2 : Fin 4)).continuous.comp_continuousOn
      (hx.continuousOn.mono Icc_subset_Ici_self)
  have hP_cont : ContinuousOn P (Icc 0 (1 / 3)) :=
    Real.continuous_exp.continuousOn.mul
      ((hx1_cont.mul Real.continuous_cos.continuousOn).add
        (hx2_cont.mul Real.continuous_sin.continuousOn))
  have hQ_cont : ContinuousOn Q (Icc 0 (1 / 3)) :=
    Real.continuous_exp.continuousOn.mul
      (((hx1_cont.neg).mul Real.continuous_sin.continuousOn).add
        (hx2_cont.mul Real.continuous_cos.continuousOn))
  have hPQ_deriv : ∀ t ∈ Ioo (0 : ℝ) (1 / 3),
      HasDerivAt P (Q t) t ∧ HasDerivAt Q (-P t + 100 * Real.exp (-3 * t) * P t ^ 3) t := by
    intro t ht
    have ht_mem : t ∈ Icc (0 : ℝ) (1 / 3) := Ioo_subset_Icc_self ht
    have hxt := hx.hasDerivAt (show t ∈ Ioi (0 : ℝ) from ht.1)
    have hM := realify_rotatingCubicH_of_imag_zero t (him0 t ht_mem).1 (him0 t ht_mem).2
    have hx1_d : HasDerivAt x₁
        (-x₁ t - 100 * Real.exp (-t) * Real.sin t *
          (x₁ t * Real.cos t + x₂ t * Real.sin t) ^ 3) t := by
      have h := (EuclideanSpace.proj (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt t hxt
      exact h.congr_deriv hM.1
    have hx2_d : HasDerivAt x₂
        (-x₂ t + 100 * Real.exp (-t) * Real.cos t *
          (x₁ t * Real.cos t + x₂ t * Real.sin t) ^ 3) t := by
      have h := (EuclideanSpace.proj (2 : Fin 4)).hasFDerivAt.comp_hasDerivAt t hxt
      exact h.congr_deriv hM.2.2.1
    have hP_d : HasDerivAt P (Q t) t := by
      have hd := (Real.hasDerivAt_exp t).mul
        ((hx1_d.mul (Real.hasDerivAt_cos t)).add (hx2_d.mul (Real.hasDerivAt_sin t)))
      refine hd.congr_deriv ?_
      change Real.exp t * (x₁ t * Real.cos t + x₂ t * Real.sin t) +
          Real.exp t *
            ((-x₁ t - 100 * Real.exp (-t) * Real.sin t *
                (x₁ t * Real.cos t + x₂ t * Real.sin t) ^ 3) * Real.cos t +
              x₁ t * -Real.sin t +
              ((-x₂ t + 100 * Real.exp (-t) * Real.cos t *
                (x₁ t * Real.cos t + x₂ t * Real.sin t) ^ 3) * Real.sin t +
                x₂ t * Real.cos t)) =
        Real.exp t * (-x₁ t * Real.sin t + x₂ t * Real.cos t)
      ring
    have hQ_d : HasDerivAt Q (-P t + 100 * Real.exp (-3 * t) * P t ^ 3) t := by
      have hd := (Real.hasDerivAt_exp t).mul
        (((hx1_d.neg).mul (Real.hasDerivAt_sin t)).add (hx2_d.mul (Real.hasDerivAt_cos t)))
      refine hd.congr_deriv ?_
      dsimp only [P, Q]
      have hexp_neg3 : Real.exp (-3 * t) * Real.exp t ^ 3 = 1 := by
        calc Real.exp (-3 * t) * Real.exp t ^ 3
            = Real.exp (-3 * t) * Real.exp ((3 : ℕ) * t) := by rw [Real.exp_nat_mul]
          _ = Real.exp (-3 * t + (3 : ℕ) * t) := (Real.exp_add _ _).symm
          _ = 1 := by push_cast; simp
      have htrig : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := by
        rw [add_comm]; exact Real.cos_sq_add_sin_sq t
      calc Real.exp t * (-x₁ t * Real.sin t + x₂ t * Real.cos t) +
            Real.exp t * (-(-x₁ t - 100 * Real.exp (-t) * Real.sin t *
                (x₁ t * Real.cos t + x₂ t * Real.sin t) ^ 3) * Real.sin t +
              -x₁ t * Real.cos t +
              ((-x₂ t + 100 * Real.exp (-t) * Real.cos t *
                (x₁ t * Real.cos t + x₂ t * Real.sin t) ^ 3) * Real.cos t +
                x₂ t * -Real.sin t))
          = -(Real.exp t * (x₁ t * Real.cos t + x₂ t * Real.sin t)) +
              100 * (Real.exp t * Real.exp (-t)) * (Real.sin t ^ 2 + Real.cos t ^ 2) *
                (x₁ t * Real.cos t + x₂ t * Real.sin t) ^ 3 := by ring
        _ = -(Real.exp t * (x₁ t * Real.cos t + x₂ t * Real.sin t)) +
              100 * 1 * 1 * (x₁ t * Real.cos t + x₂ t * Real.sin t) ^ 3 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, htrig]
        _ = -(Real.exp t * (x₁ t * Real.cos t + x₂ t * Real.sin t)) +
              100 * (Real.exp (-3 * t) * Real.exp t ^ 3) *
                (x₁ t * Real.cos t + x₂ t * Real.sin t) ^ 3 := by rw [hexp_neg3, mul_one]
        _ = _ := by ring
    exact ⟨hP_d, hQ_d⟩
  exact false_of_rot_PQ_system hP_cont hQ_cont hP0 hQ0 hPQ_deriv

/-- Concrete 2-dimensional rotating polynomial-system counterexample showing that `λ < 0` and
`SatisfiesPolyPropI`–`SatisfiesPolyPropIV` (`(i)`–`(iii)` of `\label{M_t}`, `\eqref{est-cubica}`,
`H2)`, and `H3)` `\label{robustez}`, including nilpotent Jacobian and exponential Jacobian decay)
do NOT imply `(G1)` (`SatisfiesG1`) for
`realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))`
(Step 1 of Theorem 2 `\label{FT}`, `main.tex:1114–1167`). -/
theorem rotating_cubic_blowup_counterexample :
    let M_bar := realifyFamily (evalPolyFamily (shiftedLinearCubicPoly (-1) rotatingCubicH))
    SatisfiesPolyPropI (-1) rotatingCubicH ∧
      SatisfiesPolyPropII rotatingCubicH ∧
      SatisfiesPolyPropIII rotatingCubicH 100 (fun t ↦ Real.exp (-t)) ∧
      SatisfiesPolyPropIV (-1) rotatingCubicH ∧
      ¬ SatisfiesG1 M_bar ∧
      ∃ x₀ : Euc 4, ¬ ∃ x : ℝ → Euc 4, IsForwardSol M_bar 0 x₀ x := by
  let M_bar := realifyFamily (evalPolyFamily (shiftedLinearCubicPoly (-1) rotatingCubicH))
  let x₀ : Euc 4 := complexToRealEuclidean 2 (WithLp.toLp 2 ![10, 0])
  have hno : ¬ ∃ x : ℝ → Euc 4, IsForwardSol M_bar 0 x₀ x :=
    not_exists_forwardSol_rotatingCubic
  refine ⟨satisfiesPolyPropI_rotatingCubicH, satisfiesPolyPropII_rotatingCubicH,
    satisfiesPolyPropIII_rotatingCubicH, satisfiesPolyPropIV_rotatingCubicH,
    fun hG1 ↦ hno ((satisfiesG1_iff.mp hG1).2.2.2 0 le_rfl x₀), ⟨x₀, hno⟩⟩

/-- Direct disproof of `(G1)` for the realified rotating cubic family `rotatingCubicH` at `λ = -1`
(which satisfies `SatisfiesPolyPropI`–`SatisfiesPolyPropIV` by
`rotating_cubic_blowup_counterexample`). -/
theorem not_satisfiesG1_realify_rotatingCubic :
    ¬ SatisfiesG1 (realifyFamily (evalPolyFamily (shiftedLinearCubicPoly (-1) rotatingCubicH))) :=
  rotating_cubic_blowup_counterexample.2.2.2.2.1

end RotatingCubicCounterexample

end Papers.arxiv_2108_06416
