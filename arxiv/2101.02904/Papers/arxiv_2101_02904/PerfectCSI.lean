module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Ma, Shuaishuai Guo, Haixia Zhang,
   Yuguang Fang, Dongfeng Yuan, "Joint Beamforming and Reflecting Design in Reconfigurable
   Intelligent Surface-Aided Multi-User Communication Systems", arXiv:2101.02904 (v1),
   https://arxiv.org/abs/2101.02904. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Papers.arxiv_2101_02904.SystemModel

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.IntermediateValue

/-!
# Perfect-CSI Fractional Programming Subproblems and Propositions 1–3

This module formalizes Section III-A and Appendix A of Ma, Guo, Zhang, Fang, and Yuan
(`arXiv:2101.02904v1`): the Lagrangian dual transform `(P_{1a})` and optimal auxiliary variables
`α` (Proposition 1), the quadratic transform `(P_{2b})` and optimal active beamforming update
`W` via KKT conditions (Proposition 2), and the quadratic transform `(P_{3a})` with sequential
coordinate-wise phase optimization for passive reflecting `Φ` (Proposition 3).

## Main declarations

- `lagrangianDualObjOfChannels`, `lagrangianDualObj`, `optAlphaOfChannels`, `optAlpha`:
  Lagrangian dual objective `(P_{1a})` and Proposition 1 (`lagrangianDualObj_le_optAlpha`,
  `lagrangianDualObj_optAlpha_eq`).
- `fracBeamformingObj`, `quadBeamformingObj`, `optBeta`, `beamformingSystemMatrix`,
  `beamformingCandidate`, `IsOptimalBeamformingUpdate`, `optBeamformingUpdate`: quadratic
  transform `(P_{2b})` and Proposition 2 (`quadBeamformingObj_le_fracBeamformingObj`,
  `quadBeamformingObj_le_of_isOptimalBeamformingUpdate`, `exists_isOptimalBeamformingUpdate`).
- `cascadedVec`, `passiveReflectingObj`, `quadReflectingObj`, `optEpsilon`,
  `reflectingQuadMatrix`, `reflectingLinearVec`, `reflectingConstTerm`, `reflectingB1`,
  `reflectingB2`, `reflectingB3`, `optThetaCoord`, `optPhiCoord`, `optPhiSweep`,
  `guardedPhiUpdate`: quadratic transform `(P_{3a})`, Appendix A coordinate decomposition, and
  Proposition 3 (`quadReflectingObj_le_optPhiCoord`, `quadReflectingObj_le_optPhiSweep`).

## Source correspondence

- `Arxiv_MXY.tex` Section III-A (`\label{ORP}`, `\label{alpha}`,
  `\label{eq11}`, `\label{15}`, `\label{ww}`, `\label{beta}`, `\label{lamm}`, `\label{eqP3}`,
  `\label{phi}`, `\label{angle}`, `\label{varr}`), Algorithm 1 lines 504–508, and Appendix A
  (`eqs. (58)–(65)`).

## Formalization notes

- In Eq. (36) (`\label{varr}`) and Appendix A Eqs. (58)–(60), the paper prints `\bm{b}_{i,k}` in
  the numerator of `\varepsilon_k^{op}` where the intended signal channel `\bm{b}_{k,k}` is
  required; `optEpsilon` uses `cascadedVec G h_r w k k` (`\bm{b}_{k,k}`).
- In Appendix A Eq. (64), the constant offset `-C` from Eq. (60) is omitted; `reflectingB3`
  includes `- reflectingConstTerm σ₀Sq ε` so the coordinate decomposition holds identically.
-/

public section

namespace Papers.arxiv_2101_02904

open scoped BigOperators Matrix ComplexConjugate

section Proposition1

/-- Lagrangian dual objective `f_{1a}(α, W, Φ)` for given effective channels `h`. -/
noncomputable def lagrangianDualObjOfChannels {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) : ℝ :=
  ∑ k : Fin K, Real.log (1 + α k) - ∑ k : Fin K, α k +
    ∑ k : Fin K, (1 + α k) * sinrOfChannels h σ₀Sq w k / (1 + sinrOfChannels h σ₀Sq w k)

theorem lagrangianDualObjOfChannels_def {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) :
    lagrangianDualObjOfChannels h σ₀Sq α w =
      ∑ k : Fin K, Real.log (1 + α k) - ∑ k : Fin K, α k +
        ∑ k : Fin K, (1 + α k) * sinrOfChannels h σ₀Sq w k / (1 + sinrOfChannels h σ₀Sq w k) := by
  unfold lagrangianDualObjOfChannels
  rfl

/-- Lagrangian dual objective `f_{1a}(α, W, Φ)` (`(P_{1a})`). -/
noncomputable def lagrangianDualObj {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) : ℝ :=
  lagrangianDualObjOfChannels (equivChannel G h_r φ) σ₀Sq α w

theorem lagrangianDualObj_def {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) :
    lagrangianDualObj G h_r σ₀Sq α w φ =
      lagrangianDualObjOfChannels (equivChannel G h_r φ) σ₀Sq α w := by
  unfold lagrangianDualObj
  rfl

/-- Optimal auxiliary variable `α_k^{op} = γ_k` for given effective channels `h`. -/
noncomputable def optAlphaOfChannels {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (σ₀Sq : ℝ) (w : Fin K → Fin M → ℂ) (k : Fin K) : ℝ :=
  sinrOfChannels h σ₀Sq w k

theorem optAlphaOfChannels_apply {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (σ₀Sq : ℝ) (w : Fin K → Fin M → ℂ) (k : Fin K) :
    optAlphaOfChannels h σ₀Sq w k = sinrOfChannels h σ₀Sq w k := by
  unfold optAlphaOfChannels
  rfl

/-- Optimal auxiliary variable `α_k^{op} = γ_k` in Proposition 1 (`\label{alpha}`). -/
noncomputable def optAlpha {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (w : Fin K → Fin M → ℂ)
    (φ : Fin N → ℂ) (k : Fin K) : ℝ :=
  sinr G h_r σ₀Sq w φ k

theorem optAlpha_apply {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (w : Fin K → Fin M → ℂ)
    (φ : Fin N → ℂ) (k : Fin K) :
    optAlpha G h_r σ₀Sq w φ k = sinr G h_r σ₀Sq w φ k := by
  unfold optAlpha
  rfl

theorem optAlphaOfChannels_nonneg {M K : ℕ} (h : Fin K → Fin M → ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq)
    (w : Fin K → Fin M → ℂ) (k : Fin K) :
    0 ≤ optAlphaOfChannels h σ₀Sq w k :=
  sinrOfChannels_nonneg h hσ w k

theorem optAlpha_nonneg {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) (w : Fin K → Fin M → ℂ)
    (φ : Fin N → ℂ) (k : Fin K) :
    0 ≤ optAlpha G h_r σ₀Sq w φ k :=
  sinr_nonneg G h_r hσ w φ k

private lemma scalar_lagrangian_le {a γ : ℝ} (ha : -1 < a) (hγ : 0 ≤ γ) :
    Real.log (1 + a) - a + (1 + a) * γ / (1 + γ) ≤
      Real.log (1 + γ) - γ + (1 + γ) * γ / (1 + γ) := by
  have ha1 : 0 < 1 + a := by linarith
  have hγ1 : 0 < 1 + γ := by linarith
  have hγ1_ne : 1 + γ ≠ 0 := ne_of_gt hγ1
  have hlog : Real.log (1 + a) - Real.log (1 + γ) ≤ (1 + a) / (1 + γ) - 1 := by
    rw [← Real.log_div (ne_of_gt ha1) hγ1_ne]
    exact Real.log_le_sub_one_of_pos (div_pos ha1 hγ1)
  have halg : (1 + a) / (1 + γ) - 1 =
      (a - γ) - ((1 + a) * γ / (1 + γ) - (1 + γ) * γ / (1 + γ)) := by
    field_simp [hγ1_ne]
    ring
  linarith

/-- Proposition 1 (optimality of `α^{op}`): for fixed `W` and `Φ`, `α_k^{op} = γ_k` globally
maximizes `f_{1a}(α, W, Φ)` over all `α` with `α_k > -1` (and in particular `α_k ≥ 0`). -/
theorem lagrangianDualObjOfChannels_le_optAlpha {M K : ℕ} (h : Fin K → Fin M → ℂ)
    {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) {α : Fin K → ℝ} (hα : ∀ k : Fin K, -1 < α k)
    (w : Fin K → Fin M → ℂ) :
    lagrangianDualObjOfChannels h σ₀Sq α w ≤
      lagrangianDualObjOfChannels h σ₀Sq (optAlphaOfChannels h σ₀Sq w) w := by
  rw [lagrangianDualObjOfChannels_def, lagrangianDualObjOfChannels_def]
  have h1 : ∀ k : Fin K,
      Real.log (1 + α k) - α k + (1 + α k) * sinrOfChannels h σ₀Sq w k /
        (1 + sinrOfChannels h σ₀Sq w k) ≤
      Real.log (1 + optAlphaOfChannels h σ₀Sq w k) - optAlphaOfChannels h σ₀Sq w k +
        (1 + optAlphaOfChannels h σ₀Sq w k) * sinrOfChannels h σ₀Sq w k /
          (1 + sinrOfChannels h σ₀Sq w k) := fun k ↦
    scalar_lagrangian_le (hα k) (sinrOfChannels_nonneg h hσ w k)
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ h1 k
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  exact hsum

/-- Proposition 1 (`\label{alpha}`): `α^{op} = γ` globally maximizes `f_{1a}(α, W, Φ)`. -/
theorem lagrangianDualObj_le_optAlpha {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) {α : Fin K → ℝ}
    (hα : ∀ k : Fin K, -1 < α k) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) :
    lagrangianDualObj G h_r σ₀Sq α w φ ≤
      lagrangianDualObj G h_r σ₀Sq (optAlpha G h_r σ₀Sq w φ) w φ := by
  rw [lagrangianDualObj_def, lagrangianDualObj_def]
  have hopt : optAlpha G h_r σ₀Sq w φ = optAlphaOfChannels (equivChannel G h_r φ) σ₀Sq w := by
    ext k
    rw [optAlpha_apply, optAlphaOfChannels_apply, sinr_eq_sinrOfChannels]
  rw [hopt]
  exact lagrangianDualObjOfChannels_le_optAlpha (equivChannel G h_r φ) hσ hα w

/-- Proposition 1 (objective equivalence): substituting `α_k^{op} = γ_k` recovers the sum-rate
objective `f_1 = ∑_{k=1}^K log(1 + γ_k)`. -/
theorem lagrangianDualObjOfChannels_optAlpha_eq {M K : ℕ} (h : Fin K → Fin M → ℂ)
    {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) (w : Fin K → Fin M → ℂ) :
    lagrangianDualObjOfChannels h σ₀Sq (optAlphaOfChannels h σ₀Sq w) w =
      ∑ k : Fin K, Real.log (1 + sinrOfChannels h σ₀Sq w k) := by
  rw [lagrangianDualObjOfChannels_def]
  simp only [optAlphaOfChannels_apply]
  have hterm : ∑ k : Fin K,
      (1 + sinrOfChannels h σ₀Sq w k) * sinrOfChannels h σ₀Sq w k /
        (1 + sinrOfChannels h σ₀Sq w k) =
      ∑ k : Fin K, sinrOfChannels h σ₀Sq w k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpos : 0 < 1 + sinrOfChannels h σ₀Sq w k := by
      linarith [sinrOfChannels_nonneg h hσ w k]
    rw [mul_div_cancel_left₀ _ (ne_of_gt hpos)]
  rw [hterm]
  ring

/-- Proposition 1 (objective equivalence for RIS channels): substituting `α^{op}` into `f_{1a}`
recovers `∑_{k=1}^K log(1 + γ_k)`. -/
theorem lagrangianDualObj_optAlpha_eq {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) (w : Fin K → Fin M → ℂ)
    (φ : Fin N → ℂ) :
    lagrangianDualObj G h_r σ₀Sq (optAlpha G h_r σ₀Sq w φ) w φ =
      ∑ k : Fin K, Real.log (1 + sinr G h_r σ₀Sq w φ k) := by
  rw [lagrangianDualObj_def]
  have hopt : optAlpha G h_r σ₀Sq w φ = optAlphaOfChannels (equivChannel G h_r φ) σ₀Sq w := by
    ext k
    rw [optAlpha_apply, optAlphaOfChannels_apply, sinr_eq_sinrOfChannels]
  rw [hopt, lagrangianDualObjOfChannels_optAlpha_eq (equivChannel G h_r φ) hσ w]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sinr_eq_sinrOfChannels]

end Proposition1

section Proposition2

/-- Fractional beamforming objective `f_{2a}(W) = ∑_k (1 + α_k) |h_k^H w_k|^2 /
(∑_i |h_k^H w_i|^2 + σ₀^2)` (`(P_{2a})`). -/
noncomputable def fracBeamformingObj {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) : ℝ :=
  ∑ k : Fin K, (1 + α k) * ‖star (h k) ⬝ᵥ w k‖ ^ 2 /
    (∑ i : Fin K, ‖star (h k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq)

theorem fracBeamformingObj_def {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) :
    fracBeamformingObj h σ₀Sq α w =
      ∑ k : Fin K, (1 + α k) * ‖star (h k) ⬝ᵥ w k‖ ^ 2 /
        (∑ i : Fin K, ‖star (h k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq) := by
  unfold fracBeamformingObj
  rfl

/-- Quadratic transform objective `f_{2b}(W, β)` (`\label{15}`, `(P_{2b})`). -/
noncomputable def quadBeamformingObj {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (β : Fin K → ℂ) : ℝ :=
  ∑ k : Fin K, 2 * Real.sqrt (1 + α k) * (star (β k) * (star (h k) ⬝ᵥ w k)).re -
    ∑ k : Fin K, ‖β k‖ ^ 2 * (∑ i : Fin K, ‖star (h k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq)

theorem quadBeamformingObj_def {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (β : Fin K → ℂ) :
    quadBeamformingObj h σ₀Sq α w β =
      ∑ k : Fin K, 2 * Real.sqrt (1 + α k) * (star (β k) * (star (h k) ⬝ᵥ w k)).re -
        ∑ k : Fin K, ‖β k‖ ^ 2 * (∑ i : Fin K, ‖star (h k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq) := by
  unfold quadBeamformingObj
  rfl

/-- Optimal auxiliary variable `β_k^{op}` for fixed `W` (`\label{beta}`). -/
noncomputable def optBeta {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (k : Fin K) : ℂ :=
  (Real.sqrt (1 + α k) : ℂ) * (star (h k) ⬝ᵥ w k) /
    ((∑ i : Fin K, ‖star (h k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq : ℝ) : ℂ)

theorem optBeta_apply {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (k : Fin K) :
    optBeta h σ₀Sq α w k =
      (Real.sqrt (1 + α k) : ℂ) * (star (h k) ⬝ᵥ w k) /
        ((∑ i : Fin K, ‖star (h k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq : ℝ) : ℂ) := by
  unfold optBeta
  rfl

/-- Decomposition `f_{1a}(α, W, Φ) = ∑_k (log(1 + α_k) - α_k) + f_{2a}(W)`. -/
theorem lagrangianDualObjOfChannels_eq_add_fracBeamformingObj {M K : ℕ}
    (h : Fin K → Fin M → ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq)
    (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) :
    lagrangianDualObjOfChannels h σ₀Sq α w =
      (∑ k : Fin K, Real.log (1 + α k) - ∑ k : Fin K, α k) +
        fracBeamformingObj h σ₀Sq α w := by
  rw [lagrangianDualObjOfChannels_def, fracBeamformingObj_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_div_assoc, sinrOfChannels_div_one_add h hσ w k, ← mul_div_assoc]

private lemma quad_transform_term_identity {a D : ℝ} (hD : 0 < D) (z β : ℂ) :
    2 * a * (star β * z).re - ‖β‖ ^ 2 * D =
      a ^ 2 * ‖z‖ ^ 2 / D - D * ‖β - (a : ℂ) * z / (D : ℂ)‖ ^ 2 := by
  have hD0 : D ≠ 0 := ne_of_gt hD
  have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD0
  set β₀ : ℂ := (a : ℂ) * z / (D : ℂ)
  have hnorm_sq : ∀ u : ℂ, ‖u‖ ^ 2 = (star u * u).re := fun u ↦ by
    rw [mul_comm (star u) u, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have hdiff : ‖β - β₀‖ ^ 2 = ‖β‖ ^ 2 - 2 * (star β * β₀).re + ‖β₀‖ ^ 2 := by
    rw [hnorm_sq (β - β₀), hnorm_sq β, hnorm_sq β₀]
    simp only [star_sub, sub_mul, mul_sub, Complex.sub_re]
    have hconj : (star β₀ * β).re = (star β * β₀).re := by
      rw [← Complex.conj_re (star β₀ * β)]
      simp only [Complex.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
        mul_comm]
    linarith
  have hβ₀_re : (star β * β₀).re = a * (star β * z).re / D := by
    dsimp only [β₀]
    have heq : star β * ((a : ℂ) * z / (D : ℂ)) = ((a / D : ℝ) : ℂ) * (star β * z) := by
      push_cast
      ring
    rw [heq, Complex.re_ofReal_mul, div_mul_eq_mul_div]
  have hβ₀_norm : ‖β₀‖ ^ 2 = a ^ 2 * ‖z‖ ^ 2 / D ^ 2 := by
    dsimp only [β₀]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt hD), div_pow, mul_pow, sq_abs]
  rw [hdiff, hβ₀_re, hβ₀_norm]
  field_simp [hD0]
  ring

/-- Quadratic transform lower bound `f_{2b}(W, β) ≤ f_{2a}(W)` for all `β : Fin K → ℂ`. -/
theorem quadBeamformingObj_le_fracBeamformingObj {M K : ℕ} (h : Fin K → Fin M → ℂ)
    {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) {α : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ 1 + α k)
    (w : Fin K → Fin M → ℂ) (β : Fin K → ℂ) :
    quadBeamformingObj h σ₀Sq α w β ≤ fracBeamformingObj h σ₀Sq α w := by
  rw [quadBeamformingObj_def, fracBeamformingObj_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hD : 0 < ∑ i : Fin K, ‖star (h k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq := by
    have hs : 0 ≤ ∑ i : Fin K, ‖star (h k) ⬝ᵥ w i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  rw [quad_transform_term_identity hD (star (h k) ⬝ᵥ w k) (β k), Real.sq_sqrt (hα k)]
  have hrem : 0 ≤ (∑ i : Fin K, ‖star (h k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq) *
      ‖β k - (Real.sqrt (1 + α k) : ℂ) * (star (h k) ⬝ᵥ w k) /
        ((∑ i : Fin K, ‖star (h k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq : ℝ) : ℂ)‖ ^ 2 :=
    mul_nonneg (le_of_lt hD) (sq_nonneg _)
  linarith

/-- Quadratic transform tightness `f_{2b}(W, β^{op}) = f_{2a}(W)` at `β^{op}` (`\label{beta}`). -/
theorem quadBeamformingObj_optBeta_eq {M K : ℕ} (h : Fin K → Fin M → ℂ)
    {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) {α : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ 1 + α k)
    (w : Fin K → Fin M → ℂ) :
    quadBeamformingObj h σ₀Sq α w (optBeta h σ₀Sq α w) = fracBeamformingObj h σ₀Sq α w := by
  rw [quadBeamformingObj_def, fracBeamformingObj_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hD : 0 < ∑ i : Fin K, ‖star (h k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq := by
    have hs : 0 ≤ ∑ i : Fin K, ‖star (h k) ⬝ᵥ w i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  rw [optBeta_apply, quad_transform_term_identity hD (star (h k) ⬝ᵥ w k) _, Real.sq_sqrt (hα k)]
  simp

/-- Hermitian system matrix `A(λ) = ∑_{i=1}^K |β_i|^2 h_i h_i^H + λ I_M` in Proposition 2
(`\label{ww}`). -/
noncomputable def beamformingSystemMatrix {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (β : Fin K → ℂ) (lam : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  (∑ i : Fin K, ((‖β i‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec (h i) (star (h i))) +
    (lam : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)

theorem beamformingSystemMatrix_def {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (β : Fin K → ℂ) (lam : ℝ) :
    beamformingSystemMatrix h β lam =
      (∑ i : Fin K, ((‖β i‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec (h i) (star (h i))) +
        (lam : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  unfold beamformingSystemMatrix
  rfl

/-- Closed-form beamforming candidate `w_k(λ) = √(1 + α_k) β_k A(λ)^{-1} h_k` (`\label{ww}`). -/
noncomputable def beamformingCandidate {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (α : Fin K → ℝ) (β : Fin K → ℂ) (lam : ℝ) (k : Fin K) : Fin M → ℂ :=
  ((Real.sqrt (1 + α k) : ℂ) * β k) • ((beamformingSystemMatrix h β lam)⁻¹ *ᵥ h k)

theorem beamformingCandidate_apply {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (α : Fin K → ℝ) (β : Fin K → ℂ) (lam : ℝ) (k : Fin K) :
    beamformingCandidate h α β lam k =
      ((Real.sqrt (1 + α k) : ℂ) * β k) • ((beamformingSystemMatrix h β lam)⁻¹ *ᵥ h k) := by
  unfold beamformingCandidate
  rfl

/-- KKT optimality characterization for the beamforming update `W^{op}` (`\label{ww}`,
`\label{lamm}`): primal power feasibility `∑_k ‖w_k^{op}‖^2 ≤ P_T` and dual multiplier `λ ≥ 0`
satisfying complementary slackness `λ (∑_k ‖w_k^{op}‖^2 - P_T) = 0` and stationarity
`A(λ) w_k^{op} = √(1 + α_k) β_k h_k`. -/
def IsOptimalBeamformingUpdate {M K : ℕ} (h : Fin K → Fin M → ℂ) (P_T : ℝ)
    (α : Fin K → ℝ) (β : Fin K → ℂ) (w_op : Fin K → Fin M → ℂ) : Prop :=
  SatisfiesPowerConstraint P_T w_op ∧
    ∃ lam : ℝ, 0 ≤ lam ∧ lam * (∑ k : Fin K, vecNormSq (w_op k) - P_T) = 0 ∧
      ∀ k : Fin K, beamformingSystemMatrix h β lam *ᵥ w_op k =
        ((Real.sqrt (1 + α k) : ℂ) * β k) • h k

theorem isOptimalBeamformingUpdate_iff {M K : ℕ} (h : Fin K → Fin M → ℂ) (P_T : ℝ)
    (α : Fin K → ℝ) (β : Fin K → ℂ) (w_op : Fin K → Fin M → ℂ) :
    IsOptimalBeamformingUpdate h P_T α β w_op ↔
      SatisfiesPowerConstraint P_T w_op ∧
        ∃ lam : ℝ, 0 ≤ lam ∧ lam * (∑ k : Fin K, vecNormSq (w_op k) - P_T) = 0 ∧
          ∀ k : Fin K, beamformingSystemMatrix h β lam *ᵥ w_op k =
            ((Real.sqrt (1 + α k) : ℂ) * β k) • h k := by
  unfold IsOptimalBeamformingUpdate
  exact Iff.rfl

private lemma beamformingSystemMatrix_quadForm {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (β : Fin K → ℂ) (lam : ℝ) (v : Fin M → ℂ) :
    star v ⬝ᵥ (beamformingSystemMatrix h β lam *ᵥ v) =
      ((∑ i : Fin K, ‖β i‖ ^ 2 * ‖star (h i) ⬝ᵥ v‖ ^ 2 + lam * vecNormSq v : ℝ) : ℂ) := by
  rw [beamformingSystemMatrix_def]
  have hsplit : (∑ i : Fin K, ((‖β i‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec (h i) (star (h i)) +
      (lam : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ v =
      (∑ i : Fin K, ((‖β i‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec (h i) (star (h i))) *ᵥ v +
        ((lam : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ v :=
    Matrix.add_mulVec _ _ v
  rw [hsplit, dotProduct_add]
  have hterm1 : star v ⬝ᵥ
      ((∑ i : Fin K, ((‖β i‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec (h i) (star (h i))) *ᵥ v) =
      ((∑ i : Fin K, ‖β i‖ ^ 2 * ‖star (h i) ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
    have hsum_mv : (∑ i : Fin K, ((‖β i‖ ^ 2 : ℝ) : ℂ) •
        Matrix.vecMulVec (h i) (star (h i))) *ᵥ v =
        ∑ i : Fin K, (((‖β i‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec (h i) (star (h i))) *ᵥ v := by
      ext m
      simp only [Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
        Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsum_mv, dotProduct_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    have hmv : Matrix.vecMulVec (h i) (star (h i)) *ᵥ v = (star (h i) ⬝ᵥ v) • h i := by
      ext m
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hmv, dotProduct_smul, smul_eq_mul]
    have hconj : star v ⬝ᵥ h i = star (star (h i) ⬝ᵥ v) := by
      simp [dotProduct, star_sum, star_mul', mul_comm]
    rw [hconj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hterm2 : star v ⬝ᵥ (((lam : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ v) =
      ((lam * vecNormSq v : ℝ) : ℂ) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.ofReal_mul]
    congr 1
    simp only [dotProduct, Pi.star_apply, vecNormSq_def, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  rw [hterm1, hterm2, Complex.ofReal_add]

theorem beamformingSystemMatrix_isHermitian {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (β : Fin K → ℂ) (lam : ℝ) :
    Matrix.IsHermitian (beamformingSystemMatrix h β lam) := by
  rw [beamformingSystemMatrix_def]
  refine Matrix.IsHermitian.add ?_ ?_
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, star_sum, star_mul', star_star]
    simp only [Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · exact Matrix.isHermitian_one.smul (by simp [isSelfAdjoint_iff])

/-- For `λ > 0`, `A(λ) = ∑_i |β_i|^2 h_i h_i^H + λ I_M` is positive definite:
for every nonzero vector `v`, `(v^H A(λ) v).re > 0`. -/
theorem beamformingSystemMatrix_posDef {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (β : Fin K → ℂ) {lam : ℝ} (hlam : 0 < lam) {v : Fin M → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (beamformingSystemMatrix h β lam *ᵥ v)).re := by
  rw [beamformingSystemMatrix_quadForm, Complex.ofReal_re]
  have hnorm_pos : 0 < vecNormSq v := by
    by_contra hle
    push Not at hle
    have h0 : vecNormSq v = 0 := le_antisymm hle (vecNormSq_nonneg _)
    exact hv ((vecNormSq_eq_zero_iff _).mp h0)
  have h1 : 0 ≤ ∑ i : Fin K, ‖β i‖ ^ 2 * ‖star (h i) ⬝ᵥ v‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith [mul_pos hlam hnorm_pos]

/-- For `λ > 0`, `A(λ)` is nonsingular (`IsUnit`). -/
theorem beamformingSystemMatrix_isUnit {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (β : Fin K → ℂ) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (beamformingSystemMatrix h β lam) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun u v huv ↦ ?_
  by_contra hne
  have hdiff : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hpos := beamformingSystemMatrix_posDef h β hlam hdiff
  have hzero : beamformingSystemMatrix h β lam *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  rw [hzero, dotProduct_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- For `λ > 0`, `beamformingCandidate` solves `A(λ) w_k(λ) = √(1 + α_k) β_k h_k`. -/
theorem beamformingCandidate_mulVec {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (α : Fin K → ℝ) (β : Fin K → ℂ) {lam : ℝ} (hlam : 0 < lam) (k : Fin K) :
    beamformingSystemMatrix h β lam *ᵥ beamformingCandidate h α β lam k =
      ((Real.sqrt (1 + α k) : ℂ) * β k) • h k := by
  rw [beamformingCandidate_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have hunit : IsUnit (beamformingSystemMatrix h β lam).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (beamformingSystemMatrix_isUnit h β hlam)
  rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Proposition 2 (KKT global optimality): any `W^{op}` satisfying `IsOptimalBeamformingUpdate`
globally maximizes `f_{2b}(W, β)` over all `W` satisfying the total transmit power constraint
`∑_k ‖w_k‖^2 ≤ P_T`. -/
theorem quadBeamformingObj_le_of_isOptimalBeamformingUpdate {M K : ℕ}
    (h : Fin K → Fin M → ℂ) (σ₀Sq P_T : ℝ) (α : Fin K → ℝ) (β : Fin K → ℂ)
    {w w_op : Fin K → Fin M → ℂ} (hw : SatisfiesPowerConstraint P_T w)
    (hopt : IsOptimalBeamformingUpdate h P_T α β w_op) :
    quadBeamformingObj h σ₀Sq α w β ≤ quadBeamformingObj h σ₀Sq α w_op β := by
  rcases hopt with ⟨_, lam, hlam, hcomp, hstat⟩
  have hquad_id : ∀ u : Fin K → Fin M → ℂ,
      quadBeamformingObj h σ₀Sq α u β - lam * (∑ k : Fin K, vecNormSq (u k) - P_T) =
        lam * P_T - σ₀Sq * ∑ k : Fin K, ‖β k‖ ^ 2 +
          ∑ k : Fin K, (2 * ((Real.sqrt (1 + α k) : ℂ) * β k * (star (u k) ⬝ᵥ h k)).re -
            (star (u k) ⬝ᵥ (beamformingSystemMatrix h β lam *ᵥ u k)).re) := by
    intro u
    rw [quadBeamformingObj_def, Finset.sum_sub_distrib]
    have hre1 : ∀ k : Fin K,
        2 * Real.sqrt (1 + α k) * (star (β k) * (star (h k) ⬝ᵥ u k)).re =
          2 * ((Real.sqrt (1 + α k) : ℂ) * β k * (star (u k) ⬝ᵥ h k)).re := fun k ↦ by
      have hc : (star (β k) * (star (h k) ⬝ᵥ u k)).re = (β k * (star (u k) ⬝ᵥ h k)).re := by
        rw [← Complex.conj_re (star (β k) * (star (h k) ⬝ᵥ u k))]
        simp only [Complex.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
          dotProduct, Pi.star_apply, map_sum, mul_comm]
      rw [hc, mul_assoc ((Real.sqrt (1 + α k) : ℂ)), Complex.re_ofReal_mul, ← mul_assoc]
    have hre2 : ∀ k : Fin K,
        (star (u k) ⬝ᵥ (beamformingSystemMatrix h β lam *ᵥ u k)).re =
          ∑ i : Fin K, ‖β i‖ ^ 2 * ‖star (h i) ⬝ᵥ u k‖ ^ 2 + lam * vecNormSq (u k) := fun k ↦ by
      rw [beamformingSystemMatrix_quadForm, Complex.ofReal_re]
    have hswap : (∑ k : Fin K, ∑ i : Fin K, ‖β i‖ ^ 2 * ‖star (h i) ⬝ᵥ u k‖ ^ 2) =
        ∑ k : Fin K, ∑ i : Fin K, ‖β k‖ ^ 2 * ‖star (h k) ⬝ᵥ u i‖ ^ 2 := Finset.sum_comm
    have hnorm : (∑ k : Fin K, ‖β k‖ ^ 2 * (∑ i : Fin K, ‖star (h k) ⬝ᵥ u i‖ ^ 2 + σ₀Sq)) =
        (∑ k : Fin K, ∑ i : Fin K, ‖β k‖ ^ 2 * ‖star (h k) ⬝ᵥ u i‖ ^ 2) +
          ∑ k : Fin K, σ₀Sq * ‖β k‖ ^ 2 := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    simp_rw [hre1, hre2, Finset.sum_add_distrib]
    rw [hnorm, hswap]
    have hσsum : ∑ k : Fin K, σ₀Sq * ‖β k‖ ^ 2 = σ₀Sq * ∑ k : Fin K, ‖β k‖ ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    have h2 : (∑ k : Fin K, 2 * ((Real.sqrt (1 + α k) : ℂ) * β k * (star (u k) ⬝ᵥ h k)).re) =
        2 * ∑ k : Fin K, ((Real.sqrt (1 + α k) : ℂ) * β k * (star (u k) ⬝ᵥ h k)).re :=
      (Finset.mul_sum _ _ _).symm
    have hlam_sum : (∑ k : Fin K, lam * vecNormSq (u k)) = lam * ∑ k : Fin K, vecNormSq (u k) :=
      (Finset.mul_sum _ _ _).symm
    rw [hσsum, h2, hlam_sum]
    ring
  have hterm_le : ∀ k : Fin K,
      2 * ((Real.sqrt (1 + α k) : ℂ) * β k * (star (w k) ⬝ᵥ h k)).re -
          (star (w k) ⬝ᵥ (beamformingSystemMatrix h β lam *ᵥ w k)).re ≤
        2 * ((Real.sqrt (1 + α k) : ℂ) * β k * (star (w_op k) ⬝ᵥ h k)).re -
          (star (w_op k) ⬝ᵥ (beamformingSystemMatrix h β lam *ᵥ w_op k)).re := by
    intro k
    set d : Fin M → ℂ := w k - w_op k
    have hpsd : 0 ≤ (star d ⬝ᵥ (beamformingSystemMatrix h β lam *ᵥ d)).re := by
      rw [beamformingSystemMatrix_quadForm, Complex.ofReal_re]
      have h1 : 0 ≤ ∑ i : Fin K, ‖β i‖ ^ 2 * ‖star (h i) ⬝ᵥ d‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      exact add_nonneg h1 (mul_nonneg hlam (vecNormSq_nonneg d))
    have hstat_dot : ∀ u : Fin M → ℂ,
        star u ⬝ᵥ (beamformingSystemMatrix h β lam *ᵥ w_op k) =
          (Real.sqrt (1 + α k) : ℂ) * β k * (star u ⬝ᵥ h k) := fun u ↦ by
      rw [hstat k, dotProduct_smul, smul_eq_mul, mul_comm]
    have hherm_dot : star (w_op k) ⬝ᵥ (beamformingSystemMatrix h β lam *ᵥ w k) =
        star (star (w k) ⬝ᵥ (beamformingSystemMatrix h β lam *ᵥ w_op k)) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec_apply, Matrix.row_apply, star_sum,
        star_mul', star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      have hh := congr_fun (congr_fun (beamformingSystemMatrix_isHermitian h β lam) m) n
      rw [Matrix.conjTranspose_apply] at hh
      rw [← hh, star_star]
      ring
    have hexpand : star d ⬝ᵥ (beamformingSystemMatrix h β lam *ᵥ d) =
        star (w k) ⬝ᵥ (beamformingSystemMatrix h β lam *ᵥ w k) -
          star (w k) ⬝ᵥ (beamformingSystemMatrix h β lam *ᵥ w_op k) -
          star (w_op k) ⬝ᵥ (beamformingSystemMatrix h β lam *ᵥ w k) +
          star (w_op k) ⬝ᵥ (beamformingSystemMatrix h β lam *ᵥ w_op k) := by
      dsimp only [d]
      simp only [Pi.star_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, star_sub, sub_mul,
        mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hexpand, hherm_dot, hstat_dot (w k)] at hpsd
    simp only [Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re] at hpsd
    have hop_eq : (star (w_op k) ⬝ᵥ (beamformingSystemMatrix h β lam *ᵥ w_op k)).re =
        ((Real.sqrt (1 + α k) : ℂ) * β k * (star (w_op k) ⬝ᵥ h k)).re := by
      rw [hstat_dot (w_op k)]
    linarith
  have hL_le :
      quadBeamformingObj h σ₀Sq α w β - lam * (∑ k : Fin K, vecNormSq (w k) - P_T) ≤
        quadBeamformingObj h σ₀Sq α w_op β - lam * (∑ k : Fin K, vecNormSq (w_op k) - P_T) := by
    rw [hquad_id w, hquad_id w_op]
    linarith [Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm_le k]
  rw [satisfiesPowerConstraint_iff] at hw
  have hw_nonpos : lam * (∑ k : Fin K, vecNormSq (w k) - P_T) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hw)
  linarith

private lemma candidate_power_bound {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (α : Fin K → ℝ) (β : Fin K → ℂ) {lam : ℝ} (hlam : 0 < lam) :
    ∑ k : Fin K, vecNormSq (beamformingCandidate h α β lam k) ≤
      (∑ k : Fin K, ‖(Real.sqrt (1 + α k) : ℂ) * β k‖ ^ 2 * vecNormSq (h k)) / lam ^ 2 := by
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← div_eq_mul_inv]
  set w_k := beamformingCandidate h α β lam k
  set b_k : Fin M → ℂ := ((Real.sqrt (1 + α k) : ℂ) * β k) • h k
  have hquad : lam * vecNormSq w_k ≤ (star w_k ⬝ᵥ b_k).re := by
    dsimp only [w_k, b_k]
    rw [← beamformingCandidate_mulVec h α β hlam k, beamformingSystemMatrix_quadForm,
      Complex.ofReal_re]
    have h1 : 0 ≤ ∑ i : Fin K, ‖β i‖ ^ 2 *
        ‖star (h i) ⬝ᵥ beamformingCandidate h α β lam k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hcs : (star w_k ⬝ᵥ b_k).re ^ 2 ≤ vecNormSq w_k * vecNormSq b_k := by
    have habs : (star w_k ⬝ᵥ b_k).re ^ 2 ≤ ‖star w_k ⬝ᵥ b_k‖ ^ 2 := by
      have hre := Complex.abs_re_le_norm (star w_k ⬝ᵥ b_k)
      nlinarith [abs_nonneg (star w_k ⬝ᵥ b_k).re, sq_abs (star w_k ⬝ᵥ b_k).re]
    exact le_trans habs (norm_dotProduct_sq_le w_k b_k)
  have hb_norm : vecNormSq b_k =
      ‖(Real.sqrt (1 + α k) : ℂ) * β k‖ ^ 2 * vecNormSq (h k) := by
    dsimp only [b_k]
    simp only [vecNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  rw [hb_norm] at hcs
  have hsq : (lam * vecNormSq w_k) ^ 2 ≤
      vecNormSq w_k * (‖(Real.sqrt (1 + α k) : ℂ) * β k‖ ^ 2 * vecNormSq (h k)) :=
    le_trans (pow_le_pow_left₀ (mul_nonneg (le_of_lt hlam) (vecNormSq_nonneg w_k)) hquad 2) hcs
  by_cases hw0 : vecNormSq w_k = 0
  · rw [hw0]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)) (sq_nonneg _)
  · have hw_pos : 0 < vecNormSq w_k := lt_of_le_of_ne (vecNormSq_nonneg w_k) (Ne.symm hw0)
    have hcancel : lam ^ 2 * vecNormSq w_k ≤
        ‖(Real.sqrt (1 + α k) : ℂ) * β k‖ ^ 2 * vecNormSq (h k) := by
      nlinarith
    exact (le_div_iff₀ (sq_pos_of_pos hlam)).mpr (by linarith)

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous fun a ↦ ∑ i, f i a := by
  classical
  exact Finset.induction_on Finset.univ continuous_const fun i s hi hs ↦ by
    simp only [Finset.sum_insert hi]
    exact (hf i).add hs

private lemma continuousOn_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {s : Set α} {f : ι → α → ℝ} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun a ↦ ∑ i, f i a) s := by
  classical
  exact Finset.induction_on Finset.univ continuousOn_const fun i t hi ht ↦ by
    simp only [Finset.sum_insert hi]
    exact (hf i).add ht

private lemma continuousOn_beamformingCandidate_power {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (α : Fin K → ℝ) (β : Fin K → ℂ) :
    ContinuousOn (fun lam : ℝ ↦ ∑ k : Fin K, vecNormSq (beamformingCandidate h α β lam k))
      (Set.Ioi 0) := by
  have hA : Continuous (beamformingSystemMatrix h β) := by
    unfold beamformingSystemMatrix
    exact continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hdet_cont : Continuous fun lam : ℝ ↦ (beamformingSystemMatrix h β lam).det :=
    hA.matrix_det
  have hadj_cont : Continuous fun lam : ℝ ↦ (beamformingSystemMatrix h β lam).adjugate := by
    refine continuous_matrix fun i j ↦ ?_
    simp_rw [Matrix.adjugate_apply]
    refine Continuous.matrix_det (continuous_matrix fun r c ↦ ?_)
    by_cases hrj : r = j
    · subst hrj; simp [continuous_const]
    · simp only [Matrix.updateRow_apply, hrj, ↓reduceIte]
      exact (continuous_apply c).comp ((continuous_apply r).comp hA)
  have hinv_cont :
      ContinuousOn (fun lam : ℝ ↦ (beamformingSystemMatrix h β lam)⁻¹) (Set.Ioi 0) := by
    have heq : (fun lam : ℝ ↦ (beamformingSystemMatrix h β lam)⁻¹) =
        fun lam : ℝ ↦ ((beamformingSystemMatrix h β lam).det)⁻¹ •
          (beamformingSystemMatrix h β lam).adjugate := by
      ext lam
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    have hdet_inv : ContinuousOn (fun lam : ℝ ↦ ((beamformingSystemMatrix h β lam).det)⁻¹)
        (Set.Ioi 0) :=
      ContinuousOn.inv₀ hdet_cont.continuousOn fun lam hlam ↦
        ((Matrix.isUnit_iff_isUnit_det _).mp
          (beamformingSystemMatrix_isUnit h β hlam)).ne_zero
    exact ContinuousOn.smul hdet_inv hadj_cont.continuousOn
  refine continuousOn_sum_univ fun k ↦ ?_
  simp_rw [vecNormSq_def, beamformingCandidate_apply, Pi.smul_apply, smul_eq_mul, norm_mul]
  refine continuousOn_sum_univ fun m ↦ ?_
  refine ContinuousOn.pow (ContinuousOn.mul continuousOn_const (ContinuousOn.norm ?_)) 2
  have hmulvec : ContinuousOn (fun lam : ℝ ↦ (beamformingSystemMatrix h β lam)⁻¹ *ᵥ h k)
      (Set.Ioi 0) :=
    (Continuous.matrix_mulVec continuous_fst continuous_snd).comp_continuousOn
      (hinv_cont.prodMk continuousOn_const)
  exact (continuous_apply m).comp_continuousOn hmulvec

/-- Proposition 2 (existence of optimal beamforming update): for any positive transmit power
budget `P_T > 0`, there exists `w_op` satisfying the KKT optimality conditions of `(P_{2b})`. -/
theorem exists_isOptimalBeamformingUpdate {M K : ℕ} (h : Fin K → Fin M → ℂ)
    {P_T : ℝ} (hP : 0 < P_T) (α : Fin K → ℝ) (β : Fin K → ℂ) :
    ∃ w_op : Fin K → Fin M → ℂ, IsOptimalBeamformingUpdate h P_T α β w_op := by
  let g : ℝ → ℝ := fun lam ↦ ∑ k : Fin K, vecNormSq (beamformingCandidate h α β lam k)
  let B_num : ℝ := ∑ k : Fin K, ‖(Real.sqrt (1 + α k) : ℂ) * β k‖ ^ 2 * vecNormSq (h k)
  have hB_nonneg : 0 ≤ B_num :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)
  let lam₂ : ℝ := Real.sqrt (B_num / P_T) + 1
  have hlam₂_pos : 0 < lam₂ := by linarith [Real.sqrt_nonneg (B_num / P_T)]
  have hg_lam₂ : g lam₂ ≤ P_T := by
    calc
      g lam₂ ≤ B_num / lam₂ ^ 2 := candidate_power_bound h α β hlam₂_pos
      _ ≤ P_T := by
        have hsq_ge : B_num / P_T < lam₂ ^ 2 := by
          have hs : B_num / P_T = Real.sqrt (B_num / P_T) ^ 2 :=
            (Real.sq_sqrt (div_nonneg hB_nonneg (le_of_lt hP))).symm
          dsimp only [lam₂]
          nlinarith [Real.sqrt_nonneg (B_num / P_T)]
        rw [div_le_iff₀ (sq_pos_of_pos hlam₂_pos)]
        have hmul := (div_lt_iff₀ hP).mp hsq_ge
        linarith
  by_cases hex : ∃ lam₁ : ℝ, 0 < lam₁ ∧ P_T ≤ g lam₁
  · rcases hex with ⟨lam₁, hlam₁_pos, hg_lam₁⟩
    by_cases horder : lam₁ ≤ lam₂
    · have hcont : ContinuousOn g (Set.Icc lam₁ lam₂) :=
        (continuousOn_beamformingCandidate_power h α β).mono fun x hx ↦
          lt_of_lt_of_le hlam₁_pos hx.1
      rcases intermediate_value_Icc' horder hcont ⟨hg_lam₂, hg_lam₁⟩ with ⟨lam, hlam_mem, hglam⟩
      have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₁_pos hlam_mem.1
      refine ⟨beamformingCandidate h α β lam, ?_, lam, le_of_lt hlam_pos, ?_, ?_⟩
      · rw [satisfiesPowerConstraint_iff]; exact le_of_eq hglam
      · dsimp only [g] at hglam; rw [hglam, sub_self, mul_zero]
      · exact beamformingCandidate_mulVec h α β hlam_pos
    · push Not at horder
      have hcont : ContinuousOn g (Set.Icc lam₂ lam₁) :=
        (continuousOn_beamformingCandidate_power h α β).mono fun x hx ↦
          lt_of_lt_of_le hlam₂_pos hx.1
      rcases intermediate_value_Icc (le_of_lt horder) hcont ⟨hg_lam₂, hg_lam₁⟩ with
        ⟨lam, hlam_mem, hglam⟩
      have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₂_pos hlam_mem.1
      refine ⟨beamformingCandidate h α β lam, ?_, lam, le_of_lt hlam_pos, ?_, ?_⟩
      · rw [satisfiesPowerConstraint_iff]; exact le_of_eq hglam
      · dsimp only [g] at hglam; rw [hglam, sub_self, mul_zero]
      · exact beamformingCandidate_mulVec h α β hlam_pos
  · push Not at hex
    let ball : Set (Fin K → Fin M → ℂ) := {w | SatisfiesPowerConstraint P_T w}
    have hball_closed : IsClosed ball := by
      have heq : ball = (fun w : Fin K → Fin M → ℂ ↦ ∑ k : Fin K, vecNormSq (w k)) ⁻¹'
          Set.Iic P_T := by
        ext w
        exact satisfiesPowerConstraint_iff P_T w
      rw [heq]
      refine isClosed_Iic.preimage ?_
      refine continuous_sum_univ fun k ↦ ?_
      simp_rw [vecNormSq_def]
      refine continuous_sum_univ fun m ↦ ?_
      exact ((continuous_apply m).comp (continuous_apply k)).norm.pow 2
    have hball_bounded : Bornology.IsBounded ball := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Fin K → Fin M → ℂ)]
      refine ⟨Real.sqrt P_T, fun w hw ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg P_T)]
      intro k
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg P_T)]
      intro m
      have hm_le : ‖w k m‖ ^ 2 ≤ P_T := by
        have hw' : SatisfiesPowerConstraint P_T w := hw
        rw [satisfiesPowerConstraint_iff] at hw'
        have h1 : ‖w k m‖ ^ 2 ≤ vecNormSq (w k) := by
          rw [vecNormSq_def]
          exact Finset.single_le_sum (f := fun j ↦ ‖w k j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ m)
        have h2 : vecNormSq (w k) ≤ ∑ i : Fin K, vecNormSq (w i) :=
          Finset.single_le_sum (f := fun i ↦ vecNormSq (w i)) (fun _ _ ↦ vecNormSq_nonneg _)
            (Finset.mem_univ k)
        exact le_trans h1 (le_trans h2 hw')
      exact Real.le_sqrt_of_sq_le hm_le
    have hcompact : IsCompact ball :=
      Metric.isCompact_of_isClosed_isBounded hball_closed hball_bounded
    let seq : ℕ → Fin K → Fin M → ℂ := fun n ↦ beamformingCandidate h α β (1 / ((n : ℝ) + 1))
    have hseq_mem : ∀ n : ℕ, seq n ∈ ball := fun n ↦ by
      change SatisfiesPowerConstraint P_T (seq n)
      rw [satisfiesPowerConstraint_iff]
      exact le_of_lt (hex (1 / ((n : ℝ) + 1)) (by positivity))
    rcases hcompact.tendsto_subseq hseq_mem with ⟨w_op, hw_op, φ, hφ_mono, hφ_tendsto⟩
    refine ⟨w_op, hw_op, 0, le_rfl, zero_mul _, fun k ↦ ?_⟩
    have hlim_lam : Filter.Tendsto
        (fun n : ℕ ↦ (1 : ℝ) / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun n : ℕ ↦ (φ n : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop 1
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
      exact tendsto_const_nhds.div_atTop hnat
    have hlim_A : Filter.Tendsto
        (fun n : ℕ ↦ beamformingSystemMatrix h β (1 / ((φ n : ℝ) + 1)))
        Filter.atTop (nhds (beamformingSystemMatrix h β 0)) := by
      unfold beamformingSystemMatrix
      exact tendsto_const_nhds.add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_lam).smul tendsto_const_nhds)
    have hlim_w : Filter.Tendsto (fun n : ℕ ↦ seq (φ n) k) Filter.atTop (nhds (w_op k)) :=
      (continuous_apply k).continuousAt.tendsto.comp hφ_tendsto
    have hlim_lhs : Filter.Tendsto
        (fun n : ℕ ↦ beamformingSystemMatrix h β (1 / ((φ n : ℝ) + 1)) *ᵥ seq (φ n) k)
        Filter.atTop (nhds (beamformingSystemMatrix h β 0 *ᵥ w_op k)) :=
      (Continuous.matrix_mulVec continuous_fst continuous_snd).continuousAt.tendsto.comp
        (hlim_A.prodMk_nhds hlim_w)
    have heq_const :
        (fun n : ℕ ↦ beamformingSystemMatrix h β (1 / ((φ n : ℝ) + 1)) *ᵥ seq (φ n) k) =
          fun _ ↦ ((Real.sqrt (1 + α k) : ℂ) * β k) • h k := by
      ext n
      exact congr_fun (beamformingCandidate_mulVec h α β (by positivity) k) _
    rw [heq_const] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs tendsto_const_nhds

/-- Optimal beamforming update `W^{op}` chosen from the KKT-optimal solution set (`\label{ww}`). -/
noncomputable def optBeamformingUpdate {M K : ℕ} (h : Fin K → Fin M → ℂ)
    {P_T : ℝ} (hP : 0 < P_T) (α : Fin K → ℝ) (β : Fin K → ℂ) : Fin K → Fin M → ℂ :=
  Classical.choose (exists_isOptimalBeamformingUpdate h hP α β)

theorem optBeamformingUpdate_spec {M K : ℕ} (h : Fin K → Fin M → ℂ)
    {P_T : ℝ} (hP : 0 < P_T) (α : Fin K → ℝ) (β : Fin K → ℂ) :
    IsOptimalBeamformingUpdate h P_T α β (optBeamformingUpdate h hP α β) :=
  Classical.choose_spec (exists_isOptimalBeamformingUpdate h hP α β)

end Proposition2

section Proposition3

/-- Cascaded user-RIS-BS channel vector `b_{i,k} = diag(h_{r,k}^H) G^H w_i` (`\label{eqP3}`). -/
def cascadedVec {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (h_r : Fin K → Fin N → ℂ)
    (w : Fin K → Fin M → ℂ) (i k : Fin K) (n : Fin N) : ℂ :=
  star (h_r k n) * ∑ m : Fin M, star (G m n) * w i m

theorem cascadedVec_apply {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (h_r : Fin K → Fin N → ℂ)
    (w : Fin K → Fin M → ℂ) (i k : Fin K) (n : Fin N) :
    cascadedVec G h_r w i k n = star (h_r k n) * ∑ m : Fin M, star (G m n) * w i m := by
  unfold cascadedVec
  rfl

/-- Inner product identity `h_k(φ)^H w_i = φ^T b_{i,k}`. -/
theorem dotProduct_equivChannel_eq_cascadedVec {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (φ : Fin N → ℂ) (w : Fin K → Fin M → ℂ) (i k : Fin K) :
    star (equivChannel G h_r φ k) ⬝ᵥ w i = φ ⬝ᵥ cascadedVec G h_r w i k := by
  simp only [dotProduct, Pi.star_apply, equivChannel_apply, cascadedVec_apply, star_sum,
    star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Conjugate phase inner product identity `h_k(φ^*)^H w_i = φ^H b_{i,k}` (`\label{eqP3}`). -/
theorem dotProduct_equivChannel_star_eq_cascadedVec {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (φ : Fin N → ℂ) (w : Fin K → Fin M → ℂ) (i k : Fin K) :
    star (equivChannel G h_r (star φ) k) ⬝ᵥ w i = star φ ⬝ᵥ cascadedVec G h_r w i k := by
  rw [dotProduct_equivChannel_eq_cascadedVec]

/-- Passive reflecting objective `f_3(φ) = ∑_k (1 + α_k) |φ^H b_{k,k}|^2 /
(∑_i |φ^H b_{i,k}|^2 + σ₀^2)` (`\label{eqP3}`). -/
noncomputable def passiveReflectingObj {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) : ℝ :=
  ∑ k : Fin K, (1 + α k) * ‖star φ ⬝ᵥ cascadedVec G h_r w k k‖ ^ 2 /
    (∑ i : Fin K, ‖star φ ⬝ᵥ cascadedVec G h_r w i k‖ ^ 2 + σ₀Sq)

theorem passiveReflectingObj_def {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) :
    passiveReflectingObj G h_r σ₀Sq α w φ =
      ∑ k : Fin K, (1 + α k) * ‖star φ ⬝ᵥ cascadedVec G h_r w k k‖ ^ 2 /
        (∑ i : Fin K, ‖star φ ⬝ᵥ cascadedVec G h_r w i k‖ ^ 2 + σ₀Sq) := by
  unfold passiveReflectingObj
  rfl

/-- Equivalence `f_{2a}(W; h(φ)) = f_3(φ^*)` connecting `(P_{2a})` and `(P_3)`. -/
theorem fracBeamformingObj_equivChannel_eq_passiveReflectingObj {M N K : ℕ}
    (G : Matrix (Fin M) (Fin N) ℂ) (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ)
    (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) :
    fracBeamformingObj (equivChannel G h_r φ) σ₀Sq α w =
      passiveReflectingObj G h_r σ₀Sq α w (star φ) := by
  rw [fracBeamformingObj_def, passiveReflectingObj_def]
  simp only [star_star, dotProduct_equivChannel_eq_cascadedVec]

/-- Quadratic transform objective `f_{3a}(φ, ε)` for passive reflecting (Appendix A Eq. 58). -/
noncomputable def quadReflectingObj {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (ε : Fin K → ℂ) : ℝ :=
  ∑ k : Fin K, 2 * Real.sqrt (1 + α k) *
      (star (ε k) * (star φ ⬝ᵥ cascadedVec G h_r w k k)).re -
    ∑ k : Fin K, ‖ε k‖ ^ 2 * (∑ i : Fin K, ‖star φ ⬝ᵥ cascadedVec G h_r w i k‖ ^ 2 + σ₀Sq)

theorem quadReflectingObj_def {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (ε : Fin K → ℂ) :
    quadReflectingObj G h_r σ₀Sq α w φ ε =
      ∑ k : Fin K, 2 * Real.sqrt (1 + α k) *
          (star (ε k) * (star φ ⬝ᵥ cascadedVec G h_r w k k)).re -
        ∑ k : Fin K, ‖ε k‖ ^ 2 * (∑ i : Fin K, ‖star φ ⬝ᵥ cascadedVec G h_r w i k‖ ^ 2 + σ₀Sq) := by
  unfold quadReflectingObj
  rfl

/-- Optimal auxiliary variable `ε_k^{op}` for passive reflecting (`\label{varr}`, corrected with
`b_{k,k}` in the numerator). -/
noncomputable def optEpsilon {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (k : Fin K) : ℂ :=
  (Real.sqrt (1 + α k) : ℂ) * (star φ ⬝ᵥ cascadedVec G h_r w k k) /
    ((∑ i : Fin K, ‖star φ ⬝ᵥ cascadedVec G h_r w i k‖ ^ 2 + σ₀Sq : ℝ) : ℂ)

theorem optEpsilon_apply {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (k : Fin K) :
    optEpsilon G h_r σ₀Sq α w φ k =
      (Real.sqrt (1 + α k) : ℂ) * (star φ ⬝ᵥ cascadedVec G h_r w k k) /
        ((∑ i : Fin K, ‖star φ ⬝ᵥ cascadedVec G h_r w i k‖ ^ 2 + σ₀Sq : ℝ) : ℂ) := by
  unfold optEpsilon
  rfl

/-- Quadratic transform lower bound `f_{3a}(φ, ε) ≤ f_3(φ)` for all `ε : Fin K → ℂ`. -/
theorem quadReflectingObj_le_passiveReflectingObj {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) {α : Fin K → ℝ}
    (hα : ∀ k : Fin K, 0 ≤ 1 + α k) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (ε : Fin K → ℂ) :
    quadReflectingObj G h_r σ₀Sq α w φ ε ≤ passiveReflectingObj G h_r σ₀Sq α w φ := by
  rw [quadReflectingObj_def, passiveReflectingObj_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hD : 0 < ∑ i : Fin K, ‖star φ ⬝ᵥ cascadedVec G h_r w i k‖ ^ 2 + σ₀Sq := by
    have hs : 0 ≤ ∑ i : Fin K, ‖star φ ⬝ᵥ cascadedVec G h_r w i k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  rw [quad_transform_term_identity hD (star φ ⬝ᵥ cascadedVec G h_r w k k) (ε k),
    Real.sq_sqrt (hα k)]
  have hrem : 0 ≤ (∑ i : Fin K, ‖star φ ⬝ᵥ cascadedVec G h_r w i k‖ ^ 2 + σ₀Sq) *
      ‖ε k - (Real.sqrt (1 + α k) : ℂ) * (star φ ⬝ᵥ cascadedVec G h_r w k k) /
        ((∑ i : Fin K, ‖star φ ⬝ᵥ cascadedVec G h_r w i k‖ ^ 2 + σ₀Sq : ℝ) : ℂ)‖ ^ 2 :=
    mul_nonneg (le_of_lt hD) (sq_nonneg _)
  linarith

/-- Quadratic transform tightness `f_{3a}(φ, ε^{op}) = f_3(φ)` at `ε^{op}` (`\label{varr}`). -/
theorem quadReflectingObj_optEpsilon_eq {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) {α : Fin K → ℝ}
    (hα : ∀ k : Fin K, 0 ≤ 1 + α k) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) :
    quadReflectingObj G h_r σ₀Sq α w φ (optEpsilon G h_r σ₀Sq α w φ) =
      passiveReflectingObj G h_r σ₀Sq α w φ := by
  rw [quadReflectingObj_def, passiveReflectingObj_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hD : 0 < ∑ i : Fin K, ‖star φ ⬝ᵥ cascadedVec G h_r w i k‖ ^ 2 + σ₀Sq := by
    have hs : 0 ≤ ∑ i : Fin K, ‖star φ ⬝ᵥ cascadedVec G h_r w i k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  rw [optEpsilon_apply, quad_transform_term_identity hD (star φ ⬝ᵥ cascadedVec G h_r w k k) _,
    Real.sq_sqrt (hα k)]
  simp

/-- Hermitian matrix `U = ∑_k |ε_k|^2 ∑_i b_{i,k} b_{i,k}^H` in Eq. (61) (`\label{27}`). -/
noncomputable def reflectingQuadMatrix {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (w : Fin K → Fin M → ℂ) (ε : Fin K → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ k : Fin K, ((‖ε k‖ ^ 2 : ℝ) : ℂ) •
    ∑ i : Fin K, Matrix.vecMulVec (cascadedVec G h_r w i k) (star (cascadedVec G h_r w i k))

theorem reflectingQuadMatrix_def {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (w : Fin K → Fin M → ℂ) (ε : Fin K → ℂ) :
    reflectingQuadMatrix G h_r w ε =
      ∑ k : Fin K, ((‖ε k‖ ^ 2 : ℝ) : ℂ) •
        ∑ i : Fin K,
          Matrix.vecMulVec (cascadedVec G h_r w i k) (star (cascadedVec G h_r w i k)) := by
  unfold reflectingQuadMatrix
  rfl

/-- Linear coefficient vector `V = ∑_k √(1 + α_k) ε_k^* b_{k,k}` in Eq. (61) (`\label{27}`). -/
noncomputable def reflectingLinearVec {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (ε : Fin K → ℂ) :
    Fin N → ℂ :=
  ∑ k : Fin K, ((Real.sqrt (1 + α k) : ℂ) * star (ε k)) • cascadedVec G h_r w k k

theorem reflectingLinearVec_def {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (ε : Fin K → ℂ) :
    reflectingLinearVec G h_r α w ε =
      ∑ k : Fin K, ((Real.sqrt (1 + α k) : ℂ) * star (ε k)) • cascadedVec G h_r w k k := by
  unfold reflectingLinearVec
  rfl

/-- Constant offset `C = ∑_k |ε_k|^2 σ₀^2` in Eq. (61) (`\label{27}`). -/
noncomputable def reflectingConstTerm {K : ℕ} (σ₀Sq : ℝ) (ε : Fin K → ℂ) : ℝ :=
  ∑ k : Fin K, ‖ε k‖ ^ 2 * σ₀Sq

theorem reflectingConstTerm_def {K : ℕ} (σ₀Sq : ℝ) (ε : Fin K → ℂ) :
    reflectingConstTerm σ₀Sq ε = ∑ k : Fin K, ‖ε k‖ ^ 2 * σ₀Sq := by
  unfold reflectingConstTerm
  rfl

/-- Quadratic form representation `f_{3a}(φ, ε) = -Re(φ^H U φ) + 2 Re(φ^H V) - C`
(`\label{TR}`). -/
theorem quadReflectingObj_eq_quadraticForm {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (ε : Fin K → ℂ) :
    quadReflectingObj G h_r σ₀Sq α w φ ε =
      -(star φ ⬝ᵥ (reflectingQuadMatrix G h_r w ε *ᵥ φ)).re +
        2 * (star φ ⬝ᵥ reflectingLinearVec G h_r α w ε).re -
        reflectingConstTerm σ₀Sq ε := by
  rw [quadReflectingObj_def, reflectingQuadMatrix_def, reflectingLinearVec_def,
    reflectingConstTerm_def]
  have hlin : (star φ ⬝ᵥ ∑ k : Fin K,
      ((Real.sqrt (1 + α k) : ℂ) * star (ε k)) • cascadedVec G h_r w k k).re =
      ∑ k : Fin K, Real.sqrt (1 + α k) *
        (star (ε k) * (star φ ⬝ᵥ cascadedVec G h_r w k k)).re := by
    simp only [dotProduct, Pi.star_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : (∑ n : Fin N, star (φ n) *
        (((Real.sqrt (1 + α k) : ℂ) * star (ε k)) * cascadedVec G h_r w k k n)) =
        (Real.sqrt (1 + α k) : ℂ) * (star (ε k) *
          ∑ n : Fin N, star (φ n) * cascadedVec G h_r w k k n) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    have hsum_eq : (∑ n : Fin N,
        (star (φ n) * ((Real.sqrt (1 + α k) : ℂ) * star (ε k) *
          cascadedVec G h_r w k k n)).re) =
        (∑ n : Fin N, star (φ n) * ((Real.sqrt (1 + α k) : ℂ) * star (ε k) *
          cascadedVec G h_r w k k n)).re := (Complex.re_sum _ _).symm
    rw [hsum_eq, h1, Complex.re_ofReal_mul]
    have hmul_sum : star (ε k) * ∑ n : Fin N, star (φ n) * cascadedVec G h_r w k k n =
        ∑ n : Fin N, star (ε k) * (star (φ n) * cascadedVec G h_r w k k n) :=
      Finset.mul_sum _ _ _
    rw [hmul_sum, Complex.re_sum, Finset.mul_sum]
  have hquad : (star φ ⬝ᵥ ((∑ k : Fin K, ((‖ε k‖ ^ 2 : ℝ) : ℂ) •
      ∑ i : Fin K, Matrix.vecMulVec (cascadedVec G h_r w i k)
        (star (cascadedVec G h_r w i k))) *ᵥ φ)).re =
      ∑ k : Fin K, ‖ε k‖ ^ 2 * ∑ i : Fin K, ‖star φ ⬝ᵥ cascadedVec G h_r w i k‖ ^ 2 := by
    have hterm : ∀ k i : Fin K,
        ((‖ε k‖ ^ 2 : ℝ) : ℂ) * ((‖star φ ⬝ᵥ cascadedVec G h_r w i k‖ ^ 2 : ℝ) : ℂ) =
          ∑ n : Fin N, ∑ q : Fin N,
            star (φ n) * (((‖ε k‖ ^ 2 : ℝ) : ℂ) *
              (cascadedVec G h_r w i k n * star (cascadedVec G h_r w i k q)) * φ q) := by
      intro k i
      have hconj : (∑ q : Fin N, star (cascadedVec G h_r w i k q) * φ q) =
          star (star φ ⬝ᵥ cascadedVec G h_r w i k) := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, mul_comm]
      have hprod : (star φ ⬝ᵥ cascadedVec G h_r w i k) *
          (∑ q : Fin N, star (cascadedVec G h_r w i k q) * φ q) =
          ((‖star φ ⬝ᵥ cascadedVec G h_r w i k‖ ^ 2 : ℝ) : ℂ) := by
        rw [hconj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← hprod]
      simp only [dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    have hcomplex : (star φ ⬝ᵥ ((∑ k : Fin K, ((‖ε k‖ ^ 2 : ℝ) : ℂ) •
        ∑ i : Fin K, Matrix.vecMulVec (cascadedVec G h_r w i k)
          (star (cascadedVec G h_r w i k))) *ᵥ φ)) =
        ((∑ k : Fin K, ‖ε k‖ ^ 2 *
          ∑ i : Fin K, ‖star φ ⬝ᵥ cascadedVec G h_r w i k‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul]
      simp_rw [Finset.mul_sum, hterm]
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext q; arg 2; ext k; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext k; arg 2; ext i; rw [Finset.sum_comm]
    rw [hcomplex, Complex.ofReal_re]
  have hc : (∑ k : Fin K, ‖ε k‖ ^ 2 * (∑ i : Fin K, ‖star φ ⬝ᵥ cascadedVec G h_r w i k‖ ^ 2 +
      σ₀Sq)) =
      (∑ k : Fin K, ‖ε k‖ ^ 2 * ∑ i : Fin K, ‖star φ ⬝ᵥ cascadedVec G h_r w i k‖ ^ 2) +
        ∑ k : Fin K, ‖ε k‖ ^ 2 * σ₀Sq := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hquad, hlin, hc, Finset.mul_sum]
  have hlin2 : (∑ k : Fin K, 2 * Real.sqrt (1 + α k) *
      (star (ε k) * (star φ ⬝ᵥ cascadedVec G h_r w k k)).re) =
      2 * ∑ k : Fin K, Real.sqrt (1 + α k) *
        (star (ε k) * (star φ ⬝ᵥ cascadedVec G h_r w k k)).re := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
  have hlin3 : (∑ k : Fin K, 2 * (Real.sqrt (1 + α k) *
      (star (ε k) * (star φ ⬝ᵥ cascadedVec G h_r w k k)).re)) =
      2 * ∑ k : Fin K, Real.sqrt (1 + α k) *
        (star (ε k) * (star φ ⬝ᵥ cascadedVec G h_r w k k)).re :=
    (Finset.mul_sum _ _ _).symm
  rw [hlin2, hlin3]
  ring

/-- `U = reflectingQuadMatrix G h_r w ε` is Hermitian. -/
theorem reflectingQuadMatrix_isHermitian {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (w : Fin K → Fin M → ℂ) (ε : Fin K → ℂ) :
    Matrix.IsHermitian (reflectingQuadMatrix G h_r w ε) := by
  rw [reflectingQuadMatrix_def]
  refine Matrix.IsHermitian.ext fun p q ↦ ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    smul_eq_mul, star_sum, star_mul', star_star]
  simp only [Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Scalar coefficient `B_1 = u_{n,n}` in Appendix A Eq. (64). -/
noncomputable def reflectingB1 {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (w : Fin K → Fin M → ℂ) (ε : Fin K → ℂ) (n : Fin N) : ℝ :=
  (reflectingQuadMatrix G h_r w ε n n).re

theorem reflectingB1_def {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (w : Fin K → Fin M → ℂ) (ε : Fin K → ℂ) (n : Fin N) :
    reflectingB1 G h_r w ε n = (reflectingQuadMatrix G h_r w ε n n).re := by
  unfold reflectingB1
  rfl

/-- Complex coefficient `B_2 = v_n - ∑_{q ≠ n} u_{n,q} φ_q` in Proposition 3 (`\label{angle}`,
Appendix A Eq. 64). -/
noncomputable def reflectingB2 {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (ε : Fin K → ℂ) (φ : Fin N → ℂ) (n : Fin N) : ℂ :=
  reflectingLinearVec G h_r α w ε n -
    ∑ q ∈ Finset.univ.erase n, reflectingQuadMatrix G h_r w ε n q * φ q

theorem reflectingB2_def {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (ε : Fin K → ℂ) (φ : Fin N → ℂ) (n : Fin N) :
    reflectingB2 G h_r α w ε φ n =
      reflectingLinearVec G h_r α w ε n -
        ∑ q ∈ Finset.univ.erase n, reflectingQuadMatrix G h_r w ε n q * φ q := by
  unfold reflectingB2
  rfl

/-- Constant remainder `B_3` independent of `φ_n` in Appendix A Eq. (64). -/
noncomputable def reflectingB3 {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (ε : Fin K → ℂ) (φ : Fin N → ℂ) (n : Fin N) : ℝ :=
  2 * (∑ i ∈ Finset.univ.erase n, star (φ i) * reflectingLinearVec G h_r α w ε i).re -
    (∑ i ∈ Finset.univ.erase n, ∑ q ∈ Finset.univ.erase n,
      star (φ i) * reflectingQuadMatrix G h_r w ε i q * φ q).re -
    reflectingConstTerm σ₀Sq ε

theorem reflectingB3_def {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (ε : Fin K → ℂ) (φ : Fin N → ℂ) (n : Fin N) :
    reflectingB3 G h_r σ₀Sq α w ε φ n =
      2 * (∑ i ∈ Finset.univ.erase n, star (φ i) * reflectingLinearVec G h_r α w ε i).re -
        (∑ i ∈ Finset.univ.erase n, ∑ q ∈ Finset.univ.erase n,
          star (φ i) * reflectingQuadMatrix G h_r w ε i q * φ q).re -
        reflectingConstTerm σ₀Sq ε := by
  unfold reflectingB3
  rfl

private lemma hermitian_quadForm_update {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U.IsHermitian) (V : Fin N → ℂ) (C : ℝ) (φ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    -(star (Function.update φ n z) ⬝ᵥ (U *ᵥ Function.update φ n z)).re +
      2 * (star (Function.update φ n z) ⬝ᵥ V).re - C =
      -‖z‖ ^ 2 * (U n n).re +
        2 * (star z * (V n - ∑ q ∈ Finset.univ.erase n, U n q * φ q)).re +
        (2 * (∑ i ∈ Finset.univ.erase n, star (φ i) * V i).re -
          (∑ i ∈ Finset.univ.erase n, ∑ q ∈ Finset.univ.erase n,
            star (φ i) * U i q * φ q).re - C) := by
  have hlin : star (Function.update φ n z) ⬝ᵥ V =
      star z * V n + ∑ i ∈ Finset.univ.erase n, star (φ i) * V i := by
    rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ n := (Finset.mem_erase.mp hi).1
      simp [hne]
  have hquad : star (Function.update φ n z) ⬝ᵥ (U *ᵥ Function.update φ n z) =
      star z * U n n * z +
        (∑ q ∈ Finset.univ.erase n, star z * U n q * φ q) +
        (∑ i ∈ Finset.univ.erase n, star (φ i) * U i n * z) +
        ∑ i ∈ Finset.univ.erase n, ∑ q ∈ Finset.univ.erase n, star (φ i) * U i q * φ q := by
    have hsplit : ∀ ψ : Fin N → ℂ, star ψ ⬝ᵥ (U *ᵥ ψ) =
        ∑ i : Fin N, ∑ q : Fin N, star (ψ i) * (U i q * ψ q) := fun ψ ↦ by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum]
    rw [hsplit (Function.update φ n z)]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
    have h0 : ∑ q : Fin N, star (Function.update φ n z n) *
        (U n q * Function.update φ n z q) =
        star z * U n n * z + ∑ q ∈ Finset.univ.erase n, star z * U n q * φ q := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
      congr 1
      · simp [mul_assoc]
      · refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hne : q ≠ n := (Finset.mem_erase.mp hq).1
        simp [hne, mul_assoc]
    have h1 : ∑ i ∈ Finset.univ.erase n, ∑ q : Fin N,
        star (Function.update φ n z i) * (U i q * Function.update φ n z q) =
        (∑ i ∈ Finset.univ.erase n, star (φ i) * U i n * z) +
          ∑ i ∈ Finset.univ.erase n, ∑ q ∈ Finset.univ.erase n, star (φ i) * U i q * φ q := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne_i : i ≠ n := (Finset.mem_erase.mp hi).1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
      congr 1
      · simp [hne_i, mul_assoc]
      · refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hne_q : q ≠ n := (Finset.mem_erase.mp hq).1
        simp [hne_i, hne_q, mul_assoc]
    rw [h0, h1]
    ring
  have hdiag : (star z * U n n * z).re = ‖z‖ ^ 2 * (U n n).re := by
    have hh := congr_fun (congr_fun hU n) n
    rw [Matrix.conjTranspose_apply] at hh
    have him : (U n n).im = 0 := by
      have := congr_arg Complex.im hh
      simp at this
      linarith
    set r : ℝ := (U n n).re
    have hUnn : U n n = (r : ℂ) := Complex.ext rfl him
    rw [hUnn, mul_comm (star z), mul_assoc, mul_comm (star z) z, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re,
      mul_comm]
  have hcross : (∑ i ∈ Finset.univ.erase n, star (φ i) * U i n * z).re =
      (∑ q ∈ Finset.univ.erase n, star z * U n q * φ q).re := by
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hh := hU.apply n i
    have hconj : star (star (φ i) * U i n * z) = star z * U n i * φ i := by
      simp only [star_mul', star_star, hh]
      ring
    rw [← Complex.conj_re (star (φ i) * U i n * z), ← Complex.star_def, hconj]
  have hsub_term : (star z * (V n - ∑ q ∈ Finset.univ.erase n, U n q * φ q)).re =
      (star z * V n).re - (∑ q ∈ Finset.univ.erase n, star z * U n q * φ q).re := by
    rw [mul_sub, Complex.sub_re]
    congr 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_assoc]
  rw [hlin, hquad, Complex.add_re, Complex.add_re, Complex.add_re, hdiag, hcross,
    Complex.add_re, hsub_term]
  simp only [Complex.re_sum]
  have h2sum : 2 * ((star z * V n).re + (∑ i ∈ Finset.univ.erase n, (star (φ i) * V i).re)) =
      2 * (star z * V n).re + 2 * ∑ i ∈ Finset.univ.erase n, (star (φ i) * V i).re := by
    ring
  rw [h2sum]
  ring

/-- Coordinate decomposition of `f_{3a}` with respect to the `n`-th RIS phase element `z`
(Appendix A Eq. 65, `\label{SEE}`). -/
theorem quadReflectingObj_coord_decomp {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (ε : Fin K → ℂ) (φ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    quadReflectingObj G h_r σ₀Sq α w (Function.update φ n z) ε =
      -‖z‖ ^ 2 * reflectingB1 G h_r w ε n +
        2 * (star z * reflectingB2 G h_r α w ε φ n).re +
        reflectingB3 G h_r σ₀Sq α w ε φ n := by
  rw [quadReflectingObj_eq_quadraticForm, reflectingB1_def, reflectingB2_def, reflectingB3_def]
  exact hermitian_quadForm_update (reflectingQuadMatrix G h_r w ε)
    (reflectingQuadMatrix_isHermitian G h_r w ε) (reflectingLinearVec G h_r α w ε)
    (reflectingConstTerm σ₀Sq ε) φ n z

/-- Optimal phase angle `θ_n^{op} = ∠B_2` in Proposition 3 (`\label{angle}`). -/
noncomputable def optThetaCoord {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (ε : Fin K → ℂ) (φ : Fin N → ℂ) (n : Fin N) : ℝ :=
  Complex.arg (reflectingB2 G h_r α w ε φ n)

theorem optThetaCoord_def {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (ε : Fin K → ℂ) (φ : Fin N → ℂ) (n : Fin N) :
    optThetaCoord G h_r α w ε φ n = Complex.arg (reflectingB2 G h_r α w ε φ n) := by
  unfold optThetaCoord
  rfl

/-- Optimal RIS phase element `φ_n^{op} = exp(j θ_n^{op})` in Proposition 3 (`\label{phi}`). -/
noncomputable def optPhiCoord {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (ε : Fin K → ℂ) (φ : Fin N → ℂ) (n : Fin N) : ℂ :=
  Complex.exp ((optThetaCoord G h_r α w ε φ n : ℂ) * Complex.I)

theorem optPhiCoord_def {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (ε : Fin K → ℂ) (φ : Fin N → ℂ) (n : Fin N) :
    optPhiCoord G h_r α w ε φ n =
      Complex.exp ((optThetaCoord G h_r α w ε φ n : ℂ) * Complex.I) := by
  unfold optPhiCoord
  rfl

@[simp]
theorem norm_optPhiCoord_eq_one {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (ε : Fin K → ℂ) (φ : Fin N → ℂ) (n : Fin N) :
    ‖optPhiCoord G h_r α w ε φ n‖ = 1 := by
  rw [optPhiCoord_def]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Proposition 3 (coordinate optimality, `\label{phi}`, `\label{angle}`): for every unit-modulus
candidate `z` (`‖z‖ = 1`), updating coordinate `n` to `optPhiCoord` achieves at least the same
quadratic transform objective `f_{3a}`. -/
theorem quadReflectingObj_le_optPhiCoord {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (ε : Fin K → ℂ) (φ : Fin N → ℂ) (n : Fin N) {z : ℂ} (hz : ‖z‖ = 1) :
    quadReflectingObj G h_r σ₀Sq α w (Function.update φ n z) ε ≤
      quadReflectingObj G h_r σ₀Sq α w (Function.update φ n (optPhiCoord G h_r α w ε φ n)) ε := by
  rw [quadReflectingObj_coord_decomp, quadReflectingObj_coord_decomp, hz, norm_optPhiCoord_eq_one]
  set B₂ := reflectingB2 G h_r α w ε φ n
  set z_op := optPhiCoord G h_r α w ε φ n
  have hop_re : (star z_op * B₂).re = ‖B₂‖ := by
    have hpolar : (‖B₂‖ : ℂ) * z_op = B₂ := by
      dsimp only [z_op]
      rw [optPhiCoord_def, optThetaCoord_def]
      exact Complex.norm_mul_exp_arg_mul_I B₂
    have hprod : star z_op * B₂ = ((‖B₂‖ : ℂ)) := by
      calc
        star z_op * B₂ = star z_op * ((‖B₂‖ : ℂ) * z_op) := by rw [hpolar]
        _ = (‖B₂‖ : ℂ) * (z_op * star z_op) := by ring
        _ = (‖B₂‖ : ℂ) * ((‖z_op‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = (‖B₂‖ : ℂ) := by
          rw [norm_optPhiCoord_eq_one, one_pow, Complex.ofReal_one, mul_one]
    rw [hprod, Complex.ofReal_re]
  have hz_re : (star z * B₂).re ≤ ‖B₂‖ := by
    calc
      (star z * B₂).re ≤ ‖star z * B₂‖ := Complex.re_le_norm _
      _ = ‖star z‖ * ‖B₂‖ := norm_mul _ _
      _ = ‖B₂‖ := by rw [norm_star, hz, one_mul]
  linarith

/-- Sequential coordinate-wise phase sweep updating `n = 0, ..., N - 1` in order (`\label{phi}`). -/
noncomputable def optPhiSweep {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (ε : Fin K → ℂ) (φ : Fin N → ℂ) : Fin N → ℂ :=
  Fin.foldl N (fun ψ n ↦ Function.update ψ n (optPhiCoord G h_r α w ε ψ n)) φ

theorem optPhiSweep_def {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (ε : Fin K → ℂ) (φ : Fin N → ℂ) :
    optPhiSweep G h_r α w ε φ =
      Fin.foldl N (fun ψ n ↦ Function.update ψ n (optPhiCoord G h_r α w ε ψ n)) φ := by
  unfold optPhiSweep
  rfl

private lemma fin_foldl_rel {α : Type*} (R : α → α → Prop) (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z) :
    ∀ (N : ℕ) (f : α → Fin N → α) (x : α),
      (∀ y i, R y (f y i)) → R x (Fin.foldl N f x)
  | 0, _, x, _ => by rw [Fin.foldl_zero]; exact hrefl x
  | N + 1, f, x, hf => by
    rw [Fin.foldl_succ]
    exact htrans x (f x 0) _ (hf x 0) (fin_foldl_rel R hrefl htrans N _ _ fun y i ↦ hf y i.succ)

/-- Sequential phase sweep preserves the RIS unit-modulus constraint `|φ_n| = 1`. -/
theorem isUnitModulus_optPhiSweep {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (ε : Fin K → ℂ) {φ : Fin N → ℂ} (hφ : IsUnitModulus φ) :
    IsUnitModulus (optPhiSweep G h_r α w ε φ) := by
  rw [optPhiSweep_def]
  refine fin_foldl_rel (fun a b ↦ IsUnitModulus a → IsUnitModulus b)
    (fun _ h ↦ h) (fun _ _ _ h1 h2 h ↦ h2 (h1 h)) N _ φ (fun ψ n hψ ↦ ?_) hφ
  rw [isUnitModulus_iff] at hψ ⊢
  intro m
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [Function.update_of_ne hmn, hψ m]

/-- Sequential coordinate-wise phase sweep monotonically increases `f_{3a}(φ, ε)`. -/
theorem quadReflectingObj_le_optPhiSweep {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (ε : Fin K → ℂ) {φ : Fin N → ℂ} (hφ : IsUnitModulus φ) :
    quadReflectingObj G h_r σ₀Sq α w φ ε ≤
      quadReflectingObj G h_r σ₀Sq α w (optPhiSweep G h_r α w ε φ) ε := by
  rw [optPhiSweep_def]
  have hstep : ∀ (ψ : Fin N → ℂ) (n : Fin N),
      (IsUnitModulus ψ → IsUnitModulus (Function.update ψ n (optPhiCoord G h_r α w ε ψ n)) ∧
        quadReflectingObj G h_r σ₀Sq α w ψ ε ≤
          quadReflectingObj G h_r σ₀Sq α w
            (Function.update ψ n (optPhiCoord G h_r α w ε ψ n)) ε) := by
    intro ψ n hψ
    rw [isUnitModulus_iff] at hψ
    refine ⟨?_, ?_⟩
    · rw [isUnitModulus_iff]
      intro m
      by_cases hmn : m = n
      · subst hmn; simp
      · simp [Function.update_of_ne hmn, hψ m]
    · have hself : Function.update ψ n (ψ n) = ψ := Function.update_eq_self n ψ
      calc
        quadReflectingObj G h_r σ₀Sq α w ψ ε =
            quadReflectingObj G h_r σ₀Sq α w (Function.update ψ n (ψ n)) ε := by rw [hself]
        _ ≤ quadReflectingObj G h_r σ₀Sq α w
              (Function.update ψ n (optPhiCoord G h_r α w ε ψ n)) ε :=
            quadReflectingObj_le_optPhiCoord G h_r σ₀Sq α w ε ψ n (hψ n)
  exact (fin_foldl_rel
    (fun a b ↦ IsUnitModulus a → IsUnitModulus b ∧
      quadReflectingObj G h_r σ₀Sq α w a ε ≤ quadReflectingObj G h_r σ₀Sq α w b ε)
    (fun _ h ↦ ⟨h, le_rfl⟩)
    (fun _ _ _ h1 h2 h ↦ ⟨(h2 (h1 h).1).1, le_trans (h1 h).2 (h2 (h1 h).1).2⟩)
    N _ φ hstep hφ).2

/-- Monotonicity-safeguarded RIS phase update in Algorithm 1 lines 504–508. -/
noncomputable def guardedPhiUpdate {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (φ_prev φ_cand : Fin N → ℂ) : Fin N → ℂ :=
  if passiveReflectingObj G h_r σ₀Sq α w φ_prev ≤ passiveReflectingObj G h_r σ₀Sq α w φ_cand then
    φ_cand
  else
    φ_prev

theorem guardedPhiUpdate_def {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (φ_prev φ_cand : Fin N → ℂ) :
    guardedPhiUpdate G h_r σ₀Sq α w φ_prev φ_cand =
      if passiveReflectingObj G h_r σ₀Sq α w φ_prev ≤
          passiveReflectingObj G h_r σ₀Sq α w φ_cand then
        φ_cand
      else
        φ_prev := by
  unfold guardedPhiUpdate
  rfl

theorem isUnitModulus_guardedPhiUpdate {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    {φ_prev φ_cand : Fin N → ℂ} (hprev : IsUnitModulus φ_prev) (hcand : IsUnitModulus φ_cand) :
    IsUnitModulus (guardedPhiUpdate G h_r σ₀Sq α w φ_prev φ_cand) := by
  rw [guardedPhiUpdate_def]
  split_ifs
  · exact hcand
  · exact hprev

theorem passiveReflectingObj_le_guardedPhiUpdate {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (φ_prev φ_cand : Fin N → ℂ) :
    passiveReflectingObj G h_r σ₀Sq α w φ_prev ≤
      passiveReflectingObj G h_r σ₀Sq α w (guardedPhiUpdate G h_r σ₀Sq α w φ_prev φ_cand) := by
  rw [guardedPhiUpdate_def]
  split_ifs with hle
  · exact hle
  · exact le_rfl

/-- Counterexample to printing `b_{i,k}` instead of `b_{k,k}` in Eq. (36) (`\label{varr}`):
with `K = 2`, `w_0 = 1`, `w_1 = 0`, `G = 1`, `h_{r,k} = 1`, `φ = 1`, `α = 0`, `σ_0^2 = 1`,
for user `k = 1` the true `ε_1^{op}` vanishes (`b_{1,1} = 0`), whereas `i = 0` yields `1/2 ≠ 0`. -/
theorem erratum_eq36_numerator_index_disproof :
    let G : Matrix (Fin 1) (Fin 1) ℂ := 1
    let h_r : Fin 2 → Fin 1 → ℂ := fun _ _ ↦ 1
    let w : Fin 2 → Fin 1 → ℂ := fun i _ ↦ if i = 0 then 1 else 0
    let φ : Fin 1 → ℂ := fun _ ↦ 1
    let α : Fin 2 → ℝ := fun _ ↦ 0
    optEpsilon G h_r 1 α w φ 1 ≠
      ((Real.sqrt (1 + α 1) : ℂ) * (star φ ⬝ᵥ cascadedVec G h_r w 0 1)) /
        ((∑ i : Fin 2, ‖star φ ⬝ᵥ cascadedVec G h_r w i 1‖ ^ 2 + (1 : ℝ) : ℝ) : ℂ) := by
  intro G h_r w φ α
  simp [optEpsilon, cascadedVec, G, h_r, w, φ, α, dotProduct]
  norm_num

/-- Counterexample to omitting `-C` in Appendix A Eq. (64): for `G = 0`, `ε_0 = 1`, `σ_0^2 = 1`,
`f_{3a}(φ, ε) = -1 ≠ 0`. -/
theorem erratum_eq64_missing_const_disproof :
    let G : Matrix (Fin 1) (Fin 1) ℂ := 0
    let h_r : Fin 1 → Fin 1 → ℂ := 0
    let w : Fin 1 → Fin 1 → ℂ := 0
    let α : Fin 1 → ℝ := 0
    let ε : Fin 1 → ℂ := fun _ ↦ 1
    let φ : Fin 1 → ℂ := fun _ ↦ 1
    quadReflectingObj G h_r 1 α w (Function.update φ 0 1) ε ≠
      -‖(1 : ℂ)‖ ^ 2 * reflectingB1 G h_r w ε 0 +
        2 * (star (1 : ℂ) * reflectingB2 G h_r α w ε φ 0).re +
        (reflectingB3 G h_r 1 α w ε φ 0 + reflectingConstTerm 1 ε) := by
  intro G h_r w α ε φ
  rw [quadReflectingObj_coord_decomp]
  simp [reflectingConstTerm, ε]

end Proposition3

end Papers.arxiv_2101_02904
