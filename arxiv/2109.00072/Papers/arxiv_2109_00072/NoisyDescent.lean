module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Peng, Gianpiero Canessa, David Ek,
   Anders Forsgren, "Quasi-Newton methods for minimizing a quadratic function subject to
   uncertainty", arXiv:2109.00072, https://arxiv.org/abs/2109.00072, DOI:
   https://doi.org/10.1007/s10589-025-00661-4. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.UniformOn

/-!
# Noisy Quasi-Newton Search Directions and Chance-Constrained Descent

This module formalizes Section 3 (main body) of Shen Peng, Gianpiero Canessa, David Ek, and Anders
Forsgren, *"Quasi-Newton methods for minimizing a quadratic function subject to uncertainty"*
(`arXiv:2109.00072`, `sqn.tex`, lines 429--615), under standard
Lean axioms.

## Main declarations

- **Descent directions & quasi-Newton noise threshold**:
  - `IsDescentDir`, `isDescentDir_def`, `isDescentDir_iff`
  - `quasiNewtonNoiseBound`, `quasiNewtonNoiseBound_def`
  - `toEuclideanLin_eq_neg_iff`, `quasiNewtonNoiseBound_nonneg`,
    `quasiNewtonNoiseBound_pos`,
    `ne_zero_of_norm_lt_quasiNewtonNoiseBound`,
    `inv_toEuclideanLin_ne_zero_of_norm_lt_quasiNewtonNoiseBound`,
    `norm_inv_toEuclideanLin_pos_of_norm_lt_quasiNewtonNoiseBound`
  - `isDescentDir_of_norm_noise_lt`, `isDescentDir_of_noisy_grad`
  - `quasiNewtonNoiseBound_le_norm`,
    `not_norm_lt_quasiNewtonNoiseBound_of_norm_le`,
    `exists_nonDescent_noisy_witness`
- **Deterministic and chance-constrained search-direction feasibility**:
  - `IsDetQNFeasible`, `isDetQNFeasible_def`,
    `isDetQNFeasible_iff`
  - `IsChanceQNFeasible`, `isChanceQNFeasible_def`,
    `isChanceQNFeasible_iff`, `IsChanceQNFeasible.mono_beta`,
    `IsChanceQNFeasible.mono_level`,
    `IsChanceQNFeasible.posDef_of_const_of_lt_one`,
    `IsChanceQNFeasible.isUnit_of_const_of_lt_one`
- **Fréchet inequality & probabilistic descent**:
  - `frechet_measureReal_inter_ge`
  - `measurable_quasiNewtonNoiseBound`,
    `measurableSet_norm_lt_quasiNewtonNoiseBound`
  - `prob_isDescentDir_ge_of_isChanceQNFeasible`,
    `prob_isDescentDir_ge_of_isChanceQNFeasible_const`
- **Positive-probability descent near stationarity**:
  - `exists_delta_norm_lt_quasiNewtonNoiseBound`
  - `exists_alpha_prob_norm_lt_quasiNewtonNoiseBound`
  - `exists_alpha_prob_isDescentDir_pos`
- **Concrete `Fin 2` non-vacuity witness**:
  - `exists_finTwo_noisyDescent_witness`

## Source correspondence

- `\label{Th_noise}` (Proposition 3.1): `isDescentDir_of_norm_noise_lt`,
  `isDescentDir_of_noisy_grad`.
- `\label{Remark_m1}` (Remark 3.1): `quasiNewtonNoiseBound_le_norm`,
  `not_norm_lt_quasiNewtonNoiseBound_of_norm_le`,
  `exists_nonDescent_noisy_witness`.
- `\label{form:m0}` (3.1): `IsDetQNFeasible`.
- `\label{form:m0_CC}` (3.2): `IsChanceQNFeasible`.
- `\label{Th_noiseCC}` (Proposition 3.2): `frechet_measureReal_inter_ge`,
  `prob_isDescentDir_ge_of_isChanceQNFeasible`,
  `prob_isDescentDir_ge_of_isChanceQNFeasible_const`.
- `\label{Remark_m2}` (Remark 3.2): `exists_delta_norm_lt_quasiNewtonNoiseBound`,
  `exists_alpha_prob_norm_lt_quasiNewtonNoiseBound`,
  `exists_alpha_prob_isDescentDir_pos`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix
open MeasureTheory

namespace Papers.arxiv_2109_00072

/-! ### Descent directions and the quasi-Newton noise threshold -/

section DescentDir

variable {ι : Type*} [Fintype ι]

/-- A search direction `p` is a descent direction for the true gradient `g_bar` when
`⟪g_bar, p⟫_ℝ < 0`. -/
def IsDescentDir (g_bar p : EuclideanSpace ℝ ι) : Prop :=
  ⟪g_bar, p⟫_ℝ < 0

/-- Definitional unfolding of `IsDescentDir`. -/
theorem isDescentDir_def (g_bar p : EuclideanSpace ℝ ι) :
    IsDescentDir g_bar p = (⟪g_bar, p⟫_ℝ < 0) :=
  rfl

@[simp, grind =]
theorem isDescentDir_iff {g_bar p : EuclideanSpace ℝ ι} :
    IsDescentDir g_bar p ↔ ⟪g_bar, p⟫_ℝ < 0 :=
  Iff.rfl

end DescentDir

section Deterministic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quasi-Newton noise threshold `⟪g, B⁻¹ g⟫_ℝ / ‖B⁻¹ g‖` for a matrix `B` and vector `g`. -/
noncomputable def quasiNewtonNoiseBound (B : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) : ℝ :=
  ⟪g, B⁻¹.toEuclideanLin g⟫_ℝ / ‖B⁻¹.toEuclideanLin g‖

/-- Definitional unfolding of `quasiNewtonNoiseBound`. -/
theorem quasiNewtonNoiseBound_def (B : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    quasiNewtonNoiseBound B g = ⟪g, B⁻¹.toEuclideanLin g⟫_ℝ / ‖B⁻¹.toEuclideanLin g‖ :=
  rfl

private lemma inner_toEuclideanLin_eq_dotProduct (A : Matrix ι ι ℝ)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = star u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]

private lemma inner_posDef_pos {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) :
    0 < ⟪g, A.toEuclideanLin g⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  have hof : g.ofLp ≠ 0 := fun h ↦ hg ((WithLp.ofLp_injective 2) h)
  exact hA.dotProduct_mulVec_pos hof

private lemma inner_posDef_nonneg {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (g : EuclideanSpace ℝ ι) :
    0 ≤ ⟪g, A.toEuclideanLin g⟫_ℝ := by
  by_cases hg : g = 0
  · simp [hg]
  · exact (inner_posDef_pos hA hg).le

/-- Solving the quasi-Newton linear system `B p = -g` for a positive definite matrix `B`
is equivalent to `p = -B⁻¹ g`. -/
theorem toEuclideanLin_eq_neg_iff {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (g p : EuclideanSpace ℝ ι) :
    B.toEuclideanLin p = -g ↔ p = -B⁻¹.toEuclideanLin g := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  constructor
  · intro hp
    have hcomp : B⁻¹.toEuclideanLin (B.toEuclideanLin p) = B⁻¹.toEuclideanLin (-g) :=
      congrArg B⁻¹.toEuclideanLin hp
    have hleft : B⁻¹.toEuclideanLin (B.toEuclideanLin p) = p := by
      have hmul : (B⁻¹ * B).toEuclideanLin p = p := by
        rw [Matrix.nonsing_inv_mul B hdet, Matrix.toEuclideanLin, Matrix.toLpLin_one]
        rfl
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hmul
    rw [hleft, map_neg] at hcomp
    exact hcomp
  · rintro rfl
    rw [map_neg]
    have hmul : (B * B⁻¹).toEuclideanLin g = g := by
      rw [Matrix.mul_nonsing_inv B hdet, Matrix.toEuclideanLin, Matrix.toLpLin_one]
      rfl
    have hcomp : B.toEuclideanLin (B⁻¹.toEuclideanLin g) = g := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hmul
    rw [hcomp]

/-- For positive definite `B`, the quasi-Newton noise threshold is nonnegative. -/
theorem quasiNewtonNoiseBound_nonneg {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (g : EuclideanSpace ℝ ι) :
    0 ≤ quasiNewtonNoiseBound B g := by
  rw [quasiNewtonNoiseBound_def]
  exact div_nonneg (inner_posDef_nonneg hB.inv g) (norm_nonneg _)

/-- For positive definite `B` and nonzero `g`, the quasi-Newton noise threshold is strictly
positive. -/
theorem quasiNewtonNoiseBound_pos {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) :
    0 < quasiNewtonNoiseBound B g := by
  rw [quasiNewtonNoiseBound_def]
  have hnum : 0 < ⟪g, B⁻¹.toEuclideanLin g⟫_ℝ := inner_posDef_pos hB.inv hg
  have hBg : B⁻¹.toEuclideanLin g ≠ 0 := by
    intro h0
    rw [h0, inner_zero_right] at hnum
    exact lt_irrefl 0 hnum
  exact div_pos hnum (norm_pos_iff.mpr hBg)

/-- Totalized-division guard: if `‖ε‖ < quasiNewtonNoiseBound B g`, then `g ≠ 0`. -/
theorem ne_zero_of_norm_lt_quasiNewtonNoiseBound {B : Matrix ι ι ℝ}
    {g ε : EuclideanSpace ℝ ι} (hnoise : ‖ε‖ < quasiNewtonNoiseBound B g) :
    g ≠ 0 := by
  intro hg
  have hpos : 0 < quasiNewtonNoiseBound B g := lt_of_le_of_lt (norm_nonneg ε) hnoise
  rw [quasiNewtonNoiseBound_def, hg, map_zero, inner_zero_right, zero_div] at hpos
  exact lt_irrefl 0 hpos

/-- Totalized-division guard: if `B` is positive definite and `‖ε‖ < quasiNewtonNoiseBound B g`,
then `B⁻¹ g ≠ 0`. -/
theorem inv_toEuclideanLin_ne_zero_of_norm_lt_quasiNewtonNoiseBound {B : Matrix ι ι ℝ}
    (hB : B.PosDef) {g ε : EuclideanSpace ℝ ι}
    (hnoise : ‖ε‖ < quasiNewtonNoiseBound B g) :
    B⁻¹.toEuclideanLin g ≠ 0 := by
  have hg := ne_zero_of_norm_lt_quasiNewtonNoiseBound hnoise
  intro h0
  have hnum := inner_posDef_pos hB.inv hg
  rw [h0, inner_zero_right] at hnum
  exact lt_irrefl 0 hnum

/-- Totalized-division guard: if `B` is positive definite and `‖ε‖ < quasiNewtonNoiseBound B g`,
then the denominator `‖B⁻¹ g‖` is strictly positive. -/
theorem norm_inv_toEuclideanLin_pos_of_norm_lt_quasiNewtonNoiseBound {B : Matrix ι ι ℝ}
    (hB : B.PosDef) {g ε : EuclideanSpace ℝ ι}
    (hnoise : ‖ε‖ < quasiNewtonNoiseBound B g) :
    0 < ‖B⁻¹.toEuclideanLin g‖ :=
  norm_pos_iff.mpr (inv_toEuclideanLin_ne_zero_of_norm_lt_quasiNewtonNoiseBound hB hnoise)

/-- If `B` is positive definite, `‖ε‖ < quasiNewtonNoiseBound B (g_bar + ε)`, and
`B p = -(g_bar + ε)`, then `p` is a descent direction for the true gradient `g_bar`. -/
theorem isDescentDir_of_norm_noise_lt {B : Matrix ι ι ℝ} {g_bar ε p : EuclideanSpace ℝ ι}
    (hB : B.PosDef) (hnoise : ‖ε‖ < quasiNewtonNoiseBound B (g_bar + ε))
    (hp : B.toEuclideanLin p = -(g_bar + ε)) :
    IsDescentDir g_bar p := by
  rw [isDescentDir_iff]
  have hp_eq : p = -B⁻¹.toEuclideanLin (g_bar + ε) :=
    (toEuclideanLin_eq_neg_iff hB (g_bar + ε) p).mp hp
  have hden : 0 < ‖B⁻¹.toEuclideanLin (g_bar + ε)‖ :=
    norm_inv_toEuclideanLin_pos_of_norm_lt_quasiNewtonNoiseBound hB hnoise
  have hmul : ‖ε‖ * ‖B⁻¹.toEuclideanLin (g_bar + ε)‖ <
      ⟪g_bar + ε, B⁻¹.toEuclideanLin (g_bar + ε)⟫_ℝ := by
    rw [quasiNewtonNoiseBound_def] at hnoise
    exact (lt_div_iff₀ hden).mp hnoise
  have hcs : ⟪ε, B⁻¹.toEuclideanLin (g_bar + ε)⟫_ℝ ≤
      ‖ε‖ * ‖B⁻¹.toEuclideanLin (g_bar + ε)‖ :=
    real_inner_le_norm ε (B⁻¹.toEuclideanLin (g_bar + ε))
  have hsplit : ⟪g_bar, p⟫_ℝ =
      -⟪g_bar + ε, B⁻¹.toEuclideanLin (g_bar + ε)⟫_ℝ +
        ⟪ε, B⁻¹.toEuclideanLin (g_bar + ε)⟫_ℝ := by
    have hsub_add : ⟪g_bar + ε, B⁻¹.toEuclideanLin (g_bar + ε)⟫_ℝ =
        ⟪g_bar, B⁻¹.toEuclideanLin (g_bar + ε)⟫_ℝ +
          ⟪ε, B⁻¹.toEuclideanLin (g_bar + ε)⟫_ℝ := inner_add_left _ _ _
    rw [hp_eq, inner_neg_right]
    linarith
  linarith

/-- Formulation of the noisy descent condition with an explicit noisy gradient variable
`g = g_bar + ε`. -/
theorem isDescentDir_of_noisy_grad {B : Matrix ι ι ℝ} {g g_bar ε p : EuclideanSpace ℝ ι}
    (hg : g = g_bar + ε) (hB : B.PosDef) (hnoise : ‖ε‖ < quasiNewtonNoiseBound B g)
    (hp : B.toEuclideanLin p = -g) :
    IsDescentDir g_bar p := by
  subst hg
  exact isDescentDir_of_norm_noise_lt hB hnoise hp

/-- By Cauchy--Schwarz, the quasi-Newton noise threshold is unconditionally bounded above by
`‖g‖`. -/
theorem quasiNewtonNoiseBound_le_norm (B : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    quasiNewtonNoiseBound B g ≤ ‖g‖ := by
  rw [quasiNewtonNoiseBound_def]
  by_cases h0 : ‖B⁻¹.toEuclideanLin g‖ = 0
  · rw [h0, div_zero]
    exact norm_nonneg g
  · have hpos : 0 < ‖B⁻¹.toEuclideanLin g‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [div_le_iff₀ hpos]
    exact real_inner_le_norm g (B⁻¹.toEuclideanLin g)

/-- Whenever `‖g‖ ≤ ‖ε‖`, the noise threshold condition `‖ε‖ < quasiNewtonNoiseBound B g` cannot
hold. -/
theorem not_norm_lt_quasiNewtonNoiseBound_of_norm_le (B : Matrix ι ι ℝ)
    {g ε : EuclideanSpace ℝ ι} (hge : ‖g‖ ≤ ‖ε‖) :
    ¬ (‖ε‖ < quasiNewtonNoiseBound B g) :=
  not_lt.mpr (le_trans (quasiNewtonNoiseBound_le_norm B g) hge)

/-- Tolerance-level failure witness: on any nonempty finite-dimensional Euclidean space and for
every stopping tolerance `τ > 0`, there exist a positive definite matrix `B`, a nonzero true
gradient `g_bar`, noise `ε`, and search direction `p` with `B p = -(g_bar + ε)` such that
`τ < ‖g_bar + ε‖ ≤ ‖ε‖`, the noise threshold condition fails, and `p` is strictly an ascent
direction (`0 < ⟪g_bar, p⟫_ℝ`, hence `¬ IsDescentDir g_bar p`). -/
theorem exists_nonDescent_noisy_witness [Nonempty ι] {τ : ℝ} (hτ : 0 < τ) :
    ∃ (B : Matrix ι ι ℝ) (g_bar ε p : EuclideanSpace ℝ ι),
      B.PosDef ∧
      g_bar ≠ 0 ∧
      τ < ‖g_bar + ε‖ ∧
      ‖g_bar + ε‖ ≤ ‖ε‖ ∧
      B.toEuclideanLin p = -(g_bar + ε) ∧
      ¬ (‖ε‖ < quasiNewtonNoiseBound B (g_bar + ε)) ∧
      ¬ IsDescentDir g_bar p ∧
      0 < ⟪g_bar, p⟫_ℝ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by
    simp [e, EuclideanSpace.single, PiLp.norm_single]
  have he_ne : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at he_norm
    norm_num at he_norm
  let B : Matrix ι ι ℝ := 1
  let g_bar : EuclideanSpace ℝ ι := τ • e
  let ε : EuclideanSpace ℝ ι := (-3 * τ) • e
  let p : EuclideanSpace ℝ ι := -((g_bar + ε))
  have hB : B.PosDef := Matrix.PosDef.one
  have hg_add : g_bar + ε = (-2 * τ) • e := by
    simp only [g_bar, ε, ← add_smul]
    congr 1
    ring
  have hnorm_add : ‖g_bar + ε‖ = 2 * τ := by
    rw [hg_add, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have hnorm_eps : ‖ε‖ = 3 * τ := by
    rw [show ε = (-3 * τ) • e from rfl, norm_smul, he_norm, mul_one, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    ring
  have hinner : ⟪g_bar, p⟫_ℝ = 2 * τ ^ 2 := by
    have hp_smul : p = (2 * τ) • e := by
      simp only [p, hg_add, ← neg_smul]
      congr 1
      ring
    rw [show g_bar = τ • e from rfl, hp_smul, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, he_norm]
    simp only [conj_trivial, one_pow, mul_one]
    ring
  refine ⟨B, g_bar, ε, p, hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact smul_ne_zero hτ.ne' he_ne
  · linarith
  · linarith
  · simp [B, p, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  · exact not_norm_lt_quasiNewtonNoiseBound_of_norm_le B (by linarith)
  · rw [isDescentDir_iff, not_lt]
    have : 0 < 2 * τ ^ 2 := by positivity
    linarith
  · rw [hinner]
    positivity

/-! ### Deterministic and chance-constrained search-direction models -/

/-- Feasibility of a search direction and matrix `(p_k, B_k)` for the deterministic quasi-Newton
search-direction model: `B_k p_k = -g_k` and `B_k ≻ 0`. -/
def IsDetQNFeasible (g_k p_k : EuclideanSpace ℝ ι) (B_k : Matrix ι ι ℝ) : Prop :=
  B_k.toEuclideanLin p_k = -g_k ∧ B_k.PosDef

/-- Definitional unfolding of `IsDetQNFeasible`. -/
theorem isDetQNFeasible_def (g_k p_k : EuclideanSpace ℝ ι) (B_k : Matrix ι ι ℝ) :
    IsDetQNFeasible g_k p_k B_k = (B_k.toEuclideanLin p_k = -g_k ∧ B_k.PosDef) :=
  rfl

@[simp, grind =]
theorem isDetQNFeasible_iff {g_k p_k : EuclideanSpace ℝ ι} {B_k : Matrix ι ι ℝ} :
    IsDetQNFeasible g_k p_k B_k ↔ B_k.toEuclideanLin p_k = -g_k ∧ B_k.PosDef :=
  Iff.rfl

end Deterministic

section ChanceConstrained

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Feasibility for the chance-constrained quasi-Newton search-direction model at risk level `β`
and quality bound `t`:
`μ.real {ω | r_k (p_k ω) ≤ t ∧ (B_k ω) (p_k ω) = -(g_tilde ω) ∧ (B_k ω).PosDef} ≥ 1 - β`. -/
def IsChanceQNFeasible (μ : Measure Ω) (r_k : EuclideanSpace ℝ ι → ℝ)
    (g_tilde : Ω → EuclideanSpace ℝ ι) (β t : ℝ)
    (p_k : Ω → EuclideanSpace ℝ ι) (B_k : Ω → Matrix ι ι ℝ) : Prop :=
  1 - β ≤ μ.real {ω | r_k (p_k ω) ≤ t ∧
    (B_k ω).toEuclideanLin (p_k ω) = -(g_tilde ω) ∧ (B_k ω).PosDef}

/-- Definitional unfolding of `IsChanceQNFeasible`. -/
theorem isChanceQNFeasible_def (μ : Measure Ω) (r_k : EuclideanSpace ℝ ι → ℝ)
    (g_tilde : Ω → EuclideanSpace ℝ ι) (β t : ℝ)
    (p_k : Ω → EuclideanSpace ℝ ι) (B_k : Ω → Matrix ι ι ℝ) :
    IsChanceQNFeasible μ r_k g_tilde β t p_k B_k =
      (1 - β ≤ μ.real {ω | r_k (p_k ω) ≤ t ∧
        (B_k ω).toEuclideanLin (p_k ω) = -(g_tilde ω) ∧ (B_k ω).PosDef}) :=
  rfl

@[simp, grind =]
theorem isChanceQNFeasible_iff {μ : Measure Ω} {r_k : EuclideanSpace ℝ ι → ℝ}
    {g_tilde : Ω → EuclideanSpace ℝ ι} {β t : ℝ}
    {p_k : Ω → EuclideanSpace ℝ ι} {B_k : Ω → Matrix ι ι ℝ} :
    IsChanceQNFeasible μ r_k g_tilde β t p_k B_k ↔
      1 - β ≤ μ.real {ω | r_k (p_k ω) ≤ t ∧
        (B_k ω).toEuclideanLin (p_k ω) = -(g_tilde ω) ∧ (B_k ω).PosDef} :=
  Iff.rfl

/-- Increasing the risk tolerance `β` preserves chance-constrained feasibility. -/
theorem IsChanceQNFeasible.mono_beta {μ : Measure Ω} {r_k : EuclideanSpace ℝ ι → ℝ}
    {g_tilde : Ω → EuclideanSpace ℝ ι} {β₁ β₂ t : ℝ}
    {p_k : Ω → EuclideanSpace ℝ ι} {B_k : Ω → Matrix ι ι ℝ}
    (h : IsChanceQNFeasible μ r_k g_tilde β₁ t p_k B_k) (hβ : β₁ ≤ β₂) :
    IsChanceQNFeasible μ r_k g_tilde β₂ t p_k B_k := by
  rw [isChanceQNFeasible_iff] at h ⊢
  linarith

/-- Relaxing the quality threshold `t` preserves chance-constrained feasibility on finite
measure spaces. -/
theorem IsChanceQNFeasible.mono_level {μ : Measure Ω} [IsFiniteMeasure μ]
    {r_k : EuclideanSpace ℝ ι → ℝ} {g_tilde : Ω → EuclideanSpace ℝ ι} {β t₁ t₂ : ℝ}
    {p_k : Ω → EuclideanSpace ℝ ι} {B_k : Ω → Matrix ι ι ℝ}
    (h : IsChanceQNFeasible μ r_k g_tilde β t₁ p_k B_k) (ht : t₁ ≤ t₂) :
    IsChanceQNFeasible μ r_k g_tilde β t₂ p_k B_k := by
  rw [isChanceQNFeasible_iff] at h ⊢
  refine le_trans h (measureReal_mono ?_)
  intro ω hω
  exact ⟨le_trans hω.1 ht, hω.2.1, hω.2.2⟩

/-- For a deterministic (constant) matrix `B_k` and risk level `β < 1`, chance-constrained
feasibility automatically implies `B_k.PosDef`. -/
theorem IsChanceQNFeasible.posDef_of_const_of_lt_one {μ : Measure Ω}
    {r_k : EuclideanSpace ℝ ι → ℝ} {g_tilde : Ω → EuclideanSpace ℝ ι} {β t : ℝ}
    {p_k : Ω → EuclideanSpace ℝ ι} {B_k : Matrix ι ι ℝ}
    (h : IsChanceQNFeasible μ r_k g_tilde β t p_k (fun _ ↦ B_k)) (hβ : β < 1) :
    B_k.PosDef := by
  rw [isChanceQNFeasible_iff] at h
  have hpos : 0 < μ.real {ω | r_k (p_k ω) ≤ t ∧
      B_k.toEuclideanLin (p_k ω) = -(g_tilde ω) ∧ B_k.PosDef} := by
    linarith
  obtain ⟨ω, hω⟩ := nonempty_of_measureReal_ne_zero hpos.ne'
  exact hω.2.2

/-- For a deterministic (constant) matrix `B_k` and risk level `β < 1`, chance-constrained
feasibility automatically implies `IsUnit B_k`. -/
theorem IsChanceQNFeasible.isUnit_of_const_of_lt_one {μ : Measure Ω}
    {r_k : EuclideanSpace ℝ ι → ℝ} {g_tilde : Ω → EuclideanSpace ℝ ι} {β t : ℝ}
    {p_k : Ω → EuclideanSpace ℝ ι} {B_k : Matrix ι ι ℝ}
    (h : IsChanceQNFeasible μ r_k g_tilde β t p_k (fun _ ↦ B_k)) (hβ : β < 1) :
    IsUnit B_k :=
  (h.posDef_of_const_of_lt_one hβ).isUnit

/-! ### Fréchet inequality, measurability, and probabilistic descent -/

/-- **Fréchet lower bound** on a probability space: for arbitrary `A` and measurable `B`,
`max (μ.real A + μ.real B - 1) 0 ≤ μ.real (A ∩ B)`. -/
theorem frechet_measureReal_inter_ge (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B : Set Ω) (hB : MeasurableSet B) :
    max (μ.real A + μ.real B - 1) 0 ≤ μ.real (A ∩ B) := by
  refine max_le ?_ measureReal_nonneg
  have hadd : μ.real (A ∪ B) + μ.real (A ∩ B) = μ.real A + μ.real B :=
    measureReal_union_add_inter hB
  have hunion : μ.real (A ∪ B) ≤ 1 := by
    calc μ.real (A ∪ B) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  linarith

private lemma measurable_matrix_inv {B : Ω → Matrix ι ι ℝ} (hB : Measurable B) :
    Measurable (fun ω ↦ (B ω)⁻¹) := by
  have hdet : Measurable (fun ω ↦ (B ω).det) :=
    continuous_id.matrix_det.measurable.comp hB
  have hadj : Measurable (fun ω ↦ (B ω).adjugate) :=
    continuous_id.matrix_adjugate.measurable.comp hB
  have hinv_det : Measurable (fun ω ↦ (B ω).det⁻¹) := hdet.inv
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  have hfun : (fun ω ↦ (B ω)⁻¹ i j) = (fun ω ↦ (B ω).det⁻¹ * (B ω).adjugate i j) := by
    funext ω
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hfun]
  exact hinv_det.mul (hadj.eval_matrix)

private lemma measurable_toEuclideanLin_apply {A : Ω → Matrix ι ι ℝ}
    {v : Ω → EuclideanSpace ℝ ι} (hA : Measurable A) (hv : Measurable v) :
    Measurable (fun ω ↦ (A ω).toEuclideanLin (v ω)) := by
  have hof : Measurable (fun ω ↦ (v ω).ofLp) := (WithLp.measurable_ofLp 2 _).comp hv
  have hmul : Measurable (fun ω ↦ A ω *ᵥ (v ω).ofLp) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact (hA.eval_matrix).mul ((measurable_pi_apply j).comp hof)
  exact (WithLp.measurable_toLp 2 _).comp hmul

/-- The quasi-Newton noise threshold `ω ↦ quasiNewtonNoiseBound (B ω) (g ω)` is Borel measurable
whenever `B` and `g` are measurable. -/
theorem measurable_quasiNewtonNoiseBound {B : Ω → Matrix ι ι ℝ} {g : Ω → EuclideanSpace ℝ ι}
    (hB : Measurable B) (hg : Measurable g) :
    Measurable (fun ω ↦ quasiNewtonNoiseBound (B ω) (g ω)) := by
  have hBinv : Measurable (fun ω ↦ (B ω)⁻¹) := measurable_matrix_inv hB
  have hBg : Measurable (fun ω ↦ (B ω)⁻¹.toEuclideanLin (g ω)) :=
    measurable_toEuclideanLin_apply hBinv hg
  have hnum : Measurable (fun ω ↦ ⟪g ω, (B ω)⁻¹.toEuclideanLin (g ω)⟫_ℝ) :=
    (continuous_inner.measurable).comp (hg.prodMk hBg)
  have hden : Measurable (fun ω ↦ ‖(B ω)⁻¹.toEuclideanLin (g ω)‖) :=
    continuous_norm.measurable.comp hBg
  exact Measurable.div hnum hden

/-- Measurability of the noise-threshold event
`{ω | ‖ε_tilde ω‖ < quasiNewtonNoiseBound (B_k ω) (g_bar + ε_tilde ω)}`. -/
theorem measurableSet_norm_lt_quasiNewtonNoiseBound {g_bar : EuclideanSpace ℝ ι}
    {ε_tilde : Ω → EuclideanSpace ℝ ι} {B_k : Ω → Matrix ι ι ℝ}
    (hε : Measurable ε_tilde) (hB : Measurable B_k) :
    MeasurableSet {ω | ‖ε_tilde ω‖ < quasiNewtonNoiseBound (B_k ω) (g_bar + ε_tilde ω)} := by
  have hnorm : Measurable (fun ω ↦ ‖ε_tilde ω‖) := continuous_norm.measurable.comp hε
  have hg : Measurable (fun ω ↦ g_bar + ε_tilde ω) := measurable_const.add hε
  have hbound : Measurable (fun ω ↦ quasiNewtonNoiseBound (B_k ω) (g_bar + ε_tilde ω)) :=
    measurable_quasiNewtonNoiseBound hB hg
  exact measurableSet_lt hnorm hbound

/-- Probabilistic descent guarantee for the chance-constrained search-direction model with a
measurable random matrix `B_k`: if the chance constraint holds with risk `β` and the noise
threshold holds with probability at least `1 - α`, then `p_k` is a descent direction for `g_bar`
with probability at least `max (1 - α - β) 0`. -/
theorem prob_isDescentDir_ge_of_isChanceQNFeasible {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r_k : EuclideanSpace ℝ ι → ℝ} {g_bar : EuclideanSpace ℝ ι}
    {ε_tilde p_k : Ω → EuclideanSpace ℝ ι} {B_k : Ω → Matrix ι ι ℝ} {α β t : ℝ}
    (hε : Measurable ε_tilde) (hB : Measurable B_k)
    (hcc : IsChanceQNFeasible μ r_k (fun ω ↦ g_bar + ε_tilde ω) β t p_k B_k)
    (hnoise : 1 - α ≤
      μ.real {ω | ‖ε_tilde ω‖ < quasiNewtonNoiseBound (B_k ω) (g_bar + ε_tilde ω)}) :
    max (1 - α - β) 0 ≤ μ.real {ω | IsDescentDir g_bar (p_k ω)} := by
  let A : Set Ω :=
    {ω | r_k (p_k ω) ≤ t ∧ (B_k ω).toEuclideanLin (p_k ω) = -(g_bar + ε_tilde ω) ∧ (B_k ω).PosDef}
  let E : Set Ω := {ω | ‖ε_tilde ω‖ < quasiNewtonNoiseBound (B_k ω) (g_bar + ε_tilde ω)}
  have hE : MeasurableSet E := measurableSet_norm_lt_quasiNewtonNoiseBound hε hB
  have hsub : A ∩ E ⊆ {ω | IsDescentDir g_bar (p_k ω)} := by
    intro ω ⟨hAω, hEω⟩
    exact isDescentDir_of_norm_noise_lt hAω.2.2 hEω hAω.2.1
  have hfrechet : max (μ.real A + μ.real E - 1) 0 ≤ μ.real (A ∩ E) :=
    frechet_measureReal_inter_ge μ A E hE
  have hmono : μ.real (A ∩ E) ≤ μ.real {ω | IsDescentDir g_bar (p_k ω)} :=
    measureReal_mono hsub
  rw [isChanceQNFeasible_iff] at hcc
  have hlin : max (1 - α - β) 0 ≤ max (μ.real A + μ.real E - 1) 0 := by
    exact max_le_max_right 0 (by linarith)
  exact le_trans hlin (le_trans hfrechet hmono)

/-- Probabilistic descent guarantee for the chance-constrained search-direction model with a
deterministic (constant) matrix `B_k`. -/
theorem prob_isDescentDir_ge_of_isChanceQNFeasible_const {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r_k : EuclideanSpace ℝ ι → ℝ} {g_bar : EuclideanSpace ℝ ι}
    {ε_tilde p_k : Ω → EuclideanSpace ℝ ι} {B_k : Matrix ι ι ℝ} {α β t : ℝ}
    (hε : Measurable ε_tilde)
    (hcc : IsChanceQNFeasible μ r_k (fun ω ↦ g_bar + ε_tilde ω) β t p_k (fun _ ↦ B_k))
    (hnoise : 1 - α ≤
      μ.real {ω | ‖ε_tilde ω‖ < quasiNewtonNoiseBound B_k (g_bar + ε_tilde ω)}) :
    max (1 - α - β) 0 ≤ μ.real {ω | IsDescentDir g_bar (p_k ω)} :=
  prob_isDescentDir_ge_of_isChanceQNFeasible hε measurable_const hcc hnoise

/-! ### Positive-probability descent arbitrarily close to stationarity -/

/-- Continuity of the quasi-Newton noise margin near zero noise: for positive definite `B` and
nonzero true gradient `g_bar`, there exists `δ > 0` such that every perturbation `ε` with
`‖ε‖ < δ` satisfies `‖ε‖ < quasiNewtonNoiseBound B (g_bar + ε)`. -/
theorem exists_delta_norm_lt_quasiNewtonNoiseBound {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {g_bar : EuclideanSpace ℝ ι} (hg : g_bar ≠ 0) :
    ∃ δ > 0, ∀ ε : EuclideanSpace ℝ ι,
      ‖ε‖ < δ → ‖ε‖ < quasiNewtonNoiseBound B (g_bar + ε) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := B⁻¹.toEuclideanLin.toContinuousLinearMap
  have hL_apply : ∀ v, L v = B⁻¹.toEuclideanLin v := fun _ ↦ rfl
  let f : EuclideanSpace ℝ ι → ℝ := fun ε ↦ quasiNewtonNoiseBound B (g_bar + ε) - ‖ε‖
  have hBg0 : B⁻¹.toEuclideanLin g_bar ≠ 0 := by
    intro h0
    have hpos := inner_posDef_pos hB.inv hg
    rw [h0, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  have hnorm_ne : ‖L (g_bar + 0)‖ ≠ 0 := by
    simpa [hL_apply] using norm_ne_zero_iff.mpr hBg0
  have hcont_add : Continuous (fun ε : EuclideanSpace ℝ ι ↦ g_bar + ε) :=
    continuous_const.add continuous_id
  have hcont_L : Continuous (fun ε : EuclideanSpace ℝ ι ↦ L (g_bar + ε)) :=
    L.continuous.comp hcont_add
  have hcont_num : Continuous (fun ε : EuclideanSpace ℝ ι ↦ ⟪g_bar + ε, L (g_bar + ε)⟫_ℝ) :=
    hcont_add.inner hcont_L
  have hcont_den : Continuous (fun ε : EuclideanSpace ℝ ι ↦ ‖L (g_bar + ε)‖) :=
    hcont_L.norm
  have hcont_at : ContinuousAt f 0 := by
    have hdiv : ContinuousAt
        (fun ε : EuclideanSpace ℝ ι ↦ ⟪g_bar + ε, L (g_bar + ε)⟫_ℝ / ‖L (g_bar + ε)‖) 0 :=
      hcont_num.continuousAt.div hcont_den.continuousAt hnorm_ne
    exact ContinuousAt.sub hdiv continuous_norm.continuousAt
  have hf0 : 0 < f 0 := by
    simpa only [f, add_zero, norm_zero, sub_zero] using quasiNewtonNoiseBound_pos hB hg
  have hopen : ∀ᶠ ε in nhds (0 : EuclideanSpace ℝ ι), 0 < f ε :=
    hcont_at.eventually (Ioi_mem_nhds hf0)
  rw [Metric.eventually_nhds_iff] at hopen
  obtain ⟨δ, hδ, hball⟩ := hopen
  refine ⟨δ, hδ, fun ε hε ↦ ?_⟩
  have hdist : dist ε 0 < δ := by simpa [dist_zero_right] using hε
  have hfε : 0 < f ε := hball hdist
  dsimp only [f] at hfε
  linarith

/-- Whenever `B` is positive definite, `g_bar ≠ 0`, and the random noise `ε_tilde` assigns
positive probability to every open ball around `0`, there exists `α_bar ∈ (0, 1)` such that the
noise threshold condition holds with probability at least `1 - α_bar`. -/
theorem exists_alpha_prob_norm_lt_quasiNewtonNoiseBound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {g_bar : EuclideanSpace ℝ ι} (hg : g_bar ≠ 0)
    {ε_tilde : Ω → EuclideanSpace ℝ ι}
    (hsmall : ∀ r > 0, 0 < μ {ω | ‖ε_tilde ω‖ < r}) :
    ∃ α_bar : ℝ, 0 < α_bar ∧ α_bar < 1 ∧
      1 - α_bar ≤ μ.real {ω | ‖ε_tilde ω‖ < quasiNewtonNoiseBound B (g_bar + ε_tilde ω)} := by
  obtain ⟨δ, hδ, hball⟩ := exists_delta_norm_lt_quasiNewtonNoiseBound hB hg
  let E : Set Ω := {ω | ‖ε_tilde ω‖ < quasiNewtonNoiseBound B (g_bar + ε_tilde ω)}
  let q : ℝ := μ.real E
  have hsub : {ω | ‖ε_tilde ω‖ < δ} ⊆ E := fun ω hω ↦ hball (ε_tilde ω) hω
  have hμ_pos : 0 < μ E := lt_of_lt_of_le (hsmall δ hδ) (measure_mono hsub)
  have hq_pos : 0 < q := by
    exact ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ E)
  have hq_le : q ≤ 1 := by
    calc q ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  refine ⟨1 - q / 2, by linarith, by linarith, ?_⟩
  dsimp only [q, E]
  linarith

/-- Under positive-probability small-noise perturbations at any nonzero true gradient `g_bar`,
there exists `α_bar ∈ (0, 1)` such that every chance-constrained feasible direction with risk
level `β < 1 - α_bar` is a descent direction with strictly positive probability. -/
theorem exists_alpha_prob_isDescentDir_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {g_bar : EuclideanSpace ℝ ι} (hg : g_bar ≠ 0)
    {ε_tilde : Ω → EuclideanSpace ℝ ι} (hε : Measurable ε_tilde)
    (hsmall : ∀ r > 0, 0 < μ {ω | ‖ε_tilde ω‖ < r}) :
    ∃ α_bar : ℝ, 0 < α_bar ∧ α_bar < 1 ∧
      (1 - α_bar ≤ μ.real {ω | ‖ε_tilde ω‖ < quasiNewtonNoiseBound B (g_bar + ε_tilde ω)}) ∧
      ∀ {r_k : EuclideanSpace ℝ ι → ℝ} {p_k : Ω → EuclideanSpace ℝ ι} {β t : ℝ},
        β < 1 - α_bar →
        IsChanceQNFeasible μ r_k (fun ω ↦ g_bar + ε_tilde ω) β t p_k (fun _ ↦ B) →
        0 < μ.real {ω | IsDescentDir g_bar (p_k ω)} := by
  obtain ⟨α_bar, hα0, hα1, hnoise⟩ :=
    exists_alpha_prob_norm_lt_quasiNewtonNoiseBound hB hg hsmall
  refine ⟨α_bar, hα0, hα1, hnoise, fun {r_k p_k β t} hβ hcc ↦ ?_⟩
  have hprob := prob_isDescentDir_ge_of_isChanceQNFeasible_const hε hcc hnoise
  have hpos : 0 < 1 - α_bar - β := by linarith
  exact lt_of_lt_of_le (lt_of_lt_of_le hpos (le_max_left _ _)) hprob

end ChanceConstrained

/-! ### Concrete `Fin 2` non-vacuity witness -/

/-- Explicit finite-probability-space non-vacuity witness in `ℝ²` (`Fin 2`) with uniform
probability measure on `Fin 3`, zero-mean noise `∑ ω, ε_tilde ω = 0`, non-scalar positive definite
matrix `B = diag(2, 1)`, nonzero true gradient `g_bar`, and parameters `α, β` satisfying
`0 < 1 - α - β` alongside all hypotheses of the deterministic and chance-constrained descent
theorems. -/
theorem exists_finTwo_noisyDescent_witness :
    ∃ (μ : Measure (Fin 3)) (_ : IsProbabilityMeasure μ)
      (B : Matrix (Fin 2) (Fin 2) ℝ) (g_bar : EuclideanSpace ℝ (Fin 2))
      (ε_tilde p_k : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (r_k : EuclideanSpace ℝ (Fin 2) → ℝ) (α β t : ℝ),
      B = Matrix.diagonal ![2, 1] ∧
      B.PosDef ∧
      g_bar ≠ 0 ∧
      (∑ ω : Fin 3, ε_tilde ω) = 0 ∧
      Measurable ε_tilde ∧
      0 < 1 - α - β ∧
      IsChanceQNFeasible μ r_k (fun ω ↦ g_bar + ε_tilde ω) β t p_k (fun _ ↦ B) ∧
      (1 - α ≤ μ.real {ω | ‖ε_tilde ω‖ < quasiNewtonNoiseBound B (g_bar + ε_tilde ω)}) ∧
      (∀ ω : Fin 3, IsDetQNFeasible (g_bar + ε_tilde ω) (p_k ω) B) ∧
      (∀ ω : Fin 3, ‖ε_tilde ω‖ < quasiNewtonNoiseBound B (g_bar + ε_tilde ω)) ∧
      (∀ ω : Fin 3, IsDescentDir g_bar (p_k ω)) ∧
      max (1 - α - β) 0 ≤ μ.real {ω | IsDescentDir g_bar (p_k ω)} := by
  let μ : Measure (Fin 3) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))
  have hμ : IsProbabilityMeasure μ :=
    ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  have hB : B.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  let g_bar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
  let ε_tilde : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 0]]
  let p_k : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun ω ↦ -B⁻¹.toEuclideanLin (g_bar + ε_tilde ω)
  let r_k : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  have hg_ne : g_bar ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    norm_num [g_bar] at h0
  have hsum : (∑ ω : Fin 3, ε_tilde ω) = 0 := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three, ε_tilde]
  have hε_meas : Measurable ε_tilde := measurable_of_finite ε_tilde
  have hBinv : B⁻¹ = Matrix.diagonal ![(2 : ℝ)⁻¹, 1] := by
    have hmul : Matrix.diagonal ![(2 : ℝ)⁻¹, 1] * B = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    exact Matrix.inv_eq_left_inv hmul
  have hdet_eq : ∀ ω : Fin 3, B.toEuclideanLin (p_k ω) = -(g_bar + ε_tilde ω) := fun ω ↦
    (toEuclideanLin_eq_neg_iff hB (g_bar + ε_tilde ω) (p_k ω)).mpr rfl
  have hnoise_all : ∀ ω : Fin 3, ‖ε_tilde ω‖ < quasiNewtonNoiseBound B (g_bar + ε_tilde ω) := by
    have hcheck : ∀ c e : ℝ, 0 < c → |e| < c →
        ‖WithLp.toLp (2 : ENNReal) ![e, 0]‖ <
          quasiNewtonNoiseBound B (WithLp.toLp 2 ![c, 0]) := by
      intro c e hc hec
      have hnorm_e : ‖WithLp.toLp (2 : ENNReal) ![e, 0]‖ = |e| := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
      have hBg : B⁻¹.toEuclideanLin (WithLp.toLp 2 ![c, 0]) =
          WithLp.toLp 2 ![c / 2, 0] := by
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i <;>
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hBinv, Matrix.mulVec_diagonal,
            div_eq_inv_mul]
      have hnorm_Bg : ‖B⁻¹.toEuclideanLin (WithLp.toLp 2 ![c, 0])‖ = c / 2 := by
        rw [hBg, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, Real.sqrt_sq (by linarith : (0 : ℝ) ≤ c / 2)]
      have hinner_Bg : ⟪WithLp.toLp (2 : ENNReal) ![c, 0],
          B⁻¹.toEuclideanLin (WithLp.toLp 2 ![c, 0])⟫_ℝ = c * (c / 2) := by
        rw [hBg, PiLp.inner_apply]
        simp [Fin.sum_univ_two, mul_comm]
      rw [quasiNewtonNoiseBound_def, hnorm_e, hnorm_Bg, hinner_Bg]
      have hc2 : (0 : ℝ) < c / 2 := by linarith
      rw [mul_div_cancel_right₀ c hc2.ne']
      exact hec
    intro ω
    fin_cases ω
    · change ‖ε_tilde 0‖ < quasiNewtonNoiseBound B (g_bar + ε_tilde 0)
      have hadd : g_bar + ε_tilde 0 = WithLp.toLp 2 ![5, 0] := by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num [g_bar, ε_tilde]
      rw [hadd]
      simpa [ε_tilde] using hcheck 5 1 (by norm_num) (by norm_num)
    · change ‖ε_tilde 1‖ < quasiNewtonNoiseBound B (g_bar + ε_tilde 1)
      have hadd : g_bar + ε_tilde 1 = WithLp.toLp 2 ![3, 0] := by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num [g_bar, ε_tilde]
      rw [hadd]
      simpa [ε_tilde] using hcheck 3 (-1) (by norm_num) (by norm_num)
    · change ‖ε_tilde 2‖ < quasiNewtonNoiseBound B (g_bar + ε_tilde 2)
      have hadd : g_bar + ε_tilde 2 = WithLp.toLp 2 ![4, 0] := by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num [g_bar, ε_tilde]
      rw [hadd]
      simpa [ε_tilde] using hcheck 4 0 (by norm_num) (by norm_num)
  have hcc : IsChanceQNFeasible μ r_k (fun ω ↦ g_bar + ε_tilde ω) (1 / 4) 0 p_k (fun _ ↦ B) := by
    rw [isChanceQNFeasible_iff]
    have huniv : {ω : Fin 3 | r_k (p_k ω) ≤ 0 ∧
        B.toEuclideanLin (p_k ω) = -(g_bar + ε_tilde ω) ∧ B.PosDef} = Set.univ := by
      ext ω
      simp [r_k, hdet_eq ω, hB]
    rw [huniv, probReal_univ]
    norm_num
  have hnoise_prob : 1 - (1 / 4 : ℝ) ≤
      μ.real {ω | ‖ε_tilde ω‖ < quasiNewtonNoiseBound B (g_bar + ε_tilde ω)} := by
    have huniv : {ω : Fin 3 | ‖ε_tilde ω‖ < quasiNewtonNoiseBound B (g_bar + ε_tilde ω)} =
        Set.univ := by
      ext ω
      simp [hnoise_all ω]
    rw [huniv, probReal_univ]
    norm_num
  have hdesc_all : ∀ ω : Fin 3, IsDescentDir g_bar (p_k ω) := fun ω ↦
    isDescentDir_of_norm_noise_lt hB (hnoise_all ω) (hdet_eq ω)
  have hprob_desc : max (1 - (1 / 4 : ℝ) - 1 / 4) 0 ≤
      μ.real {ω | IsDescentDir g_bar (p_k ω)} :=
    prob_isDescentDir_ge_of_isChanceQNFeasible_const hε_meas hcc hnoise_prob
  refine ⟨μ, hμ, B, g_bar, ε_tilde, p_k, r_k, 1 / 4, 1 / 4, 0,
    rfl, hB, hg_ne, hsum, hε_meas, by norm_num, hcc, hnoise_prob,
    fun ω ↦ ⟨hdet_eq ω, hB⟩, hnoise_all, hdesc_all, hprob_desc⟩

end Papers.arxiv_2109_00072
