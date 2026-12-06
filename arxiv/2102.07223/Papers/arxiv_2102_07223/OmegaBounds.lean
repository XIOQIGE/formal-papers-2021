module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Kheirfam, "A new search direction for
   full-Newton step infeasible interior-point method in linear optimization", arXiv:2102.07223v1,
   https://arxiv.org/abs/2102.07223. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07223.Preliminaries
public import Papers.arxiv_2102_07223.ScaledSubspaces
public import Papers.arxiv_2102_07223.SearchDirections

/-!
# General AET Reformulation, Step Feasibility, and Parameter Selection

This module re-exports the scaled-subspace orthogonal decomposition and Roos step-energy bounds
from `Papers.arxiv_2102_07223.ScaledSubspaces` and formalizes the general Darvay AET
central-path reformulation, combined strict feasibility of the full-Newton iterate, and the
neighborhood-preserving parameter selection `τ = 1 / 12`, `θ = 1 / (22 n)` for the infeasible
interior-point method of B. Kheirfam (`arXiv:2102.07223v1`), proved under standard Lean axioms:

1. **Scaled subspaces, orthogonal meet, and Roos bounds (re-exported from `ScaledSubspaces`)**:
   scaled null/row spaces (`inScaledNullSpace`, `inScaledRowSpace`), unique orthogonal intersection
   `orthoMeetPoint` (`existsUnique_orthoMeetPoint`, `orthoMeetPoint_spec`,
   `orthoMeetPoint_unique`), energy upper bound `two_mul_omegaVal_le`, Roos's bound
   `vecNorm_orthoMeetPoint_le_div_inf`, and proximity norm estimates
   `vecNorm_one_sub_le_four_mul_proximity`, `vecNorm_le_sqrt_card_add_four_mul_proximity`,
   `one_sub_four_mul_proximity_le_apply`, and `vecNorm_orthoMeetPoint_le`.
2. **General AET central-path reformulation and combined Lemma 2**: equivalence
   `isCentralPathPoint_iff_generalAET` between `(P_ν)`/`(D_ν)` centrality and the admissible AET
   system `(9)`–`(11)`, and combined strict primal–dual feasibility
   `fullNewtonIterate_strictFeasible` of the full-Newton step `(x_+, y_+, s_+)` for `(P_{ν^+})`
   and `(D_{ν^+})` (Lemma 2).
3. **Parameter selection and monotonicity**: auxiliary functions `qBoundFn`, `fTau`, `chiFn`,
   `paperYTau`, and `refinedYTau`, monotonicity lemmas (`qBoundFn_mono`, `chiFn_mono`), energy
   bound `omegaVal_le_fTau`, threshold verification `tau_sq_add_fTau_lt_half` and
   `refinedYTau_lt_one_twelfth` for all `n ≥ 4`, and neighborhood invariance
   `fullNewtonIterate_preserves_nbhd`.

## Main declarations

- Re-exported from `Papers.arxiv_2102_07223.ScaledSubspaces`:
  `Papers.arxiv_2102_07223.inScaledNullSpace`,
  `Papers.arxiv_2102_07223.inScaledRowSpace`,
  `Papers.arxiv_2102_07223.inScaledNullSpace_iff_scaledMatrix_mulVec`,
  `Papers.arxiv_2102_07223.inScaledRowSpace_iff_exists_transpose_scaledMatrix_mulVec`,
  `Papers.arxiv_2102_07223.inScaledRowSpace_iff_dotProduct_eq_zero`,
  `Papers.arxiv_2102_07223.existsUnique_orthoMeetPoint`,
  `Papers.arxiv_2102_07223.orthoMeetPoint`,
  `Papers.arxiv_2102_07223.orthoMeetPoint_spec`,
  `Papers.arxiv_2102_07223.orthoMeetPoint_unique`,
  `Papers.arxiv_2102_07223.two_mul_omegaVal_eq`,
  `Papers.arxiv_2102_07223.two_mul_omegaVal_le_of_ortho`,
  `Papers.arxiv_2102_07223.two_mul_omegaVal_le`,
  `Papers.arxiv_2102_07223.inf'_scaledV_pos`,
  `Papers.arxiv_2102_07223.vecNorm_orthoMeetPoint_le_div_inf`,
  `Papers.arxiv_2102_07223.vecNorm_one_sub_le_four_mul_proximity`,
  `Papers.arxiv_2102_07223.vecNorm_le_sqrt_card_add_four_mul_proximity`,
  `Papers.arxiv_2102_07223.one_sub_four_mul_proximity_le_apply`,
  `Papers.arxiv_2102_07223.one_sub_four_mul_proximity_le_inf`,
  `Papers.arxiv_2102_07223.vecNorm_orthoMeetPoint_le`.
- `Papers.arxiv_2102_07223.isCentralPathPoint_iff_generalAET`,
  `Papers.arxiv_2102_07223.fullNewtonIterate_strictFeasible`.
- `Papers.arxiv_2102_07223.qBoundFn`, `Papers.arxiv_2102_07223.qBoundFn_mono`,
  `Papers.arxiv_2102_07223.fTau`, `Papers.arxiv_2102_07223.omegaVal_le_fTau`,
  `Papers.arxiv_2102_07223.chiFn`, `Papers.arxiv_2102_07223.chiFn_mono`,
  `Papers.arxiv_2102_07223.paperYTau`, `Papers.arxiv_2102_07223.refinedYTau`,
  `Papers.arxiv_2102_07223.one_twelfth_lt_paperYTau_four`,
  `Papers.arxiv_2102_07223.paperYTau_le_one_twelfth_of_eight_le`,
  `Papers.arxiv_2102_07223.tau_sq_add_fTau_lt_half`,
  `Papers.arxiv_2102_07223.refinedYTau_lt_one_twelfth`,
  `Papers.arxiv_2102_07223.fullNewtonIterate_preserves_nbhd`,
  `Papers.arxiv_2102_07223.exists_fullNewtonIterate_preserves_nbhd_fin4`.

## Source correspondence

Corresponds to Equations `(9)`–`(11)`, Lemma 2, and Section 4.3 (`main.tex`, lines 217–221,
337–340, and 456–493) of `arXiv:2102.07223v1`:
- Section 3, Equations `(9)`–`(11)` (`main.tex:217–221`):
  `isCentralPathPoint_iff_generalAET`.
- Section 4.1, Lemma 2 (`main.tex:337–340`): `fullNewtonIterate_strictFeasible`.
- Section 4.3, Equations `(31)`–`(32)` and Lemma 4 (`main.tex:456–493`):
  `qBoundFn`, `qBoundFn_mono`, `fTau`, `omegaVal_le_fTau`, `chiFn`, `chiFn_mono`,
  `paperYTau`, `refinedYTau`, `one_twelfth_lt_paperYTau_four`,
  `paperYTau_le_one_twelfth_of_eight_le`, `tau_sq_add_fTau_lt_half`,
  `refinedYTau_lt_one_twelfth`, `fullNewtonIterate_preserves_nbhd`.

## Formalization Notes

In the proof step preceding Lemma 4 (`main.tex`, lines 484–487, `arXiv:2102.07223v1`), the
intermediate upper-bound function `y(τ)` (`paperYTau`) defined with coefficient `10 τ²` satisfies
`y(1 / 12) > 1 / 12` for `4 ≤ n ≤ 7` (explicitly verified at `n = 4` by
`one_twelfth_lt_paperYTau_four`), while `y(1 / 12) ≤ 1 / 12` holds for all `n ≥ 8`
(`paperYTau_le_one_twelfth_of_eight_le`). Replacing `10 δ(v)² + ω` by the exact parallelogram
combination `8 δ(v)² + ω` (`proximity_next_le_eight`, giving `refinedYTau`) yields `< 1 / 12` for
all `n ≥ 4` (`refinedYTau_lt_one_twelfth`), thereby establishing Lemma 4 itself
(`fullNewtonIterate_preserves_nbhd`) for all `n ≥ 4`.
-/

public section

open scoped Matrix
open Optimization.InteriorPoint (vecNorm vecNorm_def vecNorm_zero vecNorm_nonneg vecNorm_sq
  vecNorm_smul vecNorm_neg vecNorm_add_le vecNorm_eq_zero_iff)

namespace Papers.arxiv_2102_07223

/-! ### 1. General Darvay AET Reformulation and Full-Newton Step Feasibility -/

section GeneralAETAndLemma2

variable {m n : Type*}

/-- General Darvay AET reformulation of the perturbed central path (`(9)`–`(11)`,
`main.tex:217–221`): for an admissible AET function `ψ` with threshold `k ∈ [0, 1)`
and `0 < μ`, `(x, y, s)` is the `(μ, ν)`-center of `(P_ν)` and `(D_ν)` if and only if
`b - A x = ν r_b⁰`, `c - Aᵀ y - s = ν r_c⁰`, `x > 0`, `s > 0`, `v_j > k` coordinatewise, and
`ψ(x_j s_j / μ) = ψ(√(x_j s_j / μ))` for every coordinate `j`. -/
theorem isCentralPathPoint_iff_generalAET [Fintype m] [Fintype n] {ψ : ℝ → ℝ} {k : ℝ}
    (hψ : IsAdmissibleAET ψ k) {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {ξ ν μ : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} (hμ : 0 < μ) :
    LinearProgramming.IsCentralPathPoint A (perturbedB A b ξ ν) (perturbedC c ξ ν) μ x y s ↔
      b - A *ᵥ x = ν • rB0 A b ξ ∧
        c - Aᵀ *ᵥ y - s = ν • rC0 c ξ ∧
        (∀ j, 0 < x j) ∧ (∀ j, 0 < s j) ∧
        (∀ j, k < scaledV x s μ j) ∧
        ∀ j, ψ (x j * s j / μ) = ψ (Real.sqrt (x j * s j / μ)) := by
  rw [LinearProgramming.isCentralPathPoint_iff, mulVec_eq_perturbedB_iff, dual_eq_perturbedC_iff]
  refine ⟨fun ⟨hAx, hAy, hx, hs, hcs⟩ ↦ ⟨hAx, hAy, hx, hs, fun j ↦ ?_, fun j ↦ ?_⟩,
    fun ⟨hAx, hAy, hx, hs, hv, haet⟩ ↦ ⟨hAx, hAy, hx, hs, fun j ↦ ?_⟩⟩
  · have h1 : x j * s j / μ = 1 := (div_eq_one_iff_eq hμ.ne').mpr (hcs j)
    rw [scaledV_apply, h1, Real.sqrt_one]
    exact hψ.2.1
  · have h1 : x j * s j / μ = 1 := (div_eq_one_iff_eq hμ.ne').mpr (hcs j)
    rw [h1, Real.sqrt_one]
  · have hvj : k < Real.sqrt (x j * s j / μ) := by simpa [scaledV_apply] using hv j
    exact (div_eq_one_iff_eq hμ.ne').mp ((hψ.apply_eq_sqrt_iff hvj).mp (haet j))

/-- Strict feasibility of the full-Newton iterate `(x_+, y_+, s_+)` for the perturbed pair
`(P_{ν^+})` and `(D_{ν^+})` (Lemma 2, `main.tex:337–340`): if `(x, y, s)` is strictly feasible
for `(P_ν)` and `(D_ν)`, `v > (1 / √2) e`, and `δ(v)² + ω < 1`, then `(x_+, y_+, s_+)` is
strictly feasible for `(P_{(1 - θ) ν})` and `(D_{(1 - θ) ν})`. -/
theorem fullNewtonIterate_strictFeasible [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ξ θ ν μ : ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (hA : A.HasFullRowRank) (hμ : 0 < μ)
    (hxFeas : LinearProgramming.IsStrictPrimalFeasible A (perturbedB A b ξ ν) x)
    (hdFeas : IsStrictDualSlackFeasible A (perturbedC c ξ ν) y s)
    (hv : ∀ j, 1 / Real.sqrt 2 < scaledV x s μ j)
    (hbound : proximity (scaledV x s μ) ^ 2 +
      omegaVal (fun j ↦ scaledV x s μ j *
          (newtonStep A x s (rB0 A b ξ) (rC0 c ξ) θ ν μ).1 j / x j)
        (fun j ↦ scaledV x s μ j *
          (newtonStep A x s (rB0 A b ξ) (rC0 c ξ) θ ν μ).2.2 j / s j) < 1) :
    let νPlus := (1 - θ) * ν
    let nxt := fullNewtonIterate A x y s (rB0 A b ξ) (rC0 c ξ) θ ν μ
    LinearProgramming.IsStrictPrimalFeasible A (perturbedB A b ξ νPlus) nxt.1 ∧
      IsStrictDualSlackFeasible A (perturbedC c ξ νPlus) nxt.2.1 nxt.2.2 := by
  intro νPlus nxt
  let step := newtonStep A x s (rB0 A b ξ) (rC0 c ξ) θ ν μ
  have hstep : IsNewtonStep A x s (rB0 A b ξ) (rC0 c ξ) θ ν μ step.1 step.2.1 step.2.2 :=
    newtonStep_spec hA hxFeas.pos hdFeas.pos hμ (rB0 A b ξ) (rC0 c ξ) θ ν
  have hstrict := nextIterate_strictFeasible hxFeas.pos hdFeas.pos hμ hv hstep hbound
  have hnxt1 : nxt.1 = x + step.1 :=
    fullNewtonIterate_fst A x y s (rB0 A b ξ) (rC0 c ξ) θ ν μ
  have hnxt2 : nxt.2.1 = y + step.2.1 :=
    fullNewtonIterate_snd_fst A x y s (rB0 A b ξ) (rC0 c ξ) θ ν μ
  have hnxt3 : nxt.2.2 = s + step.2.2 :=
    fullNewtonIterate_snd_snd A x y s (rB0 A b ξ) (rC0 c ξ) θ ν μ
  refine ⟨?_, ?_⟩
  · rw [hnxt1, LinearProgramming.isStrictPrimalFeasible_iff, mulVec_eq_perturbedB_iff]
    exact ⟨nextIterate_primalResidual_eq hstep (mulVec_eq_perturbedB_iff.mp hxFeas.mulVec_eq),
      fun j ↦ (hstrict j).1⟩
  · rw [hnxt2, hnxt3, isStrictDualSlackFeasible_iff, dual_eq_perturbedC_iff]
    exact ⟨nextIterate_dualResidual_eq hstep (dual_eq_perturbedC_iff.mp hdFeas.eq_c),
      fun j ↦ (hstrict j).2⟩

end GeneralAETAndLemma2

/-! ### 2. Parameter Selection, Counterexample, Sharp Repair, and Neighborhood Invariance -/

section ParameterSelection

variable {m n : Type*}

/-- Auxiliary upper-bound function `θ (n + (√n + 4 t)²) / (1 - 4 t)` for `‖q‖`. -/
@[expose] noncomputable def qBoundFn (n : ℕ) (θ t : ℝ) : ℝ :=
  θ * ((n : ℝ) + (Real.sqrt n + 4 * t) ^ 2) / (1 - 4 * t)

/-- Definitional unfolding of `qBoundFn`. -/
theorem qBoundFn_def (n : ℕ) (θ t : ℝ) :
    qBoundFn n θ t = θ * ((n : ℝ) + (Real.sqrt n + 4 * t) ^ 2) / (1 - 4 * t) := rfl

/-- Nonnegativity of `qBoundFn n θ t` for `0 ≤ θ` and `t < 1 / 4`. -/
theorem qBoundFn_nonneg (n : ℕ) {θ t : ℝ} (hθ : 0 ≤ θ) (ht4 : t < 1 / 4) :
    0 ≤ qBoundFn n θ t := by
  rw [qBoundFn_def]
  have hden : 0 < 1 - 4 * t := by linarith
  positivity

/-- Monotonicity of `t ↦ qBoundFn n θ t` on `[0, 1 / 4)` for `0 ≤ θ`. -/
theorem qBoundFn_mono (n : ℕ) {θ t₁ t₂ : ℝ} (hθ : 0 ≤ θ) (ht1 : 0 ≤ t₁) (ht12 : t₁ ≤ t₂)
    (ht2 : t₂ < 1 / 4) :
    qBoundFn n θ t₁ ≤ qBoundFn n θ t₂ := by
  rw [qBoundFn_def, qBoundFn_def]
  have hbase1 : 0 ≤ Real.sqrt n + 4 * t₁ := by positivity
  have hbase2 : Real.sqrt n + 4 * t₁ ≤ Real.sqrt n + 4 * t₂ := by linarith
  have hsq : (Real.sqrt n + 4 * t₁) ^ 2 ≤ (Real.sqrt n + 4 * t₂) ^ 2 :=
    sq_le_sq' (by linarith) hbase2
  have hnum : θ * ((n : ℝ) + (Real.sqrt n + 4 * t₁) ^ 2) ≤
      θ * ((n : ℝ) + (Real.sqrt n + 4 * t₂) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) hθ
  have hrhs_nonneg : 0 ≤ θ * ((n : ℝ) + (Real.sqrt n + 4 * t₂) ^ 2) := by positivity
  have hden2 : 0 < 1 - 4 * t₂ := by linarith
  have hden_le : 1 - 4 * t₂ ≤ 1 - 4 * t₁ := by linarith
  exact div_le_div₀ hrhs_nonneg hnum hden2 hden_le

/-- Auxiliary upper-bound function `f(τ) = (qBoundFn(τ)² + (qBoundFn(τ) + 2 τ)²) / 2` for
the rescaled step energy `ω`. -/
@[expose] noncomputable def fTau (n : ℕ) (θ τ : ℝ) : ℝ :=
  ((qBoundFn n θ τ) ^ 2 + (qBoundFn n θ τ + 2 * τ) ^ 2) / 2

/-- Definitional unfolding of `fTau`. -/
theorem fTau_def (n : ℕ) (θ τ : ℝ) :
    fTau n θ τ = ((qBoundFn n θ τ) ^ 2 + (qBoundFn n θ τ + 2 * τ) ^ 2) / 2 := rfl

/-- Nonnegativity of `fTau n θ τ`. -/
theorem fTau_nonneg (n : ℕ) (θ τ : ℝ) : 0 ≤ fTau n θ τ := by
  rw [fTau_def]; positivity

/-- Upper bound `ω ≤ fTau (Fintype.card n) θ τ` whenever `v > (1 / √2) e` and
`δ(v) ≤ τ < 1 / 4`. -/
theorem omegaVal_le_fTau [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c xStar : n → ℝ} {yStar : m → ℝ} {sStar : n → ℝ}
    {ξ θ ν μ τ : ℝ} {x : n → ℝ} {y : m → ℝ} {s dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hA : A.HasFullRowRank) (hξ : 0 < ξ) (hθ : 0 ≤ θ) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hμ : μ = ν * ξ ^ 2)
    (hxStar : LinearProgramming.IsPrimalOptimal A b c xStar)
    (hdStar : IsDualSlackOptimal A b c yStar sStar)
    (hbox : ‖(xStar, sStar)‖ ≤ ξ)
    (hxFeas : LinearProgramming.IsStrictPrimalFeasible A (perturbedB A b ξ ν) x)
    (hdFeas : IsStrictDualSlackFeasible A (perturbedC c ξ ν) y s)
    (hstep : IsNewtonStep A x s (rB0 A b ξ) (rC0 c ξ) θ ν μ dx dy ds)
    (hv : ∀ j, 1 / Real.sqrt 2 < scaledV x s μ j)
    (hprox : proximity (scaledV x s μ) ≤ τ) (hτ : τ < 1 / 4) :
    omegaVal (fun j ↦ scaledV x s μ j * dx j / x j) (fun j ↦ scaledV x s μ j * ds j / s j) ≤
      fTau (Fintype.card n) θ τ := by
  let v := scaledV x s μ
  let dxS := fun j ↦ v j * dx j / x j
  let dsS := fun j ↦ v j * ds j / s j
  let q := orthoMeetPoint A x v dxS dsS
  have hμ_pos : 0 < μ := by rw [hμ]; positivity
  have hprox_nonneg : 0 ≤ proximity v := proximity_nonneg v
  have hδ : proximity v < 1 / 4 := hprox.trans_lt hτ
  have hq_le_prox : vecNorm q ≤ qBoundFn (Fintype.card n) θ (proximity v) := by
    rw [qBoundFn_def]
    exact vecNorm_orthoMeetPoint_le hA hξ hθ hν0 hν1 hμ hxStar hdStar hbox hxFeas hdFeas hstep
      hv hδ
  have hq_le : vecNorm q ≤ qBoundFn (Fintype.card n) θ τ :=
    hq_le_prox.trans (qBoundFn_mono (Fintype.card n) hθ hprox_nonneg hprox hτ)
  have hq_nonneg : 0 ≤ vecNorm q := vecNorm_nonneg q
  have hqB_nonneg : 0 ≤ qBoundFn (Fintype.card n) θ τ := qBoundFn_nonneg (Fintype.card n) hθ hτ
  have hsq1 : vecNorm q ^ 2 ≤ qBoundFn (Fintype.card n) θ τ ^ 2 :=
    sq_le_sq' (by linarith) hq_le
  have hsq2 : (vecNorm q + 2 * proximity v) ^ 2 ≤ (qBoundFn (Fintype.card n) θ τ + 2 * τ) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  have h2omega := two_mul_omegaVal_le hA hxFeas.pos (fun j ↦ scaledV_pos (hxFeas.pos j)
    (hdFeas.pos j) hμ_pos) (hstep.scaled_sum_eq hxFeas.pos hdFeas.pos hμ_pos)
  rw [fTau_def]
  linarith

/-- Auxiliary denominator-coupling function `χ(t) = √(1 - t) / (2 (1 - t) - (1 - θ))`. -/
@[expose] noncomputable def chiFn (θ t : ℝ) : ℝ :=
  Real.sqrt (1 - t) / (2 * (1 - t) - (1 - θ))

/-- Definitional unfolding of `chiFn`. -/
theorem chiFn_def (θ t : ℝ) : chiFn θ t = Real.sqrt (1 - t) / (2 * (1 - t) - (1 - θ)) := rfl

/-- Nonnegativity of `chiFn θ t` when `0 ≤ θ < 1` and `t < (1 - θ) / 2`. -/
theorem chiFn_nonneg {θ t : ℝ} (hθ0 : 0 ≤ θ) (ht : t < (1 - θ) / 2) : 0 ≤ chiFn θ t := by
  rw [chiFn_def]
  have hden : 0 < 2 * (1 - t) - (1 - θ) := by linarith
  exact div_nonneg (Real.sqrt_nonneg _) hden.le

/-- Monotonicity of `t ↦ chiFn θ t` on `(-∞, (1 - θ) / 2)` for `0 ≤ θ < 1`. -/
theorem chiFn_mono {θ t₁ t₂ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (ht12 : t₁ ≤ t₂)
    (ht2 : t₂ < (1 - θ) / 2) :
    chiFn θ t₁ ≤ chiFn θ t₂ := by
  rw [chiFn_def, chiFn_def]
  let c := 1 - θ
  have hc_pos : 0 < c := sub_pos.mpr hθ1
  have h1t2_pos : 0 < 1 - t₂ := by linarith
  have h1t1_pos : 0 < 1 - t₁ := by linarith
  have hden2_pos : 0 < 2 * (1 - t₂) - c := by dsimp [c]; linarith
  have hden1_pos : 0 < 2 * (1 - t₁) - c := by dsimp [c]; linarith
  let u₁ := Real.sqrt (1 - t₁)
  let u₂ := Real.sqrt (1 - t₂)
  have hu1_pos : 0 < u₁ := Real.sqrt_pos.mpr h1t1_pos
  have hu2_pos : 0 < u₂ := Real.sqrt_pos.mpr h1t2_pos
  have hu2_le_u1 : u₂ ≤ u₁ := Real.sqrt_le_sqrt (by linarith)
  have hu1_sq : u₁ ^ 2 = 1 - t₁ := Real.sq_sqrt h1t1_pos.le
  have hu2_sq : u₂ ^ 2 = 1 - t₂ := Real.sq_sqrt h1t2_pos.le
  have hden1_eq : 2 * (1 - t₁) - c = 2 * u₁ ^ 2 - c := by rw [hu1_sq]
  have hden2_eq : 2 * (1 - t₂) - c = 2 * u₂ ^ 2 - c := by rw [hu2_sq]
  have hden1_u_pos : 0 < 2 * u₁ ^ 2 - c := hden1_eq ▸ hden1_pos
  have hden2_u_pos : 0 < 2 * u₂ ^ 2 - c := hden2_eq ▸ hden2_pos
  have hdiff : u₂ / (2 * u₂ ^ 2 - c) - u₁ / (2 * u₁ ^ 2 - c) =
      (u₁ - u₂) * (2 * u₁ * u₂ + c) / ((2 * u₂ ^ 2 - c) * (2 * u₁ ^ 2 - c)) := by
    rw [div_sub_div _ _ hden2_u_pos.ne' hden1_u_pos.ne']
    congr 1; ring
  have hnonneg : 0 ≤ (u₁ - u₂) * (2 * u₁ * u₂ + c) / ((2 * u₂ ^ 2 - c) * (2 * u₁ ^ 2 - c)) := by
    have hsub : 0 ≤ u₁ - u₂ := sub_nonneg.mpr hu2_le_u1
    positivity
  rw [← hdiff] at hnonneg
  change u₁ / (2 * (1 - t₁) - c) ≤ u₂ / (2 * (1 - t₂) - c)
  rw [hden1_eq, hden2_eq]
  linarith

/-- Intermediate upper-bound function `y(τ)` using coefficient `10` on `τ²`. -/
@[expose] noncomputable def paperYTau (n : ℕ) (θ τ : ℝ) : ℝ :=
  chiFn θ (τ ^ 2 + fTau n θ τ) * (θ * Real.sqrt n + 10 * τ ^ 2 + fTau n θ τ) /
    (2 * Real.sqrt (1 - θ))

/-- Definitional unfolding of `paperYTau`. -/
theorem paperYTau_def (n : ℕ) (θ τ : ℝ) :
    paperYTau n θ τ =
      chiFn θ (τ ^ 2 + fTau n θ τ) * (θ * Real.sqrt n + 10 * τ ^ 2 + fTau n θ τ) /
        (2 * Real.sqrt (1 - θ)) := rfl

/-- Refined upper-bound function using the exact parallelogram coefficient `8` on `τ²`. -/
@[expose] noncomputable def refinedYTau (n : ℕ) (θ τ : ℝ) : ℝ :=
  chiFn θ (τ ^ 2 + fTau n θ τ) * (θ * Real.sqrt n + 8 * τ ^ 2 + fTau n θ τ) /
    (2 * Real.sqrt (1 - θ))

/-- Definitional unfolding of `refinedYTau`. -/
theorem refinedYTau_def (n : ℕ) (θ τ : ℝ) :
    refinedYTau n θ τ =
      chiFn θ (τ ^ 2 + fTau n θ τ) * (θ * Real.sqrt n + 8 * τ ^ 2 + fTau n θ τ) /
        (2 * Real.sqrt (1 - θ)) := rfl

private theorem sqrt_four_eq_two : Real.sqrt (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]

private theorem qBoundFn_card_inv_twentyTwo {n : ℕ} (hn : 1 ≤ n) :
    qBoundFn n (1 / (22 * (n : ℝ))) (1 / 12) =
      3 / 22 + 1 / (22 * Real.sqrt n) + 1 / (132 * (n : ℝ)) := by
  rw [qBoundFn_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hs_ne : Real.sqrt n ≠ 0 := hs_pos.ne'
  set s := Real.sqrt n
  have hn_eq : (n : ℝ) = s ^ 2 := (Real.sq_sqrt hn_pos.le).symm
  have hsub : 1 - 4 * (1 / 12 : ℝ) = 2 / 3 := by norm_num
  rw [hsub]
  calc
    1 / (22 * (n : ℝ)) * ((n : ℝ) + (s + 4 * (1 / 12 : ℝ)) ^ 2) / (2 / 3)
        = 1 / (22 * s ^ 2) * (s ^ 2 + (s + 4 * (1 / 12 : ℝ)) ^ 2) / (2 / 3) := by
          rw [hn_eq]
    _ = 3 / 22 + 1 / (22 * s) + 1 / (132 * s ^ 2) := by field_simp; ring
    _ = 3 / 22 + 1 / (22 * s) + 1 / (132 * (n : ℝ)) := by rw [← hn_eq]

private theorem qBoundFn_le_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    qBoundFn n (1 / (22 * (n : ℝ))) (1 / 12) ≤ 85 / 528 := by
  have hn1 : 1 ≤ n := by omega
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs2 : (2 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith)
  rw [qBoundFn_card_inv_twentyTwo hn1]
  have h1 : 1 / (22 * Real.sqrt n) ≤ 1 / 44 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have h2 : 1 / (132 * (n : ℝ)) ≤ 1 / 528 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  linarith

private theorem fTau_le_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    fTau n (1 / (22 * (n : ℝ))) (1 / 12) ≤
      ((85 / 528 : ℝ) ^ 2 + (85 / 528 + 2 * (1 / 12)) ^ 2) / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have hθ_pos : 0 < 1 / (22 * (n : ℝ)) := by positivity
  have hq_le := qBoundFn_le_of_four_le hn
  have hq_nonneg : 0 ≤ qBoundFn n (1 / (22 * (n : ℝ))) (1 / 12) :=
    qBoundFn_nonneg n hθ_pos.le (by norm_num)
  rw [fTau_def]
  have hs1 : qBoundFn n (1 / (22 * (n : ℝ))) (1 / 12) ^ 2 ≤ (85 / 528 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith) hq_le
  have hs2' : (qBoundFn n (1 / (22 * (n : ℝ))) (1 / 12) + 2 * (1 / 12)) ^ 2 ≤
      (85 / 528 + 2 * (1 / 12) : ℝ) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  linarith

private theorem div_lt_sqrt_prod_div {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hd : 0 < d) (hsq : c ^ 2 * d < 36 * (a * b ^ 2)) :
    (1 / 12 : ℝ) < (Real.sqrt a / c) * b / (2 * Real.sqrt d) := by
  have hden_pos : 0 < 2 * c * Real.sqrt d := by positivity
  have hrewrite : (Real.sqrt a / c) * b / (2 * Real.sqrt d) =
      (Real.sqrt a * b) / (2 * c * Real.sqrt d) := by ring
  rw [hrewrite, lt_div_iff₀ hden_pos]
  have hlt : (c * Real.sqrt d) ^ 2 < (6 * (Real.sqrt a * b)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt ha]
    linarith
  have h1 : c * Real.sqrt d < 6 * (Real.sqrt a * b) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt
  linarith

private theorem sqrt_prod_div_le_one_twelfth {a b c d : ℝ} (ha : 0 ≤ a)
    (hc : 0 < c) (hd : 0 < d) (hsq : 36 * (a * b ^ 2) ≤ c ^ 2 * d) :
    (Real.sqrt a / c) * b / (2 * Real.sqrt d) ≤ 1 / 12 := by
  have hden_pos : 0 < 2 * c * Real.sqrt d := by positivity
  have hrewrite : (Real.sqrt a / c) * b / (2 * Real.sqrt d) =
      (Real.sqrt a * b) / (2 * c * Real.sqrt d) := by ring
  rw [hrewrite, div_le_iff₀ hden_pos]
  have hle : (6 * (Real.sqrt a * b)) ^ 2 ≤ (c * Real.sqrt d) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hd.le]
    linarith
  have h1 : 6 * (Real.sqrt a * b) ≤ c * Real.sqrt d :=
    le_of_sq_le_sq hle (by positivity)
  linarith

private theorem sqrt_prod_div_lt_one_twelfth {a b c d : ℝ} (ha : 0 ≤ a)
    (hc : 0 < c) (hd : 0 < d) (hsq : 36 * (a * b ^ 2) < c ^ 2 * d) :
    (Real.sqrt a / c) * b / (2 * Real.sqrt d) < 1 / 12 := by
  have hden_pos : 0 < 2 * c * Real.sqrt d := by positivity
  have hrewrite : (Real.sqrt a / c) * b / (2 * Real.sqrt d) =
      (Real.sqrt a * b) / (2 * c * Real.sqrt d) := by ring
  rw [hrewrite, div_lt_iff₀ hden_pos]
  have hlt : (6 * (Real.sqrt a * b)) ^ 2 < (c * Real.sqrt d) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hd.le]
    linarith
  have h1 : 6 * (Real.sqrt a * b) < c * Real.sqrt d :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt
  linarith

/-- Explicit counterexample at `n = 4` showing that the intermediate upper-bound function
`paperYTau` with coefficient `10` exceeds `1 / 12` at `θ = 1 / (22 * 4)` and `τ = 1 / 12`. -/
theorem one_twelfth_lt_paperYTau_four :
    (1 / 12 : ℝ) < paperYTau 4 (1 / (22 * 4)) (1 / 12) := by
  rw [paperYTau_def, chiFn_def]
  have hq4 : qBoundFn 4 (1 / (22 * (4 : ℝ))) (1 / 12) = 85 / 528 := by
    rw [qBoundFn_def]; norm_num [sqrt_four_eq_two]
  have hf4 : fTau 4 (1 / (22 * (4 : ℝ))) (1 / 12) = 18577 / 278784 := by
    rw [fTau_def, hq4]; norm_num
  have hs4 : Real.sqrt (4 : ℕ) = 2 := by simpa using sqrt_four_eq_two
  rw [hf4, hs4]
  refine div_lt_sqrt_prod_div (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num

/-- For `n ≥ 8`, the intermediate upper-bound function `paperYTau` with coefficient `10`
satisfies `paperYTau n (1 / (22 n)) (1 / 12) ≤ 1 / 12`. -/
theorem paperYTau_le_one_twelfth_of_eight_le {n : ℕ} (hn : 8 ≤ n) :
    paperYTau n (1 / (22 * (n : ℝ))) (1 / 12) ≤ 1 / 12 := by
  rw [paperYTau_def]
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hθ_pos : 0 < 1 / (22 * (n : ℝ)) := by positivity
  have hθ_lt1 : 1 / (22 * (n : ℝ)) < 1 := by
    have hn_ge8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_lt_one (by positivity)]; linarith
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hden_sqrt_pos : 0 < 2 * Real.sqrt (1 - 1 / (22 * (n : ℝ))) :=
    mul_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr hθ_lt1))
  have hq_eq := qBoundFn_card_inv_twentyTwo hn1
  rcases eq_or_lt_of_le hn with rfl | hn9
  · have hs8_lo : (282 / 100 : ℝ) ≤ Real.sqrt 8 :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hs8_hi : Real.sqrt 8 ≤ (283 / 100 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
    have hq_le : qBoundFn 8 (1 / (22 * (8 : ℝ))) (1 / 12) ≤
        3 / 22 + 1 / (22 * (282 / 100)) + 1 / (132 * 8) := by
      have hq_eq8 : qBoundFn 8 (1 / (22 * (8 : ℝ))) (1 / 12) =
          3 / 22 + 1 / (22 * Real.sqrt 8) + 1 / (132 * 8) := by simpa using hq_eq
      rw [hq_eq8]
      have h1 : 1 / (22 * Real.sqrt 8) ≤ 1 / (22 * (282 / 100)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      linarith
    have hq_nonneg : 0 ≤ qBoundFn 8 (1 / (22 * (8 : ℝ))) (1 / 12) :=
      qBoundFn_nonneg 8 hθ_pos.le (by norm_num)
    let qHi : ℝ := 3 / 22 + 1 / (22 * (282 / 100)) + 1 / (132 * 8)
    let fHi : ℝ := (qHi ^ 2 + (qHi + 2 * (1 / 12)) ^ 2) / 2
    let tHi : ℝ := (1 / 12 : ℝ) ^ 2 + fHi
    have hf_le : fTau 8 (1 / (22 * (8 : ℝ))) (1 / 12) ≤ fHi := by
      rw [fTau_def]
      have hs1 : qBoundFn 8 (1 / (22 * (8 : ℝ))) (1 / 12) ^ 2 ≤ qHi ^ 2 :=
        sq_le_sq' (by linarith) hq_le
      have hs2 : (qBoundFn 8 (1 / (22 * (8 : ℝ))) (1 / 12) + 2 * (1 / 12)) ^ 2 ≤
          (qHi + 2 * (1 / 12)) ^ 2 :=
        sq_le_sq' (by linarith) (by linarith)
      dsimp [fHi]; linarith
    have htHi_lt : tHi < (1 - 1 / (22 * (8 : ℝ))) / 2 := by dsimp [tHi, fHi, qHi]; norm_num
    have hchi_le : chiFn (1 / (22 * (8 : ℝ)))
          ((1 / 12 : ℝ) ^ 2 + fTau 8 (1 / (22 * (8 : ℝ))) (1 / 12)) ≤
        chiFn (1 / (22 * (8 : ℝ))) tHi :=
      chiFn_mono hθ_pos.le hθ_lt1 (by linarith) htHi_lt
    have hnum_le : 1 / (22 * (8 : ℝ)) * Real.sqrt 8 + 10 * (1 / 12 : ℝ) ^ 2 +
          fTau 8 (1 / (22 * (8 : ℝ))) (1 / 12) ≤
        1 / (22 * (8 : ℝ)) * (283 / 100) + 10 * (1 / 12 : ℝ) ^ 2 + fHi := by
      have h1 : 1 / (22 * (8 : ℝ)) * Real.sqrt 8 ≤ 1 / (22 * (8 : ℝ)) * (283 / 100) :=
        mul_le_mul_of_nonneg_left hs8_hi hθ_pos.le
      linarith
    have hnum_nonneg : 0 ≤ 1 / (22 * (8 : ℝ)) * Real.sqrt 8 + 10 * (1 / 12 : ℝ) ^ 2 +
        fTau 8 (1 / (22 * (8 : ℝ))) (1 / 12) :=
      add_nonneg (add_nonneg (by positivity) (by positivity)) (fTau_nonneg _ _ _)
    have hprod_le :
        chiFn (1 / (22 * (8 : ℝ))) ((1 / 12 : ℝ) ^ 2 + fTau 8 (1 / (22 * (8 : ℝ))) (1 / 12)) *
          (1 / (22 * (8 : ℝ)) * Real.sqrt 8 + 10 * (1 / 12 : ℝ) ^ 2 +
            fTau 8 (1 / (22 * (8 : ℝ))) (1 / 12)) ≤
        chiFn (1 / (22 * (8 : ℝ))) tHi *
          (1 / (22 * (8 : ℝ)) * (283 / 100) + 10 * (1 / 12 : ℝ) ^ 2 + fHi) :=
      mul_le_mul hchi_le hnum_le hnum_nonneg (chiFn_nonneg hθ_pos.le htHi_lt)
    have hquot_le := div_le_div_of_nonneg_right hprod_le hden_sqrt_pos.le
    refine hquot_le.trans ?_
    rw [chiFn_def]
    refine sqrt_prod_div_le_one_twelfth ?_ ?_ ?_ ?_
    · dsimp [tHi, fHi, qHi]; norm_num
    · dsimp [tHi, fHi, qHi]; norm_num
    · norm_num
    · dsimp [tHi, fHi, qHi]; norm_num
  · have hn9_nat : 9 ≤ n := hn9
    have hn9_real : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9_nat
    have hs3 : (3 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith)
    have hθ_le : 1 / (22 * (n : ℝ)) ≤ 1 / 198 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have hq_le : qBoundFn n (1 / (22 * (n : ℝ))) (1 / 12) ≤ 181 / 1188 := by
      rw [hq_eq]
      have h1 : 1 / (22 * Real.sqrt n) ≤ 1 / 66 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have h2 : 1 / (132 * (n : ℝ)) ≤ 1 / 1188 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      linarith
    have hq_nonneg : 0 ≤ qBoundFn n (1 / (22 * (n : ℝ))) (1 / 12) :=
      qBoundFn_nonneg n hθ_pos.le (by norm_num)
    let f9 : ℝ := ((181 / 1188 : ℝ) ^ 2 + (181 / 1188 + 2 * (1 / 12)) ^ 2) / 2
    let t9 : ℝ := (1 / 12 : ℝ) ^ 2 + f9
    have hf_le : fTau n (1 / (22 * (n : ℝ))) (1 / 12) ≤ f9 := by
      rw [fTau_def]
      have hs1 : qBoundFn n (1 / (22 * (n : ℝ))) (1 / 12) ^ 2 ≤ (181 / 1188 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith) hq_le
      have hs2 : (qBoundFn n (1 / (22 * (n : ℝ))) (1 / 12) + 2 * (1 / 12)) ^ 2 ≤
          (181 / 1188 + 2 * (1 / 12) : ℝ) ^ 2 :=
        sq_le_sq' (by linarith) (by linarith)
      dsimp [f9]; linarith
    have ht9_lt : t9 < (1 - 1 / (22 * (n : ℝ))) / 2 := by
      have : t9 < (1 - 1 / (198 : ℝ)) / 2 := by dsimp [t9, f9]; norm_num
      linarith
    have hchi_le1 : chiFn (1 / (22 * (n : ℝ)))
          ((1 / 12 : ℝ) ^ 2 + fTau n (1 / (22 * (n : ℝ))) (1 / 12)) ≤
        chiFn (1 / (22 * (n : ℝ))) t9 :=
      chiFn_mono hθ_pos.le hθ_lt1 (by linarith) ht9_lt
    have hchi_le2 : chiFn (1 / (22 * (n : ℝ))) t9 ≤ Real.sqrt (1 - t9) / (1 - 2 * t9) := by
      rw [chiFn_def]
      have hden_pos : 0 < 1 - 2 * t9 := by dsimp [t9, f9]; norm_num
      have hden_le : 1 - 2 * t9 ≤ 2 * (1 - t9) - (1 - 1 / (22 * (n : ℝ))) := by linarith
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hden_pos hden_le
    have hchi_le : chiFn (1 / (22 * (n : ℝ)))
          ((1 / 12 : ℝ) ^ 2 + fTau n (1 / (22 * (n : ℝ))) (1 / 12)) ≤
        Real.sqrt (1 - t9) / (1 - 2 * t9) := hchi_le1.trans hchi_le2
    have hθ_sqrt_eq : 1 / (22 * (n : ℝ)) * Real.sqrt n = 1 / (22 * Real.sqrt n) := by
      have hs_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hs_ne : Real.sqrt n ≠ 0 := hsqrt_pos.ne'
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp; linear_combination hs_sq
    have hnum_le : 1 / (22 * (n : ℝ)) * Real.sqrt n + 10 * (1 / 12 : ℝ) ^ 2 +
          fTau n (1 / (22 * (n : ℝ))) (1 / 12) ≤
        1 / 66 + 10 * (1 / 12 : ℝ) ^ 2 + f9 := by
      rw [hθ_sqrt_eq]
      have h1 : 1 / (22 * Real.sqrt n) ≤ 1 / 66 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      linarith
    have hnum_nonneg : 0 ≤ 1 / (22 * (n : ℝ)) * Real.sqrt n + 10 * (1 / 12 : ℝ) ^ 2 +
        fTau n (1 / (22 * (n : ℝ))) (1 / 12) :=
      add_nonneg (add_nonneg (by positivity) (by positivity)) (fTau_nonneg _ _ _)
    have hchi2_nonneg : 0 ≤ Real.sqrt (1 - t9) / (1 - 2 * t9) := by
      have hden_pos : 0 < 1 - 2 * t9 := by dsimp [t9, f9]; norm_num
      exact div_nonneg (Real.sqrt_nonneg _) hden_pos.le
    have hprod_le :
        chiFn (1 / (22 * (n : ℝ))) ((1 / 12 : ℝ) ^ 2 + fTau n (1 / (22 * (n : ℝ))) (1 / 12)) *
          (1 / (22 * (n : ℝ)) * Real.sqrt n + 10 * (1 / 12 : ℝ) ^ 2 +
            fTau n (1 / (22 * (n : ℝ))) (1 / 12)) ≤
        (Real.sqrt (1 - t9) / (1 - 2 * t9)) * (1 / 66 + 10 * (1 / 12 : ℝ) ^ 2 + f9) :=
      mul_le_mul hchi_le hnum_le hnum_nonneg hchi2_nonneg
    have hden_ge : 2 * Real.sqrt (197 / 198) ≤ 2 * Real.sqrt (1 - 1 / (22 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) two_pos.le
    have hden_lo_pos : 0 < 2 * Real.sqrt (197 / 198) := by positivity
    have hrhs_prod_nonneg :
        0 ≤ (Real.sqrt (1 - t9) / (1 - 2 * t9)) * (1 / 66 + 10 * (1 / 12 : ℝ) ^ 2 + f9) :=
      mul_nonneg hchi2_nonneg (by dsimp [f9]; positivity)
    have hquot_le :
        chiFn (1 / (22 * (n : ℝ))) ((1 / 12 : ℝ) ^ 2 + fTau n (1 / (22 * (n : ℝ))) (1 / 12)) *
            (1 / (22 * (n : ℝ)) * Real.sqrt n + 10 * (1 / 12 : ℝ) ^ 2 +
              fTau n (1 / (22 * (n : ℝ))) (1 / 12)) /
            (2 * Real.sqrt (1 - 1 / (22 * (n : ℝ)))) ≤
          (Real.sqrt (1 - t9) / (1 - 2 * t9)) * (1 / 66 + 10 * (1 / 12 : ℝ) ^ 2 + f9) /
            (2 * Real.sqrt (197 / 198)) :=
      div_le_div₀ hrhs_prod_nonneg hprod_le hden_lo_pos hden_ge
    refine hquot_le.trans ?_
    refine sqrt_prod_div_le_one_twelfth ?_ ?_ ?_ ?_
    · dsimp [t9, f9]; norm_num
    · dsimp [t9, f9]; norm_num
    · norm_num
    · dsimp [t9, f9]; norm_num

/-- For all `n ≥ 4`, with `τ = 1 / 12` and `θ = 1 / (22 n)`, the energy bound satisfies
`τ² + fTau n θ τ < (1 - θ) / 2`. -/
theorem tau_sq_add_fTau_lt_half {n : ℕ} (hn : 4 ≤ n) :
    (1 / 12 : ℝ) ^ 2 + fTau n (1 / (22 * (n : ℝ))) (1 / 12) <
      (1 - 1 / (22 * (n : ℝ))) / 2 := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ_le : 1 / (22 * (n : ℝ)) ≤ 1 / 88 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hf_le := fTau_le_of_four_le hn
  have hnum : (1 / 12 : ℝ) ^ 2 + ((85 / 528 : ℝ) ^ 2 + (85 / 528 + 2 * (1 / 12)) ^ 2) / 2 <
      (1 - 1 / (88 : ℝ)) / 2 := by norm_num
  linarith

/-- For all `n ≥ 4`, the refined upper-bound function with parallelogram coefficient `8` satisfies
`refinedYTau n (1 / (22 n)) (1 / 12) < 1 / 12`. -/
theorem refinedYTau_lt_one_twelfth {n : ℕ} (hn : 4 ≤ n) :
    refinedYTau n (1 / (22 * (n : ℝ))) (1 / 12) < 1 / 12 := by
  rw [refinedYTau_def]
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hs2 : (2 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith)
  have hθ_pos : 0 < 1 / (22 * (n : ℝ)) := by positivity
  have hθ_le : 1 / (22 * (n : ℝ)) ≤ 1 / 88 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hθ_lt1 : 1 / (22 * (n : ℝ)) < 1 := by linarith
  let f4 : ℝ := ((85 / 528 : ℝ) ^ 2 + (85 / 528 + 2 * (1 / 12)) ^ 2) / 2
  let t4 : ℝ := (1 / 12 : ℝ) ^ 2 + f4
  have hf_le : fTau n (1 / (22 * (n : ℝ))) (1 / 12) ≤ f4 := fTau_le_of_four_le hn
  have ht4_lt : t4 < (1 - 1 / (22 * (n : ℝ))) / 2 := by
    have : t4 < (1 - 1 / (88 : ℝ)) / 2 := by dsimp [t4, f4]; norm_num
    linarith
  have hchi_le1 : chiFn (1 / (22 * (n : ℝ)))
        ((1 / 12 : ℝ) ^ 2 + fTau n (1 / (22 * (n : ℝ))) (1 / 12)) ≤
      chiFn (1 / (22 * (n : ℝ))) t4 :=
    chiFn_mono hθ_pos.le hθ_lt1 (by linarith) ht4_lt
  have hchi_le2 : chiFn (1 / (22 * (n : ℝ))) t4 ≤ Real.sqrt (1 - t4) / (1 - 2 * t4) := by
    rw [chiFn_def]
    have hden_pos : 0 < 1 - 2 * t4 := by dsimp [t4, f4]; norm_num
    have hden_le : 1 - 2 * t4 ≤ 2 * (1 - t4) - (1 - 1 / (22 * (n : ℝ))) := by linarith
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hden_pos hden_le
  have hchi_le := hchi_le1.trans hchi_le2
  have hθ_sqrt_eq : 1 / (22 * (n : ℝ)) * Real.sqrt n = 1 / (22 * Real.sqrt n) := by
    have hs_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hs_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp; linear_combination hs_sq
  have hnum_le : 1 / (22 * (n : ℝ)) * Real.sqrt n + 8 * (1 / 12 : ℝ) ^ 2 +
        fTau n (1 / (22 * (n : ℝ))) (1 / 12) ≤
      1 / 44 + 8 * (1 / 12 : ℝ) ^ 2 + f4 := by
    rw [hθ_sqrt_eq]
    have h1 : 1 / (22 * Real.sqrt n) ≤ 1 / 44 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    linarith
  have hnum_nonneg : 0 ≤ 1 / (22 * (n : ℝ)) * Real.sqrt n + 8 * (1 / 12 : ℝ) ^ 2 +
      fTau n (1 / (22 * (n : ℝ))) (1 / 12) :=
    add_nonneg (add_nonneg (by positivity) (by positivity)) (fTau_nonneg _ _ _)
  have hchi2_nonneg : 0 ≤ Real.sqrt (1 - t4) / (1 - 2 * t4) := by
    have hden_pos : 0 < 1 - 2 * t4 := by dsimp [t4, f4]; norm_num
    exact div_nonneg (Real.sqrt_nonneg _) hden_pos.le
  have hprod_le :
      chiFn (1 / (22 * (n : ℝ))) ((1 / 12 : ℝ) ^ 2 + fTau n (1 / (22 * (n : ℝ))) (1 / 12)) *
        (1 / (22 * (n : ℝ)) * Real.sqrt n + 8 * (1 / 12 : ℝ) ^ 2 +
          fTau n (1 / (22 * (n : ℝ))) (1 / 12)) ≤
      (Real.sqrt (1 - t4) / (1 - 2 * t4)) * (1 / 44 + 8 * (1 / 12 : ℝ) ^ 2 + f4) :=
    mul_le_mul hchi_le hnum_le hnum_nonneg hchi2_nonneg
  have hden_ge : 2 * Real.sqrt (87 / 88) ≤ 2 * Real.sqrt (1 - 1 / (22 * (n : ℝ))) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) two_pos.le
  have hden_lo_pos : 0 < 2 * Real.sqrt (87 / 88) := by positivity
  have hrhs_prod_nonneg :
      0 ≤ (Real.sqrt (1 - t4) / (1 - 2 * t4)) * (1 / 44 + 8 * (1 / 12 : ℝ) ^ 2 + f4) :=
    mul_nonneg hchi2_nonneg (by dsimp [f4]; positivity)
  have hquot_le :
      chiFn (1 / (22 * (n : ℝ))) ((1 / 12 : ℝ) ^ 2 + fTau n (1 / (22 * (n : ℝ))) (1 / 12)) *
          (1 / (22 * (n : ℝ)) * Real.sqrt n + 8 * (1 / 12 : ℝ) ^ 2 +
            fTau n (1 / (22 * (n : ℝ))) (1 / 12)) /
          (2 * Real.sqrt (1 - 1 / (22 * (n : ℝ)))) ≤
        (Real.sqrt (1 - t4) / (1 - 2 * t4)) * (1 / 44 + 8 * (1 / 12 : ℝ) ^ 2 + f4) /
          (2 * Real.sqrt (87 / 88)) :=
    div_le_div₀ hrhs_prod_nonneg hprod_le hden_lo_pos hden_ge
  refine hquot_le.trans_lt ?_
  refine sqrt_prod_div_lt_one_twelfth ?_ ?_ ?_ ?_
  · dsimp [t4, f4]; norm_num
  · dsimp [t4, f4]; norm_num
  · norm_num
  · dsimp [t4, f4]; norm_num

/-- Neighborhood and feasibility preservation under a full-Newton step with `θ = 1 / (22 n)` and
`τ = 1 / 12` for all `n ≥ 4`. -/
theorem fullNewtonIterate_preserves_nbhd [Fintype m] [Fintype n]
    (hn : 4 ≤ Fintype.card n) {A : Matrix m n ℝ} {b : m → ℝ} {c xStar : n → ℝ}
    {yStar : m → ℝ} {sStar : n → ℝ} {ξ ν μ : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (hA : A.HasFullRowRank) (hξ : 0 < ξ)
    (hxStar : LinearProgramming.IsPrimalOptimal A b c xStar)
    (hdStar : IsDualSlackOptimal A b c yStar sStar)
    (hbox : ‖(xStar, sStar)‖ ≤ ξ)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hμ : μ = ν * ξ ^ 2)
    (hxFeas : LinearProgramming.IsStrictPrimalFeasible A (perturbedB A b ξ ν) x)
    (hdFeas : IsStrictDualSlackFeasible A (perturbedC c ξ ν) y s)
    (hv : ∀ j, 1 / Real.sqrt 2 < scaledV x s μ j)
    (hprox : proximity (scaledV x s μ) ≤ 1 / 12) :
    let θ := 1 / (22 * (Fintype.card n : ℝ))
    let νPlus := (1 - θ) * ν
    let μPlus := (1 - θ) * μ
    let nxt := fullNewtonIterate A x y s (rB0 A b ξ) (rC0 c ξ) θ ν μ
    LinearProgramming.IsStrictPrimalFeasible A (perturbedB A b ξ νPlus) nxt.1 ∧
      IsStrictDualSlackFeasible A (perturbedC c ξ νPlus) nxt.2.1 nxt.2.2 ∧
      (∀ j, 1 / Real.sqrt 2 < scaledV nxt.1 nxt.2.2 μPlus j) ∧
      proximity (scaledV nxt.1 nxt.2.2 μPlus) ≤ 1 / 12 := by
  intro θ νPlus μPlus nxt
  have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num : 0 < 4) hn
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by
    have hn4 : (4 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hn
    dsimp [θ]; rw [div_lt_one (by positivity)]; linarith
  have hμ_pos : 0 < μ := by rw [hμ]; positivity
  let step := newtonStep A x s (rB0 A b ξ) (rC0 c ξ) θ ν μ
  let dx := step.1
  let dy := step.2.1
  let ds := step.2.2
  have hstep : IsNewtonStep A x s (rB0 A b ξ) (rC0 c ξ) θ ν μ dx dy ds :=
    newtonStep_spec hA hxFeas.pos hdFeas.pos hμ_pos (rB0 A b ξ) (rC0 c ξ) θ ν
  let v := scaledV x s μ
  let dxS := fun j ↦ v j * dx j / x j
  let dsS := fun j ↦ v j * ds j / s j
  have homega : omegaVal dxS dsS ≤ fTau (Fintype.card n) θ (1 / 12) :=
    omegaVal_le_fTau hA hξ hθ0 hν0 hν1 hμ hxStar hdStar hbox hxFeas hdFeas hstep hv hprox
      (by norm_num)
  have hprox_sq : proximity v ^ 2 ≤ (1 / 12 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [proximity_nonneg v]) hprox
  have hlt_half := tau_sq_add_fTau_lt_half hn
  have hbound : proximity v ^ 2 + omegaVal dxS dsS < (1 - θ) / 2 := by
    change proximity v ^ 2 + omegaVal dxS dsS < (1 - 1 / (22 * (Fintype.card n : ℝ))) / 2
    linarith
  have hbound1 : proximity v ^ 2 + omegaVal dxS dsS < 1 := by linarith
  have hstrict := nextIterate_strictFeasible hxFeas.pos hdFeas.pos hμ_pos hv hstep hbound1
  have hnxt1 : nxt.1 = x + dx := fullNewtonIterate_fst A x y s (rB0 A b ξ) (rC0 c ξ) θ ν μ
  have hnxt2 : nxt.2.1 = y + dy :=
    fullNewtonIterate_snd_fst A x y s (rB0 A b ξ) (rC0 c ξ) θ ν μ
  have hnxt3 : nxt.2.2 = s + ds :=
    fullNewtonIterate_snd_snd A x y s (rB0 A b ξ) (rC0 c ξ) θ ν μ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnxt1, LinearProgramming.isStrictPrimalFeasible_iff, mulVec_eq_perturbedB_iff]
    refine ⟨nextIterate_primalResidual_eq hstep (mulVec_eq_perturbedB_iff.mp hxFeas.mulVec_eq),
      fun j ↦ (hstrict j).1⟩
  · rw [hnxt2, hnxt3, isStrictDualSlackFeasible_iff, dual_eq_perturbedC_iff]
    refine ⟨nextIterate_dualResidual_eq hstep (dual_eq_perturbedC_iff.mp hdFeas.eq_c),
      fun j ↦ (hstrict j).2⟩
  · intro j
    rw [hnxt1, hnxt3]
    exact inv_sqrt_two_lt_nextScaledV hθ0 hθ1 hxFeas.pos hdFeas.pos hμ_pos hv hstep hbound j
  · rw [hnxt1, hnxt3]
    have hnext_le := proximity_next_le_eight hθ0 hθ1 hxFeas.pos hdFeas.pos hμ_pos hv hstep hbound
    have hrewrite :
        Real.sqrt (1 - proximity v ^ 2 - omegaVal dxS dsS) *
            (θ * Real.sqrt (Fintype.card n) + 8 * proximity v ^ 2 + omegaVal dxS dsS) /
            (2 * Real.sqrt (1 - θ) *
              (2 * (1 - proximity v ^ 2 - omegaVal dxS dsS) - (1 - θ))) =
          chiFn θ (proximity v ^ 2 + omegaVal dxS dsS) *
            (θ * Real.sqrt (Fintype.card n) + 8 * proximity v ^ 2 + omegaVal dxS dsS) /
            (2 * Real.sqrt (1 - θ)) := by
      rw [chiFn_def, show 1 - (proximity v ^ 2 + omegaVal dxS dsS) =
          1 - proximity v ^ 2 - omegaVal dxS dsS by ring]
      have hdenA : 2 * Real.sqrt (1 - θ) ≠ 0 :=
        (mul_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr hθ1))).ne'
      have hdenB : 2 * (1 - proximity v ^ 2 - omegaVal dxS dsS) - (1 - θ) ≠ 0 := by linarith
      field_simp
    have hchi_le : chiFn θ (proximity v ^ 2 + omegaVal dxS dsS) ≤
        chiFn θ ((1 / 12 : ℝ) ^ 2 + fTau (Fintype.card n) θ (1 / 12)) :=
      chiFn_mono hθ0 hθ1 (add_le_add hprox_sq homega) hlt_half
    have hnum_le : θ * Real.sqrt (Fintype.card n) + 8 * proximity v ^ 2 + omegaVal dxS dsS ≤
        θ * Real.sqrt (Fintype.card n) + 8 * (1 / 12 : ℝ) ^ 2 + fTau (Fintype.card n) θ (1 / 12) :=
      by linarith
    have hnum_nonneg : 0 ≤
        θ * Real.sqrt (Fintype.card n) + 8 * proximity v ^ 2 + omegaVal dxS dsS :=
      add_nonneg (add_nonneg (by positivity) (by positivity)) (omegaVal_nonneg _ _)
    have hprod_le :
        chiFn θ (proximity v ^ 2 + omegaVal dxS dsS) *
            (θ * Real.sqrt (Fintype.card n) + 8 * proximity v ^ 2 + omegaVal dxS dsS) ≤
          chiFn θ ((1 / 12 : ℝ) ^ 2 + fTau (Fintype.card n) θ (1 / 12)) *
            (θ * Real.sqrt (Fintype.card n) + 8 * (1 / 12 : ℝ) ^ 2 +
              fTau (Fintype.card n) θ (1 / 12)) :=
      mul_le_mul hchi_le hnum_le hnum_nonneg (chiFn_nonneg hθ0 hlt_half)
    have hden_pos : 0 < 2 * Real.sqrt (1 - θ) :=
      mul_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr hθ1))
    have hquot_le :
        chiFn θ (proximity v ^ 2 + omegaVal dxS dsS) *
            (θ * Real.sqrt (Fintype.card n) + 8 * proximity v ^ 2 + omegaVal dxS dsS) /
            (2 * Real.sqrt (1 - θ)) ≤
          refinedYTau (Fintype.card n) θ (1 / 12) := by
      rw [refinedYTau_def]
      exact div_le_div_of_nonneg_right hprod_le hden_pos.le
    exact hnext_le.trans (hrewrite.symm ▸ hquot_le.trans (refinedYTau_lt_one_twelfth hn).le)

end ParameterSelection

/-! ### 3. Concrete `Fin 4` Non-Vacuity Witness -/

section Witnesses

/-- Concrete `Fin 4` witness verifying that all hypotheses of `fullNewtonIterate_preserves_nbhd`
and `vecNorm_orthoMeetPoint_le_div_inf` are jointly satisfiable on a non-degenerate instance, and
that one full-Newton step preserves strict perturbed feasibility and `δ(v_+) ≤ 1 / 12`. -/
theorem exists_fullNewtonIterate_preserves_nbhd_fin4 :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 4 → ℝ) (c xStar : Fin 4 → ℝ)
      (yStar : Fin 4 → ℝ) (sStar : Fin 4 → ℝ) (ξ : ℝ),
      A.HasFullRowRank ∧ 0 < ξ ∧
      LinearProgramming.IsPrimalOptimal A b c xStar ∧
      IsDualSlackOptimal A b c yStar sStar ∧
      ‖(xStar, sStar)‖ ≤ ξ ∧
      LinearProgramming.IsStrictPrimalFeasible A (perturbedB A b ξ 1) (initX ξ) ∧
      IsStrictDualSlackFeasible A (perturbedC c ξ 1) initY (initS ξ) ∧
      (∀ j, 1 / Real.sqrt 2 <
        scaledV (initX ξ : Fin 4 → ℝ) (initS ξ : Fin 4 → ℝ) (1 * ξ ^ 2) j) ∧
      proximity (scaledV (initX ξ : Fin 4 → ℝ) (initS ξ : Fin 4 → ℝ) (1 * ξ ^ 2)) ≤ 1 / 12 ∧
      let θ := 1 / (22 * (Fintype.card (Fin 4) : ℝ))
      let nxt := fullNewtonIterate A (initX ξ : Fin 4 → ℝ) (initY : Fin 4 → ℝ)
        (initS ξ : Fin 4 → ℝ) (rB0 A b ξ) (rC0 c ξ) θ 1 (1 * ξ ^ 2)
      proximity (scaledV nxt.1 nxt.2.2 ((1 - θ) * (1 * ξ ^ 2))) ≤ 1 / 12 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := 1
  let b : Fin 4 → ℝ := fun j ↦ if (j : ℕ) < 2 then 1 else 0
  let c : Fin 4 → ℝ := fun j ↦ if (j : ℕ) < 2 then 0 else 1
  let xStar : Fin 4 → ℝ := b
  let yStar : Fin 4 → ℝ := 0
  let sStar : Fin 4 → ℝ := c
  let ξ : ℝ := 2
  have hA : A.HasFullRowRank :=
    Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦ ⟨y, Matrix.one_mulVec y⟩
  have hξ : (0 : ℝ) < ξ := by norm_num [ξ]
  have hxFeas0 : LinearProgramming.IsPrimalFeasible A b xStar := by
    rw [LinearProgramming.isPrimalFeasible_iff]
    refine ⟨by simp [A, xStar], fun j ↦ ?_⟩
    dsimp [xStar, b]; split_ifs <;> norm_num
  have hsFeas0 : IsDualSlackFeasible A c yStar sStar := by
    rw [isDualSlackFeasible_iff]
    refine ⟨by simp [A, yStar, sStar], fun j ↦ ?_⟩
    dsimp [sStar, c]; split_ifs <;> norm_num
  have hcs0 : ∀ j, LinearProgramming.dualSlack A c yStar j * xStar j = 0 := fun j ↦ by
    rw [LinearProgramming.dualSlack_apply]
    simp only [A, yStar, Matrix.transpose_one, Matrix.one_mulVec, Pi.zero_apply, sub_zero]
    dsimp [c, xStar, b]; split_ifs <;> norm_num
  have hxOpt : LinearProgramming.IsPrimalOptimal A b c xStar :=
    LinearProgramming.isPrimalOptimal_of_complementary_slackness hxFeas0
      (isDualSlackFeasible_iff_isDualFeasible.mp hsFeas0).2 hcs0
  have hdOpt : IsDualSlackOptimal A b c yStar sStar :=
    isDualSlackOptimal_iff_isDualOptimal.mpr
      ⟨(isDualSlackFeasible_iff_isDualFeasible.mp hsFeas0).1,
        LinearProgramming.isDualOptimal_of_complementary_slackness hxFeas0
          (isDualSlackFeasible_iff_isDualFeasible.mp hsFeas0).2 hcs0⟩
  have hbox : ‖(xStar, sStar)‖ ≤ ξ := by
    rw [norm_pair_le_iff_box hξ.le hxFeas0 hsFeas0]
    refine ⟨fun j ↦ ⟨hxFeas0.nonneg j, ?_⟩, fun j ↦ ⟨hsFeas0.nonneg j, ?_⟩⟩
    · dsimp [xStar, b, ξ]; split_ifs <;> norm_num
    · dsimp [sStar, c, ξ]; split_ifs <;> norm_num
  have hxStrict := isStrictPrimalFeasible_initX_perturbed_one A b hξ
  have hdStrict := isStrictDualSlackFeasible_init_perturbed_one A c hξ
  have hv_one : scaledV (initX ξ : Fin 4 → ℝ) (initS ξ : Fin 4 → ℝ) (1 * ξ ^ 2) =
      (1 : Fin 4 → ℝ) := by
    ext j
    simp only [scaledV_apply, initX_apply, initS_apply, Pi.one_apply]
    rw [show ξ * ξ / (1 * ξ ^ 2) = 1 by dsimp [ξ]; norm_num, Real.sqrt_one]
  have hv : ∀ j, 1 / Real.sqrt 2 <
      scaledV (initX ξ : Fin 4 → ℝ) (initS ξ : Fin 4 → ℝ) (1 * ξ ^ 2) j := fun j ↦ by
    rw [hv_one, Pi.one_apply, div_lt_one (Real.sqrt_pos.mpr two_pos)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hprox :
      proximity (scaledV (initX ξ : Fin 4 → ℝ) (initS ξ : Fin 4 → ℝ) (1 * ξ ^ 2)) ≤ 1 / 12 := by
    rw [hv_one, proximity_one]; norm_num
  have hpres := fullNewtonIterate_preserves_nbhd (by decide : 4 ≤ Fintype.card (Fin 4))
    hA hξ hxOpt hdOpt hbox zero_lt_one le_rfl rfl hxStrict hdStrict hv hprox
  exact ⟨A, b, c, xStar, yStar, sStar, ξ, hA, hξ, hxOpt, hdOpt, hbox, hxStrict, hdStrict,
    hv, hprox, hpres.2.2.2⟩

end Witnesses

end Papers.arxiv_2102_07223
