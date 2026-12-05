module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizhum Rahman, Robert Marangell, Dietmar
   Oelz, "Classification and stability analysis of polarising and depolarising travelling wave
   solutions for a model of collective cell migration", arXiv:2103.00756v1,
   https://arxiv.org/abs/2103.00756, DOI: https://doi.org/10.1016/j.amc.2022.126954. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00756.EvansStabilityS1
public import Papers.arxiv_2103_00756.HalfLineUniquenessS2
public import Papers.arxiv_2103_00756.TranslationalModeS2

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Contour.StarConvex

/-!
# Point-Spectrum Characterizations and Argument Principle Stability Theorems for Wave S2

This module formalizes under standard Lean axioms the open-half-line + interface-jump Evans ODE
eigenmode predicate for the colliding-sheet polarisation wave S2 (`1 < speedS2 α κ`), its
realization at `ζ = 0` by `translationalModeS2`, the two-way $L^2(\mathbb{R})$ and bounded
eigenmode point-spectrum characterizations of `evansFunctionS2` on `{ζ : ℂ | 0 < ζ.re}`, and the
Argument Principle simple-root isolation theorem on $C_1$ (`Fig. 13`) together with the
point-spectrum nonexistence theorem on $C_2$ (`Fig. 14`) from Nizhum Rahman, Robert Marangell,
and Dietmar Oelz, *Classification and stability analysis of polarising and depolarising travelling
wave solutions for a model of collective cell migration* (`arXiv:2103.00756v1`), Appendix B.

## Main declarations

- **Half-line S2 eigenmode predicate, translational zero mode, and glued eigenmode**:
  `IsSmoothHalfLineEigenmodeS2`, `isSmoothHalfLineEigenmodeS2_def`,
  `isSmoothHalfLineEigenmodeS2_translationalModeS2`, `gluedEigenmodeS2`, `gluedEigenmodeS2_def`.
- **Two-way point-spectrum characterizations for `evansFunctionS2` (`0 < ζ.re`)**:
  `evansFunctionS2_eq_zero_iff_mem_span`,
  `evansFunctionS2_eq_zero_iff_exists_memLp_eigenmode`,
  `evansFunctionS2_eq_zero_iff_exists_bdd_eigenmode`.
- **Argument Principle zero-counting and spectral stability theorems ($C_1$ and $C_2$)**:
  `evansFunctionS2_contourC1_simple_unique_zero`,
  `evansFunctionS2_contourC2_no_eigenmode`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2103.00756v1`):
- Appendix B (``, `lines 762–848, 864–878`, ``,
  `Fig. 13` ``, `Fig. 14` ``): glued eigenfunction construction
  across $z = 0$, two-way equivalence between zeros of `evansFunctionS2` and nontrivial
  $L^2$/bounded eigenmodes on $\mathrm{Re}(\zeta) > 0$, simple-root isolation at $\zeta = 0$ on
  $C_1$, and point-spectrum absence on $C_2$.

## Formalization Notes

None in the Argument Principle zero-counting arguments (see `HalfLineModesS2` and
`TranslationalModeS2` for the sign discrepancy in `\eqref{equ_XY_2}`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Interval Matrix Matrix.Norms.Operator Real

namespace Papers.arxiv_2103_00756

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### 1. Smooth Half-Line Eigenmode Predicate and Glued Eigenmode for Wave S2 -/

/-- Genuine open-half-line + distributional jump eigenmode predicate for the linearised S2 system
at spectral parameter $\zeta \in \mathbb{C}$ (`Appendix B`, `lines 762–848`):
1. On $(-\infty, 0)$, $y'(z) = \mathrm{constDensityMatrix}(\alpha, s_2, \kappa, \zeta, z) *ᵥ y(z)$;
2. On $(0, +\infty)$, $y'(z) = A_{\mathrm{S2},+}(z, \zeta) *ᵥ y(z)$;
3. The one-sided limits $y^-$ at $0^-$ and $y^+$ at $0^+$ exist and satisfy $y^-_2 = y^+_2$
   (continuity of $\delta a$ across $z = 0$) and the distributional jump condition
   $y^+ - y^- = \mathrm{jumpVector}(s_2, \kappa, R_2(0), A_2'(0), y^+_2)$. -/
def IsSmoothHalfLineEigenmodeS2 (α κ : ℝ) (ζ : ℂ) (y : ℝ → Fin 3 → ℂ) : Prop :=
  (∀ z < 0, HasDerivAt y (constDensityMatrix α (speedS2 α κ) κ ζ z *ᵥ y z) z) ∧
  (∀ z > 0, HasDerivAt y (evansGeneratorS2Pos α κ ζ z *ᵥ y z) z) ∧
  ∃ y_minus y_plus : Fin 3 → ℂ,
    Tendsto y (𝓝[<] 0) (𝓝 y_minus) ∧
    Tendsto y (𝓝[>] 0) (𝓝 y_plus) ∧
    y_minus 2 = y_plus 2 ∧
    y_plus - y_minus =
      jumpVector (speedS2 α κ) κ (densityS2 α κ 0) (deriv (polarityS2 α κ) 0) (y_plus 2)

/-- Definitional unfolding of `IsSmoothHalfLineEigenmodeS2`. -/
theorem isSmoothHalfLineEigenmodeS2_def (α κ : ℝ) (ζ : ℂ) (y : ℝ → Fin 3 → ℂ) :
    IsSmoothHalfLineEigenmodeS2 α κ ζ y ↔
      (∀ z < 0, HasDerivAt y (constDensityMatrix α (speedS2 α κ) κ ζ z *ᵥ y z) z) ∧
      (∀ z > 0, HasDerivAt y (evansGeneratorS2Pos α κ ζ z *ᵥ y z) z) ∧
      ∃ y_minus y_plus : Fin 3 → ℂ,
        Tendsto y (𝓝[<] 0) (𝓝 y_minus) ∧
        Tendsto y (𝓝[>] 0) (𝓝 y_plus) ∧
        y_minus 2 = y_plus 2 ∧
        y_plus - y_minus =
          jumpVector (speedS2 α κ) κ (densityS2 α κ 0) (deriv (polarityS2 α κ) 0) (y_plus 2) :=
  Iff.rfl

/-- `translationalModeS2 α κ` satisfies `IsSmoothHalfLineEigenmodeS2 α κ 0` whenever
$\alpha \in (0, 1)$, $\kappa > 0$, and $1 < s_2(\alpha, \kappa)$. -/
theorem isSmoothHalfLineEigenmodeS2_translationalModeS2 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) :
    IsSmoothHalfLineEigenmodeS2 α κ 0 (translationalModeS2 α κ) := by
  obtain ⟨hleft, hright, hjump⟩ := translationalModeS2_jump hα₀ hα₁ hκ hs₂
  rw [isSmoothHalfLineEigenmodeS2_def]
  refine ⟨fun z hz ↦ hasDerivAt_translationalModeS2_neg hκ hs₂ hz,
    fun z hz ↦ hasDerivAt_translationalModeS2_pos hα₀ hα₁ hκ hs₂ hz,
    ![0, 0, (((α - 1) / (speedS2 α κ - 1) : ℝ) : ℂ)], translationalModeS2 α κ 0,
    hleft, hright, ?_, hjump⟩
  have h2 := congrFun hjump 2
  rw [Pi.sub_apply, jumpVector_def] at h2
  simp only [Fin.isValue, Pi.smul_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    smul_eq_mul, mul_zero] at h2
  exact (sub_eq_zero.mp h2).symm

/-- Glued S2 eigenmode constructed from `negHalfLineSolS2` on $(-\infty, 0)$ and `evansModePosS2`
on $[0, \infty)$. -/
noncomputable def gluedEigenmodeS2 (α κ : ℝ) (ζ C₁ C₂ c_pos : ℂ) (z : ℝ) : Fin 3 → ℂ :=
  if z < 0 then negHalfLineSolS2 α (speedS2 α κ) κ ζ C₁ C₂ z
  else c_pos • evansModePosS2 α κ ζ z

/-- Definitional unfolding of `gluedEigenmodeS2`. -/
theorem gluedEigenmodeS2_def (α κ : ℝ) (ζ C₁ C₂ c_pos : ℂ) (z : ℝ) :
    gluedEigenmodeS2 α κ ζ C₁ C₂ c_pos z =
      if z < 0 then negHalfLineSolS2 α (speedS2 α κ) κ ζ C₁ C₂ z
      else c_pos • evansModePosS2 α κ ζ z := by rfl

private theorem isSmoothHalfLineEigenmodeS2_glued {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) {ζ C₁ C₂ c_pos : ℂ}
    (hmatch : c_pos • evansVecXPlusS2 α κ ζ =
      C₁ • evansVecXMinusS2 α (speedS2 α κ) κ + C₂ • evansVecYMinusS2 (speedS2 α κ) κ ζ) :
    IsSmoothHalfLineEigenmodeS2 α κ ζ (gluedEigenmodeS2 α κ ζ C₁ C₂ c_pos) := by
  set s := speedS2 α κ
  have hs0 : s ≠ 0 := (zero_lt_one.trans hs₂).ne'
  have hs1 : s ≠ 1 := hs₂.ne'
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, negHalfLineSolS2 α s κ ζ C₁ C₂ 0,
    c_pos • evansVecXPlusS2 α κ ζ, ?_, ?_, ?_, ?_⟩
  · have hev : gluedEigenmodeS2 α κ ζ C₁ C₂ c_pos =ᶠ[𝓝 z] negHalfLineSolS2 α s κ ζ C₁ C₂ := by
      filter_upwards [Iio_mem_nhds hz] with u (hu : u < 0); exact ite_eq_left hu
    have hd := hasDerivAt_negHalfLineSolS2 (α := α) hs0 hs1 hκ.ne' ζ C₁ C₂ z
    rw [← show gluedEigenmodeS2 α κ ζ C₁ C₂ c_pos z = negHalfLineSolS2 α s κ ζ C₁ C₂ z from
      ite_eq_left hz] at hd
    exact hd.congr_of_eventuallyEq hev
  · have hev : gluedEigenmodeS2 α κ ζ C₁ C₂ c_pos =ᶠ[𝓝 z]
        fun u ↦ c_pos • evansModePosS2 α κ ζ u := by
      filter_upwards [Ioi_mem_nhds hz] with u (hu : 0 < u); exact ite_eq_right (not_lt.mpr hu.le)
    have hd := (hasDerivAt_evansModePosS2 hκ hs₂ ζ z).const_smul c_pos
    rw [← Matrix.mulVec_smul, ← show gluedEigenmodeS2 α κ ζ C₁ C₂ c_pos z =
      c_pos • evansModePosS2 α κ ζ z from ite_eq_right (not_lt.mpr hz.le)] at hd
    exact hd.congr_of_eventuallyEq hev
  · have hc : Tendsto (negHalfLineSolS2 α s κ ζ C₁ C₂) (𝓝[<] 0)
        (𝓝 (negHalfLineSolS2 α s κ ζ C₁ C₂ 0)) :=
      (hasDerivAt_negHalfLineSolS2 (α := α) hs0 hs1 hκ.ne' ζ C₁ C₂ 0
        |>.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0); exact (ite_eq_left hu).symm
  · have hc : Tendsto (fun u ↦ c_pos • evansModePosS2 α κ ζ u) (𝓝[>] 0)
        (𝓝 (c_pos • evansVecXPlusS2 α κ ζ)) := by
      rw [evansVecXPlusS2_def]
      exact ((hasDerivAt_evansModePosS2 hκ hs₂ ζ 0).continuousAt.tendsto.const_smul
        c_pos).mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    exact (ite_eq_right (not_lt.mpr hu.le)).symm
  · have h2 := congrFun hmatch 2
    rw [evansVecXMinusS2_def, evansVecYMinusS2_def] at h2
    simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, smul_eq_mul, mul_one, mul_zero, add_zero] at h2
    rw [negHalfLineSolS2_zero, Pi.smul_apply, smul_eq_mul, ← h2]
    simp
  · have hp2 : (c_pos • evansVecXPlusS2 α κ ζ) 2 = C₁ := by
      have h2 := congrFun hmatch 2
      rw [evansVecXMinusS2_def, evansVecYMinusS2_def] at h2
      simpa using h2
    rw [hp2, densityS2_zero hs₂, deriv_polarityS2_zero hα₀ hα₁ hκ hs₂, hmatch]
    have hjump := negHalfLineSolS2_add_jumpVector_eq hα₁ hs₂ hκ ζ C₁ C₂
    ext i
    have hi := congrFun hjump i
    dsimp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linear_combination -hi

/-! ### 2. Two-Way Point-Spectrum Characterizations for Wave S2 (`0 < ζ.re`) -/

/-- Linear-algebraic span characterization of `evansFunctionS2`: for $\zeta \ne 0$,
`evansFunctionS2 α κ ζ = 0` holds if and only if `evansVecXPlusS2 α κ ζ` lies in the complex linear
span of `evansVecXMinusS2 α (speedS2 α κ) κ` and `evansVecYMinusS2 (speedS2 α κ) κ ζ`. -/
theorem evansFunctionS2_eq_zero_iff_mem_span {α κ : ℝ} {ζ : ℂ} (hζ : ζ ≠ 0) :
    evansFunctionS2 α κ ζ = 0 ↔
      ∃ C₁ C₂ : ℂ,
        evansVecXPlusS2 α κ ζ =
          C₁ • evansVecXMinusS2 α (speedS2 α κ) κ +
            C₂ • evansVecYMinusS2 (speedS2 α κ) κ ζ := by
  rw [evansFunctionS2_def, det_evansColsS2_eq_zero_iff_mem_span hζ]

private theorem continuous_mulVec_three :
    Continuous (fun p : Matrix (Fin 3) (Fin 3) ℂ × (Fin 3 → ℂ) ↦ p.1 *ᵥ p.2) := by
  rw [continuous_pi_iff]
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h_entry : ∀ j : Fin 3,
      Continuous (fun p : Matrix (Fin 3) (Fin 3) ℂ × (Fin 3 → ℂ) ↦ p.1 i j) := fun j ↦ by
    let t0 := (inferInstance : TopologicalSpace (Matrix (Fin 3) (Fin 3) ℂ))
    have h1 : @Continuous (Matrix (Fin 3) (Fin 3) ℂ) ℂ t0 _ (fun M ↦ M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    have h1' : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M i j) := by
      simpa [t0, Matrix.linftyOpTopologicalSpace_eq] using h1
    exact h1'.comp continuous_fst
  exact (((h_entry 0).mul ((continuous_apply 0).comp continuous_snd)).add
    ((h_entry 1).mul ((continuous_apply 1).comp continuous_snd))).add
    ((h_entry 2).mul ((continuous_apply 2).comp continuous_snd))

private theorem extend_halfLine_Ici {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ} (hA : Continuous A)
    {y : ℝ → Fin 3 → ℂ} {y_plus : Fin 3 → ℂ}
    (hy_deriv : ∀ z > 0, HasDerivAt y (A z *ᵥ y z) z)
    (hy_lim : Tendsto y (𝓝[>] 0) (𝓝 y_plus)) :
    ∀ z ≥ 0, HasDerivWithinAt (fun u ↦ if 0 < u then y u else y_plus)
      (A z *ᵥ (if 0 < z then y z else y_plus)) (Set.Ici 0) z := by
  set Y_pos : ℝ → Fin 3 → ℂ := fun u ↦ if 0 < u then y u else y_plus
  intro z hz
  rcases lt_or_eq_of_le hz with hgt | rfl
  · have hev : Y_pos =ᶠ[𝓝 z] y := by
      filter_upwards [Ioi_mem_nhds hgt] with u (hu : 0 < u); exact ite_eq_left hu
    rw [ite_eq_left hgt]
    exact ((hy_deriv z hgt).congr_of_eventuallyEq hev).hasDerivWithinAt
  · have hdiff_Ioi : DifferentiableOn ℝ Y_pos (Set.Ioi 0) := fun u (hu : 0 < u) ↦ by
      have hev : Y_pos =ᶠ[𝓝 u] y := by
        filter_upwards [Ioi_mem_nhds hu] with x (hx : 0 < x); exact ite_eq_left hx
      exact ((hy_deriv u hu).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
    have hcont_0 : ContinuousWithinAt Y_pos (Set.Ioi 0) 0 := by
      rw [ContinuousWithinAt, show Y_pos 0 = y_plus from ite_eq_right (lt_irrefl 0)]
      exact hy_lim.congr' (by
        filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u); exact (ite_eq_left hu).symm)
    have hderiv_lim : Tendsto (fun u ↦ deriv Y_pos u) (𝓝[>] 0)
        (𝓝 (A 0 *ᵥ (if 0 < (0 : ℝ) then y 0 else y_plus))) := by
      rw [ite_eq_right (lt_irrefl 0)]
      have hAy_lim : Tendsto (fun u ↦ A u *ᵥ y u) (𝓝[>] 0) (𝓝 (A 0 *ᵥ y_plus)) :=
        (continuous_mulVec_three.continuousAt.tendsto).comp
          ((hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hy_lim)
      refine hAy_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      have hev : Y_pos =ᶠ[𝓝 u] y := by
        filter_upwards [Ioi_mem_nhds hu] with x (hx : 0 < x); exact ite_eq_left hx
      exact (((hy_deriv u hu).congr_of_eventuallyEq hev).deriv).symm
    exact hasDerivWithinAt_Ici_of_tendsto_deriv hdiff_Ioi hcont_0 self_mem_nhdsWithin hderiv_lim

private theorem evansFunctionS2_eq_zero_of_halfLine_modes {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) {ζ C₁ C₂ c_pos : ℂ} (hζ_ne : ζ ≠ 0)
    {y : ℝ → Fin 3 → ℂ} {y_minus y_plus : Fin 3 → ℂ}
    (h2 : y_minus 2 = y_plus 2)
    (hjump : y_plus - y_minus =
      jumpVector (speedS2 α κ) κ (densityS2 α κ 0) (deriv (polarityS2 α κ) 0) (y_plus 2))
    (hy_minus_eq : y_minus = negHalfLineSolS2 α (speedS2 α κ) κ ζ C₁ C₂ 0)
    (hy_neg_eq : ∀ z < 0, y z = negHalfLineSolS2 α (speedS2 α κ) κ ζ C₁ C₂ z)
    (hy_plus_eq : y_plus = c_pos • evansVecXPlusS2 α κ ζ)
    (hy_pos_eq : ∀ z > 0, y z = c_pos • evansModePosS2 α κ ζ z)
    {z₀ : ℝ} (hz₀_ne : z₀ ≠ 0) (hyz₀_ne : y z₀ ≠ 0) :
    evansFunctionS2 α κ ζ = 0 := by
  set s := speedS2 α κ
  have hy_plus2 : y_plus 2 = C₁ := by
    rw [← h2, hy_minus_eq, negHalfLineSolS2_zero]; simp
  have hrel : c_pos • evansVecXPlusS2 α κ ζ =
      C₁ • evansVecXMinusS2 α s κ + C₂ • evansVecYMinusS2 s κ ζ := by
    have hj := negHalfLineSolS2_add_jumpVector_eq hα₁ hs₂ hκ ζ C₁ C₂
    rw [hy_plus2, hy_plus_eq, hy_minus_eq, densityS2_zero hs₂,
      deriv_polarityS2_zero hα₀ hα₁ hκ hs₂] at hjump
    ext i
    have hi1 := congrFun hjump i
    have hi2 := congrFun hj i
    dsimp only [Pi.sub_apply, Pi.add_apply] at hi1 hi2 ⊢
    linear_combination hi1 + hi2
  have hcoeff_ne : ¬(c_pos = 0 ∧ C₁ = 0 ∧ C₂ = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    rcases lt_or_gt_of_ne hz₀_ne with hz_lt | hz_gt
    · apply hyz₀_ne
      rw [hy_neg_eq z₀ hz_lt, negHalfLineSolS2_def]
      ext i; fin_cases i <;> simp
    · apply hyz₀_ne
      rw [hy_pos_eq z₀ hz_gt, zero_smul]
  have hc_pos_ne : c_pos ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hrel
    obtain ⟨hC1_0, hC2_0⟩ := eq_zero_of_smul_evansVecMinusS2_eq_zero hζ_ne hrel.symm
    exact hcoeff_ne ⟨hc0, hC1_0, hC2_0⟩
  rw [evansFunctionS2_eq_zero_iff_mem_span hζ_ne]
  refine ⟨C₁ / c_pos, C₂ / c_pos, ?_⟩
  ext i
  have hi := congrFun hrel i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  field_simp [hc_pos_ne]
  linear_combination hi

/-- **Two-way $L^2(\mathbb{R})$ point-spectrum characterization of `evansFunctionS2`**
(`Appendix B`, `lines 762–862`): for $\alpha \in (0, 1)$, $\kappa > 0$, $1 < s_2(\alpha, \kappa)$,
and $\mathrm{Re}(\zeta) > 0$, `evansFunctionS2 α κ ζ = 0` holds if and only if there exists a
nontrivial square-integrable eigenmode $y \in L^2(\mathbb{R}, \mathbb{C}^3)$ satisfying
`IsSmoothHalfLineEigenmodeS2 α κ ζ y` that does not vanish identically on
$(-\infty, 0) \cup (0, \infty)$. -/
theorem evansFunctionS2_eq_zero_iff_exists_memLp_eigenmode {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    evansFunctionS2 α κ ζ = 0 ↔
      ∃ y : ℝ → Fin 3 → ℂ,
        IsSmoothHalfLineEigenmodeS2 α κ ζ y ∧
        MemLp y 2 volume ∧
        ∃ z ≠ 0, y z ≠ 0 := by
  set s := speedS2 α κ
  have hs_pos : 0 < s := speedS2_pos hα₀ hα₁ hκ
  have hs₁ : speedS1 α κ < 0 := speedS1_neg hα₀ hα₁ hκ
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hζ; exact lt_irrefl 0 hζ
  have hζ_dom : ζ ∈ evansDomain (speedS1 α κ) κ :=
    halfPlane_subset_evansDomain hs₁ hκ ((branchPoint_neg hs₁.ne hκ).trans hζ)
  have hζ_neg : ζ ∈ evansDomain (-s) κ := by rwa [← evansDomain_speedS1_eq]
  constructor
  · intro hD0
    obtain ⟨C₁, C₂, hspan⟩ := (evansFunctionS2_eq_zero_iff_mem_span hζ_ne).mp hD0
    let y := gluedEigenmodeS2 α κ ζ C₁ C₂ 1
    have hmatch : (1 : ℂ) • evansVecXPlusS2 α κ ζ =
        C₁ • evansVecXMinusS2 α s κ + C₂ • evansVecYMinusS2 s κ ζ := by simpa using hspan
    refine ⟨y, isSmoothHalfLineEigenmodeS2_glued hα₀ hα₁ hκ hs₂ hmatch, ?_, ?_⟩
    · have hLp_neg : MemLp (negHalfLineSolS2 α s κ ζ C₁ C₂) 2 (volume.restrict (Set.Iio 0)) := by
        simpa only [Measure.restrict_restrict_of_subset Set.Iio_subset_Iic_self] using
          (memLp_two_negHalfLineSolS2 (α := α) hs₂ hκ hζ C₁ C₂).restrict (Set.Iio 0)
      have hLp_pos : MemLp (fun z ↦ (1 : ℂ) • evansModePosS2 α κ ζ z) 2
          (volume.restrict (Set.Iio 0)ᶜ) := by
        rw [Set.compl_Iio, ← restrict_Ioi_eq_restrict_Ici]
        simpa [one_smul] using memLp_two_evansModePosS2 hα₀ hα₁ hκ hs₂ hζ_dom
      have hpiece : Set.piecewise (Set.Iio 0) (negHalfLineSolS2 α s κ ζ C₁ C₂)
          (fun z ↦ (1 : ℂ) • evansModePosS2 α κ ζ z) = y := by
        ext z i
        by_cases hz : z < 0 <;> simp [Set.piecewise, hz, y, gluedEigenmodeS2, s]
      rw [← hpiece]
      exact MemLp.piecewise measurableSet_Iio.nullMeasurableSet hLp_neg hLp_pos
    · have htend := tendsto_exp_neg_smul_evansModePosS2_atTop hα₀ hα₁ hκ hs₂ hζ_dom
      have hv_ne : asymptoticEigvecS2 s κ ζ ≠ 0 := asymptoticEigvecS2_ne_zero s κ ζ
      obtain ⟨z, hz_pos, hz_ne⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        (htend.eventually_ne hv_ne)).exists
      refine ⟨z, hz_pos.ne', ?_⟩
      have hyz : y z = evansModePosS2 α κ ζ z := by
        simp [y, gluedEigenmodeS2, ite_eq_right (not_lt.mpr hz_pos.le)]
      rw [hyz]
      intro h0; rw [h0, smul_zero] at hz_ne; exact hz_ne rfl
  · rintro ⟨y, ⟨hy_neg, hy_pos, y_minus, y_plus, hlim_neg, hlim_pos, h2, hjump⟩, hLp,
      z₀, hz₀_ne, hyz₀_ne⟩
    obtain ⟨C₁, C₂, hy_minus_eq, hy_neg_eq⟩ := exists_eq_negHalfLineSolS2_of_tendsto_zero_left_memLp
      hs₂ hκ hζ hy_neg hlim_neg (hLp.restrict (Set.Iio 0))
    have hYpos_d := extend_halfLine_Ici (continuous_evansGeneratorS2Pos hκ hs₂ ζ) hy_pos hlim_pos
    have hLp_pos : MemLp (fun u ↦ if 0 < u then y u else y_plus) 2
        (volume.restrict (Set.Ioi 0)) := by
      refine (hLp.restrict (Set.Ioi 0)).ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      exact (ite_eq_left hz).symm
    obtain ⟨C_R, hCR, htail⟩ := exists_ball_tail_bound_evansGeneratorS2Pos hα₀ hα₁ hκ hs₂ ζ
    have hv : asymptoticMatrixMinus s κ ζ *ᵥ asymptoticEigvecS2 s κ ζ =
        spatialEigMinus3 s κ ζ • asymptoticEigvecS2 s κ ζ := by
      simpa only [asymptoticMatrixS2Plus_eq] using
        asymptoticMatrixS2Plus_mulVec_asymptoticEigvecS2 hs₂ hκ hζ_neg
    have hP_span : ∀ w : Fin 3 → ℂ, ∃ c : ℂ,
        rieszProjTwo (-asymptoticMatrixMinus s κ ζ) (-spatialEigMinus1 s ζ)
          (-spatialEigMinus3 s κ ζ) (-spatialEigMinus2 s κ ζ) *ᵥ w =
          c • asymptoticEigvecS2 s κ ζ := fun w ↦ by
      simpa only [asymptoticMatrixS2Plus_eq] using
        rieszProjTwo_neg_asymptoticMatrixS2Plus_range hs₂ hκ hζ_neg w
    obtain ⟨c_pos, hc_pos⟩ := exists_eq_smul_jostModePos_of_memLp
      (continuous_evansGeneratorS2Pos hκ hs₂ ζ)
      (cubic_asymptoticMatrixMinus_eq_zero hκ.ne' hs_pos.ne' ζ)
      (re_spatialEigMinus3_neg_of_s2 hs₂ hκ hζ)
      (lt_min (re_spatialEigMinus1_pos_of_s2 hs₂ hζ) (re_spatialEigMinus2_pos_of_s2 hs₂ hκ hζ))
      hv (asymptoticEigvecS2_ne_zero s κ ζ) hP_span hCR (div_pos hs_pos hκ)
      (fun z hz ↦ by
        simpa only [asymptoticMatrixS2Plus_eq, neg_mul] using
          htail ζ (Metric.mem_ball_self zero_lt_one) z hz)
      hYpos_d hLp_pos
    have hy_plus_eq : y_plus = c_pos • evansVecXPlusS2 α κ ζ := by
      have h0 := hc_pos 0 le_rfl
      rwa [ite_eq_right (lt_irrefl 0), ← evansModePosS2_def, ← evansVecXPlusS2_def] at h0
    have hy_pos_eq : ∀ z > 0, y z = c_pos • evansModePosS2 α κ ζ z := fun z hz ↦ by
      have hz' := hc_pos z hz.le
      rwa [ite_eq_left hz, ← evansModePosS2_def] at hz'
    exact evansFunctionS2_eq_zero_of_halfLine_modes hα₀ hα₁ hκ hs₂ hζ_ne h2 hjump
      hy_minus_eq hy_neg_eq hy_plus_eq hy_pos_eq hz₀_ne hyz₀_ne

/-- **Two-way bounded-eigenmode point-spectrum characterization of `evansFunctionS2`**: for
$\alpha \in (0, 1)$, $\kappa > 0$, $1 < s_2(\alpha, \kappa)$, and $\mathrm{Re}(\zeta) > 0$,
`evansFunctionS2 α κ ζ = 0` holds if and only if there exists a nontrivial globally bounded
eigenmode satisfying `IsSmoothHalfLineEigenmodeS2 α κ ζ y`. -/
theorem evansFunctionS2_eq_zero_iff_exists_bdd_eigenmode {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    evansFunctionS2 α κ ζ = 0 ↔
      ∃ y : ℝ → Fin 3 → ℂ,
        IsSmoothHalfLineEigenmodeS2 α κ ζ y ∧
        (∃ B : ℝ, ∀ z ≠ 0, ‖y z‖ ≤ B) ∧
        ∃ z ≠ 0, y z ≠ 0 := by
  set s := speedS2 α κ
  have hs_pos : 0 < s := speedS2_pos hα₀ hα₁ hκ
  have hs₁ : speedS1 α κ < 0 := speedS1_neg hα₀ hα₁ hκ
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hζ; exact lt_irrefl 0 hζ
  have hζ_dom : ζ ∈ evansDomain (speedS1 α κ) κ :=
    halfPlane_subset_evansDomain hs₁ hκ ((branchPoint_neg hs₁.ne hκ).trans hζ)
  have hζ_neg : ζ ∈ evansDomain (-s) κ := by rwa [← evansDomain_speedS1_eq]
  constructor
  · intro hD0
    obtain ⟨C₁, C₂, hspan⟩ := (evansFunctionS2_eq_zero_iff_mem_span hζ_ne).mp hD0
    let y := gluedEigenmodeS2 α κ ζ C₁ C₂ 1
    have hmatch : (1 : ℂ) • evansVecXPlusS2 α κ ζ =
        C₁ • evansVecXMinusS2 α s κ + C₂ • evansVecYMinusS2 s κ ζ := by simpa using hspan
    obtain ⟨c_neg, hc_neg, M_neg, hM_neg_nn, hdec_neg⟩ :=
      exists_exp_decay_negHalfLineSolS2 (α := α) hs₂ hκ hζ C₁ C₂
    obtain ⟨M_pos, hM_pos_nn, hdec_pos⟩ := exists_exp_decay_evansModePosS2 hα₀ hα₁ hκ hs₂ hζ_dom
    have hμ3_neg : (spatialEigMinus3 s κ ζ).re < 0 := re_spatialEigMinus3_neg_of_one_lt hs₂ hκ ζ
    refine ⟨y, isSmoothHalfLineEigenmodeS2_glued hα₀ hα₁ hκ hs₂ hmatch, ⟨max M_neg M_pos, ?_⟩, ?_⟩
    · intro z hz_ne
      rcases lt_or_gt_of_ne hz_ne with hz_lt | hz_gt
      · simp only [y, gluedEigenmodeS2, ite_eq_left hz_lt]
        have hexp1 : Real.exp (c_neg * z) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc_neg.le hz_lt.le)
        exact ((hdec_neg z hz_lt.le).trans
          ((mul_le_mul_of_nonneg_left hexp1 hM_neg_nn).trans_eq (mul_one _))).trans
          (le_max_left _ _)
      · simp only [y, gluedEigenmodeS2, ite_eq_right (not_lt.mpr hz_gt.le), one_smul]
        have hexp1 : Real.exp ((spatialEigMinus3 s κ ζ).re * z) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hμ3_neg.le hz_gt.le)
        exact ((hdec_pos z hz_gt.le).trans
          ((mul_le_mul_of_nonneg_left hexp1 hM_pos_nn).trans_eq (mul_one _))).trans
          (le_max_right _ _)
    · have htend := tendsto_exp_neg_smul_evansModePosS2_atTop hα₀ hα₁ hκ hs₂ hζ_dom
      have hv_ne : asymptoticEigvecS2 s κ ζ ≠ 0 := asymptoticEigvecS2_ne_zero s κ ζ
      obtain ⟨z, hz_pos, hz_ne⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        (htend.eventually_ne hv_ne)).exists
      refine ⟨z, hz_pos.ne', ?_⟩
      simp only [y, gluedEigenmodeS2, ite_eq_right (not_lt.mpr hz_pos.le), one_smul]
      intro h0; rw [h0, smul_zero] at hz_ne; exact hz_ne rfl
  · rintro ⟨y, ⟨hy_neg, hy_pos, y_minus, y_plus, hlim_neg, hlim_pos, h2, hjump⟩, ⟨B, hB⟩,
      z₀, hz₀_ne, hyz₀_ne⟩
    obtain ⟨C₁, C₂, hy_minus_eq, hy_neg_eq⟩ := exists_eq_negHalfLineSolS2_of_tendsto_zero_left_bdd
      hs₂ hκ hζ hy_neg hlim_neg ⟨B, fun z hz ↦ hB z hz.ne⟩
    have hYpos_d := extend_halfLine_Ici (continuous_evansGeneratorS2Pos hκ hs₂ ζ) hy_pos hlim_pos
    have hYpos_bdd : ∃ B_pos : ℝ, ∀ z ≥ 0, ‖if 0 < z then y z else y_plus‖ ≤ B_pos := by
      refine ⟨max B ‖y_plus‖, fun z hz ↦ ?_⟩
      rcases lt_or_eq_of_le hz with hgt | rfl
      · rw [ite_eq_left hgt]; exact (hB z hgt.ne').trans (le_max_left _ _)
      · rw [ite_eq_right (lt_irrefl 0)]; exact le_max_right _ _
    obtain ⟨C_R, hCR, htail⟩ := exists_ball_tail_bound_evansGeneratorS2Pos hα₀ hα₁ hκ hs₂ ζ
    have hv : asymptoticMatrixMinus s κ ζ *ᵥ asymptoticEigvecS2 s κ ζ =
        spatialEigMinus3 s κ ζ • asymptoticEigvecS2 s κ ζ := by
      simpa only [asymptoticMatrixS2Plus_eq] using
        asymptoticMatrixS2Plus_mulVec_asymptoticEigvecS2 hs₂ hκ hζ_neg
    have hP_span : ∀ w : Fin 3 → ℂ, ∃ c : ℂ,
        rieszProjTwo (-asymptoticMatrixMinus s κ ζ) (-spatialEigMinus1 s ζ)
          (-spatialEigMinus3 s κ ζ) (-spatialEigMinus2 s κ ζ) *ᵥ w =
          c • asymptoticEigvecS2 s κ ζ := fun w ↦ by
      simpa only [asymptoticMatrixS2Plus_eq] using
        rieszProjTwo_neg_asymptoticMatrixS2Plus_range hs₂ hκ hζ_neg w
    obtain ⟨c_pos, hc_pos⟩ := exists_eq_smul_jostModePos_of_bdd
      (continuous_evansGeneratorS2Pos hκ hs₂ ζ)
      (cubic_asymptoticMatrixMinus_eq_zero hκ.ne' hs_pos.ne' ζ)
      (re_spatialEigMinus3_neg_of_s2 hs₂ hκ hζ)
      (lt_min (re_spatialEigMinus1_pos_of_s2 hs₂ hζ) (re_spatialEigMinus2_pos_of_s2 hs₂ hκ hζ))
      hv (asymptoticEigvecS2_ne_zero s κ ζ) hP_span hCR (div_pos hs_pos hκ)
      (fun z hz ↦ by
        simpa only [asymptoticMatrixS2Plus_eq, neg_mul] using
          htail ζ (Metric.mem_ball_self zero_lt_one) z hz)
      hYpos_d hYpos_bdd
    have hy_plus_eq : y_plus = c_pos • evansVecXPlusS2 α κ ζ := by
      have h0 := hc_pos 0 le_rfl
      rwa [ite_eq_right (lt_irrefl 0), ← evansModePosS2_def, ← evansVecXPlusS2_def] at h0
    have hy_pos_eq : ∀ z > 0, y z = c_pos • evansModePosS2 α κ ζ z := fun z hz ↦ by
      have hz' := hc_pos z hz.le
      rwa [ite_eq_left hz, ← evansModePosS2_def] at hz'
    exact evansFunctionS2_eq_zero_of_halfLine_modes hα₀ hα₁ hκ hs₂ hζ_ne h2 hjump
      hy_minus_eq hy_neg_eq hy_plus_eq hy_pos_eq hz₀_ne hyz₀_ne

/-! ### 3. Argument Principle Zero-Counting and Spectral Stability Theorems ($C_1$ and $C_2$) -/

private theorem convex_halfPlane_gt (d : ℝ) : Convex ℝ {ζ : ℂ | d < ζ.re} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simp [hy]
  · calc d = (a + b) * d := by rw [hab, one_mul]
      _ = a * d + b * d := by ring
      _ < a * x.re + b * y.re :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha_pos)
            (mul_le_mul_of_nonneg_left hy.le hb)

private lemma inv_I_eq : (Complex.I)⁻¹ = -Complex.I := by
  rw [inv_eq_one_div, div_eq_iff Complex.I_ne_zero]; simp

/-- **$C_1$ Argument Principle Simple-Root Theorem for Wave S2 (`main.tex` lines 864–878,
Fig. 13)**:
Let $\alpha \in (0, 1)$, $\kappa > 0$, $1 < s_2(\alpha, \kappa)$, $-(s_2)^2 / (4\kappa) < d_l < 0$,
and $-d_l < r$. Suppose `evansFunctionS2 α κ` is nonvanishing along `contourC1 d_l r` and its
normalized logarithmic-derivative contour integral along `contourC1 d_l r` equals $1$. Then:
1. $\zeta = 0$ is a **simple** root of `evansFunctionS2 α κ` (`deriv (evansFunctionS2 α κ) 0 ≠ 0`
   and `analyticOrderNatAt (evansFunctionS2 α κ) 0 = 1`);
2. `evansFunctionS2 α κ` has **no other zeros** anywhere in the closed half-disc
   `{ζ : ℂ | d_l ≤ ζ.re ∧ ‖ζ - d_l‖ ≤ r}` (in particular on `openHalfDiscC1 d_l r`). -/
theorem evansFunctionS2_contourC1_simple_unique_zero {α κ d_l r : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ)
    (hdl_gt : -(speedS2 α κ) ^ 2 / (4 * κ) < d_l) (hdl_neg : d_l < 0) (hr : -d_l < r)
    (havoid : ∀ t ∈ Set.uIcc 0 (2 * r + Real.pi),
      evansFunctionS2 α κ (contourC1 d_l r t) ≠ 0)
    (harg : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∫ t in (0 : ℝ)..(2 * r + Real.pi),
        deriv (contourC1 d_l r) t • logDeriv (evansFunctionS2 α κ) (contourC1 d_l r t)) = 1) :
    deriv (evansFunctionS2 α κ) 0 ≠ 0 ∧
    analyticOrderNatAt (evansFunctionS2 α κ) 0 = 1 ∧
    ∀ ζ : ℂ, d_l ≤ ζ.re → ‖ζ - (d_l : ℂ)‖ ≤ r → evansFunctionS2 α κ ζ = 0 → ζ = 0 := by
  set s₁ := speedS1 α κ
  have hs₁ : s₁ < 0 := speedS1_neg hα₀ hα₁ hκ
  have hdl_gt₁ : -s₁ ^ 2 / (4 * κ) < d_l := by
    rwa [speedS2_eq_neg_speedS1, neg_sq] at hdl_gt
  have hr_pos : 0 < r := by linarith
  let d₀ : ℝ := (-s₁ ^ 2 / (4 * κ) + d_l) / 2
  have hd₀_gt : -s₁ ^ 2 / (4 * κ) < d₀ := by dsimp [d₀]; linarith
  have hd₀_lt : d₀ < d_l := by dsimp [d₀]; linarith
  let Ω : Set ℂ := {ζ : ℂ | d₀ < ζ.re}
  have hΩ_conv : Convex ℝ Ω := convex_halfPlane_gt d₀
  have hΩ_sub : Ω ⊆ evansDomain s₁ κ := fun ζ (hζ : d₀ < ζ.re) ↦
    halfPlane_subset_evansDomain hs₁ hκ (hd₀_gt.trans hζ)
  have hf_an : AnalyticOnNhd ℂ (evansFunctionS2 α κ) Ω :=
    (analyticOnNhd_evansFunctionS2 hα₀ hα₁ hκ hs₂).mono hΩ_sub
  let K : Set ℂ := {ζ : ℂ | d_l ≤ ζ.re ∧ ‖ζ - (d_l : ℂ)‖ ≤ r}
  have hK_sub_Ω : K ⊆ Ω := fun z hz ↦ hd₀_lt.trans_le hz.1
  let d_mid : ℝ := (d₀ + d_l) / 2
  let U : Set ℂ := {ζ : ℂ | d_mid < ζ.re ∧ ‖ζ - (d_l : ℂ)‖ < r + 1}
  let K_big : Set ℂ := {ζ : ℂ | d_mid ≤ ζ.re ∧ ‖ζ - (d_l : ℂ)‖ ≤ r + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hU_conv : Convex ℝ U := by
    convert (convex_halfPlane_gt d_mid).inter (convex_ball (d_l : ℂ) (r + 1)) using 1
    ext ζ; simp [U, Metric.mem_ball, dist_eq_norm]
  have hKbig_comp : IsCompact K_big :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
      ((Metric.isBounded_closedBall (x := (d_l : ℂ)) (r := r + 1)).subset fun z hz ↦ by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2)
  have hKbig_sub_Ω : K_big ⊆ Ω := fun z hz ↦
    (show d₀ < d_mid by dsimp [d_mid]; linarith).trans_le hz.1
  have hK_sub_U : K ⊆ U := fun z hz ↦
    ⟨(show d_mid < d_l by dsimp [d_mid]; linarith).trans_le hz.1, by linarith [hz.2]⟩
  have hU_sub_Kbig : U ⊆ K_big := fun z hz ↦ ⟨hz.1.le, hz.2.le⟩
  have hγK : ∀ t ∈ Set.uIcc 0 (2 * r + Real.pi), contourC1 d_l r t ∈ K := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
    rcases le_or_gt t (2 * r) with hle | hgt
    · rw [contourC1_of_le hle]
      refine ⟨by simp, ?_⟩
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith [ht.1]⟩
    · rw [contourC1_of_gt hgt]
      refine ⟨?_, ?_⟩
      · rw [circleMap, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
        have hcos : 0 ≤ Real.cos (t - 2 * r - Real.pi / 2) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [ht.2]⟩
        linarith [mul_nonneg hr_pos.le hcos]
      · rw [circleMap, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hc0_mem_Ω : contourC1 d_l r 0 ∈ Ω := hK_sub_Ω (hγK 0 left_mem_uIcc)
  have hfin_zeros : {z ∈ K_big | evansFunctionS2 α κ z = 0}.Finite :=
    hf_an.finite_setOf_mem_and_eq_zero_of_isCompact hΩ_conv.isPreconnected hc0_mem_Ω
      (havoid 0 left_mem_uIcc) hKbig_comp hKbig_sub_Ω
  classical
  let S : Finset ℂ := hfin_zeros.toFinset
  have hpw := isPiecewiseC1On_contourC1 (d_l := d_l) hr_pos.le
  have hcl := contourC1_closed (d_l := d_l) hr_pos.le
  have hγU : ∀ t ∈ Set.uIcc 0 (2 * r + Real.pi), contourC1 d_l r t ∈ U := fun t ht ↦
    hK_sub_U (hγK t ht)
  have hnull : TauCeti.Contour.IsNullHomologous (contourC1 d_l r) 0 (2 * r + Real.pi) U :=
    TauCeti.Contour.isNullHomologous_of_starConvex
      (hU_conv.starConvex (hγU 0 left_mem_uIcc)) hpw hcl hγU
  have hAP := TauCeti.Contour.argumentPrinciple_nullHomologous_of_analyticOnNhd
    hU_open (hf_an.mono (hU_sub_Kbig.trans hKbig_sub_Ω))
    (fun z hzU hz0 ↦ hfin_zeros.mem_toFinset.mpr ⟨hU_sub_Kbig hzU, hz0⟩)
    hpw hγU hcl havoid hnull
  have h2pi_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  rw [hAP, inv_mul_cancel_left₀ h2pi_ne] at harg
  obtain ⟨hwind_in, hwind_out⟩ := windingNumber_contourC1 hdl_neg hr
  have hK_split : ∀ z ∈ K, z ∈ contourC1 d_l r '' Set.uIcc 0 (2 * r + Real.pi) ∨
      z ∈ openHalfDiscC1 d_l r := by
    intro z ⟨hre, hnorm⟩
    rcases lt_or_eq_of_le hre with hre_lt | hre_eq
    · rcases lt_or_eq_of_le hnorm with hnorm_lt | hnorm_eq
      · exact Or.inr (mem_openHalfDiscC1_iff.mpr ⟨hre_lt, hnorm_lt⟩)
      · left
        let w := z - (d_l : ℂ)
        have hw_re : 0 < w.re := by simp [w, sub_pos.mpr hre_lt]
        have harg_lt : |w.arg| < Real.pi / 2 :=
          Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hw_re)
        let t := 2 * r + Real.pi / 2 + w.arg
        have ht_gt : 2 * r < t := by dsimp [t]; linarith [(abs_lt.mp harg_lt).1]
        have ht_le : t ≤ 2 * r + Real.pi := by dsimp [t]; linarith [(abs_lt.mp harg_lt).2]
        have ht_mem : t ∈ Set.uIcc 0 (2 * r + Real.pi) := by
          rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]; exact ⟨by linarith, ht_le⟩
        refine ⟨t, ht_mem, ?_⟩
        rw [contourC1_of_gt ht_gt, show t - 2 * r - Real.pi / 2 = w.arg by dsimp [t]; ring,
          circleMap, ← hnorm_eq, Complex.norm_mul_exp_arg_mul_I]
        simp
    · left
      have him_abs : |z.im| ≤ r := by
        have heq : z - (d_l : ℂ) = (z.im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [← hre_eq]
        rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hnorm
        exact hnorm
      let t := r - z.im
      have ht0 : 0 ≤ t := by dsimp [t]; linarith [(abs_le.mp him_abs).2]
      have ht2r : t ≤ 2 * r := by dsimp [t]; linarith [(abs_le.mp him_abs).1]
      have ht_mem : t ∈ Set.uIcc 0 (2 * r + Real.pi) := by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
        exact ⟨ht0, by linarith [Real.pi_pos]⟩
      refine ⟨t, ht_mem, ?_⟩
      rw [contourC1_of_le ht2r]
      apply Complex.ext <;> simp [t, ← hre_eq]
  have hS_wind : ∀ z ∈ S,
      TauCeti.Contour.windingNumber (contourC1 d_l r) 0 (2 * r + Real.pi) z *
        (analyticOrderNatAt (evansFunctionS2 α κ) z : ℂ) =
      if z ∈ openHalfDiscC1 d_l r then
        (analyticOrderNatAt (evansFunctionS2 α κ) z : ℂ)
      else 0 := by
    intro z hzS
    have hz0 : evansFunctionS2 α κ z = 0 := (hfin_zeros.mem_toFinset.mp hzS).2
    by_cases hzK : z ∈ K
    · rcases hK_split z hzK with ⟨t, ht, rfl⟩ | hz_in
      · exact absurd hz0 (havoid t ht)
      · rw [ite_eq_left hz_in, hwind_in z hz_in, one_mul]
    · have hz_not_in : z ∉ openHalfDiscC1 d_l r := fun hin ↦ by
        obtain ⟨h1, h2⟩ := mem_openHalfDiscC1_iff.mp hin
        exact hzK ⟨h1.le, h2.le⟩
      have hz_out : z.re < d_l ∨ r < ‖z - (d_l : ℂ)‖ := by
        simp only [K, Set.mem_ofPred_eq, not_and_or, not_le] at hzK; exact hzK
      rw [ite_eq_right hz_not_in, hwind_out z hz_out, zero_mul]
  rw [Finset.sum_congr rfl hS_wind, ← Finset.sum_filter] at harg
  let S_in := S.filter (· ∈ openHalfDiscC1 d_l r)
  have hsum_nat : ∑ z ∈ S_in, analyticOrderNatAt (evansFunctionS2 α κ) z = 1 := by
    exact_mod_cast harg
  have h0_in : (0 : ℂ) ∈ openHalfDiscC1 d_l r := by
    rw [mem_openHalfDiscC1_iff]
    simp only [Complex.zero_re, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg hdl_neg]
    exact ⟨hdl_neg, hr⟩
  have h0_zero : evansFunctionS2 α κ 0 = 0 := evansFunctionS2_zero hα₀ hα₁ hκ hs₂
  have h0_K : (0 : ℂ) ∈ K := ⟨hdl_neg.le, by
    simp [Complex.norm_real, abs_of_neg hdl_neg, hr.le]⟩
  have h0_Sin : (0 : ℂ) ∈ S_in :=
    Finset.mem_filter.mpr ⟨hfin_zeros.mem_toFinset.mpr ⟨hU_sub_Kbig (hK_sub_U h0_K), h0_zero⟩,
      h0_in⟩
  have hpos_ord : ∀ z ∈ S_in, 1 ≤ analyticOrderNatAt (evansFunctionS2 α κ) z := by
    intro z hz_Sin
    have hzS : z ∈ S := (Finset.mem_filter.mp hz_Sin).1
    have hz_in : z ∈ openHalfDiscC1 d_l r := (Finset.mem_filter.mp hz_Sin).2
    have hz0 : evansFunctionS2 α κ z = 0 := (hfin_zeros.mem_toFinset.mp hzS).2
    obtain ⟨hin1, hin2⟩ := mem_openHalfDiscC1_iff.mp hz_in
    have hz_U : z ∈ U := hK_sub_U ⟨hin1.le, hin2.le⟩
    have hne_top : analyticOrderAt (evansFunctionS2 α κ) z ≠ ⊤ :=
      TauCeti.analyticOrderAt_ne_top_of_zeros_subset hU_open hz_U
        (fun w hwU hw0 ↦ hfin_zeros.mem_toFinset.mpr ⟨hU_sub_Kbig hwU, hw0⟩)
    have hne0 : analyticOrderAt (evansFunctionS2 α κ) z ≠ 0 := fun h0_ord ↦
      ((hf_an z (hKbig_sub_Ω (hU_sub_Kbig hz_U))).analyticOrderAt_eq_zero.mp h0_ord) hz0
    by_contra! hlt1
    have h0_ord : analyticOrderNatAt (evansFunctionS2 α κ) z = 0 := Nat.lt_one_iff.mp hlt1
    have hcast := Nat.cast_analyticOrderNatAt hne_top
    rw [h0_ord, Nat.cast_zero] at hcast
    exact hne0 hcast.symm
  have hord0_eq1 : analyticOrderNatAt (evansFunctionS2 α κ) 0 = 1 :=
    le_antisymm
      (by rw [← hsum_nat]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0_Sin)
      (hpos_ord 0 h0_Sin)
  have h0_U : (0 : ℂ) ∈ U := hK_sub_U h0_K
  have h0_an : AnalyticAt ℂ (evansFunctionS2 α κ) 0 := hf_an 0 (hKbig_sub_Ω (hU_sub_Kbig h0_U))
  have h0_ne_top : analyticOrderAt (evansFunctionS2 α κ) 0 ≠ ⊤ :=
    TauCeti.analyticOrderAt_ne_top_of_zeros_subset hU_open h0_U
      (fun w hwU hw0 ↦ hfin_zeros.mem_toFinset.mpr ⟨hU_sub_Kbig hwU, hw0⟩)
  have hderiv_ne : deriv (evansFunctionS2 α κ) 0 ≠ 0 := by
    rw [← h0_an.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero]
    have hsub0 : (fun z ↦ evansFunctionS2 α κ z - evansFunctionS2 α κ 0) = evansFunctionS2 α κ :=
      funext fun z ↦ by rw [h0_zero, sub_zero]
    rw [hsub0, ← Nat.cast_analyticOrderNatAt h0_ne_top, hord0_eq1, Nat.cast_one]
  refine ⟨hderiv_ne, hord0_eq1, fun ζ hζ_re hζ_norm hζ0 ↦ ?_⟩
  have hζK : ζ ∈ K := ⟨hζ_re, hζ_norm⟩
  rcases hK_split ζ hζK with ⟨t, ht, rfl⟩ | hζ_in
  · exact absurd hζ0 (havoid t ht)
  · have hζ_Sin : ζ ∈ S_in := Finset.mem_filter.mpr
      ⟨hfin_zeros.mem_toFinset.mpr ⟨hU_sub_Kbig (hK_sub_U hζK), hζ0⟩, hζ_in⟩
    by_contra hne
    have htwo : 2 ≤ ∑ z ∈ S_in, analyticOrderNatAt (evansFunctionS2 α κ) z := by
      have hpair : ({0, ζ} : Finset ℂ) ⊆ S_in := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact h0_Sin
        · rw [Finset.mem_singleton.mp hw']; exact hζ_Sin
      calc 2 = 1 + 1 := rfl
        _ ≤ analyticOrderNatAt (evansFunctionS2 α κ) 0 +
              analyticOrderNatAt (evansFunctionS2 α κ) ζ :=
            add_le_add (hpos_ord 0 h0_Sin) (hpos_ord ζ hζ_Sin)
        _ = ∑ z ∈ ({0, ζ} : Finset ℂ), analyticOrderNatAt (evansFunctionS2 α κ) z := by
            rw [Finset.sum_pair (Ne.symm hne)]
        _ ≤ ∑ z ∈ S_in, analyticOrderNatAt (evansFunctionS2 α κ) z :=
            Finset.sum_le_sum_of_subset hpair
    linarith

/-- **$C_2$ Argument Principle Spectral-Stability Theorem for Wave S2 (`main.tex` lines 871–878,
Fig. 14)**:
Let $\alpha \in (0, 1)$, $\kappa > 0$, $1 < s_2(\alpha, \kappa)$, and $0 < r_i < r_o$. Suppose
`evansFunctionS2 α κ` is nonvanishing along `contourC2 r_i r_o` and its logarithmic-derivative
contour integral along `contourC2 r_i r_o` equals $0$. Then:
1. `evansFunctionS2 α κ` has **no zeros** anywhere in `openHalfAnnulusC2 r_i r_o`;
2. For every $\zeta \in \mathrm{openHalfAnnulusC2}(r_i, r_o)$, there exists **no** nontrivial
   $L^2(\mathbb{R})$ eigenmode and **no** nontrivial bounded eigenmode satisfying
   `IsSmoothHalfLineEigenmodeS2 α κ ζ y`. -/
theorem evansFunctionS2_contourC2_no_eigenmode {α κ r_i r_o : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ)
    (hri : 0 < r_i) (hio : r_i < r_o)
    (havoid : ∀ t ∈ Set.uIcc 0 (2 * Real.pi + 2 * (r_o - r_i)),
      evansFunctionS2 α κ (contourC2 r_i r_o t) ≠ 0)
    (harg : ∫ t in (0 : ℝ)..(2 * Real.pi + 2 * (r_o - r_i)),
      deriv (contourC2 r_i r_o) t • logDeriv (evansFunctionS2 α κ) (contourC2 r_i r_o t) = 0) :
    (∀ ζ ∈ openHalfAnnulusC2 r_i r_o, evansFunctionS2 α κ ζ ≠ 0) ∧
    (∀ ζ ∈ openHalfAnnulusC2 r_i r_o,
      ¬∃ y : ℝ → Fin 3 → ℂ,
        IsSmoothHalfLineEigenmodeS2 α κ ζ y ∧ MemLp y 2 volume ∧ ∃ z ≠ 0, y z ≠ 0) ∧
    (∀ ζ ∈ openHalfAnnulusC2 r_i r_o,
      ¬∃ y : ℝ → Fin 3 → ℂ,
        IsSmoothHalfLineEigenmodeS2 α κ ζ y ∧
          (∃ B : ℝ, ∀ z ≠ 0, ‖y z‖ ≤ B) ∧ ∃ z ≠ 0, y z ≠ 0) := by
  set s₁ := speedS1 α κ
  have hs₁ : s₁ < 0 := speedS1_neg hα₀ hα₁ hκ
  have hbp_neg : -s₁ ^ 2 / (4 * κ) < 0 := branchPoint_neg hs₁.ne hκ
  let d₀ : ℝ := (-s₁ ^ 2 / (4 * κ)) / 2
  have hd₀_neg : d₀ < 0 := by dsimp [d₀]; linarith
  let d_outer : ℝ := (-s₁ ^ 2 / (4 * κ)) * 3 / 4
  let Ω : Set ℂ := {ζ : ℂ | d_outer < ζ.re}
  have hΩ_conv : Convex ℝ Ω := convex_halfPlane_gt d_outer
  have hΩ_sub : Ω ⊆ evansDomain s₁ κ := fun ζ (hζ : d_outer < ζ.re) ↦
    halfPlane_subset_evansDomain hs₁ hκ
      ((show -s₁ ^ 2 / (4 * κ) < d_outer by dsimp [d_outer]; linarith).trans hζ)
  have hf_an : AnalyticOnNhd ℂ (evansFunctionS2 α κ) Ω :=
    (analyticOnNhd_evansFunctionS2 hα₀ hα₁ hκ hs₂).mono hΩ_sub
  let U : Set ℂ := {ζ : ℂ | d₀ < ζ.re ∧ ‖ζ‖ < r_o + 1}
  let K_big : Set ℂ := {ζ : ℂ | d₀ ≤ ζ.re ∧ ‖ζ‖ ≤ r_o + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hU_conv : Convex ℝ U := by
    convert (convex_halfPlane_gt d₀).inter (convex_ball (0 : ℂ) (r_o + 1)) using 1
    ext ζ; simp [U, Metric.mem_ball, dist_zero_right]
  have hKbig_comp : IsCompact K_big :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le continuous_norm continuous_const))
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r_o + 1)).subset fun z hz ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz.2)
  have hKbig_sub_Ω : K_big ⊆ Ω := fun z hz ↦
    (show d_outer < d₀ by dsimp [d_outer, d₀]; linarith).trans_le hz.1
  have hU_sub_Kbig : U ⊆ K_big := fun z hz ↦ ⟨hz.1.le, hz.2.le⟩
  let K := closedHalfAnnulusC2Region r_i r_o
  have hK_sub_U : K ⊆ U := fun z hz ↦ by
    obtain ⟨h1, _, h3⟩ := mem_closedHalfAnnulusC2Region_iff.mp hz
    exact ⟨hd₀_neg.trans_le h1, by linarith [h3]⟩
  let T := 2 * Real.pi + 2 * (r_o - r_i)
  have hγK : ∀ t ∈ Set.uIcc 0 T, contourC2 r_i r_o t ∈ K := by
    intro t ht
    have hpi := Real.pi_pos
    have hro : 0 ≤ r_o := hri.le.trans hio.le
    rw [Set.uIcc_of_le (by dsimp [T]; linarith)] at ht
    rcases ht with ⟨ht0, ht4⟩
    rw [contourC2_def, mem_closedHalfAnnulusC2Region_iff]
    split_ifs with hc1 hc2 hc3
    · refine ⟨?_, ?_, ?_⟩
      · rw [circleMap, zero_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, Complex.exp_ofReal_mul_I_re]
        exact mul_nonneg hro (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
      · rw [norm_circleMap_zero, abs_of_nonneg hro]; exact hio.le
      · rw [norm_circleMap_zero, abs_of_nonneg hro]
    · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, sub_self, le_rfl, true_and, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith)]
      exact ⟨by linarith, by linarith⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [circleMap, zero_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, Complex.exp_ofReal_mul_I_re]
        exact mul_nonneg hri.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
      · rw [norm_circleMap_zero, abs_of_nonneg hri.le]
      · rw [norm_circleMap_zero, abs_of_nonneg hri.le]; exact hio.le
    · simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_self, le_rfl,
        true_and, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith)]
      exact ⟨by dsimp [T] at ht4; linarith, by dsimp [T] at ht4; linarith⟩
  have hc0_mem_Ω : contourC2 r_i r_o 0 ∈ Ω :=
    hKbig_sub_Ω (hU_sub_Kbig (hK_sub_U (hγK 0 left_mem_uIcc)))
  have hfin_zeros : {z ∈ K_big | evansFunctionS2 α κ z = 0}.Finite :=
    hf_an.finite_setOf_mem_and_eq_zero_of_isCompact hΩ_conv.isPreconnected hc0_mem_Ω
      (havoid 0 left_mem_uIcc) hKbig_comp hKbig_sub_Ω
  classical
  let S : Finset ℂ := hfin_zeros.toFinset
  have hpw := isPiecewiseC1On_contourC2 hio.le
  have hcl := contourC2_closed hio.le
  have hγU : ∀ t ∈ Set.uIcc 0 T, contourC2 r_i r_o t ∈ U := fun t ht ↦ hK_sub_U (hγK t ht)
  have hnull : TauCeti.Contour.IsNullHomologous (contourC2 r_i r_o) 0 T U :=
    TauCeti.Contour.isNullHomologous_of_starConvex
      (hU_conv.starConvex (hγU 0 left_mem_uIcc)) hpw hcl hγU
  have hAP := TauCeti.Contour.argumentPrinciple_nullHomologous_of_analyticOnNhd
    hU_open (hf_an.mono (hU_sub_Kbig.trans hKbig_sub_Ω))
    (fun z hzU hz0 ↦ hfin_zeros.mem_toFinset.mpr ⟨hU_sub_Kbig hzU, hz0⟩)
    hpw hγU hcl havoid hnull
  rw [hAP] at harg
  have h2pi_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hsum_zero_c :
      ∑ z ∈ S, TauCeti.Contour.windingNumber (contourC2 r_i r_o) 0 T z *
        (analyticOrderNatAt (evansFunctionS2 α κ) z : ℂ) = 0 :=
    (mul_eq_zero.mp harg).resolve_left h2pi_ne
  obtain ⟨hwind_in, hwind_out⟩ := windingNumber_contourC2 hri hio
  have hK_split : ∀ z ∈ K, z ∈ contourC2 r_i r_o '' Set.uIcc 0 T ∨
      z ∈ openHalfAnnulusC2 r_i r_o := by
    intro z hzK
    obtain ⟨hre, hnorm_ge, hnorm_le⟩ := mem_closedHalfAnnulusC2Region_iff.mp hzK
    rcases lt_or_eq_of_le hre with hre_pos | hre_eq
    · rcases lt_or_eq_of_le hnorm_ge with hgt_i | heq_i
      · rcases lt_or_eq_of_le hnorm_le with hlt_o | heq_o
        · exact Or.inr (mem_openHalfAnnulusC2_iff.mpr ⟨hre_pos, hgt_i, hlt_o⟩)
        · left
          have harg_lt : |z.arg| < Real.pi / 2 :=
            Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hre_pos)
          let t := z.arg + Real.pi / 2
          have ht0 : 0 ≤ t := by dsimp [t]; linarith [(abs_lt.mp harg_lt).1]
          have ht_pi : t ≤ Real.pi := by dsimp [t]; linarith [(abs_lt.mp harg_lt).2]
          have ht_mem : t ∈ Set.uIcc 0 T := by
            rw [Set.uIcc_of_le (by dsimp [T]; linarith [Real.pi_pos])]
            exact ⟨ht0, by dsimp [T]; linarith⟩
          refine ⟨t, ht_mem, ?_⟩
          rw [contourC2_def, ite_eq_left ht_pi, show t - Real.pi / 2 = z.arg by dsimp [t]; ring,
            circleMap, zero_add, ← heq_o, Complex.norm_mul_exp_arg_mul_I]
      · left
        have harg_lt : |z.arg| < Real.pi / 2 :=
          Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hre_pos)
        let t := Real.pi + (r_o - r_i) + (Real.pi / 2 - z.arg)
        have ht_gt2 : Real.pi + (r_o - r_i) < t := by dsimp [t]; linarith [(abs_lt.mp harg_lt).2]
        have ht_le3 : t ≤ 2 * Real.pi + (r_o - r_i) := by
          dsimp [t]; linarith [(abs_lt.mp harg_lt).1]
        have ht_mem : t ∈ Set.uIcc 0 T := by
          rw [Set.uIcc_of_le (by dsimp [T]; linarith [Real.pi_pos])]
          exact ⟨by linarith [Real.pi_pos], by dsimp [T]; linarith⟩
        refine ⟨t, ht_mem, ?_⟩
        rw [contourC2_def, ite_eq_right (by linarith), ite_eq_right (not_le.mpr ht_gt2),
          ite_eq_left ht_le3,
          show Real.pi / 2 - (t - (Real.pi + (r_o - r_i))) = z.arg by dsimp [t]; ring,
          circleMap, zero_add, heq_i, Complex.norm_mul_exp_arg_mul_I]
    · left
      have hz_eq_im : z = (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [← hre_eq]
      have him_abs : r_i ≤ |z.im| ∧ |z.im| ≤ r_o := by
        rw [hz_eq_im, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          at hnorm_ge hnorm_le
        exact ⟨hnorm_ge, hnorm_le⟩
      rcases le_or_gt 0 z.im with him_nn | him_neg
      · rw [abs_of_nonneg him_nn] at him_abs
        let t := Real.pi + (r_o - z.im)
        have ht_ge1 : Real.pi ≤ t := by dsimp [t]; linarith [him_abs.2]
        have ht_le2 : t ≤ Real.pi + (r_o - r_i) := by dsimp [t]; linarith [him_abs.1]
        have ht_mem : t ∈ Set.uIcc 0 T := by
          rw [Set.uIcc_of_le (by dsimp [T]; linarith [Real.pi_pos])]
          exact ⟨by linarith [Real.pi_pos], by dsimp [T]; linarith [Real.pi_pos]⟩
        refine ⟨t, ht_mem, ?_⟩
        rcases eq_or_lt_of_le ht_ge1 with ht_eq1 | ht_gt1
        · have him_ro : z.im = r_o := by dsimp [t] at ht_eq1; linarith
          rw [← ht_eq1, contourC2_def, ite_eq_left le_rfl,
            show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, circleMap, zero_add,
            show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I by
              push_cast; ring,
            Complex.exp_pi_div_two_mul_I, hz_eq_im, him_ro]
        · rw [contourC2_def, ite_eq_right (not_le.mpr ht_gt1), ite_eq_left ht_le2, hz_eq_im]
          dsimp [t]; push_cast; ring
      · rw [abs_of_neg him_neg] at him_abs
        let t := 2 * Real.pi + (r_o - r_i) + (-z.im - r_i)
        have ht_ge3 : 2 * Real.pi + (r_o - r_i) ≤ t := by dsimp [t]; linarith [him_abs.1]
        have ht_le4 : t ≤ T := by dsimp [t, T]; linarith [him_abs.2]
        have ht_mem : t ∈ Set.uIcc 0 T := by
          rw [Set.uIcc_of_le (by dsimp [T]; linarith [Real.pi_pos])]
          exact ⟨by linarith [Real.pi_pos], ht_le4⟩
        refine ⟨t, ht_mem, ?_⟩
        rcases eq_or_lt_of_le ht_ge3 with ht_eq3 | ht_gt3
        · have him_ri : z.im = -r_i := by dsimp [t] at ht_eq3; linarith
          rw [← ht_eq3, contourC2_def, ite_eq_right (by linarith [Real.pi_pos]),
            ite_eq_right (by linarith [Real.pi_pos]), ite_eq_left le_rfl,
            show Real.pi / 2 - (2 * Real.pi + (r_o - r_i) - (Real.pi + (r_o - r_i))) =
              -(Real.pi / 2) by ring,
            circleMap, zero_add,
            show ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I = -((Real.pi : ℂ) / 2 * Complex.I) by
              push_cast; ring,
            Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I_eq, hz_eq_im, him_ri]
          push_cast; ring
        · rw [contourC2_def, ite_eq_right (by linarith [Real.pi_pos]),
            ite_eq_right (by linarith [Real.pi_pos]), ite_eq_right (not_le.mpr ht_gt3), hz_eq_im]
          dsimp [t]; push_cast; ring
  have hS_wind : ∀ z ∈ S,
      TauCeti.Contour.windingNumber (contourC2 r_i r_o) 0 T z *
        (analyticOrderNatAt (evansFunctionS2 α κ) z : ℂ) =
      if z ∈ openHalfAnnulusC2 r_i r_o then
        (analyticOrderNatAt (evansFunctionS2 α κ) z : ℂ)
      else 0 := by
    intro z hzS
    have hz0 : evansFunctionS2 α κ z = 0 := (hfin_zeros.mem_toFinset.mp hzS).2
    by_cases hzK : z ∈ K
    · rcases hK_split z hzK with ⟨t, ht, rfl⟩ | hz_in
      · exact absurd hz0 (havoid t ht)
      · rw [ite_eq_left hz_in, hwind_in z hz_in, one_mul]
    · have hz_not_in : z ∉ openHalfAnnulusC2 r_i r_o := fun hin ↦ by
        obtain ⟨h1, h2, h3⟩ := mem_openHalfAnnulusC2_iff.mp hin
        exact hzK (mem_closedHalfAnnulusC2Region_iff.mpr ⟨h1.le, h2.le, h3.le⟩)
      rw [ite_eq_right hz_not_in, hwind_out z hzK, zero_mul]
  rw [Finset.sum_congr rfl hS_wind, ← Finset.sum_filter] at hsum_zero_c
  let S_in := S.filter (· ∈ openHalfAnnulusC2 r_i r_o)
  have hsum_nat : ∑ z ∈ S_in, analyticOrderNatAt (evansFunctionS2 α κ) z = 0 := by
    exact_mod_cast hsum_zero_c
  have hno_zeros : ∀ ζ ∈ openHalfAnnulusC2 r_i r_o, evansFunctionS2 α κ ζ ≠ 0 := by
    intro ζ hζ_in hζ0
    obtain ⟨h1, h2, h3⟩ := mem_openHalfAnnulusC2_iff.mp hζ_in
    have hζ_U : ζ ∈ U := hK_sub_U (mem_closedHalfAnnulusC2Region_iff.mpr ⟨h1.le, h2.le, h3.le⟩)
    have hζ_Sin : ζ ∈ S_in := Finset.mem_filter.mpr
      ⟨hfin_zeros.mem_toFinset.mpr ⟨hU_sub_Kbig hζ_U, hζ0⟩, hζ_in⟩
    have hord_zero : analyticOrderNatAt (evansFunctionS2 α κ) ζ = 0 :=
      Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hζ_Sin).trans hsum_nat.le)
    have hne_top : analyticOrderAt (evansFunctionS2 α κ) ζ ≠ ⊤ :=
      TauCeti.analyticOrderAt_ne_top_of_zeros_subset hU_open hζ_U
        (fun w hwU hw0 ↦ hfin_zeros.mem_toFinset.mpr ⟨hU_sub_Kbig hwU, hw0⟩)
    have hcast := Nat.cast_analyticOrderNatAt hne_top
    rw [hord_zero, Nat.cast_zero] at hcast
    have hne0 : evansFunctionS2 α κ ζ ≠ 0 :=
      (hf_an ζ (hKbig_sub_Ω (hU_sub_Kbig hζ_U))).analyticOrderAt_eq_zero.mp hcast.symm
    exact hne0 hζ0
  refine ⟨hno_zeros, fun ζ hζ h_ex ↦ hno_zeros ζ hζ ?_, fun ζ hζ h_ex ↦ hno_zeros ζ hζ ?_⟩
  · exact (evansFunctionS2_eq_zero_iff_exists_memLp_eigenmode hα₀ hα₁ hκ hs₂
      (mem_openHalfAnnulusC2_iff.mp hζ).1).mpr h_ex
  · exact (evansFunctionS2_eq_zero_iff_exists_bdd_eigenmode hα₀ hα₁ hκ hs₂
      (mem_openHalfAnnulusC2_iff.mp hζ).1).mpr h_ex

end Papers.arxiv_2103_00756

end
