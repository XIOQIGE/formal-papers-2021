module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Eugeniy V. Chizhonkov,
   "Stabilization and blow-up in the relativistic model of cold collisional plasma",
   arXiv:2103.11685, https://arxiv.org/abs/2103.11685, DOI:
   https://doi.org/10.1007/s00033-021-01615-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11685.Characteristics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 3 Projective Phase System, Quadrants, and Elliptic Comparison Functions

This module formalizes the Section 3 phase-plane setup (nonrelativistic ellipse condition
`\eqref{cond0}`, projective system `\eqref{supp1}`, Quadrants I–IV, and Quadrant-IV-only gradient
blow-up) together with the basic elliptic (`0 ≤ ν < 2 √K`) Riccati comparison functions, pole
times, derivatives, and repaired $u + \lambda \leftrightarrow F$ factorization for Olga S. Rozanova
and Eugeniy V. Chizhonkov, *Stabilization and blow-up in the relativistic model of cold collisional
plasma* (`arXiv:2103.11685`).

## Main declarations

* `Papers.arxiv_2103_11685.ellipseCond`, `Papers.arxiv_2103_11685.charU`,
  `Papers.arxiv_2103_11685.charLambda`, `Papers.arxiv_2103_11685.hasDerivAt_charU`,
  `Papers.arxiv_2103_11685.hasDerivAt_charLambda`, `Papers.arxiv_2103_11685.inQuadrantI`–`IV`,
  `Papers.arxiv_2103_11685.blowup_quadrantIV_of_first_zero_charJacobian`: projective coordinates
  $(u, \lambda)$ along characteristics and proof that finite-time gradient blow-up occurs
  exclusively in Quadrant IV ($D < 0, Q < 0$).
* `Papers.arxiv_2103_11685.ellipticFreq`, `Papers.arxiv_2103_11685.ellipticAngle`,
  `Papers.arxiv_2103_11685.ellipticBlowupAngleTime`, `Papers.arxiv_2103_11685.ellipticU`,
  `Papers.arxiv_2103_11685.ellipticLambda`, `Papers.arxiv_2103_11685.ellipticF`,
  `Papers.arxiv_2103_11685.hasDerivAt_ellipticU`,
  `Papers.arxiv_2103_11685.hasDerivAt_ellipticLambda`,
  `Papers.arxiv_2103_11685.ellipticU_add_ellipticLambda_eq_mul_ellipticF`: repaired elliptic
  comparison functions, pole times $T_\pm$, ODEs, and exact $F$-factorization.

## Source correspondence

* Section 3 preamble:
  - `\eqref{cond0}` -> `Papers.arxiv_2103_11685.ellipseCond`
  - `\eqref{supp1}` -> `Papers.arxiv_2103_11685.charU`,
    `Papers.arxiv_2103_11685.charLambda`, `Papers.arxiv_2103_11685.hasDerivAt_charU`,
    `Papers.arxiv_2103_11685.hasDerivAt_charLambda`
  - Quadrants I–IV & blow-up locus -> `Papers.arxiv_2103_11685.inQuadrantI`–`IV`,
    `Papers.arxiv_2103_11685.blowup_quadrantIV_of_first_zero_charJacobian`
* Section 3.1 (elliptic formulas):
  - Repaired `\eqref{Tminus}`, $T_+$, `Remark 2.1` ->
    `Papers.arxiv_2103_11685.ellipticBlowupAngleTime`,
    `Papers.arxiv_2103_11685.ellipticU`, `Papers.arxiv_2103_11685.ellipticLambda`,
    `Papers.arxiv_2103_11685.ellipticF`,
    `Papers.arxiv_2103_11685.ellipticU_add_ellipticLambda_eq_mul_ellipticF`

## Formalization Notes

See `Papers.arxiv_2103_11685.FirstRevolutionCounterexamples` for refutations of the omitted square
roots in `\eqref{Tminus}` and $T_+$, the missing $\beta\cos\varphi_\pm$ denominators, and the
missing factors of $K_-$ and $2$ in `Remark 2.1`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2103_11685

/-! ### Section 3 preamble: projective system, quadrants, and Quadrant-IV blow-up -/

/-- Nonrelativistic ellipse condition $\beta^2 + 2\alpha - 1 < 0$ (`\eqref{cond0}`). -/
def ellipseCond (α β : ℝ) : Prop := β ^ 2 + 2 * α - 1 < 0

theorem ellipseCond_def : ellipseCond = fun α β ↦ β ^ 2 + 2 * α - 1 < 0 := by rfl

@[simp, grind =]
theorem ellipseCond_iff (α β : ℝ) : ellipseCond α β ↔ β ^ 2 + 2 * α - 1 < 0 := by rfl

/-- Projective ratio $u_c = D_c / Q_c$ along characteristics (`\eqref{supp1}`). -/
def charU (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) : ℝ :=
  charD ν P₀ E₀ ρ₀ θ / charQ ν P₀ E₀ ρ₀ θ

theorem charU_def (ν : ℝ) (P₀ E₀ : ℝ → ℝ) :
    charU ν P₀ E₀ = fun ρ₀ θ ↦ charD ν P₀ E₀ ρ₀ θ / charQ ν P₀ E₀ ρ₀ θ := by rfl

@[simp, grind =]
theorem charU_apply (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    charU ν P₀ E₀ ρ₀ θ = charD ν P₀ E₀ ρ₀ θ / charQ ν P₀ E₀ ρ₀ θ := by rfl

/-- Projective ratio $\lambda_c = (1 - D_c) / Q_c$ along characteristics (`\eqref{supp1}`). -/
def charLambda (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) : ℝ :=
  (1 - charD ν P₀ E₀ ρ₀ θ) / charQ ν P₀ E₀ ρ₀ θ

theorem charLambda_def (ν : ℝ) (P₀ E₀ : ℝ → ℝ) :
    charLambda ν P₀ E₀ = fun ρ₀ θ ↦ (1 - charD ν P₀ E₀ ρ₀ θ) / charQ ν P₀ E₀ ρ₀ θ := by rfl

@[simp, grind =]
theorem charLambda_apply (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    charLambda ν P₀ E₀ ρ₀ θ = (1 - charD ν P₀ E₀ ρ₀ θ) / charQ ν P₀ E₀ ρ₀ θ := by rfl

/-- Fundamental reciprocal identity $\lambda_c + u_c = Q_c^{-1}$ when $Q_c \ne 0$. -/
theorem charLambda_add_charU_eq_inv_charQ {ν : ℝ} {P₀ E₀ : ℝ → ℝ} {ρ₀ θ : ℝ}
    (hQ : charQ ν P₀ E₀ ρ₀ θ ≠ 0) :
    charLambda ν P₀ E₀ ρ₀ θ + charU ν P₀ E₀ ρ₀ θ = (charQ ν P₀ E₀ ρ₀ θ)⁻¹ := by
  rw [charLambda_apply, charU_apply, inv_eq_one_div]
  field_simp [hQ]
  ring

/-- Expression $u_c = \widetilde{E} / \widetilde{P}$ away from $J = 0$ and $\widetilde{P} = 0$. -/
theorem charU_eq_charETilde_div_charPTilde {ν : ℝ} {P₀ E₀ : ℝ → ℝ} {ρ₀ θ : ℝ}
    (hJ : charJacobian ν P₀ E₀ ρ₀ θ ≠ 0) (hPt : charPTilde ν P₀ E₀ ρ₀ θ ≠ 0) :
    charU ν P₀ E₀ ρ₀ θ = charETilde ν P₀ E₀ ρ₀ θ / charPTilde ν P₀ E₀ ρ₀ θ := by
  rw [charU_apply, charD_def, charQ_def]
  field_simp [hJ, hPt]

/-- Expression $\lambda_c = (1 - E_0'(\rho_0)) / \widetilde{P}$ away from $J = 0$ and
$\widetilde{P} = 0$. -/
theorem charLambda_eq_one_sub_deriv_div_charPTilde {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) {ρ₀ θ : ℝ}
    (hJ : charJacobian ν P₀ E₀ ρ₀ θ ≠ 0) (hPt : charPTilde ν P₀ E₀ ρ₀ θ ≠ 0) :
    charLambda ν P₀ E₀ ρ₀ θ = (1 - deriv E₀ ρ₀) / charPTilde ν P₀ E₀ ρ₀ θ := by
  have hJ' : 1 - deriv E₀ ρ₀ + charETilde ν P₀ E₀ ρ₀ θ ≠ 0 := by
    rwa [← charJacobian_eq_one_sub_deriv_add_charETilde hP₀ hE₀ ρ₀ θ]
  rw [charLambda_apply, charD_def, charQ_def]
  dsimp only
  rw [charJacobian_eq_one_sub_deriv_add_charETilde hP₀ hE₀ ρ₀ θ]
  field_simp [hJ', hPt]
  ring

/-- First projective ODE $\frac{\mathrm{d}u_c}{\mathrm{d}\theta} = u_c^2 + \nu u_c + K(P_c)$
(`\eqref{supp1}`) away from $J = 0$ and $Q_c = 0$. -/
theorem hasDerivAt_charU {ν : ℝ} {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 2 P₀)
    (hE₀ : ContDiff ℝ 2 E₀) (ρ₀ θ : ℝ) (hJ : charJacobian ν P₀ E₀ ρ₀ θ ≠ 0)
    (hQ : charQ ν P₀ E₀ ρ₀ θ ≠ 0) :
    HasDerivAt (charU ν P₀ E₀ ρ₀)
      (charU ν P₀ E₀ ρ₀ θ ^ 2 + ν * charU ν P₀ E₀ ρ₀ θ +
        relCurvature (charP ν P₀ E₀ ρ₀ θ)) θ := by
  have hPt : charPTilde ν P₀ E₀ ρ₀ θ ≠ 0 := fun h ↦
    hQ (by rw [charQ_def]; simp [h])
  have hD := hasDerivAt_charD hP₀ hE₀ ρ₀ θ hJ
  have hQd := hasDerivAt_charQ hP₀ hE₀ ρ₀ θ hJ
  have hfun : charU ν P₀ E₀ ρ₀ = fun t ↦ charD ν P₀ E₀ ρ₀ t / charQ ν P₀ E₀ ρ₀ t :=
    funext fun t ↦ charU_apply ν P₀ E₀ ρ₀ t
  rw [hfun]
  refine (hD.div hQd hQ).congr_deriv ?_
  dsimp only
  simp only [charD_def, charQ_def]
  field_simp [hJ, hPt]
  ring

/-- Second projective ODE $\frac{\mathrm{d}\lambda_c}{\mathrm{d}\theta} =
\lambda_c u_c + \nu \lambda_c$ (`\eqref{supp1}`) away from $J = 0$ and $Q_c = 0$. -/
theorem hasDerivAt_charLambda {ν : ℝ} {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 2 P₀)
    (hE₀ : ContDiff ℝ 2 E₀) (ρ₀ θ : ℝ) (hJ : charJacobian ν P₀ E₀ ρ₀ θ ≠ 0)
    (hQ : charQ ν P₀ E₀ ρ₀ θ ≠ 0) :
    HasDerivAt (charLambda ν P₀ E₀ ρ₀)
      (charLambda ν P₀ E₀ ρ₀ θ * charU ν P₀ E₀ ρ₀ θ + ν * charLambda ν P₀ E₀ ρ₀ θ) θ := by
  have hPt : charPTilde ν P₀ E₀ ρ₀ θ ≠ 0 := fun h ↦
    hQ (by rw [charQ_def]; simp [h])
  have hD := hasDerivAt_charD hP₀ hE₀ ρ₀ θ hJ
  have hQd := hasDerivAt_charQ hP₀ hE₀ ρ₀ θ hJ
  have hfun : charLambda ν P₀ E₀ ρ₀ = fun t ↦ (1 - charD ν P₀ E₀ ρ₀ t) / charQ ν P₀ E₀ ρ₀ t :=
    funext fun t ↦ charLambda_apply ν P₀ E₀ ρ₀ t
  rw [hfun]
  refine (((hasDerivAt_const θ (1 : ℝ)).sub hD).div hQd hQ).congr_deriv ?_
  dsimp only
  rw [charU_apply]
  simp only [charD_def, charQ_def, Pi.sub_apply]
  field_simp [hJ, hPt]
  ring

/-- Phase-plane Quadrant I: $D < 0$ and $Q > 0$. -/
def inQuadrantI (D Q : ℝ) : Prop := D < 0 ∧ 0 < Q

/-- Phase-plane Quadrant II: $D > 0$ and $Q > 0$. -/
def inQuadrantII (D Q : ℝ) : Prop := 0 < D ∧ 0 < Q

/-- Phase-plane Quadrant III: $D > 0$ and $Q < 0$. -/
def inQuadrantIII (D Q : ℝ) : Prop := 0 < D ∧ Q < 0

/-- Phase-plane Quadrant IV: $D < 0$ and $Q < 0$. -/
def inQuadrantIV (D Q : ℝ) : Prop := D < 0 ∧ Q < 0

theorem inQuadrantI_def : inQuadrantI = fun D Q ↦ D < 0 ∧ 0 < Q := by rfl
theorem inQuadrantII_def : inQuadrantII = fun D Q ↦ 0 < D ∧ 0 < Q := by rfl
theorem inQuadrantIII_def : inQuadrantIII = fun D Q ↦ 0 < D ∧ Q < 0 := by rfl
theorem inQuadrantIV_def : inQuadrantIV = fun D Q ↦ D < 0 ∧ Q < 0 := by rfl

@[simp, grind =] theorem inQuadrantI_iff (D Q : ℝ) : inQuadrantI D Q ↔ D < 0 ∧ 0 < Q := by rfl
@[simp, grind =] theorem inQuadrantII_iff (D Q : ℝ) : inQuadrantII D Q ↔ 0 < D ∧ 0 < Q := by rfl
@[simp, grind =] theorem inQuadrantIII_iff (D Q : ℝ) : inQuadrantIII D Q ↔ 0 < D ∧ Q < 0 := by rfl
@[simp, grind =] theorem inQuadrantIV_iff (D Q : ℝ) : inQuadrantIV D Q ↔ D < 0 ∧ Q < 0 := by rfl

/-- Along any characteristic with $J(\rho_0, \theta) > 0$, positive density $D_c < 1$ is
equivalent to $1 - E_0'(\rho_0) > 0$. -/
theorem charD_lt_one_iff_of_charJacobian_pos {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) {ρ₀ θ : ℝ}
    (hJ : 0 < charJacobian ν P₀ E₀ ρ₀ θ) :
    charD ν P₀ E₀ ρ₀ θ < 1 ↔ 0 < 1 - deriv E₀ ρ₀ := by
  have hsub := charETilde_sub_charJacobian (ν := ν) hP₀ hE₀ ρ₀ θ
  rw [charD_def]
  dsimp only
  rw [div_lt_one hJ]
  constructor <;> intro h <;> linarith

/-- Quadrant-IV blow-up theorem: whenever initial electron density is positive
($1 - E_0'(\rho_0) > 0$) and $\theta_* > 0$ is the first zero of $J(\rho_0, \theta)$, as
$\theta \to \theta_*^-$ the phase-plane trajectory $(D_c, Q_c)$ enters and remains in Quadrant IV
($D_c < 0, Q_c < 0$), both $D_c \to -\infty$ and $Q_c \to -\infty$, and no $C^1$ Eulerian plasma
solution can exist on $\mathbb{R} \times [0, \theta_*]$. -/
theorem blowup_quadrantIV_of_first_zero_charJacobian {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ θs : ℝ}
    (h1α : 0 < 1 - deriv E₀ ρ₀) (hθs : 0 < θs)
    (hJ_pos : ∀ θ ∈ Ico 0 θs, 0 < charJacobian ν P₀ E₀ ρ₀ θ)
    (hJ_zero : charJacobian ν P₀ E₀ ρ₀ θs = 0) :
    (∀ᶠ θ in 𝓝[<] θs, inQuadrantIV (charD ν P₀ E₀ ρ₀ θ) (charQ ν P₀ E₀ ρ₀ θ)) ∧
    Tendsto (charD ν P₀ E₀ ρ₀) (𝓝[<] θs) atBot ∧
    Tendsto (charQ ν P₀ E₀ ρ₀) (𝓝[<] θs) atBot ∧
    ¬ ∃ P E : ℝ × ℝ → ℝ, IsC1PlasmaSolution ν P₀ E₀ (Icc 0 θs) P E := by
  have hP₀1 : ContDiff ℝ 1 P₀ := hP₀.of_le one_le_two
  have hE₀1 : ContDiff ℝ 1 E₀ := hE₀.of_le one_le_two
  let Pt := charPTilde ν P₀ E₀ ρ₀
  let Et := charETilde ν P₀ E₀ ρ₀
  let J := charJacobian ν P₀ E₀ ρ₀
  have hEt_val : Et θs = -(1 - deriv E₀ ρ₀) := by
    have hsub := charETilde_sub_charJacobian (ν := ν) hP₀1 hE₀1 ρ₀ θs
    change Et θs - J θs = deriv E₀ ρ₀ - 1 at hsub
    change J θs = 0 at hJ_zero
    linarith
  have hEt_neg : Et θs < 0 := by linarith
  have hJ_der := hasDerivAt_charJacobian (ν := ν) hP₀ hE₀ ρ₀ θs
  have hPt_der := (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ θs).1
  have hEt_der := (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ θs).2
  have hJ_ev_pos : ∀ᶠ θ in 𝓝[<] θs, 0 < J θ := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨θs, hθs, fun θ hdist hlt ↦ hJ_pos θ ⟨?_, hlt⟩⟩
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.1 hdist).1]
  have hJ_tendsto0 : Tendsto J (𝓝[<] θs) (𝓝 0) :=
    hJ_zero ▸ hJ_der.continuousAt.continuousWithinAt.tendsto
  have hJ_inv : Tendsto (fun θ ↦ (J θ)⁻¹) (𝓝[<] θs) atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hJ_tendsto0 hJ_ev_pos)
  have hEt_ev_neg : ∀ᶠ θ in 𝓝[<] θs, Et θ < 0 :=
    hEt_der.continuousAt.continuousWithinAt.tendsto.eventually (isOpen_Iio.mem_nhds hEt_neg)
  have hD_bot : Tendsto (charD ν P₀ E₀ ρ₀) (𝓝[<] θs) atBot := by
    have hfun : charD ν P₀ E₀ ρ₀ = fun θ ↦ -((-Et θ) * (J θ)⁻¹) :=
      funext fun θ ↦ by simp [charD_def, div_eq_mul_inv, Et, J]
    rw [hfun]
    exact tendsto_neg_atTop_atBot.comp
      (Tendsto.pos_mul_atTop (by linarith : 0 < -Et θs)
        hEt_der.continuousAt.continuousWithinAt.tendsto.neg hJ_inv)
  have hJ_der_le : relCurvature (charP ν P₀ E₀ ρ₀ θs) * Pt θs ≤ 0 := by
    have hslope : Tendsto (fun θ ↦ (J θ - J θs) / (θ - θs)) (𝓝[<] θs)
        (𝓝 (relCurvature (charP ν P₀ E₀ ρ₀ θs) * Pt θs)) :=
      ((hasDerivAt_iff_tendsto_slope.1 hJ_der).mono_left
        (nhdsWithin_mono θs (show Iio θs ⊆ {θs}ᶜ from fun _ h ↦ h.ne))).congr fun θ ↦ by
        simp [slope_def_field, J]
    refine le_of_tendsto hslope ?_
    filter_upwards [hJ_ev_pos, self_mem_nhdsWithin] with θ hJp (hθ : θ < θs)
    change J θs = 0 at hJ_zero
    rw [hJ_zero, sub_zero]
    exact (div_neg_of_pos_of_neg hJp (sub_neg.2 hθ)).le
  have hPt_le : Pt θs ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have := mul_pos (relCurvature_pos (charP ν P₀ E₀ ρ₀ θs)) hgt
    linarith
  have hPt_ev_neg : ∀ᶠ θ in 𝓝[<] θs, Pt θ < 0 := by
    rcases lt_or_eq_of_le hPt_le with hPt_lt | hPt_eq
    · exact hPt_der.continuousAt.continuousWithinAt.tendsto.eventually (isOpen_Iio.mem_nhds hPt_lt)
    · have hPt_der' : HasDerivAt Pt (1 - deriv E₀ ρ₀) θs := by
        refine hPt_der.congr_deriv ?_
        rw [show charPTilde ν P₀ E₀ ρ₀ θs = Pt θs from rfl, hPt_eq,
          show charETilde ν P₀ E₀ ρ₀ θs = Et θs from rfl, hEt_val]
        ring
      have hslopeP : Tendsto (fun θ ↦ (Pt θ - Pt θs) / (θ - θs)) (𝓝[<] θs)
          (𝓝 (1 - deriv E₀ ρ₀)) :=
        ((hasDerivAt_iff_tendsto_slope.1 hPt_der').mono_left
          (nhdsWithin_mono θs (show Iio θs ⊆ {θs}ᶜ from fun _ h ↦ h.ne))).congr fun θ ↦ by
          simp [slope_def_field, Pt]
      filter_upwards [hslopeP.eventually (isOpen_Ioi.mem_nhds h1α), self_mem_nhdsWithin]
        with θ hsp (hθ : θ < θs)
      have hneg := mul_neg_of_pos_of_neg hsp (sub_neg.2 hθ)
      rwa [div_mul_cancel₀ _ (sub_neg.2 hθ).ne, hPt_eq, sub_zero] at hneg
  have hQ_bot : Tendsto (charQ ν P₀ E₀ ρ₀) (𝓝[<] θs) atBot := by
    rcases lt_or_eq_of_le hPt_le with hPt_lt | hPt_eq
    · have heq : charQ ν P₀ E₀ ρ₀ = fun θ ↦ -((-Pt θ) * (J θ)⁻¹) :=
        funext fun θ ↦ by simp [charQ_def, div_eq_mul_inv, Pt, J]
      rw [heq]
      exact tendsto_neg_atTop_atBot.comp
        (Tendsto.pos_mul_atTop (by linarith : 0 < -Pt θs)
          hPt_der.continuousAt.continuousWithinAt.tendsto.neg hJ_inv)
    · have hPt_der' : HasDerivAt Pt (1 - deriv E₀ ρ₀) θs := by
        refine hPt_der.congr_deriv ?_
        rw [show charPTilde ν P₀ E₀ ρ₀ θs = Pt θs from rfl, hPt_eq,
          show charETilde ν P₀ E₀ ρ₀ θs = Et θs from rfl, hEt_val]
        ring
      have hJ_der' : HasDerivAt J 0 θs := by
        refine hJ_der.congr_deriv ?_
        rw [show charPTilde ν P₀ E₀ ρ₀ θs = Pt θs from rfl, hPt_eq, mul_zero]
      have hslopeJ : Tendsto (fun θ ↦ (J θ - J θs) / (θ - θs)) (𝓝[<] θs) (𝓝 0) :=
        ((hasDerivAt_iff_tendsto_slope.1 hJ_der').mono_left
          (nhdsWithin_mono θs (show Iio θs ⊆ {θs}ᶜ from fun _ h ↦ h.ne))).congr fun θ ↦ by
          simp [slope_def_field, J]
      have hslopeP : Tendsto (fun θ ↦ (Pt θ - Pt θs) / (θ - θs)) (𝓝[<] θs)
          (𝓝 (1 - deriv E₀ ρ₀)) :=
        ((hasDerivAt_iff_tendsto_slope.1 hPt_der').mono_left
          (nhdsWithin_mono θs (show Iio θs ⊆ {θs}ᶜ from fun _ h ↦ h.ne))).congr fun θ ↦ by
          simp [slope_def_field, Pt]
      have hinvQ_tendsto : Tendsto (fun θ ↦ J θ / Pt θ) (𝓝[<] θs) (𝓝 0) := by
        have hquot := hslopeJ.div hslopeP h1α.ne'
        rw [zero_div] at hquot
        refine hquot.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < θs)
        have hne : θ - θs ≠ 0 := sub_ne_zero.2 hθ.ne
        change J θs = 0 at hJ_zero
        change ((J θ - J θs) / (θ - θs)) / ((Pt θ - Pt θs) / (θ - θs)) = J θ / Pt θ
        rw [hJ_zero, hPt_eq, sub_zero, sub_zero, div_div_div_cancel_right₀ hne]
      have hinvQ_neg : ∀ᶠ θ in 𝓝[<] θs, J θ / Pt θ < 0 := by
        filter_upwards [hJ_ev_pos, hPt_ev_neg] with θ hJp hPn
        exact div_neg_of_pos_of_neg hJp hPn
      have hQ_eq : charQ ν P₀ E₀ ρ₀ = fun θ ↦ (J θ / Pt θ)⁻¹ :=
        funext fun θ ↦ by simp [charQ_def, Pt, J, inv_div]
      rw [hQ_eq]
      exact Tendsto.inv_tendsto_nhdsLT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinvQ_tendsto hinvQ_neg)
  have hQ4 : ∀ᶠ θ in 𝓝[<] θs, inQuadrantIV (charD ν P₀ E₀ ρ₀ θ) (charQ ν P₀ E₀ ρ₀ θ) := by
    filter_upwards [hJ_ev_pos, hEt_ev_neg, hPt_ev_neg] with θ hJp hEn hPn
    rw [inQuadrantIV_iff, charD_def, charQ_def]
    exact ⟨div_neg_of_neg_of_pos hEn hJp, div_neg_of_neg_of_pos hPn hJp⟩
  have hnoC1 : ¬ ∃ P E : ℝ × ℝ → ℝ, IsC1PlasmaSolution ν P₀ E₀ (Icc 0 θs) P E :=
    not_isC1PlasmaSolution_of_charJacobian_eq_zero hP₀1 hE₀1 hθs.le hJ_zero
      (Or.inr (by simpa [Et] using hEt_neg.ne))
  exact ⟨hQ4, hD_bot, hQ_bot, hnoC1⟩

/-! ### Section 3.1 elliptic comparison formulas and $F$-factorization -/

/-- Elliptic oscillation frequency $\widetilde{K} = \sqrt{K - \nu^2 / 4}$ when $0 \le \nu <
2\sqrt{K}$. -/
def ellipticFreq (K ν : ℝ) : ℝ := √(K - ν ^ 2 / 4)

theorem ellipticFreq_def : ellipticFreq = fun K ν ↦ √(K - ν ^ 2 / 4) := by rfl

@[simp, grind =]
theorem ellipticFreq_apply (K ν : ℝ) : ellipticFreq K ν = √(K - ν ^ 2 / 4) := by rfl

theorem ellipticFreq_pos {K ν : ℝ} (hK : ν ^ 2 / 4 < K) : 0 < ellipticFreq K ν :=
  Real.sqrt_pos.2 (sub_pos.2 hK)

theorem ellipticFreq_sq {K ν : ℝ} (hK : ν ^ 2 / 4 < K) : ellipticFreq K ν ^ 2 = K - ν ^ 2 / 4 :=
  Real.sq_sqrt (sub_pos.2 hK).le

/-- Elliptic phase angle $\varphi(\theta) = \widetilde{K}\theta + \arctan\frac{u_0 + \nu/2}
{\widetilde{K}}$. -/
def ellipticAngle (K ν u₀ θ : ℝ) : ℝ :=
  ellipticFreq K ν * θ + Real.arctan ((u₀ + ν / 2) / ellipticFreq K ν)

theorem ellipticAngle_def :
    ellipticAngle = fun K ν u₀ θ ↦
      ellipticFreq K ν * θ + Real.arctan ((u₀ + ν / 2) / ellipticFreq K ν) := by rfl

@[simp, grind =]
theorem ellipticAngle_apply (K ν u₀ θ : ℝ) :
    ellipticAngle K ν u₀ θ =
      ellipticFreq K ν * θ + Real.arctan ((u₀ + ν / 2) / ellipticFreq K ν) := by rfl

/-- Repaired first pole time $T(K, \nu, u_0) = \frac{1}{\widetilde{K}}\bigl(\frac{\pi}{2} -
\arctan\frac{u_0 + \nu/2}{\widetilde{K}}\bigr)$ (fixing the missing square root in `\eqref{Tminus}`
and $T_+$). -/
def ellipticBlowupAngleTime (K ν u₀ : ℝ) : ℝ :=
  (Real.pi / 2 - Real.arctan ((u₀ + ν / 2) / ellipticFreq K ν)) / ellipticFreq K ν

theorem ellipticBlowupAngleTime_def :
    ellipticBlowupAngleTime = fun K ν u₀ ↦
      (Real.pi / 2 - Real.arctan ((u₀ + ν / 2) / ellipticFreq K ν)) / ellipticFreq K ν := by rfl

@[simp, grind =]
theorem ellipticBlowupAngleTime_apply (K ν u₀ : ℝ) :
    ellipticBlowupAngleTime K ν u₀ =
      (Real.pi / 2 - Real.arctan ((u₀ + ν / 2) / ellipticFreq K ν)) / ellipticFreq K ν := by rfl

theorem ellipticBlowupAngleTime_pos {K ν : ℝ} (hK : ν ^ 2 / 4 < K) (u₀ : ℝ) :
    0 < ellipticBlowupAngleTime K ν u₀ :=
  div_pos (sub_pos.2 (Real.arctan_lt_pi_div_two _)) (ellipticFreq_pos hK)

theorem ellipticAngle_at_blowupTime {K ν : ℝ} (hK : ν ^ 2 / 4 < K) (u₀ : ℝ) :
    ellipticAngle K ν u₀ (ellipticBlowupAngleTime K ν u₀) = Real.pi / 2 := by
  rw [ellipticAngle_apply, ellipticBlowupAngleTime_apply,
    mul_div_cancel₀ _ (ellipticFreq_pos hK).ne']
  ring

theorem ellipticAngle_mem_Ioo_of_mem_Ico {K ν : ℝ} (hK : ν ^ 2 / 4 < K) (u₀ θ : ℝ)
    (hθ : θ ∈ Ico 0 (ellipticBlowupAngleTime K ν u₀)) :
    ellipticAngle K ν u₀ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hω : 0 < ellipticFreq K ν := ellipticFreq_pos hK
  rw [ellipticAngle_apply]
  refine ⟨?_, ?_⟩
  · have h1 : -(Real.pi / 2) < Real.arctan ((u₀ + ν / 2) / ellipticFreq K ν) :=
      Real.neg_pi_div_two_lt_arctan _
    have h2 : 0 ≤ ellipticFreq K ν * θ := mul_nonneg hω.le hθ.1
    linarith
  · have hlt := (lt_div_iff₀' hω).1 hθ.2
    linarith

theorem cos_ellipticAngle_pos_of_mem_Ico {K ν : ℝ} (hK : ν ^ 2 / 4 < K) (u₀ θ : ℝ)
    (hθ : θ ∈ Ico 0 (ellipticBlowupAngleTime K ν u₀)) :
    0 < Real.cos (ellipticAngle K ν u₀ θ) :=
  Real.cos_pos_of_mem_Ioo (ellipticAngle_mem_Ioo_of_mem_Ico hK u₀ θ hθ)

/-- Constant-curvature elliptic comparison function
$u(K, \nu, u_0, \theta) = -\frac{\nu}{2} + \widetilde{K} \tan \varphi(\theta)$. -/
def ellipticU (K ν u₀ θ : ℝ) : ℝ :=
  -(ν / 2) + ellipticFreq K ν * Real.tan (ellipticAngle K ν u₀ θ)

theorem ellipticU_def :
    ellipticU = fun K ν u₀ θ ↦
      -(ν / 2) + ellipticFreq K ν * Real.tan (ellipticAngle K ν u₀ θ) := by rfl

@[simp, grind =]
theorem ellipticU_apply (K ν u₀ θ : ℝ) :
    ellipticU K ν u₀ θ = -(ν / 2) + ellipticFreq K ν * Real.tan (ellipticAngle K ν u₀ θ) := by rfl

theorem ellipticU_zero {K ν : ℝ} (hK : ν ^ 2 / 4 < K) (u₀ : ℝ) :
    ellipticU K ν u₀ 0 = u₀ := by
  rw [ellipticU_apply, ellipticAngle_apply, mul_zero, zero_add, Real.tan_arctan,
    mul_div_cancel₀ _ (ellipticFreq_pos hK).ne']
  ring

/-- Constant-curvature elliptic comparison function
$\lambda(K, \nu, \alpha, \beta, \theta) = \frac{1 - \alpha}{\beta} e^{\nu\theta/2}
\frac{\sqrt{1 + \tan^2 \varphi(\theta)}}{\sqrt{(u_0 + \nu/2)^2 / \widetilde{K}^2 + 1}}$. -/
def ellipticLambda (K ν α β θ : ℝ) : ℝ :=
  ((1 - α) / β) * Real.exp (ν * θ / 2) * √(1 + Real.tan (ellipticAngle K ν (α / β) θ) ^ 2) /
    √(((α / β + ν / 2) / ellipticFreq K ν) ^ 2 + 1)

theorem ellipticLambda_def :
    ellipticLambda = fun K ν α β θ ↦
      ((1 - α) / β) * Real.exp (ν * θ / 2) * √(1 + Real.tan (ellipticAngle K ν (α / β) θ) ^ 2) /
        √(((α / β + ν / 2) / ellipticFreq K ν) ^ 2 + 1) := by rfl

@[simp, grind =]
theorem ellipticLambda_apply (K ν α β θ : ℝ) :
    ellipticLambda K ν α β θ =
      ((1 - α) / β) * Real.exp (ν * θ / 2) * √(1 + Real.tan (ellipticAngle K ν (α / β) θ) ^ 2) /
        √(((α / β + ν / 2) / ellipticFreq K ν) ^ 2 + 1) := by rfl

theorem ellipticLambda_zero (K ν α β : ℝ) : ellipticLambda K ν α β 0 = (1 - α) / β := by
  rw [ellipticLambda_apply, ellipticAngle_apply]
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one, zero_add, Real.tan_arctan]
  have hpos : 0 < √(1 + ((α / β + ν / 2) / ellipticFreq K ν) ^ 2) := by positivity
  rw [show √(((α / β + ν / 2) / ellipticFreq K ν) ^ 2 + 1) =
      √(1 + ((α / β + ν / 2) / ellipticFreq K ν) ^ 2) by ring_nf]
  exact mul_div_cancel_right₀ _ hpos.ne'

/-- Exact Hill-denominator function (repairing `Remark 2.1`'s missing factors of `K_-` and `2`):
$F(K, \nu, \alpha, \beta, \theta) = 1 - \alpha + \bigl(\frac{\nu\alpha + 2 K \beta}
{2\widetilde{K}} \sin(\widetilde{K}\theta) + \alpha \cos(\widetilde{K}\theta)\bigr)
e^{-\nu\theta/2}$. -/
def ellipticF (K ν α β θ : ℝ) : ℝ :=
  1 - α + ((ν * α + 2 * K * β) / (2 * ellipticFreq K ν) * Real.sin (ellipticFreq K ν * θ) +
    α * Real.cos (ellipticFreq K ν * θ)) * Real.exp (-(ν * θ / 2))

theorem ellipticF_def :
    ellipticF = fun K ν α β θ ↦
      1 - α + ((ν * α + 2 * K * β) / (2 * ellipticFreq K ν) * Real.sin (ellipticFreq K ν * θ) +
        α * Real.cos (ellipticFreq K ν * θ)) * Real.exp (-(ν * θ / 2)) := by rfl

@[simp, grind =]
theorem ellipticF_apply (K ν α β θ : ℝ) :
    ellipticF K ν α β θ =
      1 - α + ((ν * α + 2 * K * β) / (2 * ellipticFreq K ν) * Real.sin (ellipticFreq K ν * θ) +
        α * Real.cos (ellipticFreq K ν * θ)) * Real.exp (-(ν * θ / 2)) := by rfl

theorem ellipticF_zero (K ν α β : ℝ) : ellipticF K ν α β 0 = 1 := by
  simp [ellipticF_apply]

/-- Derivative of `ellipticU`: $u' = u^2 + \nu u + K$ when $\cos \varphi(\theta) \ne 0$. -/
theorem hasDerivAt_ellipticU {K ν : ℝ} (hK : ν ^ 2 / 4 < K) (u₀ θ : ℝ)
    (hcos : Real.cos (ellipticAngle K ν u₀ θ) ≠ 0) :
    HasDerivAt (ellipticU K ν u₀) (ellipticU K ν u₀ θ ^ 2 + ν * ellipticU K ν u₀ θ + K) θ := by
  have hω_sq := ellipticFreq_sq hK
  have hφ : HasDerivAt (ellipticAngle K ν u₀) (ellipticFreq K ν) θ := by
    have heq : ellipticAngle K ν u₀ = fun t ↦
        ellipticFreq K ν * t + Real.arctan ((u₀ + ν / 2) / ellipticFreq K ν) :=
      funext fun t ↦ ellipticAngle_apply K ν u₀ t
    rw [heq]
    have hmul : HasDerivAt (fun t : ℝ ↦ ellipticFreq K ν * t) (ellipticFreq K ν) θ := by
      simpa using (hasDerivAt_id θ).const_mul (ellipticFreq K ν)
    exact hmul.add_const _
  have htan := (Real.hasDerivAt_tan hcos).comp θ hφ
  have hfun : ellipticU K ν u₀ =
      fun t ↦ -(ν / 2) + ellipticFreq K ν * Real.tan (ellipticAngle K ν u₀ t) :=
    funext fun t ↦ ellipticU_apply K ν u₀ t
  rw [hfun]
  refine ((htan.const_mul (ellipticFreq K ν)).const_add (-(ν / 2))).congr_deriv ?_
  dsimp only
  rw [div_eq_mul_inv, Real.tan_eq_sin_div_cos]
  field_simp [hcos]
  have htr := Real.sin_sq_add_cos_sq (ellipticAngle K ν u₀ θ)
  linear_combination (4 * ellipticFreq K ν ^ 2) * htr.symm +
    (4 * Real.cos (ellipticAngle K ν u₀ θ) ^ 2) * hω_sq

/-- Algebraic simplification of `ellipticLambda` when $\cos \varphi(\theta) > 0$. -/
theorem ellipticLambda_eq_div_cos {K ν α β θ : ℝ}
    (hcos : 0 < Real.cos (ellipticAngle K ν (α / β) θ)) :
    ellipticLambda K ν α β θ =
      ((1 - α) / β) * Real.exp (ν * θ / 2) /
        (Real.cos (ellipticAngle K ν (α / β) θ) *
          √(((α / β + ν / 2) / ellipticFreq K ν) ^ 2 + 1)) := by
  rw [ellipticLambda_apply, Real.tan_eq_sin_div_cos]
  have hsq : 1 + (Real.sin (ellipticAngle K ν (α / β) θ) /
      Real.cos (ellipticAngle K ν (α / β) θ)) ^ 2 =
      (Real.cos (ellipticAngle K ν (α / β) θ) ^ 2)⁻¹ := by
    field_simp [hcos.ne']
    linarith [Real.sin_sq_add_cos_sq (ellipticAngle K ν (α / β) θ)]
  rw [hsq, Real.sqrt_inv, Real.sqrt_sq hcos.le]
  ring

/-- Derivative of `ellipticLambda`: $\lambda' = \lambda u + \nu \lambda$ when
$\cos \varphi(\theta) > 0$. -/
theorem hasDerivAt_ellipticLambda {K ν : ℝ} (_hK : ν ^ 2 / 4 < K) (α β θ : ℝ)
    (hcos : 0 < Real.cos (ellipticAngle K ν (α / β) θ)) :
    HasDerivAt (ellipticLambda K ν α β)
      (ellipticLambda K ν α β θ * ellipticU K ν (α / β) θ +
        ν * ellipticLambda K ν α β θ) θ := by
  let C := ((1 - α) / β) / √(((α / β + ν / 2) / ellipticFreq K ν) ^ 2 + 1)
  let g : ℝ → ℝ := fun t ↦ C * Real.exp (ν * t / 2) / Real.cos (ellipticAngle K ν (α / β) t)
  have hφ : HasDerivAt (ellipticAngle K ν (α / β)) (ellipticFreq K ν) θ := by
    have heq : ellipticAngle K ν (α / β) = fun t ↦
        ellipticFreq K ν * t + Real.arctan ((α / β + ν / 2) / ellipticFreq K ν) :=
      funext fun t ↦ ellipticAngle_apply K ν (α / β) t
    rw [heq]
    have hmul : HasDerivAt (fun t : ℝ ↦ ellipticFreq K ν * t) (ellipticFreq K ν) θ := by
      simpa using (hasDerivAt_id θ).const_mul (ellipticFreq K ν)
    exact hmul.add_const _
  have hnum : HasDerivAt (fun t ↦ C * Real.exp (ν * t / 2))
      (C * (Real.exp (ν * θ / 2) * (ν / 2))) θ := by
    have hlin : (fun t ↦ ν * t / 2) = fun t ↦ (ν / 2) * t := funext fun t ↦ by ring
    have hexp : HasDerivAt (fun t ↦ ν * t / 2) (ν / 2) θ := by
      rw [hlin]
      simpa using (hasDerivAt_id θ).const_mul (ν / 2)
    exact hexp.exp.const_mul C
  have hden : HasDerivAt (fun t ↦ Real.cos (ellipticAngle K ν (α / β) t))
      (-Real.sin (ellipticAngle K ν (α / β) θ) * ellipticFreq K ν) θ :=
    (Real.hasDerivAt_cos _).comp θ hφ
  have hg := hnum.div hden hcos.ne'
  have hev : g =ᶠ[𝓝 θ] ellipticLambda K ν α β := by
    have hcont : ContinuousAt (fun t ↦ Real.cos (ellipticAngle K ν (α / β) t)) θ :=
      hden.continuousAt
    exact (hcont.eventually (isOpen_Ioi.mem_nhds hcos)).mono fun t ht ↦ by
      rw [ellipticLambda_eq_div_cos ht]
      dsimp [g, C]
      ring
  refine (hg.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [ellipticLambda_eq_div_cos hcos, ellipticU_apply, Real.tan_eq_sin_div_cos]
  dsimp [C]
  field_simp [hcos.ne']
  ring

/-- Repaired exact algebraic identity relating `ellipticU + ellipticLambda` to `ellipticF` (fixing
the omitted $\beta \cos\varphi_\pm(\theta)$ denominators on lines 431 and 469 and the missing
factors of $K_-$ and $2$ in `Remark 2.1` line 471):
$u(\theta) + \lambda(\theta) = \frac{\exp(\nu\theta / 2)}{\beta \cos\varphi(\theta)
\sqrt{((u_0 + \nu/2)/\widetilde{K})^2 + 1}}\, F(\theta)$. -/
theorem ellipticU_add_ellipticLambda_eq_mul_ellipticF {K ν α β θ : ℝ}
    (hK : ν ^ 2 / 4 < K) (hβ : β ≠ 0)
    (hcos : 0 < Real.cos (ellipticAngle K ν (α / β) θ)) :
    ellipticU K ν (α / β) θ + ellipticLambda K ν α β θ =
      Real.exp (ν * θ / 2) /
        (β * Real.cos (ellipticAngle K ν (α / β) θ) *
          √(((α / β + ν / 2) / ellipticFreq K ν) ^ 2 + 1)) *
        ellipticF K ν α β θ := by
  let ω := ellipticFreq K ν
  have hω : 0 < ω := ellipticFreq_pos hK
  have hω2 : ω ^ 2 = K - ν ^ 2 / 4 := ellipticFreq_sq hK
  let r : ℝ := ((α / β + ν / 2) / ω)
  let R : ℝ := √(r ^ 2 + 1)
  have hR_pos : 0 < R := by positivity
  have hR2 : R ^ 2 = r ^ 2 + 1 := Real.sq_sqrt (by positivity)
  let φ₀ := Real.arctan r
  have hc₀ : Real.cos φ₀ = R⁻¹ := by
    rw [Real.cos_arctan, one_div]; simp [R, r, add_comm]
  have hs₀ : Real.sin φ₀ = r * R⁻¹ := by
    rw [Real.sin_arctan, div_eq_mul_inv, show √(1 + r ^ 2) = R by dsimp [R]; rw [add_comm]]
  have hφ_add : ellipticAngle K ν (α / β) θ = ω * θ + φ₀ := by
    rw [ellipticAngle_apply]
  have hcos_add : Real.cos (ellipticAngle K ν (α / β) θ) =
      (Real.cos (ω * θ) - r * Real.sin (ω * θ)) / R := by
    rw [hφ_add, Real.cos_add, hc₀, hs₀]; ring
  have hsin_add : Real.sin (ellipticAngle K ν (α / β) θ) =
      (Real.sin (ω * θ) + r * Real.cos (ω * θ)) / R := by
    rw [hφ_add, Real.sin_add, hc₀, hs₀]; ring
  have hexp : Real.exp (ν * θ / 2) * Real.exp (-(ν * θ / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [ellipticU_apply, ellipticLambda_eq_div_cos hcos, ellipticF_apply, Real.tan_eq_sin_div_cos]
  change -(ν / 2) + ω * (Real.sin (ellipticAngle K ν (α / β) θ) /
      Real.cos (ellipticAngle K ν (α / β) θ)) +
      (1 - α) / β * Real.exp (ν * θ / 2) /
        (Real.cos (ellipticAngle K ν (α / β) θ) * R) =
    Real.exp (ν * θ / 2) / (β * Real.cos (ellipticAngle K ν (α / β) θ) * R) *
      (1 - α + ((ν * α + 2 * K * β) / (2 * ω) * Real.sin (ω * θ) + α * Real.cos (ω * θ)) *
        Real.exp (-(ν * θ / 2)))
  have hcos_ne := hcos.ne'
  field_simp [hβ, hcos_ne, hR_pos.ne', hω.ne']
  rw [hcos_add, hsin_add]
  dsimp only [r]
  field_simp [hβ, hR_pos.ne', hω.ne']
  have hω_sub : ellipticFreq K ν ^ 2 = K - ν ^ 2 / 4 := hω2
  linear_combination
    (-2 * (Real.sin (ω * θ) * (ν * α + 2 * β * K) + 2 * ω * α * Real.cos (ω * θ))) * hexp +
      (4 * β * Real.sin (ω * θ)) * hω_sub

end Papers.arxiv_2103_11685

end

end
