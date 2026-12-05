module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Kumar, Mark F. Flanagan, Daniel
   Benevides da Costa, and Le-Nam Tran, "On the Secrecy Rate of Downlink NOMA in Underlay
   Spectrum Sharing with Imperfect CSI", arXiv:2105.07398 (v1),
   https://arxiv.org/abs/2105.07398. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07398.SecrecyIntegrals

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Closed-Form Ergodic Secrecy Rate Definitions and Theorems 1 and 2

Formalization of the closed-form integral terms $\mathscr{I}_{\mathrm{s},1},\ldots,
\mathscr{I}_{\mathrm{s},4}$, $\mathscr{I}_{\mathrm{w},1},\ldots,\mathscr{I}_{\mathrm{w},4}$,
$\mathcal{I}_{\mathrm{s}}$, $\mathcal{I}_{\mathrm{w}}$ and Theorems 1 and 2 from Section III,
Section IV, and Appendices A–B of Kumar, Flanagan, da Costa, and Tran (`arXiv:2105.07398v1`).

## Main declarations

- **Closed-form strong-user ESR (Theorem 1, Eqs. (2)–(6))**:
  `strongIntegral1`, `strongIntegral2`, `strongIntegral3`, `strongIntegral4`, `strongUserESRClosed`,
  `strongUserESR_eq_closed`, `strongUserESR_eq_closed_of_nonresonant`.
- **Closed-form weak-user ESR (Theorem 2, Eqs. (10)–(14))**:
  `weakIntegral1`, `weakIntegral2`, `weakIntegral3`, `weakIntegral4`, `weakUserESRClosed`,
  `weakUserESR_eq_closed`, `weakUserESR_eq_closed_of_nonresonant`.
- **Closed-form NOMA ESSR**: `nomaSumSecrecyRateClosed`, `nomaSumSecrecyRate_eq_closed`.
- **Closed-form asymptotic ($I_{\mathrm{p}} \to \infty$) definitions (Eqs. (16)–(18))**:
  `asympStrongIntegral`, `asympWeakIntegral`, `asympNomaSumSecrecyRateClosed`.

## Source correspondence

- `Invited.tex` (`arXiv:2105.07398v1`, Sections III–IV and Appendices A–B, Theorems 1–2,
  Eqs. (2)–(6), (10)–(14), and (16)–(18)).

## Implementation notes

- In Eq. (6), the source prints $\Xi_{\ell,2}$ as a typographical misprint for
  $\Xi_{\ell,\mathrm{e}}$ (compare Eq. (23) and Eq. (17)); `strongIntegral4` uses the intended
  `xiStrongEave`.
- In Section III, the definition of $\Xi_{\ell,\mathrm{e}}$ following Eq. (2) writes
  $\tilde{\Omega}^{-1}$ for $\tilde{\Omega}_{\mathrm{e}}^{-1}$.
-/

@[expose] public section

namespace Papers.arxiv_2105_07398

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Closed-Form Expressions for Strong, Weak, and Asymptotic Secrecy Rates -/

section ClosedFormDefinitions

/-- First closed-form integral term $\mathscr{I}_{\mathrm{s,1}}$ (Eq. (3)) in the
strong user's ergodic secrecy rate. -/
noncomputable def strongIntegral1 {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) : ℝ :=
  -Real.logb 2 (Real.exp 1) * aS *
    (∑ ℓ : Fin 3, hatACoeff sigmaSq aS OmegaN OmegaF ℓ *
      (xiStrong OmegaN OmegaF ℓ *
        expLogIntegralJ1 Pmax sigmaSq (aS * xiStrong OmegaN OmegaF ℓ) -
        hatCalCEave sigmaSq aS OmegaE * xiStrongEave OmegaN OmegaF OmegaE ℓ *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ))) *
    (∑ η : PrimaryBinaryVec M, kappaSign η *
      (1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax))))

theorem strongIntegral1_def {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    strongIntegral1 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      -Real.logb 2 (Real.exp 1) * aS *
        (∑ ℓ : Fin 3, hatACoeff sigmaSq aS OmegaN OmegaF ℓ *
          (xiStrong OmegaN OmegaF ℓ *
            expLogIntegralJ1 Pmax sigmaSq (aS * xiStrong OmegaN OmegaF ℓ) -
            hatCalCEave sigmaSq aS OmegaE * xiStrongEave OmegaN OmegaF OmegaE ℓ *
              expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ))) *
        (∑ η : PrimaryBinaryVec M, kappaSign η *
          (1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax)))) := rfl

@[simp, grind =]
theorem strongIntegral1_apply {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    strongIntegral1 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      -Real.logb 2 (Real.exp 1) * aS *
        (∑ ℓ : Fin 3, hatACoeff sigmaSq aS OmegaN OmegaF ℓ *
          (xiStrong OmegaN OmegaF ℓ *
            expLogIntegralJ1 Pmax sigmaSq (aS * xiStrong OmegaN OmegaF ℓ) -
            hatCalCEave sigmaSq aS OmegaE * xiStrongEave OmegaN OmegaF OmegaE ℓ *
              expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ))) *
        (∑ η : PrimaryBinaryVec M, kappaSign η *
          (1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax)))) := rfl

/-- Second closed-form integral term $\mathscr{I}_{\mathrm{s,2}}$ (Eq. (4)) in the
strong user's ergodic secrecy rate. -/
noncomputable def strongIntegral2 {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) : ℝ :=
  -Real.logb 2 (Real.exp 1) * aS *
    ∑ ℓ : Fin 3, ∑ η : PrimaryBinaryVec M,
      hatACoeff sigmaSq aS OmegaN OmegaF ℓ * kappaSign η *
        (xiStrong OmegaN OmegaF ℓ *
          expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
            (aS * xiStrong OmegaN OmegaF ℓ) -
          hatCalCEave sigmaSq aS OmegaE * xiStrongEave OmegaN OmegaF OmegaE ℓ *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ))

theorem strongIntegral2_def {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    strongIntegral2 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      -Real.logb 2 (Real.exp 1) * aS *
        ∑ ℓ : Fin 3, ∑ η : PrimaryBinaryVec M,
          hatACoeff sigmaSq aS OmegaN OmegaF ℓ * kappaSign η *
            (xiStrong OmegaN OmegaF ℓ *
              expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
                (aS * xiStrong OmegaN OmegaF ℓ) -
              hatCalCEave sigmaSq aS OmegaE * xiStrongEave OmegaN OmegaF OmegaE ℓ *
                expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
                  (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ)) := rfl

@[simp, grind =]
theorem strongIntegral2_apply {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    strongIntegral2 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      -Real.logb 2 (Real.exp 1) * aS *
        ∑ ℓ : Fin 3, ∑ η : PrimaryBinaryVec M,
          hatACoeff sigmaSq aS OmegaN OmegaF ℓ * kappaSign η *
            (xiStrong OmegaN OmegaF ℓ *
              expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
                (aS * xiStrong OmegaN OmegaF ℓ) -
              hatCalCEave sigmaSq aS OmegaE * xiStrongEave OmegaN OmegaF OmegaE ℓ *
                expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
                  (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ)) := rfl

/-- Third closed-form integral term $\mathscr{I}_{\mathrm{s,3}}$ (Eq. (5)) in the
strong user's ergodic secrecy rate. -/
noncomputable def strongIntegral3 {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) : ℝ :=
  -Real.logb 2 (Real.exp 1) * aS * hatCEave sigmaSq aS OmegaE *
    (∑ ℓ : Fin 3, hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ *
      xiStrongEave OmegaN OmegaF OmegaE ℓ *
      expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ)) *
    (∑ η : PrimaryBinaryVec M, kappaSign η *
      (1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax))))

theorem strongIntegral3_def {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    strongIntegral3 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      -Real.logb 2 (Real.exp 1) * aS * hatCEave sigmaSq aS OmegaE *
        (∑ ℓ : Fin 3, hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ *
          xiStrongEave OmegaN OmegaF OmegaE ℓ *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ)) *
        (∑ η : PrimaryBinaryVec M, kappaSign η *
          (1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax)))) := rfl

@[simp, grind =]
theorem strongIntegral3_apply {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    strongIntegral3 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      -Real.logb 2 (Real.exp 1) * aS * hatCEave sigmaSq aS OmegaE *
        (∑ ℓ : Fin 3, hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ *
          xiStrongEave OmegaN OmegaF OmegaE ℓ *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ)) *
        (∑ η : PrimaryBinaryVec M, kappaSign η *
          (1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax)))) := rfl

/-- Fourth closed-form integral term $\mathscr{I}_{\mathrm{s,4}}$ (Eq. (6)) in the
strong user's ergodic secrecy rate. -/
noncomputable def strongIntegral4 {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) : ℝ :=
  -Real.logb 2 (Real.exp 1) * aS * hatCEave sigmaSq aS OmegaE *
    ∑ ℓ : Fin 3, ∑ η : PrimaryBinaryVec M,
      hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ * kappaSign η *
        xiStrongEave OmegaN OmegaF OmegaE ℓ *
        expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
          (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ)

theorem strongIntegral4_def {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    strongIntegral4 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      -Real.logb 2 (Real.exp 1) * aS * hatCEave sigmaSq aS OmegaE *
        ∑ ℓ : Fin 3, ∑ η : PrimaryBinaryVec M,
          hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ * kappaSign η *
            xiStrongEave OmegaN OmegaF OmegaE ℓ *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ) := rfl

@[simp, grind =]
theorem strongIntegral4_apply {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    strongIntegral4 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      -Real.logb 2 (Real.exp 1) * aS * hatCEave sigmaSq aS OmegaE *
        ∑ ℓ : Fin 3, ∑ η : PrimaryBinaryVec M,
          hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ * kappaSign η *
            xiStrongEave OmegaN OmegaF OmegaE ℓ *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ) := rfl

/-- Closed-form ergodic secrecy rate $\bar{R}_{\mathrm{s}}$ (Eq. (2)) of the strong
user $\mathrm{U}_{\mathrm{s}}$. -/
noncomputable def strongUserESRClosed {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) : ℝ :=
  strongIntegral1 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE +
    strongIntegral2 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE -
    strongIntegral3 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE -
    strongIntegral4 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE

theorem strongUserESRClosed_def {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    strongUserESRClosed OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      strongIntegral1 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE +
        strongIntegral2 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE -
        strongIntegral3 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE -
        strongIntegral4 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE := rfl

@[simp, grind =]
theorem strongUserESRClosed_apply {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    strongUserESRClosed OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      strongIntegral1 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE +
        strongIntegral2 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE -
        strongIntegral3 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE -
        strongIntegral4 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE := rfl

/-- First closed-form integral term $\mathscr{I}_{\mathrm{w,1}}$ (Eq. (11)) in the
weak user's ergodic secrecy rate. -/
noncomputable def weakIntegral1 {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) : ℝ :=
  -Real.logb 2 (Real.exp 1) *
    (∑ η : PrimaryBinaryVec M, kappaSign η *
      (1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax)))) *
    (checkACoeff2 sigmaSq OmegaN OmegaF * xiStrong OmegaN OmegaF 1 *
      expLogIntegralJ1 Pmax sigmaSq (xiStrong OmegaN OmegaF 1) -
     checkACoeff2 sigmaSq OmegaN OmegaF * checkCalCEave sigmaSq OmegaE *
      xiStrongEave OmegaN OmegaF OmegaE 1 *
      expLogIntegralJ1 Pmax sigmaSq (xiStrongEave OmegaN OmegaF OmegaE 1) +
     hatACoeff sigmaSq aS OmegaN OmegaF 1 * aS * xiStrong OmegaN OmegaF 1 *
      expLogIntegralJ1 Pmax sigmaSq (aS * xiStrong OmegaN OmegaF 1) -
     hatACoeff sigmaSq aS OmegaN OmegaF 1 * hatCalCEave sigmaSq aS OmegaE * aS *
      xiStrongEave OmegaN OmegaF OmegaE 1 *
      expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE 1))

theorem weakIntegral1_def {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    weakIntegral1 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      -Real.logb 2 (Real.exp 1) *
        (∑ η : PrimaryBinaryVec M, kappaSign η *
          (1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax)))) *
        (checkACoeff2 sigmaSq OmegaN OmegaF * xiStrong OmegaN OmegaF 1 *
          expLogIntegralJ1 Pmax sigmaSq (xiStrong OmegaN OmegaF 1) -
         checkACoeff2 sigmaSq OmegaN OmegaF * checkCalCEave sigmaSq OmegaE *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (xiStrongEave OmegaN OmegaF OmegaE 1) +
         hatACoeff sigmaSq aS OmegaN OmegaF 1 * aS * xiStrong OmegaN OmegaF 1 *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrong OmegaN OmegaF 1) -
         hatACoeff sigmaSq aS OmegaN OmegaF 1 * hatCalCEave sigmaSq aS OmegaE * aS *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE 1)) := rfl

@[simp, grind =]
theorem weakIntegral1_apply {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    weakIntegral1 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      -Real.logb 2 (Real.exp 1) *
        (∑ η : PrimaryBinaryVec M, kappaSign η *
          (1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax)))) *
        (checkACoeff2 sigmaSq OmegaN OmegaF * xiStrong OmegaN OmegaF 1 *
          expLogIntegralJ1 Pmax sigmaSq (xiStrong OmegaN OmegaF 1) -
         checkACoeff2 sigmaSq OmegaN OmegaF * checkCalCEave sigmaSq OmegaE *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (xiStrongEave OmegaN OmegaF OmegaE 1) +
         hatACoeff sigmaSq aS OmegaN OmegaF 1 * aS * xiStrong OmegaN OmegaF 1 *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrong OmegaN OmegaF 1) -
         hatACoeff sigmaSq aS OmegaN OmegaF 1 * hatCalCEave sigmaSq aS OmegaE * aS *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE 1)) := rfl

/-- Second closed-form integral term $\mathscr{I}_{\mathrm{w,2}}$ (Eq. (12)) in the
weak user's ergodic secrecy rate. -/
noncomputable def weakIntegral2 {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) : ℝ :=
  -Real.logb 2 (Real.exp 1) *
    ∑ η : PrimaryBinaryVec M, kappaSign η *
      (checkACoeff2 sigmaSq OmegaN OmegaF * xiStrong OmegaN OmegaF 1 *
        expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
          (xiStrong OmegaN OmegaF 1) -
       checkACoeff2 sigmaSq OmegaN OmegaF * checkCalCEave sigmaSq OmegaE *
        xiStrongEave OmegaN OmegaF OmegaE 1 *
        expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
          (xiStrongEave OmegaN OmegaF OmegaE 1) +
       hatACoeff sigmaSq aS OmegaN OmegaF 1 * aS * xiStrong OmegaN OmegaF 1 *
        expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
          (aS * xiStrong OmegaN OmegaF 1) -
       hatACoeff sigmaSq aS OmegaN OmegaF 1 * hatCalCEave sigmaSq aS OmegaE * aS *
        xiStrongEave OmegaN OmegaF OmegaE 1 *
        expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
          (aS * xiStrongEave OmegaN OmegaF OmegaE 1))

theorem weakIntegral2_def {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    weakIntegral2 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      -Real.logb 2 (Real.exp 1) *
        ∑ η : PrimaryBinaryVec M, kappaSign η *
          (checkACoeff2 sigmaSq OmegaN OmegaF * xiStrong OmegaN OmegaF 1 *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (xiStrong OmegaN OmegaF 1) -
           checkACoeff2 sigmaSq OmegaN OmegaF * checkCalCEave sigmaSq OmegaE *
            xiStrongEave OmegaN OmegaF OmegaE 1 *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (xiStrongEave OmegaN OmegaF OmegaE 1) +
           hatACoeff sigmaSq aS OmegaN OmegaF 1 * aS * xiStrong OmegaN OmegaF 1 *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (aS * xiStrong OmegaN OmegaF 1) -
           hatACoeff sigmaSq aS OmegaN OmegaF 1 * hatCalCEave sigmaSq aS OmegaE * aS *
            xiStrongEave OmegaN OmegaF OmegaE 1 *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (aS * xiStrongEave OmegaN OmegaF OmegaE 1)) := rfl

@[simp, grind =]
theorem weakIntegral2_apply {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    weakIntegral2 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      -Real.logb 2 (Real.exp 1) *
        ∑ η : PrimaryBinaryVec M, kappaSign η *
          (checkACoeff2 sigmaSq OmegaN OmegaF * xiStrong OmegaN OmegaF 1 *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (xiStrong OmegaN OmegaF 1) -
           checkACoeff2 sigmaSq OmegaN OmegaF * checkCalCEave sigmaSq OmegaE *
            xiStrongEave OmegaN OmegaF OmegaE 1 *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (xiStrongEave OmegaN OmegaF OmegaE 1) +
           hatACoeff sigmaSq aS OmegaN OmegaF 1 * aS * xiStrong OmegaN OmegaF 1 *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (aS * xiStrong OmegaN OmegaF 1) -
           hatACoeff sigmaSq aS OmegaN OmegaF 1 * hatCalCEave sigmaSq aS OmegaE * aS *
            xiStrongEave OmegaN OmegaF OmegaE 1 *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (aS * xiStrongEave OmegaN OmegaF OmegaE 1)) := rfl

/-- Third closed-form integral term $\mathscr{I}_{\mathrm{w,3}}$ (Eq. (13)) in the
weak user's ergodic secrecy rate. -/
noncomputable def weakIntegral3 {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) : ℝ :=
  -Real.logb 2 (Real.exp 1) *
    (∑ η : PrimaryBinaryVec M, kappaSign η *
      (1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax)))) *
    (checkCalACoeff2 sigmaSq OmegaN OmegaF * checkCEave sigmaSq OmegaE *
      xiStrongEave OmegaN OmegaF OmegaE 1 *
      expLogIntegralJ1 Pmax sigmaSq (xiStrongEave OmegaN OmegaF OmegaE 1) +
     hatCalACoeff sigmaSq aS OmegaN OmegaF 1 * hatCEave sigmaSq aS OmegaE * aS *
      xiStrongEave OmegaN OmegaF OmegaE 1 *
      expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE 1))

theorem weakIntegral3_def {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    weakIntegral3 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      -Real.logb 2 (Real.exp 1) *
        (∑ η : PrimaryBinaryVec M, kappaSign η *
          (1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax)))) *
        (checkCalACoeff2 sigmaSq OmegaN OmegaF * checkCEave sigmaSq OmegaE *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (xiStrongEave OmegaN OmegaF OmegaE 1) +
         hatCalACoeff sigmaSq aS OmegaN OmegaF 1 * hatCEave sigmaSq aS OmegaE * aS *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE 1)) := rfl

@[simp, grind =]
theorem weakIntegral3_apply {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    weakIntegral3 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      -Real.logb 2 (Real.exp 1) *
        (∑ η : PrimaryBinaryVec M, kappaSign η *
          (1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax)))) *
        (checkCalACoeff2 sigmaSq OmegaN OmegaF * checkCEave sigmaSq OmegaE *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (xiStrongEave OmegaN OmegaF OmegaE 1) +
         hatCalACoeff sigmaSq aS OmegaN OmegaF 1 * hatCEave sigmaSq aS OmegaE * aS *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE 1)) := rfl

/-- Fourth closed-form integral term $\mathscr{I}_{\mathrm{w,4}}$ (Eq. (14)) in the
weak user's ergodic secrecy rate. -/
noncomputable def weakIntegral4 {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) : ℝ :=
  -Real.logb 2 (Real.exp 1) *
    ∑ η : PrimaryBinaryVec M, kappaSign η *
      (checkCalACoeff2 sigmaSq OmegaN OmegaF * checkCEave sigmaSq OmegaE *
        xiStrongEave OmegaN OmegaF OmegaE 1 *
        expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
          (xiStrongEave OmegaN OmegaF OmegaE 1) +
       aS * hatCalACoeff sigmaSq aS OmegaN OmegaF 1 * hatCEave sigmaSq aS OmegaE *
        xiStrongEave OmegaN OmegaF OmegaE 1 *
        expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
          (aS * xiStrongEave OmegaN OmegaF OmegaE 1))

theorem weakIntegral4_def {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    weakIntegral4 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      -Real.logb 2 (Real.exp 1) *
        ∑ η : PrimaryBinaryVec M, kappaSign η *
          (checkCalACoeff2 sigmaSq OmegaN OmegaF * checkCEave sigmaSq OmegaE *
            xiStrongEave OmegaN OmegaF OmegaE 1 *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (xiStrongEave OmegaN OmegaF OmegaE 1) +
           aS * hatCalACoeff sigmaSq aS OmegaN OmegaF 1 * hatCEave sigmaSq aS OmegaE *
            xiStrongEave OmegaN OmegaF OmegaE 1 *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (aS * xiStrongEave OmegaN OmegaF OmegaE 1)) := rfl

@[simp, grind =]
theorem weakIntegral4_apply {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    weakIntegral4 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      -Real.logb 2 (Real.exp 1) *
        ∑ η : PrimaryBinaryVec M, kappaSign η *
          (checkCalACoeff2 sigmaSq OmegaN OmegaF * checkCEave sigmaSq OmegaE *
            xiStrongEave OmegaN OmegaF OmegaE 1 *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (xiStrongEave OmegaN OmegaF OmegaE 1) +
           aS * hatCalACoeff sigmaSq aS OmegaN OmegaF 1 * hatCEave sigmaSq aS OmegaE *
            xiStrongEave OmegaN OmegaF OmegaE 1 *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (aS * xiStrongEave OmegaN OmegaF OmegaE 1)) := rfl

/-- Closed-form ergodic secrecy rate $\bar{R}_{\mathrm{w}}$ (Eq. (10)) of the weak
user $\mathrm{U}_{\mathrm{w}}$. -/
noncomputable def weakUserESRClosed {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) : ℝ :=
  weakIntegral1 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE +
    weakIntegral2 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE -
    weakIntegral3 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE -
    weakIntegral4 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE

theorem weakUserESRClosed_def {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    weakUserESRClosed OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      weakIntegral1 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE +
        weakIntegral2 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE -
        weakIntegral3 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE -
        weakIntegral4 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE := rfl

@[simp, grind =]
theorem weakUserESRClosed_apply {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    weakUserESRClosed OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      weakIntegral1 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE +
        weakIntegral2 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE -
        weakIntegral3 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE -
        weakIntegral4 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE := rfl

/-- Closed-form ergodic sum secrecy rate $\bar{R}_{\mathrm{sum}} = \bar{R}_{\mathrm{s}} +
\bar{R}_{\mathrm{w}}$ of the downlink NOMA system. -/
noncomputable def nomaSumSecrecyRateClosed {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) : ℝ :=
  strongUserESRClosed OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE +
    weakUserESRClosed OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE

theorem nomaSumSecrecyRateClosed_def {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    nomaSumSecrecyRateClosed OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      strongUserESRClosed OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE +
        weakUserESRClosed OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE := rfl

@[simp, grind =]
theorem nomaSumSecrecyRateClosed_apply {M : ℕ} (OmegaPR : Fin M → ℝ)
    (Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    nomaSumSecrecyRateClosed OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE =
      strongUserESRClosed OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE +
        weakUserESRClosed OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE := rfl

/-- Closed-form asymptotic ($I_{\mathrm{p}} \to \infty$) strong-user ESR integral
$\mathcal{I}_{\mathrm{s}}$ (Eq. (17)). -/
noncomputable def asympStrongIntegral (Pmax sigmaSq aS OmegaN OmegaF OmegaE : ℝ) : ℝ :=
  Real.logb 2 (Real.exp 1) * aS *
    ∑ ℓ : Fin 3,
      (hatACoeff sigmaSq aS OmegaN OmegaF ℓ * xiStrong OmegaN OmegaF ℓ *
        expLogIntegralJ1 Pmax sigmaSq (aS * xiStrong OmegaN OmegaF ℓ) -
       hatACoeff sigmaSq aS OmegaN OmegaF ℓ * hatCalCEave sigmaSq aS OmegaE *
        xiStrongEave OmegaN OmegaF OmegaE ℓ *
        expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ) -
       hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ * hatCEave sigmaSq aS OmegaE *
        xiStrongEave OmegaN OmegaF OmegaE ℓ *
        expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ))

theorem asympStrongIntegral_def (Pmax sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    asympStrongIntegral Pmax sigmaSq aS OmegaN OmegaF OmegaE =
      Real.logb 2 (Real.exp 1) * aS *
        ∑ ℓ : Fin 3,
          (hatACoeff sigmaSq aS OmegaN OmegaF ℓ * xiStrong OmegaN OmegaF ℓ *
            expLogIntegralJ1 Pmax sigmaSq (aS * xiStrong OmegaN OmegaF ℓ) -
           hatACoeff sigmaSq aS OmegaN OmegaF ℓ * hatCalCEave sigmaSq aS OmegaE *
            xiStrongEave OmegaN OmegaF OmegaE ℓ *
            expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ) -
           hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ * hatCEave sigmaSq aS OmegaE *
            xiStrongEave OmegaN OmegaF OmegaE ℓ *
            expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ)) := rfl

@[simp, grind =]
theorem asympStrongIntegral_apply (Pmax sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    asympStrongIntegral Pmax sigmaSq aS OmegaN OmegaF OmegaE =
      Real.logb 2 (Real.exp 1) * aS *
        ∑ ℓ : Fin 3,
          (hatACoeff sigmaSq aS OmegaN OmegaF ℓ * xiStrong OmegaN OmegaF ℓ *
            expLogIntegralJ1 Pmax sigmaSq (aS * xiStrong OmegaN OmegaF ℓ) -
           hatACoeff sigmaSq aS OmegaN OmegaF ℓ * hatCalCEave sigmaSq aS OmegaE *
            xiStrongEave OmegaN OmegaF OmegaE ℓ *
            expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ) -
           hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ * hatCEave sigmaSq aS OmegaE *
            xiStrongEave OmegaN OmegaF OmegaE ℓ *
            expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ)) := rfl

/-- Closed-form asymptotic ($I_{\mathrm{p}} \to \infty$) weak-user ESR integral
$\mathcal{I}_{\mathrm{w}}$ (Eq. (18)). -/
noncomputable def asympWeakIntegral (Pmax sigmaSq aS OmegaN OmegaF OmegaE : ℝ) : ℝ :=
  Real.logb 2 (Real.exp 1) *
    (checkACoeff2 sigmaSq OmegaN OmegaF * xiStrong OmegaN OmegaF 1 *
      expLogIntegralJ1 Pmax sigmaSq (xiStrong OmegaN OmegaF 1) -
     checkACoeff2 sigmaSq OmegaN OmegaF * checkCalCEave sigmaSq OmegaE *
      xiStrongEave OmegaN OmegaF OmegaE 1 *
      expLogIntegralJ1 Pmax sigmaSq (xiStrongEave OmegaN OmegaF OmegaE 1) +
     hatACoeff sigmaSq aS OmegaN OmegaF 1 * aS * xiStrong OmegaN OmegaF 1 *
      expLogIntegralJ1 Pmax sigmaSq (aS * xiStrong OmegaN OmegaF 1) -
     hatACoeff sigmaSq aS OmegaN OmegaF 1 * hatCalCEave sigmaSq aS OmegaE * aS *
      xiStrongEave OmegaN OmegaF OmegaE 1 *
      expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE 1) -
     checkCalACoeff2 sigmaSq OmegaN OmegaF * checkCEave sigmaSq OmegaE *
      xiStrongEave OmegaN OmegaF OmegaE 1 *
      expLogIntegralJ1 Pmax sigmaSq (xiStrongEave OmegaN OmegaF OmegaE 1) -
     hatCalACoeff sigmaSq aS OmegaN OmegaF 1 * hatCEave sigmaSq aS OmegaE * aS *
      xiStrongEave OmegaN OmegaF OmegaE 1 *
      expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE 1))

theorem asympWeakIntegral_def (Pmax sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    asympWeakIntegral Pmax sigmaSq aS OmegaN OmegaF OmegaE =
      Real.logb 2 (Real.exp 1) *
        (checkACoeff2 sigmaSq OmegaN OmegaF * xiStrong OmegaN OmegaF 1 *
          expLogIntegralJ1 Pmax sigmaSq (xiStrong OmegaN OmegaF 1) -
         checkACoeff2 sigmaSq OmegaN OmegaF * checkCalCEave sigmaSq OmegaE *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (xiStrongEave OmegaN OmegaF OmegaE 1) +
         hatACoeff sigmaSq aS OmegaN OmegaF 1 * aS * xiStrong OmegaN OmegaF 1 *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrong OmegaN OmegaF 1) -
         hatACoeff sigmaSq aS OmegaN OmegaF 1 * hatCalCEave sigmaSq aS OmegaE * aS *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE 1) -
         checkCalACoeff2 sigmaSq OmegaN OmegaF * checkCEave sigmaSq OmegaE *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (xiStrongEave OmegaN OmegaF OmegaE 1) -
         hatCalACoeff sigmaSq aS OmegaN OmegaF 1 * hatCEave sigmaSq aS OmegaE * aS *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE 1)) := rfl

@[simp, grind =]
theorem asympWeakIntegral_apply (Pmax sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    asympWeakIntegral Pmax sigmaSq aS OmegaN OmegaF OmegaE =
      Real.logb 2 (Real.exp 1) *
        (checkACoeff2 sigmaSq OmegaN OmegaF * xiStrong OmegaN OmegaF 1 *
          expLogIntegralJ1 Pmax sigmaSq (xiStrong OmegaN OmegaF 1) -
         checkACoeff2 sigmaSq OmegaN OmegaF * checkCalCEave sigmaSq OmegaE *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (xiStrongEave OmegaN OmegaF OmegaE 1) +
         hatACoeff sigmaSq aS OmegaN OmegaF 1 * aS * xiStrong OmegaN OmegaF 1 *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrong OmegaN OmegaF 1) -
         hatACoeff sigmaSq aS OmegaN OmegaF 1 * hatCalCEave sigmaSq aS OmegaE * aS *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE 1) -
         checkCalACoeff2 sigmaSq OmegaN OmegaF * checkCEave sigmaSq OmegaE *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (xiStrongEave OmegaN OmegaF OmegaE 1) -
         hatCalACoeff sigmaSq aS OmegaN OmegaF 1 * hatCEave sigmaSq aS OmegaE * aS *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE 1)) := rfl

/-- Closed-form asymptotic ($I_{\mathrm{p}} \to \infty$) NOMA ergodic sum secrecy rate
$\bar{R}_{\mathrm{sum,asymp}} = \mathcal{I}_{\mathrm{s}} + \mathcal{I}_{\mathrm{w}}$
(Eq. (16)). -/
noncomputable def asympNomaSumSecrecyRateClosed (Pmax sigmaSq aS OmegaN OmegaF OmegaE : ℝ) : ℝ :=
  asympStrongIntegral Pmax sigmaSq aS OmegaN OmegaF OmegaE +
    asympWeakIntegral Pmax sigmaSq aS OmegaN OmegaF OmegaE

theorem asympNomaSumSecrecyRateClosed_def (Pmax sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    asympNomaSumSecrecyRateClosed Pmax sigmaSq aS OmegaN OmegaF OmegaE =
      asympStrongIntegral Pmax sigmaSq aS OmegaN OmegaF OmegaE +
        asympWeakIntegral Pmax sigmaSq aS OmegaN OmegaF OmegaE := rfl

@[simp, grind =]
theorem asympNomaSumSecrecyRateClosed_apply (Pmax sigmaSq aS OmegaN OmegaF OmegaE : ℝ) :
    asympNomaSumSecrecyRateClosed Pmax sigmaSq aS OmegaN OmegaF OmegaE =
      asympStrongIntegral Pmax sigmaSq aS OmegaN OmegaF OmegaE +
        asympWeakIntegral Pmax sigmaSq aS OmegaN OmegaF OmegaE := rfl

end ClosedFormDefinitions

/-! ### 2. Theorems 1 and 2: Exact Closed-Form Strong and Weak User ESRs -/

section ExactClosedFormTheorems

private lemma inv_add_inv_mul_eq {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    ((a * x)⁻¹ + (a * y)⁻¹)⁻¹ = a * (x⁻¹ + y⁻¹)⁻¹ := by
  have hxy : x⁻¹ + y⁻¹ ≠ 0 := (add_pos (inv_pos.mpr hx) (inv_pos.mpr hy)).ne'
  have haxy : (a * x)⁻¹ + (a * y)⁻¹ ≠ 0 :=
    (add_pos (inv_pos.mpr (mul_pos ha hx)) (inv_pos.mpr (mul_pos ha hy))).ne'
  field_simp [ha.ne', hx.ne', hy.ne', hxy, haxy]

private lemma integral_Ioi_ite_exp_neg_div {s a b : ℝ} (hb : 0 < b)
    (ha : a * b * Real.exp (-s / b) = 1) :
    ∫ t in Ioi s, (if s < t then a * Real.exp (-t / b) else 0) = 1 := by
  have hr : 0 < b⁻¹ := inv_pos.mpr hb
  have hcongr : (∫ t in Ioi s, (if s < t then a * Real.exp (-t / b) else 0)) =
      a * ∫ t in Ioi s, Real.exp (-b⁻¹ * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [ite_eq_left (mem_Ioi.mp ht)]
    ring_nf
  have hderiv : ∀ t ∈ Ioi s,
      HasDerivAt (fun x : ℝ ↦ -b * Real.exp (-b⁻¹ * x)) (Real.exp (-b⁻¹ * t)) t := by
    intro t _
    have hd : HasDerivAt (fun x : ℝ ↦ -b⁻¹ * x) (-b⁻¹ * 1) t :=
      (hasDerivAt_id t).const_mul (-b⁻¹)
    have hmul : -b * (Real.exp (-b⁻¹ * t) * (-b⁻¹ * 1)) = Real.exp (-b⁻¹ * t) := by
      field_simp [hb.ne']
    rw [← hmul]
    exact ((Real.hasDerivAt_exp (-b⁻¹ * t)).comp t hd).const_mul (-b)
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure b⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hint_raw : IntegrableOn (fun x : ℝ ↦ (b⁻¹ * Real.exp (-(b⁻¹ * x))) • (1 : ℝ)) (Ioi 0) :=
    (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
      (fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))
  have hint0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-b⁻¹ * x)) (Ioi 0) :=
    (hint_raw.const_mul b).congr
      (Filter.EventuallyEq.of_eq (funext fun x ↦ by
        simp only [smul_eq_mul, mul_one]
        have : -b⁻¹ * x = -(b⁻¹ * x) := by ring
        rw [this, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]))
  have hint_on : IntegrableOn (fun x : ℝ ↦ Real.exp (-b⁻¹ * x)) (Ioi s) := by
    rcases le_or_gt 0 s with hs | hs
    · exact hint0.mono_set (Ioi_subset_Ioi hs)
    · rw [← Ioc_union_Ioi_eq_Ioi hs.le]
      have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-b⁻¹ * x)) (Ioc s 0) :=
        ((Real.continuous_exp.comp
          (continuous_id'.const_mul (-b⁻¹))).continuousOn.integrableOn_Icc
          (a := s) (b := 0)).mono_set Ioc_subset_Icc_self
      exact integrableOn_union.mpr ⟨h2, hint0⟩
  have htend : Tendsto (fun x : ℝ ↦ -b * Real.exp (-b⁻¹ * x)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hr).mpr tendsto_id)).const_mul (-b)
    rw [mul_zero] at h1
    exact h1.congr fun x ↦ by dsimp; ring_nf
  have hint : ∫ t in Ioi s, Real.exp (-b⁻¹ * t) = b * Real.exp (-b⁻¹ * s) := by
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop) hderiv hint_on htend
  rw [hcongr, hint, ← mul_assoc]
  have heq : Real.exp (-b⁻¹ * s) = Real.exp (-s / b) := by congr 1; ring
  rw [heq, ha]

private lemma integral_hatWeakGainPDF_Ioi_base {sigmaSq aS OmegaN OmegaF : ℝ}
    (haS : 0 < aS) (hN : 0 < OmegaN) (hF : 0 < OmegaF) :
    ∫ t in Ioi sigmaSq, hatWeakGainPDF sigmaSq aS OmegaN OmegaF t = 1 := by
  have hcomb := combinedUserVariance_pos hN hF
  have hxi1 : xiStrong OmegaN OmegaF 1 = combinedUserVariance OmegaN OmegaF := rfl
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
    hatWeakGainPDF_apply sigmaSq aS OmegaN OmegaF t).trans
    (integral_Ioi_ite_exp_neg_div (mul_pos haS hcomb) ?_)
  rw [hatACoeff_apply, hxi1]
  simp only [Fin.val_one, pow_one]
  have hexp : Real.exp (sigmaSq / (aS * combinedUserVariance OmegaN OmegaF)) *
      Real.exp (-sigmaSq / (aS * combinedUserVariance OmegaN OmegaF)) = 1 := by
    rw [← Real.exp_add, show sigmaSq / (aS * combinedUserVariance OmegaN OmegaF) +
      -sigmaSq / (aS * combinedUserVariance OmegaN OmegaF) = 0 by ring, Real.exp_zero]
  calc
    -(-1 / (aS * combinedUserVariance OmegaN OmegaF) *
        Real.exp (sigmaSq / (aS * combinedUserVariance OmegaN OmegaF))) *
        (aS * combinedUserVariance OmegaN OmegaF) *
        Real.exp (-sigmaSq / (aS * combinedUserVariance OmegaN OmegaF)) =
      (Real.exp (sigmaSq / (aS * combinedUserVariance OmegaN OmegaF)) *
        Real.exp (-sigmaSq / (aS * combinedUserVariance OmegaN OmegaF))) *
      (((aS * combinedUserVariance OmegaN OmegaF)⁻¹) *
        (aS * combinedUserVariance OmegaN OmegaF)) := by ring
    _ = 1 := by rw [hexp, inv_mul_cancel₀ (mul_pos haS hcomb).ne', mul_one]

private lemma integral_checkWeakGainPDF_Ioi_base {sigmaSq OmegaN OmegaF : ℝ}
    (hN : 0 < OmegaN) (hF : 0 < OmegaF) :
    ∫ t in Ioi sigmaSq, checkWeakGainPDF sigmaSq OmegaN OmegaF t = 1 := by
  have hcomb := combinedUserVariance_pos hN hF
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
    checkWeakGainPDF_apply sigmaSq OmegaN OmegaF t).trans
    (integral_Ioi_ite_exp_neg_div hcomb ?_)
  rw [checkACoeff2_apply]
  have hexp : Real.exp (sigmaSq / combinedUserVariance OmegaN OmegaF) *
      Real.exp (-sigmaSq / combinedUserVariance OmegaN OmegaF) = 1 := by
    rw [← Real.exp_add, show sigmaSq / combinedUserVariance OmegaN OmegaF +
      -sigmaSq / combinedUserVariance OmegaN OmegaF = 0 by ring, Real.exp_zero]
  calc
    (combinedUserVariance OmegaN OmegaF)⁻¹ *
        Real.exp (sigmaSq / combinedUserVariance OmegaN OmegaF) *
        combinedUserVariance OmegaN OmegaF *
        Real.exp (-sigmaSq / combinedUserVariance OmegaN OmegaF) =
      (Real.exp (sigmaSq / combinedUserVariance OmegaN OmegaF) *
        Real.exp (-sigmaSq / combinedUserVariance OmegaN OmegaF)) *
      ((combinedUserVariance OmegaN OmegaF)⁻¹ * combinedUserVariance OmegaN OmegaF) := by ring
    _ = 1 := by rw [hexp, inv_mul_cancel₀ hcomb.ne', mul_one]

private lemma integral_hatEaveGainPDF_Ioi_base {sigmaSq aS OmegaE : ℝ}
    (haS : 0 < aS) (hE : 0 < OmegaE) :
    ∫ t in Ioi sigmaSq, hatEaveGainPDF sigmaSq aS OmegaE t = 1 := by
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
    hatEaveGainPDF_apply sigmaSq aS OmegaE t).trans
    (integral_Ioi_ite_exp_neg_div (mul_pos haS hE) ?_)
  rw [hatCEave_apply]
  have hexp : Real.exp (sigmaSq / (aS * OmegaE)) * Real.exp (-sigmaSq / (aS * OmegaE)) = 1 := by
    rw [← Real.exp_add, show sigmaSq / (aS * OmegaE) + -sigmaSq / (aS * OmegaE) = 0 by ring,
      Real.exp_zero]
  calc
    (aS * OmegaE)⁻¹ * Real.exp (sigmaSq / (aS * OmegaE)) * (aS * OmegaE) *
        Real.exp (-sigmaSq / (aS * OmegaE)) =
      (Real.exp (sigmaSq / (aS * OmegaE)) * Real.exp (-sigmaSq / (aS * OmegaE))) *
      ((aS * OmegaE)⁻¹ * (aS * OmegaE)) := by ring
    _ = 1 := by rw [hexp, inv_mul_cancel₀ (mul_pos haS hE).ne', mul_one]

private lemma integral_checkEaveGainPDF_Ioi_base {sigmaSq OmegaE : ℝ} (hE : 0 < OmegaE) :
    ∫ t in Ioi sigmaSq, checkEaveGainPDF sigmaSq OmegaE t = 1 := by
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
    checkEaveGainPDF_apply sigmaSq OmegaE t).trans
    (integral_Ioi_ite_exp_neg_div hE ?_)
  rw [checkCEave_apply]
  have hexp : Real.exp (sigmaSq / OmegaE) * Real.exp (-sigmaSq / OmegaE) = 1 := by
    rw [← Real.exp_add, show sigmaSq / OmegaE + -sigmaSq / OmegaE = 0 by ring, Real.exp_zero]
  calc
    OmegaE⁻¹ * Real.exp (sigmaSq / OmegaE) * OmegaE * Real.exp (-sigmaSq / OmegaE) =
      (Real.exp (sigmaSq / OmegaE) * Real.exp (-sigmaSq / OmegaE)) * (OmegaE⁻¹ * OmegaE) := by ring
    _ = 1 := by rw [hexp, inv_mul_cancel₀ hE.ne', mul_one]

/-- **Theorem 1** (Eq. (2)): exact closed-form ergodic secrecy
rate of the strong NOMA user $\mathrm{U}_{\mathrm{s}}$ in underlay spectrum sharing with imperfect
CSI. -/
theorem strongUserESR_eq_closed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (hM : 1 ≤ M) {Pmax Ip sigmaSq aS : ℝ} (hPmax : 0 < Pmax) (hIp : 0 < Ip)
    (hsigma : 0 ≤ sigmaSq) (haS : 0 < aS) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ} (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    strongUserESR P hM Pmax Ip sigmaSq aS hTilde =
      strongUserESRClosed (fun m ↦ v (.primary m)) Pmax Ip sigmaSq aS
        (v .near) (v .far) (v .eave) := by
  have hN := hv .near; have hF := hv .far; have hE := hv .eave
  have hind3 := indepFun_hatStrong_hatEave_primaryMax hM sigmaSq aS hind hlaw
  rw [strongUserESR_eq_log_ite hM hPmax.le hIp.le hsigma haS.le hTilde,
    transmitPower_def,
    integral_log_sub_mul_transmitPower_eq hM (fun m ↦ hv (.primary m))
      (fun ℓ ↦ mul_pos haS (xiStrong_pos hN hF ℓ)) (mul_pos haS hE) hPmax hIp hsigma
      (hatStrongGainPDF_apply sigmaSq aS (v .near) (v .far))
      (hatStrongGainPDF_nonneg haS hN hF)
      (integral_hatStrongGainPDF_Ioi_base haS hN hF)
      (fun x hx ↦ by
        rw [integral_hatStrongGainPDF_Ioi haS hN hF hx, hatStrongGainCCDF_apply, ite_eq_left hx])
      (hatEaveGainPDF_apply sigmaSq aS (v .eave))
      (hatEaveGainPDF_nonneg haS hE)
      (integral_hatEaveGainPDF_Ioi_base haS hE)
      (fun x hx ↦ by
        rw [integral_hatEaveGainPDF_Ioc haS hE hx, hatEaveGainIntervalCDF_apply, ite_eq_left hx])
      hind3.1 hind3.2
      (hasLaw_hatStrongGain sigmaSq haS hv hind hlaw)
      (hasLaw_hatEaveGain sigmaSq haS hv hlaw)
      (hasLaw_primaryMaxGain hM hv hind hlaw)]
  have hcomb : ∀ ℓ : Fin 3,
      ((aS * xiStrong (v .near) (v .far) ℓ)⁻¹ + (aS * v .eave)⁻¹)⁻¹ =
        aS * xiStrongEave (v .near) (v .far) (v .eave) ℓ :=
    fun ℓ ↦ inv_add_inv_mul_eq haS (xiStrong_pos hN hF ℓ) hE
  have hexp_comm : ∀ η : PrimaryBinaryVec M,
      Real.exp (-primaryRateSum (fun m ↦ v (.primary m)) η * (Ip / Pmax)) =
        Real.exp (-(Ip * Pmax⁻¹ * primaryRateSum (fun m ↦ v (.primary m)) η)) :=
    fun _ ↦ by congr 1; ring
  have hmul_sum3 : ∀ (c : ℝ) (f : Fin 3 → ℝ), (∑ ℓ, c * f ℓ) = c * ∑ ℓ, f ℓ :=
    fun c f ↦ (Finset.mul_sum _ _ _).symm
  have hmul_sum_eta : ∀ (c : ℝ) (f : PrimaryBinaryVec M → ℝ), (∑ η, c * f η) = c * ∑ η, f η :=
    fun c f ↦ (Finset.mul_sum _ _ _).symm
  simp_rw [hcomb]
  rw [strongUserESRClosed_apply, strongIntegral1_apply, strongIntegral2_apply,
    strongIntegral3_apply, strongIntegral4_apply]
  simp only [hexp_comm, mul_sub, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, mul_left_comm _ aS, hmul_sum3, hmul_sum_eta]
  ring

/-- Non-resonant specialization of **Theorem 1**, replacing `expLogIntegralJ2`
with the explicit `expLogIntegralJ2Formula` (Eq. (8)) whenever
$B_{\boldsymbol{\eta}}^{-1} \neq I_{\mathrm{p}} a_{\mathrm{s}} \Xi_\ell$ and
$B_{\boldsymbol{\eta}}^{-1} \neq I_{\mathrm{p}} a_{\mathrm{s}} \Xi_{\ell,\mathrm{e}}$. -/
theorem strongUserESR_eq_closed_of_nonresonant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 1 ≤ M) {Pmax Ip sigmaSq aS : ℝ} (hPmax : 0 < Pmax) (hIp : 0 < Ip)
    (hsigma : 0 ≤ sigmaSq) (haS : 0 < aS) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ} (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P)
    (hne1 : ∀ (ℓ : Fin 3) (η : PrimaryBinaryVec M),
      (primaryRateSum (fun m ↦ v (.primary m)) η)⁻¹ ≠
        Ip * (aS * xiStrong (v .near) (v .far) ℓ))
    (hne2 : ∀ (ℓ : Fin 3) (η : PrimaryBinaryVec M),
      (primaryRateSum (fun m ↦ v (.primary m)) η)⁻¹ ≠
        Ip * (aS * xiStrongEave (v .near) (v .far) (v .eave) ℓ)) :
    strongUserESR P hM Pmax Ip sigmaSq aS hTilde =
      let OmegaPR := fun m ↦ v (.primary m)
      let Theta := Ip / Pmax
      let I1 := strongIntegral1 OmegaPR Pmax Ip sigmaSq aS (v .near) (v .far) (v .eave)
      let I2 := -Real.logb 2 (Real.exp 1) * aS *
        ∑ ℓ : Fin 3, ∑ η : PrimaryBinaryVec M,
          hatACoeff sigmaSq aS (v .near) (v .far) ℓ * kappaSign η *
            (xiStrong (v .near) (v .far) ℓ *
              expLogIntegralJ2Formula (primaryRateSum OmegaPR η) Theta Ip sigmaSq
                (aS * xiStrong (v .near) (v .far) ℓ) -
              hatCalCEave sigmaSq aS (v .eave) *
                xiStrongEave (v .near) (v .far) (v .eave) ℓ *
                expLogIntegralJ2Formula (primaryRateSum OmegaPR η) Theta Ip sigmaSq
                  (aS * xiStrongEave (v .near) (v .far) (v .eave) ℓ))
      let I3 := strongIntegral3 OmegaPR Pmax Ip sigmaSq aS (v .near) (v .far) (v .eave)
      let I4 := -Real.logb 2 (Real.exp 1) * aS * hatCEave sigmaSq aS (v .eave) *
        ∑ ℓ : Fin 3, ∑ η : PrimaryBinaryVec M,
          hatCalACoeff sigmaSq aS (v .near) (v .far) ℓ * kappaSign η *
            xiStrongEave (v .near) (v .far) (v .eave) ℓ *
            expLogIntegralJ2Formula (primaryRateSum OmegaPR η) Theta Ip sigmaSq
              (aS * xiStrongEave (v .near) (v .far) (v .eave) ℓ)
      I1 + I2 - I3 - I4 := by
  have h1 : ∀ (ℓ : Fin 3) (η : PrimaryBinaryVec M),
      expLogIntegralJ2 (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
        (aS * xiStrong (v .near) (v .far) ℓ) =
      expLogIntegralJ2Formula (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
        (aS * xiStrong (v .near) (v .far) ℓ) :=
    fun ℓ η ↦ expLogIntegralJ2_eq_formula (hne1 ℓ η)
  have h2 : ∀ (ℓ : Fin 3) (η : PrimaryBinaryVec M),
      expLogIntegralJ2 (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
        (aS * xiStrongEave (v .near) (v .far) (v .eave) ℓ) =
      expLogIntegralJ2Formula (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
        (aS * xiStrongEave (v .near) (v .far) (v .eave) ℓ) :=
    fun ℓ η ↦ expLogIntegralJ2_eq_formula (hne2 ℓ η)
  rw [strongUserESR_eq_closed hM hPmax hIp hsigma haS hv hind hlaw, strongUserESRClosed_apply,
    strongIntegral2_apply, strongIntegral4_apply]
  dsimp only
  simp only [h1, h2]

/-- **Theorem 2** (Eq. (10)): exact closed-form ergodic secrecy
rate of the weak NOMA user $\mathrm{U}_{\mathrm{w}}$ in underlay spectrum sharing with imperfect
CSI. -/
theorem weakUserESR_eq_closed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (hM : 1 ≤ M) {Pmax Ip sigmaSq aS aW : ℝ} (hPmax : 0 < Pmax) (hIp : 0 < Ip)
    (hsigma : 0 ≤ sigmaSq) (haS : 0 < aS) (haW : 0 < aW) (ha_sum : aS + aW = 1)
    {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i) {hTilde : LinkIndex M → Ω → ℂ}
    (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    weakUserESR P hM Pmax Ip sigmaSq aS aW hTilde =
      weakUserESRClosed (fun m ↦ v (.primary m)) Pmax Ip sigmaSq aS
        (v .near) (v .far) (v .eave) := by
  have hN := hv .near; have hF := hv .far; have hE := hv .eave
  have hcomb_pos := combinedUserVariance_pos hN hF
  have hind_check := indepFun_checkWeak_checkEave_primaryMax hM sigmaSq hind hlaw
  have hind_hat := indepFun_hatWeak_hatEave_primaryMax hM sigmaSq aS hind hlaw
  have hxi1 : xiStrong (v .near) (v .far) 1 = combinedUserVariance (v .near) (v .far) := rfl
  have hcheck_eval := integral_log_sub_mul_transmitPower_eq (ι := Unit) hM
    (fun m ↦ hv (.primary m)) (fun _ ↦ hcomb_pos) hE hPmax hIp hsigma
    (A := fun _ ↦ checkACoeff2 sigmaSq (v .near) (v .far))
    (calA := fun _ ↦ checkCalACoeff2 sigmaSq (v .near) (v .far))
    (OmegaU := fun _ ↦ combinedUserVariance (v .near) (v .far))
    (C := checkCEave sigmaSq (v .eave))
    (calC := checkCalCEave sigmaSq (v .eave))
    (OmegaV := v .eave)
    (fun x ↦ by
      rw [checkWeakGainPDF_apply, Fintype.sum_unique])
    (checkWeakGainPDF_nonneg hN hF)
    (integral_checkWeakGainPDF_Ioi_base hN hF)
    (fun x hx ↦ by
      rw [integral_checkWeakGainPDF_Ioi hN hF hx, checkWeakGainCCDF_apply, ite_eq_left hx,
        Fintype.sum_unique])
    (checkEaveGainPDF_apply sigmaSq (v .eave))
    (checkEaveGainPDF_nonneg hE)
    (integral_checkEaveGainPDF_Ioi_base hE)
    (fun x hx ↦ by
      rw [integral_checkEaveGainPDF_Ioc hE hx, checkEaveGainIntervalCDF_apply, ite_eq_left hx])
    hind_check.1 hind_check.2
    (hasLaw_checkWeakGain sigmaSq hv hind hlaw)
    (hasLaw_checkEaveGain sigmaSq hv hlaw)
    (hasLaw_primaryMaxGain hM hv hind hlaw)
  have hhat_eval := integral_log_sub_mul_transmitPower_eq (ι := Unit) hM
    (fun m ↦ hv (.primary m)) (fun _ ↦ mul_pos haS hcomb_pos) (mul_pos haS hE) hPmax hIp hsigma
    (A := fun _ ↦ -hatACoeff sigmaSq aS (v .near) (v .far) 1)
    (calA := fun _ ↦ -hatCalACoeff sigmaSq aS (v .near) (v .far) 1)
    (OmegaU := fun _ ↦ aS * combinedUserVariance (v .near) (v .far))
    (C := hatCEave sigmaSq aS (v .eave))
    (calC := hatCalCEave sigmaSq aS (v .eave))
    (OmegaV := aS * v .eave)
    (fun x ↦ by
      rw [hatWeakGainPDF_apply, hxi1, Fintype.sum_unique])
    (hatWeakGainPDF_nonneg haS hN hF)
    (integral_hatWeakGainPDF_Ioi_base haS hN hF)
    (fun x hx ↦ by
      rw [integral_hatWeakGainPDF_Ioi haS hN hF hx, hatWeakGainCCDF_apply, ite_eq_left hx, hxi1,
        Fintype.sum_unique])
    (hatEaveGainPDF_apply sigmaSq aS (v .eave))
    (hatEaveGainPDF_nonneg haS hE)
    (integral_hatEaveGainPDF_Ioi_base haS hE)
    (fun x hx ↦ by
      rw [integral_hatEaveGainPDF_Ioc haS hE hx, hatEaveGainIntervalCDF_apply, ite_eq_left hx])
    hind_hat.1 hind_hat.2
    (hasLaw_hatWeakGain sigmaSq haS hv hind hlaw)
    (hasLaw_hatEaveGain sigmaSq haS hv hlaw)
    (hasLaw_primaryMaxGain hM hv hind hlaw)
  rw [weakUserESR_eq_log_sub hM hPmax hIp hsigma haS haW ha_sum hv hlaw,
    transmitPower_def,
    weakUserESRClosed_apply, weakIntegral1_apply, weakIntegral2_apply,
    weakIntegral3_apply, weakIntegral4_apply]
  have h_eq1 : (Real.log 2)⁻¹ * ∫ ω,
      (if checkEaveGain sigmaSq hTilde ω < checkWeakGain sigmaSq hTilde ω then
        Real.log (1 + checkWeakGain sigmaSq hTilde ω *
          min Pmax (Ip / primaryMaxGain hM hTilde ω)) -
          Real.log (1 + checkEaveGain sigmaSq hTilde ω *
            min Pmax (Ip / primaryMaxGain hM hTilde ω))
      else 0) ∂P = _ := hcheck_eval
  have h_eq2 : (Real.log 2)⁻¹ * ∫ ω,
      (if hatEaveGain sigmaSq aS hTilde ω < hatWeakGain sigmaSq aS hTilde ω then
        Real.log (1 + hatWeakGain sigmaSq aS hTilde ω *
          min Pmax (Ip / primaryMaxGain hM hTilde ω)) -
          Real.log (1 + hatEaveGain sigmaSq aS hTilde ω *
            min Pmax (Ip / primaryMaxGain hM hTilde ω))
      else 0) ∂P = _ := hhat_eval
  rw [mul_sub, h_eq1, h_eq2]
  simp only [Fintype.sum_unique]
  have hxi2e : ((combinedUserVariance (v .near) (v .far))⁻¹ + (v .eave)⁻¹)⁻¹ =
      xiStrongEave (v .near) (v .far) (v .eave) 1 := rfl
  have haxi2e : ((aS * combinedUserVariance (v .near) (v .far))⁻¹ + (aS * v .eave)⁻¹)⁻¹ =
      aS * xiStrongEave (v .near) (v .far) (v .eave) 1 :=
    inv_add_inv_mul_eq haS hcomb_pos hE
  rw [hxi1, hxi2e, haxi2e]
  have hJ2_combine :
      (-Real.logb 2 (Real.exp 1) *
        ∑ η : PrimaryBinaryVec M,
          checkACoeff2 sigmaSq (v .near) (v .far) * kappaSign η *
            (combinedUserVariance (v .near) (v .far) *
              expLogIntegralJ2 (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
                (combinedUserVariance (v .near) (v .far)) -
             checkCalCEave sigmaSq (v .eave) * xiStrongEave (v .near) (v .far) (v .eave) 1 *
              expLogIntegralJ2 (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
                (xiStrongEave (v .near) (v .far) (v .eave) 1)) -
      -Real.logb 2 (Real.exp 1) * checkCEave sigmaSq (v .eave) *
        ∑ η : PrimaryBinaryVec M,
          checkCalACoeff2 sigmaSq (v .near) (v .far) * kappaSign η *
            xiStrongEave (v .near) (v .far) (v .eave) 1 *
            expLogIntegralJ2 (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
              (xiStrongEave (v .near) (v .far) (v .eave) 1)) -
      (-Real.logb 2 (Real.exp 1) *
        ∑ η : PrimaryBinaryVec M,
          -hatACoeff sigmaSq aS (v .near) (v .far) 1 * kappaSign η *
            (aS * combinedUserVariance (v .near) (v .far) *
              expLogIntegralJ2 (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
                (aS * combinedUserVariance (v .near) (v .far)) -
             hatCalCEave sigmaSq aS (v .eave) * (aS * xiStrongEave (v .near) (v .far) (v .eave) 1) *
              expLogIntegralJ2 (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
                (aS * xiStrongEave (v .near) (v .far) (v .eave) 1)) -
      -Real.logb 2 (Real.exp 1) * hatCEave sigmaSq aS (v .eave) *
        ∑ η : PrimaryBinaryVec M,
          -hatCalACoeff sigmaSq aS (v .near) (v .far) 1 * kappaSign η *
            (aS * xiStrongEave (v .near) (v .far) (v .eave) 1) *
            expLogIntegralJ2 (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
              (aS * xiStrongEave (v .near) (v .far) (v .eave) 1)) =
      (-Real.logb 2 (Real.exp 1) *
        ∑ η : PrimaryBinaryVec M, kappaSign η *
          (checkACoeff2 sigmaSq (v .near) (v .far) * combinedUserVariance (v .near) (v .far) *
            expLogIntegralJ2 (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
              (combinedUserVariance (v .near) (v .far)) -
           checkACoeff2 sigmaSq (v .near) (v .far) * checkCalCEave sigmaSq (v .eave) *
            xiStrongEave (v .near) (v .far) (v .eave) 1 *
            expLogIntegralJ2 (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
              (xiStrongEave (v .near) (v .far) (v .eave) 1) +
           hatACoeff sigmaSq aS (v .near) (v .far) 1 * aS *
            combinedUserVariance (v .near) (v .far) *
            expLogIntegralJ2 (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
              (aS * combinedUserVariance (v .near) (v .far)) -
           hatACoeff sigmaSq aS (v .near) (v .far) 1 * hatCalCEave sigmaSq aS (v .eave) * aS *
            xiStrongEave (v .near) (v .far) (v .eave) 1 *
            expLogIntegralJ2 (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
              (aS * xiStrongEave (v .near) (v .far) (v .eave) 1))) -
      (-Real.logb 2 (Real.exp 1) *
        ∑ η : PrimaryBinaryVec M, kappaSign η *
          (checkCalACoeff2 sigmaSq (v .near) (v .far) * checkCEave sigmaSq (v .eave) *
            xiStrongEave (v .near) (v .far) (v .eave) 1 *
            expLogIntegralJ2 (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
              (xiStrongEave (v .near) (v .far) (v .eave) 1) +
           aS * hatCalACoeff sigmaSq aS (v .near) (v .far) 1 * hatCEave sigmaSq aS (v .eave) *
            xiStrongEave (v .near) (v .far) (v .eave) 1 *
            expLogIntegralJ2 (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
              (aS * xiStrongEave (v .near) (v .far) (v .eave) 1))) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    ring
  linear_combination hJ2_combine

/-- Non-resonant specialization of **Theorem 2**, replacing `expLogIntegralJ2`
with `expLogIntegralJ2Formula` (Eq. (8)). -/
theorem weakUserESR_eq_closed_of_nonresonant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 1 ≤ M) {Pmax Ip sigmaSq aS aW : ℝ} (hPmax : 0 < Pmax) (hIp : 0 < Ip)
    (hsigma : 0 ≤ sigmaSq) (haS : 0 < aS) (haW : 0 < aW) (ha_sum : aS + aW = 1)
    {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i) {hTilde : LinkIndex M → Ω → ℂ}
    (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P)
    (hne1 : ∀ η : PrimaryBinaryVec M,
      (primaryRateSum (fun m ↦ v (.primary m)) η)⁻¹ ≠
        Ip * xiStrong (v .near) (v .far) 1)
    (hne2 : ∀ η : PrimaryBinaryVec M,
      (primaryRateSum (fun m ↦ v (.primary m)) η)⁻¹ ≠
        Ip * xiStrongEave (v .near) (v .far) (v .eave) 1)
    (hne3 : ∀ η : PrimaryBinaryVec M,
      (primaryRateSum (fun m ↦ v (.primary m)) η)⁻¹ ≠
        Ip * (aS * xiStrong (v .near) (v .far) 1))
    (hne4 : ∀ η : PrimaryBinaryVec M,
      (primaryRateSum (fun m ↦ v (.primary m)) η)⁻¹ ≠
        Ip * (aS * xiStrongEave (v .near) (v .far) (v .eave) 1)) :
    weakUserESR P hM Pmax Ip sigmaSq aS aW hTilde =
      let OmegaPR := fun m ↦ v (.primary m)
      let Theta := Ip / Pmax
      let xi2 := xiStrong (v .near) (v .far) 1
      let xi2e := xiStrongEave (v .near) (v .far) (v .eave) 1
      let I1 := weakIntegral1 OmegaPR Pmax Ip sigmaSq aS (v .near) (v .far) (v .eave)
      let I2 := -Real.logb 2 (Real.exp 1) *
        ∑ η : PrimaryBinaryVec M, kappaSign η *
          (checkACoeff2 sigmaSq (v .near) (v .far) * xi2 *
            expLogIntegralJ2Formula (primaryRateSum OmegaPR η) Theta Ip sigmaSq xi2 -
           checkACoeff2 sigmaSq (v .near) (v .far) * checkCalCEave sigmaSq (v .eave) * xi2e *
            expLogIntegralJ2Formula (primaryRateSum OmegaPR η) Theta Ip sigmaSq xi2e +
           hatACoeff sigmaSq aS (v .near) (v .far) 1 * aS * xi2 *
            expLogIntegralJ2Formula (primaryRateSum OmegaPR η) Theta Ip sigmaSq (aS * xi2) -
           hatACoeff sigmaSq aS (v .near) (v .far) 1 * hatCalCEave sigmaSq aS (v .eave) * aS *
            xi2e * expLogIntegralJ2Formula (primaryRateSum OmegaPR η) Theta Ip sigmaSq (aS * xi2e))
      let I3 := weakIntegral3 OmegaPR Pmax Ip sigmaSq aS (v .near) (v .far) (v .eave)
      let I4 := -Real.logb 2 (Real.exp 1) *
        ∑ η : PrimaryBinaryVec M, kappaSign η *
          (checkCalACoeff2 sigmaSq (v .near) (v .far) * checkCEave sigmaSq (v .eave) * xi2e *
            expLogIntegralJ2Formula (primaryRateSum OmegaPR η) Theta Ip sigmaSq xi2e +
           aS * hatCalACoeff sigmaSq aS (v .near) (v .far) 1 * hatCEave sigmaSq aS (v .eave) *
            xi2e * expLogIntegralJ2Formula (primaryRateSum OmegaPR η) Theta Ip sigmaSq (aS * xi2e))
      I1 + I2 - I3 - I4 := by
  have h1 : ∀ η : PrimaryBinaryVec M,
      expLogIntegralJ2 (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
        (xiStrong (v .near) (v .far) 1) =
      expLogIntegralJ2Formula (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
        (xiStrong (v .near) (v .far) 1) :=
    fun η ↦ expLogIntegralJ2_eq_formula (hne1 η)
  have h2 : ∀ η : PrimaryBinaryVec M,
      expLogIntegralJ2 (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
        (xiStrongEave (v .near) (v .far) (v .eave) 1) =
      expLogIntegralJ2Formula (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
        (xiStrongEave (v .near) (v .far) (v .eave) 1) :=
    fun η ↦ expLogIntegralJ2_eq_formula (hne2 η)
  have h3 : ∀ η : PrimaryBinaryVec M,
      expLogIntegralJ2 (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
        (aS * xiStrong (v .near) (v .far) 1) =
      expLogIntegralJ2Formula (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
        (aS * xiStrong (v .near) (v .far) 1) :=
    fun η ↦ expLogIntegralJ2_eq_formula (hne3 η)
  have h4 : ∀ η : PrimaryBinaryVec M,
      expLogIntegralJ2 (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
        (aS * xiStrongEave (v .near) (v .far) (v .eave) 1) =
      expLogIntegralJ2Formula (primaryRateSum (fun m ↦ v (.primary m)) η) (Ip / Pmax) Ip sigmaSq
        (aS * xiStrongEave (v .near) (v .far) (v .eave) 1) :=
    fun η ↦ expLogIntegralJ2_eq_formula (hne4 η)
  rw [weakUserESR_eq_closed hM hPmax hIp hsigma haS haW ha_sum hv hind hlaw,
    weakUserESRClosed_apply, weakIntegral2_apply, weakIntegral4_apply]
  dsimp only
  simp only [h1, h2, h3, h4]

/-- Exact closed-form ergodic sum secrecy rate $\bar{R}_{\mathrm{sum}} = \bar{R}_{\mathrm{s}} +
\bar{R}_{\mathrm{w}}$ of the downlink NOMA system (Section III). -/
theorem nomaSumSecrecyRate_eq_closed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (hM : 1 ≤ M) {Pmax Ip sigmaSq aS aW : ℝ} (hPmax : 0 < Pmax) (hIp : 0 < Ip)
    (hsigma : 0 ≤ sigmaSq) (haS : 0 < aS) (haW : 0 < aW) (ha_sum : aS + aW = 1)
    {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i) {hTilde : LinkIndex M → Ω → ℂ}
    (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    nomaSumSecrecyRate P hM Pmax Ip sigmaSq aS aW hTilde =
      nomaSumSecrecyRateClosed (fun m ↦ v (.primary m)) Pmax Ip sigmaSq aS
        (v .near) (v .far) (v .eave) := by
  rw [nomaSumSecrecyRate_def, nomaSumSecrecyRateClosed_def,
    strongUserESR_eq_closed hM hPmax hIp hsigma haS hv hind hlaw,
    weakUserESR_eq_closed hM hPmax hIp hsigma haS haW ha_sum hv hind hlaw]

end ExactClosedFormTheorems

end Papers.arxiv_2105_07398
