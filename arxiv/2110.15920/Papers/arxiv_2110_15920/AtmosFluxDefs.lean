module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Waruszewski, Jeremy E. Kozdon, Lucas
   C. Wilcox, Thomas H. Gibson, Francis X. Giraldo, "Entropy Stable Discontinuous Galerkin
   Methods for Balance Laws in Non-Conservative Form: Applications to the Euler Equations with
   Gravity", arXiv:2110.15920, https://arxiv.org/abs/2110.15920, DOI:
   https://doi.org/10.1016/j.jcp.2022.111507. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Real.LogarithmicMean
public import Papers.arxiv_2110_15920.AtmosphericConservation
public import Papers.arxiv_2110_15920.DiscreteEntropyDG

/-!
# Two-Point Atmospheric Euler EC and Matrix-Dissipation Flux Definitions (`arXiv:2110.15920v2`)

Shared two-point numerical flux definitions for the 3D rotating, gravitating compressible Euler
equations from Section 4.6 and Appendix A of Waruszewski, Kozdon, Wilcox, Gibson, and Giraldo
(`arXiv:2110.15920v2`, `blesdg.tex`, ll. 1752–1889, 2308–2408).

## Main declarations

- `Papers.arxiv_2110_15920`: `atmosStatePosAdmissibleSet`, `twoPointAvg`, `twoPointJump`,
  `logarithmicMean_eq_paper_logAvg`, `logarithmicMean_mul_twoPointJump_log`, `atmosMassFluxStar`,
  `atmosPressureStar`, `atmosVelAvgNormSq`, `atmosVelNormSqAvg`, `atmosEnergyStar`, `atmosRhoHat`,
  `atmosFluctA`, `atmosFluctH`, `atmosECCoreFlux`, `atmosEulerLeftFlux`, `atmosECFlux`,
  `atmosNormalECFlux`, `atmosNormalVel`, `atmosKinEnergyBar`, `atmosSoundSpeedStar`,
  `atmosEnthalpyStar`, `atmosRightEigenvectors`, `atmosAbsEigenvalues`, `atmosEntropyScaling`,
  `atmosTangentialProj`, `atmosWaveWeight1`, `atmosWaveWeight2`, `atmosWaveWeight3`,
  `atmosMatrixDissAction`, `atmosMatrixDissMatrix`, `atmosMatrixDissFlux`.

## Source correspondence (`blesdg.tex`)

- Sec. 4.6 (Eqs. (73a–d), (74a–b), (75a–b), (76), ll. 1759–1833): `twoPointAvg`, `twoPointJump`,
  `atmosMassFluxStar`, `atmosPressureStar`, `atmosEnergyStar`, `atmosRhoHat`, `atmosFluctA`,
  `atmosFluctH`, `atmosECCoreFlux`, `atmosEulerLeftFlux`, `atmosECFlux`.
- App. A (Eqs. (A.1)–(A.5) and componentwise matrix-dissipation action, ll. 2308–2408):
  `atmosNormalECFlux`, `atmosNormalVel`, `atmosKinEnergyBar`, `atmosSoundSpeedStar`,
  `atmosEnthalpyStar`, `atmosRightEigenvectors`, `atmosAbsEigenvalues`, `atmosEntropyScaling`,
  `atmosTangentialProj`, `atmosWaveWeight1`, `atmosWaveWeight2`, `atmosWaveWeight3`,
  `atmosMatrixDissAction`, `atmosMatrixDissMatrix`, `atmosMatrixDissFlux`.

## Formalization notes

See `MatrixDissipation` for the amended transpose `R_n |Λ_n| T_n R_nᵀ` (vs `R_nᵀ |Λ_n| T_n R_n` at
l. 2320), acoustic average velocity `{{u}}` in `w_1, w_3` (vs `[[u]]` at ll. 2395, 2402), and `+`
tangential shear signs (vs `-` at ll. 2377–2378, 2386).
-/

public section

namespace Papers.arxiv_2110_15920

open Set
open scoped Matrix

noncomputable section

/-! ### 1. Admissible State-Position Pairs, Arithmetic Average, Jump, and Logarithmic Mean -/

section TwoPointOperators

/-- Admissible state-position domain `{(q, x) | q ∈ atmosAdmissibleSet (φ x)}`. -/
def atmosStatePosAdmissibleSet (φ : (Fin 3 → ℝ) → ℝ) : Set ((Fin 5 → ℝ) × (Fin 3 → ℝ)) :=
  {px | px.1 ∈ atmosAdmissibleSet (φ px.2)}

theorem atmosStatePosAdmissibleSet_def (φ : (Fin 3 → ℝ) → ℝ) :
    atmosStatePosAdmissibleSet φ = {px | px.1 ∈ atmosAdmissibleSet (φ px.2)} := by rfl

@[simp, grind =]
theorem mem_atmosStatePosAdmissibleSet_iff {φ : (Fin 3 → ℝ) → ℝ} {q : Fin 5 → ℝ}
    {x : Fin 3 → ℝ} :
    (q, x) ∈ atmosStatePosAdmissibleSet φ ↔ q ∈ atmosAdmissibleSet (φ x) := by rfl

/-- Two-point arithmetic average `{{a}} = (a⁺ + a⁻) / 2` with left/interior slot `aMinus` and
right/exterior slot `aPlus`. -/
def twoPointAvg (aMinus aPlus : ℝ) : ℝ := (aPlus + aMinus) / 2

theorem twoPointAvg_def (aMinus aPlus : ℝ) :
    twoPointAvg aMinus aPlus = (aPlus + aMinus) / 2 := by rfl

@[simp, grind =]
theorem twoPointAvg_self (a : ℝ) : twoPointAvg a a = a := by rw [twoPointAvg_def]; ring

theorem twoPointAvg_comm (a b : ℝ) : twoPointAvg a b = twoPointAvg b a := by
  rw [twoPointAvg_def, twoPointAvg_def]; ring

theorem twoPointAvg_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < twoPointAvg a b := by
  rw [twoPointAvg_def]; linarith

/-- Two-point jump `[[a]] = a⁺ - a⁻` from left/interior `aMinus` to right/exterior `aPlus`. -/
def twoPointJump (aMinus aPlus : ℝ) : ℝ := aPlus - aMinus

theorem twoPointJump_def (aMinus aPlus : ℝ) :
    twoPointJump aMinus aPlus = aPlus - aMinus := by rfl

@[simp, grind =]
theorem twoPointJump_self (a : ℝ) : twoPointJump a a = 0 := by
  rw [twoPointJump_def]; exact sub_self a

theorem twoPointJump_swap (a b : ℝ) : twoPointJump b a = -twoPointJump a b := by
  rw [twoPointJump_def, twoPointJump_def]; ring

/-- Discrete Leibniz product rule `[[a b]] = {{a}} [[b]] + {{b}} [[a]]`. -/
theorem twoPointJump_mul (a₁ a₂ b₁ b₂ : ℝ) :
    twoPointJump (a₁ * b₁) (a₂ * b₂) =
      twoPointAvg a₁ a₂ * twoPointJump b₁ b₂ + twoPointAvg b₁ b₂ * twoPointJump a₁ a₂ := by
  simp only [twoPointAvg_def, twoPointJump_def]; ring

/-- Discrete square jump identity `[[a²]] = 2 {{a}} [[a]]`. -/
theorem twoPointJump_sq (a₁ a₂ : ℝ) :
    twoPointJump (a₁ ^ 2) (a₂ ^ 2) = 2 * twoPointAvg a₁ a₂ * twoPointJump a₁ a₂ := by
  simp only [twoPointAvg_def, twoPointJump_def]; ring

/-- Agreement of canonical `Real.logarithmicMean aMinus aPlus` with `(a⁺ - a⁻) / (log a⁺ - log a⁻)`
for distinct positive arguments. -/
theorem logarithmicMean_eq_paper_logAvg {aMinus aPlus : ℝ} (hm : 0 < aMinus) (hp : 0 < aPlus)
    (hne : aPlus ≠ aMinus) :
    Real.logarithmicMean aMinus aPlus =
      (aPlus - aMinus) / (Real.log aPlus - Real.log aMinus) := by
  rw [Real.logarithmicMean_comm, Real.logarithmicMean_of_pos_ne hp hm hne]

/-- Defining jump-logarithm identity `{{a}}_log * [[log a]] = [[a]]` for positive arguments. -/
theorem logarithmicMean_mul_twoPointJump_log {aMinus aPlus : ℝ} (hm : 0 < aMinus)
    (hp : 0 < aPlus) :
    Real.logarithmicMean aMinus aPlus * twoPointJump (Real.log aMinus) (Real.log aPlus) =
      twoPointJump aMinus aPlus := by
  rw [Real.logarithmicMean_comm, twoPointJump_def, twoPointJump_def]
  exact Real.logarithmicMean_mul_sub_log hp hm

end TwoPointOperators

/-! ### 2. Section 4.6 Two-Point Auxiliary Quantities and Atmospheric EC Fluctuation Flux -/

section AtmosECDefinitions

/-- Two-point mass flux `(ρ u_i)* = {{ρ}}_log {{u_i}}`. -/
def atmosMassFluxStar (qMinus qPlus : Fin 5 → ℝ) (i : Fin 3) : ℝ :=
  Real.logarithmicMean (qMinus 0) (qPlus 0) *
    twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i)

theorem atmosMassFluxStar_def (qMinus qPlus : Fin 5 → ℝ) (i : Fin 3) :
    atmosMassFluxStar qMinus qPlus i =
      Real.logarithmicMean (qMinus 0) (qPlus 0) *
        twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i) := by rfl

theorem atmosMassFluxStar_comm (qMinus qPlus : Fin 5 → ℝ) (i : Fin 3) :
    atmosMassFluxStar qPlus qMinus i = atmosMassFluxStar qMinus qPlus i := by
  rw [atmosMassFluxStar_def, atmosMassFluxStar_def, Real.logarithmicMean_comm, twoPointAvg_comm]

/-- Two-point pressure `p* = {{ρ}} / (2 {{b}})`. -/
def atmosPressureStar (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ)
    (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) : ℝ :=
  twoPointAvg (qMinus 0) (qPlus 0) /
    (2 * twoPointAvg (atmosInvTemp γ (φ xMinus) qMinus) (atmosInvTemp γ (φ xPlus) qPlus))

theorem atmosPressureStar_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosPressureStar γ φ qMinus xMinus qPlus xPlus =
      twoPointAvg (qMinus 0) (qPlus 0) /
        (2 * twoPointAvg (atmosInvTemp γ (φ xMinus) qMinus) (atmosInvTemp γ (φ xPlus) qPlus)) := by
  rfl

theorem atmosPressureStar_comm (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosPressureStar γ φ qPlus xPlus qMinus xMinus =
      atmosPressureStar γ φ qMinus xMinus qPlus xPlus := by
  simp only [atmosPressureStar_def, twoPointAvg_comm]

/-- Squared Euclidean norm `‖{{u}}‖₂² = ∑ i, {{u_i}}²` of the average velocity. -/
def atmosVelAvgNormSq (qMinus qPlus : Fin 5 → ℝ) : ℝ :=
  ∑ i : Fin 3, twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i) ^ 2

theorem atmosVelAvgNormSq_def (qMinus qPlus : Fin 5 → ℝ) :
    atmosVelAvgNormSq qMinus qPlus =
      ∑ i : Fin 3, twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i) ^ 2 := by rfl

theorem atmosVelAvgNormSq_comm (qMinus qPlus : Fin 5 → ℝ) :
    atmosVelAvgNormSq qPlus qMinus = atmosVelAvgNormSq qMinus qPlus := by
  rw [atmosVelAvgNormSq_def, atmosVelAvgNormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [twoPointAvg_comm]

/-- Arithmetic average `{{‖u‖₂²}}` of the squared fluid speed. -/
def atmosVelNormSqAvg (qMinus qPlus : Fin 5 → ℝ) : ℝ :=
  twoPointAvg (∑ i : Fin 3, atmosVelocity qMinus i ^ 2) (∑ i : Fin 3, atmosVelocity qPlus i ^ 2)

theorem atmosVelNormSqAvg_def (qMinus qPlus : Fin 5 → ℝ) :
    atmosVelNormSqAvg qMinus qPlus =
      twoPointAvg (∑ i : Fin 3, atmosVelocity qMinus i ^ 2)
        (∑ i : Fin 3, atmosVelocity qPlus i ^ 2) := by rfl

theorem atmosVelNormSqAvg_comm (qMinus qPlus : Fin 5 → ℝ) :
    atmosVelNormSqAvg qPlus qMinus = atmosVelNormSqAvg qMinus qPlus := by
  rw [atmosVelNormSqAvg_def, atmosVelNormSqAvg_def, twoPointAvg_comm]

/-- Two-point specific total energy
`e* = 1 / (2 (γ - 1) {{b}}_log) + {{φ}} + ‖{{u}}‖₂² - {{‖u‖₂²}} / 2`. -/
def atmosEnergyStar (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ)
    (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) : ℝ :=
  1 / (2 * (γ - 1) *
      Real.logarithmicMean (atmosInvTemp γ (φ xMinus) qMinus) (atmosInvTemp γ (φ xPlus) qPlus)) +
    twoPointAvg (φ xMinus) (φ xPlus) +
    atmosVelAvgNormSq qMinus qPlus - atmosVelNormSqAvg qMinus qPlus / 2

theorem atmosEnergyStar_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosEnergyStar γ φ qMinus xMinus qPlus xPlus =
      1 / (2 * (γ - 1) * Real.logarithmicMean (atmosInvTemp γ (φ xMinus) qMinus)
          (atmosInvTemp γ (φ xPlus) qPlus)) +
        twoPointAvg (φ xMinus) (φ xPlus) +
        atmosVelAvgNormSq qMinus qPlus - atmosVelNormSqAvg qMinus qPlus / 2 := by rfl

theorem atmosEnergyStar_comm (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosEnergyStar γ φ qPlus xPlus qMinus xMinus =
      atmosEnergyStar γ φ qMinus xMinus qPlus xPlus := by
  simp only [atmosEnergyStar_def, Real.logarithmicMean_comm, twoPointAvg_comm,
    atmosVelAvgNormSq_comm, atmosVelNormSqAvg_comm]

/-- Nonsymmetric two-point density factor `ρ̂ = {{b}} {{ρ}}_log / b⁻`. -/
def atmosRhoHat (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ)
    (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) : ℝ :=
  twoPointAvg (atmosInvTemp γ (φ xMinus) qMinus) (atmosInvTemp γ (φ xPlus) qPlus) *
    Real.logarithmicMean (qMinus 0) (qPlus 0) / atmosInvTemp γ (φ xMinus) qMinus

theorem atmosRhoHat_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ)
    (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosRhoHat γ φ qMinus xMinus qPlus xPlus =
      twoPointAvg (atmosInvTemp γ (φ xMinus) qMinus) (atmosInvTemp γ (φ xPlus) qPlus) *
        Real.logarithmicMean (qMinus 0) (qPlus 0) / atmosInvTemp γ (φ xMinus) qMinus := by rfl

/-- Two-point `5 × 6` fluctuation matrix `𝒜_k(q⁻, x⁻, q⁺, x⁺)` in direction `k : Fin 3`. -/
def atmosFluctA (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) : Matrix (Fin 5) (Fin 6) ℝ :=
  Matrix.of fun r c ↦
    2⁻¹ * (if c = 5 then
      (if r = momIdx k then atmosRhoHat γ φ qMinus xMinus qPlus xPlus else 0)
    else if r.castSucc = c then 1 else 0)

theorem atmosFluctA_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosFluctA γ φ k qMinus xMinus qPlus xPlus = Matrix.of fun r c ↦
      2⁻¹ * (if c = 5 then
        (if r = momIdx k then atmosRhoHat γ φ qMinus xMinus qPlus xPlus else 0)
      else if r.castSucc = c then 1 else 0) := by rfl

@[simp, grind =]
theorem atmosFluctA_apply (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) (r : Fin 5) (c : Fin 6) :
    atmosFluctA γ φ k qMinus xMinus qPlus xPlus r c =
      2⁻¹ * (if c = 5 then
        (if r = momIdx k then atmosRhoHat γ φ qMinus xMinus qPlus xPlus else 0)
      else if r.castSucc = c then 1 else 0) := by rfl

@[simp, grind =]
theorem atmosFluctA_mulVec_zero (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) (v : Fin 6 → ℝ) :
    (atmosFluctA γ φ k qMinus xMinus qPlus xPlus *ᵥ v) 0 = 2⁻¹ * v 0 := by
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]

@[simp, grind =]
theorem atmosFluctA_mulVec_momIdx (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) (v : Fin 6 → ℝ) (i : Fin 3) :
    (atmosFluctA γ φ k qMinus xMinus qPlus xPlus *ᵥ v) (momIdx i) =
      2⁻¹ * (v (momIdx i).castSucc +
        (if i = k then atmosRhoHat γ φ qMinus xMinus qPlus xPlus * v 5 else 0)) := by
  fin_cases i <;> fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> ring

@[simp, grind =]
theorem atmosFluctA_mulVec_four (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) (v : Fin 6 → ℝ) :
    (atmosFluctA γ φ k qMinus xMinus qPlus xPlus *ᵥ v) 4 = 2⁻¹ * v 4 := by
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]

/-- Two-point 6-component fluctuation flux vector `ℋ_k(q⁻, x⁻, q⁺, x⁺)` in direction `k : Fin 3`. -/
def atmosFluctH (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) : Fin 6 → ℝ :=
  let mStar := atmosMassFluxStar qMinus qPlus k
  let pStar := atmosPressureStar γ φ qMinus xMinus qPlus xPlus
  let eStar := atmosEnergyStar γ φ qMinus xMinus qPlus xPlus
  ![mStar,
    mStar * twoPointAvg (atmosVelocity qMinus 0) (atmosVelocity qPlus 0) +
      (if k = 0 then pStar else 0),
    mStar * twoPointAvg (atmosVelocity qMinus 1) (atmosVelocity qPlus 1) +
      (if k = 1 then pStar else 0),
    mStar * twoPointAvg (atmosVelocity qMinus 2) (atmosVelocity qPlus 2) +
      (if k = 2 then pStar else 0),
    eStar * mStar + twoPointAvg (atmosVelocity qMinus k) (atmosVelocity qPlus k) * pStar,
    φ xPlus]

theorem atmosFluctH_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosFluctH γ φ k qMinus xMinus qPlus xPlus =
      let mStar := atmosMassFluxStar qMinus qPlus k
      let pStar := atmosPressureStar γ φ qMinus xMinus qPlus xPlus
      let eStar := atmosEnergyStar γ φ qMinus xMinus qPlus xPlus
      ![mStar,
        mStar * twoPointAvg (atmosVelocity qMinus 0) (atmosVelocity qPlus 0) +
          (if k = 0 then pStar else 0),
        mStar * twoPointAvg (atmosVelocity qMinus 1) (atmosVelocity qPlus 1) +
          (if k = 1 then pStar else 0),
        mStar * twoPointAvg (atmosVelocity qMinus 2) (atmosVelocity qPlus 2) +
          (if k = 2 then pStar else 0),
        eStar * mStar + twoPointAvg (atmosVelocity qMinus k) (atmosVelocity qPlus k) * pStar,
        φ xPlus] := by rfl

@[simp, grind =]
theorem atmosFluctH_zero (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosFluctH γ φ k qMinus xMinus qPlus xPlus 0 = atmosMassFluxStar qMinus qPlus k := by rfl

@[simp, grind =]
theorem atmosFluctH_momIdx (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) (i : Fin 3) :
    atmosFluctH γ φ k qMinus xMinus qPlus xPlus (momIdx i).castSucc =
      atmosMassFluxStar qMinus qPlus k *
        twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i) +
      (if i = k then atmosPressureStar γ φ qMinus xMinus qPlus xPlus else 0) := by
  fin_cases i <;> fin_cases k <;> rfl

@[simp, grind =]
theorem atmosFluctH_four (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosFluctH γ φ k qMinus xMinus qPlus xPlus 4 =
      atmosEnergyStar γ φ qMinus xMinus qPlus xPlus * atmosMassFluxStar qMinus qPlus k +
        twoPointAvg (atmosVelocity qMinus k) (atmosVelocity qPlus k) *
          atmosPressureStar γ φ qMinus xMinus qPlus xPlus := by rfl

@[simp, grind =]
theorem atmosFluctH_five (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosFluctH γ φ k qMinus xMinus qPlus xPlus 5 = φ xPlus := by rfl

/-- Two-point core vector of the atmospheric entropy-conservative numerical flux (first column
vector of `(eq:num:ec_flux)`, omitting the purely left-slot Euler flux). -/
def atmosECCoreFlux (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) : Fin 5 → ℝ :=
  let mStar := atmosMassFluxStar qMinus qPlus k
  let pStar := atmosPressureStar γ φ qMinus xMinus qPlus xPlus
  let eStar := atmosEnergyStar γ φ qMinus xMinus qPlus xPlus
  let geo := 2⁻¹ * atmosRhoHat γ φ qMinus xMinus qPlus xPlus * twoPointJump (φ xMinus) (φ xPlus)
  ![mStar,
    mStar * twoPointAvg (atmosVelocity qMinus 0) (atmosVelocity qPlus 0) +
      (if k = 0 then pStar + geo else 0),
    mStar * twoPointAvg (atmosVelocity qMinus 1) (atmosVelocity qPlus 1) +
      (if k = 1 then pStar + geo else 0),
    mStar * twoPointAvg (atmosVelocity qMinus 2) (atmosVelocity qPlus 2) +
      (if k = 2 then pStar + geo else 0),
    eStar * mStar + twoPointAvg (atmosVelocity qMinus k) (atmosVelocity qPlus k) * pStar]

theorem atmosECCoreFlux_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosECCoreFlux γ φ k qMinus xMinus qPlus xPlus =
      let mStar := atmosMassFluxStar qMinus qPlus k
      let pStar := atmosPressureStar γ φ qMinus xMinus qPlus xPlus
      let eStar := atmosEnergyStar γ φ qMinus xMinus qPlus xPlus
      let geo := 2⁻¹ * atmosRhoHat γ φ qMinus xMinus qPlus xPlus * twoPointJump (φ xMinus) (φ xPlus)
      ![mStar,
        mStar * twoPointAvg (atmosVelocity qMinus 0) (atmosVelocity qPlus 0) +
          (if k = 0 then pStar + geo else 0),
        mStar * twoPointAvg (atmosVelocity qMinus 1) (atmosVelocity qPlus 1) +
          (if k = 1 then pStar + geo else 0),
        mStar * twoPointAvg (atmosVelocity qMinus 2) (atmosVelocity qPlus 2) +
          (if k = 2 then pStar + geo else 0),
        eStar * mStar + twoPointAvg (atmosVelocity qMinus k) (atmosVelocity qPlus k) * pStar] := by
  rfl

@[simp, grind =]
theorem atmosECCoreFlux_zero (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosECCoreFlux γ φ k qMinus xMinus qPlus xPlus 0 = atmosMassFluxStar qMinus qPlus k := by rfl

@[simp, grind =]
theorem atmosECCoreFlux_momIdx (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) (i : Fin 3) :
    atmosECCoreFlux γ φ k qMinus xMinus qPlus xPlus (momIdx i) =
      atmosMassFluxStar qMinus qPlus k *
        twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i) +
      (if i = k then atmosPressureStar γ φ qMinus xMinus qPlus xPlus +
        2⁻¹ * atmosRhoHat γ φ qMinus xMinus qPlus xPlus * twoPointJump (φ xMinus) (φ xPlus)
      else 0) := by
  fin_cases i <;> fin_cases k <;> rfl

@[simp, grind =]
theorem atmosECCoreFlux_four (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosECCoreFlux γ φ k qMinus xMinus qPlus xPlus 4 =
      atmosEnergyStar γ φ qMinus xMinus qPlus xPlus * atmosMassFluxStar qMinus qPlus k +
        twoPointAvg (atmosVelocity qMinus k) (atmosVelocity qPlus k) *
          atmosPressureStar γ φ qMinus xMinus qPlus xPlus := by rfl

/-- Left-slot single-state Euler physical flux vector `(ρ⁻ u_k⁻, ρ⁻ u_k⁻ u_i⁻ + δ_{ik} p⁻,
u_k⁻ (ρ⁻ e⁻ + p⁻))ᵀ` subtracted in `atmosECFlux`. -/
def atmosEulerLeftFlux (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) : Fin 5 → ℝ :=
  fun r ↦ atmosH γ φ k qMinus xMinus r.castSucc

theorem atmosEulerLeftFlux_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) :
    atmosEulerLeftFlux γ φ k qMinus xMinus = fun r ↦ atmosH γ φ k qMinus xMinus r.castSucc := by rfl

@[simp, grind =]
theorem atmosEulerLeftFlux_apply (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (r : Fin 5) :
    atmosEulerLeftFlux γ φ k qMinus xMinus r = atmosH γ φ k qMinus xMinus r.castSucc := by rfl

/-- Explicit Chandrashekar–Renac entropy-conservative fluctuation flux `𝒟_k(q⁻, x⁻, q⁺, x⁺)`
for the 3D gravitating atmospheric Euler equations. -/
def atmosECFlux (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) : Fin 5 → ℝ :=
  atmosECCoreFlux γ φ k qMinus xMinus qPlus xPlus - atmosEulerLeftFlux γ φ k qMinus xMinus

theorem atmosECFlux_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosECFlux γ φ k qMinus xMinus qPlus xPlus =
      atmosECCoreFlux γ φ k qMinus xMinus qPlus xPlus - atmosEulerLeftFlux γ φ k qMinus xMinus := by
  rfl

@[simp, grind =]
theorem atmosECFlux_apply (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) (r : Fin 5) :
    atmosECFlux γ φ k qMinus xMinus qPlus xPlus r =
      atmosECCoreFlux γ φ k qMinus xMinus qPlus xPlus r -
        atmosEulerLeftFlux γ φ k qMinus xMinus r := by rfl

end AtmosECDefinitions

/-! ### 3. Appendix A Normal EC Flux and Winters-Style Matrix Dissipation Operators -/

section MatrixDissipationDefinitions

/-- Normal-contracted entropy-conservative fluctuation flux `𝒟_n = ∑ k, n_k 𝒟_k`. -/
def atmosNormalECFlux (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ∑ k : Fin 3, n k • atmosECFlux γ φ k qMinus xMinus qPlus xPlus

theorem atmosNormalECFlux_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosNormalECFlux γ φ n qMinus xMinus qPlus xPlus =
      ∑ k : Fin 3, n k • atmosECFlux γ φ k qMinus xMinus qPlus xPlus := by rfl

@[simp, grind =]
theorem atmosNormalECFlux_apply (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) (r : Fin 5) :
    atmosNormalECFlux γ φ n qMinus xMinus qPlus xPlus r =
      ∑ k : Fin 3, n k * atmosECFlux γ φ k qMinus xMinus qPlus xPlus r := by
  simp [atmosNormalECFlux_def, Finset.sum_apply]

/-- Normal average fluid velocity `u_n = n ⬝ᵥ {{u}}`. -/
def atmosNormalVel (n : Fin 3 → ℝ) (qMinus qPlus : Fin 5 → ℝ) : ℝ :=
  ∑ i : Fin 3, n i * twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i)

theorem atmosNormalVel_def (n : Fin 3 → ℝ) (qMinus qPlus : Fin 5 → ℝ) :
    atmosNormalVel n qMinus qPlus =
      ∑ i : Fin 3, n i * twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i) := by rfl

/-- Specific kinetic-energy average `u̅² = 2 ‖{{u}}‖₂² - {{‖u‖₂²}}`. -/
def atmosKinEnergyBar (qMinus qPlus : Fin 5 → ℝ) : ℝ :=
  2 * atmosVelAvgNormSq qMinus qPlus - atmosVelNormSqAvg qMinus qPlus

theorem atmosKinEnergyBar_def (qMinus qPlus : Fin 5 → ℝ) :
    atmosKinEnergyBar qMinus qPlus =
      2 * atmosVelAvgNormSq qMinus qPlus - atmosVelNormSqAvg qMinus qPlus := by rfl

/-- Interface acoustic wave speed `c* = √(p* / {{ρ}}_log)`. -/
def atmosSoundSpeedStar (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ)
    (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (atmosPressureStar γ φ qMinus xMinus qPlus xPlus /
    Real.logarithmicMean (qMinus 0) (qPlus 0))

theorem atmosSoundSpeedStar_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosSoundSpeedStar γ φ qMinus xMinus qPlus xPlus =
      Real.sqrt (atmosPressureStar γ φ qMinus xMinus qPlus xPlus /
        Real.logarithmicMean (qMinus 0) (qPlus 0)) := by rfl

/-- Interface specific stagnation enthalpy
`h* = γ / (2 {{b}}_log (γ - 1)) + u̅² / 2 + {{φ}}`. -/
def atmosEnthalpyStar (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ)
    (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) : ℝ :=
  γ / (2 * Real.logarithmicMean (atmosInvTemp γ (φ xMinus) qMinus)
      (atmosInvTemp γ (φ xPlus) qPlus) * (γ - 1)) +
    atmosKinEnergyBar qMinus qPlus / 2 + twoPointAvg (φ xMinus) (φ xPlus)

theorem atmosEnthalpyStar_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosEnthalpyStar γ φ qMinus xMinus qPlus xPlus =
      γ / (2 * Real.logarithmicMean (atmosInvTemp γ (φ xMinus) qMinus)
          (atmosInvTemp γ (φ xPlus) qPlus) * (γ - 1)) +
        atmosKinEnergyBar qMinus qPlus / 2 + twoPointAvg (φ xMinus) (φ xPlus) := by rfl

/-- Right-eigenvector matrix `R_n ∈ ℝ^{5 × 5}` associated with frame `(n, m, ℓ)`. -/
def atmosRightEigenvectors (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n m ell : Fin 3 → ℝ)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  let uAvg : Fin 3 → ℝ := fun i ↦ twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i)
  let un := atmosNormalVel n qMinus qPlus
  let cStar := atmosSoundSpeedStar γ φ qMinus xMinus qPlus xPlus
  let hStar := atmosEnthalpyStar γ φ qMinus xMinus qPlus xPlus
  let eKinPhi := atmosKinEnergyBar qMinus qPlus / 2 + twoPointAvg (φ xMinus) (φ xPlus)
  Matrix.of ![
    ![1, 1, 0, 0, 1],
    ![uAvg 0 - cStar * n 0, uAvg 0, m 0, ell 0, uAvg 0 + cStar * n 0],
    ![uAvg 1 - cStar * n 1, uAvg 1, m 1, ell 1, uAvg 1 + cStar * n 1],
    ![uAvg 2 - cStar * n 2, uAvg 2, m 2, ell 2, uAvg 2 + cStar * n 2],
    ![hStar - un * cStar, eKinPhi, m ⬝ᵥ uAvg, ell ⬝ᵥ uAvg, hStar + un * cStar]]

theorem atmosRightEigenvectors_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n m ell : Fin 3 → ℝ)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosRightEigenvectors γ φ n m ell qMinus xMinus qPlus xPlus =
      let uAvg : Fin 3 → ℝ := fun i ↦ twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i)
      let un := atmosNormalVel n qMinus qPlus
      let cStar := atmosSoundSpeedStar γ φ qMinus xMinus qPlus xPlus
      let hStar := atmosEnthalpyStar γ φ qMinus xMinus qPlus xPlus
      let eKinPhi := atmosKinEnergyBar qMinus qPlus / 2 + twoPointAvg (φ xMinus) (φ xPlus)
      Matrix.of ![
        ![1, 1, 0, 0, 1],
        ![uAvg 0 - cStar * n 0, uAvg 0, m 0, ell 0, uAvg 0 + cStar * n 0],
        ![uAvg 1 - cStar * n 1, uAvg 1, m 1, ell 1, uAvg 1 + cStar * n 1],
        ![uAvg 2 - cStar * n 2, uAvg 2, m 2, ell 2, uAvg 2 + cStar * n 2],
        ![hStar - un * cStar, eKinPhi, m ⬝ᵥ uAvg, ell ⬝ᵥ uAvg, hStar + un * cStar]] := by rfl

/-- Diagonal absolute-eigenvalue matrix `|Λ_n| = diag(|u_n - c*|, |u_n|, |u_n|, |u_n|, |u_n + c*|)`
for normal acoustic and advective waves. -/
def atmosAbsEigenvalues (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  let un := atmosNormalVel n qMinus qPlus
  let cStar := atmosSoundSpeedStar γ φ qMinus xMinus qPlus xPlus
  Matrix.diagonal ![|un - cStar|, |un|, |un|, |un|, |un + cStar|]

theorem atmosAbsEigenvalues_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosAbsEigenvalues γ φ n qMinus xMinus qPlus xPlus =
      let un := atmosNormalVel n qMinus qPlus
      let cStar := atmosSoundSpeedStar γ φ qMinus xMinus qPlus xPlus
      Matrix.diagonal ![|un - cStar|, |un|, |un|, |un|, |un + cStar|] := by rfl

/-- Diagonal Barth–Winters entropy scaling matrix
`T_n = diag({{ρ}}_log/(2γ), (γ - 1){{ρ}}_log/γ, p*, p*, {{ρ}}_log/(2γ))`. -/
def atmosEntropyScaling (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  let ρLog := Real.logarithmicMean (qMinus 0) (qPlus 0)
  let pStar := atmosPressureStar γ φ qMinus xMinus qPlus xPlus
  Matrix.diagonal ![ρLog / (2 * γ), (γ - 1) * ρLog / γ, pStar, pStar, ρLog / (2 * γ)]

theorem atmosEntropyScaling_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosEntropyScaling γ φ qMinus xMinus qPlus xPlus =
      let ρLog := Real.logarithmicMean (qMinus 0) (qPlus 0)
      let pStar := atmosPressureStar γ φ qMinus xMinus qPlus xPlus
      Matrix.diagonal ![ρLog / (2 * γ), (γ - 1) * ρLog / γ, pStar, pStar, ρLog / (2 * γ)] := by
  rfl

/-- Tangential projection matrix `T = I - n ⊗ n` onto the plane orthogonal to unit normal `n`. -/
def atmosTangentialProj (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - Matrix.vecMulVec n n

theorem atmosTangentialProj_def (n : Fin 3 → ℝ) :
    atmosTangentialProj n = 1 - Matrix.vecMulVec n n := by rfl

@[simp, grind =]
theorem atmosTangentialProj_apply (n : Fin 3 → ℝ) (i j : Fin 3) :
    atmosTangentialProj n i j = (if i = j then 1 else 0) - n i * n j := by
  simp [atmosTangentialProj_def, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- Repaired left-going acoustic wave weight `w₁(v)` (using `{{u}} - c* n`). -/
def atmosWaveWeight1 (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) (v : Fin 5 → ℝ) : ℝ :=
  let uAvg : Fin 3 → ℝ := fun i ↦ twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i)
  let un := atmosNormalVel n qMinus qPlus
  let cStar := atmosSoundSpeedStar γ φ qMinus xMinus qPlus xPlus
  let hStar := atmosEnthalpyStar γ φ qMinus xMinus qPlus xPlus
  |un - cStar| * (Real.logarithmicMean (qMinus 0) (qPlus 0) / (2 * γ)) *
    (v 0 + (∑ i : Fin 3, (uAvg i - cStar * n i) * v (momIdx i)) + (hStar - cStar * un) * v 4)

theorem atmosWaveWeight1_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) (v : Fin 5 → ℝ) :
    atmosWaveWeight1 γ φ n qMinus xMinus qPlus xPlus v =
      let uAvg : Fin 3 → ℝ := fun i ↦ twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i)
      let un := atmosNormalVel n qMinus qPlus
      let cStar := atmosSoundSpeedStar γ φ qMinus xMinus qPlus xPlus
      let hStar := atmosEnthalpyStar γ φ qMinus xMinus qPlus xPlus
      |un - cStar| * (Real.logarithmicMean (qMinus 0) (qPlus 0) / (2 * γ)) *
        (v 0 + (∑ i : Fin 3, (uAvg i - cStar * n i) * v (momIdx i)) +
          (hStar - cStar * un) * v 4) := by rfl

/-- Entropy wave weight `w₂(v)`. -/
def atmosWaveWeight2 (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) (v : Fin 5 → ℝ) : ℝ :=
  let uAvg : Fin 3 → ℝ := fun i ↦ twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i)
  let un := atmosNormalVel n qMinus qPlus
  let eKinPhi := atmosKinEnergyBar qMinus qPlus / 2 + twoPointAvg (φ xMinus) (φ xPlus)
  |un| * ((γ - 1) * Real.logarithmicMean (qMinus 0) (qPlus 0) / γ) *
    (v 0 + (∑ i : Fin 3, uAvg i * v (momIdx i)) + eKinPhi * v 4)

theorem atmosWaveWeight2_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) (v : Fin 5 → ℝ) :
    atmosWaveWeight2 γ φ n qMinus xMinus qPlus xPlus v =
      let uAvg : Fin 3 → ℝ := fun i ↦ twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i)
      let un := atmosNormalVel n qMinus qPlus
      let eKinPhi := atmosKinEnergyBar qMinus qPlus / 2 + twoPointAvg (φ xMinus) (φ xPlus)
      |un| * ((γ - 1) * Real.logarithmicMean (qMinus 0) (qPlus 0) / γ) *
        (v 0 + (∑ i : Fin 3, uAvg i * v (momIdx i)) + eKinPhi * v 4) := by rfl

/-- Repaired right-going acoustic wave weight `w₃(v)` (using `{{u}} + c* n`). -/
def atmosWaveWeight3 (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) (v : Fin 5 → ℝ) : ℝ :=
  let uAvg : Fin 3 → ℝ := fun i ↦ twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i)
  let un := atmosNormalVel n qMinus qPlus
  let cStar := atmosSoundSpeedStar γ φ qMinus xMinus qPlus xPlus
  let hStar := atmosEnthalpyStar γ φ qMinus xMinus qPlus xPlus
  |un + cStar| * (Real.logarithmicMean (qMinus 0) (qPlus 0) / (2 * γ)) *
    (v 0 + (∑ i : Fin 3, (uAvg i + cStar * n i) * v (momIdx i)) + (hStar + cStar * un) * v 4)

theorem atmosWaveWeight3_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) (v : Fin 5 → ℝ) :
    atmosWaveWeight3 γ φ n qMinus xMinus qPlus xPlus v =
      let uAvg : Fin 3 → ℝ := fun i ↦ twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i)
      let un := atmosNormalVel n qMinus qPlus
      let cStar := atmosSoundSpeedStar γ φ qMinus xMinus qPlus xPlus
      let hStar := atmosEnthalpyStar γ φ qMinus xMinus qPlus xPlus
      |un + cStar| * (Real.logarithmicMean (qMinus 0) (qPlus 0) / (2 * γ)) *
        (v 0 + (∑ i : Fin 3, (uAvg i + cStar * n i) * v (momIdx i)) +
          (hStar + cStar * un) * v 4) := by rfl

/-- Repaired basis-independent action `H_n v` of the Winters-style matrix dissipation operator on
any entropy-jump vector `v : Fin 5 → ℝ`. -/
def atmosMatrixDissAction (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) (v : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let uAvg : Fin 3 → ℝ := fun i ↦ twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i)
  let un := atmosNormalVel n qMinus qPlus
  let cStar := atmosSoundSpeedStar γ φ qMinus xMinus qPlus xPlus
  let pStar := atmosPressureStar γ φ qMinus xMinus qPlus xPlus
  let hStar := atmosEnthalpyStar γ φ qMinus xMinus qPlus xPlus
  let eKinPhi := atmosKinEnergyBar qMinus qPlus / 2 + twoPointAvg (φ xMinus) (φ xPlus)
  let w1 := atmosWaveWeight1 γ φ n qMinus xMinus qPlus xPlus v
  let w2 := atmosWaveWeight2 γ φ n qMinus xMinus qPlus xPlus v
  let w3 := atmosWaveWeight3 γ φ n qMinus xMinus qPlus xPlus v
  let vm : Fin 3 → ℝ := fun i ↦ v (momIdx i)
  let T := atmosTangentialProj n
  let shearMom := (|un| * pStar) • (T *ᵥ (vm + v 4 • uAvg))
  let Tu := T *ᵥ uAvg
  let shearEng := |un| * pStar * ((Tu ⬝ᵥ vm) + (Tu ⬝ᵥ Tu) * v 4)
  ![w1 + w2 + w3,
    w1 * (uAvg 0 - cStar * n 0) + w2 * uAvg 0 + w3 * (uAvg 0 + cStar * n 0) + shearMom 0,
    w1 * (uAvg 1 - cStar * n 1) + w2 * uAvg 1 + w3 * (uAvg 1 + cStar * n 1) + shearMom 1,
    w1 * (uAvg 2 - cStar * n 2) + w2 * uAvg 2 + w3 * (uAvg 2 + cStar * n 2) + shearMom 2,
    w1 * (hStar - cStar * un) + w2 * eKinPhi + w3 * (hStar + cStar * un) + shearEng]

theorem atmosMatrixDissAction_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ)
    (v : Fin 5 → ℝ) :
    atmosMatrixDissAction γ φ n qMinus xMinus qPlus xPlus v =
      let uAvg : Fin 3 → ℝ := fun i ↦ twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i)
      let un := atmosNormalVel n qMinus qPlus
      let cStar := atmosSoundSpeedStar γ φ qMinus xMinus qPlus xPlus
      let pStar := atmosPressureStar γ φ qMinus xMinus qPlus xPlus
      let hStar := atmosEnthalpyStar γ φ qMinus xMinus qPlus xPlus
      let eKinPhi := atmosKinEnergyBar qMinus qPlus / 2 + twoPointAvg (φ xMinus) (φ xPlus)
      let w1 := atmosWaveWeight1 γ φ n qMinus xMinus qPlus xPlus v
      let w2 := atmosWaveWeight2 γ φ n qMinus xMinus qPlus xPlus v
      let w3 := atmosWaveWeight3 γ φ n qMinus xMinus qPlus xPlus v
      let vm : Fin 3 → ℝ := fun i ↦ v (momIdx i)
      let T := atmosTangentialProj n
      let shearMom := (|un| * pStar) • (T *ᵥ (vm + v 4 • uAvg))
      let Tu := T *ᵥ uAvg
      let shearEng := |un| * pStar * ((Tu ⬝ᵥ vm) + (Tu ⬝ᵥ Tu) * v 4)
      ![w1 + w2 + w3,
        w1 * (uAvg 0 - cStar * n 0) + w2 * uAvg 0 + w3 * (uAvg 0 + cStar * n 0) + shearMom 0,
        w1 * (uAvg 1 - cStar * n 1) + w2 * uAvg 1 + w3 * (uAvg 1 + cStar * n 1) + shearMom 1,
        w1 * (uAvg 2 - cStar * n 2) + w2 * uAvg 2 + w3 * (uAvg 2 + cStar * n 2) + shearMom 2,
        w1 * (hStar - cStar * un) + w2 * eKinPhi + w3 * (hStar + cStar * un) + shearEng] := by
  rfl

/-- Basis-independent `5 × 5` matrix representation `H_n` whose `mulVec` equals
`atmosMatrixDissAction`. -/
def atmosMatrixDissMatrix (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun r c ↦
    atmosMatrixDissAction γ φ n qMinus xMinus qPlus xPlus (Pi.single c 1) r

theorem atmosMatrixDissMatrix_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus = Matrix.of fun r c ↦
      atmosMatrixDissAction γ φ n qMinus xMinus qPlus xPlus (Pi.single c 1) r := by rfl

@[simp, grind =]
theorem atmosMatrixDissMatrix_apply (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ)
    (r c : Fin 5) :
    atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus r c =
      atmosMatrixDissAction γ φ n qMinus xMinus qPlus xPlus (Pi.single c 1) r := by rfl

/-- Repaired normal entropy-stable surface numerical flux
`𝒟*_n = 𝒟_n - (1 / 2) H_n (β(q⁺, x⁺) - β(q⁻, x⁻))`. -/
def atmosMatrixDissFlux (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ) (qMinus : Fin 5 → ℝ)
    (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) : Fin 5 → ℝ :=
  atmosNormalECFlux γ φ n qMinus xMinus qPlus xPlus -
    (2⁻¹ : ℝ) • (atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus *ᵥ
      (atmosEntropyVars γ φ qPlus xPlus - atmosEntropyVars γ φ qMinus xMinus))

theorem atmosMatrixDissFlux_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosMatrixDissFlux γ φ n qMinus xMinus qPlus xPlus =
      atmosNormalECFlux γ φ n qMinus xMinus qPlus xPlus -
        (2⁻¹ : ℝ) • (atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus *ᵥ
          (atmosEntropyVars γ φ qPlus xPlus - atmosEntropyVars γ φ qMinus xMinus)) := by rfl

end MatrixDissipationDefinitions

end

end Papers.arxiv_2110_15920
