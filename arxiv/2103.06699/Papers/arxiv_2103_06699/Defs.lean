module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Boscaggin, Walter Dambrosio, Duccio
   Papini, "Unbounded solutions to a system of coupled asymmetric oscillators at resonance",
   arXiv:2103.06699 (v1), https://arxiv.org/abs/2103.06699, DOI:
   https://doi.org/10.1007/s10884-022-10200-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Coupled Asymmetric Oscillators at Resonance

This module defines in Lean under standard Lean axioms the shared mathematical objects of Sections
2 and 4 of A. Boscaggin, W. Dambrosio, and D. Papini, *Unbounded solutions to a system of coupled
asymmetric oscillators at resonance* (`arXiv:2103.06699v1`).

## Main declarations

- `Papers.«arxiv-2103.06699».IsResonantPair`, `resonantPartner`: the Fučík-curve resonance
  condition `1 / √a + 1 / √b = 2 / n` (`\label{eq-reso}`, `\label{eq-relaibi}`) and unique
  resonant partner `b = (2 / n - 1 / √a)⁻²`.
- `Papers.«arxiv-2103.06699».asymmetricCosine`, `asymmetricSine`, `asymmetricCosinePrim`: the
  `(2π / n)`-periodic asymmetric cosine `C_i` (`\label{eq-defCi}`), its derivative `S_i`, and its
  primitive `K_i` vanishing at `0`.
- `Papers.«arxiv-2103.06699».asymmetricCosineFourierCoeff`, `fourierMode`: Fourier cosine
  coefficients `c_{h,i}` (`\label{eq-serieCi}`, `\label{eq-coeffCi}`) and complex `n`-th Fourier
  mode `\widehat{p}_{i,n}` (`\label{eq-fourier}`).
- `Papers.«arxiv-2103.06699».asymmetricAlpha`, `asymmetricLambda`, `asymmetricSigma`,
  `resolubilitySet`: coupling constants `\alpha_i` (`\label{eq-defalphai}`), coupling profiles
  `\Lambda_i` (`\label{eq-deflambda}`) and `\Sigma_i` (`\label{eq-defsigma}`), and the resolubility
  set `\mathcal{R}` (`\label{eq-defR}`).
- `Papers.«arxiv-2103.06699».asymmetricGamma`, `scalarResonanceFun`, `resonanceFun`: action-angle
  scaling `\gamma_i = \sqrt{2n / a_i}`, scalar Dancer resonance function `\Phi_i`
  (`\label{proof6}`), and planar torus resonance function `L = (L_1, L_2)` (`\label{eq-defL}`).
- `Papers.«arxiv-2103.06699».actionAngleToPhase`, `IsCoupledAsymmetricOscillatorSol`: modified
  action-angle coordinates (`\label{eq-polarmod}`) and classical solutions of the coupled
  asymmetric oscillator system (`\label{eq-intro}`, `\label{oscacc}`).

## Source correspondence

- Equations (1.1)–(1.2), (4.1)–(4.2) (`\label{eq-intro}`, `\label{eq-reso}`, `\label{oscacc}`,
  `\label{eq-relaibi}`): `IsCoupledAsymmetricOscillatorSol`, `IsResonantPair`.
- Equations (2.5)–(2.14) (`\label{eq-defCi}`–`\label{eq-defR}`): `asymmetricCosine`,
  `asymmetricSine`, `asymmetricCosinePrim`, `asymmetricCosineFourierCoeff`, `asymmetricAlpha`,
  `asymmetricLambda`, `asymmetricSigma`, `resolubilitySet`.
- Equations (2.15), (2.22), (2.25), (4.7) (`\label{eq-polarmod}`, `\label{proof6}`,
  `\label{eq-defL}`, `\label{eq-fourier}`): `asymmetricGamma`, `actionAngleToPhase`,
  `scalarResonanceFun`, `resonanceFun`, `fourierMode`.

## Formalization notes

None in definitions; see `AsymmetricFourier` and `README.md` (`## Formalization Notes`) for the
`b_i = h^2 n^2` branch of Equation (2.7) (`\label{eq-coeffCi}`).
-/

public section

namespace Papers.arxiv_2103_06699

/-! ### 1. Fučík resonance condition and asymmetric cosine family -/

/-- Fučík resonance relation `1 / √a + 1 / √b = 2 / n` for a positive integer `n` and positive
stiffnesses `a, b > 0`. -/
def IsResonantPair (n : ℕ) (a b : ℝ) : Prop :=
  0 < n ∧ 0 < a ∧ 0 < b ∧ 1 / Real.sqrt a + 1 / Real.sqrt b = 2 / (n : ℝ)

/-- Definitional expansion of `IsResonantPair`. -/
theorem isResonantPair_def (n : ℕ) (a b : ℝ) :
    IsResonantPair n a b =
      (0 < n ∧ 0 < a ∧ 0 < b ∧ 1 / Real.sqrt a + 1 / Real.sqrt b = 2 / (n : ℝ)) :=
  by rfl

@[simp, grind =]
theorem isResonantPair_iff {n : ℕ} {a b : ℝ} :
    IsResonantPair n a b ↔
      0 < n ∧ 0 < a ∧ 0 < b ∧ 1 / Real.sqrt a + 1 / Real.sqrt b = 2 / (n : ℝ) :=
  by rfl

/-- The unique resonant partner stiffness `b = (2 / n - 1 / √a)⁻²` associated with `a > n² / 4`. -/
noncomputable def resonantPartner (n : ℕ) (a : ℝ) : ℝ :=
  (2 / (n : ℝ) - 1 / Real.sqrt a)⁻¹ ^ 2

/-- Definitional expansion of `resonantPartner`. -/
theorem resonantPartner_def (n : ℕ) (a : ℝ) :
    resonantPartner n a = (2 / (n : ℝ) - 1 / Real.sqrt a)⁻¹ ^ 2 :=
  by rfl

/-- Fundamental period `τ = 2π / n` of the asymmetric cosine at resonance mode `n`. -/
noncomputable def asymmetricPeriod (n : ℕ) : ℝ :=
  2 * Real.pi / (n : ℝ)

/-- Definitional expansion of `asymmetricPeriod`. -/
theorem asymmetricPeriod_def (n : ℕ) :
    asymmetricPeriod n = 2 * Real.pi / (n : ℝ) :=
  by rfl

/-- Principal-period expression of the asymmetric cosine on `[-π / n, π / n]`. -/
noncomputable def asymmetricCosineBase (a b t : ℝ) : ℝ :=
  if |t| ≤ Real.pi / (2 * Real.sqrt a) then
    Real.cos (Real.sqrt a * t)
  else
    -Real.sqrt (a / b) * Real.sin (Real.sqrt b * (|t| - Real.pi / (2 * Real.sqrt a)))

/-- Definitional expansion of `asymmetricCosineBase`. -/
theorem asymmetricCosineBase_def (a b t : ℝ) :
    asymmetricCosineBase a b t =
      if |t| ≤ Real.pi / (2 * Real.sqrt a) then
        Real.cos (Real.sqrt a * t)
      else
        -Real.sqrt (a / b) * Real.sin (Real.sqrt b * (|t| - Real.pi / (2 * Real.sqrt a))) :=
  by rfl

/-- Canonical representative of `t : ℝ` modulo `τ = 2π / n` in `[-τ / 2, τ / 2)`. -/
noncomputable def asymmetricModRep (n : ℕ) (t : ℝ) : ℝ :=
  let τ := asymmetricPeriod n
  t + τ / 2 - (⌊(t + τ / 2) / τ⌋ : ℝ) * τ - τ / 2

/-- Definitional expansion of `asymmetricModRep`. -/
theorem asymmetricModRep_def (n : ℕ) (t : ℝ) :
    asymmetricModRep n t =
      t + asymmetricPeriod n / 2 -
        (⌊(t + asymmetricPeriod n / 2) / asymmetricPeriod n⌋ : ℝ) * asymmetricPeriod n -
        asymmetricPeriod n / 2 :=
  by rfl

/-- The `(2π / n)`-periodic asymmetric cosine `C_i : ℝ → ℝ` solving `x'' + a x⁺ - b x⁻ = 0` with
`x(0) = 1`, `x'(0) = 0`. -/
noncomputable def asymmetricCosine (n : ℕ) (a b : ℝ) (t : ℝ) : ℝ :=
  asymmetricCosineBase a b (asymmetricModRep n t)

/-- Definitional expansion of `asymmetricCosine`. -/
theorem asymmetricCosine_def (n : ℕ) (a b t : ℝ) :
    asymmetricCosine n a b t = asymmetricCosineBase a b (asymmetricModRep n t) :=
  by rfl

/-- The asymmetric sine `S_i : ℝ → ℝ`, defined as the derivative of `asymmetricCosine n a b`. -/
noncomputable def asymmetricSine (n : ℕ) (a b : ℝ) (t : ℝ) : ℝ :=
  deriv (asymmetricCosine n a b) t

/-- Definitional expansion of `asymmetricSine`. -/
theorem asymmetricSine_def (n : ℕ) (a b t : ℝ) :
    asymmetricSine n a b t = deriv (asymmetricCosine n a b) t :=
  by rfl

/-- The primitive `K_i(t) = ∫ s in 0..t, C_i(s)` of `asymmetricCosine n a b` vanishing at `0`. -/
noncomputable def asymmetricCosinePrim (n : ℕ) (a b : ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, asymmetricCosine n a b s

/-- Definitional expansion of `asymmetricCosinePrim`. -/
theorem asymmetricCosinePrim_def (n : ℕ) (a b t : ℝ) :
    asymmetricCosinePrim n a b t = ∫ s in (0 : ℝ)..t, asymmetricCosine n a b s :=
  by rfl

@[simp]
theorem asymmetricCosinePrim_zero (n : ℕ) (a b : ℝ) :
    asymmetricCosinePrim n a b 0 = 0 := by
  simp [asymmetricCosinePrim]

/-- Fourier cosine coefficient `c_{h,i}` of `asymmetricCosine n a b` in the expansion
`C_i(t) = ∑_{h ≥ 0} c_{h,i} cos(h n t)`. -/
noncomputable def asymmetricCosineFourierCoeff (n : ℕ) (a b : ℝ) (h : ℕ) : ℝ :=
  if h = 0 then
    (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), asymmetricCosine n a b t
  else
    (1 / Real.pi) *
      ∫ t in (0 : ℝ)..(2 * Real.pi), asymmetricCosine n a b t * Real.cos ((h : ℝ) * (n : ℝ) * t)

/-- Definitional expansion of `asymmetricCosineFourierCoeff`. -/
theorem asymmetricCosineFourierCoeff_def (n : ℕ) (a b : ℝ) (h : ℕ) :
    asymmetricCosineFourierCoeff n a b h =
      if h = 0 then
        (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), asymmetricCosine n a b t
      else
        (1 / Real.pi) *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            asymmetricCosine n a b t * Real.cos ((h : ℝ) * (n : ℝ) * t) :=
  by rfl

/-! ### 2. Coupling profile functions `\alpha_i`, `\Lambda_i`, `\Sigma_i`, and `\mathcal{R}` -/

/-- Mean-value parameter `\alpha_i = 1 / √a - √a / b`. -/
noncomputable def asymmetricAlpha (a b : ℝ) : ℝ :=
  1 / Real.sqrt a - Real.sqrt a / b

/-- Definitional expansion of `asymmetricAlpha`. -/
theorem asymmetricAlpha_def (a b : ℝ) :
    asymmetricAlpha a b = 1 / Real.sqrt a - Real.sqrt a / b :=
  by rfl

/-- Coupling profile `\Lambda_i(t) = K_i(t / n + π / (2 √a_{i+1})) - K_i(t / n - π / (2 √a_{i+1}))`.
-/
noncomputable def asymmetricLambda (n : ℕ) (a b a_next : ℝ) (t : ℝ) : ℝ :=
  asymmetricCosinePrim n a b (t / (n : ℝ) + Real.pi / (2 * Real.sqrt a_next)) -
    asymmetricCosinePrim n a b (t / (n : ℝ) - Real.pi / (2 * Real.sqrt a_next))

/-- Definitional expansion of `asymmetricLambda`. -/
theorem asymmetricLambda_def (n : ℕ) (a b a_next t : ℝ) :
    asymmetricLambda n a b a_next t =
      asymmetricCosinePrim n a b (t / (n : ℝ) + Real.pi / (2 * Real.sqrt a_next)) -
        asymmetricCosinePrim n a b (t / (n : ℝ) - Real.pi / (2 * Real.sqrt a_next)) :=
  by rfl

/-- Scaled derivative `\Sigma_i(t) = n \Lambda_i'(t)`. -/
noncomputable def asymmetricSigma (n : ℕ) (a b a_next : ℝ) (t : ℝ) : ℝ :=
  (n : ℝ) * deriv (asymmetricLambda n a b a_next) t

/-- Definitional expansion of `asymmetricSigma`. -/
theorem asymmetricSigma_def (n : ℕ) (a b a_next t : ℝ) :
    asymmetricSigma n a b a_next t = (n : ℝ) * deriv (asymmetricLambda n a b a_next) t :=
  by rfl

/-- Resolubility set `\mathcal{R} ⊆ (n² / 4, +∞) × (n² / 4, +∞)` on which `\Lambda_1(t) = \alpha_1`
admits simple zeros (`\Lambda_1(π) < \alpha_1 < \Lambda_1(0)`). -/
def resolubilitySet (n : ℕ) : Set (ℝ × ℝ) :=
  {q | (n : ℝ) ^ 2 / 4 < q.1 ∧ (n : ℝ) ^ 2 / 4 < q.2 ∧
    asymmetricLambda n q.1 (resonantPartner n q.1) q.2 Real.pi <
      asymmetricAlpha q.1 (resonantPartner n q.1) ∧
    asymmetricAlpha q.1 (resonantPartner n q.1) <
      asymmetricLambda n q.1 (resonantPartner n q.1) q.2 0}

/-- Definitional expansion of `resolubilitySet`. -/
theorem resolubilitySet_def (n : ℕ) :
    resolubilitySet n =
      {q | (n : ℝ) ^ 2 / 4 < q.1 ∧ (n : ℝ) ^ 2 / 4 < q.2 ∧
        asymmetricLambda n q.1 (resonantPartner n q.1) q.2 Real.pi <
          asymmetricAlpha q.1 (resonantPartner n q.1) ∧
        asymmetricAlpha q.1 (resonantPartner n q.1) <
          asymmetricLambda n q.1 (resonantPartner n q.1) q.2 0} :=
  by rfl

@[simp, grind =]
theorem mem_resolubilitySet_iff {n : ℕ} {q : ℝ × ℝ} :
    q ∈ resolubilitySet n ↔
      (n : ℝ) ^ 2 / 4 < q.1 ∧ (n : ℝ) ^ 2 / 4 < q.2 ∧
        asymmetricLambda n q.1 (resonantPartner n q.1) q.2 Real.pi <
          asymmetricAlpha q.1 (resonantPartner n q.1) ∧
        asymmetricAlpha q.1 (resonantPartner n q.1) <
          asymmetricLambda n q.1 (resonantPartner n q.1) q.2 0 :=
  by rfl

/-! ### 3. Action-angle coordinates, resonance functions, and coupled oscillator ODE -/

/-- Action-angle normalization factor `\gamma_i = √(2 n / a_i)`. -/
noncomputable def asymmetricGamma (n : ℕ) (a : ℝ) : ℝ :=
  Real.sqrt (2 * (n : ℝ) / a)

/-- Definitional expansion of `asymmetricGamma`. -/
theorem asymmetricGamma_def (n : ℕ) (a : ℝ) :
    asymmetricGamma n a = Real.sqrt (2 * (n : ℝ) / a) :=
  by rfl

/-- Scalar Dancer resonance function `\Phi_i(θ) = -(γ_i / 2) ∫_0^{2π} C_i(θ / n + t) p_i(t) dt`. -/
noncomputable def scalarResonanceFun (n : ℕ) (a b : ℝ) (p : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -(asymmetricGamma n a / 2) *
    ∫ t in (0 : ℝ)..(2 * Real.pi), asymmetricCosine n a b (θ / (n : ℝ) + t) * p t

/-- Definitional expansion of `scalarResonanceFun`. -/
theorem scalarResonanceFun_def (n : ℕ) (a b : ℝ) (p : ℝ → ℝ) (θ : ℝ) :
    scalarResonanceFun n a b p θ =
      -(asymmetricGamma n a / 2) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), asymmetricCosine n a b (θ / (n : ℝ) + t) * p t :=
  by rfl

/-- Planar resonance function `L = (L_1, L_2) : ℝ² → ℝ²` for the coupled oscillator system with
asymptotic coupling limits `φ_inf i = φ_i(+∞)`. -/
noncomputable def resonanceFun
    (n : ℕ) (a b φ_inf : Fin 2 → ℝ) (p : Fin 2 → ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    scalarResonanceFun n (a i) (b i) (p i) (θ i) +
      asymmetricGamma n (a i) * (n : ℝ) * φ_inf i *
        (asymmetricLambda n (a i) (b i) (a (i + 1)) (θ i - θ (i + 1)) -
          asymmetricAlpha (a i) (b i))

/-- Definitional expansion of `resonanceFun`. -/
theorem resonanceFun_def
    (n : ℕ) (a b φ_inf : Fin 2 → ℝ) (p : Fin 2 → ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    resonanceFun n a b φ_inf p θ =
      WithLp.toLp 2 fun i ↦
        scalarResonanceFun n (a i) (b i) (p i) (θ i) +
          asymmetricGamma n (a i) * (n : ℝ) * φ_inf i *
            (asymmetricLambda n (a i) (b i) (a (i + 1)) (θ i - θ (i + 1)) -
              asymmetricAlpha (a i) (b i)) :=
  by rfl

@[simp, grind =]
theorem resonanceFun_apply
    (n : ℕ) (a b φ_inf : Fin 2 → ℝ) (p : Fin 2 → ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    resonanceFun n a b φ_inf p θ i =
      scalarResonanceFun n (a i) (b i) (p i) (θ i) +
        asymmetricGamma n (a i) * (n : ℝ) * φ_inf i *
          (asymmetricLambda n (a i) (b i) (a (i + 1)) (θ i - θ (i + 1)) -
            asymmetricAlpha (a i) (b i)) :=
  by rfl

/-- Complex `n`-th Fourier mode `\widehat{p}_{i,n} = ∫_0^{2π} p(t) exp(i n t) dt`. -/
noncomputable def fourierMode (n : ℕ) (p : ℝ → ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), (p t : ℂ) * Complex.exp (Complex.I * (n : ℝ) * (t : ℂ))

/-- Definitional expansion of `fourierMode`. -/
theorem fourierMode_def (n : ℕ) (p : ℝ → ℝ) :
    fourierMode n p =
      ∫ t in (0 : ℝ)..(2 * Real.pi), (p t : ℂ) * Complex.exp (Complex.I * (n : ℝ) * (t : ℂ)) :=
  by rfl

/-- Modified action-angle coordinate map `(θ, r) ↦ (x, y)` on `ℝ² × ℝ²`, with
`x_i = γ_i r_i C_i(θ_i / n)` and `y_i = γ_i r_i S_i(θ_i / n)`. -/
noncomputable def actionAngleToPhase
    (n : ℕ) (a b : Fin 2 → ℝ) (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (WithLp.toLp 2 fun i ↦
      asymmetricGamma n (a i) * p.2 i * asymmetricCosine n (a i) (b i) (p.1 i / (n : ℝ)),
   WithLp.toLp 2 fun i ↦
      asymmetricGamma n (a i) * p.2 i * asymmetricSine n (a i) (b i) (p.1 i / (n : ℝ)))

/-- Definitional expansion of `actionAngleToPhase`. -/
theorem actionAngleToPhase_def
    (n : ℕ) (a b : Fin 2 → ℝ) (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    actionAngleToPhase n a b p =
      (WithLp.toLp 2 fun i ↦
          asymmetricGamma n (a i) * p.2 i * asymmetricCosine n (a i) (b i) (p.1 i / (n : ℝ)),
       WithLp.toLp 2 fun i ↦
          asymmetricGamma n (a i) * p.2 i * asymmetricSine n (a i) (b i) (p.1 i / (n : ℝ))) :=
  by rfl

@[simp, grind =]
theorem actionAngleToPhase_fst_apply
    (n : ℕ) (a b : Fin 2 → ℝ) (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) :
    (actionAngleToPhase n a b p).1 i =
      asymmetricGamma n (a i) * p.2 i * asymmetricCosine n (a i) (b i) (p.1 i / (n : ℝ)) :=
  by rfl

@[simp, grind =]
theorem actionAngleToPhase_snd_apply
    (n : ℕ) (a b : Fin 2 → ℝ) (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) :
    (actionAngleToPhase n a b p).2 i =
      asymmetricGamma n (a i) * p.2 i * asymmetricSine n (a i) (b i) (p.1 i / (n : ℝ)) :=
  by rfl

/-- Classical global solution `x : ℝ → EuclideanSpace ℝ (Fin 2)` of the coupled asymmetric
oscillator system `x_i'' + a_i x_i⁺ - b_i x_i⁻ + φ_i(x_{i+1}) = p_i(t)` (`i ∈ Fin 2`, with cyclic
partner `i + 1`). -/
def IsCoupledAsymmetricOscillatorSol
    (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Differentiable ℝ x ∧
    ∀ t : ℝ, HasDerivAt (deriv x)
      (WithLp.toLp 2 fun i ↦
        -a i * max (x t i) 0 + b i * max (-x t i) 0 - φ i (x t (i + 1)) + p i t) t

/-- Definitional expansion of `IsCoupledAsymmetricOscillatorSol`. -/
theorem isCoupledAsymmetricOscillatorSol_def
    (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsCoupledAsymmetricOscillatorSol a b φ p x =
      (Differentiable ℝ x ∧
        ∀ t : ℝ, HasDerivAt (deriv x)
          (WithLp.toLp 2 fun i ↦
            -a i * max (x t i) 0 + b i * max (-x t i) 0 - φ i (x t (i + 1)) + p i t) t) :=
  by rfl

@[simp, grind =]
theorem isCoupledAsymmetricOscillatorSol_iff
    {a b : Fin 2 → ℝ} {φ p : Fin 2 → ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsCoupledAsymmetricOscillatorSol a b φ p x ↔
      Differentiable ℝ x ∧
        ∀ t : ℝ, HasDerivAt (deriv x)
          (WithLp.toLp 2 fun i ↦
            -a i * max (x t i) 0 + b i * max (-x t i) 0 - φ i (x t (i + 1)) + p i t) t :=
  by rfl

end Papers.arxiv_2103_06699

end
