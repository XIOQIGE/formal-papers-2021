module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saksham Bhushan, Sai Teja Suggala, Arzad A.
   Kherani, Sreejith T. V., "Dimensioning an Indoor SISO RIS-system: Approximations and Equivalence
   Models", arXiv:2105.07383 (v1), https://arxiv.org/abs/2105.07383. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for Indoor SISO/MIMO RIS Dimensioning (`arXiv:2105.07383v1`)

Shared structures, MIMO/SISO capacity via `Matrix.det` and `Real.logb 2`, path-loss profiles,
piecewise linear approximations, and level-set primitives for `Papers.arxiv_2105_07383`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2105_07383

/-- Baseband channel matrices for a RIS-assisted link (`Nt` Tx, `Nr` Rx, `N` RIS elements). -/
@[ext]
structure RisMimoChannel (Nt Nr N : ℕ) where
  /-- Transmitter-to-RIS channel matrix (`N × Nt`). -/
  H : Matrix (Fin N) (Fin Nt) ℂ
  /-- RIS-to-receiver channel matrix (`Nr × N`). -/
  G : Matrix (Fin Nr) (Fin N) ℂ
  /-- Direct transmitter-to-receiver channel matrix (`Nr × Nt`). -/
  D : Matrix (Fin Nr) (Fin Nt) ℂ

@[simp, grind =]
theorem RisMimoChannel.eta {Nt Nr N : ℕ} (sys : RisMimoChannel Nt Nr N) :
    (⟨sys.H, sys.G, sys.D⟩ : RisMimoChannel Nt Nr N) = sys := rfl

/-- Effective end-to-end MIMO channel matrix `G * diagonal φ * H + D`. -/
@[expose]
def effectiveChannel {Nt Nr N : ℕ} (sys : RisMimoChannel Nt Nr N)
    (φ : Fin N → ℂ) : Matrix (Fin Nr) (Fin Nt) ℂ :=
  sys.G * Matrix.diagonal φ * sys.H + sys.D

theorem effectiveChannel_def {Nt Nr N : ℕ} (sys : RisMimoChannel Nt Nr N) (φ : Fin N → ℂ) :
    effectiveChannel sys φ = sys.G * Matrix.diagonal φ * sys.H + sys.D := rfl

@[simp, grind =]
theorem effectiveChannel_apply {Nt Nr N : ℕ} (sys : RisMimoChannel Nt Nr N)
    (φ : Fin N → ℂ) (i : Fin Nr) (j : Fin Nt) :
    effectiveChannel sys φ i j =
      ∑ k : Fin N, sys.G i k * φ k * sys.H k j + sys.D i j := by
  rw [effectiveChannel_def, Matrix.add_apply, Matrix.mul_apply]
  refine congrArg (· + sys.D i j) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Matrix.mul_diagonal]

@[simp, grind =]
theorem effectiveChannel_zero {Nt Nr N : ℕ} (sys : RisMimoChannel Nt Nr N) :
    effectiveChannel sys 0 = sys.D := by
  ext i j; simp

/-- Achievable MIMO spectral efficiency (bits/s/Hz) via `Real.logb 2` and `Matrix.det`
applied to `1 + (snr : ℂ) • (C * Cᴴ)`. -/
noncomputable def mimoAchievableRate {Nt Nr N : ℕ} (sys : RisMimoChannel Nt Nr N)
    (snr : ℝ) (φ : Fin N → ℂ) : ℝ :=
  Real.logb 2 ((1 + (snr : ℂ) • (effectiveChannel sys φ * (effectiveChannel sys φ)ᴴ)).det.re)

theorem mimoAchievableRate_def {Nt Nr N : ℕ} (sys : RisMimoChannel Nt Nr N)
    (snr : ℝ) (φ : Fin N → ℂ) :
    mimoAchievableRate sys snr φ =
      Real.logb 2
        ((1 + (snr : ℂ) • (effectiveChannel sys φ * (effectiveChannel sys φ)ᴴ)).det.re) := by
  rw [mimoAchievableRate]

@[simp, grind =]
theorem mimoAchievableRate_zero_snr {Nt Nr N : ℕ} (sys : RisMimoChannel Nt Nr N)
    (φ : Fin N → ℂ) : mimoAchievableRate sys 0 φ = 0 := by
  simp [mimoAchievableRate_def]

/-- Dual achievable MIMO spectral efficiency (bits/s/Hz) via `Real.logb 2` and `Matrix.det`
applied to `1 + (snr : ℂ) • (Cᴴ * C)`. -/
noncomputable def mimoAchievableRateConj {Nt Nr N : ℕ} (sys : RisMimoChannel Nt Nr N)
    (snr : ℝ) (φ : Fin N → ℂ) : ℝ :=
  Real.logb 2 ((1 + (snr : ℂ) • ((effectiveChannel sys φ)ᴴ * effectiveChannel sys φ)).det.re)

theorem mimoAchievableRateConj_def {Nt Nr N : ℕ} (sys : RisMimoChannel Nt Nr N)
    (snr : ℝ) (φ : Fin N → ℂ) :
    mimoAchievableRateConj sys snr φ =
      Real.logb 2
        ((1 + (snr : ℂ) • ((effectiveChannel sys φ)ᴴ * effectiveChannel sys φ)).det.re) := by
  rw [mimoAchievableRateConj]

@[simp, grind =]
theorem mimoAchievableRateConj_zero_snr {Nt Nr N : ℕ} (sys : RisMimoChannel Nt Nr N)
    (φ : Fin N → ℂ) : mimoAchievableRateConj sys 0 φ = 0 := by
  simp [mimoAchievableRateConj_def]

/-- Effective complex scalar channel gain `d + ∑ i, g i * φ i * h i` for a SISO RIS link. -/
@[expose]
def sisoEffectiveScalar {N : ℕ} (g h : Fin N → ℂ) (d : ℂ) (φ : Fin N → ℂ) : ℂ :=
  d + ∑ i : Fin N, g i * φ i * h i

theorem sisoEffectiveScalar_def {N : ℕ} (g h : Fin N → ℂ) (d : ℂ) (φ : Fin N → ℂ) :
    sisoEffectiveScalar g h d φ = d + ∑ i : Fin N, g i * φ i * h i := rfl

@[simp, grind =]
theorem sisoEffectiveScalar_zero_phase {N : ℕ} (g h : Fin N → ℂ) (d : ℂ) :
    sisoEffectiveScalar g h d 0 = d := by
  simp [sisoEffectiveScalar_def]

/-- Achievable spectral efficiency (bits/s/Hz) for a SISO RIS link. -/
noncomputable def sisoAchievableRate {N : ℕ} (g h : Fin N → ℂ) (d : ℂ)
    (snr : ℝ) (φ : Fin N → ℂ) : ℝ :=
  Real.logb 2 (1 + snr * ‖sisoEffectiveScalar g h d φ‖ ^ 2)

theorem sisoAchievableRate_def {N : ℕ} (g h : Fin N → ℂ) (d : ℂ) (snr : ℝ) (φ : Fin N → ℂ) :
    sisoAchievableRate g h d snr φ =
      Real.logb 2 (1 + snr * ‖sisoEffectiveScalar g h d φ‖ ^ 2) := by
  rw [sisoAchievableRate]

@[simp, grind =]
theorem sisoAchievableRate_zero_snr {N : ℕ} (g h : Fin N → ℂ) (d : ℂ) (φ : Fin N → ℂ) :
    sisoAchievableRate g h d 0 φ = 0 := by
  simp [sisoAchievableRate_def]

/-- Average additional received power `P_RIS(r, z; y) = S / ((y^2 + z^2) * ((r - y)^2 + z^2))`. -/
@[expose]
noncomputable def risAdditionalPower (S r z y : ℝ) : ℝ :=
  S / ((y ^ 2 + z ^ 2) * ((r - y) ^ 2 + z ^ 2))

theorem risAdditionalPower_def (S r z y : ℝ) :
    risAdditionalPower S r z y = S / ((y ^ 2 + z ^ 2) * ((r - y) ^ 2 + z ^ 2)) := rfl

@[simp, grind =]
theorem risAdditionalPower_zero_left (r z y : ℝ) : risAdditionalPower 0 r z y = 0 := by
  simp [risAdditionalPower_def]

/-- Total received power `P(r, z; y) = P_LOS + P_RIS(r, z; y)`. -/
@[expose]
noncomputable def totalReceivedPower (Plos S r z y : ℝ) : ℝ :=
  Plos + risAdditionalPower S r z y

theorem totalReceivedPower_def (Plos S r z y : ℝ) :
    totalReceivedPower Plos S r z y = Plos + risAdditionalPower S r z y := rfl

@[simp, grind =]
theorem totalReceivedPower_eq (Plos S r z y : ℝ) :
    totalReceivedPower Plos S r z y = Plos + risAdditionalPower S r z y := rfl

/-- Normalized single-RIS additional power `P_RIS(1, q; p)`. -/
@[expose]
noncomputable def normalizedExactPower (S q p : ℝ) : ℝ := risAdditionalPower S 1 q p

theorem normalizedExactPower_def (S q p : ℝ) :
    normalizedExactPower S q p = risAdditionalPower S 1 q p := rfl

@[simp, grind =]
theorem normalizedExactPower_eq (S q p : ℝ) :
    normalizedExactPower S q p = S / ((p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2)) := rfl

/-- Left local maximum horizontal coordinate `(1 - sqrt (1 - 4 * q ^ 2)) / 2`. -/
@[expose]
noncomputable def leftPeakPos (q : ℝ) : ℝ := (1 - Real.sqrt (1 - 4 * q ^ 2)) / 2

theorem leftPeakPos_def (q : ℝ) : leftPeakPos q = (1 - Real.sqrt (1 - 4 * q ^ 2)) / 2 := rfl

/-- Right local maximum horizontal coordinate `(1 + sqrt (1 - 4 * q ^ 2)) / 2`. -/
@[expose]
noncomputable def rightPeakPos (q : ℝ) : ℝ := (1 + Real.sqrt (1 - 4 * q ^ 2)) / 2

theorem rightPeakPos_def (q : ℝ) : rightPeakPos q = (1 + Real.sqrt (1 - 4 * q ^ 2)) / 2 := rfl

/-- Left-half two-branch piecewise linear approximation of `normalizedExactPower S q p`. -/
@[expose]
noncomputable def piecewiseLeftHalf (S q p : ℝ) : ℝ :=
  if p ≤ leftPeakPos q then
    2 * S * p / ((1 + q ^ 2) * (1 - Real.sqrt (1 - 4 * q ^ 2))) + S / (q ^ 2 * (q ^ 2 + 1))
  else
    2 * S * (16 * q ^ 4 - 8 * q ^ 2 + 1) * (1 / 2 - p) /
      (q ^ 2 * Real.sqrt (1 - 4 * q ^ 2) * (4 * q ^ 2 + 1) ^ 2) + 16 * S / (4 * q ^ 2 + 1) ^ 2

theorem piecewiseLeftHalf_def (S q p : ℝ) :
    piecewiseLeftHalf S q p =
      if p ≤ leftPeakPos q then
        2 * S * p / ((1 + q ^ 2) * (1 - Real.sqrt (1 - 4 * q ^ 2))) + S / (q ^ 2 * (q ^ 2 + 1))
      else
        2 * S * (16 * q ^ 4 - 8 * q ^ 2 + 1) * (1 / 2 - p) /
          (q ^ 2 * Real.sqrt (1 - 4 * q ^ 2) * (4 * q ^ 2 + 1) ^ 2) +
          16 * S / (4 * q ^ 2 + 1) ^ 2 := rfl

/-- Symmetric piecewise linear approximation of `normalizedExactPower S q p`. -/
@[expose]
noncomputable def piecewiseApproxPower (S q p : ℝ) : ℝ :=
  if p ≤ 1 / 2 then piecewiseLeftHalf S q p else piecewiseLeftHalf S q (1 - p)

theorem piecewiseApproxPower_def (S q p : ℝ) :
    piecewiseApproxPower S q p =
      if p ≤ 1 / 2 then piecewiseLeftHalf S q p else piecewiseLeftHalf S q (1 - p) := rfl

/-- Peak normalized single-RIS power `P_max(S, q) = S / q ^ 2`. -/
@[expose]
noncomputable def pMax (S q : ℝ) : ℝ := S / q ^ 2

theorem pMax_def (S q : ℝ) : pMax S q = S / q ^ 2 := rfl

/-- Midpoint local-minimum normalized single-RIS power `16 * S / (4 * q ^ 2 + 1) ^ 2`. -/
@[expose]
noncomputable def pMin (S q : ℝ) : ℝ := 16 * S / (4 * q ^ 2 + 1) ^ 2

theorem pMin_def (S q : ℝ) : pMin S q = 16 * S / (4 * q ^ 2 + 1) ^ 2 := rfl

/-- Endpoint normalized single-RIS power `S / (q ^ 2 * (q ^ 2 + 1))`. -/
@[expose]
noncomputable def pEdge (S q : ℝ) : ℝ := S / (q ^ 2 * (q ^ 2 + 1))

theorem pEdge_def (S q : ℝ) : pEdge S q = S / (q ^ 2 * (q ^ 2 + 1)) := rfl

/-- Power threshold level `pMin S q + x * (pMax S q - pMin S q)`. -/
@[expose]
noncomputable def thresholdLevel (S q x : ℝ) : ℝ := pMin S q + x * (pMax S q - pMin S q)

theorem thresholdLevel_def (S q x : ℝ) :
    thresholdLevel S q x = pMin S q + x * (pMax S q - pMin S q) := rfl

/-- Normalized threshold ratio `(L - pMin S q) / (pMax S q - pMin S q)`. -/
@[expose]
noncomputable def normalizedThreshold (S q L : ℝ) : ℝ := (L - pMin S q) / (pMax S q - pMin S q)

theorem normalizedThreshold_def (S q L : ℝ) :
    normalizedThreshold S q L = (L - pMin S q) / (pMax S q - pMin S q) := rfl

/-- Critical boundary-clamping threshold ratio `normalizedThreshold 1 q (pEdge 1 q)`. -/
@[expose]
noncomputable def criticalThreshold (q : ℝ) : ℝ := normalizedThreshold 1 q (pEdge 1 q)

theorem criticalThreshold_def (q : ℝ) :
    criticalThreshold q = normalizedThreshold 1 q (pEdge 1 q) := rfl

end Papers.arxiv_2105_07383
