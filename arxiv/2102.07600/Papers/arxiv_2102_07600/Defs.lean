module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Rodriguez, "Longitudinal shock waves
   in a class of semi-infinite stretch-limited elastic strings", arXiv:2102.07600,
   https://arxiv.org/abs/2102.07600. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.RCLike

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Parameters, Constitutive Identities, and Space-Time Domains

Standing parameters (`η, N₁, τ, ζ`), stored energy density, Rankine–Hugoniot tension jump
identities, generalized Lax entropy speed bounds, and space-time regions with boundary-aware
partial derivatives for longitudinal shock waves in semi-infinite stretch-limited elastic strings.

## Main declarations

- `Papers.«arxiv-2102.07600».StringParams`: normalized standing parameters (`η, N₁, τ, ζ`),
  `StringParams.blowupTime`, `StringParams.finalTime`, and concrete parameter witnesses
  `StringParams.exampleZeroZeta` and `StringParams.examplePosZeta`.
- `Papers.«arxiv-2102.07600».storedEnergyDensity`,
  `Papers.«arxiv-2102.07600».rankineHugoniotTension`,
  `Papers.«arxiv-2102.07600».rankineHugoniot_tension_eq`,
  `Papers.«arxiv-2102.07600».shock_speed_gt_wave_speed`,
  `Papers.«arxiv-2102.07600».rankineHugoniotTension_unit_gt_iff`: stored energy density,
  Rankine–Hugoniot tension jump formula, and generalized Lax entropy inequality.
- `Papers.«arxiv-2102.07600».inextensibleRegion`,
  `Papers.«arxiv-2102.07600».extensibleRegion`, `Papers.«arxiv-2102.07600».charDomain`,
  `Papers.«arxiv-2102.07600».partialS`, `Papers.«arxiv-2102.07600».partialT`,
  `Papers.«arxiv-2102.07600».uniqueDiffOn_extensibleRegion`,
  `Papers.«arxiv-2102.07600».uniqueDiffOn_charDomain`,
  `Papers.«arxiv-2102.07600».extensibleRegion_subset_charDomain`: space-time domains,
  boundary-aware partial derivatives, unique differentiability, and domain inclusion.

## Source correspondence

- Standing parameters and final time: `LongMotionSLStrings2.tex`,
  Section 2 (`\label{eq:hooke}`, `\label{eq:bdy_cdns}`) and Section 4.1 (`T(\zeta)`).
- Stored energy, Rankine–Hugoniot tension jump, and Lax entropy speed bound:
  Section 2 (`\label{eq:RH_conditions}`, `\label{eq:tension_jump}`,
  `\label{eq:shock_speed_bounds}`).
- Space-time domains: Section 2.2 (`\cl I_\sigma`, `\cl E_\sigma`) and
  Section 3.2 (`\cl D_{\sigma_0}`).

## Formalization notes

None.
-/

open Filter Set Topology

namespace Papers.arxiv_2102_07600

public section

/-! ### 1. Standing Parameters -/

/-- Normalized standing parameters (`γ = E = 1`, `N₁ = ν₁ > 1`) for the longitudinal motion of a
uniform semi-infinite stretch-limited elastic string with prescribed tension `ζ t + τ` at infinity
and linear constitutive law on `[η, N₁]`. -/
@[ext]
structure StringParams where
  /-- Lower threshold of the linear constitutive regime (`0 < η < τ`). -/
  η : ℝ
  /-- Inextensibility threshold tension (equal to maximal stretch `ν₁` in normalized units). -/
  N₁ : ℝ
  /-- Initial prescribed tension at infinity (`η < τ < N₁`). -/
  τ : ℝ
  /-- Growth rate of prescribed tension at infinity (`0 ≤ ζ`). -/
  ζ : ℝ
  /-- Positivity of the lower threshold `η`. -/
  hη_pos : 0 < η
  /-- Maximal stretch `N₁ = ν₁` strictly exceeds `1`. -/
  hN₁_gt_one : 1 < N₁
  /-- Initial tension at infinity strictly exceeds `η`. -/
  hη_lt_τ : η < τ
  /-- Initial tension at infinity is strictly below the inextensibility threshold `N₁`. -/
  hτ_lt_N₁ : τ < N₁
  /-- Nonnegativity of the tension growth rate `ζ`. -/
  hζ_nonneg : 0 ≤ ζ

namespace StringParams

/-- The finite blow-up time `(N₁ - τ) / ζ` when `ζ > 0`, at which the prescribed tension at
infinity reaches the inextensibility threshold `N₁`. -/
noncomputable def blowupTime (p : StringParams) : ℝ :=
  (p.N₁ - p.τ) / p.ζ

/-- Unfolding lemma for `StringParams.blowupTime`. -/
theorem blowupTime_def (p : StringParams) : p.blowupTime = (p.N₁ - p.τ) / p.ζ := (rfl)

/-- The maximal possible time of existence `T(ζ) ∈ WithTop ℝ`, equal to `⊤` if `ζ = 0` and
`(N₁ - τ) / ζ` if `ζ > 0`. -/
noncomputable def finalTime (p : StringParams) : WithTop ℝ :=
  if p.ζ = 0 then ⊤ else ↑p.blowupTime

/-- Unfolding lemma for `StringParams.finalTime`. -/
theorem finalTime_def (p : StringParams) :
    p.finalTime = if p.ζ = 0 then ⊤ else ↑p.blowupTime := (rfl)

@[simp]
theorem finalTime_of_ζ_eq_zero (p : StringParams) (hζ : p.ζ = 0) :
    p.finalTime = ⊤ := by
  simp [finalTime, hζ]

@[simp]
theorem finalTime_of_ζ_pos (p : StringParams) (hζ : 0 < p.ζ) :
    p.finalTime = ↑p.blowupTime := by
  simp [finalTime, hζ.ne']

/-- When `ζ > 0`, the blow-up time `(N₁ - τ) / ζ` is strictly positive. -/
theorem blowupTime_pos (p : StringParams) (hζ : 0 < p.ζ) : 0 < p.blowupTime :=
  div_pos (sub_pos.mpr p.hτ_lt_N₁) hζ

/-- The final time `T(ζ)` is always strictly positive in `WithTop ℝ`. -/
theorem finalTime_pos (p : StringParams) : (0 : WithTop ℝ) < p.finalTime := by
  by_cases hζ : p.ζ = 0
  · simp [hζ]
  · have hpos : 0 < p.ζ := lt_of_le_of_ne p.hζ_nonneg (Ne.symm hζ)
    rw [finalTime_of_ζ_pos p hpos]
    exact WithTop.coe_lt_coe.mpr (p.blowupTime_pos hpos)

/-- For `ζ > 0`, `(t : WithTop ℝ) < p.finalTime` holds if and only if `t < p.blowupTime`. -/
theorem lt_finalTime_iff_of_ζ_pos (p : StringParams) (hζ : 0 < p.ζ) (t : ℝ) :
    (t : WithTop ℝ) < p.finalTime ↔ t < p.blowupTime := by
  rw [finalTime_of_ζ_pos p hζ, WithTop.coe_lt_coe]

/-- When `ζ = 0`, every real time `t` satisfies `(t : WithTop ℝ) < p.finalTime`. -/
theorem lt_finalTime_of_ζ_eq_zero (p : StringParams) (hζ : p.ζ = 0) (t : ℝ) :
    (t : WithTop ℝ) < p.finalTime := by
  rw [finalTime_of_ζ_eq_zero p hζ]
  exact WithTop.coe_lt_top t

/-- For any `t ≥ 0` strictly before `p.finalTime`, the prescribed tension `ζ t + τ` lies strictly
between `η` and `N₁`. -/
theorem sub_ζ_mul_add_τ_pos (p : StringParams) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : (t : WithTop ℝ) < p.finalTime) :
    p.ζ * t + p.τ < p.N₁ ∧ p.η < p.ζ * t + p.τ := by
  have hlow : p.η < p.ζ * t + p.τ := by
    have : 0 ≤ p.ζ * t := mul_nonneg p.hζ_nonneg ht0
    linarith [p.hη_lt_τ]
  refine ⟨?_, hlow⟩
  by_cases hζ : p.ζ = 0
  · simp [hζ, p.hτ_lt_N₁]
  · have hpos : 0 < p.ζ := lt_of_le_of_ne p.hζ_nonneg (Ne.symm hζ)
    have hlt : t < (p.N₁ - p.τ) / p.ζ := (p.lt_finalTime_iff_of_ζ_pos hpos t).mp ht
    have hmul : p.ζ * t < p.N₁ - p.τ := by
      have := (lt_div_iff₀ hpos).mp hlt
      linarith
    linarith

/-- Concrete standing parameter witness with `ζ = 0` (`η = 1/2`, `τ = 1`, `N₁ = 2`, `ζ = 0`). -/
noncomputable def exampleZeroZeta : StringParams where
  η := 1 / 2
  N₁ := 2
  τ := 1
  ζ := 0
  hη_pos := by norm_num
  hN₁_gt_one := by norm_num
  hη_lt_τ := by norm_num
  hτ_lt_N₁ := by norm_num
  hζ_nonneg := le_rfl

@[simp]
theorem exampleZeroZeta_η : exampleZeroZeta.η = 1 / 2 := (rfl)

@[simp]
theorem exampleZeroZeta_N₁ : exampleZeroZeta.N₁ = 2 := (rfl)

@[simp]
theorem exampleZeroZeta_τ : exampleZeroZeta.τ = 1 := (rfl)

@[simp]
theorem exampleZeroZeta_ζ : exampleZeroZeta.ζ = 0 := (rfl)

/-- Concrete standing parameter witness with `ζ > 0` (`η = 1/2`, `τ = 1`, `N₁ = 2`, `ζ = 1`). -/
noncomputable def examplePosZeta : StringParams where
  η := 1 / 2
  N₁ := 2
  τ := 1
  ζ := 1
  hη_pos := by norm_num
  hN₁_gt_one := by norm_num
  hη_lt_τ := by norm_num
  hτ_lt_N₁ := by norm_num
  hζ_nonneg := by norm_num

@[simp]
theorem examplePosZeta_η : examplePosZeta.η = 1 / 2 := (rfl)

@[simp]
theorem examplePosZeta_N₁ : examplePosZeta.N₁ = 2 := (rfl)

@[simp]
theorem examplePosZeta_τ : examplePosZeta.τ = 1 := (rfl)

@[simp]
theorem examplePosZeta_ζ : examplePosZeta.ζ = 1 := (rfl)

end StringParams

/-! ### 2. Physical Constitutive Law, Stored Energy, Rankine–Hugoniot & Lax Entropy Bound -/

/-- Stored energy density `W(N, ν)` of a uniform stretch-limited elastic string with stiffness `E`
and inextensibility threshold `N₁` (so maximal stretch `ν₁ = N₁ / E`): `(E / 2) ν²` in the
extensible regime `N ≤ N₁` and `(E / 2) (N₁ / E)²` in the inextensible regime `N > N₁`. -/
noncomputable def storedEnergyDensity (E N₁ : ℝ) (N ν : ℝ) : ℝ :=
  if N ≤ N₁ then (E / 2) * ν ^ 2 else (E / 2) * (N₁ / E) ^ 2

/-- Unfolding lemma for `storedEnergyDensity`. -/
theorem storedEnergyDensity_def (E N₁ N ν : ℝ) :
    storedEnergyDensity E N₁ N ν =
      if N ≤ N₁ then (E / 2) * ν ^ 2 else (E / 2) * (N₁ / E) ^ 2 := (rfl)

@[simp]
theorem storedEnergyDensity_of_le (E N₁ N ν : ℝ) (hN : N ≤ N₁) :
    storedEnergyDensity E N₁ N ν = (E / 2) * ν ^ 2 := by
  simp [storedEnergyDensity, hN]

@[simp]
theorem storedEnergyDensity_of_gt (E N₁ N ν : ℝ) (hN : N₁ < N) :
    storedEnergyDensity E N₁ N ν = (E / 2) * (N₁ / E) ^ 2 := by
  simp [storedEnergyDensity, not_le.mpr hN]

/-- The inextensible-side tension `N(σ⁻, t)` determined by the Rankine–Hugoniot jump condition
from the extensible-side tension `N(σ⁺, t) = N_plus` and shock speed `σ'`. -/
noncomputable def rankineHugoniotTension (γ E N₁ σ' N_plus : ℝ) : ℝ :=
  N_plus + (γ * σ' ^ 2 / E) * (N₁ - N_plus)

/-- Unfolding lemma for `rankineHugoniotTension`. -/
theorem rankineHugoniotTension_def (γ E N₁ σ' N_plus : ℝ) :
    rankineHugoniotTension γ E N₁ σ' N_plus =
      N_plus + (γ * σ' ^ 2 / E) * (N₁ - N_plus) := (rfl)

/-- Derivation of the tension jump formula from the Rankine–Hugoniot momentum balance
`(N_plus - N_minus) + γ σ' (χt_plus - 0) = 0` and continuity across the shock front
`χt_plus = (σ' / E) (N₁ - N_plus)`. -/
theorem rankineHugoniot_tension_eq {γ E N₁ σ' N_plus N_minus χt_plus : ℝ}
    (hRH : (N_plus - N_minus) + γ * σ' * (χt_plus - 0) = 0)
    (hχt : χt_plus = (σ' / E) * (N₁ - N_plus)) :
    N_minus = rankineHugoniotTension γ E N₁ σ' N_plus := by
  rw [rankineHugoniotTension_def]
  rw [hχt] at hRH
  have h_alg : γ * σ' * ((σ' / E) * (N₁ - N_plus) - 0) = (γ * σ' ^ 2 / E) * (N₁ - N_plus) := by
    ring
  linarith

/-- Generalized Lax entropy inequality: for positive mass density `γ` and stiffness `E`,
nonnegative shock speed `σ'`, and extensible-side tension `N_plus < N₁`, the jump condition
`N₁ < N(σ⁻, t)` implies that the shock speed strictly exceeds the linear wave speed `√(E / γ)`. -/
theorem shock_speed_gt_wave_speed {γ E N₁ σ' N_plus : ℝ}
    (hγ : 0 < γ) (hE : 0 < E) (hσ' : 0 ≤ σ') (hN : N_plus < N₁)
    (hjump : N₁ < rankineHugoniotTension γ E N₁ σ' N_plus) :
    Real.sqrt (E / γ) < σ' := by
  rw [rankineHugoniotTension_def] at hjump
  have hdiff : 0 < N₁ - N_plus := sub_pos.mpr hN
  have h1 : 1 < γ * σ' ^ 2 / E := by
    have hmul : 1 * (N₁ - N_plus) < (γ * σ' ^ 2 / E) * (N₁ - N_plus) := by linarith
    exact lt_of_mul_lt_mul_right hmul hdiff.le
  have h2 : E < γ * σ' ^ 2 := (one_lt_div hE).mp h1
  have h3 : E / γ < σ' ^ 2 := (div_lt_iff₀' hγ).mpr h2
  rw [Real.sqrt_lt' (by
    by_contra h
    push Not at h
    have h0 : σ' = 0 := le_antisymm h hσ'
    rw [h0] at h3
    have hpos : 0 < E / γ := div_pos hE hγ
    linarith)]
  exact h3

/-- In normalized units (`γ = E = 1`), for `N_plus < N₁` and `0 ≤ σ'`, the strict tension jump
`N₁ < N_plus + σ'² (N₁ - N_plus)` is equivalent to `1 < σ'`. -/
theorem rankineHugoniotTension_unit_gt_iff {N₁ σ' N_plus : ℝ}
    (hN : N_plus < N₁) (hσ' : 0 ≤ σ') :
    N₁ < N_plus + σ' ^ 2 * (N₁ - N_plus) ↔ 1 < σ' := by
  have hdiff : 0 < N₁ - N_plus := sub_pos.mpr hN
  constructor
  · intro h
    have hsq : 1 < σ' ^ 2 := by
      have hmul : 1 * (N₁ - N_plus) < σ' ^ 2 * (N₁ - N_plus) := by linarith
      exact lt_of_mul_lt_mul_right hmul hdiff.le
    nlinarith
  · intro h
    have hsq : 1 < σ' ^ 2 := by nlinarith
    have hmul : 1 * (N₁ - N_plus) < σ' ^ 2 * (N₁ - N_plus) :=
      mul_lt_mul_of_pos_right hsq hdiff
    linarith

/-! ### 3. Space-Time Regions and Boundary-Aware Partial Derivatives -/

/-- The inextensible space-time region `ℐ_σ = {(s, t) | t ∈ I ∧ 0 ≤ s ≤ σ(t)}`. -/
def inextensibleRegion (σ : ℝ → ℝ) (I : Set ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.2 ∈ I ∧ q.1 ∈ Set.Icc 0 (σ q.2)}

/-- The extensible space-time region `ℰ_σ = {(s, t) | t ∈ I ∧ σ(t) ≤ s}`. -/
def extensibleRegion (σ : ℝ → ℝ) (I : Set ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.2 ∈ I ∧ q.1 ∈ Set.Ici (σ q.2)}

/-- The characteristic domain `𝒟_{σ₀} = {(s, t) | t ∈ I ∧ σ₀ + t ≤ s}`. -/
def charDomain (σ₀ : ℝ) (I : Set ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.2 ∈ I ∧ q.1 ∈ Set.Ici (σ₀ + q.2)}

@[simp]
theorem mem_inextensibleRegion {σ : ℝ → ℝ} {I : Set ℝ} {q : ℝ × ℝ} :
    q ∈ inextensibleRegion σ I ↔ q.2 ∈ I ∧ 0 ≤ q.1 ∧ q.1 ≤ σ q.2 :=
  (Iff.rfl)

@[simp]
theorem mem_extensibleRegion {σ : ℝ → ℝ} {I : Set ℝ} {q : ℝ × ℝ} :
    q ∈ extensibleRegion σ I ↔ q.2 ∈ I ∧ σ q.2 ≤ q.1 :=
  (Iff.rfl)

@[simp]
theorem mem_charDomain {σ₀ : ℝ} {I : Set ℝ} {q : ℝ × ℝ} :
    q ∈ charDomain σ₀ I ↔ q.2 ∈ I ∧ σ₀ + q.2 ≤ q.1 :=
  (Iff.rfl)

/-- `charDomain σ₀ I` equals `extensibleRegion (fun t ↦ σ₀ + t) I`. -/
theorem charDomain_eq_extensibleRegion (σ₀ : ℝ) (I : Set ℝ) :
    charDomain σ₀ I = extensibleRegion (fun t ↦ σ₀ + t) I := by
  ext q
  simp

/-- Boundary-aware spatial partial derivative `∂_s u(q)` computed via `fderivWithin` on `S`. -/
noncomputable def partialS (S : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ u S q (1, 0)

/-- Boundary-aware temporal partial derivative `∂_t u(q)` computed via `fderivWithin` on `S`. -/
noncomputable def partialT (S : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ u S q (0, 1)

/-- Unfolding lemma for `partialS`. -/
theorem partialS_def (S : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialS S u q = fderivWithin ℝ u S q (1, 0) := (rfl)

/-- Unfolding lemma for `partialT`. -/
theorem partialT_def (S : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialT S u q = fderivWithin ℝ u S q (0, 1) := (rfl)

/-- If `σ` is Lipschitz on `[0, T]` with `0 < T`, then `extensibleRegion σ (Icc 0 T)` has the
unique differentiability property at every point. -/
theorem uniqueDiffOn_extensibleRegion_of_lipschitzOnWith {σ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    {K : NNReal} (hK : LipschitzOnWith K σ (Set.Icc 0 T)) :
    UniqueDiffOn ℝ (extensibleRegion σ (Set.Icc 0 T)) := by
  intro q hq
  rcases q with ⟨s, t⟩
  rw [mem_extensibleRegion] at hq
  rcases hq with ⟨⟨ht0, htT⟩, hs⟩
  dsimp only at ht0 htT hs
  set L : ℝ := (K : ℝ)
  have hL_nonneg : 0 ≤ L := K.coe_nonneg
  by_cases hlt : t < T
  · set δ : ℝ := T - t
    have hδ : 0 < δ := sub_pos.mpr hlt
    let A : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | t ≤ p.2 ∧ p.2 ≤ T ∧ s + L * (p.2 - t) ≤ p.1 ∧ p.1 ≤ s + L * δ + 1}
    have hconv : Convex ℝ A := by
      intro x hx y hy a b ha hb hab
      rcases hx with ⟨hx1, hx2, hx3, hx4⟩
      rcases hy with ⟨hy1, hy2, hy3, hy4⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · change t ≤ a * x.2 + b * y.2
        nlinarith
      · change a * x.2 + b * y.2 ≤ T
        nlinarith
      · change s + L * (a * x.2 + b * y.2 - t) ≤ a * x.1 + b * y.1
        have h1 : a * (s + L * (x.2 - t)) ≤ a * x.1 := mul_le_mul_of_nonneg_left hx3 ha
        have h2 : b * (s + L * (y.2 - t)) ≤ b * y.1 := mul_le_mul_of_nonneg_left hy3 hb
        have heq : a * (s + L * (x.2 - t)) + b * (s + L * (y.2 - t)) =
            (a + b) * s + L * (a * x.2 + b * y.2 - (a + b) * t) := by ring
        rw [hab, one_mul, one_mul] at heq
        linarith
      · change a * x.1 + b * y.1 ≤ s + L * δ + 1
        have h1 : a * x.1 ≤ a * (s + L * δ + 1) := mul_le_mul_of_nonneg_left hx4 ha
        have h2 : b * y.1 ≤ b * (s + L * δ + 1) := mul_le_mul_of_nonneg_left hy4 hb
        have heq : a * (s + L * δ + 1) + b * (s + L * δ + 1) = (a + b) * (s + L * δ + 1) := by
          ring
        rw [hab, one_mul] at heq
        linarith
    have hmem : (s, t) ∈ A := by
      refine ⟨le_rfl, htT, ?_, ?_⟩
      · simp
      · have : 0 ≤ L * δ := mul_nonneg hL_nonneg hδ.le
        linarith
    have hsub : A ⊆ extensibleRegion σ (Set.Icc 0 T) := by
      rintro ⟨x, τ⟩ ⟨hτ1, hτ2, hx1, _⟩
      dsimp only at hτ1 hτ2 hx1
      have hτ_mem : τ ∈ Set.Icc 0 T := ⟨le_trans ht0 hτ1, hτ2⟩
      have ht_mem : t ∈ Set.Icc 0 T := ⟨ht0, htT⟩
      have hlip := hK.dist_le_mul τ hτ_mem t ht_mem
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ1)] at hlip
      have hσ_le : σ τ ≤ σ t + L * (τ - t) := by
        have := (abs_le.mp hlip).2
        linarith
      rw [mem_extensibleRegion]
      exact ⟨hτ_mem, by dsimp only; linarith⟩
    have hint : (interior A).Nonempty := by
      refine ⟨(s + L * δ + 1 / 2, t + δ / 2), ?_⟩
      rw [mem_interior]
      let U : Set (ℝ × ℝ) :=
        {p : ℝ × ℝ | t < p.2} ∩ {p : ℝ × ℝ | p.2 < T} ∩
          {p : ℝ × ℝ | s + L * (p.2 - t) < p.1} ∩ {p : ℝ × ℝ | p.1 < s + L * δ + 1}
      refine ⟨U, ?_, ?_, ?_⟩
      · rintro p ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨h1.le, h2.le, h3.le, h4.le⟩
      · have hopen1 : IsOpen {p : ℝ × ℝ | t < p.2} := isOpen_lt continuous_const continuous_snd
        have hopen2 : IsOpen {p : ℝ × ℝ | p.2 < T} := isOpen_lt continuous_snd continuous_const
        have hopen3 : IsOpen {p : ℝ × ℝ | s + L * (p.2 - t) < p.1} :=
          isOpen_lt
            (continuous_const.add (continuous_const.mul (continuous_snd.sub continuous_const)))
            continuous_fst
        have hopen4 : IsOpen {p : ℝ × ℝ | p.1 < s + L * δ + 1} :=
          isOpen_lt continuous_fst continuous_const
        exact ((hopen1.inter hopen2).inter hopen3).inter hopen4
      · refine ⟨⟨⟨by change t < t + δ / 2; dsimp only [δ]; linarith,
          by change t + δ / 2 < T; dsimp only [δ]; linarith⟩, ?_⟩, ?_⟩
        · change s + L * (t + δ / 2 - t) < s + L * δ + 1 / 2
          have hle : L * (t + δ / 2 - t) ≤ L * δ := by
            rw [show t + δ / 2 - t = δ / 2 by ring]
            exact mul_le_mul_of_nonneg_left (by linarith) hL_nonneg
          linarith
        · change s + L * δ + 1 / 2 < s + L * δ + 1
          linarith
    exact (uniqueDiffOn_convex hconv hint (s, t) hmem).mono hsub
  · have ht_eq : t = T := le_antisymm htT (not_lt.mp hlt)
    let A : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ T ∧ s + L * (T - p.2) ≤ p.1 ∧ p.1 ≤ s + L * T + 1}
    have hconv : Convex ℝ A := by
      intro x hx y hy a b ha hb hab
      rcases hx with ⟨hx1, hx2, hx3, hx4⟩
      rcases hy with ⟨hy1, hy2, hy3, hy4⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · change 0 ≤ a * x.2 + b * y.2
        nlinarith
      · change a * x.2 + b * y.2 ≤ T
        nlinarith
      · change s + L * (T - (a * x.2 + b * y.2)) ≤ a * x.1 + b * y.1
        have h1 : a * (s + L * (T - x.2)) ≤ a * x.1 := mul_le_mul_of_nonneg_left hx3 ha
        have h2 : b * (s + L * (T - y.2)) ≤ b * y.1 := mul_le_mul_of_nonneg_left hy3 hb
        have heq : a * (s + L * (T - x.2)) + b * (s + L * (T - y.2)) =
            (a + b) * s + L * ((a + b) * T - (a * x.2 + b * y.2)) := by ring
        rw [hab, one_mul, one_mul] at heq
        linarith
      · change a * x.1 + b * y.1 ≤ s + L * T + 1
        have h1 : a * x.1 ≤ a * (s + L * T + 1) := mul_le_mul_of_nonneg_left hx4 ha
        have h2 : b * y.1 ≤ b * (s + L * T + 1) := mul_le_mul_of_nonneg_left hy4 hb
        have heq : a * (s + L * T + 1) + b * (s + L * T + 1) = (a + b) * (s + L * T + 1) := by
          ring
        rw [hab, one_mul] at heq
        linarith
    have hmem : (s, t) ∈ A := by
      rw [ht_eq]
      refine ⟨hT.le, le_rfl, ?_, ?_⟩
      · simp
      · have : 0 ≤ L * T := mul_nonneg hL_nonneg hT.le
        linarith
    have hsub : A ⊆ extensibleRegion σ (Set.Icc 0 T) := by
      rintro ⟨x, τ⟩ ⟨hτ1, hτ2, hx1, _⟩
      dsimp only at hτ1 hτ2 hx1
      have hτ_mem : τ ∈ Set.Icc 0 T := ⟨hτ1, hτ2⟩
      have hT_mem : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
      have hlip := hK.dist_le_mul τ hτ_mem T hT_mem
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm τ T,
        abs_of_nonneg (sub_nonneg.mpr hτ2)] at hlip
      have hσ_le : σ τ ≤ σ T + L * (T - τ) := by
        have := (abs_le.mp hlip).2
        linarith
      rw [ht_eq] at hs
      rw [mem_extensibleRegion]
      exact ⟨hτ_mem, by dsimp only; linarith⟩
    have hint : (interior A).Nonempty := by
      refine ⟨(s + L * T + 1 / 2, T / 2), ?_⟩
      rw [mem_interior]
      let U : Set (ℝ × ℝ) :=
        {p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.2 < T} ∩
          {p : ℝ × ℝ | s + L * (T - p.2) < p.1} ∩ {p : ℝ × ℝ | p.1 < s + L * T + 1}
      refine ⟨U, ?_, ?_, ?_⟩
      · rintro p ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨h1.le, h2.le, h3.le, h4.le⟩
      · have hopen1 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
        have hopen2 : IsOpen {p : ℝ × ℝ | p.2 < T} := isOpen_lt continuous_snd continuous_const
        have hopen3 : IsOpen {p : ℝ × ℝ | s + L * (T - p.2) < p.1} :=
          isOpen_lt
            (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_snd)))
            continuous_fst
        have hopen4 : IsOpen {p : ℝ × ℝ | p.1 < s + L * T + 1} :=
          isOpen_lt continuous_fst continuous_const
        exact ((hopen1.inter hopen2).inter hopen3).inter hopen4
      · refine ⟨⟨⟨by change (0 : ℝ) < T / 2; linarith,
          by change T / 2 < T; linarith⟩, ?_⟩, ?_⟩
        · change s + L * (T - T / 2) < s + L * T + 1 / 2
          have hle : L * (T - T / 2) ≤ L * T :=
            mul_le_mul_of_nonneg_left (by linarith) hL_nonneg
          linarith
        · change s + L * T + 1 / 2 < s + L * T + 1
          linarith
    exact (uniqueDiffOn_convex hconv hint (s, t) hmem).mono hsub

/-- If `0 < T` and `σ` is `C¹` on `[0, T]`, then `extensibleRegion σ (Icc 0 T)` has the unique
differentiability property at every point. -/
theorem uniqueDiffOn_extensibleRegion {σ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hσ : ContDiffOn ℝ 1 σ (Set.Icc 0 T)) :
    UniqueDiffOn ℝ (extensibleRegion σ (Set.Icc 0 T)) := by
  obtain ⟨K, hK⟩ := hσ.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 T) isCompact_Icc
  exact uniqueDiffOn_extensibleRegion_of_lipschitzOnWith hT hK

/-- For any `σ₀ ∈ ℝ` and `0 < T`, the characteristic domain `charDomain σ₀ (Icc 0 T)` has the
unique differentiability property at every point. -/
theorem uniqueDiffOn_charDomain (σ₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (charDomain σ₀ (Set.Icc 0 T)) := by
  rw [charDomain_eq_extensibleRegion]
  apply uniqueDiffOn_extensibleRegion_of_lipschitzOnWith hT (K := 1)
  intro x _ y _
  simp [edist_dist, Real.dist_eq]

/-- At an interior point of `S`, `partialS S u q` coincides with the directional derivative of the
unrestricted Fréchet derivative `fderiv ℝ u q (1, 0)`. -/
theorem partialS_eq_partialFst_of_mem_interior {S : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hq : q ∈ interior S) :
    partialS S u q = fderiv ℝ u q (1, 0) := by
  rw [partialS_def, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hq)]

/-- At an interior point of `S`, `partialT S u q` coincides with the directional derivative of the
unrestricted Fréchet derivative `fderiv ℝ u q (0, 1)`. -/
theorem partialT_eq_partialSnd_of_mem_interior {S : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hq : q ∈ interior S) :
    partialT S u q = fderiv ℝ u q (0, 1) := by
  rw [partialT_def, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hq)]

/-- Local congruence for `partialS` on `S`. -/
theorem partialS_congrOn {S : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (huv : Set.EqOn u v S) (hq : q ∈ S) :
    partialS S u q = partialS S v q := by
  rw [partialS_def, partialS_def, fderivWithin_congr huv (huv hq)]

/-- Local congruence for `partialT` on `S`. -/
theorem partialT_congrOn {S : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (huv : Set.EqOn u v S) (hq : q ∈ S) :
    partialT S u q = partialT S v q := by
  rw [partialT_def, partialT_def, fderivWithin_congr huv (huv hq)]

/-- Domain monotonicity for `partialS` when `S₁ ⊆ S₂`, `S₁` has unique differentiability at `q`,
and `u` is differentiable within `S₂` at `q`. -/
theorem partialS_mono {S₁ S₂ : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hsub : S₁ ⊆ S₂) (huniq : UniqueDiffWithinAt ℝ S₁ q)
    (hdiff : DifferentiableWithinAt ℝ u S₂ q) :
    partialS S₁ u q = partialS S₂ u q := by
  rw [partialS_def, partialS_def, fderivWithin_subset hsub huniq hdiff]

/-- Domain monotonicity for `partialT` when `S₁ ⊆ S₂`, `S₁` has unique differentiability at `q`,
and `u` is differentiable within `S₂` at `q`. -/
theorem partialT_mono {S₁ S₂ : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hsub : S₁ ⊆ S₂) (huniq : UniqueDiffWithinAt ℝ S₁ q)
    (hdiff : DifferentiableWithinAt ℝ u S₂ q) :
    partialT S₁ u q = partialT S₂ u q := by
  rw [partialT_def, partialT_def, fderivWithin_subset hsub huniq hdiff]

/-- At any point `(s, t) ∈ extensibleRegion σ I` where `u` is differentiable within
`extensibleRegion σ I`, `partialS` equals the one-dimensional spatial derivative within
`Set.Ici (σ t)`. -/
theorem partialS_eq_derivWithin_Ici {σ : ℝ → ℝ} {I : Set ℝ} {u : ℝ × ℝ → ℝ} {s t : ℝ}
    (hq : (s, t) ∈ extensibleRegion σ I)
    (hdiff : DifferentiableWithinAt ℝ u (extensibleRegion σ I) (s, t)) :
    partialS (extensibleRegion σ I) u (s, t) =
      derivWithin (fun x ↦ u (x, t)) (Set.Ici (σ t)) s := by
  rw [mem_extensibleRegion] at hq
  have hmaps : Set.MapsTo (fun x : ℝ ↦ (x, t)) (Set.Ici (σ t)) (extensibleRegion σ I) := by
    intro x hx
    rw [mem_extensibleRegion]
    exact ⟨hq.1, hx⟩
  have hslice : HasDerivWithinAt (fun x : ℝ ↦ (x, t)) ((1 : ℝ), (0 : ℝ)) (Set.Ici (σ t)) s :=
    (hasDerivWithinAt_id s (Set.Ici (σ t))).prodMk (hasDerivWithinAt_const s (Set.Ici (σ t)) t)
  have hcomp : HasDerivWithinAt (fun x : ℝ ↦ u (x, t))
      (fderivWithin ℝ u (extensibleRegion σ I) (s, t) (1, 0)) (Set.Ici (σ t)) s :=
    HasFDerivWithinAt.comp_hasDerivWithinAt s hdiff.hasFDerivWithinAt hslice hmaps
  rw [partialS_def, hcomp.derivWithin (uniqueDiffOn_Ici (σ t) s hq.2)]

/-- If `σ` is continuous on `[0, T]` with `σ 0 = σ₀` and `1 ≤ σ'(t)` on `[0, T)`, then the
extensible region `extensibleRegion σ (Icc 0 T)` is contained in `charDomain σ₀ (Icc 0 T)`. -/
theorem extensibleRegion_subset_charDomain {σ : ℝ → ℝ} {σ₀ T : ℝ} (hT : 0 ≤ T)
    (hσ0 : σ 0 = σ₀) (hcont : ContinuousOn σ (Set.Icc 0 T))
    (hdiff : ∀ t ∈ Set.Ico 0 T, DifferentiableWithinAt ℝ σ (Set.Icc 0 T) t)
    (hderiv : ∀ t ∈ Set.Ico 0 T, 1 ≤ derivWithin σ (Set.Icc 0 T) t) :
    extensibleRegion σ (Set.Icc 0 T) ⊆ charDomain σ₀ (Set.Icc 0 T) := by
  rintro ⟨s, t⟩ hq
  rw [mem_extensibleRegion] at hq
  rcases hq with ⟨ht, hs⟩
  dsimp only at ht hs
  rw [mem_charDomain]
  refine ⟨ht, ?_⟩
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    simpa [hσ0] using hs
  · have hmono : MonotoneOn (fun τ ↦ σ τ - τ) (Set.Icc 0 T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      · exact hcont.sub continuousOn_id
      · intro τ hτ
        rw [interior_Icc] at hτ
        have hτ_nhds : Set.Icc 0 T ∈ 𝓝 τ := Icc_mem_nhds hτ.1 hτ.2
        have hσ_diff : DifferentiableAt ℝ σ τ :=
          (hdiff τ ⟨hτ.1.le, hτ.2⟩).differentiableAt hτ_nhds
        exact (hσ_diff.sub differentiableAt_id).differentiableWithinAt
      · intro τ hτ
        rw [interior_Icc] at hτ
        have hτ_nhds : Set.Icc 0 T ∈ 𝓝 τ := Icc_mem_nhds hτ.1 hτ.2
        have hσ_diff : DifferentiableAt ℝ σ τ :=
          (hdiff τ ⟨hτ.1.le, hτ.2⟩).differentiableAt hτ_nhds
        have hd_eq : derivWithin σ (Set.Icc 0 T) τ = deriv σ τ :=
          derivWithin_of_mem_nhds hτ_nhds
        have hsub_deriv : deriv (fun τ ↦ σ τ - τ) τ = deriv σ τ - 1 :=
          (hσ_diff.hasDerivAt.sub (hasDerivAt_id τ)).deriv
        have h1 := hderiv τ ⟨hτ.1.le, hτ.2⟩
        rw [hd_eq] at h1
        rw [hsub_deriv]
        linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
    have hineq := hmono h0_mem ht ht.1
    simp only [hσ0, sub_zero] at hineq
    change σ₀ + t ≤ s
    linarith

end

end Papers.arxiv_2102_07600
