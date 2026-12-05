module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica R. Johnson, James A. Rossmanith,
   Christine Vaughan, "Positivity-Preserving Lax–Wendroff Discontinuous Galerkin Schemes for
   Quadrature-Based Moment-Closure Approximations of Kinetic Models", arXiv:2111.03709,
   https://arxiv.org/abs/2111.03709, DOI: https://doi.org/10.1007/s10915-023-02117-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03709.DGOperators
public import Papers.arxiv_2111_03709.RusanovPositivity

/-!
# Cell-Average Positivity-in-the-Mean Limiter (Limiter II) and Errata Disproofs

Formalizes Section 5.3 (`limiters.tex:237-462`, equations `(5.20)`–`(5.26)`) of Johnson,
Rossmanith, and Vaughan (`arXiv:2111.03709`), including shared Zhang–Shu damping helpers,
repaired Steps 1–4 of Limiter II, the main positivity-in-the-mean theorem
`limiterII_positivity_preserving` (plus periodic mesh corollary
`limiterIIStep4_positivity_preserving`), intended-domain non-vacuity witness `limiterII_nonvacuous`,
and three explicit compiling Lean counterexamples refuting the literal `limiters.tex` bugs:

1. **Step 1 sign inversion (`limiters.tex:306-324`)**:
   `counterexample_limiterII_step1_buggy` shows that testing `ΔF_R 0 < 0` instead of `ΔF_R 0 > 0`
   leaves `Λ_R = 1` and produces negative density `ρ^{n+1} = -11 / 10 < 0`.
2. **Steps 2–3 state/flux mismatch (`limiters.tex:338,351,365,401,414,428`)**:
   `counterexample_limiterII_step2_step3_buggy` shows that evaluating `Q*` on `Q_i^n` and
   `F^{n+1/2}` instead of `Q_i^{Rus}` and `ΔF = F^{n+1/2} - F^{Rus}` outputs `μ = 1` while
   `blendedCellAvgUpdate` at `(1, 0)` yields negative pressure `-1 / 20 < 0`.
3. **Part 3C numerator typo (`limiters.tex:437`)**:
   `counterexample_limiterII_step3C_typo` shows that using `(pRus - eps) / (kRus - k*)` outputs
   `μ₀₁ = 19 / 15 > 1` (and full `limiterIIStep3Buggy3C` outputs `(1, 1)`) when
   `pRus > kRus > eps > 0` and `k* < eps`, leaving `(0, 1)` with negative kurtosis `-1 / 2 < 0`.
-/

@[expose] public section

open Finset Real
namespace Papers.arxiv_2111_03709

/-! ### 1. Shared Zhang–Shu Convex Damping and Point-Set Helpers -/

section SharedHelpers

/-- `spacePosFinset M_O` is nonempty for all `M_O : ℕ` (contains `-1`). -/
lemma spacePosFinset_nonempty (M_O : ℕ) : (spacePosFinset M_O).Nonempty :=
  ⟨-1, by rw [spacePosFinset_def]; simp⟩

/-- `spaceTimePosFinset M_O` is nonempty for all `M_O : ℕ`. -/
lemma spaceTimePosFinset_nonempty (M_O : ℕ) : (spaceTimePosFinset M_O).Nonempty :=
  (spacePosFinset_nonempty M_O).product (spacePosFinset_nonempty M_O)

/-- Guarded Zhang–Shu convex damping ratio in `[0, 1]`, returning `1` when `eps ≤ minVal` or
`avg ≤ minVal`. -/
noncomputable def dampingRatio (avg minVal eps : ℝ) : ℝ :=
  if eps ≤ minVal then 1
  else if avg ≤ minVal then 1
  else max 0 (min 1 ((avg - eps) / (avg - minVal)))

lemma dampingRatio_def (avg minVal eps : ℝ) :
    dampingRatio avg minVal eps =
      if eps ≤ minVal then 1
      else if avg ≤ minVal then 1
      else max 0 (min 1 ((avg - eps) / (avg - minVal))) := rfl

lemma dampingRatio_mem_Icc (avg minVal eps : ℝ) :
    dampingRatio avg minVal eps ∈ Set.Icc 0 1 := by
  dsimp only [dampingRatio]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma convex_combo_ge_of_le_dampingRatio {avg minVal eps x θ : ℝ}
    (havg : eps ≤ avg) (hmin : minVal ≤ x) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ dampingRatio avg minVal eps) :
    eps ≤ (1 - θ) * avg + θ * x := by
  have hθ_le_one : θ ≤ 1 := hθ1.trans (dampingRatio_mem_Icc avg minVal eps).2
  by_cases hcase : eps ≤ minVal
  · have hx : eps ≤ x := hcase.trans hmin
    nlinarith
  · push Not at hcase
    have hlt : minVal < avg := hcase.trans_le havg
    have hden : 0 < avg - minVal := sub_pos.mpr hlt
    have hnum : 0 ≤ avg - eps := sub_nonneg.mpr havg
    have hrat_eq : dampingRatio avg minVal eps = (avg - eps) / (avg - minVal) := by
      rw [dampingRatio_def, ite_eq_right (not_le.mpr hcase), ite_eq_right (not_le.mpr hlt)]
      have hle : (avg - eps) / (avg - minVal) ≤ 1 := (div_le_one hden).mpr (by linarith)
      have hnn : 0 ≤ (avg - eps) / (avg - minVal) := div_nonneg hnum hden.le
      rw [min_eq_right hle, max_eq_right hnn]
    rw [hrat_eq] at hθ1
    have hmul : θ * (avg - minVal) ≤ avg - eps := (le_div_iff₀ hden).mp hθ1
    have hstep : eps ≤ (1 - θ) * avg + θ * minVal := by linarith
    have hmono : θ * minVal ≤ θ * x := mul_le_mul_of_nonneg_left hmin hθ0
    linarith

lemma concaveOn_densityOfCons : ConcaveOn ℝ Set.univ densityOfCons :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [densityOfCons_apply]⟩

end SharedHelpers

/-! ### 2. Limiter II: Correction Positivity-in-the-Mean (`§5.3`, `limiters.tex:237-462`) -/

section LimiterII

/-- First-order Rusanov cell-average update on stencil `(qL, qC, qR)` (`(5.20)`). -/
noncomputable def rusanovCellAvgUpdate (dt dx lamL lamR : ℝ)
    (qL qC qR : Fin 5 → ℝ) : Fin 5 → ℝ :=
  rusanovStepStencil dt dx lamL lamR qL qC qR

lemma rusanovCellAvgUpdate_def (dt dx lamL lamR : ℝ) (qL qC qR : Fin 5 → ℝ) :
    rusanovCellAvgUpdate dt dx lamL lamR qL qC qR =
      rusanovStepStencil dt dx lamL lamR qL qC qR := rfl

@[simp, grind =] theorem rusanovCellAvgUpdate_apply (dt dx lamL lamR : ℝ)
    (qL qC qR : Fin 5 → ℝ) (j : Fin 5) :
    rusanovCellAvgUpdate dt dx lamL lamR qL qC qR j =
      rusanovStepStencil dt dx lamL lamR qL qC qR j := rfl

/-- Interface flux difference $\vec{\Delta\mathcal{F}} = \vec{\mathcal{F}}^{n+1/2} -
\vec{\mathcal{F}}^{\text{Rus}}$ (`(5.23)` in `limiters.tex:276`). -/
noncomputable def fluxDiff (FHigh FRus : Fin 5 → ℝ) : Fin 5 → ℝ := FHigh - FRus

lemma fluxDiff_def (FHigh FRus : Fin 5 → ℝ) : fluxDiff FHigh FRus = FHigh - FRus := rfl

@[simp, grind =] theorem fluxDiff_apply (FHigh FRus : Fin 5 → ℝ) (j : Fin 5) :
    fluxDiff FHigh FRus j = FHigh j - FRus j := rfl

/-- Blended high-order / Rusanov cell-average update `(5.22)` (`limiters.tex:270`):
`qRus - (dt / dx) • (θ_R • ΔF_R - θ_L • ΔF_L)`. -/
noncomputable def blendedCellAvgUpdate (dt dx : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ)
    (θ_L θ_R : ℝ) : Fin 5 → ℝ :=
  qRus - (dt / dx) • (θ_R • ΔF_R - θ_L • ΔF_L)

lemma blendedCellAvgUpdate_def (dt dx : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ) (θ_L θ_R : ℝ) :
    blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R θ_L θ_R =
      qRus - (dt / dx) • (θ_R • ΔF_R - θ_L • ΔF_L) := rfl

@[simp, grind =] theorem blendedCellAvgUpdate_apply (dt dx : ℝ)
    (qRus ΔF_L ΔF_R : Fin 5 → ℝ) (θ_L θ_R : ℝ) (j : Fin 5) :
    blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R θ_L θ_R j =
      qRus j - (dt / dx) * (θ_R * ΔF_R j - θ_L * ΔF_L j) := by
  simp [blendedCellAvgUpdate_def]

private lemma blendedCellAvgUpdate_smul (dt dx : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ)
    (μ a b : ℝ) :
    blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R (μ * a) (μ * b) =
      (1 - μ) • qRus + μ • blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R a b := by
  ext j; simp only [blendedCellAvgUpdate_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma blendedCellAvgUpdate_convex_in_left (dt dx : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ)
    (u a θ_R : ℝ) :
    blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R (u * a) θ_R =
      (1 - u) • blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R 0 θ_R +
      u • blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R a θ_R := by
  ext j; simp only [blendedCellAvgUpdate_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma blendedCellAvgUpdate_convex_in_right (dt dx : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ)
    (θ_L v b : ℝ) :
    blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R θ_L (v * b) =
      (1 - v) • blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R θ_L 0 +
      v • blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R θ_L b := by
  ext j; simp only [blendedCellAvgUpdate_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Repaired Limiter II Step 1 (density): computes `(Λ_L, Λ_R) ∈ [0, 1]²` handling
`max (-ΔF_L 0) 0` and `max (ΔF_R 0) 0` (covering `ΔF_R > 0`, `ΔF_L < 0`, and `= 0`). -/
noncomputable def limiterIIStep1 (dt dx eps : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ) : ℝ × ℝ :=
  let Γ := (dx / dt) * (densityOfCons qRus - eps)
  let posL := max (-ΔF_L 0) 0
  let posR := max (ΔF_R 0) 0
  let ΛL := if posL = 0 then 1
    else if posR = 0 then max 0 (min 1 (Γ / posL))
    else max 0 (min 1 (Γ / (posL + posR)))
  let ΛR := if posR = 0 then 1
    else if posL = 0 then max 0 (min 1 (Γ / posR))
    else max 0 (min 1 (Γ / (posL + posR)))
  (ΛL, ΛR)

lemma limiterIIStep1_def (dt dx eps : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ) :
    limiterIIStep1 dt dx eps qRus ΔF_L ΔF_R =
      let Γ := (dx / dt) * (densityOfCons qRus - eps)
      let posL := max (-ΔF_L 0) 0
      let posR := max (ΔF_R 0) 0
      (if posL = 0 then 1
        else if posR = 0 then max 0 (min 1 (Γ / posL))
        else max 0 (min 1 (Γ / (posL + posR))),
       if posR = 0 then 1
        else if posL = 0 then max 0 (min 1 (Γ / posR))
        else max 0 (min 1 (Γ / (posL + posR)))) := rfl

private lemma limiterIIStep1_mem_Icc (dt dx eps : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ) :
    (limiterIIStep1 dt dx eps qRus ΔF_L ΔF_R).1 ∈ Set.Icc 0 1 ∧
      (limiterIIStep1 dt dx eps qRus ΔF_L ΔF_R).2 ∈ Set.Icc 0 1 := by
  dsimp only [limiterIIStep1]
  constructor <;> split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Repaired Limiter II Step 2 (pressure): evaluates Parts 2A, 2B, 2C on `qRus` and `ΔF` via
`blendedCellAvgUpdate` and damps `(Λ_L, Λ_R)` by `μ = min {μ₁₁, μ₁₀, μ₀₁}`. -/
noncomputable def limiterIIStep2 (dt dx eps : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ)
    (Λ : ℝ × ℝ) : ℝ × ℝ :=
  let pRus := pressureOfCons qRus
  let p11 := pressureOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ.1 Λ.2)
  let p10 := pressureOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ.1 0)
  let p01 := pressureOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R 0 Λ.2)
  let μ := min (dampingRatio pRus p11 eps)
    (min (dampingRatio pRus p10 eps) (dampingRatio pRus p01 eps))
  (μ * Λ.1, μ * Λ.2)

lemma limiterIIStep2_def (dt dx eps : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ) (Λ : ℝ × ℝ) :
    limiterIIStep2 dt dx eps qRus ΔF_L ΔF_R Λ =
      let pRus := pressureOfCons qRus
      let p11 := pressureOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ.1 Λ.2)
      let p10 := pressureOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ.1 0)
      let p01 := pressureOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R 0 Λ.2)
      let μ := min (dampingRatio pRus p11 eps)
        (min (dampingRatio pRus p10 eps) (dampingRatio pRus p01 eps))
      (μ * Λ.1, μ * Λ.2) := rfl

/-- Repaired Limiter II Step 3 (modified kurtosis): evaluates Parts 3A, 3B, 3C on `qRus` and
`ΔF` (using `(kRus - eps) / (kRus - k*)` in Part 3C as well as 3A/3B) and damps `(Λ_L, Λ_R)`. -/
noncomputable def limiterIIStep3 (dt dx eps : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ)
    (Λ : ℝ × ℝ) : ℝ × ℝ :=
  let kRus := kurtosisOfCons qRus
  let k11 := kurtosisOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ.1 Λ.2)
  let k10 := kurtosisOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ.1 0)
  let k01 := kurtosisOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R 0 Λ.2)
  let μ := min (dampingRatio kRus k11 eps)
    (min (dampingRatio kRus k10 eps) (dampingRatio kRus k01 eps))
  (μ * Λ.1, μ * Λ.2)

lemma limiterIIStep3_def (dt dx eps : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ) (Λ : ℝ × ℝ) :
    limiterIIStep3 dt dx eps qRus ΔF_L ΔF_R Λ =
      let kRus := kurtosisOfCons qRus
      let k11 := kurtosisOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ.1 Λ.2)
      let k10 := kurtosisOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ.1 0)
      let k01 := kurtosisOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R 0 Λ.2)
      let μ := min (dampingRatio kRus k11 eps)
        (min (dampingRatio kRus k10 eps) (dampingRatio kRus k01 eps))
      (μ * Λ.1, μ * Λ.2) := rfl

/-- Combined Steps 1–3 of Limiter II on a single cell. -/
noncomputable def limiterIICellBounds (dt dx eps : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ) :
    ℝ × ℝ :=
  limiterIIStep3 dt dx eps qRus ΔF_L ΔF_R
    (limiterIIStep2 dt dx eps qRus ΔF_L ΔF_R
      (limiterIIStep1 dt dx eps qRus ΔF_L ΔF_R))

lemma limiterIICellBounds_def (dt dx eps : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ) :
    limiterIICellBounds dt dx eps qRus ΔF_L ΔF_R =
      limiterIIStep3 dt dx eps qRus ΔF_L ΔF_R
        (limiterIIStep2 dt dx eps qRus ΔF_L ΔF_R
          (limiterIIStep1 dt dx eps qRus ΔF_L ΔF_R)) := rfl

/-- Limiter II Step 4: interface minimization across adjacent cells `i` and `i + 1` on a
periodic `M_elem`-cell mesh (`limiters.tex:451-457`). -/
def limiterIIStep4 {M_elem : ℕ} [NeZero M_elem] (Λ : Fin M_elem → ℝ × ℝ) (i : Fin M_elem) : ℝ :=
  min (Λ i).2 (Λ (i + 1)).1

lemma limiterIIStep4_def {M_elem : ℕ} [NeZero M_elem] (Λ : Fin M_elem → ℝ × ℝ) (i : Fin M_elem) :
    limiterIIStep4 Λ i = min (Λ i).2 (Λ (i + 1)).1 := rfl

/-- `limiterIIStep4` at `i` is at most cell `i`'s right bound `(Λ i).2`. -/
theorem limiterIIStep4_le_right {M_elem : ℕ} [NeZero M_elem] (Λ : Fin M_elem → ℝ × ℝ)
    (i : Fin M_elem) : limiterIIStep4 Λ i ≤ (Λ i).2 := min_le_left _ _

/-- `limiterIIStep4` at `i - 1` is at most cell `i`'s left bound `(Λ i).1`. -/
theorem limiterIIStep4_le_left {M_elem : ℕ} [NeZero M_elem] (Λ : Fin M_elem → ℝ × ℝ)
    (i : Fin M_elem) : limiterIIStep4 Λ (i - 1) ≤ (Λ i).1 := by
  rw [limiterIIStep4_def, sub_add_cancel]; exact min_le_right _ _

private lemma limiterIIStep1_pair_bound {Γ posL posR : ℝ}
    (hΓ : 0 ≤ Γ) (hL : 0 ≤ posL) (hR : 0 ≤ posR) :
    (if posL = 0 then 1 else if posR = 0 then max 0 (min 1 (Γ / posL))
      else max 0 (min 1 (Γ / (posL + posR)))) * posL +
    (if posR = 0 then 1 else if posL = 0 then max 0 (min 1 (Γ / posR))
      else max 0 (min 1 (Γ / (posL + posR)))) * posR ≤ Γ := by
  by_cases hL0 : posL = 0 <;> by_cases hR0 : posR = 0
  · simp [hL0, hR0, hΓ]
  · simp only [hL0, ↓reduceIte, hR0, mul_zero, zero_add]
    rw [max_eq_right (le_min zero_le_one (div_nonneg hΓ hR))]
    calc min 1 (Γ / posR) * posR ≤ (Γ / posR) * posR :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hR
      _ = Γ := div_mul_cancel₀ Γ hR0
  · simp only [hL0, ↓reduceIte, hR0, mul_zero, add_zero]
    rw [max_eq_right (le_min zero_le_one (div_nonneg hΓ hL))]
    calc min 1 (Γ / posL) * posL ≤ (Γ / posL) * posL :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hL
      _ = Γ := div_mul_cancel₀ Γ hL0
  · simp only [hL0, ↓reduceIte, hR0]
    have hsum : 0 < posL + posR :=
      add_pos (lt_of_le_of_ne hL (Ne.symm hL0)) (lt_of_le_of_ne hR (Ne.symm hR0))
    rw [max_eq_right (le_min zero_le_one (div_nonneg hΓ hsum.le)), ← mul_add]
    calc min 1 (Γ / (posL + posR)) * (posL + posR) ≤ (Γ / (posL + posR)) * (posL + posR) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hsum.le
      _ = Γ := div_mul_cancel₀ Γ hsum.ne'

private lemma limiterIIStep1_density_lower {dt dx eps : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (qRus ΔF_L ΔF_R : Fin 5 → ℝ) (hρ : eps ≤ densityOfCons qRus)
    {θ_L θ_R : ℝ} (hL0 : 0 ≤ θ_L) (hL1 : θ_L ≤ (limiterIIStep1 dt dx eps qRus ΔF_L ΔF_R).1)
    (hR0 : 0 ≤ θ_R) (hR1 : θ_R ≤ (limiterIIStep1 dt dx eps qRus ΔF_L ΔF_R).2) :
    eps ≤ densityOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R θ_L θ_R) := by
  have hΓ_nn : 0 ≤ (dx / dt) * (densityOfCons qRus - eps) :=
    mul_nonneg (div_pos hdx hdt).le (sub_nonneg.mpr hρ)
  have hposL_nn : 0 ≤ max (-ΔF_L 0) 0 := le_max_right _ _
  have hposR_nn : 0 ≤ max (ΔF_R 0) 0 := le_max_right _ _
  have hΛ_bound : (limiterIIStep1 dt dx eps qRus ΔF_L ΔF_R).1 * max (-ΔF_L 0) 0 +
      (limiterIIStep1 dt dx eps qRus ΔF_L ΔF_R).2 * max (ΔF_R 0) 0 ≤
      (dx / dt) * (densityOfCons qRus - eps) := by
    rw [limiterIIStep1_def]
    exact limiterIIStep1_pair_bound hΓ_nn hposL_nn hposR_nn
  have hθ_bound : θ_L * max (-ΔF_L 0) 0 + θ_R * max (ΔF_R 0) 0 ≤
      (dx / dt) * (densityOfCons qRus - eps) :=
    (add_le_add (mul_le_mul_of_nonneg_right hL1 hposL_nn)
      (mul_le_mul_of_nonneg_right hR1 hposR_nn)).trans hΛ_bound
  have hFL : -max (-ΔF_L 0) 0 ≤ ΔF_L 0 := by linarith [le_max_left (-ΔF_L 0) 0]
  have hFR : -max (ΔF_R 0) 0 ≤ -ΔF_R 0 := by linarith [le_max_left (ΔF_R 0) 0]
  have hflux : -(θ_L * max (-ΔF_L 0) 0 + θ_R * max (ΔF_R 0) 0) ≤
      θ_L * ΔF_L 0 - θ_R * ΔF_R 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hFL hL0, mul_le_mul_of_nonneg_left hFR hR0]
  have hstep : -((dx / dt) * (densityOfCons qRus - eps)) ≤ θ_L * ΔF_L 0 - θ_R * ΔF_R 0 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (div_pos hdt hdx).le
  have hcancel : (dt / dx) * -((dx / dt) * (densityOfCons qRus - eps)) =
      -(densityOfCons qRus - eps) := by
    field_simp [hdt.ne', hdx.ne']
  rw [densityOfCons_apply, blendedCellAvgUpdate_apply]
  rw [densityOfCons_apply] at hmul hcancel
  linarith

private lemma two_point_concave_bounds {eps t : ℝ} (heps : 0 < eps) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {q0 q1 : Fin 5 → ℝ}
    (h0 : eps ≤ densityOfCons q0 ∧ eps ≤ pressureOfCons q0 ∧ eps ≤ kurtosisOfCons q0)
    (h1 : eps ≤ densityOfCons q1 ∧ eps ≤ pressureOfCons q1 ∧ eps ≤ kurtosisOfCons q1) :
    let q := (1 - t) • q0 + t • q1
    eps ≤ densityOfCons q ∧ eps ≤ pressureOfCons q ∧ eps ≤ kurtosisOfCons q := by
  have hρ := concaveOn_densityOfCons.2 (Set.mem_univ q0) (Set.mem_univ q1)
    (sub_nonneg.mpr ht1) ht0 (by ring)
  have hp := concaveOn_pressureOfCons.2
    (by simpa [densityOfCons_apply] using heps.trans_le h0.1)
    (by simpa [densityOfCons_apply] using heps.trans_le h1.1)
    (sub_nonneg.mpr ht1) ht0 (by ring)
  have hk := concaveOn_kurtosisOfCons.2
    ⟨by simpa [densityOfCons_apply] using heps.trans_le h0.1, heps.trans_le h0.2.1⟩
    ⟨by simpa [densityOfCons_apply] using heps.trans_le h1.1, heps.trans_le h1.2.1⟩
    (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul] at hρ hp hk
  exact ⟨by nlinarith [h0.1, h1.1], by nlinarith [h0.2.1, h1.2.1], by nlinarith [h0.2.2, h1.2.2]⟩

private lemma limiterIIStep2_corner_rho_p {eps μ : ℝ} (heps : 0 < eps)
    {qRus qCorner qCorner' : Fin 5 → ℝ}
    (hρ : eps ≤ densityOfCons qRus) (hp : eps ≤ pressureOfCons qRus)
    (hρc : eps ≤ densityOfCons qCorner)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hμ_rat : μ ≤ dampingRatio (pressureOfCons qRus)
      (pressureOfCons qCorner) eps)
    (hcomb : qCorner' = (1 - μ) • qRus + μ • qCorner)
    (hρ_out : eps ≤ densityOfCons qCorner') :
    eps ≤ densityOfCons qCorner' ∧ eps ≤ pressureOfCons qCorner' := by
  subst hcomb
  have hconc := concaveOn_pressureOfCons.2
    (by simpa [densityOfCons_apply] using heps.trans_le hρ)
    (by simpa [densityOfCons_apply] using heps.trans_le hρc)
    (sub_nonneg.mpr hμ1) hμ0 (by ring)
  simp only [smul_eq_mul] at hconc
  exact ⟨hρ_out, (convex_combo_ge_of_le_dampingRatio hp le_rfl hμ0 hμ_rat).trans hconc⟩

private lemma limiterIIStep3_corner_bounds {eps μ : ℝ} (heps : 0 < eps)
    {qRus qCorner : Fin 5 → ℝ}
    (hρ : eps ≤ densityOfCons qRus) (hp : eps ≤ pressureOfCons qRus)
    (hk : eps ≤ kurtosisOfCons qRus)
    (hρc : eps ≤ densityOfCons qCorner) (hpc : eps ≤ pressureOfCons qCorner)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hμ_rat : μ ≤ dampingRatio (kurtosisOfCons qRus)
      (kurtosisOfCons qCorner) eps) :
    let q := (1 - μ) • qRus + μ • qCorner
    eps ≤ densityOfCons q ∧ eps ≤ pressureOfCons q ∧ eps ≤ kurtosisOfCons q := by
  have hρl := concaveOn_densityOfCons.2 (Set.mem_univ qRus) (Set.mem_univ qCorner)
    (sub_nonneg.mpr hμ1) hμ0 (by ring)
  have hpl := concaveOn_pressureOfCons.2
    (by simpa [densityOfCons_apply] using heps.trans_le hρ)
    (by simpa [densityOfCons_apply] using heps.trans_le hρc)
    (sub_nonneg.mpr hμ1) hμ0 (by ring)
  have hkl := concaveOn_kurtosisOfCons.2
    ⟨by simpa [densityOfCons_apply] using heps.trans_le hρ, heps.trans_le hp⟩
    ⟨by simpa [densityOfCons_apply] using heps.trans_le hρc, heps.trans_le hpc⟩
    (sub_nonneg.mpr hμ1) hμ0 (by ring)
  simp only [smul_eq_mul] at hρl hpl hkl
  exact ⟨by nlinarith, by nlinarith,
    (convex_combo_ge_of_le_dampingRatio hk le_rfl hμ0 hμ_rat).trans hkl⟩

private lemma limiterIICellBounds_corners {dt dx eps : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (heps : 0 < eps) (qRus ΔF_L ΔF_R : Fin 5 → ℝ)
    (hρ : eps ≤ densityOfCons qRus) (hp : eps ≤ pressureOfCons qRus)
    (hk : eps ≤ kurtosisOfCons qRus) :
    0 ≤ (limiterIICellBounds dt dx eps qRus ΔF_L ΔF_R).1 ∧
    (limiterIICellBounds dt dx eps qRus ΔF_L ΔF_R).1 ≤ 1 ∧
    0 ≤ (limiterIICellBounds dt dx eps qRus ΔF_L ΔF_R).2 ∧
    (limiterIICellBounds dt dx eps qRus ΔF_L ΔF_R).2 ≤ 1 ∧
    (∀ p ∈ ({(0, 0), ((limiterIICellBounds dt dx eps qRus ΔF_L ΔF_R).1, 0),
        (0, (limiterIICellBounds dt dx eps qRus ΔF_L ΔF_R).2),
        limiterIICellBounds dt dx eps qRus ΔF_L ΔF_R} : Set (ℝ × ℝ)),
      let q := blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R p.1 p.2
      eps ≤ densityOfCons q ∧ eps ≤ pressureOfCons q ∧ eps ≤ kurtosisOfCons q) := by
  set Λ₁ := limiterIIStep1 dt dx eps qRus ΔF_L ΔF_R
  set Λ₂ := limiterIIStep2 dt dx eps qRus ΔF_L ΔF_R Λ₁
  set Λ₃ := limiterIIStep3 dt dx eps qRus ΔF_L ΔF_R Λ₂
  have hΛ₁_Icc := limiterIIStep1_mem_Icc dt dx eps qRus ΔF_L ΔF_R
  set μp := min (dampingRatio (pressureOfCons qRus)
      (pressureOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ₁.1 Λ₁.2)) eps)
    (min (dampingRatio (pressureOfCons qRus)
      (pressureOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ₁.1 0)) eps)
      (dampingRatio (pressureOfCons qRus)
        (pressureOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R 0 Λ₁.2)) eps))
  have hμp0 : 0 ≤ μp := le_min (dampingRatio_mem_Icc _ _ _).1
    (le_min (dampingRatio_mem_Icc _ _ _).1 (dampingRatio_mem_Icc _ _ _).1)
  have hμp1 : μp ≤ 1 := (min_le_left _ _).trans (dampingRatio_mem_Icc _ _ _).2
  have hΛ₂_eq : Λ₂ = (μp * Λ₁.1, μp * Λ₁.2) := by
    dsimp only [Λ₂]; rw [limiterIIStep2_def]
  have hΛ₂_nn : 0 ≤ Λ₂.1 ∧ 0 ≤ Λ₂.2 := by
    rw [hΛ₂_eq]; exact ⟨mul_nonneg hμp0 hΛ₁_Icc.1.1, mul_nonneg hμp0 hΛ₁_Icc.2.1⟩
  have hΛ₂_le_Λ₁ : Λ₂.1 ≤ Λ₁.1 ∧ Λ₂.2 ≤ Λ₁.2 := by
    rw [hΛ₂_eq]; exact ⟨mul_le_of_le_one_left hΛ₁_Icc.1.1 hμp1,
      mul_le_of_le_one_left hΛ₁_Icc.2.1 hμp1⟩
  have hΛ₂_le_one : Λ₂.1 ≤ 1 ∧ Λ₂.2 ≤ 1 :=
    ⟨hΛ₂_le_Λ₁.1.trans hΛ₁_Icc.1.2, hΛ₂_le_Λ₁.2.trans hΛ₁_Icc.2.2⟩
  have h1_rho : ∀ a b, 0 ≤ a → a ≤ Λ₁.1 → 0 ≤ b → b ≤ Λ₁.2 →
      eps ≤ densityOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R a b) :=
    fun _ _ ha0 ha1 hb0 hb1 ↦ limiterIIStep1_density_lower hdt hdx qRus ΔF_L ΔF_R hρ ha0 ha1 hb0 hb1
  have h2_11 : eps ≤ densityOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ₂.1 Λ₂.2) ∧
      eps ≤ pressureOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ₂.1 Λ₂.2) := by
    have hρμ := h1_rho Λ₂.1 Λ₂.2 hΛ₂_nn.1 hΛ₂_le_Λ₁.1 hΛ₂_nn.2 hΛ₂_le_Λ₁.2
    rw [hΛ₂_eq] at hρμ ⊢
    exact limiterIIStep2_corner_rho_p heps hρ hp
      (h1_rho Λ₁.1 Λ₁.2 hΛ₁_Icc.1.1 le_rfl hΛ₁_Icc.2.1 le_rfl) hμp0 hμp1 (min_le_left _ _)
      (blendedCellAvgUpdate_smul dt dx qRus ΔF_L ΔF_R μp Λ₁.1 Λ₁.2) hρμ
  have h2_10 : eps ≤ densityOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ₂.1 0) ∧
      eps ≤ pressureOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ₂.1 0) := by
    have hρμ := h1_rho Λ₂.1 0 hΛ₂_nn.1 hΛ₂_le_Λ₁.1 le_rfl hΛ₁_Icc.2.1
    rw [hΛ₂_eq] at hρμ ⊢
    rw [show (0 : ℝ) = μp * 0 from (mul_zero μp).symm] at hρμ ⊢
    exact limiterIIStep2_corner_rho_p heps hρ hp
      (h1_rho Λ₁.1 0 hΛ₁_Icc.1.1 le_rfl le_rfl hΛ₁_Icc.2.1) hμp0 hμp1
      ((min_le_right _ _).trans (min_le_left _ _))
      (blendedCellAvgUpdate_smul dt dx qRus ΔF_L ΔF_R μp Λ₁.1 0) hρμ
  have h2_01 : eps ≤ densityOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R 0 Λ₂.2) ∧
      eps ≤ pressureOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R 0 Λ₂.2) := by
    have hρμ := h1_rho 0 Λ₂.2 le_rfl hΛ₁_Icc.1.1 hΛ₂_nn.2 hΛ₂_le_Λ₁.2
    rw [hΛ₂_eq] at hρμ ⊢
    rw [show (0 : ℝ) = μp * 0 from (mul_zero μp).symm] at hρμ ⊢
    exact limiterIIStep2_corner_rho_p heps hρ hp
      (h1_rho 0 Λ₁.2 le_rfl hΛ₁_Icc.1.1 hΛ₁_Icc.2.1 le_rfl) hμp0 hμp1
      ((min_le_right _ _).trans (min_le_right _ _))
      (blendedCellAvgUpdate_smul dt dx qRus ΔF_L ΔF_R μp 0 Λ₁.2) hρμ
  set μk := min (dampingRatio (kurtosisOfCons qRus)
      (kurtosisOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ₂.1 Λ₂.2)) eps)
    (min (dampingRatio (kurtosisOfCons qRus)
      (kurtosisOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ₂.1 0)) eps)
      (dampingRatio (kurtosisOfCons qRus)
        (kurtosisOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R 0 Λ₂.2)) eps))
  have hμk0 : 0 ≤ μk := le_min (dampingRatio_mem_Icc _ _ _).1
    (le_min (dampingRatio_mem_Icc _ _ _).1 (dampingRatio_mem_Icc _ _ _).1)
  have hμk1 : μk ≤ 1 := (min_le_left _ _).trans (dampingRatio_mem_Icc _ _ _).2
  have hΛ₃_eq : Λ₃ = (μk * Λ₂.1, μk * Λ₂.2) := by
    dsimp only [Λ₃]; rw [limiterIIStep3_def]
  have hΛ₃_nn : 0 ≤ Λ₃.1 ∧ 0 ≤ Λ₃.2 := by
    rw [hΛ₃_eq]; exact ⟨mul_nonneg hμk0 hΛ₂_nn.1, mul_nonneg hμk0 hΛ₂_nn.2⟩
  have hΛ₃_le_one : Λ₃.1 ≤ 1 ∧ Λ₃.2 ≤ 1 := by
    rw [hΛ₃_eq]; exact ⟨(mul_le_of_le_one_left hΛ₂_nn.1 hμk1).trans hΛ₂_le_one.1,
      (mul_le_of_le_one_left hΛ₂_nn.2 hμk1).trans hΛ₂_le_one.2⟩
  change 0 ≤ Λ₃.1 ∧ Λ₃.1 ≤ 1 ∧ 0 ≤ Λ₃.2 ∧ Λ₃.2 ≤ 1 ∧
    ∀ p ∈ ({(0, 0), (Λ₃.1, 0), (0, Λ₃.2), Λ₃} : Set (ℝ × ℝ)),
      let q := blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R p.1 p.2
      eps ≤ densityOfCons q ∧ eps ≤ pressureOfCons q ∧ eps ≤ kurtosisOfCons q
  refine ⟨hΛ₃_nn.1, hΛ₃_le_one.1, hΛ₃_nn.2, hΛ₃_le_one.2, ?_⟩
  rintro ⟨a, b⟩ (h | h | h | h)
  · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
    have h0 : blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R 0 0 = qRus := by
      ext j; simp [blendedCellAvgUpdate_apply]
    rw [h0]; exact ⟨hρ, hp, hk⟩
  · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
    rw [hΛ₃_eq, show (0 : ℝ) = μk * 0 from (mul_zero μk).symm, blendedCellAvgUpdate_smul]
    exact limiterIIStep3_corner_bounds heps hρ hp hk h2_10.1 h2_10.2 hμk0 hμk1
      ((min_le_right _ _).trans (min_le_left _ _))
  · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
    rw [hΛ₃_eq, show (0 : ℝ) = μk * 0 from (mul_zero μk).symm, blendedCellAvgUpdate_smul]
    exact limiterIIStep3_corner_bounds heps hρ hp hk h2_01.1 h2_01.2 hμk0 hμk1
      ((min_le_right _ _).trans (min_le_right _ _))
  · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
    rw [hΛ₃_eq, blendedCellAvgUpdate_smul]
    exact limiterIIStep3_corner_bounds heps hρ hp hk h2_11.1 h2_11.2 hμk0 hμk1 (min_le_left _ _)

/-- **Main Limiter II positivity-preservation theorem**: if `0 < eps`, `0 < dt`, `0 < dx`, and
the Rusanov cell average `qRus` has `ρ, p, k ≥ eps`, then for ANY `(θ_L, θ_R)` satisfying
`0 ≤ θ_L ≤ (limiterIICellBounds dt dx eps qRus ΔF_L ΔF_R).1` and
`0 ≤ θ_R ≤ (limiterIICellBounds dt dx eps qRus ΔF_L ΔF_R).2`, the blended cell average
`blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R θ_L θ_R` satisfies `ρ, p, k ≥ eps` and
`IsRealizableCons`. -/
theorem limiterII_positivity_preserving {dt dx eps : ℝ}
    (hdt : 0 < dt) (hdx : 0 < dx) (heps : 0 < eps)
    {qRus ΔF_L ΔF_R : Fin 5 → ℝ}
    (hρ : eps ≤ densityOfCons qRus) (hp : eps ≤ pressureOfCons qRus)
    (hk : eps ≤ kurtosisOfCons qRus)
    {θ_L θ_R : ℝ}
    (hL0 : 0 ≤ θ_L) (hL1 : θ_L ≤ (limiterIICellBounds dt dx eps qRus ΔF_L ΔF_R).1)
    (hR0 : 0 ≤ θ_R) (hR1 : θ_R ≤ (limiterIICellBounds dt dx eps qRus ΔF_L ΔF_R).2) :
    let q := blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R θ_L θ_R
    eps ≤ densityOfCons q ∧ eps ≤ pressureOfCons q ∧ eps ≤ kurtosisOfCons q ∧
      IsRealizableCons q := by
  obtain ⟨hΛ1_nn, -, hΛ2_nn, -, hcorners⟩ :=
    limiterIICellBounds_corners hdt hdx heps qRus ΔF_L ΔF_R hρ hp hk
  set Λ := limiterIICellBounds dt dx eps qRus ΔF_L ΔF_R
  have h00 := hcorners (0, 0) (by simp)
  have h10 := hcorners (Λ.1, 0) (by simp)
  have h01 := hcorners (0, Λ.2) (by simp)
  have h11 := hcorners Λ (by simp)
  set u := if Λ.1 = 0 then 0 else θ_L / Λ.1
  set v := if Λ.2 = 0 then 0 else θ_R / Λ.2
  have hu0 : 0 ≤ u := by
    dsimp only [u]; split_ifs
    · exact le_rfl
    · exact div_nonneg hL0 hΛ1_nn
  have hu1 : u ≤ 1 := by
    dsimp only [u]; split_ifs with h0
    · exact zero_le_one
    · exact (div_le_one (lt_of_le_of_ne hΛ1_nn (Ne.symm h0))).mpr hL1
  have hv0 : 0 ≤ v := by
    dsimp only [v]; split_ifs
    · exact le_rfl
    · exact div_nonneg hR0 hΛ2_nn
  have hv1 : v ≤ 1 := by
    dsimp only [v]; split_ifs with h0
    · exact zero_le_one
    · exact (div_le_one (lt_of_le_of_ne hΛ2_nn (Ne.symm h0))).mpr hR1
  have hu_mul : u * Λ.1 = θ_L := by
    dsimp only [u]; split_ifs with h0
    · linarith [show Λ.1 = 0 from h0]
    · exact div_mul_cancel₀ θ_L h0
  have hv_mul : v * Λ.2 = θ_R := by
    dsimp only [v]; split_ifs with h0
    · linarith [show Λ.2 = 0 from h0]
    · exact div_mul_cancel₀ θ_R h0
  have hL0_b : eps ≤ densityOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R θ_L 0) ∧
      eps ≤ pressureOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R θ_L 0) ∧
      eps ≤ kurtosisOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R θ_L 0) := by
    rw [← hu_mul, blendedCellAvgUpdate_convex_in_left]
    exact two_point_concave_bounds heps hu0 hu1 h00 h10
  have hL1_b : eps ≤ densityOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R θ_L Λ.2) ∧
      eps ≤ pressureOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R θ_L Λ.2) ∧
      eps ≤ kurtosisOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R θ_L Λ.2) := by
    rw [← hu_mul, blendedCellAvgUpdate_convex_in_left]
    exact two_point_concave_bounds heps hu0 hu1 h01 h11
  have hfinal : eps ≤ densityOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R θ_L θ_R) ∧
      eps ≤ pressureOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R θ_L θ_R) ∧
      eps ≤ kurtosisOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R θ_L θ_R) := by
    rw [← hv_mul, blendedCellAvgUpdate_convex_in_right]
    exact two_point_concave_bounds heps hv0 hv1 hL0_b hL1_b
  exact ⟨hfinal.1, hfinal.2.1, hfinal.2.2, (isRealizableCons_iff _).mpr
    ⟨heps.trans_le hfinal.1, heps.trans_le hfinal.2.1, heps.trans_le hfinal.2.2⟩⟩

/-- Periodic mesh corollary after Step 4 interface minimization (`limiterIIStep4`). -/
theorem limiterIIStep4_positivity_preserving {M_elem : ℕ} [NeZero M_elem]
    {dt dx eps : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (heps : 0 < eps)
    {qRus ΔF : Fin M_elem → Fin 5 → ℝ}
    (hρ : ∀ i, eps ≤ densityOfCons (qRus i))
    (hp : ∀ i, eps ≤ pressureOfCons (qRus i))
    (hk : ∀ i, eps ≤ kurtosisOfCons (qRus i)) (i : Fin M_elem) :
    let Λ := fun j ↦ limiterIICellBounds dt dx eps (qRus j) (ΔF (j - 1)) (ΔF j)
    let θ := limiterIIStep4 Λ
    IsRealizableCons (blendedCellAvgUpdate dt dx (qRus i) (ΔF (i - 1)) (ΔF i)
      (θ (i - 1)) (θ i)) := by
  intro Λ θ
  have hnn : ∀ j, 0 ≤ (Λ j).1 ∧ 0 ≤ (Λ j).2 := fun j ↦ by
    obtain ⟨h1, -, h2, -, -⟩ :=
      limiterIICellBounds_corners hdt hdx heps (qRus j) (ΔF (j - 1)) (ΔF j) (hρ j) (hp j) (hk j)
    exact ⟨h1, h2⟩
  have hθL0 : 0 ≤ θ (i - 1) := le_min (hnn (i - 1)).2 (by rw [sub_add_cancel]; exact (hnn i).1)
  have hθR0 : 0 ≤ θ i := le_min (hnn i).2 (hnn (i + 1)).1
  exact (limiterII_positivity_preserving hdt hdx heps (hρ i) (hp i) (hk i)
    hθL0 (limiterIIStep4_le_left Λ i) hθR0 (limiterIIStep4_le_right Λ i)).2.2.2

/-- Non-constant intended-domain non-vacuity witness for `limiterII_positivity_preserving`:
a genuine non-Maxwellian Rusanov update (`heatFluxOfCons ≠ 0`) with nontrivial high-order flux
differences `ΔF_L, ΔF_R` where Limiter II produces `0 < Λ_L < 1` and `IsRealizableCons`. -/
theorem limiterII_nonvacuous :
    ∃ (dt dx eps : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ),
      0 < dt ∧ 0 < dx ∧ 0 < eps ∧
      heatFluxOfCons qRus ≠ 0 ∧ ΔF_L ≠ 0 ∧ ΔF_R ≠ 0 ∧
      eps ≤ densityOfCons qRus ∧ eps ≤ pressureOfCons qRus ∧ eps ≤ kurtosisOfCons qRus ∧
      let Λ := limiterIICellBounds dt dx eps qRus ΔF_L ΔF_R
      0 < Λ.1 ∧ Λ.1 < 1 ∧ 0 < Λ.2 ∧ Λ.2 ≤ 1 ∧
      IsRealizableCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ.1 Λ.2) := by
  let qRus : Fin 5 → ℝ := primToCons ![1, 0, 1, 1 / 2, 10]
  let ΔF_L : Fin 5 → ℝ := ![-2, 0, 0, 0, 0]
  let ΔF_R : Fin 5 → ℝ := ![0, 0, 1 / 4, 0, 0]
  have hρ : (1 / 10 : ℝ) ≤ densityOfCons qRus := by
    simp [qRus, densityOfCons_apply, primToCons_apply]; norm_num
  have hp : (1 / 10 : ℝ) ≤ pressureOfCons qRus := by
    simp [qRus, pressureOfCons_apply, primToCons_apply]; norm_num
  have hk : (1 / 10 : ℝ) ≤ kurtosisOfCons qRus := by
    simp [qRus, kurtosisOfCons_apply, primToCons_apply]; norm_num
  have hh : heatFluxOfCons qRus ≠ 0 := by
    simp [qRus, heatFluxOfCons_apply, primToCons_apply]
  have hΔL : ΔF_L ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [ΔF_L] at this
  have hΔR : ΔF_R ≠ 0 := fun h ↦ by have := congrFun h 2; norm_num [ΔF_R] at this
  have hΛ₁ : limiterIIStep1 1 1 (1 / 10) qRus ΔF_L ΔF_R = (9 / 20, 1) := by
    simp [limiterIIStep1, qRus, ΔF_L, ΔF_R, densityOfCons_apply, primToCons_apply]
    norm_num
  have hΛ₃ : limiterIICellBounds 1 1 (1 / 10) qRus ΔF_L ΔF_R = (9 / 20, 1) := by
    set Λ₁ := limiterIIStep1 1 1 (1 / 10) qRus ΔF_L ΔF_R
    have hp_rus : pressureOfCons qRus = 1 := by
      simp [qRus, pressureOfCons_apply, primToCons_apply]
    have hp11 : pressureOfCons (blendedCellAvgUpdate 1 1 qRus ΔF_L ΔF_R Λ₁.1 Λ₁.2) = 3 / 4 := by
      rw [hΛ₁]; simp [qRus, ΔF_L, ΔF_R, blendedCellAvgUpdate_apply, pressureOfCons_apply,
        primToCons_apply]; norm_num
    have hp10 : pressureOfCons (blendedCellAvgUpdate 1 1 qRus ΔF_L ΔF_R Λ₁.1 0) = 1 := by
      rw [hΛ₁]; simp [qRus, ΔF_L, ΔF_R, blendedCellAvgUpdate_apply, pressureOfCons_apply,
        primToCons_apply]
    have hp01 : pressureOfCons (blendedCellAvgUpdate 1 1 qRus ΔF_L ΔF_R 0 Λ₁.2) = 3 / 4 := by
      rw [hΛ₁]; simp [qRus, ΔF_L, ΔF_R, blendedCellAvgUpdate_apply, pressureOfCons_apply,
        primToCons_apply]; norm_num
    have hΛ₂ : limiterIIStep2 1 1 (1 / 10) qRus ΔF_L ΔF_R Λ₁ = (9 / 20, 1) := by
      rw [limiterIIStep2_def, hp_rus, hp11, hp10, hp01, hΛ₁]
      simp only [dampingRatio_def]; norm_num
    have hk_rus : kurtosisOfCons qRus = 10 := by
      simp [qRus, kurtosisOfCons_apply, primToCons_apply]
    have hk11 : kurtosisOfCons (blendedCellAvgUpdate 1 1 qRus ΔF_L ΔF_R (9 / 20) 1) =
        127 / 24 := by
      simp [qRus, ΔF_L, ΔF_R, blendedCellAvgUpdate_apply, kurtosisOfCons_apply,
        primToCons_apply]; norm_num
    have hk10 : kurtosisOfCons (blendedCellAvgUpdate 1 1 qRus ΔF_L ΔF_R (9 / 20) 0) = 1 := by
      simp [qRus, ΔF_L, ΔF_R, blendedCellAvgUpdate_apply, kurtosisOfCons_apply,
        primToCons_apply]; norm_num
    have hk01 : kurtosisOfCons (blendedCellAvgUpdate 1 1 qRus ΔF_L ΔF_R 0 1) = 497 / 48 := by
      simp [qRus, ΔF_L, ΔF_R, blendedCellAvgUpdate_apply, kurtosisOfCons_apply,
        primToCons_apply]; norm_num
    rw [limiterIICellBounds_def]
    change limiterIIStep3 1 1 (1 / 10) qRus ΔF_L ΔF_R
      (limiterIIStep2 1 1 (1 / 10) qRus ΔF_L ΔF_R Λ₁) = (9 / 20, 1)
    rw [hΛ₂, limiterIIStep3_def, hk_rus, hk11, hk10, hk01]
    simp only [dampingRatio_def]; norm_num
  have hbounds : 0 < (limiterIICellBounds 1 1 (1 / 10) qRus ΔF_L ΔF_R).1 ∧
      (limiterIICellBounds 1 1 (1 / 10) qRus ΔF_L ΔF_R).1 < 1 ∧
      0 < (limiterIICellBounds 1 1 (1 / 10) qRus ΔF_L ΔF_R).2 ∧
      (limiterIICellBounds 1 1 (1 / 10) qRus ΔF_L ΔF_R).2 ≤ 1 := by
    rw [hΛ₃]; norm_num
  have hreal := (limiterII_positivity_preserving one_pos one_pos (by norm_num : (0 : ℝ) < 1 / 10)
    hρ hp hk hbounds.1.le le_rfl hbounds.2.2.1.le le_rfl).2.2.2
  exact ⟨1, 1, 1 / 10, qRus, ΔF_L, ΔF_R, one_pos, one_pos, by norm_num, hh, hΔL, hΔR,
    hρ, hp, hk, hbounds.1, hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2, hreal⟩

/-- Literal Step 1 formula from `limiters.tex:306-324` with reversed sign conditions
`ΔF_R 0 < 0` vs `ΔF_R 0 > 0`. -/
noncomputable def limiterIIStep1Buggy (dt dx eps : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ) : ℝ × ℝ :=
  let Γ := (dx / dt) * (densityOfCons qRus - eps)
  if ΔF_L 0 < 0 ∧ ΔF_R 0 < 0 then
    let Λ := min 1 (Γ / (|ΔF_L 0| + |ΔF_R 0|))
    (Λ, Λ)
  else if ΔF_L 0 < 0 ∧ 0 < ΔF_R 0 then
    (min 1 (Γ / |ΔF_L 0|), 1)
  else if ΔF_R 0 < 0 ∧ 0 < ΔF_L 0 then
    (1, min 1 (Γ / |ΔF_R 0|))
  else (1, 1)

/-- Literal Steps 2–3 formula from `limiters.tex:338,351,365,401,414,428` evaluating `Q*` on
`Q_i^n` and `F^{n+1/2}` instead of `Q_i^{Rus}` and `ΔF`. -/
noncomputable def limiterIISteps23Buggy (dt dx eps : ℝ) (qN qRus F_L F_R : Fin 5 → ℝ)
    (Λ : ℝ × ℝ) : ℝ × ℝ :=
  let pRus := pressureOfCons qRus
  let p11 := pressureOfCons (blendedCellAvgUpdate dt dx qN F_L F_R Λ.1 Λ.2)
  let p10 := pressureOfCons (blendedCellAvgUpdate dt dx qN F_L F_R Λ.1 0)
  let p01 := pressureOfCons (blendedCellAvgUpdate dt dx qN F_L F_R 0 Λ.2)
  let μp := min (dampingRatio pRus p11 eps)
    (min (dampingRatio pRus p10 eps) (dampingRatio pRus p01 eps))
  let Λ₂ := (μp * Λ.1, μp * Λ.2)
  let kRus := kurtosisOfCons qRus
  let k11 := kurtosisOfCons (blendedCellAvgUpdate dt dx qN F_L F_R Λ₂.1 Λ₂.2)
  let k10 := kurtosisOfCons (blendedCellAvgUpdate dt dx qN F_L F_R Λ₂.1 0)
  let k01 := kurtosisOfCons (blendedCellAvgUpdate dt dx qN F_L F_R 0 Λ₂.2)
  let μk := min (dampingRatio kRus k11 eps)
    (min (dampingRatio kRus k10 eps) (dampingRatio kRus k01 eps))
  (μk * Λ₂.1, μk * Λ₂.2)

/-- Literal Part 3C formula from `limiters.tex:437` using `(pRus - eps) / (kRus - k*)` instead
of `(kRus - eps) / (kRus - k*)`. -/
noncomputable def limiterIIStep3Buggy3C (dt dx eps : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ)
    (Λ : ℝ × ℝ) : ℝ × ℝ :=
  let kRus := kurtosisOfCons qRus
  let k11 := kurtosisOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ.1 Λ.2)
  let k10 := kurtosisOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R Λ.1 0)
  let k01 := kurtosisOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R 0 Λ.2)
  let μ11 := if eps ≤ k11 then 1 else dampingRatio kRus k11 eps
  let μ10 := if eps ≤ k10 then 1 else dampingRatio kRus k10 eps
  let μ01 := if eps ≤ k01 then 1 else (pressureOfCons qRus - eps) / (kRus - k01)
  let μ := min μ11 (min μ10 μ01)
  (μ * Λ.1, μ * Λ.2)

/-- Erratum 1 disproof (`limiters.tex:306-324`): when `ΔF_R 0 > 0` and `ΔF_L 0 < 0` on
realizable Rusanov data satisfying CFL, literal `limiterIIStep1Buggy` outputs `Λ_R = 1` and
produces negative density `ρ^{n+1} = -11 / 10 < 0`. -/
theorem counterexample_limiterII_step1_buggy :
    ∃ (dt dx eps : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ),
      0 < dt ∧ 0 < dx ∧ 0 < eps ∧ IsRealizableCons qRus ∧
      (dt / dx) * hyqmomSpectralRadius qRus < 1 ∧
      qRus = rusanovCellAvgUpdate dt dx (hyqmomSpectralRadius qRus)
        (hyqmomSpectralRadius qRus) qRus qRus qRus ∧
      ΔF_L 0 < 0 ∧ 0 < ΔF_R 0 ∧
      limiterIIStep1Buggy dt dx eps qRus ΔF_L ΔF_R = (1, 1) ∧
      densityOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R 1 1) = -11 / 10 ∧
      ¬ IsRealizableCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R 1 1) := by
  let qRus : Fin 5 → ℝ := ![1, 0, 1, 0, 2]
  let ΔF_L : Fin 5 → ℝ := ![-1, 0, 0, 0, 0]
  let ΔF_R : Fin 5 → ℝ := ![20, 0, 0, 0, 0]
  have hq_real : IsRealizableCons qRus := by
    rw [isRealizableCons_iff]; simp [qRus, densityOfCons_apply, pressureOfCons_apply,
      kurtosisOfCons_apply]; norm_num
  have hsr_lt : hyqmomSpectralRadius qRus < 10 := by
    have ha : hyqmomEigA (consToPrim qRus) ≤ 6 := by
      simp [hyqmomEigA_def, qRus, consToPrim_apply]; norm_num
    have hb : hyqmomEigB (consToPrim qRus) < 4 := by
      rw [hyqmomEigB_def, Real.sqrt_lt' (by norm_num)]
      simp [qRus, consToPrim_apply]; norm_num
    have hr : Real.sqrt (hyqmomEigA (consToPrim qRus) + hyqmomEigB (consToPrim qRus)) < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    rw [hyqmomSpectralRadius_eq]
    have h0 : |velocityOfCons qRus + heatFluxOfCons qRus / (2 * pressureOfCons qRus)| = 0 := by
      simp [qRus, velocityOfCons_apply, heatFluxOfCons_apply]
    linarith
  have hcfl : ((1 / 10 : ℝ) / 1) * hyqmomSpectralRadius qRus < 1 := by linarith
  have hrus : qRus = rusanovCellAvgUpdate (1 / 10) 1 (hyqmomSpectralRadius qRus)
      (hyqmomSpectralRadius qRus) qRus qRus qRus := by
    ext j; simp [rusanovCellAvgUpdate_apply, rusanovStepStencil_apply, rusanovFlux_apply]
  have hbug : limiterIIStep1Buggy (1 / 10) 1 (1 / 10) qRus ΔF_L ΔF_R = (1, 1) := by
    simp only [limiterIIStep1Buggy, qRus, ΔF_L, ΔF_R, densityOfCons_apply, Matrix.cons_val_zero]
    norm_num
  have hneg : densityOfCons (blendedCellAvgUpdate (1 / 10) 1 qRus ΔF_L ΔF_R 1 1) = -11 / 10 := by
    simp [blendedCellAvgUpdate_apply, densityOfCons_apply, qRus, ΔF_L, ΔF_R]; norm_num
  have hnot : ¬ IsRealizableCons (blendedCellAvgUpdate (1 / 10) 1 qRus ΔF_L ΔF_R 1 1) :=
    fun h ↦ by linarith [hneg, (isRealizableCons_iff _).mp h |>.1]
  exact ⟨1 / 10, 1, 1 / 10, qRus, ΔF_L, ΔF_R, by norm_num, one_pos, by norm_num, hq_real,
    hcfl, hrus, by norm_num [ΔF_L], by norm_num [ΔF_R], hbug, hneg, hnot⟩

/-- Erratum 2 disproof (`limiters.tex:338,351,365,401,414,428`): evaluating Steps 2–3 on
`Q_i^n` and `F^{n+1/2}` instead of `Q_i^{Rus}` and `ΔF = F^{n+1/2} - F^{Rus}` outputs
`μ = 1` while `blendedCellAvgUpdate` at `(1, 0)` produces negative pressure `-1 / 20 < 0`. -/
theorem counterexample_limiterII_step2_step3_buggy :
    ∃ (dt dx eps : ℝ) (qN qRus F_L F_R FRus_L FRus_R : Fin 5 → ℝ),
      0 < dt ∧ 0 < dx ∧ 0 < eps ∧ IsRealizableCons qN ∧ IsRealizableCons qRus ∧
      qRus = rusanovCellAvgUpdate dt dx (hyqmomSpectralRadius qN)
        (hyqmomSpectralRadius qN) qN qN qN ∧
      FRus_L = rusanovFlux (hyqmomSpectralRadius qN) qN qN ∧
      FRus_R = rusanovFlux (hyqmomSpectralRadius qN) qN qN ∧
      limiterIIStep1 dt dx eps qRus (fluxDiff F_L FRus_L) (fluxDiff F_R FRus_R) = (1, 1) ∧
      limiterIISteps23Buggy dt dx eps qN qRus F_L F_R (1, 1) = (1, 1) ∧
      pressureOfCons (blendedCellAvgUpdate dt dx qRus
        (fluxDiff F_L FRus_L) (fluxDiff F_R FRus_R) 1 0) = -1 / 20 ∧
      ¬ IsRealizableCons (blendedCellAvgUpdate dt dx qRus
        (fluxDiff F_L FRus_L) (fluxDiff F_R FRus_R) 1 0) := by
  let qN : Fin 5 → ℝ := ![1, 0, 1, 0, 2]
  let lam := hyqmomSpectralRadius qN
  let FRus : Fin 5 → ℝ := rusanovFlux lam qN qN
  let qStar : Fin 5 → ℝ := primToCons ![1, -19 / 20, 3 / 20, 0, 1]
  let F_L : Fin 5 → ℝ := (10 : ℝ) • (qStar - qN)
  let F_R : Fin 5 → ℝ := 0
  have hqN : IsRealizableCons qN := by
    rw [isRealizableCons_iff]; simp [qN, densityOfCons_apply, pressureOfCons_apply,
      kurtosisOfCons_apply]; norm_num
  have hFRus : FRus = ![0, 1, 0, 2, 0] := by
    ext j; fin_cases j <;> simp [FRus, rusanovFlux_apply, hyqmomFlux_apply, hyqmomClosureM5Cons_def,
      hyqmomClosureM5Prim_def, qN, consToPrim_apply, fourthCentralOfPrim_apply] <;> norm_num
  have hrus : qN = rusanovCellAvgUpdate (1 / 10) 1 lam lam qN qN qN := by
    ext j; simp [rusanovCellAvgUpdate_apply, rusanovStepStencil_apply, rusanovFlux_apply]
  have hF_L0 : F_L 0 = 0 := by
    simp [F_L, qStar, qN, primToCons_def]
  have hF_R0 : F_R 0 = 0 := rfl
  have hstep1 : limiterIIStep1 (1 / 10) 1 (1 / 10) qN (fluxDiff F_L FRus) (fluxDiff F_R FRus) =
      (1, 1) := by
    simp [limiterIIStep1, fluxDiff_apply, hF_L0, hF_R0, hFRus]
  have hqStar_eval : blendedCellAvgUpdate (1 / 10) 1 qN F_L F_R 1 0 = qStar := by
    ext j; simp [blendedCellAvgUpdate_apply, F_L, F_R]
  have hq11_eval : blendedCellAvgUpdate (1 / 10) 1 qN F_L F_R 1 1 = qStar := by
    ext j; simp [blendedCellAvgUpdate_apply, F_L, F_R]
  have hq01_eval : blendedCellAvgUpdate (1 / 10) 1 qN F_L F_R 0 1 = qN := by
    ext j; simp [blendedCellAvgUpdate_apply, F_R]
  have hqStar_pk : pressureOfCons qStar = 3 / 20 ∧ kurtosisOfCons qStar = 1 := by
    have hcp := consToPrim_primToCons (α := ![1, -19 / 20, 3 / 20, 0, 1]) one_ne_zero (by norm_num)
    exact ⟨congrFun hcp 2, congrFun hcp 4⟩
  have hqN_pk : pressureOfCons qN = 1 ∧ kurtosisOfCons qN = 1 := by
    simp [qN, pressureOfCons_apply, kurtosisOfCons_apply]; norm_num
  have hbug : limiterIISteps23Buggy (1 / 10) 1 (1 / 10) qN qN F_L F_R (1, 1) = (1, 1) := by
    rw [limiterIISteps23Buggy]; dsimp only
    rw [hq11_eval, hqStar_eval, hq01_eval, hqN_pk.1, hqStar_pk.1]
    have hμp : min (dampingRatio 1 (3 / 20) (1 / 10))
        (min (dampingRatio 1 (3 / 20) (1 / 10)) (dampingRatio 1 1 (1 / 10))) = 1 := by
      simp only [dampingRatio_def]; norm_num
    simp only [hμp, one_mul, hq11_eval, hqStar_eval, hq01_eval, hqN_pk.2, hqStar_pk.2]
    simp only [dampingRatio_def]; norm_num
  have hp_neg : pressureOfCons (blendedCellAvgUpdate (1 / 10) 1 qN
      (fluxDiff F_L FRus) (fluxDiff F_R FRus) 1 0) = -1 / 20 := by
    have hsub : blendedCellAvgUpdate (1 / 10) 1 qN (fluxDiff F_L FRus) (fluxDiff F_R FRus) 1 0 =
        qStar - (1 / 10 : ℝ) • FRus := by
      ext j; simp [blendedCellAvgUpdate_apply, fluxDiff_apply, F_L, F_R]; ring
    rw [hsub, hFRus]
    simp [qStar, pressureOfCons_apply, primToCons_def]; norm_num
  have hnot : ¬ IsRealizableCons (blendedCellAvgUpdate (1 / 10) 1 qN
      (fluxDiff F_L FRus) (fluxDiff F_R FRus) 1 0) :=
    fun h ↦ by linarith [hp_neg, (isRealizableCons_iff _).mp h |>.2.1]
  exact ⟨1 / 10, 1, 1 / 10, qN, qN, F_L, F_R, FRus, FRus, by norm_num, one_pos, by norm_num,
    hqN, hqN, hrus, rfl, rfl, hstep1, hbug, hp_neg, hnot⟩

/-- Erratum 3 disproof (`limiters.tex:437`): literal Part 3C uses `(pRus - eps) / (kRus - k*)`,
outputting `μ₀₁ = 19 / 15 > 1` (and full `limiterIIStep3Buggy3C` outputs `(1, 1)`) when
`pRus > kRus > eps > 0` and `k* < eps`, leaving `(0, 1)` with negative kurtosis `-1 / 2 < 0`. -/
theorem counterexample_limiterII_step3C_typo :
    ∃ (dt dx eps : ℝ) (qRus ΔF_L ΔF_R : Fin 5 → ℝ),
      0 < dt ∧ 0 < dx ∧ 0 < eps ∧ IsRealizableCons qRus ∧
      eps < kurtosisOfCons qRus ∧ kurtosisOfCons qRus < pressureOfCons qRus ∧
      let k01 := kurtosisOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R 0 1)
      k01 < eps ∧
      1 < (pressureOfCons qRus - eps) / (kurtosisOfCons qRus - k01) ∧
      limiterIIStep3Buggy3C dt dx eps qRus ΔF_L ΔF_R (1, 1) = (1, 1) ∧
      kurtosisOfCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R 0 1) = -1 / 2 ∧
      ¬ IsRealizableCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R 0 1) := by
  let qRus : Fin 5 → ℝ := ![1, 0, 2, 0, 5]
  let ΔF_L : Fin 5 → ℝ := ![0, 0, 0, 0, 3 / 2]
  let ΔF_R : Fin 5 → ℝ := ![0, 0, 0, 0, 3 / 2]
  have hq : IsRealizableCons qRus := by
    rw [isRealizableCons_iff]; simp [qRus, densityOfCons_apply, pressureOfCons_apply,
      kurtosisOfCons_apply]; norm_num
  have hp_val : pressureOfCons qRus = 2 := by simp [qRus, pressureOfCons_apply]
  have hk_val : kurtosisOfCons qRus = 1 := by simp [qRus, kurtosisOfCons_apply]; norm_num
  have hk01 : kurtosisOfCons (blendedCellAvgUpdate 1 1 qRus ΔF_L ΔF_R 0 1) = -1 / 2 := by
    simp [blendedCellAvgUpdate_apply, kurtosisOfCons_apply, qRus, ΔF_L, ΔF_R]; norm_num
  have hk10 : kurtosisOfCons (blendedCellAvgUpdate 1 1 qRus ΔF_L ΔF_R 1 0) = 5 / 2 := by
    simp [blendedCellAvgUpdate_apply, kurtosisOfCons_apply, qRus, ΔF_L, ΔF_R]; norm_num
  have hk11 : kurtosisOfCons (blendedCellAvgUpdate 1 1 qRus ΔF_L ΔF_R 1 1) = 1 := by
    simp [blendedCellAvgUpdate_apply, kurtosisOfCons_apply, qRus, ΔF_L, ΔF_R]; norm_num
  have hbug : limiterIIStep3Buggy3C 1 1 (1 / 10) qRus ΔF_L ΔF_R (1, 1) = (1, 1) := by
    rw [limiterIIStep3Buggy3C]; dsimp only
    rw [hk11, hk10, hk01, hp_val, hk_val]
    norm_num
  have hnot : ¬ IsRealizableCons (blendedCellAvgUpdate 1 1 qRus ΔF_L ΔF_R 0 1) :=
    fun h ↦ by linarith [hk01, (isRealizableCons_iff _).mp h |>.2.2]
  refine ⟨1, 1, 1 / 10, qRus, ΔF_L, ΔF_R, one_pos, one_pos, by norm_num, hq,
    by rw [hk_val]; norm_num, by rw [hp_val, hk_val]; norm_num,
    by rw [hk01]; norm_num, by rw [hp_val, hk_val, hk01]; norm_num, hbug, hk01, hnot⟩

end LimiterII

end Papers.arxiv_2111_03709
