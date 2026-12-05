module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Beryl Musundi, "An Immuno-epidemiological Model Linking Between-host and Within-host Dynamics of
Cholera", arXiv:2105.12675 (2021-05-26), https://arxiv.org/abs/2105.12675. Original paper
copyright (c) 2021 Beryl Musundi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 /
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2105_12675.BetweenHostDefs
public import Papers.arxiv_2105_12675.WithinHostBifurcation

/-!
# Within-Host Bifurcation Thresholds, Slow System, and Between-Host Link

This module completes the numerical bifurcation-threshold verification from Section 2.3.1, the
singular-limit slow system and immune-activation threshold from Section 2.3.2, and the multiscale
coupling between the within-host parameters (`Cholera.WithinHostParams`) and the size-structured
between-host model (`Cholera.BetweenHostParams`) of `arXiv:2105.12675v1`:

1. **Numerical bifurcation thresholds on `Cholera.choleraSimParams` (Section 2.3.1)**:
   - Saddle-node threshold in `δ` at `W = 0.9`: exact value `(√10 / 2 - 0.5) / 0.9 ∈ (1.201, 1.202)`
     and uniqueness among `0 ≤ δ` (`Cholera.choleraSimParams_saddleNode_delta_exact`,
     `Cholera.choleraSimParams_saddleNode_delta_exists_unique`).
   - Hopf threshold in `δ` at `W = 0.9`: existence and uniqueness among `2 * 0.1 < 0.5 + 0.9 * δ`
     in `(0.5157, 0.5158)`, together with refutation on `[0.5158, ∞)`
     (`Cholera.choleraSimParams_hopf_delta_exists_unique`,
     `Cholera.choleraSimParams_hopf_delta_not_ge`).
   - Hopf threshold in `W` at `δ = 0.3`: existence and uniqueness among `2 * 0.1 < 0.5 + 0.3 * W`
     in `(1.547, 1.548)` (`Cholera.choleraSimParams_hopf_W_exists_unique`).
2. **Slow system `\label{10}` and immune-activation threshold (Section 2.3.2)**:
   - `Cholera.slowImmuneNullcline` (`W = κ P / c`) and `Cholera.withinHostSlowRHS`
     (`g(W) = κ P₁(W) - c W`) along the upper slow manifold.
   - Minimum pathogen threshold for immune activation: `slowManifoldW p 0 = -p.γ / p.δ < 0` and
     `0 < fastEndemicP p 0 (-1) ≤ P` (plus `p.γ * p.μ / (p.α * p.Λ) ≤ P`) whenever
     `0 ≤ slowManifoldW p P` (`Cholera.slowManifoldW_zero_neg`,
     `Cholera.pathogen_threshold_of_slowManifoldW_nonneg`).
   - Continuity and strict decrease of `Cholera.withinHostSlowRHS p` on `[0, ω₀_max]`
     (`Cholera.continuousOn_withinHostSlowRHS`, `Cholera.strictAntiOn_withinHostSlowRHS`).
3. **Multiscale link and benchmark (Section 2 → Section 3)**:
   - `Cholera.withinHostToBetweenHostParams` constructs `BetweenHostParams` with
     `P(ω) = fastEndemicP p ω 1` and `g(ω) = withinHostSlowRHS p ω`.
   - `Cholera.withinHostToBetweenHostParams_isAdmissible` establishes full admissibility on
     `[0, ω₀]`.
   - `Cholera.choleraMultiscaleParams` instantiates an admissible no-waning multiscale cholera
     benchmark directly from `Cholera.choleraSimParams` on `[0, 0.5]` with positive `R₀`.

## Main declarations

- `Cholera.choleraSimParams_saddleNode_delta_exact`,
  `Cholera.choleraSimParams_saddleNode_delta_iff`,
  `Cholera.choleraSimParams_saddleNode_delta_exists_unique`
- `Cholera.choleraSimParams_hopf_delta_exists_unique`,
  `Cholera.choleraSimParams_hopf_delta_not_ge`,
  `Cholera.choleraSimParams_hopf_W_exists_unique`
- `Cholera.slowImmuneNullcline`, `Cholera.slowImmuneNullcline_iff`,
  `Cholera.withinHostSlowRHS`, `Cholera.withinHostSlowRHS_slowManifoldW`,
  `Cholera.slowManifoldW_zero`, `Cholera.slowManifoldW_zero_neg`,
  `Cholera.fastEndemicP_zero_lower_pos`, `Cholera.slowManifoldW_nonneg_iff`,
  `Cholera.pathogen_threshold_of_slowManifoldW_nonneg`,
  `Cholera.continuousOn_withinHostSlowRHS`, `Cholera.strictAntiOn_withinHostSlowRHS`
- `Cholera.withinHostToBetweenHostParams`, `Cholera.withinHostToBetweenHostParams_isAdmissible`,
  `Cholera.withinHostToBetweenHostParams_isAdmissible_of_rhs_pos`,
  `Cholera.withinHostToBetweenHostParams_slowManifold_link`
- `Cholera.choleraMultiscaleParams`, `Cholera.choleraSimParams_withinHostSlowRHS_pos_on_Icc`,
  `Cholera.choleraMultiscaleParams_isAdmissible`,
  `Cholera.choleraMultiscaleParams_reproductionNumber_pos`

## Source correspondence

- Source paper: Beryl Musundi, *An Immuno-epidemiological Model Linking Between-host and
  Within-host Dynamics of Cholera*, `arXiv:2105.12675v1`, Section 2.3.
- Numerical bifurcation parameters (Section 2.3.1, lines 305–312):
  `Cholera.choleraSimParams_saddleNode_delta_exists_unique`,
  `Cholera.choleraSimParams_hopf_delta_exists_unique`,
  `Cholera.choleraSimParams_hopf_W_exists_unique`.
- Slow system `\label{10}`, immune nullcline `W = κ P / c`, minimum pathogen threshold, and immune
  growth rate `g(ω)` (Section 2.3.2, lines 313–337): `Cholera.slowImmuneNullcline`,
  `Cholera.withinHostSlowRHS`, `Cholera.pathogen_threshold_of_slowManifoldW_nonneg`,
  `Cholera.continuousOn_withinHostSlowRHS`, `Cholera.strictAntiOn_withinHostSlowRHS`. Note that
  the prose on line 336 writes `g(ω) = φ⁻¹(W) - c W` omitting the activation rate `κ` present in
  the slow equation `dW/dτ = κ P - c W` of System `\label{10}` (line 324);
  `Cholera.withinHostSlowRHS` follows `\label{10}` with `κ`.
- Within-host to between-host coupling (Section 2.3.2 → Section 3.1 `\label{3.1}`):
  `Cholera.withinHostToBetweenHostParams`, `Cholera.withinHostToBetweenHostParams_isAdmissible`,
  `Cholera.choleraMultiscaleParams`.

## Formalization Notes

- In Section 2.3.1 (line 305) of `arXiv:2105.12675v1`, the numerical simulation reports a Hopf
  bifurcation at `δ = 0.5158` (for `Λ = 1, μ = 0.1, α = 1, γ = 0.5, W = 0.9`), whereas the exact
  analytical Hopf root of `μ = Γ - Γ⁴ / (α Λ²)` with `Γ = γ + δ W > 2 μ` lies in `(0.5157, 0.5158)`
  (`Cholera.choleraSimParams_hopf_delta_exists_unique`), and no Hopf point occurs for `δ ≥ 0.5158`
  (`Cholera.choleraSimParams_hopf_delta_not_ge`).
- In Section 2.3.2 (line 336) of `arXiv:2105.12675v1`, the displayed formula
  `g(ω) = φ⁻¹(W) - c W` omits the factor `κ` from `dW/dτ = κ P - c W` in System `\label{10}`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2105_12675.Cholera

noncomputable section

/-! ## 1. Numerical Bifurcation Thresholds on `choleraSimParams` (Section 2.3.1) -/

private lemma choleraSimParams_with_delta_eq (δ : ℝ) :
    let p := { choleraSimParams with δ := δ }
    p.Λ = 1 ∧ p.μ = 0.1 ∧ p.α = 1 ∧ p.γ = 0.5 ∧ p.δ = δ := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · change choleraSimParams.Λ = 1; exact choleraSimParams_Λ
  · change choleraSimParams.μ = 0.1; exact choleraSimParams_μ
  · change choleraSimParams.α = 1; exact choleraSimParams_α
  · change choleraSimParams.γ = 0.5; exact choleraSimParams_γ

/-- The exact saddle-node value `(√10 / 2 - 0.5) / 0.9` lies in `(1.201, 1.202)` and makes
`fastDiscriminant { choleraSimParams with δ := δ } 0.9` vanish. -/
theorem choleraSimParams_saddleNode_delta_exact :
    (Real.sqrt 10 / 2 - 0.5) / 0.9 ∈ Ioo (1.201 : ℝ) 1.202 ∧
    fastDiscriminant { choleraSimParams with δ := (Real.sqrt 10 / 2 - 0.5) / 0.9 } 0.9 = 0 := by
  have hlo_sq : (3.1618 : ℝ) ^ 2 < 10 := by norm_num
  have hhi_sq : (10 : ℝ) < 3.1636 ^ 2 := by norm_num
  have hlo : (3.1618 : ℝ) < Real.sqrt 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.1618)]
    exact Real.sqrt_lt_sqrt (by norm_num) hlo_sq
  have hhi : Real.sqrt 10 < 3.1636 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.1636)]
    exact Real.sqrt_lt_sqrt (by norm_num) hhi_sq
  have hmem : (Real.sqrt 10 / 2 - 0.5) / 0.9 ∈ Ioo (1.201 : ℝ) 1.202 :=
    ⟨by rw [lt_div_iff₀ (by norm_num)]; linarith,
     by rw [div_lt_iff₀ (by norm_num)]; linarith⟩
  refine ⟨hmem, ?_⟩
  obtain ⟨hΛ, hμ, hα, hγ, hδ⟩ := choleraSimParams_with_delta_eq ((Real.sqrt 10 / 2 - 0.5) / 0.9)
  rw [fastDiscriminant_def, fastGamma_def, hΛ, hμ, hα, hγ, hδ]
  have hG : (0.5 : ℝ) + (Real.sqrt 10 / 2 - 0.5) / 0.9 * 0.9 = Real.sqrt 10 / 2 := by ring
  rw [hG, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Among nonnegative `δ ≥ 0`, `fastDiscriminant { choleraSimParams with δ := δ } 0.9 = 0` holds
iff `δ = (√10 / 2 - 0.5) / 0.9`. -/
theorem choleraSimParams_saddleNode_delta_iff {δ : ℝ} (hδ : 0 ≤ δ) :
    fastDiscriminant { choleraSimParams with δ := δ } 0.9 = 0 ↔
      δ = (Real.sqrt 10 / 2 - 0.5) / 0.9 := by
  obtain ⟨hΛ, hμ, hα, hγ, hδ_eq⟩ := choleraSimParams_with_delta_eq δ
  rw [fastDiscriminant_def, fastGamma_def, hΛ, hμ, hα, hγ, hδ_eq]
  have hpos : 0 ≤ (0.5 : ℝ) + δ * 0.9 := by linarith
  have hiff : (1 : ℝ) ^ 2 * 1 ^ 2 - 4 * 1 * 0.1 * (0.5 + δ * 0.9) ^ 2 = 0 ↔
      (0.5 + δ * 0.9) ^ 2 = (Real.sqrt 10 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    constructor <;> intro h <;> linarith
  rw [hiff, sq_eq_sq₀ hpos (by positivity), eq_div_iff (by norm_num : (0.9 : ℝ) ≠ 0)]
  constructor <;> intro h <;> linarith

/-- **Saddle-node threshold in `δ` at `W = 0.9`**: there is a unique nonnegative `δ` making
`fastDiscriminant { choleraSimParams with δ := δ } 0.9` vanish, and it lies in `(1.201, 1.202)`. -/
theorem choleraSimParams_saddleNode_delta_exists_unique :
    (∃ δ ∈ Ioo (1.201 : ℝ) 1.202, fastDiscriminant { choleraSimParams with δ := δ } 0.9 = 0) ∧
    (∃! δ : ℝ, 0 ≤ δ ∧ fastDiscriminant { choleraSimParams with δ := δ } 0.9 = 0) := by
  refine ⟨⟨(Real.sqrt 10 / 2 - 0.5) / 0.9, choleraSimParams_saddleNode_delta_exact.1,
      choleraSimParams_saddleNode_delta_exact.2⟩,
    ⟨(Real.sqrt 10 / 2 - 0.5) / 0.9, ⟨by linarith [choleraSimParams_saddleNode_delta_exact.1.1],
      choleraSimParams_saddleNode_delta_exact.2⟩, fun δ h ↦
      (choleraSimParams_saddleNode_delta_iff h.1).mp h.2⟩⟩

private lemma hopf_quartic_neg_of_Ioc {Γ : ℝ} (hlo : 0.2 < Γ) (hhi : Γ ≤ 0.75) :
    Γ ^ 4 - Γ + 0.1 < 0 := by
  have hcube : Γ ^ 3 ≤ (0.75 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hhi 3
  have hmul : Γ * (Γ ^ 3 - 1) ≤ 0.2 * ((0.75 : ℝ) ^ 3 - 1) := by nlinarith
  linarith [show Γ ^ 4 - Γ + 0.1 = Γ * (Γ ^ 3 - 1) + 0.1 by ring]

private lemma hopf_quartic_strictMonoOn :
    StrictMonoOn (fun Γ : ℝ ↦ Γ ^ 4 - Γ + 0.1) (Ici 0.75) := by
  intro x hx y hy hlt
  have hx0 : (0.75 : ℝ) ≤ x := hx
  have hy0 : (0.75 : ℝ) < y := hx0.trans_lt hlt
  have h1 : (0.75 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx0 3
  have h2 : (0.75 : ℝ) ^ 3 < y ^ 3 := pow_lt_pow_left₀ hy0 (by norm_num) (by norm_num)
  have h3 : (0.75 : ℝ) ^ 3 ≤ y ^ 2 * x := by nlinarith
  have h4 : (0.75 : ℝ) ^ 3 ≤ y * x ^ 2 := by nlinarith
  have hsum : 0 < y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3 - 1 := by
    linarith [show (1 : ℝ) < 4 * 0.75 ^ 3 by norm_num]
  have hdiff : (y ^ 4 - y + 0.1) - (x ^ 4 - x + 0.1) =
      (y - x) * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3 - 1) := by ring
  linarith [mul_pos (sub_pos.mpr hlt) hsum]

private lemma exists_unique_hopf_quartic_root :
    ∃ Γ₀ ∈ Ioo (0.96413 : ℝ) 0.96422,
      Γ₀ ^ 4 - Γ₀ + 0.1 = 0 ∧
      (∀ Γ : ℝ, 0.2 < Γ → (Γ ^ 4 - Γ + 0.1 = 0 ↔ Γ = Γ₀)) ∧
      (∀ Γ : ℝ, 0.96422 ≤ Γ → 0 < Γ ^ 4 - Γ + 0.1) := by
  let f : ℝ → ℝ := fun Γ ↦ Γ ^ 4 - Γ + 0.1
  have hcont : ContinuousOn f (Icc 0.96413 0.96422) := by fun_prop
  have hfa : f 0.96413 < 0 := by dsimp [f]; norm_num
  have hfb : 0 < f 0.96422 := by dsimp [f]; norm_num
  have hmem0 : (0 : ℝ) ∈ Icc (f 0.96413) (f 0.96422) := ⟨hfa.le, hfb.le⟩
  obtain ⟨Γ₀, hΓ₀_Icc, hΓ₀_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0.96413 : ℝ) ≤ 0.96422) hcont hmem0
  have hΓ₀_Ioo : Γ₀ ∈ Ioo (0.96413 : ℝ) 0.96422 := by
    refine ⟨lt_of_le_of_ne hΓ₀_Icc.1 ?_, lt_of_le_of_ne hΓ₀_Icc.2 ?_⟩
    · intro h; rw [← h] at hΓ₀_eq; exact hfa.ne hΓ₀_eq
    · intro h; rw [h] at hΓ₀_eq; exact hfb.ne' hΓ₀_eq
  have hΓ₀_ici : Γ₀ ∈ Ici (0.75 : ℝ) := show (0.75 : ℝ) ≤ Γ₀ by linarith [hΓ₀_Ioo.1]
  refine ⟨Γ₀, hΓ₀_Ioo, hΓ₀_eq, fun Γ hΓ ↦ ⟨fun heq ↦ ?_, fun heq ↦ heq ▸ hΓ₀_eq⟩, fun Γ hΓ ↦ ?_⟩
  · have hΓ_ici : Γ ∈ Ici (0.75 : ℝ) := by
      by_contra hlt
      exact (hopf_quartic_neg_of_Ioc hΓ (le_of_not_ge (by simpa using hlt))).ne heq
    rcases lt_trichotomy Γ Γ₀ with h | h | h
    · exact False.elim ((hopf_quartic_strictMonoOn hΓ_ici hΓ₀_ici h).ne (heq.trans hΓ₀_eq.symm))
    · exact h
    · exact False.elim ((hopf_quartic_strictMonoOn hΓ₀_ici hΓ_ici h).ne (hΓ₀_eq.trans heq.symm))
  · exact hfb.trans_le ((hopf_quartic_strictMonoOn.monotoneOn)
      (show (0.75 : ℝ) ≤ 0.96422 by norm_num) (show (0.75 : ℝ) ≤ Γ by linarith) hΓ)

private lemma exists_isFastHopfPoint_sim_iff {p : WithinHostParams}
    (hΛ : p.Λ = 1) (hμ : p.μ = 0.1) (hα : p.α = 1) {W : ℝ} (h2μ : 2 * 0.1 < fastGamma p W) :
    (∃ T P : ℝ, IsFastHopfPoint p W T P) ↔ fastGamma p W ^ 4 - fastGamma p W + 0.1 = 0 := by
  have hΓ : 0 < fastGamma p W := by linarith
  rw [exists_isFastHopfPoint_iff (hα ▸ zero_lt_one) (hμ ▸ by norm_num) (hΛ ▸ zero_lt_one) hΓ,
    hμ, hα, hΛ]
  constructor
  · rintro ⟨heq, _⟩
    have heq' : (0.1 : ℝ) = fastGamma p W - fastGamma p W ^ 4 := by
      simpa only [one_pow, mul_one, div_one] using heq
    linarith
  · intro heq
    refine ⟨?_, h2μ⟩
    have heq' : (0.1 : ℝ) = fastGamma p W - fastGamma p W ^ 4 := by linarith
    simpa only [one_pow, mul_one, div_one] using heq'

/-- **Hopf threshold in `δ` at `W = 0.9`**: there is a unique `δ` satisfying
`2 * 0.1 < 0.5 + 0.9 * δ` at which `{ choleraSimParams with δ := δ }` has a Hopf point at
`W = 0.9`, realized on the upper equilibrium branch and lying in `(0.5157, 0.5158)`. -/
theorem choleraSimParams_hopf_delta_exists_unique :
    (∃ δ ∈ Ioo (0.5157 : ℝ) 0.5158,
      IsFastHopfPoint { choleraSimParams with δ := δ } 0.9
        (fastEndemicEquilibrium { choleraSimParams with δ := δ } 0.9 1 0)
        (fastEndemicEquilibrium { choleraSimParams with δ := δ } 0.9 1 1)) ∧
    (∃! δ : ℝ, 2 * 0.1 < 0.5 + 0.9 * δ ∧
      ∃ T P : ℝ, IsFastHopfPoint { choleraSimParams with δ := δ } 0.9 T P) := by
  obtain ⟨Γ₀, hΓ₀_Ioo, hΓ₀_eq, hΓ₀_uniq, _⟩ := exists_unique_hopf_quartic_root
  let δ₀ : ℝ := (Γ₀ - 0.5) / 0.9
  have hδ₀_mul : 0.5 + 0.9 * δ₀ = Γ₀ := by dsimp [δ₀]; ring
  have hδ₀_Ioo : δ₀ ∈ Ioo (0.5157 : ℝ) 0.5158 :=
    ⟨by dsimp [δ₀]; rw [lt_div_iff₀ (by norm_num)]; linarith [hΓ₀_Ioo.1],
     by dsimp [δ₀]; rw [div_lt_iff₀ (by norm_num)]; linarith [hΓ₀_Ioo.2]⟩
  let p₀ := { choleraSimParams with δ := δ₀ }
  obtain ⟨hΛ₀, hμ₀, hα₀, hγ₀, hδ₀⟩ := choleraSimParams_with_delta_eq δ₀
  have hΓ_p₀ : fastGamma p₀ 0.9 = Γ₀ := by
    rw [fastGamma_def, hγ₀, hδ₀]; dsimp [δ₀]; ring
  have h2μ₀ : 2 * p₀.μ < fastGamma p₀ 0.9 := by
    rw [hμ₀, hΓ_p₀]; linarith [hΓ₀_Ioo.1]
  have hΓ_pos₀ : 0 < fastGamma p₀ 0.9 := by rw [hΓ_p₀]; linarith [hΓ₀_Ioo.1]
  have hμ_eq₀ : p₀.μ = fastGamma p₀ 0.9 - fastGamma p₀ 0.9 ^ 4 / (p₀.α * p₀.Λ ^ 2) := by
    rw [hμ₀, hα₀, hΛ₀, hΓ_p₀]
    norm_num
    linarith
  have hhopf₀ := (fastEndemicEquilibrium_upper_eq_hopf (hα₀ ▸ zero_lt_one)
    (hμ₀ ▸ by norm_num) (hΛ₀ ▸ zero_lt_one) hΓ_pos₀ hμ_eq₀ h2μ₀).2.2.2
  refine ⟨⟨δ₀, hδ₀_Ioo, hhopf₀⟩, ⟨δ₀, ⟨by rw [hδ₀_mul]; linarith [hΓ₀_Ioo.1],
      ⟨_, _, hhopf₀⟩⟩, fun δ ⟨h2μ, T, P, hhopf⟩ ↦ ?_⟩⟩
  obtain ⟨hΛ, hμ, hα, hγ, hδ⟩ := choleraSimParams_with_delta_eq δ
  have hΓ_eq : fastGamma { choleraSimParams with δ := δ } 0.9 = 0.5 + 0.9 * δ := by
    rw [fastGamma_def, hγ, hδ]; ring
  have hq := (exists_isFastHopfPoint_sim_iff hΛ hμ hα (by rw [hΓ_eq]; exact h2μ)).mp ⟨T, P, hhopf⟩
  have hΓ_root := (hΓ₀_uniq _ (by rw [hΓ_eq]; linarith)).mp hq
  rw [hΓ_eq, ← hδ₀_mul] at hΓ_root
  linarith

/-- **Refutation of the reported `δ = 0.5158` value**: for all `δ ≥ 0.5158`,
`{ choleraSimParams with δ := δ }` has no Hopf point at `W = 0.9` (and in particular none in
`(0.5158, 0.5159)`). -/
theorem choleraSimParams_hopf_delta_not_ge {δ : ℝ} (hδ : 0.5158 ≤ δ) :
    ¬ ∃ T P : ℝ, IsFastHopfPoint { choleraSimParams with δ := δ } 0.9 T P := by
  obtain ⟨_, _, _, _, hgt⟩ := exists_unique_hopf_quartic_root
  obtain ⟨hΛ, hμ, hα, hγ, hδ_eq⟩ := choleraSimParams_with_delta_eq δ
  have hΓ_ge : (0.96422 : ℝ) ≤ fastGamma { choleraSimParams with δ := δ } 0.9 := by
    rw [fastGamma_def, hγ, hδ_eq]; linarith
  have hpos := hgt _ hΓ_ge
  intro h
  have hq := (exists_isFastHopfPoint_sim_iff hΛ hμ hα (by linarith)).mp h
  exact hpos.ne' hq

/-- **Hopf threshold in `W` at `δ = 0.3`**: there is a unique `W` satisfying
`2 * 0.1 < 0.5 + 0.3 * W` at which `Cholera.choleraSimParams` has a Hopf point, realized on the
upper equilibrium branch and lying in `(1.547, 1.548)`. -/
theorem choleraSimParams_hopf_W_exists_unique :
    (∃ W ∈ Ioo (1.547 : ℝ) 1.548,
      IsFastHopfPoint choleraSimParams W
        (fastEndemicEquilibrium choleraSimParams W 1 0)
        (fastEndemicEquilibrium choleraSimParams W 1 1)) ∧
    (∃! W : ℝ, 2 * 0.1 < 0.5 + 0.3 * W ∧
      ∃ T P : ℝ, IsFastHopfPoint choleraSimParams W T P) := by
  obtain ⟨Γ₀, hΓ₀_Ioo, hΓ₀_eq, hΓ₀_uniq, _⟩ := exists_unique_hopf_quartic_root
  let W₀ : ℝ := (Γ₀ - 0.5) / 0.3
  have hW₀_mul : 0.5 + 0.3 * W₀ = Γ₀ := by dsimp [W₀]; ring
  have hW₀_Ioo : W₀ ∈ Ioo (1.547 : ℝ) 1.548 :=
    ⟨by dsimp [W₀]; rw [lt_div_iff₀ (by norm_num)]; linarith [hΓ₀_Ioo.1],
     by dsimp [W₀]; rw [div_lt_iff₀ (by norm_num)]; linarith [hΓ₀_Ioo.2]⟩
  have hΓ_W₀ : fastGamma choleraSimParams W₀ = Γ₀ := by
    rw [fastGamma_def, choleraSimParams_γ, choleraSimParams_δ]; dsimp [W₀]; ring
  have h2μ₀ : 2 * choleraSimParams.μ < fastGamma choleraSimParams W₀ := by
    rw [choleraSimParams_μ, hΓ_W₀]; linarith [hΓ₀_Ioo.1]
  have hΓ_pos₀ : 0 < fastGamma choleraSimParams W₀ := by rw [hΓ_W₀]; linarith [hΓ₀_Ioo.1]
  have hμ_eq₀ : choleraSimParams.μ = fastGamma choleraSimParams W₀ -
      fastGamma choleraSimParams W₀ ^ 4 / (choleraSimParams.α * choleraSimParams.Λ ^ 2) := by
    rw [choleraSimParams_μ, choleraSimParams_α, choleraSimParams_Λ, hΓ_W₀]
    norm_num
    linarith
  have hp := choleraSimParams_isPos
  have hhopf₀ := (fastEndemicEquilibrium_upper_eq_hopf hp.α_pos hp.μ_pos hp.Λ_pos hΓ_pos₀
    hμ_eq₀ h2μ₀).2.2.2
  refine ⟨⟨W₀, hW₀_Ioo, hhopf₀⟩, ⟨W₀, ⟨by rw [hW₀_mul]; linarith [hΓ₀_Ioo.1],
      ⟨_, _, hhopf₀⟩⟩, fun W ⟨h2μ, T, P, hhopf⟩ ↦ ?_⟩⟩
  have hΓ_eq : fastGamma choleraSimParams W = 0.5 + 0.3 * W := by
    rw [fastGamma_def, choleraSimParams_γ, choleraSimParams_δ]
  have hq := (exists_isFastHopfPoint_sim_iff choleraSimParams_Λ choleraSimParams_μ
    choleraSimParams_α (by rw [hΓ_eq]; exact h2μ)).mp ⟨T, P, hhopf⟩
  have hΓ_root := (hΓ₀_uniq _ (by rw [hΓ_eq]; linarith)).mp hq
  rw [hΓ_eq, ← hW₀_mul] at hΓ_root
  linarith

/-! ## 2. Slow System `\label{10}` and Immune-Activation Threshold (Section 2.3.2) -/

/-- Immune-response nullcline `W = κ P / c` from the slow equation `dW/dτ = κ P - c W` of
System `\label{10}`. -/
def slowImmuneNullcline (p : WithinHostParams) (P : ℝ) : ℝ := p.κ * P / p.c

/-- Defining equality for `Cholera.slowImmuneNullcline`. -/
theorem slowImmuneNullcline_def (p : WithinHostParams) (P : ℝ) :
    slowImmuneNullcline p P = p.κ * P / p.c := rfl

/-- At `P = 0`, the immune nullcline evaluates to `0`. -/
@[simp, grind =]
theorem slowImmuneNullcline_zero (p : WithinHostParams) : slowImmuneNullcline p 0 = 0 := by
  simp [slowImmuneNullcline_def]

/-- Whenever `p.c ≠ 0`, `p.κ * P - p.c * W = 0` iff `W = Cholera.slowImmuneNullcline p P`. -/
theorem slowImmuneNullcline_iff {p : WithinHostParams} (hc : p.c ≠ 0) (P W : ℝ) :
    p.κ * P - p.c * W = 0 ↔ W = slowImmuneNullcline p P := by
  rw [slowImmuneNullcline_def, eq_div_iff hc]
  constructor <;> intro h <;> linarith

/-- Whenever `0 < p.c`, `0 < p.κ * P - p.c * W` iff `W < Cholera.slowImmuneNullcline p P`. -/
theorem lt_slowImmuneNullcline_iff {p : WithinHostParams} (hc : 0 < p.c) (P W : ℝ) :
    0 < p.κ * P - p.c * W ↔ W < slowImmuneNullcline p P := by
  rw [slowImmuneNullcline_def, lt_div_iff₀ hc]
  constructor <;> intro h <;> linarith

/-- Reduced slow-system immune growth rate `g(W) = κ P₁(W) - c W` on the upper infected slow
manifold branch `P = fastEndemicP p W 1` from System `\label{10}`. -/
def withinHostSlowRHS (p : WithinHostParams) (W : ℝ) : ℝ := p.κ * fastEndemicP p W 1 - p.c * W

/-- Defining equality for `Cholera.withinHostSlowRHS`. -/
theorem withinHostSlowRHS_def (p : WithinHostParams) (W : ℝ) :
    withinHostSlowRHS p W = p.κ * fastEndemicP p W 1 - p.c * W := rfl

/-- Whenever `0 < p.c`, `0 < Cholera.withinHostSlowRHS p W` iff `W` lies strictly below the
immune nullcline `Cholera.slowImmuneNullcline p (fastEndemicP p W 1)`. -/
theorem withinHostSlowRHS_pos_iff {p : WithinHostParams} (hc : 0 < p.c) (W : ℝ) :
    0 < withinHostSlowRHS p W ↔ W < slowImmuneNullcline p (fastEndemicP p W 1) := by
  rw [withinHostSlowRHS_def, lt_slowImmuneNullcline_iff hc]

/-- Whenever `p.c ≠ 0`, `Cholera.withinHostSlowRHS p W = 0` iff `W` meets the immune nullcline
`Cholera.slowImmuneNullcline p (fastEndemicP p W 1)`. -/
theorem withinHostSlowRHS_eq_zero_iff {p : WithinHostParams} (hc : p.c ≠ 0) (W : ℝ) :
    withinHostSlowRHS p W = 0 ↔ W = slowImmuneNullcline p (fastEndemicP p W 1) := by
  rw [withinHostSlowRHS_def, slowImmuneNullcline_iff hc]

/-- Along the upper slow manifold `W = slowManifoldW p P` (`P ∈ [√(μ / α), fastEndemicP p 0 1]`),
`Cholera.withinHostSlowRHS p (slowManifoldW p P) = p.κ * P - p.c * slowManifoldW p P`. -/
theorem withinHostSlowRHS_slowManifoldW {p : WithinHostParams} (hp : p.IsPos)
    (hthr : 2 * p.γ * Real.sqrt (p.μ / p.α) ≤ p.Λ)
    {P : ℝ} (hP : P ∈ Icc (Real.sqrt (p.μ / p.α)) (fastEndemicP p 0 1)) :
    withinHostSlowRHS p (slowManifoldW p P) = p.κ * P - p.c * slowManifoldW p P := by
  have hinv := (slowManifoldW_upper_inverse_zero hp.α_pos hp.μ_pos hp.Λ_pos hp.γ_pos
    hp.δ_pos hthr).2.2.1 P hP
  dsimp only at hinv
  rw [withinHostSlowRHS_def, hinv.2]

/-- At zero pathogen load `P = 0`, the infected slow manifold evaluates to `-p.γ / p.δ`. -/
@[simp, grind =]
theorem slowManifoldW_zero (p : WithinHostParams) : slowManifoldW p 0 = -p.γ / p.δ := by
  rw [slowManifoldW_def]
  simp

/-- When `0 < p.γ` and `0 < p.δ`, `Cholera.slowManifoldW p 0 < 0`. -/
theorem slowManifoldW_zero_neg {p : WithinHostParams} (hγ : 0 < p.γ) (hδ : 0 < p.δ) :
    slowManifoldW p 0 < 0 := by
  rw [slowManifoldW_zero]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hγ) hδ

private lemma slowManifoldW_nonneg_iff_quad {p : WithinHostParams}
    (hα : 0 ≤ p.α) (hμ : 0 < p.μ) (hδ : 0 < p.δ) (P : ℝ) :
    0 ≤ slowManifoldW p P ↔ p.α * p.γ * P ^ 2 - p.α * p.Λ * P + p.γ * p.μ ≤ 0 := by
  have hq : 0 < p.α * P ^ 2 + p.μ := add_pos_of_nonneg_of_pos (mul_nonneg hα (sq_nonneg P)) hμ
  have hden : 0 < p.δ * (p.α * P ^ 2 + p.μ) := mul_pos hδ hq
  have heq : slowManifoldW p P =
      (-(p.α * p.γ * P ^ 2 - p.α * p.Λ * P + p.γ * p.μ)) / (p.δ * (p.α * P ^ 2 + p.μ)) := by
    rw [slowManifoldW_def]
    field_simp [hδ.ne', hq.ne']
    ring
  rw [heq, div_nonneg_iff]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hden_le⟩)
    · linarith
    · linarith
  · intro hle
    exact Or.inl ⟨by linarith, hden.le⟩

/-- Under `p.IsPos` and `2 * p.γ * √(p.μ / p.α) ≤ p.Λ`, the lower activation threshold
`fastEndemicP p 0 (-1)` is strictly positive and strictly exceeds `p.γ * p.μ / (p.α * p.Λ)`. -/
theorem fastEndemicP_zero_lower_pos {p : WithinHostParams} (hp : p.IsPos)
    (hthr : 2 * p.γ * Real.sqrt (p.μ / p.α) ≤ p.Λ) :
    0 < fastEndemicP p 0 (-1) ∧ p.γ * p.μ / (p.α * p.Λ) < fastEndemicP p 0 (-1) := by
  have hΓ0 : fastGamma p 0 = p.γ := by rw [fastGamma_def, mul_zero, add_zero]
  have hΓ0_pos : 0 < fastGamma p 0 := hΓ0 ▸ hp.γ_pos
  have hΔ0 : 0 ≤ fastDiscriminant p 0 :=
    (fastDiscriminant_nonneg_iff hp.α_pos hp.μ_pos.le hp.Λ_pos.le hΓ0_pos.le).mpr
      (by rwa [hΓ0])
  have hP_pos : 0 < fastEndemicP p 0 (-1) :=
    fastEndemicP_pos hp.α_pos hp.μ_pos hp.Λ_pos hΓ0_pos hΔ0 (by norm_num : (-1 : ℝ) ^ 2 = 1)
  have hW_zero : slowManifoldW p (fastEndemicP p 0 (-1)) = 0 := by
    have hstat := fastWithinHostField_fastEndemicEquilibrium hp.α_pos hp.μ_pos hp.Λ_pos
      hΓ0_pos hΔ0 (by norm_num : (-1 : ℝ) ^ 2 = 1)
    rw [fastEndemicEquilibrium_def] at hstat
    rcases (slowManifold_eq_zero_iff hp.α_pos.le hp.μ_pos hp.δ_pos _
        (fastEndemicP p 0 (-1)) 0).mp
      ((slowManifold_iff_fastWithinHostField_eq_zero p _ (fastEndemicP p 0 (-1)) 0).mpr hstat)
      with ⟨h0, _⟩ | ⟨_, hW⟩
    · exact False.elim (hP_pos.ne' h0)
    · exact hW.symm
  have hquad : p.α * p.γ * fastEndemicP p 0 (-1) ^ 2 -
      p.α * p.Λ * fastEndemicP p 0 (-1) + p.γ * p.μ = 0 := by
    have hq1 := (slowManifoldW_nonneg_iff_quad hp.α_pos.le hp.μ_pos hp.δ_pos
      (fastEndemicP p 0 (-1))).mp hW_zero.ge
    have hq0 : 0 ≤ p.α * p.γ * fastEndemicP p 0 (-1) ^ 2 -
        p.α * p.Λ * fastEndemicP p 0 (-1) + p.γ * p.μ := by
      have hden : 0 < p.δ * (p.α * fastEndemicP p 0 (-1) ^ 2 + p.μ) := by
        have := hp.δ_pos; have := hp.α_pos; have := hp.μ_pos; positivity
      have heq : slowManifoldW p (fastEndemicP p 0 (-1)) =
          (-(p.α * p.γ * fastEndemicP p 0 (-1) ^ 2 -
            p.α * p.Λ * fastEndemicP p 0 (-1) + p.γ * p.μ)) /
            (p.δ * (p.α * fastEndemicP p 0 (-1) ^ 2 + p.μ)) := by
        rw [slowManifoldW_def]
        have hq' : p.α * fastEndemicP p 0 (-1) ^ 2 + p.μ ≠ 0 := by
          have := hp.α_pos; have := hp.μ_pos; positivity
        field_simp [hp.δ_pos.ne', hq']
        ring
      have hzero : (-(p.α * p.γ * fastEndemicP p 0 (-1) ^ 2 -
            p.α * p.Λ * fastEndemicP p 0 (-1) + p.γ * p.μ)) /
            (p.δ * (p.α * fastEndemicP p 0 (-1) ^ 2 + p.μ)) = 0 := heq ▸ hW_zero
      have hnum0 := (div_eq_zero_iff.mp hzero).resolve_right hden.ne'
      linarith
    linarith
  have hterm : 0 < p.α * p.γ * fastEndemicP p 0 (-1) ^ 2 := by
    have := hp.α_pos; have := hp.γ_pos; positivity
  refine ⟨hP_pos, ?_⟩
  rw [div_lt_iff₀ (mul_pos hp.α_pos hp.Λ_pos)]
  linarith

/-- Under `p.IsPos` and `2 * p.γ * √(p.μ / p.α) ≤ p.Λ`, the slow manifold lies in `[0, ∞)` iff
`P ∈ [fastEndemicP p 0 (-1), fastEndemicP p 0 1]`. -/
theorem slowManifoldW_nonneg_iff {p : WithinHostParams} (hp : p.IsPos)
    (hthr : 2 * p.γ * Real.sqrt (p.μ / p.α) ≤ p.Λ) (P : ℝ) :
    0 ≤ slowManifoldW p P ↔ P ∈ Icc (fastEndemicP p 0 (-1)) (fastEndemicP p 0 1) := by
  have hΓ0 : fastGamma p 0 = p.γ := by rw [fastGamma_def, mul_zero, add_zero]
  have hΓ0_pos : 0 < fastGamma p 0 := hΓ0 ▸ hp.γ_pos
  have hΔ0 : 0 ≤ fastDiscriminant p 0 :=
    (fastDiscriminant_nonneg_iff hp.α_pos hp.μ_pos.le hp.Λ_pos.le hΓ0_pos.le).mpr
      (by rwa [hΓ0])
  have hsq : Real.sqrt (fastDiscriminant p 0) ^ 2 =
      p.α ^ 2 * p.Λ ^ 2 - 4 * p.α * p.μ * p.γ ^ 2 := by
    rw [Real.sq_sqrt hΔ0, fastDiscriminant_def, hΓ0]
  have hquad_id : 4 * p.α * p.γ * (p.α * p.γ * P ^ 2 - p.α * p.Λ * P + p.γ * p.μ) =
      (2 * p.α * p.γ * P - p.α * p.Λ) ^ 2 - Real.sqrt (fastDiscriminant p 0) ^ 2 := by
    rw [hsq]; ring
  have hden_pos : 0 < 2 * p.γ * p.α := mul_pos (mul_pos two_pos hp.γ_pos) hp.α_pos
  rw [slowManifoldW_nonneg_iff_quad hp.α_pos.le hp.μ_pos hp.δ_pos P,
    ← mul_le_mul_iff_right₀ (by have := hp.α_pos; have := hp.γ_pos; positivity :
      0 < 4 * p.α * p.γ),
    mul_zero, hquad_id, sub_nonpos, sq_le_sq,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_le]
  rw [mem_Icc, fastEndemicP_def, fastEndemicP_def, hΓ0, neg_one_mul, one_mul,
    div_le_iff₀ hden_pos, le_div_iff₀ hden_pos]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Minimum pathogen threshold for immune activation**: for `p.IsPos`, whenever a pathogen load
`P` lies on the nonnegative part `0 ≤ slowManifoldW p P` of the infected slow manifold, the
threshold `2 * p.γ * √(p.μ / p.α) ≤ p.Λ` necessarily holds and `P` is bounded below by the
strictly positive threshold `fastEndemicP p 0 (-1)` (and explicitly by `p.γ * p.μ / (p.α * p.Λ)`).
-/
theorem pathogen_threshold_of_slowManifoldW_nonneg {p : WithinHostParams} (hp : p.IsPos)
    {P : ℝ} (hP : 0 ≤ slowManifoldW p P) :
    2 * p.γ * Real.sqrt (p.μ / p.α) ≤ p.Λ ∧
    0 < fastEndemicP p 0 (-1) ∧
    fastEndemicP p 0 (-1) ≤ P ∧
    P ≤ fastEndemicP p 0 1 ∧
    p.γ * p.μ / (p.α * p.Λ) ≤ P := by
  have hquad := (slowManifoldW_nonneg_iff_quad hp.α_pos.le hp.μ_pos hp.δ_pos P).mp hP
  have hΓ0 : fastGamma p 0 = p.γ := by rw [fastGamma_def, mul_zero, add_zero]
  have hΓ0_pos : 0 < fastGamma p 0 := hΓ0 ▸ hp.γ_pos
  have hΔ_id : fastDiscriminant p 0 - (2 * p.α * p.γ * P - p.α * p.Λ) ^ 2 =
      -(4 * p.α * p.γ * (p.α * p.γ * P ^ 2 - p.α * p.Λ * P + p.γ * p.μ)) := by
    rw [fastDiscriminant_def, hΓ0]; ring
  have hΔ0 : 0 ≤ fastDiscriminant p 0 := by
    have h4 : 0 ≤ 4 * p.α * p.γ := by have := hp.α_pos; have := hp.γ_pos; positivity
    have := mul_nonpos_of_nonneg_of_nonpos h4 hquad
    nlinarith [sq_nonneg (2 * p.α * p.γ * P - p.α * p.Λ)]
  have hthr : 2 * p.γ * Real.sqrt (p.μ / p.α) ≤ p.Λ := by
    simpa only [hΓ0] using
      (fastDiscriminant_nonneg_iff hp.α_pos hp.μ_pos.le hp.Λ_pos.le hΓ0_pos.le).mp hΔ0
  have hmem := (slowManifoldW_nonneg_iff hp hthr P).mp hP
  obtain ⟨hlow_pos, hlow_gt⟩ := fastEndemicP_zero_lower_pos hp hthr
  exact ⟨hthr, hlow_pos, hmem.1, hmem.2, (hlow_gt.le).trans hmem.1⟩

/-- Below the activation threshold `fastEndemicP p 0 (-1)`, the slow manifold `slowManifoldW p P`
is strictly negative. -/
theorem slowManifoldW_neg_of_lt_threshold {p : WithinHostParams} (hp : p.IsPos)
    {P : ℝ} (hP : P < fastEndemicP p 0 (-1)) :
    slowManifoldW p P < 0 := by
  by_contra hge
  push Not at hge
  exact hP.not_ge (pathogen_threshold_of_slowManifoldW_nonneg hp hge).2.2.1

/-- `Cholera.withinHostSlowRHS p` is continuous on `[0, (p.Λ * √(p.α / p.μ) - 2 * p.γ) / (2 * p.δ)]`
whenever `p.IsPos` and `2 * p.γ * √(p.μ / p.α) ≤ p.Λ`. -/
theorem continuousOn_withinHostSlowRHS {p : WithinHostParams} (hp : p.IsPos)
    (hthr : 2 * p.γ * Real.sqrt (p.μ / p.α) ≤ p.Λ) :
    ContinuousOn (withinHostSlowRHS p)
      (Icc 0 ((p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ))) := by
  have hP_cont := (slowManifoldW_upper_inverse_zero hp.α_pos hp.μ_pos hp.Λ_pos hp.γ_pos
    hp.δ_pos hthr).2.2.2.1
  rw [show withinHostSlowRHS p = fun W ↦ p.κ * fastEndemicP p W 1 - p.c * W
    from funext (withinHostSlowRHS_def p)]
  exact (continuousOn_const.mul hP_cont).sub (continuousOn_const.mul continuousOn_id)

/-- `Cholera.withinHostSlowRHS p` is strictly decreasing on
`[0, (p.Λ * √(p.α / p.μ) - 2 * p.γ) / (2 * p.δ)]` whenever `p.IsPos` and
`2 * p.γ * √(p.μ / p.α) ≤ p.Λ`. -/
theorem strictAntiOn_withinHostSlowRHS {p : WithinHostParams} (hp : p.IsPos)
    (hthr : 2 * p.γ * Real.sqrt (p.μ / p.α) ≤ p.Λ) :
    StrictAntiOn (withinHostSlowRHS p)
      (Icc 0 ((p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ))) := by
  have hP_anti := (slowManifoldW_upper_inverse_zero hp.α_pos hp.μ_pos hp.Λ_pos hp.γ_pos
    hp.δ_pos hthr).2.2.2.2
  intro W₁ hW₁ W₂ hW₂ hlt
  rw [withinHostSlowRHS_def, withinHostSlowRHS_def]
  have h1 : fastEndemicP p W₂ 1 < fastEndemicP p W₁ 1 := hP_anti hW₁ hW₂ hlt
  nlinarith [hp.κ_pos, hp.c_pos]

private lemma saddleNode_thr_of_omegaMax_pos {p : WithinHostParams} (hp : p.IsPos)
    (hω_pos : 0 < (p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ)) :
    2 * p.γ * Real.sqrt (p.μ / p.α) ≤ p.Λ := by
  have hnum : 2 * p.γ < p.Λ * Real.sqrt (p.α / p.μ) := by
    have := mul_pos (mul_pos two_pos hp.δ_pos) hω_pos
    rw [mul_div_cancel₀ _ (mul_pos two_pos hp.δ_pos).ne'] at this
    linarith
  have hsqrt_pos : 0 < Real.sqrt (p.μ / p.α) := Real.sqrt_pos.mpr (div_pos hp.μ_pos hp.α_pos)
  have hprod : Real.sqrt (p.α / p.μ) * Real.sqrt (p.μ / p.α) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hp.α_pos.le hp.μ_pos.le), div_mul_div_comm, mul_comm p.α p.μ,
      div_self (mul_pos hp.μ_pos hp.α_pos).ne', Real.sqrt_one]
  have hmul := mul_lt_mul_of_pos_right hnum hsqrt_pos
  rw [mul_assoc p.Λ, hprod, mul_one] at hmul
  linarith

/-- If `0 < ω₀`, `ω₀ ≤ (p.Λ * √(p.α / p.μ) - 2 * p.γ) / (2 * p.δ)`, and
`0 < Cholera.withinHostSlowRHS p ω₀`, then `0 < Cholera.withinHostSlowRHS p ω` on all of
`[0, ω₀]`. -/
theorem withinHostSlowRHS_pos_on_Icc_of_pos {p : WithinHostParams} (hp : p.IsPos)
    {ω₀ : ℝ} (hω₀_pos : 0 < ω₀)
    (hω₀_le : ω₀ ≤ (p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ))
    (hrhs : 0 < withinHostSlowRHS p ω₀) :
    ∀ ω ∈ Icc 0 ω₀, 0 < withinHostSlowRHS p ω := by
  have hthr := saddleNode_thr_of_omegaMax_pos hp (hω₀_pos.trans_le hω₀_le)
  have hanti := strictAntiOn_withinHostSlowRHS hp hthr
  intro ω hω
  rcases eq_or_lt_of_le hω.2 with rfl | hlt
  · exact hrhs
  · exact hrhs.trans (hanti ⟨hω.1, hω.2.trans hω₀_le⟩ ⟨hω₀_pos.le, hω₀_le⟩ hlt)

/-! ## 3. Within-Host to Between-Host Link and Multiscale Benchmark -/

/-- Constructs `Cholera.BetweenHostParams` from within-host parameters `p : WithinHostParams`
using the upper infected slow-manifold pathogen load `P(ω) = fastEndemicP p ω 1` and the reduced
slow immune growth rate `g(ω) = withinHostSlowRHS p ω` on `[0, ω₀]`. -/
def withinHostToBetweenHostParams (p : WithinHostParams)
    (ω₀ r μ₁ μ₃ ρ βh βe σ : ℝ) (μ₂ ξ : ℝ → ℝ) : BetweenHostParams :=
  ⟨ω₀, r, μ₁, μ₃, ρ, βh, βe, σ, fun ω ↦ fastEndemicP p ω 1,
    fun ω ↦ withinHostSlowRHS p ω, μ₂, ξ⟩

/-- Defining equality for `Cholera.withinHostToBetweenHostParams`. -/
theorem withinHostToBetweenHostParams_def (p : WithinHostParams)
    (ω₀ r μ₁ μ₃ ρ βh βe σ : ℝ) (μ₂ ξ : ℝ → ℝ) :
    withinHostToBetweenHostParams p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ =
      ⟨ω₀, r, μ₁, μ₃, ρ, βh, βe, σ, fun ω ↦ fastEndemicP p ω 1,
        fun ω ↦ withinHostSlowRHS p ω, μ₂, ξ⟩ := rfl

@[simp, grind =]
theorem withinHostToBetweenHostParams_ω₀ (p : WithinHostParams)
    (ω₀ r μ₁ μ₃ ρ βh βe σ : ℝ) (μ₂ ξ : ℝ → ℝ) :
    (withinHostToBetweenHostParams p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ).ω₀ = ω₀ := rfl

@[simp, grind =]
theorem withinHostToBetweenHostParams_r (p : WithinHostParams)
    (ω₀ r μ₁ μ₃ ρ βh βe σ : ℝ) (μ₂ ξ : ℝ → ℝ) :
    (withinHostToBetweenHostParams p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ).r = r := rfl

@[simp, grind =]
theorem withinHostToBetweenHostParams_μ₁ (p : WithinHostParams)
    (ω₀ r μ₁ μ₃ ρ βh βe σ : ℝ) (μ₂ ξ : ℝ → ℝ) :
    (withinHostToBetweenHostParams p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ).μ₁ = μ₁ := rfl

@[simp, grind =]
theorem withinHostToBetweenHostParams_μ₃ (p : WithinHostParams)
    (ω₀ r μ₁ μ₃ ρ βh βe σ : ℝ) (μ₂ ξ : ℝ → ℝ) :
    (withinHostToBetweenHostParams p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ).μ₃ = μ₃ := rfl

@[simp, grind =]
theorem withinHostToBetweenHostParams_ρ (p : WithinHostParams)
    (ω₀ r μ₁ μ₃ ρ βh βe σ : ℝ) (μ₂ ξ : ℝ → ℝ) :
    (withinHostToBetweenHostParams p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ).ρ = ρ := rfl

@[simp, grind =]
theorem withinHostToBetweenHostParams_βh (p : WithinHostParams)
    (ω₀ r μ₁ μ₃ ρ βh βe σ : ℝ) (μ₂ ξ : ℝ → ℝ) :
    (withinHostToBetweenHostParams p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ).βh = βh := rfl

@[simp, grind =]
theorem withinHostToBetweenHostParams_βe (p : WithinHostParams)
    (ω₀ r μ₁ μ₃ ρ βh βe σ : ℝ) (μ₂ ξ : ℝ → ℝ) :
    (withinHostToBetweenHostParams p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ).βe = βe := rfl

@[simp, grind =]
theorem withinHostToBetweenHostParams_σ (p : WithinHostParams)
    (ω₀ r μ₁ μ₃ ρ βh βe σ : ℝ) (μ₂ ξ : ℝ → ℝ) :
    (withinHostToBetweenHostParams p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ).σ = σ := rfl

@[simp, grind =]
theorem withinHostToBetweenHostParams_P (p : WithinHostParams)
    (ω₀ r μ₁ μ₃ ρ βh βe σ : ℝ) (μ₂ ξ : ℝ → ℝ) (ω : ℝ) :
    (withinHostToBetweenHostParams p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ).P ω =
      fastEndemicP p ω 1 := rfl

@[simp, grind =]
theorem withinHostToBetweenHostParams_g (p : WithinHostParams)
    (ω₀ r μ₁ μ₃ ρ βh βe σ : ℝ) (μ₂ ξ : ℝ → ℝ) (ω : ℝ) :
    (withinHostToBetweenHostParams p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ).g ω =
      withinHostSlowRHS p ω := rfl

@[simp, grind =]
theorem withinHostToBetweenHostParams_μ₂ (p : WithinHostParams)
    (ω₀ r μ₁ μ₃ ρ βh βe σ : ℝ) (μ₂ ξ : ℝ → ℝ) :
    (withinHostToBetweenHostParams p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ).μ₂ = μ₂ := rfl

@[simp, grind =]
theorem withinHostToBetweenHostParams_ξ (p : WithinHostParams)
    (ω₀ r μ₁ μ₃ ρ βh βe σ : ℝ) (μ₂ ξ : ℝ → ℝ) :
    (withinHostToBetweenHostParams p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ).ξ = ξ := rfl

/-- **Multiscale admissibility theorem**: `Cholera.withinHostToBetweenHostParams` yields an
admissible `Cholera.BetweenHostParams` whenever `p.IsPos`, `0 < ω₀` stays below the slow-manifold
tip `(p.Λ * √(p.α / p.μ) - 2 * p.γ) / (2 * p.δ)`, `withinHostSlowRHS p` is positive on `[0, ω₀]`,
and the between-host scalars and functions satisfy their natural positivity/continuity conditions.
-/
theorem withinHostToBetweenHostParams_isAdmissible {p : WithinHostParams} (hp : p.IsPos)
    {ω₀ r μ₁ μ₃ ρ βh βe σ : ℝ} {μ₂ ξ : ℝ → ℝ}
    (hω₀_pos : 0 < ω₀)
    (hω₀_le : ω₀ ≤ (p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ))
    (hg_pos : ∀ ω ∈ Icc 0 ω₀, 0 < withinHostSlowRHS p ω)
    (hr : 0 < r) (hμ₁ : 0 < μ₁) (hμ₃ : 0 < μ₃)
    (hρ : 0 ≤ ρ) (hβh : 0 ≤ βh) (hβe : 0 ≤ βe) (hσ : 0 < σ)
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 ω₀)) (hξ_cont : ContinuousOn ξ (Icc 0 ω₀))
    (hμ₂_nn : ∀ ω ∈ Icc 0 ω₀, 0 ≤ μ₂ ω) (hξ_nn : ∀ ω ∈ Icc 0 ω₀, 0 ≤ ξ ω) :
    (withinHostToBetweenHostParams p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ).IsAdmissible := by
  have hthr := saddleNode_thr_of_omegaMax_pos hp (hω₀_pos.trans_le hω₀_le)
  have hinv := slowManifoldW_upper_inverse_zero hp.α_pos hp.μ_pos hp.Λ_pos hp.γ_pos hp.δ_pos hthr
  have hsub : Icc 0 ω₀ ⊆ Icc 0 ((p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ)) :=
    Icc_subset_Icc_right hω₀_le
  have hP_cont : ContinuousOn (fun ω ↦ fastEndemicP p ω 1) (Icc 0 ω₀) :=
    hinv.2.2.2.1.mono hsub
  have hg_cont : ContinuousOn (withinHostSlowRHS p) (Icc 0 ω₀) :=
    (continuousOn_withinHostSlowRHS hp hthr).mono hsub
  have hP_nn : ∀ ω ∈ Icc 0 ω₀, 0 ≤ fastEndemicP p ω 1 := fun ω hω ↦
    (Real.sqrt_nonneg (p.μ / p.α)).trans (hinv.2.1 ω (hsub hω)).1.1
  rw [BetweenHostParams.isAdmissible_iff]
  simp only [withinHostToBetweenHostParams_ω₀, withinHostToBetweenHostParams_r,
    withinHostToBetweenHostParams_μ₁, withinHostToBetweenHostParams_μ₃,
    withinHostToBetweenHostParams_ρ, withinHostToBetweenHostParams_βh,
    withinHostToBetweenHostParams_βe, withinHostToBetweenHostParams_σ,
    withinHostToBetweenHostParams_μ₂, withinHostToBetweenHostParams_ξ]
  refine ⟨hω₀_pos, hr, hμ₁, hμ₃, hρ, hβh, hβe, hσ, ?_, ?_, hμ₂_cont, hξ_cont,
    fun ω hω ↦ ?_, fun ω hω ↦ ?_, hμ₂_nn, hξ_nn⟩
  · exact hP_cont.congr fun ω _ ↦
      (withinHostToBetweenHostParams_P p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ ω).symm
  · exact hg_cont.congr fun ω _ ↦
      (withinHostToBetweenHostParams_g p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ ω).symm
  · rw [withinHostToBetweenHostParams_g]; exact hg_pos ω hω
  · rw [withinHostToBetweenHostParams_P]; exact hP_nn ω hω

/-- Endpoint-only admissibility criterion: positivity `0 < Cholera.withinHostSlowRHS p ω₀` at the
right endpoint `ω₀` already implies positivity on all of `[0, ω₀]` and admissibility of
`Cholera.withinHostToBetweenHostParams`. -/
theorem withinHostToBetweenHostParams_isAdmissible_of_rhs_pos {p : WithinHostParams} (hp : p.IsPos)
    {ω₀ r μ₁ μ₃ ρ βh βe σ : ℝ} {μ₂ ξ : ℝ → ℝ}
    (hω₀_pos : 0 < ω₀)
    (hω₀_le : ω₀ ≤ (p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ))
    (hg₀ : 0 < withinHostSlowRHS p ω₀)
    (hr : 0 < r) (hμ₁ : 0 < μ₁) (hμ₃ : 0 < μ₃)
    (hρ : 0 ≤ ρ) (hβh : 0 ≤ βh) (hβe : 0 ≤ βe) (hσ : 0 < σ)
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 ω₀)) (hξ_cont : ContinuousOn ξ (Icc 0 ω₀))
    (hμ₂_nn : ∀ ω ∈ Icc 0 ω₀, 0 ≤ μ₂ ω) (hξ_nn : ∀ ω ∈ Icc 0 ω₀, 0 ≤ ξ ω) :
    (withinHostToBetweenHostParams p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ).IsAdmissible :=
  withinHostToBetweenHostParams_isAdmissible hp hω₀_pos hω₀_le
    (withinHostSlowRHS_pos_on_Icc_of_pos hp hω₀_pos hω₀_le hg₀)
    hr hμ₁ hμ₃ hρ hβh hβe hσ hμ₂_cont hξ_cont hμ₂_nn hξ_nn

/-- **Slow-manifold consistency on `[0, ω₀]`**: for `q = withinHostToBetweenHostParams p ...`, every
immune status `ω ∈ [0, ω₀]` satisfies `slowManifoldW p (q.P ω) = ω`,
`q.g ω = p.κ * q.P ω - p.c * ω`, `0 < q.P ω`, and `0 < survivalKernel q ω` when `q.IsAdmissible`. -/
theorem withinHostToBetweenHostParams_slowManifold_link {p : WithinHostParams} (hp : p.IsPos)
    {ω₀ r μ₁ μ₃ ρ βh βe σ : ℝ} {μ₂ ξ : ℝ → ℝ}
    (hω₀_pos : 0 < ω₀)
    (hω₀_le : ω₀ ≤ (p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ))
    (hq : (withinHostToBetweenHostParams p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ).IsAdmissible)
    {ω : ℝ} (hω : ω ∈ Icc 0 ω₀) :
    let q := withinHostToBetweenHostParams p ω₀ r μ₁ μ₃ ρ βh βe σ μ₂ ξ
    slowManifoldW p (q.P ω) = ω ∧
    q.g ω = p.κ * q.P ω - p.c * ω ∧
    Real.sqrt (p.μ / p.α) ≤ q.P ω ∧
    0 < q.P ω ∧
    0 < maxTransitAge q ∧
    0 < survivalKernel q ω := by
  have hthr := saddleNode_thr_of_omegaMax_pos hp (hω₀_pos.trans_le hω₀_le)
  have hinv := slowManifoldW_upper_inverse_zero hp.α_pos hp.μ_pos hp.Λ_pos hp.γ_pos hp.δ_pos hthr
  have hmem := hinv.2.1 ω ⟨hω.1, hω.2.trans hω₀_le⟩
  have hP_pos : 0 < Real.sqrt (p.μ / p.α) := Real.sqrt_pos.mpr (div_pos hp.μ_pos hp.α_pos)
  refine ⟨?_, ?_, ?_, ?_, maxTransitAge_pos hq, survivalKernel_pos hq (by simpa using hω)⟩
  · simpa only [withinHostToBetweenHostParams_P] using hmem.2
  · simp only [withinHostToBetweenHostParams_g, withinHostToBetweenHostParams_P,
      withinHostSlowRHS_def]
  · simpa only [withinHostToBetweenHostParams_P] using hmem.1.1
  · rw [withinHostToBetweenHostParams_P]; exact hP_pos.trans_le hmem.1.1

/-- Concrete multiscale cholera parameter realization built from `Cholera.choleraSimParams` with
recovery threshold `ω₀ = 0.5`, constant unit mortality/shedding `μ₂ ≡ 1`, `ξ ≡ 1`, and permanent
immunity `ρ = 0`. -/
def choleraMultiscaleParams : BetweenHostParams :=
  withinHostToBetweenHostParams choleraSimParams 0.5 1 1 1 0 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1)

/-- Defining equality for `Cholera.choleraMultiscaleParams`. -/
theorem choleraMultiscaleParams_def :
    choleraMultiscaleParams =
      withinHostToBetweenHostParams choleraSimParams 0.5 1 1 1 0 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) :=
  rfl

/-- For `Cholera.choleraSimParams`, the recovery bound `ω₀ = 0.5` lies strictly below the
slow-manifold tip `(Λ √(α / μ) - 2 γ) / (2 δ)`. -/
theorem choleraSimParams_omegaMax_ge_half :
    (0.5 : ℝ) ≤ (choleraSimParams.Λ * Real.sqrt (choleraSimParams.α / choleraSimParams.μ) -
      2 * choleraSimParams.γ) / (2 * choleraSimParams.δ) := by
  rw [choleraSimParams_Λ, choleraSimParams_α, choleraSimParams_μ, choleraSimParams_γ,
    choleraSimParams_δ, le_div_iff₀ (by norm_num)]
  have hsqrt : (1.3 : ℝ) < Real.sqrt (1 / 0.1) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- On `[0, 0.5]`, `Cholera.withinHostSlowRHS choleraSimParams ω` is strictly positive. -/
theorem choleraSimParams_withinHostSlowRHS_pos_on_Icc :
    ∀ ω ∈ Icc (0 : ℝ) 0.5, 0 < withinHostSlowRHS choleraSimParams ω := by
  have hrhs_half : 0 < withinHostSlowRHS choleraSimParams 0.5 := by
    rw [withinHostSlowRHS_def, fastEndemicP_def, fastGamma_def, choleraSimParams_κ,
      choleraSimParams_c, choleraSimParams_α, choleraSimParams_Λ, choleraSimParams_γ,
      choleraSimParams_δ]
    have hsqrt_nn : 0 ≤ Real.sqrt (fastDiscriminant choleraSimParams 0.5) := Real.sqrt_nonneg _
    have hP_ge : (10 / 13 : ℝ) ≤ (1 * 1 + 1 * Real.sqrt (fastDiscriminant choleraSimParams 0.5)) /
        (2 * (0.5 + 0.3 * 0.5) * 1) := by
      rw [show (2 * ((0.5 : ℝ) + 0.3 * 0.5) * 1) = 1.3 by norm_num, le_div_iff₀ (by norm_num)]
      linarith
    linarith
  exact withinHostSlowRHS_pos_on_Icc_of_pos choleraSimParams_isPos (by norm_num)
    choleraSimParams_omegaMax_ge_half hrhs_half

/-- `Cholera.choleraMultiscaleParams` is admissible. -/
theorem choleraMultiscaleParams_isAdmissible : choleraMultiscaleParams.IsAdmissible := by
  rw [choleraMultiscaleParams_def]
  exact withinHostToBetweenHostParams_isAdmissible choleraSimParams_isPos (by norm_num)
    choleraSimParams_omegaMax_ge_half choleraSimParams_withinHostSlowRHS_pos_on_Icc
    zero_lt_one zero_lt_one zero_lt_one le_rfl zero_le_one zero_le_one zero_lt_one
    continuousOn_const continuousOn_const (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)

/-- `Cholera.choleraMultiscaleParams` satisfies permanent immunity (`ρ = 0`). -/
theorem choleraMultiscaleParams_isNoWaning : choleraMultiscaleParams.IsNoWaning := rfl

/-- The multiscale benchmark `Cholera.choleraMultiscaleParams` has strictly positive maximal transit
time `maxTransitAge choleraMultiscaleParams > 0`. -/
theorem choleraMultiscaleParams_maxTransitAge_pos :
    0 < maxTransitAge choleraMultiscaleParams :=
  maxTransitAge_pos choleraMultiscaleParams_isAdmissible

/-- The multiscale benchmark `Cholera.choleraMultiscaleParams` has strictly positive basic
reproduction number `0 < reproductionNumber choleraMultiscaleParams`. -/
theorem choleraMultiscaleParams_reproductionNumber_pos :
    0 < reproductionNumber choleraMultiscaleParams := by
  have hq := choleraMultiscaleParams_isAdmissible
  let f : ℝ → ℝ := fun ω ↦ choleraMultiscaleParams.P ω * survivalKernel choleraMultiscaleParams ω
  have hcont : ContinuousOn f (Icc 0 choleraMultiscaleParams.ω₀) :=
    hq.P_cont.mul (continuousOn_survivalKernel hq)
  have hne : (Icc (0 : ℝ) choleraMultiscaleParams.ω₀).Nonempty := ⟨0, le_rfl, hq.ω₀_pos.le⟩
  obtain ⟨ω_min, hω_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hP_pos : 0 < choleraMultiscaleParams.P ω_min := by
    have hlink := withinHostToBetweenHostParams_slowManifold_link choleraSimParams_isPos
      (by norm_num) choleraSimParams_omegaMax_ge_half
      (choleraMultiscaleParams_def ▸ hq)
      (by simpa only [choleraMultiscaleParams_def, withinHostToBetweenHostParams_ω₀] using hω_min)
    simpa only [← choleraMultiscaleParams_def] using hlink.2.2.2.1
  have hf_min_pos : 0 < f ω_min := mul_pos hP_pos (survivalKernel_pos hq hω_min)
  have hint_f : IntervalIntegrable f volume 0 choleraMultiscaleParams.ω₀ := by
    have hcont_u : ContinuousOn f (uIcc 0 choleraMultiscaleParams.ω₀) := by
      rwa [uIcc_of_le hq.ω₀_pos.le]
    exact hcont_u.intervalIntegrable
  have hint_pos : 0 < ∫ ω in (0 : ℝ)..choleraMultiscaleParams.ω₀, f ω := by
    have hconst : ∫ _ in (0 : ℝ)..choleraMultiscaleParams.ω₀, f ω_min =
        choleraMultiscaleParams.ω₀ * f ω_min := by simp
    have hmono : ∫ _ in (0 : ℝ)..choleraMultiscaleParams.ω₀, f ω_min ≤
        ∫ ω in (0 : ℝ)..choleraMultiscaleParams.ω₀, f ω :=
      intervalIntegral.integral_mono_on hq.ω₀_pos.le intervalIntegrable_const hint_f
        fun ω hω ↦ isMinOn_iff.mp hmin ω hω
    linarith [mul_pos hq.ω₀_pos hf_min_pos]
  rw [reproductionNumber_def]
  have hξ : (fun ω ↦ choleraMultiscaleParams.ξ ω * choleraMultiscaleParams.P ω *
      survivalKernel choleraMultiscaleParams ω) = f := by
    ext ω
    change (1 : ℝ) * choleraMultiscaleParams.P ω * survivalKernel choleraMultiscaleParams ω = _
    ring
  have h1 : choleraMultiscaleParams.r * choleraMultiscaleParams.βh /
      choleraMultiscaleParams.μ₁ = 1 := by
    rw [choleraMultiscaleParams_def]; simp
  have h2 : choleraMultiscaleParams.r * choleraMultiscaleParams.βe /
      (choleraMultiscaleParams.μ₁ * choleraMultiscaleParams.σ) = 1 := by
    rw [choleraMultiscaleParams_def]; simp
  change (choleraMultiscaleParams.r * choleraMultiscaleParams.βh /
      choleraMultiscaleParams.μ₁) * (∫ ω in (0 : ℝ)..choleraMultiscaleParams.ω₀, f ω) +
    (choleraMultiscaleParams.r * choleraMultiscaleParams.βe /
      (choleraMultiscaleParams.μ₁ * choleraMultiscaleParams.σ)) *
      (∫ ω in (0 : ℝ)..choleraMultiscaleParams.ω₀,
        choleraMultiscaleParams.ξ ω * choleraMultiscaleParams.P ω *
          survivalKernel choleraMultiscaleParams ω) > 0
  rw [hξ, h1, h2]
  linarith

end

end Papers.arxiv_2105_12675.Cholera

end
