module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, "Existence and congruence of
   global attractors for damped and forced integrable and nonintegrable discrete nonlinear
   Schrödinger equations", arXiv:2103.03533, https://arxiv.org/abs/2103.03533, DOI:
   https://doi.org/10.1007/s10884-021-10104-3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2103.03533/README.md.
-/

public import PaperLib.Dynamics.Semigroup.GlobalAttractor
public import Papers.arxiv_2103_03533.WellPosedness

import PaperLib.Dynamics.Semigroup.OmegaLimit
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Absorbing Set, Asymptotic Compactness, and Global Attractor for dfDNLS

Existence of a bounded absorbing ball in `ℓ²(ℤ; ℂ)`, asymptotic tail-end decay, asymptotic
compactness, and existence and uniqueness of the compact global attractor `𝒜_γ` for the damped
and forced discrete nonlinear Schrödinger (dfDNLS) semigroup `{S_γ(t)}_{t ≥ 0}`.

## Main declarations

- `Papers.«arxiv-2103.03533».dnlsAsymRadiusSq`: asymptotic squared radius `(4 / δ²) ‖g‖²`.
- `Papers.«arxiv-2103.03533».norm_sq_dfDNLSSemigroup_le`,
  `Papers.«arxiv-2103.03533».isAbsorbingSet_closedBall_dfDNLSSemigroup`,
  `Papers.«arxiv-2103.03533».isUltimatelyDissipative_dfDNLSSemigroup`,
  `Papers.«arxiv-2103.03533».norm_dfDNLSSemigroup_le_of_le`,
  `Papers.«arxiv-2103.03533».isForwardInvariant_closedBall_dfDNLSSemigroup`: Lemma 5.1
  (`\label{Lemma:asymboundgamma}`).
- `Papers.«arxiv-2103.03533».asymTail_dfDNLSSemigroup`: Lemma 5.2
  (`\label{Lemma:asymtailgamma}`).
- `Papers.«arxiv-2103.03533».isAsymptoticallyCompact_dfDNLSSemigroup`: Proposition 5.1
  (`\label{Proposition:asymcompgamma}`).
- `Papers.«arxiv-2103.03533».dnlsAttractor`,
  `Papers.«arxiv-2103.03533».existsUnique_dnlsAttractor`: Theorem 5.1
  (`\label{Theorem:attractorDNLS}`).

## Source correspondence

- `main.tex` (`arXiv:2103.03533`), Section 5
  (`\label{Lemma:asymboundgamma}`, `\label{Lemma:asymtailgamma}`,
  `\label{Proposition:asymcompgamma}`, `\label{Theorem:attractorDNLS}`, equations (44)–(48)).

## Formalization notes

- None.
-/

namespace Papers.arxiv_2103_03533

open scoped ENNReal NNReal

public section

/-! ### Lemma 5.1: Absorbing Ball and Ultimate Dissipativity -/

/-- Asymptotic squared radius `ρ̃² = (4 / δ²) ‖g‖²` for dfDNLS (`main.tex` §5). -/
@[expose] noncomputable def dnlsAsymRadiusSq (δ : ℝ) (g : LatticeL2) : ℝ :=
  (4 / δ ^ 2) * ‖g‖ ^ 2

theorem dnlsAsymRadiusSq_def (δ : ℝ) (g : LatticeL2) :
    dnlsAsymRadiusSq δ g = (4 / δ ^ 2) * ‖g‖ ^ 2 :=
  rfl

theorem dnlsAsymRadiusSq_nonneg (δ : ℝ) (g : LatticeL2) :
    0 ≤ dnlsAsymRadiusSq δ g := by
  dsimp [dnlsAsymRadiusSq]
  positivity

/-- Exponential energy decay bound along the dfDNLS semigroup (`main.tex` eq. (47)). -/
theorem norm_sq_dfDNLSSemigroup_le (γ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (g φ₀ : LatticeL2) {t : ℝ} (ht : 0 ≤ t) :
    ‖dfDNLSSemigroup γ δ g t φ₀‖ ^ 2 ≤
      ‖φ₀‖ ^ 2 * Real.exp (-δ * t) + dnlsAsymRadiusSq δ g * (1 - Real.exp (-δ * t)) := by
  dsimp [dnlsAsymRadiusSq]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [dfDNLSSemigroup_zero]
  · have hcont0 : ContinuousWithinAt (fun s ↦ dfDNLSSemigroup γ δ g s φ₀) (Set.Ici 0) 0 :=
      (hasDerivWithinAt_dfDNLSSemigroup (γ := γ) hδ g φ₀ le_rfl).continuousWithinAt
    have hcont_gt : ContinuousWithinAt (fun s ↦ dfDNLSSemigroup γ δ g s φ₀) (Set.Ioi 0) 0 :=
      hcont0.mono Set.Ioi_subset_Ici_self
    have hlim_phi :
        Filter.Tendsto (fun s ↦ dfDNLSSemigroup γ δ g s φ₀)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds φ₀) := by
      simpa only [ContinuousWithinAt, dfDNLSSemigroup_zero] using hcont_gt
    have hlim_rhs :
        Filter.Tendsto
          (fun t₀ ↦
            ‖dfDNLSSemigroup γ δ g t₀ φ₀‖ ^ 2 * Real.exp (-δ * (t - t₀)) +
              (4 / δ ^ 2) * ‖g‖ ^ 2 * (1 - Real.exp (-δ * (t - t₀))))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (‖φ₀‖ ^ 2 * Real.exp (-δ * t) +
            (4 / δ ^ 2) * ‖g‖ ^ 2 * (1 - Real.exp (-δ * t)))) := by
      have hexp :
          Filter.Tendsto (fun t₀ : ℝ ↦ Real.exp (-δ * (t - t₀)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-δ * t))) := by
        have hlin :
            Filter.Tendsto (fun t₀ : ℝ ↦ -δ * (t - t₀))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (-δ * t)) := by
          have h1 :
              Filter.Tendsto (fun t₀ : ℝ ↦ -δ * (t - t₀)) (nhds 0) (nhds (-δ * (t - 0))) :=
            (continuous_const.mul (continuous_const.sub continuous_id)).tendsto 0
          rw [sub_zero] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        exact (Real.continuous_exp.tendsto _).comp hlin
      have hnorm_sq :
          Filter.Tendsto (fun t₀ ↦ ‖dfDNLSSemigroup γ δ g t₀ φ₀‖ ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (‖φ₀‖ ^ 2)) :=
        ((continuous_norm.pow 2).tendsto φ₀).comp hlim_phi
      have hsub :
          Filter.Tendsto (fun t₀ : ℝ ↦ 1 - Real.exp (-δ * (t - t₀)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - Real.exp (-δ * t))) :=
        tendsto_const_nhds.sub hexp
      exact (hnorm_sq.mul hexp).add (tendsto_const_nhds.mul hsub)
    have hev :
        ∀ᶠ t₀ : ℝ in nhdsWithin 0 (Set.Ioi 0),
          ‖dfDNLSSemigroup γ δ g t φ₀‖ ^ 2 ≤
            ‖dfDNLSSemigroup γ δ g t₀ φ₀‖ ^ 2 * Real.exp (-δ * (t - t₀)) +
              (4 / δ ^ 2) * ‖g‖ ^ 2 * (1 - Real.exp (-δ * (t - t₀))) := by
      filter_upwards [Ioo_mem_nhdsGT ht_pos] with t₀ ht₀
      let ψ : ℝ → LatticeL2 := fun s ↦ dfDNLSSemigroup γ δ g (t₀ + s) φ₀
      have hψ_deriv : ∀ s ≥ 0, HasDerivAt ψ (dnlsField γ δ g (ψ s)) s := by
        intro s hs
        have hd := hasDerivAt_dfDNLSSemigroup_of_pos (γ := γ) hδ g φ₀ (t := t₀ + s)
          (by linarith [ht₀.1])
        have hadd : HasDerivAt (fun u : ℝ ↦ t₀ + u) 1 s := by
          simpa using (hasDerivAt_id s).const_add t₀
        have hcomp : HasDerivAt (fun u : ℝ ↦ dfDNLSSemigroup γ δ g (t₀ + u) φ₀)
            ((1 : ℝ) • dnlsField γ δ g (dfDNLSSemigroup γ δ g (t₀ + s) φ₀)) s :=
          hd.scomp s hadd
        simpa only [ψ, one_smul] using hcomp
      have hsol := norm_sq_dnls_solution_le hδ hψ_deriv (sub_nonneg.mpr ht₀.2.le)
      have ht_eq : t₀ + (t - t₀) = t := add_sub_cancel t₀ t
      simpa only [ψ, add_zero, ht_eq] using hsol
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs hev

/-- **Lemma 5.1 (`\label{Lemma:asymboundgamma}`, part 1)**: Every closed ball
`Metric.closedBall 0 r̃` with `r̃ > 0` and `dnlsAsymRadiusSq δ g < r̃ ^ 2` is an absorbing set
for `dfDNLSSemigroup γ δ g`. -/
theorem isAbsorbingSet_closedBall_dfDNLSSemigroup (γ : ℝ) {δ r_tilde : ℝ} (hδ : 0 < δ)
    (hr_pos : 0 < r_tilde) (g : LatticeL2) (hr : dnlsAsymRadiusSq δ g < r_tilde ^ 2) :
    Dynamics.Semigroup.IsAbsorbingSet (dfDNLSSemigroup γ δ g) (Metric.closedBall 0 r_tilde) := by
  rw [Dynamics.Semigroup.isAbsorbingSet_iff]
  intro B hB
  obtain ⟨R₀, hR₀⟩ := hB.subset_closedBall 0
  let ρ2 := dnlsAsymRadiusSq δ g
  let R := max R₀ (r_tilde + 1)
  have hR_gt : r_tilde < R := lt_of_lt_of_le (by linarith) (le_max_right R₀ (r_tilde + 1))
  have hR_pos : 0 < R := hr_pos.trans hR_gt
  have hR_sq_gt : r_tilde ^ 2 < R ^ 2 := by nlinarith
  have hden_pos : 0 < r_tilde ^ 2 - ρ2 := sub_pos.mpr hr
  let t₀ := max 0 ((1 / δ) * Real.log ((R ^ 2 - ρ2) / (r_tilde ^ 2 - ρ2)))
  refine ⟨t₀, le_max_left _ _, fun t ht ↦ ?_⟩
  rintro _ ⟨φ₀, hφ₀, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hφ₀_le_R : ‖φ₀‖ ≤ R := by
    have h1 := hR₀ hφ₀
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    exact h1.trans (le_max_left R₀ (r_tilde + 1))
  have hφ₀_sq : ‖φ₀‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg φ₀]
  have ht_ge_log : (1 / δ) * Real.log ((R ^ 2 - ρ2) / (r_tilde ^ 2 - ρ2)) ≤ t :=
    (le_max_right _ _).trans ht
  have hexp_le :
      Real.exp (-δ * t) ≤ (r_tilde ^ 2 - ρ2) / (R ^ 2 - ρ2) := by
    have hmul : Real.log ((R ^ 2 - ρ2) / (r_tilde ^ 2 - ρ2)) ≤ δ * t := by
      have h1 := mul_le_mul_of_nonneg_left ht_ge_log hδ.le
      rw [← mul_assoc, mul_one_div_cancel hδ.ne', one_mul] at h1
      exact h1
    have hlog_inv :
        -δ * t ≤ Real.log ((r_tilde ^ 2 - ρ2) / (R ^ 2 - ρ2)) := by
      rw [← inv_div, Real.log_inv]
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_inv
    rwa [Real.exp_log (div_pos hden_pos (by linarith))] at hexp
  have ht0 : 0 ≤ t := (le_max_left 0 _).trans ht
  have hsem := norm_sq_dfDNLSSemigroup_le γ hδ g φ₀ ht0
  have hR_sub_nonneg : 0 ≤ R ^ 2 - ρ2 := by linarith
  have hsq_le : ‖dfDNLSSemigroup γ δ g t φ₀‖ ^ 2 ≤ r_tilde ^ 2 := by
    calc
      ‖dfDNLSSemigroup γ δ g t φ₀‖ ^ 2
        ≤ ‖φ₀‖ ^ 2 * Real.exp (-δ * t) + ρ2 * (1 - Real.exp (-δ * t)) := hsem
      _ = ρ2 + (‖φ₀‖ ^ 2 - ρ2) * Real.exp (-δ * t) := by ring
      _ ≤ ρ2 + (R ^ 2 - ρ2) * Real.exp (-δ * t) := by gcongr
      _ ≤ ρ2 + (R ^ 2 - ρ2) * ((r_tilde ^ 2 - ρ2) / (R ^ 2 - ρ2)) := by gcongr
      _ = r_tilde ^ 2 := by
          have hne : R ^ 2 - ρ2 ≠ 0 := by linarith
          field_simp [hne]
          ring
  nlinarith [norm_nonneg (dfDNLSSemigroup γ δ g t φ₀)]

/-- The dfDNLS semigroup `{S_γ(t)}_{t ≥ 0}` is ultimately dissipative on `LatticeL2`. -/
theorem isUltimatelyDissipative_dfDNLSSemigroup (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) (g : LatticeL2) :
    Dynamics.Semigroup.IsUltimatelyDissipative (dfDNLSSemigroup γ δ g) := by
  let r_tilde := Real.sqrt (dnlsAsymRadiusSq δ g) + 1
  have hr_pos : 0 < r_tilde := by positivity
  have hr_sq : dnlsAsymRadiusSq δ g < r_tilde ^ 2 := by
    have hsq : Real.sqrt (dnlsAsymRadiusSq δ g) ^ 2 = dnlsAsymRadiusSq δ g :=
      Real.sq_sqrt (dnlsAsymRadiusSq_nonneg δ g)
    nlinarith [Real.sqrt_nonneg (dnlsAsymRadiusSq δ g)]
  exact Dynamics.Semigroup.isUltimatelyDissipative_iff.mpr
    ⟨Metric.closedBall 0 r_tilde, Metric.isBounded_closedBall,
      isAbsorbingSet_closedBall_dfDNLSSemigroup γ hδ hr_pos g hr_sq⟩

/-- **Lemma 5.1 (`\label{Lemma:asymboundgamma}`, part 2, eq. (45)–(46))**: Whenever
`(2 / δ) * ‖g‖ ≤ ‖φ₀‖`, the `ℓ²` norm of `dfDNLSSemigroup γ δ g t φ₀` does not exceed `‖φ₀‖`
for any `t ≥ 0`. -/
theorem norm_dfDNLSSemigroup_le_of_le (γ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (g φ₀ : LatticeL2) (hφ₀ : (2 / δ) * ‖g‖ ≤ ‖φ₀‖) {t : ℝ} (ht : 0 ≤ t) :
    ‖dfDNLSSemigroup γ δ g t φ₀‖ ≤ ‖φ₀‖ := by
  have hrad_le : dnlsAsymRadiusSq δ g ≤ ‖φ₀‖ ^ 2 := by
    have hid : dnlsAsymRadiusSq δ g = ((2 / δ) * ‖g‖) ^ 2 := by
      dsimp [dnlsAsymRadiusSq]
      ring
    rw [hid]
    have hnonneg : 0 ≤ (2 / δ) * ‖g‖ := by positivity
    nlinarith
  have h1m_nonneg : 0 ≤ 1 - Real.exp (-δ * t) := by
    have : Real.exp (-δ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hsq : ‖dfDNLSSemigroup γ δ g t φ₀‖ ^ 2 ≤ ‖φ₀‖ ^ 2 := by
    calc
      ‖dfDNLSSemigroup γ δ g t φ₀‖ ^ 2
        ≤ ‖φ₀‖ ^ 2 * Real.exp (-δ * t) +
            dnlsAsymRadiusSq δ g * (1 - Real.exp (-δ * t)) :=
          norm_sq_dfDNLSSemigroup_le γ hδ g φ₀ ht
      _ ≤ ‖φ₀‖ ^ 2 * Real.exp (-δ * t) + ‖φ₀‖ ^ 2 * (1 - Real.exp (-δ * t)) := by
          gcongr
      _ = ‖φ₀‖ ^ 2 := by ring
  nlinarith [norm_nonneg (dfDNLSSemigroup γ δ g t φ₀), norm_nonneg φ₀]

/-- Any closed ball `Metric.closedBall 0 R` (`0 ≤ R`) with `dnlsAsymRadiusSq δ g ≤ R ^ 2` is
forward invariant under `dfDNLSSemigroup γ δ g`. -/
theorem isForwardInvariant_closedBall_dfDNLSSemigroup (γ : ℝ) {δ R : ℝ} (hδ : 0 < δ)
    (hR0 : 0 ≤ R) (g : LatticeL2) (hR : dnlsAsymRadiusSq δ g ≤ R ^ 2) :
    IsForwardInvariant (dfDNLSSemigroup γ δ g) (Metric.closedBall 0 R) := by
  intro t ht φ₀ hφ₀
  rw [Metric.mem_closedBall, dist_zero_right] at hφ₀ ⊢
  have hφ₀_sq : ‖φ₀‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg φ₀]
  have h1m_nonneg : 0 ≤ 1 - Real.exp (-δ * t) := by
    have : Real.exp (-δ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hexp_nonneg : 0 ≤ Real.exp (-δ * t) := (Real.exp_pos _).le
  have hsq : ‖dfDNLSSemigroup γ δ g t φ₀‖ ^ 2 ≤ R ^ 2 := by
    calc
      ‖dfDNLSSemigroup γ δ g t φ₀‖ ^ 2
        ≤ ‖φ₀‖ ^ 2 * Real.exp (-δ * t) +
            dnlsAsymRadiusSq δ g * (1 - Real.exp (-δ * t)) :=
          norm_sq_dfDNLSSemigroup_le γ hδ g φ₀ ht
      _ ≤ R ^ 2 * Real.exp (-δ * t) + R ^ 2 * (1 - Real.exp (-δ * t)) := by
          gcongr
      _ = R ^ 2 := by ring
  nlinarith [norm_nonneg (dfDNLSSemigroup γ δ g t φ₀)]

/-! ### Lemma 5.2: Spatial Cutoff Energy Weight and Asymptotic Tail Decay -/

private noncomputable def tailCutoff (K : ℕ) (n : ℤ) : ℝ :=
  max 0 (min 1 (((|n| : ℝ) - (K : ℝ)) / (K : ℝ)))

private lemma tailCutoff_nonneg (K : ℕ) (n : ℤ) : 0 ≤ tailCutoff K n :=
  le_max_left 0 _

private lemma tailCutoff_le_one (K : ℕ) (n : ℤ) : tailCutoff K n ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma tailCutoff_eq_zero_of_abs_le {K : ℕ} (hK : 1 ≤ K) {n : ℤ} (hn : |n| ≤ (K : ℤ)) :
    tailCutoff K n = 0 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_real : (|n| : ℝ) ≤ (K : ℝ) := by exact_mod_cast hn
  have hdiv : ((|n| : ℝ) - (K : ℝ)) / (K : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hK_pos.le
  dsimp [tailCutoff]
  exact max_eq_left ((min_le_right 1 _).trans hdiv)

private lemma tailCutoff_eq_one_of_two_mul_le_abs {K : ℕ} (hK : 1 ≤ K) {n : ℤ}
    (hn : 2 * (K : ℤ) ≤ |n|) :
    tailCutoff K n = 1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_real : 2 * (K : ℝ) ≤ (|n| : ℝ) := by exact_mod_cast hn
  have hdiv : 1 ≤ ((|n| : ℝ) - (K : ℝ)) / (K : ℝ) :=
    (le_div_iff₀ hK_pos).mpr (by linarith)
  dsimp [tailCutoff]
  rw [min_eq_left hdiv, max_eq_right zero_le_one]

private lemma abs_clamp01_sub_le (a b : ℝ) :
    |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have hmin : |min 1 a - min 1 b| ≤ |a - b| := by
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right ha, min_eq_right hb]
  have hmax : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |min 1 a - min 1 b| := by
    rcases le_total 0 (min 1 a) with ha | ha <;> rcases le_total 0 (min 1 b) with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
  exact hmax.trans hmin

private lemma abs_tailCutoff_add_one_sub_le {K : ℕ} (hK : 1 ≤ K) (n : ℤ) :
    |tailCutoff K (n + 1) - tailCutoff K n| ≤ 1 / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have habs_int : |(|(n + 1 : ℤ)| : ℝ) - (|n| : ℝ)| ≤ 1 := by
    have h1 : |n + 1| - |n| ≤ 1 := by
      have := abs_sub_abs_le_abs_sub (n + 1) n
      simpa using this
    have h2 : |n| - |n + 1| ≤ 1 := by
      have := abs_sub_abs_le_abs_sub n (n + 1)
      simpa using this
    have h1r : (|(n + 1 : ℤ)| : ℝ) - (|n| : ℝ) ≤ 1 := by exact_mod_cast h1
    have h2r : (|n| : ℝ) - (|(n + 1 : ℤ)| : ℝ) ≤ 1 := by exact_mod_cast h2
    exact abs_le.mpr ⟨by linarith, h1r⟩
  have hab :
      |(((|(n + 1 : ℤ)| : ℝ) - (K : ℝ)) / (K : ℝ)) - (((|n| : ℝ) - (K : ℝ)) / (K : ℝ))| ≤
        1 / (K : ℝ) := by
    have hdiff :
        (((|(n + 1 : ℤ)| : ℝ) - (K : ℝ)) / (K : ℝ)) - (((|n| : ℝ) - (K : ℝ)) / (K : ℝ)) =
          ((|(n + 1 : ℤ)| : ℝ) - (|n| : ℝ)) / (K : ℝ) := by ring
    rw [hdiff, abs_div, abs_of_pos hK_pos]
    exact div_le_div_of_nonneg_right habs_int hK_pos.le
  dsimp [tailCutoff]
  exact (abs_clamp01_sub_le _ _).trans hab

private noncomputable def tailWeight (K : ℕ) (φ : LatticeL2) : ℝ :=
  ∑' n : ℤ, tailCutoff K n * ‖φ n‖ ^ 2

private noncomputable def tailWeightPartial (K N : ℕ) (φ : LatticeL2) : ℝ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), tailCutoff K n * ‖φ n‖ ^ 2

private lemma summable_tailWeight (K : ℕ) (φ : LatticeL2) :
    Summable (fun n : ℤ ↦ tailCutoff K n * ‖φ n‖ ^ 2) :=
  Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (tailCutoff_nonneg K n) (sq_nonneg _))
    (fun n ↦ mul_le_of_le_one_left (sq_nonneg _) (tailCutoff_le_one K n))
    (summable_norm_sq φ)

private lemma tailWeight_nonneg (K : ℕ) (φ : LatticeL2) : 0 ≤ tailWeight K φ :=
  tsum_nonneg fun n ↦ mul_nonneg (tailCutoff_nonneg K n) (sq_nonneg _)

private lemma tailWeight_le_norm_sq (K : ℕ) (φ : LatticeL2) : tailWeight K φ ≤ ‖φ‖ ^ 2 := by
  rw [tailWeight, norm_sq_eq_tsum]
  exact (summable_tailWeight K φ).tsum_le_tsum
    (fun n ↦ mul_le_of_le_one_left (sq_nonneg _) (tailCutoff_le_one K n))
    (summable_norm_sq φ)

private lemma abs_tailWeight_sub_le_of_pos (K : ℕ) (x y : LatticeL2) {c : ℝ} (hc_pos : 0 < c)
    (hc_eq : c = ‖x - y‖) :
    |tailWeight K x - tailWeight K y| ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2 + 1) * c := by
  let g_term : ℤ → ℝ := fun n ↦ tailCutoff K n * ‖x n‖ ^ 2 - tailCutoff K n * ‖y n‖ ^ 2
  have hterm_le : ∀ n : ℤ,
      |g_term n| ≤ c * (‖x n‖ ^ 2 + ‖y n‖ ^ 2) + (1 / (2 * c)) * ‖(x - y) n‖ ^ 2 := by
    intro n
    have hdiff : |g_term n| = tailCutoff K n * |‖x n‖ ^ 2 - ‖y n‖ ^ 2| := by
      dsimp [g_term]
      rw [← mul_sub, abs_mul, abs_of_nonneg (tailCutoff_nonneg K n)]
    have hsq_diff : |‖x n‖ ^ 2 - ‖y n‖ ^ 2| ≤ (‖x n‖ + ‖y n‖) * ‖(x - y) n‖ := by
      have h1 : ‖x n‖ ^ 2 - ‖y n‖ ^ 2 = (‖x n‖ + ‖y n‖) * (‖x n‖ - ‖y n‖) := by ring
      have hsub : (x - y) n = x n - y n := rfl
      rw [h1, hsub, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hyoung :
        (‖x n‖ + ‖y n‖) * ‖(x - y) n‖ ≤
          c * (‖x n‖ ^ 2 + ‖y n‖ ^ 2) + (1 / (2 * c)) * ‖(x - y) n‖ ^ 2 := by
      have h1 : 0 ≤ (c * (‖x n‖ + ‖y n‖) - ‖(x - y) n‖) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ c ^ 2 * (‖x n‖ - ‖y n‖) ^ 2 := by positivity
      have h3 :
          2 * c * ((‖x n‖ + ‖y n‖) * ‖(x - y) n‖) ≤
            2 * c ^ 2 * (‖x n‖ ^ 2 + ‖y n‖ ^ 2) + ‖(x - y) n‖ ^ 2 := by
        linarith
      have h4 := div_le_div_of_nonneg_right h3 (by positivity : 0 ≤ 2 * c)
      calc
        (‖x n‖ + ‖y n‖) * ‖(x - y) n‖
          = (2 * c * ((‖x n‖ + ‖y n‖) * ‖(x - y) n‖)) / (2 * c) := by
              field_simp [hc_pos.ne']
        _ ≤ (2 * c ^ 2 * (‖x n‖ ^ 2 + ‖y n‖ ^ 2) + ‖(x - y) n‖ ^ 2) / (2 * c) := h4
        _ = c * (‖x n‖ ^ 2 + ‖y n‖ ^ 2) + (1 / (2 * c)) * ‖(x - y) n‖ ^ 2 := by
              field_simp [hc_pos.ne']
    calc
      |g_term n|
        = tailCutoff K n * |‖x n‖ ^ 2 - ‖y n‖ ^ 2| := hdiff
      _ ≤ 1 * |‖x n‖ ^ 2 - ‖y n‖ ^ 2| :=
          mul_le_mul_of_nonneg_right (tailCutoff_le_one K n) (abs_nonneg _)
      _ = |‖x n‖ ^ 2 - ‖y n‖ ^ 2| := one_mul _
      _ ≤ (‖x n‖ + ‖y n‖) * ‖(x - y) n‖ := hsq_diff
      _ ≤ c * (‖x n‖ ^ 2 + ‖y n‖ ^ 2) + (1 / (2 * c)) * ‖(x - y) n‖ ^ 2 := hyoung
  have hsum1 : Summable (fun n : ℤ ↦ c * (‖x n‖ ^ 2 + ‖y n‖ ^ 2)) :=
    ((summable_norm_sq x).add (summable_norm_sq y)).mul_left c
  have hsum2 : Summable (fun n : ℤ ↦ (1 / (2 * c)) * ‖(x - y) n‖ ^ 2) :=
    (summable_norm_sq (x - y)).mul_left (1 / (2 * c))
  have hsum_rhs :
      Summable (fun n : ℤ ↦
        c * (‖x n‖ ^ 2 + ‖y n‖ ^ 2) + (1 / (2 * c)) * ‖(x - y) n‖ ^ 2) :=
    hsum1.add hsum2
  have hsum_abs : Summable (fun n : ℤ ↦ |g_term n|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hsum_rhs
  have hsum_norm : Summable (fun n : ℤ ↦ ‖g_term n‖) := by
    simpa only [Real.norm_eq_abs] using hsum_abs
  have habs_le_tsum : |tailWeight K x - tailWeight K y| ≤ ∑' n : ℤ, |g_term n| := by
    have hsub_tsum : tailWeight K x - tailWeight K y = ∑' n : ℤ, g_term n :=
      ((summable_tailWeight K x).tsum_sub (summable_tailWeight K y)).symm
    rw [hsub_tsum, ← Real.norm_eq_abs]
    have hnorm := norm_tsum_le_tsum_norm hsum_norm
    simpa only [Real.norm_eq_abs] using hnorm
  have htsum_rhs_eq :
      (∑' n : ℤ, (c * (‖x n‖ ^ 2 + ‖y n‖ ^ 2) + (1 / (2 * c)) * ‖(x - y) n‖ ^ 2)) =
        (‖x‖ ^ 2 + ‖y‖ ^ 2 + 1 / 2) * c := by
    rw [hsum1.tsum_add hsum2, tsum_mul_left,
      Summable.tsum_add (summable_norm_sq x) (summable_norm_sq y),
      tsum_mul_left, ← norm_sq_eq_tsum x, ← norm_sq_eq_tsum y, ← norm_sq_eq_tsum (x - y), ← hc_eq]
    field_simp [hc_pos.ne']
  have htsum_bound : (∑' n : ℤ, |g_term n|) ≤
      ∑' n : ℤ, (c * (‖x n‖ ^ 2 + ‖y n‖ ^ 2) + (1 / (2 * c)) * ‖(x - y) n‖ ^ 2) :=
    hsum_abs.tsum_le_tsum hterm_le hsum_rhs
  have hhalf : (‖x‖ ^ 2 + ‖y‖ ^ 2 + 1 / 2) * c ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2 + 1) * c := by
    nlinarith [hc_pos]
  exact (habs_le_tsum.trans (htsum_bound.trans_eq htsum_rhs_eq)).trans hhalf

private lemma abs_tailWeight_sub_le (K : ℕ) (x y : LatticeL2) :
    |tailWeight K x - tailWeight K y| ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2 + 1) * ‖x - y‖ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · exact abs_tailWeight_sub_le_of_pos K x y (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) rfl

private lemma continuous_tailWeight (K : ℕ) : Continuous (tailWeight K) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  let L : ℝ := (‖x₀‖ + 1) ^ 2 + ‖x₀‖ ^ 2 + 1
  have hL_pos : 0 < L := by positivity
  refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL_pos), fun x hx ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hx
  have hx_lt1 : ‖x - x₀‖ < 1 := hx.trans_le (min_le_left _ _)
  have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
    calc
      ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_le_insert' x x₀
      _ ≤ ‖x₀‖ + 1 := by linarith
  have hx_sq : ‖x‖ ^ 2 ≤ (‖x₀‖ + 1) ^ 2 := by nlinarith [norm_nonneg x]
  have hcoeff : ‖x‖ ^ 2 + ‖x₀‖ ^ 2 + 1 ≤ L := by
    dsimp [L]
    linarith
  have hlt_div : ‖x - x₀‖ < ε / L := hx.trans_le (min_le_right _ _)
  calc
    |tailWeight K x - tailWeight K x₀|
      ≤ (‖x‖ ^ 2 + ‖x₀‖ ^ 2 + 1) * ‖x - x₀‖ := abs_tailWeight_sub_le K x x₀
    _ ≤ L * ‖x - x₀‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hlt_div hL_pos
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

private lemma tendsto_Icc_atTop :
    Filter.Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro F
  obtain ⟨M, hM⟩ := F.bddAbove
  obtain ⟨m, hm⟩ := F.bddBelow
  refine ⟨max M.natAbs m.natAbs, fun N hN x hx ↦ ?_⟩
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · have := hm hx
    omega
  · have := hM hx
    omega

private lemma tendsto_tailWeightPartial (K : ℕ) (φ : LatticeL2) :
    Filter.Tendsto (fun N : ℕ ↦ tailWeightPartial K N φ)
      Filter.atTop (nhds (tailWeight K φ)) :=
  (summable_tailWeight K φ).hasSum.comp tendsto_Icc_atTop

private lemma norm_sq_sub_sum_Icc_two_mul_le_tailWeight {K : ℕ} (hK : 1 ≤ K) (φ : LatticeL2) :
    ‖φ‖ ^ 2 - ∑ n ∈ Finset.Icc (-(2 * (K : ℤ))) (2 * (K : ℤ)), ‖φ n‖ ^ 2 ≤
      tailWeight K φ := by
  let F₂ := Finset.Icc (-(2 * (K : ℤ))) (2 * (K : ℤ))
  have h1 := (summable_norm_sq φ).sum_add_tsum_compl (s := F₂)
  have h2 := (summable_tailWeight K φ).sum_add_tsum_compl (s := F₂)
  have hcompl :
      (∑' x : {x : ℤ // x ∈ (↑F₂ : Set ℤ)ᶜ}, tailCutoff K x.1 * ‖φ x.1‖ ^ 2) =
        ∑' x : {x : ℤ // x ∈ (↑F₂ : Set ℤ)ᶜ}, ‖φ x.1‖ ^ 2 := by
    refine tsum_congr fun x ↦ ?_
    have hx : x.1 ∉ F₂ := x.2
    have habs : 2 * (K : ℤ) ≤ |x.1| := by
      simp only [F₂, Finset.mem_Icc, not_and_or, not_le] at hx
      rcases le_or_gt 0 x.1 with h0 | h0
      · rw [abs_of_nonneg h0]
        omega
      · rw [abs_of_neg h0]
        omega
    rw [tailCutoff_eq_one_of_two_mul_le_abs hK habs, one_mul]
  have hfin_nonneg : 0 ≤ ∑ n ∈ F₂, tailCutoff K n * ‖φ n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (tailCutoff_nonneg K n) (sq_nonneg _)
  rw [norm_sq_eq_tsum, ← h1, tailWeight, ← h2, hcompl]
  dsimp [F₂]
  linarith

private lemma tailWeight_le_norm_sq_sub_sum_Icc {K : ℕ} (hK : 1 ≤ K) (φ : LatticeL2) :
    tailWeight K φ ≤
      ‖φ‖ ^ 2 - ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖φ n‖ ^ 2 := by
  let F₁ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have h1 := (summable_norm_sq φ).sum_add_tsum_compl (s := F₁)
  have h2 := (summable_tailWeight K φ).sum_add_tsum_compl (s := F₁)
  have hfin_zero : ∑ n ∈ F₁, tailCutoff K n * ‖φ n‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have habs : |n| ≤ (K : ℤ) := by
      simp only [F₁, Finset.mem_Icc] at hn
      rcases le_or_gt 0 n with h0 | h0
      · rw [abs_of_nonneg h0]
        omega
      · rw [abs_of_neg h0]
        omega
    rw [tailCutoff_eq_zero_of_abs_le hK habs, zero_mul]
  have hcompl_le :
      (∑' x : {x : ℤ // x ∈ (↑F₁ : Set ℤ)ᶜ}, tailCutoff K x.1 * ‖φ x.1‖ ^ 2) ≤
        ∑' x : {x : ℤ // x ∈ (↑F₁ : Set ℤ)ᶜ}, ‖φ x.1‖ ^ 2 := by
    exact ((summable_tailWeight K φ).subtype _).tsum_le_tsum
      (fun x ↦ mul_le_of_le_one_left (sq_nonneg _) (tailCutoff_le_one K x.1))
      ((summable_norm_sq φ).subtype _)
  rw [norm_sq_eq_tsum, ← h1, tailWeight, ← h2, hfin_zero]
  dsimp [F₁]
  linarith

private lemma tendsto_tailWeight_atTop_zero (g : LatticeL2) :
    Filter.Tendsto (fun K : ℕ ↦ tailWeight K g) Filter.atTop (nhds 0) := by
  have hsum_tendsto :
      Filter.Tendsto
        (fun K : ℕ ↦ ‖g‖ ^ 2 - ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖g n‖ ^ 2)
        Filter.atTop (nhds 0) := by
    have h1 :
        Filter.Tendsto
          (fun K : ℕ ↦ ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖g n‖ ^ 2)
          Filter.atTop (nhds (∑' n : ℤ, ‖g n‖ ^ 2)) :=
      (summable_norm_sq g).hasSum.comp tendsto_Icc_atTop
    rw [← norm_sq_eq_tsum] at h1
    have hsub := (tendsto_const_nhds (x := ‖g‖ ^ 2)).sub h1
    rwa [sub_self] at hsub
  refine squeeze_zero' (Filter.Eventually.of_forall fun K ↦ tailWeight_nonneg K g) ?_ hsum_tendsto
  filter_upwards [Filter.eventually_ge_atTop 1] with K hK
  exact tailWeight_le_norm_sq_sub_sum_Icc hK g

private lemma sum_tailCutoff_sub_mul_eq (K N : ℕ) (a : ℤ → ℝ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), tailCutoff K n * (a (n + 1) - a n) =
      tailCutoff K (N : ℤ) * a ((N : ℤ) + 1) -
        tailCutoff K (-(N : ℤ)) * a (-(N : ℤ)) +
        ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          (tailCutoff K n - tailCutoff K (n + 1)) * a (n + 1) := by
  induction N with
  | zero =>
    simp
    ring
  | succ N ih =>
    have hIcc : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ))
          (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem1 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    have hmem2 : -((N + 1 : ℕ) : ℤ) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hIco : Finset.Ico (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ))
          (insert (N : ℤ) (Finset.Ico (-(N : ℤ)) (N : ℤ))) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hmem3 : (N : ℤ) ∉ Finset.Ico (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Ico]
      omega
    have hmem4 : -((N + 1 : ℕ) : ℤ) ∉
        insert (N : ℤ) (Finset.Ico (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_insert hmem2, Finset.sum_insert hmem1, ih,
      hIco, Finset.sum_insert hmem4, Finset.sum_insert hmem3]
    have hidx1 : -((N + 1 : ℕ) : ℤ) + 1 = -(N : ℤ) := by omega
    have hidx2 : ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 := by omega
    rw [hidx1, hidx2]
    ring

private lemma sum_tailCutoff_re_inner_dnlsField_le {K N : ℕ} (hK : 1 ≤ K) {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R) (γ : ℝ) (g x : LatticeL2) (hx : ‖x‖ ≤ R) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        2 * tailCutoff K n * RCLike.re (inner ℂ (dnlsField γ δ g x n) (x n)) ≤
      -δ * tailWeightPartial K N x + (2 / (K : ℝ)) * R ^ 2 +
        (1 / δ) * tailWeight K g + 2 * R * (‖x ((N : ℤ) + 1)‖ + ‖x (-(N : ℤ) - 1)‖) := by
  let F := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : ℤ → ℝ := fun k ↦ RCLike.re (inner ℂ (-Complex.I * x k) (x (k - 1)))
  have hskew : ∀ m : ℤ,
      RCLike.re (inner ℂ (-Complex.I * x (m + 1)) (x m)) +
        RCLike.re (inner ℂ (-Complex.I * x m) (x (m + 1))) = 0 := by
    intro m
    rw [RCLike.inner_apply, RCLike.inner_apply]
    simp only [RCLike.re_to_complex, map_mul, map_neg, Complex.conj_I, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hterm_eq : ∀ n : ℤ,
      2 * tailCutoff K n * RCLike.re (inner ℂ (dnlsField γ δ g x n) (x n)) =
        2 * tailCutoff K n * (a (n + 1) - a n) +
          2 * tailCutoff K n * RCLike.re (inner ℂ (-(δ : ℂ) * x n - Complex.I * g n) (x n)) := by
    intro n
    rw [dnlsField_apply]
    have hsplit_vec :
        -Complex.I * (x (n + 1) + x (n - 1)) +
          -Complex.I * ((γ : ℂ) * ((‖x n‖ ^ 2 : ℝ) : ℂ) * x n) -
          (δ : ℂ) * x n - Complex.I * g n =
        (-Complex.I * x (n + 1) + -Complex.I * x (n - 1)) +
          (-Complex.I * ((γ : ℂ) * ((‖x n‖ ^ 2 : ℝ) : ℂ) * x n)) +
          (-(δ : ℂ) * x n - Complex.I * g n) := by ring
    rw [hsplit_vec, inner_add_left, inner_add_left, map_add, map_add, inner_add_left, map_add]
    have hnonlin :
        RCLike.re (inner ℂ (-Complex.I * ((γ : ℂ) * ((‖x n‖ ^ 2 : ℝ) : ℂ) * x n)) (x n)) = 0 := by
      have hassoc :
          -Complex.I * ((γ : ℂ) * ((‖x n‖ ^ 2 : ℝ) : ℂ) * x n) =
            (-Complex.I * ((γ : ℂ) * ((‖x n‖ ^ 2 : ℝ) : ℂ))) * x n := by ring
      rw [hassoc, ← smul_eq_mul, inner_smul_left, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal]
      norm_cast
      simp only [RCLike.re_to_complex, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hlin :
        RCLike.re (inner ℂ (-Complex.I * x (n + 1)) (x n)) +
          RCLike.re (inner ℂ (-Complex.I * x (n - 1)) (x n)) = a (n + 1) - a n := by
      have h1 : a (n + 1) = RCLike.re (inner ℂ (-Complex.I * x (n + 1)) (x n)) := by
        simp [a]
      have h2 := hskew (n - 1)
      rw [sub_add_cancel] at h2
      have ha_n : a n = RCLike.re (inner ℂ (-Complex.I * x n) (x (n - 1))) := rfl
      linarith
    rw [hnonlin, hlin, add_zero]
    ring
  rw [Finset.sum_congr rfl (fun n _ ↦ hterm_eq n), Finset.sum_add_distrib]
  have ha_le : ∀ k : ℤ, |a k| ≤ ‖x k‖ * ‖x (k - 1)‖ := by
    intro k
    dsimp [a]
    calc
      |RCLike.re (inner ℂ (-Complex.I * x k) (x (k - 1)))|
        ≤ ‖inner ℂ (-Complex.I * x k) (x (k - 1))‖ := Complex.abs_re_le_norm _
      _ ≤ ‖-Complex.I * x k‖ * ‖x (k - 1)‖ := norm_inner_le_norm _ _
      _ = ‖x k‖ * ‖x (k - 1)‖ := by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hlin_sum :
      ∑ n ∈ F, 2 * tailCutoff K n * (a (n + 1) - a n) ≤
        (2 / (K : ℝ)) * R ^ 2 + 2 * R * (‖x ((N : ℤ) + 1)‖ + ‖x (-(N : ℤ) - 1)‖) := by
    have hfactor :
        ∑ n ∈ F, 2 * tailCutoff K n * (a (n + 1) - a n) =
          2 * ∑ n ∈ F, tailCutoff K n * (a (n + 1) - a n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hfactor]
    dsimp [F]
    rw [sum_tailCutoff_sub_mul_eq K N a]
    have hbnd_r :
        tailCutoff K (N : ℤ) * a ((N : ℤ) + 1) ≤ R * ‖x ((N : ℤ) + 1)‖ := by
      have ha1 := ha_le ((N : ℤ) + 1)
      rw [add_sub_cancel_right] at ha1
      have h1 : a ((N : ℤ) + 1) ≤ ‖x ((N : ℤ) + 1)‖ * R :=
        (le_abs_self _).trans (ha1.trans
          (mul_le_mul_of_nonneg_left ((norm_apply_le x _).trans hx) (norm_nonneg _)))
      have h2 : 0 ≤ 1 * (‖x ((N : ℤ) + 1)‖ * R) := by positivity
      calc
        tailCutoff K (N : ℤ) * a ((N : ℤ) + 1)
          ≤ 1 * (‖x ((N : ℤ) + 1)‖ * R) := by
              rcases le_total 0 (a ((N : ℤ) + 1)) with ha0 | ha0
              · exact mul_le_mul (tailCutoff_le_one K _) h1 ha0 zero_le_one
              · exact (mul_nonpos_of_nonneg_of_nonpos (tailCutoff_nonneg K _) ha0).trans h2
        _ = R * ‖x ((N : ℤ) + 1)‖ := by ring
    have hbnd_l :
        -(tailCutoff K (-(N : ℤ)) * a (-(N : ℤ))) ≤ R * ‖x (-(N : ℤ) - 1)‖ := by
      have ha2 := ha_le (-(N : ℤ))
      have h1 : -a (-(N : ℤ)) ≤ R * ‖x (-(N : ℤ) - 1)‖ :=
        (neg_le_abs _).trans (ha2.trans
          (mul_le_mul_of_nonneg_right ((norm_apply_le x _).trans hx) (norm_nonneg _)))
      have h2 : 0 ≤ R * ‖x (-(N : ℤ) - 1)‖ := by positivity
      have hrew : -(tailCutoff K (-(N : ℤ)) * a (-(N : ℤ))) =
          tailCutoff K (-(N : ℤ)) * (-a (-(N : ℤ))) := by ring
      rw [hrew]
      rcases le_total 0 (-a (-(N : ℤ))) with ha0 | ha0
      · calc
          tailCutoff K (-(N : ℤ)) * (-a (-(N : ℤ)))
            ≤ 1 * (R * ‖x (-(N : ℤ) - 1)‖) :=
              mul_le_mul (tailCutoff_le_one K _) h1 ha0 zero_le_one
          _ = R * ‖x (-(N : ℤ) - 1)‖ := one_mul _
      · exact (mul_nonpos_of_nonneg_of_nonpos (tailCutoff_nonneg K _) ha0).trans h2
    have hinterior :
        2 * ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            (tailCutoff K n - tailCutoff K (n + 1)) * a (n + 1) ≤
          (2 / (K : ℝ)) * R ^ 2 := by
      have hterm_int : ∀ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          2 * ((tailCutoff K n - tailCutoff K (n + 1)) * a (n + 1)) ≤
            (1 / (K : ℝ)) * (‖x (n + 1)‖ ^ 2 + ‖x n‖ ^ 2) := by
        intro n _
        have hchi : |tailCutoff K n - tailCutoff K (n + 1)| ≤ 1 / (K : ℝ) := by
          rw [abs_sub_comm]
          exact abs_tailCutoff_add_one_sub_le hK n
        have ha_n : |a (n + 1)| ≤ ‖x (n + 1)‖ * ‖x n‖ := by
          have := ha_le (n + 1)
          rwa [add_sub_cancel_right] at this
        have hprod :
            (tailCutoff K n - tailCutoff K (n + 1)) * a (n + 1) ≤
              (1 / (K : ℝ)) * (‖x (n + 1)‖ * ‖x n‖) := by
          calc
            (tailCutoff K n - tailCutoff K (n + 1)) * a (n + 1)
              ≤ |(tailCutoff K n - tailCutoff K (n + 1)) * a (n + 1)| := le_abs_self _
            _ = |tailCutoff K n - tailCutoff K (n + 1)| * |a (n + 1)| := abs_mul _ _
            _ ≤ (1 / (K : ℝ)) * (‖x (n + 1)‖ * ‖x n‖) :=
                mul_le_mul hchi ha_n (abs_nonneg _) (by positivity)
        have hamgm : 2 * (‖x (n + 1)‖ * ‖x n‖) ≤ ‖x (n + 1)‖ ^ 2 + ‖x n‖ ^ 2 := by
          nlinarith [sq_nonneg (‖x (n + 1)‖ - ‖x n‖)]
        calc
          2 * ((tailCutoff K n - tailCutoff K (n + 1)) * a (n + 1))
            ≤ 2 * ((1 / (K : ℝ)) * (‖x (n + 1)‖ * ‖x n‖)) := by linarith
          _ = (1 / (K : ℝ)) * (2 * (‖x (n + 1)‖ * ‖x n‖)) := by ring
          _ ≤ (1 / (K : ℝ)) * (‖x (n + 1)‖ ^ 2 + ‖x n‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hamgm (by positivity)
      have hsum_Ico :
          ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ‖x n‖ ^ 2 ≤ R ^ 2 := by
        calc
          ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ‖x n‖ ^ 2
            ≤ ∑' n : ℤ, ‖x n‖ ^ 2 :=
              (summable_norm_sq x).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
          _ = ‖x‖ ^ 2 := (norm_sq_eq_tsum x).symm
          _ ≤ R ^ 2 := by nlinarith [norm_nonneg x]
      have hsum_Ico_shift :
          ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ‖x (n + 1)‖ ^ 2 ≤ R ^ 2 := by
        have hshift_eq :
            ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ‖x (n + 1)‖ ^ 2 =
              ∑ m ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ), ‖x m‖ ^ 2 := by
          refine Finset.sum_nbij (fun n ↦ n + 1) ?_ ?_ ?_ ?_
          · intro n hn
            simp only [Finset.mem_Ico, Finset.mem_Ioc] at hn ⊢
            omega
          · intro n₁ _ n₂ _ h
            linarith
          · intro m hm
            simp only [Finset.mem_coe, Finset.mem_Ioc] at hm
            refine ⟨m - 1, ?_, sub_add_cancel m 1⟩
            simp only [Finset.mem_coe, Finset.mem_Ico]
            omega
          · intro _ _
            rfl
        rw [hshift_eq]
        calc
          ∑ m ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ), ‖x m‖ ^ 2
            ≤ ∑' m : ℤ, ‖x m‖ ^ 2 :=
              (summable_norm_sq x).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
          _ = ‖x‖ ^ 2 := (norm_sq_eq_tsum x).symm
          _ ≤ R ^ 2 := by nlinarith [norm_nonneg x]
      calc
        2 * ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            (tailCutoff K n - tailCutoff K (n + 1)) * a (n + 1)
          = ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
              2 * ((tailCutoff K n - tailCutoff K (n + 1)) * a (n + 1)) := Finset.mul_sum _ _ _
        _ ≤ ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
              (1 / (K : ℝ)) * (‖x (n + 1)‖ ^ 2 + ‖x n‖ ^ 2) :=
            Finset.sum_le_sum hterm_int
        _ = (1 / (K : ℝ)) *
              ((∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ‖x (n + 1)‖ ^ 2) +
                (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ‖x n‖ ^ 2)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (1 / (K : ℝ)) * (R ^ 2 + R ^ 2) := by gcongr
        _ = (2 / (K : ℝ)) * R ^ 2 := by ring
    linarith
  have hdamp_sum :
      ∑ n ∈ F, 2 * tailCutoff K n * RCLike.re (inner ℂ (-(δ : ℂ) * x n - Complex.I * g n) (x n)) ≤
        -δ * tailWeightPartial K N x + (1 / δ) * tailWeight K g := by
    have hterm_damp : ∀ n : ℤ,
        2 * tailCutoff K n * RCLike.re (inner ℂ (-(δ : ℂ) * x n - Complex.I * g n) (x n)) ≤
          -δ * (tailCutoff K n * ‖x n‖ ^ 2) + (1 / δ) * (tailCutoff K n * ‖g n‖ ^ 2) := by
      intro n
      have hre :
          RCLike.re (inner ℂ (-(δ : ℂ) * x n - Complex.I * g n) (x n)) ≤
            -δ * ‖x n‖ ^ 2 + ‖g n‖ * ‖x n‖ := by
        rw [inner_sub_left, map_sub]
        have h1 : RCLike.re (inner ℂ (-(δ : ℂ) * x n) (x n)) = -δ * ‖x n‖ ^ 2 := by
          rw [← smul_eq_mul, inner_smul_left, inner_self_eq_norm_sq_to_K,
            RCLike.ofReal_eq_complex_ofReal]
          norm_cast
          rw [Complex.conj_ofReal, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
        have h2 : -RCLike.re (inner ℂ (Complex.I * g n) (x n)) ≤ ‖g n‖ * ‖x n‖ := by
          have habs : |RCLike.re (inner ℂ (Complex.I * g n) (x n))| ≤ ‖g n‖ * ‖x n‖ := by
            calc
              |RCLike.re (inner ℂ (Complex.I * g n) (x n))|
                ≤ ‖inner ℂ (Complex.I * g n) (x n)‖ := Complex.abs_re_le_norm _
              _ ≤ ‖Complex.I * g n‖ * ‖x n‖ := norm_inner_le_norm _ _
              _ = ‖g n‖ * ‖x n‖ := by rw [norm_mul, Complex.norm_I, one_mul]
          linarith [(abs_le.mp habs).1]
        linarith
      have hyoung :
          2 * (-δ * ‖x n‖ ^ 2 + ‖g n‖ * ‖x n‖) ≤ -δ * ‖x n‖ ^ 2 + (1 / δ) * ‖g n‖ ^ 2 := by
        have h1 : 2 * δ * ‖g n‖ * ‖x n‖ ≤ δ ^ 2 * ‖x n‖ ^ 2 + ‖g n‖ ^ 2 := by
          nlinarith [sq_nonneg (δ * ‖x n‖ - ‖g n‖)]
        have h2 := div_le_div_of_nonneg_right h1 hδ.le
        have h3 : 2 * ‖g n‖ * ‖x n‖ ≤ δ * ‖x n‖ ^ 2 + (1 / δ) * ‖g n‖ ^ 2 := by
          calc
            2 * ‖g n‖ * ‖x n‖ = (2 * δ * ‖g n‖ * ‖x n‖) / δ := by field_simp [hδ.ne']
            _ ≤ (δ ^ 2 * ‖x n‖ ^ 2 + ‖g n‖ ^ 2) / δ := h2
            _ = δ * ‖x n‖ ^ 2 + (1 / δ) * ‖g n‖ ^ 2 := by field_simp [hδ.ne']
        linarith
      calc
        2 * tailCutoff K n * RCLike.re (inner ℂ (-(δ : ℂ) * x n - Complex.I * g n) (x n))
          = tailCutoff K n *
              (2 * RCLike.re (inner ℂ (-(δ : ℂ) * x n - Complex.I * g n) (x n))) := by
              ring
        _ ≤ tailCutoff K n * (-δ * ‖x n‖ ^ 2 + (1 / δ) * ‖g n‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (tailCutoff_nonneg K n)
        _ = -δ * (tailCutoff K n * ‖x n‖ ^ 2) + (1 / δ) * (tailCutoff K n * ‖g n‖ ^ 2) := by ring
    calc
      ∑ n ∈ F, 2 * tailCutoff K n * RCLike.re (inner ℂ (-(δ : ℂ) * x n - Complex.I * g n) (x n))
        ≤ ∑ n ∈ F, (-δ * (tailCutoff K n * ‖x n‖ ^ 2) + (1 / δ) * (tailCutoff K n * ‖g n‖ ^ 2)) :=
          Finset.sum_le_sum fun n _ ↦ hterm_damp n
      _ = -δ * tailWeightPartial K N x + (1 / δ) * tailWeightPartial K N g := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rfl
      _ ≤ -δ * tailWeightPartial K N x + (1 / δ) * tailWeight K g := by
          have hle : tailWeightPartial K N g ≤ tailWeight K g :=
            (summable_tailWeight K g).sum_le_tsum _
              (fun _ _ ↦ mul_nonneg (tailCutoff_nonneg K _) (sq_nonneg _))
          gcongr
  linarith

private lemma tailWeight_dfDNLSSemigroup_le {K : ℕ} (hK : 1 ≤ K) {δ R_B : ℝ}
    (hδ : 0 < δ) (hR_pos : 0 < R_B) (γ : ℝ) (g φ₀ : LatticeL2)
    (hbdd : ∀ s ≥ 0, ‖dfDNLSSemigroup γ δ g s φ₀‖ ≤ R_B) {t : ℝ} (ht : 0 ≤ t) :
    tailWeight K (dfDNLSSemigroup γ δ g t φ₀) ≤
      R_B ^ 2 * Real.exp (-δ * t) +
        ((2 / (K : ℝ)) * R_B ^ 2 + (1 / δ) * tailWeight K g) / δ := by
  let φ : ℝ → LatticeL2 := fun s ↦ dfDNLSSemigroup γ δ g s φ₀
  let C_K : ℝ := (2 / (K : ℝ)) * R_B ^ 2 + (1 / δ) * tailWeight K g
  have hC_nonneg : 0 ≤ C_K := by
    have := tailWeight_nonneg K g
    positivity
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have h0 : tailWeight K (φ 0) ≤ ‖φ 0‖ ^ 2 := tailWeight_le_norm_sq K (φ 0)
    have hφ0_sq : ‖φ 0‖ ^ 2 ≤ R_B ^ 2 := by
      have := hbdd 0 le_rfl
      nlinarith [norm_nonneg (φ 0)]
    simp only [mul_zero, Real.exp_zero, mul_one]
    linarith [show 0 ≤ C_K / δ by positivity]
  · have hstep_t0 : ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t →
        Real.exp (δ * t) * tailWeight K (φ t) - Real.exp (δ * t₀) * tailWeight K (φ t₀) ≤
          (C_K / δ) * (Real.exp (δ * t) - Real.exp (δ * t₀)) := by
      intro t₀ ht₀ ht₀t
      have hcont_φ : ContinuousOn φ (Set.Icc t₀ t) := fun s hs ↦
        (hasDerivAt_dfDNLSSemigroup_of_pos (γ := γ) hδ g φ₀ (t := s)
          (lt_of_lt_of_le ht₀ hs.1)).continuousAt.continuousWithinAt
      have hN_bound : ∀ N : ℕ,
          Real.exp (δ * t) * tailWeightPartial K N (φ t) -
              Real.exp (δ * t₀) * tailWeightPartial K N (φ t₀) ≤
            (C_K / δ) * (Real.exp (δ * t) - Real.exp (δ * t₀)) +
              Real.exp (δ * t) * (2 * R_B) *
                ∫ s in t₀..t, (‖φ s ((N : ℤ) + 1)‖ + ‖φ s (-(N : ℤ) - 1)‖) := by
        intro N
        let F := Finset.Icc (-(N : ℤ)) (N : ℤ)
        let term : ℤ → ℝ → ℝ := fun n s ↦ tailCutoff K n * ‖φ s n‖ ^ 2
        let term' : ℤ → ℝ → ℝ := fun n s ↦
          2 * tailCutoff K n * RCLike.re (inner ℂ (dnlsField γ δ g (φ s) n) (φ s n))
        have hterm_deriv : ∀ n : ℤ, ∀ s > 0, HasDerivAt (term n) (term' n s) s := by
          intro n s hs
          let ev : LatticeL2 →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 n
          have hcoord : HasDerivAt (fun u ↦ φ u n) (dnlsField γ δ g (φ s) n) s :=
            ((ev.restrictScalars ℝ).hasFDerivAt (x := φ s)).comp_hasDerivAt s
              (hasDerivAt_dfDNLSSemigroup_of_pos (γ := γ) hδ g φ₀ (t := s) hs)
          have hnsq : HasDerivAt (fun u ↦ ‖φ u n‖ ^ 2)
              (2 * RCLike.re (inner ℂ (dnlsField γ δ g (φ s) n) (φ s n))) s := by
            have hinner := hcoord.inner ℂ hcoord
            have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hinner
            have heq_fn : (fun u ↦ ‖φ u n‖ ^ 2) =
                (fun u ↦ RCLike.re (inner ℂ (φ u n) (φ u n))) := by
              ext u
              rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
              norm_cast
            have heq_d :
                RCLike.re (inner ℂ (φ s n) (dnlsField γ δ g (φ s) n) +
                    inner ℂ (dnlsField γ δ g (φ s) n) (φ s n)) =
                  2 * RCLike.re (inner ℂ (dnlsField γ δ g (φ s) n) (φ s n)) := by
              have hc :
                  RCLike.re (inner ℂ (φ s n) (dnlsField γ δ g (φ s) n)) =
                    RCLike.re (inner ℂ (dnlsField γ δ g (φ s) n) (φ s n)) := by
                rw [← inner_conj_symm]
                simp only [RCLike.re_to_complex, Complex.conj_re]
              rw [map_add, hc]
              ring
            rw [heq_fn, ← heq_d]
            exact hre
          refine (hnsq.const_mul (tailCutoff K n)).congr_deriv ?_
          dsimp [term']
          ring
        have hpart_deriv : ∀ s > 0,
            HasDerivAt (fun u ↦ tailWeightPartial K N (φ u)) (∑ n ∈ F, term' n s) s := by
          intro s hs
          have hsum := HasDerivAt.sum (u := F) fun n _ ↦ hterm_deriv n s hs
          have hfn : (∑ n ∈ F, term n) = fun u ↦ tailWeightPartial K N (φ u) := by
            ext u
            simp [tailWeightPartial, F, term]
          rwa [hfn] at hsum
        let w : ℝ → ℝ := fun s ↦ Real.exp (δ * s) * tailWeightPartial K N (φ s)
        let w' : ℝ → ℝ := fun s ↦
          Real.exp (δ * s) * (δ * tailWeightPartial K N (φ s) + ∑ n ∈ F, term' n s)
        have hw_deriv : ∀ s > 0, HasDerivAt w (w' s) s := by
          intro s hs
          have hexp : HasDerivAt (fun u ↦ Real.exp (δ * u)) (Real.exp (δ * s) * δ) s := by
            simpa only [Function.comp_def, id_eq, mul_one] using
              ((hasDerivAt_id s).const_mul δ).exp
          refine (hexp.mul (hpart_deriv s hs)).congr_deriv ?_
          dsimp [w']
          ring
        have hcont_w' : ContinuousOn w' (Set.Icc t₀ t) := by
          have hcoord_cont : ∀ m : ℤ, ContinuousOn (fun s ↦ φ s m) (Set.Icc t₀ t) := fun m ↦
            (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 m).continuous.comp_continuousOn hcont_φ
          have hcont_part : ContinuousOn (fun s ↦ tailWeightPartial K N (φ s)) (Set.Icc t₀ t) := by
            dsimp [tailWeightPartial]
            have h0 := hcoord_cont 0
            fun_prop
          have hcont_sum : ContinuousOn (fun s ↦ ∑ n ∈ F, term' n s) (Set.Icc t₀ t) := by
            have hterm_cont : ∀ n : ℤ, ContinuousOn (term' n) (Set.Icc t₀ t) := by
              intro n
              have h0 := hcoord_cont n
              have hp := hcoord_cont (n + 1)
              have hm := hcoord_cont (n - 1)
              have hf_cont : ContinuousOn (fun s ↦ dnlsField γ δ g (φ s) n) (Set.Icc t₀ t) := by
                simp only [dnlsField_apply]
                fun_prop
              dsimp [term']
              fun_prop
            have h0 := hterm_cont 0
            fun_prop
          dsimp [w']
          fun_prop
        have hint_w : ∫ s in t₀..t, w' s = w t - w t₀ := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_)
            (hcont_w'.intervalIntegrable_of_Icc ht₀t)
          rw [Set.uIcc_of_le ht₀t] at hs
          exact hw_deriv s (lt_of_lt_of_le ht₀ hs.1)
        let rhs : ℝ → ℝ := fun s ↦
          Real.exp (δ * s) * C_K +
            Real.exp (δ * t) * (2 * R_B) * (‖φ s ((N : ℤ) + 1)‖ + ‖φ s (-(N : ℤ) - 1)‖)
        have hle_on : ∀ s ∈ Set.Icc t₀ t, w' s ≤ rhs s := by
          intro s hs
          have hs0 : 0 ≤ s := (lt_of_lt_of_le ht₀ hs.1).le
          have hfield := sum_tailCutoff_re_inner_dnlsField_le (N := N) hK hδ hR_pos.le γ g (φ s)
            (hbdd s hs0)
          have hlin :
              δ * tailWeightPartial K N (φ s) + ∑ n ∈ F, term' n s ≤
                C_K + 2 * R_B * (‖φ s ((N : ℤ) + 1)‖ + ‖φ s (-(N : ℤ) - 1)‖) := by
            calc
              δ * tailWeightPartial K N (φ s) + ∑ n ∈ F, term' n s
                ≤ δ * tailWeightPartial K N (φ s) +
                    (-δ * tailWeightPartial K N (φ s) + (2 / (K : ℝ)) * R_B ^ 2 +
                      (1 / δ) * tailWeight K g +
                      2 * R_B * (‖φ s ((N : ℤ) + 1)‖ + ‖φ s (-(N : ℤ) - 1)‖)) :=
                  add_le_add le_rfl hfield
              _ = C_K + 2 * R_B * (‖φ s ((N : ℤ) + 1)‖ + ‖φ s (-(N : ℤ) - 1)‖) := by
                  dsimp [C_K]
                  ring
          have hexp_st : Real.exp (δ * s) ≤ Real.exp (δ * t) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hδ.le)
          have hbnd_nonneg : 0 ≤ 2 * R_B * (‖φ s ((N : ℤ) + 1)‖ + ‖φ s (-(N : ℤ) - 1)‖) := by
            positivity
          calc
            w' s ≤ Real.exp (δ * s) *
                (C_K + 2 * R_B * (‖φ s ((N : ℤ) + 1)‖ + ‖φ s (-(N : ℤ) - 1)‖)) :=
              mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
            _ = Real.exp (δ * s) * C_K +
                Real.exp (δ * s) * (2 * R_B * (‖φ s ((N : ℤ) + 1)‖ + ‖φ s (-(N : ℤ) - 1)‖)) := by
              ring
            _ ≤ Real.exp (δ * s) * C_K +
                Real.exp (δ * t) * (2 * R_B * (‖φ s ((N : ℤ) + 1)‖ + ‖φ s (-(N : ℤ) - 1)‖)) := by
              gcongr
            _ = rhs s := by
              dsimp [rhs]
              ring
        have hint_rhs : IntervalIntegrable rhs MeasureTheory.volume t₀ t := by
          have hp : ContinuousOn (fun s ↦ φ s ((N : ℤ) + 1)) (Set.Icc t₀ t) :=
            (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 ((N : ℤ) + 1)).continuous.comp_continuousOn hcont_φ
          have hm : ContinuousOn (fun s ↦ φ s (-(N : ℤ) - 1)) (Set.Icc t₀ t) :=
            (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 (-(N : ℤ) - 1)).continuous.comp_continuousOn hcont_φ
          have hcont_rhs : ContinuousOn rhs (Set.Icc t₀ t) := by
            dsimp [rhs]
            fun_prop
          exact hcont_rhs.intervalIntegrable_of_Icc ht₀t
        have hmono := intervalIntegral.integral_mono_on ht₀t
          (hcont_w'.intervalIntegrable_of_Icc ht₀t) hint_rhs hle_on
        have hp_int : IntervalIntegrable (fun s ↦ ‖φ s ((N : ℤ) + 1)‖ + ‖φ s (-(N : ℤ) - 1)‖)
            MeasureTheory.volume t₀ t := by
          have hp : ContinuousOn (fun s ↦ φ s ((N : ℤ) + 1)) (Set.Icc t₀ t) :=
            (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 ((N : ℤ) + 1)).continuous.comp_continuousOn hcont_φ
          have hm : ContinuousOn (fun s ↦ φ s (-(N : ℤ) - 1)) (Set.Icc t₀ t) :=
            (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 (-(N : ℤ) - 1)).continuous.comp_continuousOn hcont_φ
          exact (by fun_prop : ContinuousOn
            (fun s ↦ ‖φ s ((N : ℤ) + 1)‖ + ‖φ s (-(N : ℤ) - 1)‖)
            (Set.Icc t₀ t)).intervalIntegrable_of_Icc ht₀t
        have hexp_int :
            ∫ s in t₀..t, Real.exp (δ * s) * C_K =
              (C_K / δ) * (Real.exp (δ * t) - Real.exp (δ * t₀)) := by
          have hd_exp : ∀ s ∈ Set.uIcc t₀ t,
              HasDerivAt (fun u ↦ (C_K / δ) * Real.exp (δ * u)) (Real.exp (δ * s) * C_K) s := by
            intro s _
            have h1 : HasDerivAt (fun u ↦ Real.exp (δ * u)) (Real.exp (δ * s) * δ) s := by
              simpa only [Function.comp_def, id_eq, mul_one] using
                ((hasDerivAt_id s).const_mul δ).exp
            refine (h1.const_mul (C_K / δ)).congr_deriv ?_
            field_simp [hδ.ne']
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_exp
            ((by fun_prop : Continuous fun s ↦ Real.exp (δ * s) * C_K).intervalIntegrable t₀ t)
          rw [hftc]
          ring
        rw [hint_w, intervalIntegral.integral_add
          ((by fun_prop : Continuous fun s ↦ Real.exp (δ * s) * C_K).intervalIntegrable t₀ t)
          (hp_int.const_mul (Real.exp (δ * t) * (2 * R_B))),
          intervalIntegral.integral_const_mul, hexp_int] at hmono
        exact hmono
      have hlim_lhs :
          Filter.Tendsto
            (fun N : ℕ ↦
              Real.exp (δ * t) * tailWeightPartial K N (φ t) -
                Real.exp (δ * t₀) * tailWeightPartial K N (φ t₀))
            Filter.atTop
            (nhds (Real.exp (δ * t) * tailWeight K (φ t) -
              Real.exp (δ * t₀) * tailWeight K (φ t₀))) :=
        (tendsto_const_nhds.mul (tendsto_tailWeightPartial K (φ t))).sub
          (tendsto_const_nhds.mul (tendsto_tailWeightPartial K (φ t₀)))
      have hbnd_int_tendsto :
          Filter.Tendsto
            (fun N : ℕ ↦ ∫ s in t₀..t, (‖φ s ((N : ℤ) + 1)‖ + ‖φ s (-(N : ℤ) - 1)‖))
            Filter.atTop (nhds 0) := by
        have hrew : ∀ N : ℕ,
            (∫ s in t₀..t, (‖φ s ((N : ℤ) + 1)‖ + ‖φ s (-(N : ℤ) - 1)‖)) =
              ∫ s in Set.Ioc t₀ t, (‖φ s ((N : ℤ) + 1)‖ + ‖φ s (-(N : ℤ) - 1)‖) := fun _ ↦
          intervalIntegral.integral_of_le ht₀t
        simp_rw [hrew]
        have hzero_int : (∫ _ in Set.Ioc t₀ t, (0 : ℝ)) = 0 := by simp
        conv_rhs => rw [← hzero_int]
        refine MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun _ ↦ 2 * R_B) ?_ ?_ ?_ ?_
        · intro N
          have hp : ContinuousOn (fun s ↦ φ s ((N : ℤ) + 1)) (Set.Ioc t₀ t) :=
            ((lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2
              ((N : ℤ) + 1)).continuous.comp_continuousOn hcont_φ).mono Set.Ioc_subset_Icc_self
          have hm : ContinuousOn (fun s ↦ φ s (-(N : ℤ) - 1)) (Set.Ioc t₀ t) :=
            ((lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2
              (-(N : ℤ) - 1)).continuous.comp_continuousOn hcont_φ).mono Set.Ioc_subset_Icc_self
          exact (by fun_prop : ContinuousOn
            (fun s ↦ ‖φ s ((N : ℤ) + 1)‖ + ‖φ s (-(N : ℤ) - 1)‖)
            (Set.Ioc t₀ t)).aestronglyMeasurable measurableSet_Ioc
        · exact MeasureTheory.integrableOn_const (by simp)
        · intro N
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
          have hs0 : 0 ≤ s := (lt_of_lt_of_le ht₀ hs.1.le).le
          have h1 : ‖φ s ((N : ℤ) + 1)‖ ≤ R_B := (norm_apply_le (φ s) _).trans (hbdd s hs0)
          have h2 : ‖φ s (-(N : ℤ) - 1)‖ ≤ R_B := (norm_apply_le (φ s) _).trans (hbdd s hs0)
          rw [Real.norm_of_nonneg (by positivity)]
          linarith
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s _
          have hten_sq := (summable_norm_sq (φ s)).tendsto_cofinite_zero
          have hten : Filter.Tendsto (fun k : ℤ ↦ ‖φ s k‖) Filter.cofinite (nhds 0) := by
            rw [Metric.tendsto_nhds] at hten_sq ⊢
            intro ε hε
            filter_upwards [hten_sq (ε ^ 2) (sq_pos_of_pos hε)] with k hk
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hk
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
            nlinarith [norm_nonneg (φ s k)]
          have hp_cof : Filter.Tendsto (fun N : ℕ ↦ (N : ℤ) + 1) Filter.atTop Filter.cofinite := by
            rw [Filter.tendsto_iff_forall_eventually_mem]
            intro U hU
            rw [Filter.mem_cofinite] at hU
            obtain ⟨M, hM⟩ := hU.bddAbove
            filter_upwards [Filter.eventually_gt_atTop M.natAbs] with N hN
            by_contra hnot
            have hle := hM hnot
            omega
          have hm_cof : Filter.Tendsto (fun N : ℕ ↦ -(N : ℤ) - 1) Filter.atTop Filter.cofinite := by
            rw [Filter.tendsto_iff_forall_eventually_mem]
            intro U hU
            rw [Filter.mem_cofinite] at hU
            obtain ⟨m, hm⟩ := hU.bddBelow
            filter_upwards [Filter.eventually_gt_atTop m.natAbs] with N hN
            by_contra hnot
            have hge := hm hnot
            omega
          simpa using (hten.comp hp_cof).add (hten.comp hm_cof)
      have hlim_rhs :
          Filter.Tendsto
            (fun N : ℕ ↦
              (C_K / δ) * (Real.exp (δ * t) - Real.exp (δ * t₀)) +
                Real.exp (δ * t) * (2 * R_B) *
                  ∫ s in t₀..t, (‖φ s ((N : ℤ) + 1)‖ + ‖φ s (-(N : ℤ) - 1)‖))
            Filter.atTop
            (nhds ((C_K / δ) * (Real.exp (δ * t) - Real.exp (δ * t₀)))) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hbnd_int_tendsto)
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall hN_bound)
    have hcont0 : ContinuousWithinAt φ (Set.Ici 0) 0 :=
      (hasDerivWithinAt_dfDNLSSemigroup (γ := γ) hδ g φ₀ le_rfl).continuousWithinAt
    have hlim_phi : Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ 0)) :=
      hcont0.mono Set.Ioi_subset_Ici_self
    have hexp_nhds :
        Filter.Tendsto (fun t₀ : ℝ ↦ Real.exp (δ * t₀))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 :
          Filter.Tendsto (fun t₀ : ℝ ↦ Real.exp (δ * t₀)) (nhds 0) (nhds (Real.exp (δ * 0))) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0
      rw [mul_zero, Real.exp_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hlim_l :
        Filter.Tendsto
          (fun t₀ : ℝ ↦
            Real.exp (δ * t) * tailWeight K (φ t) - Real.exp (δ * t₀) * tailWeight K (φ t₀))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (Real.exp (δ * t) * tailWeight K (φ t) - tailWeight K (φ 0))) := by
      have hw0 :
          Filter.Tendsto (fun t₀ : ℝ ↦ tailWeight K (φ t₀))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (tailWeight K (φ 0))) :=
        ((continuous_tailWeight K).tendsto (φ 0)).comp hlim_phi
      simpa only [one_mul] using tendsto_const_nhds.sub (hexp_nhds.mul hw0)
    have hlim_r :
        Filter.Tendsto
          (fun t₀ : ℝ ↦ (C_K / δ) * (Real.exp (δ * t) - Real.exp (δ * t₀)))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((C_K / δ) * (Real.exp (δ * t) - 1))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp_nhds)
    have hev_t0 :
        ∀ᶠ t₀ : ℝ in nhdsWithin 0 (Set.Ioi 0),
          Real.exp (δ * t) * tailWeight K (φ t) - Real.exp (δ * t₀) * tailWeight K (φ t₀) ≤
            (C_K / δ) * (Real.exp (δ * t) - Real.exp (δ * t₀)) := by
      filter_upwards [Ioo_mem_nhdsGT ht_pos] with t₀ ht₀
      exact hstep_t0 t₀ ht₀.1 ht₀.2.le
    have hgron := le_of_tendsto_of_tendsto hlim_l hlim_r hev_t0
    have hexp_inv : (Real.exp (δ * t))⁻¹ = Real.exp (-δ * t) := by
      rw [← Real.exp_neg]
      ring_nf
    have hmul := mul_le_mul_of_nonneg_left
      (show Real.exp (δ * t) * tailWeight K (φ t) ≤
        tailWeight K (φ 0) + (C_K / δ) * (Real.exp (δ * t) - 1) by linarith)
      (inv_nonneg.mpr (Real.exp_pos (δ * t)).le)
    have hrew1 :
        (Real.exp (δ * t))⁻¹ * (Real.exp (δ * t) * tailWeight K (φ t)) = tailWeight K (φ t) := by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos (δ * t)).ne', one_mul]
    have hrew2 :
        (Real.exp (δ * t))⁻¹ * (tailWeight K (φ 0) + (C_K / δ) * (Real.exp (δ * t) - 1)) =
          tailWeight K (φ 0) * Real.exp (-δ * t) + (C_K / δ) * (1 - Real.exp (-δ * t)) := by
      calc
        (Real.exp (δ * t))⁻¹ * (tailWeight K (φ 0) + (C_K / δ) * (Real.exp (δ * t) - 1))
          = tailWeight K (φ 0) * (Real.exp (δ * t))⁻¹ +
              (C_K / δ) * ((Real.exp (δ * t))⁻¹ * Real.exp (δ * t) - (Real.exp (δ * t))⁻¹) := by
            ring
        _ = tailWeight K (φ 0) * Real.exp (-δ * t) + (C_K / δ) * (1 - Real.exp (-δ * t)) := by
            rw [inv_mul_cancel₀ (Real.exp_pos (δ * t)).ne', hexp_inv]
    rw [hrew1, hrew2] at hmul
    have hw0_le : tailWeight K (φ 0) ≤ R_B ^ 2 := by
      have h0 := tailWeight_le_norm_sq K (φ 0)
      have hφ0_sq : ‖φ 0‖ ^ 2 ≤ R_B ^ 2 := by
        have := hbdd 0 le_rfl
        nlinarith [norm_nonneg (φ 0)]
      exact h0.trans hφ0_sq
    have h1m_le_one : 1 - Real.exp (-δ * t) ≤ 1 := by
      have := (Real.exp_pos (-δ * t)).le
      linarith
    calc
      tailWeight K (φ t)
        ≤ tailWeight K (φ 0) * Real.exp (-δ * t) + (C_K / δ) * (1 - Real.exp (-δ * t)) := hmul
      _ ≤ R_B ^ 2 * Real.exp (-δ * t) + (C_K / δ) * 1 := by
          gcongr
      _ = R_B ^ 2 * Real.exp (-δ * t) + C_K / δ := by ring

/-- **Lemma 5.2 (`\label{Lemma:asymtailgamma}`)**: Uniform asymptotic tail-end decay of dfDNLS
trajectories originating from any bounded subset `B ⊆ ℓ²(ℤ; ℂ)`. -/
theorem asymTail_dfDNLSSemigroup (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) (g : LatticeL2)
    {B : Set LatticeL2} (hB : Bornology.IsBounded B) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ T ≥ 0, ∃ M : ℕ, ∀ φ₀ ∈ B, ∀ t ≥ T, ∀ K ≥ M,
      ‖dfDNLSSemigroup γ δ g t φ₀‖ ^ 2 -
          ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖dfDNLSSemigroup γ δ g t φ₀ n‖ ^ 2 ≤
        ξ := by
  obtain ⟨R₀, hR₀⟩ := hB.subset_closedBall 0
  let R_abs := max R₀ 0
  let R_B := Real.sqrt (R_abs ^ 2 + dnlsAsymRadiusSq δ g) + 1
  have hR_B_pos : 0 < R_B := by positivity
  have hbdd_B : ∀ φ₀ ∈ B, ∀ s ≥ 0, ‖dfDNLSSemigroup γ δ g s φ₀‖ ≤ R_B := by
    intro φ₀ hφ₀ s hs
    have hφ₀_le : ‖φ₀‖ ≤ R_abs := by
      have h1 := hR₀ hφ₀
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      exact h1.trans (le_max_left R₀ 0)
    have hφ₀_sq : ‖φ₀‖ ^ 2 ≤ R_abs ^ 2 := by nlinarith [norm_nonneg φ₀]
    have h1m : 0 ≤ 1 - Real.exp (-δ * s) := by
      have : Real.exp (-δ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    have h1m_le : 1 - Real.exp (-δ * s) ≤ 1 := by
      have := (Real.exp_pos (-δ * s)).le
      linarith
    have hexp_le : Real.exp (-δ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsq_sem : ‖dfDNLSSemigroup γ δ g s φ₀‖ ^ 2 ≤ R_abs ^ 2 + dnlsAsymRadiusSq δ g := by
      calc
        ‖dfDNLSSemigroup γ δ g s φ₀‖ ^ 2
          ≤ ‖φ₀‖ ^ 2 * Real.exp (-δ * s) +
              dnlsAsymRadiusSq δ g * (1 - Real.exp (-δ * s)) :=
            norm_sq_dfDNLSSemigroup_le γ hδ g φ₀ hs
        _ ≤ R_abs ^ 2 * 1 + dnlsAsymRadiusSq δ g * 1 := by
            gcongr
            exact dnlsAsymRadiusSq_nonneg δ g
        _ = R_abs ^ 2 + dnlsAsymRadiusSq δ g := by ring
    have hsq_RB : R_abs ^ 2 + dnlsAsymRadiusSq δ g ≤ R_B ^ 2 := by
      have hrt := Real.sq_sqrt (show 0 ≤ R_abs ^ 2 + dnlsAsymRadiusSq δ g by
        have := dnlsAsymRadiusSq_nonneg δ g
        positivity)
      nlinarith [Real.sqrt_nonneg (R_abs ^ 2 + dnlsAsymRadiusSq δ g)]
    nlinarith [norm_nonneg (dfDNLSSemigroup γ δ g s φ₀)]
  let T := max 0 ((1 / δ) * Real.log (2 * R_B ^ 2 / ξ))
  have hT_nonneg : 0 ≤ T := le_max_left 0 _
  have hT_bound : ∀ t ≥ T, R_B ^ 2 * Real.exp (-δ * t) ≤ ξ / 2 := by
    intro t ht
    have ht_log : (1 / δ) * Real.log (2 * R_B ^ 2 / ξ) ≤ t := (le_max_right _ _).trans ht
    have hmul : Real.log (2 * R_B ^ 2 / ξ) ≤ δ * t := by
      have h1 := mul_le_mul_of_nonneg_left ht_log hδ.le
      rw [← mul_assoc, mul_one_div_cancel hδ.ne', one_mul] at h1
      exact h1
    have hlog_inv : -δ * t ≤ Real.log (ξ / (2 * R_B ^ 2)) := by
      rw [← inv_div, Real.log_inv]
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_inv
    rw [Real.exp_log (by positivity)] at hexp
    calc
      R_B ^ 2 * Real.exp (-δ * t) ≤ R_B ^ 2 * (ξ / (2 * R_B ^ 2)) := by gcongr
      _ = ξ / 2 := by field_simp [hR_B_pos.ne']
  have htail_lim :
      Filter.Tendsto
        (fun K₀ : ℕ ↦ ((2 / (K₀ : ℝ)) * R_B ^ 2 + (1 / δ) * tailWeight K₀ g) / δ)
        Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun K₀ : ℕ ↦ (2 / (K₀ : ℝ)) * R_B ^ 2) Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun K₀ : ℕ ↦ (2 : ℝ) / (K₀ : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using hinv.mul tendsto_const_nhds
    have h2 : Filter.Tendsto (fun K₀ : ℕ ↦ (1 / δ) * tailWeight K₀ g) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_tailWeight_atTop_zero g)
    simpa using (h1.add h2).div_const δ
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp htail_lim).2 (ξ / 2) (half_pos hξ))
  let M₁ := max M₀ 1
  refine ⟨T, hT_nonneg, 2 * M₁, fun φ₀ hφ₀ t ht K hK ↦ ?_⟩
  let K₀ := K / 2
  have hK₀_ge_M₁ : M₁ ≤ K₀ := by omega
  have hK₀_ge_one : 1 ≤ K₀ := (le_max_right M₀ 1).trans hK₀_ge_M₁
  have hK₀_ge_M₀ : M₀ ≤ K₀ := (le_max_left M₀ 1).trans hK₀_ge_M₁
  have htwo_K₀_le : 2 * (K₀ : ℤ) ≤ (K : ℤ) := by omega
  have hsum_mono :
      ∑ n ∈ Finset.Icc (-(2 * (K₀ : ℤ))) (2 * (K₀ : ℤ)), ‖dfDNLSSemigroup γ δ g t φ₀ n‖ ^ 2 ≤
        ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖dfDNLSSemigroup γ δ g t φ₀ n‖ ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
    intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  have ht0 : 0 ≤ t := hT_nonneg.trans ht
  have hw := tailWeight_dfDNLSSemigroup_le hK₀_ge_one hδ hR_B_pos γ g φ₀ (hbdd_B φ₀ hφ₀) ht0
  have htail_le_w := norm_sq_sub_sum_Icc_two_mul_le_tailWeight hK₀_ge_one
    (dfDNLSSemigroup γ δ g t φ₀)
  have hCK_le : ((2 / (K₀ : ℝ)) * R_B ^ 2 + (1 / δ) * tailWeight K₀ g) / δ ≤ ξ / 2 :=
    (hM₀ K₀ hK₀_ge_M₀).le
  linarith [hT_bound t ht]

/-! ### Proposition 5.1 & Theorem 5.1: Asymptotic Compactness and Global Attractor -/

private lemma seq_compact_dfDNLSSemigroup_of_isBounded (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) (g : LatticeL2)
    {D : Set LatticeL2} (hD : Bornology.IsBounded D)
    {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
    {x : ℕ → LatticeL2} (hx : ∀ k : ℕ, x k ∈ D) :
    ∃ a : LatticeL2, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (fun k ↦ dfDNLSSemigroup γ δ g (t (φ k)) (x (φ k))) Filter.atTop (nhds a) := by
  let y : ℕ → LatticeL2 := fun k ↦ dfDNLSSemigroup γ δ g (t k) (x k)
  obtain ⟨R₀, hR₀⟩ := hD.subset_closedBall 0
  let R_D := max R₀ 0
  let R_unif := Real.sqrt (R_D ^ 2 + dnlsAsymRadiusSq δ g) + 1
  have hR_unif_pos : 0 < R_unif := by positivity
  obtain ⟨N₁, hN₁⟩ :=
    Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_ge_atTop (0 : ℝ)))
  let R_fin := (Finset.range (N₁ + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ ‖y k‖)
  let R := max R_unif R_fin
  have hbdd_y : ∀ k : ℕ, ‖y k‖ ≤ R := by
    intro k
    rcases le_total k N₁ with hk | hk
    · have hmem : k ∈ Finset.range (N₁ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      exact (Finset.le_sup' (fun j ↦ ‖y j‖) hmem).trans (le_max_right R_unif R_fin)
    · have htk : 0 ≤ t k := hN₁ k hk
      have hxk : ‖x k‖ ≤ R_D := by
        have h1 := hR₀ (hx k)
        rw [Metric.mem_closedBall, dist_zero_right] at h1
        exact h1.trans (le_max_left R₀ 0)
      have hxk_sq : ‖x k‖ ^ 2 ≤ R_D ^ 2 := by nlinarith [norm_nonneg (x k)]
      have h1m : 0 ≤ 1 - Real.exp (-δ * t k) := by
        have : Real.exp (-δ * t k) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        linarith
      have h1m_le : 1 - Real.exp (-δ * t k) ≤ 1 := by
        have := (Real.exp_pos (-δ * t k)).le
        linarith
      have hexp_le : Real.exp (-δ * t k) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hsq : ‖y k‖ ^ 2 ≤ R_D ^ 2 + dnlsAsymRadiusSq δ g := by
        calc
          ‖y k‖ ^ 2
            ≤ ‖x k‖ ^ 2 * Real.exp (-δ * t k) +
                dnlsAsymRadiusSq δ g * (1 - Real.exp (-δ * t k)) :=
              norm_sq_dfDNLSSemigroup_le γ hδ g (x k) htk
          _ ≤ R_D ^ 2 * 1 + dnlsAsymRadiusSq δ g * 1 := by
              gcongr
              exact dnlsAsymRadiusSq_nonneg δ g
          _ = R_D ^ 2 + dnlsAsymRadiusSq δ g := by ring
      have hsq_R : R_D ^ 2 + dnlsAsymRadiusSq δ g ≤ R_unif ^ 2 := by
        have hrt := Real.sq_sqrt (show 0 ≤ R_D ^ 2 + dnlsAsymRadiusSq δ g by
          have := dnlsAsymRadiusSq_nonneg δ g
          positivity)
        nlinarith [Real.sqrt_nonneg (R_D ^ 2 + dnlsAsymRadiusSq δ g)]
      have hyk_le : ‖y k‖ ≤ R_unif := by nlinarith [norm_nonneg (y k)]
      exact hyk_le.trans (le_max_left R_unif R_fin)
  have htail_y : ∀ ε > 0, ∃ K : ℕ, ∃ N₀ : ℕ, ∀ k ≥ N₀,
      ‖y k‖ ^ 2 - ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖y k n‖ ^ 2 ≤ ε := by
    intro ε hε
    obtain ⟨T, _, M, htail⟩ := asymTail_dfDNLSSemigroup γ hδ g hD hε
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_ge_atTop T))
    exact ⟨M, N₀, fun k hk ↦ htail (x k) (hx k) (t k) (hN₀ k hk) M le_rfl⟩
  have hcomp : IsCompact (closure (Set.range y)) :=
    isCompact_closure_of_uniform_tail hbdd_y htail_y
  have hymem : ∀ k : ℕ, y k ∈ closure (Set.range y) := fun k ↦
    subset_closure (Set.mem_range_self k)
  obtain ⟨a, _, φ, hφ_mono, hφ_lim⟩ := hcomp.isSeqCompact hymem
  exact ⟨a, φ, hφ_mono, hφ_lim⟩

/-- **Proposition 5.1 (`\label{Proposition:asymcompgamma}`)**: The dfDNLS semigroup
`{S_γ(t)}_{t ≥ 0}` is asymptotically compact on `LatticeL2`. -/
theorem isAsymptoticallyCompact_dfDNLSSemigroup (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) (g : LatticeL2) :
    Dynamics.Semigroup.IsAsymptoticallyCompact (dfDNLSSemigroup γ δ g) := by
  let r₀ := Real.sqrt (dnlsAsymRadiusSq δ g) + 1
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_sq : dnlsAsymRadiusSq δ g < r₀ ^ 2 := by
    have hsq : Real.sqrt (dnlsAsymRadiusSq δ g) ^ 2 = dnlsAsymRadiusSq δ g :=
      Real.sq_sqrt (dnlsAsymRadiusSq_nonneg δ g)
    nlinarith [Real.sqrt_nonneg (dnlsAsymRadiusSq δ g)]
  let B₀ : Set LatticeL2 := Metric.closedBall 0 r₀
  have hB₀_bdd : Bornology.IsBounded B₀ := Metric.isBounded_closedBall
  have hB₀_abs : Dynamics.Semigroup.IsAbsorbingSet (dfDNLSSemigroup γ δ g) B₀ :=
    isAbsorbingSet_closedBall_dfDNLSSemigroup γ hδ hr₀_pos g hr₀_sq
  have hseq_B₀ :
      ∀ (t : ℕ → ℝ), Filter.Tendsto t Filter.atTop Filter.atTop →
        ∀ (x : ℕ → LatticeL2), (∀ n, x n ∈ B₀) →
          ∃ a : LatticeL2, ∃ φ : ℕ → ℕ, StrictMono φ ∧
            Filter.Tendsto (fun n ↦ dfDNLSSemigroup γ δ g (t (φ n)) (x (φ n)))
              Filter.atTop (nhds a) :=
    fun _ ht _ hx ↦ seq_compact_dfDNLSSemigroup_of_isBounded γ hδ g hB₀_bdd ht hx
  refine ⟨omegaLimit Filter.atTop (dfDNLSSemigroup γ δ g) B₀,
    Dynamics.Semigroup.isCompact_omegaLimit_of_seq_compact hseq_B₀, fun D hD ↦ ?_⟩
  exact Dynamics.Semigroup.uniformlyAttracts_of_isAbsorbingSet
    (isContinuousSemigroup_dfDNLSSemigroup γ hδ g) hB₀_abs
    (Dynamics.Semigroup.uniformlyAttracts_omegaLimit_of_seq_compact hseq_B₀) hD

/-- Canonical global attractor `𝒜_γ` of the dfDNLS semigroup `{S_γ(t)}_{t ≥ 0}`
(`main.tex` Theorem 5.1, `\label{Theorem:attractorDNLS}`). -/
noncomputable def dnlsAttractor (γ δ : ℝ) (g : LatticeL2) : Set LatticeL2 :=
  omegaLimit Filter.atTop (dfDNLSSemigroup γ δ g)
    (Metric.closedBall 0 (Real.sqrt (dnlsAsymRadiusSq δ g) + 1))

/-- **Theorem 5.1 (`\label{Theorem:attractorDNLS}`)**: For every `γ : ℝ`, `δ > 0`, `g ∈ ℓ²(ℤ; ℂ)`,
and `r̃ > 0` with `(4 / δ²) ‖g‖² < r̃²`, `dnlsAttractor γ δ g` is the unique compact global
attractor for `dfDNLSSemigroup γ δ g`, and is contained in `Metric.closedBall 0 r̃`. -/
theorem existsUnique_dnlsAttractor (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) (g : LatticeL2)
    {r_tilde : ℝ} (hr_pos : 0 < r_tilde) (hr : dnlsAsymRadiusSq δ g < r_tilde ^ 2) :
    Dynamics.Semigroup.IsCompactGlobalAttractor (dfDNLSSemigroup γ δ g)
        (dnlsAttractor γ δ g) ∧
      dnlsAttractor γ δ g ⊆ Metric.closedBall 0 r_tilde ∧
      ∀ A' : Set LatticeL2,
        Dynamics.Semigroup.IsCompactGlobalAttractor (dfDNLSSemigroup γ δ g) A' →
        A' = dnlsAttractor γ δ g := by
  let r₀ := Real.sqrt (dnlsAsymRadiusSq δ g) + 1
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_sq : dnlsAsymRadiusSq δ g < r₀ ^ 2 := by
    have hsq : Real.sqrt (dnlsAsymRadiusSq δ g) ^ 2 = dnlsAsymRadiusSq δ g :=
      Real.sq_sqrt (dnlsAsymRadiusSq_nonneg δ g)
    nlinarith [Real.sqrt_nonneg (dnlsAsymRadiusSq δ g)]
  have hB₀_abs :
      Dynamics.Semigroup.IsAbsorbingSet (dfDNLSSemigroup γ δ g) (Metric.closedBall 0 r₀) :=
    isAbsorbingSet_closedBall_dfDNLSSemigroup γ hδ hr₀_pos g hr₀_sq
  have hA :
      Dynamics.Semigroup.IsCompactGlobalAttractor (dfDNLSSemigroup γ δ g)
        (dnlsAttractor γ δ g) :=
    Dynamics.Semigroup.isCompactGlobalAttractor_omegaLimit_of_isAsymptoticallySmooth
      (isContinuousSemigroup_dfDNLSSemigroup γ hδ g) Metric.isBounded_closedBall hB₀_abs
      (Dynamics.Semigroup.isAsymptoticallySmooth_of_isAsymptoticallyCompact
        (isAsymptoticallyCompact_dfDNLSSemigroup γ hδ g))
  have hsub : dnlsAttractor γ δ g ⊆ Metric.closedBall 0 r_tilde := by
    have hBr_abs := isAbsorbingSet_closedBall_dfDNLSSemigroup γ hδ hr_pos g hr
    obtain ⟨t₀, ht₀, habs⟩ :=
      Dynamics.Semigroup.isAbsorbingSet_iff.mp hBr_abs (dnlsAttractor γ δ g)
        hA.isCompact.isBounded
    rw [← hA.isStrictlyInvariant ht₀]
    exact habs le_rfl
  exact ⟨hA, hsub, fun A' hA' ↦ hA'.eq_of_isCompactGlobalAttractor hA⟩

/-- Characterization of `dnlsAttractor γ δ g` as the `ω`-limit set of any absorbing closed ball
`Metric.closedBall 0 r̃` (`r̃ > 0`, `dnlsAsymRadiusSq δ g < r̃ ^ 2`). -/
theorem dnlsAttractor_eq_omegaLimit_closedBall (γ : ℝ) {δ r_tilde : ℝ} (hδ : 0 < δ)
    (hr_pos : 0 < r_tilde) (g : LatticeL2) (hr : dnlsAsymRadiusSq δ g < r_tilde ^ 2) :
    dnlsAttractor γ δ g =
      omegaLimit Filter.atTop (dfDNLSSemigroup γ δ g) (Metric.closedBall 0 r_tilde) :=
  (existsUnique_dnlsAttractor γ hδ g hr_pos hr).1.eq_omegaLimit_of_isBounded_isAbsorbingSet
    (isContinuousSemigroup_dfDNLSSemigroup γ hδ g) Metric.isBounded_closedBall
    (isAbsorbingSet_closedBall_dfDNLSSemigroup γ hδ hr_pos g hr)

end

end Papers.arxiv_2103_03533
