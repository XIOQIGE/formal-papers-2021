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

public import PaperLib.Dynamics.Semigroup.Defs
public import Papers.arxiv_2103_03533.EnergyBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Global Well-Posedness and Continuous Solution Semigroups

Global existence and uniqueness of `C¹` solutions on `[0, ∞)` in `ℓ²(ℤ; ℂ)` for both the
damped and forced Ablowitz–Ladik (dfAL) and discrete nonlinear Schrödinger (dfDNLS) systems,
together with their continuous dynamical semigroups `{S_μ(t)}_{t ≥ 0}` and `{S_γ(t)}_{t ≥ 0}`.

## Main declarations

- `Papers.«arxiv-2103.03533».existsUnique_global_alSolution`,
  `Papers.«arxiv-2103.03533».existsUnique_global_dnlsSolution`: Proposition 2.1
  (`\label{Proposition:unique}`).
- `Papers.«arxiv-2103.03533».dfALSemigroup`, `Papers.«arxiv-2103.03533».dfDNLSSemigroup`,
  `Papers.«arxiv-2103.03533».isContinuousSemigroup_dfALSemigroup`,
  `Papers.«arxiv-2103.03533».isContinuousSemigroup_dfDNLSSemigroup`: continuous solution semigroups.

## Source correspondence

- `main.tex` (`arXiv:2103.03533`), Section 2
  (`\label{Proposition:unique}`, equations (15)–(21)).

## Formalization notes

- None.
-/

namespace Papers.arxiv_2103_03533

open scoped ENNReal NNReal

public section

/-- Explicit a priori radius bound on `[0, T]` for dfAL solutions (`μ ≥ 0, δ > 0`). -/
@[expose] noncomputable def alRadiusBound (μ δ : ℝ) (g ψ₀ : LatticeL2) (T : ℝ) : ℝ :=
  if 0 < μ then
    let B := alLyapunov μ ψ₀ + (2 * μ / δ) * ‖g‖ ^ 2 * max T 0
    Real.sqrt (Real.exp B * B / μ) + 1
  else
    Real.sqrt (‖ψ₀‖ ^ 2 + (4 / δ ^ 2) * ‖g‖ ^ 2) + 1

theorem alRadiusBound_nonneg (μ δ : ℝ) (g ψ₀ : LatticeL2) (T : ℝ) :
    0 ≤ alRadiusBound μ δ g ψ₀ T := by
  dsimp [alRadiusBound]
  split_ifs <;> positivity

theorem alRadiusBound_mono (μ : ℝ) {δ : ℝ} (hδ : 0 < δ) (g ψ₀ : LatticeL2)
    {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    alRadiusBound μ δ g ψ₀ T₁ ≤ alRadiusBound μ δ g ψ₀ T₂ := by
  dsimp [alRadiusBound]
  split_ifs with hμ_pos
  · have hmax : max T₁ 0 ≤ max T₂ 0 := max_le_max_right 0 hT
    have hlyap0 : 0 ≤ alLyapunov μ ψ₀ :=
      tsum_nonneg fun n ↦ Real.log_nonneg (by nlinarith [sq_nonneg ‖ψ₀ n‖])
    have hB0 : 0 ≤ alLyapunov μ ψ₀ + (2 * μ / δ) * ‖g‖ ^ 2 * max T₁ 0 := by positivity
    gcongr
  · exact le_rfl

theorem norm_cutoffFlow_al_le {μ δ R : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ) (hR : 0 ≤ R)
    (g ψ₀ : LatticeL2) {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖cutoffFlow μ 0 δ g hR ψ₀ t‖ ≤ alRadiusBound μ δ g ψ₀ T := by
  let ψ := cutoffFlow μ 0 δ g hR ψ₀
  have hψ : ∀ s, HasDerivAt ψ ((radialCutoff R (ψ s) : ℂ) • alField μ δ g (ψ s)) s := fun s ↦
    hasDerivAt_cutoffFlow μ 0 δ g hR ψ₀ s
  dsimp [alRadiusBound]
  split_ifs with hμ_pos
  · have hcont_ψ : Continuous ψ := continuous_iff_continuousAt.mpr fun s ↦ (hψ s).continuousAt
    have hP := alLyapunov_trajectory_le hμ_pos hδ ((continuous_radialCutoff R).comp hcont_ψ)
      (fun s ↦ radialCutoff_nonneg R (ψ s)) (fun s ↦ radialCutoff_le_one R (ψ s)) hψ ht0
    have hψ0 : ψ 0 = ψ₀ := cutoffFlow_zero μ 0 δ g hR ψ₀
    rw [hψ0] at hP
    let B := alLyapunov μ ψ₀ + (2 * μ / δ) * ‖g‖ ^ 2 * max T 0
    have hPB : alLyapunov μ (ψ t) ≤ B := by
      have ht_le : t ≤ max T 0 := htT.trans (le_max_left T 0)
      have hmul : (2 * μ / δ) * ‖g‖ ^ 2 * t ≤ (2 * μ / δ) * ‖g‖ ^ 2 * max T 0 := by gcongr
      dsimp [B]
      linarith
    have hsq := mul_norm_sq_le_of_alLyapunov_le hμ_pos hPB
    have hdiv : ‖ψ t‖ ^ 2 ≤ Real.exp B * B / μ := (le_div_iff₀' hμ_pos).mpr hsq
    calc
      ‖ψ t‖ = Real.sqrt (‖ψ t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (Real.exp B * B / μ) := Real.sqrt_le_sqrt hdiv
      _ ≤ Real.sqrt (Real.exp B * B / μ) + 1 := by linarith
  · have hμ0 : μ = 0 := le_antisymm (not_lt.mp hμ_pos) hμ
    have hsq := norm_sq_cutoffFlow_dnls_le (γ := 0) hδ hR g ψ₀ ht0
    have hfield_eq : cutoffField μ 0 δ g R = cutoffField 0 0 δ g R := by simp [hμ0]
    have hflow_eq : ‖ψ t‖ ^ 2 ≤ ‖ψ₀‖ ^ 2 + (4 / δ ^ 2) * ‖g‖ ^ 2 := by
      have heq : ψ = cutoffFlow 0 0 δ g hR ψ₀ := by
        have hψ0 : ψ 0 = ψ₀ := cutoffFlow_zero μ 0 δ g hR ψ₀
        rw [← hψ0]
        exact eq_cutoffFlow 0 0 δ g hR
          (fun s ↦ by rw [← hfield_eq]; exact hψ s)
      rw [heq]
      exact hsq
    calc
      ‖ψ t‖ = Real.sqrt (‖ψ t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖ψ₀‖ ^ 2 + (4 / δ ^ 2) * ‖g‖ ^ 2) := Real.sqrt_le_sqrt hflow_eq
      _ ≤ Real.sqrt (‖ψ₀‖ ^ 2 + (4 / δ ^ 2) * ‖g‖ ^ 2) + 1 := by linarith

/-- Solution semigroup `{S_μ(t)}_{t ≥ 0}` associated with the dfAL system (`main.tex` eq. (18)). -/
noncomputable def dfALSemigroup (μ δ : ℝ) (g : LatticeL2) (t : ℝ) (ψ₀ : LatticeL2) :
    LatticeL2 :=
  if 0 ≤ t then
    cutoffFlow μ 0 δ g (alRadiusBound_nonneg μ δ g ψ₀ (max t 0)) ψ₀ t
  else
    ψ₀

@[simp]
theorem dfALSemigroup_zero (μ δ : ℝ) (g ψ₀ : LatticeL2) :
    dfALSemigroup μ δ g 0 ψ₀ = ψ₀ := by
  simp [dfALSemigroup, cutoffFlow_zero]

theorem dfALSemigroup_of_nonneg (μ δ : ℝ) (g : LatticeL2) {t : ℝ} (ht : 0 ≤ t)
    (ψ₀ : LatticeL2) :
    dfALSemigroup μ δ g t ψ₀ =
      cutoffFlow μ 0 δ g (alRadiusBound_nonneg μ δ g ψ₀ (max t 0)) ψ₀ t := by
  dsimp [dfALSemigroup]
  split_ifs
  rfl

theorem dfALSemigroup_of_neg (μ δ : ℝ) (g : LatticeL2) {t : ℝ} (ht : t < 0)
    (ψ₀ : LatticeL2) :
    dfALSemigroup μ δ g t ψ₀ = ψ₀ := by
  dsimp [dfALSemigroup]
  split_ifs with h
  · exact absurd h (not_le.mpr ht)
  · rfl

private lemma cutoffFlow_al_compat {μ δ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ) (g ψ₀ : LatticeL2)
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂) {s : ℝ} (hs : s ∈ Set.Icc 0 T₁) :
    cutoffFlow μ 0 δ g (alRadiusBound_nonneg μ δ g ψ₀ T₁) ψ₀ s =
      cutoffFlow μ 0 δ g (alRadiusBound_nonneg μ δ g ψ₀ T₂) ψ₀ s := by
  let R₁ := alRadiusBound μ δ g ψ₀ T₁
  let R₂ := alRadiusBound μ δ g ψ₀ T₂
  have hR₁ : 0 ≤ R₁ := alRadiusBound_nonneg μ δ g ψ₀ T₁
  have hR₂ : 0 ≤ R₂ := alRadiusBound_nonneg μ δ g ψ₀ T₂
  have hR₁₂ : R₁ ≤ R₂ := by
    dsimp [R₁, R₂, alRadiusBound]
    split_ifs with hμ_pos
    · have hmax : max T₁ 0 ≤ max T₂ 0 := max_le_max_right 0 hT₁₂
      have hB0 : 0 ≤ alLyapunov μ ψ₀ + (2 * μ / δ) * ‖g‖ ^ 2 * max T₁ 0 := by
        have hlyap0 : 0 ≤ alLyapunov μ ψ₀ :=
          tsum_nonneg fun n ↦ Real.log_nonneg (by nlinarith [sq_nonneg ‖ψ₀ n‖])
        positivity
      gcongr
    · exact le_rfl
  let φ₁ := cutoffFlow μ 0 δ g hR₁ ψ₀
  let φ₂ := cutoffFlow μ 0 δ g hR₂ ψ₀
  have hφ₁_bdd : ∀ u ∈ Set.Icc 0 T₁, ‖φ₁ u‖ ≤ R₁ := fun u hu ↦
    norm_cutoffFlow_al_le hμ hδ hR₁ g ψ₀ hu.1 hu.2
  have hφ₂_bdd : ∀ u ∈ Set.Icc 0 T₁, ‖φ₂ u‖ ≤ R₂ := fun u hu ↦
    norm_cutoffFlow_al_le hμ hδ hR₂ g ψ₀ hu.1 (hu.2.trans hT₁₂)
  have hφ₁_ode : ∀ u ∈ Set.Icc 0 T₁,
      HasDerivWithinAt φ₁ (alField μ δ g (φ₁ u)) (Set.Ici 0) u := by
    intro u hu
    have hd := hasDerivAt_cutoffFlow μ 0 δ g hR₁ ψ₀ u
    rw [cutoffField_eq_of_norm_le (hφ₁_bdd u hu)] at hd
    exact hd.hasDerivWithinAt
  have hφ₂_ode : ∀ u ∈ Set.Icc 0 T₁,
      HasDerivWithinAt φ₂ (alField μ δ g (φ₂ u)) (Set.Ici 0) u := by
    intro u hu
    have hd := hasDerivAt_cutoffFlow μ 0 δ g hR₂ ψ₀ u
    rw [cutoffField_eq_of_norm_le (hφ₂_bdd u hu)] at hd
    exact hd.hasDerivWithinAt
  obtain ⟨L, hL⟩ := lipschitzOnWith_combinedField_closedBall μ 0 δ g hR₂
  exact ODE_solution_unique_of_mem_Icc_right
    (v := fun _ ↦ alField μ δ g) (s := fun _ ↦ Metric.closedBall 0 R₂) (K := L)
    (fun _ _ ↦ hL)
    (continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_cutoffFlow μ 0 δ g hR₁ ψ₀ u).continuousAt).continuousOn
    (fun u hu ↦ (hφ₁_ode u (Set.Ico_subset_Icc_self hu)).mono (Set.Ici_subset_Ici.mpr hu.1))
    (fun u hu ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (hφ₁_bdd u (Set.Ico_subset_Icc_self hu)).trans hR₁₂)
    (continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_cutoffFlow μ 0 δ g hR₂ ψ₀ u).continuousAt).continuousOn
    (fun u hu ↦ (hφ₂_ode u (Set.Ico_subset_Icc_self hu)).mono (Set.Ici_subset_Ici.mpr hu.1))
    (fun u hu ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hφ₂_bdd u (Set.Ico_subset_Icc_self hu))
    ((cutoffFlow_zero μ 0 δ g hR₁ ψ₀).trans
      (cutoffFlow_zero μ 0 δ g hR₂ ψ₀).symm)
    hs

theorem hasDerivWithinAt_dfALSemigroup {μ δ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (g ψ₀ : LatticeL2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ dfALSemigroup μ δ g s ψ₀)
      (alField μ δ g (dfALSemigroup μ δ g t ψ₀)) (Set.Ici 0) t := by
  let T := t + 1
  have hT : 0 ≤ T := by linarith
  let R_T := alRadiusBound μ δ g ψ₀ T
  have hR_T : 0 ≤ R_T := alRadiusBound_nonneg μ δ g ψ₀ T
  have hev : Set.EqOn (fun s ↦ dfALSemigroup μ δ g s ψ₀)
      (cutoffFlow μ 0 δ g hR_T ψ₀) (Set.Icc 0 T) := by
    intro s hs
    dsimp only
    rw [dfALSemigroup_of_nonneg μ δ g hs.1]
    exact cutoffFlow_al_compat hμ hδ g ψ₀ (le_max_right _ _)
      (max_le hs.2 hT) ⟨hs.1, le_max_left s 0⟩
  have hd_cut := hasDerivAt_cutoffFlow μ 0 δ g hR_T ψ₀ t
  have hbdd_t : ‖cutoffFlow μ 0 δ g hR_T ψ₀ t‖ ≤ R_T :=
    norm_cutoffFlow_al_le hμ hδ hR_T g ψ₀ ht (by linarith : t ≤ T)
  rw [cutoffField_eq_of_norm_le hbdd_t] at hd_cut
  have hnhds : Set.Icc 0 T ∈ nhdsWithin t (Set.Ici 0) :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds (by linarith : t < T)))
      fun x hx ↦ ⟨hx.1, hx.2.le⟩
  have hd_within :
      HasDerivWithinAt (fun s ↦ dfALSemigroup μ δ g s ψ₀)
        (alField μ δ g (cutoffFlow μ 0 δ g hR_T ψ₀ t))
        (Set.Ici 0) t :=
    hd_cut.hasDerivWithinAt.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds hev)
      (hev ⟨ht, by linarith⟩)
  rwa [← hev ⟨ht, by linarith⟩] at hd_within

theorem hasDerivAt_dfALSemigroup_of_pos {μ δ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (g ψ₀ : LatticeL2) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ dfALSemigroup μ δ g s ψ₀)
      (alField μ δ g (dfALSemigroup μ δ g t ψ₀)) t :=
  (hasDerivWithinAt_dfALSemigroup hμ hδ g ψ₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- **Proposition 2.1 (`\label{Proposition:unique}`, dfAL case)**: For every `ψ₀ ∈ ℓ²`, `μ ≥ 0`,
`δ > 0`, and `g ∈ ℓ²`, the dfAL initial value problem has a unique global solution on `[0, ∞)`. -/
theorem existsUnique_global_alSolution {μ δ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (g ψ₀ : LatticeL2) :
    ∃ ψ : ℝ → LatticeL2,
      ψ 0 = ψ₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt ψ (alField μ δ g (ψ t)) (Set.Ici 0) t) ∧
      (∀ t > 0, HasDerivAt ψ (alField μ δ g (ψ t)) t) ∧
      ∀ ψ₂ : ℝ → LatticeL2, ψ₂ 0 = ψ₀ →
        (∀ t ≥ 0, HasDerivWithinAt ψ₂ (alField μ δ g (ψ₂ t)) (Set.Ici 0) t) →
        ∀ t ≥ 0, ψ₂ t = ψ t := by
  let ψ : ℝ → LatticeL2 := fun t ↦ dfALSemigroup μ δ g t ψ₀
  refine ⟨ψ, dfALSemigroup_zero μ δ g ψ₀,
    fun t ht ↦ hasDerivWithinAt_dfALSemigroup hμ hδ g ψ₀ ht,
    fun t ht ↦ hasDerivAt_dfALSemigroup_of_pos hμ hδ g ψ₀ ht, ?_⟩
  intro ψ₂ hψ₂0 hψ₂d t ht
  have hcont₂ : ContinuousOn ψ₂ (Set.Icc 0 t) := fun s hs ↦
    (hψ₂d s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  obtain ⟨R₂, hR₂_ball⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont₂).isBounded.subset_closedBall (0 : LatticeL2)
  let R_t := alRadiusBound μ δ g ψ₀ t
  have hR_t : 0 ≤ R_t := alRadiusBound_nonneg μ δ g ψ₀ t
  let R_max := max (max R₂ 0) R_t
  have hR_max : 0 ≤ R_max := le_trans (le_max_right R₂ 0) (le_max_left _ _)
  have hψ₂_bdd : ∀ s ∈ Set.Icc 0 t, ‖ψ₂ s‖ ≤ R_max := by
    intro s hs
    have hmem := hR₂_ball ⟨s, hs, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans ((le_max_left R₂ 0).trans (le_max_left _ _))
  have hψ_bdd : ∀ s ∈ Set.Icc 0 t, ‖ψ s‖ ≤ R_max := by
    intro s hs
    have heq := cutoffFlow_al_compat hμ hδ g ψ₀ (le_max_right _ _) (max_le hs.2 ht)
      ⟨hs.1, le_max_left s 0⟩
    change ‖dfALSemigroup μ δ g s ψ₀‖ ≤ R_max
    rw [dfALSemigroup_of_nonneg μ δ g hs.1, heq]
    exact (norm_cutoffFlow_al_le hμ hδ hR_t g ψ₀ hs.1 hs.2).trans (le_max_right _ _)
  have hψ_ode : ∀ s ∈ Set.Ico 0 t,
      HasDerivWithinAt ψ (alField μ δ g (ψ s)) (Set.Ici 0) s := fun s hs ↦
    hasDerivWithinAt_dfALSemigroup hμ hδ g ψ₀ hs.1
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 t) := fun s hs ↦
    (hasDerivWithinAt_dfALSemigroup hμ hδ g ψ₀ hs.1).continuousWithinAt.mono
      Set.Icc_subset_Ici_self
  obtain ⟨L, hL⟩ := lipschitzOnWith_combinedField_closedBall μ 0 δ g hR_max
  exact ODE_solution_unique_of_mem_Icc_right
    (v := fun _ ↦ alField μ δ g) (s := fun _ ↦ Metric.closedBall 0 R_max) (K := L)
    (fun _ _ ↦ hL) hcont₂
    (fun s hs ↦ (hψ₂d s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1))
    (fun s hs ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hψ₂_bdd s (Set.Ico_subset_Icc_self hs))
    hψ_cont
    (fun s hs ↦ (hψ_ode s hs).mono (Set.Ici_subset_Ici.mpr hs.1))
    (fun s hs ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hψ_bdd s (Set.Ico_subset_Icc_self hs))
    (hψ₂0.trans (dfALSemigroup_zero μ δ g ψ₀).symm)
    ⟨ht, le_rfl⟩

theorem eq_dfALSemigroup_of_hasDerivWithinAt {μ δ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    {g : LatticeL2} {ψ : ℝ → LatticeL2}
    (hψd : ∀ t ≥ 0, HasDerivWithinAt ψ (alField μ δ g (ψ t)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ψ t = dfALSemigroup μ δ g t (ψ 0) := by
  obtain ⟨φ, _, _, _, hφu⟩ := existsUnique_global_alSolution hμ hδ g (ψ 0)
  have h1 : ψ t = φ t := hφu ψ rfl hψd t ht
  have h2 : dfALSemigroup μ δ g t (ψ 0) = φ t :=
    hφu (fun s ↦ dfALSemigroup μ δ g s (ψ 0)) (dfALSemigroup_zero μ δ g (ψ 0))
      (fun s hs ↦ hasDerivWithinAt_dfALSemigroup hμ hδ g (ψ 0) hs) t ht
  exact h1.trans h2.symm

private lemma dfALSemigroup_eq_cutoffFlow {μ δ R : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ) (hR : 0 ≤ R)
    (g x : LatticeL2) {t : ℝ} (ht : 0 ≤ t)
    (hR_le : alRadiusBound μ δ g x (max t 0) ≤ R) :
    dfALSemigroup μ δ g t x = cutoffFlow μ 0 δ g hR x t := by
  have hcut_bdd : ∀ u ∈ Set.Icc 0 t, ‖cutoffFlow μ 0 δ g hR x u‖ ≤ R := fun u hu ↦
    (norm_cutoffFlow_al_le hμ hδ hR g x hu.1 (hu.2.trans (le_max_left t 0))).trans hR_le
  have hψ_bdd : ∀ u ∈ Set.Icc 0 t, ‖dfALSemigroup μ δ g u x‖ ≤ R := by
    intro u hu
    rw [dfALSemigroup_of_nonneg μ δ g hu.1]
    have hRu : alRadiusBound μ δ g x (max u 0) ≤ R := by
      have hmono : alRadiusBound μ δ g x (max u 0) ≤ alRadiusBound μ δ g x (max t 0) := by
        dsimp [alRadiusBound]
        split_ifs with hμ_pos
        · have hm : max (max u 0) 0 ≤ max (max t 0) 0 :=
            max_le_max_right 0 (max_le_max_right 0 hu.2)
          have hB0 : 0 ≤ alLyapunov μ x + (2 * μ / δ) * ‖g‖ ^ 2 * max (max u 0) 0 := by
            have hlyap0 : 0 ≤ alLyapunov μ x :=
              tsum_nonneg fun n ↦ Real.log_nonneg (by nlinarith [sq_nonneg ‖x n‖])
            positivity
          gcongr
        · exact le_rfl
      exact hmono.trans hR_le
    exact (norm_cutoffFlow_al_le hμ hδ _ g x hu.1 (le_max_left u 0)).trans hRu
  obtain ⟨L, hL⟩ := lipschitzOnWith_combinedField_closedBall μ 0 δ g hR
  exact ODE_solution_unique_of_mem_Icc_right
    (v := fun _ ↦ alField μ δ g) (s := fun _ ↦ Metric.closedBall 0 R) (K := L)
    (fun _ _ ↦ hL)
    (fun u hu ↦ (hasDerivWithinAt_dfALSemigroup hμ hδ g x hu.1).continuousWithinAt.mono
      Set.Icc_subset_Ici_self)
    (fun u hu ↦ (hasDerivWithinAt_dfALSemigroup hμ hδ g x hu.1).mono
      (Set.Ici_subset_Ici.mpr hu.1))
    (fun u hu ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hψ_bdd u (Set.Ico_subset_Icc_self hu))
    (continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_cutoffFlow μ 0 δ g hR x u).continuousAt).continuousOn
    (fun u hu ↦ by
      have hd := hasDerivAt_cutoffFlow μ 0 δ g hR x u
      rw [cutoffField_eq_of_norm_le (hcut_bdd u (Set.Ico_subset_Icc_self hu))] at hd
      exact hd.hasDerivWithinAt.mono (Set.Ici_subset_Ici.mpr hu.1))
    (fun u hu ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hcut_bdd u (Set.Ico_subset_Icc_self hu))
    ((dfALSemigroup_zero μ δ g x).trans (cutoffFlow_zero μ 0 δ g hR x).symm)
    ⟨ht, le_rfl⟩

/-- `{S_μ(t)}_{t ≥ 0}` is a continuous dynamical semigroup on `LatticeL2` (`main.tex` §2). -/
theorem isContinuousSemigroup_dfALSemigroup {μ δ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (g : LatticeL2) :
    Dynamics.Semigroup.IsContinuousSemigroup (dfALSemigroup μ δ g) := by
  rw [Dynamics.Semigroup.isContinuousSemigroup_iff]
  refine ⟨fun x ↦ dfALSemigroup_zero μ δ g x, fun t s ht hs x ↦ ?_, fun t ht ↦ ?_⟩
  · have hshift :
        ∀ u ≥ 0, HasDerivWithinAt (fun r ↦ dfALSemigroup μ δ g (r + s) x)
          (alField μ δ g (dfALSemigroup μ δ g (u + s) x)) (Set.Ici 0) u := by
      intro u hu
      have hd := hasDerivWithinAt_dfALSemigroup hμ hδ g x (add_nonneg hu hs)
      have hmap : Set.MapsTo (fun r ↦ r + s) (Set.Ici 0) (Set.Ici 0) := fun r hr ↦
        add_nonneg hr hs
      simpa only [Function.comp_def, id_eq, one_smul] using
        hd.scomp u ((hasDerivWithinAt_id u (Set.Ici 0)).add_const s) hmap
    have heq := eq_dfALSemigroup_of_hasDerivWithinAt hμ hδ hshift ht
    simpa only [zero_add] using heq
  · rw [continuous_iff_continuousAt]
    intro x₀
    let R_ball := ‖x₀‖ + 1
    let B_max := μ * R_ball ^ 2 + (2 * μ / δ) * ‖g‖ ^ 2 * max t 0
    let R_unif :=
      if 0 < μ then Real.sqrt (Real.exp B_max * B_max / μ) + 1
      else Real.sqrt (R_ball ^ 2 + (4 / δ ^ 2) * ‖g‖ ^ 2) + 1
    have hR_unif : 0 ≤ R_unif := by dsimp [R_unif]; split_ifs <;> positivity
    have hlocally : ∀ x ∈ Metric.ball x₀ 1,
        dfALSemigroup μ δ g t x = cutoffFlow μ 0 δ g hR_unif x t := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hx_norm : ‖x‖ ≤ R_ball := by
        calc
          ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_le_insert' x x₀
          _ ≤ ‖x₀‖ + 1 := by linarith
      have hR_le : alRadiusBound μ δ g x (max t 0) ≤ R_unif := by
        dsimp [alRadiusBound, R_unif]
        split_ifs with hμ_pos
        · have hlyap : alLyapunov μ x ≤ μ * R_ball ^ 2 := by
            have h0 := alLyapunov_le_mul_norm_sq hμ x
            have hsq : ‖x‖ ^ 2 ≤ R_ball ^ 2 := by nlinarith [norm_nonneg x]
            exact h0.trans (mul_le_mul_of_nonneg_left hsq hμ)
          have hB0 : 0 ≤ alLyapunov μ x + (2 * μ / δ) * ‖g‖ ^ 2 * max (max t 0) 0 := by
            have hlyap0 : 0 ≤ alLyapunov μ x :=
              tsum_nonneg fun n ↦ Real.log_nonneg (by nlinarith [sq_nonneg ‖x n‖])
            positivity
          have hB_le :
              alLyapunov μ x + (2 * μ / δ) * ‖g‖ ^ 2 * max (max t 0) 0 ≤ B_max := by
            have hm : max (max t 0) 0 = max t 0 := max_eq_left (le_max_right t 0)
            have hpos : 0 ≤ (2 * μ / δ) * ‖g‖ ^ 2 * max t 0 := by positivity
            rw [hm]
            dsimp [B_max]
            linarith
          gcongr
        · have hsq_le : ‖x‖ ^ 2 ≤ R_ball ^ 2 := by nlinarith [norm_nonneg x]
          gcongr
      exact dfALSemigroup_eq_cutoffFlow hμ hδ hR_unif g x ht hR_le
    have hcont_cut : Continuous (fun x ↦ cutoffFlow μ 0 δ g hR_unif x t) :=
      continuous_cutoffFlow_eval μ 0 δ g hR_unif t
    exact hcont_cut.continuousAt.congr
      (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one)
        fun x hx ↦ (hlocally x hx).symm)

/-- Explicit global a priori radius bound for dfDNLS solutions (`δ > 0`). -/
@[expose] noncomputable def dnlsRadiusBound (δ : ℝ) (g φ₀ : LatticeL2) : ℝ :=
  Real.sqrt (‖φ₀‖ ^ 2 + (4 / δ ^ 2) * ‖g‖ ^ 2) + 1

theorem dnlsRadiusBound_nonneg (δ : ℝ) (g φ₀ : LatticeL2) :
    0 ≤ dnlsRadiusBound δ g φ₀ := by
  dsimp [dnlsRadiusBound]
  positivity

/-- Solution semigroup `{S_γ(t)}_{t ≥ 0}` associated with the dfDNLS system
(`main.tex` eq. (19)). -/
noncomputable def dfDNLSSemigroup (γ δ : ℝ) (g : LatticeL2) (t : ℝ) (φ₀ : LatticeL2) :
    LatticeL2 :=
  if 0 ≤ t then
    cutoffFlow 0 γ δ g (dnlsRadiusBound_nonneg δ g φ₀) φ₀ t
  else
    φ₀

@[simp]
theorem dfDNLSSemigroup_zero (γ δ : ℝ) (g φ₀ : LatticeL2) :
    dfDNLSSemigroup γ δ g 0 φ₀ = φ₀ := by
  simp [dfDNLSSemigroup, cutoffFlow_zero]

private lemma dfDNLSSemigroup_of_nonneg (γ δ : ℝ) (g : LatticeL2) {t : ℝ} (ht : 0 ≤ t)
    (φ₀ : LatticeL2) :
    dfDNLSSemigroup γ δ g t φ₀ =
      cutoffFlow 0 γ δ g (dnlsRadiusBound_nonneg δ g φ₀) φ₀ t := by
  dsimp [dfDNLSSemigroup]
  split_ifs
  rfl

/-- **Proposition 2.1 (`\label{Proposition:unique}`, dfDNLS case)**: For every `φ₀ ∈ ℓ²`, `γ : ℝ`,
`δ > 0`, and `g ∈ ℓ²`, the dfDNLS initial value problem has a unique global solution on `[0, ∞)`. -/
theorem existsUnique_global_dnlsSolution (γ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (g φ₀ : LatticeL2) :
    ∃ φ : ℝ → LatticeL2,
      φ 0 = φ₀ ∧
      (∀ t ≥ 0, HasDerivAt φ (dnlsField γ δ g (φ t)) t) ∧
      ∀ φ₂ : ℝ → LatticeL2, φ₂ 0 = φ₀ →
        (∀ t ≥ 0, HasDerivWithinAt φ₂ (dnlsField γ δ g (φ₂ t)) (Set.Ici 0) t) →
        ∀ t ≥ 0, φ₂ t = φ t := by
  let R := dnlsRadiusBound δ g φ₀
  have hR : 0 ≤ R := dnlsRadiusBound_nonneg δ g φ₀
  let φ := cutoffFlow 0 γ δ g hR φ₀
  have hφ_bdd : ∀ t ≥ 0, ‖φ t‖ ≤ R := by
    intro t ht
    have hsq := norm_sq_cutoffFlow_dnls_le (γ := γ) hδ hR g φ₀ ht
    calc
      ‖φ t‖ = Real.sqrt (‖φ t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖φ₀‖ ^ 2 + (4 / δ ^ 2) * ‖g‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ ≤ R := by dsimp [R, dnlsRadiusBound]; linarith
  refine ⟨φ, cutoffFlow_zero 0 γ δ g hR φ₀, ?_, ?_⟩
  · intro t ht
    have hd := hasDerivAt_cutoffFlow 0 γ δ g hR φ₀ t
    rwa [cutoffField_eq_of_norm_le (hφ_bdd t ht)] at hd
  · intro φ₂ hφ₂0 hφ₂d t ht
    have hcont₂ : ContinuousOn φ₂ (Set.Icc 0 t) := fun s hs ↦
      (hφ₂d s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
    obtain ⟨R₂, hR₂_ball⟩ :=
      (isCompact_Icc.image_of_continuousOn hcont₂).isBounded.subset_closedBall (0 : LatticeL2)
    let R_max := max (max R₂ 0) R
    have hR_max : 0 ≤ R_max := le_trans (le_max_right R₂ 0) (le_max_left _ _)
    have hφ₂_bdd : ∀ s ∈ Set.Icc 0 t, ‖φ₂ s‖ ≤ R_max := by
      intro s hs
      have hmem := hR₂_ball ⟨s, hs, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans ((le_max_left R₂ 0).trans (le_max_left _ _))
    obtain ⟨L, hL⟩ := lipschitzOnWith_combinedField_closedBall 0 γ δ g hR_max
    exact ODE_solution_unique_of_mem_Icc_right
      (v := fun _ ↦ dnlsField γ δ g) (s := fun _ ↦ Metric.closedBall 0 R_max) (K := L)
      (fun _ _ ↦ hL) hcont₂
      (fun s hs ↦ (hφ₂d s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1))
      (fun s hs ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          hφ₂_bdd s (Set.Ico_subset_Icc_self hs))
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_cutoffFlow 0 γ δ g hR φ₀ s).continuousAt).continuousOn
      (fun s hs ↦ by
        have hd := hasDerivAt_cutoffFlow 0 γ δ g hR φ₀ s
        rw [cutoffField_eq_of_norm_le (hφ_bdd s hs.1)] at hd
        exact hd.hasDerivWithinAt.mono (Set.Ici_subset_Ici.mpr hs.1))
      (fun s hs ↦ by
        have hle : ‖φ s‖ ≤ R_max := (hφ_bdd s hs.1).trans (le_max_right _ _)
        simpa [Metric.mem_closedBall, dist_zero_right] using hle)
      (hφ₂0.trans (cutoffFlow_zero 0 γ δ g hR φ₀).symm)
      ⟨ht, le_rfl⟩

theorem hasDerivWithinAt_dfDNLSSemigroup {γ : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (g φ₀ : LatticeL2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ dfDNLSSemigroup γ δ g s φ₀)
      (dnlsField γ δ g (dfDNLSSemigroup γ δ g t φ₀)) (Set.Ici 0) t := by
  let R := dnlsRadiusBound δ g φ₀
  have hR : 0 ≤ R := dnlsRadiusBound_nonneg δ g φ₀
  have hsq := norm_sq_cutoffFlow_dnls_le (γ := γ) hδ hR g φ₀ ht
  have hbdd : ‖cutoffFlow 0 γ δ g hR φ₀ t‖ ≤ R := by
    calc
      ‖cutoffFlow 0 γ δ g hR φ₀ t‖
        = Real.sqrt (‖cutoffFlow 0 γ δ g hR φ₀ t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖φ₀‖ ^ 2 + (4 / δ ^ 2) * ‖g‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ ≤ R := by dsimp [R, dnlsRadiusBound]; linarith
  have hd := hasDerivAt_cutoffFlow 0 γ δ g hR φ₀ t
  rw [cutoffField_eq_of_norm_le hbdd] at hd
  have heq_on : Set.EqOn (fun s ↦ dfDNLSSemigroup γ δ g s φ₀)
      (cutoffFlow 0 γ δ g hR φ₀) (Set.Ici 0) := fun s hs ↦
    dfDNLSSemigroup_of_nonneg γ δ g hs φ₀
  have hd_within := hd.hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq_on) (heq_on ht)
  rwa [← heq_on ht] at hd_within

theorem hasDerivAt_dfDNLSSemigroup_of_pos {γ : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (g φ₀ : LatticeL2) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ dfDNLSSemigroup γ δ g s φ₀)
      (dnlsField γ δ g (dfDNLSSemigroup γ δ g t φ₀)) t :=
  (hasDerivWithinAt_dfDNLSSemigroup hδ g φ₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem eq_dfDNLSSemigroup_of_hasDerivWithinAt {γ : ℝ} {δ : ℝ} (hδ : 0 < δ)
    {g : LatticeL2} {φ : ℝ → LatticeL2}
    (hφd : ∀ t ≥ 0, HasDerivWithinAt φ (dnlsField γ δ g (φ t)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    φ t = dfDNLSSemigroup γ δ g t (φ 0) := by
  obtain ⟨ψ, _, _, hψu⟩ := existsUnique_global_dnlsSolution γ hδ g (φ 0)
  have h1 : φ t = ψ t := hψu φ rfl hφd t ht
  have h2 : dfDNLSSemigroup γ δ g t (φ 0) = ψ t :=
    hψu (fun s ↦ dfDNLSSemigroup γ δ g s (φ 0)) (dfDNLSSemigroup_zero γ δ g (φ 0))
      (fun s hs ↦ hasDerivWithinAt_dfDNLSSemigroup hδ g (φ 0) hs) t ht
  exact h1.trans h2.symm

/-- `{S_γ(t)}_{t ≥ 0}` is a continuous dynamical semigroup on `LatticeL2` (`main.tex` §2). -/
theorem isContinuousSemigroup_dfDNLSSemigroup (γ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (g : LatticeL2) :
    Dynamics.Semigroup.IsContinuousSemigroup (dfDNLSSemigroup γ δ g) := by
  rw [Dynamics.Semigroup.isContinuousSemigroup_iff]
  refine ⟨fun x ↦ dfDNLSSemigroup_zero γ δ g x, fun t s ht hs x ↦ ?_, fun t ht ↦ ?_⟩
  · have hshift :
        ∀ u ≥ 0, HasDerivWithinAt (fun r ↦ dfDNLSSemigroup γ δ g (r + s) x)
          (dnlsField γ δ g (dfDNLSSemigroup γ δ g (u + s) x)) (Set.Ici 0) u := by
      intro u hu
      have hd := hasDerivWithinAt_dfDNLSSemigroup (γ := γ) hδ g x (add_nonneg hu hs)
      have hmap : Set.MapsTo (fun r ↦ r + s) (Set.Ici 0) (Set.Ici 0) := fun r hr ↦
        add_nonneg hr hs
      simpa only [Function.comp_def, id_eq, one_smul] using
        hd.scomp u ((hasDerivWithinAt_id u (Set.Ici 0)).add_const s) hmap
    have heq := eq_dfDNLSSemigroup_of_hasDerivWithinAt hδ hshift ht
    simpa only [zero_add] using heq
  · rw [continuous_iff_continuousAt]
    intro x₀
    let R_ball := ‖x₀‖ + 1
    let R_unif := Real.sqrt (R_ball ^ 2 + (4 / δ ^ 2) * ‖g‖ ^ 2) + 1
    have hR_unif : 0 ≤ R_unif := by dsimp [R_unif]; positivity
    have hlocally : ∀ x ∈ Metric.ball x₀ 1,
        dfDNLSSemigroup γ δ g t x = cutoffFlow 0 γ δ g hR_unif x t := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hx_norm : ‖x‖ ≤ R_ball := by
        calc
          ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_le_insert' x x₀
          _ ≤ ‖x₀‖ + 1 := by linarith
      have hcut_bdd : ∀ u ≥ 0, ‖cutoffFlow 0 γ δ g hR_unif x u‖ ≤ R_unif := by
        intro u hu
        have hsq := norm_sq_cutoffFlow_dnls_le (γ := γ) hδ hR_unif g x hu
        have hsq_le : ‖x‖ ^ 2 ≤ R_ball ^ 2 := by nlinarith [norm_nonneg x]
        calc
          ‖cutoffFlow 0 γ δ g hR_unif x u‖ =
              Real.sqrt (‖cutoffFlow 0 γ δ g hR_unif x u‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (‖x‖ ^ 2 + (4 / δ ^ 2) * ‖g‖ ^ 2) := Real.sqrt_le_sqrt hsq
          _ ≤ R_unif := by
              dsimp [R_unif]
              have : Real.sqrt (‖x‖ ^ 2 + (4 / δ ^ 2) * ‖g‖ ^ 2) ≤
                  Real.sqrt (R_ball ^ 2 + (4 / δ ^ 2) * ‖g‖ ^ 2) := by gcongr
              linarith
      have hcut_ode : ∀ u ≥ 0, HasDerivWithinAt (cutoffFlow 0 γ δ g hR_unif x)
          (dnlsField γ δ g (cutoffFlow 0 γ δ g hR_unif x u)) (Set.Ici 0) u := by
        intro u hu
        have hd := hasDerivAt_cutoffFlow 0 γ δ g hR_unif x u
        rw [cutoffField_eq_of_norm_le (hcut_bdd u hu)] at hd
        exact hd.hasDerivWithinAt
      have heq0 : cutoffFlow 0 γ δ g hR_unif x 0 = x := cutoffFlow_zero 0 γ δ g hR_unif x
      have h1 := eq_dfDNLSSemigroup_of_hasDerivWithinAt hδ hcut_ode ht
      rw [heq0] at h1
      exact h1.symm
    have hcont_cut : Continuous (fun x ↦ cutoffFlow 0 γ δ g hR_unif x t) :=
      continuous_cutoffFlow_eval 0 γ δ g hR_unif t
    exact hcont_cut.continuousAt.congr
      (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one)
        fun x hx ↦ (hlocally x hx).symm)

/-- Finite-box coordinate truncation of `x : LatticeL2` to `[-K, K] ∩ ℤ`. -/
@[expose] noncomputable def boxTrunc (K : ℕ) (x : LatticeL2) : LatticeL2 :=
  ofSummable (fun n : ℤ ↦ if n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then x n else 0)
    (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun n ↦ by
        split_ifs
        · exact le_rfl
        · simp)
      (summable_norm_sq x))

@[simp]
theorem boxTrunc_apply (K : ℕ) (x : LatticeL2) (n : ℤ) :
    boxTrunc K x n = if n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then x n else 0 :=
  rfl

/-- Squared norm of `x - boxTrunc K x` equals the `ℓ²` tail outside `[-K, K]`. -/
theorem norm_sub_boxTrunc_sq (K : ℕ) (x : LatticeL2) :
    ‖x - boxTrunc K x‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖x n‖ ^ 2 := by
  let F := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hsum_box :
      (∑' n : ℤ, ‖boxTrunc K x n‖ ^ 2) = ∑ n ∈ F, ‖x n‖ ^ 2 := by
    rw [tsum_eq_sum (s := F)]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp [F, hn]
    · intro n hn
      have hn' : n ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) := hn
      simp [hn']
  have hsum_diff :
      (∑' n : ℤ, ‖(x - boxTrunc K x) n‖ ^ 2) + ∑' n : ℤ, ‖boxTrunc K x n‖ ^ 2 =
        ∑' n : ℤ, ‖x n‖ ^ 2 := by
    rw [← Summable.tsum_add (summable_norm_sq (x - boxTrunc K x)) (summable_norm_sq (boxTrunc K x))]
    refine tsum_congr fun n ↦ ?_
    have hsub : (x - boxTrunc K x) n = x n - boxTrunc K x n := rfl
    rw [hsub, boxTrunc_apply]
    by_cases hn : n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) <;> simp [hn]
  rw [hsum_box, ← norm_sq_eq_tsum (x - boxTrunc K x), ← norm_sq_eq_tsum x] at hsum_diff
  linarith

/-- Norm bound `‖boxTrunc K x‖ ≤ ‖x‖`. -/
theorem norm_boxTrunc_le (K : ℕ) (x : LatticeL2) : ‖boxTrunc K x‖ ≤ ‖x‖ := by
  have hsq : ‖boxTrunc K x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    exact (summable_norm_sq (boxTrunc K x)).tsum_le_tsum
      (fun n ↦ by
        simp only [boxTrunc_apply]
        split_ifs
        · exact le_rfl
        · simp)
      (summable_norm_sq x)
  nlinarith [norm_nonneg (boxTrunc K x), norm_nonneg x]

/-- A bounded sequence in `LatticeL2` with uniformly vanishing `ℓ²` tails has compact closure. -/
theorem isCompact_closure_of_uniform_tail {y : ℕ → LatticeL2} {R : ℝ}
    (hbdd : ∀ k : ℕ, ‖y k‖ ≤ R)
    (htail : ∀ ε > 0, ∃ K : ℕ, ∃ N₀ : ℕ, ∀ k ≥ N₀,
      ‖y k‖ ^ 2 - ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖y k n‖ ^ 2 ≤ ε) :
    IsCompact (closure (Set.range y)) := by
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, isClosed_closure.isComplete⟩
  refine TotallyBounded.closure ?_
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨K, N₀, hK⟩ := htail ((ε / 3) ^ 2) (sq_pos_of_pos hε3)
  let F := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let proj : LatticeL2 → (F → ℂ) := fun x i ↦ x i.1
  have hproj_bdd : Bornology.IsBounded (proj '' Set.range y) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max R 0, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [pi_norm_le_iff_of_nonneg (le_max_right R 0)]
    intro i
    exact (norm_apply_le (y k) i.1).trans ((hbdd k).trans (le_max_left R 0))
  let C : ℝ := Real.sqrt (max (F.card : ℝ) 1)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have hproj_tb : TotallyBounded (proj '' Set.range y) := fun d hd ↦
    let ⟨t, ht, hcov⟩ := hproj_bdd.isCompact_closure.totallyBounded d hd
    ⟨t, ht, subset_closure.trans hcov⟩
  obtain ⟨sF, hsF_fin, hsF_cov⟩ :=
    Metric.totallyBounded_iff.mp hproj_tb (ε / (3 * C)) (by positivity)
  let lift : (F → ℂ) → LatticeL2 := fun v ↦
    ofSummable (fun n : ℤ ↦ if hn : n ∈ F then v ⟨n, hn⟩ else 0)
      (summable_of_ne_finset_zero (s := F) fun n hn ↦ by simp [hn])
  have hlift_apply : ∀ (v : F → ℂ) (n : ℤ),
      lift v n = if hn : n ∈ F then v ⟨n, hn⟩ else 0 := fun _ _ ↦ rfl
  have hdist_lift : ∀ (k : ℕ) (v : F → ℂ),
      dist (boxTrunc K (y k)) (lift v) ≤ C * dist (proj (y k)) v := by
    intro k v
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖boxTrunc K (y k) - lift v‖ ^ 2 ≤ (C * ‖proj (y k) - v‖) ^ 2 := by
      rw [norm_sq_eq_tsum (boxTrunc K (y k) - lift v), tsum_eq_sum (s := F)]
      · have hsum_le :
            ∑ n ∈ F, ‖(boxTrunc K (y k) - lift v) n‖ ^ 2 ≤
              (F.card : ℝ) * ‖proj (y k) - v‖ ^ 2 := by
          calc
            ∑ n ∈ F, ‖(boxTrunc K (y k) - lift v) n‖ ^ 2
              = ∑ i ∈ F.attach, ‖proj (y k) i - v i‖ ^ 2 := by
                rw [← Finset.sum_attach F (fun n ↦ ‖(boxTrunc K (y k) - lift v) n‖ ^ 2)]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hi : i.1 ∈ F := i.2
                have hdiff : (boxTrunc K (y k) - lift v) i.1 =
                    boxTrunc K (y k) i.1 - lift v i.1 := rfl
                rw [hdiff, boxTrunc_apply, hlift_apply]
                simp [F, proj, hi]
            _ ≤ ∑ _i ∈ F.attach, ‖proj (y k) - v‖ ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hle : ‖proj (y k) i - v i‖ ≤ ‖proj (y k) - v‖ :=
                  norm_le_pi_norm (proj (y k) - v) i
                nlinarith [norm_nonneg (proj (y k) i - v i), norm_nonneg (proj (y k) - v)]
            _ = (F.card : ℝ) * ‖proj (y k) - v‖ ^ 2 := by
                simp [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
        have hC_sq : C ^ 2 = max (F.card : ℝ) 1 := Real.sq_sqrt (by positivity)
        calc
          ∑ n ∈ F, ‖(boxTrunc K (y k) - lift v) n‖ ^ 2
            ≤ (F.card : ℝ) * ‖proj (y k) - v‖ ^ 2 := hsum_le
          _ ≤ max (F.card : ℝ) 1 * ‖proj (y k) - v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
          _ = (C * ‖proj (y k) - v‖) ^ 2 := by
              rw [mul_pow, hC_sq]
      · intro n hn
        have hn' : n ∉ F := hn
        have hdiff : (boxTrunc K (y k) - lift v) n = boxTrunc K (y k) n - lift v n := rfl
        rw [hdiff, boxTrunc_apply, hlift_apply]
        simp [F, hn']
    have hnonneg : 0 ≤ C * ‖proj (y k) - v‖ := mul_nonneg hC_pos.le (norm_nonneg _)
    nlinarith [norm_nonneg (boxTrunc K (y k) - lift v)]
  let S_set : Set LatticeL2 := (lift '' sF) ∪ (y '' Set.Iio N₀)
  refine ⟨S_set, (hsF_fin.image lift).union ((Set.finite_Iio N₀).image y), ?_⟩
  rintro _ ⟨k, rfl⟩
  simp only [S_set, Set.mem_union, Set.mem_image, Set.mem_Iio, Set.mem_iUnion, exists_prop]
  by_cases hk : k < N₀
  · refine ⟨y k, Or.inr ⟨k, hk, rfl⟩, ?_⟩
    simp [hε]
  · push Not at hk
    have hmem : proj (y k) ∈ ⋃ v ∈ sF, Metric.ball v (ε / (3 * C)) :=
      hsF_cov ⟨y k, ⟨k, rfl⟩, rfl⟩
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hmem
    obtain ⟨v, hv_sF, hv_dist⟩ := hmem
    refine ⟨lift v, Or.inl ⟨v, hv_sF, rfl⟩, ?_⟩
    have htail_k : dist (y k) (boxTrunc K (y k)) ≤ ε / 3 := by
      rw [dist_eq_norm]
      have hsq : ‖y k - boxTrunc K (y k)‖ ^ 2 ≤ (ε / 3) ^ 2 :=
        (norm_sub_boxTrunc_sq K (y k)).trans_le (hK k hk)
      nlinarith [norm_nonneg (y k - boxTrunc K (y k))]
    have hbox_k : dist (boxTrunc K (y k)) (lift v) < ε / 3 := by
      calc
        dist (boxTrunc K (y k)) (lift v)
          ≤ C * dist (proj (y k)) v := hdist_lift k v
        _ < C * (ε / (3 * C)) := mul_lt_mul_of_pos_left hv_dist hC_pos
        _ = ε / 3 := by field_simp [hC_pos.ne']
    calc
      dist (y k) (lift v)
        ≤ dist (y k) (boxTrunc K (y k)) + dist (boxTrunc K (y k)) (lift v) :=
          dist_triangle _ _ _
      _ < ε / 3 + ε / 3 := by linarith
      _ < ε := by linarith

end

end Papers.arxiv_2103_03533
