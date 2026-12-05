module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2112_00073.OmegaBarriers

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Papers.arxiv_2112_00073.CylinderConnectors

/-!
# Existence and Monotonicity of Saddles Connectors for the `Ω`-Cylinder System

This module formalizes Section 3.5 (Propositions 3.22–3.24 and Theorem 3.25) of Kiessling, Ling,
and Tahvildar-Zadeh (2022), `arXiv:2112.00073`:

1. **Compact containment of unstable saddle orbits (Proposition 3.23, repaired)**: single-energy
   barrier bounds (`omega_orbit_in_compact_of_winding_le_neg`,
   `omega_orbit_in_compact_of_winding_le_pos`) bounding `Ω_E(τ)` in `[π/2 - 2π(N + 1), π/2]`
   (`λ < 0`) and `[-π/2 - 2π N, -π/2]` (`λ > 0`) for each `E ∈ (0, 1)` with `w_E ≤ N` (repairing
   the globally unsatisfiable `∀ E ∈ (0, 1), w_E ≤ N` hypothesis and the off-by-`2π` lower bound
   `π/2 - 2π N` for `λ < 0`; non-vacuity is witnessed by `omegaConnectorEnergy_orbit_in_compact_*`).
2. **Limit orbit at `E = 1`**: Proposition 3.24 (`omega_limit_orbit_at_one`), showing that
   `Ω_1(τ) := ⨅ E : Set.Ioo 0 1, Ω_E(τ)` is the `E → 1⁻` limit of `Ω_E(τ)` and solves
   `dΩ_1/dτ = g_1(ξ(τ), Ω_1(τ))`.
3. **Unbounded growth of winding numbers as `E → 1⁻`**: Proposition 3.22
   (`omega_winding_ge_succ_neg`, `omega_winding_ge_succ_pos`), ruling out bounded solutions at
   `E = 1` via Proposition 3.18 and logarithmic divergence.
4. **Existence, uniqueness, monotonicity, and canonical selector of `Ω`-system connectors**:
   Theorem 3.25 (`exists_unique_omega_connector_neg`, `exists_unique_omega_connector_pos`) and
   the canonical connector energy `omegaConnectorEnergy` (`E_N(λ)`).

## Main declarations

* `omega_orbit_in_compact_of_winding_le_neg`, `omega_orbit_in_compact_of_winding_le_pos`.
* `omega_limit_orbit_at_one`.
* `omega_winding_ge_succ_neg`, `omega_winding_ge_succ_pos`.
* `exists_unique_omega_connector_neg`, `exists_unique_omega_connector_pos`.
* `omegaConnectorEnergy`, `omegaConnectorEnergy_mem_Ioo_neg`,
  `omegaConnectorEnergy_isSaddlesConnector_neg`, `omegaConnectorEnergy_unique_neg`,
  `omegaConnectorEnergy_le_succ_neg`, `omegaConnectorEnergy_orbit_in_compact_neg`,
  `omegaConnectorEnergy_mem_Ioo_pos`, `omegaConnectorEnergy_isSaddlesConnector_pos`,
  `omegaConnectorEnergy_unique_pos`, `omegaConnectorEnergy_le_succ_pos`,
  `omegaConnectorEnergy_orbit_in_compact_pos`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 3.5:
  Propositions `\label{Omega wind geq n + 1 prop}` (Prop. 3.22), `\label{in compact prop}`
  (Prop. 3.23, repaired), `\label{limit orbit prop}` (Prop. 3.24), and Theorem
  `\label{exist omega system saddle connectors thm}` (Thm. 3.25).
-/

@[expose] public section

open Filter Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

private lemma omegaFieldRHS_eq (a γ κ lam E ξ Ω : ℝ) :
    omegaFieldRHS a γ κ lam E ξ Ω =
      2 * a * Real.sin ξ * Real.cos Ω + 2 * lam * Real.cos ξ * Real.sin Ω +
        2 * γ * Real.sin ξ * Real.cos ξ + 2 * κ * Real.cos ξ ^ 2 - 2 * a * E := rfl

/-! ### 1. Proposition 3.23 (Repaired): Single-Energy Horizontal Barrier Containment -/

/-- If `λ ≤ -1/2 - |κ| + a`, `E ∈ (0, 1)`, and `w_E ≤ N` (`N : ℤ`), then the unstable saddle
orbit `Ω_E(τ)` lies in `[π/2 - 2π(N + 1), π/2]` for all `τ ∈ ℝ`. -/
theorem omega_orbit_in_compact_of_winding_le_neg {a γ κ lam E : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : lam ≤ -(1 / 2) - |κ| + a) (hE : E ∈ Set.Ioo (0 : ℝ) 1)
    {N : ℤ}
    (hw_le : windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E ≤ N)
    (τ : ℝ) :
    unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E τ ∈
      Set.Icc (Real.pi / 2 - 2 * Real.pi * ((N : ℝ) + 1)) (Real.pi / 2) := by
  have ha_lt : a < 1 / 2 := ha_max.trans aMax_lt_half
  have hlam_ne : lam ≠ 0 := by linarith [hκ.abs_ge_half]
  have hreg := omegaFlow_isCylinderReg a γ κ lam
  have hxFlow := xiOfTau_isBaseFlow a γ κ lam
  have heq := omegaFlow_hasCylinderEquilibria ha γ κ lam
  have hhet := omegaFlow_isHeteroclinic ha ha_lt hγ hκ hlam_ne
  set y := unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E
  have hy_d : ∀ t : ℝ, HasDerivAt y (omegaFieldRHS a γ κ lam E (xiOfTau t) (y t)) t :=
    unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hE
  have hy_cont : Continuous y :=
    continuous_iff_continuousAt.mpr fun t ↦ (hy_d t).continuousAt
  have hy_bot := unstableSaddleOrbit_tendsto hreg hxFlow heq hE
  have hbar_top : ∀ t : ℝ, omegaFieldRHS a γ κ lam E (xiOfTau t) (Real.pi / 2) < 0 := fun t ↦
    omega_horiz_barrier_neg ha ha_max hγ_min hγ hκ hE.1 hlam
      (Ioo_subset_Icc_self (xiOfTau_mem_Ioo t))
  set c_lo : ℝ := Real.pi / 2 - 2 * Real.pi * ((N : ℝ) + 1)
  have hbar_bot : ∀ t : ℝ, omegaFieldRHS a γ κ lam E (xiOfTau t) c_lo < 0 := by
    intro t
    have hper : omegaFieldRHS a γ κ lam E (xiOfTau t) c_lo =
        omegaFieldRHS a γ κ lam E (xiOfTau t) (Real.pi / 2) := by
      have hp : omegaFieldRHS a γ κ lam E (xiOfTau t)
          (Real.pi / 2 + ((-(N + 1) : ℤ) : ℝ) * (2 * Real.pi)) =
          omegaFieldRHS a γ κ lam E (xiOfTau t) (Real.pi / 2) :=
        (hreg.g_periodic E hE (xiOfTau t)).int_mul (-(N + 1)) (Real.pi / 2)
      have heq_c : Real.pi / 2 + ((-(N + 1) : ℤ) : ℝ) * (2 * Real.pi) = c_lo := by
        dsimp [c_lo]; push_cast; ring
      rwa [heq_c] at hp
    rw [hper]
    exact hbar_top t
  have hy_upper : y τ ≤ Real.pi / 2 := by
    have hsM_lt : sMinusOm E < Real.pi / 2 := by
      obtain ⟨h1, h2⟩ := arccos_mem_Ioo_of_mem_Ioo hE.1 hE.2
      rw [sMinusOm_def]; linarith
    obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp (hy_bot.eventually (Iio_mem_nhds hsM_lt))
    set T := min T₀ τ
    exact (barrier_gt_const_of_neg (min_le_right T₀ τ) hy_cont.continuousOn (fun t _ ↦ hy_d t)
      (fun t _ hcross ↦ by rw [hcross]; exact hbar_top t)
      (hT₀ T (min_le_left T₀ τ))).le
  have hy_lower : c_lo ≤ y τ := by
    by_contra hnot
    have hlt₀ : y τ < c_lo := not_le.mp hnot
    have hlt_all : ∀ t ≥ τ, y t < c_lo := fun t ht ↦
      barrier_gt_const_of_neg ht hy_cont.continuousOn (fun s _ ↦ hy_d s)
        (fun s _ hcross ↦ by rw [hcross]; exact hbar_bot s) hlt₀
    obtain ⟨hlim_top, _⟩ := unstableSaddleOrbit_tendsto_top hreg hxFlow heq hhet hE
    have hlim_le : Filter.limUnder atTop y ≤ c_lo :=
      le_of_tendsto hlim_top (eventually_atTop.mpr ⟨τ, fun t ht ↦ (hlt_all t ht).le⟩)
    have hsucc : N + 1 ≤
        windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E := by
      refine (lt_windingNumber_iff hreg hxFlow heq hhet hE N).mpr ?_
      have harc : Real.arccos E < Real.pi / 2 := (arccos_mem_Ioo_of_mem_Ioo hE.1 hE.2).2
      rw [sPlusOm_def]
      dsimp only [y, c_lo] at hlim_le
      linarith [Real.pi_pos]
    omega
  exact ⟨hy_lower, hy_upper⟩

/-- If `λ ≥ 1/2 + |κ| - a`, `E ∈ (0, 1)`, and `w_E ≤ N` (`N : ℤ`), then the unstable saddle
orbit `Ω_E(τ)` lies in `[-π/2 - 2π N, -π/2]` for all `τ ∈ ℝ`. -/
theorem omega_orbit_in_compact_of_winding_le_pos {a γ κ lam E : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : 1 / 2 + |κ| - a ≤ lam) (hE : E ∈ Set.Ioo (0 : ℝ) 1)
    {N : ℤ}
    (hw_le : windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E ≤ N)
    (τ : ℝ) :
    unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E τ ∈
      Set.Icc (-(Real.pi / 2) - 2 * Real.pi * (N : ℝ)) (-(Real.pi / 2)) := by
  have ha_lt : a < 1 / 2 := ha_max.trans aMax_lt_half
  have hlam_ne : lam ≠ 0 := by linarith [hκ.abs_ge_half]
  have hreg := omegaFlow_isCylinderReg a γ κ lam
  have hxFlow := xiOfTau_isBaseFlow a γ κ lam
  have heq := omegaFlow_hasCylinderEquilibria ha γ κ lam
  have hhet := omegaFlow_isHeteroclinic ha ha_lt hγ hκ hlam_ne
  set y := unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E
  have hy_d : ∀ t : ℝ, HasDerivAt y (omegaFieldRHS a γ κ lam E (xiOfTau t) (y t)) t :=
    unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hE
  have hy_cont : Continuous y :=
    continuous_iff_continuousAt.mpr fun t ↦ (hy_d t).continuousAt
  have hy_bot := unstableSaddleOrbit_tendsto hreg hxFlow heq hE
  have hbar_top : ∀ t : ℝ, omegaFieldRHS a γ κ lam E (xiOfTau t) (-(Real.pi / 2)) < 0 := fun t ↦
    omega_horiz_barrier_pos ha ha_max hγ_min hγ hκ hE.1 hlam
      (Ioo_subset_Icc_self (xiOfTau_mem_Ioo t))
  set c_lo : ℝ := -(Real.pi / 2) - 2 * Real.pi * (N : ℝ)
  have hbar_bot : ∀ t : ℝ, omegaFieldRHS a γ κ lam E (xiOfTau t) c_lo < 0 := by
    intro t
    have hper : omegaFieldRHS a γ κ lam E (xiOfTau t) c_lo =
        omegaFieldRHS a γ κ lam E (xiOfTau t) (-(Real.pi / 2)) := by
      have hp : omegaFieldRHS a γ κ lam E (xiOfTau t)
          (-(Real.pi / 2) + ((-N : ℤ) : ℝ) * (2 * Real.pi)) =
          omegaFieldRHS a γ κ lam E (xiOfTau t) (-(Real.pi / 2)) :=
        (hreg.g_periodic E hE (xiOfTau t)).int_mul (-N) (-(Real.pi / 2))
      have heq_c : -(Real.pi / 2) + ((-N : ℤ) : ℝ) * (2 * Real.pi) = c_lo := by
        dsimp [c_lo]; push_cast; ring
      rwa [heq_c] at hp
    rw [hper]
    exact hbar_top t
  have hy_upper : y τ ≤ -(Real.pi / 2) := by
    have hsM_lt : sMinusOm E < -(Real.pi / 2) := by
      obtain ⟨h1, h2⟩ := arccos_mem_Ioo_of_mem_Ioo hE.1 hE.2
      rw [sMinusOm_def]; linarith
    obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp (hy_bot.eventually (Iio_mem_nhds hsM_lt))
    set T := min T₀ τ
    exact (barrier_gt_const_of_neg (min_le_right T₀ τ) hy_cont.continuousOn (fun t _ ↦ hy_d t)
      (fun t _ hcross ↦ by rw [hcross]; exact hbar_top t)
      (hT₀ T (min_le_left T₀ τ))).le
  have hy_lower : c_lo ≤ y τ := by
    by_contra hnot
    have hlt₀ : y τ < c_lo := not_le.mp hnot
    have hlt_all : ∀ t ≥ τ, y t < c_lo := fun t ht ↦
      barrier_gt_const_of_neg ht hy_cont.continuousOn (fun s _ ↦ hy_d s)
        (fun s _ hcross ↦ by rw [hcross]; exact hbar_bot s) hlt₀
    obtain ⟨hlim_top, _⟩ := unstableSaddleOrbit_tendsto_top hreg hxFlow heq hhet hE
    have hlim_le : Filter.limUnder atTop y ≤ c_lo :=
      le_of_tendsto hlim_top (eventually_atTop.mpr ⟨τ, fun t ht ↦ (hlt_all t ht).le⟩)
    have hsucc : N + 1 ≤
        windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E := by
      refine (lt_windingNumber_iff hreg hxFlow heq hhet hE N).mpr ?_
      have harc : Real.arccos E < Real.pi / 2 := (arccos_mem_Ioo_of_mem_Ioo hE.1 hE.2).2
      rw [sPlusOm_def]
      dsimp only [y, c_lo] at hlim_le
      linarith [Real.pi_pos]
    omega
  exact ⟨hy_lower, hy_upper⟩

/-! ### 2. Proposition 3.24: Limiting Orbit at `E = 1` -/

private lemma tendsto_nhdsLT_ciInf_of_antitoneOn {f : ℝ → ℝ} {L_lo : ℝ}
    (hanti : AntitoneOn f (Set.Ioo 0 1)) (hlb : ∀ E ∈ Set.Ioo (0 : ℝ) 1, L_lo ≤ f E) :
    Tendsto f (𝓝[<] 1) (𝓝 (⨅ E : Set.Ioo (0 : ℝ) 1, f E.1)) := by
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have hbdd : BddBelow (Set.range fun E : Set.Ioo (0 : ℝ) 1 ↦ f E.1) := by
    refine ⟨L_lo, ?_⟩
    rintro _ ⟨E, rfl⟩
    exact hlb E.1 E.2
  set L := ⨅ E : Set.Ioo (0 : ℝ) 1, f E.1
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨E₀, hE₀_lt⟩ := exists_lt_of_ciInf_lt (show L < L + ε by linarith)
  refine ⟨1 - E₀.1, sub_pos.mpr E₀.2.2, fun E hE_lt hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hE_lt)] at hdist
  have hE_gt : E₀.1 < E := by linarith
  have hE_mem : E ∈ Set.Ioo (0 : ℝ) 1 := ⟨E₀.2.1.trans hE_gt, hE_lt⟩
  have hL_le : L ≤ f E := ciInf_le hbdd ⟨E, hE_mem⟩
  have hf_le : f E ≤ f E₀.1 := hanti E₀.2 hE_mem hE_gt.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- If the unstable saddle orbits `Ω_E` are uniformly bounded in `[L_lo, L_hi]` on `(0, 1) × ℝ`,
then `Ω_1(τ) := lim_{E → 1⁻} Ω_E(τ)` exists for every `τ ∈ ℝ` and solves
`dΩ_1/dτ = g_1(ξ(τ), Ω_1(τ))`. -/
theorem omega_limit_orbit_at_one {a : ℝ} (ha : 0 < a) (γ κ lam : ℝ)
    {L_lo L_hi : ℝ}
    (hbdd : ∀ E ∈ Set.Ioo (0 : ℝ) 1, ∀ τ : ℝ,
      unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E τ ∈ Set.Icc L_lo L_hi) :
    ∃ Ω₁ : ℝ → ℝ,
      (∀ τ : ℝ, L_lo ≤ Ω₁ τ ∧ Ω₁ τ ≤ L_hi) ∧
      (∀ τ : ℝ, Tendsto (fun E ↦ unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E τ)
        (𝓝[<] 1) (𝓝 (Ω₁ τ))) ∧
      (∀ τ : ℝ, HasDerivAt Ω₁ (omegaFieldRHS a γ κ lam 1 (xiOfTau τ) (Ω₁ τ)) τ) := by
  have hreg := omegaFlow_isCylinderReg a γ κ lam
  have hxFlow := xiOfTau_isBaseFlow a γ κ lam
  have heq := omegaFlow_hasCylinderEquilibria ha γ κ lam
  have hmono := omegaFlow_isMonotoneInParam ha.le γ κ lam
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  let Ω₁ : ℝ → ℝ := fun τ ↦
    ⨅ E : Set.Ioo (0 : ℝ) 1, unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E.1 τ
  have hΩ₁_bd : ∀ τ : ℝ, L_lo ≤ Ω₁ τ ∧ Ω₁ τ ≤ L_hi := by
    intro τ
    have hbdd_below : BddBelow (Set.range fun E : Set.Ioo (0 : ℝ) 1 ↦
        unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E.1 τ) := by
      refine ⟨L_lo, ?_⟩
      rintro _ ⟨E, rfl⟩
      exact (hbdd E.1 E.2 τ).1
    refine ⟨le_ciInf fun E ↦ (hbdd E.1 E.2 τ).1, ?_⟩
    exact (ciInf_le hbdd_below ⟨1 / 2, by norm_num, by norm_num⟩).trans
      (hbdd (1 / 2) ⟨by norm_num, by norm_num⟩ τ).2
  have hΩ₁_lim : ∀ τ : ℝ,
      Tendsto (fun E ↦ unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E τ)
        (𝓝[<] 1) (𝓝 (Ω₁ τ)) := fun τ ↦
    tendsto_nhdsLT_ciInf_of_antitoneOn
      (antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono τ)
      (fun E hE ↦ (hbdd E hE τ).1)
  let En : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hEn_mem : ∀ n : ℕ, En n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    dsimp [En]
    have hpos : 0 < (n : ℝ) + 2 := by positivity
    have hgt1 : 1 < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨?_, ?_⟩
    · rw [sub_pos, div_lt_one hpos]; linarith
    · linarith [div_pos zero_lt_one hpos]
  have hEn_nhdsLT : Tendsto En atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (hEn_mem n).2⟩
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [En] using tendsto_const_nhds.sub h1
  have hg_cont : ContinuousOn
      (fun p : ℝ × ℝ × ℝ ↦ omegaFieldRHS a γ κ lam p.1 p.2.1 p.2.2)
      ((Set.Icc (0 : ℝ) 1) ×ˢ Set.univ) := by
    have hc : Continuous (fun p : ℝ × ℝ × ℝ ↦ omegaFieldRHS a γ κ lam p.1 p.2.1 p.2.2) := by
      simp only [omegaFieldRHS_eq]; fun_prop
    exact hc.continuousOn
  have hx_cont : Continuous xiOfTau :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_xiOfTau t).continuousAt
  refine ⟨Ω₁, hΩ₁_bd, hΩ₁_lim, ?_⟩
  refine orbit_of_tendsto_ode hg_cont hx_cont
    (fun n ↦ Ioo_subset_Icc_self (hEn_mem n)) ⟨zero_le_one, le_rfl⟩
    (hEn_nhdsLT.mono_left le_rfl |>.mono_right nhdsWithin_le_nhds)
    (fun n τ ↦ unstableSaddleOrbit_hasDerivAt hreg hxFlow heq (hEn_mem n) τ)
    (fun τ ↦ (hΩ₁_lim τ).comp hEn_nhdsLT)
    (fun a' b' _ ↦ ⟨max |L_lo| |L_hi|, fun n τ _ ↦ ?_⟩)
  obtain ⟨hlo, hhi⟩ := hbdd (En n) (hEn_mem n) τ
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le L_lo, le_max_left |L_lo| |L_hi|],
    by linarith [le_abs_self L_hi, le_max_right |L_lo| |L_hi|]⟩

/-! ### 3. Proposition 3.22: Divergence of Winding Numbers as `E → 1⁻` -/

private lemma no_bounded_omega_orbit_at_one {a γ κ lam L_lo : ℝ}
    (ha : 0 < a) (hγ : γ < 0) {Ω₁ : ℝ → ℝ}
    (hlb : ∀ τ : ℝ, L_lo ≤ Ω₁ τ)
    (hderiv : ∀ τ : ℝ, HasDerivAt Ω₁ (omegaFieldRHS a γ κ lam 1 (xiOfTau τ) (Ω₁ τ)) τ) :
    False := by
  have hΩ₁_cont : Continuous Ω₁ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  have hx_cont : Continuous xiOfTau :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_xiOfTau t).continuousAt
  have hg_cont : Continuous (fun p : ℝ × ℝ ↦ omegaFieldRHS a γ κ lam 1 p.1 p.2) := by
    simp only [omegaFieldRHS_eq]; fun_prop
  obtain ⟨ε, hε, hneg_nhd⟩ := omega_nhd_pi_half_neg_at_one (κ := κ) (lam := lam) ha hγ
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (tendsto_xiOfTau_atTop.eventually
      (Ioi_mem_nhds (by linarith : Real.pi / 2 - ε < Real.pi / 2)))
  have hd_neg_after : ∀ τ ≥ T₀, omegaFieldRHS a γ κ lam 1 (xiOfTau τ) (Ω₁ τ) < 0 := fun τ hτ ↦
    hneg_nhd (xiOfTau τ) ⟨hT₀ τ hτ, (xiOfTau_mem_Ioo τ).2⟩ (Ω₁ τ)
  have hΩ₁_anti : AntitoneOn Ω₁ (Set.Ici T₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T₀) hΩ₁_cont.continuousOn
      (fun t _ ↦ (hderiv t).hasDerivWithinAt)
      (fun t ht ↦ (hd_neg_after t (interior_subset ht)).le)
  let Ωext : ℝ → ℝ := fun t ↦ Ω₁ (max t T₀)
  have hΩext_anti : Antitone Ωext := fun t₁ t₂ hle ↦
    hΩ₁_anti (le_max_right t₁ T₀) (le_max_right t₂ T₀) (max_le_max hle le_rfl)
  have hΩext_bdd : BddBelow (Set.range Ωext) := by
    refine ⟨L_lo, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hlb (max t T₀)
  set L : ℝ := ⨅ t : ℝ, Ωext t
  have hΩ₁_top : Tendsto Ω₁ atTop (𝓝 L) := by
    refine (tendsto_atTop_ciInf hΩext_anti hΩext_bdd).congr' ?_
    filter_upwards [eventually_ge_atTop T₀] with t ht
    dsimp [Ωext]
    rw [max_eq_left ht]
  have hlim_rhs : Tendsto (fun τ ↦ omegaFieldRHS a γ κ lam 1 (xiOfTau τ) (Ω₁ τ)) atTop
      (𝓝 (omegaFieldRHS a γ κ lam 1 (Real.pi / 2) L)) := by
    simpa [Function.comp_def] using
      (hg_cont.continuousAt (x := (Real.pi / 2, L))).tendsto.comp
        (tendsto_xiOfTau_atTop.prodMk_nhds hΩ₁_top)
  have hrhs_zero : omegaFieldRHS a γ κ lam 1 (Real.pi / 2) L = 0 := by
    have hrhs_le : omegaFieldRHS a γ κ lam 1 (Real.pi / 2) L ≤ 0 :=
      le_of_tendsto hlim_rhs (eventually_atTop.mpr ⟨T₀, fun τ hτ ↦ (hd_neg_after τ hτ).le⟩)
    by_contra hne0
    have hneg_c : omegaFieldRHS a γ κ lam 1 (Real.pi / 2) L < 0 := lt_of_le_of_ne hrhs_le hne0
    set c := omegaFieldRHS a γ κ lam 1 (Real.pi / 2) L
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hlim_rhs.eventually (Iio_mem_nhds (by linarith :
      c < c / 2)))
    set T := max T₀ T₁
    set τ : ℝ := T + 2 * (Ω₁ T - L_lo + 1) / (-c) + 1
    have hT_lt : T < τ := by
      dsimp [τ]
      have h1 : 0 ≤ Ω₁ T - L_lo := sub_nonneg.mpr (hlb T)
      have h2 : 0 < -c := neg_pos.mpr hneg_c
      have h3 : 0 ≤ 2 * (Ω₁ T - L_lo + 1) / (-c) := by positivity
      linarith
    obtain ⟨s, hs_mem, hs⟩ := exists_hasDerivAt_eq_slope Ω₁
      (fun t ↦ omegaFieldRHS a γ κ lam 1 (xiOfTau t) (Ω₁ t)) hT_lt
      hΩ₁_cont.continuousOn (fun t _ ↦ hderiv t)
    have hslope_lt : omegaFieldRHS a γ κ lam 1 (xiOfTau s) (Ω₁ s) < c / 2 :=
      hT₁ s ((le_max_right T₀ T₁).trans hs_mem.1.le)
    have hdiff : Ω₁ τ - Ω₁ T = omegaFieldRHS a γ κ lam 1 (xiOfTau s) (Ω₁ s) * (τ - T) := by
      rw [hs, div_mul_cancel₀ _ (sub_ne_zero.mpr hT_lt.ne')]
    have hprod_lt : (c / 2) * (τ - T) < L_lo - Ω₁ T := by
      have hsub : τ - T = 2 * (Ω₁ T - L_lo + 1) / (-c) + 1 := by dsimp [τ]; ring
      rw [hsub]
      have hc_ne : c ≠ 0 := hneg_c.ne
      have hsimp : (c / 2) * (2 * (Ω₁ T - L_lo + 1) / (-c) + 1) =
          L_lo - Ω₁ T - 1 + c / 2 := by
        field_simp [hc_ne]
        ring
      rw [hsimp]
      linarith
    have hmul_lt : omegaFieldRHS a γ κ lam 1 (xiOfTau s) (Ω₁ s) * (τ - T) < (c / 2) * (τ - T) :=
      mul_lt_mul_of_pos_right hslope_lt (sub_pos.mpr hT_lt)
    linarith [hlb τ]
  have hcosL : Real.cos L = 1 := by
    rw [omegaFieldRHS_eq] at hrhs_zero
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two] at hrhs_zero
    have hmul0 : 2 * a * (Real.cos L - 1) = 0 := by linarith
    have hsub0 : Real.cos L - 1 = 0 := (mul_eq_zero.mp hmul0).resolve_left (by linarith)
    linarith
  have hsinL : Real.sin L = 0 := by
    have hcs : Real.sin L ^ 2 + Real.cos L ^ 2 = 1 := Real.sin_sq_add_cos_sq L
    rw [hcosL] at hcs
    exact sq_eq_zero_iff.mp (by linarith)
  let G : ℝ → ℝ := fun τ ↦
    2 * lam * Real.sin (Ω₁ τ) + 2 * γ * Real.sin (xiOfTau τ) + 2 * κ * Real.cos (xiOfTau τ)
  have hG_top : Tendsto G atTop (𝓝 (2 * γ)) := by
    have h1 : Tendsto (fun τ ↦ Real.sin (Ω₁ τ)) atTop (𝓝 0) := by
      rw [← hsinL]; exact Real.continuous_sin.continuousAt.tendsto.comp hΩ₁_top
    have h2 : Tendsto (fun τ ↦ Real.sin (xiOfTau τ)) atTop (𝓝 1) := by
      rw [← Real.sin_pi_div_two]; exact Real.continuous_sin.continuousAt.tendsto.comp
        tendsto_xiOfTau_atTop
    have h3 : Tendsto (fun τ ↦ Real.cos (xiOfTau τ)) atTop (𝓝 0) := by
      rw [← Real.cos_pi_div_two]; exact Real.continuous_cos.continuousAt.tendsto.comp
        tendsto_xiOfTau_atTop
    have hsum := ((h1.const_mul (2 * lam)).add (h2.const_mul (2 * γ))).add
      (h3.const_mul (2 * κ))
    simpa [G] using hsum
  obtain ⟨T₁_raw, hT₁⟩ := eventually_atTop.mp (hG_top.eventually (Iio_mem_nhds (by linarith :
    2 * γ < γ)))
  set T₁ : ℝ := max 1 T₁_raw
  have hT₁_ge1 : 1 ≤ T₁ := le_max_left 1 T₁_raw
  have hderiv_log_le : ∀ τ ≥ T₁,
      omegaFieldRHS a γ κ lam 1 (xiOfTau τ) (Ω₁ τ) ≤ (γ / 2) * τ⁻¹ := by
    intro τ hτ
    have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one (hT₁_ge1.trans hτ)
    have hξ_pos : 0 < xiOfTau τ := Real.arctan_pos.mpr hτ_pos
    have hξ_lt : xiOfTau τ < Real.pi / 2 := Real.arctan_lt_pi_div_two τ
    have hsin_pos : 0 < Real.sin (xiOfTau τ) :=
      Real.sin_pos_of_pos_of_lt_pi hξ_pos (by linarith [Real.pi_pos])
    have hcos_pos : 0 < Real.cos (xiOfTau τ) := Real.cos_pos_of_mem_Ioo (xiOfTau_mem_Ioo τ)
    have ha_term : 2 * a * Real.sin (xiOfTau τ) * Real.cos (Ω₁ τ) - 2 * a ≤ 0 := by
      have h1 : 2 * a * Real.sin (xiOfTau τ) * Real.cos (Ω₁ τ) ≤
          2 * a * Real.sin (xiOfTau τ) * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by positivity)
      have h2 : 2 * a * Real.sin (xiOfTau τ) ≤ 2 * a * 1 :=
        mul_le_mul_of_nonneg_left (Real.sin_le_one _) (by positivity)
      linarith
    have hG_le : G τ ≤ γ := (hT₁ τ ((le_max_right 1 T₁_raw).trans hτ)).le
    have h1 : omegaFieldRHS a γ κ lam 1 (xiOfTau τ) (Ω₁ τ) ≤ G τ * Real.cos (xiOfTau τ) := by
      rw [omegaFieldRHS_eq]; dsimp [G]; linarith
    have h2 : G τ * Real.cos (xiOfTau τ) ≤ γ * Real.cos (xiOfTau τ) :=
      mul_le_mul_of_nonneg_right hG_le hcos_pos.le
    have hcos_lb : (1 / 2) * τ⁻¹ ≤ Real.cos (xiOfTau τ) := by
      rw [xiOfTau_def, Real.cos_arctan, show (1 / 2 : ℝ) * τ⁻¹ = 1 / (2 * τ) by ring]
      have hsq_le : Real.sqrt (1 + τ ^ 2) ≤ 2 * τ := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * τ)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsq_le
    have h3 : γ * Real.cos (xiOfTau τ) ≤ (γ / 2) * τ⁻¹ := by
      have hmul := mul_le_mul_of_nonpos_left hcos_lb hγ.le
      linarith
    exact h1.trans (h2.trans h3)
  have hlog_bound : ∀ τ ≥ T₁, Ω₁ τ - Ω₁ T₁ ≤ (γ / 2) * (Real.log τ - Real.log T₁) := by
    have hT₁_pos : 0 < T₁ := lt_of_lt_of_le zero_lt_one hT₁_ge1
    let H : ℝ → ℝ := fun s ↦ Ω₁ s - (γ / 2) * Real.log s
    have hH_deriv : ∀ s ∈ Set.Ici T₁,
        HasDerivAt H (omegaFieldRHS a γ κ lam 1 (xiOfTau s) (Ω₁ s) - (γ / 2) * s⁻¹) s := by
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hT₁_pos hs
      exact (hderiv s).sub ((Real.hasDerivAt_log hs_pos.ne').const_mul (γ / 2))
    have hH_cont : ContinuousOn H (Set.Ici T₁) :=
      fun s hs ↦ (hH_deriv s hs).continuousAt.continuousWithinAt
    have hH_anti : AntitoneOn H (Set.Ici T₁) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T₁) hH_cont
        (fun s hs ↦ (hH_deriv s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs ↦ sub_nonpos.mpr (hderiv_log_le s (interior_subset hs)))
    intro τ hτ
    have hle : H τ ≤ H T₁ := hH_anti le_rfl hτ hτ
    dsimp [H] at hle
    linarith
  have hdiv_bot : Tendsto (fun τ ↦ (γ / 2) * (Real.log τ - Real.log T₁)) atTop atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (by linarith : γ / 2 < 0)
      (Real.tendsto_log_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨τ, hτ_ge, hτ_lt⟩ := ((eventually_ge_atTop T₁).and
    (hdiv_bot.eventually (eventually_lt_atBot (L_lo - Ω₁ T₁)))).exists
  have h1 := hlog_bound τ hτ_ge
  have h2 := hlb τ
  linarith

/-- When `λ ≤ -1/2 - |κ| + a`, for every `N : ℕ` there exists `E'' ∈ (0, 1)` whose unstable
saddle orbit has winding number `w_{E''} ≥ N + 1`. -/
theorem omega_winding_ge_succ_neg {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : lam ≤ -(1 / 2) - |κ| + a) (N : ℕ) :
    ∃ E'' ∈ Set.Ioo (0 : ℝ) 1,
      (N : ℤ) + 1 ≤
        windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E'' := by
  by_contra hnot
  push Not at hnot
  have hw_le : ∀ E ∈ Set.Ioo (0 : ℝ) 1,
      windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E ≤ (N : ℤ) :=
    fun E hE ↦ Int.lt_add_one_iff.mp (hnot E hE)
  obtain ⟨Ω₁, hΩ₁_bd, _, hΩ₁_deriv⟩ := omega_limit_orbit_at_one ha γ κ lam
    (fun E hE τ ↦
      omega_orbit_in_compact_of_winding_le_neg ha ha_max hγ_min hγ hκ hlam hE (hw_le E hE) τ)
  exact no_bounded_omega_orbit_at_one ha hγ (fun τ ↦ (hΩ₁_bd τ).1) hΩ₁_deriv

/-- When `λ ≥ 1/2 + |κ| - a`, for every integer `N : ℤ` there exists `E'' ∈ (0, 1)` whose
unstable saddle orbit has winding number `w_{E''} ≥ N + 1`. -/
theorem omega_winding_ge_succ_pos {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : 1 / 2 + |κ| - a ≤ lam) (N : ℤ) :
    ∃ E'' ∈ Set.Ioo (0 : ℝ) 1,
      N + 1 ≤ windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E'' := by
  by_contra hnot
  push Not at hnot
  have hw_le : ∀ E ∈ Set.Ioo (0 : ℝ) 1,
      windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E ≤ N :=
    fun E hE ↦ Int.lt_add_one_iff.mp (hnot E hE)
  obtain ⟨Ω₁, hΩ₁_bd, _, hΩ₁_deriv⟩ := omega_limit_orbit_at_one ha γ κ lam
    (fun E hE τ ↦
      omega_orbit_in_compact_of_winding_le_pos ha ha_max hγ_min hγ hκ hlam hE (hw_le E hE) τ)
  exact no_bounded_omega_orbit_at_one ha hγ (fun τ ↦ (hΩ₁_bd τ).1) hΩ₁_deriv

/-! ### 4. Theorem 3.25: Existence, Uniqueness, Monotonicity, and Selector `E_N(λ)` -/

private lemma omega_connector_energy_lt_of_succ {a : ℝ} (ha : 0 < a) (γ κ lam : ℝ) (N : ℤ)
    {E₁ E₂ : ℝ} (hE₁ : E₁ ∈ Set.Ioo (0 : ℝ) 1) (hE₂ : E₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hconn₁ : IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E₁ N)
    (hconn₂ : IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E₂ (N + 1)) :
    E₁ < E₂ := by
  have hreg := omegaFlow_isCylinderReg a γ κ lam
  have hxFlow := xiOfTau_isBaseFlow a γ κ lam
  have heq := omegaFlow_hasCylinderEquilibria ha γ κ lam
  have hmono := omegaFlow_isMonotoneInParam ha.le γ κ lam
  have htop₁ := (isSaddlesConnector_iff_tendsto_top hreg hxFlow heq hE₁ N).mp hconn₁
  have htop₂ := (isSaddlesConnector_iff_tendsto_top hreg hxFlow heq hE₂ (N + 1)).mp hconn₂
  have hle : E₁ ≤ E₂ := by
    by_contra hnot
    have hlt : E₂ < E₁ := not_le.mp hnot
    have horb_le : ∀ τ : ℝ,
        unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E₁ τ ≤
          unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E₂ τ := fun τ ↦
      antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono τ hE₂ hE₁ hlt.le
    have hlim_le :
        sPlusOm E₁ - 2 * Real.pi * N ≤ sPlusOm E₂ - 2 * Real.pi * ((N + 1 : ℤ) : ℝ) :=
      le_of_tendsto_of_tendsto htop₁ htop₂ (Eventually.of_forall horb_le)
    obtain ⟨harc₁_lo, harc₁_hi⟩ := arccos_mem_Ioo_of_mem_Ioo hE₁.1 hE₁.2
    obtain ⟨harc₂_lo, harc₂_hi⟩ := arccos_mem_Ioo_of_mem_Ioo hE₂.1 hE₂.2
    rw [sPlusOm_def, sPlusOm_def] at hlim_le
    push_cast at hlim_le
    linarith [Real.pi_pos]
  refine lt_of_le_of_ne hle ?_
  rintro rfl
  have heq_lim := tendsto_nhds_unique htop₁ htop₂
  push_cast at heq_lim
  linarith [Real.pi_pos]

/-- In the admissible negative-`λ` regime, for each `N : ℕ` there exists a unique energy
`E_N ∈ (0, 1)` whose unstable saddle orbit is a saddles connector of winding number `N`, and
`E_N ≤ E_{N + 1}`. -/
theorem exists_unique_omega_connector_neg {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsNegLamOmegaRegime a κ lam) :
    (∀ N : ℕ, ∃! E ∈ Set.Ioo (0 : ℝ) 1,
      IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E (N : ℤ)) ∧
    (∀ (N : ℕ) {E₁ E₂ : ℝ}, E₁ ∈ Set.Ioo (0 : ℝ) 1 → E₂ ∈ Set.Ioo (0 : ℝ) 1 →
      IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E₁ (N : ℤ) →
      IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E₂ ((N + 1 : ℕ) : ℤ) →
      E₁ ≤ E₂) := by
  have ha_lt : a < 1 / 2 := ha_max.trans aMax_lt_half
  have hlam_abs := hlam.le_neg_half_sub_abs_add ha.le hκ
  have hreg := omegaFlow_isCylinderReg a γ κ lam
  have hflow := omegaFlow_hasRightwardFlow a γ κ lam
  have hxFlow := xiOfTau_isBaseFlow a γ κ lam
  have heq := omegaFlow_hasCylinderEquilibria ha γ κ lam
  have hmono := omegaFlow_isMonotoneInParam ha.le γ κ lam
  have hhet := omegaFlow_isHeteroclinic ha ha_lt hγ hκ (hlam.neg ha_lt hκ).ne
  refine ⟨fun N ↦ ?_, fun N E₁ E₂ hE₁ hE₂ hc₁ hc₂ ↦ ?_⟩
  · obtain ⟨E', hE', hw'⟩ := omega_winding_small_E_neg ha ha_max hγ_min hγ hκ hlam
    have hE₀ : E' / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hE'.1], by linarith [hE'.2]⟩
    have hw₀ :
        windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) (E' / 2) = 0 :=
      hw' (E' / 2) ⟨by linarith [hE'.1], by linarith [hE'.1]⟩
    obtain ⟨E'', hE'', hw''⟩ := omega_winding_ge_succ_neg ha ha_max hγ_min hγ hκ hlam_abs N
    have hE₀_lt_E'' : E' / 2 < E'' := by
      by_contra hnot
      have hle := windingNumber_monotoneOn hreg hxFlow heq hmono hhet hE'' hE₀ (not_lt.mp hnot)
      omega
    obtain ⟨E, hE_ico, hconn, _⟩ := prop_saddles_conn hreg hflow hxFlow heq hmono hhet (N : ℤ)
      hE₀ hE'' hE₀_lt_E'' (by omega) hw''
    have hE_mem : E ∈ Set.Ioo (0 : ℝ) 1 := ⟨hE₀.1.trans_le hE_ico.1, hE_ico.2.trans hE''.2⟩
    refine ⟨E, ⟨hE_mem, hconn⟩, fun E₁ ⟨hE₁_mem, hconn₁⟩ ↦ ?_⟩
    exact unique_omega_saddle_connector ha γ κ lam (N : ℤ) hE₁_mem hE_mem hconn₁ hconn
  · push_cast at hc₂
    exact (omega_connector_energy_lt_of_succ ha γ κ lam (N : ℤ) hE₁ hE₂ hc₁ hc₂).le

/-- In the admissible positive-`λ` regime, for each integer `N ≥ 1` there exists a unique energy
`E_N ∈ (0, 1)` whose unstable saddle orbit is a saddles connector of winding number `N`, and
`E_N ≤ E_{N + 1}`. -/
theorem exists_unique_omega_connector_pos {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsPosLamOmegaRegime a κ lam) :
    (∀ N : ℤ, 1 ≤ N → ∃! E ∈ Set.Ioo (0 : ℝ) 1,
      IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E N) ∧
    (∀ (N : ℤ), 1 ≤ N → ∀ {E₁ E₂ : ℝ}, E₁ ∈ Set.Ioo (0 : ℝ) 1 → E₂ ∈ Set.Ioo (0 : ℝ) 1 →
      IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E₁ N →
      IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E₂ (N + 1) →
      E₁ ≤ E₂) := by
  have ha_lt : a < 1 / 2 := ha_max.trans aMax_lt_half
  have hlam_abs := hlam.ge_half_add_abs_sub hκ
  have hreg := omegaFlow_isCylinderReg a γ κ lam
  have hflow := omegaFlow_hasRightwardFlow a γ κ lam
  have hxFlow := xiOfTau_isBaseFlow a γ κ lam
  have heq := omegaFlow_hasCylinderEquilibria ha γ κ lam
  have hmono := omegaFlow_isMonotoneInParam ha.le γ κ lam
  have hhet := omegaFlow_isHeteroclinic ha ha_lt hγ hκ (hlam.pos ha_lt hκ).ne'
  refine ⟨fun N hN ↦ ?_, fun N _ E₁ E₂ hE₁ hE₂ hc₁ hc₂ ↦ ?_⟩
  · obtain ⟨E', hE', hw'⟩ := omega_winding_small_E_pos ha ha_max hγ_min hγ hκ hlam
    have hE₀ : E' / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hE'.1], by linarith [hE'.2]⟩
    have hw₀ :
        windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) (E' / 2) = 1 :=
      hw' (E' / 2) ⟨by linarith [hE'.1], by linarith [hE'.1]⟩
    obtain ⟨E'', hE'', hw''⟩ := omega_winding_ge_succ_pos ha ha_max hγ_min hγ hκ hlam_abs N
    have hE₀_lt_E'' : E' / 2 < E'' := by
      by_contra hnot
      have hle := windingNumber_monotoneOn hreg hxFlow heq hmono hhet hE'' hE₀ (not_lt.mp hnot)
      omega
    obtain ⟨E, hE_ico, hconn, _⟩ := prop_saddles_conn hreg hflow hxFlow heq hmono hhet N
      hE₀ hE'' hE₀_lt_E'' (by omega) hw''
    have hE_mem : E ∈ Set.Ioo (0 : ℝ) 1 := ⟨hE₀.1.trans_le hE_ico.1, hE_ico.2.trans hE''.2⟩
    refine ⟨E, ⟨hE_mem, hconn⟩, fun E₁ ⟨hE₁_mem, hconn₁⟩ ↦ ?_⟩
    exact unique_omega_saddle_connector ha γ κ lam N hE₁_mem hE_mem hconn₁ hconn
  · exact (omega_connector_energy_lt_of_succ ha γ κ lam N hE₁ hE₂ hc₁ hc₂).le

/-- Canonical energy `E_N(λ)` of the unique `Ω`-system saddles connector in `(0, 1)` with
winding number `N : ℤ`. -/
def omegaConnectorEnergy (a γ κ lam : ℝ) (N : ℤ) : ℝ :=
  sInf {E ∈ Set.Ioo (0 : ℝ) 1 |
    IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E N}

lemma omegaConnectorEnergy_def (a γ κ lam : ℝ) (N : ℤ) :
    omegaConnectorEnergy a γ κ lam N =
      sInf {E ∈ Set.Ioo (0 : ℝ) 1 |
        IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E N} := rfl

/-- Any energy `E ∈ (0, 1)` admitting an `Ω`-system saddles connector of winding number `N`
coincides with `omegaConnectorEnergy a γ κ lam N`. -/
theorem omegaConnectorEnergy_unique {a γ κ lam : ℝ} (ha : 0 < a) {N : ℤ} {E : ℝ}
    (hE : E ∈ Set.Ioo (0 : ℝ) 1)
    (hconn : IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E N) :
    E = omegaConnectorEnergy a γ κ lam N := by
  rw [omegaConnectorEnergy_def]
  have hset : {E' ∈ Set.Ioo (0 : ℝ) 1 |
      IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E' N} = {E} := by
    ext E'
    simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hE', hconn'⟩ ↦ unique_omega_saddle_connector ha γ κ lam N hE' hE hconn' hconn, ?_⟩
    rintro rfl
    exact ⟨hE, hconn⟩
  rw [hset, csInf_singleton]

/-- In the admissible negative-`λ` regime, `omegaConnectorEnergy a γ κ lam N ∈ (0, 1)` for all
`N ≥ 0`. -/
theorem omegaConnectorEnergy_mem_Ioo_neg {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsNegLamOmegaRegime a κ lam) {N : ℤ} (hN : 0 ≤ N) :
    omegaConnectorEnergy a γ κ lam N ∈ Set.Ioo (0 : ℝ) 1 := by
  lift N to ℕ using hN
  obtain ⟨E, ⟨hE_mem, hE_conn⟩, _⟩ :=
    (exists_unique_omega_connector_neg ha ha_max hγ_min hγ hκ hlam).1 N
  rwa [← omegaConnectorEnergy_unique ha hE_mem hE_conn]

/-- In the admissible negative-`λ` regime, `omegaConnectorEnergy a γ κ lam N` is a saddles
connector of winding number `N` for all `N ≥ 0`. -/
theorem omegaConnectorEnergy_isSaddlesConnector_neg {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsNegLamOmegaRegime a κ lam) {N : ℤ} (hN : 0 ≤ N) :
    IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm
      (omegaConnectorEnergy a γ κ lam N) N := by
  lift N to ℕ using hN
  obtain ⟨E, ⟨hE_mem, hE_conn⟩, _⟩ :=
    (exists_unique_omega_connector_neg ha ha_max hγ_min hγ hκ hlam).1 N
  rwa [← omegaConnectorEnergy_unique ha hE_mem hE_conn]

/-- Characterization of `omegaConnectorEnergy a γ κ lam N` as the unique connector energy in
`(0, 1)` for `N ≥ 0` in the admissible negative-`λ` regime. -/
theorem omegaConnectorEnergy_unique_neg {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsNegLamOmegaRegime a κ lam) {N : ℤ} (hN : 0 ≤ N) {E : ℝ} :
    (E ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E N) ↔
      E = omegaConnectorEnergy a γ κ lam N := by
  refine ⟨fun ⟨hE, hconn⟩ ↦ omegaConnectorEnergy_unique ha hE hconn, ?_⟩
  rintro rfl
  exact ⟨omegaConnectorEnergy_mem_Ioo_neg ha ha_max hγ_min hγ hκ hlam hN,
    omegaConnectorEnergy_isSaddlesConnector_neg ha ha_max hγ_min hγ hκ hlam hN⟩

/-- Strict monotonicity `E_N(λ) < E_{N + 1}(λ)` for `N ≥ 0` in the admissible negative-`λ`
regime. -/
theorem omegaConnectorEnergy_lt_succ_neg {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsNegLamOmegaRegime a κ lam) {N : ℤ} (hN : 0 ≤ N) :
    omegaConnectorEnergy a γ κ lam N < omegaConnectorEnergy a γ κ lam (N + 1) :=
  omega_connector_energy_lt_of_succ ha γ κ lam N
    (omegaConnectorEnergy_mem_Ioo_neg ha ha_max hγ_min hγ hκ hlam hN)
    (omegaConnectorEnergy_mem_Ioo_neg ha ha_max hγ_min hγ hκ hlam (by omega))
    (omegaConnectorEnergy_isSaddlesConnector_neg ha ha_max hγ_min hγ hκ hlam hN)
    (omegaConnectorEnergy_isSaddlesConnector_neg ha ha_max hγ_min hγ hκ hlam (by omega))

/-- Monotonicity `E_N(λ) ≤ E_{N + 1}(λ)` for `N ≥ 0` in the admissible negative-`λ` regime. -/
theorem omegaConnectorEnergy_le_succ_neg {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsNegLamOmegaRegime a κ lam) {N : ℤ} (hN : 0 ≤ N) :
    omegaConnectorEnergy a γ κ lam N ≤ omegaConnectorEnergy a γ κ lam (N + 1) :=
  (omegaConnectorEnergy_lt_succ_neg ha ha_max hγ_min hγ hκ hlam hN).le

/-- In the admissible positive-`λ` regime, `omegaConnectorEnergy a γ κ lam N ∈ (0, 1)` for all
`N ≥ 1`. -/
theorem omegaConnectorEnergy_mem_Ioo_pos {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsPosLamOmegaRegime a κ lam) {N : ℤ} (hN : 1 ≤ N) :
    omegaConnectorEnergy a γ κ lam N ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨E, ⟨hE_mem, hE_conn⟩, _⟩ :=
    (exists_unique_omega_connector_pos ha ha_max hγ_min hγ hκ hlam).1 N hN
  rwa [← omegaConnectorEnergy_unique ha hE_mem hE_conn]

/-- In the admissible positive-`λ` regime, `omegaConnectorEnergy a γ κ lam N` is a saddles
connector of winding number `N` for all `N ≥ 1`. -/
theorem omegaConnectorEnergy_isSaddlesConnector_pos {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsPosLamOmegaRegime a κ lam) {N : ℤ} (hN : 1 ≤ N) :
    IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm
      (omegaConnectorEnergy a γ κ lam N) N := by
  obtain ⟨E, ⟨hE_mem, hE_conn⟩, _⟩ :=
    (exists_unique_omega_connector_pos ha ha_max hγ_min hγ hκ hlam).1 N hN
  rwa [← omegaConnectorEnergy_unique ha hE_mem hE_conn]

/-- Characterization of `omegaConnectorEnergy a γ κ lam N` as the unique connector energy in
`(0, 1)` for `N ≥ 1` in the admissible positive-`λ` regime. -/
theorem omegaConnectorEnergy_unique_pos {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsPosLamOmegaRegime a κ lam) {N : ℤ} (hN : 1 ≤ N) {E : ℝ} :
    (E ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E N) ↔
      E = omegaConnectorEnergy a γ κ lam N := by
  refine ⟨fun ⟨hE, hconn⟩ ↦ omegaConnectorEnergy_unique ha hE hconn, ?_⟩
  rintro rfl
  exact ⟨omegaConnectorEnergy_mem_Ioo_pos ha ha_max hγ_min hγ hκ hlam hN,
    omegaConnectorEnergy_isSaddlesConnector_pos ha ha_max hγ_min hγ hκ hlam hN⟩

/-- Strict monotonicity `E_N(λ) < E_{N + 1}(λ)` for `N ≥ 1` in the admissible positive-`λ`
regime. -/
theorem omegaConnectorEnergy_lt_succ_pos {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsPosLamOmegaRegime a κ lam) {N : ℤ} (hN : 1 ≤ N) :
    omegaConnectorEnergy a γ κ lam N < omegaConnectorEnergy a γ κ lam (N + 1) :=
  omega_connector_energy_lt_of_succ ha γ κ lam N
    (omegaConnectorEnergy_mem_Ioo_pos ha ha_max hγ_min hγ hκ hlam hN)
    (omegaConnectorEnergy_mem_Ioo_pos ha ha_max hγ_min hγ hκ hlam (by omega))
    (omegaConnectorEnergy_isSaddlesConnector_pos ha ha_max hγ_min hγ hκ hlam hN)
    (omegaConnectorEnergy_isSaddlesConnector_pos ha ha_max hγ_min hγ hκ hlam (by omega))

/-- Monotonicity `E_N(λ) ≤ E_{N + 1}(λ)` for `N ≥ 1` in the admissible positive-`λ` regime. -/
theorem omegaConnectorEnergy_le_succ_pos {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsPosLamOmegaRegime a κ lam) {N : ℤ} (hN : 1 ≤ N) :
    omegaConnectorEnergy a γ κ lam N ≤ omegaConnectorEnergy a γ κ lam (N + 1) :=
  (omegaConnectorEnergy_lt_succ_pos ha ha_max hγ_min hγ hκ hlam hN).le

/-- Non-vacuous compact containment for `N ≥ 0` connector orbits in the negative-`λ` regime:
`Ω_{E_N}(τ) ∈ [π/2 - 2π(N + 1), π/2]` for all `τ ∈ ℝ`. -/
theorem omegaConnectorEnergy_orbit_in_compact_neg {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsNegLamOmegaRegime a κ lam) {N : ℤ} (hN : 0 ≤ N) (τ : ℝ) :
    unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm
        (omegaConnectorEnergy a γ κ lam N) τ ∈
      Set.Icc (Real.pi / 2 - 2 * Real.pi * ((N : ℝ) + 1)) (Real.pi / 2) := by
  have hE := omegaConnectorEnergy_mem_Ioo_neg ha ha_max hγ_min hγ hκ hlam hN
  have hconn := omegaConnectorEnergy_isSaddlesConnector_neg ha ha_max hγ_min hγ hκ hlam hN
  have hw := isSaddlesConnector_windingNumber_of_tendsto (omegaFlow_isCylinderReg a γ κ lam)
    (xiOfTau_isBaseFlow a γ κ lam) (omegaFlow_hasCylinderEquilibria ha γ κ lam) hE hconn
  exact omega_orbit_in_compact_of_winding_le_neg ha ha_max hγ_min hγ hκ
    (hlam.le_neg_half_sub_abs_add ha.le hκ) hE hw.le τ

/-- Non-vacuous compact containment for `N ≥ 1` connector orbits in the positive-`λ` regime:
`Ω_{E_N}(τ) ∈ [-π/2 - 2π N, -π/2]` for all `τ ∈ ℝ`. -/
theorem omegaConnectorEnergy_orbit_in_compact_pos {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsPosLamOmegaRegime a κ lam) {N : ℤ} (hN : 1 ≤ N) (τ : ℝ) :
    unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm
        (omegaConnectorEnergy a γ κ lam N) τ ∈
      Set.Icc (-(Real.pi / 2) - 2 * Real.pi * (N : ℝ)) (-(Real.pi / 2)) := by
  have hE := omegaConnectorEnergy_mem_Ioo_pos ha ha_max hγ_min hγ hκ hlam hN
  have hconn := omegaConnectorEnergy_isSaddlesConnector_pos ha ha_max hγ_min hγ hκ hlam hN
  have hw := isSaddlesConnector_windingNumber_of_tendsto (omegaFlow_isCylinderReg a γ κ lam)
    (xiOfTau_isBaseFlow a γ κ lam) (omegaFlow_hasCylinderEquilibria ha γ κ lam) hE hconn
  exact omega_orbit_in_compact_of_winding_le_pos ha ha_max hγ_min hγ hκ
    (hlam.ge_half_add_abs_sub hκ) hE hw.le τ

end

end Papers.arxiv_2112_00073
