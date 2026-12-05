module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Doldo, Jamol Pender, "Queues with
   Updating Information: Finding the Amplitude of Oscillations", arXiv:2104.13350 (v1),
   https://arxiv.org/abs/2104.13350, DOI: https://doi.org/10.1142/S0218127422300063. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_13350.TwoQueueFixedPoint

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Two-Queue Periodic FDE Characterization, Asymptotic Limits, and Subcritical Stability

Formalizes the continuous-time periodic and asymptotic trajectory characterizations for the
two-queue updating system from Section 2.1 of Philip Doldo and Jamol Pender, *Queues with Updating
Information: Finding the Amplitude of Oscillations* (`arXiv:2104.13350v1`):

1. **Exact $2\Delta$-periodic FDE existence (`twoQueuePeriodicSol_spec`)**:
   in the supercritical Hopf-bifurcation regime ($\lambda\theta / (2\mu) > 1$ and
   $\Delta > \Delta_{\mathrm{cr}}$), starting `updatingQueueTraj` at $(L^*, \rho - L^*)$ yields a
   $2\Delta$-periodic solution of `IsUpdatingQueueSol` attaining global minimum
   `twoQueueSteadyStateMin` and global maximum $\rho - \mathrm{twoQueueSteadyStateMin}$ on both
   queues with amplitude `twoQueueSteadyStateAmplitude`.
2. **Complete converse for $2\Delta$-periodic solutions (`twoQueue_periodic_characterization`)**:
   any non-equilibrium $2\Delta$-periodic trajectory of `IsUpdatingQueueSol 2` forces
   supercriticality, attains global infimum `twoQueueSteadyStateMin` and supremum
   $\rho - \mathrm{twoQueueSteadyStateMin}$ on both queues, and satisfies the fixed-point equation
   `` and amplitude formula ``.
3. **Asymptotic even-grid limit (`twoQueue_tendsto_even_grid`)**:
   if $q(2m\Delta) \to x$ with $x_0 \neq x_1$, then
   $\min(x_0, x_1) = \mathrm{twoQueueSteadyStateMin}$ and
   $|x_0 - x_1| / 2 = \mathrm{twoQueueSteadyStateAmplitude}$.
4. **Global subcritical convergence (`tendsto_equilibrium_of_subcritical`)** and **supercritical
   linear upper bound** (`twoQueueSteadyStateAmplitude_lt_linearApproxAmplitude`,
   `twoQueueSteadyStateAmplitude_le_linearApproxAmplitude`).

## Main declarations

- `Papers.arxiv_2104_13350.IsUpdatingQueueSol.mem_Icc_min_max_endpoints`
- `Papers.arxiv_2104_13350.IsUpdatingQueueSol.periodic_extrema_and_amplitude`
- `Papers.arxiv_2104_13350.twoQueuePeriodicSol_spec`
- `Papers.arxiv_2104_13350.IsUpdatingQueueSol.twoQueue_periodic_characterization`
- `Papers.arxiv_2104_13350.IsUpdatingQueueSol.twoQueue_tendsto_even_grid`
- `Papers.arxiv_2104_13350.IsUpdatingQueueSol.tendsto_equilibrium_of_subcritical`
- `Papers.arxiv_2104_13350.twoQueueSteadyStateAmplitude_lt_linearApproxAmplitude`
- `Papers.arxiv_2104_13350.twoQueueSteadyStateAmplitude_le_linearApproxAmplitude`

## Source correspondence

`deterministic_update_system.tex` (`arXiv:2104.13350v1`),
Section 2.1, lines 247–301 and 472–485:
- Steady-state minimum and amplitude characterization (``, ``,
  lines 247–301).
- First-order Taylor upper bound on the steady-state amplitude (lines 472–485).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Topology

namespace Papers.arxiv_2104_13350

/-- On every update interval $[k\Delta, (k+1)\Delta]$ ($\mu > 0$, $\Delta > 0$), each coordinate
$q_i(t)$ lies monotonically between its endpoint values $q_i(k\Delta)$ and $q_i((k+1)\Delta)$. -/
theorem IsUpdatingQueueSol.mem_Icc_min_max_endpoints {N : ℕ} {lam μ θ Δ : ℝ}
    {q : ℝ → Fin N → ℝ} (hq : IsUpdatingQueueSol N lam μ θ Δ q) (hμ : 0 < μ) (hΔ : 0 < Δ)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ)) (i : Fin N) :
    min (q ((k : ℝ) * Δ) i) (q (((k + 1 : ℕ) : ℝ) * Δ) i) ≤ q t i ∧
      q t i ≤ max (q ((k : ℝ) * Δ) i) (q (((k + 1 : ℕ) : ℝ) * Δ) i) := by
  set a : ℝ := q ((k : ℝ) * Δ) i
  set α : ℝ := (lam / μ) * logitChoice θ (q ((k : ℝ) * Δ)) i
  set b : ℝ := q (((k + 1 : ℕ) : ℝ) * Δ) i
  have hqt : q t i = a + (α - a) * (1 - Real.exp (-μ * (t - (k : ℝ) * Δ))) := by
    have h := hq.eq_on_Icc hμ.ne' hΔ k ht i
    dsimp only [a, α]
    linarith
  have hb : b = a + (α - a) * (1 - Real.exp (-μ * Δ)) := by
    have hle : (k : ℝ) * Δ ≤ ((k + 1 : ℕ) : ℝ) * Δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hΔ.le
    have h := hq.eq_on_Icc hμ.ne' hΔ k ⟨hle, le_rfl⟩ i
    have hdiff : ((k + 1 : ℕ) : ℝ) * Δ - (k : ℝ) * Δ = Δ := by push_cast; ring
    rw [hdiff] at h
    dsimp only [a, α, b]
    linarith
  set u : ℝ := 1 - Real.exp (-μ * (t - (k : ℝ) * Δ))
  set v : ℝ := 1 - Real.exp (-μ * Δ)
  have hu_nn : 0 ≤ u := by
    dsimp only [u]
    linarith [Real.exp_le_one_iff.mpr (by nlinarith [ht.1] : -μ * (t - (k : ℝ) * Δ) ≤ 0)]
  have huv : u ≤ v := by
    dsimp only [u, v]
    have hdt : t - (k : ℝ) * Δ ≤ Δ := by
      have h2 := ht.2
      push_cast at h2
      linarith
    linarith [Real.exp_le_exp.mpr (by nlinarith : -μ * Δ ≤ -μ * (t - (k : ℝ) * Δ))]
  rw [hqt]
  rcases le_total a α with haα | hαa
  · have h1 : a ≤ a + (α - a) * u := by nlinarith
    have h2 : a + (α - a) * u ≤ b := by
      rw [hb]
      exact add_le_add_right (mul_le_mul_of_nonneg_left huv (by linarith)) a
    exact ⟨(min_le_left a b).trans h1, h2.trans (le_max_right a b)⟩
  · have h1 : b ≤ a + (α - a) * u := by
      rw [hb]
      nlinarith [mul_le_mul_of_nonpos_left huv (by linarith : α - a ≤ 0)]
    have h2 : a + (α - a) * u ≤ a := by nlinarith
    exact ⟨(min_le_right a b).trans h1, h2.trans (le_max_left a b)⟩

private lemma isLeast_and_isGreatest_of_alternating_grid {lam μ θ Δ L : ℝ} {q : ℝ → Fin 2 → ℝ}
    (hq : IsUpdatingQueueSol 2 lam μ θ Δ q) (hμ : 0 < μ) (hΔ : 0 < Δ)
    (hLU : L ≤ (lam / μ) - L)
    (hgrid_mem : ∀ k : ℕ, ∀ i : Fin 2, q ((k : ℝ) * Δ) i = L ∨ q ((k : ℝ) * Δ) i = (lam / μ) - L)
    (hattain_L : ∀ i : Fin 2, q 0 i = L ∨ q Δ i = L)
    (hattain_U : ∀ i : Fin 2, q 0 i = (lam / μ) - L ∨ q Δ i = (lam / μ) - L) (i : Fin 2) :
    IsLeast ((fun t ↦ q t i) '' Ici (0 : ℝ)) L ∧
      IsGreatest ((fun t ↦ q t i) '' Ici (0 : ℝ)) ((lam / μ) - L) := by
  have hbd : ∀ t ∈ Ici (0 : ℝ), L ≤ q t i ∧ q t i ≤ (lam / μ) - L := by
    intro t ht
    set k : ℕ := Int.toNat ⌊t / Δ⌋
    have ht_icc : t ∈ Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) :=
      Ico_subset_Icc_self (mem_Ico_natFloor hΔ ht)
    obtain ⟨hmin, hmax⟩ := hq.mem_Icc_min_max_endpoints hμ hΔ k ht_icc i
    have hkL : L ≤ q ((k : ℝ) * Δ) i ∧ q ((k : ℝ) * Δ) i ≤ (lam / μ) - L := by
      rcases hgrid_mem k i with h | h <;> rw [h] <;> exact ⟨by linarith, by linarith⟩
    have hk1L : L ≤ q (((k + 1 : ℕ) : ℝ) * Δ) i ∧ q (((k + 1 : ℕ) : ℝ) * Δ) i ≤ (lam / μ) - L := by
      rcases hgrid_mem (k + 1) i with h | h <;> rw [h] <;> exact ⟨by linarith, by linarith⟩
    exact ⟨(le_min hkL.1 hk1L.1).trans hmin, hmax.trans (max_le hkL.2 hk1L.2)⟩
  constructor
  · refine ⟨?_, ?_⟩
    · rcases hattain_L i with h0 | h1
      · exact ⟨0, le_rfl, h0⟩
      · exact ⟨Δ, hΔ.le, h1⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (hbd t ht).1
  · refine ⟨?_, ?_⟩
    · rcases hattain_U i with h0 | h1
      · exact ⟨0, le_rfl, h0⟩
      · exact ⟨Δ, hΔ.le, h1⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (hbd t ht).2

/-- Existence of a genuine non-equilibrium $2\Delta$-periodic trajectory in the supercritical
regime: starting `updatingQueueTraj` at $(L^*, \rho - L^*)$ where
$L^* = \mathrm{twoQueueSteadyStateMin}(\lambda, \mu, \theta, \Delta)$ produces an exact
$2\Delta$-periodic solution of `IsUpdatingQueueSol` whose global minimum and maximum on
$[0, \infty)$ for each queue are $L^*$ and $\rho - L^*$, with oscillation amplitude
`twoQueueSteadyStateAmplitude`. -/
theorem twoQueuePeriodicSol_spec {lam μ θ Δ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ)
    (hcrit : 1 < lam * θ / (μ * (2 : ℕ))) (hΔ : criticalDelay lam μ θ 2 < Δ) :
    let L := twoQueueSteadyStateMin lam μ θ Δ
    let q := updatingQueueTraj lam μ θ Δ ![L, (lam / μ) - L]
    IsUpdatingQueueSol 2 lam μ θ Δ q ∧
      (∀ t ∈ Ici (0 : ℝ), q (t + 2 * Δ) = q t) ∧
      (∀ i : Fin 2,
        IsLeast ((fun t ↦ q t i) '' Ici (0 : ℝ)) L ∧
          IsGreatest ((fun t ↦ q t i) '' Ici (0 : ℝ)) ((lam / μ) - L)) ∧
      (∀ i : Fin 2,
        (sSup ((fun t ↦ q t i) '' Ici (0 : ℝ)) -
          sInf ((fun t ↦ q t i) '' Ici (0 : ℝ))) / 2 =
          twoQueueSteadyStateAmplitude lam μ θ Δ) := by
  intro L q
  have hΔ0 : 0 < Δ := (criticalDelay_pos hμ hcrit).trans hΔ
  have hL_lt : L < (lam / μ) / 2 := twoQueueSteadyStateMin_lt_half_rho hlam hμ hθ hcrit hΔ
  have hL_solves : (lam / μ) - L = twoQueueStepMap lam μ θ Δ L :=
    (twoQueueSteadyStateMin_mem_and_solves hlam hμ hθ hΔ0).2
  have hq_sol : IsUpdatingQueueSol 2 lam μ θ Δ q :=
    isUpdatingQueueSol_updatingQueueTraj hμ.ne' hΔ0 ![L, (lam / μ) - L]
  have hstep1 : updatingQueueStep lam μ θ Δ ![L, (lam / μ) - L] = ![(lam / μ) - L, L] := by
    rw [updatingQueueStep_two_sum_rho, ← hL_solves]
    ext i
    fin_cases i <;> simp
  have hstep2 : updatingQueueStep lam μ θ Δ ![(lam / μ) - L, L] = ![L, (lam / μ) - L] := by
    have h0 : ![(lam / μ) - L, L] = ![(lam / μ) - L, (lam / μ) - ((lam / μ) - L)] := by
      ext i
      fin_cases i <;> simp
    rw [h0, updatingQueueStep_two_sum_rho, twoQueueStepMap_sub_symm, ← hL_solves]
    ext i
    fin_cases i <;> simp
  have hiter_two : ∀ k : ℕ,
      (updatingQueueStep lam μ θ Δ)^[k + 2] ![L, (lam / μ) - L] =
        (updatingQueueStep lam μ θ Δ)^[k] ![L, (lam / μ) - L] := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [hstep1, hstep2]
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Function.iterate_succ_apply', ih]
      exact (Function.iterate_succ_apply' _ k _).symm
  have hper : ∀ t ∈ Ici (0 : ℝ), q (t + 2 * Δ) = q t := by
    intro t ht
    set k : ℕ := Int.toNat ⌊t / Δ⌋
    have ht_icc : t ∈ Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) :=
      Ico_subset_Icc_self (mem_Ico_natFloor hΔ0 ht)
    have ht2_icc : t + 2 * Δ ∈ Icc (((k + 2 : ℕ) : ℝ) * Δ) (((k + 2 + 1 : ℕ) : ℝ) * Δ) := by
      refine ⟨?_, ?_⟩
      · have h1 := ht_icc.1
        push_cast
        linarith
      · have h2 := ht_icc.2
        push_cast at h2 ⊢
        linarith
    have hgrid_eq : q (((k + 2 : ℕ) : ℝ) * Δ) = q ((k : ℝ) * Δ) := by
      dsimp only [q]
      rw [updatingQueueTraj_natCast_mul _ _ _ _ _ hΔ0 (k + 2),
        updatingQueueTraj_natCast_mul _ _ _ _ _ hΔ0 k, hiter_two k]
    ext i
    rw [hq_sol.eq_on_Icc hμ.ne' hΔ0 (k + 2) ht2_icc i, hq_sol.eq_on_Icc hμ.ne' hΔ0 k ht_icc i,
      hgrid_eq]
    have hsub : t + 2 * Δ - ((k + 2 : ℕ) : ℝ) * Δ = t - (k : ℝ) * Δ := by push_cast; ring
    rw [hsub]
  have hgrid_alt : ∀ k : ℕ, q ((k : ℝ) * Δ) = ![L, (lam / μ) - L] ∨
      q ((k : ℝ) * Δ) = ![(lam / μ) - L, L] := by
    intro k
    dsimp only [q]
    rw [updatingQueueTraj_natCast_mul _ _ _ _ _ hΔ0 k]
    induction k with
    | zero => left; rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · right; rw [h, hstep1]
      · left; rw [h, hstep2]
  have hq0 : q 0 = ![L, (lam / μ) - L] := by
    dsimp only [q]
    exact updatingQueueTraj_zero _ _ _ _ _
  have hqΔ : q Δ = ![(lam / μ) - L, L] := by
    have h1 := updatingQueueTraj_natCast_mul lam μ θ Δ ![L, (lam / μ) - L] hΔ0 1
    dsimp only [q]
    simpa only [Nat.cast_one, one_mul, Function.iterate_one, hstep1] using h1
  have hextrema : ∀ i : Fin 2,
      IsLeast ((fun t ↦ q t i) '' Ici (0 : ℝ)) L ∧
        IsGreatest ((fun t ↦ q t i) '' Ici (0 : ℝ)) ((lam / μ) - L) := by
    intro i
    refine isLeast_and_isGreatest_of_alternating_grid hq_sol hμ hΔ0 (by linarith) ?_ ?_ ?_ i
    · intro k j
      rcases hgrid_alt k with h | h <;> rw [h] <;> fin_cases j <;> simp
    · intro j
      rw [hq0, hqΔ]
      fin_cases j <;> simp
    · intro j
      rw [hq0, hqΔ]
      fin_cases j <;> simp
  refine ⟨hq_sol, hper, hextrema, fun i ↦ ?_⟩
  rw [(hextrema i).2.csSup_eq, (hextrema i).1.csInf_eq, twoQueueSteadyStateAmplitude_def]
  change ((lam / μ) - L - L) / 2 = (lam / μ) / 2 - L
  ring

private lemma min_eq_steadyStateMin_of_sum_and_antiPeriodic {lam μ θ Δ x₀ x₁ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ) (hΔ : 0 < Δ)
    (hsum : x₀ + x₁ = lam / μ) (hne : x₀ ≠ x₁)
    (hanti : twoQueueDiffStep lam μ θ Δ (x₀ - x₁) = -(x₀ - x₁)) :
    min x₀ x₁ < (lam / μ) / 2 ∧
      (lam / μ) - min x₀ x₁ = twoQueueStepMap lam μ θ Δ (min x₀ x₁) ∧
      min x₀ x₁ = twoQueueSteadyStateMin lam μ θ Δ := by
  set L₀ : ℝ := min x₀ x₁
  have hL₀_lt : L₀ < (lam / μ) / 2 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [show L₀ = x₀ from min_eq_left hlt.le]; linarith
    · rw [show L₀ = x₁ from min_eq_right hgt.le]; linarith
  have hL₀_diff : twoQueueDiffStep lam μ θ Δ ((lam / μ) - 2 * L₀) = -((lam / μ) - 2 * L₀) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hL₀_eq : L₀ = x₀ := min_eq_left hlt.le
      have harg : (lam / μ) - 2 * L₀ = -(x₀ - x₁) := by linarith
      rw [harg, twoQueueDiffStep_neg, hanti, neg_neg]
    · have hL₀_eq : L₀ = x₁ := min_eq_right hgt.le
      have harg : (lam / μ) - 2 * L₀ = x₀ - x₁ := by linarith
      rw [harg, hanti]
  have hL₀_solves : (lam / μ) - L₀ = twoQueueStepMap lam μ θ Δ L₀ :=
    sub_eq_twoQueueStepMap_iff_twoQueueDiffStep.mpr hL₀_diff
  exact ⟨hL₀_lt, hL₀_solves,
    eq_twoQueueSteadyStateMin_of_lt_half_rho hlam hμ hθ hΔ hL₀_lt hL₀_solves⟩

private lemma grid_two_vals_of_step_two {α : Type*} (f : ℕ → α)
    (hper : ∀ k : ℕ, f (k + 2) = f k) : ∀ k : ℕ, f k = f 0 ∨ f k = f 1
  | 0 => Or.inl rfl
  | 1 => Or.inr rfl
  | k + 2 => (hper k).symm ▸ grid_two_vals_of_step_two f hper k

/-- For any $2\Delta$-periodic solution $q$ of `IsUpdatingQueueSol N lam μ θ Δ q` with $\mu > 0$
and $\Delta > 0$, each coordinate $q_i$ on $[0, \infty)$ attains global minimum
$\min(q_i(0), q_i(\Delta))$ and global maximum $\max(q_i(0), q_i(\Delta))$, with continuous-time
oscillation amplitude $(\max(q_i(0), q_i(\Delta)) - \min(q_i(0), q_i(\Delta))) / 2$. -/
theorem IsUpdatingQueueSol.periodic_extrema_and_amplitude {N : ℕ} {lam μ θ Δ : ℝ}
    {q : ℝ → Fin N → ℝ} (hq : IsUpdatingQueueSol N lam μ θ Δ q) (hμ : 0 < μ) (hΔ : 0 < Δ)
    (hper : ∀ t ∈ Ici (0 : ℝ), q (t + 2 * Δ) = q t) (i : Fin N) :
    IsLeast ((fun t ↦ q t i) '' Ici (0 : ℝ)) (min (q 0 i) (q Δ i)) ∧
      IsGreatest ((fun t ↦ q t i) '' Ici (0 : ℝ)) (max (q 0 i) (q Δ i)) ∧
      (sSup ((fun t ↦ q t i) '' Ici (0 : ℝ)) -
        sInf ((fun t ↦ q t i) '' Ici (0 : ℝ))) / 2 =
        (max (q 0 i) (q Δ i) - min (q 0 i) (q Δ i)) / 2 := by
  have hgrid : ∀ k : ℕ, q ((k : ℝ) * Δ) = q 0 ∨ q ((k : ℝ) * Δ) = q Δ := by
    have htwo : ∀ k : ℕ, q (((k + 2 : ℕ) : ℝ) * Δ) = q ((k : ℝ) * Δ) := fun k ↦ by
      rw [show ((k + 2 : ℕ) : ℝ) * Δ = (k : ℝ) * Δ + 2 * Δ by push_cast; ring]
      exact hper ((k : ℝ) * Δ) (mul_nonneg (Nat.cast_nonneg k) hΔ.le)
    intro k
    simpa [zero_mul, Nat.cast_one, one_mul] using
      grid_two_vals_of_step_two (fun m : ℕ ↦ q ((m : ℝ) * Δ)) htwo k
  have hbd : ∀ t ∈ Ici (0 : ℝ),
      min (q 0 i) (q Δ i) ≤ q t i ∧ q t i ≤ max (q 0 i) (q Δ i) := by
    intro t ht
    set k : ℕ := Int.toNat ⌊t / Δ⌋
    have ht_icc : t ∈ Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) :=
      Ico_subset_Icc_self (mem_Ico_natFloor hΔ ht)
    obtain ⟨hmin, hmax⟩ := hq.mem_Icc_min_max_endpoints hμ hΔ k ht_icc i
    have hk : min (q 0 i) (q Δ i) ≤ q ((k : ℝ) * Δ) i ∧
        q ((k : ℝ) * Δ) i ≤ max (q 0 i) (q Δ i) := by
      rcases hgrid k with h | h <;> rw [h]
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
    have hk1 : min (q 0 i) (q Δ i) ≤ q (((k + 1 : ℕ) : ℝ) * Δ) i ∧
        q (((k + 1 : ℕ) : ℝ) * Δ) i ≤ max (q 0 i) (q Δ i) := by
      rcases hgrid (k + 1) with h | h <;> rw [h]
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
    exact ⟨(le_min hk.1 hk1.1).trans hmin, hmax.trans (max_le hk.2 hk1.2)⟩
  have hleast : IsLeast ((fun t ↦ q t i) '' Ici (0 : ℝ)) (min (q 0 i) (q Δ i)) := by
    refine ⟨?_, ?_⟩
    · rcases le_total (q 0 i) (q Δ i) with hle | hge
      · exact ⟨0, le_rfl, (min_eq_left hle).symm⟩
      · exact ⟨Δ, hΔ.le, (min_eq_right hge).symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (hbd t ht).1
  have hgreat : IsGreatest ((fun t ↦ q t i) '' Ici (0 : ℝ)) (max (q 0 i) (q Δ i)) := by
    refine ⟨?_, ?_⟩
    · rcases le_total (q 0 i) (q Δ i) with hle | hge
      · exact ⟨Δ, hΔ.le, (max_eq_right hle).symm⟩
      · exact ⟨0, le_rfl, (max_eq_left hge).symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (hbd t ht).2
  refine ⟨hleast, hgreat, ?_⟩
  rw [hgreat.csSup_eq, hleast.csInf_eq]

/-- Complete characterization of non-equilibrium $2\Delta$-periodic two-queue FDE solutions:
for $\lambda, \mu, \theta, \Delta > 0$, any $2\Delta$-periodic solution $q$ of
`IsUpdatingQueueSol 2 lam μ θ Δ q` satisfying $q(t)_0 \neq q(t)_1$ at some $t \ge 0$ forces the
supercritical parameter regime ($\lambda\theta / (2\mu) > 1$ and $\Delta > \Delta_{\mathrm{cr}}$),
attains global minimum `twoQueueSteadyStateMin` and global maximum
$\rho - \mathrm{twoQueueSteadyStateMin}$ on both queues over $[0, \infty)$, and satisfies the exact
fixed-point equation and amplitude formula. -/
theorem IsUpdatingQueueSol.twoQueue_periodic_characterization {lam μ θ Δ : ℝ}
    {q : ℝ → Fin 2 → ℝ} (hq : IsUpdatingQueueSol 2 lam μ θ Δ q)
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ) (hΔ : 0 < Δ)
    (hper : ∀ t ∈ Ici (0 : ℝ), q (t + 2 * Δ) = q t)
    (hosc : ∃ t ∈ Ici (0 : ℝ), q t 0 ≠ q t 1) :
    (1 < lam * θ / (μ * (2 : ℕ)) ∧ criticalDelay lam μ θ 2 < Δ) ∧
      (∀ i : Fin 2,
        IsLeast ((fun t ↦ q t i) '' Ici (0 : ℝ)) (twoQueueSteadyStateMin lam μ θ Δ) ∧
          IsGreatest ((fun t ↦ q t i) '' Ici (0 : ℝ))
            ((lam / μ) - twoQueueSteadyStateMin lam μ θ Δ)) ∧
      let L := sInf ((fun t ↦ q t 0) '' Ici (0 : ℝ))
      L = twoQueueSteadyStateMin lam μ θ Δ ∧
        0 < L ∧
        L < (lam / μ) / 2 ∧
        (lam / μ) - L =
          L * Real.exp (-μ * Δ) +
            (lam / μ) * (Real.exp (-θ * L) /
              (Real.exp (-θ * L) + Real.exp (-θ * ((lam / μ) - L)))) *
              (1 - Real.exp (-μ * Δ)) ∧
        (sSup ((fun t ↦ q t 0) '' Ici (0 : ℝ)) -
          sInf ((fun t ↦ q t 0) '' Ici (0 : ℝ))) / 2 = (lam / μ) / 2 - L := by
  have hq2Δ : q (2 * Δ) = q 0 := by
    simpa using hper 0 (le_rfl : (0 : ℝ) ∈ Ici 0)
  have hsum0 : ∑ i : Fin 2, q 0 i = lam / μ := by
    have h2Δ_nn : (0 : ℝ) ≤ 2 * Δ := by positivity
    have hcons := hq.sum_sub_rho_eq_exp hμ.ne' hΔ h2Δ_nn
    rw [hq2Δ] at hcons
    have hem_lt : Real.exp (-μ * (2 * Δ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hfac : (1 - Real.exp (-μ * (2 * Δ))) * ((∑ i : Fin 2, q 0 i) - lam / μ) = 0 := by
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (by linarith))
  have hq0_sum : q 0 0 + q 0 1 = lam / μ := by
    simpa [Fin.sum_univ_two] using hsum0
  have hqΔ_eq : q Δ = updatingQueueStep lam μ θ Δ (q 0) := by
    simpa using hq.step_succ hμ.ne' hΔ 0
  have hq2Δ_eq : q (2 * Δ) = updatingQueueStep lam μ θ Δ (q Δ) := by
    have h1 := hq.step_succ hμ.ne' hΔ 1
    have htwo : ((1 + 1 : ℕ) : ℝ) * Δ = 2 * Δ := by push_cast; ring
    simpa [htwo] using h1
  have hq0_ne : q 0 0 ≠ q 0 1 := by
    intro heq0
    have hhalf0 : q 0 = ![(lam / μ) / 2, (lam / μ) / 2] := by
      ext i
      fin_cases i <;> simp <;> linarith
    have hstep_half : updatingQueueStep lam μ θ Δ ![(lam / μ) / 2, (lam / μ) / 2] =
        ![(lam / μ) / 2, (lam / μ) / 2] := by
      have h0 : ![(lam / μ) / 2, (lam / μ) / 2] =
          ![(lam / μ) / 2, (lam / μ) - (lam / μ) / 2] := by
        ext i; fin_cases i
        · rfl
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
      rw [h0, updatingQueueStep_two_sum_rho, twoQueueStepMap_half_rho]
    have hgrid_const : ∀ k : ℕ, q ((k : ℝ) * Δ) = ![(lam / μ) / 2, (lam / μ) / 2] := by
      intro k
      induction k with
      | zero => simpa using hhalf0
      | succ k ih => rw [hq.step_succ hμ.ne' hΔ k, ih, hstep_half]
    obtain ⟨t, ht, hne⟩ := hosc
    set k : ℕ := Int.toNat ⌊t / Δ⌋
    have ht_icc : t ∈ Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) :=
      Ico_subset_Icc_self (mem_Ico_natFloor hΔ ht)
    have hb0 := mem_Icc_min_max_endpoints hq hμ hΔ k ht_icc 0
    have hb1 := mem_Icc_min_max_endpoints hq hμ hΔ k ht_icc 1
    rw [hgrid_const k, hgrid_const (k + 1)] at hb0 hb1
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      min_self, max_self] at hb0 hb1
    exact hne (by linarith)
  have hdiff_iter :
      twoQueueDiffStep lam μ θ Δ (twoQueueDiffStep lam μ θ Δ (q 0 0 - q 0 1)) =
        q 0 0 - q 0 1 := by
    have h1 := updatingQueueStep_two_diff lam μ θ Δ (q 0)
    have h2 := updatingQueueStep_two_diff lam μ θ Δ (q Δ)
    rw [← hqΔ_eq] at h1
    rw [← hq2Δ_eq, hq2Δ] at h2
    rw [← h1, h2]
  have hdiff_anti : twoQueueDiffStep lam μ θ Δ (q 0 0 - q 0 1) = -(q 0 0 - q 0 1) :=
    twoQueueDiffStep_eq_neg_of_iter_two hlam.le hμ hθ.le hΔ hdiff_iter
  have hqΔ_sum : q Δ 0 + q Δ 1 = lam / μ := by
    have h := hq.sum_eq_rho_of_init hμ.ne' hΔ hsum0 Δ hΔ.le
    simpa [Fin.sum_univ_two] using h
  have hqΔ_diff : q Δ 0 - q Δ 1 = -(q 0 0 - q 0 1) := by
    rw [hqΔ_eq, updatingQueueStep_two_diff, hdiff_anti]
  have hqΔ_swap : q Δ 0 = q 0 1 ∧ q Δ 1 = q 0 0 := ⟨by linarith, by linarith⟩
  set L₀ : ℝ := min (q 0 0) (q 0 1)
  obtain ⟨hL₀_lt, hL₀_solves, hL₀_min_eq⟩ :=
    min_eq_steadyStateMin_of_sum_and_antiPeriodic hlam hμ hθ hΔ hq0_sum hq0_ne hdiff_anti
  have hsuper : 1 < lam * θ / (μ * (2 : ℕ)) ∧ criticalDelay lam μ θ 2 < Δ := by
    by_contra hnot
    have hsub : lam * θ / (μ * (2 : ℕ)) ≤ 1 ∨ Δ ≤ criticalDelay lam μ θ 2 := by
      rcases le_or_gt (lam * θ / (μ * (2 : ℕ))) 1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (le_of_not_gt fun h2 ↦ hnot ⟨h1, h2⟩)
    have hhalf := (twoQueueFixedPt_eq_half_rho_of_le hlam hμ hθ hΔ hsub).mp hL₀_solves
    linarith
  have hgrid_two_vals : ∀ k : ℕ, q ((k : ℝ) * Δ) = q 0 ∨ q ((k : ℝ) * Δ) = q Δ := by
    have hf := grid_two_vals_of_step_two (fun k : ℕ ↦ q ((k : ℝ) * Δ)) fun k ↦ by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg k) hΔ.le
      have h := hper ((k : ℝ) * Δ) hk_nn
      have hadd : (k : ℝ) * Δ + 2 * Δ = ((k + 2 : ℕ) : ℝ) * Δ := by push_cast; ring
      rwa [← hadd]
    intro k
    simpa using hf k
  have hq0_vals : ∀ i : Fin 2, (q 0 i = L₀ ∧ q Δ i = (lam / μ) - L₀) ∨
      (q 0 i = (lam / μ) - L₀ ∧ q Δ i = L₀) := by
    intro i
    rcases lt_or_gt_of_ne hq0_ne with hlt | hgt
    · have hL : L₀ = q 0 0 := min_eq_left hlt.le
      fin_cases i
      · rw [Fin.zero_eta]; left; exact ⟨hL.symm, by linarith [hqΔ_swap.1]⟩
      · rw [Fin.mk_one]; right; exact ⟨by linarith, by linarith [hqΔ_swap.2]⟩
    · have hL : L₀ = q 0 1 := min_eq_right hgt.le
      fin_cases i
      · rw [Fin.zero_eta]; right; exact ⟨by linarith, by linarith [hqΔ_swap.1]⟩
      · rw [Fin.mk_one]; left; exact ⟨hL.symm, by linarith [hqΔ_swap.2]⟩
  have hextrema : ∀ i : Fin 2,
      IsLeast ((fun t ↦ q t i) '' Ici (0 : ℝ)) L₀ ∧
        IsGreatest ((fun t ↦ q t i) '' Ici (0 : ℝ)) ((lam / μ) - L₀) := by
    intro i
    refine isLeast_and_isGreatest_of_alternating_grid hq hμ hΔ (by linarith) ?_ ?_ ?_ i
    · intro k j
      rcases hgrid_two_vals k with hk | hk <;> rw [hk]
      · rcases hq0_vals j with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1]
      · rcases hq0_vals j with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr h2; exact Or.inl h2]
    · intro j
      rcases hq0_vals j with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
    · intro j
      rcases hq0_vals j with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2; exact Or.inl h1]
  have hextrema' : ∀ i : Fin 2,
      IsLeast ((fun t ↦ q t i) '' Ici (0 : ℝ)) (twoQueueSteadyStateMin lam μ θ Δ) ∧
        IsGreatest ((fun t ↦ q t i) '' Ici (0 : ℝ))
          ((lam / μ) - twoQueueSteadyStateMin lam μ θ Δ) := by
    rw [← hL₀_min_eq]
    exact hextrema
  refine ⟨hsuper, hextrema', ?_⟩
  intro L
  have hL_eq_L₀ : L = L₀ := (hextrema 0).1.csInf_eq
  have hL_eq_min : L = twoQueueSteadyStateMin lam μ θ Δ := hL_eq_L₀.trans hL₀_min_eq
  have hL_pos : 0 < L := hL_eq_min ▸ twoQueueSteadyStateMin_pos hlam hμ hθ hΔ
  have hL_lt : L < (lam / μ) / 2 := by linarith [hL_eq_L₀, hL₀_lt]
  have hL_fp : (lam / μ) - L =
      L * Real.exp (-μ * Δ) +
        (lam / μ) * (Real.exp (-θ * L) /
          (Real.exp (-θ * L) + Real.exp (-θ * ((lam / μ) - L)))) *
          (1 - Real.exp (-μ * Δ)) := by
    have hs : (lam / μ) - L = twoQueueStepMap lam μ θ Δ L := by
      rw [hL_eq_L₀]
      exact hL₀_solves
    rwa [twoQueueStepMap_apply, twoQueueLogit_def] at hs
  have hL_amp : (sSup ((fun t ↦ q t 0) '' Ici (0 : ℝ)) -
      sInf ((fun t ↦ q t 0) '' Ici (0 : ℝ))) / 2 = (lam / μ) / 2 - L := by
    rw [(hextrema 0).2.csSup_eq, (hextrema 0).1.csInf_eq, hL_eq_L₀]
    ring
  exact ⟨hL_eq_min, hL_pos, hL_lt, hL_fp, hL_amp⟩

/-- Asymptotic even-grid limit characterization: if a two-queue solution satisfies
$q(2m\Delta) \to x$ as $m \to \infty$ with $x_0 \neq x_1$ (for $\lambda, \mu, \theta, \Delta > 0$),
then $x_0 + x_1 = \lambda / \mu$, $\min(x_0, x_1) = \mathrm{twoQueueSteadyStateMin}$, and
$|x_0 - x_1| / 2 = \mathrm{twoQueueSteadyStateAmplitude}$. -/
theorem IsUpdatingQueueSol.twoQueue_tendsto_even_grid {lam μ θ Δ : ℝ}
    {q : ℝ → Fin 2 → ℝ} {x : Fin 2 → ℝ} (hq : IsUpdatingQueueSol 2 lam μ θ Δ q)
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ) (hΔ : 0 < Δ)
    (hx : Tendsto (fun m : ℕ ↦ q (((2 * m : ℕ) : ℝ) * Δ)) atTop (𝓝 x))
    (hne : x 0 ≠ x 1) :
    x 0 + x 1 = lam / μ ∧
      min (x 0) (x 1) = twoQueueSteadyStateMin lam μ θ Δ ∧
      |x 0 - x 1| / 2 = twoQueueSteadyStateAmplitude lam μ θ Δ := by
  have heven_atTop : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m : ℕ ↦ by dsimp only [id]; omega) tendsto_id
  have hsum_lim1 : Tendsto (fun m : ℕ ↦ ∑ i : Fin 2, q (((2 * m : ℕ) : ℝ) * Δ) i)
      atTop (𝓝 (lam / μ)) :=
    (hq.tendsto_sum_grid_atTop hμ hΔ).comp heven_atTop
  have hsum_lim2 : Tendsto (fun m : ℕ ↦ ∑ i : Fin 2, q (((2 * m : ℕ) : ℝ) * Δ) i)
      atTop (𝓝 (x 0 + x 1)) := by
    simp_rw [Fin.sum_univ_two]
    exact (((continuous_apply 0).tendsto x).comp hx).add (((continuous_apply 1).tendsto x).comp hx)
  have hx_sum : x 0 + x 1 = lam / μ := tendsto_nhds_unique hsum_lim2 hsum_lim1
  have htwo_step : ∀ m : ℕ,
      q (((2 * (m + 1) : ℕ) : ℝ) * Δ) =
        updatingQueueStep lam μ θ Δ
          (updatingQueueStep lam μ θ Δ (q (((2 * m : ℕ) : ℝ) * Δ))) := by
    intro m
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      hq.step_succ hμ.ne' hΔ (2 * m + 1), hq.step_succ hμ.ne' hΔ (2 * m)]
  have hlim_lhs : Tendsto (fun m : ℕ ↦ q (((2 * (m + 1) : ℕ) : ℝ) * Δ)) atTop (𝓝 x) :=
    hx.comp (tendsto_add_atTop_nat 1)
  have hcont_step : Continuous (updatingQueueStep lam μ θ Δ (N := 2)) :=
    continuous_updatingQueueStep lam μ θ Δ
  have hlim_rhs : Tendsto
      (fun m : ℕ ↦ updatingQueueStep lam μ θ Δ
        (updatingQueueStep lam μ θ Δ (q (((2 * m : ℕ) : ℝ) * Δ))))
      atTop (𝓝 (updatingQueueStep lam μ θ Δ (updatingQueueStep lam μ θ Δ x))) :=
    ((hcont_step.comp hcont_step).tendsto x).comp hx
  have hx_iter : updatingQueueStep lam μ θ Δ (updatingQueueStep lam μ θ Δ x) = x :=
    tendsto_nhds_unique (hlim_rhs.congr fun m ↦ (htwo_step m).symm) hlim_lhs
  have hx_diff_iter :
      twoQueueDiffStep lam μ θ Δ (twoQueueDiffStep lam μ θ Δ (x 0 - x 1)) = x 0 - x 1 := by
    have h1 := updatingQueueStep_two_diff lam μ θ Δ x
    have h2 := updatingQueueStep_two_diff lam μ θ Δ (updatingQueueStep lam μ θ Δ x)
    rw [hx_iter] at h2
    rw [← h1, h2]
  have hx_anti : twoQueueDiffStep lam μ θ Δ (x 0 - x 1) = -(x 0 - x 1) :=
    twoQueueDiffStep_eq_neg_of_iter_two hlam.le hμ hθ.le hΔ hx_diff_iter
  set L₀ : ℝ := min (x 0) (x 1)
  obtain ⟨_, _, hL₀_min⟩ :=
    min_eq_steadyStateMin_of_sum_and_antiPeriodic hlam hμ hθ hΔ hx_sum hne hx_anti
  refine ⟨hx_sum, hL₀_min, ?_⟩
  rw [twoQueueSteadyStateAmplitude_def, ← hL₀_min]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hL₀_eq : L₀ = x 0 := min_eq_left hlt.le
    rw [abs_of_neg (by linarith)]
    linarith
  · have hL₀_eq : L₀ = x 1 := min_eq_right hgt.le
    rw [abs_of_pos (by linarith)]
    linarith

private lemma tanh_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.tanh u ≤ u := by
  rcases hu.eq_or_lt with rfl | hpos
  · simp
  · have hcont : ContinuousOn (fun z ↦ z - Real.tanh z) (Icc 0 u) :=
      (continuous_id.sub Real.continuous_tanh).continuousOn
    have hd : ∀ z : ℝ, HasDerivAt (fun w ↦ w - Real.tanh w) (1 - 1 / Real.cosh z ^ 2) z :=
      fun z ↦ (hasDerivAt_id z).sub (Real.hasDerivAt_tanh z)
    obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope (fun z ↦ z - Real.tanh z) hpos hcont
      fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt
    rw [(hd c).deriv, ← Real.one_sub_tanh_sq] at hc
    simp only [sub_zero, Real.tanh_zero] at hc
    rw [eq_div_iff hpos.ne'] at hc
    have hsq : 0 ≤ (1 - (1 - Real.tanh c ^ 2)) * u := by
      have h1 : 1 - (1 - Real.tanh c ^ 2) = Real.tanh c ^ 2 := by ring
      rw [h1]
      positivity
    linarith

/-- Global convergence to the symmetric equilibrium in the subcritical regime: when $\lambda \ge 0$,
$\mu > 0$, $\theta \ge 0$, $\Delta > 0$, and either $\lambda\theta / (2\mu) \le 1$ or
$\Delta < \Delta_{\mathrm{cr}}$, every trajectory of `IsUpdatingQueueSol 2 lam μ θ Δ` converges
to $(\frac{\lambda / \mu}{2}, \frac{\lambda / \mu}{2})$ as $t \to \infty$. -/
theorem IsUpdatingQueueSol.tendsto_equilibrium_of_subcritical {lam μ θ Δ : ℝ}
    {q : ℝ → Fin 2 → ℝ} (hq : IsUpdatingQueueSol 2 lam μ θ Δ q)
    (hlam : 0 ≤ lam) (hμ : 0 < μ) (hθ : 0 ≤ θ) (hΔ : 0 < Δ)
    (hsub : lam * θ / (μ * (2 : ℕ)) ≤ 1 ∨
      (1 < lam * θ / (μ * (2 : ℕ)) ∧ Δ < criticalDelay lam μ θ 2)) :
    Tendsto q atTop (𝓝 (fun _ : Fin 2 ↦ (lam / μ) / 2)) := by
  have habs_mult : |transversalMultiplier lam μ θ Δ 2| < 1 := by
    rcases hsub with hle1 | ⟨hcrit, hΔ_lt⟩
    · exact abs_transversalMultiplier_lt_one_of_le_one hμ hΔ (by positivity) hle1
    · rw [abs_lt]
      refine ⟨(neg_one_lt_transversalMultiplier_iff hμ hcrit).mpr hΔ_lt, ?_⟩
      rw [transversalMultiplier_apply]
      have he_lt : Real.exp (-μ * Δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have hmul_pos : 0 < (lam * θ / (μ * (2 : ℕ))) * (1 - Real.exp (-μ * Δ)) :=
        mul_pos (by linarith) (by linarith)
      linarith
  set r : ℝ := max (|transversalMultiplier lam μ θ Δ 2|) (Real.exp (-μ * Δ))
  have hr_nn : 0 ≤ r := le_max_of_le_left (abs_nonneg _)
  have hr_lt : r < 1 :=
    max_lt habs_mult (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hcontract_nonneg : ∀ {d : ℝ}, 0 ≤ d → |twoQueueDiffStep lam μ θ Δ d| ≤ r * d := by
    intro d hd
    rw [twoQueueDiffStep_apply]
    have hu : 0 ≤ θ * d / 2 := by positivity
    have htanh_nn : 0 ≤ Real.tanh (θ * d / 2) := Real.tanh_nonneg hu
    have htanh_le : Real.tanh (θ * d / 2) ≤ θ * d / 2 := tanh_le_self_of_nonneg hu
    have hρ : 0 ≤ lam / μ := div_nonneg hlam hμ.le
    have hem : 0 ≤ 1 - Real.exp (-μ * Δ) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have hupper : d * Real.exp (-μ * Δ) -
        (lam / μ) * Real.tanh (θ * d / 2) * (1 - Real.exp (-μ * Δ)) ≤ r * d := by
      have hsub_nn : 0 ≤ (lam / μ) * Real.tanh (θ * d / 2) * (1 - Real.exp (-μ * Δ)) := by
        positivity
      have hexp_le_r : Real.exp (-μ * Δ) ≤ r := le_max_right _ _
      nlinarith
    have hlower : -(r * d) ≤ d * Real.exp (-μ * Δ) -
        (lam / μ) * Real.tanh (θ * d / 2) * (1 - Real.exp (-μ * Δ)) := by
      have hle_lin : (lam / μ) * Real.tanh (θ * d / 2) * (1 - Real.exp (-μ * Δ)) ≤
          (lam / μ) * (θ * d / 2) * (1 - Real.exp (-μ * Δ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htanh_le hρ) hem
      have hid : d * Real.exp (-μ * Δ) - (lam / μ) * (θ * d / 2) * (1 - Real.exp (-μ * Δ)) =
          transversalMultiplier lam μ θ Δ 2 * d := by
        rw [transversalMultiplier_apply]
        push_cast
        ring
      have hm_ge : -r ≤ transversalMultiplier lam μ θ Δ 2 := by
        have h1 : -|transversalMultiplier lam μ θ Δ 2| ≤ transversalMultiplier lam μ θ Δ 2 :=
          neg_abs_le _
        have h2 : |transversalMultiplier lam μ θ Δ 2| ≤ r := le_max_left _ _
        linarith
      nlinarith
    exact abs_le.mpr ⟨hlower, hupper⟩
  have hcontract : ∀ d : ℝ, |twoQueueDiffStep lam μ θ Δ d| ≤ r * |d| := by
    intro d
    rcases le_total 0 d with hd | hd
    · rw [abs_of_nonneg hd]
      exact hcontract_nonneg hd
    · have hnd : 0 ≤ -d := by linarith
      have h := hcontract_nonneg hnd
      rwa [twoQueueDiffStep_neg, abs_neg, ← abs_of_nonpos hd] at h
  have hgrid_diff_bound : ∀ k : ℕ,
      |q ((k : ℝ) * Δ) 0 - q ((k : ℝ) * Δ) 1| ≤ r ^ k * |q 0 0 - q 0 1| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hq.step_succ hμ.ne' hΔ k, updatingQueueStep_two_diff, pow_succ']
      calc |twoQueueDiffStep lam μ θ Δ (q ((k : ℝ) * Δ) 0 - q ((k : ℝ) * Δ) 1)|
        _ ≤ r * |q ((k : ℝ) * Δ) 0 - q ((k : ℝ) * Δ) 1| := hcontract _
        _ ≤ r * (r ^ k * |q 0 0 - q 0 1|) := mul_le_mul_of_nonneg_left ih hr_nn
        _ = r * r ^ k * |q 0 0 - q 0 1| := (mul_assoc _ _ _).symm
  have hgrid_diff_lim : Tendsto (fun k : ℕ ↦ q ((k : ℝ) * Δ) 0 - q ((k : ℝ) * Δ) 1)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const |q 0 0 - q 0 1|)
    simpa [Real.norm_eq_abs] using hgrid_diff_bound k
  have hgrid_sum_lim : Tendsto (fun k : ℕ ↦ q ((k : ℝ) * Δ) 0 + q ((k : ℝ) * Δ) 1)
      atTop (𝓝 (lam / μ)) := by
    simpa [Fin.sum_univ_two] using hq.tendsto_sum_grid_atTop hμ hΔ
  have hgrid_coord : ∀ i : Fin 2,
      Tendsto (fun k : ℕ ↦ q ((k : ℝ) * Δ) i) atTop (𝓝 ((lam / μ) / 2)) := by
    intro i
    fin_cases i
    · rw [Fin.zero_eta]
      have h := (hgrid_sum_lim.add hgrid_diff_lim).div_const 2
      rw [add_zero] at h
      exact h.congr fun k ↦ by ring
    · rw [Fin.mk_one]
      have h := (hgrid_sum_lim.sub hgrid_diff_lim).div_const 2
      rw [sub_zero] at h
      exact h.congr fun k ↦ by ring
  have hfloor_atTop : Tendsto (fun t : ℝ ↦ Int.toNat ⌊t / Δ⌋) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N₀
    refine ⟨(N₀ : ℝ) * Δ, fun t ht ↦ ?_⟩
    have ht_nn : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg N₀) hΔ.le).trans ht
    have hdiv : (N₀ : ℝ) ≤ t / Δ := (le_div_iff₀ hΔ).mpr ht
    have hfl : (N₀ : ℤ) ≤ ⌊t / Δ⌋ := Int.le_floor.mpr (by exact_mod_cast hdiv)
    have hfl_nn : 0 ≤ ⌊t / Δ⌋ := Int.floor_nonneg.mpr (div_nonneg ht_nn hΔ.le)
    omega
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have hleft_lim : Tendsto (fun t : ℝ ↦ q ((Int.toNat ⌊t / Δ⌋ : ℝ) * Δ) i)
      atTop (𝓝 ((lam / μ) / 2)) :=
    (hgrid_coord i).comp hfloor_atTop
  have hright_lim : Tendsto (fun t : ℝ ↦ q (((Int.toNat ⌊t / Δ⌋ + 1 : ℕ) : ℝ) * Δ) i)
      atTop (𝓝 ((lam / μ) / 2)) :=
    ((hgrid_coord i).comp (tendsto_add_atTop_nat 1)).comp hfloor_atTop
  have hmin_lim : Tendsto
      (fun t : ℝ ↦ min (q ((Int.toNat ⌊t / Δ⌋ : ℝ) * Δ) i)
        (q (((Int.toNat ⌊t / Δ⌋ + 1 : ℕ) : ℝ) * Δ) i))
      atTop (𝓝 ((lam / μ) / 2)) := by
    simpa using hleft_lim.min hright_lim
  have hmax_lim : Tendsto
      (fun t : ℝ ↦ max (q ((Int.toNat ⌊t / Δ⌋ : ℝ) * Δ) i)
        (q (((Int.toNat ⌊t / Δ⌋ + 1 : ℕ) : ℝ) * Δ) i))
      atTop (𝓝 ((lam / μ) / 2)) := by
    simpa using hleft_lim.max hright_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin_lim hmax_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (mem_Icc_min_max_endpoints hq hμ hΔ (Int.toNat ⌊t / Δ⌋)
      (Ico_subset_Icc_self (mem_Ico_natFloor hΔ ht)) i).1
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (mem_Icc_min_max_endpoints hq hμ hΔ (Int.toNat ⌊t / Δ⌋)
      (Ico_subset_Icc_self (mem_Ico_natFloor hΔ ht)) i).2

/-- Direct strict upper-bound comparison in the supercritical regime: for
$\lambda, \mu, \theta > 0$, $\lambda\theta / (2\mu) > 1$, and $\Delta > \Delta_{\mathrm{cr}}$, the
actual steady-state oscillation amplitude `twoQueueSteadyStateAmplitude` is strictly smaller than
the first-order Taylor approximation `linearApproxAmplitude`. -/
theorem twoQueueSteadyStateAmplitude_lt_linearApproxAmplitude {lam μ θ Δ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ)
    (hcrit : 1 < lam * θ / (μ * (2 : ℕ))) (hΔ : criticalDelay lam μ θ 2 < Δ) :
    twoQueueSteadyStateAmplitude lam μ θ Δ < linearApproxAmplitude lam μ θ Δ := by
  have hΔ0 : 0 < Δ := (criticalDelay_pos hμ hcrit).trans hΔ
  obtain ⟨_, hsolves⟩ := twoQueueSteadyStateMin_mem_and_solves hlam hμ hθ hΔ0
  rw [twoQueueStepMap_apply] at hsolves
  have hamp := twoQueueSteadyStateAmplitude_pos hlam hμ hθ hcrit hΔ
  rw [twoQueueSteadyStateAmplitude_def] at hamp ⊢
  exact amplitude_lt_linearApproxAmplitude hlam hμ hθ hΔ0 hamp hsolves

/-- Direct upper-bound comparison in the supercritical regime: for $\lambda, \mu, \theta > 0$,
$\lambda\theta / (2\mu) > 1$, and $\Delta > \Delta_{\mathrm{cr}}$, the first-order Taylor
approximation `linearApproxAmplitude` upper-bounds `twoQueueSteadyStateAmplitude`. -/
theorem twoQueueSteadyStateAmplitude_le_linearApproxAmplitude {lam μ θ Δ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ)
    (hcrit : 1 < lam * θ / (μ * (2 : ℕ))) (hΔ : criticalDelay lam μ θ 2 < Δ) :
    twoQueueSteadyStateAmplitude lam μ θ Δ ≤ linearApproxAmplitude lam μ θ Δ :=
  (twoQueueSteadyStateAmplitude_lt_linearApproxAmplitude hlam hμ hθ hcrit hΔ).le

end Papers.arxiv_2104_13350
