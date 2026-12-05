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

public import Papers.arxiv_2104_13350.EvenMultiQueue

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Odd-$N$ Asymmetric Cluster Reduction and Supercritical Oscillation Existence

Formalizes Section 3.2's $(\frac{N+1}{2}, \frac{N-1}{2})$ asymmetric two-cluster reduction and
supercritical periodic solution existence for an odd number of queues $N \ge 3$ in Philip Doldo and
Jamol Pender, *Queues with Updating Information: Finding the Amplitude of Oscillations*
(`arXiv:2104.13350v1`):

1. **Odd-$N$ four-equation system (``–``)**:
   canonical majority partition `oddMajorityFinset`, `IsOddFourEqSystem`, equivalence with
   `IsAlternatingStepPair` on two-cluster states, continuous-time cluster FDE lift
   `isUpdatingQueueSol_twoCluster_of_odd`, and weighted load conservation
   (``–``, `IsOddFourEqSystem.weighted_sum`).
2. **Reduced majority-cluster logit $g$ and two-equation system
   (``–``)**:
   `oddLogitG`, single-exponential form `oddLogitG_eq_two_div`, exact derivative `oddLogitGDeriv`
   (`hasDerivAt_oddLogitG`, `deriv_oddLogitG`), `IsOddTwoEqSystem`, and exact equivalence
   `isOddFourEqSystem_iff_isOddTwoEqSystem`.
3. **Supercritical existence (`exists_oddFourEqSystem_supercritical`,
   `exists_oddPeriodicSol_of_odd`)**:
   when $N \ge 3$, $\lambda\theta / (\mu N) > 1$, and $\Delta > \Delta_{\mathrm{cr}}$, there exists
   an asymmetric solution $(L_1, U_1, L_2, U_2)$ of `IsOddFourEqSystem` straddling $\rho / N$, and
   for odd $N \ge 3$ a corresponding nonnegative $2\Delta$-periodic trajectory of
   `IsUpdatingQueueSol N lam μ θ Δ`.

## Main declarations

- `Papers.arxiv_2104_13350.oddMajorityFinset`
- `Papers.arxiv_2104_13350.card_oddMajorityFinset`
- `Papers.arxiv_2104_13350.IsOddFourEqSystem`
- `Papers.arxiv_2104_13350.isAlternatingStepPair_twoClusterVec_odd_iff`
- `Papers.arxiv_2104_13350.isUpdatingQueueSol_twoCluster_of_odd`
- `Papers.arxiv_2104_13350.IsOddFourEqSystem.weighted_sum`
- `Papers.arxiv_2104_13350.oddLogitG`
- `Papers.arxiv_2104_13350.oddLogitG_eq_two_div`
- `Papers.arxiv_2104_13350.oddLogitG_pos`
- `Papers.arxiv_2104_13350.oddLogitG_lt_two_div`
- `Papers.arxiv_2104_13350.oddLogitG_equilibrium`
- `Papers.arxiv_2104_13350.oddLogitG_zero`
- `Papers.arxiv_2104_13350.oddLogitGDeriv`
- `Papers.arxiv_2104_13350.hasDerivAt_oddLogitG`
- `Papers.arxiv_2104_13350.deriv_oddLogitG`
- `Papers.arxiv_2104_13350.IsOddTwoEqSystem`
- `Papers.arxiv_2104_13350.isOddFourEqSystem_iff_isOddTwoEqSystem`
- `Papers.arxiv_2104_13350.oddClusterPeriodic_extrema_and_amplitude`
- `Papers.arxiv_2104_13350.exists_oddFourEqSystem_supercritical`
- `Papers.arxiv_2104_13350.exists_oddPeriodicSol_of_odd`

## Source correspondence

`deterministic_update_system.tex`, Section 3.2 (lines 995–1043):
- Odd-$N$ four-equation system ``–`` (lines 1012–1020).
- Weighted conservation laws ``–`` (lines 1022–1026).
- Reduced two-equation system ``–`` (lines 1037–1043).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Topology

namespace Papers.arxiv_2104_13350

/-- Canonical majority subset $\{0, \dots, m + 1\} \subseteq \mathrm{Fin}(2m + 3)$ of size
$m + 2$. -/
def oddMajorityFinset (m : ℕ) : Finset (Fin (2 * m + 3)) :=
  Finset.univ.filter (fun i ↦ i.1 < m + 2)

lemma oddMajorityFinset_def (m : ℕ) :
    oddMajorityFinset m = Finset.univ.filter (fun i ↦ i.1 < m + 2) := by rfl

/-- The canonical majority partition `oddMajorityFinset m` has cardinality $m + 2$. -/
@[simp]
theorem card_oddMajorityFinset (m : ℕ) : (oddMajorityFinset m).card = m + 2 := by
  rw [oddMajorityFinset_def]
  exact card_filter_val_lt (by omega)

/-- Coupled four-equation alternating fixed-point system for an odd-$N$ queueing network split
into clusters of sizes $(N + 1) / 2$ and $(N - 1) / 2$. -/
def IsOddFourEqSystem (N : ℕ) (lam μ θ Δ L₁ U₁ L₂ U₂ : ℝ) : Prop :=
  U₁ = L₁ * Real.exp (-μ * Δ) + (lam / μ) * (Real.exp (-θ * L₁) /
    ((((N : ℝ) + 1) / 2) * Real.exp (-θ * L₁) + (((N : ℝ) - 1) / 2) * Real.exp (-θ * U₂))) *
      (1 - Real.exp (-μ * Δ)) ∧
  L₁ = U₁ * Real.exp (-μ * Δ) + (lam / μ) * (Real.exp (-θ * U₁) /
    ((((N : ℝ) + 1) / 2) * Real.exp (-θ * U₁) + (((N : ℝ) - 1) / 2) * Real.exp (-θ * L₂))) *
      (1 - Real.exp (-μ * Δ)) ∧
  U₂ = L₂ * Real.exp (-μ * Δ) + (lam / μ) * (Real.exp (-θ * L₂) /
    ((((N : ℝ) - 1) / 2) * Real.exp (-θ * L₂) + (((N : ℝ) + 1) / 2) * Real.exp (-θ * U₁))) *
      (1 - Real.exp (-μ * Δ)) ∧
  L₂ = U₂ * Real.exp (-μ * Δ) + (lam / μ) * (Real.exp (-θ * U₂) /
    ((((N : ℝ) - 1) / 2) * Real.exp (-θ * U₂) + (((N : ℝ) + 1) / 2) * Real.exp (-θ * L₁))) *
      (1 - Real.exp (-μ * Δ))

lemma isOddFourEqSystem_def (N : ℕ) (lam μ θ Δ L₁ U₁ L₂ U₂ : ℝ) :
    IsOddFourEqSystem N lam μ θ Δ L₁ U₁ L₂ U₂ =
      (U₁ = L₁ * Real.exp (-μ * Δ) + (lam / μ) * (Real.exp (-θ * L₁) /
        ((((N : ℝ) + 1) / 2) * Real.exp (-θ * L₁) + (((N : ℝ) - 1) / 2) * Real.exp (-θ * U₂))) *
          (1 - Real.exp (-μ * Δ)) ∧
      L₁ = U₁ * Real.exp (-μ * Δ) + (lam / μ) * (Real.exp (-θ * U₁) /
        ((((N : ℝ) + 1) / 2) * Real.exp (-θ * U₁) + (((N : ℝ) - 1) / 2) * Real.exp (-θ * L₂))) *
          (1 - Real.exp (-μ * Δ)) ∧
      U₂ = L₂ * Real.exp (-μ * Δ) + (lam / μ) * (Real.exp (-θ * L₂) /
        ((((N : ℝ) - 1) / 2) * Real.exp (-θ * L₂) + (((N : ℝ) + 1) / 2) * Real.exp (-θ * U₁))) *
          (1 - Real.exp (-μ * Δ)) ∧
      L₂ = U₂ * Real.exp (-μ * Δ) + (lam / μ) * (Real.exp (-θ * U₂) /
        ((((N : ℝ) - 1) / 2) * Real.exp (-θ * U₂) + (((N : ℝ) + 1) / 2) * Real.exp (-θ * L₁))) *
          (1 - Real.exp (-μ * Δ))) := by rfl

@[simp, grind =]
lemma isOddFourEqSystem_iff {N : ℕ} {lam μ θ Δ L₁ U₁ L₂ U₂ : ℝ} :
    IsOddFourEqSystem N lam μ θ Δ L₁ U₁ L₂ U₂ ↔
      U₁ = L₁ * Real.exp (-μ * Δ) + (lam / μ) * (Real.exp (-θ * L₁) /
        ((((N : ℝ) + 1) / 2) * Real.exp (-θ * L₁) + (((N : ℝ) - 1) / 2) * Real.exp (-θ * U₂))) *
          (1 - Real.exp (-μ * Δ)) ∧
      L₁ = U₁ * Real.exp (-μ * Δ) + (lam / μ) * (Real.exp (-θ * U₁) /
        ((((N : ℝ) + 1) / 2) * Real.exp (-θ * U₁) + (((N : ℝ) - 1) / 2) * Real.exp (-θ * L₂))) *
          (1 - Real.exp (-μ * Δ)) ∧
      U₂ = L₂ * Real.exp (-μ * Δ) + (lam / μ) * (Real.exp (-θ * L₂) /
        ((((N : ℝ) - 1) / 2) * Real.exp (-θ * L₂) + (((N : ℝ) + 1) / 2) * Real.exp (-θ * U₁))) *
          (1 - Real.exp (-μ * Δ)) ∧
      L₂ = U₂ * Real.exp (-μ * Δ) + (lam / μ) * (Real.exp (-θ * U₂) /
        ((((N : ℝ) - 1) / 2) * Real.exp (-θ * U₂) + (((N : ℝ) + 1) / 2) * Real.exp (-θ * L₁))) *
          (1 - Real.exp (-μ * Δ)) := by rfl

private lemma logitChoice_twoClusterVec_odd {N : ℕ} {S : Finset (Fin N)}
    (hS : 2 * S.card = N + 1) (θ u v : ℝ) (i : Fin N) :
    logitChoice θ (twoClusterVec S u v) i =
      if i ∈ S then Real.exp (-θ * u) /
        ((((N : ℝ) + 1) / 2) * Real.exp (-θ * u) + (((N : ℝ) - 1) / 2) * Real.exp (-θ * v))
      else Real.exp (-θ * v) /
        ((((N : ℝ) - 1) / 2) * Real.exp (-θ * v) + (((N : ℝ) + 1) / 2) * Real.exp (-θ * u)) := by
  rw [logitChoice_apply, sum_comp_twoClusterVec S u v (fun x ↦ Real.exp (-θ * x))]
  have hScard : (S.card : ℝ) = ((N : ℝ) + 1) / 2 := by
    linarith [show (2 : ℝ) * (S.card : ℝ) = (N : ℝ) + 1 by exact_mod_cast hS]
  rw [hScard]
  by_cases hi : i ∈ S
  · rw [twoClusterVec_of_mem hi]; simp only [hi, ↓reduceIte]; ring_nf
  · rw [twoClusterVec_of_notMem hi]; simp only [hi, ↓reduceIte]; ring_nf

private lemma updatingQueueStep_twoClusterVec_odd {N : ℕ} {S : Finset (Fin N)}
    (hS : 2 * S.card = N + 1) (lam μ θ Δ u v : ℝ) :
    updatingQueueStep lam μ θ Δ (twoClusterVec S u v) =
      twoClusterVec S
        (u * Real.exp (-μ * Δ) + (lam / μ) * (Real.exp (-θ * u) /
          ((((N : ℝ) + 1) / 2) * Real.exp (-θ * u) + (((N : ℝ) - 1) / 2) * Real.exp (-θ * v))) *
            (1 - Real.exp (-μ * Δ)))
        (v * Real.exp (-μ * Δ) + (lam / μ) * (Real.exp (-θ * v) /
          ((((N : ℝ) - 1) / 2) * Real.exp (-θ * v) + (((N : ℝ) + 1) / 2) * Real.exp (-θ * u))) *
            (1 - Real.exp (-μ * Δ))) := by
  ext i; rw [updatingQueueStep_apply, logitChoice_twoClusterVec_odd hS]
  by_cases hi : i ∈ S <;> simp [hi]

/-- For $N \ge 3$ and $2|S| = N + 1$, the out-of-phase two-cluster pair
`(twoClusterVec S L₁ U₂, twoClusterVec S U₁ L₂)` solves `IsAlternatingStepPair` iff
`(L₁, U₁, L₂, U₂)` solves `IsOddFourEqSystem`. -/
theorem isAlternatingStepPair_twoClusterVec_odd_iff {N : ℕ} (hN : 3 ≤ N)
    {S : Finset (Fin N)} (hS : 2 * S.card = N + 1) {lam μ θ Δ L₁ U₁ L₂ U₂ : ℝ} :
    IsAlternatingStepPair lam μ θ Δ (twoClusterVec S L₁ U₂) (twoClusterVec S U₁ L₂) ↔
      IsOddFourEqSystem N lam μ θ Δ L₁ U₁ L₂ U₂ := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSc_ne : Sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.card_eq_zero, Finset.card_compl,
      Fintype.card_fin]; omega
  rw [isAlternatingStepPair_iff, updatingQueueStep_twoClusterVec_odd hS,
    updatingQueueStep_twoClusterVec_odd hS, twoClusterVec_eq_iff hS_ne hSc_ne,
    twoClusterVec_eq_iff hS_ne hSc_ne, isOddFourEqSystem_iff]
  tauto

/-- Continuous-time lift for the odd-$N$ $(\frac{N+1}{2}, \frac{N-1}{2})$ partition ($2|S| = N+1$):
solutions $(q_1, q_2)$ of the coupled cluster FDEs lift via `twoClusterVec S` to
`IsUpdatingQueueSol`. -/
theorem isUpdatingQueueSol_twoCluster_of_odd {N : ℕ} {S : Finset (Fin N)}
    (hS : 2 * S.card = N + 1) {lam μ θ Δ : ℝ} {q₁ q₂ : ℝ → ℝ}
    (hq₁_cont : ContinuousOn q₁ (Ici (0 : ℝ))) (hq₂_cont : ContinuousOn q₂ (Ici (0 : ℝ)))
    (hq₁_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt q₁
      (lam * (Real.exp (-θ * q₁ (updateTime Δ t)) /
        ((((N : ℝ) + 1) / 2) * Real.exp (-θ * q₁ (updateTime Δ t)) +
          (((N : ℝ) - 1) / 2) * Real.exp (-θ * q₂ (updateTime Δ t)))) - μ * q₁ t) (Ici t) t)
    (hq₂_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt q₂
      (lam * (Real.exp (-θ * q₂ (updateTime Δ t)) /
        ((((N : ℝ) - 1) / 2) * Real.exp (-θ * q₂ (updateTime Δ t)) +
          (((N : ℝ) + 1) / 2) * Real.exp (-θ * q₁ (updateTime Δ t)))) - μ * q₂ t) (Ici t) t) :
    IsUpdatingQueueSol N lam μ θ Δ (fun t ↦ twoClusterVec S (q₁ t) (q₂ t)) := by
  rw [isUpdatingQueueSol_iff]
  refine ⟨continuousOn_pi.mpr fun i ↦ by by_cases hi : i ∈ S <;> simpa [hi], fun t ht i ↦ ?_⟩
  have hlogit := logitChoice_twoClusterVec_odd hS θ
    (q₁ (updateTime Δ t)) (q₂ (updateTime Δ t)) i
  by_cases hi : i ∈ S
  · refine ((hq₁_deriv t ht).congr (fun s _ ↦ by simp [hi]) (by simp [hi])).congr_deriv ?_
    rw [twoClusterVec_of_mem hi, hlogit]; simp only [hi, ↓reduceIte]
  · refine ((hq₂_deriv t ht).congr (fun s _ ↦ by simp [hi]) (by simp [hi])).congr_deriv ?_
    rw [twoClusterVec_of_notMem hi, hlogit]; simp only [hi, ↓reduceIte]

private lemma weighted_logit_sum {m₁ m₂ θ x y : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 ≤ m₂) :
    m₁ * (Real.exp (-θ * x) / (m₁ * Real.exp (-θ * x) + m₂ * Real.exp (-θ * y))) +
      m₂ * (Real.exp (-θ * y) / (m₂ * Real.exp (-θ * y) + m₁ * Real.exp (-θ * x))) = 1 := by
  have hD : m₁ * Real.exp (-θ * x) + m₂ * Real.exp (-θ * y) ≠ 0 := by
    linarith [mul_pos hm₁ (Real.exp_pos (-θ * x)), mul_nonneg hm₂ (Real.exp_nonneg (-θ * y))]
  rw [add_comm (m₂ * Real.exp (-θ * y)), ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_self hD]

private lemma weighted_step_sub_rho {m₁ m₂ a ρ θ x₁ y₁ x₂ y₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 ≤ m₂)
    (hx₂ : x₂ = x₁ * a + ρ * (Real.exp (-θ * x₁) /
      (m₁ * Real.exp (-θ * x₁) + m₂ * Real.exp (-θ * y₁))) * (1 - a))
    (hy₂ : y₂ = y₁ * a + ρ * (Real.exp (-θ * y₁) /
      (m₂ * Real.exp (-θ * y₁) + m₁ * Real.exp (-θ * x₁))) * (1 - a)) :
    (m₁ * x₂ + m₂ * y₂) - ρ = a * ((m₁ * x₁ + m₂ * y₁) - ρ) := by
  have hp := weighted_logit_sum (θ := θ) (x := x₁) (y := y₁) hm₁ hm₂
  linear_combination m₁ * hx₂ + m₂ * hy₂ + ρ * (1 - a) * hp

/-- Weighted queue-length conservation for `IsOddFourEqSystem` ($N \ge 1$, $\mu \neq 0$,
$\Delta \neq 0$): both $\frac{N+1}{2} U_1 + \frac{N-1}{2} L_2$ and
$\frac{N+1}{2} L_1 + \frac{N-1}{2} U_2$ equal $\lambda / \mu$. -/
theorem IsOddFourEqSystem.weighted_sum {N : ℕ} (hN : 1 ≤ N) {lam μ θ Δ L₁ U₁ L₂ U₂ : ℝ}
    (hsys : IsOddFourEqSystem N lam μ θ Δ L₁ U₁ L₂ U₂) (hμ : μ ≠ 0) (hΔ : Δ ≠ 0) :
    (((N : ℝ) + 1) / 2) * U₁ + (((N : ℝ) - 1) / 2) * L₂ = lam / μ ∧
      (((N : ℝ) + 1) / 2) * L₁ + (((N : ℝ) - 1) / 2) * U₂ = lam / μ := by
  rcases isOddFourEqSystem_iff.mp hsys with ⟨hU₁, hL₁, hU₂, hL₂⟩
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hs1 := weighted_step_sub_rho (by linarith) (by linarith) hU₁ hL₂
  have hs2 := weighted_step_sub_rho (by linarith) (by linarith) hL₁ hU₂
  have hexp_sq : Real.exp (-μ * Δ) ^ 2 ≠ 1 := by
    intro hsq
    have heq1 : Real.exp (-μ * Δ) = 1 := by nlinarith [Real.exp_pos (-μ * Δ)]
    rw [Real.exp_eq_one_iff] at heq1
    exact mul_ne_zero (neg_ne_zero.mpr hμ) hΔ heq1
  have hiter : (1 - Real.exp (-μ * Δ) ^ 2) *
      (((((N : ℝ) + 1) / 2) * U₁ + (((N : ℝ) - 1) / 2) * L₂) - lam / μ) = 0 := by
    linear_combination hs1 + Real.exp (-μ * Δ) * hs2
  have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hiter).resolve_left
    (sub_ne_zero.mpr hexp_sq.symm))
  rw [h1, sub_self, mul_zero, sub_eq_zero] at hs2
  exact ⟨h1, hs2⟩

/-- Reduced majority-cluster logit choice function $g(x)$ for the odd-$N$ queueing system. -/
noncomputable def oddLogitG (N : ℕ) (ρ θ x : ℝ) : ℝ :=
  Real.exp (-θ * x) / ((((N : ℝ) + 1) / 2) * Real.exp (-θ * x) +
    (((N : ℝ) - 1) / 2) * Real.exp (-2 * ρ * θ / ((N : ℝ) - 1)) *
      Real.exp (θ * (((N : ℝ) + 1) / ((N : ℝ) - 1)) * x))

lemma oddLogitG_def (N : ℕ) (ρ θ x : ℝ) :
    oddLogitG N ρ θ x = Real.exp (-θ * x) / ((((N : ℝ) + 1) / 2) * Real.exp (-θ * x) +
      (((N : ℝ) - 1) / 2) * Real.exp (-2 * ρ * θ / ((N : ℝ) - 1)) *
        Real.exp (θ * (((N : ℝ) + 1) / ((N : ℝ) - 1)) * x)) := by rfl

private lemma oddLogitG_exp_term_pos {N : ℕ} (hN : 1 < N) (ρ θ x : ℝ) :
    0 < ((N : ℝ) - 1) *
      Real.exp ((2 * (N : ℝ) * θ / ((N : ℝ) - 1)) * (x - ρ / (N : ℝ))) :=
  mul_pos (by linarith [(Nat.one_lt_cast (α := ℝ)).mpr hN]) (Real.exp_pos _)

/-- Single-exponential form of `oddLogitG` for $N > 1$. -/
theorem oddLogitG_eq_two_div {N : ℕ} (hN : 1 < N) (ρ θ x : ℝ) :
    oddLogitG N ρ θ x = 2 / (((N : ℝ) + 1) +
      ((N : ℝ) - 1) * Real.exp ((2 * (N : ℝ) * θ / ((N : ℝ) - 1)) * (x - ρ / (N : ℝ)))) := by
  have hN_gt : (1 : ℝ) < N := (Nat.one_lt_cast (α := ℝ)).mpr hN
  have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN_ne : (N : ℝ) ≠ 0 := by linarith
  rw [oddLogitG_def, mul_assoc (((N : ℝ) - 1) / 2), show
    Real.exp (-2 * ρ * θ / ((N : ℝ) - 1)) *
      Real.exp (θ * (((N : ℝ) + 1) / ((N : ℝ) - 1)) * x) =
    Real.exp (-θ * x) * Real.exp ((2 * (N : ℝ) * θ / ((N : ℝ) - 1)) * (x - ρ / (N : ℝ))) by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hNm1_ne, hN_ne]; ring]
  have hbig_ne : ((N : ℝ) + 1) + ((N : ℝ) - 1) *
      Real.exp ((2 * (N : ℝ) * θ / ((N : ℝ) - 1)) * (x - ρ / (N : ℝ))) ≠ 0 := by
    linarith [oddLogitG_exp_term_pos hN ρ θ x]
  field_simp [Real.exp_ne_zero (-θ * x), hbig_ne]

/-- For $N > 1$, `oddLogitG` is strictly positive everywhere. -/
theorem oddLogitG_pos {N : ℕ} (hN : 1 < N) (ρ θ x : ℝ) : 0 < oddLogitG N ρ θ x := by
  rw [oddLogitG_eq_two_div hN]
  exact div_pos two_pos
    (by linarith [(Nat.one_lt_cast (α := ℝ)).mpr hN, oddLogitG_exp_term_pos hN ρ θ x])

/-- For $N > 1$, `oddLogitG` is strictly bounded above by $2 / (N + 1)$. -/
theorem oddLogitG_lt_two_div {N : ℕ} (hN : 1 < N) (ρ θ x : ℝ) :
    oddLogitG N ρ θ x < 2 / ((N : ℝ) + 1) := by
  have hN_gt : (1 : ℝ) < N := (Nat.one_lt_cast (α := ℝ)).mpr hN
  rw [oddLogitG_eq_two_div hN]
  exact div_lt_div_of_pos_left two_pos (by linarith)
    (by linarith [oddLogitG_exp_term_pos hN ρ θ x])

/-- At the symmetric equilibrium $x = \rho / N$ ($N > 1$), `oddLogitG` evaluates to $1 / N$. -/
theorem oddLogitG_equilibrium {N : ℕ} (hN : 1 < N) (ρ θ : ℝ) :
    oddLogitG N ρ θ (ρ / (N : ℝ)) = 1 / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [oddLogitG_eq_two_div hN, sub_self, mul_zero, Real.exp_zero, mul_one]
  field_simp [hN_ne]; ring

/-- Evaluation of `oddLogitG` at $x = 0$. -/
@[simp, grind =]
theorem oddLogitG_zero (N : ℕ) (ρ θ : ℝ) :
    oddLogitG N ρ θ 0 =
      2 / (((N : ℝ) + 1) + ((N : ℝ) - 1) * Real.exp (-2 * ρ * θ / ((N : ℝ) - 1))) := by
  rw [oddLogitG_def, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one,
    show ((N : ℝ) + 1) / 2 + ((N : ℝ) - 1) / 2 * Real.exp (-2 * ρ * θ / ((N : ℝ) - 1)) =
      (((N : ℝ) + 1) + ((N : ℝ) - 1) * Real.exp (-2 * ρ * θ / ((N : ℝ) - 1))) / 2 by ring,
    div_div_eq_mul_div, one_mul]

/-- Exact derivative function of `oddLogitG`. -/
noncomputable def oddLogitGDeriv (N : ℕ) (ρ θ x : ℝ) : ℝ :=
  -4 * (N : ℝ) * θ * Real.exp ((2 * (N : ℝ) * θ / ((N : ℝ) - 1)) * (x - ρ / (N : ℝ))) /
    (((N : ℝ) + 1) + ((N : ℝ) - 1) *
      Real.exp ((2 * (N : ℝ) * θ / ((N : ℝ) - 1)) * (x - ρ / (N : ℝ)))) ^ 2

lemma oddLogitGDeriv_def (N : ℕ) (ρ θ x : ℝ) :
    oddLogitGDeriv N ρ θ x =
      -4 * (N : ℝ) * θ * Real.exp ((2 * (N : ℝ) * θ / ((N : ℝ) - 1)) * (x - ρ / (N : ℝ))) /
        (((N : ℝ) + 1) + ((N : ℝ) - 1) *
          Real.exp ((2 * (N : ℝ) * θ / ((N : ℝ) - 1)) * (x - ρ / (N : ℝ)))) ^ 2 := by rfl

/-- For $N > 1$, `oddLogitG N ρ θ` has exact derivative `oddLogitGDeriv N ρ θ x` at every $x$. -/
theorem hasDerivAt_oddLogitG {N : ℕ} (hN : 1 < N) (ρ θ x : ℝ) :
    HasDerivAt (oddLogitG N ρ θ) (oddLogitGDeriv N ρ θ x) x := by
  have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by linarith [(Nat.one_lt_cast (α := ℝ)).mpr hN]
  set c : ℝ := 2 * (N : ℝ) * θ / ((N : ℝ) - 1)
  rw [show oddLogitG N ρ θ = fun y ↦ 2 *
    (((N : ℝ) + 1) + ((N : ℝ) - 1) * Real.exp (c * (y - ρ / (N : ℝ))))⁻¹ by
    ext y; rw [oddLogitG_eq_two_div hN, div_eq_mul_inv]]
  have hin : HasDerivAt (fun y : ℝ ↦ c * (y - ρ / (N : ℝ))) c x := by
    simpa [mul_one] using ((hasDerivAt_id x).sub_const (ρ / (N : ℝ))).const_mul c
  have hden : HasDerivAt
      (fun y : ℝ ↦ ((N : ℝ) + 1) + ((N : ℝ) - 1) * Real.exp (c * (y - ρ / (N : ℝ))))
      (((N : ℝ) - 1) * (Real.exp (c * (x - ρ / (N : ℝ))) * c)) x := by
    simpa using (hin.exp.const_mul ((N : ℝ) - 1)).const_add ((N : ℝ) + 1)
  have hden_pos : 0 < ((N : ℝ) + 1) + ((N : ℝ) - 1) * Real.exp (c * (x - ρ / (N : ℝ))) := by
    linarith [(Nat.one_lt_cast (α := ℝ)).mpr hN, oddLogitG_exp_term_pos hN ρ θ x]
  convert (hden.inv hden_pos.ne').const_mul 2 using 1
  rw [oddLogitGDeriv_def, show ((N : ℝ) - 1) * (Real.exp (c * (x - ρ / (N : ℝ))) * c) =
    (((N : ℝ) - 1) * c) * Real.exp (c * (x - ρ / (N : ℝ))) by ring, mul_div_cancel₀ _ hNm1_ne]
  dsimp [c]; ring

/-- Pointwise evaluation of `deriv (oddLogitG N ρ θ)` for $N > 1$. -/
@[simp]
theorem deriv_oddLogitG {N : ℕ} (hN : 1 < N) (ρ θ x : ℝ) :
    deriv (oddLogitG N ρ θ) x = oddLogitGDeriv N ρ θ x :=
  (hasDerivAt_oddLogitG hN ρ θ x).deriv

/-- Reduced two-equation alternating system for the majority-cluster extrema $(L_1, U_1)$ in the
odd-$N$ queueing model. -/
def IsOddTwoEqSystem (N : ℕ) (lam μ θ Δ L₁ U₁ : ℝ) : Prop :=
  U₁ = Real.exp (-μ * Δ) * L₁ +
      (lam / μ) * (1 - Real.exp (-μ * Δ)) * oddLogitG N (lam / μ) θ L₁ ∧
    L₁ = Real.exp (-μ * Δ) * U₁ +
      (lam / μ) * (1 - Real.exp (-μ * Δ)) * oddLogitG N (lam / μ) θ U₁

lemma isOddTwoEqSystem_def (N : ℕ) (lam μ θ Δ L₁ U₁ : ℝ) :
    IsOddTwoEqSystem N lam μ θ Δ L₁ U₁ =
      (U₁ = Real.exp (-μ * Δ) * L₁ +
          (lam / μ) * (1 - Real.exp (-μ * Δ)) * oddLogitG N (lam / μ) θ L₁ ∧
        L₁ = Real.exp (-μ * Δ) * U₁ +
          (lam / μ) * (1 - Real.exp (-μ * Δ)) * oddLogitG N (lam / μ) θ U₁) := by rfl

@[simp, grind =]
lemma isOddTwoEqSystem_iff {N : ℕ} {lam μ θ Δ L₁ U₁ : ℝ} :
    IsOddTwoEqSystem N lam μ θ Δ L₁ U₁ ↔
      U₁ = Real.exp (-μ * Δ) * L₁ +
          (lam / μ) * (1 - Real.exp (-μ * Δ)) * oddLogitG N (lam / μ) θ L₁ ∧
        L₁ = Real.exp (-μ * Δ) * U₁ +
          (lam / μ) * (1 - Real.exp (-μ * Δ)) * oddLogitG N (lam / μ) θ U₁ := by rfl

private lemma oddLogitG_of_weighted_sum {N : ℕ} (hN : 1 < N) {ρ θ x y : ℝ}
    (hsum : (((N : ℝ) + 1) / 2) * x + (((N : ℝ) - 1) / 2) * y = ρ) :
    Real.exp (-θ * x) /
        ((((N : ℝ) + 1) / 2) * Real.exp (-θ * x) + (((N : ℝ) - 1) / 2) * Real.exp (-θ * y)) =
      oddLogitG N ρ θ x := by
  have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by linarith [(Nat.one_lt_cast (α := ℝ)).mpr hN]
  have hy : y = 2 * ρ / ((N : ℝ) - 1) - (((N : ℝ) + 1) / ((N : ℝ) - 1)) * x := by
    field_simp [hNm1_ne]; linarith
  rw [oddLogitG_def, hy, show
    Real.exp (-θ * (2 * ρ / ((N : ℝ) - 1) - (((N : ℝ) + 1) / ((N : ℝ) - 1)) * x)) =
      Real.exp (-2 * ρ * θ / ((N : ℝ) - 1)) *
        Real.exp (θ * (((N : ℝ) + 1) / ((N : ℝ) - 1)) * x) by
      rw [← Real.exp_add]; congr 1; field_simp [hNm1_ne]; ring]; ring

private lemma recover_minority_step {m₁ m₂ ρ a x₁ y₁ x₂ y₂ p q : ℝ} (hm₂ : m₂ ≠ 0)
    (hc1 : m₁ * y₁ + m₂ * x₂ = ρ) (hc2 : m₁ * x₁ + m₂ * y₂ = ρ)
    (hU : y₁ = a * x₁ + ρ * (1 - a) * p) (hp : m₁ * p + m₂ * q = 1) :
    x₂ = y₂ * a + ρ * q * (1 - a) := by
  have hsc : m₂ * (x₂ - (y₂ * a + ρ * q * (1 - a))) = 0 := by
    linear_combination hc1 - a * hc2 - m₁ * hU - ρ * (1 - a) * hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsc).resolve_left hm₂)

/-- Exact equivalence ($N > 1$, $\mu \neq 0$, $\Delta \neq 0$) between `IsOddFourEqSystem` and
`IsOddTwoEqSystem` paired with the two weighted conservation equations. -/
theorem isOddFourEqSystem_iff_isOddTwoEqSystem {N : ℕ} (hN : 1 < N)
    {lam μ θ Δ L₁ U₁ L₂ U₂ : ℝ} (hμ : μ ≠ 0) (hΔ : Δ ≠ 0) :
    IsOddFourEqSystem N lam μ θ Δ L₁ U₁ L₂ U₂ ↔
      IsOddTwoEqSystem N lam μ θ Δ L₁ U₁ ∧
        (((N : ℝ) + 1) / 2) * U₁ + (((N : ℝ) - 1) / 2) * L₂ = lam / μ ∧
        (((N : ℝ) + 1) / 2) * L₁ + (((N : ℝ) - 1) / 2) * U₂ = lam / μ := by
  have hN_gt : (1 : ℝ) < N := (Nat.one_lt_cast (α := ℝ)).mpr hN
  have hm₁_pos : 0 < ((N : ℝ) + 1) / 2 := by linarith
  have hm₂_pos : 0 < ((N : ℝ) - 1) / 2 := by linarith
  constructor
  · intro hsys
    obtain ⟨hc1, hc2⟩ := hsys.weighted_sum (by omega) hμ hΔ
    rcases isOddFourEqSystem_iff.mp hsys with ⟨hU₁, hL₁, -, -⟩
    rw [oddLogitG_of_weighted_sum hN hc2] at hU₁; rw [oddLogitG_of_weighted_sum hN hc1] at hL₁
    exact ⟨isOddTwoEqSystem_iff.mpr ⟨by linarith, by linarith⟩, hc1, hc2⟩
  · rintro ⟨htwo, hc1, hc2⟩
    rcases isOddTwoEqSystem_iff.mp htwo with ⟨hU₁_g, hL₁_g⟩
    rw [← oddLogitG_of_weighted_sum hN hc2] at hU₁_g
    rw [← oddLogitG_of_weighted_sum hN hc1] at hL₁_g
    exact isOddFourEqSystem_iff.mpr ⟨by linarith, by linarith,
      recover_minority_step hm₂_pos.ne' hc2 hc1 hL₁_g (weighted_logit_sum hm₁_pos hm₂_pos.le),
      recover_minority_step hm₂_pos.ne' hc1 hc2 hU₁_g (weighted_logit_sum hm₁_pos hm₂_pos.le)⟩

private lemma strictAnti_oddLogitG {N : ℕ} (hN : 1 < N) (ρ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    StrictAnti (oddLogitG N ρ θ) := fun x y hxy ↦ by
  have hNm1 : 0 < (N : ℝ) - 1 := by linarith [(Nat.one_lt_cast (α := ℝ)).mpr hN]
  rw [oddLogitG_eq_two_div hN, oddLogitG_eq_two_div hN]
  have hc_pos : 0 < 2 * (N : ℝ) * θ / ((N : ℝ) - 1) := div_pos (by positivity) hNm1
  have hexp_lt : Real.exp ((2 * (N : ℝ) * θ / ((N : ℝ) - 1)) * (x - ρ / (N : ℝ))) <
      Real.exp ((2 * (N : ℝ) * θ / ((N : ℝ) - 1)) * (y - ρ / (N : ℝ))) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) hc_pos)
  exact div_lt_div_of_pos_left two_pos (by linarith [oddLogitG_exp_term_pos hN ρ θ x])
    (by linarith [mul_lt_mul_of_pos_left hexp_lt hNm1])

private lemma lt_of_weighted_avg {m₁ m₂ x y s : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hc : m₁ * x + m₂ * y = (m₁ + m₂) * s) (hx : s < x) : y < s := by nlinarith

private lemma gt_of_weighted_avg {m₁ m₂ x y s : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hc : m₁ * x + m₂ * y = (m₁ + m₂) * s) (hx : x < s) : s < y := by nlinarith

/-- Supercritical existence for the odd-$N$ four-equation system: for $N \ge 3$,
$\lambda, \mu, \theta > 0$, $\lambda\theta / (\mu N) > 1$, and $\Delta > \Delta_{\mathrm{cr}}$,
there exists a solution $(L_1, U_1, L_2, U_2)$ of `IsOddFourEqSystem` with
$0 < L_1 < \frac{\lambda/\mu}{N} < U_1$ and $0 < L_2 < \frac{\lambda/\mu}{N} < U_2$. -/
theorem exists_oddFourEqSystem_supercritical {N : ℕ} (hN : 3 ≤ N)
    {lam μ θ Δ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ)
    (hcrit : 1 < lam * θ / (μ * (N : ℝ))) (hΔ : criticalDelay lam μ θ N < Δ) :
    ∃ L₁ U₁ L₂ U₂ : ℝ, IsOddFourEqSystem N lam μ θ Δ L₁ U₁ L₂ U₂ ∧
      0 < L₁ ∧ L₁ < (lam / μ) / (N : ℝ) ∧ (lam / μ) / (N : ℝ) < U₁ ∧
      0 < L₂ ∧ L₂ < (lam / μ) / (N : ℝ) ∧ (lam / μ) / (N : ℝ) < U₂ := by
  have hN1 : 1 < N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_gt1 : (1 : ℝ) < N := (Nat.one_lt_cast (α := ℝ)).mpr hN1
  have hΔ_pos : 0 < Δ := (criticalDelay_pos hμ hcrit).trans hΔ
  set ρ : ℝ := lam / μ; have hρ_pos : 0 < ρ := div_pos hlam hμ
  set xstar : ℝ := ρ / (N : ℝ); have hxstar_pos : 0 < xstar := div_pos hρ_pos hN_pos
  set a : ℝ := Real.exp (-μ * Δ); have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt1 : a < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  set b : ℝ := ρ * (1 - a); have hb_pos : 0 < b := mul_pos hρ_pos (sub_pos.mpr ha_lt1)
  let F : ℝ → ℝ := fun x ↦ a * x + b * oddLogitG N ρ θ x
  let H : ℝ → ℝ := fun x ↦ F (F x) - x
  have hF_eq : F xstar = xstar := by dsimp [F, b, xstar]; rw [oddLogitG_equilibrium hN1]; ring
  have hH_eq : H xstar = 0 := by dsimp [H]; rw [hF_eq, hF_eq, sub_self]
  have hF0_pos : 0 < F 0 := by dsimp [F]; linarith [mul_pos hb_pos (oddLogitG_pos hN1 ρ θ 0)]
  have hH0_pos : 0 < H 0 := by
    dsimp [H, F]; linarith [mul_pos ha_pos hF0_pos, mul_pos hb_pos (oddLogitG_pos hN1 ρ θ (F 0))]
  have hF_gt_of_lt : ∀ x < xstar, x < F x := fun x hx ↦ by
    have hg_gt : 1 / (N : ℝ) < oddLogitG N ρ θ x := by
      rw [← oddLogitG_equilibrium hN1 ρ θ]; exact strictAnti_oddLogitG hN1 ρ hθ hx
    have hρg : xstar < ρ * oddLogitG N ρ θ x := by
      dsimp [xstar]; rw [div_eq_mul_one_div]; exact mul_lt_mul_of_pos_left hg_gt hρ_pos
    have hdiff : F x - x = (1 - a) * (ρ * oddLogitG N ρ θ x - x) := by dsimp [F, b]; ring
    nlinarith
  have hderiv_F : HasDerivAt F (transversalMultiplier lam μ θ Δ N) xstar := by
    have hd1 : HasDerivAt (fun x ↦ a * x) a xstar := by
      simpa [mul_one] using (hasDerivAt_id xstar).const_mul a
    refine (hd1.add ((hasDerivAt_oddLogitG hN1 ρ θ xstar).const_mul b)).congr_deriv ?_
    rw [transversalMultiplier_apply, oddLogitGDeriv_def]; dsimp [xstar, a, b, ρ]
    rw [sub_self, mul_zero, Real.exp_zero, mul_one,
      show (N : ℝ) + 1 + ((N : ℝ) - 1) * 1 = 2 * (N : ℝ) by ring]
    field_simp [hμ.ne', hN_pos.ne']; ring
  set m := transversalMultiplier lam μ θ Δ N
  have hm_lt : m < -1 := (transversalMultiplier_lt_neg_one_iff hμ hcrit).mpr hΔ
  have hderiv_H : HasDerivAt H (m ^ 2 - 1) xstar := by
    have hFF : HasDerivAt (fun x ↦ F (F x)) (m * m) xstar :=
      (show HasDerivAt F m (F xstar) by rwa [hF_eq]).comp xstar hderiv_F
    simpa [H, sq] using hFF.fun_sub (hasDerivAt_id xstar)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv_H).eventually
    (Ioi_mem_nhds (show 0 < m ^ 2 - 1 by nlinarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
  obtain ⟨ε, hε_pos, hε⟩ := hslope
  set x₁ : ℝ := xstar - min (xstar / 2) (ε / 2)
  have hmin_pos : 0 < min (xstar / 2) (ε / 2) := by positivity
  have hx₁_pos : 0 < x₁ := by dsimp [x₁]; linarith [min_le_left (xstar / 2) (ε / 2)]
  have hx₁_lt : x₁ < xstar := by dsimp [x₁]; linarith
  have hx₁_dist : dist x₁ xstar < ε := by
    rw [Real.dist_eq, show x₁ - xstar = -min (xstar / 2) (ε / 2) by dsimp [x₁]; ring,
      abs_neg, abs_of_pos hmin_pos]
    linarith [min_le_right (xstar / 2) (ε / 2)]
  have hHx₁_neg : H x₁ < 0 := by
    have hsl : 0 < slope H xstar x₁ := hε hx₁_dist hx₁_lt.ne
    rw [slope_def_field, hH_eq, sub_zero, div_pos_iff] at hsl
    rcases hsl with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · exact h1
  have hF_cont : Continuous F :=
    (continuous_const.mul continuous_id).add (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_oddLogitG hN1 ρ θ x).continuousAt))
  have hH_cont : Continuous H := (hF_cont.comp hF_cont).sub continuous_id
  obtain ⟨L₁, hL₁_mem, hHL₁⟩ := intermediate_value_Icc' hx₁_pos.le hH_cont.continuousOn
    ⟨hHx₁_neg.le, hH0_pos.le⟩
  have hL₁_pos : 0 < L₁ := lt_of_le_of_ne hL₁_mem.1 fun h0 ↦ by rw [← h0] at hHL₁; linarith
  have hL₁_lt : L₁ < xstar := hL₁_mem.2.trans_lt hx₁_lt
  let U₁ : ℝ := F L₁
  have hFF_L₁ : F U₁ = L₁ := sub_eq_zero.mp hHL₁
  have _hL₁_lt_U₁ : L₁ < U₁ := hF_gt_of_lt L₁ hL₁_lt
  have hU₁_gt : xstar < U₁ := by
    by_contra! hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, hF_eq] at hFF_L₁; linarith
    · linarith [hF_gt_of_lt U₁ hlt]
  have hm₁_pos : 0 < ((N : ℝ) + 1) / 2 := by linarith
  have hm₂_pos : 0 < ((N : ℝ) - 1) / 2 := by linarith
  let L₂ : ℝ := (ρ - (((N : ℝ) + 1) / 2) * U₁) / (((N : ℝ) - 1) / 2)
  let U₂ : ℝ := (ρ - (((N : ℝ) + 1) / 2) * L₁) / (((N : ℝ) - 1) / 2)
  have hc1 : (((N : ℝ) + 1) / 2) * U₁ + (((N : ℝ) - 1) / 2) * L₂ = ρ := by
    dsimp [L₂]; rw [mul_div_cancel₀ _ hm₂_pos.ne']; ring
  have hc2 : (((N : ℝ) + 1) / 2) * L₁ + (((N : ℝ) - 1) / 2) * U₂ = ρ := by
    dsimp [U₂]; rw [mul_div_cancel₀ _ hm₂_pos.ne']; ring
  have hfour : IsOddFourEqSystem N lam μ θ Δ L₁ U₁ L₂ U₂ :=
    (isOddFourEqSystem_iff_isOddTwoEqSystem hN1 hμ.ne' hΔ_pos.ne').mpr
      ⟨isOddTwoEqSystem_iff.mpr ⟨rfl, hFF_L₁.symm⟩, hc1, hc2⟩
  have hρ_split : ρ = (((N : ℝ) + 1) / 2 + ((N : ℝ) - 1) / 2) * xstar := by
    dsimp [xstar]; field_simp [hN_pos.ne']; ring
  have hL₂_lt : L₂ < xstar := lt_of_weighted_avg hm₁_pos hm₂_pos (hc1.trans hρ_split) hU₁_gt
  have hU₂_gt : xstar < U₂ := gt_of_weighted_avg hm₁_pos hm₂_pos (hc2.trans hρ_split) hL₁_lt
  rcases isOddFourEqSystem_iff.mp hfour with ⟨-, -, hU₂_eq, hL₂_eq⟩
  have hL₂_pos : 0 < L₂ := by
    let q₁ := Real.exp (-θ * L₂) /
      ((((N : ℝ) - 1) / 2) * Real.exp (-θ * L₂) + (((N : ℝ) + 1) / 2) * Real.exp (-θ * U₁))
    let q₂ := Real.exp (-θ * U₂) /
      ((((N : ℝ) - 1) / 2) * Real.exp (-θ * U₂) + (((N : ℝ) + 1) / 2) * Real.exp (-θ * L₁))
    have hq₁_pos : 0 < q₁ := div_pos (Real.exp_pos _) (by positivity)
    have hq₂_pos : 0 < q₂ := div_pos (Real.exp_pos _) (by positivity)
    have hcomb : (1 - a ^ 2) * L₂ = a * b * q₁ + b * q₂ := by
      change U₂ = L₂ * a + ρ * q₁ * (1 - a) at hU₂_eq
      change L₂ = U₂ * a + ρ * q₂ * (1 - a) at hL₂_eq
      dsimp [b]; linear_combination hL₂_eq + a * hU₂_eq
    have hrhs : 0 < a * b * q₁ + b * q₂ := by positivity
    have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith
    exact pos_of_mul_pos_right (hcomb.symm ▸ hrhs) ha2
  exact ⟨L₁, U₁, L₂, U₂, hfour, hL₁_pos, hL₁_lt, hU₁_gt, hL₂_pos, hL₂_lt, hU₂_gt⟩

/-- Continuous-time cluster extrema and oscillation amplitudes for any $2\Delta$-periodic
out-of-phase two-cluster solution $q$ of `IsUpdatingQueueSol N lam μ θ Δ q` ($\mu > 0$,
$\Delta > 0$) with $q(0) = \mathrm{twoClusterVec}(S, L_1, U_2)$,
$q(\Delta) = \mathrm{twoClusterVec}(S, U_1, L_2)$, $L_1 \le U_1$, and $L_2 \le U_2$: coordinates
$i \in S$ attain global minimum $L_1$, global maximum $U_1$, and amplitude $(U_1 - L_1) / 2$ over
$[0, \infty)$, while coordinates $i \notin S$ attain global minimum $L_2$, global maximum $U_2$,
and amplitude $(U_2 - L_2) / 2$. -/
theorem oddClusterPeriodic_extrema_and_amplitude {N : ℕ} {S : Finset (Fin N)}
    {lam μ θ Δ L₁ U₁ L₂ U₂ : ℝ} {q : ℝ → Fin N → ℝ}
    (hq : IsUpdatingQueueSol N lam μ θ Δ q) (hμ : 0 < μ) (hΔ : 0 < Δ)
    (hq0 : q 0 = twoClusterVec S L₁ U₂) (hqΔ : q Δ = twoClusterVec S U₁ L₂)
    (hper : ∀ t ∈ Ici (0 : ℝ), q (t + 2 * Δ) = q t)
    (hLU₁ : L₁ ≤ U₁) (hLU₂ : L₂ ≤ U₂) :
    (∀ i ∈ S,
      IsLeast ((fun t ↦ q t i) '' Ici (0 : ℝ)) L₁ ∧
        IsGreatest ((fun t ↦ q t i) '' Ici (0 : ℝ)) U₁ ∧
        (sSup ((fun t ↦ q t i) '' Ici (0 : ℝ)) -
          sInf ((fun t ↦ q t i) '' Ici (0 : ℝ))) / 2 = (U₁ - L₁) / 2) ∧
    (∀ i : Fin N, i ∉ S →
      IsLeast ((fun t ↦ q t i) '' Ici (0 : ℝ)) L₂ ∧
        IsGreatest ((fun t ↦ q t i) '' Ici (0 : ℝ)) U₂ ∧
        (sSup ((fun t ↦ q t i) '' Ici (0 : ℝ)) -
          sInf ((fun t ↦ q t i) '' Ici (0 : ℝ))) / 2 = (U₂ - L₂) / 2) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h := hq.periodic_extrema_and_amplitude hμ hΔ hper i
    rwa [hq0, hqΔ, twoClusterVec_of_mem hi, twoClusterVec_of_mem hi,
      min_eq_left hLU₁, max_eq_right hLU₁] at h
  · have h := hq.periodic_extrema_and_amplitude hμ hΔ hper i
    rwa [hq0, hqΔ, twoClusterVec_of_notMem hi, twoClusterVec_of_notMem hi,
      min_eq_right hLU₂, max_eq_left hLU₂] at h

/-- For every odd $N \ge 3$ in the supercritical regime ($\lambda, \mu, \theta > 0$,
$\lambda\theta / (\mu N) > 1$, $\Delta > \Delta_{\mathrm{cr}}$), there exist positive asymmetric
cluster extrema $(L_1, U_1, L_2, U_2)$ solving `IsOddFourEqSystem`, a majority partition
$S \subseteq \mathrm{Fin}\,N$ with $2|S| = N + 1$, and a nonnegative $2\Delta$-periodic trajectory
of `IsUpdatingQueueSol N lam μ θ Δ` alternating between `twoClusterVec S L₁ U₂` and
`twoClusterVec S U₁ L₂` whose continuous-time extrema and oscillation amplitudes on $[0, \infty)$
are $(L_1, U_1, (U_1 - L_1) / 2)$ on $S$ and $(L_2, U_2, (U_2 - L_2) / 2)$ outside $S$. -/
theorem exists_oddPeriodicSol_of_odd {N : ℕ} (hodd : Odd N) (hN : 3 ≤ N)
    {lam μ θ Δ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ)
    (hcrit : 1 < lam * θ / (μ * (N : ℝ))) (hΔ : criticalDelay lam μ θ N < Δ) :
    ∃ L₁ U₁ L₂ U₂ : ℝ, IsOddFourEqSystem N lam μ θ Δ L₁ U₁ L₂ U₂ ∧
      0 < L₁ ∧ L₁ < (lam / μ) / (N : ℝ) ∧ (lam / μ) / (N : ℝ) < U₁ ∧
      0 < L₂ ∧ L₂ < (lam / μ) / (N : ℝ) ∧ (lam / μ) / (N : ℝ) < U₂ ∧
      ∃ (S : Finset (Fin N)) (q : ℝ → Fin N → ℝ),
        2 * S.card = N + 1 ∧
        IsUpdatingQueueSol N lam μ θ Δ q ∧
        (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N, 0 ≤ q t i) ∧
        q 0 = twoClusterVec S L₁ U₂ ∧
        q Δ = twoClusterVec S U₁ L₂ ∧
        (∀ t ∈ Ici (0 : ℝ), q (t + 2 * Δ) = q t) ∧
        (∀ i ∈ S,
          IsLeast ((fun t ↦ q t i) '' Ici (0 : ℝ)) L₁ ∧
            IsGreatest ((fun t ↦ q t i) '' Ici (0 : ℝ)) U₁ ∧
            (sSup ((fun t ↦ q t i) '' Ici (0 : ℝ)) -
              sInf ((fun t ↦ q t i) '' Ici (0 : ℝ))) / 2 = (U₁ - L₁) / 2) ∧
        (∀ i : Fin N, i ∉ S →
          IsLeast ((fun t ↦ q t i) '' Ici (0 : ℝ)) L₂ ∧
            IsGreatest ((fun t ↦ q t i) '' Ici (0 : ℝ)) U₂ ∧
            (sSup ((fun t ↦ q t i) '' Ici (0 : ℝ)) -
              sInf ((fun t ↦ q t i) '' Ici (0 : ℝ))) / 2 = (U₂ - L₂) / 2) := by
  obtain ⟨L₁, U₁, L₂, U₂, hsys, hL₁_pos, hL₁_lt, hU₁_gt, hL₂_pos, hL₂_lt, hU₂_gt⟩ :=
    exists_oddFourEqSystem_supercritical hN hlam hμ hθ hcrit hΔ
  have hΔ0 : 0 < Δ := (criticalDelay_pos hμ hcrit).trans hΔ
  obtain ⟨k, hk⟩ := hodd
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ i.1 < k + 1)
  have hS : 2 * S.card = N + 1 := by
    rw [card_filter_val_lt (by omega)]
    omega
  have halt : IsAlternatingStepPair lam μ θ Δ
      (twoClusterVec S L₁ U₂) (twoClusterVec S U₁ L₂) :=
    (isAlternatingStepPair_twoClusterVec_odd_iff hN hS).mpr hsys
  obtain ⟨q, hq_sol, hq0, hqΔ, hq_per⟩ :=
    (isAlternatingStepPair_iff_exists_periodic_sol hμ.ne' hΔ0).mp halt
  have hq0_nn : ∀ i : Fin N, 0 ≤ q 0 i := by
    intro i
    rw [hq0]
    by_cases hi : i ∈ S
    · rw [twoClusterVec_of_mem hi]; exact hL₁_pos.le
    · rw [twoClusterVec_of_notMem hi]; exact (hL₂_pos.trans (hL₂_lt.trans hU₂_gt)).le
  obtain ⟨hextS, hextSc⟩ := oddClusterPeriodic_extrema_and_amplitude hq_sol hμ hΔ0 hq0 hqΔ
    hq_per (hL₁_lt.trans hU₁_gt).le (hL₂_lt.trans hU₂_gt).le
  exact ⟨L₁, U₁, L₂, U₂, hsys, hL₁_pos, hL₁_lt, hU₁_gt, hL₂_pos, hL₂_lt, hU₂_gt,
    S, q, hS, hq_sol, hq_sol.nonneg_of_nonneg hlam.le hμ hΔ0 hq0_nn,
    hq0, hqΔ, hq_per, hextS, hextSc⟩

end Papers.arxiv_2104_13350
