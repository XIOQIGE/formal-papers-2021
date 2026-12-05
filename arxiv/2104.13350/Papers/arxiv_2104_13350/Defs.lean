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

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.Queueing.ErlangAFluid

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Queues with Updating Information: Core Definitions, Critical Delay, and Linear ODE Lemma

Formalizes the foundational carriers and preliminary results of Section 2
(``) in Philip Doldo and Jamol Pender,
*Queues with Updating Information: Finding the Amplitude of Oscillations* (`arXiv:2104.13350v1`):
the sawtooth update-time map $\Phi(t, \Delta)$, the critical Hopf-bifurcation delay
$\Delta_{\mathrm{cr}}$ and transversal stability multiplier, multinomial logit customer-choice
weights built on `Finset.softmax`, and the linear relaxation ODE solution and uniqueness lemma
(``).

## Main declarations

- Sawtooth update time: `Papers.arxiv_2104_13350.updateTime`,
  `Papers.arxiv_2104_13350.updateTime_eq_mul_of_mem_Ico`,
  `Papers.arxiv_2104_13350.updateTime_eq_natCast_mul_of_mem_Ico`,
  `Papers.arxiv_2104_13350.updateTime_mul_nat`,
  `Papers.arxiv_2104_13350.updateTime_le`,
  `Papers.arxiv_2104_13350.lt_updateTime_add`,
  `Papers.arxiv_2104_13350.mem_Ico_natFloor`.
- Critical delay and linear stability: `Papers.arxiv_2104_13350.criticalDelay`,
  `Papers.arxiv_2104_13350.criticalDelay_pos`,
  `Papers.arxiv_2104_13350.criticalDelay_strictMono_dim`,
  `Papers.arxiv_2104_13350.transversalMultiplier`,
  `Papers.arxiv_2104_13350.transversalMultiplier_eq_neg_one_iff`,
  `Papers.arxiv_2104_13350.neg_one_lt_transversalMultiplier_iff`,
  `Papers.arxiv_2104_13350.transversalMultiplier_lt_neg_one_iff`,
  `Papers.arxiv_2104_13350.abs_transversalMultiplier_lt_one_of_le_one`.
- Multinomial logit customer choice: `Papers.arxiv_2104_13350.logitChoice`,
  `Papers.arxiv_2104_13350.logitChoice_pos`,
  `Papers.arxiv_2104_13350.logitChoice_le_one`,
  `Papers.arxiv_2104_13350.sum_logitChoice`,
  `Papers.arxiv_2104_13350.continuous_logitChoice`,
  `Papers.arxiv_2104_13350.logitChoice_finTwo`.
- Linear ODE solution (``): `Papers.arxiv_2104_13350.ode_soln_eq_explicit`,
  `Papers.arxiv_2104_13350.ode_soln_unique_of_hasDerivWithinAt_Ici`,
  `Papers.arxiv_2104_13350.ode_soln_unique`,
  `Papers.arxiv_2104_13350.ode_soln_iff`.

## Source correspondence

`deterministic_update_system.tex`, Section 2
(``, lines 164–210):
- Sawtooth update time $\Phi(t, \Delta)$ and critical delay $\Delta_{\mathrm{cr}}$ (lines 176, 190).
- Multinomial logit customer-choice weights (lines 173–176).
- Linear ODE solution lemma `` (lines 198–210).

## Formalization Notes

See `README.md#formalization-notes` regarding the validity condition on $\Delta_{\mathrm{cr}}$
at `deterministic_update_system.tex:176` ($\lambda \theta / (\mu N) > 1$ rather than
$\lambda / (\mu N) < 1$).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2104_13350

/-! ### 1. Sawtooth Update Time -/

section Sawtooth

/-- Most recent periodic update time $\Phi(t, \Delta) = \lfloor t / \Delta \rfloor \Delta$. -/
noncomputable def updateTime (Δ t : ℝ) : ℝ := (⌊t / Δ⌋ : ℝ) * Δ

/-- Definitional expansion of `updateTime`. -/
lemma updateTime_def (Δ t : ℝ) : updateTime Δ t = (⌊t / Δ⌋ : ℝ) * Δ := by rfl

/-- Pointwise evaluation of `updateTime`. -/
@[simp, grind =]
lemma updateTime_apply (Δ t : ℝ) : updateTime Δ t = (⌊t / Δ⌋ : ℝ) * Δ := by rfl

/-- For $\Delta > 0$ and $t \in [k\Delta, (k+1)\Delta)$, $\Phi(t, \Delta) = k\Delta$. -/
theorem updateTime_eq_mul_of_mem_Ico {Δ t : ℝ} (hΔ : 0 < Δ) (k : ℤ)
    (ht : t ∈ Ico ((k : ℝ) * Δ) (((k + 1 : ℤ) : ℝ) * Δ)) :
    updateTime Δ t = (k : ℝ) * Δ := by
  have hfl : ⌊t / Δ⌋ = k := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ hΔ).mpr ht.1, (div_lt_iff₀ hΔ).mpr (by simpa [Int.cast_add] using ht.2)⟩
  rw [updateTime_apply, hfl]

/-- Natural-indexed specialization of `updateTime_eq_mul_of_mem_Ico`. -/
theorem updateTime_eq_natCast_mul_of_mem_Ico {Δ t : ℝ} (hΔ : 0 < Δ) (k : ℕ)
    (ht : t ∈ Ico ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ)) :
    updateTime Δ t = (k : ℝ) * Δ := by
  have ht' : t ∈ Ico (((k : ℤ) : ℝ) * Δ) ((((k : ℤ) + 1 : ℤ) : ℝ) * Δ) := by
    simpa [Nat.cast_add, Nat.cast_one] using ht
  simpa using updateTime_eq_mul_of_mem_Ico hΔ (k : ℤ) ht'

/-- At every update instant $k\Delta$ ($k \in \mathbb{N}$, $\Delta > 0$),
$\Phi(k\Delta, \Delta) = k\Delta$. -/
@[grind =]
theorem updateTime_mul_nat {Δ : ℝ} (hΔ : 0 < Δ) (k : ℕ) :
    updateTime Δ ((k : ℝ) * Δ) = (k : ℝ) * Δ := by
  rw [updateTime_apply, mul_div_cancel_right₀ _ hΔ.ne']
  simp

/-- For $\Delta > 0$, $\Phi(t, \Delta) \le t$. -/
theorem updateTime_le {Δ t : ℝ} (hΔ : 0 < Δ) : updateTime Δ t ≤ t := by
  rw [updateTime_apply, ← le_div_iff₀ hΔ]
  exact Int.floor_le (t / Δ)

/-- For $\Delta > 0$, $t < \Phi(t, \Delta) + \Delta$. -/
theorem lt_updateTime_add {Δ t : ℝ} (hΔ : 0 < Δ) : t < updateTime Δ t + Δ := by
  rw [updateTime_apply]
  have hlt := Int.lt_floor_add_one (t / Δ)
  have hmul := (div_lt_iff₀ hΔ).mp hlt
  linarith

/-- Every nonnegative time $t \ge 0$ ($\Delta > 0$) belongs to the half-open update interval
$[k\Delta, (k+1)\Delta)$ with natural index $k = \mathrm{toNat}\lfloor t / \Delta \rfloor$. -/
theorem mem_Ico_natFloor {Δ t : ℝ} (hΔ : 0 < Δ) (ht : 0 ≤ t) :
    t ∈ Ico ((Int.toNat ⌊t / Δ⌋ : ℝ) * Δ) (((Int.toNat ⌊t / Δ⌋ + 1 : ℕ) : ℝ) * Δ) := by
  have hk_eq : (Int.toNat ⌊t / Δ⌋ : ℤ) = ⌊t / Δ⌋ :=
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr (div_nonneg ht hΔ.le))
  have hfl := Int.floor_eq_iff.mp hk_eq.symm
  refine ⟨(le_div_iff₀ hΔ).mp hfl.1, ?_⟩
  have hlt := (div_lt_iff₀ hΔ).mp hfl.2
  simpa only [Nat.cast_add, Nat.cast_one, Int.cast_natCast] using hlt

end Sawtooth

/-! ### 2. Critical Delay and Transversal Stability -/

section CriticalDelay

/-- Critical update interval
$\Delta_{\mathrm{cr}} = \ln(1 + 2 / (\lambda\theta / (\mu N) - 1)) / \mu$
for the $N$-queue updating system (valid when $\lambda\theta / (\mu N) > 1$ and $\mu > 0$). -/
noncomputable def criticalDelay (lam μ θ : ℝ) (N : ℕ) : ℝ :=
  Real.log (1 + 2 / (lam * θ / (μ * N) - 1)) / μ

/-- Definitional expansion of `criticalDelay`. -/
lemma criticalDelay_def (lam μ θ : ℝ) (N : ℕ) :
    criticalDelay lam μ θ N = Real.log (1 + 2 / (lam * θ / (μ * N) - 1)) / μ := by rfl

/-- Pointwise evaluation of `criticalDelay`. -/
@[simp, grind =]
lemma criticalDelay_apply (lam μ θ : ℝ) (N : ℕ) :
    criticalDelay lam μ θ N = Real.log (1 + 2 / (lam * θ / (μ * N) - 1)) / μ := by rfl

/-- When $\mu > 0$ and $\lambda\theta / (\mu N) > 1$, the critical delay is strictly positive. -/
theorem criticalDelay_pos {lam μ θ : ℝ} {N : ℕ} (hμ : 0 < μ)
    (hcrit : 1 < lam * θ / (μ * N)) :
    0 < criticalDelay lam μ θ N := by
  have hden : 0 < lam * θ / (μ * N) - 1 := sub_pos.mpr hcrit
  have harg : 1 < 1 + 2 / (lam * θ / (μ * N) - 1) := by linarith [div_pos two_pos hden]
  exact div_pos (Real.log_pos harg) hμ

/-- As $N$ increases (while $\lambda\theta / (\mu N) > 1$ holds and $\lambda, \mu, \theta > 0$),
the critical delay $\Delta_{\mathrm{cr}}$ strictly increases. -/
theorem criticalDelay_strictMono_dim {lam μ θ : ℝ} {N₁ N₂ : ℕ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ) (hN₁ : 0 < N₁) (hN : N₁ < N₂)
    (hcrit₂ : 1 < lam * θ / (μ * N₂)) :
    criticalDelay lam μ θ N₁ < criticalDelay lam μ θ N₂ := by
  have hN₁_pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁
  have hN_lt : (N₁ : ℝ) < N₂ := Nat.cast_lt.mpr hN
  have hratio : lam * θ / (μ * N₂) < lam * θ / (μ * N₁) :=
    div_lt_div_of_pos_left (mul_pos hlam hθ) (mul_pos hμ hN₁_pos)
      (mul_lt_mul_of_pos_left hN_lt hμ)
  have hden₂ : 0 < lam * θ / (μ * N₂) - 1 := sub_pos.mpr hcrit₂
  have hden₁ : lam * θ / (μ * N₂) - 1 < lam * θ / (μ * N₁) - 1 := sub_lt_sub_right hratio 1
  have hdiv_lt : 2 / (lam * θ / (μ * N₁) - 1) < 2 / (lam * θ / (μ * N₂) - 1) :=
    div_lt_div_of_pos_left two_pos hden₂ hden₁
  have harg_lt : 1 + 2 / (lam * θ / (μ * N₁) - 1) < 1 + 2 / (lam * θ / (μ * N₂) - 1) := by
    linarith
  have harg₁_pos : 0 < 1 + 2 / (lam * θ / (μ * N₁) - 1) := by
    linarith [div_pos two_pos (hden₂.trans hden₁)]
  exact div_lt_div_of_pos_right (Real.log_lt_log harg₁_pos harg_lt) hμ

/-- Transversal Jacobian multiplier
$e^{-\mu\Delta} - \frac{\lambda\theta}{\mu N}(1 - e^{-\mu\Delta})$
of the discrete update map at the symmetric equilibrium $(\rho/N, \dots, \rho/N)$. -/
noncomputable def transversalMultiplier (lam μ θ Δ : ℝ) (N : ℕ) : ℝ :=
  Real.exp (-μ * Δ) - (lam * θ / (μ * N)) * (1 - Real.exp (-μ * Δ))

/-- Definitional expansion of `transversalMultiplier`. -/
lemma transversalMultiplier_def (lam μ θ Δ : ℝ) (N : ℕ) :
    transversalMultiplier lam μ θ Δ N =
      Real.exp (-μ * Δ) - (lam * θ / (μ * N)) * (1 - Real.exp (-μ * Δ)) := by rfl

/-- Pointwise evaluation of `transversalMultiplier`. -/
@[simp, grind =]
lemma transversalMultiplier_apply (lam μ θ Δ : ℝ) (N : ℕ) :
    transversalMultiplier lam μ θ Δ N =
      Real.exp (-μ * Δ) - (lam * θ / (μ * N)) * (1 - Real.exp (-μ * Δ)) := by rfl

private lemma exp_mu_criticalDelay {lam μ θ : ℝ} {N : ℕ} (hμ : 0 < μ)
    (hcrit : 1 < lam * θ / (μ * N)) :
    Real.exp (μ * criticalDelay lam μ θ N) =
      (1 + lam * θ / (μ * N)) / (lam * θ / (μ * N) - 1) := by
  set r : ℝ := lam * θ / (μ * N)
  have hden : 0 < r - 1 := sub_pos.mpr hcrit
  have harg_eq : 1 + 2 / (r - 1) = (1 + r) / (r - 1) := by
    rw [one_add_div hden.ne']; ring
  have harg_pos : 0 < 1 + 2 / (r - 1) := by positivity
  rw [criticalDelay_apply, mul_div_cancel₀ _ hμ.ne', Real.exp_log harg_pos, harg_eq]

private lemma transversalMultiplier_add_one_eq {lam μ θ Δ : ℝ} {N : ℕ} :
    transversalMultiplier lam μ θ Δ N + 1 =
      Real.exp (-μ * Δ) *
        (1 + lam * θ / (μ * N) - (lam * θ / (μ * N) - 1) * Real.exp (μ * Δ)) := by
  set r : ℝ := lam * θ / (μ * N)
  rw [transversalMultiplier_apply]
  have hinv : Real.exp (-μ * Δ) * Real.exp (μ * Δ) = 1 := by
    rw [← Real.exp_add, show -μ * Δ + μ * Δ = 0 by ring, Real.exp_zero]
  change Real.exp (-μ * Δ) - r * (1 - Real.exp (-μ * Δ)) + 1 =
    Real.exp (-μ * Δ) * (1 + r - (r - 1) * Real.exp (μ * Δ))
  linear_combination (r - 1) * hinv

/-- For $\mu > 0$ and $\lambda\theta / (\mu N) > 1$, the transversal multiplier crosses $-1$
precisely at $\Delta = \Delta_{\mathrm{cr}}$. -/
theorem transversalMultiplier_eq_neg_one_iff {lam μ θ Δ : ℝ} {N : ℕ}
    (hμ : 0 < μ) (hcrit : 1 < lam * θ / (μ * N)) :
    transversalMultiplier lam μ θ Δ N = -1 ↔ Δ = criticalDelay lam μ θ N := by
  have hden : 0 < lam * θ / (μ * N) - 1 := sub_pos.mpr hcrit
  have hexp_cr := exp_mu_criticalDelay hμ hcrit
  constructor
  · intro h
    have h0 : transversalMultiplier lam μ θ Δ N + 1 = 0 := by linarith
    rw [transversalMultiplier_add_one_eq, mul_eq_zero, or_iff_right (Real.exp_ne_zero _),
      sub_eq_zero] at h0
    have hexp_eq : Real.exp (μ * Δ) = Real.exp (μ * criticalDelay lam μ θ N) := by
      rw [hexp_cr, eq_div_iff hden.ne', mul_comm]
      exact h0.symm
    exact mul_left_cancel₀ hμ.ne' (Real.exp_injective hexp_eq)
  · rintro rfl
    have h0 : 1 + lam * θ / (μ * N) -
        (lam * θ / (μ * N) - 1) * Real.exp (μ * criticalDelay lam μ θ N) = 0 := by
      rw [hexp_cr, mul_div_cancel₀ _ hden.ne', sub_self]
    have hadd := transversalMultiplier_add_one_eq (lam := lam) (μ := μ) (θ := θ)
      (Δ := criticalDelay lam μ θ N) (N := N)
    rw [h0, mul_zero] at hadd
    linarith

/-- For $\mu > 0$ and $\lambda\theta / (\mu N) > 1$, the transversal multiplier exceeds $-1$ iff
$\Delta < \Delta_{\mathrm{cr}}$. -/
theorem neg_one_lt_transversalMultiplier_iff {lam μ θ Δ : ℝ} {N : ℕ}
    (hμ : 0 < μ) (hcrit : 1 < lam * θ / (μ * N)) :
    -1 < transversalMultiplier lam μ θ Δ N ↔ Δ < criticalDelay lam μ θ N := by
  have hden : 0 < lam * θ / (μ * N) - 1 := sub_pos.mpr hcrit
  have hexp_cr := exp_mu_criticalDelay hμ hcrit
  rw [show (-1 < transversalMultiplier lam μ θ Δ N) ↔
      0 < transversalMultiplier lam μ θ Δ N + 1 by constructor <;> intro h <;> linarith,
    transversalMultiplier_add_one_eq, mul_pos_iff_of_pos_left (Real.exp_pos _), sub_pos,
    mul_comm (lam * θ / (μ * N) - 1), ← lt_div_iff₀ hden, ← hexp_cr, Real.exp_lt_exp,
    mul_lt_mul_iff_right₀ hμ]

/-- For $\mu > 0$ and $\lambda\theta / (\mu N) > 1$, the transversal multiplier is strictly less
than $-1$ iff $\Delta_{\mathrm{cr}} < \Delta$. -/
theorem transversalMultiplier_lt_neg_one_iff {lam μ θ Δ : ℝ} {N : ℕ}
    (hμ : 0 < μ) (hcrit : 1 < lam * θ / (μ * N)) :
    transversalMultiplier lam μ θ Δ N < -1 ↔ criticalDelay lam μ θ N < Δ := by
  have hden : 0 < lam * θ / (μ * N) - 1 := sub_pos.mpr hcrit
  have hexp_cr := exp_mu_criticalDelay hμ hcrit
  have hexp_pos : 0 < Real.exp (-μ * Δ) := Real.exp_pos _
  rw [show (transversalMultiplier lam μ θ Δ N < -1) ↔
      transversalMultiplier lam μ θ Δ N + 1 < 0 by constructor <;> intro h <;> linarith,
    transversalMultiplier_add_one_eq]
  have hsign : Real.exp (-μ * Δ) *
        (1 + lam * θ / (μ * N) - (lam * θ / (μ * N) - 1) * Real.exp (μ * Δ)) < 0 ↔
      1 + lam * θ / (μ * N) - (lam * θ / (μ * N) - 1) * Real.exp (μ * Δ) < 0 :=
    ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hexp_pos h⟩
  rw [hsign, sub_neg, mul_comm (lam * θ / (μ * N) - 1), ← div_lt_iff₀ hden, ← hexp_cr,
    Real.exp_lt_exp, mul_lt_mul_iff_right₀ hμ]

/-- Whenever $0 \le \lambda\theta / (\mu N) \le 1$, $\mu > 0$, and $\Delta > 0$, the transversal
multiplier satisfies $|J_{\perp}| < 1$ for every $\Delta > 0$ (no bifurcation occurs). -/
theorem abs_transversalMultiplier_lt_one_of_le_one {lam μ θ Δ : ℝ} {N : ℕ}
    (hμ : 0 < μ) (hΔ : 0 < Δ) (h0 : 0 ≤ lam * θ / (μ * N)) (h1 : lam * θ / (μ * N) ≤ 1) :
    |transversalMultiplier lam μ θ Δ N| < 1 := by
  have he_pos : 0 < Real.exp (-μ * Δ) := Real.exp_pos _
  have he_lt : Real.exp (-μ * Δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  rw [abs_lt, transversalMultiplier_apply]
  refine ⟨?_, ?_⟩
  · have hmul : (lam * θ / (μ * N)) * (1 - Real.exp (-μ * Δ)) ≤ 1 * (1 - Real.exp (-μ * Δ)) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    linarith
  · have hmul : 0 ≤ (lam * θ / (μ * N)) * (1 - Real.exp (-μ * Δ)) :=
      mul_nonneg h0 (by linarith)
    linarith

end CriticalDelay

/-! ### 3. Multinomial Logit Customer-Choice Weights -/

section MultinomialLogit

/-- Multinomial logit customer-choice probability vector
$p_i(x) = \exp(-\theta x_i) / \sum_{j} \exp(-\theta x_j)$ built on `Finset.softmax`. -/
noncomputable def logitChoice (θ : ℝ) {N : ℕ} (x : Fin N → ℝ) : Fin N → ℝ :=
  Finset.univ.softmax (fun j ↦ -θ * x j)

/-- Definitional expansion of `logitChoice`. -/
lemma logitChoice_def (θ : ℝ) {N : ℕ} (x : Fin N → ℝ) :
    logitChoice θ x = Finset.univ.softmax (fun j ↦ -θ * x j) := by rfl

/-- Explicit exponential-ratio evaluation of `logitChoice`. -/
@[simp, grind =]
lemma logitChoice_apply (θ : ℝ) {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    logitChoice θ x i = Real.exp (-θ * x i) / ∑ j : Fin N, Real.exp (-θ * x j) := by
  rw [logitChoice_def, Finset.softmax_apply]

/-- For `N > 0`, every multinomial logit weight is strictly positive. -/
theorem logitChoice_pos (θ : ℝ) {N : ℕ} [NeZero N] (x : Fin N → ℝ) (i : Fin N) :
    0 < logitChoice θ x i :=
  Finset.softmax_pos Finset.univ_nonempty (fun j ↦ -θ * x j) i

/-- Every multinomial logit weight is nonnegative. -/
theorem logitChoice_nonneg (θ : ℝ) {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    0 ≤ logitChoice θ x i :=
  Finset.softmax_nonneg Finset.univ (fun j ↦ -θ * x j) i

/-- Every multinomial logit weight is at most `1`. -/
theorem logitChoice_le_one (θ : ℝ) {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    logitChoice θ x i ≤ 1 :=
  Finset.univ.softmax_le_one (fun j ↦ -θ * x j) (Finset.mem_univ i)

/-- For `N > 0`, the multinomial logit weights sum to `1`. -/
@[grind =]
theorem sum_logitChoice (θ : ℝ) {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    ∑ i : Fin N, logitChoice θ x i = 1 :=
  Finset.sum_softmax Finset.univ_nonempty (fun j ↦ -θ * x j)

/-- Continuity of the multinomial logit map `x ↦ logitChoice θ x i` for `N > 0`. -/
theorem continuous_logitChoice (θ : ℝ) {N : ℕ} [NeZero N] (i : Fin N) :
    Continuous (fun x : Fin N → ℝ ↦ logitChoice θ x i) := by
  simp_rw [logitChoice_apply]
  refine Continuous.div ?_ ?_ (fun x ↦ (Finset.sum_exp_pos Finset.univ_nonempty _).ne')
  · exact Real.continuous_exp.comp (continuous_const.mul (continuous_apply i))
  · fun_prop

/-- Two-dimensional specialization of `logitChoice`. -/
theorem logitChoice_finTwo (θ x₁ x₂ : ℝ) :
    logitChoice θ ![x₁, x₂] 0 = Real.exp (-θ * x₁) / (Real.exp (-θ * x₁) + Real.exp (-θ * x₂)) ∧
      logitChoice θ ![x₁, x₂] 1 =
        Real.exp (-θ * x₂) / (Real.exp (-θ * x₁) + Real.exp (-θ * x₂)) := by
  simp [logitChoice_apply, Fin.sum_univ_two]

end MultinomialLogit

/-! ### 4. Linear ODE Solution Lemma -/

section LinearODELemma

/-- Algebraic equivalence between `ProbabilityTheory.affineRelaxationFrom` and the exponential
relaxation formula $x e^{-\beta (t - t_0)} + \frac{\alpha}{\beta} (1 - e^{-\beta (t - t_0)})$. -/
theorem ode_soln_eq_explicit (x α β t₀ t : ℝ) :
    ProbabilityTheory.affineRelaxationFrom x α β t₀ t =
      x * Real.exp (-β * (t - t₀)) + (α / β) * (1 - Real.exp (-β * (t - t₀))) := by
  rw [ProbabilityTheory.affineRelaxationFrom_apply]; ring

/-- Specialization of `ode_soln_eq_explicit` at `t₀ = 0`. -/
theorem ode_soln_zero_eq_explicit (x α β t : ℝ) :
    ProbabilityTheory.affineRelaxationFrom x α β 0 t =
      x * Real.exp (-β * t) + (α / β) * (1 - Real.exp (-β * t)) := by
  rw [ode_soln_eq_explicit, sub_zero]

/-- Right-derivative uniqueness on `[a, b]` for $\dot{q} = \alpha - \beta q$ ($\beta \neq 0$). -/
theorem ode_soln_unique_of_hasDerivWithinAt_Ici {q : ℝ → ℝ} {α β a b : ℝ}
    (hβ : β ≠ 0) (hq_cont : ContinuousOn q (Icc a b))
    (hq_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt q (α - β * q t) (Ici t) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    q t = q a * Real.exp (-β * (t - a)) + (α / β) * (1 - Real.exp (-β * (t - a))) := by
  let q₀ : ℝ → ℝ := ProbabilityTheory.affineRelaxationFrom (q a) α β a
  let g : ℝ → ℝ := fun u ↦ q u - q₀ u
  have hg_cont : ContinuousOn g (Icc a b) :=
    hq_cont.sub (ProbabilityTheory.continuous_affineRelaxationFrom (q a) α β a).continuousOn
  have hg_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt g (-β * g s) (Ici s) s := fun s hs ↦ by
    have hq₀_deriv : HasDerivWithinAt q₀ (α - β * q₀ s) (Ici s) s :=
      (ProbabilityTheory.hasDerivAt_affineRelaxationFrom hβ (q a) α a s).hasDerivWithinAt
    refine ((hq_deriv s hs).sub hq₀_deriv).congr_deriv ?_
    dsimp [g]; ring
  have hga : g a = 0 := by simp [g, q₀]
  have hle : g t ≤ g a * Real.exp (-(β * (t - a))) :=
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hg_cont hg_deriv (fun _ _ ↦ le_rfl) ht
  have hge : (-g ·) t ≤ (-g a) * Real.exp (-(β * (t - a))) :=
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun u ↦ -g u)
      (V' := fun s ↦ -β * (-g s)) hg_cont.neg
      (fun s hs ↦ ((hg_deriv s hs).neg).congr_deriv (by ring)) (fun _ _ ↦ le_rfl) ht
  rw [hga, zero_mul] at hle
  rw [hga, neg_zero, zero_mul] at hge
  have hgt : g t = 0 := le_antisymm hle (by dsimp at hge; linarith)
  have hqt : q t = q₀ t := sub_eq_zero.mp hgt
  rw [hqt]; exact ode_soln_eq_explicit (q a) α β a t

/-- For $\beta \neq 0$, any global solution to $\dot{q} = \alpha - \beta q(t)$ with $q(0) = x$ is
given by $q(t) = x e^{-\beta t} + \frac{\alpha}{\beta} (1 - e^{-\beta t})$. -/
theorem ode_soln_unique {q : ℝ → ℝ} {α β x : ℝ} (hβ : β ≠ 0) (hq0 : q 0 = x)
    (hq_deriv : ∀ t : ℝ, HasDerivAt q (α - β * q t) t) (t : ℝ) :
    q t = x * Real.exp (-β * t) + (α / β) * (1 - Real.exp (-β * t)) := by
  have h := ProbabilityTheory.eq_affineRelaxationFrom_of_hasDerivAt (t₀ := 0) hβ hq_deriv t
  rw [hq0, ode_soln_zero_eq_explicit] at h
  exact h

/-- Complete existence and uniqueness characterization for the initial value problem
$\dot{q}(t) = \alpha - \beta q(t)$ with $q(0) = x$ ($\beta \neq 0$). -/
theorem ode_soln_iff {q : ℝ → ℝ} {α β x : ℝ} (hβ : β ≠ 0) :
    (q 0 = x ∧ ∀ t : ℝ, HasDerivAt q (α - β * q t) t) ↔
      ∀ t : ℝ, q t = x * Real.exp (-β * t) + (α / β) * (1 - Real.exp (-β * t)) := by
  constructor
  · rintro ⟨hq0, hq_deriv⟩ t
    exact ode_soln_unique hβ hq0 hq_deriv t
  · intro hq
    have hq_eq : q = ProbabilityTheory.affineRelaxationFrom x α β 0 :=
      funext fun t ↦ (hq t).trans (ode_soln_zero_eq_explicit x α β t).symm
    rw [hq_eq]
    exact ⟨by simp, fun t ↦ ProbabilityTheory.hasDerivAt_affineRelaxationFrom hβ x α 0 t⟩

end LinearODELemma

end Papers.arxiv_2104_13350
