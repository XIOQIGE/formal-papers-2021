module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zohreh HajiAkhondi-Meybodi, Arash
   Mohammadi, Jamshid Abouei, Ming Hou, Konstantinos N. Plataniotis, "Joint Transmission Scheme
   and Coded Content Placement in Cluster-centric UAV-aided Cellular Networks", arXiv:2101.11787
   (updated 2021-07-15), https://arxiv.org/abs/2101.11787. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11787.Defs
public import Papers.arxiv_2101_11787.SpatialClustering
public import Papers.arxiv_2101_11787.RandomWalkMobility

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cache Diversity, Capacity Ceiling, UAV Energy, Handover, and Intended-Domain Non-Vacuity

This module formalizes the Section IV performance evaluation metrics and simultaneous
intended-domain instantiation for the Cluster-centric and Coded UAV-aided Femtocaching (CCUF)
framework of HajiAkhondi-Meybodi, Mohammadi, Abouei, Hou, and Plataniotis (`arXiv:2101.11787`,
`Parastoo_IoT_vf.tex`). All definitions and theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_11787.cacheDiversity`: inter-cluster cache diversity
  $\mathcal{CD} = N_a / (N_s C_f) = 1 - \lfloor \alpha C_f \rfloor / C_f$, its Conventional CCUF
  ($\alpha = 0$) and Uncoded UUF ($\alpha = 1$) values, and its bounds and antitonicity in $\alpha$.
* `Papers.arxiv_2101_11787.maxCacheCapacityRatio`: maximum non-redundant cache capacity ratio
  $\beta_{\max} = 1 / (\alpha (1 - N_s) + N_s)$ and the library-saturation threshold theorem
  showing that $\beta_{\max} < C_f / N_c$ implies $N_c < N_p + N_a$.
* `Papers.arxiv_2101_11787.uavModeEnergy` and
  `Papers.arxiv_2101_11787.uavAvgEnergyConsumption`: UAV Line-of-Sight and Non-Line-of-Sight
  energy consumption $E_{u_k}^{(LoS/NLoS)}(t) = L_c P_T(t) \tau_p + L_c P_R(t) \tau_p +
  P_j^{(LoS/NLoS)}(t)(\tau_f - \tau_p)$, LoS-averaged UAV energy consumption, nonnegativity, and
  strict monotonicity with respect to received power and LoS probability.
* `Papers.arxiv_2101_11787.velocityRatio`, `Papers.arxiv_2101_11787.TriggersFapHandover`, and
  `Papers.arxiv_2101_11787.not_triggersFapHandover_of_one_le_velocityRatio`: normalized user
  velocity ratio $\zeta = \upsilon / \upsilon_{\mathrm{th}}$ and femtocell handover elimination for
  outdoor High-Speed Users ($\zeta \ge 1$).
* `Papers.arxiv_2101_11787.ccuf_intended_domain_nonvacuity`: simultaneous intended-domain
  instantiation at the non-degenerate $7$-cell hexagonal CCUF parameters ($N_s = 7$, $(w, z) = (2,
  1)$, $C_f = 10$, $\alpha = 1 / 5$, $\gamma = 1 / 2$, $N_c = 100$) verifying hexagonal reuse,
  orthogonal segment placement, periodic tiling, strict content growth, valid probability ordering,
  cache diversity, and strict Euclidean centroid optimality on non-collinear ground users in
  $\mathbb{R}^2$.

## Source correspondence

* Section IV (`Parastoo_IoT_vf.tex`, Table I, Figs. 9–14, Eq. (32) line 600, Eq. (33) line 615,
  and Eqs. (34)–(35) lines 651 & 656): `cacheDiversity`, `cacheDiversity_eq_one_sub_of_nat`,
  `cacheDiversity_bounds_and_antitone`, `maxCacheCapacityRatio`,
  `librarySize_lt_cachedCount_of_maxCacheCapacityRatio_lt`, `uavModeEnergy`,
  `uavAvgEnergyConsumption`, `velocityRatio`, `TriggersFapHandover`,
  `not_triggersFapHandover_of_one_le_velocityRatio`, `ccuf_intended_domain_nonvacuity`.

## Formalization notes

* `TriggersFapHandover` models the routing-level condition that `ccufTransmissionMode` assigns a
  user to a terrestrial femtocell mode (ST, JT, or PT), yielding a sound sufficient condition for
  proving zero FAP handovers for outdoor High-Speed Users with normalized velocity ratio
  $\zeta = \upsilon / \upsilon_{\mathrm{th}} \ge 1$
  (`not_triggersFapHandover_of_one_le_velocityRatio`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_11787

/-! ### Cache Diversity and Maximum Required Cache Capacity -/

/-- Inter-cluster cache diversity metric
$\mathcal{CD} = \frac{N_a}{N_s C_f} = 1 - \frac{\lfloor \alpha C_f \rfloor}{C_f}$. -/
def cacheDiversity (α : ℝ) (C_f : ℕ) : ℝ :=
  1 - (popularCount α C_f : ℝ) / (C_f : ℝ)

/-- Definitional expansion of `cacheDiversity`. -/
theorem cacheDiversity_def (α : ℝ) (C_f : ℕ) :
    cacheDiversity α C_f = 1 - (popularCount α C_f : ℝ) / (C_f : ℝ) := by rfl

/-- Evaluation of `cacheDiversity` in terms of $\lfloor \alpha C_f \rfloor$ and $C_f$. -/
@[simp, grind =]
theorem cacheDiversity_apply (α : ℝ) (C_f : ℕ) :
    cacheDiversity α C_f = 1 - (⌊α * (C_f : ℝ)⌋₊ : ℝ) / (C_f : ℝ) := by
  rw [cacheDiversity_def, popularCount_apply]

/-- Equivalence of `cacheDiversity` with the mediocre-segment fraction $N_a / (N_s C_f)$ for
$0 < N_s$, $0 < C_f$, and $\alpha \le 1$. -/
theorem cacheDiversity_eq_mediocreCount_div {N_s C_f : ℕ} {α : ℝ}
    (hNs : 0 < N_s) (hCf : 0 < C_f) (hα : α ≤ 1) :
    cacheDiversity α C_f = (mediocreCount N_s α C_f : ℝ) / ((N_s : ℝ) * (C_f : ℝ)) := by
  have hNs_ne : (N_s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNs.ne'
  have hCf_ne : (C_f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hCf.ne'
  have hp_le : popularCount α C_f ≤ C_f := popularCount_le_cacheSize hα C_f
  rw [cacheDiversity_def, mediocreCount_def, Nat.cast_mul, Nat.cast_sub hp_le,
    mul_div_mul_left _ _ hNs_ne, sub_div, div_self hCf_ne]

/-- When $\alpha C_f = k$ for $k : \mathbb{N}$ and $C_f > 0$, `cacheDiversity α C_f` reduces to
$1 - \alpha$. -/
theorem cacheDiversity_eq_one_sub_of_nat {C_f k : ℕ} {α : ℝ}
    (hCf : 0 < C_f) (hk : α * (C_f : ℝ) = (k : ℝ)) :
    cacheDiversity α C_f = 1 - α := by
  have hCf_ne : (C_f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hCf.ne'
  have hfloor : ⌊α * (C_f : ℝ)⌋₊ = k := by rw [hk, Nat.floor_natCast]
  rw [cacheDiversity_apply, hfloor, ← hk, mul_div_cancel_right₀ _ hCf_ne]

/-- At $\alpha = 0$ (Conventional CCUF), `cacheDiversity` equals $1$. -/
theorem cacheDiversity_zero (C_f : ℕ) : cacheDiversity 0 C_f = 1 := by simp

/-- At $\alpha = 1$ (Uncoded UUF) with $C_f > 0$, `cacheDiversity` equals $0$. -/
theorem cacheDiversity_one {C_f : ℕ} (hCf : 0 < C_f) :
    cacheDiversity 1 C_f = 0 := by
  rw [cacheDiversity_eq_one_sub_of_nat hCf (one_mul _), sub_self]

/-- Bounds and antitonicity of `cacheDiversity` for $0 < C_f$ and $\alpha_1 \le \alpha_2 \le 1$. -/
theorem cacheDiversity_bounds_and_antitone {C_f : ℕ} {α₁ α₂ : ℝ}
    (hCf : 0 < C_f) (hα₂ : α₂ ≤ 1) (h12 : α₁ ≤ α₂) :
    0 ≤ cacheDiversity α₂ C_f ∧
      cacheDiversity α₂ C_f ≤ cacheDiversity α₁ C_f ∧
      cacheDiversity α₁ C_f ≤ 1 := by
  have hCf_pos : (0 : ℝ) < (C_f : ℝ) := Nat.cast_pos.mpr hCf
  have hp2 : (popularCount α₂ C_f : ℝ) ≤ (C_f : ℝ) :=
    Nat.cast_le.mpr (popularCount_le_cacheSize hα₂ C_f)
  have hp12 : (popularCount α₁ C_f : ℝ) ≤ (popularCount α₂ C_f : ℝ) := by
    rw [popularCount_apply, popularCount_apply]
    exact Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg C_f)))
  refine ⟨?_, ?_, ?_⟩
  · rw [cacheDiversity_def, sub_nonneg, div_le_one hCf_pos]
    exact hp2
  · rw [cacheDiversity_def, cacheDiversity_def]
    linarith [div_le_div_of_nonneg_right hp12 hCf_pos.le]
  · rw [cacheDiversity_def]
    linarith [div_nonneg (Nat.cast_nonneg (popularCount α₁ C_f)) hCf_pos.le]

/-- Maximum non-redundant cache capacity ratio $\beta_{\max} = 1 / (\alpha (1 - N_s) + N_s)$. -/
def maxCacheCapacityRatio (N_s : ℕ) (α : ℝ) : ℝ :=
  1 / (α * (1 - (N_s : ℝ)) + (N_s : ℝ))

/-- Definitional expansion of `maxCacheCapacityRatio`. -/
theorem maxCacheCapacityRatio_def (N_s : ℕ) (α : ℝ) :
    maxCacheCapacityRatio N_s α = 1 / (α * (1 - (N_s : ℝ)) + (N_s : ℝ)) := by rfl

/-- Evaluation of `maxCacheCapacityRatio`. -/
@[simp, grind =]
theorem maxCacheCapacityRatio_apply (N_s : ℕ) (α : ℝ) :
    maxCacheCapacityRatio N_s α = (α * (1 - (N_s : ℝ)) + (N_s : ℝ))⁻¹ := one_div _

/-- For $1 \le N_s$ and $0 \le \alpha \le 1$, `maxCacheCapacityRatio N_s α` lies in
$[1 / N_s, 1]$. -/
theorem maxCacheCapacityRatio_bounds {N_s : ℕ} {α : ℝ}
    (hNs : 1 ≤ N_s) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    1 / (N_s : ℝ) ≤ maxCacheCapacityRatio N_s α ∧ maxCacheCapacityRatio N_s α ≤ 1 := by
  have hNs_real : (1 : ℝ) ≤ (N_s : ℝ) := Nat.one_le_cast.mpr hNs
  rw [maxCacheCapacityRatio_def]
  exact ⟨one_div_le_one_div_of_le (by nlinarith) (by nlinarith),
    (div_le_one (by nlinarith)).mpr (by nlinarith)⟩

/-- Library-saturation threshold: whenever $1 \le N_s$, $0 \le \alpha \le 1$, $0 < N_c$, and
$\beta_{\max} < C_f / N_c$, total cached file slots $N_p + N_a$ strictly exceed $N_c$. -/
theorem librarySize_lt_cachedCount_of_maxCacheCapacityRatio_lt {N_c N_s C_f : ℕ} {α : ℝ}
    (hNs : 1 ≤ N_s) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hNc : 0 < N_c)
    (hβ : maxCacheCapacityRatio N_s α < (C_f : ℝ) / (N_c : ℝ)) :
    N_c < popularCount α C_f + mediocreCount N_s α C_f := by
  have hNs_real : (1 : ℝ) ≤ (N_s : ℝ) := Nat.one_le_cast.mpr hNs
  have hden_pos : 0 < α * (1 - (N_s : ℝ)) + (N_s : ℝ) := by nlinarith
  rw [maxCacheCapacityRatio_def, div_lt_div_iff₀ hden_pos (Nat.cast_pos.mpr hNc), one_mul] at hβ
  have hp_le_Cf : popularCount α C_f ≤ C_f := popularCount_le_cacheSize hα₁ C_f
  have hp_le_mul : (popularCount α C_f : ℝ) ≤ α * (C_f : ℝ) := by
    rw [popularCount_apply]
    exact Nat.floor_le (mul_nonneg hα₀ (Nat.cast_nonneg C_f))
  have hcast : ((popularCount α C_f + mediocreCount N_s α C_f : ℕ) : ℝ) =
      (N_s : ℝ) * (C_f : ℝ) - ((N_s : ℝ) - 1) * (popularCount α C_f : ℝ) := by
    rw [Nat.cast_add, mediocreCount_def, Nat.cast_mul, Nat.cast_sub hp_le_Cf]; ring
  have hlt : (N_c : ℝ) < ((popularCount α C_f + mediocreCount N_s α C_f : ℕ) : ℝ) := by
    rw [hcast]; nlinarith
  exact Nat.cast_lt.mp hlt

/-! ### UAV Energy Consumption and Femtocell Handover Elimination -/

/-- UAV energy consumption in a single propagation regime (LoS or NLoS):
$E_{u_k}^{(m)}(t) = L_c P_T(t) \tau_p + L_c P_R(t) \tau_p + P_j^{(m)}(t) (\tau_f - \tau_p)$,
where $L_c$ is file size, $P_T, P_R$ are per-unit transmission and reception powers, $P_j$ is
ground-user link power, $\tau_p$ is UAV pause time, and $\tau_f$ is UAV flyby time. -/
def uavModeEnergy (L_c P_T P_R P_j τ_p τ_f : ℝ) : ℝ :=
  L_c * P_T * τ_p + L_c * P_R * τ_p + P_j * (τ_f - τ_p)

/-- Definitional expansion of `uavModeEnergy`. -/
theorem uavModeEnergy_def (L_c P_T P_R P_j τ_p τ_f : ℝ) :
    uavModeEnergy L_c P_T P_R P_j τ_p τ_f =
      L_c * P_T * τ_p + L_c * P_R * τ_p + P_j * (τ_f - τ_p) := by rfl

/-- Evaluation of `uavModeEnergy`. -/
@[simp, grind =]
theorem uavModeEnergy_apply (L_c P_T P_R P_j τ_p τ_f : ℝ) :
    uavModeEnergy L_c P_T P_R P_j τ_p τ_f =
      L_c * P_T * τ_p + L_c * P_R * τ_p + P_j * (τ_f - τ_p) := by rfl

/-- Nonnegativity of `uavModeEnergy` when $0 \le L_c, P_T, P_R, P_j$ and $0 \le \tau_p \le \tau_f$.
-/
theorem uavModeEnergy_nonneg {L_c P_T P_R P_j τ_p τ_f : ℝ}
    (hL : 0 ≤ L_c) (hPT : 0 ≤ P_T) (hPR : 0 ≤ P_R) (hPj : 0 ≤ P_j)
    (hτp : 0 ≤ τ_p) (hτ : τ_p ≤ τ_f) :
    0 ≤ uavModeEnergy L_c P_T P_R P_j τ_p τ_f := by
  rw [uavModeEnergy_def]
  exact add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg hL hPT) hτp) (mul_nonneg (mul_nonneg hL hPR) hτp))
    (mul_nonneg hPj (sub_nonneg.mpr hτ))

/-- When pause time is strictly less than flyby time ($\tau_p < \tau_f$), `uavModeEnergy` is
strictly monotone in the link power parameter $P_j$. -/
theorem uavModeEnergy_lt_of_power_lt (L_c P_T P_R : ℝ) {P₁ P₂ τ_p τ_f : ℝ}
    (hP : P₁ < P₂) (hτ : τ_p < τ_f) :
    uavModeEnergy L_c P_T P_R P₁ τ_p τ_f < uavModeEnergy L_c P_T P_R P₂ τ_p τ_f := by
  rw [uavModeEnergy_def, uavModeEnergy_def]
  linarith [mul_lt_mul_of_pos_right hP (sub_pos.mpr hτ)]

/-- LoS-averaged UAV energy consumption
$p_{\mathrm{LoS}} E_{u_k}^{(LoS)}(t) + (1 - p_{\mathrm{LoS}}) E_{u_k}^{(NLoS)}(t)$. -/
def uavAvgEnergyConsumption (pLoS L_c P_T P_R P_jLoS P_jNLoS τ_p τ_f : ℝ) : ℝ :=
  pLoS * uavModeEnergy L_c P_T P_R P_jLoS τ_p τ_f +
    (1 - pLoS) * uavModeEnergy L_c P_T P_R P_jNLoS τ_p τ_f

/-- Definitional expansion of `uavAvgEnergyConsumption`. -/
theorem uavAvgEnergyConsumption_def (pLoS L_c P_T P_R P_jLoS P_jNLoS τ_p τ_f : ℝ) :
    uavAvgEnergyConsumption pLoS L_c P_T P_R P_jLoS P_jNLoS τ_p τ_f =
      pLoS * uavModeEnergy L_c P_T P_R P_jLoS τ_p τ_f +
        (1 - pLoS) * uavModeEnergy L_c P_T P_R P_jNLoS τ_p τ_f := by rfl

/-- Decomposition of `uavAvgEnergyConsumption` into constant hover/transfer energy plus
LoS-weighted flyby link energy. -/
theorem uavAvgEnergyConsumption_eq_transfer_add_flyby
    (pLoS L_c P_T P_R P_jLoS P_jNLoS τ_p τ_f : ℝ) :
    uavAvgEnergyConsumption pLoS L_c P_T P_R P_jLoS P_jNLoS τ_p τ_f =
      L_c * (P_T + P_R) * τ_p + (pLoS * P_jLoS + (1 - pLoS) * P_jNLoS) * (τ_f - τ_p) := by
  rw [uavAvgEnergyConsumption_def, uavModeEnergy_def, uavModeEnergy_def]
  ring

/-- Nonnegativity and NLoS-excess strict antitonicity of `uavAvgEnergyConsumption`: for
$0 \le p_1 < p_2 \le 1$, $0 \le L_c, P_T, P_R, P_j^{(LoS)} < P_j^{(NLoS)}$, and
$0 \le \tau_p < \tau_f$, both average energy values are nonnegative and increasing LoS probability
strictly lowers UAV energy consumption. -/
theorem uavAvgEnergyConsumption_nonneg_and_strictAnti_pLoS
    {p₁ p₂ L_c P_T P_R P_jLoS P_jNLoS τ_p τ_f : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : p₂ ≤ 1) (hp12 : p₁ < p₂)
    (hL : 0 ≤ L_c) (hPT : 0 ≤ P_T) (hPR : 0 ≤ P_R)
    (hPj0 : 0 ≤ P_jLoS) (hPj : P_jLoS < P_jNLoS)
    (hτp : 0 ≤ τ_p) (hτ : τ_p < τ_f) :
    0 ≤ uavAvgEnergyConsumption p₁ L_c P_T P_R P_jLoS P_jNLoS τ_p τ_f ∧
      0 ≤ uavAvgEnergyConsumption p₂ L_c P_T P_R P_jLoS P_jNLoS τ_p τ_f ∧
      uavAvgEnergyConsumption p₂ L_c P_T P_R P_jLoS P_jNLoS τ_p τ_f <
        uavAvgEnergyConsumption p₁ L_c P_T P_R P_jLoS P_jNLoS τ_p τ_f := by
  have hp₁_le : p₁ ≤ 1 := hp12.le.trans hp₂
  have hp₂_nn : 0 ≤ p₂ := hp₁.trans hp12.le
  have hELoS : 0 ≤ uavModeEnergy L_c P_T P_R P_jLoS τ_p τ_f :=
    uavModeEnergy_nonneg hL hPT hPR hPj0 hτp hτ.le
  have hENLoS : 0 ≤ uavModeEnergy L_c P_T P_R P_jNLoS τ_p τ_f :=
    uavModeEnergy_nonneg hL hPT hPR (hPj0.trans hPj.le) hτp hτ.le
  have hElt : uavModeEnergy L_c P_T P_R P_jLoS τ_p τ_f <
      uavModeEnergy L_c P_T P_R P_jNLoS τ_p τ_f :=
    uavModeEnergy_lt_of_power_lt L_c P_T P_R hPj hτ
  refine ⟨add_nonneg (mul_nonneg hp₁ hELoS) (mul_nonneg (sub_nonneg.mpr hp₁_le) hENLoS),
    add_nonneg (mul_nonneg hp₂_nn hELoS) (mul_nonneg (sub_nonneg.mpr hp₂) hENLoS), ?_⟩
  rw [uavAvgEnergyConsumption_def, uavAvgEnergyConsumption_def]
  nlinarith

/-- Normalized user velocity ratio $\zeta = \upsilon / \upsilon_{\mathrm{th}}$. -/
def velocityRatio (v vTh : ℝ) : ℝ := v / vTh

/-- Definitional expansion of `velocityRatio`. -/
theorem velocityRatio_def (v vTh : ℝ) : velocityRatio v vTh = v / vTh := by rfl

/-- Evaluation of `velocityRatio`. -/
@[simp, grind =]
theorem velocityRatio_apply (v vTh : ℝ) : velocityRatio v vTh = v / vTh := by rfl

/-- Predicate stating that `ccufTransmissionMode` assigns a user to terrestrial femtocell service
(`.singleTransmission`, `.jointTransmission`, or `.parallelTransmission`), thereby incurring
cell-boundary femtocell handovers when moving across FAP coverage areas. -/
def TriggersFapHandover (isIndoor : Bool) (v vTh : ℝ) (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ)
    (sinrAvg sinrTh : ℝ) (isStationary : Bool) (l : ℕ) : Prop :=
  let m := ccufTransmissionMode isIndoor v vTh N_c N_s α C_f sinrAvg sinrTh isStationary l
  m = .singleTransmission ∨ m = .jointTransmission ∨ m = .parallelTransmission

/-- Definitional expansion of `TriggersFapHandover`. -/
theorem triggersFapHandover_def (isIndoor : Bool) (v vTh : ℝ) (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ)
    (sinrAvg sinrTh : ℝ) (isStationary : Bool) (l : ℕ) :
    TriggersFapHandover isIndoor v vTh N_c N_s α C_f sinrAvg sinrTh isStationary l ↔
      let m := ccufTransmissionMode isIndoor v vTh N_c N_s α C_f sinrAvg sinrTh isStationary l
      m = .singleTransmission ∨ m = .jointTransmission ∨ m = .parallelTransmission := by rfl

/-- Characterization of `TriggersFapHandover`. -/
@[simp, grind =]
theorem triggersFapHandover_iff (isIndoor : Bool) (v vTh : ℝ) (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ)
    (sinrAvg sinrTh : ℝ) (isStationary : Bool) (l : ℕ) :
    TriggersFapHandover isIndoor v vTh N_c N_s α C_f sinrAvg sinrTh isStationary l ↔
      (ccufTransmissionMode isIndoor v vTh N_c N_s α C_f sinrAvg sinrTh isStationary l =
          .singleTransmission ∨
        ccufTransmissionMode isIndoor v vTh N_c N_s α C_f sinrAvg sinrTh isStationary l =
          .jointTransmission ∨
        ccufTransmissionMode isIndoor v vTh N_c N_s α C_f sinrAvg sinrTh isStationary l =
          .parallelTransmission) := by rfl

/-- High-speed femtocell handover elimination: for $v_{\mathrm{th}} > 0$, whenever normalized
velocity satisfies $1 \le \zeta = \upsilon / \upsilon_{\mathrm{th}}$, an outdoor user is a
High-Speed User (`IsHighSpeedUser v vTh`) routed to `.uavTransmission`, eliminating all femtocell
handovers (`¬ TriggersFapHandover false ...`). -/
theorem not_triggersFapHandover_of_one_le_velocityRatio {v vTh : ℝ}
    (hvTh : 0 < vTh) (hζ : 1 ≤ velocityRatio v vTh)
    (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) (sinrAvg sinrTh : ℝ) (isStationary : Bool) (l : ℕ) :
    IsHighSpeedUser v vTh ∧
      ccufTransmissionMode false v vTh N_c N_s α C_f sinrAvg sinrTh isStationary l =
        .uavTransmission ∧
      ¬ TriggersFapHandover false v vTh N_c N_s α C_f sinrAvg sinrTh isStationary l := by
  have hv : vTh ≤ v := (one_le_div hvTh).mp hζ
  have hm := ccufTransmissionMode_outdoor_hsu hv N_c N_s α C_f sinrAvg sinrTh isStationary l
  refine ⟨isHighSpeedUser_iff v vTh |>.mpr hv, hm, ?_⟩
  rw [triggersFapHandover_iff, hm]
  decide

/-! ### Simultaneous Intended-Domain Non-Vacuity -/

private lemma rpow_neg_half_eq_inv_sqrt' {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow]

/-- Joint intended-domain non-vacuity theorem on the genuine $7$-cell hexagonal CCUF benchmark
($N_s = 7$, $(w, z) = (2, 1)$, $C_f = 10$, $\alpha = 1 / 5$, $\gamma = 1 / 2$, $N_c = 100$):
simultaneously inhabits and verifies the $7$-cell hexagonal cluster tiling, orthogonal segment
placement $Z$ of size $N_a \times 7 = 56 \times 7$, strict content growth $1 < \varkappa$, valid
probability ordering $0 < p_{uc} < p_{\mathrm{rw}}^{\mathrm{rep}} < p_{cc} < 1$, cache diversity
$\mathcal{CD} = 4 / 5$, and strict Euclidean squared-error centroid optimality on non-collinear
ground users in $\mathbb{R}^2$. -/
theorem ccuf_intended_domain_nonvacuity :
    ∃ (Z : Fin 7 → Matrix (Fin (mediocreCount 7 (1 / 5) 10)) (Fin 7) ℝ)
      (users : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      hexReuseFactor 2 1 = 7 ∧
      (hexSevenCellCluster (0, 0)).card = 7 ∧
      (hexSevenCellCluster (0, 0)).image hexColor7 = Finset.univ ∧
      IsOrthogonalSegmentPlacement Z ∧
      (∀ r : Fin 6, ∀ p : ℤ × ℤ,
        hexTiledPlacement7 Z (hexReuseShift (hexUnitDir r) 2 1 p) = hexTiledPlacement7 Z p) ∧
      1 < contentGrowthFactor 7 (1 / 5) 10 ∧
      0 < uncodedSuccessProb (zipfPopularity 100 (1 / 2)) 10 ∧
      uncodedSuccessProb (zipfPopularity 100 (1 / 2)) 10 <
        repairedRwCodedSuccessProb (zipfPopularity 100 (1 / 2)) 7 (1 / 5) 10 ∧
      repairedRwCodedSuccessProb (zipfPopularity 100 (1 / 2)) 7 (1 / 5) 10 <
        codedSimpleSuccessProb (zipfPopularity 100 (1 / 2)) 7 (1 / 5) 10 ∧
      codedSimpleSuccessProb (zipfPopularity 100 (1 / 2)) 7 (1 / 5) 10 < 1 ∧
      cacheDiversity (1 / 5) 10 = 4 / 5 ∧
      Function.Injective users ∧
      (∀ q ≠ uavClusterCentroid Finset.univ users,
        ProbabilityTheory.clusterWCSS Finset.univ users (uavClusterCentroid Finset.univ users) <
          ProbabilityTheory.clusterWCSS Finset.univ users q) := by
  let Z : Fin 7 → Matrix (Fin (mediocreCount 7 (1 / 5) 10)) (Fin 7) ℝ :=
    canonicalClusterPlacement (mediocreCount 7 (1 / 5) 10) 7
  let users : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0],
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0],
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]]
  obtain ⟨hp, hm, _, _⟩ := one_lt_literalDisplayedRwCodedProb_example
  have huc_pos : 0 < uncodedSuccessProb (zipfPopularity 100 (1 / 2)) 10 := by
    rw [uncodedSuccessProb_def]
    exact Finset.sum_pos' (fun l _ ↦ zipfPopularity_nonneg 100 (1 / 2) l)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
        (zipfPopularity_pos_iff 100 (1 / 2) 1).mpr (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)⟩
  have huc_lt_rw : uncodedSuccessProb (zipfPopularity 100 (1 / 2)) 10 <
      repairedRwCodedSuccessProb (zipfPopularity 100 (1 / 2)) 7 (1 / 5) 10 := by
    rw [uncodedSuccessProb_eq_popular_add_tail _ (by norm_num : (1 / 5 : ℝ) ≤ 1) 10,
      repairedRwCodedSuccessProb_def, hp, hm]
    let Z100 : ℝ := ∑ r ∈ Finset.Icc (1 : ℕ) 100, (r : ℝ) ^ (-(1 / 2 : ℝ))
    have hZ_pos : 0 < Z100 := by
      refine Finset.sum_pos (fun r hr ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hr).1) _
    have hsplit : Finset.Icc (3 : ℕ) 58 = Finset.Icc (3 : ℕ) 10 ∪ Finset.Icc (11 : ℕ) 58 := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (3 : ℕ) 10) (Finset.Icc (11 : ℕ) 58) := by
      rw [Finset.disjoint_left]; intro l h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    have h3_10_ub :
        ∑ l ∈ Finset.Icc (3 : ℕ) 10, zipfPopularity 100 (1 / 2) l ≤ (25 / 6 : ℝ) / Z100 := by
      have hsub4 : Finset.Icc (4 : ℕ) 10 = (Finset.Icc (3 : ℕ) 10).erase 3 := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_erase]; omega
      have hmem3 : (3 : ℕ) ∈ Finset.Icc (3 : ℕ) 10 := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      rw [← Finset.add_sum_erase _ _ hmem3, ← hsub4]
      have h3_le : zipfPopularity 100 (1 / 2) 3 ≤ (2 / 3 : ℝ) / Z100 := by
        rw [zipfPopularity_eq_div_sum (1 / 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
        change ((3 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) / Z100 ≤ (2 / 3 : ℝ) / Z100
        apply div_le_div_of_nonneg_right _ hZ_pos.le
        rw [rpow_neg_half_eq_inv_sqrt' (by norm_num),
          show (2 / 3 : ℝ) = ((3 / 2 : ℝ))⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num)
          ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))
      have h4_10_le : ∀ l ∈ Finset.Icc (4 : ℕ) 10,
          zipfPopularity 100 (1 / 2) l ≤ (1 / 2 : ℝ) / Z100 := fun l hl ↦ by
        have hlb := Finset.mem_Icc.mp hl
        rw [zipfPopularity_eq_div_sum (1 / 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
        change (l : ℝ) ^ (-(1 / 2 : ℝ)) / Z100 ≤ (1 / 2 : ℝ) / Z100
        apply div_le_div_of_nonneg_right _ hZ_pos.le
        rw [rpow_neg_half_eq_inv_sqrt' (Nat.cast_nonneg l), one_div]
        exact inv_anti₀ (by norm_num)
          ((Real.le_sqrt (by norm_num) (Nat.cast_nonneg l)).mpr
            (by exact_mod_cast (by omega : 4 ≤ l)))
      have hsum4 :
          ∑ l ∈ Finset.Icc (4 : ℕ) 10, zipfPopularity 100 (1 / 2) l ≤ (7 / 2 : ℝ) / Z100 := by
        calc ∑ l ∈ Finset.Icc (4 : ℕ) 10, zipfPopularity 100 (1 / 2) l
            ≤ ∑ _l ∈ Finset.Icc (4 : ℕ) 10, (1 / 2 : ℝ) / Z100 := Finset.sum_le_sum h4_10_le
          _ = (7 / 2 : ℝ) / Z100 := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring_nf
      linarith [show (2 / 3 : ℝ) / Z100 + (7 / 2 : ℝ) / Z100 = (25 / 6 : ℝ) / Z100 by ring]
    have h11_58_lb :
        6 / Z100 ≤ ∑ l ∈ Finset.Icc (11 : ℕ) 58, zipfPopularity 100 (1 / 2) l := by
      have hge : ∀ l ∈ Finset.Icc (11 : ℕ) 58,
          (1 / 8 : ℝ) / Z100 ≤ zipfPopularity 100 (1 / 2) l := fun l hl ↦ by
        have hlb := Finset.mem_Icc.mp hl
        rw [zipfPopularity_eq_div_sum (1 / 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
        change (1 / 8 : ℝ) / Z100 ≤ (l : ℝ) ^ (-(1 / 2 : ℝ)) / Z100
        apply div_le_div_of_nonneg_right _ hZ_pos.le
        rw [rpow_neg_half_eq_inv_sqrt' (Nat.cast_nonneg l), one_div]
        have hsqrt_le : Real.sqrt (l : ℝ) ≤ 8 := by
          calc Real.sqrt (l : ℝ) ≤ Real.sqrt (64 : ℝ) :=
                Real.sqrt_le_sqrt (by exact_mod_cast (by omega : l ≤ 64))
            _ = 8 := by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        exact inv_anti₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) hsqrt_le
      calc (6 : ℝ) / Z100
          = ∑ _l ∈ Finset.Icc (11 : ℕ) 58, (1 / 8 : ℝ) / Z100 := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring_nf
        _ ≤ ∑ l ∈ Finset.Icc (11 : ℕ) 58, zipfPopularity 100 (1 / 2) l := Finset.sum_le_sum hge
    have havg_gt : (1 / 2 : ℝ) < avgNewSegmentProb 7 := by
      have hg := mul_avgNewSegmentProb_eq_geom (N_s := 7) (by omega)
      simp only [Nat.cast_ofNat] at hg
      have hsub7 : 7 - 1 = 6 := rfl
      rw [hsub7] at hg
      have hnum : (7 / 2 : ℝ) < 1 + (7 - 1) * (1 - ((7 - 2 : ℝ) / (7 - 1)) ^ 6) := by norm_num
      linarith
    have havg_lt : avgNewSegmentProb 7 < 1 := avgNewSegmentProb_lt_one (by omega)
    change _ + ∑ l ∈ Finset.Icc (3 : ℕ) 10, _ < _ + avgNewSegmentProb 7 * ∑ l ∈ Finset.Icc 3 58, _
    rw [hsplit, Finset.sum_union hdisj]
    have hdiff : (1 - avgNewSegmentProb 7) *
        ∑ l ∈ Finset.Icc (3 : ℕ) 10, zipfPopularity 100 (1 / 2) l <
        avgNewSegmentProb 7 *
        ∑ l ∈ Finset.Icc (11 : ℕ) 58, zipfPopularity 100 (1 / 2) l := by
      have h1 : (1 - avgNewSegmentProb 7) *
          ∑ l ∈ Finset.Icc (3 : ℕ) 10, zipfPopularity 100 (1 / 2) l ≤
          (1 / 2 : ℝ) * ((25 / 6 : ℝ) / Z100) :=
        mul_le_mul (by linarith) h3_10_ub
          (Finset.sum_nonneg fun l _ ↦ zipfPopularity_nonneg 100 (1 / 2) l) (by norm_num)
      have h2 : (1 / 2 : ℝ) * (6 / Z100) <
          avgNewSegmentProb 7 *
          ∑ l ∈ Finset.Icc (11 : ℕ) 58, zipfPopularity 100 (1 / 2) l :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right havg_gt (div_pos (by norm_num) hZ_pos))
          (mul_le_mul_of_nonneg_left h11_58_lb (by linarith))
      have hmid : (1 / 2 : ℝ) * ((25 / 6 : ℝ) / Z100) < (1 / 2 : ℝ) * (6 / Z100) := by
        have hpos_inv : 0 < 1 / Z100 := one_div_pos.mpr hZ_pos
        nlinarith [show (1 / 2 : ℝ) * ((25 / 6 : ℝ) / Z100) = (25 / 12 : ℝ) * (1 / Z100) by ring,
          show (1 / 2 : ℝ) * (6 / Z100) = 3 * (1 / Z100) by ring]
      exact h1.trans_lt (hmid.trans h2)
    linarith
  have hcc_lt_one : codedSimpleSuccessProb (zipfPopularity 100 (1 / 2)) 7 (1 / 5) 10 < 1 := by
    rw [codedSimpleSuccessProb_eq_sum_Icc, hp, hm]
    refine lt_of_lt_of_eq ?_ (sum_zipfPopularity_eq_one (N_c := 100) (by omega) (1 / 2))
    exact Finset.sum_lt_sum_of_subset
      (Finset.Icc_subset_Icc_right (by omega : 2 + 56 ≤ 100))
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      (show (100 : ℕ) ∉ Finset.Icc 1 (2 + 56) by rw [Finset.mem_Icc]; omega)
      ((zipfPopularity_pos_iff 100 (1 / 2) 100).mpr (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      fun l _ _ ↦ zipfPopularity_nonneg 100 (1 / 2) l
  have hdiv : cacheDiversity (1 / 5) 10 = 4 / 5 := by
    rw [cacheDiversity_def, hp]; norm_num
  have husers_inj : Function.Injective users := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij; simp [users] at h0
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij; simp [users] at h1
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij; simp [users] at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij; simp [users] at h0
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij; simp [users] at h1
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij; simp [users] at h0
  refine ⟨Z, users, hexReuseFactor_two_one, card_hexSevenCellCluster (0, 0),
    image_hexColor7_hexSevenCellCluster (0, 0),
    isOrthogonalSegmentPlacement_canonicalClusterPlacement (mediocreCount 7 (1 / 5) 10) 7,
    hexTiledPlacement7_hexReuseShift Z,
    one_lt_contentGrowthFactor (by omega) (by rw [hp]; omega),
    huc_pos, huc_lt_rw,
    repairedRwCodedSuccessProb_lt_codedSimpleSuccessProb_zipf (by omega) (by rw [hm]; omega)
      (by rw [hp]; omega),
    hcc_lt_one, hdiv, husers_inj,
    fun q hq ↦ clusterWCSS_uavClusterCentroid_lt_of_ne Finset.univ_nonempty users hq⟩

end Papers.arxiv_2101_11787
