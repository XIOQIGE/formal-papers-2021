module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh-Hieu Tran, Symeon Chatzinotas, Björn
   Ottersten, "Satellite- and Cache-assisted UAV: A Joint Cache Placement, Resource Allocation,
   and Trajectory Optimization for 6G Aerial Networks", arXiv:2106.05016 (v1),
   https://arxiv.org/abs/2106.05016. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05016.Subproblems

/-!
# Objective Functionals and General-Slack Surrogate Bounds for Algorithm 1

This module defines the max-min throughput objective functional
$\Xi(\boldsymbol{\eta}, \mathbf{b}, \mathbf{p}, \mathbf{q})$ of problem $\mathcal{P}_1$ together
with the general-slack and tight-slack surrogate lower-bound functionals for Subproblem 2
($\mathcal{P}_{1.1}^{\mathbf{b}, \mathbf{p}}$) and Subproblem 3 ($\mathcal{P}_{1.2}^{\mathbf{q}}$)
used in the convergence proof of Proposition 1 (`SatUAVCache_Arxiv.tex`, Section III-E1).

## Main declarations
* `minUserThroughput_mono`, `minUserThroughput_nonneg`, `minUserThroughput_pos`: order and
  positivity properties of $\min_{k \in \mathcal{K}} \Upsilon_{2k}$.
* `xiObjective`, `xiObjective_le_userThroughput`, `le_xiObjective_iff`, `xiObjective_nonneg`:
  true max-min objective $\Xi(\boldsymbol{\eta}, \mathbf{b}, \mathbf{p}, \mathbf{q})$.
* `xiBpSlackLowerBound`, `xiBpSlackLowerBound_self`, `xiBpSlackLowerBound_le_xiObjective`,
  `xiObjective_step3_slack_le`, `xiBpLowerBound`, `xiBpLowerBound_self`,
  `xiBpLowerBound_le_xiObjective`, `xiObjective_step3_le`: general-slack and tight-slack Step 3
  surrogate functionals $\Xi_{\mathrm{lb}}^{\mathbf{b}, \mathbf{p}}$, tightness $(i2)$, global
  majorization $(i4)$ via **Lemma 2**, and Step 3 monotonicity.
* `xiTrajSlackLowerBound`, `xiTrajSlackLowerBound_self`, `xiTrajSlackLowerBound_le_xiObjective`,
  `xiObjective_step4_slack_le`, `xiTrajLowerBound`, `xiTrajLowerBound_self`,
  `xiTrajLowerBound_le_xiObjective`, `xiObjective_step4_le`: general-slack and tight-slack Step 4
  surrogate functionals $\Xi_{\mathrm{lb}}^{\mathbf{q}}$, tightness $(i5)$, global majorization
  $(i7)$ via **Lemma 3**, and Step 4 monotonicity.
-/

public section

open Set Real

namespace Papers.arxiv_2106_05016

/-! ### Max-Min Objective and Surrogate Lower-Bound Functionals -/

/-- `minUserThroughput` is monotone with respect to pointwise inequalities on the per-user
throughput vector $\Upsilon$. -/
theorem minUserThroughput_mono {K : ℕ} [NeZero K] {Υ₁ Υ₂ : Fin K → ℝ}
    (h : ∀ k : Fin K, Υ₁ k ≤ Υ₂ k) :
    minUserThroughput Υ₁ ≤ minUserThroughput Υ₂ := by
  rw [le_minUserThroughput_iff]
  intro k
  exact (minUserThroughput_le Υ₁ k).trans (h k)

/-- `minUserThroughput` is nonnegative whenever every user's throughput is nonnegative. -/
theorem minUserThroughput_nonneg {K : ℕ} [NeZero K] {Υ : Fin K → ℝ}
    (h : ∀ k : Fin K, 0 ≤ Υ k) :
    0 ≤ minUserThroughput Υ :=
  le_minUserThroughput_iff.mpr h

/-- `minUserThroughput` is strictly positive whenever every user's throughput is strictly
positive. -/
theorem minUserThroughput_pos {K : ℕ} [NeZero K] {Υ : Fin K → ℝ}
    (h : ∀ k : Fin K, 0 < Υ k) :
    0 < minUserThroughput Υ := by
  rw [minUserThroughput_def, Finset.lt_inf'_iff]
  intro k _
  exact h k

/-- Objective functional $\Xi(\boldsymbol{\eta}, \mathbf{b}, \mathbf{p}, \mathbf{q}) =
\min_{k \in \mathcal{K}} \Upsilon_{2k}$ of problem $\mathcal{P}_1$ evaluated at cache placement
$\boldsymbol{\eta}$, bandwidth allocation $\mathbf{b}$, power allocation $\mathbf{p}$, and UAV
trajectory $\mathbf{q}$. -/
noncomputable def xiObjective {N K F : ℕ} [NeZero K] (δ_t B_2k β₀ H_u α σ_sq : ℝ)
    (P_kf : Fin K → ℝ) (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ)
    (w : Fin K → EuclideanPlane) (η : Fin F → ℝ) (b p : Fin N → Fin K → ℝ)
    (q : Fin (N + 1) → EuclideanPlane) : ℝ :=
  minUserThroughput (fun k ↦
    userThroughput δ_t (P_kf k) (η (req k)) (n_1k k) (n_2k k)
      (fun n ↦ accessRateLowerBound (b n k) B_2k (p n k) β₀ H_u α σ_sq (q n.succ) (w k)))

/-- Unfolding lemma for `xiObjective`. -/
theorem xiObjective_def {N K F : ℕ} [NeZero K] (δ_t B_2k β₀ H_u α σ_sq : ℝ)
    (P_kf : Fin K → ℝ) (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ)
    (w : Fin K → EuclideanPlane) (η : Fin F → ℝ) (b p : Fin N → Fin K → ℝ)
    (q : Fin (N + 1) → EuclideanPlane) :
    xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b p q =
      minUserThroughput (fun k ↦
        userThroughput δ_t (P_kf k) (η (req k)) (n_1k k) (n_2k k)
          (fun n ↦ accessRateLowerBound (b n k) B_2k (p n k) β₀ H_u α σ_sq (q n.succ) (w k))) := by
  rfl

/-- The max-min objective `xiObjective` is bounded above by every individual ground user's
throughput. -/
theorem xiObjective_le_userThroughput {N K F : ℕ} [NeZero K] (δ_t B_2k β₀ H_u α σ_sq : ℝ)
    (P_kf : Fin K → ℝ) (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ)
    (w : Fin K → EuclideanPlane) (η : Fin F → ℝ) (b p : Fin N → Fin K → ℝ)
    (q : Fin (N + 1) → EuclideanPlane) (k : Fin K) :
    xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b p q ≤
      userThroughput δ_t (P_kf k) (η (req k)) (n_1k k) (n_2k k)
        (fun n ↦ accessRateLowerBound (b n k) B_2k (p n k) β₀ H_u α σ_sq (q n.succ) (w k)) := by
  rw [xiObjective_def]
  exact minUserThroughput_le _ k

/-- A threshold $\chi$ is at most `xiObjective` if and only if $\chi$ does not exceed any user's
throughput. -/
theorem le_xiObjective_iff {N K F : ℕ} [NeZero K] {δ_t B_2k β₀ H_u α σ_sq : ℝ}
    {P_kf : Fin K → ℝ} {req : Fin K → Fin F} {n_1k n_2k : Fin K → ℕ}
    {w : Fin K → EuclideanPlane} {η : Fin F → ℝ} {b p : Fin N → Fin K → ℝ}
    {q : Fin (N + 1) → EuclideanPlane} {χ : ℝ} :
    χ ≤ xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b p q ↔
      ∀ k : Fin K,
        χ ≤ userThroughput δ_t (P_kf k) (η (req k)) (n_1k k) (n_2k k)
          (fun n ↦ accessRateLowerBound (b n k) B_2k (p n k) β₀ H_u α σ_sq (q n.succ) (w k)) := by
  rw [xiObjective_def, le_minUserThroughput_iff]

/-- `xiObjective` is nonnegative whenever system parameters, bandwidths, powers, and relaxed cache
placement variables are nonnegative. -/
theorem xiObjective_nonneg {N K F : ℕ} [NeZero K] {δ_t B_2k β₀ H_u α σ_sq : ℝ}
    {P_kf : Fin K → ℝ} {req : Fin K → Fin F} {n_1k n_2k : Fin K → ℕ}
    {w : Fin K → EuclideanPlane} {η : Fin F → ℝ} {b p : Fin N → Fin K → ℝ}
    {q : Fin (N + 1) → EuclideanPlane} (hδ : 0 ≤ δ_t) (hB : 0 ≤ B_2k) (hβ : 0 < β₀)
    (hH : 0 < H_u) (hσ : 0 < σ_sq) (hP : ∀ k : Fin K, 0 ≤ P_kf k)
    (hη : IsRelaxedCachePlacement η) (hb : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ b n k)
    (hp : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ p n k) :
    0 ≤ xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b p q := by
  have hη' := isRelaxedCachePlacement_iff.mp hη
  rw [xiObjective_def]
  refine minUserThroughput_nonneg fun k ↦ ?_
  exact userThroughput_nonneg hδ (hP k) (hη' (req k)).1 (hη' (req k)).2 (n_1k k) (n_2k k)
    fun n ↦ accessRateLowerBound_nonneg (hb n k) hB (hp n k) hβ hH hσ

/-! ### Step 3 Surrogate Lower Bounds (General Slack and Tight-Slack Specialization) -/

/-- General-slack surrogate objective functional
$\Xi_{\mathrm{lb}}^{\mathbf{b}, \mathbf{p}}(\boldsymbol{\eta}, \mathbf{b}, \bar{\boldsymbol{\Phi}})
= \min_{k \in \mathcal{K}} \widehat{\zeta}_{\mathbf{b}, \mathbf{p}}^n$ of the convexified
bandwidth and transmit power subproblem $\mathcal{P}_{1.1}^{\mathbf{b}, \mathbf{p}}$ expanded
around reference $(\mathbf{b}^{(j)}, \bar{\boldsymbol{\Phi}}^{(j)})$ with explicit slack
variables $\bar{\boldsymbol{\Phi}}$. -/
noncomputable def xiBpSlackLowerBound {N K F : ℕ} [NeZero K] (δ_t B_2k : ℝ)
    (P_kf : Fin K → ℝ) (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ)
    (η : Fin F → ℝ) (b_j φ_j b φ_bar : Fin N → Fin K → ℝ) : ℝ :=
  minUserThroughput (fun k ↦
    zetaHatPower δ_t (P_kf k) B_2k (η (req k)) (n_1k k) (n_2k k)
      (fun n ↦ b_j n k) (fun n ↦ φ_j n k) (fun n ↦ b n k) (fun n ↦ φ_bar n k))

/-- Unfolding lemma for `xiBpSlackLowerBound`. -/
theorem xiBpSlackLowerBound_def {N K F : ℕ} [NeZero K] (δ_t B_2k : ℝ)
    (P_kf : Fin K → ℝ) (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ)
    (η : Fin F → ℝ) (b_j φ_j b φ_bar : Fin N → Fin K → ℝ) :
    xiBpSlackLowerBound δ_t B_2k P_kf req n_1k n_2k η b_j φ_j b φ_bar =
      minUserThroughput (fun k ↦
        zetaHatPower δ_t (P_kf k) B_2k (η (req k)) (n_1k k) (n_2k k)
          (fun n ↦ b_j n k) (fun n ↦ φ_j n k) (fun n ↦ b n k) (fun n ↦ φ_bar n k)) := by
  rfl

/-- **Step 3 tightness $(i2)$ for general slack**: evaluating `xiBpSlackLowerBound` at
$(\mathbf{b}^{(j)}, \Phi_{\mathbf{p}}(\mathbf{p}^{(j)}, \mathbf{q}))$ recovers
`xiObjective`. -/
@[simp]
theorem xiBpSlackLowerBound_self {N K F : ℕ} [NeZero K] (δ_t B_2k β₀ H_u α σ_sq : ℝ)
    (P_kf : Fin K → ℝ) (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ)
    (w : Fin K → EuclideanPlane) (η : Fin F → ℝ) (b_j p_j : Fin N → Fin K → ℝ)
    (q : Fin (N + 1) → EuclideanPlane) :
    xiBpSlackLowerBound δ_t B_2k P_kf req n_1k n_2k η b_j
        (fun n k ↦ phiPower (p_j n k) β₀ H_u α σ_sq (q n.succ) (w k)) b_j
        (fun n k ↦ phiPower (p_j n k) β₀ H_u α σ_sq (q n.succ) (w k)) =
      xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b_j p_j q := by
  rw [xiBpSlackLowerBound_def, xiObjective_def]
  congr 1
  ext k
  rw [zetaHatPower_self, zetaBarPower_eq_userThroughput]
  congr 1
  ext n
  rw [accessRateLowerBound_eq_mul_phiPower]

/-- **Step 3 global lower-bound property $(i4)$ for general slack**: for any reference
$(\mathbf{b}^{(j)}, \bar{\boldsymbol{\Phi}}^{(j)})$ and any candidate
$(\mathbf{b}, \mathbf{p}, \bar{\boldsymbol{\Phi}})$ satisfying the slack constraint
$\bar{\Phi}_{\mathbf{p}}^n \le \Phi_{\mathbf{p}}^n(p_{2k}^n)$ (`Eq. (27)`),
`xiBpSlackLowerBound` lower-bounds `xiObjective`. -/
theorem xiBpSlackLowerBound_le_xiObjective {N K F : ℕ} [NeZero K]
    {δ_t B_2k β₀ H_u α σ_sq : ℝ} {P_kf : Fin K → ℝ} {req : Fin K → Fin F}
    {n_1k n_2k : Fin K → ℕ} {w : Fin K → EuclideanPlane} {η : Fin F → ℝ}
    {b_j φ_j b φ_bar p : Fin N → Fin K → ℝ} {q : Fin (N + 1) → EuclideanPlane}
    (hδ : 0 ≤ δ_t) (hB : 0 ≤ B_2k) (hP : ∀ k : Fin K, 0 ≤ P_kf k)
    (hη : IsRelaxedCachePlacement η) (hb : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ b n k)
    (hφ : ∀ n : Fin N, ∀ k : Fin K,
      φ_bar n k ≤ phiPower (p n k) β₀ H_u α σ_sq (q n.succ) (w k)) :
    xiBpSlackLowerBound δ_t B_2k P_kf req n_1k n_2k η b_j φ_j b φ_bar ≤
      xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b p q := by
  have hη' := isRelaxedCachePlacement_iff.mp hη
  rw [xiBpSlackLowerBound_def, xiObjective_def]
  refine minUserThroughput_mono fun k ↦ ?_
  exact zetaHatPower_le_userThroughput hδ (hP k) hB (hη' (req k)).1 (hη' (req k)).2
    (n_1k k) (n_2k k) (fun n ↦ b_j n k) (fun n ↦ φ_j n k)
    (fun n ↦ hb n k) (fun n ↦ hφ n k)

/-- **Step 3 monotonicity chain with general slack**: combining tightness $(i2)$, surrogate
improvement $(i3)$ for an arbitrary feasible slack $\bar{\boldsymbol{\Phi}}^{(j+1)} \le
\Phi_{\mathbf{p}}(\mathbf{p}^{(j+1)}, \mathbf{q}^{(j)})$, and global lower bound $(i4)$. -/
theorem xiObjective_step3_slack_le {N K F : ℕ} [NeZero K]
    {δ_t B_2k β₀ H_u α σ_sq : ℝ} {P_kf : Fin K → ℝ} {req : Fin K → Fin F}
    {n_1k n_2k : Fin K → ℕ} {w : Fin K → EuclideanPlane} {η_next : Fin F → ℝ}
    {b_j p_j b_next p_next φ_next : Fin N → Fin K → ℝ} {q_j : Fin (N + 1) → EuclideanPlane}
    (hδ : 0 ≤ δ_t) (hB : 0 ≤ B_2k) (hP : ∀ k : Fin K, 0 ≤ P_kf k)
    (hη : IsRelaxedCachePlacement η_next)
    (hb : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ b_next n k)
    (hφ : ∀ n : Fin N, ∀ k : Fin K,
      φ_next n k ≤ phiPower (p_next n k) β₀ H_u α σ_sq (q_j n.succ) (w k))
    (h_opt :
      xiBpSlackLowerBound δ_t B_2k P_kf req n_1k n_2k η_next b_j
          (fun n k ↦ phiPower (p_j n k) β₀ H_u α σ_sq (q_j n.succ) (w k)) b_j
          (fun n k ↦ phiPower (p_j n k) β₀ H_u α σ_sq (q_j n.succ) (w k)) ≤
        xiBpSlackLowerBound δ_t B_2k P_kf req n_1k n_2k η_next b_j
          (fun n k ↦ phiPower (p_j n k) β₀ H_u α σ_sq (q_j n.succ) (w k)) b_next φ_next) :
    xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η_next b_j p_j q_j ≤
      xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η_next b_next p_next q_j := by
  calc
    xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η_next b_j p_j q_j =
        xiBpSlackLowerBound δ_t B_2k P_kf req n_1k n_2k η_next b_j
          (fun n k ↦ phiPower (p_j n k) β₀ H_u α σ_sq (q_j n.succ) (w k)) b_j
          (fun n k ↦ phiPower (p_j n k) β₀ H_u α σ_sq (q_j n.succ) (w k)) :=
      (xiBpSlackLowerBound_self δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η_next b_j p_j
        q_j).symm
    _ ≤ xiBpSlackLowerBound δ_t B_2k P_kf req n_1k n_2k η_next b_j
          (fun n k ↦ phiPower (p_j n k) β₀ H_u α σ_sq (q_j n.succ) (w k)) b_next φ_next := h_opt
    _ ≤ xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η_next b_next p_next q_j :=
      xiBpSlackLowerBound_le_xiObjective hδ hB hP hη hb hφ

/-- Surrogate objective functional $\Xi_{\mathrm{lb}}^{\mathbf{b}, \mathbf{p}}(\boldsymbol{\eta},
\mathbf{b}, \mathbf{p}, \mathbf{q}) = \min_{k \in \mathcal{K}}
\widehat{\zeta}_{\mathbf{b}, \mathbf{p}}^n$ of the convexified bandwidth and transmit power
subproblem $\mathcal{P}_{1.1}^{\mathbf{b}, \mathbf{p}}$ expanded around reference iterate
$(\mathbf{b}^{(j)}, \mathbf{p}^{(j)})$ with tight spectral-efficiency slack
$\bar{\Phi}_{\mathbf{p}}^n = \Phi_{\mathbf{p}}^n(p_{2k}^n)$. -/
noncomputable def xiBpLowerBound {N K F : ℕ} [NeZero K] (δ_t B_2k β₀ H_u α σ_sq : ℝ)
    (P_kf : Fin K → ℝ) (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ)
    (w : Fin K → EuclideanPlane) (η : Fin F → ℝ) (b_j p_j b p : Fin N → Fin K → ℝ)
    (q : Fin (N + 1) → EuclideanPlane) : ℝ :=
  minUserThroughput (fun k ↦
    zetaHatPower δ_t (P_kf k) B_2k (η (req k)) (n_1k k) (n_2k k)
      (fun n ↦ b_j n k)
      (fun n ↦ phiPower (p_j n k) β₀ H_u α σ_sq (q n.succ) (w k))
      (fun n ↦ b n k)
      (fun n ↦ phiPower (p n k) β₀ H_u α σ_sq (q n.succ) (w k)))

/-- Unfolding lemma for `xiBpLowerBound`. -/
theorem xiBpLowerBound_def {N K F : ℕ} [NeZero K] (δ_t B_2k β₀ H_u α σ_sq : ℝ)
    (P_kf : Fin K → ℝ) (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ)
    (w : Fin K → EuclideanPlane) (η : Fin F → ℝ) (b_j p_j b p : Fin N → Fin K → ℝ)
    (q : Fin (N + 1) → EuclideanPlane) :
    xiBpLowerBound δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b_j p_j b p q =
      minUserThroughput (fun k ↦
        zetaHatPower δ_t (P_kf k) B_2k (η (req k)) (n_1k k) (n_2k k)
          (fun n ↦ b_j n k)
          (fun n ↦ phiPower (p_j n k) β₀ H_u α σ_sq (q n.succ) (w k))
          (fun n ↦ b n k)
          (fun n ↦ phiPower (p n k) β₀ H_u α σ_sq (q n.succ) (w k))) := by
  rfl

/-- `xiBpLowerBound` is the tight-slack specialization of `xiBpSlackLowerBound`. -/
theorem xiBpLowerBound_eq_xiBpSlackLowerBound {N K F : ℕ} [NeZero K]
    (δ_t B_2k β₀ H_u α σ_sq : ℝ) (P_kf : Fin K → ℝ) (req : Fin K → Fin F)
    (n_1k n_2k : Fin K → ℕ) (w : Fin K → EuclideanPlane) (η : Fin F → ℝ)
    (b_j p_j b p : Fin N → Fin K → ℝ) (q : Fin (N + 1) → EuclideanPlane) :
    xiBpLowerBound δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b_j p_j b p q =
      xiBpSlackLowerBound δ_t B_2k P_kf req n_1k n_2k η b_j
        (fun n k ↦ phiPower (p_j n k) β₀ H_u α σ_sq (q n.succ) (w k)) b
        (fun n k ↦ phiPower (p n k) β₀ H_u α σ_sq (q n.succ) (w k)) := by
  rfl

/-- **Step 3 tightness $(i2)$**: evaluating the bandwidth and power surrogate objective
$\Xi_{\mathrm{lb}}^{\mathbf{b}, \mathbf{p}}$ at the expansion point
$(\mathbf{b}, \mathbf{p}) = (\mathbf{b}^{(j)}, \mathbf{p}^{(j)})$ recovers the exact objective
$\Xi(\boldsymbol{\eta}, \mathbf{b}^{(j)}, \mathbf{p}^{(j)}, \mathbf{q})$. -/
@[simp]
theorem xiBpLowerBound_self {N K F : ℕ} [NeZero K] (δ_t B_2k β₀ H_u α σ_sq : ℝ)
    (P_kf : Fin K → ℝ) (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ)
    (w : Fin K → EuclideanPlane) (η : Fin F → ℝ) (b_j p_j : Fin N → Fin K → ℝ)
    (q : Fin (N + 1) → EuclideanPlane) :
    xiBpLowerBound δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b_j p_j b_j p_j q =
      xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b_j p_j q :=
  xiBpSlackLowerBound_self δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b_j p_j q

/-- **Step 3 global lower-bound property $(i4)$**: for any reference iterate
$(\mathbf{b}^{(j)}, \mathbf{p}^{(j)})$ and candidate $(\mathbf{b}, \mathbf{p})$, the surrogate
objective $\Xi_{\mathrm{lb}}^{\mathbf{b}, \mathbf{p}}$ is a lower bound on the true objective
$\Xi(\boldsymbol{\eta}, \mathbf{b}, \mathbf{p}, \mathbf{q})$. -/
theorem xiBpLowerBound_le_xiObjective {N K F : ℕ} [NeZero K]
    {δ_t B_2k β₀ H_u α σ_sq : ℝ} {P_kf : Fin K → ℝ} {req : Fin K → Fin F}
    {n_1k n_2k : Fin K → ℕ} {w : Fin K → EuclideanPlane} {η : Fin F → ℝ}
    {b_j p_j b p : Fin N → Fin K → ℝ} {q : Fin (N + 1) → EuclideanPlane}
    (hδ : 0 ≤ δ_t) (hB : 0 ≤ B_2k) (hP : ∀ k : Fin K, 0 ≤ P_kf k)
    (hη : IsRelaxedCachePlacement η) (hb : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ b n k) :
    xiBpLowerBound δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b_j p_j b p q ≤
      xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b p q :=
  xiBpSlackLowerBound_le_xiObjective hδ hB hP hη hb (fun _ _ ↦ le_rfl)

/-- **Step 3 monotonicity chain**: combining tightness $(i2)$, surrogate improvement $(i3)$, and
the global lower bound $(i4)$ proves
$\Xi(\boldsymbol{\eta}^{(j+1)}, \mathbf{b}^{(j)}, \mathbf{p}^{(j)}, \mathbf{q}^{(j)}) \le
\Xi(\boldsymbol{\eta}^{(j+1)}, \mathbf{b}^{(j+1)}, \mathbf{p}^{(j+1)}, \mathbf{q}^{(j)})$. -/
theorem xiObjective_step3_le {N K F : ℕ} [NeZero K]
    {δ_t B_2k β₀ H_u α σ_sq : ℝ} {P_kf : Fin K → ℝ} {req : Fin K → Fin F}
    {n_1k n_2k : Fin K → ℕ} {w : Fin K → EuclideanPlane} {η_next : Fin F → ℝ}
    {b_j p_j b_next p_next : Fin N → Fin K → ℝ} {q_j : Fin (N + 1) → EuclideanPlane}
    (hδ : 0 ≤ δ_t) (hB : 0 ≤ B_2k) (hP : ∀ k : Fin K, 0 ≤ P_kf k)
    (hη : IsRelaxedCachePlacement η_next)
    (hb : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ b_next n k)
    (h_opt :
      xiBpLowerBound δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η_next b_j p_j b_j p_j q_j ≤
        xiBpLowerBound δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η_next
          b_j p_j b_next p_next q_j) :
    xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η_next b_j p_j q_j ≤
      xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η_next b_next p_next q_j :=
  xiObjective_step3_slack_le hδ hB hP hη hb (fun _ _ ↦ le_rfl) h_opt

/-! ### Step 4 Surrogate Lower Bounds (General Slack and Tight-Slack Specialization) -/

/-- General-slack surrogate objective functional
$\Xi_{\mathrm{lb}}^{\mathbf{q}}(\boldsymbol{\eta}, \mathbf{b}, \mathbf{p}, \boldsymbol{\nu}) =
\min_{k \in \mathcal{K}} \hat{\zeta}_{\mathbf{q}}^n$ of the convexified UAV trajectory
subproblem $\mathcal{P}_{1.2}^{\mathbf{q}}$ expanded around reference slack $\boldsymbol{\nu}^{(j)}$
with explicit slack variables $\boldsymbol{\nu}$. -/
noncomputable def xiTrajSlackLowerBound {N K F : ℕ} [NeZero K] (δ_t B_2k β₀ σ_sq : ℝ)
    (P_kf : Fin K → ℝ) (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ)
    (η : Fin F → ℝ) (b p ν_j ν : Fin N → Fin K → ℝ) : ℝ :=
  minUserThroughput (fun k ↦
    zetaHatTraj δ_t (P_kf k) B_2k (η (req k)) (n_1k k) (n_2k k)
      (fun n ↦ b n k) (fun n ↦ psiParam (p n k) β₀ σ_sq) (fun n ↦ ν_j n k) (fun n ↦ ν n k))

/-- Unfolding lemma for `xiTrajSlackLowerBound`. -/
theorem xiTrajSlackLowerBound_def {N K F : ℕ} [NeZero K] (δ_t B_2k β₀ σ_sq : ℝ)
    (P_kf : Fin K → ℝ) (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ)
    (η : Fin F → ℝ) (b p ν_j ν : Fin N → Fin K → ℝ) :
    xiTrajSlackLowerBound δ_t B_2k β₀ σ_sq P_kf req n_1k n_2k η b p ν_j ν =
      minUserThroughput (fun k ↦
        zetaHatTraj δ_t (P_kf k) B_2k (η (req k)) (n_1k k) (n_2k k)
          (fun n ↦ b n k) (fun n ↦ psiParam (p n k) β₀ σ_sq) (fun n ↦ ν_j n k)
          (fun n ↦ ν n k)) := by
  rfl

/-- **Step 4 tightness $(i5)$ for general slack**: evaluating `xiTrajSlackLowerBound` at the tight
reference slack $\nu_{2k}^{n,j} = (H_u^2 + \|\mathbf{q}_n^{(j)} - \mathbf{w}_k\|^2)^{\alpha/2}$
recovers `xiObjective`. -/
@[simp]
theorem xiTrajSlackLowerBound_self {N K F : ℕ} [NeZero K] (δ_t B_2k β₀ H_u α σ_sq : ℝ)
    (P_kf : Fin K → ℝ) (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ)
    (w : Fin K → EuclideanPlane) (η : Fin F → ℝ) (b p : Fin N → Fin K → ℝ)
    (q_j : Fin (N + 1) → EuclideanPlane) :
    xiTrajSlackLowerBound δ_t B_2k β₀ σ_sq P_kf req n_1k n_2k η b p
        (fun n k ↦ (uavGuSqDist H_u (q_j n.succ) (w k)) ^ (α / 2))
        (fun n k ↦ (uavGuSqDist H_u (q_j n.succ) (w k)) ^ (α / 2)) =
      xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b p q_j := by
  rw [xiTrajSlackLowerBound_def, xiObjective_def]
  congr 1
  ext k
  have hbar :
      zetaBarTraj δ_t (P_kf k) B_2k (η (req k)) (n_1k k) (n_2k k)
          (fun n ↦ b n k) (fun n ↦ psiParam (p n k) β₀ σ_sq)
          (fun n ↦ (uavGuSqDist H_u (q_j n.succ) (w k)) ^ (α / 2)) =
        zetaBarPower δ_t (P_kf k) B_2k (η (req k)) (n_1k k) (n_2k k)
          (fun n ↦ b n k)
          (fun n ↦ phiTraj (psiParam (p n k) β₀ σ_sq) H_u α (q_j n.succ) (w k)) := by
    rw [zetaBarTraj_def, zetaBarPower_def]
    simp only [phiBarTraj_rpow_uavGuSqDist]
  rw [zetaHatTraj_self, hbar, zetaBarPower_eq_userThroughput]
  congr 1
  ext n
  rw [accessRateLowerBound_eq_mul_phiTraj]

/-- **Step 4 global lower-bound property $(i7)$ for general slack**: for any positive reference
slack $\boldsymbol{\nu}^{(j)} > 0$ and any candidate $(\mathbf{q}, \boldsymbol{\nu})$ satisfying
$\boldsymbol{\nu} > 0$ and $H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2 \le (\nu_{2k}^n)^{2/\alpha}$,
`xiTrajSlackLowerBound` lower-bounds `xiObjective`. -/
theorem xiTrajSlackLowerBound_le_xiObjective {N K F : ℕ} [NeZero K]
    {δ_t B_2k β₀ H_u α σ_sq : ℝ} {P_kf : Fin K → ℝ} {req : Fin K → Fin F}
    {n_1k n_2k : Fin K → ℕ} {w : Fin K → EuclideanPlane} {η : Fin F → ℝ}
    {b p ν_j ν : Fin N → Fin K → ℝ} {q : Fin (N + 1) → EuclideanPlane}
    (hδ : 0 ≤ δ_t) (hB : 0 ≤ B_2k) (hβ : 0 ≤ β₀) (hH : 0 < H_u) (hα : 0 < α) (hσ : 0 < σ_sq)
    (hP : ∀ k : Fin K, 0 ≤ P_kf k) (hη : IsRelaxedCachePlacement η)
    (hb : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ b n k) (hp : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ p n k)
    (hνj : ∀ n : Fin N, ∀ k : Fin K, 0 < ν_j n k)
    (hν : ∀ n : Fin N, ∀ k : Fin K, 0 < ν n k)
    (hslack : ∀ n : Fin N, ∀ k : Fin K, uavGuSqDist H_u (q n.succ) (w k) ≤ (ν n k) ^ (2 / α)) :
    xiTrajSlackLowerBound δ_t B_2k β₀ σ_sq P_kf req n_1k n_2k η b p ν_j ν ≤
      xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b p q := by
  have hη' := isRelaxedCachePlacement_iff.mp hη
  rw [xiTrajSlackLowerBound_def, xiObjective_def]
  refine minUserThroughput_mono fun k ↦ ?_
  exact zetaHatTraj_le_userThroughput hδ (hP k) hB (hη' (req k)).1 (hη' (req k)).2 hβ hH hα hσ
    (n_1k k) (n_2k k) (fun n ↦ hb n k) (fun n ↦ hp n k) (fun n ↦ hνj n k) (fun n ↦ hν n k)
    fun n ↦ hslack n k

/-- **Step 4 monotonicity chain with general slack**: combining tightness $(i5)$, surrogate
improvement $(i6)$ for an arbitrary feasible slack $\boldsymbol{\nu}^{(j+1)}$, and $(i7)$. -/
theorem xiObjective_step4_slack_le {N K F : ℕ} [NeZero K]
    {δ_t B_2k β₀ H_u α σ_sq : ℝ} {P_kf : Fin K → ℝ} {req : Fin K → Fin F}
    {n_1k n_2k : Fin K → ℕ} {w : Fin K → EuclideanPlane} {η_next : Fin F → ℝ}
    {b_next p_next ν_next : Fin N → Fin K → ℝ} {q_j q_next : Fin (N + 1) → EuclideanPlane}
    (hδ : 0 ≤ δ_t) (hB : 0 ≤ B_2k) (hβ : 0 ≤ β₀) (hH : 0 < H_u) (hα : 0 < α) (hσ : 0 < σ_sq)
    (hP : ∀ k : Fin K, 0 ≤ P_kf k) (hη : IsRelaxedCachePlacement η_next)
    (hb : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ b_next n k)
    (hp : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ p_next n k)
    (hν : ∀ n : Fin N, ∀ k : Fin K, 0 < ν_next n k)
    (hslack : ∀ n : Fin N, ∀ k : Fin K,
      uavGuSqDist H_u (q_next n.succ) (w k) ≤ (ν_next n k) ^ (2 / α))
    (h_opt :
      xiTrajSlackLowerBound δ_t B_2k β₀ σ_sq P_kf req n_1k n_2k η_next b_next p_next
          (fun n k ↦ (uavGuSqDist H_u (q_j n.succ) (w k)) ^ (α / 2))
          (fun n k ↦ (uavGuSqDist H_u (q_j n.succ) (w k)) ^ (α / 2)) ≤
        xiTrajSlackLowerBound δ_t B_2k β₀ σ_sq P_kf req n_1k n_2k η_next b_next p_next
          (fun n k ↦ (uavGuSqDist H_u (q_j n.succ) (w k)) ^ (α / 2)) ν_next) :
    xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η_next b_next p_next q_j ≤
      xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η_next b_next p_next q_next := by
  have hνj : ∀ n : Fin N, ∀ k : Fin K,
      0 < (uavGuSqDist H_u (q_j n.succ) (w k)) ^ (α / 2) := fun n k ↦
    Real.rpow_pos_of_pos (uavGuSqDist_pos hH.ne' (q_j n.succ) (w k)) (α / 2)
  calc
    xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η_next b_next p_next q_j =
        xiTrajSlackLowerBound δ_t B_2k β₀ σ_sq P_kf req n_1k n_2k η_next b_next p_next
          (fun n k ↦ (uavGuSqDist H_u (q_j n.succ) (w k)) ^ (α / 2))
          (fun n k ↦ (uavGuSqDist H_u (q_j n.succ) (w k)) ^ (α / 2)) :=
      (xiTrajSlackLowerBound_self δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η_next
        b_next p_next q_j).symm
    _ ≤ xiTrajSlackLowerBound δ_t B_2k β₀ σ_sq P_kf req n_1k n_2k η_next b_next p_next
          (fun n k ↦ (uavGuSqDist H_u (q_j n.succ) (w k)) ^ (α / 2)) ν_next := h_opt
    _ ≤ xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η_next b_next p_next q_next :=
      xiTrajSlackLowerBound_le_xiObjective hδ hB hβ hH hα hσ hP hη hb hp hνj hν hslack

/-- Surrogate objective functional $\Xi_{\mathrm{lb}}^{\mathbf{q}}(\boldsymbol{\eta}, \mathbf{b},
\mathbf{p}, \mathbf{q}) = \min_{k \in \mathcal{K}} \hat{\zeta}_{\mathbf{q}}^n$ of the convexified
UAV trajectory subproblem $\mathcal{P}_{1.2}^{\mathbf{q}}$ expanded around reference trajectory
$\mathbf{q}^{(j)}$ with tight distance-power slack
$\nu_{2k}^n = (H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2)^{\alpha / 2}$. -/
noncomputable def xiTrajLowerBound {N K F : ℕ} [NeZero K] (δ_t B_2k β₀ H_u α σ_sq : ℝ)
    (P_kf : Fin K → ℝ) (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ)
    (w : Fin K → EuclideanPlane) (η : Fin F → ℝ) (b p : Fin N → Fin K → ℝ)
    (q_j q : Fin (N + 1) → EuclideanPlane) : ℝ :=
  minUserThroughput (fun k ↦
    zetaHatTraj δ_t (P_kf k) B_2k (η (req k)) (n_1k k) (n_2k k)
      (fun n ↦ b n k)
      (fun n ↦ psiParam (p n k) β₀ σ_sq)
      (fun n ↦ (uavGuSqDist H_u (q_j n.succ) (w k)) ^ (α / 2))
      (fun n ↦ (uavGuSqDist H_u (q n.succ) (w k)) ^ (α / 2)))

/-- Unfolding lemma for `xiTrajLowerBound`. -/
theorem xiTrajLowerBound_def {N K F : ℕ} [NeZero K] (δ_t B_2k β₀ H_u α σ_sq : ℝ)
    (P_kf : Fin K → ℝ) (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ)
    (w : Fin K → EuclideanPlane) (η : Fin F → ℝ) (b p : Fin N → Fin K → ℝ)
    (q_j q : Fin (N + 1) → EuclideanPlane) :
    xiTrajLowerBound δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b p q_j q =
      minUserThroughput (fun k ↦
        zetaHatTraj δ_t (P_kf k) B_2k (η (req k)) (n_1k k) (n_2k k)
          (fun n ↦ b n k)
          (fun n ↦ psiParam (p n k) β₀ σ_sq)
          (fun n ↦ (uavGuSqDist H_u (q_j n.succ) (w k)) ^ (α / 2))
          (fun n ↦ (uavGuSqDist H_u (q n.succ) (w k)) ^ (α / 2))) := by
  rfl

/-- `xiTrajLowerBound` is the tight-slack specialization of `xiTrajSlackLowerBound`. -/
theorem xiTrajLowerBound_eq_xiTrajSlackLowerBound {N K F : ℕ} [NeZero K]
    (δ_t B_2k β₀ H_u α σ_sq : ℝ) (P_kf : Fin K → ℝ) (req : Fin K → Fin F)
    (n_1k n_2k : Fin K → ℕ) (w : Fin K → EuclideanPlane) (η : Fin F → ℝ)
    (b p : Fin N → Fin K → ℝ) (q_j q : Fin (N + 1) → EuclideanPlane) :
    xiTrajLowerBound δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b p q_j q =
      xiTrajSlackLowerBound δ_t B_2k β₀ σ_sq P_kf req n_1k n_2k η b p
        (fun n k ↦ (uavGuSqDist H_u (q_j n.succ) (w k)) ^ (α / 2))
        (fun n k ↦ (uavGuSqDist H_u (q n.succ) (w k)) ^ (α / 2)) := by
  rfl

/-- **Step 4 tightness $(i5)$**: evaluating the trajectory surrogate objective
$\Xi_{\mathrm{lb}}^{\mathbf{q}}$ at the expansion trajectory $\mathbf{q} = \mathbf{q}^{(j)}$
recovers the exact objective $\Xi(\boldsymbol{\eta}, \mathbf{b}, \mathbf{p}, \mathbf{q}^{(j)})$. -/
@[simp]
theorem xiTrajLowerBound_self {N K F : ℕ} [NeZero K] (δ_t B_2k β₀ H_u α σ_sq : ℝ)
    (P_kf : Fin K → ℝ) (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ)
    (w : Fin K → EuclideanPlane) (η : Fin F → ℝ) (b p : Fin N → Fin K → ℝ)
    (q_j : Fin (N + 1) → EuclideanPlane) :
    xiTrajLowerBound δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b p q_j q_j =
      xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b p q_j :=
  xiTrajSlackLowerBound_self δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b p q_j

private theorem rpow_alpha_div_two_rpow_two_div_alpha {d α : ℝ} (hd : 0 ≤ d) (hα : α ≠ 0) :
    (d ^ (α / 2)) ^ (2 / α) = d := by
  have hmul : (α / 2) * (2 / α) = 1 := by field_simp
  rw [← Real.rpow_mul hd, hmul, Real.rpow_one]

/-- **Step 4 global lower-bound property $(i7)$**: for any reference trajectory $\mathbf{q}^{(j)}$
and candidate trajectory $\mathbf{q}$, the surrogate objective $\Xi_{\mathrm{lb}}^{\mathbf{q}}$ is
a lower bound on the true objective $\Xi(\boldsymbol{\eta}, \mathbf{b}, \mathbf{p}, \mathbf{q})$. -/
theorem xiTrajLowerBound_le_xiObjective {N K F : ℕ} [NeZero K]
    {δ_t B_2k β₀ H_u α σ_sq : ℝ} {P_kf : Fin K → ℝ} {req : Fin K → Fin F}
    {n_1k n_2k : Fin K → ℕ} {w : Fin K → EuclideanPlane} {η : Fin F → ℝ}
    {b p : Fin N → Fin K → ℝ} {q_j q : Fin (N + 1) → EuclideanPlane}
    (hδ : 0 ≤ δ_t) (hB : 0 ≤ B_2k) (hβ : 0 ≤ β₀) (hH : 0 < H_u) (hα : 0 < α) (hσ : 0 < σ_sq)
    (hP : ∀ k : Fin K, 0 ≤ P_kf k) (hη : IsRelaxedCachePlacement η)
    (hb : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ b n k) (hp : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ p n k) :
    xiTrajLowerBound δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b p q_j q ≤
      xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η b p q := by
  refine xiTrajSlackLowerBound_le_xiObjective hδ hB hβ hH hα hσ hP hη hb hp ?_ ?_ ?_
  · exact fun n k ↦ Real.rpow_pos_of_pos (uavGuSqDist_pos hH.ne' (q_j n.succ) (w k)) (α / 2)
  · exact fun n k ↦ Real.rpow_pos_of_pos (uavGuSqDist_pos hH.ne' (q n.succ) (w k)) (α / 2)
  · intro n k
    rw [rpow_alpha_div_two_rpow_two_div_alpha (uavGuSqDist_nonneg H_u (q n.succ) (w k)) hα.ne']

/-- **Step 4 monotonicity chain**: combining tightness $(i5)$, surrogate improvement $(i6)$, and
the global lower bound $(i7)$ proves
$\Xi(\boldsymbol{\eta}^{(j+1)}, \mathbf{b}^{(j+1)}, \mathbf{p}^{(j+1)}, \mathbf{q}^{(j)}) \le
\Xi(\boldsymbol{\eta}^{(j+1)}, \mathbf{b}^{(j+1)}, \mathbf{p}^{(j+1)}, \mathbf{q}^{(j+1)})$. -/
theorem xiObjective_step4_le {N K F : ℕ} [NeZero K]
    {δ_t B_2k β₀ H_u α σ_sq : ℝ} {P_kf : Fin K → ℝ} {req : Fin K → Fin F}
    {n_1k n_2k : Fin K → ℕ} {w : Fin K → EuclideanPlane} {η_next : Fin F → ℝ}
    {b_next p_next : Fin N → Fin K → ℝ} {q_j q_next : Fin (N + 1) → EuclideanPlane}
    (hδ : 0 ≤ δ_t) (hB : 0 ≤ B_2k) (hβ : 0 ≤ β₀) (hH : 0 < H_u) (hα : 0 < α) (hσ : 0 < σ_sq)
    (hP : ∀ k : Fin K, 0 ≤ P_kf k) (hη : IsRelaxedCachePlacement η_next)
    (hb : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ b_next n k)
    (hp : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ p_next n k)
    (h_opt :
      xiTrajLowerBound δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η_next
          b_next p_next q_j q_j ≤
        xiTrajLowerBound δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η_next
          b_next p_next q_j q_next) :
    xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η_next b_next p_next q_j ≤
      xiObjective δ_t B_2k β₀ H_u α σ_sq P_kf req n_1k n_2k w η_next b_next p_next q_next := by
  refine xiObjective_step4_slack_le hδ hB hβ hH hα hσ hP hη hb hp ?_ ?_ h_opt
  · exact fun n k ↦ Real.rpow_pos_of_pos (uavGuSqDist_pos hH.ne' (q_next n.succ) (w k)) (α / 2)
  · intro n k
    rw [rpow_alpha_div_two_rpow_two_div_alpha (uavGuSqDist_nonneg H_u (q_next n.succ) (w k))
      hα.ne']

end Papers.arxiv_2106_05016
