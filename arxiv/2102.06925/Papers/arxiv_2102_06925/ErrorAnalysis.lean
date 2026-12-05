module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yogita Mahatekar, Pallavi S. Scindia, "A New family of methods for solving delay differential
equations", arXiv:2102.06925 (2021-02-13), https://arxiv.org/abs/2102.06925. Original paper
copyright (c) 2021 Yogita Mahatekar, Pallavi S. Scindia, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2102_06925.LocalError

/-!
# Global Convergence and Order Separation of the NIM Theta-Method Family

This module formalizes (under standard Lean axioms) the discrete delay Grönwall stability
inequality, $O(h)$ global convergence for $\theta \in [0, 1]$, $O(h^2)$ global convergence at
$\theta = 1/2$, and an exact order-separation witness for the three-term New Iterative Method (NIM)
$\theta$-method family on arbitrary real normed spaces `E`, corresponding to Section 4
(Theorem 4.1) of Yogita Mahatekar and Pallavi S. Scindia, *A New family of methods for solving delay
differential equations* (`arXiv:2102.06925v1`), building on the one-step local truncation error and
discrete Grönwall toolkit in `Papers.arxiv_2102_06925.LocalError`.

## Main declarations

- **Discrete stability growth rate**:
  `Papers.arxiv_2102_06925.delayThetaGrowthRate`,
  `Papers.arxiv_2102_06925.delayThetaGrowthRate_def`,
  `Papers.arxiv_2102_06925.delayThetaGrowthRate_zero_theta`,
  `Papers.arxiv_2102_06925.delayThetaGrowthRate_one_theta`,
  `Papers.arxiv_2102_06925.delayThetaGrowthRate_nonneg`.
- **Discrete delay Grönwall global error bound and convergence rates**:
  `Papers.arxiv_2102_06925.norm_delayThetaSeq_sub_le_of_local_error`,
  `Papers.arxiv_2102_06925.delayThetaSeq_global_error_half_le`,
  `Papers.arxiv_2102_06925.delayThetaSeq_global_error_half_le_of_contDiffOn`,
  `Papers.arxiv_2102_06925.delayThetaSeq_global_error_le`,
  `Papers.arxiv_2102_06925.delayThetaSeq_global_error_le_of_contDiffOn`.
- **Exact order-separation witness ($\theta = 1/2$ vs. $\theta \ne 1/2$)**:
  `Papers.arxiv_2102_06925.delayThetaSeq_order_one_vs_two_witness`.

## Source correspondence

- `p5familyddewithjpg.tex` (`arXiv:2102.06925v1`):
  - Section 4 (``, Theorem 4.1, lines 229–258):
    `Papers.arxiv_2102_06925.delayThetaGrowthRate`,
    `Papers.arxiv_2102_06925.delayThetaGrowthRate_def`,
    `Papers.arxiv_2102_06925.delayThetaGrowthRate_zero_theta`,
    `Papers.arxiv_2102_06925.delayThetaGrowthRate_one_theta`,
    `Papers.arxiv_2102_06925.delayThetaGrowthRate_nonneg`,
    `Papers.arxiv_2102_06925.norm_delayThetaSeq_sub_le_of_local_error`,
    `Papers.arxiv_2102_06925.delayThetaSeq_global_error_half_le`,
    `Papers.arxiv_2102_06925.delayThetaSeq_global_error_half_le_of_contDiffOn`,
    `Papers.arxiv_2102_06925.delayThetaSeq_global_error_le`,
    `Papers.arxiv_2102_06925.delayThetaSeq_global_error_le_of_contDiffOn`,
    `Papers.arxiv_2102_06925.delayThetaSeq_order_one_vs_two_witness`.

## Formalization Notes

- **Section 4 chain-rule delay factor and stage expansion notes (lines 233–257)**: In the formal
  Taylor expansions of $y(t_{n+1})$ and stages $k_2, k_3$, differentiating
  $y'(t) = f(t, y(t), y(t - \tau))$ omits the delayed-derivative chain-rule factor $y'(t_n - \tau)$
  multiplying $f_\nu$ (writing $\nu_{n+1} = \nu_n + h$ rather than expanding $y(t_n + h - \tau)$),
  alongside minor typographical slips ($h f_{tt}$ for $h^2 f_{tt}$ in `` and an omitted
  sign before $h^2 \theta f_t$ on line 256). Because both the exact $\theta$-quadrature and the
  stages $k_2, k_3$ evaluate $f$ at the same delayed state $y(t_{n+1} - \tau)$, the $f_t$ and
  $f_\nu$ increments cancel directly against the $\theta$-quadrature defect; Theorem 4.1 holds
  under piecewise $C^2$ / $C^3$ solution regularity and `IsDelayLipschitzOn`, with exact leading
  local truncation term $(\frac{1}{2} - \theta) h^2 y''(t_n)$.
-/

public section

namespace Papers.arxiv_2102_06925

section GlobalConvergence

/-- Discrete exponential stability growth rate $\Lambda$ of `delayThetaSeq` for Lipschitz constants
$L_1, L_2$, step-size cap $h_0$, and parameter $\theta$:
$$\Lambda = (L_1 + L_2)\Bigl(|\theta|(1 + h_0 |\theta| L_1) +
  |1 - \theta|(1 + h_0 |\theta| L_1 + h_0^2 \theta^2 L_1^2)\Bigr).$$ -/
def delayThetaGrowthRate (L₁ L₂ h₀ θ : ℝ) : ℝ :=
  (L₁ + L₂) * (|θ| * (1 + h₀ * |θ| * L₁) +
    |1 - θ| * (1 + h₀ * |θ| * L₁ + h₀ ^ 2 * θ ^ 2 * L₁ ^ 2))

/-- Definitional unfolding of `delayThetaGrowthRate`. -/
lemma delayThetaGrowthRate_def (L₁ L₂ h₀ θ : ℝ) :
    delayThetaGrowthRate L₁ L₂ h₀ θ =
      (L₁ + L₂) * (|θ| * (1 + h₀ * |θ| * L₁) +
        |1 - θ| * (1 + h₀ * |θ| * L₁ + h₀ ^ 2 * θ ^ 2 * L₁ ^ 2)) := by rfl

/-- At $\theta = 0$ (explicit Euler), `delayThetaGrowthRate` reduces to $L_1 + L_2$. -/
@[simp, grind =] lemma delayThetaGrowthRate_zero_theta (L₁ L₂ h₀ : ℝ) :
    delayThetaGrowthRate L₁ L₂ h₀ 0 = L₁ + L₂ := by simp [delayThetaGrowthRate]

/-- At $\theta = 1$ (improved implicit Euler), `delayThetaGrowthRate` reduces to
$(L_1 + L_2)(1 + h_0 L_1)$. -/
@[simp, grind =] lemma delayThetaGrowthRate_one_theta (L₁ L₂ h₀ : ℝ) :
    delayThetaGrowthRate L₁ L₂ h₀ 1 = (L₁ + L₂) * (1 + h₀ * L₁) := by simp [delayThetaGrowthRate]

/-- Nonnegativity of `delayThetaGrowthRate` when $L_1, L_2, h_0 \ge 0$. -/
theorem delayThetaGrowthRate_nonneg {L₁ L₂ h₀ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hh₀ : 0 ≤ h₀) (θ : ℝ) : 0 ≤ delayThetaGrowthRate L₁ L₂ h₀ θ := by
  rw [delayThetaGrowthRate_def]; positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Discrete delay Grönwall global error bound**: if $m > 0$, $0 < h \le h_0$, $m h = \tau$,
$N h \le T$, $y$ solves the constant-delay IVP on $[0, T]$, $f$ satisfies
`IsDelayLipschitzOn f T L₁ L₂`, and every one-step local truncation defect on $0 \le k < N$ has
norm at most $\delta$, then for all $n \le N$,
$$\|y_n - y(t_n)\| \le \psi_\Lambda(n h) \frac{\delta}{h}, \qquad
  \Lambda = \mathrm{delayThetaGrowthRate}(L_1, L_2, h_0, \theta).$$ -/
theorem norm_delayThetaSeq_sub_le_of_local_error {f : ℝ → E → E → E} {φ y : ℝ → E}
    {τ T L₁ L₂ h h₀ θ δ : ℝ} {m N n : ℕ}
    (hm : 0 < m) (hh : 0 < h) (hh₀ : h ≤ h₀) (hτ : (m : ℝ) * h = τ) (hNT : (N : ℝ) * h ≤ T)
    (hy : IsDelayODESolOn τ f φ T y) (hf : IsDelayLipschitzOn f T L₁ L₂)
    (hloc : ∀ k < N,
      ‖y (gridTime h (k + 1)) -
        delayThetaStep f h θ (gridTime h k) (gridTime h (k + 1))
          (y (gridTime h k)) (y (gridTime h k - τ)) (y (gridTime h (k + 1) - τ))‖ ≤ δ)
    (hn : n ≤ N) :
    ‖delayThetaSeq f φ h m θ n - y (gridTime h n)‖ ≤
      gronwallEnvelope (delayThetaGrowthRate L₁ L₂ h₀ θ) ((n : ℝ) * h) * (δ / h) := by
  have hτ_nn : 0 ≤ τ := by rw [← hτ]; positivity
  rcases n.eq_zero_or_pos with rfl | hn_pos
  · rw [delayThetaSeq_zero, gridTime_zero, hy.apply_zero hτ_nn, sub_self, norm_zero,
      Nat.cast_zero, zero_mul, gronwallEnvelope_zero_right, zero_mul]
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hloc 0 (hn_pos.trans_le hn))
  have hL₁ : 0 ≤ L₁ := hf.nonneg_left; have hL₂ : 0 ≤ L₂ := hf.nonneg_right
  let Λ := delayThetaGrowthRate L₁ L₂ h₀ θ
  have hΛ : 0 ≤ Λ := delayThetaGrowthRate_nonneg hL₁ hL₂ (hh.le.trans hh₀) θ
  let yn := delayThetaSeq f φ h m θ
  have hcoeff_le :
      (1 + h * |θ| * L₁ + (h * |θ| * L₁) ^ 2) * (1 + h * |1 - θ| * L₁) +
        h * |1 - θ| * (1 + h * |θ| * L₁ + (h * |θ| * L₁) ^ 2) * L₂ +
        h * |θ| * (1 + h * |θ| * L₁) * L₂ ≤ 1 + h * Λ := by
    have hident :
        (1 + h * |θ| * L₁ + (h * |θ| * L₁) ^ 2) * (1 + h * |1 - θ| * L₁) +
          h * |1 - θ| * (1 + h * |θ| * L₁ + (h * |θ| * L₁) ^ 2) * L₂ +
          h * |θ| * (1 + h * |θ| * L₁) * L₂ =
        1 + h * ((L₁ + L₂) * (|θ| * (1 + h * |θ| * L₁) +
          |1 - θ| * (1 + h * |θ| * L₁ + h ^ 2 * θ ^ 2 * L₁ ^ 2))) := by
      rw [← sq_abs θ]; ring
    rw [hident]; dsimp only [Λ]; rw [delayThetaGrowthRate_def]
    have hm1 : 1 + h * |θ| * L₁ ≤ 1 + h₀ * |θ| * L₁ := by
      linarith [mul_le_mul_of_nonneg_right hh₀ (mul_nonneg (abs_nonneg θ) hL₁)]
    have hm2 : h ^ 2 * θ ^ 2 * L₁ ^ 2 ≤ h₀ ^ 2 * θ ^ 2 * L₁ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hh₀ 2) (sq_nonneg θ)) (sq_nonneg L₁)
    refine add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (add_nonneg hL₁ hL₂)) hh.le) 1
    · exact mul_le_mul_of_nonneg_left hm1 (abs_nonneg θ)
    · exact mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) (abs_nonneg (1 - θ))
  have hBn := delay_geom_sum_induction (e := fun j ↦ ‖yn j - y (gridTime h j)‖)
    hδ (by positivity : 0 ≤ 1 + h * Λ)
    (by dsimp only [yn]; rw [delayThetaSeq_zero, gridTime_zero, hy.apply_zero hτ_nn, sub_self,
      norm_zero])
    (fun k hk B hB hprev ↦ by
      have hsub := gridTime_Icc_subset hh.le hNT hk
      have htk : gridTime h k ∈ Set.Icc 0 T :=
        hsub ⟨le_rfl, (by rw [gridTime_succ]; linarith)⟩
      have htk1 : gridTime h (k + 1) ∈ Set.Icc 0 T :=
        hsub ⟨(by rw [gridTime_succ]; linarith), le_rfl⟩
      have hcur : ‖yn k - y (gridTime h k)‖ ≤ B := hprev k le_rfl
      have hdel0 : ‖delayApprox φ h m yn k - y (gridTime h k - τ)‖ ≤ B :=
        norm_delayApprox_sub_exact_le_of_bound hh.le hB hτ hy yn fun _ ↦
          hprev (k - m) (Nat.sub_le k m)
      have hdel1 : ‖delayApprox φ h m yn (k + 1) - y (gridTime h (k + 1) - τ)‖ ≤ B :=
        norm_delayApprox_sub_exact_le_of_bound hh.le hB hτ hy yn fun _ ↦
          hprev (k + 1 - m) (Nat.sub_le_of_le_add (by omega))
      have hsplit : yn (k + 1) - y (gridTime h (k + 1)) =
          (delayThetaStep f h θ (gridTime h k) (gridTime h (k + 1))
              (yn k) (delayApprox φ h m yn k) (delayApprox φ h m yn (k + 1)) -
            delayThetaStep f h θ (gridTime h k) (gridTime h (k + 1))
              (y (gridTime h k)) (y (gridTime h k - τ)) (y (gridTime h (k + 1) - τ))) -
          (y (gridTime h (k + 1)) -
            delayThetaStep f h θ (gridTime h k) (gridTime h (k + 1))
              (y (gridTime h k)) (y (gridTime h k - τ)) (y (gridTime h (k + 1) - τ))) := by
        dsimp only [yn]; rw [delayThetaSeq_succ f φ h hm θ k]; abel
      have hstab := norm_delayThetaStep_lipschitz_le θ hf hh.le htk htk1
        (yn k) (delayApprox φ h m yn k) (delayApprox φ h m yn (k + 1))
        (y (gridTime h k)) (y (gridTime h k - τ)) (y (gridTime h (k + 1) - τ))
      rw [hsplit]
      refine (norm_sub_le _ _).trans
        ((add_le_add (hstab.trans ?_) (hloc k hk)).trans
          (add_le_add_left (mul_le_mul_of_nonneg_right hcoeff_le hB) δ))
      exact (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hcur (by positivity))
          (mul_le_mul_of_nonneg_left hdel0 (by positivity)))
        (mul_le_mul_of_nonneg_left hdel1 (by positivity))).trans_eq (by ring))
    hn
  refine (hBn.trans_eq ?_).trans
    (mul_le_mul_of_nonneg_right (mul_geom_sum_le_gronwallEnvelope hh.le hΛ n)
      (div_nonneg hδ hh.le))
  have hh_ne := hh.ne'; field_simp

/-- **Second-order ($O(h^2)$) global convergence at $\theta = 1/2$**: if $m > 0$, $0 < h \le h_0$,
$m h = \tau$, $N h \le T$, $y$ solves the constant-delay IVP on $[0, T]$ with piecewise $C^3$
regularity and derivative bounds $M_1, M_2, M_3$ on each grid subinterval $[t_k, t_{k+1}]$
($k < N$), and $f$ satisfies `IsDelayLipschitzOn f T L₁ L₂`, then `delayThetaSeq` at
$\theta = 1/2$ achieves $O(h^2)$ global accuracy at every grid node $n \le N$. -/
theorem delayThetaSeq_global_error_half_le {f : ℝ → E → E → E} {φ y : ℝ → E}
    {τ T L₁ L₂ h h₀ M₁ M₂ M₃ : ℝ} {m N n : ℕ}
    (hm : 0 < m) (hh : 0 < h) (hh₀ : h ≤ h₀) (hτ : (m : ℝ) * h = τ) (hNT : (N : ℝ) * h ≤ T)
    (hy : IsDelayODESolOn τ f φ T y) (hf : IsDelayLipschitzOn f T L₁ L₂)
    (hy_cd : ∀ k < N, ContDiffOn ℝ 3 y (Set.Icc (gridTime h k) (gridTime h (k + 1))))
    (hM₁ : ∀ k < N, ∀ t ∈ Set.Icc (gridTime h k) (gridTime h (k + 1)),
      ‖iteratedDerivWithin 1 y (Set.Icc (gridTime h k) (gridTime h (k + 1))) t‖ ≤ M₁)
    (hM₂ : ∀ k < N, ∀ t ∈ Set.Icc (gridTime h k) (gridTime h (k + 1)),
      ‖iteratedDerivWithin 2 y (Set.Icc (gridTime h k) (gridTime h (k + 1))) t‖ ≤ M₂)
    (hM₃ : ∀ k < N, ∀ t ∈ Set.Icc (gridTime h k) (gridTime h (k + 1)),
      ‖iteratedDerivWithin 3 y (Set.Icc (gridTime h k) (gridTime h (k + 1))) t‖ ≤ M₃)
    (hn : n ≤ N) :
    ‖delayThetaSeq f φ h m (1 / 2) n - y (gridTime h n)‖ ≤
      gronwallEnvelope (delayThetaGrowthRate L₁ L₂ h₀ (1 / 2)) ((n : ℝ) * h) *
        ((1 + h₀ * L₁ / 2) * (M₃ / 12) + L₁ ^ 2 * M₁ / 8 + L₁ ^ 2 * M₂ * h₀ / 8) * h ^ 2 := by
  let C₂ := (1 + h₀ * L₁ / 2) * (M₃ / 12) + L₁ ^ 2 * M₁ / 8 + L₁ ^ 2 * M₂ * h₀ / 8
  have hgr := norm_delayThetaSeq_sub_le_of_local_error (δ := C₂ * h ^ 3) hm hh hh₀ hτ hNT hy hf
    (fun k hk ↦ by
      have hsub := gridTime_Icc_subset hh.le hNT hk
      have hs := gridTime_succ h k
      exact hs ▸ norm_delayThetaStep_half_local_error_le hh hh₀ hy hf (hs ▸ hsub)
        (hs ▸ hy_cd k hk) (hs ▸ hM₁ k hk) (hs ▸ hM₂ k hk) (hs ▸ hM₃ k hk))
    hn
  refine hgr.trans_eq ?_
  dsimp only [C₂]; have := hh.ne'; field_simp

/-- **Uniform $O(h^2)$ global convergence at $\theta = 1/2$ for globally $C^3$ DDE solutions**:
when $y$ is $C^3$ across $[0, T]$, compactness supplies uniform derivative bounds so there exists
$C_2 \ge 0$ (independent of $h, m, N, n$) such that $\|y_n - y(t_n)\| \le C_2 h^2$ for all
admissible grids with $0 < h \le h_0$ and $n \le N$. -/
theorem delayThetaSeq_global_error_half_le_of_contDiffOn {f : ℝ → E → E → E} {φ y : ℝ → E}
    {τ T L₁ L₂ : ℝ} (h₀ : ℝ) (hy : IsDelayODESolOn τ f φ T y)
    (hf : IsDelayLipschitzOn f T L₁ L₂) (hy_cd : ContDiffOn ℝ 3 y (Set.Icc 0 T)) :
    ∃ C₂ ≥ 0, ∀ {h : ℝ} {m N n : ℕ},
      0 < m → 0 < h → h ≤ h₀ → (m : ℝ) * h = τ → (N : ℝ) * h ≤ T → n ≤ N →
      ‖delayThetaSeq f φ h m (1 / 2) n - y (gridTime h n)‖ ≤ C₂ * h ^ 2 := by
  by_cases hT : 0 < T
  · obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_grid_deriv_bound hT hy_cd 1 (by norm_num)
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_grid_deriv_bound hT hy_cd 2 (by norm_num)
    obtain ⟨M₃, hM₃_nn, hM₃⟩ := exists_grid_deriv_bound hT hy_cd 3 (by norm_num)
    let h₀' := max h₀ 0
    let Λ := delayThetaGrowthRate L₁ L₂ h₀' (1 / 2)
    have hΛ : 0 ≤ Λ :=
      delayThetaGrowthRate_nonneg hf.nonneg_left hf.nonneg_right (le_max_right _ _) (1 / 2)
    let C_loc := (1 + h₀' * L₁ / 2) * (M₃ / 12) + L₁ ^ 2 * M₁ / 8 + L₁ ^ 2 * M₂ * h₀' / 8
    have hC_loc : 0 ≤ C_loc := by
      have := hf.nonneg_left; dsimp only [C_loc, h₀']; positivity
    refine ⟨gronwallEnvelope Λ T * C_loc,
      mul_nonneg (gronwallEnvelope_nonneg hΛ hT.le) hC_loc,
      fun {h m N n} hm hh hh₀ hτ hNT hn ↦ ?_⟩
    have hbound := delayThetaSeq_global_error_half_le (h₀ := h₀') (M₁ := M₁) (M₂ := M₂)
      (M₃ := M₃) hm hh (hh₀.trans (le_max_left _ _)) hτ hNT hy hf
      (fun k hk ↦ hy_cd.mono (gridTime_Icc_subset hh.le hNT hk))
      (fun k hk ↦ hM₁ hh hNT hk) (fun k hk ↦ hM₂ hh hNT hk) (fun k hk ↦ hM₃ hh hNT hk) hn
    have henv_le : gronwallEnvelope Λ ((n : ℝ) * h) ≤ gronwallEnvelope Λ T :=
      gronwallEnvelope_mono le_rfl hΛ (by positivity)
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh.le).trans hNT)
    exact hbound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right henv_le hC_loc) (sq_nonneg h))
  · refine ⟨0, le_rfl, fun {h m N n} _ hh _ hτ hNT hn ↦ ?_⟩
    have hn0 : n = 0 := Nat.le_zero.mp (eq_zero_of_mul_le_nonpos hh hNT (not_lt.mp hT) ▸ hn)
    subst hn0
    rw [delayThetaSeq_zero, gridTime_zero, hy.apply_zero (by rw [← hτ]; positivity), sub_self,
      norm_zero, zero_mul]

/-- **First-order ($O(h)$) global convergence for general $\theta \in [0, 1]$**: if $m > 0$,
$0 < h \le h_0$, $\theta \in [0, 1]$, $m h = \tau$, $N h \le T$, $y$ solves the constant-delay IVP
on $[0, T]$ with piecewise $C^2$ regularity and derivative bounds $M_1, M_2$ on each grid
subinterval $[t_k, t_{k+1}]$ ($k < N$), and $f$ satisfies `IsDelayLipschitzOn f T L₁ L₂`, then
`delayThetaSeq` achieves $O(h)$ global accuracy at every grid node $n \le N$. -/
theorem delayThetaSeq_global_error_le {f : ℝ → E → E → E} {φ y : ℝ → E}
    {τ T L₁ L₂ h h₀ θ M₁ M₂ : ℝ} {m N n : ℕ}
    (hm : 0 < m) (hh : 0 < h) (hh₀ : h ≤ h₀) (hθ : θ ∈ Set.Icc 0 1)
    (hτ : (m : ℝ) * h = τ) (hNT : (N : ℝ) * h ≤ T)
    (hy : IsDelayODESolOn τ f φ T y) (hf : IsDelayLipschitzOn f T L₁ L₂)
    (hy_cd : ∀ k < N, ContDiffOn ℝ 2 y (Set.Icc (gridTime h k) (gridTime h (k + 1))))
    (hM₁ : ∀ k < N, ∀ t ∈ Set.Icc (gridTime h k) (gridTime h (k + 1)),
      ‖iteratedDerivWithin 1 y (Set.Icc (gridTime h k) (gridTime h (k + 1))) t‖ ≤ M₁)
    (hM₂ : ∀ k < N, ∀ t ∈ Set.Icc (gridTime h k) (gridTime h (k + 1)),
      ‖iteratedDerivWithin 2 y (Set.Icc (gridTime h k) (gridTime h (k + 1))) t‖ ≤ M₂)
    (hn : n ≤ N) :
    ‖delayThetaSeq f φ h m θ n - y (gridTime h n)‖ ≤
      gronwallEnvelope (delayThetaGrowthRate L₁ L₂ h₀ θ) ((n : ℝ) * h) *
        ((1 + h₀ * θ * L₁) * (M₂ / 2) + θ ^ 3 * L₁ ^ 2 * M₁ * h₀ +
          (1 / 2) * θ ^ 2 * L₁ ^ 2 * M₂ * h₀ ^ 2) * h := by
  let C₁ := (1 + h₀ * θ * L₁) * (M₂ / 2) + θ ^ 3 * L₁ ^ 2 * M₁ * h₀ +
    (1 / 2) * θ ^ 2 * L₁ ^ 2 * M₂ * h₀ ^ 2
  have hgr := norm_delayThetaSeq_sub_le_of_local_error (δ := C₁ * h ^ 2) hm hh hh₀ hτ hNT hy hf
    (fun k hk ↦ by
      have hsub := gridTime_Icc_subset hh.le hNT hk
      have hs := gridTime_succ h k
      refine (hs ▸ norm_delayThetaStep_local_error_le θ hh hh₀ hy hf (hs ▸ hsub)
        (hs ▸ hy_cd k hk) (hs ▸ hM₁ k hk) (hs ▸ hM₂ k hk)).trans_eq ?_
      rw [abs_of_nonneg hθ.1, abs_of_nonneg (sub_nonneg.mpr hθ.2)]
      dsimp only [C₁]; ring)
    hn
  refine hgr.trans_eq ?_
  dsimp only [C₁]; have := hh.ne'; field_simp

/-- **Uniform $O(h)$ global convergence across $\theta \in [0, 1]$ for globally $C^2$ DDE
solutions**: when $y$ is $C^2$ on $[0, T]$, there exists $C_1 \ge 0$ (uniform in $\theta \in [0, 1]$
and $h, m, N, n$) such that $\|y_n - y(t_n)\| \le C_1 h$ for all admissible grids with
$0 < h \le h_0$ and $n \le N$. -/
theorem delayThetaSeq_global_error_le_of_contDiffOn {f : ℝ → E → E → E} {φ y : ℝ → E}
    {τ T L₁ L₂ : ℝ} (h₀ : ℝ) (hy : IsDelayODESolOn τ f φ T y)
    (hf : IsDelayLipschitzOn f T L₁ L₂) (hy_cd : ContDiffOn ℝ 2 y (Set.Icc 0 T)) :
    ∃ C₁ ≥ 0, ∀ {h θ : ℝ} {m N n : ℕ},
      θ ∈ Set.Icc 0 1 → 0 < m → 0 < h → h ≤ h₀ → (m : ℝ) * h = τ → (N : ℝ) * h ≤ T → n ≤ N →
      ‖delayThetaSeq f φ h m θ n - y (gridTime h n)‖ ≤ C₁ * h := by
  by_cases hT : 0 < T
  · obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_grid_deriv_bound hT hy_cd 1 (by norm_num)
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_grid_deriv_bound hT hy_cd 2 (by norm_num)
    let h₀' := max h₀ 0
    have hL₁ : 0 ≤ L₁ := hf.nonneg_left; have hL₂ : 0 ≤ L₂ := hf.nonneg_right
    have hh₀'_nn : 0 ≤ h₀' := le_max_right _ _
    let Λ_max := (L₁ + L₂) * (1 + h₀' * L₁ + h₀' ^ 2 * L₁ ^ 2)
    have hΛ_max : 0 ≤ Λ_max := by dsimp only [Λ_max]; positivity
    let C_loc := (1 + h₀' * L₁) * (M₂ / 2) + L₁ ^ 2 * M₁ * h₀' +
      (1 / 2) * L₁ ^ 2 * M₂ * h₀' ^ 2
    have hC_loc : 0 ≤ C_loc := by dsimp only [C_loc]; positivity
    refine ⟨gronwallEnvelope Λ_max T * C_loc,
      mul_nonneg (gronwallEnvelope_nonneg hΛ_max hT.le) hC_loc,
      fun {h θ m N n} hθ hm hh hh₀ hτ hNT hn ↦ ?_⟩
    have hθ2 : θ ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
    have hθ3 : θ ^ 3 ≤ 1 := by nlinarith [hθ.1, hθ.2, hθ2]
    have hΛ_le : delayThetaGrowthRate L₁ L₂ h₀' θ ≤ Λ_max := by
      rw [delayThetaGrowthRate_def, abs_of_nonneg hθ.1, abs_of_nonneg (sub_nonneg.mpr hθ.2)]
      dsimp only [Λ_max]
      refine mul_le_mul_of_nonneg_left ?_ (add_nonneg hL₁ hL₂)
      have ha : θ * (h₀' * L₁) ≤ h₀' * L₁ := mul_le_of_le_one_left (by positivity) hθ.2
      have hb : (1 - θ) * θ ^ 2 * (h₀' ^ 2 * L₁ ^ 2) ≤ h₀' ^ 2 * L₁ ^ 2 :=
        mul_le_of_le_one_left (by positivity) (by nlinarith [hθ.1, hθ.2, hθ2])
      linarith
    have hCloc_le : (1 + h₀' * θ * L₁) * (M₂ / 2) + θ ^ 3 * L₁ ^ 2 * M₁ * h₀' +
        (1 / 2) * θ ^ 2 * L₁ ^ 2 * M₂ * h₀' ^ 2 ≤ C_loc := by
      dsimp only [C_loc]
      have ht1 : θ * (h₀' * L₁ * (M₂ / 2)) ≤ h₀' * L₁ * (M₂ / 2) :=
        mul_le_of_le_one_left (by positivity) hθ.2
      have ht2 : θ ^ 3 * (L₁ ^ 2 * M₁ * h₀') ≤ L₁ ^ 2 * M₁ * h₀' :=
        mul_le_of_le_one_left (by positivity) hθ3
      have ht3 : θ ^ 2 * ((1 / 2) * L₁ ^ 2 * M₂ * h₀' ^ 2) ≤ (1 / 2) * L₁ ^ 2 * M₂ * h₀' ^ 2 :=
        mul_le_of_le_one_left (by positivity) hθ2
      linarith
    have hbound := delayThetaSeq_global_error_le (h₀ := h₀') (M₁ := M₁) (M₂ := M₂)
      hm hh (hh₀.trans (le_max_left _ _)) hθ hτ hNT hy hf
      (fun k hk ↦ hy_cd.mono (gridTime_Icc_subset hh.le hNT hk))
      (fun k hk ↦ hM₁ hh hNT hk) (fun k hk ↦ hM₂ hh hNT hk) hn
    have henv_le : gronwallEnvelope (delayThetaGrowthRate L₁ L₂ h₀' θ) ((n : ℝ) * h) ≤
        gronwallEnvelope Λ_max T :=
      gronwallEnvelope_mono hΛ_le hΛ_max (by positivity)
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh.le).trans hNT)
    have hCloc_θ_nn : 0 ≤ (1 + h₀' * θ * L₁) * (M₂ / 2) + θ ^ 3 * L₁ ^ 2 * M₁ * h₀' +
        (1 / 2) * θ ^ 2 * L₁ ^ 2 * M₂ * h₀' ^ 2 := by have := hθ.1; positivity
    exact hbound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul henv_le hCloc_le hCloc_θ_nn (gronwallEnvelope_nonneg hΛ_max hT.le)) hh.le)
  · refine ⟨0, le_rfl, fun {h θ m N n} _ _ hh _ hτ hNT hn ↦ ?_⟩
    have hn0 : n = 0 := Nat.le_zero.mp (eq_zero_of_mul_le_nonpos hh hNT (not_lt.mp hT) ▸ hn)
    subst hn0
    rw [delayThetaSeq_zero, gridTime_zero, hy.apply_zero (by rw [← hτ]; positivity), sub_self,
      norm_zero, zero_mul]

/-- **Strict separation between quadratic ($\theta = 1/2$) and linear ($\theta \ne 1/2$)
convergence**: for $y'(t) = 2 t$ with exact solution $y(t) = t^2$ on $[0, 1]$ and any grid
$N h = 1$ ($h > 0$), `delayThetaSeq` at $t_N = 1$ achieves zero error when $\theta = 1/2$ and exact
error $|2\theta - 1| h > 0$ whenever $\theta \ne 1/2$. -/
theorem delayThetaSeq_order_one_vs_two_witness {h : ℝ} {N : ℕ} (m : ℕ)
    (hh : 0 < h) (hNh : gridTime h N = 1) :
    let f : ℝ → ℝ → ℝ → ℝ := fun t _ _ ↦ 2 * t
    let y : ℝ → ℝ := fun t ↦ t ^ 2
    IsDelayODESolOn ((m : ℝ) * h) f y 1 y ∧
      IsDelayLipschitzOn f 1 0 0 ∧
      ‖delayThetaSeq f y h m (1 / 2) N - y 1‖ = 0 ∧
      (∀ θ : ℝ, ‖delayThetaSeq f y h m θ N - y 1‖ = |2 * θ - 1| * h) ∧
      (∀ θ : ℝ, θ ≠ 1 / 2 → 0 < ‖delayThetaSeq f y h m θ N - y 1‖) := by
  intro f y
  have hform : ∀ (θ : ℝ) (n : ℕ),
      delayThetaSeq f y h m θ n = (gridTime h n) ^ 2 + (2 * θ - 1) * gridTime h n * h := by
    intro θ n
    induction n with
    | zero => simp [y]
    | succ k ih =>
      rw [delayThetaSeq_def, delayThetaStep_eq_expanded, ih, gridTime_succ]
      dsimp only [f]; ring
  have hsol : IsDelayODESolOn ((m : ℝ) * h) f y 1 y := by
    rw [isDelayODESolOn_iff]
    refine ⟨fun _ _ ↦ rfl, (continuous_pow 2).continuousOn, fun t _ ↦ ?_⟩
    simpa [f, y] using (hasDerivAt_pow 2 t).hasDerivWithinAt
  have hlip : IsDelayLipschitzOn f 1 0 0 := by
    rw [isDelayLipschitzOn_iff]
    exact ⟨le_rfl, le_rfl, fun _ _ _ _ _ ↦ by simp [f], fun _ _ _ _ _ ↦ by simp [f]⟩
  have herr : ∀ θ : ℝ, ‖delayThetaSeq f y h m θ N - y 1‖ = |2 * θ - 1| * h := fun θ ↦ by
    rw [hform θ N, hNh]; dsimp only [y]
    rw [show (1 : ℝ) ^ 2 + (2 * θ - 1) * 1 * h - 1 ^ 2 = (2 * θ - 1) * h by ring,
      Real.norm_eq_abs, abs_mul, abs_of_pos hh]
  refine ⟨hsol, hlip, ?_, herr, fun θ hθ ↦ ?_⟩
  · rw [herr (1 / 2)]; norm_num
  · rw [herr θ]; exact mul_pos (abs_pos.mpr fun h0 ↦ hθ (by linarith)) hh

end GlobalConvergence

end Papers.arxiv_2102_06925
