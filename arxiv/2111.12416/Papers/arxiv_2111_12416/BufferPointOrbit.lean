module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Penalva, Mathieu Desroches, Antonio
   E. Teruel, Catalina Vich, "Slow passage through a Hopf-like bifurcation in piecewise linear
   systems: application to elliptic bursting", arXiv:2111.12416,
   https://arxiv.org/abs/2111.12416, DOI: https://doi.org/10.1063/5.0101778. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12416.BufferPointDelay
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Buffer-Point Maximal Delay and Nearby-Orbit Blocking (`Theorem 3`)

Formalization of Theorem 3 and the buffer-point nearby-orbit
blocking mechanism in Section 3.1 (`\label{sec:buff.point}`, lines 604–605, 716–721) of Penalva,
Desroches, Teruel, and Vich (`arXiv:2111.12416v1`), proved under standard Lean
axioms:

1. **Buffer-point maximal delay (`\label{th.delay.buf.point}`, Theorem 3)**:
   `bufferPoint_maximal_delay` and `exists_bufferPoint_maximal_delay_analytic` prove for
   $0 < a < \frac{4}{\pi + 4}$ that along the real-analytic connection parameter curves from
   Lemma 6, the lateral eigenvalues realize the left node-focus and right saddle-focus regimes,
   the central-zone orbit connects $\mathbf{p}_\varepsilon^a$ to $\mathbf{p}_\varepsilon^r$
   inside $[\rho, \mu]$, stays on $\mathcal{S}_\varepsilon^r$ for $t \ge \tau$, converges to
   $(a, ka, a)$, and achieves maximal delay $z_d = a - \mu > 0$.
2. **Left-manifold approach and nearby-orbit blocking (`bufferPoint_nearby_orbit_blocking`)**:
   any initial condition $u_0 \in \mathcal{S}_\varepsilon^a$ reaches $\mathbf{p}_\varepsilon^a$
   in exact time $t_a = -\lambda_L^{-1}\ln(r_L/(\rho - a)) \ge 0$, crosses to
   $\mathcal{S}_\varepsilon^r$, and converges to $(a, ka, a)$. Using the invariant right-zone
   slow functional $\ell(w) = \lambda_R^2 w_0 - \lambda_R w_1 + w_2$ and transverse focus
   quadratic energy $E_{\mathrm{trans}}$, nearby orbits stay inside any $\min(\delta,\eta)$-tube
   around $\mathcal{S}_\varepsilon^r$ across $[t_a+\tau, t_a+\tau+T]$, enter the
   $\min(\delta,\eta)$-ball around $(a, ka, a)$ at $t_a+\tau+T$ for large $T$, and experience
   exponential slow-coordinate contraction toward the buffer point $(a, ka, a)$ while inside
   $\{x \ge \mu\}$.
3. **Joint analytic realization (`exists_bufferPoint_nearby_orbit_blocking_analytic`)** and explicit
   non-vacuity instantiation at $a = \frac{1}{3}$ (`bufferPoint_analytic_witness_one_third`).

## Main declarations

* `Papers.arxiv_2111_12416.bufferPoint_maximal_delay`
* `Papers.arxiv_2111_12416.exists_bufferPoint_maximal_delay_analytic`
* `Papers.arxiv_2111_12416.bufferFlow_left_reach_switchingPoint`
* `Papers.arxiv_2111_12416.rightSlowLeftFn`, `Papers.arxiv_2111_12416.rightSlowCoord`,
  `Papers.arxiv_2111_12416.rightTransVec`, `Papers.arxiv_2111_12416.rightTransEnergySq`
* `Papers.arxiv_2111_12416.bufferPoint_nearby_orbit_blocking`
* `Papers.arxiv_2111_12416.exists_bufferPoint_nearby_orbit_blocking_analytic`
* `Papers.arxiv_2111_12416.bufferPoint_analytic_witness_one_third`
-/

public section

open Filter Function Set
open scoped NNReal ENNReal Topology ContDiff

namespace Papers.arxiv_2111_12416

private theorem euclideanThree_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i; exacts [h0, h1, h2]

private theorem leftEqPoint_def (m a : ℝ) : leftEqPoint m a = WithLp.toLp 2 ![a, -m * a, a] :=
  rfl

private theorem rightEqPoint_def (k a : ℝ) : rightEqPoint k a = WithLp.toLp 2 ![a, k * a, a] :=
  rfl

private theorem leftSlowVec_def (m lamL ε : ℝ) :
    leftSlowVec m lamL ε = WithLp.toLp 2 ![1, -m - lamL, -ε / lamL] := rfl

private theorem rightSlowVec_def (k lamR ε : ℝ) :
    rightSlowVec k lamR ε = WithLp.toLp 2 ![1, k - lamR, -ε / lamR] := rfl

private theorem attractingSlowManifold_def (m ρ a lamL ε : ℝ) :
    attractingSlowManifold m ρ a lamL ε =
      { u | ∃ rL ≤ ρ - a, u = leftEqPoint m a + rL • leftSlowVec m lamL ε } := rfl

private theorem repellingSlowManifold_def (k μ a lamR ε : ℝ) :
    repellingSlowManifold k μ a lamR ε =
      { u | ∃ rR : ℝ, μ - a ≤ rR ∧ u = rightEqPoint k a + rR • rightSlowVec k lamR ε } := rfl

private theorem leftSwitchingPoint_def (m ρ a lamL ε : ℝ) :
    leftSwitchingPoint m ρ a lamL ε = leftEqPoint m a + (ρ - a) • leftSlowVec m lamL ε := rfl

private theorem rightSwitchingPoint_def (k μ a lamR ε : ℝ) :
    rightSwitchingPoint k μ a lamR ε = rightEqPoint k a + (μ - a) • rightSlowVec k lamR ε :=
  rfl

/-! ### 6. Buffer-point maximal delay (`\label{th.delay.buf.point}`, Theorem 3) -/

/-- **Theorem 3**: under the slow-manifold connection conditions
of Lemma 6 (`0 < a < 1`, `0 < ε`, `ρ < 0 < μ < a`, `m, k, τ > 0`, `λ_R < 0`) where the
central-zone orbit starting at `leftSwitchingPoint m ρ a lamL ε` stays inside the central strip
`[ρ, μ]` on `[0, τ]` and hits `rightSwitchingPoint k μ a lamR ε` at time `τ`:
1. the global flow orbit `γ(t)` of `\eqref{eq:odeBuffer}` starting at `leftSwitchingPoint` passes
   through `rightSwitchingPoint` at `t = τ`;
2. `γ(t)` remains on `repellingSlowManifold k μ a lamR ε` with `x(t) ≥ μ` for all `t ≥ τ` and
   `x(t) > μ` for all `t > τ`;
3. `γ(t)` converges as `t → +∞` to the buffer-point equilibrium `rightEqPoint k a = (a, k * a, a)`;
4. the maximal delay from the right switching boundary `x = μ` to the buffer equilibrium
   `x = a` is `z_d = a - μ > 0`. -/
theorem bufferPoint_maximal_delay {m k a ε τ lamL lamR : ℝ}
    (hε : 0 < ε) (hm : 0 < m) (hk : 0 < k) (hτ : 0 < τ)
    (hlamR : lamR < 0) (hcharR : bufferCharPoly k ε lamR = 0)
    (hρ : bufferThresholdLeft k ε < 0) (hμ : 0 < bufferThresholdRight m ε)
    (hμa : bufferThresholdRight m ε < a)
    (hconn : centralSol (bufferCentralIntercept m k ε) a ε τ
      (leftSwitchingPoint m (bufferThresholdLeft k ε) a lamL ε) =
      rightSwitchingPoint k (bufferThresholdRight m ε) a lamR ε)
    (hstrip : ∀ s ∈ Icc 0 τ,
      (centralSol (bufferCentralIntercept m k ε) a ε s
        (leftSwitchingPoint m (bufferThresholdLeft k ε) a lamL ε)) 0 ∈
        Icc (bufferThresholdLeft k ε) (bufferThresholdRight m ε)) :
    let ρ := bufferThresholdLeft k ε
    let μ := bufferThresholdRight m ε
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ bufferFlow m k ρ μ a ε hρ hμ t (leftSwitchingPoint m ρ a lamL ε)
    γ τ = rightSwitchingPoint k μ a lamR ε ∧
    (∀ t ≥ τ, γ t ∈ repellingSlowManifold k μ a lamR ε ∧ μ ≤ (γ t) 0) ∧
    (∀ t > τ, μ < (γ t) 0) ∧
    Tendsto γ atTop (𝓝 (rightEqPoint k a)) ∧
    ((rightEqPoint k a) 0 - μ = a - μ ∧ 0 < a - μ) := by
  intro ρ μ γ
  set n := bufferCentralIntercept m k ε
  set pL := leftSwitchingPoint m ρ a lamL ε
  set pR := rightSwitchingPoint k μ a lamR ε
  have hρμ : ρ < μ := hρ.trans hμ
  obtain ⟨_, hl_slope, hn_int⟩ := bufferThreshold_compatibility (add_pos hm hk) hε
  let ZC : Set (EuclideanSpace ℝ (Fin 3)) := { u | u 0 ∈ Icc ρ μ }
  have hvZC : EqOn (fun u ↦ centralMat ε u + centralConstVec n a ε)
      (bufferField m k ρ μ a ε) ZC := fun u hu ↦ by
    apply euclideanThree_ext
    · rw [PiLp.add_apply, bufferField_ofLp_zero, centralMat_def, centralConstVec_def,
        mat3Op_apply_zero, bufferMap_of_mem_Icc hρμ hu]
      dsimp only [n, ρ, μ]; rw [hl_slope, hn_int]; simp; ring
    · rw [PiLp.add_apply, bufferField_ofLp_one, centralMat_def, centralConstVec_def,
        mat3Op_apply_one]
      simp; ring
    · rw [PiLp.add_apply, bufferField_ofLp_two, centralMat_def, centralConstVec_def,
        mat3Op_apply_two]
      simp; ring
  have hγτ : γ τ = pR := by
    have hflowC := Dynamics.eq_flowOfLipschitz_apply_of_hasDerivAt_of_mem_zone
      (lipschitzWith_bufferField m k ρ μ a ε hρ hμ) hvZC
      (fun s _ ↦ hasDerivAt_centralSol n a ε s pL)
      (fun s hs ↦ by rw [uIcc_of_le hτ.le] at hs; exact hstrip s hs)
    rw [← bufferFlow_def m k ρ μ a ε hρ hμ] at hflowC
    rw [centralSol_zero, hconn] at hflowC
    exact hflowC.symm
  obtain ⟨hR_ge, hR_gt, hR_lim⟩ := bufferFlow_eq_affineEigenCurve_right
    (m := m) (k := k) (ρ := ρ) (μ := μ) (a := a) (ε := ε) (lamR := lamR) (rR := μ - a)
    hρ hμ hμa.le hlamR hcharR le_rfl
  have hγ_shift : ∀ s : ℝ, γ (s + τ) = bufferFlow m k ρ μ a ε hρ hμ s pR := fun s ↦ by
    dsimp [γ]; rw [(bufferFlow m k ρ μ a ε hρ hμ).map_add s τ pL]
    change bufferFlow m k ρ μ a ε hρ hμ s (γ τ) = _; rw [hγτ]
  refine ⟨hγτ, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, rfl, sub_pos.mpr hμa⟩
  · rw [show t = (t - τ) + τ by ring, hγ_shift]
    obtain ⟨_, hmem, hx⟩ := hR_ge (t - τ) (sub_nonneg.mpr ht); exact ⟨hmem, hx⟩
  · rw [show t = (t - τ) + τ by ring, hγ_shift]
    exact hR_gt hμa (t - τ) (sub_pos.mpr ht)
  · refine (hR_lim.comp (tendsto_atTop_add_const_right atTop (-τ) tendsto_id)).congr fun t ↦ ?_
    change bufferFlow m k ρ μ a ε hρ hμ (t - τ) pR = γ t; rw [← hγ_shift, sub_add_cancel]

/-- **Joint analytic realization of Theorem 3**: for every
`0 < a < 4 / (π + 4)`, along the real-analytic connection parameter curves
`(m_fn ε, k_fn ε, τ_fn ε)` from Lemma 6, for all sufficiently small `ε > 0`, `a < 1`,
`0 < m_fn ε, k_fn ε < 2`, `0 < τ_fn ε`, `ρ < 0 < μ < a`, both lateral regions admit
complex-conjugate focus factorizations (left node-focus, right saddle-focus), the central-zone
orbit connects `leftSwitchingPoint` to `rightSwitchingPoint` inside `[ρ, μ]`, the global flow
orbit stays on `repellingSlowManifold`, converges to `rightEqPoint`, and attains maximal delay
`z_d = a - μ > 0`. -/
theorem exists_bufferPoint_maximal_delay_analytic {a : ℝ} (ha0 : 0 < a)
    (ha_lt : a < 4 / (Real.pi + 4)) :
    a < 1 ∧
    ∃ m_fn k_fn τ_fn : ℝ → ℝ,
      ContDiffAt ℝ ω m_fn 0 ∧ ContDiffAt ℝ ω k_fn 0 ∧ ContDiffAt ℝ ω τ_fn 0 ∧
      m_fn 0 = a * Real.pi / (2 * (1 - a)) ∧
      k_fn 0 = a * Real.pi / (2 * (1 - a)) ∧
      τ_fn 0 = Real.pi ∧
      (∀ᶠ ε in 𝓝 0, rescaledConnMap a (m_fn ε) (k_fn ε) (τ_fn ε) ε = 0) ∧
      (∀ᶠ ε in 𝓝[>] 0,
        let ρ := bufferThresholdLeft (k_fn ε) ε
        let μ := bufferThresholdRight (m_fn ε) ε
        let lamL := leftSlowEigFn (m_fn ε) ε
        let lamR := rightSlowEigFn (k_fn ε) ε
        ∃ (hρ : ρ < 0) (hμ : 0 < μ),
          μ < a ∧ 0 < m_fn ε ∧ 0 < k_fn ε ∧ m_fn ε < 2 ∧ k_fn ε < 2 ∧ 0 < τ_fn ε ∧
          lamL < 0 ∧ lamR < 0 ∧
          (∃ αL βL : ℝ, αL < 0 ∧ 0 < βL ∧ -m_fn ε < lamL ∧ 0 < lamL * αL ∧
            ∀ lam : ℝ, bufferCharPoly (-m_fn ε) ε lam =
              -(lam - lamL) * ((lam - αL) ^ 2 + βL ^ 2)) ∧
          (∃ αR βR : ℝ, 0 < αR ∧ 0 < βR ∧ lamR * αR < 0 ∧
            ∀ lam : ℝ, bufferCharPoly (k_fn ε) ε lam =
              -(lam - lamR) * ((lam - αR) ^ 2 + βR ^ 2)) ∧
          (let γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
            fun t ↦ bufferFlow (m_fn ε) (k_fn ε) ρ μ a ε hρ hμ t
              (leftSwitchingPoint (m_fn ε) ρ a lamL ε)
          γ (τ_fn ε) = rightSwitchingPoint (k_fn ε) μ a lamR ε ∧
          (∀ t ≥ τ_fn ε, γ t ∈ repellingSlowManifold (k_fn ε) μ a lamR ε ∧ μ ≤ (γ t) 0) ∧
          (∀ t > τ_fn ε, μ < (γ t) 0) ∧
          Tendsto γ atTop (𝓝 (rightEqPoint (k_fn ε) a)) ∧
          ((rightEqPoint (k_fn ε) a) 0 - μ = a - μ ∧ 0 < a - μ))) := by
  have ha1 : a < 1 := ha_lt.trans
    ((div_lt_one (by linarith [Real.pi_pos])).mpr (by linarith [Real.pi_pos]))
  obtain ⟨m_fn, k_fn, τ_fn, hm_cd, hk_cd, hτ_cd, hm0, hk0, hτ0, hev_F, hev⟩ :=
    exists_analytic_connection_strip ha0 ha1
  refine ⟨ha1, m_fn, k_fn, τ_fn, hm_cd, hk_cd, hτ_cd, hm0, hk0, hτ0, hev_F, ?_⟩
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hε_pos
  rcases hε with ⟨hm, hk, hτ, hlamL, hlamR, hρ, hμ, hμa, _, hcharR, hconn, hstrip, hfc⟩
  obtain ⟨hm2, hk2, hfacL, hfacR⟩ := hfc ha_lt
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    bufferPoint_maximal_delay hε_pos hm hk hτ hlamR hcharR hρ hμ hμa hconn hstrip
  exact ⟨hρ, hμ, hμa, hm, hk, hm2, hk2, hτ, hlamL, hlamR, hfacL, hfacR, h1, h2, h3, h4, h5⟩

/-! ### 7. Left-manifold approach, invariant functionals, and nearby-orbit blocking -/

private noncomputable def zoneLin (s ε : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mat3Op s (-1) 0 1 0 (-1) (-ε) 0 0

private theorem leftEq_is_eq (m a ε : ℝ) :
    zoneLin (-m) ε (leftEqPoint m a) + WithLp.toLp 2 ![0, 0, ε * a] = 0 := by
  apply euclideanThree_ext <;> (rw [zoneLin, leftEqPoint_def]; simp [mat3Op_def])

private theorem leftSlow_is_eig {m lamL ε : ℝ} (hlam : lamL ≠ 0)
    (hroot : bufferCharPoly (-m) ε lamL = 0) :
    zoneLin (-m) ε (leftSlowVec m lamL ε) = lamL • leftSlowVec m lamL ε := by
  rw [bufferCharPoly_def] at hroot
  apply euclideanThree_ext
  · rw [zoneLin, leftSlowVec_def]; simp [mat3Op_def]
  · rw [zoneLin, leftSlowVec_def]; simp [mat3Op_def]; field_simp [hlam]; linear_combination -hroot
  · rw [zoneLin, leftSlowVec_def]; simp [mat3Op_def]; field_simp [hlam]

/-- **Forward arrival along `\mathcal{S}_\varepsilon^a`**: any point `u₀ = leftEqPoint m a +
rL • leftSlowVec m lamL ε` on `attractingSlowManifold m ρ a lamL ε` (`rL ≤ ρ - a`, `ρ < a`,
`lamL < 0`) flows forward within `attractingSlowManifold` in exact time
`t_a = -(1 / lamL) * Real.log (rL / (ρ - a)) ≥ 0` to `leftSwitchingPoint m ρ a lamL ε`. -/
theorem bufferFlow_left_reach_switchingPoint {m k ρ μ a ε lamL rL : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (hρa : ρ < a) (hlamL : lamL < 0)
    (hcharL : bufferCharPoly (-m) ε lamL = 0) (hrL : rL ≤ ρ - a) :
    let u₀ := leftEqPoint m a + rL • leftSlowVec m lamL ε
    let t_a := -(1 / lamL) * Real.log (rL / (ρ - a))
    0 ≤ t_a ∧
    (∀ t ∈ Icc 0 t_a,
      bufferFlow m k ρ μ a ε hρ hμ t u₀ =
        Dynamics.affineEigenCurve (leftEqPoint m a) (leftSlowVec m lamL ε) lamL rL t ∧
      bufferFlow m k ρ μ a ε hρ hμ t u₀ ∈ attractingSlowManifold m ρ a lamL ε ∧
      (bufferFlow m k ρ μ a ε hρ hμ t u₀) 0 ≤ ρ) ∧
    bufferFlow m k ρ μ a ε hρ hμ t_a u₀ = leftSwitchingPoint m ρ a lamL ε := by
  intro u₀ t_a
  have hρμ : ρ < μ := hρ.trans hμ
  have hρα_neg : ρ - a < 0 := sub_neg.mpr hρa
  have hrL_neg : rL < 0 := hrL.trans_lt hρα_neg
  have hratio_ge : 1 ≤ rL / (ρ - a) := (one_le_div_of_neg hρα_neg).mpr hrL
  have hratio_pos : 0 < rL / (ρ - a) := lt_of_lt_of_le zero_lt_one hratio_ge
  have hlog_nn : 0 ≤ Real.log (rL / (ρ - a)) := Real.log_nonneg hratio_ge
  have hta_nn : 0 ≤ t_a :=
    mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos zero_le_one hlamL.le)) hlog_nn
  have hexp_ta : Real.exp (lamL * t_a) = (ρ - a) / rL := by
    have hlam_ta : lamL * t_a = -Real.log (rL / (ρ - a)) := by
      dsimp [t_a]; field_simp [hlamL.ne]
    rw [hlam_ta, Real.exp_neg, Real.exp_log hratio_pos, inv_div]
  let Z : Set (EuclideanSpace ℝ (Fin 3)) := { u | u 0 ≤ ρ }
  have hvZ : EqOn (bufferField m k ρ μ a ε)
      (fun u ↦ zoneLin (-m) ε u + WithLp.toLp 2 ![0, 0, ε * a]) Z := fun u hu ↦ by
    apply euclideanThree_ext
    · simp [bufferField_ofLp_zero, bufferMap_of_le_left hρμ hu, zoneLin, mat3Op_def]; ring
    · simp [bufferField_ofLp_one, zoneLin, mat3Op_def]; ring
    · simp [bufferField_ofLp_two, zoneLin, mat3Op_def]; ring
  have hZ_step : ∀ s ∈ Icc 0 t_a,
      (Dynamics.affineEigenCurve (leftEqPoint m a) (leftSlowVec m lamL ε) lamL rL s) 0 ≤ ρ := by
    intro s hs
    rw [Dynamics.affineEigenCurve_def, PiLp.add_apply, PiLp.smul_apply, leftEqPoint_def,
      leftSlowVec_def]
    simp only [Matrix.cons_val_zero, smul_eq_mul, mul_one]
    have hexp_ge : (ρ - a) / rL ≤ Real.exp (lamL * s) :=
      hexp_ta ▸ Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.2 hlamL.le)
    have hmul : rL * Real.exp (lamL * s) ≤ ρ - a := by
      have h1 := mul_le_mul_of_nonpos_left hexp_ge hrL_neg.le
      rwa [mul_div_cancel₀ _ hrL_neg.ne] at h1
    linarith
  have hflow : ∀ t ∈ Icc 0 t_a,
      bufferFlow m k ρ μ a ε hρ hμ t u₀ =
        Dynamics.affineEigenCurve (leftEqPoint m a) (leftSlowVec m lamL ε) lamL rL t := by
    intro t ht
    rw [bufferFlow_def]
    exact Dynamics.flowOfLipschitz_eq_affineEigenCurve
      (lipschitzWith_bufferField m k ρ μ a ε hρ hμ) hvZ (leftEq_is_eq m a ε)
      (leftSlow_is_eig hlamL.ne hcharL) fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        exact hZ_step s ⟨hs.1, hs.2.trans ht.2⟩
  refine ⟨hta_nn, fun t ht ↦ ⟨hflow t ht, ?_, hflow t ht ▸ hZ_step t ht⟩, ?_⟩
  · rw [hflow t ht, attractingSlowManifold_def]
    have hx := hZ_step t ht
    rw [Dynamics.affineEigenCurve_def, PiLp.add_apply, PiLp.smul_apply, leftEqPoint_def,
      leftSlowVec_def] at hx
    simp only [Matrix.cons_val_zero, smul_eq_mul, mul_one] at hx
    exact ⟨rL * Real.exp (lamL * t), by linarith, rfl⟩
  · rw [hflow t_a ⟨hta_nn, le_rfl⟩, Dynamics.affineEigenCurve_def, hexp_ta,
      mul_div_cancel₀ _ hrL_neg.ne, leftSwitchingPoint_def]

/-- Exact invariant left-eigenvector linear functional `ℓ(w) = λ_R^2 w_0 - λ_R w_1 + w_2`
associated with the real eigenvalue `λ_R` in the right half-space `{x ≥ μ}`. -/
@[expose] def rightSlowLeftFn (lamR : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  lamR ^ 2 * w 0 - lamR * w 1 + w 2

/-- Definitional expansion of `rightSlowLeftFn`. -/
theorem rightSlowLeftFn_def (lamR : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    rightSlowLeftFn lamR w = lamR ^ 2 * w 0 - lamR * w 1 + w 2 := rfl

/-- Exact normalized slow-manifold coordinate `s(u)` along `rightSlowVec k lamR ε` relative to
the buffer equilibrium `rightEqPoint k a`, defined via `rightSlowLeftFn`. -/
@[expose] noncomputable def rightSlowCoord (k a lamR : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  rightSlowLeftFn lamR (u - rightEqPoint k a) / (3 * lamR ^ 2 - 2 * k * lamR + 1)

/-- Definitional expansion of `rightSlowCoord`. -/
theorem rightSlowCoord_def (k a lamR : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    rightSlowCoord k a lamR u =
      rightSlowLeftFn lamR (u - rightEqPoint k a) / (3 * lamR ^ 2 - 2 * k * lamR + 1) := rfl

private lemma rightSlowDenom_pos {k lamR : ℝ} (hk : 0 < k) (hlamR : lamR < 0) :
    1 ≤ 3 * lamR ^ 2 - 2 * k * lamR + 1 := by nlinarith

private lemma rightSlowCoord_eq_param {k a ε lamR : ℝ} (hk : 0 < k) (hlamR : lamR < 0)
    (hcharR : bufferCharPoly k ε lamR = 0) (r : ℝ) :
    rightSlowCoord k a lamR (rightEqPoint k a + r • rightSlowVec k lamR ε) = r := by
  have hden : 0 < 3 * lamR ^ 2 - 2 * k * lamR + 1 := by linarith [rightSlowDenom_pos hk hlamR]
  rw [rightSlowCoord_def, add_sub_cancel_left, rightSlowLeftFn_def, PiLp.smul_apply,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, rightSlowVec_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  rw [bufferCharPoly_def] at hcharR
  have hnum : lamR ^ 2 * (r * 1) - lamR * (r * (k - lamR)) + r * (-ε / lamR) =
      r * (3 * lamR ^ 2 - 2 * k * lamR + 1) := by
    field_simp [hlamR.ne]; linear_combination r * hcharR
  rw [hnum, mul_div_cancel_right₀ _ hden.ne']

private lemma abs_rightSlowCoord_sub_le {k a lamR : ℝ} (hk : 0 < k) (hlamR : lamR < 0)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    |rightSlowCoord k a lamR u - rightSlowCoord k a lamR v| ≤
      (lamR ^ 2 + |lamR| + 1) * dist u v := by
  have hden : 1 ≤ 3 * lamR ^ 2 - 2 * k * lamR + 1 := rightSlowDenom_pos hk hlamR
  have hsub : rightSlowCoord k a lamR u - rightSlowCoord k a lamR v =
      (lamR ^ 2 * (u 0 - v 0) - lamR * (u 1 - v 1) + (u 2 - v 2)) /
        (3 * lamR ^ 2 - 2 * k * lamR + 1) := by
    simp only [rightSlowCoord_def, rightSlowLeftFn_def, PiLp.sub_apply]; ring
  rw [hsub, abs_div, abs_of_pos (show 0 < 3 * lamR ^ 2 - 2 * k * lamR + 1 by linarith)]
  refine (div_le_self (abs_nonneg _) hden).trans ?_
  have h0 : |u 0 - v 0| ≤ dist u v :=
    (PiLp.norm_apply_le (u - v) 0).trans_eq (dist_eq_norm u v).symm
  have h1 : |u 1 - v 1| ≤ dist u v :=
    (PiLp.norm_apply_le (u - v) 1).trans_eq (dist_eq_norm u v).symm
  have h2 : |u 2 - v 2| ≤ dist u v :=
    (PiLp.norm_apply_le (u - v) 2).trans_eq (dist_eq_norm u v).symm
  calc |lamR ^ 2 * (u 0 - v 0) - lamR * (u 1 - v 1) + (u 2 - v 2)|
      ≤ |lamR ^ 2 * (u 0 - v 0) - lamR * (u 1 - v 1)| + |u 2 - v 2| := abs_add_le _ _
    _ ≤ |lamR ^ 2 * (u 0 - v 0)| + |lamR * (u 1 - v 1)| + |u 2 - v 2| := by
        linarith [abs_sub (lamR ^ 2 * (u 0 - v 0)) (lamR * (u 1 - v 1))]
    _ = lamR ^ 2 * |u 0 - v 0| + |lamR| * |u 1 - v 1| + |u 2 - v 2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg lamR)]
    _ ≤ lamR ^ 2 * dist u v + |lamR| * dist u v + dist u v := by
        nlinarith [sq_nonneg lamR, abs_nonneg lamR]
    _ = (lamR ^ 2 + |lamR| + 1) * dist u v := by ring

private lemma ode_exp_const {f : ℝ → ℝ} {c t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hf : ∀ t ∈ Icc t₁ t₂, HasDerivAt f (c * f t) t) :
    f t₂ = Real.exp (c * (t₂ - t₁)) * f t₁ := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · let g : ℝ → ℝ := fun t ↦ Real.exp (-c * t) * f t
    have hg : ∀ t ∈ Icc t₁ t₂, HasDerivAt g 0 t := fun t ht_mem ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s)) (-c * Real.exp (-c * t)) t :=
        (((hasDerivAt_id' t).const_mul (-c)).exp).congr_deriv (by ring)
      exact (hexp.mul (hf t ht_mem)).congr_deriv (by ring)
    have hcont : ContinuousOn g (Icc t₁ t₂) := fun t ht_mem ↦
      (hg t ht_mem).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_hasDerivAt_eq_slope g 0 hlt hcont fun t ht_mem ↦ hg t (Ioo_subset_Icc_self ht_mem)
    have hg_eq : g t₂ = g t₁ := by
      change (0 : ℝ) = (g t₂ - g t₁) / (t₂ - t₁) at hslope
      rw [← eq_comm, div_eq_zero_iff] at hslope
      rcases hslope with hsub | hden
      · exact sub_eq_zero.mp hsub
      · exact absurd hden (sub_ne_zero.mpr hlt.ne')
    calc f t₂ = Real.exp (c * t₂) * g t₂ := by
          dsimp [g]; rw [← mul_assoc, ← Real.exp_add]; simp
      _ = Real.exp (c * t₂) * (Real.exp (-c * t₁) * f t₁) := by rw [hg_eq]
      _ = (Real.exp (c * t₂) * Real.exp (-c * t₁)) * f t₁ := by ring
      _ = Real.exp (c * (t₂ - t₁)) * f t₁ := by rw [← Real.exp_add]; ring_nf

private lemma hasDerivAt_bufferFlow_sub_rightEq {m k ρ μ a ε : ℝ} (hρ : ρ < 0) (hμ : 0 < μ)
    (q : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (hx : μ ≤ (bufferFlow m k ρ μ a ε hρ hμ t q) 0) :
    let u := bufferFlow m k ρ μ a ε hρ hμ t q
    HasDerivAt (fun s ↦ bufferFlow m k ρ μ a ε hρ hμ s q - rightEqPoint k a)
      (zoneLin k ε (u - rightEqPoint k a)) t := by
  intro u
  have hflow := (hasDerivAt_bufferFlow m k ρ μ a ε hρ hμ q t).sub_const (rightEqPoint k a)
  refine hflow.congr_deriv ?_
  apply euclideanThree_ext
  · rw [bufferField_ofLp_zero, bufferMap_of_ge_right (hρ.trans hμ) hx, zoneLin, rightEqPoint_def]
    simp [mat3Op_def]; ring
  · rw [bufferField_ofLp_one, zoneLin, rightEqPoint_def]
    simp [mat3Op_def]; ring
  · rw [bufferField_ofLp_two, zoneLin, rightEqPoint_def]
    simp [mat3Op_def]; ring

private lemma hasDerivAt_rightSlowCoord_of_ge {m k ρ μ a ε lamR : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (hcharR : bufferCharPoly k ε lamR = 0)
    (q : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (hx : μ ≤ (bufferFlow m k ρ μ a ε hρ hμ t q) 0) :
    HasDerivAt (fun s ↦ rightSlowCoord k a lamR (bufferFlow m k ρ μ a ε hρ hμ s q))
      (lamR * rightSlowCoord k a lamR (bufferFlow m k ρ μ a ε hρ hμ t q)) t := by
  have hd := hasDerivAt_bufferFlow_sub_rightEq hρ hμ q hx
  have h0 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t hd
  have h1 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t hd
  have h2 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.comp_hasDerivAt t hd
  have hL : HasDerivAt
      (fun s ↦ rightSlowLeftFn lamR (bufferFlow m k ρ μ a ε hρ hμ s q - rightEqPoint k a))
      (lamR * rightSlowLeftFn lamR (bufferFlow m k ρ μ a ε hρ hμ t q - rightEqPoint k a)) t := by
    refine (((h0.const_mul (lamR ^ 2)).sub (h1.const_mul lamR)).add h2).congr_deriv ?_
    rw [bufferCharPoly_def] at hcharR
    change lamR ^ 2 * (zoneLin k ε (bufferFlow m k ρ μ a ε hρ hμ t q - rightEqPoint k a)) 0 -
        lamR * (zoneLin k ε (bufferFlow m k ρ μ a ε hρ hμ t q - rightEqPoint k a)) 1 +
        (zoneLin k ε (bufferFlow m k ρ μ a ε hρ hμ t q - rightEqPoint k a)) 2 =
      lamR * rightSlowLeftFn lamR (bufferFlow m k ρ μ a ε hρ hμ t q - rightEqPoint k a)
    rw [rightSlowLeftFn_def, zoneLin, mat3Op_apply_zero, mat3Op_apply_one, mat3Op_apply_two,
      PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply]
    linear_combination ((bufferFlow m k ρ μ a ε hρ hμ t q) 0 - (rightEqPoint k a) 0) * hcharR
  simpa only [rightSlowCoord_def, mul_div_assoc'] using
    hL.div_const (3 * lamR ^ 2 - 2 * k * lamR + 1)

/-- Transverse projection of `u - rightEqPoint k a` relative to `rightSlowVec k lamR ε`. -/
@[expose] noncomputable def rightTransVec (k a ε lamR : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (u - rightEqPoint k a) - rightSlowCoord k a lamR u • rightSlowVec k lamR ε

/-- Definitional expansion of `rightTransVec`. -/
theorem rightTransVec_def (k a ε lamR : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    rightTransVec k a ε lamR u =
      (u - rightEqPoint k a) - rightSlowCoord k a lamR u • rightSlowVec k lamR ε := rfl

/-- Transverse focus quadratic energy `E_trans` for the right half-space `{x ≥ μ}`. -/
@[expose] noncomputable def rightTransEnergySq (k a ε lamR αR βR : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((αR + lamR) * (rightTransVec k a ε lamR u) 0 - (rightTransVec k a ε lamR u) 1) ^ 2 +
    (βR * (rightTransVec k a ε lamR u) 0) ^ 2

/-- Definitional expansion of `rightTransEnergySq`. -/
theorem rightTransEnergySq_def (k a ε lamR αR βR : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    rightTransEnergySq k a ε lamR αR βR u =
      ((αR + lamR) * (rightTransVec k a ε lamR u) 0 - (rightTransVec k a ε lamR u) 1) ^ 2 +
        (βR * (rightTransVec k a ε lamR u) 0) ^ 2 := rfl

private lemma rightSlowLeftFn_rightTransVec {k a ε lamR : ℝ} (hk : 0 < k) (hlamR : lamR < 0)
    (hcharR : bufferCharPoly k ε lamR = 0) (u : EuclideanSpace ℝ (Fin 3)) :
    rightSlowLeftFn lamR (rightTransVec k a ε lamR u) = 0 := by
  have hden : (0 : ℝ) < 3 * lamR ^ 2 - 2 * k * lamR + 1 := by
    linarith [rightSlowDenom_pos hk hlamR]
  have hvec_val : rightSlowLeftFn lamR (rightSlowVec k lamR ε) =
      3 * lamR ^ 2 - 2 * k * lamR + 1 := by
    rw [bufferCharPoly_def] at hcharR
    rw [rightSlowLeftFn_def, rightSlowVec_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    field_simp [hlamR.ne]; linear_combination hcharR
  simp only [rightTransVec_def, rightSlowLeftFn_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [rightSlowCoord_def]
  have h1 : lamR ^ 2 * (rightSlowVec k lamR ε) 0 - lamR * (rightSlowVec k lamR ε) 1 +
      (rightSlowVec k lamR ε) 2 = 3 * lamR ^ 2 - 2 * k * lamR + 1 := hvec_val
  set num := rightSlowLeftFn lamR (u - rightEqPoint k a)
  have hnum_eq : lamR ^ 2 * (u 0 - (rightEqPoint k a) 0) -
      lamR * (u 1 - (rightEqPoint k a) 1) + (u 2 - (rightEqPoint k a) 2) = num := by
    simp only [num, rightSlowLeftFn_def, PiLp.sub_apply]
  have hdiv_mul : (num / (3 * lamR ^ 2 - 2 * k * lamR + 1)) *
      (3 * lamR ^ 2 - 2 * k * lamR + 1) = num := div_mul_cancel₀ _ hden.ne'
  linear_combination hnum_eq - (num / (3 * lamR ^ 2 - 2 * k * lamR + 1)) * h1 - hdiv_mul

/-- Non-degeneracy of the saddle-focus transverse energy `rightTransEnergySq`: when `0 < βR`,
`rightTransEnergySq k a ε lamR αR βR u = 0` iff `rightTransVec k a ε lamR u = 0`. -/
theorem rightTransEnergySq_eq_zero_iff {k a ε lamR αR βR : ℝ} (hk : 0 < k) (hlamR : lamR < 0)
    (hβR : 0 < βR) (hcharR : bufferCharPoly k ε lamR = 0) (u : EuclideanSpace ℝ (Fin 3)) :
    rightTransEnergySq k a ε lamR αR βR u = 0 ↔ rightTransVec k a ε lamR u = 0 := by
  constructor
  · intro hE
    rw [rightTransEnergySq_def] at hE
    have hsq1 : ((αR + lamR) * (rightTransVec k a ε lamR u) 0 -
        (rightTransVec k a ε lamR u) 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((αR + lamR) * (rightTransVec k a ε lamR u) 0 -
        (rightTransVec k a ε lamR u) 1), sq_nonneg (βR * (rightTransVec k a ε lamR u) 0)]
    have hsq2 : (βR * (rightTransVec k a ε lamR u) 0) ^ 2 = 0 := by linarith
    have hw0 : (rightTransVec k a ε lamR u) 0 = 0 :=
      (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq2)).resolve_left hβR.ne'
    have hw1 : (rightTransVec k a ε lamR u) 1 = 0 := by
      have hlin := sq_eq_zero_iff.mp hsq1
      rw [hw0, mul_zero, zero_sub, neg_eq_zero] at hlin
      exact hlin
    have hker := rightSlowLeftFn_rightTransVec (a := a) hk hlamR hcharR u
    rw [rightSlowLeftFn_def, hw0, hw1] at hker
    have hw2 : (rightTransVec k a ε lamR u) 2 = 0 := by linarith
    exact euclideanThree_ext hw0 hw1 hw2
  · intro hw
    rw [rightTransEnergySq_def, hw]
    simp

private lemma hasDerivAt_rightTransEnergySq_of_ge {m k ρ μ a ε lamR αR βR : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (hk : 0 < k) (hlamR : lamR < 0)
    (hfacR : ∀ lam : ℝ, bufferCharPoly k ε lam = -(lam - lamR) * ((lam - αR) ^ 2 + βR ^ 2))
    (q : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (hx : μ ≤ (bufferFlow m k ρ μ a ε hρ hμ t q) 0) :
    HasDerivAt
      (fun s ↦ rightTransEnergySq k a ε lamR αR βR (bufferFlow m k ρ μ a ε hρ hμ s q))
      (2 * αR * rightTransEnergySq k a ε lamR αR βR (bufferFlow m k ρ μ a ε hρ hμ t q)) t := by
  have hcharR : bufferCharPoly k ε lamR = 0 := bufferCharPoly_root_of_vieta hfacR
  obtain ⟨hk_v, h1_v, hε_v⟩ := bufferCharPoly_vieta hfacR
  have hd_diff := hasDerivAt_bufferFlow_sub_rightEq hρ hμ q hx
  have hd_s := hasDerivAt_rightSlowCoord_of_ge hρ hμ hcharR q hx
  have hd_w : HasDerivAt
      (fun s ↦ rightTransVec k a ε lamR (bufferFlow m k ρ μ a ε hρ hμ s q))
      (zoneLin k ε (rightTransVec k a ε lamR (bufferFlow m k ρ μ a ε hρ hμ t q))) t := by
    refine (hd_diff.sub (hd_s.smul_const (rightSlowVec k lamR ε))).congr_deriv ?_
    have heig : zoneLin k ε (rightSlowVec k lamR ε) = lamR • rightSlowVec k lamR ε := by
      rw [bufferCharPoly_def] at hcharR
      apply euclideanThree_ext
      · rw [zoneLin, rightSlowVec_def]; simp [mat3Op_def]
      · rw [zoneLin, rightSlowVec_def]; simp [mat3Op_def]; field_simp [hlamR.ne]
        linear_combination -hcharR
      · rw [zoneLin, rightSlowVec_def]; simp [mat3Op_def]; field_simp [hlamR.ne]
    have hlin : zoneLin k ε ((bufferFlow m k ρ μ a ε hρ hμ t q - rightEqPoint k a) -
          rightSlowCoord k a lamR (bufferFlow m k ρ μ a ε hρ hμ t q) • rightSlowVec k lamR ε) =
        zoneLin k ε (bufferFlow m k ρ μ a ε hρ hμ t q - rightEqPoint k a) -
          (lamR * rightSlowCoord k a lamR (bufferFlow m k ρ μ a ε hρ hμ t q)) •
            rightSlowVec k lamR ε := by
      rw [map_sub, map_smul, heig, smul_smul, mul_comm lamR]
    exact hlin.symm
  have hw0 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t hd_w
  have hw1 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t hd_w
  set w := rightTransVec k a ε lamR (bufferFlow m k ρ μ a ε hρ hμ t q)
  have hker : rightSlowLeftFn lamR w = 0 :=
    rightSlowLeftFn_rightTransVec hk hlamR hcharR (bufferFlow m k ρ μ a ε hρ hμ t q)
  have hw2 : w 2 = lamR * w 1 - lamR ^ 2 * w 0 := by
    rw [rightSlowLeftFn_def] at hker; linarith
  have hξ : HasDerivAt
      (fun s ↦ (αR + lamR) * (rightTransVec k a ε lamR (bufferFlow m k ρ μ a ε hρ hμ s q)) 0 -
        (rightTransVec k a ε lamR (bufferFlow m k ρ μ a ε hρ hμ s q)) 1)
      (αR * ((αR + lamR) * w 0 - w 1) - βR * (βR * w 0)) t := by
    refine ((hw0.const_mul (αR + lamR)).sub hw1).congr_deriv ?_
    change (αR + lamR) * (zoneLin k ε w) 0 - (zoneLin k ε w) 1 = _
    rw [zoneLin, mat3Op_apply_zero, mat3Op_apply_one, hw2]
    linear_combination (w 0) * ((αR + lamR) * hk_v - h1_v)
  have hη : HasDerivAt
      (fun s ↦ βR * (rightTransVec k a ε lamR (bufferFlow m k ρ μ a ε hρ hμ s q)) 0)
      (αR * (βR * w 0) + βR * ((αR + lamR) * w 0 - w 1)) t := by
    refine (hw0.const_mul βR).congr_deriv ?_
    change βR * (zoneLin k ε w) 0 = _
    rw [zoneLin, mat3Op_apply_zero]
    linear_combination (βR * w 0) * hk_v
  refine (((hξ.pow 2).add (hη.pow 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [rightTransEnergySq_def]; dsimp only [w]; ring

/-- **Nearby-orbit blocking near the buffer point (`PDTV.tex:604–605, 717, 720`)**: given
the connection data of `bufferPoint_maximal_delay` together with the left slow root `lamL < 0` and
right saddle-focus factorization (`0 < αR`, `0 < βR`), for every initial point `u₀` on
`attractingSlowManifold m ρ a lamL ε` (`rL ≤ ρ - a`):
1. `u₀` reaches `leftSwitchingPoint` in exact time `t_a = -(1 / lamL) * Real.log (rL / (ρ - a)) ≥ 0`
   inside `attractingSlowManifold`, crosses `[ρ, μ]` in time `τ` to `rightSwitchingPoint`, stays on
   `repellingSlowManifold` for `t ≥ t_a + τ`, and converges to the buffer equilibrium
   `rightEqPoint k a = (a, k * a, a)`.
2. For every tubular radius `δ > 0`, tolerance `η > 0`, and horizon `T > 0`, there exists `r_in > 0`
   such that every `q ∈ Metric.ball u₀ r_in` stays within `min δ η` of `repellingSlowManifold` on
   `[t_a + τ, t_a + τ + T]`, stays within `min δ η / 2 + (a - μ) * exp (lamR * T) * ‖vR‖` of
   `rightEqPoint k a` at `t_a + τ + T`, and on any `[t_a + τ, t_exit]` (`t_exit ≥ t_a + τ + T`)
   remaining in `{μ ≤ x}` undergoes exponential slow-coordinate contraction
   `|s(t_exit)| ≤ exp (lamR * T) * |s(t_a + τ)|` alongside exact exponential expansion
   `E_trans(t_exit) = exp (2 * αR * (t_exit - (t_a + τ))) * E_trans(t_a + τ)` (strictly positive
   and strictly increasing whenever `rightTransVec k a ε lamR (φ (t_a + τ) q) ≠ 0`).
3. For every `δ > 0` and `η > 0`, there exists a blocking horizon `T₀ > 0` such that for every
   `T ≥ T₀`, there exists `r_in > 0` such that every `q ∈ Metric.ball u₀ r_in` stays within
   `min δ η` of `repellingSlowManifold` on `[t_a + τ, t_a + τ + T]`, satisfies
   `bufferFlow ... (t_a + τ + T) q ∈ Metric.ball (rightEqPoint k a) (min δ η)` (hence
   `|(bufferFlow ... (t_a + τ + T) q) 2 - a| < η`), and for any `t_exit ≥ t_a + τ + T` staying in
   `{μ ≤ x}` on `[t_a + τ, t_exit]`, satisfies `|s(t_exit)| ≤ exp (lamR * T) * |s(t_a + τ)|` and
   places the slow-manifold shadow basepoint `p_exit := rightEqPoint k a + s(t_exit) • vR` inside
   `repellingSlowManifold k μ a lamR ε ∩ Metric.ball (rightEqPoint k a) (min δ η)` with
   `|p_exit 2 - a| < η`. -/
theorem bufferPoint_nearby_orbit_blocking {m k a ε τ lamL lamR αR βR rL : ℝ}
    (hε : 0 < ε) (hm : 0 < m) (hk : 0 < k) (hτ : 0 < τ)
    (hlamL : lamL < 0) (hcharL : bufferCharPoly (-m) ε lamL = 0)
    (hlamR : lamR < 0) (hαR : 0 < αR) (hβR : 0 < βR)
    (hfacR : ∀ lam : ℝ, bufferCharPoly k ε lam = -(lam - lamR) * ((lam - αR) ^ 2 + βR ^ 2))
    (hρ : bufferThresholdLeft k ε < 0) (hμ : 0 < bufferThresholdRight m ε)
    (hμa : bufferThresholdRight m ε < a)
    (hconn : centralSol (bufferCentralIntercept m k ε) a ε τ
      (leftSwitchingPoint m (bufferThresholdLeft k ε) a lamL ε) =
      rightSwitchingPoint k (bufferThresholdRight m ε) a lamR ε)
    (hstrip : ∀ s ∈ Icc 0 τ,
      (centralSol (bufferCentralIntercept m k ε) a ε s
        (leftSwitchingPoint m (bufferThresholdLeft k ε) a lamL ε)) 0 ∈
        Icc (bufferThresholdLeft k ε) (bufferThresholdRight m ε))
    (hrL : rL ≤ bufferThresholdLeft k ε - a) :
    let ρ := bufferThresholdLeft k ε
    let μ := bufferThresholdRight m ε
    let φ := bufferFlow m k ρ μ a ε hρ hμ
    let u₀ := leftEqPoint m a + rL • leftSlowVec m lamL ε
    let t_a := -(1 / lamL) * Real.log (rL / (ρ - a))
    0 ≤ t_a ∧
    (∀ t ∈ Icc 0 t_a, φ t u₀ ∈ attractingSlowManifold m ρ a lamL ε) ∧
    φ t_a u₀ = leftSwitchingPoint m ρ a lamL ε ∧
    φ (t_a + τ) u₀ = rightSwitchingPoint k μ a lamR ε ∧
    (∀ t ≥ t_a + τ, φ t u₀ ∈ repellingSlowManifold k μ a lamR ε ∧ μ ≤ (φ t u₀) 0) ∧
    Tendsto (fun t ↦ φ t u₀) atTop (𝓝 (rightEqPoint k a)) ∧
    (∀ δ > 0, ∀ η > 0, ∀ T > 0, ∃ r_in > 0, ∀ q ∈ Metric.ball u₀ r_in,
      (∀ t ∈ Icc (t_a + τ) (t_a + τ + T),
        ∃ p ∈ repellingSlowManifold k μ a lamR ε, dist (φ t q) p < min δ η) ∧
      dist (φ (t_a + τ + T) q) (rightEqPoint k a) <
        min δ η / 2 + (a - μ) * Real.exp (lamR * T) * ‖rightSlowVec k lamR ε‖ ∧
      ∀ t_exit ≥ t_a + τ + T, (∀ t ∈ Icc (t_a + τ) t_exit, μ ≤ (φ t q) 0) →
        rightSlowCoord k a lamR (φ t_exit q) =
          Real.exp (lamR * (t_exit - (t_a + τ))) * rightSlowCoord k a lamR (φ (t_a + τ) q) ∧
        |rightSlowCoord k a lamR (φ t_exit q)| ≤
          Real.exp (lamR * T) * |rightSlowCoord k a lamR (φ (t_a + τ) q)| ∧
        |rightSlowCoord k a lamR (φ (t_a + τ) q)| ≤ (a - μ) + 1 ∧
        rightTransEnergySq k a ε lamR αR βR (φ (t_a + τ) q) ≤
          rightTransEnergySq k a ε lamR αR βR (φ t_exit q) ∧
        rightTransEnergySq k a ε lamR αR βR (φ t_exit q) =
          Real.exp (2 * αR * (t_exit - (t_a + τ))) *
            rightTransEnergySq k a ε lamR αR βR (φ (t_a + τ) q) ∧
        (rightTransVec k a ε lamR (φ (t_a + τ) q) ≠ 0 →
          0 < rightTransEnergySq k a ε lamR αR βR (φ (t_a + τ) q) ∧
          rightTransEnergySq k a ε lamR αR βR (φ (t_a + τ) q) <
            rightTransEnergySq k a ε lamR αR βR (φ t_exit q))) ∧
    (∀ δ > 0, ∀ η > 0, ∃ T₀ > 0, ∀ T ≥ T₀, ∃ r_in > 0, ∀ q ∈ Metric.ball u₀ r_in,
      (∀ t ∈ Icc (t_a + τ) (t_a + τ + T),
        ∃ p ∈ repellingSlowManifold k μ a lamR ε, dist (φ t q) p < min δ η) ∧
      φ (t_a + τ + T) q ∈ Metric.ball (rightEqPoint k a) (min δ η) ∧
      |(φ (t_a + τ + T) q) 2 - a| < η ∧
      ∀ t_exit ≥ t_a + τ + T, (∀ t ∈ Icc (t_a + τ) t_exit, μ ≤ (φ t q) 0) →
        let s_exit := rightSlowCoord k a lamR (φ t_exit q)
        let p_exit := rightEqPoint k a + s_exit • rightSlowVec k lamR ε
        |s_exit| ≤ Real.exp (lamR * T) * |rightSlowCoord k a lamR (φ (t_a + τ) q)| ∧
        |s_exit| < min η (a - μ) ∧
        p_exit ∈ repellingSlowManifold k μ a lamR ε ∧
        p_exit ∈ Metric.ball (rightEqPoint k a) (min δ η) ∧
        |p_exit 2 - a| < η) := by
  intro ρ μ φ u₀ t_a
  have hρa : ρ < a := hρ.trans (hμ.trans hμa)
  have hcharR : bufferCharPoly k ε lamR = 0 := bufferCharPoly_root_of_vieta hfacR
  obtain ⟨hta_nn, hL_seg, hta_eq⟩ :=
    bufferFlow_left_reach_switchingPoint (k := k) (μ := μ) hρ hμ hρa hlamL hcharL hrL
  obtain ⟨hγτ, hγ_ge, _, hγ_lim, _⟩ :=
    bufferPoint_maximal_delay hε hm hk hτ hlamR hcharR hρ hμ hμa hconn hstrip
  have hshift_ta : ∀ s : ℝ, φ (s + t_a) u₀ = φ s (leftSwitchingPoint m ρ a lamL ε) := fun s ↦ by
    dsimp [φ]; rw [(bufferFlow m k ρ μ a ε hρ hμ).map_add s t_a u₀, hta_eq]
  have htaτ_eq : φ (t_a + τ) u₀ = rightSwitchingPoint k μ a lamR ε := by
    rw [add_comm t_a τ, hshift_ta τ]; exact hγτ
  obtain ⟨hR_ge, _, _⟩ := bufferFlow_eq_affineEigenCurve_right
    (m := m) (k := k) (ρ := ρ) (μ := μ) (a := a) (ε := ε) (lamR := lamR) (rR := μ - a)
    hρ hμ hμa.le hlamR hcharR le_rfl
  have hu₀_after : ∀ s ≥ 0,
      φ (t_a + τ + s) u₀ =
        rightEqPoint k a + ((μ - a) * Real.exp (lamR * s)) • rightSlowVec k lamR ε ∧
      φ (t_a + τ + s) u₀ ∈ repellingSlowManifold k μ a lamR ε := fun s hs ↦ by
    have hfl : φ (t_a + τ + s) u₀ = φ s (rightSwitchingPoint k μ a lamR ε) := by
      dsimp [φ]
      rw [show t_a + τ + s = s + (t_a + τ) by ring,
        (bufferFlow m k ρ μ a ε hρ hμ).map_add s (t_a + τ) u₀, htaτ_eq]
    obtain ⟨heq, hmem, _⟩ := hR_ge s hs
    rw [heq, Dynamics.affineEigenCurve_def] at hmem
    rw [hfl, rightSwitchingPoint_def, heq, Dynamics.affineEigenCurve_def]
    exact ⟨rfl, hmem⟩
  have hK_pos : 0 < max |m| |k| + |ε| + 3 := by positivity
  have hrad_ball : ∀ {M r_out : ℝ}, 0 < M → 0 < r_out → ∃ r_in > 0,
      ∀ q ∈ Metric.ball u₀ r_in, ∀ t ∈ Icc 0 M, dist (φ t q) (φ t u₀) < r_out := by
    intro M r_out hM hr_out
    set K := max |m| |k| + |ε| + 3
    refine ⟨r_out / Real.exp (K * M), by positivity, fun q hq t ht ↦ ?_⟩
    have hlip := TauCeti.lipschitzWith_flowOfLipschitz
      (lipschitzWith_bufferField m k ρ μ a ε hρ hμ) t
    have hdist := hlip.dist_le_mul q u₀
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, ← bufferFlow_def m k ρ μ a ε hρ hμ] at hdist
    have hexp_le : Real.exp ((K.toNNReal : ℝ) * |t|) ≤ Real.exp (K * M) := by
      rw [Real.coe_toNNReal K hK_pos.le, abs_of_nonneg ht.1]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_pos.le)
    calc dist (φ t q) (φ t u₀)
        ≤ Real.exp ((K.toNNReal : ℝ) * |t|) * dist q u₀ := hdist
      _ ≤ Real.exp (K * M) * dist q u₀ := mul_le_mul_of_nonneg_right hexp_le dist_nonneg
      _ < Real.exp (K * M) * (r_out / Real.exp (K * M)) :=
          mul_lt_mul_of_pos_left (Metric.mem_ball.mp hq) (Real.exp_pos _)
      _ = r_out := mul_div_cancel₀ _ (Real.exp_pos _).ne'
  have hstay_block : ∀ {δ η T : ℝ}, 0 < δ → 0 < η → 0 < T → ∃ r_in > 0,
      ∀ q ∈ Metric.ball u₀ r_in,
        (∀ t ∈ Icc (t_a + τ) (t_a + τ + T),
          ∃ p ∈ repellingSlowManifold k μ a lamR ε, dist (φ t q) p < min δ η) ∧
        dist (φ (t_a + τ + T) q) (rightEqPoint k a) <
          min δ η / 2 + (a - μ) * Real.exp (lamR * T) * ‖rightSlowVec k lamR ε‖ ∧
        ∀ t_exit ≥ t_a + τ + T, (∀ t ∈ Icc (t_a + τ) t_exit, μ ≤ (φ t q) 0) →
          rightSlowCoord k a lamR (φ t_exit q) =
            Real.exp (lamR * (t_exit - (t_a + τ))) * rightSlowCoord k a lamR (φ (t_a + τ) q) ∧
          |rightSlowCoord k a lamR (φ t_exit q)| ≤
            Real.exp (lamR * T) * |rightSlowCoord k a lamR (φ (t_a + τ) q)| ∧
          |rightSlowCoord k a lamR (φ (t_a + τ) q)| ≤ (a - μ) + 1 ∧
          rightTransEnergySq k a ε lamR αR βR (φ (t_a + τ) q) ≤
            rightTransEnergySq k a ε lamR αR βR (φ t_exit q) ∧
          rightTransEnergySq k a ε lamR αR βR (φ t_exit q) =
            Real.exp (2 * αR * (t_exit - (t_a + τ))) *
              rightTransEnergySq k a ε lamR αR βR (φ (t_a + τ) q) ∧
          (rightTransVec k a ε lamR (φ (t_a + τ) q) ≠ 0 →
            0 < rightTransEnergySq k a ε lamR αR βR (φ (t_a + τ) q) ∧
            rightTransEnergySq k a ε lamR αR βR (φ (t_a + τ) q) <
              rightTransEnergySq k a ε lamR αR βR (φ t_exit q)) := by
    intro δ η T hδ hη hT
    set r_out := min (min δ η / 2) (1 / (lamR ^ 2 + |lamR| + 1))
    have hr_out : 0 < r_out := lt_min (by positivity) (by positivity)
    obtain ⟨r_in, hr_in, hball⟩ := hrad_ball (M := t_a + τ + T) (by linarith) hr_out
    refine ⟨r_in, hr_in, fun q hq ↦ ?_⟩
    have hnear : ∀ t ∈ Icc (t_a + τ) (t_a + τ + T),
        ∃ p ∈ repellingSlowManifold k μ a lamR ε, dist (φ t q) p < min δ η := fun t ht ↦ by
      obtain ⟨_, hmem⟩ := hu₀_after (t - (t_a + τ)) (sub_nonneg.mpr ht.1)
      rw [add_sub_cancel] at hmem
      refine ⟨φ t u₀, hmem, (hball q hq t ⟨by linarith [ht.1], ht.2⟩).trans_le ?_⟩
      exact (min_le_left _ _).trans (half_le_self_iff.mpr (lt_min hδ hη).le)
    have hT_dist : dist (φ (t_a + τ + T) q) (rightEqPoint k a) <
        min δ η / 2 + (a - μ) * Real.exp (lamR * T) * ‖rightSlowVec k lamR ε‖ := by
      have h1 : dist (φ (t_a + τ + T) q) (φ (t_a + τ + T) u₀) < min δ η / 2 :=
        (hball q hq (t_a + τ + T) ⟨by linarith, le_rfl⟩).trans_le (min_le_left _ _)
      obtain ⟨hu_eq, _⟩ := hu₀_after T hT.le
      have h2 : dist (φ (t_a + τ + T) u₀) (rightEqPoint k a) =
          (a - μ) * Real.exp (lamR * T) * ‖rightSlowVec k lamR ε‖ := by
        rw [hu_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_neg (sub_neg.mpr hμa), abs_of_pos (Real.exp_pos _), neg_sub]
      linarith [dist_triangle (φ (t_a + τ + T) q) (φ (t_a + τ + T) u₀) (rightEqPoint k a)]
    refine ⟨hnear, hT_dist, fun t_exit htexit hstay ↦ ?_⟩
    have htaτ_le : t_a + τ ≤ t_exit := by linarith
    have hs_eq : rightSlowCoord k a lamR (φ t_exit q) =
        Real.exp (lamR * (t_exit - (t_a + τ))) * rightSlowCoord k a lamR (φ (t_a + τ) q) :=
      ode_exp_const htaτ_le fun t ht ↦ hasDerivAt_rightSlowCoord_of_ge hρ hμ hcharR q (hstay t ht)
    have hs_abs : |rightSlowCoord k a lamR (φ t_exit q)| ≤
        Real.exp (lamR * T) * |rightSlowCoord k a lamR (φ (t_a + τ) q)| := by
      rw [hs_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) hlamR.le)
    have hs_init : |rightSlowCoord k a lamR (φ (t_a + τ) q)| ≤ (a - μ) + 1 := by
      have hsub := abs_rightSlowCoord_sub_le (a := a) hk hlamR (φ (t_a + τ) q) (φ (t_a + τ) u₀)
      have hdist_taτ : dist (φ (t_a + τ) q) (φ (t_a + τ) u₀) < 1 / (lamR ^ 2 + |lamR| + 1) :=
        (hball q hq (t_a + τ) ⟨by linarith, by linarith⟩).trans_le (min_le_right _ _)
      have hmul : (lamR ^ 2 + |lamR| + 1) * dist (φ (t_a + τ) q) (φ (t_a + τ) u₀) < 1 := by
        have hpos_c : 0 < lamR ^ 2 + |lamR| + 1 := by positivity
        simpa only [mul_one_div, div_self hpos_c.ne'] using
          mul_lt_mul_of_pos_left hdist_taτ hpos_c
      have hs_u₀ : rightSlowCoord k a lamR (φ (t_a + τ) u₀) = μ - a := by
        rw [htaτ_eq, rightSwitchingPoint_def]; exact rightSlowCoord_eq_param hk hlamR hcharR (μ - a)
      have htri : |rightSlowCoord k a lamR (φ (t_a + τ) q)| ≤
          |rightSlowCoord k a lamR (φ (t_a + τ) q) - rightSlowCoord k a lamR (φ (t_a + τ) u₀)| +
            |rightSlowCoord k a lamR (φ (t_a + τ) u₀)| := by
        simpa only [sub_add_cancel] using abs_add_le
          (rightSlowCoord k a lamR (φ (t_a + τ) q) - rightSlowCoord k a lamR (φ (t_a + τ) u₀))
          (rightSlowCoord k a lamR (φ (t_a + τ) u₀))
      have hμa' : μ < a := hμa
      rw [hs_u₀] at hsub
      rw [hs_u₀, abs_of_neg (sub_neg.mpr hμa'), neg_sub] at htri
      linarith
    have hE_eq : rightTransEnergySq k a ε lamR αR βR (φ t_exit q) =
        Real.exp (2 * αR * (t_exit - (t_a + τ))) *
          rightTransEnergySq k a ε lamR αR βR (φ (t_a + τ) q) :=
      ode_exp_const htaτ_le fun t ht ↦
        hasDerivAt_rightTransEnergySq_of_ge hρ hμ hk hlamR hfacR q (hstay t ht)
    have hE_ge : rightTransEnergySq k a ε lamR αR βR (φ (t_a + τ) q) ≤
        rightTransEnergySq k a ε lamR αR βR (φ t_exit q) := by
      rw [hE_eq]
      have h1 : 1 ≤ Real.exp (2 * αR * (t_exit - (t_a + τ))) :=
        Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr htaτ_le))
      have hnn : 0 ≤ rightTransEnergySq k a ε lamR αR βR (φ (t_a + τ) q) := by
        rw [rightTransEnergySq_def]; positivity
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hnn
    have hE_gt : rightTransVec k a ε lamR (φ (t_a + τ) q) ≠ 0 →
        0 < rightTransEnergySq k a ε lamR αR βR (φ (t_a + τ) q) ∧
        rightTransEnergySq k a ε lamR αR βR (φ (t_a + τ) q) <
          rightTransEnergySq k a ε lamR αR βR (φ t_exit q) := by
      intro hne
      have hpos : 0 < rightTransEnergySq k a ε lamR αR βR (φ (t_a + τ) q) := by
        have hnn : 0 ≤ rightTransEnergySq k a ε lamR αR βR (φ (t_a + τ) q) := by
          rw [rightTransEnergySq_def]; positivity
        exact lt_of_le_of_ne hnn fun h0 ↦
          hne ((rightTransEnergySq_eq_zero_iff hk hlamR hβR hcharR _).mp h0.symm)
      have h1 : 1 < Real.exp (2 * αR * (t_exit - (t_a + τ))) :=
        Real.one_lt_exp_iff.mpr (mul_pos (by positivity) (by linarith))
      exact ⟨hpos, by rw [hE_eq]; exact lt_mul_of_one_lt_left hpos h1⟩
    exact ⟨hs_eq, hs_abs, hs_init, hE_ge, hE_eq, hE_gt⟩
  refine ⟨hta_nn, fun t ht ↦ (hL_seg t ht).2.1, hta_eq, htaτ_eq, ?_, ?_,
    fun δ hδ η hη T hT ↦ hstay_block hδ hη hT, ?_⟩
  · intro t ht
    rw [show t = (t - (t_a + τ)) + (t_a + τ) by ring,
      show (t - (t_a + τ)) + (t_a + τ) = (t - t_a) + t_a by ring, hshift_ta]
    exact hγ_ge (t - t_a) (by linarith)
  · refine (hγ_lim.comp (tendsto_atTop_add_const_right atTop (-t_a) tendsto_id)).congr fun t ↦ ?_
    change φ (t - t_a) (leftSwitchingPoint m ρ a lamL ε) = φ t u₀
    rw [← hshift_ta, sub_add_cancel]
  · intro δ hδ η hη
    set C : ℝ := ((a - μ) + 1) * (‖rightSlowVec k lamR ε‖ + 1)
    set B : ℝ := min (min δ η / 2) (a - μ)
    have hC_pos : 0 < C := by positivity
    have hB_pos : 0 < B := lt_min (by positivity) (sub_pos.mpr hμa)
    have hexp_lim : Tendsto (fun T : ℝ ↦ Real.exp (lamR * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg hlamR)
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hexp_lim.eventually (Iio_mem_nhds (by positivity :
      (0 : ℝ) < B / C)))
    refine ⟨max 1 T₁, by positivity, fun T hT ↦ ?_⟩
    have hT_pos : 0 < T := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left 1 T₁) hT)
    have hT₁_le : T₁ ≤ T := le_trans (le_max_right 1 T₁) hT
    have hexp_lt : Real.exp (lamR * T) < B / C := hT₁ T hT₁_le
    have hCE_lt : C * Real.exp (lamR * T) < B := by
      simpa only [mul_div_cancel₀ _ hC_pos.ne'] using mul_lt_mul_of_pos_left hexp_lt hC_pos
    obtain ⟨r_in, hr_in, hq_all⟩ := hstay_block hδ hη hT_pos
    refine ⟨r_in, hr_in, fun q hq ↦ ?_⟩
    obtain ⟨hnear, hT_dist, h_exit⟩ := hq_all q hq
    have hT_ball : φ (t_a + τ + T) q ∈ Metric.ball (rightEqPoint k a) (min δ η) := by
      rw [Metric.mem_ball]
      have h1 : (a - μ) * Real.exp (lamR * T) * ‖rightSlowVec k lamR ε‖ ≤
          C * Real.exp (lamR * T) := by
        have hle1 : a - μ ≤ (a - μ) + 1 := by linarith
        have hle2 : ‖rightSlowVec k lamR ε‖ ≤ ‖rightSlowVec k lamR ε‖ + 1 := by linarith
        dsimp [C]
        nlinarith [Real.exp_pos (lamR * T), norm_nonneg (rightSlowVec k lamR ε), sub_pos.mpr hμa]
      have h2 : C * Real.exp (lamR * T) < min δ η / 2 := hCE_lt.trans_le (min_le_left _ _)
      linarith
    have hT_z : |(φ (t_a + τ + T) q) 2 - a| < η := by
      have hz_le : |(φ (t_a + τ + T) q) 2 - a| ≤ dist (φ (t_a + τ + T) q) (rightEqPoint k a) := by
        simpa [rightEqPoint_def, dist_eq_norm] using
          PiLp.norm_apply_le (φ (t_a + τ + T) q - rightEqPoint k a) 2
      exact hz_le.trans_lt ((Metric.mem_ball.mp hT_ball).trans_le (min_le_right _ _))
    refine ⟨hnear, hT_ball, hT_z, fun t_exit htexit hstay ↦ ?_⟩
    obtain ⟨_, hs_abs, hs_init, _⟩ := h_exit t_exit htexit hstay
    set s_exit := rightSlowCoord k a lamR (φ t_exit q)
    set p_exit := rightEqPoint k a + s_exit • rightSlowVec k lamR ε
    have hs_bound : |s_exit| * (‖rightSlowVec k lamR ε‖ + 1) < B := by
      calc |s_exit| * (‖rightSlowVec k lamR ε‖ + 1)
          ≤ (Real.exp (lamR * T) * |rightSlowCoord k a lamR (φ (t_a + τ) q)|) *
              (‖rightSlowVec k lamR ε‖ + 1) :=
            mul_le_mul_of_nonneg_right hs_abs (by positivity)
        _ ≤ (Real.exp (lamR * T) * ((a - μ) + 1)) * (‖rightSlowVec k lamR ε‖ + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_init (Real.exp_pos _).le)
              (by positivity)
        _ = C * Real.exp (lamR * T) := by dsimp [C]; ring
        _ < B := hCE_lt
    have hs_lt_B : |s_exit| < B := by
      have h1 : |s_exit| ≤ |s_exit| * (‖rightSlowVec k lamR ε‖ + 1) :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith [norm_nonneg (rightSlowVec k lamR ε)])
      exact h1.trans_lt hs_bound
    have hs_lt_min : |s_exit| < min η (a - μ) := by
      refine lt_min (hs_lt_B.trans_le ?_) (hs_lt_B.trans_le (min_le_right _ _))
      exact (min_le_left _ _).trans
        ((half_le_self_iff.mpr (lt_min hδ hη).le).trans (min_le_right _ _))
    have hp_mem : p_exit ∈ repellingSlowManifold k μ a lamR ε := by
      rw [repellingSlowManifold_def]
      have hs_gt : -(a - μ) < s_exit := (abs_lt.mp (hs_lt_B.trans_le (min_le_right _ _))).1
      exact ⟨s_exit, by linarith, rfl⟩
    have hp_ball : p_exit ∈ Metric.ball (rightEqPoint k a) (min δ η) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have h1 : |s_exit| * ‖rightSlowVec k lamR ε‖ ≤ |s_exit| * (‖rightSlowVec k lamR ε‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      exact (h1.trans_lt hs_bound).trans_le
        ((min_le_left _ _).trans (half_lt_self_iff.mpr (lt_min hδ hη)).le)
    have hp_z : |p_exit 2 - a| < η := by
      have hz_le : |p_exit 2 - a| ≤ dist p_exit (rightEqPoint k a) := by
        simpa [rightEqPoint_def, dist_eq_norm] using
          PiLp.norm_apply_le (p_exit - rightEqPoint k a) 2
      exact hz_le.trans_lt ((Metric.mem_ball.mp hp_ball).trans_le (min_le_right _ _))
    exact ⟨hs_abs, hs_lt_min, hp_mem, hp_ball, hp_z⟩

/-- **Joint analytic realization of nearby-orbit blocking (`PDTV.tex:604–605, 717, 720`)**: for
every `0 < a < 4 / (π + 4)`, along the real-analytic connection parameter curves from
`exists_bufferPoint_maximal_delay_analytic`, for all sufficiently small `ε > 0` and every initial
condition `u₀ = leftEqPoint (m_fn ε) a + rL • leftSlowVec (m_fn ε) lamL ε` on
`attractingSlowManifold` (`rL ≤ ρ - a`), the full Theorem 3 connection and nearby-orbit blocking
properties hold simultaneously. -/
theorem exists_bufferPoint_nearby_orbit_blocking_analytic {a : ℝ} (ha0 : 0 < a)
    (ha_lt : a < 4 / (Real.pi + 4)) :
    a < 1 ∧
    ∃ m_fn k_fn τ_fn : ℝ → ℝ,
      ContDiffAt ℝ ω m_fn 0 ∧ ContDiffAt ℝ ω k_fn 0 ∧ ContDiffAt ℝ ω τ_fn 0 ∧
      m_fn 0 = a * Real.pi / (2 * (1 - a)) ∧
      k_fn 0 = a * Real.pi / (2 * (1 - a)) ∧
      τ_fn 0 = Real.pi ∧
      (∀ᶠ ε in 𝓝 0, rescaledConnMap a (m_fn ε) (k_fn ε) (τ_fn ε) ε = 0) ∧
      (∀ᶠ ε in 𝓝[>] 0,
        let ρ := bufferThresholdLeft (k_fn ε) ε
        let μ := bufferThresholdRight (m_fn ε) ε
        let lamL := leftSlowEigFn (m_fn ε) ε
        let lamR := rightSlowEigFn (k_fn ε) ε
        ∃ (hρ : ρ < 0) (hμ : 0 < μ),
          μ < a ∧ 0 < m_fn ε ∧ 0 < k_fn ε ∧ m_fn ε < 2 ∧ k_fn ε < 2 ∧ 0 < τ_fn ε ∧
          lamL < 0 ∧ lamR < 0 ∧
          ∀ {rL : ℝ}, rL ≤ ρ - a →
            let φ := bufferFlow (m_fn ε) (k_fn ε) ρ μ a ε hρ hμ
            let u₀ := leftEqPoint (m_fn ε) a + rL • leftSlowVec (m_fn ε) lamL ε
            let t_a := -(1 / lamL) * Real.log (rL / (ρ - a))
            0 ≤ t_a ∧
            (∀ t ∈ Icc 0 t_a, φ t u₀ ∈ attractingSlowManifold (m_fn ε) ρ a lamL ε) ∧
            φ t_a u₀ = leftSwitchingPoint (m_fn ε) ρ a lamL ε ∧
            φ (t_a + τ_fn ε) u₀ = rightSwitchingPoint (k_fn ε) μ a lamR ε ∧
            Tendsto (fun t ↦ φ t u₀) atTop (𝓝 (rightEqPoint (k_fn ε) a)) ∧
            (∀ δ > 0, ∀ η > 0, ∃ T₀ > 0, ∀ T ≥ T₀, ∃ r_in > 0, ∀ q ∈ Metric.ball u₀ r_in,
              (∀ t ∈ Icc (t_a + τ_fn ε) (t_a + τ_fn ε + T),
                ∃ p ∈ repellingSlowManifold (k_fn ε) μ a lamR ε, dist (φ t q) p < min δ η) ∧
              φ (t_a + τ_fn ε + T) q ∈ Metric.ball (rightEqPoint (k_fn ε) a) (min δ η) ∧
              |(φ (t_a + τ_fn ε + T) q) 2 - a| < η ∧
              ∀ t_exit ≥ t_a + τ_fn ε + T, (∀ t ∈ Icc (t_a + τ_fn ε) t_exit, μ ≤ (φ t q) 0) →
                let s_exit := rightSlowCoord (k_fn ε) a lamR (φ t_exit q)
                let p_exit := rightEqPoint (k_fn ε) a + s_exit • rightSlowVec (k_fn ε) lamR ε
                |s_exit| ≤ Real.exp (lamR * T) *
                  |rightSlowCoord (k_fn ε) a lamR (φ (t_a + τ_fn ε) q)| ∧
                |s_exit| < min η (a - μ) ∧
                p_exit ∈ repellingSlowManifold (k_fn ε) μ a lamR ε ∧
                p_exit ∈ Metric.ball (rightEqPoint (k_fn ε) a) (min δ η) ∧
                |p_exit 2 - a| < η)) := by
  have ha1 : a < 1 := ha_lt.trans
    ((div_lt_one (by linarith [Real.pi_pos])).mpr (by linarith [Real.pi_pos]))
  obtain ⟨m_fn, k_fn, τ_fn, hm_cd, hk_cd, hτ_cd, hm0, hk0, hτ0, hev_F, hev⟩ :=
    exists_analytic_connection_strip ha0 ha1
  refine ⟨ha1, m_fn, k_fn, τ_fn, hm_cd, hk_cd, hτ_cd, hm0, hk0, hτ0, hev_F, ?_⟩
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hε_pos
  rcases hε with ⟨hm, hk, hτ, hlamL, hlamR, hρ, hμ, hμa, hcharL, _, hconn, hstrip, hfc⟩
  obtain ⟨hm2, hk2, _, ⟨αR, βR, hαR, hβR, _, hfacR⟩⟩ := hfc ha_lt
  refine ⟨hρ, hμ, hμa, hm, hk, hm2, hk2, hτ, hlamL, hlamR, fun {rL} hrL ↦ ?_⟩
  obtain ⟨hta_nn, hL_seg, hta_eq, htaτ_eq, _, hlim, _, hblock⟩ :=
    bufferPoint_nearby_orbit_blocking hε_pos hm hk hτ hlamL hcharL hlamR hαR hβR hfacR
      hρ hμ hμa hconn hstrip hrL
  exact ⟨hta_nn, hL_seg, hta_eq, htaτ_eq, hlim, hblock⟩

/-- Explicit non-vacuity instantiation of Theorem 3 and nearby-orbit blocking at `a = 1 / 3`,
verifying `0 < 1 / 3 < 4 / (π + 4)` and obtaining the joint analytic curves. -/
theorem bufferPoint_analytic_witness_one_third :
    0 < (1 : ℝ) / 3 ∧ (1 : ℝ) / 3 < 4 / (Real.pi + 4) ∧
    ∃ m_fn k_fn τ_fn : ℝ → ℝ,
      ContDiffAt ℝ ω m_fn 0 ∧ ContDiffAt ℝ ω k_fn 0 ∧ ContDiffAt ℝ ω τ_fn 0 ∧
      m_fn 0 = (1 : ℝ) / 3 * Real.pi / (2 * (1 - (1 : ℝ) / 3)) ∧
      (∀ᶠ ε in 𝓝[>] 0,
        let ρ := bufferThresholdLeft (k_fn ε) ε
        let μ := bufferThresholdRight (m_fn ε) ε
        let lamL := leftSlowEigFn (m_fn ε) ε
        let lamR := rightSlowEigFn (k_fn ε) ε
        ∃ (hρ : ρ < 0) (hμ : 0 < μ),
          μ < 1 / 3 ∧ m_fn ε < 2 ∧ k_fn ε < 2 ∧ lamL < 0 ∧ lamR < 0 ∧
          (bufferFlow (m_fn ε) (k_fn ε) ρ μ (1 / 3) ε hρ hμ (τ_fn ε)
            (leftSwitchingPoint (m_fn ε) ρ (1 / 3) lamL ε) =
            rightSwitchingPoint (k_fn ε) μ (1 / 3) lamR ε) ∧
          Tendsto
            (fun t ↦ bufferFlow (m_fn ε) (k_fn ε) ρ μ (1 / 3) ε hρ hμ t
              (leftSwitchingPoint (m_fn ε) ρ (1 / 3) lamL ε))
            atTop (𝓝 (rightEqPoint (k_fn ε) (1 / 3)))) := by
  have ha0 : (0 : ℝ) < 1 / 3 := by norm_num
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have ha_lt : (1 : ℝ) / 3 < 4 / (Real.pi + 4) := by
    rw [lt_div_iff₀ (by linarith [Real.pi_pos])]; linarith
  obtain ⟨_, m_fn, k_fn, τ_fn, hm_cd, hk_cd, hτ_cd, hm0, _, _, _, hev⟩ :=
    exists_bufferPoint_maximal_delay_analytic ha0 ha_lt
  refine ⟨ha0, ha_lt, m_fn, k_fn, τ_fn, hm_cd, hk_cd, hτ_cd, hm0, ?_⟩
  filter_upwards [hev] with ε ⟨hρ, hμ, hμa, _, _, hm2, hk2, _, hlamL, hlamR, _, _, hγτ, _, _,
    hlim, _⟩
  exact ⟨hρ, hμ, hμa, hm2, hk2, hlamL, hlamR, hγτ, hlim⟩

end Papers.arxiv_2111_12416
