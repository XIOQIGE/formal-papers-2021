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

public import PaperLib.Dynamics.PiecewiseLinear.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Buffer-Point Three-Zone Piecewise-Linear Slow-Fast System

Formalization of Section 3.1 and Appendix A equation `\eqref{eq:uC}`
of Penalva, Desroches, Teruel, and Vich (`arXiv:2111.12416v1`) covering the piecewise-linear
vector field, characteristic polynomial, canonical slow manifolds, and explicit central-zone
solution (see `Papers.arxiv_2111_12416.BufferPointDelay` for Lemma 6 and Theorem 3):

1. **Buffer-point 3D PWL system (`\eqref{eq:odeBuffer}`)**: vector field
   $(x, y, z) \mapsto (f(x) - y, x - z, \varepsilon(a - x))$ on `EuclideanSpace ℝ (Fin 3)` with
   origin-anchored three-zone characteristic $f$, global Lipschitz constant, and global flow.
2. **Spectral Vieta relations & threshold compatibility (`\eqref{eq:l.-eps}`)**: characteristic
   polynomial $-\lambda^3 + s\lambda^2 - \lambda - \varepsilon$, saddle-center central
   characterization ($l = \lambda_C = -\varepsilon$, $\beta_C^2 = 1$), complex-focus spectral
   factorizations for $0 < m, k < 2$ and small $\varepsilon > 0$, disproof of the `PDTV.tex:640`
   lateral node-focus/saddle-focus label swap, and compatibility of
   $\rho = -k\varepsilon - \varepsilon^2$ and $\mu = m\varepsilon - \varepsilon^2$.
3. **Canonical slow manifolds (`\eqref{def:slowman_bfp}`)**: attracting ray
   $\mathcal{S}_\varepsilon^a \subset \{x \le \rho\}$ and repelling ray
   $\mathcal{S}_\varepsilon^r \subset \{x \ge \mu\}$, switching points $\mathbf{p}_\varepsilon^a$
   and $\mathbf{p}_\varepsilon^r$, zone-wise flow invariance, and convergence to $(a, ka, a)$.
4. **Explicit central-zone solution (`\eqref{eq:uC}`)**: matrix-exponential formula
   $P e^{Jt} P^{-1}(\mathbf{p} + A^{-1}\mathbf{a}_0) - A^{-1}\mathbf{a}_0$ with
   $\mathbf{a}_0 = (n, 0, \varepsilon a)^T$, exact ODE check across all
   $\varepsilon \in \mathbb{R}$, and disproof of the Appendix A line 999 misprint
   $\mathbf{a}_0 = (n, 0, \varepsilon)^T$.

## Main declarations

* `Papers.arxiv_2111_12416.bufferMap`, `Papers.arxiv_2111_12416.bufferField`,
  `Papers.arxiv_2111_12416.lipschitzWith_bufferField`, `Papers.arxiv_2111_12416.bufferFlow`.
* `Papers.arxiv_2111_12416.bufferCharPoly`, `Papers.arxiv_2111_12416.bufferCharPoly_vieta`,
  `Papers.arxiv_2111_12416.saddleCenter_central_params`,
  `Papers.arxiv_2111_12416.lateral_eigen_signs_of_pos`,
  `Papers.arxiv_2111_12416.exists_left_complex_focus_spectral`,
  `Papers.arxiv_2111_12416.exists_right_complex_focus_spectral`,
  `Papers.arxiv_2111_12416.buffer_lateral_eigen_contradicts_lemma6`,
  `Papers.arxiv_2111_12416.bufferThreshold_compatibility`.
* `Papers.arxiv_2111_12416.attractingSlowManifold`,
  `Papers.arxiv_2111_12416.repellingSlowManifold`,
  `Papers.arxiv_2111_12416.leftSwitchingPoint`, `Papers.arxiv_2111_12416.rightSwitchingPoint`,
  `Papers.arxiv_2111_12416.bufferFlow_eq_affineEigenCurve_left`,
  `Papers.arxiv_2111_12416.bufferFlow_eq_affineEigenCurve_right`.
* `Papers.arxiv_2111_12416.centralSol`, `Papers.arxiv_2111_12416.centralSol_eq_inv_formula`,
  `Papers.arxiv_2111_12416.hasDerivAt_centralSol`,
  `Papers.arxiv_2111_12416.not_hasDerivAt_centralSolMisprint`.

## Source correspondence & errata

Corresponds to `PDTV.tex` (`arXiv:2111.12416v1`):
`\label{sec:buff.point}`, `\eqref{eq:odeBuffer}`, `\eqref{eq:centralsys.bfpoint}`,
`\eqref{eq:l.-eps}`, `\eqref{def:slowman_bfp}`, and `\eqref{eq:uC}` (Appendix A).

* In Lemma 6 (`\label{lema:m.k.bfpoint}`, `PDTV.tex:640`), the statement swaps the lateral
  eigenvalue types, assuming saddle-focus ($\lambda_L\alpha_L < 0$) in the left half-space and
  node-focus ($\lambda_R\alpha_R > 0$) in the right half-space, whereas `PDTV.tex:675` notes
  $\alpha_L < 0, \lambda_L < 0$ (left node-focus, $\lambda_L\alpha_L > 0$) and $\alpha_R > 0,
  \lambda_R < 0$ (right saddle-focus, $\lambda_R\alpha_R < 0$). Theorem
  `buffer_lateral_eigen_contradicts_lemma6` disproves the swapped `PDTV.tex:640` label condition
  for all $m > 0$, $k > 0$, and $0 < \varepsilon < m$ admitting complex-conjugate lateral
  factorizations, and `exists_left_complex_focus_spectral` /
  `exists_right_complex_focus_spectral` construct those factorizations for $0 < m, k < 2$ and
  small $\varepsilon > 0$.
* In Appendix A (`PDTV.tex`, line 999), `\eqref{eq:uC}` prints
  $\mathbf{a}_0 = (n, 0, \varepsilon)^T$ instead of $(n, 0, \varepsilon a)^T$ from
  `\eqref{eq:centralsys.bfpoint}` (line 625); `not_hasDerivAt_centralSolMisprint` shows
  $\mathbf{a}_0 = (n, 0, \varepsilon)^T$ fails the ODE for $\varepsilon \ne 0$, $a \ne 1$.
-/

public section

open Filter Function Set
open scoped NNReal ENNReal Topology ContDiff

namespace Papers.arxiv_2111_12416

private theorem euclideanThree_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i; exacts [h0, h1, h2]

private theorem norm_sq_euclideanThree (w : EuclideanSpace ℝ (Fin 3)) :
    ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs, add_assoc]

private theorem toLp_three_eq_smul_add (x y z : ℝ) :
    (WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3)) =
      x • PiLp.single 2 (0 : Fin 3) (1 : ℝ) + y • PiLp.single 2 (1 : Fin 3) (1 : ℝ) +
        z • PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
  apply euclideanThree_ext <;> simp

private theorem hasDerivAt_toLp_three {f g h : ℝ → ℝ} {f' g' h' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f s, g s, h s] : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![f', g', h']) t := by
  simp_rw [toLp_three_eq_smul_add]
  exact ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)

/-! ### 1. Buffer-point 3D piecewise-linear system (`\eqref{eq:odeBuffer}`) -/

/-- Origin-anchored three-zone piecewise-linear scalar characteristic `f(x)` in `\eqref{eq:f.3pw}`
with left slope `-m` on `(-∞, ρ]`, central affine interpolation on `[ρ, μ]`, and right slope `k`
on `[μ, ∞)`. -/
@[expose] noncomputable def bufferMap (m k ρ μ x : ℝ) : ℝ :=
  Dynamics.threeZoneLinear (-m) k (-m * ρ) (k * μ) ρ μ x

/-- Definitional expansion of `bufferMap`. -/
theorem bufferMap_def (m k ρ μ x : ℝ) :
    bufferMap m k ρ μ x = Dynamics.threeZoneLinear (-m) k (-m * ρ) (k * μ) ρ μ x := rfl

/-- Evaluation of `bufferMap` on the closed left zone `x ≤ ρ` when `ρ < μ`. -/
theorem bufferMap_of_le_left {m k ρ μ x : ℝ} (hρμ : ρ < μ) (hx : x ≤ ρ) :
    bufferMap m k ρ μ x = -m * x := by
  rw [bufferMap_def, Dynamics.threeZoneLinear_of_le_left hρμ hx]; ring

/-- Evaluation of `bufferMap` on the closed central zone `x ∈ Set.Icc ρ μ` when `ρ < μ`. -/
theorem bufferMap_of_mem_Icc {m k ρ μ x : ℝ} (hρμ : ρ < μ) (hx : x ∈ Icc ρ μ) :
    bufferMap m k ρ μ x = (m * ρ + k * μ) / (μ - ρ) * x + (-ρ * μ * (k + m) / (μ - ρ)) := by
  rw [bufferMap_def, Dynamics.threeZoneLinear_of_mem_Icc hρμ hx, Dynamics.threeZoneSlope_origin,
    Dynamics.threeZoneIntercept_origin]

/-- Evaluation of `bufferMap` on the closed right zone `μ ≤ x` when `ρ < μ`. -/
theorem bufferMap_of_ge_right {m k ρ μ x : ℝ} (hρμ : ρ < μ) (hx : μ ≤ x) :
    bufferMap m k ρ μ x = k * x := by
  rw [bufferMap_def, Dynamics.threeZoneLinear_of_ge_right hρμ hx]; ring

/-- Continuity of `bufferMap` on `ℝ` when `ρ < μ`. -/
theorem continuous_bufferMap {m k ρ μ : ℝ} (hρμ : ρ < μ) : Continuous (bufferMap m k ρ μ) :=
  Dynamics.continuous_threeZoneLinear hρμ

/-- Global Lipschitz bound `max |m| |k|` for `bufferMap` when `ρ < 0 < μ`. -/
theorem lipschitzWith_bufferMap {m k ρ μ : ℝ} (hρ : ρ < 0) (hμ : 0 < μ) :
    LipschitzWith (Real.toNNReal (max |m| |k|)) (bufferMap m k ρ μ) := by
  rw [show bufferMap m k ρ μ = Dynamics.threeZoneLinear (-m) k (-m * ρ) (k * μ) ρ μ from
    funext (bufferMap_def m k ρ μ)]
  simpa only [abs_neg] using
    Dynamics.lipschitzWith_threeZoneLinear_origin (sL := -m) (sR := k) hρ hμ

/-- Three-dimensional buffer-point piecewise-linear vector field `\eqref{eq:odeBuffer}`:
`(x, y, z) ↦ (f(x) - y, x - z, ε * (a - x))` on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def bufferField (m k ρ μ a ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![bufferMap m k ρ μ (u 0) - u 1, u 0 - u 2, ε * (a - u 0)]

/-- Definitional expansion of `bufferField`. -/
theorem bufferField_def (m k ρ μ a ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    bufferField m k ρ μ a ε u =
      WithLp.toLp 2 ![bufferMap m k ρ μ (u 0) - u 1, u 0 - u 2, ε * (a - u 0)] := rfl

/-- First coordinate of `bufferField`. -/
@[simp] theorem bufferField_ofLp_zero (m k ρ μ a ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (bufferField m k ρ μ a ε u) 0 = bufferMap m k ρ μ (u 0) - u 1 := rfl

/-- Second coordinate of `bufferField`. -/
@[simp] theorem bufferField_ofLp_one (m k ρ μ a ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (bufferField m k ρ μ a ε u) 1 = u 0 - u 2 := rfl

/-- Third coordinate of `bufferField`. -/
@[simp] theorem bufferField_ofLp_two (m k ρ μ a ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (bufferField m k ρ μ a ε u) 2 = ε * (a - u 0) := rfl

/-- Global Lipschitz bound `max |m| |k| + |ε| + 3` for `bufferField` when `ρ < 0 < μ`. -/
theorem lipschitzWith_bufferField (m k ρ μ a ε : ℝ) (hρ : ρ < 0) (hμ : 0 < μ) :
    LipschitzWith (Real.toNNReal (max |m| |k| + |ε| + 3)) (bufferField m k ρ μ a ε) := by
  set M := max |m| |k|
  have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg m)
  have hL : 0 ≤ M + |ε| + 3 := by positivity
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.coe_toNNReal _ hL, dist_eq_norm, dist_eq_norm]
  have hdx : |u 0 - v 0| ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) 0
  have hdy : |u 1 - v 1| ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) 1
  have hdz : |u 2 - v 2| ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) 2
  have hf : |bufferMap m k ρ μ (u 0) - bufferMap m k ρ μ (v 0)| ≤ M * ‖u - v‖ := by
    have h1 := (lipschitzWith_bufferMap (m := m) (k := k) hρ hμ).dist_le_mul (u 0) (v 0)
    rw [Real.coe_toNNReal _ hM, Real.dist_eq, Real.dist_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hdx hM)
  set dF := bufferField m k ρ μ a ε u - bufferField m k ρ μ a ε v
  have hc0 : |dF 0| ≤ (M + 1) * ‖u - v‖ := by
    rw [show dF 0 = (bufferMap m k ρ μ (u 0) - bufferMap m k ρ μ (v 0)) - (u 1 - v 1) by
      simp [dF, sub_sub_sub_comm]]
    linarith [abs_sub (bufferMap m k ρ μ (u 0) - bufferMap m k ρ μ (v 0)) (u 1 - v 1)]
  have hc1 : |dF 1| ≤ 2 * ‖u - v‖ := by
    rw [show dF 1 = (u 0 - v 0) - (u 2 - v 2) by simp [dF, sub_sub_sub_comm]]
    linarith [abs_sub (u 0 - v 0) (u 2 - v 2)]
  have hc2 : |dF 2| ≤ |ε| * ‖u - v‖ := by
    rw [show dF 2 = -ε * (u 0 - v 0) by simp [dF]; ring, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hdx (abs_nonneg ε)
  have hsq : ‖dF‖ ^ 2 ≤ ((M + |ε| + 3) * ‖u - v‖) ^ 2 := by
    rw [norm_sq_euclideanThree]
    have h0_sq : dF 0 ^ 2 ≤ ((M + 1) * ‖u - v‖) ^ 2 :=
      sq_abs (dF 0) ▸ pow_le_pow_left₀ (abs_nonneg _) hc0 2
    have h1_sq : dF 1 ^ 2 ≤ (2 * ‖u - v‖) ^ 2 :=
      sq_abs (dF 1) ▸ pow_le_pow_left₀ (abs_nonneg _) hc1 2
    have h2_sq : dF 2 ^ 2 ≤ (|ε| * ‖u - v‖) ^ 2 :=
      sq_abs (dF 2) ▸ pow_le_pow_left₀ (abs_nonneg _) hc2 2
    have hrem : 0 ≤ (4 * M + 2 * M * |ε| + 6 * |ε| + 4) * ‖u - v‖ ^ 2 := by positivity
    linarith [show ((M + |ε| + 3) * ‖u - v‖) ^ 2 -
      (((M + 1) * ‖u - v‖) ^ 2 + (2 * ‖u - v‖) ^ 2 + (|ε| * ‖u - v‖) ^ 2) =
      (4 * M + 2 * M * |ε| + 6 * |ε| + 4) * ‖u - v‖ ^ 2 by ring]
  simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hL (norm_nonneg _))] using
    sq_le_sq.1 hsq

/-- Global continuous-time flow generated by `bufferField` when `ρ < 0 < μ`. -/
@[expose] noncomputable def bufferFlow (m k ρ μ a ε : ℝ) (hρ : ρ < 0) (hμ : 0 < μ) :
    Flow ℝ (EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.flowOfLipschitz (bufferField m k ρ μ a ε) (lipschitzWith_bufferField m k ρ μ a ε hρ hμ)

/-- Definitional expansion of `bufferFlow`. -/
theorem bufferFlow_def (m k ρ μ a ε : ℝ) (hρ : ρ < 0) (hμ : 0 < μ) :
    bufferFlow m k ρ μ a ε hρ hμ =
      TauCeti.flowOfLipschitz (bufferField m k ρ μ a ε)
        (lipschitzWith_bufferField m k ρ μ a ε hρ hμ) := rfl

/-- Every orbit of `bufferFlow` solves the buffer-point ODE `\eqref{eq:odeBuffer}`. -/
theorem hasDerivAt_bufferFlow (m k ρ μ a ε : ℝ) (hρ : ρ < 0) (hμ : 0 < μ)
    (u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ bufferFlow m k ρ μ a ε hρ hμ s u)
      (bufferField m k ρ μ a ε (bufferFlow m k ρ μ a ε hρ hμ t u)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_bufferField m k ρ μ a ε hρ hμ) u t

/-- Global uniqueness of integral curves for `bufferFlow`. -/
theorem eq_bufferFlow {m k ρ μ a ε : ℝ} (hρ : ρ < 0) (hμ : 0 < μ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t, HasDerivAt γ (bufferField m k ρ μ a ε (γ t)) t) (t : ℝ) :
    γ t = bufferFlow m k ρ μ a ε hρ hμ t (γ 0) :=
  TauCeti.eq_flowOfLipschitz (lipschitzWith_bufferField m k ρ μ a ε hρ hμ) hγ t

/-- For `ε ≠ 0`, the unique equilibrium of `bufferField` is `(a, bufferMap m k ρ μ a, a)`. -/
theorem bufferField_eq_zero_iff {m k ρ μ a ε : ℝ} (hε : ε ≠ 0)
    {u : EuclideanSpace ℝ (Fin 3)} :
    bufferField m k ρ μ a ε u = 0 ↔ u = WithLp.toLp 2 ![a, bufferMap m k ρ μ a, a] := by
  constructor
  · intro hu
    have h0 : (bufferField m k ρ μ a ε u) 0 = 0 := by rw [hu]; rfl
    have h1 : (bufferField m k ρ μ a ε u) 1 = 0 := by rw [hu]; rfl
    have h2 : (bufferField m k ρ μ a ε u) 2 = 0 := by rw [hu]; rfl
    simp only [bufferField_ofLp_zero, bufferField_ofLp_one, bufferField_ofLp_two, sub_eq_zero,
      mul_eq_zero, hε, false_or] at h0 h1 h2
    have hux : u 0 = a := by linarith
    exact euclideanThree_ext hux (by rw [← h0, hux]; rfl) (by rw [← h1, hux]; rfl)
  · rintro rfl; apply euclideanThree_ext <;> simp

/-! ### 2. Characteristic polynomial, Vieta relations & threshold compatibility -/

/-- Characteristic polynomial `p(s, ε, λ) = -λ^3 + s * λ^2 - λ - ε` of a linear region with slope
`s` and slow rate `ε` (`PDTV.tex`, line 650). -/
@[expose] def bufferCharPoly (s ε lam : ℝ) : ℝ := -lam ^ 3 + s * lam ^ 2 - lam - ε

/-- Definitional expansion of `bufferCharPoly`. -/
theorem bufferCharPoly_def (s ε lam : ℝ) :
    bufferCharPoly s ε lam = -lam ^ 3 + s * lam ^ 2 - lam - ε := rfl

/-- Vieta coefficient relations obtained from the factorization
`bufferCharPoly s ε lam = -(lam - lam₀) * ((lam - α)^2 + β^2)` (`PDTV.tex`, lines 660–673). -/
theorem bufferCharPoly_vieta {s ε lam₀ α β : ℝ}
    (hfac : ∀ lam : ℝ, bufferCharPoly s ε lam = -(lam - lam₀) * ((lam - α) ^ 2 + β ^ 2)) :
    s = 2 * α + lam₀ ∧ 1 = 2 * α * lam₀ + (α ^ 2 + β ^ 2) ∧ -ε = lam₀ * (α ^ 2 + β ^ 2) := by
  have h0 := hfac 0; have h1 := hfac 1; have hm1 := hfac (-1); have h2 := hfac 2
  simp only [bufferCharPoly_def] at h0 h1 hm1 h2
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Converse factorization identity from the Vieta relations. -/
theorem bufferCharPoly_eq_factor_of_vieta {s ε lam₀ α β : ℝ}
    (hs : s = 2 * α + lam₀) (h1 : 1 = 2 * α * lam₀ + (α ^ 2 + β ^ 2))
    (hε : -ε = lam₀ * (α ^ 2 + β ^ 2)) (lam : ℝ) :
    bufferCharPoly s ε lam = -(lam - lam₀) * ((lam - α) ^ 2 + β ^ 2) := by
  rw [bufferCharPoly_def]; have hε' : ε = -lam₀ * (α ^ 2 + β ^ 2) := by linarith
  rw [hs, hε']; linear_combination (-lam) * h1

/-- Every real root `lam₀` of `bufferCharPoly s ε` satisfies `bufferCharPoly s ε lam₀ = 0`. -/
theorem bufferCharPoly_root_of_vieta {s ε lam₀ α β : ℝ}
    (hfac : ∀ lam : ℝ, bufferCharPoly s ε lam = -(lam - lam₀) * ((lam - α) ^ 2 + β ^ 2)) :
    bufferCharPoly s ε lam₀ = 0 := by rw [hfac lam₀]; ring

/-- For `0 < ε`, any real root `lam₀` satisfying `-ε = lam₀ * (α^2 + β^2)` is strictly negative. -/
theorem bufferCharPoly_real_root_neg_of_pos {ε lam₀ α β : ℝ} (hε : 0 < ε)
    (hvieta : -ε = lam₀ * (α ^ 2 + β ^ 2)) : lam₀ < 0 := by
  by_contra! hnn
  have hpos : 0 ≤ lam₀ * (α ^ 2 + β ^ 2) := mul_nonneg hnn (by positivity); linarith

/-- Saddle-center characterization in the central region (`PDTV.tex`, line 651): when `α_C = 0`
and `bufferCharPoly l ε` factors as `-(λ - λ_C)((λ - α_C)^2 + β_C^2)`, we obtain
`l = λ_C = -ε` and `β_C^2 = 1` (hence `β_C = 1` when `0 < β_C`). -/
theorem saddleCenter_central_params {l ε lamC αC βC : ℝ} (hα : αC = 0)
    (hfac : ∀ lam : ℝ, bufferCharPoly l ε lam = -(lam - lamC) * ((lam - αC) ^ 2 + βC ^ 2)) :
    l = lamC ∧ lamC = -ε ∧ βC ^ 2 = 1 := by
  obtain ⟨hl, h1, hε⟩ := bufferCharPoly_vieta hfac; subst hα
  simp only [zero_mul, two_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at hl h1 hε
  refine ⟨hl, ?_, h1.symm⟩; rw [← h1] at hε; linarith

/-- Lateral eigenvalue sign relations (`PDTV.tex`, line 675): when `0 < m`, `0 < k`, `lamL < 0`,
`lamR < 0`, `-m < lamL`, `-m = 2 * αL + lamL`, and `k = 2 * αR + lamR`, we have `αL < 0`
(node-focus `0 < lamL * αL`) and `0 < αR` (saddle-focus `lamR * αR < 0`). -/
theorem lateral_eigen_signs_of_pos {m k lamL αL lamR αR : ℝ}
    (hk : 0 < k) (hlamL : lamL < 0) (hlamR : lamR < 0) (hm_gt : -m < lamL)
    (hL : -m = 2 * αL + lamL) (hR : k = 2 * αR + lamR) :
    αL < 0 ∧ 0 < lamL * αL ∧ 0 < αR ∧ lamR * αR < 0 := by
  have hαL : αL < 0 := by linarith
  have hαR : 0 < αR := by linarith
  exact ⟨hαL, mul_pos_of_neg_of_neg hlamL hαL, hαR, mul_neg_of_neg_of_pos hlamR hαR⟩

/-- **Left-zone complex-focus spectral existence (`PDTV.tex`, lines 660–675)**: for every
`0 < m < 2` and sufficiently small `ε > 0`, `bufferCharPoly (-m) ε` factors into one real
eigenvalue `lamL ∈ (-m, 0)` and a complex-conjugate pair `αL ± i * βL` with `αL < 0`, `0 < βL`,
and node-focus product `0 < lamL * αL`. -/
theorem exists_left_complex_focus_spectral {m : ℝ} (hm0 : 0 < m) (hm2 : m < 2) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ lamL αL βL : ℝ,
      lamL < 0 ∧ αL < 0 ∧ 0 < βL ∧ -m < lamL ∧ 0 < lamL * αL ∧
      ∀ lam : ℝ, bufferCharPoly (-m) ε lam = -(lam - lamL) * ((lam - αL) ^ 2 + βL ^ 2) := by
  have hm4 : 0 < 4 - m ^ 2 := by nlinarith
  set δ : ℝ := min (m / 2) ((4 - m ^ 2) / (4 * (m + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_m : δ ≤ m / 2 := min_le_left _ _
  have hδ_le_q : δ ≤ (4 - m ^ 2) / (4 * (m + 1)) := min_le_right _ _
  have hε_bound_pos : 0 < δ * (4 - m ^ 2) / 4 := by positivity
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hε_bound_pos)] with ε hε0 hε_lt
  change 0 < ε at hε0
  change ε < δ * (4 - m ^ 2) / 4 at hε_lt
  let f : ℝ → ℝ := bufferCharPoly (-m) ε
  have hf_cont : Continuous f := by
    rw [show f = fun lam ↦ -lam ^ 3 + (-m) * lam ^ 2 - lam - ε from
      funext (bufferCharPoly_def (-m) ε)]
    fun_prop
  have hf0 : f 0 < 0 := by dsimp [f]; rw [bufferCharPoly_def]; linarith
  have hf_neg : 0 < f (-δ) := by
    dsimp [f]; rw [bufferCharPoly_def]
    have hsq : δ ^ 2 - m * δ + 1 = (δ - m / 2) ^ 2 + (4 - m ^ 2) / 4 := by ring
    have hge : (4 - m ^ 2) / 4 ≤ δ ^ 2 - m * δ + 1 := by
      rw [hsq]; linarith [sq_nonneg (δ - m / 2)]
    have hmul : δ * ((4 - m ^ 2) / 4) ≤ δ * (δ ^ 2 - m * δ + 1) :=
      mul_le_mul_of_nonneg_left hge hδ_pos.le
    have hval : -(-δ) ^ 3 + -m * (-δ) ^ 2 - -δ - ε = δ * (δ ^ 2 - m * δ + 1) - ε := by ring
    linarith
  obtain ⟨lamL, hlamL_mem, hlamL_root⟩ :=
    intermediate_value_Icc' (a := -δ) (b := 0) (by linarith) hf_cont.continuousOn
      ⟨hf0.le, hf_neg.le⟩
  have hlamL_ne_zero : lamL ≠ 0 := by rintro rfl; linarith [hf0, hlamL_root]
  have hlamL_ne_neg_δ : lamL ≠ -δ := by rintro rfl; linarith [hf_neg, hlamL_root]
  have hlamL_gt : -δ < lamL := lt_of_le_of_ne hlamL_mem.1 hlamL_ne_neg_δ.symm
  have hlamL_lt : lamL < 0 := lt_of_le_of_ne hlamL_mem.2 hlamL_ne_zero
  have hm_lt_lamL : -m < lamL := by linarith
  let αL : ℝ := (-m - lamL) / 2
  have hαL_neg : αL < 0 := by dsimp [αL]; linarith
  let βsq : ℝ := (4 - m ^ 2) / 4 + (m / 2) * lamL + (3 / 4) * lamL ^ 2
  have hβsq_pos : 0 < βsq := by
    have hm1 : m + 1 ≠ 0 := by positivity
    have hm_div_lt : m / (m + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h1 : (m / 2) * δ ≤ (m / (m + 1)) * ((4 - m ^ 2) / 8) := by
      calc
        (m / 2) * δ ≤ (m / 2) * ((4 - m ^ 2) / (4 * (m + 1))) :=
          mul_le_mul_of_nonneg_left hδ_le_q (by positivity)
        _ = (m / (m + 1)) * ((4 - m ^ 2) / 8) := by field_simp [hm1]; ring
    have h2 : (m / (m + 1)) * ((4 - m ^ 2) / 8) < (4 - m ^ 2) / 8 := by
      simpa only [one_mul] using
        mul_lt_mul_of_pos_right hm_div_lt (by positivity : 0 < (4 - m ^ 2) / 8)
    have h3 : -(m / 2) * δ < (m / 2) * lamL := by
      have := mul_lt_mul_of_pos_left hlamL_gt (by positivity : 0 < m / 2)
      linarith
    have h4 : 0 ≤ (3 / 4) * lamL ^ 2 := by positivity
    dsimp [βsq]; linarith
  let βL : ℝ := Real.sqrt βsq
  have hβL_pos : 0 < βL := Real.sqrt_pos.mpr hβsq_pos
  have hβL_sq : βL ^ 2 = βsq := Real.sq_sqrt hβsq_pos.le
  have hroot : bufferCharPoly (-m) ε lamL = 0 := hlamL_root
  rw [bufferCharPoly_def] at hroot
  refine ⟨lamL, αL, βL, hlamL_lt, hαL_neg, hβL_pos, hm_lt_lamL,
    mul_pos_of_neg_of_neg hlamL_lt hαL_neg, ?_⟩
  refine bufferCharPoly_eq_factor_of_vieta ?_ ?_ ?_
  · dsimp [αL]; ring
  · rw [hβL_sq]; dsimp [αL, βsq]; ring
  · rw [hβL_sq]; dsimp [αL, βsq]; linear_combination hroot

/-- **Right-zone complex-focus spectral existence (`PDTV.tex`, lines 667–675)**: for every
`0 < k < 2` and sufficiently small `ε > 0`, `bufferCharPoly k ε` factors into one real
eigenvalue `lamR < 0` and a complex-conjugate pair `αR ± i * βR` with `0 < αR`, `0 < βR`, and
saddle-focus product `lamR * αR < 0`. -/
theorem exists_right_complex_focus_spectral {k : ℝ} (hk0 : 0 < k) (hk2 : k < 2) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ lamR αR βR : ℝ,
      lamR < 0 ∧ 0 < αR ∧ 0 < βR ∧ lamR * αR < 0 ∧
      ∀ lam : ℝ, bufferCharPoly k ε lam = -(lam - lamR) * ((lam - αR) ^ 2 + βR ^ 2) := by
  have hk4 : 0 < 4 - k ^ 2 := by nlinarith
  set δ : ℝ := min (k / 2) ((4 - k ^ 2) / (4 * (k + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hε_bound_pos : 0 < δ * (4 - k ^ 2) / 4 := by positivity
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hε_bound_pos)] with ε hε0 hε_lt
  change 0 < ε at hε0
  change ε < δ * (4 - k ^ 2) / 4 at hε_lt
  let f : ℝ → ℝ := bufferCharPoly k ε
  have hf_cont : Continuous f := by
    rw [show f = fun lam ↦ -lam ^ 3 + k * lam ^ 2 - lam - ε from
      funext (bufferCharPoly_def k ε)]
    fun_prop
  have hf0 : f 0 < 0 := by dsimp [f]; rw [bufferCharPoly_def]; linarith
  have hf_neg : 0 < f (-δ) := by
    dsimp [f]; rw [bufferCharPoly_def]
    have hsq : δ ^ 2 + k * δ + 1 = (δ + k / 2) ^ 2 + (4 - k ^ 2) / 4 := by ring
    have hge : (4 - k ^ 2) / 4 ≤ δ ^ 2 + k * δ + 1 := by
      rw [hsq]; linarith [sq_nonneg (δ + k / 2)]
    have hmul : δ * ((4 - k ^ 2) / 4) ≤ δ * (δ ^ 2 + k * δ + 1) :=
      mul_le_mul_of_nonneg_left hge hδ_pos.le
    have hval : -(-δ) ^ 3 + k * (-δ) ^ 2 - -δ - ε = δ * (δ ^ 2 + k * δ + 1) - ε := by ring
    linarith
  obtain ⟨lamR, hlamR_mem, hlamR_root⟩ :=
    intermediate_value_Icc' (a := -δ) (b := 0) (by linarith) hf_cont.continuousOn
      ⟨hf0.le, hf_neg.le⟩
  have hlamR_ne_zero : lamR ≠ 0 := by rintro rfl; linarith [hf0, hlamR_root]
  have hlamR_lt : lamR < 0 := lt_of_le_of_ne hlamR_mem.2 hlamR_ne_zero
  let αR : ℝ := (k - lamR) / 2
  have hαR_pos : 0 < αR := by dsimp [αR]; linarith
  let βsq : ℝ := (4 - k ^ 2) / 4 - (k / 2) * lamR + (3 / 4) * lamR ^ 2
  have hβsq_pos : 0 < βsq := by
    have h1 : 0 < -(k / 2) * lamR := by nlinarith
    have h2 : 0 ≤ (3 / 4) * lamR ^ 2 := by positivity
    dsimp [βsq]; linarith
  let βR : ℝ := Real.sqrt βsq
  have hβR_pos : 0 < βR := Real.sqrt_pos.mpr hβsq_pos
  have hβR_sq : βR ^ 2 = βsq := Real.sq_sqrt hβsq_pos.le
  have hroot : bufferCharPoly k ε lamR = 0 := hlamR_root
  rw [bufferCharPoly_def] at hroot
  refine ⟨lamR, αR, βR, hlamR_lt, hαR_pos, hβR_pos,
    mul_neg_of_neg_of_pos hlamR_lt hαR_pos, ?_⟩
  refine bufferCharPoly_eq_factor_of_vieta ?_ ?_ ?_
  · dsimp [αR]; ring
  · rw [hβR_sq]; dsimp [αR, βsq]; ring
  · rw [hβR_sq]; dsimp [αR, βsq]; linear_combination hroot

/-- **Disproof of the swapped lateral-type label in Lemma 6 (`PDTV.tex:640`)**: for any
`0 < m`, `0 < k`, `0 < ε < m` and complex-conjugate spectral factorizations of
`bufferCharPoly (-m) ε` and `bufferCharPoly k ε`, one necessarily has `-m < lamL`, `lamL < 0`,
`lamR < 0`, `0 < lamL * αL` (left node-focus), and `lamR * αR < 0` (right saddle-focus),
contradicting the statement at `PDTV.tex:640` asserting `lamL * αL < 0 ∧ 0 < lamR * αR`. -/
theorem buffer_lateral_eigen_contradicts_lemma6 {m k ε lamL αL βL lamR αR βR : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hε0 : 0 < ε) (hεm : ε < m)
    (hfacL : ∀ lam : ℝ, bufferCharPoly (-m) ε lam = -(lam - lamL) * ((lam - αL) ^ 2 + βL ^ 2))
    (hfacR : ∀ lam : ℝ, bufferCharPoly k ε lam = -(lam - lamR) * ((lam - αR) ^ 2 + βR ^ 2)) :
    -m < lamL ∧ lamL < 0 ∧ lamR < 0 ∧ 0 < lamL * αL ∧ lamR * αR < 0 ∧
      ¬ (lamL * αL < 0 ∧ 0 < lamR * αR) := by
  obtain ⟨hL_s, _, hL_ε⟩ := bufferCharPoly_vieta hfacL
  obtain ⟨hR_s, _, hR_ε⟩ := bufferCharPoly_vieta hfacR
  have hlamL_neg : lamL < 0 := bufferCharPoly_real_root_neg_of_pos hε0 hL_ε
  have hlamR_neg : lamR < 0 := bufferCharPoly_real_root_neg_of_pos hε0 hR_ε
  have hm_lt_lamL : -m < lamL := by
    by_contra! hle
    have hroot : bufferCharPoly (-m) ε lamL = 0 := bufferCharPoly_root_of_vieta hfacL
    have hlamL_neg_of_le : lamL < 0 := lt_of_le_of_lt hle (neg_lt_zero.mpr hm)
    have hnonneg : 0 ≤ lamL ^ 2 * (-m - lamL) :=
      mul_nonneg (sq_pos_of_neg hlamL_neg_of_le).le (sub_nonneg.mpr hle)
    have hpos : 0 < lamL ^ 2 * (-m - lamL) + (-lamL - ε) := by linarith
    have hpoly : bufferCharPoly (-m) ε lamL = lamL ^ 2 * (-m - lamL) + (-lamL - ε) := by
      rw [bufferCharPoly_def]; ring
    linarith
  obtain ⟨_, hLA, _, hRA⟩ :=
    lateral_eigen_signs_of_pos hk hlamL_neg hlamR_neg hm_lt_lamL hL_s hR_s
  exact ⟨hm_lt_lamL, hlamL_neg, hlamR_neg, hLA, hRA, fun ⟨hbad, _⟩ ↦ absurd hbad (not_lt_of_gt hLA)⟩

/-- Left switching threshold `ρ(k, ε) = -k * ε - ε^2` in Lemma 6. -/
@[expose] def bufferThresholdLeft (k ε : ℝ) : ℝ := -k * ε - ε ^ 2

/-- Right switching threshold `μ(m, ε) = m * ε - ε^2` in Lemma 6. -/
@[expose] def bufferThresholdRight (m ε : ℝ) : ℝ := m * ε - ε ^ 2

/-- Central affine intercept `n(m, k, ε) = ε * (k + ε) * (m - ε)` induced by
`ρ = -k * ε - ε^2` and `μ = m * ε - ε^2`. -/
@[expose] def bufferCentralIntercept (m k ε : ℝ) : ℝ := ε * (k + ε) * (m - ε)

/-- Threshold compatibility (`\eqref{eq:l.-eps}`): for `0 < m + k` and `0 < ε`, setting
`ρ = -k * ε - ε^2` and `μ = m * ε - ε^2` satisfies `ρ < μ`, continuity slope
`l = (m * ρ + k * μ) / (μ - ρ) = -ε`, and intercept
`n = -ρ * μ * (k + m) / (μ - ρ) = ε * (k + ε) * (m - ε)`. -/
theorem bufferThreshold_compatibility {m k ε : ℝ} (hmk : 0 < m + k) (hε : 0 < ε) :
    let ρ := bufferThresholdLeft k ε
    let μ := bufferThresholdRight m ε
    ρ < μ ∧ (m * ρ + k * μ) / (μ - ρ) = -ε ∧
      -ρ * μ * (k + m) / (μ - ρ) = bufferCentralIntercept m k ε := by
  intro ρ μ
  have hdiff : μ - ρ = (m + k) * ε := by
    dsimp [ρ, μ, bufferThresholdLeft, bufferThresholdRight]; ring
  have hne : (m + k) * ε ≠ 0 := mul_ne_zero hmk.ne' hε.ne'
  refine ⟨sub_pos.mp (hdiff ▸ mul_pos hmk hε), ?_, ?_⟩
  · rw [hdiff, show m * ρ + k * μ = -ε * ((m + k) * ε) by
      dsimp [ρ, μ, bufferThresholdLeft, bufferThresholdRight]; ring, mul_div_cancel_right₀ _ hne]
  · rw [hdiff, show -ρ * μ * (k + m) = bufferCentralIntercept m k ε * ((m + k) * ε) by
      dsimp [ρ, μ, bufferThresholdLeft, bufferThresholdRight, bufferCentralIntercept]; ring,
      mul_div_cancel_right₀ _ hne]

/-! ### 3. Canonical slow manifolds (`\eqref{def:slowman_bfp}`) and zone flow invariance -/

/-- Left-zone virtual equilibrium `(a, -m * a, a)` anchoring `\mathcal{S}_\varepsilon^a`. -/
@[expose] noncomputable def leftEqPoint (m a : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, -m * a, a]

/-- Right-zone equilibrium `(a, k * a, a)` (buffer point) anchoring `\mathcal{S}_\varepsilon^r`. -/
@[expose] noncomputable def rightEqPoint (k a : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, k * a, a]

/-- Left slow eigenvector `(1, -m - λ_L, -ε / λ_L)` associated with the real eigenvalue `λ_L`. -/
@[expose] noncomputable def leftSlowVec (m lamL ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, -m - lamL, -ε / lamL]

/-- Right slow eigenvector `(1, k - λ_R, -ε / λ_R)` associated with the real eigenvalue `λ_R`. -/
@[expose] noncomputable def rightSlowVec (k lamR ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, k - lamR, -ε / lamR]

/-- Canonical attracting slow manifold `\mathcal{S}_\varepsilon^a` (`\eqref{def:slowman_bfp}`):
`{ (a, -m * a, a) + r_L • (1, -m - λ_L, -ε / λ_L) | r_L ≤ ρ - a }`. -/
@[expose] def attractingSlowManifold (m ρ a lamL ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { u | ∃ rL ≤ ρ - a, u = leftEqPoint m a + rL • leftSlowVec m lamL ε }

/-- Canonical repelling slow manifold `\mathcal{S}_\varepsilon^r` (`\eqref{def:slowman_bfp}`):
`{ (a, k * a, a) + r_R • (1, k - λ_R, -ε / λ_R) | r_R ≥ μ - a }`. -/
@[expose] def repellingSlowManifold (k μ a lamR ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { u | ∃ rR : ℝ, μ - a ≤ rR ∧ u = rightEqPoint k a + rR • rightSlowVec k lamR ε }

/-- Switching-plane intersection `\mathbf{p}_\varepsilon^a = \mathcal{S}_\varepsilon^a \cap`
`{x = \rho}` (`PDTV.tex`, line 681). -/
@[expose] noncomputable def leftSwitchingPoint (m ρ a lamL ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  leftEqPoint m a + (ρ - a) • leftSlowVec m lamL ε

/-- Switching-plane intersection `\mathbf{p}_\varepsilon^r = \mathcal{S}_\varepsilon^r \cap`
`{x = \mu}` (`PDTV.tex`, line 682). -/
@[expose] noncomputable def rightSwitchingPoint (k μ a lamR ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  rightEqPoint k a + (μ - a) • rightSlowVec k lamR ε

/-- Explicit coordinates of `leftSwitchingPoint` matching `PDTV.tex`, line 681. -/
theorem leftSwitchingPoint_eq_toLp (m ρ a lamL ε : ℝ) :
    leftSwitchingPoint m ρ a lamL ε =
      WithLp.toLp 2 ![ρ, -m * a - (ρ - a) * (m + lamL), a - (ρ - a) * (ε / lamL)] := by
  apply euclideanThree_ext <;> (dsimp [leftSwitchingPoint, leftEqPoint, leftSlowVec]; ring)

/-- Explicit coordinates of `rightSwitchingPoint` matching `PDTV.tex`, line 682. -/
theorem rightSwitchingPoint_eq_toLp (k μ a lamR ε : ℝ) :
    rightSwitchingPoint k μ a lamR ε =
      WithLp.toLp 2 ![μ, k * a + (μ - a) * (k - lamR), a - (μ - a) * (ε / lamR)] := by
  apply euclideanThree_ext
  · dsimp [rightSwitchingPoint, rightEqPoint, rightSlowVec]; ring
  · dsimp [rightSwitchingPoint, rightEqPoint, rightSlowVec]
  · dsimp [rightSwitchingPoint, rightEqPoint, rightSlowVec]; ring

/-- `leftSwitchingPoint` lies on `attractingSlowManifold` with `x`-coordinate `ρ`. -/
theorem leftSwitchingPoint_mem_attractingSlowManifold (m ρ a lamL ε : ℝ) :
    leftSwitchingPoint m ρ a lamL ε ∈ attractingSlowManifold m ρ a lamL ε ∧
      (leftSwitchingPoint m ρ a lamL ε) 0 = ρ :=
  ⟨⟨ρ - a, le_rfl, rfl⟩, by rw [leftSwitchingPoint_eq_toLp]; rfl⟩

/-- `rightSwitchingPoint` lies on `repellingSlowManifold` with `x`-coordinate `μ`. -/
theorem rightSwitchingPoint_mem_repellingSlowManifold (k μ a lamR ε : ℝ) :
    rightSwitchingPoint k μ a lamR ε ∈ repellingSlowManifold k μ a lamR ε ∧
      (rightSwitchingPoint k μ a lamR ε) 0 = μ :=
  ⟨⟨μ - a, le_rfl, rfl⟩, by rw [rightSwitchingPoint_eq_toLp]; rfl⟩

private noncomputable def zoneLinearMap (s ε : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun u := WithLp.toLp 2 ![s * u 0 - u 1, u 0 - u 2, -ε * u 0]
      map_add' u v := by apply euclideanThree_ext <;> (dsimp; ring)
      map_smul' c u := by apply euclideanThree_ext <;> (dsimp; ring) }

private theorem leftEqPoint_is_eq (m a ε : ℝ) :
    zoneLinearMap (-m) ε (leftEqPoint m a) + WithLp.toLp 2 ![0, 0, ε * a] = 0 := by
  apply euclideanThree_ext <;> (dsimp [zoneLinearMap, leftEqPoint]; ring)

private theorem rightEqPoint_is_eq (k a ε : ℝ) :
    zoneLinearMap k ε (rightEqPoint k a) + WithLp.toLp 2 ![0, 0, ε * a] = 0 := by
  apply euclideanThree_ext <;> (dsimp [zoneLinearMap, rightEqPoint]; ring)

private theorem leftSlowVec_is_eigenvector {m lamL ε : ℝ} (hlam : lamL ≠ 0)
    (hroot : bufferCharPoly (-m) ε lamL = 0) :
    zoneLinearMap (-m) ε (leftSlowVec m lamL ε) = lamL • leftSlowVec m lamL ε := by
  rw [bufferCharPoly_def] at hroot
  apply euclideanThree_ext
  · dsimp [zoneLinearMap, leftSlowVec]; ring
  · dsimp [zoneLinearMap, leftSlowVec]; field_simp [hlam]; linear_combination -hroot
  · dsimp [zoneLinearMap, leftSlowVec]; field_simp [hlam]

private theorem rightSlowVec_is_eigenvector {k lamR ε : ℝ} (hlam : lamR ≠ 0)
    (hroot : bufferCharPoly k ε lamR = 0) :
    zoneLinearMap k ε (rightSlowVec k lamR ε) = lamR • rightSlowVec k lamR ε := by
  rw [bufferCharPoly_def] at hroot
  apply euclideanThree_ext
  · dsimp [zoneLinearMap, rightSlowVec]; ring
  · dsimp [zoneLinearMap, rightSlowVec]; field_simp [hlam]; linear_combination -hroot
  · dsimp [zoneLinearMap, rightSlowVec]; field_simp [hlam]

/-- **Backward invariance of `\mathcal{S}_\varepsilon^a` in `{x ≤ ρ}`**: when `ρ < 0 < μ`,
`ρ ≤ a`, `lamL < 0`, `bufferCharPoly (-m) ε lamL = 0`, and `rL ≤ ρ - a`, the global flow of
`\eqref{eq:odeBuffer}` carries `leftEqPoint m a + rL • leftSlowVec m lamL ε` along
`Dynamics.affineEigenCurve` inside `attractingSlowManifold` for all `t ≤ 0`. -/
theorem bufferFlow_eq_affineEigenCurve_left {m k ρ μ a ε lamL rL t : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (hρa : ρ ≤ a) (hlamL : lamL < 0)
    (hroot : bufferCharPoly (-m) ε lamL = 0) (hrL : rL ≤ ρ - a) (ht : t ≤ 0) :
    bufferFlow m k ρ μ a ε hρ hμ t (leftEqPoint m a + rL • leftSlowVec m lamL ε) =
      Dynamics.affineEigenCurve (leftEqPoint m a) (leftSlowVec m lamL ε) lamL rL t ∧
      bufferFlow m k ρ μ a ε hρ hμ t (leftEqPoint m a + rL • leftSlowVec m lamL ε) ∈
        attractingSlowManifold m ρ a lamL ε := by
  have hρμ : ρ < μ := hρ.trans hμ
  let Z : Set (EuclideanSpace ℝ (Fin 3)) := { u | u 0 ≤ ρ }
  have hvZ : EqOn (bufferField m k ρ μ a ε)
      (fun u ↦ zoneLinearMap (-m) ε u + WithLp.toLp 2 ![0, 0, ε * a]) Z := fun u hu ↦ by
    apply euclideanThree_ext
    · simp [bufferMap_of_le_left hρμ hu, zoneLinearMap]
    · simp [zoneLinearMap]
    · simp [zoneLinearMap]; ring
  have hZ_step : ∀ s ≤ 0,
      Dynamics.affineEigenCurve (leftEqPoint m a) (leftSlowVec m lamL ε) lamL rL s ∈ Z := by
    intro s hs
    change (Dynamics.affineEigenCurve (leftEqPoint m a) (leftSlowVec m lamL ε) lamL rL s) 0 ≤ ρ
    simp only [Dynamics.affineEigenCurve_def, leftEqPoint, leftSlowVec, PiLp.add_apply,
      PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one]
    have hrL_nonpos : rL ≤ 0 := by linarith
    have hexp_ge : 1 ≤ Real.exp (lamL * s) :=
      Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos hlamL.le hs)
    have hmul : rL * Real.exp (lamL * s) ≤ rL := by
      simpa only [mul_one] using mul_le_mul_of_nonpos_left hexp_ge hrL_nonpos
    linarith
  have hflow := Dynamics.flowOfLipschitz_eq_affineEigenCurve
    (lipschitzWith_bufferField m k ρ μ a ε hρ hμ) hvZ (leftEqPoint_is_eq m a ε)
    (leftSlowVec_is_eigenvector hlamL.ne hroot) fun s hs ↦ by
      rw [uIcc_of_ge ht] at hs; exact hZ_step s hs.2
  rw [bufferFlow_def]; refine ⟨hflow, ?_⟩; rw [hflow, Dynamics.affineEigenCurve_def]
  have hx := hZ_step t ht
  simp only [Z, mem_ofPred_eq, Dynamics.affineEigenCurve_def, leftEqPoint, leftSlowVec,
    PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one] at hx
  exact ⟨rL * Real.exp (lamL * t), by linarith, rfl⟩

/-- **Forward invariance and equilibrium convergence along `\mathcal{S}_\varepsilon^r` in
`{x ≥ μ}`**: when `ρ < 0 < μ`, `μ ≤ a`, `lamR < 0`, `bufferCharPoly k ε lamR = 0`, and
`μ - a ≤ rR`, the global flow of `\eqref{eq:odeBuffer}` carries
`rightEqPoint k a + rR • rightSlowVec k lamR ε` along `Dynamics.affineEigenCurve` inside
`repellingSlowManifold`, keeps `x ≥ μ` for all `t ≥ 0` (and `x > μ` for all `t > 0` when `μ < a`),
and converges as `t → +∞` to the buffer-point equilibrium `rightEqPoint k a = (a, k * a, a)`. -/
theorem bufferFlow_eq_affineEigenCurve_right {m k ρ μ a ε lamR rR : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (hμa : μ ≤ a) (hlamR : lamR < 0)
    (hroot : bufferCharPoly k ε lamR = 0) (hrR : μ - a ≤ rR) :
    (∀ t ≥ 0,
      bufferFlow m k ρ μ a ε hρ hμ t (rightEqPoint k a + rR • rightSlowVec k lamR ε) =
        Dynamics.affineEigenCurve (rightEqPoint k a) (rightSlowVec k lamR ε) lamR rR t ∧
      bufferFlow m k ρ μ a ε hρ hμ t (rightEqPoint k a + rR • rightSlowVec k lamR ε) ∈
        repellingSlowManifold k μ a lamR ε ∧
      μ ≤ (bufferFlow m k ρ μ a ε hρ hμ t (rightEqPoint k a + rR • rightSlowVec k lamR ε)) 0) ∧
    (μ < a → ∀ t > 0,
      μ < (bufferFlow m k ρ μ a ε hρ hμ t (rightEqPoint k a + rR • rightSlowVec k lamR ε)) 0) ∧
    Tendsto
      (fun t ↦ bufferFlow m k ρ μ a ε hρ hμ t (rightEqPoint k a + rR • rightSlowVec k lamR ε))
      atTop (𝓝 (rightEqPoint k a)) := by
  have hρμ : ρ < μ := hρ.trans hμ
  let Z : Set (EuclideanSpace ℝ (Fin 3)) := { u | μ ≤ u 0 }
  have hvZ : EqOn (bufferField m k ρ μ a ε)
      (fun u ↦ zoneLinearMap k ε u + WithLp.toLp 2 ![0, 0, ε * a]) Z := fun u hu ↦ by
    apply euclideanThree_ext
    · simp [bufferMap_of_ge_right hρμ hu, zoneLinearMap]
    · simp [zoneLinearMap]
    · simp [zoneLinearMap]; ring
  have hx_ge : ∀ s ≥ 0,
      μ ≤ (Dynamics.affineEigenCurve (rightEqPoint k a) (rightSlowVec k lamR ε) lamR rR s) 0 := by
    intro s hs
    simp only [Dynamics.affineEigenCurve_def, rightEqPoint, rightSlowVec, PiLp.add_apply,
      PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one]
    rcases le_or_gt 0 rR with hr0 | hr0
    · have := mul_nonneg hr0 (Real.exp_pos (lamR * s)).le; linarith
    · have hexp_le : Real.exp (lamR * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hlamR.le hs)
      have hmul : rR ≤ rR * Real.exp (lamR * s) := by
        simpa only [mul_one] using mul_le_mul_of_nonpos_left hexp_le hr0.le
      linarith
  have hflow_all : ∀ t ≥ 0,
      bufferFlow m k ρ μ a ε hρ hμ t (rightEqPoint k a + rR • rightSlowVec k lamR ε) =
        Dynamics.affineEigenCurve (rightEqPoint k a) (rightSlowVec k lamR ε) lamR rR t := by
    intro t ht; rw [bufferFlow_def]
    refine Dynamics.flowOfLipschitz_eq_affineEigenCurve
      (lipschitzWith_bufferField m k ρ μ a ε hρ hμ) hvZ (rightEqPoint_is_eq k a ε)
      (rightSlowVec_is_eigenvector hlamR.ne hroot) fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs; exact hx_ge s hs.1
  refine ⟨fun t ht ↦ ?_, fun hμa_lt t ht ↦ ?_, ?_⟩
  · have hf := hflow_all t ht; refine ⟨hf, ?_, hf ▸ hx_ge t ht⟩
    have h1 := hx_ge t ht
    simp only [Dynamics.affineEigenCurve_def, rightEqPoint, rightSlowVec, PiLp.add_apply,
      PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one] at h1
    rw [hf, Dynamics.affineEigenCurve_def]; exact ⟨rR * Real.exp (lamR * t), by linarith, rfl⟩
  · rw [hflow_all t ht.le]
    simp only [Dynamics.affineEigenCurve_def, rightEqPoint, rightSlowVec, PiLp.add_apply,
      PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one]
    rcases le_or_gt 0 rR with hr0 | hr0
    · have := mul_nonneg hr0 (Real.exp_pos (lamR * t)).le; linarith
    · have hexp_lt : Real.exp (lamR * t) < 1 :=
        Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hlamR ht)
      nlinarith
  · exact (Dynamics.tendsto_affineEigenCurve_atTop hlamR rR).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hflow_all t ht).symm)

/-! ### 4. Explicit central-zone solution (`\eqref{eq:uC}`, Appendix A) -/

/-- Helper constructing a continuous linear operator on `EuclideanSpace ℝ (Fin 3)` from its
`3 × 3` matrix entries. -/
@[expose] noncomputable def mat3Op (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun u := WithLp.toLp 2
        ![a00 * u 0 + a01 * u 1 + a02 * u 2,
          a10 * u 0 + a11 * u 1 + a12 * u 2,
          a20 * u 0 + a21 * u 1 + a22 * u 2]
      map_add' u v := by apply euclideanThree_ext <;> (dsimp; ring)
      map_smul' c u := by apply euclideanThree_ext <;> (dsimp; ring) }

@[simp] theorem mat3Op_apply_zero (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    (mat3Op a00 a01 a02 a10 a11 a12 a20 a21 a22 u) 0 = a00 * u 0 + a01 * u 1 + a02 * u 2 := rfl

@[simp] theorem mat3Op_apply_one (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    (mat3Op a00 a01 a02 a10 a11 a12 a20 a21 a22 u) 1 = a10 * u 0 + a11 * u 1 + a12 * u 2 := rfl

@[simp] theorem mat3Op_apply_two (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    (mat3Op a00 a01 a02 a10 a11 a12 a20 a21 a22 u) 2 = a20 * u 0 + a21 * u 1 + a22 * u 2 := rfl

/-- Central-strip linear system matrix `A` in `\eqref{eq:centralsys.bfpoint}` and `\eqref{eq:uC}`
with saddle-center slope `l = -ε`. -/
@[expose] noncomputable def centralMat (ε : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mat3Op (-ε) (-1) 0 1 0 (-1) (-ε) 0 0

/-- Inverse matrix `A⁻¹` for `ε ≠ 0` (`\eqref{eq:uC}`). -/
@[expose] noncomputable def centralInvMat (ε : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mat3Op 0 0 (-1 / ε) (-1) 0 1 0 (-1) (-1 / ε)

/-- Real Jordan change-of-basis matrix `P` in `\eqref{eq:uC}` (`PDTV.tex`, line 993). -/
@[expose] noncomputable def centralEigMat (ε : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mat3Op 1 1 0 0 (-ε) (-1) 1 0 ε

/-- Explicit inverse `P⁻¹` of `centralEigMat ε` (valid for every `ε : ℝ`, since `1 + ε^2 > 0`). -/
@[expose] noncomputable def centralEigInvMat (ε : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let d := 1 + ε ^ 2
  mat3Op (ε ^ 2 / d) (ε / d) (1 / d) (1 / d) (-ε / d) (-1 / d) (-ε / d) (-1 / d) (ε / d)

/-- Real Jordan normal form `J` in `\eqref{eq:uC}`. -/
@[expose] noncomputable def centralJordanMat (ε : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mat3Op (-ε) 0 0 0 0 1 0 (-1) 0

/-- Matrix exponential `e^{Jt}` in `\eqref{eq:uC}` (`PDTV.tex`, line 1003). -/
@[expose] noncomputable def centralExpJordan (ε t : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mat3Op (Real.exp (-ε * t)) 0 0 0 (Real.cos t) (Real.sin t) 0 (-Real.sin t) (Real.cos t)

/-- Affine forcing vector `\mathbf{a}_0 = (n, 0, ε * a)^T` of the central-strip system
`\eqref{eq:centralsys.bfpoint}`. -/
@[expose] noncomputable def centralConstVec (n a ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![n, 0, ε * a]

/-- Virtual central equilibrium `(a, n - ε * a, a)` satisfying `A u + a_0 = 0` for all `ε : ℝ`. -/
@[expose] noncomputable def centralVirtualEq (n a ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, n - ε * a, a]

/-- Explicit central-zone solution `\mathbf{u}_C(t; 0, \mathbf{p})` (`\eqref{eq:uC}`), written
via `centralVirtualEq` so that it extends real-analytically across `ε = 0`. -/
@[expose] noncomputable def centralSol (n a ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  centralEigMat ε (centralExpJordan ε t (centralEigInvMat ε (p - centralVirtualEq n a ε))) +
    centralVirtualEq n a ε

/-- `centralEigMat ε` and `centralEigInvMat ε` are right inverses for all `ε : ℝ`. -/
theorem centralEigMat_comp_centralEigInvMat (ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    centralEigMat ε (centralEigInvMat ε u) = u := by
  have hd : 1 + ε ^ 2 ≠ 0 := by positivity
  apply euclideanThree_ext <;>
    (dsimp [centralEigMat, centralEigInvMat, mat3Op]; field_simp [hd]; ring)

/-- `centralEigMat ε` and `centralEigInvMat ε` are left inverses for all `ε : ℝ`. -/
theorem centralEigInvMat_comp_centralEigMat (ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    centralEigInvMat ε (centralEigMat ε u) = u := by
  have hd : 1 + ε ^ 2 ≠ 0 := by positivity
  apply euclideanThree_ext <;>
    (dsimp [centralEigMat, centralEigInvMat, mat3Op]; field_simp [hd]; ring)

/-- Jordan similarity identity `A * P = P * J` for all `ε : ℝ`. -/
theorem centralMat_comp_centralEigMat (ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    centralMat ε (centralEigMat ε u) = centralEigMat ε (centralJordanMat ε u) := by
  apply euclideanThree_ext <;>
    (dsimp [centralMat, centralEigMat, centralJordanMat, mat3Op]; ring)

/-- Left inverse identity `A⁻¹ * A = I` for `ε ≠ 0`. -/
theorem centralInvMat_comp_centralMat {ε : ℝ} (hε : ε ≠ 0) (u : EuclideanSpace ℝ (Fin 3)) :
    centralInvMat ε (centralMat ε u) = u := by
  apply euclideanThree_ext <;>
    (dsimp [centralInvMat, centralMat, mat3Op]; field_simp [hε]; ring)

/-- Right inverse identity `A * A⁻¹ = I` for `ε ≠ 0`. -/
theorem centralMat_comp_centralInvMat {ε : ℝ} (hε : ε ≠ 0) (u : EuclideanSpace ℝ (Fin 3)) :
    centralMat ε (centralInvMat ε u) = u := by
  apply euclideanThree_ext <;>
    (dsimp [centralInvMat, centralMat, mat3Op]; field_simp [hε]; ring)

/-- For `ε ≠ 0`, `A⁻¹ a_0 = -centralVirtualEq n a ε`. -/
theorem centralInvMat_centralConstVec {ε : ℝ} (hε : ε ≠ 0) (n a : ℝ) :
    centralInvMat ε (centralConstVec n a ε) = -centralVirtualEq n a ε := by
  apply euclideanThree_ext
  · dsimp [centralInvMat, centralConstVec, centralVirtualEq, mat3Op]; field_simp [hε]; ring
  · dsimp [centralInvMat, centralConstVec, centralVirtualEq, mat3Op]; ring
  · dsimp [centralInvMat, centralConstVec, centralVirtualEq, mat3Op]; field_simp [hε]; ring

/-- **Appendix A eq. `\eqref{eq:uC}`**: for `ε ≠ 0`, `centralSol` agrees identically with
`P * exp(J * t) * P⁻¹ * (p + A⁻¹ * a_0) - A⁻¹ * a_0`. -/
theorem centralSol_eq_inv_formula {ε : ℝ} (hε : ε ≠ 0) (n a t : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    centralSol n a ε t p =
      centralEigMat ε
        (centralExpJordan ε t
          (centralEigInvMat ε (p + centralInvMat ε (centralConstVec n a ε)))) -
        centralInvMat ε (centralConstVec n a ε) := by
  rw [centralSol, centralInvMat_centralConstVec hε, sub_eq_add_neg, sub_eq_add_neg, neg_neg]

/-- At `t = 0`, `centralSol` evaluates to the initial state `p`. -/
@[simp] theorem centralSol_zero (n a ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    centralSol n a ε 0 p = p := by
  have hexp0 : centralExpJordan ε 0 (centralEigInvMat ε (p - centralVirtualEq n a ε)) =
      centralEigInvMat ε (p - centralVirtualEq n a ε) := by
    apply euclideanThree_ext <;> simp [centralExpJordan]
  rw [centralSol, hexp0, centralEigMat_comp_centralEigInvMat, sub_add_cancel]

/-- **Exact ODE satisfaction of `centralSol`**: for all `n, a, ε, t : ℝ` and `p`,
`d/dt centralSol n a ε t p = centralMat ε (centralSol n a ε t p) + centralConstVec n a ε`. -/
theorem hasDerivAt_centralSol (n a ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun s ↦ centralSol n a ε s p)
      (centralMat ε (centralSol n a ε t p) + centralConstVec n a ε) t := by
  set w := centralEigInvMat ε (p - centralVirtualEq n a ε)
  have h0 : HasDerivAt (fun s ↦ (centralExpJordan ε s w) 0)
      ((centralJordanMat ε (centralExpJordan ε t w)) 0) t := by
    simpa [centralExpJordan, centralJordanMat, mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_id t).const_mul (-ε)).exp).mul_const (w 0)
  have h1 : HasDerivAt (fun s ↦ (centralExpJordan ε s w) 1)
      ((centralJordanMat ε (centralExpJordan ε t w)) 1) t := by
    have hd := HasDerivAt.congr_of_eventuallyEq
      (f := fun s ↦ Real.cos s * w 1 + Real.sin s * w 2)
      (((Real.hasDerivAt_cos t).mul_const (w 1)).add ((Real.hasDerivAt_sin t).mul_const (w 2)))
      (Eventually.of_forall fun _ ↦ rfl)
    simpa [centralExpJordan, centralJordanMat, mul_comm, add_comm] using hd
  have h2 : HasDerivAt (fun s ↦ (centralExpJordan ε s w) 2)
      ((centralJordanMat ε (centralExpJordan ε t w)) 2) t := by
    have hd := HasDerivAt.congr_of_eventuallyEq
      (f := fun s ↦ -Real.sin s * w 1 + Real.cos s * w 2)
      (((Real.hasDerivAt_sin t).neg.mul_const (w 1)).add
        ((Real.hasDerivAt_cos t).mul_const (w 2)))
      (Eventually.of_forall fun _ ↦ rfl)
    simpa [centralExpJordan, centralJordanMat, mul_comm, add_comm] using hd
  have hExpJ : HasDerivAt (fun s ↦ centralExpJordan ε s w)
      (centralJordanMat ε (centralExpJordan ε t w)) t :=
    (hasDerivAt_toLp_three h0 h1 h2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ euclideanThree_ext rfl rfl rfl)
  refine (((centralEigMat ε).hasFDerivAt.comp_hasDerivAt t hExpJ).add_const
    (centralVirtualEq n a ε)).congr_deriv ?_
  change centralEigMat ε (centralJordanMat ε (centralExpJordan ε t w)) =
    centralMat ε (centralEigMat ε (centralExpJordan ε t w) + centralVirtualEq n a ε) +
      centralConstVec n a ε
  rw [← centralMat_comp_centralEigMat, map_add, add_assoc,
    show centralMat ε (centralVirtualEq n a ε) + centralConstVec n a ε = 0 by
      apply euclideanThree_ext <;>
        (dsimp [centralMat, centralVirtualEq, centralConstVec, mat3Op]; ring),
    add_zero]

/-- Misprinted Appendix A formula (`PDTV.tex`, line 999) with `\mathbf{a}_0 = (n, 0, ε)^T`
instead of `(n, 0, ε * a)^T`. -/
@[expose] noncomputable def centralSolMisprint (n ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let a0Bad : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![n, 0, ε]
  centralEigMat ε (centralExpJordan ε t (centralEigInvMat ε (p + centralInvMat ε a0Bad))) -
    centralInvMat ε a0Bad

/-- **Counterexample to the Appendix A line 999 misprint**: whenever `ε ≠ 0` and `a ≠ 1`,
`centralSolMisprint` fails to solve `\eqref{eq:centralsys.bfpoint}` at `t = 0` because its third
derivative coordinate equals `ε` instead of `ε * a`. -/
theorem not_hasDerivAt_centralSolMisprint {ε a : ℝ} (hε : ε ≠ 0) (ha : a ≠ 1)
    (n : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ¬ HasDerivAt (fun s ↦ centralSolMisprint n ε s p)
      (centralMat ε (centralSolMisprint n ε 0 p) + centralConstVec n a ε) 0 := by
  intro hbad
  have heq : ∀ s, centralSolMisprint n ε s p = centralSol n 1 ε s p := fun s ↦ by
    rw [centralSolMisprint, centralSol_eq_inv_formula hε n 1 s p]; simp [centralConstVec]
  have hgood : HasDerivAt (fun s ↦ centralSolMisprint n ε s p)
      (centralMat ε (centralSolMisprint n ε 0 p) + centralConstVec n 1 ε) 0 := by
    simpa only [← heq] using hasDerivAt_centralSol n 1 ε 0 p
  have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) (hbad.unique hgood)
  simp only [PiLp.add_apply, centralConstVec, Matrix.cons_val, mul_one, add_right_inj] at h2
  exact ha (mul_left_cancel₀ hε (by linarith))

/-- Definitional expansion of `bufferThresholdLeft`. -/
theorem bufferThresholdLeft_def (k ε : ℝ) : bufferThresholdLeft k ε = -k * ε - ε ^ 2 := rfl

/-- Definitional expansion of `bufferThresholdRight`. -/
theorem bufferThresholdRight_def (m ε : ℝ) : bufferThresholdRight m ε = m * ε - ε ^ 2 := rfl

/-- Definitional expansion of `bufferCentralIntercept`. -/
theorem bufferCentralIntercept_def (m k ε : ℝ) :
    bufferCentralIntercept m k ε = ε * (k + ε) * (m - ε) := rfl

/-- Definitional expansion of `mat3Op`. -/
theorem mat3Op_def (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    mat3Op a00 a01 a02 a10 a11 a12 a20 a21 a22 u =
      WithLp.toLp 2
        ![a00 * u 0 + a01 * u 1 + a02 * u 2,
          a10 * u 0 + a11 * u 1 + a12 * u 2,
          a20 * u 0 + a21 * u 1 + a22 * u 2] := rfl

/-- Definitional expansion of `centralMat`. -/
theorem centralMat_def (ε : ℝ) :
    centralMat ε = mat3Op (-ε) (-1) 0 1 0 (-1) (-ε) 0 0 := rfl

/-- Definitional expansion of `centralEigMat`. -/
theorem centralEigMat_def (ε : ℝ) :
    centralEigMat ε = mat3Op 1 1 0 0 (-ε) (-1) 1 0 ε := rfl

/-- Definitional expansion of `centralEigInvMat`. -/
theorem centralEigInvMat_def (ε : ℝ) :
    centralEigInvMat ε =
      let d := 1 + ε ^ 2
      mat3Op (ε ^ 2 / d) (ε / d) (1 / d) (1 / d) (-ε / d) (-1 / d) (-ε / d) (-1 / d) (ε / d) := rfl

/-- Definitional expansion of `centralExpJordan`. -/
theorem centralExpJordan_def (ε t : ℝ) :
    centralExpJordan ε t =
      mat3Op (Real.exp (-ε * t)) 0 0 0 (Real.cos t) (Real.sin t) 0 (-Real.sin t) (Real.cos t) := rfl

/-- Definitional expansion of `centralConstVec`. -/
theorem centralConstVec_def (n a ε : ℝ) :
    centralConstVec n a ε = WithLp.toLp 2 ![n, 0, ε * a] := rfl

/-- Definitional expansion of `centralVirtualEq`. -/
theorem centralVirtualEq_def (n a ε : ℝ) :
    centralVirtualEq n a ε = WithLp.toLp 2 ![a, n - ε * a, a] := rfl

/-- Definitional expansion of `centralSol`. -/
theorem centralSol_def (n a ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    centralSol n a ε t p =
      centralEigMat ε (centralExpJordan ε t (centralEigInvMat ε (p - centralVirtualEq n a ε))) +
        centralVirtualEq n a ε := rfl

end Papers.arxiv_2111_12416
