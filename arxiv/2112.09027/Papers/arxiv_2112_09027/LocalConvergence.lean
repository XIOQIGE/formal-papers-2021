module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Subramanyam, Youngdae Kim, Michel
   Schanen, François Pacaud, Mihai Anitescu, "A Globally Convergent Distributed Jacobi Scheme
   for Block-Structured Nonconvex Constrained Optimization Problems", arXiv:2112.09027,
   https://arxiv.org/abs/2112.09027. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09027.SubproblemSensitivity

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Local Convergence: Weighted Norms, Contraction (Eq. 18), Proposition 3, and Theorem 2

Main local-convergence results from `local_convergence.tex` (Appendix B, Equation (18) and
Proposition 3) and `algorithm.tex` (§2.3, Theorem 2):

1. **Weighted norms $\|\cdot\|_*$ and $\|\cdot\|_\dagger$**: `starNormSq`, `starNorm`,
   `daggerNormSq`, `daggerNorm`, and explicit norm-equivalence bounds `starNormSq_bounds`
   (`local_convergence.tex:333-335, 358-361, 381-383`).
2. **Single-step weighted contraction (Equation (18))**:
   `BlockEqProblem.local_contraction_step` (`\label{eq:local:contraction}`,
   `local_convergence.tex:275-331`).
3. **Proposition 3 (Local convergence to penalized solution)**:
   `BlockEqProblem.local_convergence_prop` (`\label{prop:local_convergence}`,
   `local_convergence.tex:264-270`).
4. **Theorem 2 (Local convergence to $\varepsilon$-approximate local minimizer)**:
   `BlockEqProblem.dualResidual_xStar_eq_zero`, `BlockEqProblem.local_convergence_thm`, and
   `BlockEqProblem.local_convergence_thm_of_isGlobalMin` (`\label{theorem:local_convergence}`,
   `algorithm.tex:158-174`).

## Formalization notes

1. In Proposition 3 (`local_convergence.tex:264-270`) and Theorem 2 (`algorithm.tex:158-174`),
   the initialization radius $\varepsilon' > 0$ depends on the chosen parameters
   $(\rho, \tau_x, \tau_z)$ (with $\rho > \bar\rho$), inheriting the quantifier order of Lemma 9
   (and explicitly reflected in the proof's formula for $c_0$ on `local_convergence.tex:363`).
2. In Proposition 3 (`local_convergence.tex:266, 337`), the telescoping step uses
   $\Delta z^0 = (-\lambda^0 - \theta z^0)/\tau_z = 0$, i.e., $\lambda^0 = -\theta z^0$ as stated
   explicitly in Theorem 2 (`algorithm.tex:168`).
3. In Theorem 2 (`algorithm.tex:171`), $\delta_t(x_t^*, \lambda^*) = 0$ holds unconditionally under
   (A5)–(A7), whereas $\pi(x^*) = \|z^*\| = O(\varepsilon)$ requires an $\varepsilon$-uniform upper
   bound $\sum_t f_t(x_t^*) + \frac{\theta}{2}\|z^*\|^2 \le C_0$ (which holds automatically at every
   global minimizer of problem (2) by Assumption (A4), implemented via
   `BlockEqProblem.local_convergence_thm_of_isGlobalMin`).
-/

public section

namespace Papers.arxiv_2112_09027

open Filter Set Optimization
open scoped Topology BigOperators Matrix InnerProductSpace Matrix.Norms.L2Operator Pointwise

noncomputable section

/-! ### 1. Weighted Norms $\|\cdot\|_*$ and $\|\cdot\|_\dagger$ and Single-Step Contraction -/

section ContractionStep

/-- Squared $\|\cdot\|_*$ norm
$\|(Dx, z, \lambda)\|_*^2 = \|Dx\|_R^2 + (\rho + \tau_z)\|z\|^2 + \rho^{-1}\|\lambda\|^2$ on
`CondensedVec T m` (`local_convergence.tex:334`). -/
@[expose] def starNormSq (T m : ℕ) (ρ τ_x τ_z : ℝ) (u : CondensedVec T m) : ℝ :=
  ⟪u.fst, weightedOpR T m ρ τ_x u.fst⟫_ℝ + (ρ + τ_z) * ‖u.snd.fst‖ ^ 2 + ρ⁻¹ * ‖u.snd.snd‖ ^ 2

/-- Weighted norm $\|(Dx, z, \lambda)\|_* = \sqrt{\|(Dx, z, \lambda)\|_*^2}$
(`local_convergence.tex:334`). -/
@[expose] def starNorm (T m : ℕ) (ρ τ_x τ_z : ℝ) (u : CondensedVec T m) : ℝ :=
  Real.sqrt (starNormSq T m ρ τ_x τ_z u)

/-- Squared $\|\cdot\|_\dagger$ norm
$\|(Dx, z, \lambda, \Delta z)\|_\dagger^2 = \|(Dx, z, \lambda)\|_*^2 + \tau_z \|\Delta z\|^2$
(`local_convergence.tex:382`). -/
@[expose] def daggerNormSq (T m : ℕ) (ρ τ_x τ_z : ℝ) (u : CondensedVec T m) (dz : DualVec m) : ℝ :=
  starNormSq T m ρ τ_x τ_z u + τ_z * ‖dz‖ ^ 2

/-- Weighted norm
$\|(Dx, z, \lambda, \Delta z)\|_\dagger = \sqrt{\|(Dx, z, \lambda, \Delta z)\|_\dagger^2}$
(`local_convergence.tex:382`). -/
@[expose] def daggerNorm (T m : ℕ) (ρ τ_x τ_z : ℝ) (u : CondensedVec T m) (dz : DualVec m) : ℝ :=
  Real.sqrt (daggerNormSq T m ρ τ_x τ_z u dz)

/-- Explicit Euclidean norm equivalence for `starNormSq` (`local_convergence.tex:358-361`): for
$T \ge 1$, $\rho > 0$, $\tau_x > 0$, $\tau_z > 0$, and $\eta_x > 0$,
$\min\{4\eta_x, \rho + \tau_z, \rho^{-1}\} \|u\|^2 \le \|u\|_*^2 \le
\max\{\rho + \tau_x, \rho + \tau_z, \rho^{-1}\} \|u\|^2$. -/
theorem starNormSq_bounds {T m : ℕ} (hT : 1 ≤ T) {ρ : ℝ} (τ_x τ_z : ℝ) (hρ : 0 < ρ)
    (u : CondensedVec T m) :
    min (4 * etaX T ρ τ_x) (min (ρ + τ_z) ρ⁻¹) * ‖u‖ ^ 2 ≤ starNormSq T m ρ τ_x τ_z u ∧
      starNormSq T m ρ τ_x τ_z u ≤ max (ρ + τ_x) (max (ρ + τ_z) ρ⁻¹) * ‖u‖ ^ 2 := by
  have hu_sq : ‖u‖ ^ 2 = ‖u.fst‖ ^ 2 + ‖u.snd.fst‖ ^ 2 + ‖u.snd.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; ring
  obtain ⟨hR_low1, hR_low2, hR_high⟩ := inner_weightedOpR_bounds (τ_x := τ_x) hT hρ.le u.fst
  have hR_low := hR_low1.trans hR_low2
  dsimp only [starNormSq]
  rw [hu_sq, mul_add, mul_add, mul_add, mul_add]
  let c_low := min (4 * etaX T ρ τ_x) (min (ρ + τ_z) ρ⁻¹)
  let c_high := max (ρ + τ_x) (max (ρ + τ_z) ρ⁻¹)
  refine ⟨?_, ?_⟩
  · have h1 : c_low * ‖u.fst‖ ^ 2 ≤ 4 * etaX T ρ τ_x * ‖u.fst‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : c_low * ‖u.snd.fst‖ ^ 2 ≤ (ρ + τ_z) * ‖u.snd.fst‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg _)
    have h3 : c_low * ‖u.snd.snd‖ ^ 2 ≤ ρ⁻¹ * ‖u.snd.snd‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg _)
    linarith [hR_low, h1, h2, h3]
  · have h1 : (ρ + τ_x) * ‖u.fst‖ ^ 2 ≤ c_high * ‖u.fst‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : (ρ + τ_z) * ‖u.snd.fst‖ ^ 2 ≤ c_high * ‖u.snd.fst‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _)
    have h3 : ρ⁻¹ * ‖u.snd.snd‖ ^ 2 ≤ c_high * ‖u.snd.snd‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _)
    linarith [hR_high, h1, h2, h3]

variable {T : ℕ} {n r : Fin T → ℕ} {m : ℕ}

/-- **Single-step weighted contraction (Equation (18))** (`\label{eq:local:contraction}`,
`local_convergence.tex:275-331`): whenever the Lemma 7 lower bound and Lemma 8 upper bound hold at
step $k = j + 1$,
$\|(Dx^{j+1}, z^{j+1}, \lambda^{j+1}) - (Dx^*, z^*, \lambda^*)\|_*^2 + \tau_z \|\Delta z^{j+1}\|^2 +
\|D \Delta x^{j+1}\|_R^2 \le \|(Dx^j, z^j, \lambda^j) - (Dx^*, z^*, \lambda^*)\|_*^2 +
\tau_z \|\Delta z^j\|^2$. -/
theorem BlockEqProblem.local_contraction_step (E : BlockEqProblem T n r m)
    {ρ θ τ_x τ_z : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hτz : 0 < τ_z)
    {seq : ℕ → BlockIterate T n m} (hseq : E.IsJacobiSeq ρ θ τ_x τ_z seq)
    {xStar : BlockVec n} {zStar lamStar : DualVec m}
    (hcoup_star : E.couplingMap xStar + zStar = E.b)
    {j : ℕ}
    (hlb : (∑ t : Fin T, E.f t (xStar t)) + (θ / 2) * ‖zStar‖ ^ 2 ≤
      (∑ t : Fin T, E.f t ((seq (j + 1)).x t)) + (θ / 2) * ‖(seq (j + 1)).z‖ ^ 2 +
        ⟪lamStar, E.primalPerturb (seq (j + 1))⟫_ℝ +
        (ρ / 4) * ‖E.primalPerturb (seq (j + 1))‖ ^ 2)
    (hub :
      let p_k := E.primalPerturb (seq (j + 1))
      let d_k := E.dualPerturb ρ θ τ_x τ_z seq (j + 1)
      (∑ t : Fin T, (E.f t ((seq (j + 1)).x t) - ⟪d_k.fst t, (seq (j + 1)).x t⟫_ℝ)) +
        (θ / 2) * ‖(seq (j + 1)).z‖ ^ 2 - ⟪d_k.snd, (seq (j + 1)).z⟫_ℝ +
        ⟪(seq (j + 1)).lam, p_k⟫_ℝ - (ρ / 4) * ‖p_k‖ ^ 2 ≤
      (∑ t : Fin T, (E.f t (xStar t) - ⟪d_k.fst t, xStar t⟫_ℝ)) +
        (θ / 2) * ‖zStar‖ ^ 2 - ⟪d_k.snd, zStar⟫_ℝ) :
    let uStar := E.condensedState xStar zStar lamStar
    let u_curr := E.condensedState (seq (j + 1)).x (seq (j + 1)).z (seq (j + 1)).lam
    let u_prev := E.condensedState (seq j).x (seq j).z (seq j).lam
    let dx := deltaX seq (j + 1)
    daggerNormSq T m ρ τ_x τ_z (u_curr - uStar) (deltaZ θ τ_z seq (j + 1)) +
      ⟪E.diagMap dx, weightedOpR T m ρ τ_x (E.diagMap dx)⟫_ℝ ≤
    daggerNormSq T m ρ τ_x τ_z (u_prev - uStar) (deltaZ θ τ_z seq j) := by
  intro uStar u_curr u_prev dx
  let p_k := E.primalPerturb (seq (j + 1))
  let d_k := E.dualPerturb ρ θ τ_x τ_z seq (j + 1)
  let dz := deltaZ θ τ_z seq (j + 1)
  let dz_prev := deltaZ θ τ_z seq j
  -- Combine `hlb` and `hub` to get `0 ≤ term_d + term_e + term_f`
  have hsum_f_curr : ∑ t : Fin T, (E.f t ((seq (j + 1)).x t) - ⟪d_k.fst t, (seq (j + 1)).x t⟫_ℝ) =
      (∑ t : Fin T, E.f t ((seq (j + 1)).x t)) -
        ∑ t : Fin T, ⟪d_k.fst t, (seq (j + 1)).x t⟫_ℝ := Finset.sum_sub_distrib _ _
  have hsum_f_star : ∑ t : Fin T, (E.f t (xStar t) - ⟪d_k.fst t, xStar t⟫_ℝ) =
      (∑ t : Fin T, E.f t (xStar t)) - ∑ t : Fin T, ⟪d_k.fst t, xStar t⟫_ℝ :=
    Finset.sum_sub_distrib _ _
  dsimp only at hub
  rw [hsum_f_curr, hsum_f_star] at hub
  let term_d : ℝ := ⟪lamStar - (seq (j + 1)).lam, p_k⟫_ℝ + (ρ / 2) * ‖p_k‖ ^ 2
  let term_e : ℝ := ⟪d_k.snd, (seq (j + 1)).z - zStar⟫_ℝ
  let term_f : ℝ := ∑ t : Fin T, ⟪d_k.fst t, (seq (j + 1)).x t - xStar t⟫_ℝ
  have hdef_sum : 0 ≤ term_d + term_e + term_f := by
    have hd_sub : ⟪lamStar, p_k⟫_ℝ - ⟪(seq (j + 1)).lam, p_k⟫_ℝ =
        ⟪lamStar - (seq (j + 1)).lam, p_k⟫_ℝ := (inner_sub_left _ _ _).symm
    have he_sub : ⟪d_k.snd, (seq (j + 1)).z⟫_ℝ - ⟪d_k.snd, zStar⟫_ℝ = term_e :=
      (inner_sub_right _ _ _).symm
    have hf_sub : (∑ t : Fin T, ⟪d_k.fst t, (seq (j + 1)).x t⟫_ℝ) -
          (∑ t : Fin T, ⟪d_k.fst t, xStar t⟫_ℝ) = term_f := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ (inner_sub_right _ _ _).symm
    dsimp only [term_d]
    linarith [hlb, hub, hd_sub, he_sub, hf_sub]
  -- Evaluate `2 * term_d`
  have hp_dlam : p_k = ρ⁻¹ • ((seq (j + 1)).lam - (seq j).lam) := by
    have hd : (seq (j + 1)).lam - (seq j).lam = ρ • p_k := by
      dsimp only [p_k]
      rw [(hseq.step j).lam_eq, BlockProblem.primalPerturb_apply]; abel
    rw [hd, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  have h2d : 2 * term_d =
      ρ⁻¹ * (‖(seq j).lam - lamStar‖ ^ 2 - ‖(seq (j + 1)).lam - lamStar‖ ^ 2) := by
    dsimp only [term_d]
    rw [hp_dlam, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, mul_pow]
    have hpol := two_inner_sub_eq_norm_sub_sq ((seq (j + 1)).lam) ((seq j).lam) lamStar
    rw [real_inner_comm (lamStar - (seq (j + 1)).lam),
      norm_sub_rev lamStar ((seq j).lam), norm_sub_rev lamStar ((seq (j + 1)).lam)] at hpol
    have hsq_r : 2 * ((ρ / 2) * (ρ⁻¹ ^ 2 * ‖(seq (j + 1)).lam - (seq j).lam‖ ^ 2)) =
        ρ⁻¹ * ‖(seq (j + 1)).lam - (seq j).lam‖ ^ 2 := by field_simp [hρ.ne']
    linear_combination ρ⁻¹ * hpol + hsq_r
  -- Evaluate `2 * term_e`
  have h2e : 2 * term_e =
      τ_z * (‖(seq j).z - zStar‖ ^ 2 - ‖(seq (j + 1)).z - zStar‖ ^ 2 - ‖dz‖ ^ 2) := by
    have hdsnd : d_k.snd = -(τ_z • ((seq (j + 1)).z - (seq j).z)) := by
      dsimp only [d_k]; rw [BlockProblem.dualPerturb_def]; simp [dualPerturbZ_apply]
    have hdz_eq : dz = (seq (j + 1)).z - (seq j).z := deltaZ_succ θ τ_z seq j
    dsimp only [term_e]
    rw [hdsnd, hdz_eq, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
    have hrev : -⟪(seq (j + 1)).z - (seq j).z, (seq (j + 1)).z - zStar⟫_ℝ =
        ⟪(seq (j + 1)).z - (seq j).z, zStar - (seq (j + 1)).z⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    have hpol := two_inner_sub_eq_norm_sub_sq ((seq (j + 1)).z) ((seq j).z) zStar
    rw [norm_sub_rev zStar ((seq j).z), norm_sub_rev zStar ((seq (j + 1)).z)] at hpol
    linear_combination τ_z * (2 * hrev + hpol)
  -- Split `term_f = f₁ + f₂` and evaluate `2 * f₁` and `2 * f₂`
  let f₁ : ℝ := ⟪E.diagMap dx, weightedOpR T m ρ τ_x (E.diagMap (xStar - (seq (j + 1)).x))⟫_ℝ
  let f₂ : ℝ := ρ * ⟪dz, E.couplingMap ((seq (j + 1)).x - xStar)⟫_ℝ
  have hf_split : term_f = f₁ + f₂ := by
    have hterm_t : ∀ t : Fin T,
        ⟪d_k.fst t, (seq (j + 1)).x t - xStar t⟫_ℝ =
          (ρ + τ_x) * ⟪(E.A t).toEuclideanLin (dx t),
              (E.A t).toEuclideanLin (xStar t - (seq (j + 1)).x t)⟫_ℝ -
            ρ * ⟪E.couplingMap dx,
              (E.A t).toEuclideanLin (xStar t - (seq (j + 1)).x t)⟫_ℝ +
            ρ * ⟪dz, (E.A t).toEuclideanLin ((seq (j + 1)).x t - xStar t)⟫_ℝ := fun t ↦ by
      have hdfst : d_k.fst t = E.dualPerturbX ρ τ_x t dx dz := rfl
      have hex_eq : E.couplingMapExcept t dx = E.couplingMap dx - (E.A t).toEuclideanLin (dx t) :=
        eq_sub_of_add_eq' (E.add_couplingMapExcept t dx)
      rw [hdfst, BlockProblem.dualPerturbX_apply, hex_eq, map_sub]
      simp only [inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        inner_adjointMulVec_left]
      have hneg_w : (E.A t).toEuclideanLin (xStar t - (seq (j + 1)).x t) =
          -(E.A t).toEuclideanLin ((seq (j + 1)).x t - xStar t) := by
        rw [← map_neg, neg_sub]
      rw [hneg_w, inner_neg_right, inner_neg_right]
      ring
    dsimp only [term_f, f₁, f₂]
    simp only [hterm_t, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← inner_sum]
    have hsum_neg : (∑ t : Fin T, (E.A t).toEuclideanLin (xStar t - (seq (j + 1)).x t)) =
        E.couplingMap (xStar - (seq (j + 1)).x) := by
      rw [BlockProblem.couplingMap_apply]; rfl
    have hsum_pos : (∑ t : Fin T, (E.A t).toEuclideanLin ((seq (j + 1)).x t - xStar t)) =
        E.couplingMap ((seq (j + 1)).x - xStar) := by
      rw [BlockProblem.couplingMap_apply]; rfl
    have hdiag_inner : ⟪E.diagMap dx, E.diagMap (xStar - (seq (j + 1)).x)⟫_ℝ =
        ∑ t : Fin T, ⟪(E.A t).toEuclideanLin (dx t),
          (E.A t).toEuclideanLin (xStar t - (seq (j + 1)).x t)⟫_ℝ := by
      rw [PiLp.inner_apply]; rfl
    have hsum_diag1 : (∑ t : Fin T, E.diagMap dx t) = E.couplingMap dx := by
      rw [BlockProblem.couplingMap_apply]; rfl
    have hsum_diag2 : (∑ t : Fin T, E.diagMap (xStar - (seq (j + 1)).x) t) =
        E.couplingMap (xStar - (seq (j + 1)).x) := by
      rw [BlockProblem.couplingMap_apply]; rfl
    rw [inner_weightedOpR, hdiag_inner, hsum_neg, hsum_pos, hsum_diag1, hsum_diag2]
  have h2f1 : 2 * f₁ =
      ⟪E.diagMap ((seq j).x - xStar), weightedOpR T m ρ τ_x (E.diagMap ((seq j).x - xStar))⟫_ℝ -
        ⟪E.diagMap ((seq (j + 1)).x - xStar),
          weightedOpR T m ρ τ_x (E.diagMap ((seq (j + 1)).x - xStar))⟫_ℝ -
        ⟪E.diagMap dx, weightedOpR T m ρ τ_x (E.diagMap dx)⟫_ℝ := by
    have hdx_diag : E.diagMap dx = E.diagMap (seq (j + 1)).x - E.diagMap (seq j).x := by
      simp [dx, deltaX_succ, map_sub]
    have hstar_diag : E.diagMap (xStar - (seq (j + 1)).x) =
        E.diagMap xStar - E.diagMap (seq (j + 1)).x := map_sub _ _ _
    dsimp only [f₁]
    rw [hdx_diag, hstar_diag, two_inner_weightedOpR_sub]
    have hrev : ∀ a b : BlockVec n,
        ⟪E.diagMap a - E.diagMap b, weightedOpR T m ρ τ_x (E.diagMap a - E.diagMap b)⟫_ℝ =
          ⟪E.diagMap (b - a), weightedOpR T m ρ τ_x (E.diagMap (b - a))⟫_ℝ := fun a b ↦ by
      have hn : E.diagMap a - E.diagMap b = -E.diagMap (b - a) := by rw [map_sub]; abel
      rw [hn, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    rw [hrev xStar (seq j).x, hrev xStar (seq (j + 1)).x]
  have h2f2 : 2 * f₂ ≤
      ρ * (‖(seq j).z - zStar‖ ^ 2 - ‖(seq (j + 1)).z - zStar‖ ^ 2) +
        τ_z * ‖dz_prev‖ ^ 2 := by
    have hdenom_ne : τ_z + ρ + θ ≠ 0 := by linarith
    have hcoup_diff : ρ • E.couplingMap ((seq (j + 1)).x - xStar) =
        deltaLam seq (j + 1) + ρ • (zStar - (seq (j + 1)).z) := by
      have hdlam : deltaLam seq (j + 1) =
          ρ • (E.couplingMap (seq (j + 1)).x + (seq (j + 1)).z - E.b) := by
        simp [deltaLam_succ, (hseq.step j).lam_eq]
      rw [hdlam, ← hcoup_star, map_sub]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hf2_eq : 2 * f₂ =
        2 * ⟪dz, deltaLam seq (j + 1)⟫_ℝ + ρ * (2 * ⟪dz, zStar - (seq (j + 1)).z⟫_ℝ) := by
      dsimp only [f₂]
      rw [← inner_smul_right, hcoup_diff, inner_add_right, inner_smul_right]
      ring
    have hdlam_eq := E.deltaLam_eq hτz.ne' hdenom_ne hseq (Nat.succ_pos j)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hdlam_eq
    have hpart1 : 2 * ⟪dz, deltaLam seq (j + 1)⟫_ℝ ≤
        (-2 * θ - τ_z) * ‖dz‖ ^ 2 + τ_z * ‖dz_prev‖ ^ 2 := by
      rw [hdlam_eq, inner_add_right, inner_neg_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      change 2 * (-((θ + τ_z) * ‖dz‖ ^ 2) + τ_z * ⟪dz, dz_prev⟫_ℝ) ≤ _
      have hcs : 2 * ⟪dz, dz_prev⟫_ℝ ≤ ‖dz‖ ^ 2 + ‖dz_prev‖ ^ 2 := by
        calc 2 * ⟪dz, dz_prev⟫_ℝ ≤ 2 * (‖dz‖ * ‖dz_prev‖) :=
              mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by norm_num)
          _ = 2 * ‖dz‖ * ‖dz_prev‖ := (mul_assoc _ _ _).symm
          _ ≤ ‖dz‖ ^ 2 + ‖dz_prev‖ ^ 2 := two_mul_le_add_sq ‖dz‖ ‖dz_prev‖
      have hmul : 2 * (τ_z * ⟪dz, dz_prev⟫_ℝ) ≤ τ_z * ‖dz‖ ^ 2 + τ_z * ‖dz_prev‖ ^ 2 := by
        calc 2 * (τ_z * ⟪dz, dz_prev⟫_ℝ) = τ_z * (2 * ⟪dz, dz_prev⟫_ℝ) := by ring
          _ ≤ τ_z * (‖dz‖ ^ 2 + ‖dz_prev‖ ^ 2) := mul_le_mul_of_nonneg_left hcs hτz.le
          _ = τ_z * ‖dz‖ ^ 2 + τ_z * ‖dz_prev‖ ^ 2 := by ring
      have halg1 : 2 * (-((θ + τ_z) * ‖dz‖ ^ 2) + τ_z * ⟪dz, dz_prev⟫_ℝ) -
            2 * (τ_z * ⟪dz, dz_prev⟫_ℝ) =
          ((-2 * θ - τ_z) * ‖dz‖ ^ 2 + τ_z * ‖dz_prev‖ ^ 2) -
            (τ_z * ‖dz‖ ^ 2 + τ_z * ‖dz_prev‖ ^ 2) := by ring
      linarith [hmul, halg1]
    have hpart2 : ρ * (2 * ⟪dz, zStar - (seq (j + 1)).z⟫_ℝ) =
        ρ * (‖(seq j).z - zStar‖ ^ 2 - ‖(seq (j + 1)).z - zStar‖ ^ 2 - ‖dz‖ ^ 2) := by
      have hdz_eq : dz = (seq (j + 1)).z - (seq j).z := deltaZ_succ θ τ_z seq j
      have hpol := two_inner_sub_eq_norm_sub_sq ((seq (j + 1)).z) ((seq j).z) zStar
      rw [norm_sub_rev zStar ((seq j).z), norm_sub_rev zStar ((seq (j + 1)).z), ← hdz_eq] at hpol
      rw [hpol]
    have hdrop : 0 ≤ (2 * θ + τ_z + ρ) * ‖dz‖ ^ 2 := by positivity
    have halg_f2 :
        2 * f₂ - 2 * ⟪dz, deltaLam seq (j + 1)⟫_ℝ +
          ((-2 * θ - τ_z) * ‖dz‖ ^ 2 + τ_z * ‖dz_prev‖ ^ 2) +
          (2 * θ + τ_z + ρ) * ‖dz‖ ^ 2 =
        ρ * (‖(seq j).z - zStar‖ ^ 2 - ‖(seq (j + 1)).z - zStar‖ ^ 2) +
          τ_z * ‖dz_prev‖ ^ 2 := by
      linear_combination hf2_eq + hpart2
    linarith [hpart1, hdrop, halg_f2]
  -- Assemble Equation (18)
  have hu_curr_parts : (u_curr - uStar).fst = E.diagMap ((seq (j + 1)).x - xStar) ∧
      (u_curr - uStar).snd.fst = (seq (j + 1)).z - zStar ∧
      (u_curr - uStar).snd.snd = (seq (j + 1)).lam - lamStar :=
    ⟨by simp [u_curr, uStar, BlockProblem.condensedState_def, map_sub], rfl, rfl⟩
  have hu_prev_parts : (u_prev - uStar).fst = E.diagMap ((seq j).x - xStar) ∧
      (u_prev - uStar).snd.fst = (seq j).z - zStar ∧
      (u_prev - uStar).snd.snd = (seq j).lam - lamStar :=
    ⟨by simp [u_prev, uStar, BlockProblem.condensedState_def, map_sub], rfl, rfl⟩
  change daggerNormSq T m ρ τ_x τ_z (u_curr - uStar) dz +
      ⟪E.diagMap dx, weightedOpR T m ρ τ_x (E.diagMap dx)⟫_ℝ ≤
    daggerNormSq T m ρ τ_x τ_z (u_prev - uStar) dz_prev
  dsimp only [daggerNormSq, starNormSq]
  rw [hu_curr_parts.1, hu_curr_parts.2.1, hu_curr_parts.2.2,
    hu_prev_parts.1, hu_prev_parts.2.1, hu_prev_parts.2.2]
  have halg :
      (⟪E.diagMap ((seq (j + 1)).x - xStar),
          weightedOpR T m ρ τ_x (E.diagMap ((seq (j + 1)).x - xStar))⟫_ℝ +
        (ρ + τ_z) * ‖(seq (j + 1)).z - zStar‖ ^ 2 +
        ρ⁻¹ * ‖(seq (j + 1)).lam - lamStar‖ ^ 2 + τ_z * ‖dz‖ ^ 2) +
        ⟪E.diagMap dx, weightedOpR T m ρ τ_x (E.diagMap dx)⟫_ℝ +
        2 * (term_d + term_e + term_f) - 2 * f₂ =
      (⟪E.diagMap ((seq j).x - xStar),
          weightedOpR T m ρ τ_x (E.diagMap ((seq j).x - xStar))⟫_ℝ +
        (ρ + τ_z) * ‖(seq j).z - zStar‖ ^ 2 +
        ρ⁻¹ * ‖(seq j).lam - lamStar‖ ^ 2 + τ_z * ‖dz_prev‖ ^ 2) -
        (ρ * (‖(seq j).z - zStar‖ ^ 2 - ‖(seq (j + 1)).z - zStar‖ ^ 2) +
          τ_z * ‖dz_prev‖ ^ 2) := by
    linear_combination 2 * hf_split + h2d + h2e + h2f1
  linarith [hdef_sum, h2f2, halg]

end ContractionStep

/-! ### 2. Proposition 3: Local Convergence to Penalized Local Minimizer -/

section LocalConvergenceProposition

variable {T : ℕ} {n r : Fin T → ℕ} {m : ℕ}

/-- **Proposition 3: Local convergence to $(x^*, z^*, \lambda^*, 0)$**
(`\label{prop:local_convergence}`, `local_convergence.tex:264-270`): under Assumptions (A1)–(A9),
for any $\theta > 0$, there exists $\bar\rho > 0$ such that for all $\rho > \bar\rho$ and
$\tau_x, \tau_z > 0$ satisfying $\eta_x > 0$ and $\eta_z > 0$, there exists $\varepsilon' > 0$
such that every Algorithm 1 sequence `seq` satisfying (A8)–(A9), $\lambda^0 = -\theta z^0$, and
$\|(Dx^0, z^0, \lambda^0) - (Dx^*, z^*, \lambda^*)\| < \varepsilon'$ satisfies monotonic
Q-sublinear contraction in $\|\cdot\|_\dagger$ for all $k \ge 1$ and converges
$(x^k, z^k, \lambda^k, \Delta z^k) \to (x^*, z^*, \lambda^*, 0)$ as $k \to \infty$. -/
theorem BlockEqProblem.local_convergence_prop (E : BlockEqProblem T n r m)
    (hP : E.HasStandingAssumptions) (hEq : E.HasEqualityConstraints)
    {θ : ℝ} (hθ : 0 < θ)
    {xStar : BlockVec n} {zStar : DualVec m} {muStar : BlockEqMult r} {lamStar : DualVec m}
    (hA6 : E.HasPenalizedLICQ θ xStar zStar)
    (hA7 : E.HasPenalizedSSOSC θ xStar zStar muStar lamStar) :
    ∃ ρ_bar > 0, ∀ ρ > ρ_bar, ∀ τ_x > 0, ∀ τ_z > 0,
      0 < etaX T ρ τ_x → 0 < etaZ θ ρ τ_z →
      ∃ ε' > 0, ∀ (seq : ℕ → BlockIterate T n m),
        E.IsJacobiSeq ρ θ τ_x τ_z seq →
        E.HasSubproblemLICQ seq →
        E.HasRegularSubproblemSelection ρ τ_x xStar seq →
        (seq 0).lam = -(θ • (seq 0).z) →
        ‖E.condensedState (seq 0).x (seq 0).z (seq 0).lam -
          E.condensedState xStar zStar lamStar‖ < ε' →
        let uStar := E.condensedState xStar zStar lamStar
        (∀ j : ℕ,
          daggerNormSq T m ρ τ_x τ_z
              (E.condensedState (seq (j + 1)).x (seq (j + 1)).z (seq (j + 1)).lam - uStar)
              (deltaZ θ τ_z seq (j + 1)) +
            ⟪E.diagMap (deltaX seq (j + 1)),
              weightedOpR T m ρ τ_x (E.diagMap (deltaX seq (j + 1)))⟫_ℝ ≤
          daggerNormSq T m ρ τ_x τ_z
            (E.condensedState (seq j).x (seq j).z (seq j).lam - uStar)
            (deltaZ θ τ_z seq j)) ∧
        (∀ j : ℕ,
          daggerNorm T m ρ τ_x τ_z
            (E.condensedState (seq (j + 1)).x (seq (j + 1)).z (seq (j + 1)).lam - uStar)
            (deltaZ θ τ_z seq (j + 1)) ≤
          daggerNorm T m ρ τ_x τ_z
            (E.condensedState (seq j).x (seq j).z (seq j).lam - uStar)
            (deltaZ θ τ_z seq j)) ∧
        Tendsto (fun k ↦ (seq k).x) atTop (𝓝 xStar) ∧
        Tendsto (fun k ↦ (seq k).z) atTop (𝓝 zStar) ∧
        Tendsto (fun k ↦ (seq k).lam) atTop (𝓝 lamStar) ∧
        Tendsto (deltaZ θ τ_z seq) atTop (𝓝 0) := by
  have hf := hP.contDiff_f
  obtain ⟨ε₁, ε₂, r_opt, hε₁, hε₂, hr_opt, xHat, zHat, muHat, lamHat,
      hcd_x, hcd_z, _, hcd_lam, hxHat0, hzHat0, _, hlamHat0, hprops_sens, huniq_sens⟩ :=
    E.exists_perturbed_nlp_sensitivity hf hEq hA6 hA7
  obtain ⟨ρ₁, ε₃, hρ₁, hε₃, hlb_lem7⟩ :=
    E.exists_augmented_lower_bound hf hEq hA6 hA7
  obtain ⟨ρ₂, ε₄, hρ₂, hε₄, hε₄_le, hub_lem8⟩ :=
    E.exists_perturbed_upper_bound hf hEq ⟨hA6.1, hA6.2.1⟩ hε₁ hr_opt
      hcd_x hcd_z hcd_lam (fun pd hpd ↦ ⟨(hprops_sens pd hpd).2.1, (hprops_sens pd hpd).2.2.2.2.1⟩)
  obtain ⟨ρ₃, hρ₃, hsub_lem9⟩ :=
    E.exists_subproblem_sensitivity hf hEq hA6 hA7
  let ρ_bar : ℝ := max ρ₁ (max ρ₂ ρ₃)
  refine ⟨ρ_bar, lt_max_of_lt_left hρ₁, fun ρ hρ_bar τ_x hτx τ_z hτz hηx hηz ↦ ?_⟩
  have hρ₁_lt : ρ₁ < ρ := lt_of_le_of_lt (le_max_left _ _) hρ_bar
  have hρ₂_lt : ρ₂ < ρ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hρ_bar
  have hρ₃_lt : ρ₃ < ρ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hρ_bar
  have hρ : 0 < ρ := lt_trans hρ₁ hρ₁_lt
  have hdenom_pos : 0 < τ_z + ρ + θ := by positivity
  -- Choose `r_pd > 0` so that `‖x_{j+1} - x*‖, ‖z_{j+1} - z*‖, ‖u_j - u*‖ < r_pd` implies
  -- `‖(p^{j+1}, d^{j+1})‖ < ε₄` BEFORE applying Eq. (18) at step `j + 1`.
  let sumNormA : ℝ := ∑ t : Fin T, ‖E.A t‖
  let K_pd : ℝ := (‖E.couplingMap‖ + 1) +
    ((ρ * ((T : ℝ) + 1) + τ_x) * sumNormA + τ_z + 1) * (‖E.diagMap‖ + 2) + 1
  have hK_pd_pos : 0 < K_pd := by
    have : 0 ≤ sumNormA := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [K_pd]; positivity
  let r_pd : ℝ := ε₄ / (2 * K_pd)
  have hr_pd : 0 < r_pd := div_pos hε₄ (by positivity)
  let ε_out : ℝ := min (min ε₂ (ε₃ / 2)) r_pd
  have hε_out : 0 < ε_out := lt_min (lt_min hε₂ (half_pos hε₃)) hr_pd
  obtain ⟨ε₅, hε₅, hstep_sens⟩ := hsub_lem9 ρ hρ₃_lt τ_x hτx τ_z hτz hdenom_pos ε_out hε_out
  let δ_safe : ℝ := min ε₅ r_pd
  have hδ_safe : 0 < δ_safe := lt_min hε₅ hr_pd
  let c_low : ℝ := min (4 * etaX T ρ τ_x) (min (ρ + τ_z) ρ⁻¹)
  let c_high : ℝ := max (ρ + τ_x) (max (ρ + τ_z) ρ⁻¹)
  have hc_low_pos : 0 < c_low := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hc_high_pos : 0 < c_high := lt_of_lt_of_le (by positivity) (le_max_left (ρ + τ_x) _)
  let ε' : ℝ := Real.sqrt (c_low / c_high) * δ_safe
  have hε'_pos : 0 < ε' := mul_pos (Real.sqrt_pos.2 (div_pos hc_low_pos hc_high_pos)) hδ_safe
  refine ⟨ε', hε'_pos, fun seq hseq hA8 hA9 hlam0 hu0_lt ↦ ?_⟩
  intro uStar
  let u : ℕ → CondensedVec T m := fun k ↦ E.condensedState (seq k).x (seq k).z (seq k).lam
  have hdz0 : deltaZ θ τ_z seq 0 = 0 := by
    simp [deltaZ_zero, hlam0]
  have hdagg0_lt : daggerNormSq T m ρ τ_x τ_z (u 0 - uStar) (deltaZ θ τ_z seq 0) <
      c_low * δ_safe ^ 2 := by
    have h0_eq : daggerNormSq T m ρ τ_x τ_z (u 0 - uStar) (deltaZ θ τ_z seq 0) =
        starNormSq T m ρ τ_x τ_z (u 0 - uStar) := by
      simp [daggerNormSq, hdz0]
    rw [h0_eq]
    have hhigh := (starNormSq_bounds hP.one_le_blocks τ_x τ_z hρ (u 0 - uStar)).2
    have hsq_lt : ‖u 0 - uStar‖ ^ 2 < ε' ^ 2 := by
      have := mul_self_lt_mul_self (norm_nonneg _) hu0_lt; simpa [sq] using this
    have hε'_sq : c_high * ε' ^ 2 = c_low * δ_safe ^ 2 := by
      dsimp only [ε']
      rw [mul_pow, Real.sq_sqrt (div_nonneg hc_low_pos.le hc_high_pos.le)]
      field_simp [hc_high_pos.ne']
    linarith [mul_lt_mul_of_pos_left hsq_lt hc_high_pos, hhigh, hε'_sq]
  -- Extract unique subproblem multiplier sequence `μ_seq : ℕ → BlockEqMult r` for `k ≥ 1`
  let μ_seq : ℕ → BlockEqMult r := fun k ↦
    if hk : 1 ≤ k then
      WithLp.toLp 2 fun t ↦ (E.existsUnique_subproblem_mult hf hEq hseq hA8 hk t).choose
    else muStar
  have hμ_kkt : ∀ j : ℕ, ∀ t : Fin T,
      gradient (E.f t) ((seq (j + 1)).x t) +
        cGradMul (E.c t) ((seq (j + 1)).x t) (μ_seq (j + 1) t) +
        adjointMulVec (E.A t) (seq (j + 1)).lam -
        E.dualPerturbX ρ τ_x t (deltaX seq (j + 1)) (deltaZ θ τ_z seq (j + 1)) = 0 := by
    intro j t
    have hk1 : 1 ≤ j + 1 := Nat.succ_pos j
    have hμ_t : μ_seq (j + 1) t =
        (E.existsUnique_subproblem_mult hf hEq hseq hA8 hk1 t).choose := by
      dsimp only [μ_seq]; rw [dite_eq_left hk1]
    rw [hμ_t]
    exact (E.existsUnique_subproblem_mult hf hEq hseq hA8 hk1 t).choose_spec.1
  -- Helper: whenever `‖u j - uStar‖ < δ_safe`, step `j + 1` stays in `ε_out` and `B_{ε₄}(0)`
  -- and satisfies Equation (18)!
  have hstep_from_ball : ∀ j : ℕ, ‖u j - uStar‖ < δ_safe →
      (‖(seq (j + 1)).x - xStar‖ < ε₂ ∧ ‖(seq (j + 1)).z - zStar‖ < ε₂ ∧
        ‖μ_seq (j + 1) - muStar‖ < ε₂ ∧ ‖(seq (j + 1)).lam - lamStar‖ < ε₂ ∧
        E.perturbParam ρ θ τ_x τ_z seq (j + 1) ∈ Metric.ball (0 : PerturbParamVec n m) ε₄) ∧
      daggerNormSq T m ρ τ_x τ_z (u (j + 1) - uStar) (deltaZ θ τ_z seq (j + 1)) +
        ⟪E.diagMap (deltaX seq (j + 1)),
          weightedOpR T m ρ τ_x (E.diagMap (deltaX seq (j + 1)))⟫_ℝ ≤
      daggerNormSq T m ρ τ_x τ_z (u j - uStar) (deltaZ θ τ_z seq j) := by
    intro j huj_safe
    have huj_ε₅ : ‖u j - uStar‖ < ε₅ := lt_of_lt_of_le huj_safe (min_le_left _ _)
    have huj_r : ‖u j - uStar‖ < r_pd := lt_of_lt_of_le huj_safe (min_le_right _ _)
    obtain ⟨hx_out, hz_out, hmu_out, hlam_out⟩ :=
      hstep_sens seq hseq hA8 hA9 j (μ_seq (j + 1)) (hμ_kkt j) huj_ε₅
    have hε2_le : ε_out ≤ ε₂ := (min_le_left _ _).trans (min_le_left _ _)
    have hε3_le : ε_out ≤ ε₃ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hr_le : ε_out ≤ r_pd := min_le_right _ _
    have hx_ε₂ : ‖(seq (j + 1)).x - xStar‖ < ε₂ := lt_of_lt_of_le hx_out hε2_le
    have hz_ε₂ : ‖(seq (j + 1)).z - zStar‖ < ε₂ := lt_of_lt_of_le hz_out hε2_le
    have hmu_ε₂ : ‖μ_seq (j + 1) - muStar‖ < ε₂ := lt_of_lt_of_le hmu_out hε2_le
    have hlam_ε₂ : ‖(seq (j + 1)).lam - lamStar‖ < ε₂ := lt_of_lt_of_le hlam_out hε2_le
    have hx_r : ‖(seq (j + 1)).x - xStar‖ < r_pd := lt_of_lt_of_le hx_out hr_le
    have hz_r : ‖(seq (j + 1)).z - zStar‖ < r_pd := lt_of_lt_of_le hz_out hr_le
    -- Verify `E.perturbParam ... (j + 1) ∈ Metric.ball 0 ε₄`
    have hpd_ε₄ : E.perturbParam ρ θ τ_x τ_z seq (j + 1) ∈
        Metric.ball (0 : PerturbParamVec n m) ε₄ := by
      rw [Metric.mem_ball, dist_zero_right]
      let p_k := E.primalPerturb (seq (j + 1))
      let d_k := E.dualPerturb ρ θ τ_x τ_z seq (j + 1)
      have hp_le : ‖p_k‖ ≤ (‖E.couplingMap‖ + 1) * r_pd := by
        have hp_eq : p_k = E.couplingMap ((seq (j + 1)).x - xStar) + ((seq (j + 1)).z - zStar) := by
          dsimp only [p_k]
          rw [BlockProblem.primalPerturb_apply, ← hA6.2.1, map_sub]; abel
        rw [hp_eq, add_one_mul]
        have h1 : ‖E.couplingMap ((seq (j + 1)).x - xStar)‖ ≤ ‖E.couplingMap‖ * r_pd :=
          (E.couplingMap.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hx_r.le (norm_nonneg _))
        linarith [norm_add_le (E.couplingMap ((seq (j + 1)).x - xStar))
          ((seq (j + 1)).z - zStar), h1, hz_r.le]
      have hdz_le : ‖deltaZ θ τ_z seq (j + 1)‖ ≤ 2 * r_pd := by
        have huj_z : ‖(seq j).z - zStar‖ ≤ r_pd := by
          have hsq : ‖(seq j).z - zStar‖ ^ 2 ≤ ‖u j - uStar‖ ^ 2 := by
            have hn := E.norm_condensedState_sub_sq (seq j).x xStar (seq j).z zStar
              (seq j).lam lamStar
            linarith [hn, sq_nonneg ‖E.diagMap ((seq j).x - xStar)‖,
              sq_nonneg ‖(seq j).lam - lamStar‖]
          exact ((abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2).trans huj_r.le
        have hsp : deltaZ θ τ_z seq (j + 1) =
            ((seq (j + 1)).z - zStar) - ((seq j).z - zStar) := by rw [deltaZ_succ]; abel
        rw [hsp]
        linarith [norm_sub_le ((seq (j + 1)).z - zStar) ((seq j).z - zStar), hz_r.le, huj_z]
      have hdx_le : ‖E.diagMap (deltaX seq (j + 1))‖ ≤ (‖E.diagMap‖ + 1) * r_pd := by
        have huj_dx : ‖(u j - uStar).fst‖ ≤ r_pd := by
          have hsq : ‖(u j - uStar).fst‖ ^ 2 ≤ ‖u j - uStar‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖(u j - uStar).snd‖]
          exact ((abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2).trans huj_r.le
        have hsp : E.diagMap (deltaX seq (j + 1)) =
            E.diagMap ((seq (j + 1)).x - xStar) - (u j - uStar).fst := by
          ext t; simp [deltaX_succ, u, uStar, BlockProblem.condensedState_def, map_sub]
        rw [hsp, add_one_mul]
        have h1 : ‖E.diagMap ((seq (j + 1)).x - xStar)‖ ≤ ‖E.diagMap‖ * r_pd :=
          (E.diagMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx_r.le (norm_nonneg _))
        linarith [norm_sub_le (E.diagMap ((seq (j + 1)).x - xStar)) (u j - uStar).fst, h1, huj_dx]
      have hdk_le : ‖d_k‖ ≤
          ((ρ * ((T : ℝ) + 1) + τ_x) * sumNormA + τ_z) * (‖E.diagMap‖ + 2) * r_pd := by
        let M_step := (‖E.diagMap‖ + 2) * r_pd
        have hM_nn : 0 ≤ M_step := by positivity
        have hdx_M : ‖E.diagMap (deltaX seq (j + 1))‖ ≤ M_step := by
          have hstep_eq : M_step = (‖E.diagMap‖ + 1) * r_pd + r_pd := by dsimp [M_step]; ring
          linarith [hdx_le, hr_pd, hstep_eq]
        have hdz_M : ‖deltaZ θ τ_z seq (j + 1)‖ ≤ M_step := by
          dsimp only [M_step]; rw [add_mul]
          linarith [hdz_le, mul_nonneg (norm_nonneg E.diagMap) hr_pd.le]
        have hdfst_t : ∀ t : Fin T,
            ‖d_k.fst t‖ ≤ (ρ * ((T : ℝ) + 1) + τ_x) * ‖E.A t‖ * M_step := fun t ↦ by
          change ‖E.dualPerturbX ρ τ_x t (deltaX seq (j + 1)) (deltaZ θ τ_z seq (j + 1))‖ ≤ _
          rw [BlockProblem.dualPerturbX_apply]
          have hex_le : ‖E.couplingMapExcept t (deltaX seq (j + 1))‖ ≤ (T : ℝ) * M_step := by
            rw [BlockProblem.couplingMapExcept_apply]
            calc ‖∑ s ∈ Finset.univ.erase t, (E.A s).toEuclideanLin (deltaX seq (j + 1) s)‖
                ≤ ∑ s ∈ Finset.univ.erase t, ‖E.diagMap (deltaX seq (j + 1)) s‖ := norm_sum_le _ _
              _ ≤ ∑ _s ∈ Finset.univ.erase t, M_step :=
                  Finset.sum_le_sum fun s _ ↦
                    (PiLp.norm_apply_le (E.diagMap (deltaX seq (j + 1))) s).trans hdx_M
              _ ≤ (T : ℝ) * M_step := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right
                    (Nat.cast_le.2 ((Finset.card_erase_le).trans (by simp))) hM_nn
          have hAt_le : ‖(E.A t).toEuclideanLin (deltaX seq (j + 1) t)‖ ≤ M_step :=
            (PiLp.norm_apply_le (E.diagMap (deltaX seq (j + 1))) t).trans hdx_M
          have hn1 : ‖ρ • adjointMulVec (E.A t) (E.couplingMapExcept t (deltaX seq (j + 1)))‖ ≤
              ρ * (‖E.A t‖ * ((T : ℝ) * M_step)) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
            exact mul_le_mul_of_nonneg_left
              ((norm_adjointMulVec_le (E.A t) _).trans
                (mul_le_mul_of_nonneg_left hex_le (norm_nonneg _))) hρ.le
          have hn2 : ‖ρ • adjointMulVec (E.A t) (deltaZ θ τ_z seq (j + 1))‖ ≤
              ρ * (‖E.A t‖ * M_step) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
            exact mul_le_mul_of_nonneg_left
              ((norm_adjointMulVec_le (E.A t) _).trans
                (mul_le_mul_of_nonneg_left hdz_M (norm_nonneg _))) hρ.le
          have hn3 : ‖τ_x • adjointMulVec (E.A t)
                ((E.A t).toEuclideanLin (deltaX seq (j + 1) t))‖ ≤
              τ_x * (‖E.A t‖ * M_step) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτx]
            exact mul_le_mul_of_nonneg_left
              ((norm_adjointMulVec_le (E.A t) _).trans
                (mul_le_mul_of_nonneg_left hAt_le (norm_nonneg _))) hτx.le
          calc ‖ρ • adjointMulVec (E.A t) (E.couplingMapExcept t (deltaX seq (j + 1))) +
                  ρ • adjointMulVec (E.A t) (deltaZ θ τ_z seq (j + 1)) -
                  τ_x • adjointMulVec (E.A t) ((E.A t).toEuclideanLin (deltaX seq (j + 1) t))‖
              ≤ (‖ρ • adjointMulVec (E.A t) (E.couplingMapExcept t (deltaX seq (j + 1)))‖ +
                  ‖ρ • adjointMulVec (E.A t) (deltaZ θ τ_z seq (j + 1))‖) +
                  ‖τ_x • adjointMulVec (E.A t) ((E.A t).toEuclideanLin (deltaX seq (j + 1) t))‖ :=
                (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
            _ ≤ (ρ * (‖E.A t‖ * ((T : ℝ) * M_step)) + ρ * (‖E.A t‖ * M_step)) +
                  τ_x * (‖E.A t‖ * M_step) :=
                add_le_add (add_le_add hn1 hn2) hn3
            _ = (ρ * ((T : ℝ) + 1) + τ_x) * ‖E.A t‖ * M_step := by ring
        have hdfst_norm : ‖d_k.fst‖ ≤ (ρ * ((T : ℝ) + 1) + τ_x) * sumNormA * M_step := by
          have hsq : ‖d_k.fst‖ ^ 2 ≤ ((ρ * ((T : ℝ) + 1) + τ_x) * sumNormA * M_step) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            calc ∑ t : Fin T, ‖d_k.fst t‖ ^ 2
                ≤ ∑ t : Fin T, ((ρ * ((T : ℝ) + 1) + τ_x) * ‖E.A t‖ * M_step) ^ 2 :=
                  Finset.sum_le_sum fun t _ ↦ by
                    simpa [sq] using mul_self_le_mul_self (norm_nonneg _) (hdfst_t t)
              _ = ((ρ * ((T : ℝ) + 1) + τ_x) * M_step) ^ 2 * ∑ t : Fin T, ‖E.A t‖ ^ 2 := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun t _ ↦ by ring
              _ ≤ ((ρ * ((T : ℝ) + 1) + τ_x) * M_step) ^ 2 * sumNormA ^ 2 := by
                  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                  exact Finset.sum_sq_le_sq_sum_of_nonneg fun t _ ↦ norm_nonneg (E.A t)
              _ = ((ρ * ((T : ℝ) + 1) + τ_x) * sumNormA * M_step) ^ 2 := by ring
          have hnn_rhs : 0 ≤ (ρ * ((T : ℝ) + 1) + τ_x) * sumNormA * M_step := by
            have : 0 ≤ sumNormA := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
            positivity
          exact (abs_le_of_sq_le_sq' hsq hnn_rhs).2
        have hdsnd_norm : ‖d_k.snd‖ ≤ τ_z * M_step := by
          change ‖dualPerturbZ τ_z (deltaZ θ τ_z seq (j + 1))‖ ≤ _
          rw [dualPerturbZ_apply, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hτz]
          exact mul_le_mul_of_nonneg_left hdz_M hτz.le
        have hdk_tri : ‖d_k‖ ≤ ‖d_k.fst‖ + ‖d_k.snd‖ := by
          have hsq : ‖d_k‖ ^ 2 ≤ (‖d_k.fst‖ + ‖d_k.snd‖) ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2, add_sq]
            linarith [mul_nonneg (norm_nonneg d_k.fst) (norm_nonneg d_k.snd)]
          exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
        calc ‖d_k‖
            ≤ ‖d_k.fst‖ + ‖d_k.snd‖ := hdk_tri
          _ ≤ (ρ * ((T : ℝ) + 1) + τ_x) * sumNormA * M_step + τ_z * M_step :=
              add_le_add hdfst_norm hdsnd_norm
          _ = ((ρ * ((T : ℝ) + 1) + τ_x) * sumNormA + τ_z) * (‖E.diagMap‖ + 2) * r_pd := by
              dsimp [M_step]; ring
      have hpd_tri : ‖E.perturbParam ρ θ τ_x τ_z seq (j + 1)‖ ≤ ‖p_k‖ + ‖d_k‖ := by
        have hsq : ‖E.perturbParam ρ θ τ_x τ_z seq (j + 1)‖ ^ 2 ≤ (‖p_k‖ + ‖d_k‖) ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          change ‖p_k‖ ^ 2 + ‖d_k‖ ^ 2 ≤ _
          rw [add_sq]
          linarith [mul_nonneg (norm_nonneg p_k) (norm_nonneg d_k)]
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
      have hrem_nn : 0 ≤ (‖E.diagMap‖ + 3) * r_pd := by positivity
      have halg_K : K_pd * r_pd =
          (‖E.couplingMap‖ + 1) * r_pd +
            ((ρ * ((T : ℝ) + 1) + τ_x) * sumNormA + τ_z) * (‖E.diagMap‖ + 2) * r_pd +
            (‖E.diagMap‖ + 3) * r_pd := by dsimp [K_pd]; ring
      calc ‖E.perturbParam ρ θ τ_x τ_z seq (j + 1)‖
          ≤ K_pd * r_pd := by linarith [hpd_tri, hp_le, hdk_le, hrem_nn, halg_K]
        _ = ε₄ / 2 := by dsimp [r_pd]; field_simp [hK_pd_pos.ne']
        _ < ε₄ := half_lt_self hε₄
    -- Apply Lemma 7 and Lemma 8 at step `j + 1`, then invoke `local_contraction_step`
    have hxz_ε₃ : WithLp.toLp 2 ((seq (j + 1)).x, (seq (j + 1)).z) ∈
        Metric.ball (WithLp.toLp 2 (xStar, zStar)) ε₃ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖WithLp.toLp 2 ((seq (j + 1)).x, (seq (j + 1)).z) -
            WithLp.toLp 2 (xStar, zStar)‖ ^ 2 < ε₃ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have hx2 : ‖(seq (j + 1)).x - xStar‖ ^ 2 ≤ (ε₃ / 2) ^ 2 := by
          have h := (lt_of_lt_of_le hx_out hε3_le).le
          simpa [sq] using mul_self_le_mul_self (norm_nonneg _) h
        have hz2 : ‖(seq (j + 1)).z - zStar‖ ^ 2 ≤ (ε₃ / 2) ^ 2 := by
          have h := (lt_of_lt_of_le hz_out hε3_le).le
          simpa [sq] using mul_self_le_mul_self (norm_nonneg _) h
        change ‖(seq (j + 1)).x - xStar‖ ^ 2 + ‖(seq (j + 1)).z - zStar‖ ^ 2 < ε₃ ^ 2
        have hhalf_eq : ε₃ ^ 2 - ((ε₃ / 2) ^ 2 + (ε₃ / 2) ^ 2) = ε₃ ^ 2 / 2 := by ring
        have hpos_half : 0 < ε₃ ^ 2 / 2 := half_pos (sq_pos_of_pos hε₃)
        linarith [hx2, hz2, hhalf_eq, hpos_half]
      by_contra! hge
      exact not_le_of_gt hsq (by simpa [sq] using mul_self_le_mul_self hε₃.le hge)
    have hlb_step := hlb_lem7 ρ hρ₁_lt ((seq (j + 1)).x) ((seq (j + 1)).z)
      (hseq.mem_X (j + 1)) hxz_ε₃
    have hub_step := E.perturbed_upper_bound_at_iterate hf hEq hτz.ne' hdenom_pos.ne' hseq
      hε₄_le huniq_sens (hub_lem8 ρ hρ₂_lt) (hμ_kkt j)
      hpd_ε₄ hx_ε₂ hz_ε₂ hmu_ε₂ hlam_ε₂
    have hcontract := E.local_contraction_step hρ hθ hτz hseq hA6.2.1 hlb_step hub_step
    exact ⟨⟨hx_ε₂, hz_ε₂, hmu_ε₂, hlam_ε₂, hpd_ε₄⟩, hcontract⟩
  -- Strong induction: `daggerNormSq (u k - uStar) (dz k) ≤ daggerNormSq (u 0 - uStar) (dz 0)`
  have hind : ∀ k : ℕ,
      daggerNormSq T m ρ τ_x τ_z (u k - uStar) (deltaZ θ τ_z seq k) ≤
        daggerNormSq T m ρ τ_x τ_z (u 0 - uStar) (deltaZ θ τ_z seq 0) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ j ih =>
        have huj_safe : ‖u j - uStar‖ < δ_safe := by
          have hlow := (starNormSq_bounds hP.one_le_blocks τ_x τ_z hρ (u j - uStar)).1
          have hle_dagg : starNormSq T m ρ τ_x τ_z (u j - uStar) ≤
              daggerNormSq T m ρ τ_x τ_z (u j - uStar) (deltaZ θ τ_z seq j) :=
            le_add_of_nonneg_right (mul_nonneg hτz.le (sq_nonneg _))
          have hlt_sq : c_low * ‖u j - uStar‖ ^ 2 < c_low * δ_safe ^ 2 :=
            lt_of_le_of_lt (hlow.trans (hle_dagg.trans ih)) hdagg0_lt
          have hsq : ‖u j - uStar‖ ^ 2 < δ_safe ^ 2 := lt_of_mul_lt_mul_left hlt_sq hc_low_pos.le
          by_contra! hge
          exact not_le_of_gt hsq (by simpa [sq] using mul_self_le_mul_self hδ_safe.le hge)
        have hstep := (hstep_from_ball j huj_safe).2
        have hR_nn : 0 ≤ ⟪E.diagMap (deltaX seq (j + 1)),
            weightedOpR T m ρ τ_x (E.diagMap (deltaX seq (j + 1)))⟫_ℝ := by
          have hb := inner_weightedOpR_bounds (τ_x := τ_x) hP.one_le_blocks hρ.le
            (E.diagMap (deltaX seq (j + 1)))
          exact (mul_nonneg (by positivity) (sq_nonneg _)).trans (hb.1.trans hb.2.1)
        linarith [hstep, hR_nn, ih]
  -- Deduce `‖u j - uStar‖ < δ_safe` and contraction for EVERY `j : ℕ`
  have hall_safe : ∀ j : ℕ, ‖u j - uStar‖ < δ_safe := fun j ↦ by
    have hlow := (starNormSq_bounds hP.one_le_blocks τ_x τ_z hρ (u j - uStar)).1
    have hle_dagg : starNormSq T m ρ τ_x τ_z (u j - uStar) ≤
        daggerNormSq T m ρ τ_x τ_z (u j - uStar) (deltaZ θ τ_z seq j) :=
      le_add_of_nonneg_right (mul_nonneg hτz.le (sq_nonneg _))
    have hsq : ‖u j - uStar‖ ^ 2 < δ_safe ^ 2 :=
      lt_of_mul_lt_mul_left (lt_of_le_of_lt (hlow.trans (hle_dagg.trans (hind j))) hdagg0_lt)
        hc_low_pos.le
    by_contra! hge
    exact not_le_of_gt hsq (by simpa [sq] using mul_self_le_mul_self hδ_safe.le hge)
  have hcontract_all : ∀ j : ℕ,
      daggerNormSq T m ρ τ_x τ_z (u (j + 1) - uStar) (deltaZ θ τ_z seq (j + 1)) +
        ⟪E.diagMap (deltaX seq (j + 1)),
          weightedOpR T m ρ τ_x (E.diagMap (deltaX seq (j + 1)))⟫_ℝ ≤
      daggerNormSq T m ρ τ_x τ_z (u j - uStar) (deltaZ θ τ_z seq j) :=
    fun j ↦ (hstep_from_ball j (hall_safe j)).2
  have hdagg_mono : ∀ j : ℕ,
      daggerNorm T m ρ τ_x τ_z (u (j + 1) - uStar) (deltaZ θ τ_z seq (j + 1)) ≤
        daggerNorm T m ρ τ_x τ_z (u j - uStar) (deltaZ θ τ_z seq j) := fun j ↦ by
    apply Real.sqrt_le_sqrt
    have hR_nn : 0 ≤ ⟪E.diagMap (deltaX seq (j + 1)),
        weightedOpR T m ρ τ_x (E.diagMap (deltaX seq (j + 1)))⟫_ℝ := by
      have hb := inner_weightedOpR_bounds (τ_x := τ_x) hP.one_le_blocks hρ.le
        (E.diagMap (deltaX seq (j + 1)))
      exact (mul_nonneg (by positivity) (sq_nonneg _)).trans (hb.1.trans hb.2.1)
    linarith [hcontract_all j, hR_nn]
  -- Deduce convergence via Lemma 6 + Lemma 10 + continuity of `(xHat, zHat, lamHat)` at `0`
  obtain ⟨hdz_lim, _, _, _, hpd_lim⟩ :=
    E.tendsto_perturbations_zero hP hρ hθ hτx.le hτz hηx hηz hseq
  have heq_hat_succ : ∀ j : ℕ,
      let pd := E.perturbParam ρ θ τ_x τ_z seq (j + 1)
      (seq (j + 1)).x = xHat pd ∧ (seq (j + 1)).z = zHat pd ∧
        (seq (j + 1)).lam = lamHat pd := by
    intro j
    obtain ⟨hx2, hz2, hmu2, hlam2, hpd4⟩ := (hstep_from_ball j (hall_safe j)).1
    obtain ⟨hx_e, hz_e, _, hlam_e⟩ := E.iterates_eq_perturbed_sensitivity hf hEq hτz.ne'
      hdenom_pos.ne' hseq huniq_sens (hμ_kkt j)
      (Metric.ball_subset_ball hε₄_le hpd4) hx2 hz2 hmu2 hlam2
    exact ⟨hx_e.symm, hz_e.symm, hlam_e.symm⟩
  have hpd_succ_lim : Tendsto (fun j ↦ E.perturbParam ρ θ τ_x τ_z seq (j + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 hpd_lim
  have hx_lim : Tendsto (fun k ↦ (seq k).x) atTop (𝓝 xStar) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hcont : ContinuousAt xHat 0 :=
      (hcd_x.contDiffAt (Metric.ball_mem_nhds 0 hε₁)).continuousAt
    have hlim := (hxHat0 ▸ hcont.tendsto).comp hpd_succ_lim
    exact hlim.congr fun j ↦ ((heq_hat_succ j).1).symm
  have hz_lim : Tendsto (fun k ↦ (seq k).z) atTop (𝓝 zStar) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hcont : ContinuousAt zHat 0 :=
      (hcd_z.contDiffAt (Metric.ball_mem_nhds 0 hε₁)).continuousAt
    have hlim := (hzHat0 ▸ hcont.tendsto).comp hpd_succ_lim
    exact hlim.congr fun j ↦ ((heq_hat_succ j).2.1).symm
  have hlam_lim : Tendsto (fun k ↦ (seq k).lam) atTop (𝓝 lamStar) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hcont : ContinuousAt lamHat 0 :=
      (hcd_lam.contDiffAt (Metric.ball_mem_nhds 0 hε₁)).continuousAt
    have hlim := (hlamHat0 ▸ hcont.tendsto).comp hpd_succ_lim
    exact hlim.congr fun j ↦ ((heq_hat_succ j).2.2).symm
  exact ⟨hcontract_all, hdagg_mono, hx_lim, hz_lim, hlam_lim, hdz_lim⟩

end LocalConvergenceProposition

/-! ### 3. Theorem 2: Local Convergence to $\varepsilon$-Approximate Local Minimizer -/

section MainLocalConvergenceTheorem

variable {T : ℕ} {n r : Fin T → ℕ} {m : ℕ}

/-- Under Assumptions (A2), (A6), and $\theta z^* + \lambda^* = 0$, every block dual residual of
problem (1) vanishes identically at $(x^*, \lambda^*)$: $\delta_t(x_t^*, \lambda^*) = 0$. -/
theorem BlockEqProblem.dualResidual_xStar_eq_zero (E : BlockEqProblem T n r m)
    (hf : ∀ t, ContDiff ℝ 2 (E.f t)) {θ : ℝ}
    {xStar : BlockVec n} {zStar lamStar : DualVec m}
    (hA6 : E.HasPenalizedLICQ θ xStar zStar) (hz_lam : θ • zStar + lamStar = 0)
    (t : Fin T) :
    E.dualResidual t (xStar t) lamStar = 0 := by
  classical
  let emb : EuclideanSpace ℝ (Fin (n t)) →L[ℝ] BlockVec n := blockSingleCLM t
  let sliceX : EuclideanSpace ℝ (Fin (n t)) → BlockVec n :=
    fun y ↦ xStar + emb (y - xStar t)
  let liftXZ : EuclideanSpace ℝ (Fin (n t)) → PrimalSlackVec n m :=
    fun y ↦ WithLp.toLp 2 (sliceX y, E.b - E.couplingMap (sliceX y))
  have hslice_0 : sliceX (xStar t) = xStar := by simp [sliceX]
  have hlift_0 : liftXZ (xStar t) = WithLp.toLp 2 (xStar, zStar) := by
    have hz : E.b - E.couplingMap xStar = zStar :=
      eq_of_sub_eq_zero (by rw [← hA6.2.1]; abel)
    exact primalSlackVec_ext hslice_0 (by dsimp [liftXZ]; rw [hslice_0, hz])
  have hlift_cont : Continuous liftXZ := by
    have hs_cont : Continuous sliceX :=
      continuous_const.add (emb.continuous.comp (continuous_id.sub continuous_const))
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (BlockVec n) (DualVec m)).symm
    exact e.continuous.comp
      (hs_cont.prodMk (continuous_const.sub (E.couplingMap.continuous.comp hs_cont)))
  have hlift_feas : ∀ y ∈ E.X t, liftXZ y ∈
      {xz : PrimalSlackVec n m | (∀ s, xz.fst s ∈ E.X s) ∧
        E.couplingMap xz.fst + xz.snd = E.b} := by
    intro y hy
    refine ⟨fun s ↦ ?_, by dsimp [liftXZ]; abel⟩
    by_cases hs : s = t
    · subst hs; simpa [liftXZ, sliceX, emb] using hy
    · simpa [liftXZ, sliceX, emb, hs] using hA6.1 s
  have hmin_pull : IsLocalMinOn
      (fun y ↦ (∑ s : Fin T, E.f s (sliceX y s)) + (θ / 2) * ‖E.b - E.couplingMap (sliceX y)‖ ^ 2)
      (E.X t) (xStar t) := by
    have hmin_xz := hA6.2.2.1
    rw [← hlift_0] at hmin_xz
    have hcomp_cont : Tendsto liftXZ (𝓝[E.X t] (xStar t))
        (𝓝[{xz : PrimalSlackVec n m | (∀ s, xz.fst s ∈ E.X s) ∧
          E.couplingMap xz.fst + xz.snd = E.b}] (liftXZ (xStar t))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hlift_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall hlift_feas)
    exact hmin_xz.comp_of_tendsto hcomp_cont
  -- Rewrite the pulled-back objective up to an additive constant as `blockAugLag θ t xStar 0 0`
  let restF : ℝ := ∑ s ∈ Finset.univ.erase t, E.f s (xStar s)
  have hobj_eq : (fun y ↦ (∑ s : Fin T, E.f s (sliceX y s)) +
        (θ / 2) * ‖E.b - E.couplingMap (sliceX y)‖ ^ 2) =
      fun y ↦ (E.blockAugLag θ t xStar 0 0 y +
        (0 / 2) * ‖(E.A t).toEuclideanLin (y - xStar t)‖ ^ 2) + restF := by
    ext y
    have hslice_s : ∀ s : Fin T, sliceX y s = if h : s = t then h ▸ y else xStar s := fun s ↦ by
      by_cases h : s = t
      · subst h; simp [sliceX, emb]
      · simp [sliceX, emb, h]
    have hsum_f : (∑ s : Fin T, E.f s (sliceX y s)) = E.f t y + restF := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
      congr 1
      · simp [hslice_s t]
      · exact Finset.sum_congr rfl fun s hs ↦ by simp [hslice_s s, Finset.ne_of_mem_erase hs]
    have hcoup_y : E.couplingMap (sliceX y) =
        (E.A t).toEuclideanLin y + E.couplingMapExcept t xStar := by
      rw [← E.add_couplingMapExcept t (sliceX y)]
      congr 1
      · simp [hslice_s t]
      · rw [BlockProblem.couplingMapExcept_apply, BlockProblem.couplingMapExcept_apply]
        exact Finset.sum_congr rfl fun s hs ↦ by simp [hslice_s s, Finset.ne_of_mem_erase hs]
    rw [hsum_f, hcoup_y, norm_sub_rev E.b]
    simp only [BlockProblem.blockAugLag_apply, inner_zero_left, add_zero, zero_div, zero_mul]
    ring
  rw [hobj_eq] at hmin_pull
  have hmin_sub : IsLocalMinOn
      (fun y ↦ E.blockAugLag θ t xStar 0 0 y +
        (0 / 2) * ‖(E.A t).toEuclideanLin (y - xStar t)‖ ^ 2)
      (E.X t) (xStar t) :=
    Filter.Eventually.mono hmin_pull fun _ hy ↦ (add_le_add_iff_right restF).1 hy
  have hfd := E.hasFDerivAt_subproblemObj (hf t) θ 0 ⟨xStar, 0, 0⟩ (xStar t)
  have hfn := VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
    (hA6.1 t) hmin_sub hfd
  rw [← map_neg, ← VariationalAnalysis.mem_innerFrechetNormalCone_iff] at hfn
  have hln := VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone
    (E.X t) (xStar t) hfn
  refine (E.dualResidual_eq_zero_iff t (hA6.1 t) lamStar).2 ?_
  rw [Set.mem_neg]
  dsimp only at hln
  have hc_neg : (E.A t).toEuclideanLin (xStar t) + E.couplingMapExcept t xStar + 0 - E.b =
      -zStar := by
    rw [add_zero, E.add_couplingMapExcept t xStar]
    exact sub_eq_of_eq_add (by rw [← hA6.2.1]; abel)
  have hlam_eq : θ • adjointMulVec (E.A t) (-zStar) = adjointMulVec (E.A t) lamStar := by
    rw [← map_smul, smul_neg, eq_neg_of_add_eq_zero_left hz_lam, neg_neg]
  rw [hc_neg, hlam_eq, zero_smul, add_zero, map_zero, add_zero] at hln
  exact hln

/-- **Theorem 2: Local convergence to an $\varepsilon$-approximate local minimizer**
(`\label{theorem:local_convergence}`, `algorithm.tex:158-174`): under Assumptions (A1)–(A9),
$\varepsilon \in (0, 1)$, $\theta = \varepsilon^{-2}$, and penalized energy bound
$\sum_t f_t(x_t^*) + \frac{\theta}{2}\|z^*\|^2 \le C_0$, there exists $\bar\rho > 0$ such that
for all $\rho > \bar\rho$ and $\tau_x, \tau_z > 0$ satisfying (7) ($\eta_x > 0, \eta_z > 0$),
there exists $\varepsilon' > 0$ such that any Algorithm 1 sequence `seq` satisfying (A8)–(A9),
$\lambda^0 = -\theta z^0$, and $\|(Dx^0, z^0, \lambda^0) - (Dx^*, z^*, \lambda^*)\| < \varepsilon'$
converges to $x^*$ (with monotonic Q-sublinear contraction in $\|\cdot\|_\dagger$), where $x^*$
satisfies $\delta_t(x_t^*, \lambda^*) = 0$ ($\forall t$),
$\pi(x^*) \le \sqrt{2 \max\{C_0 - \hat\Phi, 0\}}\,\varepsilon$, and the second-order optimality
condition $w^\top \nabla^2_{xx} \Lambda(x^*, \mu^*, \lambda^*) w > 0$ for all $w \ne 0$ with
$J(x^*) w = 0$. -/
theorem BlockEqProblem.local_convergence_thm (E : BlockEqProblem T n r m)
    (hP : E.HasStandingAssumptions) (hEq : E.HasEqualityConstraints)
    {ε : ℝ} (hε : 0 < ε) (_hε1 : ε < 1)
    {xStar : BlockVec n} {zStar : DualVec m} {muStar : BlockEqMult r} {lamStar : DualVec m}
    (hA6 : E.HasPenalizedLICQ (1 / ε ^ 2) xStar zStar)
    (hA7 : E.HasPenalizedSSOSC (1 / ε ^ 2) xStar zStar muStar lamStar)
    {C₀ : ℝ} (hEnergy : (∑ t : Fin T, E.f t (xStar t)) + ((1 / ε ^ 2) / 2) * ‖zStar‖ ^ 2 ≤ C₀) :
    let θ : ℝ := 1 / ε ^ 2
    let C_pi : ℝ := Real.sqrt (2 * max (C₀ - E.lyapunovLowerBound) 0)
    (∀ t : Fin T, E.dualResidual t (xStar t) lamStar = 0) ∧
      E.primalResidual xStar ≤ C_pi * ε ∧
      (∀ w : BlockVec n, E.constraintJacobian xStar w = 0 → w ≠ 0 →
        0 < fderiv ℝ (fderiv ℝ (fun x ↦ E.fullLagrangian x muStar lamStar)) xStar w w) ∧
      ∃ ρ_bar > 0, ∀ ρ > ρ_bar, ∀ τ_x > 0, ∀ τ_z > 0,
        0 < etaX T ρ τ_x → 0 < etaZ θ ρ τ_z →
        ∃ ε' > 0, ∀ (seq : ℕ → BlockIterate T n m),
          E.IsJacobiSeq ρ θ τ_x τ_z seq →
          E.HasSubproblemLICQ seq →
          E.HasRegularSubproblemSelection ρ τ_x xStar seq →
          (seq 0).lam = -(θ • (seq 0).z) →
          ‖E.condensedState (seq 0).x (seq 0).z (seq 0).lam -
            E.condensedState xStar zStar lamStar‖ < ε' →
          (∀ j : ℕ,
            daggerNorm T m ρ τ_x τ_z
              (E.condensedState (seq (j + 1)).x (seq (j + 1)).z (seq (j + 1)).lam -
                E.condensedState xStar zStar lamStar)
              (deltaZ θ τ_z seq (j + 1)) ≤
            daggerNorm T m ρ τ_x τ_z
              (E.condensedState (seq j).x (seq j).z (seq j).lam -
                E.condensedState xStar zStar lamStar)
              (deltaZ θ τ_z seq j)) ∧
          Tendsto (fun k ↦ (seq k).x) atTop (𝓝 xStar) := by
  intro θ C_pi
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hθ : 0 < θ := div_pos one_pos hε2
  refine ⟨fun t ↦ E.dualResidual_xStar_eq_zero hP.contDiff_f hA6 hA7.2.1 t, ?_, ?_, ?_⟩
  · -- Primal residual `π(x*) = ‖z*‖ ≤ C_pi * ε`
    have hpr_eq : E.primalResidual xStar = ‖zStar‖ := by
      rw [BlockProblem.primalResidual_apply]
      have hc : E.couplingMap xStar - E.b = -zStar :=
        sub_eq_of_eq_add (by rw [← hA6.2.1]; abel)
      rw [hc, norm_neg]
    rw [hpr_eq]
    have hlb_f := hP.lyapunovLowerBound_le hA6.1
    have hsq_le : ‖zStar‖ ^ 2 ≤ (C_pi * ε) ^ 2 := by
      dsimp only [C_pi]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (le_max_right _ _))]
      have hz_part : ((1 / ε ^ 2) / 2) * ‖zStar‖ ^ 2 ≤ max (C₀ - E.lyapunovLowerBound) 0 :=
        (by linarith : ((1 / ε ^ 2) / 2) * ‖zStar‖ ^ 2 ≤ C₀ - E.lyapunovLowerBound).trans
          (le_max_left _ _)
      have hmul := mul_le_mul_of_nonneg_right hz_part (by positivity : 0 ≤ 2 * ε ^ 2)
      have hlhs : (((1 / ε ^ 2) / 2) * ‖zStar‖ ^ 2) * (2 * ε ^ 2) = ‖zStar‖ ^ 2 := by
        field_simp [hε2.ne']
      rw [hlhs] at hmul
      exact hmul.trans_eq (by ring)
    exact (abs_le_of_sq_le_sq' hsq_le (mul_nonneg (Real.sqrt_nonneg _) hε.le)).2
  · -- Second-order condition at `x*` by setting `w_z = 0` in Assumption (A7)
    intro w hJw hw_ne
    have hwc : ∀ t, fderiv ℝ (E.c t) (xStar t) (w t) = 0 := fun t ↦ by
      have h1 := congr_arg (fun q : BlockEqMult r ↦ q t) (congr_arg WithLp.fst hJw)
      simpa using h1
    have hwcoup : E.couplingMap w + 0 = 0 := by
      have h2 := congr_arg WithLp.snd hJw
      simpa using h2
    have hpos := hA7.2.2 w 0 hwc hwcoup (Or.inl hw_ne)
    simpa using hpos
  · -- Local convergence from Proposition 3
    obtain ⟨ρ_bar, hρ_bar, hprop⟩ := E.local_convergence_prop hP hEq hθ hA6 hA7
    refine ⟨ρ_bar, hρ_bar, fun ρ hρ τ_x hτx τ_z hτz hηx hηz ↦ ?_⟩
    obtain ⟨ε', hε', hseq_prop⟩ := hprop ρ hρ τ_x hτx τ_z hτz hηx hηz
    exact ⟨ε', hε', fun seq hseq hA8 hA9 hlam0 hu0 ↦
      ⟨(hseq_prop seq hseq hA8 hA9 hlam0 hu0).2.1,
        (hseq_prop seq hseq hA8 hA9 hlam0 hu0).2.2.1⟩⟩

/-- **Unconditional $\pi(x^*) = O(\varepsilon)$ specialization of Theorem 2 at global minimizers of
problem (2)**: using Assumption (A4) (`∃ x_feas, P.IsFeasible x_feas`), there exists an
$\varepsilon$-independent constant $C \ge 0$ depending only on `E` such that for every
$\varepsilon \in (0, 1)$ and every global minimizer $(x^*, z^*)$ of problem (2) satisfying
(A6)–(A7), $\pi(x^*) \le C\,\varepsilon$ and $\delta_t(x_t^*, \lambda^*) = 0$. -/
theorem BlockEqProblem.local_convergence_thm_of_isGlobalMin (E : BlockEqProblem T n r m)
    (hP : E.HasStandingAssumptions) (hEq : E.HasEqualityConstraints) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ (xStar : BlockVec n) (zStar : DualVec m) (muStar : BlockEqMult r) (lamStar : DualVec m),
        E.HasPenalizedLICQ (1 / ε ^ 2) xStar zStar →
        E.HasPenalizedSSOSC (1 / ε ^ 2) xStar zStar muStar lamStar →
        (∀ (x : BlockVec n) (z : DualVec m),
          (∀ t, x t ∈ E.X t) → E.couplingMap x + z = E.b →
          (∑ t : Fin T, E.f t (xStar t)) + ((1 / ε ^ 2) / 2) * ‖zStar‖ ^ 2 ≤
            (∑ t : Fin T, E.f t (x t)) + ((1 / ε ^ 2) / 2) * ‖z‖ ^ 2) →
        (∀ t : Fin T, E.dualResidual t (xStar t) lamStar = 0) ∧
          E.primalResidual xStar ≤ C * ε ∧
          (∀ w : BlockVec n, E.constraintJacobian xStar w = 0 → w ≠ 0 →
            0 < fderiv ℝ (fderiv ℝ (fun x ↦ E.fullLagrangian x muStar lamStar)) xStar w w) := by
  obtain ⟨x_feas, hx_feas⟩ := hP.exists_isFeasible
  let C₀ : ℝ := ∑ t : Fin T, E.f t (x_feas t)
  let C : ℝ := Real.sqrt (2 * max (C₀ - E.lyapunovLowerBound) 0)
  refine ⟨C, Real.sqrt_nonneg _, fun ε hε hε1 xStar zStar muStar lamStar hA6 hA7 hglob ↦ ?_⟩
  have hEnergy : (∑ t : Fin T, E.f t (xStar t)) + ((1 / ε ^ 2) / 2) * ‖zStar‖ ^ 2 ≤ C₀ := by
    have h := hglob x_feas 0 hx_feas.1 (by rw [hx_feas.2, add_zero])
    simpa [C₀] using h
  obtain ⟨hdu, hpr, hsosc, _⟩ := E.local_convergence_thm hP hEq hε hε1 hA6 hA7 hEnergy
  exact ⟨hdu, hpr, hsosc⟩

end MainLocalConvergenceTheorem

end

end Papers.arxiv_2112_09027

end
