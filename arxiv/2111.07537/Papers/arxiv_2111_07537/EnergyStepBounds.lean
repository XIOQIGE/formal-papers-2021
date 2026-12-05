module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongyong Cai, Jingrun Chen, Cheng Wang,
   Changjian Xie, "Convergence Analysis of A Second-order Accurate, Linear Numerical Scheme for
   The Landau-Lifshitz Equation with Large Damping Parameters", arXiv:2111.07537,
   https://arxiv.org/abs/2111.07537. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07537.ProjectionH1Stability
public import Papers.arxiv_2111_07537.TruncationError

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Landau–Lifshitz BDF2 Scheme: A-Priori Bounds and One-Step Energy Inequality

Discrete $W^{1,\infty}_h$, $W^{1,4}_h$, $\Delta_h \hat{\um}$, and PDE time-derivative bounds for
the exact solution, algebraic large-damping coefficient bounds `(condition-alpha-1)`, the
single-step discrete BDF2 energy estimate `(convergence-2)`, and its sphere-projection refinement
`(convergence-5-3)` for Cai–Chen–Wang–Xie (`arXiv:2111.07537`), under standard Lean axioms.

## Source correspondence

* `manuscript_arXiv.tex` (`\label{sec: convergence}`):
  * `\label{bound-1}`, `\label{bound-5-2}`: `gridGradLinfNorm_hat_um_le`,
    `gridGradL4Norm_hat_um_le`, `gridLinfNorm_vecLaplacian_hat_um_le`, `gridLinfNorm_hat_um_le`,
    `abs_timeDeriv_le_of_isLLSolution`
  * `\label{condition-alpha-1}`: `alpha1Sq`, `largeDampingDelta`, `large_damping_coeff_ineq`
  * `\label{rhs}`, `\label{I1}`–`\label{I6}`, `\label{convergence-1}`, `\label{convergence-2}`:
    `energyStepConst`, `energy_step_bound`
  * `\label{convergence-4-1}`–`\label{convergence-5-3}`:
    `projection_l2_lower_bound`, `projection_step_refine`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2111_07537

/-! ### 1. Exact-Solution Grid Extrapolation and Time-Derivative Bounds -/

section GridExtrapContinuousBounds

private lemma update_mem_cubeDomain_eb {x : Fin 3 → ℝ} (hx : x ∈ cubeDomain) (j : Fin 3)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : Function.update x j s ∈ cubeDomain :=
  (mem_cubeDomain_iff _).mpr fun k ↦ by
    by_cases hk : k = j <;> simp [Function.update, hk, hs, (mem_cubeDomain_iff x).mp hx k]

private lemma contDiffOn_slice_eb {n : WithTop ℕ∞} {u : (Fin 3 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ n u cubeDomain) {x : Fin 3 → ℝ} (hx : x ∈ cubeDomain) (j : Fin 3) :
    ContDiffOn ℝ n (fun s ↦ u (Function.update x j s)) (Set.Icc 0 1) := by
  have hupd : ContDiff ℝ n (fun s : ℝ ↦ Function.update x j s) :=
    contDiff_pi.mpr fun k ↦ by
      by_cases hk : k = j
      · subst hk
        rw [show (fun s : ℝ ↦ Function.update x k s k) = id from funext fun _ ↦ by simp]
        exact contDiff_id
      · simpa [Function.update, hk] using contDiff_const
  exact hu.comp hupd.contDiffOn fun _ hs ↦ update_mem_cubeDomain_eb hx j hs

private lemma derivWithin_two_sub {f₀ f₁ : ℝ → ℝ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hf₀ : ContDiffOn ℝ 1 f₀ (Set.Icc 0 1)) (hf₁ : ContDiffOn ℝ 1 f₁ (Set.Icc 0 1)) :
    derivWithin (fun σ ↦ 2 * f₁ σ - f₀ σ) (Set.Icc 0 1) s =
      2 * derivWithin f₁ (Set.Icc 0 1) s - derivWithin f₀ (Set.Icc 0 1) s := by
  have hd₀ := ((hf₀.differentiableOn (by norm_num)) s hs).hasDerivWithinAt
  have hd₁ := ((hf₁.differentiableOn (by norm_num)) s hs).hasDerivWithinAt
  exact ((hd₁.const_mul 2).sub hd₀).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)

private lemma iteratedDerivWithin_two_sub {f₀ f₁ : ℝ → ℝ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hf₀ : ContDiffOn ℝ 2 f₀ (Set.Icc 0 1)) (hf₁ : ContDiffOn ℝ 2 f₁ (Set.Icc 0 1)) :
    iteratedDerivWithin 2 (fun σ ↦ 2 * f₁ σ - f₀ σ) (Set.Icc 0 1) s =
      2 * iteratedDerivWithin 2 f₁ (Set.Icc 0 1) s -
        iteratedDerivWithin 2 f₀ (Set.Icc 0 1) s := by
  have hI01_ud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hg₀ : ContDiffOn ℝ 1 (derivWithin f₀ (Set.Icc 0 1)) (Set.Icc 0 1) := by
    have h := hf₀
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin hI01_ud] at h
    exact h.2.2
  have hg₁ : ContDiffOn ℝ 1 (derivWithin f₁ (Set.Icc 0 1)) (Set.Icc 0 1) := by
    have h := hf₁
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin hI01_ud] at h
    exact h.2.2
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_congr (fun σ hσ ↦ derivWithin_two_sub hσ (hf₀.of_le (by norm_num))
      (hf₁.of_le (by norm_num)))
      (derivWithin_two_sub hs (hf₀.of_le (by norm_num)) (hf₁.of_le (by norm_num))),
    derivWithin_two_sub hs hg₀ hg₁,
    ← iteratedDerivWithin_one (f := f₀), ← iteratedDerivWithin_succ,
    ← iteratedDerivWithin_one (f := f₁), ← iteratedDerivWithin_succ]

private lemma contDiffOn_two_sub {u₀ u₁ : (Fin 3 → ℝ) → ℝ} {n : WithTop ℕ∞}
    (hu₀ : ContDiffOn ℝ n u₀ cubeDomain) (hu₁ : ContDiffOn ℝ n u₁ cubeDomain) :
    ContDiffOn ℝ n (fun x ↦ 2 * u₁ x - u₀ x) cubeDomain :=
  (contDiffOn_const.mul hu₁).sub hu₀

/-- Uniform discrete gradient $\ell^\infty$ bound for the extrapolated exact solution
`\hat{\um}^{n+2} = 2 \um^{n+1} - \um^n`: `‖∇_h \hat{\um}‖_∞ ≤ 9 M`. -/
theorem gridGradLinfNorm_hat_um_le (N : ℕ) (hN : 0 < N) {T t k M : ℝ}
    (ht_mem : t ∈ Set.Icc (0 : ℝ) T) (ht1_mem : t + k ∈ Set.Icc (0 : ℝ) T)
    (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hx1 : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ a : Fin 3, ContDiffOn ℝ 1 (fun x ↦ m τ x a) cubeDomain)
    (hM_x1 : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |spatialDeriv m τ x j a| ≤ M) :
    let h : ℝ := 1 / (N : ℝ)
    gridGradLinfNorm N h (extrapVec (interpVec h (m t)) (interpVec h (m (t + k)))) ≤ 9 * M := by
  intro h
  let hat_fn : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x ↦ (2 : ℝ) • m (t + k) x - m t x
  have hext_eq : (extrapVec (interpVec h (m t)) (interpVec h (m (t + k))) : GridVec N) =
      interpVec h hat_fn := by
    ext p a
    simp only [extrapVec_apply, interpVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hat_fn]
  rw [hext_eq]
  have hle := gridGradLinfNorm_interpVec_le N hN (3 * M) hat_fn
    (fun a ↦ contDiffOn_two_sub (hx1 t ht_mem a) (hx1 (t + k) ht1_mem a))
    fun x hx j a ↦ by
      have hx_cc : x j ∈ Set.Icc (0 : ℝ) 1 := (mem_cubeDomain_iff x).mp hx j
      have hd := derivWithin_two_sub hx_cc
        (contDiffOn_slice_eb (hx1 t ht_mem a) hx j)
        (contDiffOn_slice_eb (hx1 (t + k) ht1_mem a) hx j)
      have heq_fn : (fun s ↦ hat_fn (Function.update x j s) a) =
          fun s ↦ 2 * m (t + k) (Function.update x j s) a - m t (Function.update x j s) a := by
        ext s; simp [hat_fn]
      rw [heq_fn, hd]
      have h1 := hM_x1 (t + k) ht1_mem x hx j a
      have h0 := hM_x1 t ht_mem x hx j a
      simp only [spatialDeriv_apply] at h1 h0
      calc |2 * derivWithin (fun s ↦ m (t + k) (Function.update x j s) a) (Set.Icc 0 1) (x j) -
            derivWithin (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)|
          ≤ |2 * derivWithin (fun s ↦ m (t + k) (Function.update x j s) a)
                (Set.Icc 0 1) (x j)| +
              |derivWithin (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)| :=
            abs_sub _ _
        _ ≤ 2 * M + M := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        _ = 3 * M := by ring
  exact hle.trans_eq (by ring)

/-- Uniform discrete gradient $\ell^4$ bound for `\hat{\um}`: `‖∇_h \hat{\um}‖_4 ≤ 9 M`. -/
theorem gridGradL4Norm_hat_um_le (N : ℕ) (hN : 0 < N) {T t k M : ℝ}
    (ht_mem : t ∈ Set.Icc (0 : ℝ) T) (ht1_mem : t + k ∈ Set.Icc (0 : ℝ) T)
    (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hx1 : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ a : Fin 3, ContDiffOn ℝ 1 (fun x ↦ m τ x a) cubeDomain)
    (hM_x1 : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |spatialDeriv m τ x j a| ≤ M) :
    let h : ℝ := 1 / (N : ℝ)
    gridGradL4Norm N h (extrapVec (interpVec h (m t)) (interpVec h (m (t + k)))) ≤ 9 * M := by
  intro h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_nn : 0 ≤ h := by dsimp [h]; positivity
  have hNh : (N : ℝ) * h ≤ 1 := by dsimp [h]; rw [mul_one_div_cancel hN_pos.ne']
  exact (gridGradL4Norm_le_gridGradLinfNorm N hN hh_nn hNh _).trans
    (gridGradLinfNorm_hat_um_le N hN ht_mem ht1_mem m hx1 hM_x1)

/-- Uniform discrete Laplacian $\ell^\infty$ bound for `\hat{\um}`:
`‖Δ_h \hat{\um}‖_∞ ≤ 36 M`. -/
theorem gridLinfNorm_vecLaplacian_hat_um_le (N : ℕ) (hN : 0 < N) {T t k M : ℝ}
    (ht_mem : t ∈ Set.Icc (0 : ℝ) T) (ht1_mem : t + k ∈ Set.Icc (0 : ℝ) T)
    (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hbc1 : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j : Fin 3,
      (x j = 0 ∨ x j = 1) → ∀ a : Fin 3,
      derivWithin (fun s ↦ m τ (Function.update x j s) a) (Set.Icc 0 1) (x j) = 0)
    (hx2 : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ a : Fin 3, ContDiffOn ℝ 2 (fun x ↦ m τ x a) cubeDomain)
    (hM_x2 : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |spatialSecondDeriv m τ x j a| ≤ M) :
    let h : ℝ := 1 / (N : ℝ)
    gridLinfNorm (vecLaplacian N h (extrapVec (interpVec h (m t)) (interpVec h (m (t + k))))) ≤
      36 * M := by
  intro h
  let hat_fn : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x ↦ (2 : ℝ) • m (t + k) x - m t x
  have hext_eq : (extrapVec (interpVec h (m t)) (interpVec h (m (t + k))) : GridVec N) =
      interpVec h hat_fn := by
    ext p a
    simp only [extrapVec_apply, interpVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hat_fn]
  rw [hext_eq]
  have h12 := gridLinfNorm_vecLaplacian_interpVec_le N hN (3 * M) hat_fn
    (fun x hx j hxj a ↦ by
      have hx_cc : x j ∈ Set.Icc (0 : ℝ) 1 := (mem_cubeDomain_iff x).mp hx j
      have hd := derivWithin_two_sub hx_cc
        ((contDiffOn_slice_eb (hx2 t ht_mem a) hx j).of_le (by norm_num))
        ((contDiffOn_slice_eb (hx2 (t + k) ht1_mem a) hx j).of_le (by norm_num))
      have heq_fn : (fun s ↦ hat_fn (Function.update x j s) a) =
          fun s ↦ 2 * m (t + k) (Function.update x j s) a - m t (Function.update x j s) a := by
        ext s; simp [hat_fn]
      rw [heq_fn, hd, hbc1 (t + k) ht1_mem x hx j hxj a, hbc1 t ht_mem x hx j hxj a]
      ring)
    (fun a ↦ contDiffOn_two_sub (hx2 t ht_mem a) (hx2 (t + k) ht1_mem a))
    fun x hx j a ↦ by
      have hx_cc : x j ∈ Set.Icc (0 : ℝ) 1 := (mem_cubeDomain_iff x).mp hx j
      have hd := iteratedDerivWithin_two_sub hx_cc
        (contDiffOn_slice_eb (hx2 t ht_mem a) hx j)
        (contDiffOn_slice_eb (hx2 (t + k) ht1_mem a) hx j)
      have heq_fn : (fun s ↦ hat_fn (Function.update x j s) a) =
          fun s ↦ 2 * m (t + k) (Function.update x j s) a - m t (Function.update x j s) a := by
        ext s; simp [hat_fn]
      rw [heq_fn, hd]
      have h1 := hM_x2 (t + k) ht1_mem x hx j a
      have h0 := hM_x2 t ht_mem x hx j a
      simp only [spatialSecondDeriv_apply] at h1 h0
      calc |2 * iteratedDerivWithin 2 (fun s ↦ m (t + k) (Function.update x j s) a)
              (Set.Icc 0 1) (x j) -
            iteratedDerivWithin 2 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)|
          ≤ |2 * iteratedDerivWithin 2 (fun s ↦ m (t + k) (Function.update x j s) a)
                (Set.Icc 0 1) (x j)| +
              |iteratedDerivWithin 2 (fun s ↦ m t (Function.update x j s) a)
                (Set.Icc 0 1) (x j)| := abs_sub _ _
        _ ≤ 2 * M + M := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        _ = 3 * M := by ring
  exact h12.trans_eq (by ring)

/-- Uniform $\ell^\infty$ bound `(bound-5-2)` for `\hat{\um}` using `|m| = 1`:
`‖2 \um(t + k) - \um(t)‖_∞ ≤ 1 + 2 M k^2`. -/
theorem gridLinfNorm_hat_um_le (N : ℕ) {T t k M₂ : ℝ} (hk : 0 < k) (ht0 : 0 ≤ t)
    (htT : t + 2 * k ≤ T) (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hunit : ∀ x ∈ cubeDomain, vecNorm (m (t + 2 * k) x) = 1)
    (ht2 : ∀ x ∈ cubeDomain, ∀ a : Fin 3, ContDiffOn ℝ 2 (fun τ ↦ m τ x a) (Set.Icc 0 T))
    (hM2 : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ m s x a) (Set.Icc 0 T) τ| ≤ M₂) :
    let h : ℝ := 1 / (N : ℝ)
    gridLinfNorm (extrapVec (interpVec (N := N) h (m t)) (interpVec (N := N) h (m (t + k)))) ≤
      1 + 2 * M₂ * k ^ 2 := by
  intro h
  have hx₀ : (0 : Fin 3 → ℝ) ∈ cubeDomain :=
    (mem_cubeDomain_iff 0).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hM2_nn : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM2 0 ⟨le_rfl, by linarith⟩ 0 hx₀ 0)
  have hext := gridLinfNorm_extrap_interpVec_sub_le N hk ht0 htT m ht2 hM2
  have hsqrt3_le2 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hext2 : gridLinfNorm (extrapVec (interpVec (N := N) h (m t))
      (interpVec (N := N) h (m (t + k))) - interpVec (N := N) h (m (t + 2 * k))) ≤
      2 * M₂ * k ^ 2 :=
    hext.trans (by nlinarith [mul_nonneg hM2_nn (sq_nonneg k)])
  have hu2_le : gridLinfNorm (interpVec (N := N) h (m (t + 2 * k))) ≤ 1 := by
    rw [gridLinfNorm_le_iff zero_le_one]
    intro p
    rw [interpVec_apply, hunit _ (cellPoint_mem_cubeDomain p)]
  have htri := gridLinfNorm_add_le
    (extrapVec (interpVec (N := N) h (m t)) (interpVec (N := N) h (m (t + k))) -
      interpVec (N := N) h (m (t + 2 * k)))
    (interpVec (N := N) h (m (t + 2 * k)))
  rw [sub_add_cancel] at htri
  linarith

/-- Uniform time-derivative bound for a classical LL solution `IsLLSolution α T m₀ m`
whose first and second spatial partial derivatives are bounded by `M`. -/
theorem abs_timeDeriv_le_of_isLLSolution {α T M : ℝ} (hα : 0 < α)
    {m₀ : (Fin 3 → ℝ) → Fin 3 → ℝ} {m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hsol : IsLLSolution α T m₀ m)
    (hM_x : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |spatialDeriv m τ x j a| ≤ M ∧ |spatialSecondDeriv m τ x j a| ≤ M) :
    ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ a : Fin 3,
      |derivWithin (fun s ↦ m s x a) (Set.Icc 0 T) τ| ≤ 6 * M + 3 * α * M + 9 * α * M ^ 2 := by
  intro τ hτ x hx a
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM_x τ hτ x hx 0 0).1
  have hpde := congrFun (((isLLSolution_def α T m₀ m).mp hsol).1 τ hτ x hx) a
  have hunit : vecNorm (m τ x) = 1 := ((isLLSolution_def α T m₀ m).mp hsol).2.1 τ hτ x hx
  have hm_comp : |m τ x a| ≤ 1 := by
    rw [← hunit]; exact abs_apply_le_vecNorm (m τ x) a
  have hlap_comp : ∀ b : Fin 3, |continuousLaplacian m τ x b| ≤ 3 * M := fun b ↦ by
    rw [continuousLaplacian_apply, Fin.sum_univ_three]
    have h0 := (hM_x τ hτ x hx 0 b).2
    have h1 := (hM_x τ hτ x hx 1 b).2
    have h2 := (hM_x τ hτ x hx 2 b).2
    calc |spatialSecondDeriv m τ x 0 b + spatialSecondDeriv m τ x 1 b +
          spatialSecondDeriv m τ x 2 b|
        ≤ |spatialSecondDeriv m τ x 0 b + spatialSecondDeriv m τ x 1 b| +
            |spatialSecondDeriv m τ x 2 b| := abs_add_le _ _
      _ ≤ (|spatialSecondDeriv m τ x 0 b| + |spatialSecondDeriv m τ x 1 b|) +
            |spatialSecondDeriv m τ x 2 b| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 3 * M := by linarith
  have hlap_norm : vecNorm (continuousLaplacian m τ x) ≤ 6 * M := by
    rw [vecNorm_apply, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [vecSqNorm_eq_sum]
    have hsq : ∀ b : Fin 3, continuousLaplacian m τ x b ^ 2 ≤ (3 * M) ^ 2 := fun b ↦ by
      rw [← sq_abs (continuousLaplacian m τ x b)]
      exact sq_le_sq' (by linarith [abs_nonneg (continuousLaplacian m τ x b), hlap_comp b])
        (hlap_comp b)
    nlinarith [hsq 0, hsq 1, hsq 2]
  have hcr : |(m τ x ⨯₃ continuousLaplacian m τ x) a| ≤ 6 * M := by
    calc |(m τ x ⨯₃ continuousLaplacian m τ x) a|
        ≤ vecNorm (m τ x ⨯₃ continuousLaplacian m τ x) := abs_apply_le_vecNorm _ a
      _ ≤ vecNorm (m τ x) * vecNorm (continuousLaplacian m τ x) := vecNorm_cross_le _ _
      _ ≤ 1 * (6 * M) := by rw [hunit]; exact mul_le_mul_of_nonneg_left hlap_norm zero_le_one
      _ = 6 * M := one_mul _
  have hgrad_sq : continuousGradSq m τ x ≤ 9 * M ^ 2 := by
    rw [continuousGradSq_apply, Fin.sum_univ_three]
    have hdir : ∀ j : Fin 3, vecSqNorm (spatialDeriv m τ x j) ≤ 3 * M ^ 2 := fun j ↦ by
      rw [vecSqNorm_eq_sum]
      have hc : ∀ b : Fin 3, spatialDeriv m τ x j b ^ 2 ≤ M ^ 2 := fun b ↦ by
        rw [← sq_abs (spatialDeriv m τ x j b)]
        exact sq_le_sq' (by linarith [abs_nonneg (spatialDeriv m τ x j b),
          (hM_x τ hτ x hx j b).1]) (hM_x τ hτ x hx j b).1
      linarith [hc 0, hc 1, hc 2]
    linarith [hdir 0, hdir 1, hdir 2]
  have hgrad_nn : 0 ≤ continuousGradSq m τ x := by
    rw [continuousGradSq_apply]; exact Finset.sum_nonneg fun _ _ ↦ vecSqNorm_nonneg _
  rw [← timeDeriv_apply T m τ x a, hpde]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  have htri : |-(m τ x ⨯₃ continuousLaplacian m τ x) a + α * continuousLaplacian m τ x a +
      α * continuousGradSq m τ x * m τ x a| ≤
      |(m τ x ⨯₃ continuousLaplacian m τ x) a| + α * |continuousLaplacian m τ x a| +
        α * continuousGradSq m τ x * |m τ x a| := by
    calc |-(m τ x ⨯₃ continuousLaplacian m τ x) a + α * continuousLaplacian m τ x a +
          α * continuousGradSq m τ x * m τ x a|
        ≤ |-(m τ x ⨯₃ continuousLaplacian m τ x) a + α * continuousLaplacian m τ x a| +
            |α * continuousGradSq m τ x * m τ x a| := abs_add_le _ _
      _ ≤ (|-(m τ x ⨯₃ continuousLaplacian m τ x) a| + |α * continuousLaplacian m τ x a|) +
            |α * continuousGradSq m τ x| * |m τ x a| := by
          rw [abs_mul]; exact add_le_add (abs_add_le _ _) le_rfl
      _ = |(m τ x ⨯₃ continuousLaplacian m τ x) a| + α * |continuousLaplacian m τ x a| +
            α * continuousGradSq m τ x * |m τ x a| := by
          rw [abs_neg, abs_mul, abs_of_pos hα, abs_of_nonneg (mul_nonneg hα.le hgrad_nn)]
  have h1 : α * |continuousLaplacian m τ x a| ≤ 3 * α * M := by
    nlinarith [hlap_comp a]
  have h2 : α * continuousGradSq m τ x * |m τ x a| ≤ 9 * α * M ^ 2 := by
    have ha1 : α * continuousGradSq m τ x * |m τ x a| ≤ α * continuousGradSq m τ x * 1 :=
      mul_le_mul_of_nonneg_left hm_comp (mul_nonneg hα.le hgrad_nn)
    nlinarith [mul_le_mul_of_nonneg_left hgrad_sq hα.le]
  linarith

end GridExtrapContinuousBounds

/-! ### 2. Algebraic Large-Damping Bounds `(condition-alpha-1)` -/

section LargeDampingAlgebra

/-- Square of the damping amplification threshold `α₁² = 1 + (α - 3)/6 = (3 + α)/6`
from `(bound-5-3)`. -/
noncomputable def alpha1Sq (α : ℝ) : ℝ := 1 + (α - 3) / 6

theorem alpha1Sq_def (α : ℝ) : alpha1Sq α = 1 + (α - 3) / 6 := by rfl

/-- Explicit positive weight `δ = (α - 3) / (24 + 3 (α - 3))` satisfying `(condition-alpha-1)`
for all `α > 3`. -/
noncomputable def largeDampingDelta (α : ℝ) : ℝ := (α - 3) / (24 + 3 * (α - 3))

theorem largeDampingDelta_def (α : ℝ) :
    largeDampingDelta α = (α - 3) / (24 + 3 * (α - 3)) := by rfl

/-- **Large-damping coefficient inequality `(condition-alpha-1)`**: for all `α > 3`, setting
`γ₀ = α - 3`, `α₁² = 1 + γ₀/6`, and `δ = γ₀ / (24 + 3 γ₀)` gives `α₁² (1 + δ) ≤ 1 + γ₀/4` and
`(3/2)(1 + δ)(1 + γ₀/12) + γ₀/4 ≤ α - (3/2) α₁² (1 + δ) - γ₀/12`. -/
theorem large_damping_coeff_ineq {α : ℝ} (hα : 3 < α) :
    0 < α - 3 ∧ 0 < largeDampingDelta α ∧
      alpha1Sq α * (1 + largeDampingDelta α) ≤ 1 + (α - 3) / 4 ∧
      (3 / 2 : ℝ) * (1 + largeDampingDelta α) * (1 + (α - 3) / 12) + (α - 3) / 4 ≤
        α - (3 / 2 : ℝ) * alpha1Sq α * (1 + largeDampingDelta α) - (α - 3) / 12 := by
  set γ₀ : ℝ := α - 3
  set δ : ℝ := largeDampingDelta α
  have hγ : 0 < γ₀ := sub_pos.mpr hα
  have hden : 0 < 24 + 3 * γ₀ := by linarith
  have hδ_pos : 0 < δ := div_pos hγ hden
  have hδ_mul₁ : (1 + γ₀ / 6) * δ ≤ γ₀ / 18 := by
    dsimp [δ, largeDampingDelta]
    rw [show (1 + γ₀ / 6) * (γ₀ / (24 + 3 * γ₀)) =
      (γ₀ * (6 + γ₀)) / (18 * (8 + γ₀)) by field_simp [hden.ne']; ring,
      div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 18)]
    nlinarith
  have hδ_mul₂ : (1 + γ₀ / 12) * δ ≤ γ₀ / 18 := by
    dsimp [δ, largeDampingDelta]
    rw [show (1 + γ₀ / 12) * (γ₀ / (24 + 3 * γ₀)) =
      (γ₀ * (12 + γ₀)) / (36 * (8 + γ₀)) by field_simp [hden.ne']; ring,
      div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 18)]
    nlinarith
  have h1 : alpha1Sq α * (1 + δ) ≤ 1 + γ₀ / 4 := by
    rw [alpha1Sq_def]
    linarith [show (1 + γ₀ / 6) * (1 + δ) = 1 + γ₀ / 6 + (1 + γ₀ / 6) * δ by ring]
  have h2 : (3 / 2 : ℝ) * (1 + δ) * (1 + γ₀ / 12) ≤ 3 / 2 + 5 * γ₀ / 24 := by
    linarith [show (3 / 2 : ℝ) * (1 + δ) * (1 + γ₀ / 12) =
      3 / 2 + γ₀ / 8 + (3 / 2 : ℝ) * ((1 + γ₀ / 12) * δ) by ring]
  have h3 : (3 / 2 : ℝ) * alpha1Sq α * (1 + δ) ≤ 3 / 2 + γ₀ / 3 := by
    rw [alpha1Sq_def]
    linarith [show (3 / 2 : ℝ) * (1 + γ₀ / 6) * (1 + δ) =
      3 / 2 + γ₀ / 4 + (3 / 2 : ℝ) * ((1 + γ₀ / 6) * δ) by ring]
  refine ⟨hγ, hδ_pos, h1, ?_⟩
  linarith [show α = 3 + γ₀ by dsimp [γ₀]; ring]

end LargeDampingAlgebra

/-! ### 3. Single-Step Energy Estimate `(convergence-2)` -/

section EnergyStepEstimate

private lemma abs_gridInner_neg_vecLaplacian_le_young {N : ℕ} {h η : ℝ} (hh : 0 ≤ h) (hη : 0 < η)
    (f g : GridVec N) :
    |gridInner N h (-vecLaplacian N h f) g| ≤
      (η / 2) * gridGradNormSq N h f + (1 / (2 * η)) * gridGradNormSq N h g := by
  have hneg : gridInner N h (-vecLaplacian N h f) g = -gridInner N h (vecLaplacian N h f) g := by
    rw [show -vecLaplacian N h f = (-1 : ℝ) • vecLaplacian N h f by ext p a; simp,
      gridInner_smul_left]; ring
  rw [hneg, abs_neg]
  have hcs := abs_gridInner_vecLaplacian_le N hh f g
  have hsq : 2 * η * (gridGradL2Norm N h f * gridGradL2Norm N h g) ≤
      η ^ 2 * gridGradL2Norm N h f ^ 2 + gridGradL2Norm N h g ^ 2 := by
    nlinarith [sq_nonneg (η * gridGradL2Norm N h f - gridGradL2Norm N h g)]
  rw [gridGradL2Norm_sq N hh, gridGradL2Norm_sq N hh] at hsq
  have h2η : 0 < 2 * η := by positivity
  have hy : gridGradL2Norm N h f * gridGradL2Norm N h g ≤
      (η / 2) * gridGradNormSq N h f + (1 / (2 * η)) * gridGradNormSq N h g := by
    rw [← mul_le_mul_iff_right₀ h2η]
    calc 2 * η * (gridGradL2Norm N h f * gridGradL2Norm N h g)
        ≤ η ^ 2 * gridGradNormSq N h f + gridGradNormSq N h g := hsq
      _ = 2 * η * ((η / 2) * gridGradNormSq N h f + (1 / (2 * η)) * gridGradNormSq N h g) := by
          field_simp [hη.ne']
  exact hcs.trans hy

private lemma gridNormSq_cross_vecLaplacian_le {N : ℕ} {h B₂ : ℝ} (hh : 0 ≤ h)
    (f L : GridVec N) (hL : gridLinfNorm L ≤ B₂) :
    gridNormSq N h (fun p ↦ f p ⨯₃ L p) ≤ B₂ ^ 2 * gridNormSq N h f := by
  rw [gridNormSq_apply, gridNormSq_apply]
  have hsum : ∑ p : Fin N × Fin N × Fin N, vecSqNorm (f p ⨯₃ L p) ≤
      ∑ p : Fin N × Fin N × Fin N, B₂ ^ 2 * vecSqNorm (f p) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [← vecNorm_sq, ← vecNorm_sq]
    have hcr : vecNorm (f p ⨯₃ L p) ≤ B₂ * vecNorm (f p) :=
      (vecNorm_cross_le (f p) (L p)).trans
        ((mul_le_mul_of_nonneg_left ((vecNorm_le_gridLinfNorm L p).trans hL)
          (vecNorm_nonneg (f p))).trans_eq (mul_comm _ _))
    exact (pow_le_pow_left₀ (vecNorm_nonneg _) hcr 2).trans_eq (by ring)
  calc h ^ 3 * ∑ p, vecSqNorm (f p ⨯₃ L p)
      ≤ h ^ 3 * ∑ p, B₂ ^ 2 * vecSqNorm (f p) := mul_le_mul_of_nonneg_left hsum (pow_nonneg hh 3)
    _ = B₂ ^ 2 * (h ^ 3 * ∑ p, vecSqNorm (f p)) := by rw [← Finset.mul_sum]; ring

/-- Explicit nonnegative coefficient for the $\ell^2$ error terms in `energy_step_bound`. -/
noncomputable def energyStepConst (α δ Cδ B₁ B₂ B₄ B₄_um : ℝ) : ℝ :=
  let γ₀ := α - 3
  let K₆ := 2 * α * (B₄_um + B₄) * Real.sqrt (alpha1Sq α)
  let M_sob := (3 / 2 : ℝ) * (3 + 9 / δ) * B₄ ^ 2 + 18 * K₆ ^ 2 / γ₀ + 1
  let ε := (γ₀ / 12) / M_sob
  M_sob * (2 * (48 : ℝ) ^ 2 + (48 : ℝ) ^ 8 / ε ^ 3) + 3 / 2 +
    (1 + γ₀ / 12) * Cδ + 3 * B₂ ^ 2 + 27 * α ^ 2 * B₁ ^ 4

theorem energyStepConst_def (α δ Cδ B₁ B₂ B₄ B₄_um : ℝ) :
    energyStepConst α δ Cδ B₁ B₂ B₄ B₄_um =
      let γ₀ := α - 3
      let K₆ := 2 * α * (B₄_um + B₄) * Real.sqrt (alpha1Sq α)
      let M_sob := (3 / 2 : ℝ) * (3 + 9 / δ) * B₄ ^ 2 + 18 * K₆ ^ 2 / γ₀ + 1
      let ε := (γ₀ / 12) / M_sob
      M_sob * (2 * (48 : ℝ) ^ 2 + (48 : ℝ) ^ 8 / ε ^ 3) + 3 / 2 +
        (1 + γ₀ / 12) * Cδ + 3 * B₂ ^ 2 + 27 * α ^ 2 * B₁ ^ 4 := by rfl

theorem energyStepConst_nonneg {α δ Cδ B₁ B₂ B₄ B₄_um : ℝ} (hα : 3 < α) (hδ : 0 < δ)
    (hCδ : 0 ≤ Cδ) :
    0 ≤ energyStepConst α δ Cδ B₁ B₂ B₄ B₄_um := by
  dsimp only [energyStepConst]
  have hγ : 0 < α - 3 := sub_pos.mpr hα
  have hM : 0 < (3 / 2 : ℝ) * (3 + 9 / δ) * B₄ ^ 2 +
      18 * (2 * α * (B₄_um + B₄) * Real.sqrt (alpha1Sq α)) ^ 2 / (α - 3) + 1 := by positivity
  have hε : 0 < ((α - 3) / 12) /
      ((3 / 2 : ℝ) * (3 + 9 / δ) * B₄ ^ 2 +
        18 * (2 * α * (B₄_um + B₄) * Real.sqrt (alpha1Sq α)) ^ 2 / (α - 3) + 1) := by positivity
  positivity

private lemma young_mul_sq_div {γ K a b : ℝ} (hγ : 0 < γ) :
    K * a * b ≤ (γ / 72) * a ^ 2 + (18 * K ^ 2 / γ) * b ^ 2 := by
  have hsq : 0 ≤ (γ * a - 36 * (K * b)) ^ 2 := sq_nonneg _
  have hmul_sq : 72 * γ * (K * a * b) ≤ γ ^ 2 * a ^ 2 + (36 * K) ^ 2 * b ^ 2 := by linarith
  have hden : 0 < 72 * γ := by positivity
  rw [← mul_le_mul_iff_right₀ hden]
  calc 72 * γ * (K * a * b) ≤ γ ^ 2 * a ^ 2 + (36 * K) ^ 2 * b ^ 2 := hmul_sq
    _ = 72 * γ * ((γ / 72) * a ^ 2 + (18 * K ^ 2 / γ) * b ^ 2) := by
        field_simp [hγ.ne']; ring

private lemma energyStepConst_parts {α δ Cδ B₁ B₂ B₄ B₄_um : ℝ} (hα : 3 < α) (hδ : 0 < δ)
    (hCδ : 0 ≤ Cδ) :
    let γ₀ := α - 3
    let K₆ := 2 * α * (B₄_um + B₄) * Real.sqrt (alpha1Sq α)
    let M_sob := (3 / 2 : ℝ) * (3 + 9 / δ) * B₄ ^ 2 + 18 * K₆ ^ 2 / γ₀ + 1
    let ε := (γ₀ / 12) / M_sob
    0 < M_sob ∧ 0 < ε ∧
      M_sob * (2 * (48 : ℝ) ^ 2 + (48 : ℝ) ^ 8 / ε ^ 3) + 3 / 2 ≤
        energyStepConst α δ Cδ B₁ B₂ B₄ B₄_um ∧
      (1 + γ₀ / 12) * Cδ ≤ energyStepConst α δ Cδ B₁ B₂ B₄ B₄_um ∧
      3 * B₂ ^ 2 + 27 * α ^ 2 * B₁ ^ 4 ≤ energyStepConst α δ Cδ B₁ B₂ B₄ B₄_um := by
  intro γ₀ K₆ M_sob ε
  have hγ : 0 < γ₀ := sub_pos.mpr hα
  have hM : 0 < M_sob := by dsimp [M_sob]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hc1 : 0 ≤ M_sob * (2 * (48 : ℝ) ^ 2 + (48 : ℝ) ^ 8 / ε ^ 3) + 3 / 2 := by positivity
  have hc2 : 0 ≤ (1 + γ₀ / 12) * Cδ := by positivity
  have hc3 : 0 ≤ 3 * B₂ ^ 2 + 27 * α ^ 2 * B₁ ^ 4 := by positivity
  have hdef : energyStepConst α δ Cδ B₁ B₂ B₄ B₄_um =
      (M_sob * (2 * (48 : ℝ) ^ 2 + (48 : ℝ) ^ 8 / ε ^ 3) + 3 / 2) +
        (1 + γ₀ / 12) * Cδ + (3 * B₂ ^ 2 + 27 * α ^ 2 * B₁ ^ 4) := by
    dsimp [energyStepConst, M_sob, ε, K₆, γ₀]; ring
  exact ⟨hM, hε, by linarith, by linarith, by linarith⟩

private lemma energy_step_I1 {N : ℕ} {h α δ B₄ g₀ g₁ t₀ t₁ s₀ s₁ Cδ : ℝ}
    (hh_nn : 0 ≤ h) (hδ_pos : 0 < δ)
    (hat_m hat_e te2 : GridVec N)
    (hhat_m_inf : gridLinfNorm hat_m ≤ Real.sqrt (alpha1Sq α))
    (hhat_m_grad4 : gridGradL4Norm N h hat_m ≤ B₄)
    (hgrad_hat_e : gridGradNormSq N h hat_e ≤
      (1 + δ) * (6 * g₁ + 3 * g₀) + Cδ * (6 * t₁ + 3 * t₀) + (6 * s₁ + 3 * s₀))
    (hα₁_nn : 0 ≤ alpha1Sq α) :
    -gridInner N h (fun p ↦ hat_m p ⨯₃ vecLaplacian N h hat_e p) te2 ≤
      (3 / 2 : ℝ) * ((1 + δ) * alpha1Sq α * gridGradNormSq N h te2 +
        (3 + 9 / δ) * B₄ ^ 2 * gridL4Norm N h te2 ^ 2) +
      (1 / 6 : ℝ) * ((1 + δ) * (6 * g₁ + 3 * g₀) + Cδ * (6 * t₁ + 3 * t₀) + (6 * s₁ + 3 * s₀)) := by
  have hrewrite : -gridInner N h (fun p ↦ hat_m p ⨯₃ vecLaplacian N h hat_e p) te2 =
      gridInner N h (-vecLaplacian N h hat_e) (fun p ↦ te2 p ⨯₃ hat_m p) := by
    rw [gridInner_cross_vecLaplacian, gridInner_comm]
    have hneg : -vecLaplacian N h hat_e = (-1 : ℝ) • vecLaplacian N h hat_e := by
      ext p a; simp
    rw [hneg, gridInner_smul_left]; ring
  rw [hrewrite]
  have hy := (le_abs_self _).trans
    (abs_gridInner_neg_vecLaplacian_le_young hh_nn (by norm_num : (0 : ℝ) < 1 / 3)
      hat_e (fun p ↦ te2 p ⨯₃ hat_m p))
  have hcross_eq : gridGradNormSq N h (fun p ↦ te2 p ⨯₃ hat_m p) =
      gridGradNormSq N h (fun p ↦ hat_m p ⨯₃ te2 p) := by
    have hfn : (fun p ↦ te2 p ⨯₃ hat_m p) = -(fun p ↦ hat_m p ⨯₃ te2 p) := by
      ext p a; fin_cases a <;> simp [crossProduct] <;> ring
    rw [hfn, gridGradNormSq_neg]
  have hcross_le := gridGradNormSq_cross_le N hh_nn hδ_pos hat_m te2
  have hinf_sq : gridLinfNorm hat_m ^ 2 ≤ alpha1Sq α := by
    calc gridLinfNorm hat_m ^ 2 ≤ Real.sqrt (alpha1Sq α) ^ 2 :=
          pow_le_pow_left₀ (gridLinfNorm_nonneg _) hhat_m_inf 2
      _ = alpha1Sq α := Real.sq_sqrt hα₁_nn
  have hgrad4_sq : gridGradL4Norm N h hat_m ^ 2 ≤ B₄ ^ 2 :=
    pow_le_pow_left₀ (gridGradL4Norm_nonneg N hh_nn _) hhat_m_grad4 2
  have hcross_bd : gridGradNormSq N h (fun p ↦ hat_m p ⨯₃ te2 p) ≤
      (1 + δ) * alpha1Sq α * gridGradNormSq N h te2 +
        (3 + 9 / δ) * B₄ ^ 2 * gridL4Norm N h te2 ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinf_sq (by linarith : 0 ≤ 1 + δ))
      (gridGradNormSq_nonneg N hh_nn te2)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgrad4_sq (by positivity : 0 ≤ 3 + 9 / δ))
      (sq_nonneg (gridL4Norm N h te2))
    linarith only [hcross_le, h1, h2]
  have hcoeff1 : (1 / 3 : ℝ) / 2 = 1 / 6 := by norm_num
  have hcoeff2 : 1 / (2 * (1 / 3 : ℝ)) = 3 / 2 := by norm_num
  rw [hcoeff1, hcoeff2, hcross_eq] at hy
  have hsc1 := mul_le_mul_of_nonneg_left hcross_bd (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hsc2 := mul_le_mul_of_nonneg_left hgrad_hat_e (by norm_num : (0 : ℝ) ≤ 1 / 6)
  linarith only [hy, hsc1, hsc2]

private lemma energy_step_I2 {N : ℕ} {h B₂ : ℝ} (hh_nn : 0 ≤ h)
    (hat_e L_um te2 e1 e0 : GridVec N)
    (hhat_um_lap_inf : gridLinfNorm L_um ≤ B₂)
    (hnorm_hat_e : gridNormSq N h hat_e ≤ 6 * gridNormSq N h e1 + 3 * gridNormSq N h e0) :
    -gridInner N h (fun p ↦ hat_e p ⨯₃ L_um p) te2 ≤
      (1 / 2 : ℝ) * gridNormSq N h te2 +
      3 * B₂ ^ 2 * gridNormSq N h e1 + (3 / 2 : ℝ) * B₂ ^ 2 * gridNormSq N h e0 := by
  have h1 := (neg_le_abs _).trans
    (gridInner_le_young hh_nn zero_lt_one (fun p ↦ hat_e p ⨯₃ L_um p) te2)
  have hcr := gridNormSq_cross_vecLaplacian_le hh_nn hat_e L_um hhat_um_lap_inf
  have hm := mul_le_mul_of_nonneg_left hnorm_hat_e (by positivity : 0 ≤ (1 / 2 : ℝ) * B₂ ^ 2)
  have h1' : -gridInner N h (fun p ↦ hat_e p ⨯₃ L_um p) te2 ≤
      (1 / 2 : ℝ) * gridNormSq N h (fun p ↦ hat_e p ⨯₃ L_um p) +
        (1 / 2 : ℝ) * gridNormSq N h te2 := by
    convert h1 using 2; norm_num
  linarith only [h1', mul_le_mul_of_nonneg_left hcr (by norm_num : (0 : ℝ) ≤ 1 / 2), hm]

private lemma energy_step_I5 {N : ℕ} {h α B₁ : ℝ} (hh_nn : 0 ≤ h) (hα_nn : 0 ≤ α)
    (hat_um hat_e te2 e1 e0 : GridVec N)
    (hhat_um_grad_inf : gridGradLinfNorm N h hat_um ≤ B₁)
    (hnorm_hat_e : gridNormSq N h hat_e ≤ 6 * gridNormSq N h e1 + 3 * gridNormSq N h e0) :
    α * gridInner N h (fun p ↦ avgGradSq N h hat_um p • hat_e p) te2 ≤
      (1 / 2 : ℝ) * gridNormSq N h te2 +
      27 * α ^ 2 * B₁ ^ 4 * gridNormSq N h e1 +
      (27 / 2 : ℝ) * α ^ 2 * B₁ ^ 4 * gridNormSq N h e0 := by
  have hcs := abs_gridInner_avgGradSq_smul_le N hh_nn hat_um hat_e te2
  have hsq : gridGradLinfNorm N h hat_um ^ 2 ≤ B₁ ^ 2 :=
    pow_le_pow_left₀ (gridGradLinfNorm_nonneg N h _) hhat_um_grad_inf 2
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 3 * α))
      (gridL2Norm_nonneg N h hat_e))
    (gridL2Norm_nonneg N h te2)
  have h2 := mul_le_mul_of_nonneg_left hcs hα_nn
  have hmul : α * |gridInner N h (fun p ↦ avgGradSq N h hat_um p • hat_e p) te2| ≤
      3 * α * B₁ ^ 2 * gridL2Norm N h hat_e * gridL2Norm N h te2 := by
    linarith only [h1, h2]
  have hy : 3 * α * B₁ ^ 2 * gridL2Norm N h hat_e * gridL2Norm N h te2 ≤
      (9 / 2 : ℝ) * α ^ 2 * B₁ ^ 4 * gridNormSq N h hat_e + (1 / 2 : ℝ) * gridNormSq N h te2 := by
    rw [← gridL2Norm_sq N hh_nn, ← gridL2Norm_sq N hh_nn]
    nlinarith [sq_nonneg (3 * α * B₁ ^ 2 * gridL2Norm N h hat_e - gridL2Norm N h te2)]
  have hle := ((mul_le_mul_of_nonneg_left (le_abs_self _) hα_nn).trans hmul).trans hy
  have hm :=
    mul_le_mul_of_nonneg_left hnorm_hat_e (by positivity : 0 ≤ (9 / 2 : ℝ) * α ^ 2 * B₁ ^ 4)
  linarith only [hle, hm]

private lemma energy_step_I6 {N : ℕ} {h α δ γ₀ B₄ B₄_um g₀ g₁ t₀ t₁ s₀ s₁ Cδ : ℝ}
    (hh_nn : 0 ≤ h) (hα_nn : 0 ≤ α) (hγ_pos : 0 < γ₀)
    (hat_um hat_m hat_e te2 : GridVec N)
    (hhat_m_inf : gridLinfNorm hat_m ≤ Real.sqrt (alpha1Sq α))
    (hhat_m_grad4 : gridGradL4Norm N h hat_m ≤ B₄)
    (hhat_um_grad4 : gridGradL4Norm N h hat_um ≤ B₄_um)
    (hgrad_hat_e : gridGradNormSq N h hat_e ≤
      (1 + δ) * (6 * g₁ + 3 * g₀) + Cδ * (6 * t₁ + 3 * t₀) + (6 * s₁ + 3 * s₀)) :
    α * gridInner N h (fun p ↦ avgGradDot N h (hat_um + hat_m) hat_e p • hat_m p) te2 ≤
      (18 * (2 * α * (B₄_um + B₄) * Real.sqrt (alpha1Sq α)) ^ 2 / γ₀) *
          gridL4Norm N h te2 ^ 2 +
      (γ₀ / 72 : ℝ) * ((1 + δ) * (6 * g₁ + 3 * g₀) + Cδ * (6 * t₁ + 3 * t₀) +
        (6 * s₁ + 3 * s₀)) := by
  have hdot := abs_gridInner_avgGradDot_smul_le N hh_nn (hat_um + hat_m) hat_e hat_m te2
  have hgrad4_sum : gridGradL4Norm N h (hat_um + hat_m) ≤ B₄_um + B₄ :=
    (gridGradL4Norm_add_le N hh_nn hat_um hat_m).trans (add_le_add hhat_um_grad4 hhat_m_grad4)
  have h2le : 2 * gridGradL4Norm N h (hat_um + hat_m) * gridLinfNorm hat_m ≤
      2 * (B₄_um + B₄) * Real.sqrt (alpha1Sq α) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hgrad4_sum zero_le_two) hhat_m_inf
      (gridLinfNorm_nonneg _)
      (mul_nonneg zero_le_two ((gridGradL4Norm_nonneg N hh_nn _).trans hgrad4_sum))
  have hprod_le : α * |gridInner N h (fun p ↦
      avgGradDot N h (hat_um + hat_m) hat_e p • hat_m p) te2| ≤
      (2 * α * (B₄_um + B₄) * Real.sqrt (alpha1Sq α)) *
        gridGradL2Norm N h hat_e * gridL4Norm N h te2 := by
    calc α * |gridInner N h (fun p ↦
            avgGradDot N h (hat_um + hat_m) hat_e p • hat_m p) te2|
        ≤ α * (2 * gridGradL4Norm N h (hat_um + hat_m) * gridGradL2Norm N h hat_e *
            gridLinfNorm hat_m * gridL4Norm N h te2) :=
          mul_le_mul_of_nonneg_left hdot hα_nn
      _ = (α * (2 * gridGradL4Norm N h (hat_um + hat_m) * gridLinfNorm hat_m)) *
            gridGradL2Norm N h hat_e * gridL4Norm N h te2 := by ring
      _ ≤ (α * (2 * (B₄_um + B₄) * Real.sqrt (alpha1Sq α))) *
            gridGradL2Norm N h hat_e * gridL4Norm N h te2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2le hα_nn) (gridGradL2Norm_nonneg N h hat_e))
            (gridL4Norm_nonneg N hh_nn te2)
      _ = (2 * α * (B₄_um + B₄) * Real.sqrt (alpha1Sq α)) *
            gridGradL2Norm N h hat_e * gridL4Norm N h te2 := by ring
  have hy := young_mul_sq_div (a := gridGradL2Norm N h hat_e) (b := gridL4Norm N h te2)
    (K := 2 * α * (B₄_um + B₄) * Real.sqrt (alpha1Sq α)) hγ_pos
  rw [gridGradL2Norm_sq N hh_nn] at hy
  have hle := ((mul_le_mul_of_nonneg_left (le_abs_self _) hα_nn).trans hprod_le).trans hy
  have hgrad_le := mul_le_mul_of_nonneg_left hgrad_hat_e (by positivity : 0 ≤ (γ₀ / 72 : ℝ))
  linarith only [hle, hgrad_le]

/-- **Single-step discrete BDF2 energy estimate `(convergence-2)`** for Algorithm 2.2 on step `n`
(`n + 2`): pairs `error_evolution_eq` with `tilde_e (n + 2)` and absorbs `I₁..I₆` under `α > 3`,
the a-priori `‖\hat{\m}‖_∞ ≤ α₁` bound, and gradient/Sobolev estimates. -/
theorem energy_step_bound (N : ℕ) (hN : 0 < N) {k α Cδ B₁ B₂ B₄ B₄_um : ℝ}
    (hk : 0 < k) (hα : 3 < α) (hCδ : 0 ≤ Cδ)
    (um m tilde_m : ℕ → GridVec N) (n : ℕ)
    (hstep : IsAlg22Step N (1 / (N : ℝ)) k α (m n) (m (n + 1)) (m (n + 2)) (tilde_m (n + 2)))
    (hhat_m_inf :
      gridLinfNorm (extrapVec (m n) (m (n + 1))) ≤ Real.sqrt (alpha1Sq α))
    (hhat_m_grad4 :
      gridGradL4Norm N (1 / (N : ℝ)) (extrapVec (m n) (m (n + 1))) ≤ B₄)
    (hhat_um_grad_inf :
      gridGradLinfNorm N (1 / (N : ℝ)) (extrapVec (um n) (um (n + 1))) ≤ B₁)
    (hhat_um_grad4 :
      gridGradL4Norm N (1 / (N : ℝ)) (extrapVec (um n) (um (n + 1))) ≤ B₄_um)
    (hhat_um_lap_inf :
      gridLinfNorm (vecLaplacian N (1 / (N : ℝ)) (extrapVec (um n) (um (n + 1)))) ≤ B₂)
    {g₀ g₁ t₀ t₁ s₀ s₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁)
    (hproj_n : gridGradNormSq N (1 / (N : ℝ)) (um n - m n) ≤
      (1 + largeDampingDelta α) * g₀ + Cδ * t₀ + s₀)
    (hproj_n1 : gridGradNormSq N (1 / (N : ℝ)) (um (n + 1) - m (n + 1)) ≤
      (1 + largeDampingDelta α) * g₁ + Cδ * t₁ + s₁) :
    let h : ℝ := 1 / (N : ℝ)
    let δ : ℝ := largeDampingDelta α
    let γ₀ : ℝ := α - 3
    let e : ℕ → GridVec N := fun q ↦ um q - m q
    let te : ℕ → GridVec N := fun q ↦ um q - tilde_m q
    let C_rhs := energyStepConst α δ Cδ B₁ B₂ B₄ B₄_um
    (1 / (4 * k)) * (gridNormSq N h (te (n + 2)) - gridNormSq N h (e (n + 1)) +
        gridNormSq N h ((2 : ℝ) • te (n + 2) - e (n + 1)) -
        gridNormSq N h ((2 : ℝ) • e (n + 1) - e n)) +
      ((3 / 2 : ℝ) * (1 + δ) * (1 + γ₀ / 12) + γ₀ / 4) * gridGradNormSq N h (te (n + 2)) -
      (1 + δ) * (1 + γ₀ / 12) * (g₁ + (1 / 2 : ℝ) * g₀) ≤
      C_rhs * (gridNormSq N h (te (n + 2)) + t₁ + t₀ +
          gridNormSq N h (e (n + 1)) + gridNormSq N h (e n)) +
        (1 + γ₀ / 12) * (s₁ + s₀ / 2) +
        (1 / 2 : ℝ) * gridNormSq N h (truncError N h k α um n) := by
  intro h δ γ₀ e te C_rhs
  have hh_nn : 0 ≤ h := div_nonneg zero_le_one (Nat.cast_nonneg N)
  obtain ⟨hγ_pos, hδ_pos, hα₁_bd, hcoeff_α⟩ := large_damping_coeff_ineq hα
  have hα_nn : 0 ≤ α := by linarith only [hα]
  have hα₁_nn : 0 ≤ alpha1Sq α := by rw [alpha1Sq_def]; linarith only [hγ_pos]
  let hat_m := extrapVec (m n) (m (n + 1))
  let hat_um := extrapVec (um n) (um (n + 1))
  let hat_e := extrapVec (e n) (e (n + 1))
  let te2 := te (n + 2)
  have herr_eq := error_evolution_eq N h k α um m tilde_m n hstep
  have hinner_eq : gridInner N h
      ((3 / (2 * k)) • te2 - (2 / k) • e (n + 1) + (1 / (2 * k)) • e n) te2 =
      (-gridInner N h (fun p ↦ hat_m p ⨯₃ vecLaplacian N h hat_e p) te2) +
      (-gridInner N h (fun p ↦ hat_e p ⨯₃ vecLaplacian N h hat_um p) te2) +
      gridInner N h (truncError N h k α um n) te2 +
      α * gridInner N h (vecLaplacian N h te2) te2 +
      α * gridInner N h (fun p ↦ avgGradSq N h hat_um p • hat_e p) te2 +
      α * gridInner N h (fun p ↦ avgGradDot N h (hat_um + hat_m) hat_e p • hat_m p) te2 := by
    have hfun : ((3 / (2 * k)) • te2 - (2 / k) • e (n + 1) + (1 / (2 * k)) • e n) =
        (-(fun p ↦ hat_m p ⨯₃ vecLaplacian N h hat_e p)) +
        (-(fun p ↦ hat_e p ⨯₃ vecLaplacian N h hat_um p)) +
        truncError N h k α um n +
        α • vecLaplacian N h te2 +
        α • (fun p ↦ avgGradSq N h hat_um p • hat_e p) +
        α • (fun p ↦ avgGradDot N h (hat_um + hat_m) hat_e p • hat_m p) := by
      ext p a
      have hp := congrFun (herr_eq p) a
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
      dsimp only [te2, te, e, hat_m, hat_um, hat_e] at hp ⊢
      simp only [Pi.sub_apply] at hp ⊢
      rw [hp]
      ring
    rw [hfun, gridInner_add_left, gridInner_add_left, gridInner_add_left, gridInner_add_left,
      gridInner_add_left, gridInner_smul_left, gridInner_smul_left, gridInner_smul_left]
    have hneg1 : gridInner N h (-(fun p ↦ hat_m p ⨯₃ vecLaplacian N h hat_e p)) te2 =
        -gridInner N h (fun p ↦ hat_m p ⨯₃ vecLaplacian N h hat_e p) te2 := by
      rw [show -(fun p ↦ hat_m p ⨯₃ vecLaplacian N h hat_e p) =
        (-1 : ℝ) • (fun p ↦ hat_m p ⨯₃ vecLaplacian N h hat_e p) by ext p a; simp,
        gridInner_smul_left]; ring
    have hneg2 : gridInner N h (-(fun p ↦ hat_e p ⨯₃ vecLaplacian N h hat_um p)) te2 =
        -gridInner N h (fun p ↦ hat_e p ⨯₃ vecLaplacian N h hat_um p) te2 := by
      rw [show -(fun p ↦ hat_e p ⨯₃ vecLaplacian N h hat_um p) =
        (-1 : ℝ) • (fun p ↦ hat_e p ⨯₃ vecLaplacian N h hat_um p) by ext p a; simp,
        gridInner_smul_left]; ring
    rw [hneg1, hneg2]
  have hlhs_ge : (1 / (4 * k)) * (gridNormSq N h te2 - gridNormSq N h (e (n + 1)) +
      gridNormSq N h ((2 : ℝ) • te2 - e (n + 1)) - gridNormSq N h ((2 : ℝ) • e (n + 1) - e n)) ≤
      gridInner N h ((3 / (2 * k)) • te2 - (2 / k) • e (n + 1) + (1 / (2 * k)) • e n) te2 := by
    rw [gridInner_bdf2_identity N h k hk.ne' te2 (e (n + 1)) (e n)]
    have hrem_nn : 0 ≤ (1 / (4 * k)) * gridNormSq N h (te2 - (2 : ℝ) • e (n + 1) + e n) :=
      mul_nonneg (by positivity) (gridNormSq_nonneg N hh_nn _)
    linarith only [hrem_nn]
  have hgrad_hat_e : gridGradNormSq N h hat_e ≤
      (1 + δ) * (6 * g₁ + 3 * g₀) + Cδ * (6 * t₁ + 3 * t₀) + (6 * s₁ + 3 * s₀) := by
    have h2sub := gridGradNormSq_two_sub_le N hh_nn (e (n + 1)) (e n)
    dsimp only [hat_e]; rw [extrapVec_def]
    linarith only [h2sub, hproj_n, hproj_n1]
  have hI₁ := energy_step_I1 hh_nn hδ_pos hat_m hat_e te2 hhat_m_inf hhat_m_grad4
    hgrad_hat_e hα₁_nn
  have hnorm_hat_e : gridNormSq N h hat_e ≤
      6 * gridNormSq N h (e (n + 1)) + 3 * gridNormSq N h (e n) := by
    dsimp only [hat_e]; rw [extrapVec_def]
    exact gridNormSq_two_sub_le N hh_nn (e (n + 1)) (e n)
  have hI₂ := energy_step_I2 hh_nn hat_e (vecLaplacian N h hat_um) te2 (e (n + 1)) (e n)
    hhat_um_lap_inf hnorm_hat_e
  have hI₃ : gridInner N h (truncError N h k α um n) te2 ≤
      (1 / 2 : ℝ) * gridNormSq N h te2 + (1 / 2 : ℝ) * gridNormSq N h (truncError N h k α um n) :=
    (le_abs_self _).trans (gridInner_le_young hh_nn zero_lt_one _ _) |>.trans_eq (by ring)
  have hI₄ : α * gridInner N h (vecLaplacian N h te2) te2 = -α * gridGradNormSq N h te2 := by
    rw [gridInner_vecLaplacian_self]; ring
  have hI₅ := energy_step_I5 hh_nn hα_nn hat_um hat_e te2 (e (n + 1)) (e n)
    hhat_um_grad_inf hnorm_hat_e
  have hI₆ := energy_step_I6 hh_nn hα_nn hγ_pos hat_um hat_m hat_e te2 hhat_m_inf hhat_m_grad4
    hhat_um_grad4 hgrad_hat_e
  obtain ⟨hM_sob_pos, hε_pos, hC_te2, hC_t, hC_e⟩ :=
    energyStepConst_parts (B₁ := B₁) (B₂ := B₂) (B₄ := B₄) (B₄_um := B₄_um) hα hδ_pos hCδ
  set K₆ : ℝ := 2 * α * (B₄_um + B₄) * Real.sqrt (alpha1Sq α)
  set M_sob : ℝ := (3 / 2 : ℝ) * (3 + 9 / δ) * B₄ ^ 2 + 18 * K₆ ^ 2 / γ₀ + 1
  set ε : ℝ := (γ₀ / 12) / M_sob
  have hsob := mul_le_mul_of_nonneg_left (gridL4Norm_sq_le_young N hN hε_pos te2) hM_sob_pos.le
  rw [mul_add, ← mul_assoc M_sob ε,
    show M_sob * ε = γ₀ / 12 by dsimp [ε]; exact mul_div_cancel₀ _ hM_sob_pos.ne'] at hsob
  have hl4_comb : ((3 / 2 : ℝ) * (3 + 9 / δ) * B₄ ^ 2 + 18 * K₆ ^ 2 / γ₀) *
      gridL4Norm N h te2 ^ 2 ≤
      M_sob * (2 * (48 : ℝ) ^ 2 + (48 : ℝ) ^ 8 / ε ^ 3) * gridNormSq N h te2 +
        (γ₀ / 12) * gridGradNormSq N h te2 := by
    have hle : ((3 / 2 : ℝ) * (3 + 9 / δ) * B₄ ^ 2 + 18 * K₆ ^ 2 / γ₀) *
        gridL4Norm N h te2 ^ 2 ≤ M_sob * gridL4Norm N h te2 ^ 2 :=
      mul_le_mul_of_nonneg_right (by dsimp [M_sob]; linarith only) (sq_nonneg _)
    exact hle.trans (hsob.trans_eq (by ring))
  have hgrad_te2_bd : (3 / 2 : ℝ) * (1 + δ) * (1 + γ₀ / 12) + γ₀ / 4 ≤
      α - (3 / 2 : ℝ) * (1 + δ) * alpha1Sq α - γ₀ / 12 := by
    have ha := hcoeff_α
    change (3 / 2 : ℝ) * (1 + δ) * (1 + γ₀ / 12) + γ₀ / 4 ≤
      α - (3 / 2 : ℝ) * alpha1Sq α * (1 + δ) - γ₀ / 12 at ha
    linarith only [ha]
  have hgrad_te2_mul :=
    mul_le_mul_of_nonneg_right hgrad_te2_bd (gridGradNormSq_nonneg N hh_nn te2)
  have ht_sum : (1 / 6 + γ₀ / 72) * Cδ * (6 * t₁ + 3 * t₀) ≤
      C_rhs * (t₁ + t₀) := by
    have h1 : (1 / 6 + γ₀ / 72) * Cδ * (6 * t₁ + 3 * t₀) ≤
        (1 + γ₀ / 12) * Cδ * (t₁ + t₀) := by
      have heq : (1 / 6 + γ₀ / 72) * Cδ * (6 * t₁ + 3 * t₀) =
          (1 + γ₀ / 12) * Cδ * (t₁ + (1 / 2 : ℝ) * t₀) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by linarith only [ht₀]) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right hC_t (add_nonneg ht₁ ht₀))
  have he_sum : (3 * B₂ ^ 2 + 27 * α ^ 2 * B₁ ^ 4) * gridNormSq N h (e (n + 1)) +
      ((3 / 2 : ℝ) * B₂ ^ 2 + (27 / 2 : ℝ) * α ^ 2 * B₁ ^ 4) * gridNormSq N h (e n) ≤
      C_rhs * (gridNormSq N h (e (n + 1)) + gridNormSq N h (e n)) := by
    have hle1 := mul_le_mul_of_nonneg_right hC_e (gridNormSq_nonneg N hh_nn (e (n + 1)))
    have hle2 : ((3 / 2 : ℝ) * B₂ ^ 2 + (27 / 2 : ℝ) * α ^ 2 * B₁ ^ 4) * gridNormSq N h (e n) ≤
        (3 * B₂ ^ 2 + 27 * α ^ 2 * B₁ ^ 4) * gridNormSq N h (e n) :=
      mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg B₂, sq_nonneg (α * B₁ ^ 2)])
        (gridNormSq_nonneg N hh_nn (e n))
    have hle3 := mul_le_mul_of_nonneg_right hC_e (gridNormSq_nonneg N hh_nn (e n))
    linarith only [hle1, hle2, hle3]
  have hte2_sum : (M_sob * (2 * (48 : ℝ) ^ 2 + (48 : ℝ) ^ 8 / ε ^ 3) + 3 / 2) *
      gridNormSq N h te2 ≤ C_rhs * gridNormSq N h te2 :=
    mul_le_mul_of_nonneg_right hC_te2 (gridNormSq_nonneg N hh_nn te2)
  have h123 :
      gridInner N h ((3 / (2 * k)) • te2 - (2 / k) • e (n + 1) + (1 / (2 * k)) • e n) te2 ≤
      ((3 / 2 : ℝ) * (1 + δ) * alpha1Sq α - α) * gridGradNormSq N h te2 +
      ((3 / 2 : ℝ) * (3 + 9 / δ) * B₄ ^ 2 + 18 * K₆ ^ 2 / γ₀) * gridL4Norm N h te2 ^ 2 +
      (3 / 2 : ℝ) * gridNormSq N h te2 +
      (1 / 6 + γ₀ / 72) * ((1 + δ) * (6 * g₁ + 3 * g₀) + Cδ * (6 * t₁ + 3 * t₀) +
        (6 * s₁ + 3 * s₀)) +
      ((3 * B₂ ^ 2 + 27 * α ^ 2 * B₁ ^ 4) * gridNormSq N h (e (n + 1)) +
        ((3 / 2 : ℝ) * B₂ ^ 2 + (27 / 2 : ℝ) * α ^ 2 * B₁ ^ 4) * gridNormSq N h (e n)) +
      (1 / 2 : ℝ) * gridNormSq N h (truncError N h k α um n) := by
    rw [hinner_eq]
    have hsum1 : -gridInner N h (fun p ↦ hat_m p ⨯₃ vecLaplacian N h hat_e p) te2 +
        α * gridInner N h (vecLaplacian N h te2) te2 +
        α * gridInner N h (fun p ↦ avgGradDot N h (hat_um + hat_m) hat_e p • hat_m p) te2 ≤
        ((3 / 2 : ℝ) * (1 + δ) * alpha1Sq α - α) * gridGradNormSq N h te2 +
        ((3 / 2 : ℝ) * (3 + 9 / δ) * B₄ ^ 2 + 18 * K₆ ^ 2 / γ₀) * gridL4Norm N h te2 ^ 2 +
        (1 / 6 + γ₀ / 72) * ((1 + δ) * (6 * g₁ + 3 * g₀) + Cδ * (6 * t₁ + 3 * t₀) +
          (6 * s₁ + 3 * s₀)) := by
      have hI6' : α * gridInner N h (fun p ↦
            avgGradDot N h (hat_um + hat_m) hat_e p • hat_m p) te2 ≤
          (18 * K₆ ^ 2 / γ₀) * gridL4Norm N h te2 ^ 2 +
          (γ₀ / 72 : ℝ) * ((1 + δ) * (6 * g₁ + 3 * g₀) + Cδ * (6 * t₁ + 3 * t₀) +
            (6 * s₁ + 3 * s₀)) := hI₆
      linarith only [hI₁, hI₄, hI6']
    have hsum2 : -gridInner N h (fun p ↦ hat_e p ⨯₃ vecLaplacian N h hat_um p) te2 +
        gridInner N h (truncError N h k α um n) te2 +
        α * gridInner N h (fun p ↦ avgGradSq N h hat_um p • hat_e p) te2 ≤
        (3 / 2 : ℝ) * gridNormSq N h te2 +
        ((3 * B₂ ^ 2 + 27 * α ^ 2 * B₁ ^ 4) * gridNormSq N h (e (n + 1)) +
          ((3 / 2 : ℝ) * B₂ ^ 2 + (27 / 2 : ℝ) * α ^ 2 * B₁ ^ 4) * gridNormSq N h (e n)) +
        (1 / 2 : ℝ) * gridNormSq N h (truncError N h k α um n) := by
      linarith only [hI₂, hI₃, hI₅]
    linarith only [hsum1, hsum2]
  have hsplit_eq : (1 / 6 + γ₀ / 72) * ((1 + δ) * (6 * g₁ + 3 * g₀) + Cδ * (6 * t₁ + 3 * t₀) +
        (6 * s₁ + 3 * s₀)) =
      (1 + δ) * (1 + γ₀ / 12) * (g₁ + (1 / 2 : ℝ) * g₀) +
      (1 / 6 + γ₀ / 72) * Cδ * (6 * t₁ + 3 * t₀) +
      (1 + γ₀ / 12) * (s₁ + s₀ / 2) := by ring
  have hgrad_abs : ((3 / 2 : ℝ) * (1 + δ) * alpha1Sq α - α) * gridGradNormSq N h te2 +
      (γ₀ / 12) * gridGradNormSq N h te2 ≤
      -((3 / 2 : ℝ) * (1 + δ) * (1 + γ₀ / 12) + γ₀ / 4) * gridGradNormSq N h te2 := by
    linarith only [hgrad_te2_mul]
  have hcomb :
      gridInner N h ((3 / (2 * k)) • te2 - (2 / k) • e (n + 1) + (1 / (2 * k)) • e n) te2 ≤
      C_rhs * (gridNormSq N h te2 + t₁ + t₀ + gridNormSq N h (e (n + 1)) +
        gridNormSq N h (e n)) + (1 + γ₀ / 12) * (s₁ + s₀ / 2) +
        (1 / 2 : ℝ) * gridNormSq N h (truncError N h k α um n) +
        (1 + δ) * (1 + γ₀ / 12) * (g₁ + (1 / 2 : ℝ) * g₀) -
        ((3 / 2 : ℝ) * (1 + δ) * (1 + γ₀ / 12) + γ₀ / 4) * gridGradNormSq N h te2 := by
    rw [hsplit_eq] at h123
    linarith only [h123, hl4_comb, hgrad_abs, hte2_sum, ht_sum, he_sum]
  change (1 / (4 * k)) * (gridNormSq N h te2 - gridNormSq N h (e (n + 1)) +
      gridNormSq N h ((2 : ℝ) • te2 - e (n + 1)) - gridNormSq N h ((2 : ℝ) • e (n + 1) - e n)) +
      ((3 / 2 : ℝ) * (1 + δ) * (1 + γ₀ / 12) + γ₀ / 4) * gridGradNormSq N h te2 -
      (1 + δ) * (1 + γ₀ / 12) * (g₁ + (1 / 2 : ℝ) * g₀) ≤
      C_rhs * (gridNormSq N h te2 + t₁ + t₀ + gridNormSq N h (e (n + 1)) +
        gridNormSq N h (e n)) +
      (1 + γ₀ / 12) * (s₁ + s₀ / 2) +
      (1 / 2 : ℝ) * gridNormSq N h (truncError N h k α um n)
  linarith only [hlhs_ge, hcomb]

end EnergyStepEstimate

/-! ### 4. Sphere-Projection Step Refinement `(convergence-5-3)` -/

section ProjectionStepRefinement

/-- **Projection-step L2 refinement `(convergence-4-3)`**: lifts `(1/(4k))(‖\tilde{e}^{n+2}‖_2^2 +
‖2\tilde{e}^{n+2} - e^{n+1}‖_2^2)` down to `e^{n+2}` and `‖\tilde{e}^{n+2} - e^{n+2}‖_2^2`,
handling both `n = 0` (Cauchy–Schwarz/Young on `e^1`) and `n ≥ 1` (`proj_cross_time_inner_le`). -/
theorem projection_l2_lower_bound (N : ℕ) (hN : 0 < N) {C₂ k : ℝ} (hC₂ : 0 < C₂)
    (hk_pos : 0 < k) (hk_le13 : k ≤ (1 / 13 : ℝ) ^ 4)
    (hk_small : 540 * Real.sqrt C₂ * k ^ (1 / 8 : ℝ) ≤ 1)
    (hk_C₂ : k ≤ C₂ * (1 / (N : ℝ)))
    (um tilde_m : ℕ → GridVec N) (n : ℕ)
    (m_sol : ℕ → GridVec N)
    (hm2 : m_sol (n + 2) = projUnitSphere (tilde_m (n + 2)))
    (hum2 : ∀ p, vecNorm (um (n + 2) p) = 1)
    (hl2_2 : gridL2Norm N (1 / (N : ℝ)) (um (n + 2) - tilde_m (n + 2)) ≤ 2 * k ^ (15 / 8 : ℝ))
    (hgrad_2 : gridGradL2Norm N (1 / (N : ℝ)) (um (n + 2) - tilde_m (n + 2)) ≤
      (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ))
    (h_prev : n = 0 ∨ (m_sol (n + 1) = projUnitSphere (tilde_m (n + 1)) ∧
      (∀ p, vecNorm (um (n + 1) p) = 1) ∧
      gridL2Norm N (1 / (N : ℝ)) (um (n + 1) - tilde_m (n + 1)) ≤ 2 * k ^ (15 / 8 : ℝ) ∧
      gridGradL2Norm N (1 / (N : ℝ)) (um (n + 1) - tilde_m (n + 1)) ≤
        (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ) ∧
      gridLinfNorm (um (n + 2) - um (n + 1)) ≤ (1 / 4 : ℝ) * k ^ (7 / 8 : ℝ))) :
    let h : ℝ := 1 / (N : ℝ)
    let e : ℕ → GridVec N := fun q ↦ um q - m_sol q
    let te : ℕ → GridVec N := fun q ↦ um q - tilde_m q
    gridNormSq N h (e (n + 2)) - gridNormSq N h (e (n + 1)) +
      gridNormSq N h ((2 : ℝ) • e (n + 2) - e (n + 1)) -
      gridNormSq N h ((2 : ℝ) • e (n + 1) - e n) +
      gridNormSq N h (te (n + 2) - e (n + 2)) ≤
    gridNormSq N h (te (n + 2)) - gridNormSq N h (e (n + 1)) +
      gridNormSq N h ((2 : ℝ) • te (n + 2) - e (n + 1)) -
      gridNormSq N h ((2 : ℝ) • e (n + 1) - e n) +
      k * gridNormSq N h (e (n + 2)) + k * gridNormSq N h (e (n + 1)) +
      (if n = 0 then 2 * gridNormSq N h (e 1) else 0) := by
  intro h e te
  have hh_nn : 0 ≤ h := div_nonneg zero_le_one (Nat.cast_nonneg N)
  have hk_le1 : k ≤ 1 := hk_le13.trans (by norm_num)
  have hk14_le : k ^ (1 / 4 : ℝ) ≤ 1 / 13 := by
    have hr := Real.rpow_le_rpow hk_pos.le hk_le13 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (1 / 13 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at hr
    simpa using hr
  have hk14_nn : 0 ≤ k ^ (1 / 4 : ℝ) := Real.rpow_nonneg hk_pos.le _
  have hk54_eq : k ^ (5 / 4 : ℝ) = k * k ^ (1 / 4 : ℝ) := by
    calc k ^ (5 / 4 : ℝ) = k ^ (1 + 1 / 4 : ℝ) := by norm_num
      _ = k ^ (1 : ℝ) * k ^ (1 / 4 : ℝ) := Real.rpow_add hk_pos 1 (1 / 4)
      _ = k * k ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]
  have hk54_nn : 0 ≤ k ^ (5 / 4 : ℝ) := Real.rpow_nonneg hk_pos.le _
  have hk54_le : 9 * k ^ (5 / 4 : ℝ) ≤ k := by
    rw [hk54_eq]; nlinarith [hk_pos]
  have hl2_stab := proj_l2_stability N hN hC₂ hk_pos hk_le1 hk_small hk_C₂
    (um (n + 2)) (tilde_m (n + 2)) hum2 hl2_2 hgrad_2
  dsimp only at hl2_stab
  rw [← hm2] at hl2_stab
  have hcr22 := proj_cross_time_inner_le N hN hC₂ hk_pos hk_le1 hk_small hk_C₂
    (um (n + 2)) (um (n + 2)) (tilde_m (n + 2)) (tilde_m (n + 2)) hum2 hum2 hl2_2 hgrad_2
    hl2_2 hgrad_2 (by
      rw [sub_self, show (gridLinfNorm (0 : GridVec N)) = 0 from
        le_antisymm ((gridLinfNorm_le_iff le_rfl).mpr fun _ ↦ by rw [Pi.zero_apply, vecNorm_zero])
          (gridLinfNorm_nonneg _)]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg hk_pos.le _))
  dsimp only at hcr22
  rw [← hm2] at hcr22
  have hexp_sq :
      gridNormSq N h ((2 : ℝ) • te (n + 2) - e (n + 1)) =
        gridNormSq N h ((2 : ℝ) • e (n + 2) - e (n + 1)) +
        8 * gridInner N h (te (n + 2) - e (n + 2)) (e (n + 2)) -
        4 * gridInner N h (te (n + 2) - e (n + 2)) (e (n + 1)) +
        4 * gridNormSq N h (te (n + 2) - e (n + 2)) := by
    have hsplit : (2 : ℝ) • te (n + 2) - e (n + 1) =
        ((2 : ℝ) • e (n + 2) - e (n + 1)) + (2 : ℝ) • (te (n + 2) - e (n + 2)) := by
      ext p a; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsplit, gridNormSq_add, gridNormSq_smul, gridInner_smul_right, gridInner_comm,
      gridInner_sub_right, gridInner_smul_right]
    ring
  rcases h_prev with rfl | ⟨hm1, hum1, hl2_1, hgrad_1, hdum⟩
  · have hcr21 : 4 * |gridInner N h (te 2 - e 2) (e 1)| ≤
        2 * gridNormSq N h (te 2 - e 2) + 2 * gridNormSq N h (e 1) := by
      have hy := gridInner_le_young hh_nn zero_lt_one (te 2 - e 2) (e 1)
      linarith
    have h1 : 8 * |gridInner N h (te 2 - e 2) (e 2)| ≤
        8 * k ^ (5 / 4 : ℝ) * gridNormSq N h (e 2) +
          8 * k ^ (1 / 4 : ℝ) * gridNormSq N h (te 2 - e 2) := by
      have h8 := mul_le_mul_of_nonneg_left hcr22 (by norm_num : (0 : ℝ) ≤ 8)
      dsimp only [te, e] at h8 ⊢
      linarith
    have hc_ge : 1 * gridNormSq N h (te 2 - e 2) ≤
        (3 - 9 * k ^ (1 / 4 : ℝ)) * gridNormSq N h (te 2 - e 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (gridNormSq_nonneg N hh_nn _)
    have he2_ge : (1 - k) * gridNormSq N h (e 2) ≤
        (1 - 9 * k ^ (5 / 4 : ℝ)) * gridNormSq N h (e 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (gridNormSq_nonneg N hh_nn _)
    have he1_nn : 0 ≤ k * gridNormSq N h (e 1) :=
      mul_nonneg hk_pos.le (gridNormSq_nonneg N hh_nn _)
    have h_abs1 : -8 * gridInner N h (te 2 - e 2) (e 2) ≤
        8 * |gridInner N h (te 2 - e 2) (e 2)| := by
      nlinarith [neg_le_abs (gridInner N h (te 2 - e 2) (e 2))]
    have h_abs2 : 4 * gridInner N h (te 2 - e 2) (e 1) ≤
        4 * |gridInner N h (te 2 - e 2) (e 1)| := by
      nlinarith [le_abs_self (gridInner N h (te 2 - e 2) (e 1))]
    dsimp only [e, te] at hl2_stab hcr21 hexp_sq hc_ge he2_ge he1_nn h1 h_abs1 h_abs2 ⊢
    simp only [↓reduceIte, zero_add] at hexp_sq ⊢
    linarith
  · have hcr21 := proj_cross_time_inner_le N hN hC₂ hk_pos hk_le1 hk_small hk_C₂
      (um (n + 2)) (um (n + 1)) (tilde_m (n + 2)) (tilde_m (n + 1)) hum2 hum1 hl2_2 hgrad_2
      hl2_1 hgrad_1 hdum
    dsimp only at hcr21
    rw [← hm2, ← hm1] at hcr21
    have h8 : 8 * |gridInner N h (te (n + 2) - e (n + 2)) (e (n + 2))| ≤
        8 * k ^ (5 / 4 : ℝ) * gridNormSq N h (e (n + 2)) +
          8 * k ^ (1 / 4 : ℝ) * gridNormSq N h (te (n + 2) - e (n + 2)) := by
      have hm := mul_le_mul_of_nonneg_left hcr22 (by norm_num : (0 : ℝ) ≤ 8)
      dsimp only [te, e] at hm ⊢; linarith
    have h4 : 4 * |gridInner N h (te (n + 2) - e (n + 2)) (e (n + 1))| ≤
        4 * k ^ (5 / 4 : ℝ) * gridNormSq N h (e (n + 1)) +
          4 * k ^ (1 / 4 : ℝ) * gridNormSq N h (te (n + 2) - e (n + 2)) := by
      have hm := mul_le_mul_of_nonneg_left hcr21 (by norm_num : (0 : ℝ) ≤ 4)
      dsimp only [te, e] at hm ⊢; linarith
    have h_abs1 : -8 * gridInner N h (te (n + 2) - e (n + 2)) (e (n + 2)) ≤
        8 * |gridInner N h (te (n + 2) - e (n + 2)) (e (n + 2))| := by
      nlinarith [neg_le_abs (gridInner N h (te (n + 2) - e (n + 2)) (e (n + 2)))]
    have h_abs2 : 4 * gridInner N h (te (n + 2) - e (n + 2)) (e (n + 1)) ≤
        4 * |gridInner N h (te (n + 2) - e (n + 2)) (e (n + 1))| := by
      nlinarith [le_abs_self (gridInner N h (te (n + 2) - e (n + 2)) (e (n + 1)))]
    have hc_ge : 1 * gridNormSq N h (te (n + 2) - e (n + 2)) ≤
        (5 - 13 * k ^ (1 / 4 : ℝ)) * gridNormSq N h (te (n + 2) - e (n + 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (gridNormSq_nonneg N hh_nn _)
    have he2_ge : (1 - k) * gridNormSq N h (e (n + 2)) ≤
        (1 - 9 * k ^ (5 / 4 : ℝ)) * gridNormSq N h (e (n + 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (gridNormSq_nonneg N hh_nn _)
    have he1_ge : (1 - k) * gridNormSq N h (e (n + 1)) ≤
        (1 - 4 * k ^ (5 / 4 : ℝ)) * gridNormSq N h (e (n + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (gridNormSq_nonneg N hh_nn _)
    have hite_ge : (if n = 0 then 2 * gridNormSq N h (e 1) else 0) ≥ 0 := by
      split_ifs
      · exact mul_nonneg zero_le_two (gridNormSq_nonneg N hh_nn _)
      · exact le_rfl
    dsimp only [e, te] at hl2_stab h8 h4 hexp_sq h_abs1 h_abs2 hc_ge he2_ge he1_ge hite_ge ⊢
    linarith

/-- **Refined single-step projection-energy inequality `(convergence-5-3)`**: combines
`4 * k * energy_step_bound` with `projection_l2_lower_bound` and `‖\tilde{e}^p‖_2^2 ≤
2 ‖e^p‖_2^2 + 2 ‖\tilde{e}^p - e^p‖_2^2`. -/
theorem projection_step_refine (N : ℕ) (hN : 0 < N) {C₂ k α Cδ B₁ B₂ B₄ B₄_um : ℝ}
    (hC₂ : 0 < C₂) (hk_pos : 0 < k) (hk_le13 : k ≤ (1 / 13 : ℝ) ^ 4) (hα : 3 < α)
    (hCδ : 0 ≤ Cδ)
    (hk_small : 540 * Real.sqrt C₂ * k ^ (1 / 8 : ℝ) ≤ 1)
    (hk_C₂ : k ≤ C₂ * (1 / (N : ℝ)))
    (um m_sol tilde_m : ℕ → GridVec N) (n : ℕ)
    (hstep : IsAlg22Step N (1 / (N : ℝ)) k α (m_sol n) (m_sol (n + 1))
      (m_sol (n + 2)) (tilde_m (n + 2)))
    (hm2 : m_sol (n + 2) = projUnitSphere (tilde_m (n + 2)))
    (hum2 : ∀ p, vecNorm (um (n + 2) p) = 1)
    (hl2_2 : gridL2Norm N (1 / (N : ℝ)) (um (n + 2) - tilde_m (n + 2)) ≤ 2 * k ^ (15 / 8 : ℝ))
    (hgrad_2 : gridGradL2Norm N (1 / (N : ℝ)) (um (n + 2) - tilde_m (n + 2)) ≤
      (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ))
    (h_prev : n = 0 ∨ (m_sol (n + 1) = projUnitSphere (tilde_m (n + 1)) ∧
      (∀ p, vecNorm (um (n + 1) p) = 1) ∧
      gridL2Norm N (1 / (N : ℝ)) (um (n + 1) - tilde_m (n + 1)) ≤ 2 * k ^ (15 / 8 : ℝ) ∧
      gridGradL2Norm N (1 / (N : ℝ)) (um (n + 1) - tilde_m (n + 1)) ≤
        (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ) ∧
      gridLinfNorm (um (n + 2) - um (n + 1)) ≤ (1 / 4 : ℝ) * k ^ (7 / 8 : ℝ)))
    (hhat_m_inf :
      gridLinfNorm (extrapVec (m_sol n) (m_sol (n + 1))) ≤ Real.sqrt (alpha1Sq α))
    (hhat_m_grad4 :
      gridGradL4Norm N (1 / (N : ℝ)) (extrapVec (m_sol n) (m_sol (n + 1))) ≤ B₄)
    (hhat_um_grad_inf :
      gridGradLinfNorm N (1 / (N : ℝ)) (extrapVec (um n) (um (n + 1))) ≤ B₁)
    (hhat_um_grad4 :
      gridGradL4Norm N (1 / (N : ℝ)) (extrapVec (um n) (um (n + 1))) ≤ B₄_um)
    (hhat_um_lap_inf :
      gridLinfNorm (vecLaplacian N (1 / (N : ℝ)) (extrapVec (um n) (um (n + 1)))) ≤ B₂)
    {g₀ g₁ t₀ t₁ s₀ s₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁)
    (hproj_n : gridGradNormSq N (1 / (N : ℝ)) (um n - m_sol n) ≤
      (1 + largeDampingDelta α) * g₀ + Cδ * t₀ + s₀)
    (hproj_n1 : gridGradNormSq N (1 / (N : ℝ)) (um (n + 1) - m_sol (n + 1)) ≤
      (1 + largeDampingDelta α) * g₁ + Cδ * t₁ + s₁)
    {c₀ c₁ : ℝ}
    (ht_c0 : t₀ ≤ 2 * gridNormSq N (1 / (N : ℝ)) (um n - m_sol n) + 2 * c₀)
    (ht_c1 : t₁ ≤ 2 * gridNormSq N (1 / (N : ℝ)) (um (n + 1) - m_sol (n + 1)) + 2 * c₁) :
    let h : ℝ := 1 / (N : ℝ)
    let δ : ℝ := largeDampingDelta α
    let γ₀ : ℝ := α - 3
    let e : ℕ → GridVec N := fun q ↦ um q - m_sol q
    let te : ℕ → GridVec N := fun q ↦ um q - tilde_m q
    let c₂ : ℝ := gridNormSq N h (te (n + 2) - e (n + 2))
    let C_rhs := energyStepConst α δ Cδ B₁ B₂ B₄ B₄_um
    gridNormSq N h (e (n + 2)) - gridNormSq N h (e (n + 1)) +
      gridNormSq N h ((2 : ℝ) • e (n + 2) - e (n + 1)) -
      gridNormSq N h ((2 : ℝ) • e (n + 1) - e n) + c₂ +
      4 * k * ((3 / 2 : ℝ) * (1 + δ) * (1 + γ₀ / 12) + γ₀ / 4) *
        gridGradNormSq N h (te (n + 2)) -
      4 * k * (1 + δ) * (1 + γ₀ / 12) * (g₁ + (1 / 2 : ℝ) * g₀) ≤
      (8 * k * C_rhs + k) * gridNormSq N h (e (n + 2)) +
      (12 * k * C_rhs + k) * gridNormSq N h (e (n + 1)) +
      (12 * k * C_rhs) * gridNormSq N h (e n) +
      (8 * k * C_rhs) * (c₂ + c₁ + c₀) +
      4 * k * (1 + γ₀ / 12) * (s₁ + s₀ / 2) +
      2 * k * gridNormSq N h (truncError N h k α um n) +
      (if n = 0 then 2 * gridNormSq N h (e 1) else 0) := by
  intro h δ γ₀ e te c₂ C_rhs
  have hh_nn : 0 ≤ h := div_nonneg zero_le_one (Nat.cast_nonneg N)
  have hδ_pos := (large_damping_coeff_ineq hα).2.1
  have hC_rhs_nn : 0 ≤ C_rhs := energyStepConst_nonneg hα hδ_pos hCδ
  have he := mul_le_mul_of_nonneg_left
    (energy_step_bound N hN hk_pos hα hCδ um m_sol tilde_m n hstep
      hhat_m_inf hhat_m_grad4 hhat_um_grad_inf hhat_um_grad4 hhat_um_lap_inf
      ht₀ ht₁ hproj_n hproj_n1)
    (by positivity : 0 ≤ 4 * k)
  have h4k_cancel : 4 * k * ((1 / (4 * k)) *
      (gridNormSq N h (te (n + 2)) - gridNormSq N h (e (n + 1)) +
        gridNormSq N h ((2 : ℝ) • te (n + 2) - e (n + 1)) -
        gridNormSq N h ((2 : ℝ) • e (n + 1) - e n))) =
      gridNormSq N h (te (n + 2)) - gridNormSq N h (e (n + 1)) +
        gridNormSq N h ((2 : ℝ) • te (n + 2) - e (n + 1)) -
        gridNormSq N h ((2 : ℝ) • e (n + 1) - e n) := by
    field_simp [hk_pos.ne']
  rw [mul_sub, mul_add, h4k_cancel] at he
  have h4k_lhs1 : 4 * k * (((3 / 2 : ℝ) * (1 + δ) * (1 + γ₀ / 12) + γ₀ / 4) *
      gridGradNormSq N h (te (n + 2))) =
      4 * k * ((3 / 2 : ℝ) * (1 + δ) * (1 + γ₀ / 12) + γ₀ / 4) *
      gridGradNormSq N h (te (n + 2)) := by ring
  have h4k_lhs2 : 4 * k * ((1 + δ) * (1 + γ₀ / 12) * (g₁ + (1 / 2 : ℝ) * g₀)) =
      4 * k * (1 + δ) * (1 + γ₀ / 12) * (g₁ + (1 / 2 : ℝ) * g₀) := by ring
  have h4k_rhs1 : 4 * k * (C_rhs * (gridNormSq N h (te (n + 2)) + t₁ + t₀ +
      gridNormSq N h (e (n + 1)) + gridNormSq N h (e n)) +
      (1 + γ₀ / 12) * (s₁ + s₀ / 2) +
      (1 / 2 : ℝ) * gridNormSq N h (truncError N h k α um n)) =
      4 * k * (C_rhs * (gridNormSq N h (te (n + 2)) + t₁ + t₀ +
        gridNormSq N h (e (n + 1)) + gridNormSq N h (e n))) +
      4 * k * (1 + γ₀ / 12) * (s₁ + s₀ / 2) +
      2 * k * gridNormSq N h (truncError N h k α um n) := by ring
  rw [h4k_lhs1, h4k_lhs2, h4k_rhs1] at he
  have hl2 := projection_l2_lower_bound N hN hC₂ hk_pos hk_le13 hk_small hk_C₂
    um tilde_m n m_sol hm2 hum2 hl2_2 hgrad_2 h_prev
  have hte2_sq : gridNormSq N h (te (n + 2)) ≤
      2 * gridNormSq N h (e (n + 2)) + 2 * c₂ := by
    have hsplit : te (n + 2) = e (n + 2) + (te (n + 2) - e (n + 2)) := by
      ext p a; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [hsplit]
    exact gridNormSq_add_le N hh_nn _ _
  have hrhs_bd : 4 * k * (C_rhs * (gridNormSq N h (te (n + 2)) + t₁ + t₀ +
      gridNormSq N h (e (n + 1)) + gridNormSq N h (e n))) ≤
      8 * k * C_rhs * gridNormSq N h (e (n + 2)) +
      12 * k * C_rhs * gridNormSq N h (e (n + 1)) +
      12 * k * C_rhs * gridNormSq N h (e n) +
      8 * k * C_rhs * (c₂ + c₁ + c₀) := by
    have hsum : gridNormSq N h (te (n + 2)) + t₁ + t₀ +
        gridNormSq N h (e (n + 1)) + gridNormSq N h (e n) ≤
        2 * gridNormSq N h (e (n + 2)) + 3 * gridNormSq N h (e (n + 1)) +
        3 * gridNormSq N h (e n) + 2 * (c₂ + c₁ + c₀) := by
      dsimp only [e] at ht_c0 ht_c1 ⊢; linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 4 * k * C_rhs)
    linarith
  dsimp only [e, te, c₂] at he hl2 hte2_sq hrhs_bd ⊢
  linarith

end ProjectionStepRefinement

end Papers.arxiv_2111_07537
