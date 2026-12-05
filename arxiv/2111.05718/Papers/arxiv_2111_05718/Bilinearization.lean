module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junchao Chen, Bao-Feng Feng, "General
   bright and dark soliton solutions to the massive Thirring model via KP hierarchy reductions",
   arXiv:2111.05718 (v1), https://arxiv.org/abs/2111.05718. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05718.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bilinearization, Laboratory Coordinates, and Lax Pair for the Massive Thirring Model

This module formalizes:
1. The zero-curvature equivalence between the massive Thirring (MT) model and its `2 × 2` Lax
   pair.
2. The coordinate equivalence between the light-cone MT system (`\label{MTa}`--`\label{MTb}`) and
   the laboratory-coordinate MT system (`\label{MTLa}`--`\label{MTLb}`).
3. Proposition 1 (`\label{bt_tran1}`, `\label{MTbtBL1}`--`\label{MTbtBL4}`): bilinearization of
   the MT model under vanishing boundary conditions via `u = g / f^*`, `v = h / f`.
4. Proposition 2 (`\label{var_tran1}`, `\label{MTdkBL1}`--`\label{MTdkBL4}`): bilinearization of
   the MT model under nonvanishing boundary conditions via
   `u = ρ₁ (g / f^*) exp(i(1 + σ ρ₁ ρ₂)((ρ₂/ρ₁)x + (ρ₁/ρ₂)t))`,
   `v = ρ₂ (h / f) exp(i(1 + σ ρ₁ ρ₂)((ρ₂/ρ₁)x + (ρ₁/ρ₂)t))`.

## Main declarations

* `Papers.arxiv_2111_05718.isMTSolution_iff_laxZeroCurvature`
* `Papers.arxiv_2111_05718.isMTSolution_iff_isMTLabSolution`
* `Papers.arxiv_2111_05718.proposition1_mt_bright_bilinearization`
* `Papers.arxiv_2111_05718.proposition2_mt_dark_bilinearization`

## Source correspondence

* `MTDarkBright20211108.tex` (`arXiv:2111.05718v1`):
  - `\label{matrix-MT}` (lines 83--104) -> `isMTSolution_iff_laxZeroCurvature`
  - `\label{MTLa}`, `\label{MTLb}` (lines 107--113) -> `isMTSolution_iff_isMTLabSolution`
  - Proposition 1 (`\label{bt_tran1}`, `\label{MTbtBL1}`--`\label{MTbtBL4}`, lines 126--164) ->
    `proposition1_mt_bright_bilinearization`
  - Proposition 2 (`\label{var_tran1}`, `\label{MTdkBL1}`--`\label{MTdkBL4}`, lines 602--632) ->
    `proposition2_mt_dark_bilinearization`

## Formalization notes

* In `\label{MTLb}` (line 108), under `X = x + t, T = x - t` (`∂_t = ∂_X - ∂_T`), Eq. (`\ref{MTb}`)
  transforms to `i (v_X - v_T) + u + σ v |u|^2 = 0` (`i (v_T - v_X) - u - σ v |u|^2 = 0`), whereas
  the printed equation writes `+ u + σ v |u|^2 = 0`. See `Papers/arxiv_2111_05718/README.md`.
-/

public section

namespace Papers.arxiv_2111_05718

open Complex Matrix

/-! ### 1. Zero-curvature Lax pair equivalence -/

/-- The `2 × 2` Lax pair `(U, V)` satisfies the zero-curvature condition
`U_t - V_x + [U, V] = 0` identically in the spectral parameter `λ ≠ 0` if and only if `(u, v)`
solves the massive Thirring equations (`\label{MTa}`--`\label{MTb}`). -/
theorem isMTSolution_iff_laxZeroCurvature {σ : ℝ}
    {u v : ℝ → ℝ → ℂ}
    (hux : ∀ x t, DifferentiableAt ℝ (fun s ↦ u s t) x)
    (hvt : ∀ x t, DifferentiableAt ℝ (fun s ↦ v x s) t) :
    IsMTSolution σ u v ↔ ∀ lam : ℂ, lam ≠ 0 → IsZeroCurvature (laxU σ lam v) (laxV σ lam u) := by
  have hnorm : ∀ z : ℂ, (normSq z : ℂ) = z * star z := fun z ↦ by
    rw [normSq_eq_conj_mul_self, mul_comm]; rfl
  have hI2 : I ^ 2 = -1 := I_sq
  have hI3 : I ^ 3 = -I := by linear_combination I * hI2
  have hI5 : I ^ 5 = I := by linear_combination I ^ 3 * hI2 - hI3
  constructor
  · intro hmt lam hlam x t
    obtain ⟨_, _, h1, h2⟩ := hmt x t
    have hux_d : deriv (fun s ↦ u s t) x =
        I * (v x t + (σ : ℂ) * u x t * (v x t * star (v x t))) := by
      rw [← hnorm (v x t)]
      linear_combination -I * h1 + deriv (fun s ↦ u s t) x * hI2
    have hvt_d : deriv (fun s ↦ v x s) t =
        I * (u x t + (σ : ℂ) * v x t * (u x t * star (u x t))) := by
      rw [← hnorm (u x t)]
      linear_combination -I * h2 + deriv (fun s ↦ v x s) t * hI2
    have hdu_star : deriv (fun s ↦ star (u s t)) x = star (deriv (fun s ↦ u s t) x) :=
      ((hux x t).hasDerivAt.star).deriv
    have hdv_star : deriv (fun s ↦ star (v x s)) t = star (deriv (fun s ↦ v x s) t) :=
      ((hvt x t).hasDerivAt.star).deriv
    have hduu : deriv (fun s ↦ u s t * star (u s t)) x =
        deriv (fun s ↦ u s t) x * star (u x t) + u x t * star (deriv (fun s ↦ u s t) x) := by
      rw [deriv_fun_mul (hux x t) ((hux x t).star), hdu_star]
    have hdvv : deriv (fun s ↦ v x s * star (v x s)) t =
        deriv (fun s ↦ v x s) t * star (v x t) + v x t * star (deriv (fun s ↦ v x s) t) := by
      rw [deriv_fun_mul (hvt x t) ((hvt x t).star), hdv_star]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, laxU_apply, laxV_apply,
        deriv_const_sub, deriv_const_add, mul_assoc, deriv_const_mul_field] <;>
      · try simp only [hdvv, hduu, hdu_star, hdv_star]
        simp [hux_d, hvt_d]
        field_simp
        ring_nf
  · intro hzc x t
    have h1 := congr_fun₂ (hzc 1 one_ne_zero x t) 0 1
    have hI := congr_fun₂ (hzc I I_ne_zero x t) 0 1
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, laxU_apply, laxV_apply, deriv_const_mul_field,
      inv_one, one_pow, inv_I] at h1 hI
    ring_nf at hI
    rw [hI2, hI3, hI5] at hI
    rw [hnorm (v x t), hnorm (u x t)]
    refine ⟨hux x t, hvt x t, ?_, ?_⟩
    · linear_combination (1 / 2 : ℂ) * h1 + (I / 2) * hI +
        ((1 : ℂ) * (v x t + (σ : ℂ) * u x t * (v x t * star (v x t)))) * hI2
    · linear_combination -(1 / 2 : ℂ) * h1 + (I / 2) * hI +
        ((1 : ℂ) * (u x t + (σ : ℂ) * v x t * (u x t * star (u x t)))) * hI2

/-! ### 2. Equivalence between light-cone and laboratory coordinates -/

/-- Partial derivatives of `toLabCoords u (X, T) = u ((X + T) / 2) ((X - T) / 2)` for a
`C¹` (jointly differentiable) function `u : ℝ → ℝ → ℂ`. -/
private lemma deriv_toLabCoords {u : ℝ → ℝ → ℂ}
    (hu : Differentiable ℝ (fun p : ℝ × ℝ ↦ u p.1 p.2)) (X T : ℝ) :
    deriv (fun s ↦ toLabCoords u s T) X =
      ((1 / 2 : ℝ) : ℂ) * deriv (fun s ↦ u s ((X - T) / 2)) ((X + T) / 2) +
      ((1 / 2 : ℝ) : ℂ) * deriv (fun s ↦ u ((X + T) / 2) s) ((X - T) / 2) ∧
    deriv (fun s ↦ toLabCoords u X s) T =
      ((1 / 2 : ℝ) : ℂ) * deriv (fun s ↦ u s ((X - T) / 2)) ((X + T) / 2) -
      ((1 / 2 : ℝ) : ℂ) * deriv (fun s ↦ u ((X + T) / 2) s) ((X - T) / 2) := by
  have hp1 : HasDerivAt (fun s : ℝ ↦ (s, (X - T) / 2)) (1, 0) ((X + T) / 2) :=
    (hasDerivAt_id ((X + T) / 2)).prodMk (hasDerivAt_const ((X + T) / 2) ((X - T) / 2))
  have hp2 : HasDerivAt (fun s : ℝ ↦ ((X + T) / 2, s)) (0, 1) ((X - T) / 2) :=
    (hasDerivAt_const ((X - T) / 2) ((X + T) / 2)).prodMk (hasDerivAt_id ((X - T) / 2))
  have hgX := (hu ((X + T) / 2, (X - T) / 2)).hasFDerivAt.comp_hasDerivAt ((X + T) / 2) hp1
  have hgT := (hu ((X + T) / 2, (X - T) / 2)).hasFDerivAt.comp_hasDerivAt ((X - T) / 2) hp2
  have h1 : HasDerivAt (fun s ↦ ((s + T) / 2, (s - T) / 2)) ((1 : ℝ) / 2, (1 : ℝ) / 2) X :=
    (((hasDerivAt_id X).add_const T).div_const 2).prodMk
      (((hasDerivAt_id X).sub_const T).div_const 2)
  have h2 : HasDerivAt (fun s ↦ ((X + s) / 2, (X - s) / 2)) ((1 : ℝ) / 2, -(1 : ℝ) / 2) T :=
    (((hasDerivAt_id T).const_add X).div_const 2).prodMk
      (((hasDerivAt_id T).const_sub X).div_const 2)
  have hdX := ((hu ((X + T) / 2, (X - T) / 2)).hasFDerivAt.comp_hasDerivAt X h1).deriv
  have hdT := ((hu ((X + T) / 2, (X - T) / 2)).hasFDerivAt.comp_hasDerivAt T h2).deriv
  have hlin1 : ((1 : ℝ) / 2, (1 : ℝ) / 2) =
      ((1 : ℝ) / 2) • ((1 : ℝ), (0 : ℝ)) + ((1 : ℝ) / 2) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hlin2 : ((1 : ℝ) / 2, -(1 : ℝ) / 2) =
      ((1 : ℝ) / 2) • ((1 : ℝ), (0 : ℝ)) - ((1 : ℝ) / 2) • ((0 : ℝ), (1 : ℝ)) := by
    ext
    · simp
    · simp; norm_num
  rw [hlin1, map_add, map_smul, map_smul, ← hgX.deriv, ← hgT.deriv] at hdX
  rw [hlin2, map_sub, map_smul, map_smul, ← hgX.deriv, ← hgT.deriv] at hdT
  refine ⟨hdX.trans ?_, hdT.trans ?_⟩
  · simp only [Complex.real_smul]
    rfl
  · simp only [Complex.real_smul]
    rfl

/-- Under the change of coordinates `X = x + t`, `T = x - t`, a jointly differentiable pair
`(u, v)` solves the light-cone MT system (`\label{MTa}`--`\label{MTb}`) if and only if
`(toLabCoords u, toLabCoords v)` solves the laboratory-coordinate MT system
`IsMTLabSolution`. -/
theorem isMTSolution_iff_isMTLabSolution {σ : ℝ} {u v : ℝ → ℝ → ℂ}
    (hu : Differentiable ℝ (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hv : Differentiable ℝ (fun p : ℝ × ℝ ↦ v p.1 p.2)) :
    IsMTSolution σ u v ↔ IsMTLabSolution σ (toLabCoords u) (toLabCoords v) := by
  have hlab_diff : ∀ {w : ℝ → ℝ → ℂ}, Differentiable ℝ (fun p : ℝ × ℝ ↦ w p.1 p.2) →
      ∀ X T : ℝ, DifferentiableAt ℝ (fun s ↦ toLabCoords w s T) X ∧
        DifferentiableAt ℝ (fun s ↦ toLabCoords w X s) T := fun hw X T ↦ by
    have h1 : HasDerivAt (fun s ↦ ((s + T) / 2, (s - T) / 2)) ((1 : ℝ) / 2, (1 : ℝ) / 2) X :=
      (((hasDerivAt_id X).add_const T).div_const 2).prodMk
        (((hasDerivAt_id X).sub_const T).div_const 2)
    have h2 : HasDerivAt (fun s ↦ ((X + s) / 2, (X - s) / 2)) ((1 : ℝ) / 2, -(1 : ℝ) / 2) T :=
      (((hasDerivAt_id T).const_add X).div_const 2).prodMk
        (((hasDerivAt_id T).const_sub X).div_const 2)
    refine ⟨?_, ?_⟩
    · simpa [toLabCoords_apply, Function.comp_def] using
        ((hw ((X + T) / 2, (X - T) / 2)).hasFDerivAt.comp_hasDerivAt X h1).differentiableAt
    · simpa [toLabCoords_apply, Function.comp_def] using
        ((hw ((X + T) / 2, (X - T) / 2)).hasFDerivAt.comp_hasDerivAt T h2).differentiableAt
  constructor
  · intro hmt X T
    obtain ⟨_, _, h1, h2⟩ := hmt ((X + T) / 2) ((X - T) / 2)
    obtain ⟨huX, huT⟩ := deriv_toLabCoords hu X T
    obtain ⟨hvX, hvT⟩ := deriv_toLabCoords hv X T
    have hsum : deriv (fun s ↦ toLabCoords u X s) T + deriv (fun s ↦ toLabCoords u s T) X =
        deriv (fun s ↦ u s ((X - T) / 2)) ((X + T) / 2) := by
      rw [huT, huX]
      norm_num
      ring
    have hdiff : deriv (fun s ↦ toLabCoords v s T) X - deriv (fun s ↦ toLabCoords v X s) T =
        deriv (fun s ↦ v ((X + T) / 2) s) ((X - T) / 2) := by
      rw [hvX, hvT]
      norm_num
      ring
    obtain ⟨hduX, hduT⟩ := hlab_diff hu X T
    obtain ⟨hdvX, hdvT⟩ := hlab_diff hv X T
    refine ⟨hduX, hduT, hdvX, hdvT, ?_, ?_⟩
    · simp only [toLabCoords_apply] at hsum ⊢
      rw [hsum]
      exact h1
    · simp only [toLabCoords_apply] at hdiff ⊢
      rw [hdiff]
      exact h2
  · intro hlab x t
    obtain ⟨_, _, _, _, h1, h2⟩ := hlab (x + t) (x - t)
    obtain ⟨huX, huT⟩ := deriv_toLabCoords hu (x + t) (x - t)
    obtain ⟨hvX, hvT⟩ := deriv_toLabCoords hv (x + t) (x - t)
    have hxp : (x + t + (x - t)) / 2 = x := by ring
    have htp : (x + t - (x - t)) / 2 = t := by ring
    rw [hxp, htp] at huX huT hvX hvT
    have hsum : deriv (fun s ↦ toLabCoords u (x + t) s) (x - t) +
        deriv (fun s ↦ toLabCoords u s (x - t)) (x + t) =
        deriv (fun s ↦ u s t) x := by
      rw [huT, huX]
      norm_num
      ring
    have hdiff : deriv (fun s ↦ toLabCoords v s (x - t)) (x + t) -
        deriv (fun s ↦ toLabCoords v (x + t) s) (x - t) =
        deriv (fun s ↦ v x s) t := by
      rw [hvX, hvT]
      norm_num
      ring
    have hp1 : HasDerivAt (fun s : ℝ ↦ (s, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    have hp2 : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hux_d : DifferentiableAt ℝ (fun s ↦ u s t) x := by
      simpa [Function.comp_def] using
        ((hu (x, t)).hasFDerivAt.comp_hasDerivAt x hp1).differentiableAt
    have hvt_d : DifferentiableAt ℝ (fun s ↦ v x s) t := by
      simpa [Function.comp_def] using
        ((hv (x, t)).hasFDerivAt.comp_hasDerivAt t hp2).differentiableAt
    simp only [toLabCoords_apply] at h1 h2 hsum hdiff
    rw [hsum, hxp, htp] at h1
    rw [hdiff, hxp, htp] at h2
    exact ⟨hux_d, hvt_d, h1, h2⟩

/-- Counterexample showing that the literal sign `i (V_T - V_X) + U + σ V |U|^2 = 0` printed
in Eq. `(\ref{MTLb})` (`MTDarkBright20211108.tex:108`) fails for `(toLabCoords u, toLabCoords v)`
on the explicit smooth plane-wave solution `u(x, t) = v(x, t) = exp(2i(x + t))` of
`IsMTSolution 1 u v`. -/
theorem mtLb_literal_counterexample :
    ∃ (u v : ℝ → ℝ → ℂ),
      Differentiable ℝ (fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
      Differentiable ℝ (fun p : ℝ × ℝ ↦ v p.1 p.2) ∧
      IsMTSolution 1 u v ∧
      ¬ (∀ X T : ℝ,
        I * (deriv (fun s ↦ toLabCoords v X s) T - deriv (fun s ↦ toLabCoords v s T) X) +
          toLabCoords u X T + (1 : ℂ) * toLabCoords v X T * (normSq (toLabCoords u X T) : ℂ) =
          0) := by
  let u : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (2 * I * ((x : ℂ) + (t : ℂ)))
  have hu_diff : Differentiable ℝ (fun p : ℝ × ℝ ↦ u p.1 p.2) := by
    refine Complex.differentiable_exp.comp ?_
    change Differentiable ℝ (fun p : ℝ × ℝ ↦ (2 * I) * (((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ)))
    exact ((Complex.ofRealCLM.differentiable.comp differentiable_fst).add
      (Complex.ofRealCLM.differentiable.comp differentiable_snd)).const_mul (2 * I)
  have hux : ∀ x t : ℝ, deriv (fun s ↦ u s t) x = (2 * I) * u x t := fun x t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (2 * I) * ((s : ℂ) + (t : ℂ))) (2 * I) x := by
      simpa using (((hasDerivAt_id x).ofReal_comp).add_const (t : ℂ)).const_mul (2 * I)
    simpa [u, mul_comm] using (h1.cexp).deriv
  have hut : ∀ x t : ℝ, deriv (fun s ↦ u x s) t = (2 * I) * u x t := fun x t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (2 * I) * ((x : ℂ) + (s : ℂ))) (2 * I) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).const_add (x : ℂ)).const_mul (2 * I)
    simpa [u, mul_comm] using (h1.cexp).deriv
  have hunorm : ∀ x t : ℝ, (normSq (u x t) : ℂ) = 1 := fun x t ↦ by
    rw [normSq_eq_conj_mul_self]
    simp only [u, ← Complex.exp_conj, ← Complex.exp_add]
    have h0 : starRingEnd ℂ (2 * I * ((x : ℂ) + (t : ℂ))) +
        2 * I * ((x : ℂ) + (t : ℂ)) = 0 := by
      simp only [map_mul, map_add, map_ofNat, conj_I, conj_ofReal]
      ring
    rw [h0, Complex.exp_zero]
  have hsol : IsMTSolution 1 u u := fun x t ↦ by
    have hI2 : I ^ 2 = -1 := I_sq
    have hp1 : HasDerivAt (fun s : ℝ ↦ (s, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    have hp2 : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hux_d : DifferentiableAt ℝ (fun s ↦ u s t) x := by
      simpa [Function.comp_def] using
        ((hu_diff (x, t)).hasFDerivAt.comp_hasDerivAt x hp1).differentiableAt
    have hut_d : DifferentiableAt ℝ (fun s ↦ u x s) t := by
      simpa [Function.comp_def] using
        ((hu_diff (x, t)).hasFDerivAt.comp_hasDerivAt t hp2).differentiableAt
    refine ⟨hux_d, hut_d, ?_, ?_⟩
    · rw [hux, hunorm]; push_cast; linear_combination 2 * u x t * hI2
    · rw [hut, hunorm]; push_cast; linear_combination 2 * u x t * hI2
  refine ⟨u, u, hu_diff, hu_diff, hsol, fun hbad ↦ ?_⟩
  have h00 := hbad 0 0
  have hlab : ∀ X T : ℝ, toLabCoords u X T = Complex.exp (2 * I * (X : ℂ)) := fun X T ↦ by
    simp only [toLabCoords_apply, u]
    congr 1
    push_cast
    ring
  have hdT : deriv (fun s ↦ toLabCoords u 0 s) 0 = 0 := by
    have hfn : (fun s : ℝ ↦ toLabCoords u 0 s) = fun _ : ℝ ↦ Complex.exp (2 * I * (0 : ℂ)) :=
      funext fun s ↦ hlab 0 s
    rw [hfn, deriv_const']
  have hdX : deriv (fun s ↦ toLabCoords u s 0) 0 = 2 * I := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * I * (s : ℂ)) (2 * I) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (2 * I)
    have hfn : (fun s : ℝ ↦ toLabCoords u s 0) = fun s : ℝ ↦ Complex.exp (2 * I * (s : ℂ)) :=
      funext fun s ↦ hlab s 0
    rw [hfn]
    simpa using (h1.cexp).deriv
  have hu00 : toLabCoords u 0 0 = 1 := by
    rw [hlab]
    simp
  rw [hdT, hdX, hu00] at h00
  simp only [normSq_one, ofReal_one] at h00
  have hI2 : I ^ 2 = -1 := I_sq
  have h4 : (4 : ℂ) = 0 := by linear_combination h00 + 2 * hI2
  norm_num at h4

/-! ### 3. Proposition 1: Bilinearization under vanishing boundary conditions -/

private lemma deriv_div_eq_bilinearD_div {f g : ℝ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    deriv (fun s ↦ f s / g s) x = bilinearD f g x / g x ^ 2 := by
  rw [deriv_fun_div hf hg hg0, bilinearD_apply]

/-- **Proposition 1** (`\label{bt_tran1}`, `\label{MTbtBL1}`--`\label{MTbtBL4}`):
Under the dependent variable transformation `u = g / f^*`, `v = h / f` (with `f(x, t) ≠ 0`),
if `(f, g, h)` solves the four VBC bilinear equations `IsMTBrightBilinear σ f g h`, then `(u, v)`
solves the massive Thirring model `IsMTSolution σ u v`. -/
theorem proposition1_mt_bright_bilinearization {σ : ℝ} {f g h : ℝ → ℝ → ℂ}
    (hfx : ∀ x t, DifferentiableAt ℝ (fun s ↦ f s t) x)
    (hft : ∀ x t, DifferentiableAt ℝ (fun s ↦ f x s) t)
    (hgx : ∀ x t, DifferentiableAt ℝ (fun s ↦ g s t) x)
    (hht : ∀ x t, DifferentiableAt ℝ (fun s ↦ h x s) t)
    (hf0 : ∀ x t, f x t ≠ 0)
    (hbl : IsMTBrightBilinear σ f g h) :
    IsMTSolution σ (fun x t ↦ g x t / star (f x t)) (fun x t ↦ h x t / f x t) := by
  intro x t
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hbl x t
  have hf_ne : f x t ≠ 0 := hf0 x t
  have hfs_ne : star (f x t) ≠ 0 := star_ne_zero.mpr hf_ne
  have hfs_x : DifferentiableAt ℝ (fun s ↦ star (f s t)) x := (hfx x t).star
  have hfs_t : DifferentiableAt ℝ (fun s ↦ star (f x s)) t := (hft x t).star
  have hux : deriv (fun s ↦ g s t / star (f s t)) x =
      bilinearD₁ g (fun s r ↦ star (f s r)) x t / star (f x t) ^ 2 := by
    rw [deriv_div_eq_bilinearD_div (hgx x t) hfs_x hfs_ne, bilinearD_apply, bilinearD₁_apply]
  have hvt : deriv (fun s ↦ h x s / f x s) t =
      bilinearD₂ h f x t / f x t ^ 2 := by
    rw [deriv_div_eq_bilinearD_div (hht x t) (hft x t) hf_ne, bilinearD_apply, bilinearD₂_apply]
  have hnorm_v : (normSq (h x t / f x t) : ℂ) =
      (h x t * star (h x t)) / (star (f x t) * f x t) := by
    rw [normSq_eq_conj_mul_self, map_div₀]
    change star (h x t) / star (f x t) * (h x t / f x t) = _
    ring
  have hnorm_u : (normSq (g x t / star (f x t)) : ℂ) =
      (g x t * star (g x t)) / (f x t * star (f x t)) := by
    rw [normSq_eq_conj_mul_self, map_div₀]
    change star (g x t) / star (star (f x t)) * (g x t / star (f x t)) = _
    rw [star_star]
    ring
  have hderiv_fs_x : deriv (fun s ↦ star (f s t)) x = star (deriv (fun s ↦ f s t) x) :=
    ((hfx x t).hasDerivAt.star).deriv
  have hderiv_fs_t : deriv (fun s ↦ star (f x s)) t = star (deriv (fun s ↦ f x s) t) :=
    ((hft x t).hasDerivAt.star).deriv
  dsimp only
  refine ⟨(hgx x t).div hfs_x hfs_ne, (hht x t).div (hft x t) hf_ne, ?_, ?_⟩
  · rw [hux, hnorm_v]
    field_simp
    simp only [bilinearD₁_apply, hderiv_fs_x] at hb1 hb2 ⊢
    linear_combination star (f x t) * hb1 + g x t * hb2
  · rw [hvt, hnorm_u]
    field_simp
    simp only [bilinearD₂_apply, hderiv_fs_t] at hb3 hb4 ⊢
    linear_combination f x t * hb3 - h x t * hb4

/-! ### 4. Proposition 2: Bilinearization under nonvanishing boundary conditions -/

/-- **Proposition 2** (`\label{var_tran1}`, `\label{MTdkBL1}`--`\label{MTdkBL4}`):
For real nonzero background amplitudes `ρ₁, ρ₂ ≠ 0`, under the dependent variable transformation
`u = ρ₁ (g / f^*) exp(i(1 + σ ρ₁ ρ₂)((ρ₂/ρ₁)x + (ρ₁/ρ₂)t))`,
`v = ρ₂ (h / f) exp(i(1 + σ ρ₁ ρ₂)((ρ₂/ρ₁)x + (ρ₁/ρ₂)t))` (with `f(x, t) ≠ 0`),
if `(f, g, h)` solves `IsMTDarkBilinear σ ρ₁ ρ₂ f g h`, then `(u, v)` solves
`IsMTSolution σ u v`. -/
theorem proposition2_mt_dark_bilinearization {σ ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    {f g h : ℝ → ℝ → ℂ}
    (hfx : ∀ x t, DifferentiableAt ℝ (fun s ↦ f s t) x)
    (hft : ∀ x t, DifferentiableAt ℝ (fun s ↦ f x s) t)
    (hgx : ∀ x t, DifferentiableAt ℝ (fun s ↦ g s t) x)
    (hht : ∀ x t, DifferentiableAt ℝ (fun s ↦ h x s) t)
    (hf0 : ∀ x t, f x t ≠ 0)
    (hbl : IsMTDarkBilinear σ ρ₁ ρ₂ f g h) :
    IsMTSolution σ
      (fun x t ↦ (ρ₁ : ℂ) * (g x t / star (f x t)) * multiDarkPhase σ ρ₁ ρ₂ x t)
      (fun x t ↦ (ρ₂ : ℂ) * (h x t / f x t) * multiDarkPhase σ ρ₁ ρ₂ x t) := by
  have hρ₁c : (ρ₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ₁
  have hρ₂c : (ρ₂ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ₂
  have hI2 : I ^ 2 = -1 := I_sq
  intro x t
  obtain ⟨hd1, hd2, hd3, hd4⟩ := hbl x t
  have hf_ne : f x t ≠ 0 := hf0 x t
  have hfs_ne : star (f x t) ≠ 0 := star_ne_zero.mpr hf_ne
  have hfs_x : DifferentiableAt ℝ (fun s ↦ star (f s t)) x := (hfx x t).star
  have hfs_t : DifferentiableAt ℝ (fun s ↦ star (f x s)) t := (hft x t).star
  have hux : deriv (fun s ↦ g s t / star (f s t)) x =
      bilinearD₁ g (fun s r ↦ star (f s r)) x t / star (f x t) ^ 2 := by
    rw [deriv_div_eq_bilinearD_div (hgx x t) hfs_x hfs_ne, bilinearD_apply, bilinearD₁_apply]
  have hvt : deriv (fun s ↦ h x s / f x s) t =
      bilinearD₂ h f x t / f x t ^ 2 := by
    rw [deriv_div_eq_bilinearD_div (hht x t) (hft x t) hf_ne, bilinearD_apply, bilinearD₂_apply]
  have hlin_x : HasDerivAt
      (fun s : ℝ ↦ I * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) *
        (((ρ₂ : ℂ) / (ρ₁ : ℂ)) * (s : ℂ) + ((ρ₁ : ℂ) / (ρ₂ : ℂ)) * (t : ℂ)))
      (I * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) * ((ρ₂ : ℂ) / (ρ₁ : ℂ))) x := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ((ρ₂ : ℂ) / (ρ₁ : ℂ)) * (s : ℂ) +
        ((ρ₁ : ℂ) / (ρ₂ : ℂ)) * (t : ℂ)) ((ρ₂ : ℂ) / (ρ₁ : ℂ)) x := by
      simpa using (((hasDerivAt_id x).ofReal_comp).const_mul
        ((ρ₂ : ℂ) / (ρ₁ : ℂ))).add_const (((ρ₁ : ℂ) / (ρ₂ : ℂ)) * (t : ℂ))
    simpa [mul_assoc] using h1.const_mul (I * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)))
  have hlin_t : HasDerivAt
      (fun s : ℝ ↦ I * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) *
        (((ρ₂ : ℂ) / (ρ₁ : ℂ)) * (x : ℂ) + ((ρ₁ : ℂ) / (ρ₂ : ℂ)) * (s : ℂ)))
      (I * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) * ((ρ₁ : ℂ) / (ρ₂ : ℂ))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ((ρ₂ : ℂ) / (ρ₁ : ℂ)) * (x : ℂ) +
        ((ρ₁ : ℂ) / (ρ₂ : ℂ)) * (s : ℂ)) ((ρ₁ : ℂ) / (ρ₂ : ℂ)) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).const_mul
        ((ρ₁ : ℂ) / (ρ₂ : ℂ))).const_add (((ρ₂ : ℂ) / (ρ₁ : ℂ)) * (x : ℂ))
    simpa [mul_assoc] using h1.const_mul (I * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)))
  have hdphase_x : deriv (fun s ↦ multiDarkPhase σ ρ₁ ρ₂ s t) x =
      multiDarkPhase σ ρ₁ ρ₂ x t *
        (I * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) * ((ρ₂ : ℂ) / (ρ₁ : ℂ))) := by
    simpa [multiDarkPhase_apply] using (hlin_x.cexp).deriv
  have hdphase_t : deriv (fun s ↦ multiDarkPhase σ ρ₁ ρ₂ x s) t =
      multiDarkPhase σ ρ₁ ρ₂ x t *
        (I * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) * ((ρ₁ : ℂ) / (ρ₂ : ℂ))) := by
    simpa [multiDarkPhase_apply] using (hlin_t.cexp).deriv
  have hphase_diff_x : DifferentiableAt ℝ (fun s ↦ multiDarkPhase σ ρ₁ ρ₂ s t) x :=
    hlin_x.cexp.differentiableAt
  have hphase_diff_t : DifferentiableAt ℝ (fun s ↦ multiDarkPhase σ ρ₁ ρ₂ x s) t :=
    hlin_t.cexp.differentiableAt
  have hphase_unit : star (multiDarkPhase σ ρ₁ ρ₂ x t) * multiDarkPhase σ ρ₁ ρ₂ x t = 1 := by
    change starRingEnd ℂ (multiDarkPhase σ ρ₁ ρ₂ x t) * multiDarkPhase σ ρ₁ ρ₂ x t = 1
    simp only [multiDarkPhase_apply, ← Complex.exp_conj, ← Complex.exp_add]
    have hsum0 : starRingEnd ℂ (I * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) *
          (((ρ₂ : ℂ) / (ρ₁ : ℂ)) * (x : ℂ) + ((ρ₁ : ℂ) / (ρ₂ : ℂ)) * (t : ℂ))) +
        I * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) *
          (((ρ₂ : ℂ) / (ρ₁ : ℂ)) * (x : ℂ) + ((ρ₁ : ℂ) / (ρ₂ : ℂ)) * (t : ℂ)) = 0 := by
      simp [conj_I, conj_ofReal]
    rw [hsum0, Complex.exp_zero]
  have hnorm_v : (normSq ((ρ₂ : ℂ) * (h x t / f x t) * multiDarkPhase σ ρ₁ ρ₂ x t) : ℂ) =
      (ρ₂ : ℂ) ^ 2 * (h x t * star (h x t)) / (star (f x t) * f x t) := by
    rw [normSq_eq_conj_mul_self]
    change star ((ρ₂ : ℂ) * (h x t / f x t) * multiDarkPhase σ ρ₁ ρ₂ x t) *
      ((ρ₂ : ℂ) * (h x t / f x t) * multiDarkPhase σ ρ₁ ρ₂ x t) = _
    simp only [star_mul, star_div₀]
    have hρ₂_star : star (ρ₂ : ℂ) = (ρ₂ : ℂ) := conj_ofReal ρ₂
    rw [hρ₂_star]
    calc star (multiDarkPhase σ ρ₁ ρ₂ x t) * (star (h x t) / star (f x t) * (ρ₂ : ℂ)) *
          ((ρ₂ : ℂ) * (h x t / f x t) * multiDarkPhase σ ρ₁ ρ₂ x t)
        = (ρ₂ : ℂ) ^ 2 * (h x t * star (h x t)) / (star (f x t) * f x t) *
            (star (multiDarkPhase σ ρ₁ ρ₂ x t) * multiDarkPhase σ ρ₁ ρ₂ x t) := by ring
      _ = (ρ₂ : ℂ) ^ 2 * (h x t * star (h x t)) / (star (f x t) * f x t) := by
            rw [hphase_unit, mul_one]
  have hnorm_u : (normSq ((ρ₁ : ℂ) * (g x t / star (f x t)) * multiDarkPhase σ ρ₁ ρ₂ x t) : ℂ) =
      (ρ₁ : ℂ) ^ 2 * (g x t * star (g x t)) / (f x t * star (f x t)) := by
    rw [normSq_eq_conj_mul_self]
    change star ((ρ₁ : ℂ) * (g x t / star (f x t)) * multiDarkPhase σ ρ₁ ρ₂ x t) *
      ((ρ₁ : ℂ) * (g x t / star (f x t)) * multiDarkPhase σ ρ₁ ρ₂ x t) = _
    simp only [star_mul, star_div₀, star_star]
    have hρ₁_star : star (ρ₁ : ℂ) = (ρ₁ : ℂ) := conj_ofReal ρ₁
    rw [hρ₁_star]
    calc star (multiDarkPhase σ ρ₁ ρ₂ x t) * (star (g x t) / f x t * (ρ₁ : ℂ)) *
          ((ρ₁ : ℂ) * (g x t / star (f x t)) * multiDarkPhase σ ρ₁ ρ₂ x t)
        = (ρ₁ : ℂ) ^ 2 * (g x t * star (g x t)) / (f x t * star (f x t)) *
            (star (multiDarkPhase σ ρ₁ ρ₂ x t) * multiDarkPhase σ ρ₁ ρ₂ x t) := by ring
      _ = (ρ₁ : ℂ) ^ 2 * (g x t * star (g x t)) / (f x t * star (f x t)) := by
            rw [hphase_unit, mul_one]
  have hderiv_fs_x : deriv (fun s ↦ star (f s t)) x = star (deriv (fun s ↦ f s t) x) :=
    ((hfx x t).hasDerivAt.star).deriv
  have hderiv_fs_t : deriv (fun s ↦ star (f x s)) t = star (deriv (fun s ↦ f x s) t) :=
    ((hft x t).hasDerivAt.star).deriv
  simp only [bilinearD₁_apply, bilinearD₂_apply] at hd1 hd2 hd3 hd4
  simp only [hderiv_fs_x, hderiv_fs_t] at hd1 hd2 hd3 hd4
  dsimp only
  refine ⟨(((hgx x t).div hfs_x hfs_ne).const_mul (ρ₁ : ℂ)).mul hphase_diff_x,
    (((hht x t).div (hft x t) hf_ne).const_mul (ρ₂ : ℂ)).mul hphase_diff_t, ?_, ?_⟩
  · have hdx : deriv (fun s ↦ (ρ₁ : ℂ) * (g s t / star (f s t)) * multiDarkPhase σ ρ₁ ρ₂ s t) x =
        (ρ₁ : ℂ) * (deriv (fun s ↦ g s t / star (f s t)) x * multiDarkPhase σ ρ₁ ρ₂ x t +
          (g x t / star (f x t)) * deriv (fun s ↦ multiDarkPhase σ ρ₁ ρ₂ s t) x) := by
      have h1 : deriv (fun s ↦ (g s t / star (f s t)) * multiDarkPhase σ ρ₁ ρ₂ s t) x =
          deriv (fun s ↦ g s t / star (f s t)) x * multiDarkPhase σ ρ₁ ρ₂ x t +
          (g x t / star (f x t)) * deriv (fun s ↦ multiDarkPhase σ ρ₁ ρ₂ s t) x :=
        deriv_fun_mul ((hgx x t).div hfs_x hfs_ne) hphase_diff_x
      rw [show (fun s ↦ (ρ₁ : ℂ) * (g s t / star (f s t)) * multiDarkPhase σ ρ₁ ρ₂ s t) =
          fun s ↦ (ρ₁ : ℂ) * ((g s t / star (f s t)) * multiDarkPhase σ ρ₁ ρ₂ s t) by
            ext s; ring, deriv_const_mul_field, h1]
    rw [hdx, hux, hdphase_x, hnorm_v]
    simp only [bilinearD₁_apply, hderiv_fs_x]
    have hd1' :
        (ρ₁ : ℂ) * (I * (deriv (fun s ↦ g s t) x * f x t - g x t * deriv (fun s ↦ f s t) x)) -
        (ρ₂ : ℂ) * g x t * f x t = -(ρ₂ : ℂ) * h x t * star (f x t) := by
      have hmul := congrArg (fun z : ℂ ↦ (ρ₁ : ℂ) * z) hd1
      field_simp at hmul
      linear_combination hmul
    have hc_x : (multiDarkPhase σ ρ₁ ρ₂ x t * star (f x t) * g x t * f x t * (ρ₂ : ℂ) *
        (1 + (ρ₁ : ℂ) * (ρ₂ : ℂ) * (σ : ℂ))) * (I ^ 2 + 1) = 0 := by
      rw [hI2]; ring
    field_simp
    linear_combination
      (multiDarkPhase σ ρ₁ ρ₂ x t * star (f x t)) * hd1' +
      ((ρ₁ : ℂ) * multiDarkPhase σ ρ₁ ρ₂ x t * g x t) * hd2 + hc_x
  · have hdt : deriv (fun s ↦ (ρ₂ : ℂ) * (h x s / f x s) * multiDarkPhase σ ρ₁ ρ₂ x s) t =
        (ρ₂ : ℂ) * (deriv (fun s ↦ h x s / f x s) t * multiDarkPhase σ ρ₁ ρ₂ x t +
          (h x t / f x t) * deriv (fun s ↦ multiDarkPhase σ ρ₁ ρ₂ x s) t) := by
      have h1 : deriv (fun s ↦ (h x s / f x s) * multiDarkPhase σ ρ₁ ρ₂ x s) t =
          deriv (fun s ↦ h x s / f x s) t * multiDarkPhase σ ρ₁ ρ₂ x t +
          (h x t / f x t) * deriv (fun s ↦ multiDarkPhase σ ρ₁ ρ₂ x s) t :=
        deriv_fun_mul ((hht x t).div (hft x t) hf_ne) hphase_diff_t
      rw [show (fun s ↦ (ρ₂ : ℂ) * (h x s / f x s) * multiDarkPhase σ ρ₁ ρ₂ x s) =
          fun s ↦ (ρ₂ : ℂ) * ((h x s / f x s) * multiDarkPhase σ ρ₁ ρ₂ x s) by
            ext s; ring, deriv_const_mul_field, h1]
    rw [hdt, hvt, hdphase_t, hnorm_u]
    simp only [bilinearD₂_apply]
    have hd3' :
        (ρ₂ : ℂ) * (I * (deriv (fun s ↦ h x s) t * star (f x t) -
          h x t * star (deriv (fun s ↦ f x s) t))) -
        (ρ₁ : ℂ) * h x t * star (f x t) = -(ρ₁ : ℂ) * g x t * f x t := by
      have hmul := congrArg (fun z : ℂ ↦ (ρ₂ : ℂ) * z) hd3
      field_simp at hmul
      linear_combination hmul
    have hc_t : (multiDarkPhase σ ρ₁ ρ₂ x t * f x t * h x t * star (f x t) * (ρ₁ : ℂ) *
        (1 + (ρ₁ : ℂ) * (ρ₂ : ℂ) * (σ : ℂ))) * (I ^ 2 + 1) = 0 := by
      rw [hI2]; ring
    field_simp
    linear_combination
      (multiDarkPhase σ ρ₁ ρ₂ x t * f x t) * hd3' +
      ((ρ₂ : ℂ) * multiDarkPhase σ ρ₁ ρ₂ x t * h x t) * hd4 + hc_t

end Papers.arxiv_2111_05718
