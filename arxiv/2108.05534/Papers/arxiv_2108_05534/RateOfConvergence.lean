module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mai Nam Phong, "Global behavior of positive
   solutions of a third order difference equations system", arXiv:2108.05534,
   https://arxiv.org/abs/2108.05534. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.PerronAsymptotics
public import Papers.arxiv_2108_05534.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Rate of Convergence of Converging Positive Solutions

This module formalizes Section 5 of Mai Nam Phong, *Global behavior of positive solutions of a
third order difference equations system* (`arXiv:2108.05534`):

- **Theorem 5.1 (`\label{T:dl3.1}`, Perron's Theorem)**: for an asymptotically autonomous perturbed
  linear system $\mathbf{V}_{n+1} = (A + B(n)) \mathbf{V}_n$ with $\|B(n)\| \to 0$, either
  $\mathbf{V}_n = 0$ for all sufficiently large $n$, or the $n$-th root rate
  $\lim_{n\to\infty} \|\mathbf{V}_n\|^{1/n}$ or the ratio rate
  $\lim_{n\to\infty} \|\mathbf{V}_{n+1}\| / \|\mathbf{V}_n\|$ equals $|\lambda|$ for some
  eigenvalue $\lambda$ of $A$ (`theorem_5_1_perron`).
- **Error-vector linearization (`\eqref{E:pt3.12}`)**: for any positive solution
  $\{(x_n, y_n)\}_{n=-2}^\infty$ of `\eqref{E:pt1}` converging to $(\alpha + 1, \alpha + 1)$,
  the $6$-dimensional error vector
  $$\mathbf{e}_n = (x_n - \bar{x}, x_{n-1} - \bar{x}, x_{n-2} - \bar{x},
                    y_n - \bar{y}, y_{n-1} - \bar{y}, y_{n-2} - \bar{y})^T$$
  satisfies $\mathbf{e}_{n+1} = (J_F(\bar{x}, \bar{y}) + B(n)) \mathbf{e}_n$ with
  $\lim_{n\to\infty} \|B(n)\| = 0$ (`errorVec`, `perturbationMatrix`, `errorVec_recurrence`,
  `tendsto_perturbationMatrix_zero`).
- **Theorem 5.2**: for every non-eventually-equilibrium positive solution of `\eqref{E:pt1}`
  converging to $(\bar{x}, \bar{y}) = (\alpha + 1, \alpha + 1)$,
  $$\lim_{n\to\infty} \|\mathbf{e}_n\|^{1/n} = |\lambda|$$
  for some eigenvalue $\lambda \in \mathbb{C}$ of the Jacobian matrix $J_F(\bar{x}, \bar{y})$
  (`theorem_5_2_rate_of_convergence`).
- **Characteristic equation of $J_F(\bar{x}, \bar{y})$**: every complex eigenvalue $\lambda$ of
  $J_F(\bar{x}, \bar{y})$ satisfies $\lambda^6 = \frac{pq}{(\alpha+1)^2}(\lambda^2 - 1)^2$, and
  hence $\lambda \ne 0$ whenever $p, q > 0$ (`eigenvalue_jacobianAtEquilibrium_spec`,
  `eigenvalue_jacobianAtEquilibrium_ne_zero`).

## Main declarations

- `Papers.arxiv_2108_05534.theorem_5_1_perron`
- `Papers.arxiv_2108_05534.errorVec`, `Papers.arxiv_2108_05534.perturbationMatrix`
- `Papers.arxiv_2108_05534.errorVec_recurrence`,
  `Papers.arxiv_2108_05534.tendsto_perturbationMatrix_zero`
- `Papers.arxiv_2108_05534.theorem_5_2_rate_of_convergence`
- `Papers.arxiv_2108_05534.eigenvalue_jacobianAtEquilibrium_spec`,
  `Papers.arxiv_2108_05534.eigenvalue_jacobianAtEquilibrium_ne_zero`

## Source correspondence

Corresponds to `Phonghptspht08_8_2021.tex`, Section 5:
- Theorem 5.1: `theorem_5_1_perron`.
- Error system (`\eqref{E:pt3.12}`): `errorVec`, `perturbationMatrix`, `errorVec_recurrence`,
  `tendsto_perturbationMatrix_zero`.
- Theorem 5.2: `theorem_5_2_rate_of_convergence`.

## Formalization Notes

See `README.md#formalization-notes` (Section 5, Theorem 5.2):
1. The compiled statement of Theorem 5.2 (lines 566–597 of `Phonghptspht08_8_2021.tex` in
   `arXiv:2108.05534v1`) omits the non-equilibrium hypothesis `(x_n, y_n) ≠ (xbar, ybar)`; for the
   constant equilibrium solution `e_n = 0`, `‖e_n‖^(1/n) = 0`, whereas every eigenvalue `λ` of
   `J_F(xbar, ybar)` satisfies `|λ| > 0`.
2. In the proof of Theorem 5.2 (line 617), the difference quotient `(y_n^p - y_{n-2}^p) / y_{n-2}^p`
   is linearized using the Mean Value Theorem slope `p * ξ_n^(p - 1) / y_{n-2}^p` (with `ξ_n`
   between `y_{n-2}` and `y_n`), which preserves the exact limits `p / (α + 1)` and `-p / (α + 1)`
   as `n → ∞`.
3. In general, eigenvalues of `J_F(xbar, ybar)` occur in `±λ` pairs of equal modulus, so
   Theorem 5.2 yields the `n`-th root convergence `lim_{n→∞} ‖e_n‖^(1/n) = |λ|` (the ratio limit
   requires the additional distinct-moduli hypothesis of Poincaré–Perron theory).
-/

@[expose] public section

open Filter
open scoped Topology Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2108_05534

/-! ### 1. Theorem 5.1: Perron's Theorem -/

/-- Theorem 5.1 (`\label{T:dl3.1}`, Perron's Theorem): if `B : ℕ → Matrix ι ι ℂ` satisfies
`Tendsto (fun n ↦ ‖B n‖) atTop (𝓝 0)` and `V : ℕ → ι → ℂ` solves
`V (n + 1) = (A + B n) *ᵥ V n`, then either `V n = 0` for all sufficiently large `n`, or
`lim_{n→∞} ‖V n‖ ^ (1 / n)` or `lim_{n→∞} ‖V (n + 1)‖ / ‖V n‖` exists and equals `‖lam‖`
for some eigenvalue `lam` of `A`. -/
theorem theorem_5_1_perron {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} {B : ℕ → Matrix ι ι ℂ} {V : ℕ → ι → ℂ}
    (hB : Tendsto (fun n : ℕ ↦ ‖B n‖) atTop (𝓝 0))
    (hV : ∀ n : ℕ, V (n + 1) = (A + B n) *ᵥ V n) :
    (∀ᶠ n in atTop, V n = 0) ∨
      (∃ lam : ℂ, Module.End.HasEigenvalue (Matrix.mulVecLin A) lam ∧
        Tendsto (fun n : ℕ ↦ ‖V n‖ ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 ‖lam‖)) ∨
      (∃ lam : ℂ, Module.End.HasEigenvalue (Matrix.mulVecLin A) lam ∧
        Tendsto (fun n : ℕ ↦ ‖V (n + 1)‖ / ‖V n‖) atTop (𝓝 ‖lam‖)) :=
  Dynamics.perron_asymptotic_rate_or_ratio_of_tendsto_zero A B V hB hV

/-! ### 2. Error-vector linearization (`\eqref{E:pt3.12}`) -/

/-- Six-dimensional error vector
$\mathbf{e}_n = (x_n - \bar{x}, x_{n-1} - \bar{x}, x_{n-2} - \bar{x},
  y_n - \bar{y}, y_{n-1} - \bar{y}, y_{n-2} - \bar{y})^T$
about the equilibrium $(\bar{x}, \bar{y}) = (\alpha + 1, \alpha + 1)$. -/
def errorVec (α : ℝ) (x y : ℤ → ℝ) (n : ℕ) : Fin 6 → ℝ :=
  stateVecAt x y (n : ℤ) - equilibriumVec α

@[simp]
theorem errorVec_apply (α : ℝ) (x y : ℤ → ℝ) (n : ℕ) (i : Fin 6) :
    errorVec α x y n i = stateVecAt x y (n : ℤ) i - equilibriumVec α i := rfl

/-- Exact difference-quotient slope of $t \mapsto t^p$ between `u` and `v`, equal to
$p u^{p-1}$ when `u = v` and $(u^p - v^p) / (u - v)$ when `u ≠ v`. -/
noncomputable def rpowSlope (p u v : ℝ) : ℝ :=
  if u = v then p * u ^ (p - 1) else (u ^ p - v ^ p) / (u - v)

private lemma rpow_sub_rpow_eq_rpowSlope_mul (p u v : ℝ) :
    u ^ p - v ^ p = rpowSlope p u v * (u - v) := by
  by_cases h : u = v
  · subst h; simp [rpowSlope]
  · simp [rpowSlope, h, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

private lemma exists_rpowSlope_eq_deriv {p u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∃ ξ ∈ Set.Icc (min u v) (max u v), rpowSlope p u v = p * ξ ^ (p - 1) := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc u v) := fun t ht ↦
      (Real.continuousAt_rpow_const t p (Or.inl (hu.trans_le ht.1).ne')).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo u v, HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hu.trans ht.1).ne')
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
      (fun t : ℝ ↦ p * t ^ (p - 1)) hlt hcont hderiv
    refine ⟨ξ, ⟨(min_eq_left hlt.le).symm ▸ hξ_mem.1.le,
      (max_eq_right hlt.le).symm ▸ hξ_mem.2.le⟩, ?_⟩
    simp only [rpowSlope, hlt.ne, ↓reduceIte]
    rw [← neg_sub (v ^ p) (u ^ p), ← neg_sub v u, neg_div_neg_eq]
    exact hξ_eq.symm
  · exact ⟨u, ⟨by simp, by simp⟩, by simp [rpowSlope]⟩
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc v u) := fun t ht ↦
      (Real.continuousAt_rpow_const t p (Or.inl (hv.trans_le ht.1).ne')).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo v u, HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hv.trans ht.1).ne')
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
      (fun t : ℝ ↦ p * t ^ (p - 1)) hgt hcont hderiv
    refine ⟨ξ, ⟨(min_eq_right hgt.le).symm ▸ hξ_mem.1.le,
      (max_eq_left hgt.le).symm ▸ hξ_mem.2.le⟩, ?_⟩
    simp only [rpowSlope, hgt.ne', ↓reduceIte]
    exact hξ_eq.symm

private lemma tendsto_rpowSlope {p c : ℝ} (hc : 0 < c)
    {u v : ℕ → ℝ} (hu_pos : ∀ n : ℕ, 0 < u n) (hv_pos : ∀ n : ℕ, 0 < v n)
    (hu_lim : Tendsto u atTop (𝓝 c)) (hv_lim : Tendsto v atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ rpowSlope p (u n) (v n)) atTop (𝓝 (p * c ^ (p - 1))) := by
  choose ξ hξ_mem hξ_eq using fun n : ℕ ↦ exists_rpowSlope_eq_deriv (p := p) (hu_pos n) (hv_pos n)
  have hmin : Tendsto (fun n : ℕ ↦ min (u n) (v n)) atTop (𝓝 c) := by
    simpa [min_self] using hu_lim.min hv_lim
  have hmax : Tendsto (fun n : ℕ ↦ max (u n) (v n)) atTop (𝓝 c) := by
    simpa [max_self] using hu_lim.max hv_lim
  have hξ_lim : Tendsto ξ atTop (𝓝 c) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hmin hmax
      (fun n ↦ (hξ_mem n).1) (fun n ↦ (hξ_mem n).2)
  have hcont : ContinuousAt (fun t : ℝ ↦ p * t ^ (p - 1)) c :=
    continuousAt_const.mul (Real.continuousAt_rpow_const c (p - 1) (Or.inl hc.ne'))
  exact (hcont.tendsto.comp hξ_lim).congr fun n ↦ (hξ_eq n).symm

/-- Time-dependent perturbation matrix $B(n) \in \mathbb{R}^{6 \times 6}$ in the error system
$\mathbf{e}_{n+1} = (J_F(\bar{x}, \bar{y}) + B(n)) \mathbf{e}_n$ (`\eqref{E:pt3.12}`). -/
noncomputable def perturbationMatrix (α p q : ℝ) (x y : ℤ → ℝ) (n : ℕ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  let b₀ := rpowSlope p (y (n : ℤ)) (y ((n : ℤ) - 2)) / y ((n : ℤ) - 2) ^ p
  let c₀ := rpowSlope q (x (n : ℤ)) (x ((n : ℤ) - 2)) / x ((n : ℤ) - 2) ^ q
  Matrix.of fun i j : Fin 6 ↦
    match i.1, j.1 with
    | 0, 3 => b₀ - p / (α + 1)
    | 0, 5 => -(b₀ - p / (α + 1))
    | 3, 0 => c₀ - q / (α + 1)
    | 3, 2 => -(c₀ - q / (α + 1))
    | _, _ => 0

/-- Exact perturbed linear recurrence satisfied by the error vector:
`errorVec α x y (n + 1) = (jacobianAtEquilibrium α p q + perturbationMatrix α p q x y n) *ᵥ`
`errorVec α x y n`. -/
theorem errorVec_recurrence {α p q : ℝ}
    {x y : ℤ → ℝ} (hsol : IsPositiveSolution α p q x y) (n : ℕ) :
    errorVec α x y (n + 1) =
      (jacobianAtEquilibrium α p q + perturbationMatrix α p q x y n) *ᵥ errorVec α x y n := by
  have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  obtain ⟨hx_rec, hy_rec⟩ := hsol.2 (n : ℤ) hn0
  obtain ⟨_, hy2_pos⟩ := hsol.1 ((n : ℤ) - 2) (by omega)
  obtain ⟨hx2_pos, _⟩ := hsol.1 ((n : ℤ) - 2) (by omega)
  have hyp_ne : y ((n : ℤ) - 2) ^ p ≠ 0 := (Real.rpow_pos_of_pos hy2_pos p).ne'
  have hxq_ne : x ((n : ℤ) - 2) ^ q ≠ 0 := (Real.rpow_pos_of_pos hx2_pos q).ne'
  have hx_err : x ((n : ℤ) + 1) - (α + 1) =
      (rpowSlope p (y (n : ℤ)) (y ((n : ℤ) - 2)) / y ((n : ℤ) - 2) ^ p) *
        ((y (n : ℤ) - (α + 1)) - (y ((n : ℤ) - 2) - (α + 1))) := by
    rw [hx_rec]
    have h1 : α + y (n : ℤ) ^ p / y ((n : ℤ) - 2) ^ p - (α + 1) =
        (y (n : ℤ) ^ p - y ((n : ℤ) - 2) ^ p) / y ((n : ℤ) - 2) ^ p := by
      field_simp [hyp_ne]
      ring
    rw [h1, rpow_sub_rpow_eq_rpowSlope_mul]
    have h2 : y (n : ℤ) - y ((n : ℤ) - 2) =
        (y (n : ℤ) - (α + 1)) - (y ((n : ℤ) - 2) - (α + 1)) := by ring
    rw [h2]
    ring
  have hy_err : y ((n : ℤ) + 1) - (α + 1) =
      (rpowSlope q (x (n : ℤ)) (x ((n : ℤ) - 2)) / x ((n : ℤ) - 2) ^ q) *
        ((x (n : ℤ) - (α + 1)) - (x ((n : ℤ) - 2) - (α + 1))) := by
    rw [hy_rec]
    have h1 : α + x (n : ℤ) ^ q / x ((n : ℤ) - 2) ^ q - (α + 1) =
        (x (n : ℤ) ^ q - x ((n : ℤ) - 2) ^ q) / x ((n : ℤ) - 2) ^ q := by
      field_simp [hxq_ne]
      ring
    rw [h1, rpow_sub_rpow_eq_rpowSlope_mul]
    have h2 : x (n : ℤ) - x ((n : ℤ) - 2) =
        (x (n : ℤ) - (α + 1)) - (x ((n : ℤ) - 2) - (α + 1)) := by ring
    rw [h2]
    ring
  ext i
  fin_cases i
  · simp only [errorVec_apply, stateVecAt_zero, stateVecAt_three, stateVecAt_five,
      equilibriumVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      jacobianAtEquilibrium_def, perturbationMatrix]
    norm_num
    linarith [hx_err]
  · simp only [errorVec_apply, stateVecAt_zero, stateVecAt_one, equilibriumVec_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six, jacobianAtEquilibrium_def,
      perturbationMatrix]
    norm_num
  · simp only [errorVec_apply, stateVecAt_one, stateVecAt_two, equilibriumVec_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six, jacobianAtEquilibrium_def,
      perturbationMatrix]
    norm_num
    congr 1; omega
  · simp only [errorVec_apply, stateVecAt_three, stateVecAt_zero, stateVecAt_two,
      equilibriumVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      jacobianAtEquilibrium_def, perturbationMatrix]
    norm_num
    linarith [hy_err]
  · simp only [errorVec_apply, stateVecAt_three, stateVecAt_four, equilibriumVec_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six, jacobianAtEquilibrium_def,
      perturbationMatrix]
    norm_num
  · simp only [errorVec_apply, stateVecAt_four, stateVecAt_five, equilibriumVec_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six, jacobianAtEquilibrium_def,
      perturbationMatrix]
    norm_num
    congr 1; omega

/-- Decay of the perturbation matrix: whenever `x n → α + 1` and `y n → α + 1` (`α > 0`),
`Tendsto (fun n ↦ ‖perturbationMatrix α p q x y n‖) atTop (𝓝 0)`. -/
theorem tendsto_perturbationMatrix_zero {α p q : ℝ} (hα : 0 < α)
    {x y : ℤ → ℝ} (hsol : IsPositiveSolution α p q x y)
    (hx_lim : Tendsto (fun n : ℕ ↦ x (n : ℤ)) atTop (𝓝 (α + 1)))
    (hy_lim : Tendsto (fun n : ℕ ↦ y (n : ℤ)) atTop (𝓝 (α + 1))) :
    Tendsto (fun n : ℕ ↦ ‖perturbationMatrix α p q x y n‖) atTop (𝓝 0) := by
  have heq_pos : 0 < α + 1 := by linarith
  have hx_m2_lim : Tendsto (fun n : ℕ ↦ x ((n : ℤ) - 2)) atTop (𝓝 (α + 1)) := by
    rw [← tendsto_add_atTop_iff_nat 2]
    refine hx_lim.congr fun n ↦ ?_
    have : (((n + 2 : ℕ) : ℤ) - 2) = (n : ℤ) := by push_cast; ring
    rw [this]
  have hy_m2_lim : Tendsto (fun n : ℕ ↦ y ((n : ℤ) - 2)) atTop (𝓝 (α + 1)) := by
    rw [← tendsto_add_atTop_iff_nat 2]
    refine hy_lim.congr fun n ↦ ?_
    have : (((n + 2 : ℕ) : ℤ) - 2) = (n : ℤ) := by push_cast; ring
    rw [this]
  have hb₀_lim : Tendsto
      (fun n : ℕ ↦ rpowSlope p (y (n : ℤ)) (y ((n : ℤ) - 2)) / y ((n : ℤ) - 2) ^ p)
      atTop (𝓝 (p / (α + 1))) := by
    have hnum := tendsto_rpowSlope (p := p) heq_pos
      (fun n ↦ (hsol.1 (n : ℤ) (by omega)).2)
      (fun n ↦ (hsol.1 ((n : ℤ) - 2) (by omega)).2) hy_lim hy_m2_lim
    have hden : Tendsto (fun n : ℕ ↦ y ((n : ℤ) - 2) ^ p) atTop (𝓝 ((α + 1) ^ p)) :=
      hy_m2_lim.rpow tendsto_const_nhds (Or.inl heq_pos.ne')
    have hdiv := hnum.div hden (Real.rpow_pos_of_pos heq_pos p).ne'
    have hval : p * (α + 1) ^ (p - 1) / (α + 1) ^ p = p / (α + 1) := by
      have hp_split : (α + 1) ^ p = (α + 1) ^ (p - 1) * (α + 1) := by
        rw [← Real.rpow_add_one heq_pos.ne', sub_add_cancel]
      rw [hp_split]
      have h1 : (α + 1) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos heq_pos (p - 1)).ne'
      field_simp [h1, heq_pos.ne']
    rwa [hval] at hdiv
  have hc₀_lim : Tendsto
      (fun n : ℕ ↦ rpowSlope q (x (n : ℤ)) (x ((n : ℤ) - 2)) / x ((n : ℤ) - 2) ^ q)
      atTop (𝓝 (q / (α + 1))) := by
    have hnum := tendsto_rpowSlope (p := q) heq_pos
      (fun n ↦ (hsol.1 (n : ℤ) (by omega)).1)
      (fun n ↦ (hsol.1 ((n : ℤ) - 2) (by omega)).1) hx_lim hx_m2_lim
    have hden : Tendsto (fun n : ℕ ↦ x ((n : ℤ) - 2) ^ q) atTop (𝓝 ((α + 1) ^ q)) :=
      hx_m2_lim.rpow tendsto_const_nhds (Or.inl heq_pos.ne')
    have hdiv := hnum.div hden (Real.rpow_pos_of_pos heq_pos q).ne'
    have hval : q * (α + 1) ^ (q - 1) / (α + 1) ^ q = q / (α + 1) := by
      have hq_split : (α + 1) ^ q = (α + 1) ^ (q - 1) * (α + 1) := by
        rw [← Real.rpow_add_one heq_pos.ne', sub_add_cancel]
      rw [hq_split]
      have h1 : (α + 1) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos heq_pos (q - 1)).ne'
      field_simp [h1, heq_pos.ne']
    rwa [hval] at hdiv
  have hentry : ∀ i j : Fin 6,
      Tendsto (fun n : ℕ ↦ perturbationMatrix α p q x y n i j) atTop (𝓝 0) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [perturbationMatrix, Matrix.of_apply, Fin.isValue] <;>
      try exact tendsto_const_nhds
    · simpa [sub_self] using hb₀_lim.sub_const (p / (α + 1))
    · simpa [sub_self] using (hb₀_lim.sub_const (p / (α + 1))).neg
    · simpa [sub_self] using hc₀_lim.sub_const (q / (α + 1))
    · simpa [sub_self] using (hc₀_lim.sub_const (q / (α + 1))).neg
  have hmat : Tendsto (perturbationMatrix α p q x y) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hentry i j
  exact tendsto_zero_iff_norm_tendsto_zero.mp hmat

/-! ### 3. Theorem 5.2 and characteristic equation of $J_F(\bar{x}, \bar{y})$ -/

/-- Theorem 5.2: for every positive solution `{(x_n, y_n)}_{n=-2}^∞` of `\eqref{E:pt1}`
(`α > 0`) that converges to the equilibrium `(α + 1, α + 1)` and is not eventually equal to
the equilibrium (`¬ ∀ᶠ n in atTop, errorVec α x y n = 0`), there exists an eigenvalue `lam : ℂ`
of the Jacobian matrix `jacobianAtEquilibrium α p q` such that
`lim_{n→∞} ‖errorVec α x y n‖ ^ (1 / n) = ‖lam‖`. -/
theorem theorem_5_2_rate_of_convergence {α p q : ℝ} (hα : 0 < α)
    {x y : ℤ → ℝ} (hsol : IsPositiveSolution α p q x y)
    (hx_lim : Tendsto (fun n : ℕ ↦ x (n : ℤ)) atTop (𝓝 (α + 1)))
    (hy_lim : Tendsto (fun n : ℕ ↦ y (n : ℤ)) atTop (𝓝 (α + 1)))
    (hne : ¬ ∀ᶠ n in atTop, errorVec α x y n = 0) :
    ∃ lam : ℂ,
      Module.End.HasEigenvalue
        (Matrix.mulVecLin ((jacobianAtEquilibrium α p q).map Complex.ofReal)) lam ∧
      Tendsto (fun n : ℕ ↦ ‖errorVec α x y n‖ ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 ‖lam‖) := by
  rcases Dynamics.perron_asymptotic_rate_real_of_tendsto_zero
      (jacobianAtEquilibrium α p q)
      (perturbationMatrix α p q x y)
      (errorVec α x y)
      (tendsto_perturbationMatrix_zero hα hsol hx_lim hy_lim)
      (errorVec_recurrence hsol) with hev | hrate
  · exact absurd hev hne
  · exact hrate

/-- Characteristic equation of the Jacobian matrix `jacobianAtEquilibrium α p q`: every complex
eigenvalue `lam : ℂ` satisfies
`lam ^ 6 = ((p * q / (α + 1) ^ 2 : ℝ) : ℂ) * (lam ^ 2 - 1) ^ 2`. -/
theorem eigenvalue_jacobianAtEquilibrium_spec {α p q : ℝ} {lam : ℂ}
    (hlam : Module.End.HasEigenvalue
      (Matrix.mulVecLin ((jacobianAtEquilibrium α p q).map Complex.ofReal)) lam) :
    lam ^ 6 = ((p * q / (α + 1) ^ 2 : ℝ) : ℂ) * (lam ^ 2 - 1) ^ 2 := by
  obtain ⟨v, hv_eig, hv_ne⟩ := hlam.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv_eig
  have hrow : ∀ i : Fin 6,
      (((jacobianAtEquilibrium α p q).map Complex.ofReal) *ᵥ v) i = lam * v i :=
    fun i ↦ by simpa [Matrix.mulVecLin_apply] using congr_fun hv_eig i
  have hr0 := hrow 0
  have hr1 := hrow 1
  have hr2 := hrow 2
  have hr3 := hrow 3
  have hr4 := hrow 4
  have hr5 := hrow 5
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, jacobianAtEquilibrium_def]
    at hr0 hr1 hr2 hr3 hr4 hr5
  norm_num at hr0 hr1 hr2 hr3 hr4 hr5
  set ap : ℂ := (p : ℂ) / ((α : ℂ) + 1)
  set aq : ℂ := (q : ℂ) / ((α : ℂ) + 1)
  have hv0 : v 0 = lam ^ 2 * v 2 := by
    calc v 0 = lam * v 1 := hr1
      _ = lam * (lam * v 2) := by rw [hr2]
      _ = lam ^ 2 * v 2 := by ring
  have hv3 : v 3 = lam ^ 2 * v 5 := by
    calc v 3 = lam * v 4 := hr4
      _ = lam * (lam * v 5) := by rw [hr5]
      _ = lam ^ 2 * v 5 := by ring
  have eq1 : ap * (lam ^ 2 - 1) * v 5 = lam ^ 3 * v 2 := by
    calc ap * (lam ^ 2 - 1) * v 5
        = ap * (lam ^ 2 * v 5) - ap * v 5 := by ring
      _ = ap * v 3 - ap * v 5 := by rw [← hv3]
      _ = lam * v 0 := by linear_combination hr0
      _ = lam * (lam ^ 2 * v 2) := by rw [hv0]
      _ = lam ^ 3 * v 2 := by ring
  have eq2 : aq * (lam ^ 2 - 1) * v 2 = lam ^ 3 * v 5 := by
    calc aq * (lam ^ 2 - 1) * v 2
        = aq * (lam ^ 2 * v 2) - aq * v 2 := by ring
      _ = aq * v 0 - aq * v 2 := by rw [← hv0]
      _ = lam * v 3 := by linear_combination hr3
      _ = lam * (lam ^ 2 * v 5) := by rw [hv3]
      _ = lam ^ 3 * v 5 := by ring
  have hprod : (lam ^ 6 - ap * aq * (lam ^ 2 - 1) ^ 2) * v 2 = 0 := by
    calc (lam ^ 6 - ap * aq * (lam ^ 2 - 1) ^ 2) * v 2
        = lam ^ 3 * (lam ^ 3 * v 2) - ap * (lam ^ 2 - 1) * (aq * (lam ^ 2 - 1) * v 2) := by ring
      _ = lam ^ 3 * (ap * (lam ^ 2 - 1) * v 5) - ap * (lam ^ 2 - 1) * (lam ^ 3 * v 5) := by
          rw [eq1, eq2]
      _ = 0 := by ring
  have hapq : ap * aq = ((p * q / (α + 1) ^ 2 : ℝ) : ℂ) := by
    dsimp only [ap, aq]
    push_cast
    field_simp
  by_cases hlam0 : lam = 0
  · subst hlam0
    have hv0_0 : v 0 = 0 := by simp [hr1]
    have hv1_0 : v 1 = 0 := by simp [hr2]
    have hv3_0 : v 3 = 0 := by simp [hr4]
    have hv4_0 : v 4 = 0 := by simp [hr5]
    by_cases hap0 : ap = 0
    · rw [← hapq, hap0]; simp
    · by_cases haq0 : aq = 0
      · rw [← hapq, haq0]; simp
      · exfalso
        have h0' : ap * v 5 = 0 := by linear_combination -hr0 + ap * hv3_0
        have hv5_0 : v 5 = 0 := (mul_eq_zero.mp h0').resolve_left hap0
        have h3' : aq * v 2 = 0 := by linear_combination -hr3 + aq * hv0_0
        have hv2_0 : v 2 = 0 := (mul_eq_zero.mp h3').resolve_left haq0
        apply hv_ne
        ext i
        fin_cases i <;> simp [hv0_0, hv1_0, hv2_0, hv3_0, hv4_0, hv5_0]
  · have hv2_ne : v 2 ≠ 0 := by
      intro hv2_zero
      apply hv_ne
      have hv5_zero : v 5 = 0 := by
        have hmul : lam ^ 3 * v 5 = 0 := by rw [← eq2, hv2_zero, mul_zero]
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hlam0)
      ext i
      fin_cases i
      · simp [hv0, hv2_zero]
      · simp [hr2, hv2_zero]
      · exact hv2_zero
      · simp [hv3, hv5_zero]
      · simp [hr5, hv5_zero]
      · exact hv5_zero
    have hchar : lam ^ 6 - ap * aq * (lam ^ 2 - 1) ^ 2 = 0 :=
      (mul_eq_zero.mp hprod).resolve_right hv2_ne
    rw [sub_eq_zero, hapq] at hchar
    exact hchar

/-- Every complex eigenvalue `lam` of `jacobianAtEquilibrium α p q` (`α, p, q > 0`) is nonzero. -/
theorem eigenvalue_jacobianAtEquilibrium_ne_zero {α p q : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    {lam : ℂ}
    (hlam : Module.End.HasEigenvalue
      (Matrix.mulVecLin ((jacobianAtEquilibrium α p q).map Complex.ofReal)) lam) :
    lam ≠ 0 := by
  rintro rfl
  have hspec := eigenvalue_jacobianAtEquilibrium_spec hlam
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, even_two,
    Even.neg_pow, one_pow, mul_one] at hspec
  have hpos : (0 : ℝ) < p * q / (α + 1) ^ 2 := by positivity
  have hne : (((p * q / (α + 1) ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  exact hne hspec.symm

end Papers.arxiv_2108_05534
