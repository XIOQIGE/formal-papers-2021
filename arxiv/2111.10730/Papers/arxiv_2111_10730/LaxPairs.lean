module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, Kazuyasu Shigemoto,
   Takuya Tsukioka, "Two Flows Kowalevski Top as the Full Genus Two Jacobi's Inversion Problem
   and Sp(4,$\mathbb{R}$) Lie Group Structure", arXiv:2111.10730 (v1),
   https://arxiv.org/abs/2111.10730, DOI: https://doi.org/10.1088/2399-6528/ac5161. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.LaxPair
public import Papers.arxiv_2111_10730.FirstFlow
public import Papers.arxiv_2111_10730.Sp4LieAlgebra
public import Papers.arxiv_2111_10730.SecondFlow

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lax Pairs for the Two Flows of the Kowalevski Top in $\mathfrak{sp}(4, \mathbb{R})$

This module formalizes Section 3 preamble, Section 3.2, and Appendix A of Hayashi, Shigemoto,
and Tsukioka (`arXiv:2111.10730v1`):

1. **AKNS Lax pair for the KdV equation** (Eq. 3.2): the $\mathfrak{sl}(2, \mathbb{R})$ Lax
   matrices `(L, B)` and equivalence of the zero-curvature condition
   `∂_t L - ∂_x B - [B, L] = 0` with `u_t - u_xxx + 6 u u_x = 0`.
2. **First-flow Lax pair `(L, B₂)` in $\mathfrak{sp}(4, \mathbb{R})$** (Eqs. 3.4–3.8):
   basis expansions in $I_1, \dots, I_{10}$, equivalence of `[B₂, L] = dL/dt` with the
   first-flow differential equations, `Matrix.IsLaxPairAt` along first-flow solutions, trace
   first integrals `tr(L(t)^k)`, and the 8-dimensional proper Lie subalgebra span.
3. **Second-flow Lax pair `(L, B₁)` and Appendix A** (Eqs. 3.11–3.24, A.1–A.10):
   the 10 linear equations characterizing `∂_r L = [B₁, L]` (together with explicit
   counterexamples to typographical misprints in printed Eqs. A.1, A.3, A.5, A.7, A.8), the
   universal canonical solution `kowalevskiLaxB₁Canon`, cubic gauge transformations
   `B₁ ↦ B₁ + α L + β L³`, the normalized solution `kowalevskiLaxB₁Normalized` with
   `a₂₃ = -1` and `a₂₄ = -2`, `Matrix.IsLaxPairAt` along second-flow solutions, and explicit
   witnesses verifying `a₁₂ ≠ a₂₁` and `a₃₃ ≠ -a₁₁`.
4. **Full 10-dimensional $\mathfrak{sp}(4, \mathbb{R}) \simeq \mathfrak{so}(3, 2)$ generation**
   (Eq. 3.26): linear independence of the 9 second-flow generators
   `I₁, I₂, I₃, I₄, I₆, I₈, I₉, I₁₀, I₇ + 2 I₅` and full 10-dimensional spanning together with
   the first-flow generator `I₅`, transferred to $\mathfrak{so}(3, 2)$ via `sp4LieEquivSo32`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2111_10730

open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. AKNS Lax Pair for the KdV Equation (Eq. 3.2) -/

/-- The $2 \times 2$ AKNS spectral matrix $L$ of Eq. (3.2) for a field $u(t, x)$ and spectral
parameter $\lambda$. -/
def kdvLaxL (u : ℝ → ℝ → ℝ) (lam : ℝ) (t x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => lam
    | 0, 1 => -u t x
    | 1, 0 => -1
    | 1, 1 => -lam

/-- Unapplied definitional equality for `kdvLaxL`. -/
theorem kdvLaxL_def (u : ℝ → ℝ → ℝ) (lam : ℝ) (t x : ℝ) :
    kdvLaxL u lam t x = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => lam
      | 0, 1 => -u t x
      | 1, 0 => -1
      | 1, 1 => -lam := by
  unfold kdvLaxL; rfl

@[simp]
theorem kdvLaxL_apply (u : ℝ → ℝ → ℝ) (lam : ℝ) (t x : ℝ) (i j : Fin 2) :
    kdvLaxL u lam t x i j = match i, j with
      | 0, 0 => lam
      | 0, 1 => -u t x
      | 1, 0 => -1
      | 1, 1 => -lam := by
  unfold kdvLaxL; rfl

/-- The $2 \times 2$ AKNS time-evolution matrix $B$ of Eq. (3.2) expressed in terms of
$u, u_x, u_{xx}$ and spectral parameter $\lambda$. -/
def kdvLaxB (u u_x u_xx : ℝ → ℝ → ℝ) (lam : ℝ) (t x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 4 * lam ^ 3 - 2 * lam * u t x - u_x t x
    | 0, 1 => -u_xx t x - 2 * lam * u_x t x - 4 * lam ^ 2 * u t x + 2 * (u t x) ^ 2
    | 1, 0 => -4 * lam ^ 2 + 2 * u t x
    | 1, 1 => -4 * lam ^ 3 + 2 * lam * u t x + u_x t x

/-- Unapplied definitional equality for `kdvLaxB`. -/
theorem kdvLaxB_def (u u_x u_xx : ℝ → ℝ → ℝ) (lam : ℝ) (t x : ℝ) :
    kdvLaxB u u_x u_xx lam t x = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 4 * lam ^ 3 - 2 * lam * u t x - u_x t x
      | 0, 1 => -u_xx t x - 2 * lam * u_x t x - 4 * lam ^ 2 * u t x + 2 * (u t x) ^ 2
      | 1, 0 => -4 * lam ^ 2 + 2 * u t x
      | 1, 1 => -4 * lam ^ 3 + 2 * lam * u t x + u_x t x := by
  unfold kdvLaxB; rfl

@[simp]
theorem kdvLaxB_apply (u u_x u_xx : ℝ → ℝ → ℝ) (lam : ℝ) (t x : ℝ) (i j : Fin 2) :
    kdvLaxB u u_x u_xx lam t x i j = match i, j with
      | 0, 0 => 4 * lam ^ 3 - 2 * lam * u t x - u_x t x
      | 0, 1 => -u_xx t x - 2 * lam * u_x t x - 4 * lam ^ 2 * u t x + 2 * (u t x) ^ 2
      | 1, 0 => -4 * lam ^ 2 + 2 * u t x
      | 1, 1 => -4 * lam ^ 3 + 2 * lam * u t x + u_x t x := by
  unfold kdvLaxB; rfl

/-- The AKNS matrix `kdvLaxL` is traceless, hence belongs to $\mathfrak{sl}(2, \mathbb{R})$. -/
theorem kdvLaxL_mem_sl2 (u : ℝ → ℝ → ℝ) (lam t x : ℝ) :
    (kdvLaxL u lam t x).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- The AKNS matrix `kdvLaxB` is traceless, hence belongs to $\mathfrak{sl}(2, \mathbb{R})$. -/
theorem kdvLaxB_mem_sl2 (u u_x u_xx : ℝ → ℝ → ℝ) (lam t x : ℝ) :
    (kdvLaxB u u_x u_xx lam t x).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Time-derivative matrix $\partial_t L$ for the AKNS spectral matrix. -/
def kdvLaxLDeriv (u_t : ℝ → ℝ → ℝ) (t x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => -u_t t x
    | 1, 0 => 0
    | 1, 1 => 0

@[simp]
theorem kdvLaxLDeriv_apply (u_t : ℝ → ℝ → ℝ) (t x : ℝ) (i j : Fin 2) :
    kdvLaxLDeriv u_t t x i j = match i, j with
      | 0, 0 => 0
      | 0, 1 => -u_t t x
      | 1, 0 => 0
      | 1, 1 => 0 := by
  unfold kdvLaxLDeriv; rfl

/-- Spatial-derivative matrix $\partial_x B$ for the AKNS evolution matrix. -/
def kdvLaxBDeriv (u u_x u_xx u_xxx : ℝ → ℝ → ℝ) (lam t x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -2 * lam * u_x t x - u_xx t x
    | 0, 1 => -u_xxx t x - 2 * lam * u_xx t x - 4 * lam ^ 2 * u_x t x + 4 * u t x * u_x t x
    | 1, 0 => 2 * u_x t x
    | 1, 1 => 2 * lam * u_x t x + u_xx t x

@[simp]
theorem kdvLaxBDeriv_apply (u u_x u_xx u_xxx : ℝ → ℝ → ℝ) (lam t x : ℝ) (i j : Fin 2) :
    kdvLaxBDeriv u u_x u_xx u_xxx lam t x i j = match i, j with
      | 0, 0 => -2 * lam * u_x t x - u_xx t x
      | 0, 1 => -u_xxx t x - 2 * lam * u_xx t x - 4 * lam ^ 2 * u_x t x + 4 * u t x * u_x t x
      | 1, 0 => 2 * u_x t x
      | 1, 1 => 2 * lam * u_x t x + u_xx t x := by
  unfold kdvLaxBDeriv; rfl

/-- Entrywise time derivative of `kdvLaxL`. -/
theorem hasEntryDerivAt_kdvLaxL {u u_t : ℝ → ℝ → ℝ} (lam t x : ℝ)
    (hu_t : HasDerivAt (fun τ ↦ u τ x) (u_t t x) t) :
    Matrix.HasEntryDerivAt (fun τ ↦ kdvLaxL u lam τ x) (kdvLaxLDeriv u_t t x) t := by
  rw [Matrix.hasEntryDerivAt_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [kdvLaxL_apply, kdvLaxLDeriv_apply]
  · exact hasDerivAt_const t lam
  · exact hu_t.neg
  · exact hasDerivAt_const t (-1 : ℝ)
  · exact hasDerivAt_const t (-lam)

/-- Entrywise spatial derivative of `kdvLaxB`. -/
theorem hasEntryDerivAt_kdvLaxB {u u_x u_xx u_xxx : ℝ → ℝ → ℝ} (lam t x : ℝ)
    (hu_x : HasDerivAt (fun ξ ↦ u t ξ) (u_x t x) x)
    (hu_xx : HasDerivAt (fun ξ ↦ u_x t ξ) (u_xx t x) x)
    (hu_xxx : HasDerivAt (fun ξ ↦ u_xx t ξ) (u_xxx t x) x) :
    Matrix.HasEntryDerivAt (fun ξ ↦ kdvLaxB u u_x u_xx lam t ξ)
      (kdvLaxBDeriv u u_x u_xx u_xxx lam t x) x := by
  rw [Matrix.hasEntryDerivAt_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [kdvLaxB_apply, kdvLaxBDeriv_apply]
  · refine (((hasDerivAt_const x (4 * lam ^ 3)).sub
      (hu_x.const_mul (2 * lam))).sub hu_xx).congr_deriv ?_
    ring
  · have hsq : HasDerivAt (fun ξ ↦ 2 * (u t ξ) ^ 2) (4 * u t x * u_x t x) x := by
      have hp : HasDerivAt (fun ξ ↦ (u t ξ) ^ 2)
          ((↑(2 : ℕ) : ℝ) * u t x ^ (2 - 1) * u_x t x) x := hu_x.fun_pow 2
      exact (hp.const_mul 2).congr_deriv (by ring)
    refine (((hu_xxx.neg.sub (hu_xx.const_mul (2 * lam))).sub
      (hu_x.const_mul (4 * lam ^ 2))).add hsq).congr_deriv ?_
    ring
  · exact ((hasDerivAt_const x (-4 * lam ^ 2)).add (hu_x.const_mul 2)).congr_deriv (by ring)
  · exact (((hasDerivAt_const x (-4 * lam ^ 3)).add (hu_x.const_mul (2 * lam))).add
      hu_xx).congr_deriv (by ring)

/-- Zero-curvature equivalence for the AKNS Lax pair (Eq. 3.2): the zero-curvature condition
`∂_t L - ∂_x B - [B, L] = 0` holds if and only if $u$ satisfies the KdV equation
`u_t - u_xxx + 6 u u_x = 0`. -/
theorem kdv_zero_curvature_iff {u u_t u_x u_xx u_xxx : ℝ → ℝ → ℝ} (lam t x : ℝ)
    {dL_dt dB_dx : Matrix (Fin 2) (Fin 2) ℝ}
    (hdL : Matrix.HasEntryDerivAt (fun τ ↦ kdvLaxL u lam τ x) dL_dt t)
    (hdB : Matrix.HasEntryDerivAt (fun ξ ↦ kdvLaxB u u_x u_xx lam t ξ) dB_dx x)
    (hu_t : HasDerivAt (fun τ ↦ u τ x) (u_t t x) t)
    (hu_x : HasDerivAt (fun ξ ↦ u t ξ) (u_x t x) x)
    (hu_xx : HasDerivAt (fun ξ ↦ u_x t ξ) (u_xx t x) x)
    (hu_xxx : HasDerivAt (fun ξ ↦ u_xx t ξ) (u_xxx t x) x) :
    dL_dt - dB_dx - ⁅kdvLaxB u u_x u_xx lam t x, kdvLaxL u lam t x⁆ = 0 ↔
      u_t t x - u_xxx t x + 6 * u t x * u_x t x = 0 := by
  have hdL_eq : dL_dt = kdvLaxLDeriv u_t t x := by
    ext i j
    exact (hdL.apply i j).unique ((hasEntryDerivAt_kdvLaxL lam t x hu_t).apply i j)
  have hdB_eq : dB_dx = kdvLaxBDeriv u u_x u_xx u_xxx lam t x := by
    ext i j
    exact (hdB.apply i j).unique ((hasEntryDerivAt_kdvLaxB lam t x hu_x hu_xx hu_xxx).apply i j)
  rw [hdL_eq, hdB_eq]
  constructor
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp only [Matrix.sub_apply, Matrix.zero_apply, LieRing.of_associative_ring_bracket,
      Matrix.mul_apply, Fin.sum_univ_two, kdvLaxLDeriv_apply, kdvLaxBDeriv_apply,
      kdvLaxB_apply, kdvLaxL_apply] at h01
    linarith
  · intro hkdv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.zero_apply, LieRing.of_associative_ring_bracket,
        Matrix.mul_apply, Fin.sum_univ_two, kdvLaxLDeriv_apply, kdvLaxBDeriv_apply,
        kdvLaxB_apply, kdvLaxL_apply] <;>
      linarith

/-! ### 2. First-Flow Lax Pair $(L, B_2)$ in $\mathfrak{sp}(4, \mathbb{R})$ (Eqs. 3.4–3.8) -/

/-- The $4 \times 4$ spectral Lax matrix $L$ of Eq. (3.5) for the two flows of the Kowalevski top
with torque scale $c_0$ and spectral parameter $\lambda$. -/
noncomputable def kowalevskiLaxL (c₀ lam : ℝ) (s : TopState) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => c₀ / (2 * lam) * s.γ₁
    | 0, 1 => c₀ / (2 * lam) * s.γ₂
    | 0, 2 => c₀ / (2 * lam) * s.γ₃ - s.ω₂
    | 0, 3 => -s.ω₁
    | 1, 0 => c₀ / (2 * lam) * s.γ₂
    | 1, 1 => -c₀ / (2 * lam) * s.γ₁
    | 1, 2 => s.ω₁
    | 1, 3 => -c₀ / (2 * lam) * s.γ₃ - s.ω₂
    | 2, 0 => c₀ / (2 * lam) * s.γ₃ + s.ω₂
    | 2, 1 => -s.ω₁
    | 2, 2 => -c₀ / (2 * lam) * s.γ₁ - 2 * lam
    | 2, 3 => c₀ / (2 * lam) * s.γ₂ - s.ω₃
    | 3, 0 => s.ω₁
    | 3, 1 => -c₀ / (2 * lam) * s.γ₃ + s.ω₂
    | 3, 2 => c₀ / (2 * lam) * s.γ₂ + s.ω₃
    | 3, 3 => c₀ / (2 * lam) * s.γ₁ + 2 * lam

/-- Unapplied definitional equality for `kowalevskiLaxL`. -/
theorem kowalevskiLaxL_def (c₀ lam : ℝ) (s : TopState) :
    kowalevskiLaxL c₀ lam s = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => c₀ / (2 * lam) * s.γ₁
      | 0, 1 => c₀ / (2 * lam) * s.γ₂
      | 0, 2 => c₀ / (2 * lam) * s.γ₃ - s.ω₂
      | 0, 3 => -s.ω₁
      | 1, 0 => c₀ / (2 * lam) * s.γ₂
      | 1, 1 => -c₀ / (2 * lam) * s.γ₁
      | 1, 2 => s.ω₁
      | 1, 3 => -c₀ / (2 * lam) * s.γ₃ - s.ω₂
      | 2, 0 => c₀ / (2 * lam) * s.γ₃ + s.ω₂
      | 2, 1 => -s.ω₁
      | 2, 2 => -c₀ / (2 * lam) * s.γ₁ - 2 * lam
      | 2, 3 => c₀ / (2 * lam) * s.γ₂ - s.ω₃
      | 3, 0 => s.ω₁
      | 3, 1 => -c₀ / (2 * lam) * s.γ₃ + s.ω₂
      | 3, 2 => c₀ / (2 * lam) * s.γ₂ + s.ω₃
      | 3, 3 => c₀ / (2 * lam) * s.γ₁ + 2 * lam := by
  unfold kowalevskiLaxL; rfl

@[simp]
theorem kowalevskiLaxL_apply (c₀ lam : ℝ) (s : TopState) (i j : Fin 4) :
    kowalevskiLaxL c₀ lam s i j = match i, j with
      | 0, 0 => c₀ / (2 * lam) * s.γ₁
      | 0, 1 => c₀ / (2 * lam) * s.γ₂
      | 0, 2 => c₀ / (2 * lam) * s.γ₃ - s.ω₂
      | 0, 3 => -s.ω₁
      | 1, 0 => c₀ / (2 * lam) * s.γ₂
      | 1, 1 => -c₀ / (2 * lam) * s.γ₁
      | 1, 2 => s.ω₁
      | 1, 3 => -c₀ / (2 * lam) * s.γ₃ - s.ω₂
      | 2, 0 => c₀ / (2 * lam) * s.γ₃ + s.ω₂
      | 2, 1 => -s.ω₁
      | 2, 2 => -c₀ / (2 * lam) * s.γ₁ - 2 * lam
      | 2, 3 => c₀ / (2 * lam) * s.γ₂ - s.ω₃
      | 3, 0 => s.ω₁
      | 3, 1 => -c₀ / (2 * lam) * s.γ₃ + s.ω₂
      | 3, 2 => c₀ / (2 * lam) * s.γ₂ + s.ω₃
      | 3, 3 => c₀ / (2 * lam) * s.γ₁ + 2 * lam := by
  unfold kowalevskiLaxL; rfl

/-- Directional derivative of `kowalevskiLaxL c₀ lam` along a tangent vector `ds : TopState`
(with the constant spectral terms `∓ 2 λ` differentiated to zero). -/
noncomputable def kowalevskiLaxLDeriv (c₀ lam : ℝ) (ds : TopState) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => c₀ / (2 * lam) * ds.γ₁
    | 0, 1 => c₀ / (2 * lam) * ds.γ₂
    | 0, 2 => c₀ / (2 * lam) * ds.γ₃ - ds.ω₂
    | 0, 3 => -ds.ω₁
    | 1, 0 => c₀ / (2 * lam) * ds.γ₂
    | 1, 1 => -c₀ / (2 * lam) * ds.γ₁
    | 1, 2 => ds.ω₁
    | 1, 3 => -c₀ / (2 * lam) * ds.γ₃ - ds.ω₂
    | 2, 0 => c₀ / (2 * lam) * ds.γ₃ + ds.ω₂
    | 2, 1 => -ds.ω₁
    | 2, 2 => -c₀ / (2 * lam) * ds.γ₁
    | 2, 3 => c₀ / (2 * lam) * ds.γ₂ - ds.ω₃
    | 3, 0 => ds.ω₁
    | 3, 1 => -c₀ / (2 * lam) * ds.γ₃ + ds.ω₂
    | 3, 2 => c₀ / (2 * lam) * ds.γ₂ + ds.ω₃
    | 3, 3 => c₀ / (2 * lam) * ds.γ₁

@[simp]
theorem kowalevskiLaxLDeriv_apply (c₀ lam : ℝ) (ds : TopState) (i j : Fin 4) :
    kowalevskiLaxLDeriv c₀ lam ds i j = match i, j with
      | 0, 0 => c₀ / (2 * lam) * ds.γ₁
      | 0, 1 => c₀ / (2 * lam) * ds.γ₂
      | 0, 2 => c₀ / (2 * lam) * ds.γ₃ - ds.ω₂
      | 0, 3 => -ds.ω₁
      | 1, 0 => c₀ / (2 * lam) * ds.γ₂
      | 1, 1 => -c₀ / (2 * lam) * ds.γ₁
      | 1, 2 => ds.ω₁
      | 1, 3 => -c₀ / (2 * lam) * ds.γ₃ - ds.ω₂
      | 2, 0 => c₀ / (2 * lam) * ds.γ₃ + ds.ω₂
      | 2, 1 => -ds.ω₁
      | 2, 2 => -c₀ / (2 * lam) * ds.γ₁
      | 2, 3 => c₀ / (2 * lam) * ds.γ₂ - ds.ω₃
      | 3, 0 => ds.ω₁
      | 3, 1 => -c₀ / (2 * lam) * ds.γ₃ + ds.ω₂
      | 3, 2 => c₀ / (2 * lam) * ds.γ₂ + ds.ω₃
      | 3, 3 => c₀ / (2 * lam) * ds.γ₁ := by
  unfold kowalevskiLaxLDeriv; rfl

/-- The $4 \times 4$ first-flow evolution matrix $B_2$ of Eq. (3.7). -/
noncomputable def kowalevskiLaxB₂ (lam : ℝ) (s : TopState) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => s.ω₃ / 2
    | 0, 2 => -s.ω₂ / 2
    | 0, 3 => -s.ω₁ / 2
    | 1, 0 => -s.ω₃ / 2
    | 1, 1 => 0
    | 1, 2 => s.ω₁ / 2
    | 1, 3 => -s.ω₂ / 2
    | 2, 0 => s.ω₂ / 2
    | 2, 1 => -s.ω₁ / 2
    | 2, 2 => -lam
    | 2, 3 => -s.ω₃ / 2
    | 3, 0 => s.ω₁ / 2
    | 3, 1 => s.ω₂ / 2
    | 3, 2 => s.ω₃ / 2
    | 3, 3 => lam

/-- Unapplied definitional equality for `kowalevskiLaxB₂`. -/
theorem kowalevskiLaxB₂_def (lam : ℝ) (s : TopState) :
    kowalevskiLaxB₂ lam s = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0
      | 0, 1 => s.ω₃ / 2
      | 0, 2 => -s.ω₂ / 2
      | 0, 3 => -s.ω₁ / 2
      | 1, 0 => -s.ω₃ / 2
      | 1, 1 => 0
      | 1, 2 => s.ω₁ / 2
      | 1, 3 => -s.ω₂ / 2
      | 2, 0 => s.ω₂ / 2
      | 2, 1 => -s.ω₁ / 2
      | 2, 2 => -lam
      | 2, 3 => -s.ω₃ / 2
      | 3, 0 => s.ω₁ / 2
      | 3, 1 => s.ω₂ / 2
      | 3, 2 => s.ω₃ / 2
      | 3, 3 => lam := by
  unfold kowalevskiLaxB₂; rfl

@[simp]
theorem kowalevskiLaxB₂_apply (lam : ℝ) (s : TopState) (i j : Fin 4) :
    kowalevskiLaxB₂ lam s i j = match i, j with
      | 0, 0 => 0
      | 0, 1 => s.ω₃ / 2
      | 0, 2 => -s.ω₂ / 2
      | 0, 3 => -s.ω₁ / 2
      | 1, 0 => -s.ω₃ / 2
      | 1, 1 => 0
      | 1, 2 => s.ω₁ / 2
      | 1, 3 => -s.ω₂ / 2
      | 2, 0 => s.ω₂ / 2
      | 2, 1 => -s.ω₁ / 2
      | 2, 2 => -lam
      | 2, 3 => -s.ω₃ / 2
      | 3, 0 => s.ω₁ / 2
      | 3, 1 => s.ω₂ / 2
      | 3, 2 => s.ω₃ / 2
      | 3, 3 => lam := by
  unfold kowalevskiLaxB₂; rfl

/-- Expansion of `kowalevskiLaxL` in the $\mathfrak{sp}(4, \mathbb{R})$ basis (Eq. 3.6). -/
theorem kowalevskiLaxL_eq_basis (c₀ lam : ℝ) (s : TopState) :
    kowalevskiLaxL c₀ lam s =
      (c₀ / (2 * lam)) •
        (s.γ₁ • (sp4I₃ - sp4I₁₀) + s.γ₂ • (sp4I₁ + sp4I₂ + sp4I₈ + sp4I₉) +
          s.γ₃ • (sp4I₄ - sp4I₅)) +
      s.ω₁ • (-sp4I₆ + sp4I₇) + s.ω₂ • (-sp4I₄ - sp4I₅) + s.ω₃ • (-sp4I₈ + sp4I₉) -
      (2 * lam) • sp4I₁₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Expansion of `kowalevskiLaxB₂` in the $\mathfrak{sp}(4, \mathbb{R})$ basis (Eq. 3.8). -/
theorem kowalevskiLaxB₂_eq_basis (lam : ℝ) (s : TopState) :
    kowalevskiLaxB₂ lam s =
      (s.ω₁ / 2) • (-sp4I₆ + sp4I₇) + (s.ω₂ / 2) • (-sp4I₄ - sp4I₅) +
      (s.ω₃ / 2) • (sp4I₁ - sp4I₂ - sp4I₈ + sp4I₉) - lam • sp4I₁₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `kowalevskiLaxL c₀ lam s` belongs to $\mathfrak{sp}(4, \mathbb{R})$. -/
theorem kowalevskiLaxL_mem_sp4 (c₀ lam : ℝ) (s : TopState) :
    kowalevskiLaxL c₀ lam s ∈ sp4LieAlgebra := by
  rw [kowalevskiLaxL_eq_basis]
  refine sub_mem (add_mem (add_mem (add_mem
    (Submodule.smul_mem _ _ (add_mem (add_mem
      (Submodule.smul_mem _ _ (sub_mem sp4I₃_mem sp4I₁₀_mem))
      (Submodule.smul_mem _ _ (add_mem (add_mem (add_mem sp4I₁_mem sp4I₂_mem) sp4I₈_mem)
        sp4I₉_mem)))
      (Submodule.smul_mem _ _ (sub_mem sp4I₄_mem sp4I₅_mem))))
    (Submodule.smul_mem _ _ (add_mem (neg_mem sp4I₆_mem) sp4I₇_mem)))
    (Submodule.smul_mem _ _ (sub_mem (neg_mem sp4I₄_mem) sp4I₅_mem)))
    (Submodule.smul_mem _ _ (add_mem (neg_mem sp4I₈_mem) sp4I₉_mem)))
    (Submodule.smul_mem _ _ sp4I₁₀_mem)

/-- `kowalevskiLaxLDeriv c₀ lam ds` belongs to $\mathfrak{sp}(4, \mathbb{R})$. -/
theorem kowalevskiLaxLDeriv_mem_sp4 (c₀ lam : ℝ) (ds : TopState) :
    kowalevskiLaxLDeriv c₀ lam ds ∈ sp4LieAlgebra := by
  have h : kowalevskiLaxLDeriv c₀ lam ds = kowalevskiLaxL c₀ lam ds + (2 * lam) • sp4I₁₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h]
  exact add_mem (kowalevskiLaxL_mem_sp4 c₀ lam ds) (Submodule.smul_mem _ _ sp4I₁₀_mem)

/-- `kowalevskiLaxB₂ lam s` belongs to $\mathfrak{sp}(4, \mathbb{R})$. -/
theorem kowalevskiLaxB₂_mem_sp4 (lam : ℝ) (s : TopState) :
    kowalevskiLaxB₂ lam s ∈ sp4LieAlgebra := by
  rw [kowalevskiLaxB₂_eq_basis]
  exact sub_mem (add_mem (add_mem
    (Submodule.smul_mem _ _ (add_mem (neg_mem sp4I₆_mem) sp4I₇_mem))
    (Submodule.smul_mem _ _ (sub_mem (neg_mem sp4I₄_mem) sp4I₅_mem)))
    (Submodule.smul_mem _ _ (add_mem (sub_mem (sub_mem sp4I₁_mem sp4I₂_mem) sp4I₈_mem)
      sp4I₉_mem)))
    (Submodule.smul_mem _ _ sp4I₁₀_mem)

/-- Entrywise derivative of `τ ↦ kowalevskiLaxL c₀ lam (s τ)` along a curve `s` with tangent
vector `ds` at `t`. -/
theorem hasEntryDerivAt_kowalevskiLaxL (c₀ lam : ℝ) {s : ℝ → TopState} {ds : TopState} {t : ℝ}
    (hω₁ : HasDerivAt (fun τ ↦ (s τ).ω₁) ds.ω₁ t)
    (hω₂ : HasDerivAt (fun τ ↦ (s τ).ω₂) ds.ω₂ t)
    (hω₃ : HasDerivAt (fun τ ↦ (s τ).ω₃) ds.ω₃ t)
    (hγ₁ : HasDerivAt (fun τ ↦ (s τ).γ₁) ds.γ₁ t)
    (hγ₂ : HasDerivAt (fun τ ↦ (s τ).γ₂) ds.γ₂ t)
    (hγ₃ : HasDerivAt (fun τ ↦ (s τ).γ₃) ds.γ₃ t) :
    Matrix.HasEntryDerivAt (fun τ ↦ kowalevskiLaxL c₀ lam (s τ))
      (kowalevskiLaxLDeriv c₀ lam ds) t := by
  rw [Matrix.hasEntryDerivAt_iff]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [kowalevskiLaxL_apply, kowalevskiLaxLDeriv_apply]
  · exact hγ₁.const_mul (c₀ / (2 * lam))
  · exact hγ₂.const_mul (c₀ / (2 * lam))
  · exact (hγ₃.const_mul (c₀ / (2 * lam))).sub hω₂
  · exact hω₁.neg
  · exact hγ₂.const_mul (c₀ / (2 * lam))
  · exact hγ₁.const_mul (-c₀ / (2 * lam))
  · exact hω₁
  · exact (hγ₃.const_mul (-c₀ / (2 * lam))).sub hω₂
  · exact (hγ₃.const_mul (c₀ / (2 * lam))).add hω₂
  · exact hω₁.neg
  · exact (hγ₁.const_mul (-c₀ / (2 * lam))).sub_const (2 * lam)
  · exact (hγ₂.const_mul (c₀ / (2 * lam))).sub hω₃
  · exact hω₁
  · exact (hγ₃.const_mul (-c₀ / (2 * lam))).add hω₂
  · exact (hγ₂.const_mul (c₀ / (2 * lam))).add hω₃
  · exact (hγ₁.const_mul (c₀ / (2 * lam))).add_const (2 * lam)

/-- Commutator identity `[B₂, L] = dL/dt` for the first-flow vector field `firstFlowRhs c₀ s`
whenever `lam ≠ 0`. -/
theorem firstFlow_lax_commutator (c₀ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (s : TopState) :
    ⁅kowalevskiLaxB₂ lam s, kowalevskiLaxL c₀ lam s⁆ =
      kowalevskiLaxLDeriv c₀ lam (firstFlowRhs c₀ s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_four, kowalevskiLaxB₂_apply, kowalevskiLaxL_apply, kowalevskiLaxLDeriv_apply,
      firstFlowRhs_ω₁, firstFlowRhs_ω₂, firstFlowRhs_ω₃,
      firstFlowRhs_γ₁, firstFlowRhs_γ₂, firstFlowRhs_γ₃] <;>
    field_simp [hlam] <;>
    ring

/-- Equivalence of the first-flow commutator `[B₂, L] = dL/dt` with the first-flow differential
equations `ds = firstFlowRhs c₀ s` for `c₀ ≠ 0` and `lam ≠ 0`. -/
theorem firstFlow_lax_commutator_iff {c₀ lam : ℝ} (hc₀ : c₀ ≠ 0) (hlam : lam ≠ 0)
    (s ds : TopState) :
    ⁅kowalevskiLaxB₂ lam s, kowalevskiLaxL c₀ lam s⁆ = kowalevskiLaxLDeriv c₀ lam ds ↔
      ds = firstFlowRhs c₀ s := by
  constructor
  · intro h
    rw [firstFlow_lax_commutator c₀ hlam s] at h
    have h00 := congr_fun (congr_fun h 0) 0
    have h01 := congr_fun (congr_fun h 0) 1
    have h02 := congr_fun (congr_fun h 0) 2
    have h12 := congr_fun (congr_fun h 1) 2
    have h20 := congr_fun (congr_fun h 2) 0
    have h23 := congr_fun (congr_fun h 2) 3
    simp only [kowalevskiLaxLDeriv_apply] at h00 h01 h02 h12 h20 h23
    have hk : c₀ / (2 * lam) ≠ 0 := div_ne_zero hc₀ (mul_ne_zero two_ne_zero hlam)
    have hγ₁ : ds.γ₁ = (firstFlowRhs c₀ s).γ₁ := mul_left_cancel₀ hk h00.symm
    have hγ₂ : ds.γ₂ = (firstFlowRhs c₀ s).γ₂ := mul_left_cancel₀ hk h01.symm
    have hγ₃ : ds.γ₃ = (firstFlowRhs c₀ s).γ₃ :=
      mul_left_cancel₀ hk (by linarith [h02, h20])
    have hω₁ : ds.ω₁ = (firstFlowRhs c₀ s).ω₁ := h12.symm
    have hω₂ : ds.ω₂ = (firstFlowRhs c₀ s).ω₂ := by
      have : c₀ / (2 * lam) * (firstFlowRhs c₀ s).γ₃ - (firstFlowRhs c₀ s).ω₂ =
          c₀ / (2 * lam) * (firstFlowRhs c₀ s).γ₃ - ds.ω₂ := by
        simpa [hγ₃] using h02
      linarith
    have hω₃ : ds.ω₃ = (firstFlowRhs c₀ s).ω₃ := by
      have : c₀ / (2 * lam) * (firstFlowRhs c₀ s).γ₂ - (firstFlowRhs c₀ s).ω₃ =
          c₀ / (2 * lam) * (firstFlowRhs c₀ s).γ₂ - ds.ω₃ := by
        simpa [hγ₂] using h23
      linarith
    ext <;> assumption
  · rintro rfl
    exact firstFlow_lax_commutator c₀ hlam s

/-- First-flow Lax equation (Eq. 3.4): along any first-flow solution `s` at time `t` with
`lam ≠ 0`, `(L, -B₂)` satisfies `Matrix.IsLaxPairAt`. -/
theorem firstFlow_lax_equation (c₀ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) {s : ℝ → TopState} {t : ℝ}
    (hs : IsFirstFlowAt c₀ s t) :
    Matrix.IsLaxPairAt (fun τ ↦ kowalevskiLaxL c₀ lam (s τ))
      (fun τ ↦ -kowalevskiLaxB₂ lam (s τ)) t := by
  rw [Matrix.isLaxPairAt_iff]
  rw [isFirstFlowAt_iff] at hs
  rcases hs with ⟨hω₁, hω₂, hω₃, hγ₁, hγ₂, hγ₃⟩
  refine (hasEntryDerivAt_kowalevskiLaxL c₀ lam
    (hω₁.congr_deriv (firstFlowRhs_ω₁ c₀ (s t)).symm)
    (hω₂.congr_deriv (firstFlowRhs_ω₂ c₀ (s t)).symm)
    (hω₃.congr_deriv (firstFlowRhs_ω₃ c₀ (s t)).symm)
    (hγ₁.congr_deriv (firstFlowRhs_γ₁ c₀ (s t)).symm)
    (hγ₂.congr_deriv (firstFlowRhs_γ₂ c₀ (s t)).symm)
    (hγ₃.congr_deriv (firstFlowRhs_γ₃ c₀ (s t)).symm)).congr_deriv ?_
  rw [← firstFlow_lax_commutator c₀ hlam (s t)]
  ext i j
  simp [Matrix.adCommutator_apply, LieRing.of_associative_ring_bracket, sub_eq_add_neg, add_comm]

/-- Trace first integrals of the first flow (Eq. 3.4): for every $k \in \mathbb{N}$,
`τ ↦ tr(L(τ)^k)` has zero derivative along any first-flow solution. -/
theorem firstFlow_lax_trace_first_integral (c₀ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    {s : ℝ → TopState} {t : ℝ} (hs : IsFirstFlowAt c₀ s t) (k : ℕ) :
    HasDerivAt (fun τ ↦ (kowalevskiLaxL c₀ lam (s τ) ^ k).trace) 0 t :=
  (firstFlow_lax_equation c₀ hlam hs).hasDerivAt_trace_pow k

/-- The eight combined $\mathfrak{sp}(4, \mathbb{R})$ generators appearing in `L` and `B₂`
(Eqs. 3.9–3.10). -/
def firstFlowGenA : Fin 8 → sp4LieAlgebra
  | 0 => sp4BasisElement 0 + sp4BasisElement 1 + sp4BasisElement 7 + sp4BasisElement 8
  | 1 => sp4BasisElement 0 - sp4BasisElement 1 - sp4BasisElement 7 + sp4BasisElement 8
  | 2 => sp4BasisElement 2 - sp4BasisElement 9
  | 3 => sp4BasisElement 3 - sp4BasisElement 4
  | 4 => sp4BasisElement 3 + sp4BasisElement 4
  | 5 => sp4BasisElement 5 - sp4BasisElement 6
  | 6 => sp4BasisElement 7 - sp4BasisElement 8
  | 7 => sp4BasisElement 9

/-- The equivalent eight $\mathfrak{sp}(4, \mathbb{R})$ generators listed after Eq. (3.10):
`I₁ + I₉, I₂ + I₈, I₆ - I₇, I₈ - I₉, I₃, I₄, I₅, I₁₀`. -/
def firstFlowGenB : Fin 8 → sp4LieAlgebra
  | 0 => sp4BasisElement 0 + sp4BasisElement 8
  | 1 => sp4BasisElement 1 + sp4BasisElement 7
  | 2 => sp4BasisElement 5 - sp4BasisElement 6
  | 3 => sp4BasisElement 7 - sp4BasisElement 8
  | 4 => sp4BasisElement 2
  | 5 => sp4BasisElement 3
  | 6 => sp4BasisElement 4
  | 7 => sp4BasisElement 9

/-- The two 8-element families `firstFlowGenA` and `firstFlowGenB` span the exact same
subspace of $\mathfrak{sp}(4, \mathbb{R})$. -/
theorem span_firstFlowGenA_eq_span_firstFlowGenB :
    Submodule.span ℝ (Set.range firstFlowGenA) = Submodule.span ℝ (Set.range firstFlowGenB) := by
  have hBmem (k : Fin 8) : firstFlowGenB k ∈ Submodule.span ℝ (Set.range firstFlowGenB) :=
    Submodule.subset_span ⟨k, rfl⟩
  have hAmem (k : Fin 8) : firstFlowGenA k ∈ Submodule.span ℝ (Set.range firstFlowGenA) :=
    Submodule.subset_span ⟨k, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · have h0 : firstFlowGenA 0 = firstFlowGenB 0 + firstFlowGenB 1 := by
        simp only [firstFlowGenA, firstFlowGenB]; abel
      change firstFlowGenA 0 ∈ _; rw [h0]; exact add_mem (hBmem 0) (hBmem 1)
    · have h1 : firstFlowGenA 1 = firstFlowGenB 0 - firstFlowGenB 1 := by
        simp only [firstFlowGenA, firstFlowGenB]; abel
      change firstFlowGenA 1 ∈ _; rw [h1]; exact sub_mem (hBmem 0) (hBmem 1)
    · have h2 : firstFlowGenA 2 = firstFlowGenB 4 - firstFlowGenB 7 := rfl
      change firstFlowGenA 2 ∈ _; rw [h2]; exact sub_mem (hBmem 4) (hBmem 7)
    · have h3 : firstFlowGenA 3 = firstFlowGenB 5 - firstFlowGenB 6 := rfl
      change firstFlowGenA 3 ∈ _; rw [h3]; exact sub_mem (hBmem 5) (hBmem 6)
    · have h4 : firstFlowGenA 4 = firstFlowGenB 5 + firstFlowGenB 6 := rfl
      change firstFlowGenA 4 ∈ _; rw [h4]; exact add_mem (hBmem 5) (hBmem 6)
    · exact hBmem 2
    · exact hBmem 3
    · exact hBmem 7
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · have h0 : firstFlowGenB 0 = (1 / 2 : ℝ) • (firstFlowGenA 0 + firstFlowGenA 1) := by
        ext i j; simp [firstFlowGenA, firstFlowGenB]; ring
      change firstFlowGenB 0 ∈ _
      rw [h0]; exact Submodule.smul_mem _ _ (add_mem (hAmem 0) (hAmem 1))
    · have h1 : firstFlowGenB 1 = (1 / 2 : ℝ) • (firstFlowGenA 0 - firstFlowGenA 1) := by
        ext i j; simp [firstFlowGenA, firstFlowGenB]; ring
      change firstFlowGenB 1 ∈ _
      rw [h1]; exact Submodule.smul_mem _ _ (sub_mem (hAmem 0) (hAmem 1))
    · exact hAmem 5
    · exact hAmem 6
    · have h4 : firstFlowGenB 4 = firstFlowGenA 2 + firstFlowGenA 7 := by
        simp only [firstFlowGenA, firstFlowGenB]; abel
      change firstFlowGenB 4 ∈ _; rw [h4]; exact add_mem (hAmem 2) (hAmem 7)
    · have h5 : firstFlowGenB 5 = (1 / 2 : ℝ) • (firstFlowGenA 3 + firstFlowGenA 4) := by
        ext i j; simp [firstFlowGenA, firstFlowGenB]; ring
      change firstFlowGenB 5 ∈ _
      rw [h5]; exact Submodule.smul_mem _ _ (add_mem (hAmem 3) (hAmem 4))
    · have h6 : firstFlowGenB 6 = (1 / 2 : ℝ) • (firstFlowGenA 4 - firstFlowGenA 3) := by
        ext i j; simp [firstFlowGenA, firstFlowGenB]; ring
      change firstFlowGenB 6 ∈ _
      rw [h6]; exact Submodule.smul_mem _ _ (sub_mem (hAmem 4) (hAmem 3))
    · exact hAmem 7

/-- The eight first-flow generators `firstFlowGenB` are linearly independent over `ℝ`. -/
theorem linearIndependent_firstFlowGenB : LinearIndependent ℝ firstFlowGenB := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmat : (∑ k : Fin 8, c k • (firstFlowGenB k : Matrix (Fin 4) (Fin 4) ℝ)) = 0 := by
    simpa using congr_arg Subtype.val hc
  have h01 := congr_fun (congr_fun hmat 0) 1
  have h10 := congr_fun (congr_fun hmat 1) 0
  have h03 := congr_fun (congr_fun hmat 0) 3
  have h23 := congr_fun (congr_fun hmat 2) 3
  have h00 := congr_fun (congr_fun hmat 0) 0
  have h02 := congr_fun (congr_fun hmat 0) 2
  have h13 := congr_fun (congr_fun hmat 1) 3
  have h22 := congr_fun (congr_fun hmat 2) 2
  simp only [Fin.sum_univ_eight, firstFlowGenB, AddSubgroupClass.coe_sub,
    coe_sp4BasisElement, sp4Gen_two, sp4Gen_three,
    sp4Gen_four, sp4Gen_five, sp4Gen_six, sp4Gen_seven, sp4Gen_eight, sp4Gen_nine,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
    sp4I₃_apply, sp4I₄_apply, sp4I₅_apply, sp4I₆_apply,
    sp4I₇_apply, sp4I₈_apply, sp4I₉_apply, sp4I₁₀_apply] at h01 h10 h03 h23 h00 h02 h13 h22
  norm_num at h01 h10 h03 h23 h00 h02 h13 h22
  intro k
  fin_cases k
  · exact h01
  · exact h10
  · exact h03
  · change c 3 = 0; linarith
  · exact h00
  · exact h02
  · exact h13
  · exact h22

/-- The subspace spanned by the first-flow generators has dimension `8 < 10`. -/
theorem finrank_span_firstFlowGenA :
    Module.finrank ℝ (Submodule.span ℝ (Set.range firstFlowGenA)) = 8 := by
  rw [span_firstFlowGenA_eq_span_firstFlowGenB,
    finrank_span_eq_card linearIndependent_firstFlowGenB, Fintype.card_fin]

/-- Every `kowalevskiLaxL c₀ lam s` lies in the 8-dimensional first-flow subspace. -/
theorem kowalevskiLaxL_mem_span_firstFlow (c₀ lam : ℝ) (s : TopState) :
    (⟨kowalevskiLaxL c₀ lam s, kowalevskiLaxL_mem_sp4 c₀ lam s⟩ : sp4LieAlgebra) ∈
      Submodule.span ℝ (Set.range firstFlowGenA) := by
  have hmem (k : Fin 8) : firstFlowGenA k ∈ Submodule.span ℝ (Set.range firstFlowGenA) :=
    Submodule.subset_span ⟨k, rfl⟩
  have heq : (⟨kowalevskiLaxL c₀ lam s, kowalevskiLaxL_mem_sp4 c₀ lam s⟩ : sp4LieAlgebra) =
      (c₀ / (2 * lam)) •
        (s.γ₁ • firstFlowGenA 2 + s.γ₂ • firstFlowGenA 0 + s.γ₃ • firstFlowGenA 3) -
      s.ω₁ • firstFlowGenA 5 - s.ω₂ • firstFlowGenA 4 - s.ω₃ • firstFlowGenA 6 -
      (2 * lam) • firstFlowGenA 7 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [firstFlowGenA] <;> ring
  rw [heq]
  exact sub_mem (sub_mem (sub_mem (sub_mem
    (Submodule.smul_mem _ _ (add_mem (add_mem
      (Submodule.smul_mem _ _ (hmem 2)) (Submodule.smul_mem _ _ (hmem 0)))
      (Submodule.smul_mem _ _ (hmem 3))))
    (Submodule.smul_mem _ _ (hmem 5)))
    (Submodule.smul_mem _ _ (hmem 4)))
    (Submodule.smul_mem _ _ (hmem 6)))
    (Submodule.smul_mem _ _ (hmem 7))

/-- Every `kowalevskiLaxB₂ lam s` lies in the 8-dimensional first-flow subspace. -/
theorem kowalevskiLaxB₂_mem_span_firstFlow (lam : ℝ) (s : TopState) :
    (⟨kowalevskiLaxB₂ lam s, kowalevskiLaxB₂_mem_sp4 lam s⟩ : sp4LieAlgebra) ∈
      Submodule.span ℝ (Set.range firstFlowGenA) := by
  have hmem (k : Fin 8) : firstFlowGenA k ∈ Submodule.span ℝ (Set.range firstFlowGenA) :=
    Submodule.subset_span ⟨k, rfl⟩
  have heq : (⟨kowalevskiLaxB₂ lam s, kowalevskiLaxB₂_mem_sp4 lam s⟩ : sp4LieAlgebra) =
      -(s.ω₁ / 2) • firstFlowGenA 5 - (s.ω₂ / 2) • firstFlowGenA 4 +
      (s.ω₃ / 2) • firstFlowGenA 1 - lam • firstFlowGenA 7 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [firstFlowGenA] <;> ring
  rw [heq]
  exact sub_mem (add_mem (sub_mem
    (Submodule.smul_mem _ _ (hmem 5))
    (Submodule.smul_mem _ _ (hmem 4)))
    (Submodule.smul_mem _ _ (hmem 1)))
    (Submodule.smul_mem _ _ (hmem 7))

/-! ### 3. Second-Flow Lax Pair $(L, B_1)$ and Appendix A (Eqs. 3.11–3.24, A.1–A.10) -/

/-- General 10-parameter matrix $B_1 \in \mathfrak{sp}(4, \mathbb{R})$ of Eq. (3.11) for the
second-flow Lax equation $\partial_r L = [B_1, L]$. -/
def kowalevskiLaxB₁ (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃

/-- Unapplied definitional equality for `kowalevskiLaxB₁`. -/
theorem kowalevskiLaxB₁_def (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : ℝ) :
    kowalevskiLaxB₁ a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ =
      sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ := by
  unfold kowalevskiLaxB₁; rfl

@[simp]
theorem kowalevskiLaxB₁_apply (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : ℝ) (i j : Fin 4) :
    kowalevskiLaxB₁ a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ i j =
      sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ i j := by
  unfold kowalevskiLaxB₁; rfl

/-- Every `kowalevskiLaxB₁` matrix lies in $\mathfrak{sp}(4, \mathbb{R})$. -/
theorem kowalevskiLaxB₁_mem_sp4 (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : ℝ) :
    kowalevskiLaxB₁ a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ ∈ sp4LieAlgebra :=
  sp4ParamMatrix_mem a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃

/-- The 10 linear equations of Appendix A (Eqs. A.1–A.10, with printed misprints in Eqs. A.1,
A.3, A.5, A.7, A.8 corrected) characterizing `∂_r L = [B₁, L]` for `c₀ ≠ 0`, `lam ≠ 0`. -/
def appendixAConditions (c₀ lam : ℝ) (s : TopState)
    (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : ℝ) : Prop :=
  -- (A.1)
  (a₁₂ * s.γ₂ * c₀ + a₁₃ * (s.γ₃ * c₀ + 2 * s.ω₂ * lam) + 2 * a₁₄ * s.ω₁ * lam -
    a₂₁ * s.γ₂ * c₀ + 2 * a₂₃ * s.ω₁ * lam + a₂₄ * (s.γ₃ * c₀ - 2 * s.ω₂ * lam) -
    s.γ₃ * c₀ * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) + s.γ₃ * s.ω₂ * (s.ω₁ ^ 2 + s.ω₂ ^ 2) = 0) ∧
  -- (A.2)
  (2 * a₁₁ * s.γ₂ * c₀ - 2 * a₁₂ * s.γ₁ * c₀ - 4 * a₁₃ * s.ω₁ * lam -
    2 * a₁₄ * (s.γ₃ * c₀ - 2 * s.ω₂ * lam) - s.γ₃ * c₀ * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) -
    s.γ₃ * s.ω₁ * (s.ω₁ ^ 2 + s.ω₂ ^ 2) = 0) ∧
  -- (A.3)
  (a₁₁ * c₀ * (s.γ₃ * c₀ - 2 * s.ω₂ * lam) + 2 * a₁₂ * s.ω₁ * c₀ * lam -
    2 * a₁₃ * c₀ * (s.γ₁ * c₀ + 2 * lam ^ 2) + a₁₄ * c₀ * (s.γ₂ * c₀ + 2 * s.ω₃ * lam) -
    a₂₃ * s.γ₂ * c₀ ^ 2 - a₃₃ * c₀ * (s.γ₃ * c₀ - 2 * s.ω₂ * lam) + 2 * a₄₃ * s.ω₁ * c₀ * lam +
    s.ω₂ * c₀ ^ 2 * (s.γ₁ ^ 2 + s.γ₂ ^ 2) + s.ω₃ * c₀ * lam * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) -
    (s.γ₁ * s.ω₂ * c₀ - s.γ₂ * s.ω₁ * c₀ - s.ω₁ * s.ω₃ * lam) * (s.ω₁ ^ 2 + s.ω₂ ^ 2) +
    s.γ₃ * c₀ * lam * (s.γ₁ * c₀ + s.ω₁ ^ 2 - s.ω₂ ^ 2) = 0) ∧
  -- (A.4)
  (-2 * a₁₁ * s.ω₁ * c₀ * lam - a₁₂ * c₀ * (s.γ₃ * c₀ + 2 * s.ω₂ * lam) +
    a₁₃ * c₀ * (s.γ₂ * c₀ - 2 * s.ω₃ * lam) + 4 * a₁₄ * c₀ * lam ^ 2 - a₂₄ * s.γ₂ * c₀ ^ 2 -
    2 * a₃₃ * s.ω₁ * c₀ * lam - a₃₄ * c₀ * (s.γ₃ * c₀ - 2 * s.ω₂ * lam) +
    s.ω₃ * c₀ * lam * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) -
    s.γ₃ * c₀ * lam * (s.γ₂ * c₀ + 2 * s.ω₁ * s.ω₂) -
    s.ω₂ * s.ω₃ * lam * (s.ω₁ ^ 2 + s.ω₂ ^ 2) = 0) ∧
  -- (A.5)
  (-2 * a₁₁ * s.γ₂ * c₀ + 2 * a₂₁ * s.γ₁ * c₀ + 2 * a₂₃ * (s.γ₃ * c₀ + 2 * s.ω₂ * lam) +
    4 * a₂₄ * s.ω₁ * lam - s.γ₃ * c₀ * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) -
    s.γ₃ * s.ω₁ * (s.ω₁ ^ 2 + s.ω₂ ^ 2) = 0) ∧
  -- (A.6)
  (-2 * a₁₁ * s.ω₁ * c₀ * lam - a₁₃ * s.γ₂ * c₀ ^ 2 + a₂₁ * c₀ * (s.γ₃ * c₀ - 2 * s.ω₂ * lam) -
    4 * a₂₃ * c₀ * lam ^ 2 + a₂₄ * c₀ * (s.γ₂ * c₀ + 2 * s.ω₃ * lam) -
    2 * a₃₃ * s.ω₁ * c₀ * lam + a₄₃ * c₀ * (s.γ₃ * c₀ + 2 * s.ω₂ * lam) -
    s.ω₃ * c₀ * lam * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) +
    s.γ₃ * c₀ * lam * (s.γ₂ * c₀ + 2 * s.ω₁ * s.ω₂) +
    s.ω₂ * s.ω₃ * lam * (s.ω₁ ^ 2 + s.ω₂ ^ 2) = 0) ∧
  -- (A.7)
  (a₁₁ * c₀ * (s.γ₃ * c₀ + 2 * s.ω₂ * lam) - a₁₄ * s.γ₂ * c₀ ^ 2 - 2 * a₂₁ * s.ω₁ * c₀ * lam +
    a₂₃ * c₀ * (s.γ₂ * c₀ - 2 * s.ω₃ * lam) + 2 * a₂₄ * c₀ * (s.γ₁ * c₀ + 2 * lam ^ 2) -
    a₃₃ * c₀ * (s.γ₃ * c₀ + 2 * s.ω₂ * lam) - 2 * a₃₄ * s.ω₁ * c₀ * lam -
    s.ω₂ * c₀ ^ 2 * (s.γ₁ ^ 2 + s.γ₂ ^ 2) + s.ω₃ * c₀ * lam * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) +
    (s.γ₁ * s.ω₂ * c₀ - s.γ₂ * s.ω₁ * c₀ + s.ω₁ * s.ω₃ * lam) * (s.ω₁ ^ 2 + s.ω₂ ^ 2) +
    s.γ₃ * c₀ * lam * (s.γ₁ * c₀ + s.ω₁ ^ 2 - s.ω₂ ^ 2) = 0) ∧
  -- (A.8)
  (-a₁₃ * (s.γ₃ * c₀ + 2 * s.ω₂ * lam) + 2 * a₁₄ * s.ω₁ * lam + 2 * a₂₃ * s.ω₁ * lam -
    a₂₄ * (s.γ₃ * c₀ - 2 * s.ω₂ * lam) + a₃₄ * (s.γ₂ * c₀ + 2 * s.ω₃ * lam) -
    a₄₃ * (s.γ₂ * c₀ - 2 * s.ω₃ * lam) + s.γ₃ * c₀ * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) -
    s.γ₃ * s.ω₂ * (s.ω₁ ^ 2 + s.ω₂ ^ 2) = 0) ∧
  -- (A.9)
  (-2 * a₁₄ * (s.γ₃ * c₀ + 2 * s.ω₂ * lam) + 4 * a₂₄ * s.ω₁ * lam +
    2 * a₃₃ * (s.γ₂ * c₀ - 2 * s.ω₃ * lam) + 2 * a₃₄ * (s.γ₁ * c₀ + 4 * lam ^ 2) -
    (s.γ₃ * c₀ + 2 * s.ω₂ * lam) * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) -
    2 * s.ω₁ * lam * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) - s.γ₃ * s.ω₁ * (s.ω₁ ^ 2 + s.ω₂ ^ 2) = 0) ∧
  -- (A.10)
  (-4 * a₁₃ * s.ω₁ * lam + 2 * a₂₃ * (s.γ₃ * c₀ - 2 * s.ω₂ * lam) -
    2 * a₃₃ * (s.γ₂ * c₀ + 2 * s.ω₃ * lam) - 2 * a₄₃ * (s.γ₁ * c₀ + 4 * lam ^ 2) -
    (s.γ₃ * c₀ - 2 * s.ω₂ * lam) * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) +
    2 * s.ω₁ * lam * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) - s.γ₃ * s.ω₁ * (s.ω₁ ^ 2 + s.ω₂ ^ 2) = 0)

/-- Equivalence of the second-flow Lax commutator equation `∂_r L = [B₁, L]` (Eq. 3.13) with
the 10 linear equations `appendixAConditions` for `c₀ ≠ 0` and `lam ≠ 0`. -/
theorem secondFlow_lax_commutator_iff {c₀ lam : ℝ} (hc₀ : c₀ ≠ 0) (hlam : lam ≠ 0)
    (s : TopState) (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : ℝ) :
    kowalevskiLaxLDeriv c₀ lam (secondFlowRhs c₀ s) =
      ⁅kowalevskiLaxB₁ a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃, kowalevskiLaxL c₀ lam s⁆ ↔
      appendixAConditions c₀ lam s a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ := by
  set M := kowalevskiLaxLDeriv c₀ lam (secondFlowRhs c₀ s) -
    ⁅kowalevskiLaxB₁ a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃, kowalevskiLaxL c₀ lam s⁆
  have hM : M ∈ sp4LieAlgebra :=
    sub_mem (kowalevskiLaxLDeriv_mem_sp4 c₀ lam _)
      (LieSubalgebra.lie_mem _ (kowalevskiLaxB₁_mem_sp4 _ _ _ _ _ _ _ _ _ _)
        (kowalevskiLaxL_mem_sp4 c₀ lam s))
  have hMeq : M = 0 ↔
      M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 1 0 = 0 ∧
      M 1 2 = 0 ∧ M 1 3 = 0 ∧ M 2 2 = 0 ∧ M 2 3 = 0 ∧ M 3 2 = 0 := by
    conv_lhs => rw [eq_sp4ParamMatrix_of_mem hM]
    rw [sp4ParamMatrix_eq_zero_iff]
  have h2lam : -2 * lam ≠ 0 := mul_ne_zero (by norm_num) hlam
  have h2lamc₀ : -2 * lam * c₀ ≠ 0 := mul_ne_zero h2lam hc₀
  have he1 : -2 * lam * M 0 0 =
      a₁₂ * s.γ₂ * c₀ + a₁₃ * (s.γ₃ * c₀ + 2 * s.ω₂ * lam) + 2 * a₁₄ * s.ω₁ * lam -
      a₂₁ * s.γ₂ * c₀ + 2 * a₂₃ * s.ω₁ * lam + a₂₄ * (s.γ₃ * c₀ - 2 * s.ω₂ * lam) -
      s.γ₃ * c₀ * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) + s.γ₃ * s.ω₂ * (s.ω₁ ^ 2 + s.ω₂ ^ 2) := by
    simp only [M, Matrix.sub_apply, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
      Fin.sum_univ_four, kowalevskiLaxLDeriv_apply, kowalevskiLaxB₁_apply,
      sp4ParamMatrix_apply, kowalevskiLaxL_apply, secondFlowRhs_γ₁]
    field_simp [hlam, hc₀]; ring
  have he2 : -2 * lam * M 0 1 =
      2 * a₁₁ * s.γ₂ * c₀ - 2 * a₁₂ * s.γ₁ * c₀ - 4 * a₁₃ * s.ω₁ * lam -
      2 * a₁₄ * (s.γ₃ * c₀ - 2 * s.ω₂ * lam) - s.γ₃ * c₀ * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) -
      s.γ₃ * s.ω₁ * (s.ω₁ ^ 2 + s.ω₂ ^ 2) := by
    simp only [M, Matrix.sub_apply, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
      Fin.sum_univ_four, kowalevskiLaxLDeriv_apply, kowalevskiLaxB₁_apply,
      sp4ParamMatrix_apply, kowalevskiLaxL_apply, secondFlowRhs_γ₂]
    field_simp [hlam, hc₀]; ring
  have he3 : -2 * lam * c₀ * M 0 2 =
      a₁₁ * c₀ * (s.γ₃ * c₀ - 2 * s.ω₂ * lam) + 2 * a₁₂ * s.ω₁ * c₀ * lam -
      2 * a₁₃ * c₀ * (s.γ₁ * c₀ + 2 * lam ^ 2) + a₁₄ * c₀ * (s.γ₂ * c₀ + 2 * s.ω₃ * lam) -
      a₂₃ * s.γ₂ * c₀ ^ 2 - a₃₃ * c₀ * (s.γ₃ * c₀ - 2 * s.ω₂ * lam) +
      2 * a₄₃ * s.ω₁ * c₀ * lam + s.ω₂ * c₀ ^ 2 * (s.γ₁ ^ 2 + s.γ₂ ^ 2) +
      s.ω₃ * c₀ * lam * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) -
      (s.γ₁ * s.ω₂ * c₀ - s.γ₂ * s.ω₁ * c₀ - s.ω₁ * s.ω₃ * lam) * (s.ω₁ ^ 2 + s.ω₂ ^ 2) +
      s.γ₃ * c₀ * lam * (s.γ₁ * c₀ + s.ω₁ ^ 2 - s.ω₂ ^ 2) := by
    simp only [M, Matrix.sub_apply, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
      Fin.sum_univ_four, kowalevskiLaxLDeriv_apply, kowalevskiLaxB₁_apply,
      sp4ParamMatrix_apply, kowalevskiLaxL_apply, secondFlowRhs_γ₃, secondFlowRhs_ω₂]
    field_simp [hlam, hc₀]; ring
  have he4 : -2 * lam * c₀ * M 0 3 =
      -2 * a₁₁ * s.ω₁ * c₀ * lam - a₁₂ * c₀ * (s.γ₃ * c₀ + 2 * s.ω₂ * lam) +
      a₁₃ * c₀ * (s.γ₂ * c₀ - 2 * s.ω₃ * lam) + 4 * a₁₄ * c₀ * lam ^ 2 - a₂₄ * s.γ₂ * c₀ ^ 2 -
      2 * a₃₃ * s.ω₁ * c₀ * lam - a₃₄ * c₀ * (s.γ₃ * c₀ - 2 * s.ω₂ * lam) +
      s.ω₃ * c₀ * lam * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) -
      s.γ₃ * c₀ * lam * (s.γ₂ * c₀ + 2 * s.ω₁ * s.ω₂) -
      s.ω₂ * s.ω₃ * lam * (s.ω₁ ^ 2 + s.ω₂ ^ 2) := by
    simp only [M, Matrix.sub_apply, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
      Fin.sum_univ_four, kowalevskiLaxLDeriv_apply, kowalevskiLaxB₁_apply,
      sp4ParamMatrix_apply, kowalevskiLaxL_apply, secondFlowRhs_ω₁]
    field_simp [hlam, hc₀]; ring
  have he5 : -2 * lam * M 1 0 =
      -2 * a₁₁ * s.γ₂ * c₀ + 2 * a₂₁ * s.γ₁ * c₀ + 2 * a₂₃ * (s.γ₃ * c₀ + 2 * s.ω₂ * lam) +
      4 * a₂₄ * s.ω₁ * lam - s.γ₃ * c₀ * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) -
      s.γ₃ * s.ω₁ * (s.ω₁ ^ 2 + s.ω₂ ^ 2) := by
    simp only [M, Matrix.sub_apply, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
      Fin.sum_univ_four, kowalevskiLaxLDeriv_apply, kowalevskiLaxB₁_apply,
      sp4ParamMatrix_apply, kowalevskiLaxL_apply, secondFlowRhs_γ₂]
    field_simp [hlam, hc₀]; ring
  have he6 : -2 * lam * c₀ * M 1 2 =
      -2 * a₁₁ * s.ω₁ * c₀ * lam - a₁₃ * s.γ₂ * c₀ ^ 2 + a₂₁ * c₀ * (s.γ₃ * c₀ - 2 * s.ω₂ * lam) -
      4 * a₂₃ * c₀ * lam ^ 2 + a₂₄ * c₀ * (s.γ₂ * c₀ + 2 * s.ω₃ * lam) -
      2 * a₃₃ * s.ω₁ * c₀ * lam + a₄₃ * c₀ * (s.γ₃ * c₀ + 2 * s.ω₂ * lam) -
      s.ω₃ * c₀ * lam * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) +
      s.γ₃ * c₀ * lam * (s.γ₂ * c₀ + 2 * s.ω₁ * s.ω₂) +
      s.ω₂ * s.ω₃ * lam * (s.ω₁ ^ 2 + s.ω₂ ^ 2) := by
    simp only [M, Matrix.sub_apply, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
      Fin.sum_univ_four, kowalevskiLaxLDeriv_apply, kowalevskiLaxB₁_apply,
      sp4ParamMatrix_apply, kowalevskiLaxL_apply, secondFlowRhs_ω₁]
    field_simp [hlam, hc₀]; ring
  have he7 : -2 * lam * c₀ * M 1 3 =
      a₁₁ * c₀ * (s.γ₃ * c₀ + 2 * s.ω₂ * lam) - a₁₄ * s.γ₂ * c₀ ^ 2 - 2 * a₂₁ * s.ω₁ * c₀ * lam +
      a₂₃ * c₀ * (s.γ₂ * c₀ - 2 * s.ω₃ * lam) + 2 * a₂₄ * c₀ * (s.γ₁ * c₀ + 2 * lam ^ 2) -
      a₃₃ * c₀ * (s.γ₃ * c₀ + 2 * s.ω₂ * lam) - 2 * a₃₄ * s.ω₁ * c₀ * lam -
      s.ω₂ * c₀ ^ 2 * (s.γ₁ ^ 2 + s.γ₂ ^ 2) + s.ω₃ * c₀ * lam * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) +
      (s.γ₁ * s.ω₂ * c₀ - s.γ₂ * s.ω₁ * c₀ + s.ω₁ * s.ω₃ * lam) * (s.ω₁ ^ 2 + s.ω₂ ^ 2) +
      s.γ₃ * c₀ * lam * (s.γ₁ * c₀ + s.ω₁ ^ 2 - s.ω₂ ^ 2) := by
    simp only [M, Matrix.sub_apply, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
      Fin.sum_univ_four, kowalevskiLaxLDeriv_apply, kowalevskiLaxB₁_apply,
      sp4ParamMatrix_apply, kowalevskiLaxL_apply, secondFlowRhs_γ₃, secondFlowRhs_ω₂]
    field_simp [hlam, hc₀]; ring
  have he8 : -2 * lam * M 2 2 =
      -a₁₃ * (s.γ₃ * c₀ + 2 * s.ω₂ * lam) + 2 * a₁₄ * s.ω₁ * lam + 2 * a₂₃ * s.ω₁ * lam -
      a₂₄ * (s.γ₃ * c₀ - 2 * s.ω₂ * lam) + a₃₄ * (s.γ₂ * c₀ + 2 * s.ω₃ * lam) -
      a₄₃ * (s.γ₂ * c₀ - 2 * s.ω₃ * lam) + s.γ₃ * c₀ * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) -
      s.γ₃ * s.ω₂ * (s.ω₁ ^ 2 + s.ω₂ ^ 2) := by
    simp only [M, Matrix.sub_apply, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
      Fin.sum_univ_four, kowalevskiLaxLDeriv_apply, kowalevskiLaxB₁_apply,
      sp4ParamMatrix_apply, kowalevskiLaxL_apply, secondFlowRhs_γ₁]
    field_simp [hlam, hc₀]; ring
  have he9 : -2 * lam * M 2 3 =
      -2 * a₁₄ * (s.γ₃ * c₀ + 2 * s.ω₂ * lam) + 4 * a₂₄ * s.ω₁ * lam +
      2 * a₃₃ * (s.γ₂ * c₀ - 2 * s.ω₃ * lam) + 2 * a₃₄ * (s.γ₁ * c₀ + 4 * lam ^ 2) -
      (s.γ₃ * c₀ + 2 * s.ω₂ * lam) * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) -
      2 * s.ω₁ * lam * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) - s.γ₃ * s.ω₁ * (s.ω₁ ^ 2 + s.ω₂ ^ 2) := by
    simp only [M, Matrix.sub_apply, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
      Fin.sum_univ_four, kowalevskiLaxLDeriv_apply, kowalevskiLaxB₁_apply,
      sp4ParamMatrix_apply, kowalevskiLaxL_apply, secondFlowRhs_γ₂, secondFlowRhs_ω₃]
    field_simp [hlam, hc₀]; ring
  have he10 : -2 * lam * M 3 2 =
      -4 * a₁₃ * s.ω₁ * lam + 2 * a₂₃ * (s.γ₃ * c₀ - 2 * s.ω₂ * lam) -
      2 * a₃₃ * (s.γ₂ * c₀ + 2 * s.ω₃ * lam) - 2 * a₄₃ * (s.γ₁ * c₀ + 4 * lam ^ 2) -
      (s.γ₃ * c₀ - 2 * s.ω₂ * lam) * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) +
      2 * s.ω₁ * lam * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) - s.γ₃ * s.ω₁ * (s.ω₁ ^ 2 + s.ω₂ ^ 2) := by
    simp only [M, Matrix.sub_apply, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
      Fin.sum_univ_four, kowalevskiLaxLDeriv_apply, kowalevskiLaxB₁_apply,
      sp4ParamMatrix_apply, kowalevskiLaxL_apply, secondFlowRhs_γ₂, secondFlowRhs_ω₃]
    field_simp [hlam, hc₀]; ring
  have h00 : M 0 0 = 0 ↔ -2 * lam * M 0 0 = 0 := by rw [mul_eq_zero]; simp [hlam]
  have h01 : M 0 1 = 0 ↔ -2 * lam * M 0 1 = 0 := by rw [mul_eq_zero]; simp [hlam]
  have h02 : M 0 2 = 0 ↔ -2 * lam * c₀ * M 0 2 = 0 := by rw [mul_eq_zero]; simp [hlam, hc₀]
  have h03 : M 0 3 = 0 ↔ -2 * lam * c₀ * M 0 3 = 0 := by rw [mul_eq_zero]; simp [hlam, hc₀]
  have h10 : M 1 0 = 0 ↔ -2 * lam * M 1 0 = 0 := by rw [mul_eq_zero]; simp [hlam]
  have h12 : M 1 2 = 0 ↔ -2 * lam * c₀ * M 1 2 = 0 := by rw [mul_eq_zero]; simp [hlam, hc₀]
  have h13 : M 1 3 = 0 ↔ -2 * lam * c₀ * M 1 3 = 0 := by rw [mul_eq_zero]; simp [hlam, hc₀]
  have h22 : M 2 2 = 0 ↔ -2 * lam * M 2 2 = 0 := by rw [mul_eq_zero]; simp [hlam]
  have h23 : M 2 3 = 0 ↔ -2 * lam * M 2 3 = 0 := by rw [mul_eq_zero]; simp [hlam]
  have h32 : M 3 2 = 0 ↔ -2 * lam * M 3 2 = 0 := by rw [mul_eq_zero]; simp [hlam]
  rw [← sub_eq_zero]
  change M = 0 ↔ _
  rw [hMeq, h00, h01, h02, h03, h10, h12, h13, h22, h23, h32,
    he1, he2, he3, he4, he5, he6, he7, he8, he9, he10]
  rfl

/-- Universal canonical second-flow Lax partner `B₁⁰ ∈ sp(4, ℝ)` defined everywhere for
`c₀ ≠ 0`, `lam ≠ 0`, and `s : TopState` (prior to the gauge normalization `a₂₃ = -1, a₂₄ = -2`). -/
noncomputable def kowalevskiLaxB₁Canon (c₀ lam : ℝ) (s : TopState) : Matrix (Fin 4) (Fin 4) ℝ :=
  kowalevskiLaxB₁
    (-lam * gammaHat₁ c₀ s)
    (-lam * gammaHat₂ c₀ s)
    ((gammaHat₁ c₀ s * s.ω₂ - gammaHat₂ c₀ s * s.ω₁) / 2)
    (-(gammaHat₁ c₀ s * s.ω₁ + gammaHat₂ c₀ s * s.ω₂) / 2)
    (-lam * gammaHat₂ c₀ s)
    ((gammaHat₁ c₀ s * s.ω₁ + gammaHat₂ c₀ s * s.ω₂) / 2)
    ((gammaHat₁ c₀ s * s.ω₂ - gammaHat₂ c₀ s * s.ω₁) / 2)
    0 0 0

@[simp]
theorem kowalevskiLaxB₁Canon_apply (c₀ lam : ℝ) (s : TopState) (i j : Fin 4) :
    kowalevskiLaxB₁Canon c₀ lam s i j =
      kowalevskiLaxB₁
        (-lam * gammaHat₁ c₀ s)
        (-lam * gammaHat₂ c₀ s)
        ((gammaHat₁ c₀ s * s.ω₂ - gammaHat₂ c₀ s * s.ω₁) / 2)
        (-(gammaHat₁ c₀ s * s.ω₁ + gammaHat₂ c₀ s * s.ω₂) / 2)
        (-lam * gammaHat₂ c₀ s)
        ((gammaHat₁ c₀ s * s.ω₁ + gammaHat₂ c₀ s * s.ω₂) / 2)
        ((gammaHat₁ c₀ s * s.ω₂ - gammaHat₂ c₀ s * s.ω₁) / 2)
        0 0 0 i j := by
  unfold kowalevskiLaxB₁Canon; rfl

/-- `kowalevskiLaxB₁Canon c₀ lam s` belongs to $\mathfrak{sp}(4, \mathbb{R})$. -/
theorem kowalevskiLaxB₁Canon_mem_sp4 (c₀ lam : ℝ) (s : TopState) :
    kowalevskiLaxB₁Canon c₀ lam s ∈ sp4LieAlgebra :=
  kowalevskiLaxB₁_mem_sp4 _ _ _ _ _ _ _ _ _ _

/-- Universal second-flow commutator identity: `kowalevskiLaxB₁Canon c₀ lam s` satisfies
`∂_r L = [B₁⁰, L]` identically for all `c₀ ≠ 0`, `lam ≠ 0`, and `s : TopState`. -/
theorem kowalevskiLaxB₁Canon_lax {c₀ lam : ℝ} (hc₀ : c₀ ≠ 0) (hlam : lam ≠ 0) (s : TopState) :
    kowalevskiLaxLDeriv c₀ lam (secondFlowRhs c₀ s) =
      ⁅kowalevskiLaxB₁Canon c₀ lam s, kowalevskiLaxL c₀ lam s⁆ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_four, kowalevskiLaxLDeriv_apply, kowalevskiLaxB₁Canon_apply,
      kowalevskiLaxB₁_apply, sp4ParamMatrix_apply, kowalevskiLaxL_apply,
      gammaHat₁_apply, gammaHat₂_apply, secondFlowRhs_ω₁, secondFlowRhs_ω₂, secondFlowRhs_ω₃,
      secondFlowRhs_γ₁, secondFlowRhs_γ₂, secondFlowRhs_γ₃] <;>
    field_simp [hlam, hc₀] <;>
    ring

/-- Every `kowalevskiLaxB₁Canon c₀ lam s` satisfies all 10 linear equations of
`appendixAConditions` for `c₀ ≠ 0` and `lam ≠ 0`. -/
theorem kowalevskiLaxB₁Canon_appendixAConditions {c₀ lam : ℝ} (hc₀ : c₀ ≠ 0) (hlam : lam ≠ 0)
    (s : TopState) :
    appendixAConditions c₀ lam s
      (-lam * gammaHat₁ c₀ s)
      (-lam * gammaHat₂ c₀ s)
      ((gammaHat₁ c₀ s * s.ω₂ - gammaHat₂ c₀ s * s.ω₁) / 2)
      (-(gammaHat₁ c₀ s * s.ω₁ + gammaHat₂ c₀ s * s.ω₂) / 2)
      (-lam * gammaHat₂ c₀ s)
      ((gammaHat₁ c₀ s * s.ω₁ + gammaHat₂ c₀ s * s.ω₂) / 2)
      ((gammaHat₁ c₀ s * s.ω₂ - gammaHat₂ c₀ s * s.ω₁) / 2)
      0 0 0 :=
  (secondFlow_lax_commutator_iff hc₀ hlam s _ _ _ _ _ _ _ _ _ _).mp
    (kowalevskiLaxB₁Canon_lax hc₀ hlam s)

/-- Counterexample showing printed Eq. (A.1) fails on a true solution of `appendixAConditions`:
printed Eq. (A.1) wrote `ω₃ * c₀` instead of `γ₃ * c₀` in the `a₂₄` coefficient and
`+ γ₃ * ω₃ * (ω₁² + ω₂²)` instead of `+ γ₃ * ω₂ * (ω₁² + ω₂²)`. -/
theorem appendixA1_printed_typo_counterexample :
    ∃ (c₀ lam : ℝ) (s : TopState) (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : ℝ),
      appendixAConditions c₀ lam s a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ ∧
      a₁₂ * s.γ₂ * c₀ + a₁₃ * (s.γ₃ * c₀ + 2 * s.ω₂ * lam) + 2 * a₁₄ * s.ω₁ * lam -
        a₂₁ * s.γ₂ * c₀ + 2 * a₂₃ * s.ω₁ * lam + a₂₄ * (s.ω₃ * c₀ - 2 * s.ω₂ * lam) -
        s.γ₃ * c₀ * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) + s.γ₃ * s.ω₃ * (s.ω₁ ^ 2 + s.ω₂ ^ 2) ≠ 0 := by
  let s : TopState := ⟨0, 1, 2, 0, 0, 1⟩
  refine ⟨1, 1, s, _, _, _, _, _, _, _, 0, 0, 0,
    kowalevskiLaxB₁Canon_appendixAConditions one_ne_zero one_ne_zero s, ?_⟩
  simp only [s, gammaHat₁_apply, gammaHat₂_apply]
  norm_num

/-- Counterexample showing printed Eq. (A.3) fails on a true solution of `appendixAConditions`:
printed Eq. (A.3) wrote `-a₃₃ * c₀ * (ω₃ * c₀ - 2 * ω₂ * lam)` instead of
`-a₃₃ * c₀ * (γ₃ * c₀ - 2 * ω₂ * lam)`. -/
theorem appendixA3_printed_typo_counterexample :
    ∃ (c₀ lam : ℝ) (s : TopState) (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : ℝ),
      appendixAConditions c₀ lam s a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ ∧
      a₁₁ * c₀ * (s.γ₃ * c₀ - 2 * s.ω₂ * lam) + 2 * a₁₂ * s.ω₁ * c₀ * lam -
        2 * a₁₃ * c₀ * (s.γ₁ * c₀ + 2 * lam ^ 2) + a₁₄ * c₀ * (s.γ₂ * c₀ + 2 * s.ω₃ * lam) -
        a₂₃ * s.γ₂ * c₀ ^ 2 - a₃₃ * c₀ * (s.ω₃ * c₀ - 2 * s.ω₂ * lam) +
        2 * a₄₃ * s.ω₁ * c₀ * lam + s.ω₂ * c₀ ^ 2 * (s.γ₁ ^ 2 + s.γ₂ ^ 2) +
        s.ω₃ * c₀ * lam * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) -
        (s.γ₁ * s.ω₂ * c₀ - s.γ₂ * s.ω₁ * c₀ - s.ω₁ * s.ω₃ * lam) * (s.ω₁ ^ 2 + s.ω₂ ^ 2) +
        s.γ₃ * c₀ * lam * (s.γ₁ * c₀ + s.ω₁ ^ 2 - s.ω₂ ^ 2) ≠ 0 := by
  let s : TopState := ⟨0, 0, 1, 0, 0, 0⟩
  let B := kowalevskiLaxB₁Canon 1 1 s + kowalevskiLaxL 1 1 s
  have hB : B ∈ sp4LieAlgebra :=
    add_mem (kowalevskiLaxB₁Canon_mem_sp4 1 1 s) (kowalevskiLaxL_mem_sp4 1 1 s)
  have hBlax : kowalevskiLaxLDeriv 1 1 (secondFlowRhs 1 s) = ⁅B, kowalevskiLaxL 1 1 s⁆ := by
    have hL : ⁅kowalevskiLaxL 1 1 s, kowalevskiLaxL 1 1 s⁆ = 0 := lie_self _
    simp only [B, LieRing.of_associative_ring_bracket, Matrix.add_mul, Matrix.mul_add] at hL ⊢
    rw [kowalevskiLaxB₁Canon_lax one_ne_zero one_ne_zero s]
    simp only [LieRing.of_associative_ring_bracket] at hL ⊢
    calc kowalevskiLaxB₁Canon 1 1 s * kowalevskiLaxL 1 1 s -
          kowalevskiLaxL 1 1 s * kowalevskiLaxB₁Canon 1 1 s
        = kowalevskiLaxB₁Canon 1 1 s * kowalevskiLaxL 1 1 s -
            kowalevskiLaxL 1 1 s * kowalevskiLaxB₁Canon 1 1 s +
            (kowalevskiLaxL 1 1 s * kowalevskiLaxL 1 1 s -
              kowalevskiLaxL 1 1 s * kowalevskiLaxL 1 1 s) := by rw [hL, add_zero]
      _ = _ := by abel
  have hBcond : appendixAConditions 1 1 s (B 0 0) (B 0 1) (B 0 2) (B 0 3) (B 1 0)
      (B 1 2) (B 1 3) (B 2 2) (B 2 3) (B 3 2) := by
    rw [← secondFlow_lax_commutator_iff one_ne_zero one_ne_zero s, kowalevskiLaxB₁_def,
      (eq_sp4ParamMatrix_of_mem hB).symm]
    exact hBlax
  refine ⟨1, 1, s, B 0 0, B 0 1, B 0 2, B 0 3, B 1 0, B 1 2, B 1 3, B 2 2, B 2 3, B 3 2,
    hBcond, ?_⟩
  simp only [B, s, Matrix.add_apply, kowalevskiLaxB₁Canon_apply, kowalevskiLaxB₁_apply,
    sp4ParamMatrix_apply, kowalevskiLaxL_apply, gammaHat₁_apply, gammaHat₂_apply]
  norm_num

/-- Counterexample showing printed Eq. (A.5) fails on a true solution of `appendixAConditions`:
printed Eq. (A.5) wrote `+2 * a₂₃ * (ω₃ * c₀ + 2 * ω₂ * lam)` instead of
`+2 * a₂₃ * (γ₃ * c₀ + 2 * ω₂ * lam)`. -/
theorem appendixA5_printed_typo_counterexample :
    ∃ (c₀ lam : ℝ) (s : TopState) (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : ℝ),
      appendixAConditions c₀ lam s a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ ∧
      -2 * a₁₁ * s.γ₂ * c₀ + 2 * a₂₁ * s.γ₁ * c₀ + 2 * a₂₃ * (s.ω₃ * c₀ + 2 * s.ω₂ * lam) +
        4 * a₂₄ * s.ω₁ * lam - s.γ₃ * c₀ * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) -
        s.γ₃ * s.ω₁ * (s.ω₁ ^ 2 + s.ω₂ ^ 2) ≠ 0 := by
  let s : TopState := ⟨1, 0, 1, 1, 0, 0⟩
  refine ⟨1, 1, s, _, _, _, _, _, _, _, 0, 0, 0,
    kowalevskiLaxB₁Canon_appendixAConditions one_ne_zero one_ne_zero s, ?_⟩
  simp only [s, gammaHat₁_apply, gammaHat₂_apply]
  norm_num

/-- Counterexample showing printed Eq. (A.7) fails on a true solution of `appendixAConditions`:
printed Eq. (A.7) wrote `+a₂₄ * (γ₁ * c₀ + 2 * c₀ * lam)` instead of
`+2 * a₂₄ * c₀ * (γ₁ * c₀ + 2 * lam ^ 2)` (and `ω₃ * c₀` instead of `γ₃ * c₀` in `a₃₃`). -/
theorem appendixA7_printed_typo_counterexample :
    ∃ (c₀ lam : ℝ) (s : TopState) (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : ℝ),
      appendixAConditions c₀ lam s a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ ∧
      a₁₁ * c₀ * (s.γ₃ * c₀ + 2 * s.ω₂ * lam) - a₁₄ * s.γ₂ * c₀ ^ 2 - 2 * a₂₁ * s.ω₁ * c₀ * lam +
        a₂₃ * c₀ * (s.γ₂ * c₀ - 2 * s.ω₃ * lam) + a₂₄ * (s.γ₁ * c₀ + 2 * c₀ * lam) -
        a₃₃ * c₀ * (s.ω₃ * c₀ + 2 * s.ω₂ * lam) - 2 * a₃₄ * s.ω₁ * c₀ * lam -
        s.ω₂ * c₀ ^ 2 * (s.γ₁ ^ 2 + s.γ₂ ^ 2) + s.ω₃ * c₀ * lam * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) +
        (s.γ₁ * s.ω₂ * c₀ - s.γ₂ * s.ω₁ * c₀ + s.ω₁ * s.ω₃ * lam) * (s.ω₁ ^ 2 + s.ω₂ ^ 2) +
        s.γ₃ * c₀ * lam * (s.γ₁ * c₀ + s.ω₁ ^ 2 - s.ω₂ ^ 2) ≠ 0 := by
  let s : TopState := ⟨0, 1, 2, 0, 0, 1⟩
  refine ⟨1, 1, s, _, _, _, _, _, _, _, 0, 0, 0,
    kowalevskiLaxB₁Canon_appendixAConditions one_ne_zero one_ne_zero s, ?_⟩
  simp only [s, gammaHat₁_apply, gammaHat₂_apply]
  norm_num

/-- Counterexample showing printed Eq. (A.8) fails on a true solution of `appendixAConditions`:
printed Eq. (A.8) wrote `ω₃ * c₀` instead of `γ₃ * c₀` in the `a₁₃` and `a₂₄` coefficients. -/
theorem appendixA8_printed_typo_counterexample :
    ∃ (c₀ lam : ℝ) (s : TopState) (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : ℝ),
      appendixAConditions c₀ lam s a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ ∧
      -a₁₃ * (s.ω₃ * c₀ + 2 * s.ω₂ * lam) + 2 * a₁₄ * s.ω₁ * lam + 2 * a₂₃ * s.ω₁ * lam -
        a₂₄ * (s.ω₃ * c₀ - 2 * s.ω₂ * lam) + a₃₄ * (s.γ₂ * c₀ + 2 * s.ω₃ * lam) -
        a₄₃ * (s.γ₂ * c₀ - 2 * s.ω₃ * lam) + s.γ₃ * c₀ * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) -
        s.γ₃ * s.ω₂ * (s.ω₁ ^ 2 + s.ω₂ ^ 2) ≠ 0 := by
  let s : TopState := ⟨0, 1, 2, 0, 0, 1⟩
  refine ⟨1, 1, s, _, _, _, _, _, _, _, 0, 0, 0,
    kowalevskiLaxB₁Canon_appendixAConditions one_ne_zero one_ne_zero s, ?_⟩
  simp only [s, gammaHat₁_apply, gammaHat₂_apply]
  norm_num

/-- The cube of any matrix in $\mathfrak{sp}(4, \mathbb{R})$ again lies in
$\mathfrak{sp}(4, \mathbb{R})$. -/
theorem pow_three_mem_sp4LieAlgebra {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A ∈ sp4LieAlgebra) :
    A ^ 3 ∈ sp4LieAlgebra := by
  rw [mem_sp4LieAlgebra_iff] at hA ⊢
  have hAT : Aᵀ * symplecticJ = -symplecticJ * A := by
    calc Aᵀ * symplecticJ = -(symplecticJ * A) := eq_neg_of_add_eq_zero_right hA
      _ = -symplecticJ * A := by rw [neg_mul]
  have h1 : Aᵀ * Aᵀ * (Aᵀ * symplecticJ) = -(symplecticJ * A * A * A) := by
    calc Aᵀ * Aᵀ * (Aᵀ * symplecticJ)
        = Aᵀ * (Aᵀ * (Aᵀ * symplecticJ)) := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * (Aᵀ * (-symplecticJ * A)) := by rw [hAT]
      _ = -(Aᵀ * ((Aᵀ * symplecticJ) * A)) := by
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(Aᵀ * ((-symplecticJ * A) * A)) := by rw [hAT]
      _ = (Aᵀ * symplecticJ) * A * A := by
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, neg_neg]
      _ = (-symplecticJ * A) * A * A := by rw [hAT]
      _ = -(symplecticJ * A * A * A) := by
        simp only [Matrix.neg_mul]
  calc symplecticJ * A ^ 3 + (A ^ 3)ᵀ * symplecticJ
      = symplecticJ * A * A * A + Aᵀ * Aᵀ * (Aᵀ * symplecticJ) := by
        simp only [pow_succ, pow_zero, one_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = symplecticJ * A * A * A + -(symplecticJ * A * A * A) := by rw [h1]
    _ = 0 := add_neg_cancel _

/-- Gauge invariance of `[B, L]` under adding real multiples of `L` and `L ^ 3` to `B`. -/
theorem bracket_add_self_pow_three (B L : Matrix (Fin 4) (Fin 4) ℝ) (α β : ℝ) :
    ⁅B + α • L + β • L ^ 3, L⁆ = ⁅B, L⁆ := by
  have hL3 : L ^ 3 * L = L * L ^ 3 := by
    rw [← pow_succ, ← pow_succ']
  simp only [LieRing.of_associative_ring_bracket, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, hL3]
  abel

/-- Determinant of the $2 \times 2$ gauge system normalizing the `(1, 2)` and `(1, 3)` entries
(`a₂₃` and `a₂₄` in 1-indexed paper notation) of `B₁ = B₁⁰ + α L + β L³`. -/
noncomputable def secondFlowGaugeDet (c₀ lam : ℝ) (s : TopState) : ℝ :=
  let L := kowalevskiLaxL c₀ lam s
  L 1 2 * (L ^ 3) 1 3 - L 1 3 * (L ^ 3) 1 2

/-- Non-emptiness witness showing `secondFlowGaugeDet c₀ lam s ≠ 0` on the physical sphere
`γ₁² + γ₂² + γ₃² = 1` (specifically `secondFlowGaugeDet 2 1 ⟨1, 1, 1, 1, 0, 0⟩ = 8`). -/
theorem secondFlowGaugeDet_ne_zero_witness :
    secondFlowGaugeDet 2 1 ⟨1, 1, 1, 1, 0, 0⟩ = 8 ∧
      secondFlowGaugeDet 2 1 ⟨1, 1, 1, 1, 0, 0⟩ ≠ 0 := by
  have hdet : secondFlowGaugeDet 2 1 ⟨1, 1, 1, 1, 0, 0⟩ = 8 := by
    simp only [secondFlowGaugeDet, pow_succ, pow_zero, one_mul, Matrix.mul_apply,
      Fin.sum_univ_four, kowalevskiLaxL_apply]
    norm_num
  exact ⟨hdet, by rw [hdet]; norm_num⟩

/-- Normalized second-flow Lax matrix `B₁` (Eqs. 3.11 and 3.14–3.24) obtained from
`kowalevskiLaxB₁Canon` by adding `α L + β L³` with Cramer gauge coefficients `(α, β)` so that
`B₁ 1 2 = -1` (`a₂₃ = -1`) and `B₁ 1 3 = -2` (`a₂₄ = -2`). -/
noncomputable def kowalevskiLaxB₁Normalized (c₀ lam : ℝ) (s : TopState) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let B₀ := kowalevskiLaxB₁Canon c₀ lam s
  let L := kowalevskiLaxL c₀ lam s
  let D := secondFlowGaugeDet c₀ lam s
  let α := ((-1 - B₀ 1 2) * (L ^ 3) 1 3 - (-2 - B₀ 1 3) * (L ^ 3) 1 2) / D
  let β := (L 1 2 * (-2 - B₀ 1 3) - L 1 3 * (-1 - B₀ 1 2)) / D
  B₀ + α • L + β • L ^ 3

/-- `kowalevskiLaxB₁Normalized c₀ lam s` lies in $\mathfrak{sp}(4, \mathbb{R})$. -/
theorem kowalevskiLaxB₁Normalized_mem_sp4 (c₀ lam : ℝ) (s : TopState) :
    kowalevskiLaxB₁Normalized c₀ lam s ∈ sp4LieAlgebra :=
  add_mem
    (add_mem (kowalevskiLaxB₁Canon_mem_sp4 c₀ lam s)
      (Submodule.smul_mem _ _ (kowalevskiLaxL_mem_sp4 c₀ lam s)))
    (Submodule.smul_mem _ _ (pow_three_mem_sp4LieAlgebra (kowalevskiLaxL_mem_sp4 c₀ lam s)))

/-- Normalization condition Eq. (3.19): `a₂₃ = B₁ 1 2 = -1` whenever
`secondFlowGaugeDet c₀ lam s ≠ 0`. -/
theorem kowalevskiLaxB₁Normalized_entry_1_2 {c₀ lam : ℝ} {s : TopState}
    (hD : secondFlowGaugeDet c₀ lam s ≠ 0) :
    kowalevskiLaxB₁Normalized c₀ lam s 1 2 = -1 := by
  dsimp only [kowalevskiLaxB₁Normalized, secondFlowGaugeDet] at hD ⊢
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  set b0 := kowalevskiLaxB₁Canon c₀ lam s 1 2
  set b1 := kowalevskiLaxB₁Canon c₀ lam s 1 3
  set l2 := kowalevskiLaxL c₀ lam s 1 2
  set l3 := kowalevskiLaxL c₀ lam s 1 3
  set m2 := (kowalevskiLaxL c₀ lam s ^ 3) 1 2
  set m3 := (kowalevskiLaxL c₀ lam s ^ 3) 1 3
  have hD' : m3 * l2 - m2 * l3 ≠ 0 := fun h ↦ hD (by linear_combination h)
  field_simp [hD']
  ring

/-- Normalization condition Eq. (3.20): `a₂₄ = B₁ 1 3 = -2` whenever
`secondFlowGaugeDet c₀ lam s ≠ 0`. -/
theorem kowalevskiLaxB₁Normalized_entry_1_3 {c₀ lam : ℝ} {s : TopState}
    (hD : secondFlowGaugeDet c₀ lam s ≠ 0) :
    kowalevskiLaxB₁Normalized c₀ lam s 1 3 = -2 := by
  dsimp only [kowalevskiLaxB₁Normalized, secondFlowGaugeDet] at hD ⊢
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  set b0 := kowalevskiLaxB₁Canon c₀ lam s 1 2
  set b1 := kowalevskiLaxB₁Canon c₀ lam s 1 3
  set l2 := kowalevskiLaxL c₀ lam s 1 2
  set l3 := kowalevskiLaxL c₀ lam s 1 3
  set m2 := (kowalevskiLaxL c₀ lam s ^ 3) 1 2
  set m3 := (kowalevskiLaxL c₀ lam s ^ 3) 1 3
  have hD' : m3 * l2 - m2 * l3 ≠ 0 := fun h ↦ hD (by linear_combination h)
  field_simp [hD']
  ring

/-- `kowalevskiLaxB₁Normalized c₀ lam s` satisfies the second-flow commutator identity
`∂_r L = [B₁, L]` (Eq. 3.13) for all `c₀ ≠ 0`, `lam ≠ 0`, and `s : TopState`. -/
theorem kowalevskiLaxB₁Normalized_lax {c₀ lam : ℝ} (hc₀ : c₀ ≠ 0) (hlam : lam ≠ 0) (s : TopState) :
    kowalevskiLaxLDeriv c₀ lam (secondFlowRhs c₀ s) =
      ⁅kowalevskiLaxB₁Normalized c₀ lam s, kowalevskiLaxL c₀ lam s⁆ := by
  dsimp only [kowalevskiLaxB₁Normalized]
  rw [bracket_add_self_pow_three, kowalevskiLaxB₁Canon_lax hc₀ hlam s]

/-- `kowalevskiLaxB₁Normalized c₀ lam s` satisfies all 10 linear equations `appendixAConditions`
whenever `c₀ ≠ 0` and `lam ≠ 0`. -/
theorem kowalevskiLaxB₁Normalized_appendixAConditions {c₀ lam : ℝ} (hc₀ : c₀ ≠ 0) (hlam : lam ≠ 0)
    (s : TopState) :
    let B₁ := kowalevskiLaxB₁Normalized c₀ lam s
    appendixAConditions c₀ lam s (B₁ 0 0) (B₁ 0 1) (B₁ 0 2) (B₁ 0 3) (B₁ 1 0)
      (B₁ 1 2) (B₁ 1 3) (B₁ 2 2) (B₁ 2 3) (B₁ 3 2) := by
  intro B₁
  rw [← secondFlow_lax_commutator_iff hc₀ hlam s]
  have hB₁ : kowalevskiLaxB₁ (B₁ 0 0) (B₁ 0 1) (B₁ 0 2) (B₁ 0 3) (B₁ 1 0)
      (B₁ 1 2) (B₁ 1 3) (B₁ 2 2) (B₁ 2 3) (B₁ 3 2) = B₁ :=
    (eq_sp4ParamMatrix_of_mem (kowalevskiLaxB₁Normalized_mem_sp4 c₀ lam s)).symm
  rw [hB₁]
  exact kowalevskiLaxB₁Normalized_lax hc₀ hlam s

/-- Second-flow Lax equation (Eq. 3.13): along any second-flow solution `s` at time `r` with
`c₀ ≠ 0` and `lam ≠ 0`, `(L, -B₁)` satisfies `Matrix.IsLaxPairAt`. -/
theorem secondFlow_lax_equation {c₀ lam : ℝ} (hc₀ : c₀ ≠ 0) (hlam : lam ≠ 0)
    {s : ℝ → TopState} {r : ℝ} (hs : IsSecondFlowAt c₀ s r) :
    Matrix.IsLaxPairAt (fun ρ ↦ kowalevskiLaxL c₀ lam (s ρ))
      (fun ρ ↦ -kowalevskiLaxB₁Normalized c₀ lam (s ρ)) r := by
  rw [Matrix.isLaxPairAt_iff]
  rw [isSecondFlowAt_iff] at hs
  rcases hs with ⟨hω₁, hω₂, hω₃, hγ₁, hγ₂, hγ₃⟩
  have hL := hasEntryDerivAt_kowalevskiLaxL c₀ lam
    (hω₁.congr_deriv (secondFlowRhs_ω₁ c₀ (s r)).symm)
    (hω₂.congr_deriv (secondFlowRhs_ω₂ c₀ (s r)).symm)
    (hω₃.congr_deriv (secondFlowRhs_ω₃ c₀ (s r)).symm)
    (hγ₁.congr_deriv (secondFlowRhs_γ₁ c₀ (s r)).symm)
    (hγ₂.congr_deriv (secondFlowRhs_γ₂ c₀ (s r)).symm)
    (hγ₃.congr_deriv (secondFlowRhs_γ₃ c₀ (s r)).symm)
  rw [kowalevskiLaxB₁Normalized_lax hc₀ hlam (s r)] at hL
  refine hL.congr_deriv ?_
  ext i j
  simp [Matrix.adCommutator_apply, LieRing.of_associative_ring_bracket, sub_eq_add_neg, add_comm]

/-- Trace first integrals of the second flow (Eq. 3.13): for every $k \in \mathbb{N}$,
`ρ ↦ tr(L(ρ)^k)` has zero derivative along any second-flow solution. -/
theorem secondFlow_lax_trace_first_integral {c₀ lam : ℝ} (hc₀ : c₀ ≠ 0) (hlam : lam ≠ 0)
    {s : ℝ → TopState} {r : ℝ} (hs : IsSecondFlowAt c₀ s r) (k : ℕ) :
    HasDerivAt (fun ρ ↦ (kowalevskiLaxL c₀ lam (s ρ) ^ k).trace) 0 r :=
  (secondFlow_lax_equation hc₀ hlam hs).hasDerivAt_trace_pow k

/-- Explicit witness confirming lines 1279–1281 of the paper: in the normalized second-flow
matrix `B₁ = kowalevskiLaxB₁Normalized`, `a₁₂ ≠ a₂₁` (`1 ≠ 3`) and `a₃₃ ≠ -a₁₁`
(`-9 / 2 ≠ -4`) at `(c₀, lam) = (2, 1)` and `s = (1, 1, 1, 1, 0, 0)`. -/
theorem normalized_B1_asymmetry_witness :
    let B₁ := kowalevskiLaxB₁Normalized 2 1 ⟨1, 1, 1, 1, 0, 0⟩
    B₁ 1 2 = -1 ∧ B₁ 1 3 = -2 ∧ B₁ 0 1 ≠ B₁ 1 0 ∧ B₁ 2 2 ≠ -B₁ 0 0 := by
  have hD : secondFlowGaugeDet 2 1 ⟨1, 1, 1, 1, 0, 0⟩ = 8 :=
    secondFlowGaugeDet_ne_zero_witness.1
  have h12 : kowalevskiLaxB₁Normalized 2 1 ⟨1, 1, 1, 1, 0, 0⟩ 1 2 = -1 :=
    kowalevskiLaxB₁Normalized_entry_1_2 secondFlowGaugeDet_ne_zero_witness.2
  have h13 : kowalevskiLaxB₁Normalized 2 1 ⟨1, 1, 1, 1, 0, 0⟩ 1 3 = -2 :=
    kowalevskiLaxB₁Normalized_entry_1_3 secondFlowGaugeDet_ne_zero_witness.2
  have ha12 : kowalevskiLaxB₁Normalized 2 1 ⟨1, 1, 1, 1, 0, 0⟩ 0 1 = 1 := by
    dsimp only [kowalevskiLaxB₁Normalized]
    rw [hD]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ, pow_zero, one_mul,
      Matrix.mul_apply, Fin.sum_univ_four, kowalevskiLaxB₁Canon_apply, kowalevskiLaxB₁_apply,
      sp4ParamMatrix_apply, kowalevskiLaxL_apply, gammaHat₁_apply, gammaHat₂_apply]
    norm_num
  have ha21 : kowalevskiLaxB₁Normalized 2 1 ⟨1, 1, 1, 1, 0, 0⟩ 1 0 = 3 := by
    dsimp only [kowalevskiLaxB₁Normalized]
    rw [hD]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ, pow_zero, one_mul,
      Matrix.mul_apply, Fin.sum_univ_four, kowalevskiLaxB₁Canon_apply, kowalevskiLaxB₁_apply,
      sp4ParamMatrix_apply, kowalevskiLaxL_apply, gammaHat₁_apply, gammaHat₂_apply]
    norm_num
  have ha11 : kowalevskiLaxB₁Normalized 2 1 ⟨1, 1, 1, 1, 0, 0⟩ 0 0 = 4 := by
    dsimp only [kowalevskiLaxB₁Normalized]
    rw [hD]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ, pow_zero, one_mul,
      Matrix.mul_apply, Fin.sum_univ_four, kowalevskiLaxB₁Canon_apply, kowalevskiLaxB₁_apply,
      sp4ParamMatrix_apply, kowalevskiLaxL_apply, gammaHat₁_apply, gammaHat₂_apply]
    norm_num
  have ha33 : kowalevskiLaxB₁Normalized 2 1 ⟨1, 1, 1, 1, 0, 0⟩ 2 2 = -9 / 2 := by
    dsimp only [kowalevskiLaxB₁Normalized]
    rw [hD]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ, pow_zero, one_mul,
      Matrix.mul_apply, Fin.sum_univ_four, kowalevskiLaxB₁Canon_apply, kowalevskiLaxB₁_apply,
      sp4ParamMatrix_apply, kowalevskiLaxL_apply, gammaHat₁_apply, gammaHat₂_apply]
    norm_num
  dsimp only
  rw [ha12, ha21, ha11, ha33]
  refine ⟨h12, h13, by norm_num, by norm_num⟩

/-! ### 4. Full 10-Dimensional $\mathfrak{sp}(4, \mathbb{R}) \simeq \mathfrak{so}(3, 2)$
Generation (Eq. 3.26) -/

/-- The nine $\mathfrak{sp}(4, \mathbb{R})$ generators of Eq. (3.26) required for the
normalized second-flow operator $B_1$ (with `a₂₄ = 2 a₂₃`):
`I₁, I₂, I₃, I₄, I₆, I₈, I₉, I₁₀, I₇ + 2 I₅`. -/
def secondFlowGen : Fin 9 → sp4LieAlgebra
  | 0 => sp4BasisElement 0
  | 1 => sp4BasisElement 1
  | 2 => sp4BasisElement 2
  | 3 => sp4BasisElement 3
  | 4 => sp4BasisElement 5
  | 5 => sp4BasisElement 7
  | 6 => sp4BasisElement 8
  | 7 => sp4BasisElement 9
  | 8 => sp4BasisElement 6 + (2 : ℝ) • sp4BasisElement 4

/-- When `a₂₄ = 2 * a₂₃`, `kowalevskiLaxB₁` lies in the 9-dimensional span of
`secondFlowGen`. -/
theorem kowalevskiLaxB₁_mem_span_secondFlow_of_a24_eq (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₃₃ a₃₄ a₄₃ : ℝ) :
    (⟨kowalevskiLaxB₁ a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ (2 * a₂₃) a₃₃ a₃₄ a₄₃,
      kowalevskiLaxB₁_mem_sp4 _ _ _ _ _ _ _ _ _ _⟩ : sp4LieAlgebra) ∈
      Submodule.span ℝ (Set.range secondFlowGen) := by
  have hmem (k : Fin 9) : secondFlowGen k ∈ Submodule.span ℝ (Set.range secondFlowGen) :=
    Submodule.subset_span ⟨k, rfl⟩
  have heq : (⟨kowalevskiLaxB₁ a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ (2 * a₂₃) a₃₃ a₃₄ a₄₃,
      kowalevskiLaxB₁_mem_sp4 _ _ _ _ _ _ _ _ _ _⟩ : sp4LieAlgebra) =
      a₁₁ • secondFlowGen 2 + a₁₂ • secondFlowGen 0 + a₁₃ • secondFlowGen 3 +
      a₁₄ • secondFlowGen 4 + a₂₁ • secondFlowGen 1 + a₂₃ • secondFlowGen 8 +
      a₃₃ • secondFlowGen 7 + a₃₄ • secondFlowGen 5 + a₄₃ • secondFlowGen 6 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [secondFlowGen] <;> ring
  rw [heq]
  exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
    (Submodule.smul_mem _ _ (hmem 2)) (Submodule.smul_mem _ _ (hmem 0)))
    (Submodule.smul_mem _ _ (hmem 3))) (Submodule.smul_mem _ _ (hmem 4)))
    (Submodule.smul_mem _ _ (hmem 1))) (Submodule.smul_mem _ _ (hmem 8)))
    (Submodule.smul_mem _ _ (hmem 7))) (Submodule.smul_mem _ _ (hmem 5)))
    (Submodule.smul_mem _ _ (hmem 6))

/-- The nine second-flow generators of Eq. (3.26) are linearly independent over `ℝ`. -/
theorem linearIndependent_secondFlowGen : LinearIndependent ℝ secondFlowGen := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum :
      c 0 • sp4BasisElement 0 + c 1 • sp4BasisElement 1 + c 2 • sp4BasisElement 2 +
      c 3 • sp4BasisElement 3 + (2 * c 8) • sp4BasisElement 4 + c 4 • sp4BasisElement 5 +
      c 8 • sp4BasisElement 6 + c 5 • sp4BasisElement 7 + c 6 • sp4BasisElement 8 +
      c 7 • sp4BasisElement 9 = 0 := by
    calc c 0 • sp4BasisElement 0 + c 1 • sp4BasisElement 1 + c 2 • sp4BasisElement 2 +
        c 3 • sp4BasisElement 3 + (2 * c 8) • sp4BasisElement 4 + c 4 • sp4BasisElement 5 +
        c 8 • sp4BasisElement 6 + c 5 • sp4BasisElement 7 + c 6 • sp4BasisElement 8 +
        c 7 • sp4BasisElement 9
        = ∑ k : Fin 9, c k • secondFlowGen k := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
          change c 0 • sp4BasisElement 0 + c 1 • sp4BasisElement 1 + c 2 • sp4BasisElement 2 +
            c 3 • sp4BasisElement 3 + (2 * c 8) • sp4BasisElement 4 + c 4 • sp4BasisElement 5 +
            c 8 • sp4BasisElement 6 + c 5 • sp4BasisElement 7 + c 6 • sp4BasisElement 8 +
            c 7 • sp4BasisElement 9 =
            c 0 • secondFlowGen 0 + (c 1 • secondFlowGen 1 + c 2 • secondFlowGen 2 +
              c 3 • secondFlowGen 3 + c 4 • secondFlowGen 4 + c 5 • secondFlowGen 5 +
              c 6 • secondFlowGen 6 + c 7 • secondFlowGen 7 + c 8 • secondFlowGen 8)
          simp only [secondFlowGen, smul_add, smul_smul, mul_comm (c 8) 2]
          abel
      _ = 0 := hc
  let d : Fin 10 → ℝ
    | 0 => c 0 | 1 => c 1 | 2 => c 2 | 3 => c 3 | 4 => 2 * c 8
    | 5 => c 4 | 6 => c 8 | 7 => c 5 | 8 => c 6 | 9 => c 7
  have hd : ∑ k : Fin 10, d k • sp4BasisElement k = 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_eight]
    change c 0 • sp4BasisElement 0 + (c 1 • sp4BasisElement 1 + (c 2 • sp4BasisElement 2 +
      c 3 • sp4BasisElement 3 + (2 * c 8) • sp4BasisElement 4 + c 4 • sp4BasisElement 5 +
      c 8 • sp4BasisElement 6 + c 5 • sp4BasisElement 7 + c 6 • sp4BasisElement 8 +
      c 7 • sp4BasisElement 9)) = 0
    calc c 0 • sp4BasisElement 0 + (c 1 • sp4BasisElement 1 + (c 2 • sp4BasisElement 2 +
        c 3 • sp4BasisElement 3 + (2 * c 8) • sp4BasisElement 4 + c 4 • sp4BasisElement 5 +
        c 8 • sp4BasisElement 6 + c 5 • sp4BasisElement 7 + c 6 • sp4BasisElement 8 +
        c 7 • sp4BasisElement 9))
        = c 0 • sp4BasisElement 0 + c 1 • sp4BasisElement 1 + c 2 • sp4BasisElement 2 +
          c 3 • sp4BasisElement 3 + (2 * c 8) • sp4BasisElement 4 + c 4 • sp4BasisElement 5 +
          c 8 • sp4BasisElement 6 + c 5 • sp4BasisElement 7 + c 6 • sp4BasisElement 8 +
          c 7 • sp4BasisElement 9 := by abel
      _ = 0 := hsum
  have hd0 := Fintype.linearIndependent_iff.mp linearIndependent_sp4BasisElement d hd
  intro k
  fin_cases k
  · exact hd0 0
  · exact hd0 1
  · exact hd0 2
  · exact hd0 3
  · exact hd0 5
  · exact hd0 7
  · exact hd0 8
  · exact hd0 9
  · exact hd0 6

/-- The nine second-flow generators of Eq. (3.26) span a 9-dimensional subspace of
$\mathfrak{sp}(4, \mathbb{R})$. -/
theorem finrank_span_secondFlowGen :
    Module.finrank ℝ (Submodule.span ℝ (Set.range secondFlowGen)) = 9 := by
  rw [finrank_span_eq_card linearIndependent_secondFlowGen, Fintype.card_fin]

/-- Together with the first-flow generator `I₅ = sp4BasisElement 4`, the nine second-flow
generators of Eq. (3.26) span the entire 10-dimensional Lie algebra
$\mathfrak{sp}(4, \mathbb{R})$. -/
theorem span_secondFlowGen_sup_I₅_eq_top :
    Submodule.span ℝ (Set.range secondFlowGen) ⊔ Submodule.span ℝ {sp4BasisElement 4} = ⊤ := by
  rw [eq_top_iff, ← span_sp4BasisElement_eq_top]
  have h9 (k : Fin 9) : secondFlowGen k ∈
      Submodule.span ℝ (Set.range secondFlowGen) ⊔ Submodule.span ℝ {sp4BasisElement 4} :=
    Submodule.mem_sup_left (Submodule.subset_span ⟨k, rfl⟩)
  have hI5 : sp4BasisElement 4 ∈
      Submodule.span ℝ (Set.range secondFlowGen) ⊔ Submodule.span ℝ {sp4BasisElement 4} :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  fin_cases k
  · exact h9 0
  · exact h9 1
  · exact h9 2
  · exact h9 3
  · exact hI5
  · exact h9 4
  · have hI7 : sp4BasisElement 6 = secondFlowGen 8 - (2 : ℝ) • sp4BasisElement 4 := by
      simp only [secondFlowGen, add_sub_cancel_right]
    change sp4BasisElement 6 ∈ _
    rw [hI7]
    exact sub_mem (h9 8) (Submodule.smul_mem _ _ hI5)
  · exact h9 5
  · exact h9 6
  · exact h9 7

/-- Combining the first-flow generators (`L, B₂`) and second-flow generators (`B₁`) spans the
entire 10-dimensional Lie algebra $\mathfrak{sp}(4, \mathbb{R})$ (Eq. 3.26). -/
theorem span_firstFlow_sup_secondFlow_eq_top :
    Submodule.span ℝ (Set.range firstFlowGenA) ⊔
      Submodule.span ℝ (Set.range secondFlowGen) = ⊤ := by
  rw [eq_top_iff, ← span_secondFlowGen_sup_I₅_eq_top]
  refine sup_le le_sup_right ?_
  rw [Submodule.span_singleton_le_iff_mem]
  have hA3 : firstFlowGenA 3 ∈ Submodule.span ℝ (Set.range firstFlowGenA) :=
    Submodule.subset_span ⟨3, rfl⟩
  have hA4 : firstFlowGenA 4 ∈ Submodule.span ℝ (Set.range firstFlowGenA) :=
    Submodule.subset_span ⟨4, rfl⟩
  have hI5 : sp4BasisElement 4 = (1 / 2 : ℝ) • (firstFlowGenA 4 - firstFlowGenA 3) := by
    ext i j; simp [firstFlowGenA]; ring
  rw [hI5]
  exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (sub_mem hA4 hA3))

/-- Transfer of the 9 second-flow generators via `sp4LieEquivSo32` gives 9 linearly independent
elements in $\mathfrak{so}(3, 2)$. -/
theorem linearIndependent_so32_secondFlowGen :
    LinearIndependent ℝ (fun k : Fin 9 ↦ sp4LieEquivSo32 (secondFlowGen k)) :=
  linearIndependent_secondFlowGen.map' sp4LieEquivSo32.toLinearEquiv.toLinearMap
    (LinearEquiv.ker sp4LieEquivSo32.toLinearEquiv)

/-- The image of the 9 second-flow generators under `sp4LieEquivSo32` spans a 9-dimensional
subspace of $\mathfrak{so}(3, 2)$. -/
theorem finrank_span_so32_secondFlowGen :
    Module.finrank ℝ
      (Submodule.span ℝ (Set.range fun k : Fin 9 ↦ sp4LieEquivSo32 (secondFlowGen k))) = 9 := by
  rw [finrank_span_eq_card linearIndependent_so32_secondFlowGen, Fintype.card_fin]

/-- Full 10-dimensional generation of $\mathfrak{so}(3, 2)$ by the images of the first- and
second-flow generators under `sp4LieEquivSo32` (Eq. 3.26). -/
theorem span_so32_firstFlow_sup_secondFlow_eq_top :
    Submodule.span ℝ (Set.range fun k : Fin 8 ↦ sp4LieEquivSo32 (firstFlowGenA k)) ⊔
      Submodule.span ℝ (Set.range fun k : Fin 9 ↦ sp4LieEquivSo32 (secondFlowGen k)) = ⊤ := by
  let f := sp4LieEquivSo32.toLinearEquiv.toLinearMap
  have h1 : Submodule.span ℝ (Set.range (f ∘ firstFlowGenA)) =
      Submodule.map f (Submodule.span ℝ (Set.range firstFlowGenA)) := by
    rw [Set.range_comp, Submodule.map_span]
  have h2 : Submodule.span ℝ (Set.range (f ∘ secondFlowGen)) =
      Submodule.map f (Submodule.span ℝ (Set.range secondFlowGen)) := by
    rw [Set.range_comp, Submodule.map_span]
  change Submodule.span ℝ (Set.range (f ∘ firstFlowGenA)) ⊔
    Submodule.span ℝ (Set.range (f ∘ secondFlowGen)) = ⊤
  rw [h1, h2, ← Submodule.map_sup, span_firstFlow_sup_secondFlow_eq_top, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr sp4LieEquivSo32.toLinearEquiv.surjective

/-- Dimension check: `Module.finrank ℝ so32LieAlgebra = 10`. -/
theorem finrank_so32LieAlgebra : Module.finrank ℝ so32LieAlgebra = 10 := by
  rw [← sp4LieEquivSo32.toLinearEquiv.finrank_eq, finrank_sp4LieAlgebra]

end Papers.arxiv_2111_10730
