module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Harrington, Mark A. Lewis, P. van
   den Driessche, "A framework for studying transients in marine metapopulations",
   arXiv:2103.09747 (v1), https://arxiv.org/abs/2103.09747, DOI:
   https://doi.org/10.1137/21M140451X. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Tridiagonal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2103_09747.ReactivityStability

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Spectral Theory of Multi-Patch Advective Metapopulations

This module formalizes the tridiagonal Toeplitz metapopulation model, patch growth rates,
$\ell_1$ reactivity, exact eigenvalues and eigenvectors, spectral diagonalization, trajectory
formula, Hurwitz stability threshold, and Figure 5 parameter regime from Section 4
(Eq. (11)) of Peter D. Harrington, Mark A. Lewis, and P. van den Driessche, *A Framework for
Studying Transients in Marine Metapopulations* (`arXiv:2103.09747v1`), verified under standard Lean
axioms:

1. **Multi-patch advection-diffusion generator (Eq. (11), lines 480–501)**:
   `advectiveMatrix n b d b₂ ε` defined via `Matrix.tridiagToeplitz n b₂ (b - d) ε`, entrywise
   evaluations, Metzler certification for `0 ≤ b₂` and `0 ≤ ε`, boundary and interior patch initial
   growth rates $\lambda_1 = b - d + b_2$, $\lambda_j = b - d + b_2 + \epsilon$ ($2 \le j \le n-1$),
   and $\lambda_n = b - d + \epsilon$, and closed-form $\ell_1$ reactivity
   $\bar{\sigma}_1 = b - d + b_2 + \epsilon$ for $n \ge 3$.
2. **Exact spectrum, eigenvectors, diagonalization, and trajectories (lines 501–514)**:
   0-indexed eigenvalues `advectiveEigenvalue`, eigenvectors `advectiveEigenvector`, and modal
   matrix `advectiveEigenMatrix` ($W$), diagonal-similarity/DST-I factorization, invertibility of
   $W$, eigenvector equation $A v_h = \lambda_h v_h$, spectral diagonalizations
   $W \Lambda W^{-1} = A$ and $W^{-1} A W = \Lambda$, matrix exponential $e^{t A} = W e^{t\Lambda}
   W^{-1}$, and exact solution formula $x(t) = W e^{t\Lambda} W^{-1} e_1$ for $b_2, \epsilon > 0$.
3. **Hurwitz stability criterion and Figure 5 regime (lines 515–518, 543)**:
   exact characteristic polynomial and spectral abscissa of `advectiveMatrix`, necessary and
   sufficient Hurwitz condition $b - d + 2\sqrt{b_2\epsilon}\cos(\pi/(n+1)) < 0$, patch-independent
   sufficient condition $b - d + 2\sqrt{b_2\epsilon} < 0$, and verification that the Figure 5
   parameters ($b = 0.09655$, $d = 0.1$, $b_2 = 2$, $\epsilon = 10^{-6}$) are simultaneously
   Hurwitz-stable and $\ell_1$-reactive for all $n \ge 3$ (including $n = 5$ and $n = 15$).

-/

@[expose] public section

namespace Papers.arxiv_2103_09747

open Matrix NormedSpace Polynomial Set
open scoped Matrix

/-! ### 1. Multi-patch advective generator, patch growth rates, and $\ell_1$ reactivity -/

section GeneratorAndReactivity

/-- Multi-patch advection-diffusion metapopulation matrix (Eq. (11)) with
within-patch net growth `b - d`, downstream advection rate `b₂` on the subdiagonal, and upstream
dispersal rate `ε` on the superdiagonal. -/
def advectiveMatrix (n : ℕ) (b d b₂ ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.tridiagToeplitz n b₂ (b - d) ε

/-- Definitional expansion of `advectiveMatrix` as `Matrix.tridiagToeplitz`. -/
theorem advectiveMatrix_def (n : ℕ) (b d b₂ ε : ℝ) :
    advectiveMatrix n b d b₂ ε = Matrix.tridiagToeplitz n b₂ (b - d) ε :=
  rfl

/-- Main-diagonal entries (`i = j`) of `advectiveMatrix` equal `b - d`. -/
@[simp, grind =]
theorem advectiveMatrix_apply_self (n : ℕ) (b d b₂ ε : ℝ) (i : Fin n) :
    advectiveMatrix n b d b₂ ε i i = b - d :=
  Matrix.tridiagToeplitz_apply_self n b₂ (b - d) ε i

/-- Diagonal entry evaluation of `advectiveMatrix` when `i = j`. -/
theorem advectiveMatrix_apply_of_eq {n : ℕ} (b d b₂ ε : ℝ) {i j : Fin n} (hij : i = j) :
    advectiveMatrix n b d b₂ ε i j = b - d :=
  hij ▸ advectiveMatrix_apply_self n b d b₂ ε i

/-- Subdiagonal entries (`j.1 + 1 = i.1`, downstream advection) of `advectiveMatrix` equal `b₂`. -/
theorem advectiveMatrix_apply_subdiag {n : ℕ} (b d b₂ ε : ℝ) {i j : Fin n}
    (hij : j.1 + 1 = i.1) :
    advectiveMatrix n b d b₂ ε i j = b₂ :=
  Matrix.tridiagToeplitz_apply_lower b₂ (b - d) ε hij

/-- Superdiagonal entries (`i.1 + 1 = j.1`, upstream dispersal) of `advectiveMatrix` equal `ε`. -/
theorem advectiveMatrix_apply_superdiag {n : ℕ} (b d b₂ ε : ℝ) {i j : Fin n}
    (hij : i.1 + 1 = j.1) :
    advectiveMatrix n b d b₂ ε i j = ε :=
  Matrix.tridiagToeplitz_apply_upper b₂ (b - d) ε hij

/-- Entries of `advectiveMatrix` outside the main, sub-, and superdiagonals vanish. -/
theorem advectiveMatrix_apply_of_dist_gt {n : ℕ} (b d b₂ ε : ℝ) {i j : Fin n}
    (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    advectiveMatrix n b d b₂ ε i j = 0 :=
  Matrix.tridiagToeplitz_apply_of_dist_gt b₂ (b - d) ε hij

/-- Complete piecewise entry formula for `advectiveMatrix`. -/
theorem advectiveMatrix_apply (n : ℕ) (b d b₂ ε : ℝ) (i j : Fin n) :
    advectiveMatrix n b d b₂ ε i j =
      if i = j then b - d
      else if j.1 + 1 = i.1 then b₂
      else if i.1 + 1 = j.1 then ε
      else 0 := by
  by_cases h0 : i = j
  · subst h0; simp
  · by_cases hlo : j.1 + 1 = i.1
    · simp [h0, hlo, advectiveMatrix_apply_subdiag b d b₂ ε hlo]
    · by_cases hup : i.1 + 1 = j.1
      · simp [h0, hlo, hup, advectiveMatrix_apply_superdiag b d b₂ ε hup]
      · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne h0
        simp only [h0, hlo, hup, ↓reduceIte]
        exact advectiveMatrix_apply_of_dist_gt b d b₂ ε (by omega)

/-- Transposing `advectiveMatrix` swaps downstream advection `b₂` and upstream dispersal `ε`. -/
@[simp]
theorem advectiveMatrix_transpose (n : ℕ) (b d b₂ ε : ℝ) :
    (advectiveMatrix n b d b₂ ε)ᵀ = advectiveMatrix n b d ε b₂ :=
  Matrix.tridiagToeplitz_transpose n b₂ (b - d) ε

/-- When `0 ≤ b₂` and `0 ≤ ε`, `advectiveMatrix n b d b₂ ε` is a Metzler matrix. -/
theorem isMetzler_advectiveMatrix (n : ℕ) (b d : ℝ) {b₂ ε : ℝ} (hb₂ : 0 ≤ b₂) (hε : 0 ≤ ε) :
    (advectiveMatrix n b d b₂ ε).IsMetzler := by
  intro i j hij
  rw [advectiveMatrix_apply]
  simp only [hij, ↓reduceIte]
  split_ifs <;> [exact hb₂; exact hε; exact le_rfl]

/-- Closed-form initial growth rate $\lambda_j$ of an arbitrary patch `j : Fin n` under
`advectiveMatrix`. -/
theorem patchInitialGrowthRate_advectiveMatrix (n : ℕ) (b d b₂ ε : ℝ) (j : Fin n) :
    patchInitialGrowthRate (advectiveMatrix n b d b₂ ε) j =
      (b - d) + (if j.1 + 1 < n then b₂ else 0) + (if 0 < j.1 then ε else 0) := by
  rw [patchInitialGrowthRate_eq_colSum]
  have hsplit : ∀ i : Fin n, advectiveMatrix n b d b₂ ε i j =
      (if i = j then b - d else 0) + (if j.1 + 1 = i.1 then b₂ else 0) +
        (if i.1 + 1 = j.1 then ε else 0) := fun i ↦ by
    rw [advectiveMatrix_apply]
    by_cases h0 : i = j
    · subst h0; simp
    · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne h0
      by_cases hlo : j.1 + 1 = i.1
      · simp [h0, hlo, show i.1 + 1 ≠ j.1 by omega]
      · by_cases hup : i.1 + 1 = j.1 <;> simp [h0, hlo, hup]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsub : (∑ i : Fin n, if j.1 + 1 = i.1 then b₂ else 0) =
      if j.1 + 1 < n then b₂ else 0 := by
    by_cases hlt : j.1 + 1 < n
    · let i₁ : Fin n := ⟨j.1 + 1, hlt⟩
      have hpt : ∀ i : Fin n, (if j.1 + 1 = i.1 then b₂ else 0) =
          if i = i₁ then b₂ else 0 := fun i ↦ by
        by_cases hi : i = i₁
        · subst hi; simp [i₁]
        · simp [hi, show j.1 + 1 ≠ i.1 from fun h ↦ hi (Fin.ext h.symm)]
      simp_rw [hpt]; simp [hlt]
    · simp only [hlt, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [show j.1 + 1 ≠ i.1 by omega]
  have hsup : (∑ i : Fin n, if i.1 + 1 = j.1 then ε else 0) =
      if 0 < j.1 then ε else 0 := by
    by_cases hpos : 0 < j.1
    · let i₀ : Fin n := ⟨j.1 - 1, by omega⟩
      have hpt : ∀ i : Fin n, (if i.1 + 1 = j.1 then ε else 0) =
          if i = i₀ then ε else 0 := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simp [i₀, Nat.sub_add_cancel hpos]
        · simp [hi, show i.1 + 1 ≠ j.1 from fun h ↦ hi (Fin.ext (by dsimp [i₀]; omega))]
      simp_rw [hpt]; simp [hpos]
    · simp only [hpos, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.1 + 1 ≠ j.1 by omega]
  simp [hsub, hsup]

/-- For `2 ≤ n`, the most upstream patch (`0`, corresponding to patch `1` in 1-indexed notation,
line 495) has initial growth rate $\lambda_1 = b - d + b_2$. -/
theorem patchInitialGrowthRate_advectiveMatrix_first {n : ℕ} (hn : 2 ≤ n) (b d b₂ ε : ℝ) :
    patchInitialGrowthRate (advectiveMatrix n b d b₂ ε) ⟨0, by omega⟩ = b - d + b₂ := by
  rw [patchInitialGrowthRate_advectiveMatrix]
  simp [show 0 + 1 < n by omega]

/-- For `2 ≤ n`, the most downstream patch (`n - 1`, corresponding to patch `n` in 1-indexed
notation, line 496) has initial growth rate $\lambda_n = b - d + \epsilon$. -/
theorem patchInitialGrowthRate_advectiveMatrix_last {n : ℕ} (hn : 2 ≤ n) (b d b₂ ε : ℝ) :
    patchInitialGrowthRate (advectiveMatrix n b d b₂ ε) ⟨n - 1, by omega⟩ = b - d + ε := by
  rw [patchInitialGrowthRate_advectiveMatrix]
  simp [show ¬(n - 1 + 1 < n) by omega, show 0 < n - 1 by omega]

/-- Every interior patch (`0 < j.1` and `j.1 + 1 < n`, corresponding to $2 \le j \le n - 1$,
line 495) has initial growth rate $\lambda_j = b - d + b_2 + \epsilon$. -/
theorem patchInitialGrowthRate_advectiveMatrix_interior {n : ℕ} (b d b₂ ε : ℝ) {j : Fin n}
    (hj₀ : 0 < j.1) (hjn : j.1 + 1 < n) :
    patchInitialGrowthRate (advectiveMatrix n b d b₂ ε) j = b - d + b₂ + ε := by
  rw [patchInitialGrowthRate_advectiveMatrix]
  simp [hjn, hj₀]

/-- For `3 ≤ n`, `0 ≤ b₂`, and `0 ≤ ε`, the $\ell_1$ reactivity of `advectiveMatrix n b d b₂ ε`
equals $b - d + b_2 + \epsilon$, attained at every interior patch (line 497). -/
theorem l1Reactivity_advectiveMatrix {n : ℕ} (hn : 3 ≤ n) (b d : ℝ) {b₂ ε : ℝ}
    (hb₂ : 0 ≤ b₂) (hε : 0 ≤ ε) :
    l1Reactivity (advectiveMatrix n b d b₂ ε) = b - d + b₂ + ε := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [l1Reactivity_eq_sup_patchInitialGrowthRate (isMetzler_advectiveMatrix n b d hb₂ hε)]
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
  · rw [patchInitialGrowthRate_advectiveMatrix]
    have h1 : (if j.1 + 1 < n then b₂ else 0) ≤ b₂ := by split_ifs <;> [exact le_rfl; exact hb₂]
    have h2 : (if 0 < j.1 then ε else 0) ≤ ε := by split_ifs <;> [exact le_rfl; exact hε]
    linarith
  · let j₁ : Fin n := ⟨1, by omega⟩
    have hj₁ := patchInitialGrowthRate_advectiveMatrix_interior b d b₂ ε
      (j := j₁) (by simp [j₁]) (by simp [j₁]; omega)
    exact hj₁ ▸ Finset.le_sup' (patchInitialGrowthRate (advectiveMatrix n b d b₂ ε))
      (Finset.mem_univ j₁)

/-- Exact $\ell_1$-reactivity threshold for `advectiveMatrix` when `3 ≤ n`, `0 ≤ b₂`, `0 ≤ ε`. -/
theorem isL1Reactive_advectiveMatrix_iff {n : ℕ} (hn : 3 ≤ n) (b d : ℝ) {b₂ ε : ℝ}
    (hb₂ : 0 ≤ b₂) (hε : 0 ≤ ε) :
    IsL1Reactive (advectiveMatrix n b d b₂ ε) ↔ 0 < b - d + b₂ + ε := by
  rw [isL1Reactive_iff, l1Reactivity_advectiveMatrix hn b d hb₂ hε]

/-- When `3 ≤ n`, `0 ≤ b₂`, `0 ≤ ε`, and `0 < b - d + b₂`, the advective metapopulation is
$\ell_1$-reactive (`IsL1Reactive`). -/
theorem isL1Reactive_advectiveMatrix {n : ℕ} (hn : 3 ≤ n) {b d b₂ ε : ℝ}
    (hb₂ : 0 ≤ b₂) (hε : 0 ≤ ε) (hfirst : 0 < b - d + b₂) :
    IsL1Reactive (advectiveMatrix n b d b₂ ε) := by
  rw [isL1Reactive_advectiveMatrix_iff hn b d hb₂ hε]; linarith

/-- Downstream-loss advective regime (lines 498–501): when `3 ≤ n`, `0 ≤ b₂`, `0 ≤ ε`,
`b - d + ε < 0`, and `0 < b - d + b₂`, the system is simultaneously $\ell_1$-reactive and
$\ell_1$-attenuating, with positive initial growth on upstream patch `0` and negative initial
growth on downstream patch `n - 1`. -/
theorem isL1Reactive_and_attenuatesL1_advectiveMatrix {n : ℕ} (hn : 3 ≤ n) {b d b₂ ε : ℝ}
    (hb₂ : 0 ≤ b₂) (hε : 0 ≤ ε) (hlast : b - d + ε < 0) (hfirst : 0 < b - d + b₂) :
    IsL1Reactive (advectiveMatrix n b d b₂ ε) ∧
      AttenuatesL1 (advectiveMatrix n b d b₂ ε) ∧
      0 < patchInitialGrowthRate (advectiveMatrix n b d b₂ ε) ⟨0, by omega⟩ ∧
      patchInitialGrowthRate (advectiveMatrix n b d b₂ ε) ⟨n - 1, by omega⟩ < 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hM := isMetzler_advectiveMatrix n b d hb₂ hε
  have hp0 : 0 < patchInitialGrowthRate (advectiveMatrix n b d b₂ ε) ⟨0, by omega⟩ := by
    rwa [patchInitialGrowthRate_advectiveMatrix_first (by omega) b d b₂ ε]
  have hpn : patchInitialGrowthRate (advectiveMatrix n b d b₂ ε) ⟨n - 1, by omega⟩ < 0 := by
    rwa [patchInitialGrowthRate_advectiveMatrix_last (by omega) b d b₂ ε]
  exact ⟨isL1Reactive_advectiveMatrix hn hb₂ hε hfirst,
    (attenuatesL1_iff_exists_neg_patchInitialGrowthRate hM).mpr ⟨⟨n - 1, by omega⟩, hpn⟩,
    hp0, hpn⟩

end GeneratorAndReactivity

/-! ### 2. Eigenvalues, eigenvectors, diagonalization, and trajectory formula -/

section SpectralDiagonalization

/-- The `h`-th eigenvalue $\lambda_{h+1} = b - d + 2\sqrt{b_2\epsilon}\cos\left(\frac{(h+1)\pi}
{n+1}\right)$ of `advectiveMatrix n b d b₂ ε` (lines 503–505, 0-indexed by `h : Fin n`). -/
noncomputable def advectiveEigenvalue (n : ℕ) (b d b₂ ε : ℝ) (h : Fin n) : ℝ :=
  b - d + 2 * Real.sqrt (b₂ * ε) * Real.cos (((h.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1))

/-- Definitional expansion of `advectiveEigenvalue`. -/
theorem advectiveEigenvalue_def (n : ℕ) (b d b₂ ε : ℝ) (h : Fin n) :
    advectiveEigenvalue n b d b₂ ε h =
      b - d + 2 * Real.sqrt (b₂ * ε) * Real.cos (((h.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) :=
  rfl

/-- Agreement of `advectiveEigenvalue` with `Matrix.tridiagSymmEig` of the symmetrized tridiagonal
Toeplitz matrix `(n; 1; √(b₂ ε), b - d, √(b₂ ε))`. -/
theorem advectiveEigenvalue_eq_tridiagSymmEig (n : ℕ) (b d b₂ ε : ℝ) (h : Fin n) :
    advectiveEigenvalue n b d b₂ ε h =
      Matrix.tridiagSymmEig n (Real.sqrt (b₂ * ε)) (b - d) h := by
  rw [advectiveEigenvalue_def, Matrix.tridiagSymmEig_def, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- `advectiveEigenvalue n b d b₂ ε` is nonincreasing (`Antitone`) in mode index `h : Fin n`. -/
theorem antitone_advectiveEigenvalue (n : ℕ) (b d b₂ ε : ℝ) :
    Antitone (advectiveEigenvalue n b d b₂ ε) := fun _ _ hh ↦ by
  simpa only [advectiveEigenvalue_eq_tridiagSymmEig] using
    Matrix.antitone_tridiagSymmEig n (Real.sqrt (b₂ * ε)) (b - d) hh

/-- When `0 < b₂` and `0 < ε`, `advectiveEigenvalue n b d b₂ ε` is strictly decreasing
(`StrictAnti`) on `Fin n`, so all `n` eigenvalues are distinct. -/
theorem strictAnti_advectiveEigenvalue (n : ℕ) (b d : ℝ) {b₂ ε : ℝ} (hb₂ : 0 < b₂) (hε : 0 < ε) :
    StrictAnti (advectiveEigenvalue n b d b₂ ε) := fun _ _ hh ↦ by
  simpa only [advectiveEigenvalue_eq_tridiagSymmEig] using
    Matrix.strictAnti_tridiagSymmEig n (Real.sqrt_pos.mpr (mul_pos hb₂ hε)).ne' (b - d) hh

/-- The `h`-th right eigenvector $v_h$ of `advectiveMatrix n b d b₂ ε`, with `k`-th entry
$(b_2 / \epsilon)^{(k+1)/2} \sin\left(\frac{(h+1)(k+1)\pi}{n+1}\right)$ (lines 506–508, 0-indexed
by `h, k : Fin n`). -/
noncomputable def advectiveEigenvector (n : ℕ) (b₂ ε : ℝ) (h : Fin n) : Fin n → ℝ :=
  fun k ↦ (b₂ / ε) ^ (((k.1 + 1 : ℕ) : ℝ) / 2) *
    Real.sin (((h.1 + 1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1))

/-- Definitional expansion of `advectiveEigenvector`. -/
theorem advectiveEigenvector_def (n : ℕ) (b₂ ε : ℝ) (h : Fin n) :
    advectiveEigenvector n b₂ ε h =
      fun k ↦ (b₂ / ε) ^ (((k.1 + 1 : ℕ) : ℝ) / 2) *
        Real.sin (((h.1 + 1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) :=
  rfl

/-- Coordinate evaluation of `advectiveEigenvector`. -/
theorem advectiveEigenvector_apply (n : ℕ) (b₂ ε : ℝ) (h k : Fin n) :
    advectiveEigenvector n b₂ ε h k =
      (b₂ / ε) ^ (((k.1 + 1 : ℕ) : ℝ) / 2) *
        Real.sin (((h.1 + 1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) :=
  rfl

/-- Modal matrix $W = [v_1, \dots, v_n]$ whose columns are `advectiveEigenvector n b₂ ε h`
(line 509). -/
noncomputable def advectiveEigenMatrix (n : ℕ) (b₂ ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k h ↦ advectiveEigenvector n b₂ ε h k

/-- Definitional expansion of `advectiveEigenMatrix`. -/
theorem advectiveEigenMatrix_def (n : ℕ) (b₂ ε : ℝ) :
    advectiveEigenMatrix n b₂ ε = Matrix.of fun k h ↦ advectiveEigenvector n b₂ ε h k :=
  rfl

/-- Entry `(k, h)` of `advectiveEigenMatrix` equals coordinate `k` of `advectiveEigenvector h`. -/
@[simp, grind =]
theorem advectiveEigenMatrix_apply (n : ℕ) (b₂ ε : ℝ) (k h : Fin n) :
    advectiveEigenMatrix n b₂ ε k h = advectiveEigenvector n b₂ ε h k :=
  rfl

/-- Multiplying `advectiveEigenMatrix` by the `h`-th standard basis vector extracts
`advectiveEigenvector n b₂ ε h`. -/
theorem advectiveEigenMatrix_mulVec_single_one (n : ℕ) (b₂ ε : ℝ) (h : Fin n) :
    advectiveEigenMatrix n b₂ ε *ᵥ Pi.single h 1 = advectiveEigenvector n b₂ ε h := by
  ext k; rw [Matrix.mulVec_single_one]; rfl

private noncomputable def advectiveScaleVec (n : ℕ) (b₂ ε : ℝ) : Fin n → ℝ :=
  fun k ↦ (b₂ / ε) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)

private lemma advectiveScaleVec_pos {n : ℕ} {b₂ ε : ℝ} (hb₂ : 0 < b₂) (hε : 0 < ε) (k : Fin n) :
    0 < advectiveScaleVec n b₂ ε k :=
  Real.rpow_pos_of_pos (div_pos hb₂ hε) _

private lemma advectiveScaleVec_step {n : ℕ} {b₂ ε : ℝ} (hb₂ : 0 < b₂) (hε : 0 < ε)
    {i j : Fin n} (hij : j.1 + 1 = i.1) :
    advectiveScaleVec n b₂ ε i = advectiveScaleVec n b₂ ε j * Real.sqrt (b₂ / ε) := by
  dsimp [advectiveScaleVec]
  have hexp : (((i.1 + 1 : ℕ) : ℝ) / 2) = (((j.1 + 1 : ℕ) : ℝ) / 2) + (1 / 2 : ℝ) := by
    rw [← hij]; push_cast; ring
  rw [hexp, Real.rpow_add (div_pos hb₂ hε), Real.sqrt_eq_rpow]

/-- Exact factorization of `advectiveEigenMatrix` via diagonal spatial scaling and the orthonormal
DST-I matrix `Matrix.dstOneMatrix n`. -/
theorem advectiveEigenMatrix_eq_smul_diagonal_mul_dstOneMatrix (n : ℕ) (b₂ ε : ℝ) :
    advectiveEigenMatrix n b₂ ε =
      Real.sqrt (((n : ℝ) + 1) / 2) •
        (Matrix.diagonal (fun k : Fin n ↦ (b₂ / ε) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) *
          Matrix.dstOneMatrix n) := by
  ext k h
  rw [advectiveEigenMatrix_apply, advectiveEigenvector_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_mul, Matrix.dstOneMatrix_apply, Matrix.discreteSineMode_apply]
  have hsqrt : Real.sqrt (((n : ℝ) + 1) / 2) * Real.sqrt (2 / ((n : ℝ) + 1)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [show (((n : ℝ) + 1) / 2) * (2 / ((n : ℝ) + 1)) = 1 by field_simp, Real.sqrt_one]
  have harg : ((((k.1 + 1) * (h.1 + 1) : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) =
      (((h.1 + 1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) := by
    push_cast; ring
  rw [harg]
  linear_combination -(b₂ / ε) ^ (((k.1 + 1 : ℕ) : ℝ) / 2) *
    Real.sin (((h.1 + 1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) * hsqrt

private noncomputable def advectiveEigenMatrixInvExplicit (n : ℕ) (b₂ ε : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Real.sqrt (((n : ℝ) + 1) / 2))⁻¹ •
    (Matrix.dstOneMatrix n * Matrix.diagonal (fun k : Fin n ↦ (advectiveScaleVec n b₂ ε k)⁻¹))

private lemma advectiveEigenMatrix_mul_invExplicit (n : ℕ) {b₂ ε : ℝ}
    (hb₂ : 0 < b₂) (hε : 0 < ε) :
    advectiveEigenMatrix n b₂ ε * advectiveEigenMatrixInvExplicit n b₂ ε = 1 := by
  rw [advectiveEigenMatrix_eq_smul_diagonal_mul_dstOneMatrix]
  change (Real.sqrt (((n : ℝ) + 1) / 2) •
      (Matrix.diagonal (advectiveScaleVec n b₂ ε) * Matrix.dstOneMatrix n)) *
    ((Real.sqrt (((n : ℝ) + 1) / 2))⁻¹ •
      (Matrix.dstOneMatrix n *
        Matrix.diagonal (fun k : Fin n ↦ (advectiveScaleVec n b₂ ε k)⁻¹))) = 1
  have hc_ne : Real.sqrt (((n : ℝ) + 1) / 2) ≠ 0 := by positivity
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc_ne, one_smul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.dstOneMatrix n), Matrix.dstOneMatrix_mul_self, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun k ↦
    mul_inv_cancel₀ (advectiveScaleVec_pos hb₂ hε k).ne')

private lemma invExplicit_mul_advectiveEigenMatrix (n : ℕ) {b₂ ε : ℝ}
    (hb₂ : 0 < b₂) (hε : 0 < ε) :
    advectiveEigenMatrixInvExplicit n b₂ ε * advectiveEigenMatrix n b₂ ε = 1 := by
  rw [advectiveEigenMatrix_eq_smul_diagonal_mul_dstOneMatrix]
  change ((Real.sqrt (((n : ℝ) + 1) / 2))⁻¹ •
      (Matrix.dstOneMatrix n *
        Matrix.diagonal (fun k : Fin n ↦ (advectiveScaleVec n b₂ ε k)⁻¹))) *
    (Real.sqrt (((n : ℝ) + 1) / 2) •
      (Matrix.diagonal (advectiveScaleVec n b₂ ε) * Matrix.dstOneMatrix n)) = 1
  have hc_ne : Real.sqrt (((n : ℝ) + 1) / 2) ≠ 0 := by positivity
  have hdiag : Matrix.diagonal (fun k : Fin n ↦ (advectiveScaleVec n b₂ ε k)⁻¹) *
      Matrix.diagonal (advectiveScaleVec n b₂ ε) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun k ↦
      inv_mul_cancel₀ (advectiveScaleVec_pos hb₂ hε k).ne')
  rw [smul_mul_smul_comm, inv_mul_cancel₀ hc_ne, one_smul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.diagonal _), hdiag, Matrix.one_mul, Matrix.dstOneMatrix_mul_self]

/-- When `0 < b₂` and `0 < ε`, the modal matrix `advectiveEigenMatrix n b₂ ε` is invertible
(`IsUnit`). -/
theorem isUnit_advectiveEigenMatrix (n : ℕ) {b₂ ε : ℝ} (hb₂ : 0 < b₂) (hε : 0 < ε) :
    IsUnit (advectiveEigenMatrix n b₂ ε) :=
  ⟨⟨advectiveEigenMatrix n b₂ ε, advectiveEigenMatrixInvExplicit n b₂ ε,
    advectiveEigenMatrix_mul_invExplicit n hb₂ hε,
    invExplicit_mul_advectiveEigenMatrix n hb₂ hε⟩, rfl⟩

/-- Explicit formula for `(advectiveEigenMatrix n b₂ ε)⁻¹` when `0 < b₂` and `0 < ε`. -/
theorem advectiveEigenMatrix_inv (n : ℕ) {b₂ ε : ℝ} (hb₂ : 0 < b₂) (hε : 0 < ε) :
    (advectiveEigenMatrix n b₂ ε)⁻¹ =
      (Real.sqrt (((n : ℝ) + 1) / 2))⁻¹ •
        (Matrix.dstOneMatrix n *
          Matrix.diagonal (fun k : Fin n ↦ ((b₂ / ε) ^ (((k.1 + 1 : ℕ) : ℝ) / 2))⁻¹)) :=
  inv_eq_right_inv (advectiveEigenMatrix_mul_invExplicit n hb₂ hε)

/-- Right inverse identity `W * W⁻¹ = 1` for `advectiveEigenMatrix` when `0 < b₂` and `0 < ε`. -/
theorem advectiveEigenMatrix_mul_inv (n : ℕ) {b₂ ε : ℝ} (hb₂ : 0 < b₂) (hε : 0 < ε) :
    advectiveEigenMatrix n b₂ ε * (advectiveEigenMatrix n b₂ ε)⁻¹ = 1 := by
  rw [advectiveEigenMatrix_inv n hb₂ hε]
  exact advectiveEigenMatrix_mul_invExplicit n hb₂ hε

/-- Left inverse identity `W⁻¹ * W = 1` for `advectiveEigenMatrix` when `0 < b₂` and `0 < ε`. -/
theorem inv_mul_advectiveEigenMatrix (n : ℕ) {b₂ ε : ℝ} (hb₂ : 0 < b₂) (hε : 0 < ε) :
    (advectiveEigenMatrix n b₂ ε)⁻¹ * advectiveEigenMatrix n b₂ ε = 1 := by
  rw [advectiveEigenMatrix_inv n hb₂ hε]
  exact invExplicit_mul_advectiveEigenMatrix n hb₂ hε

private lemma diagonal_mul_symm_tridiag_mul_inv_eq_advectiveMatrix (n : ℕ) (b d : ℝ) {b₂ ε : ℝ}
    (hb₂ : 0 < b₂) (hε : 0 < ε) :
    Matrix.diagonal (advectiveScaleVec n b₂ ε) *
      Matrix.tridiagToeplitz n (Real.sqrt (b₂ * ε)) (b - d) (Real.sqrt (b₂ * ε)) *
      Matrix.diagonal (fun k : Fin n ↦ (advectiveScaleVec n b₂ ε k)⁻¹) =
      advectiveMatrix n b d b₂ ε := by
  set s := Real.sqrt (b₂ * ε)
  have hsb₂ : Real.sqrt b₂ ≠ 0 := (Real.sqrt_pos.mpr hb₂).ne'
  have hsε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  ext i j
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal, advectiveMatrix_apply]
  by_cases h0 : i = j
  · subst h0
    simp only [Matrix.tridiagToeplitz_apply_self, ↓reduceIte]
    have hne := (advectiveScaleVec_pos hb₂ hε i).ne'
    field_simp
  · simp only [h0, ↓reduceIte]
    by_cases hlo : j.1 + 1 = i.1
    · simp only [hlo, ↓reduceIte, Matrix.tridiagToeplitz_apply_lower s (b - d) s hlo,
        advectiveScaleVec_step hb₂ hε hlo]
      have hne := (advectiveScaleVec_pos hb₂ hε j).ne'
      have hprod : Real.sqrt (b₂ / ε) * s = b₂ := by
        dsimp [s]; rw [Real.sqrt_div hb₂.le, Real.sqrt_mul hb₂.le]
        rw [show Real.sqrt b₂ / Real.sqrt ε * (Real.sqrt b₂ * Real.sqrt ε) =
          Real.sqrt b₂ * Real.sqrt b₂ by field_simp, Real.mul_self_sqrt hb₂.le]
      linear_combination (Real.sqrt (b₂ / ε) * s) * mul_inv_cancel₀ hne + hprod
    · simp only [hlo, ↓reduceIte]
      by_cases hup : i.1 + 1 = j.1
      · simp only [hup, ↓reduceIte, Matrix.tridiagToeplitz_apply_upper s (b - d) s hup,
          advectiveScaleVec_step hb₂ hε hup, mul_inv]
        have hne := (advectiveScaleVec_pos hb₂ hε i).ne'
        have hprod : s * (Real.sqrt (b₂ / ε))⁻¹ = ε := by
          dsimp [s]; rw [Real.sqrt_div hb₂.le, Real.sqrt_mul hb₂.le, inv_div]
          rw [show Real.sqrt b₂ * Real.sqrt ε * (Real.sqrt ε / Real.sqrt b₂) =
            Real.sqrt ε * Real.sqrt ε by field_simp, Real.mul_self_sqrt hε.le]
        linear_combination (s * (Real.sqrt (b₂ / ε))⁻¹) * mul_inv_cancel₀ hne + hprod
      · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne h0
        simp only [hup, ↓reduceIte]
        rw [Matrix.tridiagToeplitz_apply_of_dist_gt s (b - d) s (by omega)]
        ring

/-- **Spectral diagonalization of `advectiveMatrix` (lines 509–511)**: for `0 < b₂` and `0 < ε`,
$W \mathrm{diag}(\lambda) W^{-1} = A$. -/
theorem advectiveEigenMatrix_mul_diagonal_mul_inv (n : ℕ) (b d : ℝ) {b₂ ε : ℝ}
    (hb₂ : 0 < b₂) (hε : 0 < ε) :
    advectiveEigenMatrix n b₂ ε *
      Matrix.diagonal (advectiveEigenvalue n b d b₂ ε) *
      (advectiveEigenMatrix n b₂ ε)⁻¹ =
      advectiveMatrix n b d b₂ ε := by
  rw [advectiveEigenMatrix_inv n hb₂ hε, advectiveEigenMatrix_eq_smul_diagonal_mul_dstOneMatrix]
  change (Real.sqrt (((n : ℝ) + 1) / 2) •
      (Matrix.diagonal (advectiveScaleVec n b₂ ε) * Matrix.dstOneMatrix n)) *
    Matrix.diagonal (advectiveEigenvalue n b d b₂ ε) *
    ((Real.sqrt (((n : ℝ) + 1) / 2))⁻¹ •
      (Matrix.dstOneMatrix n *
        Matrix.diagonal (fun k : Fin n ↦ (advectiveScaleVec n b₂ ε k)⁻¹))) =
    advectiveMatrix n b d b₂ ε
  have hc_ne : Real.sqrt (((n : ℝ) + 1) / 2) ≠ 0 := by positivity
  rw [smul_mul_assoc, smul_mul_smul_comm, mul_inv_cancel₀ hc_ne, one_smul]
  have hsymm : Matrix.dstOneMatrix n * Matrix.diagonal (advectiveEigenvalue n b d b₂ ε) *
      Matrix.dstOneMatrix n =
      Matrix.tridiagToeplitz n (Real.sqrt (b₂ * ε)) (b - d) (Real.sqrt (b₂ * ε)) :=
    (Matrix.tridiagToeplitz_symm_eq_dstOneMatrix_mul_diagonal n (Real.sqrt (b₂ * ε)) (b - d)).symm
  calc Matrix.diagonal (advectiveScaleVec n b₂ ε) * Matrix.dstOneMatrix n *
          Matrix.diagonal (advectiveEigenvalue n b d b₂ ε) *
          (Matrix.dstOneMatrix n *
            Matrix.diagonal (fun k : Fin n ↦ (advectiveScaleVec n b₂ ε k)⁻¹))
    _ = Matrix.diagonal (advectiveScaleVec n b₂ ε) *
          (Matrix.dstOneMatrix n * Matrix.diagonal (advectiveEigenvalue n b d b₂ ε) *
            Matrix.dstOneMatrix n) *
          Matrix.diagonal (fun k : Fin n ↦ (advectiveScaleVec n b₂ ε k)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = advectiveMatrix n b d b₂ ε := by
        rw [hsymm, diagonal_mul_symm_tridiag_mul_inv_eq_advectiveMatrix n b d hb₂ hε]

/-- Modal intertwining identity $A W = W \mathrm{diag}(\lambda)$ for `0 < b₂` and `0 < ε`. -/
theorem advectiveMatrix_mul_advectiveEigenMatrix (n : ℕ) (b d : ℝ) {b₂ ε : ℝ}
    (hb₂ : 0 < b₂) (hε : 0 < ε) :
    advectiveMatrix n b d b₂ ε * advectiveEigenMatrix n b₂ ε =
      advectiveEigenMatrix n b₂ ε * Matrix.diagonal (advectiveEigenvalue n b d b₂ ε) := by
  rw [← advectiveEigenMatrix_mul_diagonal_mul_inv n b d hb₂ hε, Matrix.mul_assoc,
    inv_mul_advectiveEigenMatrix n hb₂ hε, Matrix.mul_one]

/-- Similarity diagonalization $W^{-1} A W = \mathrm{diag}(\lambda)$ for `0 < b₂` and
`0 < ε`. -/
theorem inv_advectiveEigenMatrix_mul_advectiveMatrix_mul (n : ℕ) (b d : ℝ) {b₂ ε : ℝ}
    (hb₂ : 0 < b₂) (hε : 0 < ε) :
    (advectiveEigenMatrix n b₂ ε)⁻¹ * advectiveMatrix n b d b₂ ε *
      advectiveEigenMatrix n b₂ ε =
      Matrix.diagonal (advectiveEigenvalue n b d b₂ ε) := by
  rw [Matrix.mul_assoc, advectiveMatrix_mul_advectiveEigenMatrix n b d hb₂ hε, ← Matrix.mul_assoc,
    inv_mul_advectiveEigenMatrix n hb₂ hε, Matrix.one_mul]

/-- **Right eigenvector equation (lines 503–508)**: for `0 < b₂`, `0 < ε`, and every mode
`h : Fin n`, $A v_h = \lambda_h v_h$. -/
theorem advectiveMatrix_mulVec_eigenvector (n : ℕ) (b d : ℝ) {b₂ ε : ℝ}
    (hb₂ : 0 < b₂) (hε : 0 < ε) (h : Fin n) :
    advectiveMatrix n b d b₂ ε *ᵥ advectiveEigenvector n b₂ ε h =
      advectiveEigenvalue n b d b₂ ε h • advectiveEigenvector n b₂ ε h := by
  rw [← advectiveEigenMatrix_mulVec_single_one, Matrix.mulVec_mulVec,
    advectiveMatrix_mul_advectiveEigenMatrix n b d hb₂ hε, ← Matrix.mulVec_mulVec]
  have hdiag : Matrix.diagonal (advectiveEigenvalue n b d b₂ ε) *ᵥ Pi.single h 1 =
      advectiveEigenvalue n b d b₂ ε h • Pi.single h 1 := by
    ext k
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hkh : k = h
    · subst hkh; simp
    · simp [Pi.single_eq_of_ne hkh]
  rw [hdiag, Matrix.mulVec_smul, advectiveEigenMatrix_mulVec_single_one]

/-- Every eigenvector `advectiveEigenvector n b₂ ε h` is nonzero when `0 < b₂` and `0 < ε`. -/
theorem advectiveEigenvector_ne_zero {n : ℕ} {b₂ ε : ℝ} (hb₂ : 0 < b₂) (hε : 0 < ε)
    (h : Fin n) :
    advectiveEigenvector n b₂ ε h ≠ 0 := by
  intro h0
  rw [← advectiveEigenMatrix_mulVec_single_one] at h0
  have h1 : (advectiveEigenMatrix n b₂ ε)⁻¹ *ᵥ
      (advectiveEigenMatrix n b₂ ε *ᵥ Pi.single h (1 : ℝ)) = 0 := by
    rw [h0, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, inv_mul_advectiveEigenMatrix n hb₂ hε, Matrix.one_mulVec] at h1
  have hh := congrFun h1 h
  simp at hh

/-- **Matrix exponential diagonalization (line 512)**: for `0 < b₂`, `0 < ε`, and any time `t : ℝ`,
$e^{t A} = W \mathrm{diag}(e^{t \lambda_h}) W^{-1}$. -/
theorem exp_smul_advectiveMatrix (n : ℕ) (b d : ℝ) {b₂ ε : ℝ}
    (hb₂ : 0 < b₂) (hε : 0 < ε) (t : ℝ) :
    NormedSpace.exp (t • advectiveMatrix n b d b₂ ε) =
      advectiveEigenMatrix n b₂ ε *
        Matrix.diagonal (fun h : Fin n ↦ Real.exp (t * advectiveEigenvalue n b d b₂ ε h)) *
        (advectiveEigenMatrix n b₂ ε)⁻¹ := by
  have hscaled : t • advectiveMatrix n b d b₂ ε =
      advectiveEigenMatrix n b₂ ε *
        Matrix.diagonal (fun h : Fin n ↦ t * advectiveEigenvalue n b d b₂ ε h) *
        (advectiveEigenMatrix n b₂ ε)⁻¹ := by
    rw [← advectiveEigenMatrix_mul_diagonal_mul_inv n b d hb₂ hε, ← smul_mul_assoc,
      ← mul_smul_comm, ← Matrix.diagonal_smul]
    rfl
  rw [hscaled, Matrix.exp_conj _ _ (isUnit_advectiveEigenMatrix n hb₂ hε), Matrix.exp_diagonal]
  congr 2
  refine congrArg Matrix.diagonal (funext fun h ↦ ?_)
  rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]

/-- Modal solution formula $x(t) = (W \mathrm{diag}(e^{t \lambda_h}) W^{-1}) x_0$ for any
initial patch-population vector `x₀ : Fin n → ℝ` when `0 < b₂` and `0 < ε`. -/
theorem metapopSolution_advectiveMatrix (n : ℕ) (b d : ℝ) {b₂ ε : ℝ}
    (hb₂ : 0 < b₂) (hε : 0 < ε) (x₀ : Fin n → ℝ) (t : ℝ) :
    let W := advectiveEigenMatrix n b₂ ε
    metapopSolution (advectiveMatrix n b d b₂ ε) x₀ t =
      (W * Matrix.diagonal (fun h : Fin n ↦ Real.exp (t * advectiveEigenvalue n b d b₂ ε h)) *
        W⁻¹) *ᵥ x₀ := by
  dsimp only
  rw [metapopSolution_def, exp_smul_advectiveMatrix n b d hb₂ hε t]

/-- **Exact trajectory formula from patch `0` (`e_1` in 1-indexed notation, line 512)**: for
`1 ≤ n`, `0 < b₂`, `0 < ε`, and all `t : ℝ`,
$x(t) = W \mathrm{diag}(e^{t \lambda_h}) W^{-1} e_1$. -/
theorem metapopSolution_advectiveMatrix_single_zero {n : ℕ} (hn : 1 ≤ n) (b d : ℝ) {b₂ ε : ℝ}
    (hb₂ : 0 < b₂) (hε : 0 < ε) (t : ℝ) :
    let W := advectiveEigenMatrix n b₂ ε
    metapopSolution (advectiveMatrix n b d b₂ ε) (Pi.single ⟨0, by omega⟩ 1) t =
      (W * Matrix.diagonal (fun h : Fin n ↦ Real.exp (t * advectiveEigenvalue n b d b₂ ε h)) *
        W⁻¹) *ᵥ Pi.single ⟨0, by omega⟩ 1 :=
  metapopSolution_advectiveMatrix n b d hb₂ hε (Pi.single ⟨0, by omega⟩ 1) t

end SpectralDiagonalization

/-! ### 3. Characteristic polynomial, Hurwitz stability criterion, and Figure 5 regime -/

section HurwitzAndFigure5

private lemma isUpperTriangular_advectiveMatrix_zero_subdiag (n : ℕ) (b d ε : ℝ) :
    (advectiveMatrix n b d 0 ε).IsUpperTriangular := by
  intro i j hij
  have hij' : j.1 < i.1 := hij
  have hne : i ≠ j := fun h ↦ (lt_irrefl _ (h ▸ hij')).elim
  rw [advectiveMatrix_apply]
  simp only [hne, ↓reduceIte]
  by_cases hlo : j.1 + 1 = i.1
  · simp [hlo]
  · simp [hlo, show i.1 + 1 ≠ j.1 by omega]

/-- Exact real characteristic polynomial of `advectiveMatrix n b d b₂ ε` for `0 ≤ b₂` and
`0 ≤ ε`. -/
theorem charpoly_advectiveMatrix (n : ℕ) (b d : ℝ) {b₂ ε : ℝ} (hb₂ : 0 ≤ b₂) (hε : 0 ≤ ε) :
    (advectiveMatrix n b d b₂ ε).charpoly =
      ∏ h : Fin n, (Polynomial.X - Polynomial.C (advectiveEigenvalue n b d b₂ ε h)) := by
  rcases eq_or_lt_of_le hb₂ with rfl | hb₂_pos
  · rw [Matrix.charpoly_of_isUpperTriangular _
      (isUpperTriangular_advectiveMatrix_zero_subdiag n b d ε)]
    refine Finset.prod_congr rfl fun h _ ↦ ?_
    simp [advectiveEigenvalue_def]
  · rcases eq_or_lt_of_le hε with rfl | hε_pos
    · rw [← Matrix.charpoly_transpose, advectiveMatrix_transpose,
        Matrix.charpoly_of_isUpperTriangular _
          (isUpperTriangular_advectiveMatrix_zero_subdiag n b d b₂)]
      refine Finset.prod_congr rfl fun h _ ↦ ?_
      simp [advectiveEigenvalue_def]
    · rw [← advectiveEigenMatrix_mul_diagonal_mul_inv n b d hb₂_pos hε_pos,
        Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        inv_mul_advectiveEigenMatrix n hb₂_pos hε_pos, Matrix.one_mul, Matrix.charpoly_diagonal]

/-- Complex spectrum of `(advectiveMatrix n b d b₂ ε).toComplex` for `0 ≤ b₂` and `0 ≤ ε`: every
eigenvalue is real and equals `advectiveEigenvalue n b d b₂ ε h` for some `h : Fin n`. -/
theorem mem_spectrum_advectiveMatrix_iff (n : ℕ) (b d : ℝ) {b₂ ε : ℝ}
    (hb₂ : 0 ≤ b₂) (hε : 0 ≤ ε) (z : ℂ) :
    z ∈ spectrum ℂ (advectiveMatrix n b d b₂ ε).toComplex ↔
      ∃ h : Fin n, z = (advectiveEigenvalue n b d b₂ ε h : ℂ) := by
  rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero, charpoly_advectiveMatrix n b d hb₂ hε,
    map_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    sub_eq_zero]
  rfl

/-- Dominant eigenvalue (`spectralAbscissa`) of `advectiveMatrix n b d b₂ ε` for `1 ≤ n`,
`0 ≤ b₂`, and `0 ≤ ε`: $\mu(A) = \lambda_1 = b - d + 2\sqrt{b_2\epsilon}\cos(\pi/(n+1))$. -/
theorem spectralAbscissa_advectiveMatrix {n : ℕ} (hn : 1 ≤ n) (b d : ℝ) {b₂ ε : ℝ}
    (hb₂ : 0 ≤ b₂) (hε : 0 ≤ ε) :
    (advectiveMatrix n b d b₂ ε).spectralAbscissa =
      b - d + 2 * Real.sqrt (b₂ * ε) * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let h₀ : Fin n := ⟨0, by omega⟩
  have hh₀ : advectiveEigenvalue n b d b₂ ε h₀ =
      b - d + 2 * Real.sqrt (b₂ * ε) * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
    simp [advectiveEigenvalue_def, h₀]
  rw [← hh₀]
  refine le_antisymm
    ((Matrix.spectralAbscissa_le_iff_forall_re_le _ _).mpr fun z hz ↦ ?_) ?_
  · obtain ⟨h, rfl⟩ := (mem_spectrum_advectiveMatrix_iff n b d hb₂ hε z).mp hz
    rw [Complex.ofReal_re]
    exact antitone_advectiveEigenvalue n b d b₂ ε (by simp [Fin.le_def, h₀])
  · have hmem : (advectiveEigenvalue n b d b₂ ε h₀ : ℂ) ∈
        spectrum ℂ (advectiveMatrix n b d b₂ ε).toComplex :=
      (mem_spectrum_advectiveMatrix_iff n b d hb₂ hε _).mpr ⟨h₀, rfl⟩
    simpa using Matrix.re_le_spectralAbscissa hmem

/-- Hurwitz stability characterization of `advectiveMatrix` for `1 ≤ n`, `0 ≤ b₂`, `0 ≤ ε`. -/
theorem isHurwitzStable_advectiveMatrix_of_nonneg_iff {n : ℕ} (hn : 1 ≤ n) (b d : ℝ) {b₂ ε : ℝ}
    (hb₂ : 0 ≤ b₂) (hε : 0 ≤ ε) :
    (advectiveMatrix n b d b₂ ε).IsHurwitzStable ↔
      b - d + 2 * Real.sqrt (b₂ * ε) * Real.cos (Real.pi / ((n : ℝ) + 1)) < 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero,
    spectralAbscissa_advectiveMatrix hn b d hb₂ hε]

/-- **Hurwitz stability criterion (lines 515–516)**: for `1 ≤ n`, `0 < b₂`, and `0 < ε`,
`advectiveMatrix n b d b₂ ε` is Hurwitz-stable if and only if its largest eigenvalue satisfies
$b - d + 2\sqrt{b_2\epsilon}\cos(\pi/(n+1)) < 0$. -/
theorem isHurwitzStable_advectiveMatrix_iff {n : ℕ} (hn : 1 ≤ n) (b d : ℝ) {b₂ ε : ℝ}
    (hb₂ : 0 < b₂) (hε : 0 < ε) :
    (advectiveMatrix n b d b₂ ε).IsHurwitzStable ↔
      b - d + 2 * Real.sqrt (b₂ * ε) * Real.cos (Real.pi / ((n : ℝ) + 1)) < 0 :=
  isHurwitzStable_advectiveMatrix_of_nonneg_iff hn b d hb₂.le hε.le

/-- Strict patch-independent upper bound $\lambda_1 < b - d + 2\sqrt{b_2\epsilon}$ (line 516) for
`1 ≤ n`, `0 < b₂`, and `0 < ε`. -/
theorem advectiveEigenvalue_zero_lt_uniform_bound {n : ℕ} (hn : 1 ≤ n) (b d : ℝ) {b₂ ε : ℝ}
    (hb₂ : 0 < b₂) (hε : 0 < ε) :
    advectiveEigenvalue n b d b₂ ε ⟨0, by omega⟩ < b - d + 2 * Real.sqrt (b₂ * ε) := by
  simp only [advectiveEigenvalue_def, zero_add, Nat.cast_one, one_mul]
  have hmem : Real.pi / ((n : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos (Real.pi / ((n : ℝ) + 1)) < 1 := by
    simpa only [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hmem (by positivity)
  have hsqrt_pos : 0 < 2 * Real.sqrt (b₂ * ε) :=
    mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hb₂ hε))
  linarith [mul_lt_of_lt_one_right hsqrt_pos hcos_lt]

/-- **Uniform Hurwitz stability condition (line 516)**: if $b - d + 2\sqrt{b_2\epsilon} < 0$ with
`1 ≤ n`, `0 < b₂`, and `0 < ε`, then `advectiveMatrix n b d b₂ ε` is Hurwitz-stable. -/
theorem isHurwitzStable_advectiveMatrix_of_lt_zero {n : ℕ} (hn : 1 ≤ n) {b d b₂ ε : ℝ}
    (hb₂ : 0 < b₂) (hε : 0 < ε) (hstab : b - d + 2 * Real.sqrt (b₂ * ε) < 0) :
    (advectiveMatrix n b d b₂ ε).IsHurwitzStable := by
  rw [isHurwitzStable_advectiveMatrix_iff hn b d hb₂ hε]
  have hlt := advectiveEigenvalue_zero_lt_uniform_bound hn b d hb₂ hε
  simp only [advectiveEigenvalue_def, zero_add, Nat.cast_one, one_mul] at hlt
  exact hlt.trans hstab

/-- Parameter inequalities for the Figure 5 (line 543) parameter set
`b = 0.09655`, `d = 0.1`, `b₂ = 2`, `ε = 1e-6`: downstream boundary sink (`b - d + ε < 0`),
upstream growth (`0 < b - d + b₂`), and patch-independent stability
(`b - d + 2 √(b₂ ε) < 0`). -/
theorem fig5_advective_param_bounds :
    (0.09655 : ℝ) - 0.1 + 1e-6 < 0 ∧
      0 < (0.09655 : ℝ) - 0.1 + 2 ∧
      (0.09655 : ℝ) - 0.1 + 2 * Real.sqrt (2 * 1e-6) < 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hsqrt : Real.sqrt (2 * 1e-6) < 0.0015 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- **Figure 5 parameter witness (line 543)**: for `b = 0.09655`, `d = 0.1`,
`b₂ = 2`, `ε = 1e-6`, and every patch count `n ≥ 3`, `advectiveMatrix n 0.09655 0.1 2 1e-6` is
simultaneously Hurwitz-stable and $\ell_1$-reactive. -/
theorem isHurwitzStable_and_isL1Reactive_advectiveMatrix_fig5 {n : ℕ} (hn : 3 ≤ n) :
    (advectiveMatrix n 0.09655 0.1 2 1e-6).IsHurwitzStable ∧
      IsL1Reactive (advectiveMatrix n 0.09655 0.1 2 1e-6) := by
  obtain ⟨_, hfirst, hstab⟩ := fig5_advective_param_bounds
  exact ⟨isHurwitzStable_advectiveMatrix_of_lt_zero (by omega) (by norm_num) (by norm_num) hstab,
    isL1Reactive_advectiveMatrix hn (by norm_num) (by norm_num) hfirst⟩

/-- Figure 5 witness specialized to `n = 5` patches (line 543). -/
theorem isHurwitzStable_and_isL1Reactive_advectiveMatrix_fig5_five :
    (advectiveMatrix 5 0.09655 0.1 2 1e-6).IsHurwitzStable ∧
      IsL1Reactive (advectiveMatrix 5 0.09655 0.1 2 1e-6) :=
  isHurwitzStable_and_isL1Reactive_advectiveMatrix_fig5 (by decide)

/-- Figure 5 witness specialized to `n = 15` patches (line 543). -/
theorem isHurwitzStable_and_isL1Reactive_advectiveMatrix_fig5_fifteen :
    (advectiveMatrix 15 0.09655 0.1 2 1e-6).IsHurwitzStable ∧
      IsL1Reactive (advectiveMatrix 15 0.09655 0.1 2 1e-6) :=
  isHurwitzStable_and_isL1Reactive_advectiveMatrix_fig5 (by decide)

end HurwitzAndFigure5

end Papers.arxiv_2103_09747
