module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Duong Ngoc Son, "An
   upper bound for the first positive eigenvalue of the Kohn Laplacian on Reinhardt real
   hypersurfaces", arXiv:2110.06704, https://arxiv.org/abs/2110.06704, DOI:
   https://doi.org/10.1090/proc/16077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Analysis.Spectral.CollectivelyCompact
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Tridiagonal Matrices and the Ince Jacobi Matrix Spectrum

Formalizes Section 4 spectral lower-bound machinery for the infinite non-symmetric tridiagonal
Ince matrix $\mathcal{I}(a)$ and its finite principal minors $\mathcal{I}_N(a)$ from Dall'Ara and
Son (*An upper bound for the first positive eigenvalue of the Kohn Laplacian on Reinhardt real
hypersurfaces*, `arXiv:2110.06704v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_06704.tridiagMatrix`: finite $N \times N$ real tridiagonal matrix with
  diagonal `diag`, superdiagonal `sup`, and subdiagonal `sub`.
* `Papers.arxiv_2110_06704.openSectorRegion`: open sectorial region
  $\{z \in \mathbb{C} \mid \mathrm{Re}(z) < \mu,\
  |\mathrm{Im}(z)| < \delta(1 - \mu^{-1}\mathrm{Re}(z))\}$.
* `Papers.arxiv_2110_06704.re_eigenvalue_ge_min_diag` and
  `Papers.arxiv_2110_06704.tridiag_no_eigenvalue_in_sector`: every complex eigenvalue of a real
  tridiagonal matrix with nonpositive off-diagonal products `sup k * sub k ≤ 0` has real part at
  least the minimum diagonal entry, hence avoids the open sectorial region.
* `Papers.arxiv_2110_06704.inceAction` and `Papers.arxiv_2110_06704.inceFiniteMatrix`:
  the infinite Ince matrix action on `ℕ → ℂ` and its finite principal minors $\mathcal{I}_N(a)$.
* `Papers.arxiv_2110_06704.inceFiniteMatrix_eigenvalue_re_ge_one` and
  `Papers.arxiv_2110_06704.inceFiniteMatrix_no_eigenvalue_in_sector`: finite-minor spectral
  lower bound $\mathrm{Re}(E) \ge 1$ and avoidance of `openSectorRegion 1 (3 / π)`.
* `Papers.arxiv_2110_06704.inceMatrix_eigenvalue_tendsto`: approximation of every
  $\ell^2(\mathbb{N}, \mathbb{C})$ eigenvalue of $\mathcal{I}(a)$ as a limit of eigenvalues of
  $\mathcal{I}_N(a)$ via shifted compact resolvent convergence and Anselone's theorem.
* `Papers.arxiv_2110_06704.inceMatrix_eigenvalue_re_ge_one` and
  `Papers.arxiv_2110_06704.inceMatrix_real_eigenvalue_ge_one`: every $\ell^2$ eigenvalue of
  $\mathcal{I}(a)$ satisfies $\mathrm{Re}(E) \ge 1$ (and $E \ge 1$ when real).

## Source correspondence

`main.tex` (lines 427–509):
* `lem:jacobi_spectrum` (`main.tex:450–455`) -> `inceMatrix_eigenvalue_tendsto`.
* `lem:tridiag_matrix` (`main.tex:457–506`) -> `tridiag_no_eigenvalue_in_sector`,
  strengthened via `re_eigenvalue_ge_min_diag`.
* Concluding eigenvalue bound (`main.tex:508`) -> `inceMatrix_eigenvalue_re_ge_one`,
  `inceMatrix_real_eigenvalue_ge_one`.

## Formalization Notes

In the proof of `lem:tridiag_matrix` (`main.tex:493`), the intermediate claim that
$z \mapsto \delta_k - z$ maps the open sector $T$ into $S(\theta_k)$ (where
$\tan \theta_k = \delta / \delta_k$) does not hold in general when $\delta_k > \mu$ and
$\mathrm{Re}(z) < 0$ (formalized on `diag := ![1, 4]` in `tridiag_sector_map_counterexample`;
the repaired inclusion on `0 ≤ z.re` is `tridiag_sector_map_of_re_nonneg`), because the slope
$|\mathrm{Im}(z)| / (\delta_k - \mathrm{Re}(z))$
can approach $\delta / \mu > \delta / \delta_k$. Our formalization proves the stronger bound
$\mu \le \mathrm{Re}(z)$ directly via block splitting at vanishing off-diagonal products and
a positive diagonal symmetrization weight on irreducible blocks, establishing the lemma statement
unconditionally.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped BigOperators ENNReal Matrix Real

namespace Papers.arxiv_2110_06704

/-! ## 1. Real Tridiagonal Matrices and Spectral Sector Avoidance -/

/-- Open sectorial region
$\{z \in \mathbb{C} \mid \mathrm{Re}(z) < \mu,\
|\mathrm{Im}(z)| < \delta (1 - \mu^{-1} \mathrm{Re}(z))\}$. -/
@[expose]
def openSectorRegion (mu delta : ℝ) : Set ℂ :=
  {z : ℂ | z.re < mu ∧ |z.im| < delta * (1 - z.re / mu)}

@[simp, grind =]
theorem mem_openSectorRegion_iff {mu delta : ℝ} {z : ℂ} :
    z ∈ openSectorRegion mu delta ↔ z.re < mu ∧ |z.im| < delta * (1 - z.re / mu) :=
  Iff.rfl

/-- Real $N \times N$ tridiagonal matrix with diagonal `diag`, superdiagonal `sup`, and
subdiagonal `sub`. -/
@[expose]
def tridiagMatrix {N : ℕ} (diag : Fin N → ℝ) (sup sub : Fin (N - 1) → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then diag i
    else if _ : j.1 = i.1 + 1 then sup ⟨i.1, by omega⟩
    else if _ : i.1 = j.1 + 1 then sub ⟨j.1, by omega⟩
    else 0

theorem tridiagMatrix_def {N : ℕ} (diag : Fin N → ℝ) (sup sub : Fin (N - 1) → ℝ)
    (i j : Fin N) :
    tridiagMatrix diag sup sub i j =
      if i = j then diag i
      else if _ : j.1 = i.1 + 1 then sup ⟨i.1, by omega⟩
      else if _ : i.1 = j.1 + 1 then sub ⟨j.1, by omega⟩
      else 0 :=
  rfl

@[simp]
theorem tridiagMatrix_apply_self {N : ℕ} (diag : Fin N → ℝ) (sup sub : Fin (N - 1) → ℝ)
    (i : Fin N) : tridiagMatrix diag sup sub i i = diag i := by
  simp [tridiagMatrix]

theorem tridiagMatrix_apply_sup {N : ℕ} (diag : Fin N → ℝ) (sup sub : Fin (N - 1) → ℝ)
    {i j : Fin N} (h : j.1 = i.1 + 1) :
    tridiagMatrix diag sup sub i j = sup ⟨i.1, by omega⟩ := by
  dsimp only [tridiagMatrix, Matrix.of_apply]
  split_ifs with h0
  · exfalso; subst h0; omega
  · rfl

theorem tridiagMatrix_apply_sub {N : ℕ} (diag : Fin N → ℝ) (sup sub : Fin (N - 1) → ℝ)
    {i j : Fin N} (h : i.1 = j.1 + 1) :
    tridiagMatrix diag sup sub i j = sub ⟨j.1, by omega⟩ := by
  dsimp only [tridiagMatrix, Matrix.of_apply]
  split_ifs with h0 h1
  · exfalso; subst h0; omega
  · exfalso; omega
  · rfl

theorem tridiagMatrix_apply_zero {N : ℕ} (diag : Fin N → ℝ) (sup sub : Fin (N - 1) → ℝ)
    {i j : Fin N} (h0 : i ≠ j) (h1 : j.1 ≠ i.1 + 1) (h2 : i.1 ≠ j.1 + 1) :
    tridiagMatrix diag sup sub i j = 0 := by
  dsimp only [tridiagMatrix, Matrix.of_apply]
  split_ifs <;> first | rfl | contradiction

private def symWeight {N : ℕ} (sup sub : Fin (N - 1) → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => if hk : k < N - 1 then symWeight sup sub k * (-sup ⟨k, hk⟩ / sub ⟨k, hk⟩) else 1

private lemma symWeight_pos {N : ℕ} {sup sub : Fin (N - 1) → ℝ}
    (hoff : ∀ k, sup k * sub k < 0) (k : ℕ) : 0 < symWeight sup sub k := by
  induction k with
  | zero => simp [symWeight]
  | succ k ih =>
    dsimp [symWeight]
    split_ifs with hk
    · have hlt := hoff ⟨k, hk⟩
      have hsub_ne : sub ⟨k, hk⟩ ≠ 0 := fun h0 ↦ by simp [h0] at hlt
      have hratio : 0 < -sup ⟨k, hk⟩ / sub ⟨k, hk⟩ := by
        rw [show -sup ⟨k, hk⟩ / sub ⟨k, hk⟩ = -(sup ⟨k, hk⟩ * sub ⟨k, hk⟩) / sub ⟨k, hk⟩ ^ 2 by
          field_simp]
        exact div_pos (neg_pos.mpr hlt) (sq_pos_of_ne_zero hsub_ne)
      exact mul_pos ih hratio
    · exact one_pos

private lemma symWeight_succ_mul_sub {N : ℕ} {sup sub : Fin (N - 1) → ℝ}
    (hoff : ∀ k, sup k * sub k < 0) (k : Fin (N - 1)) :
    symWeight sup sub (k.1 + 1) * sub k = -symWeight sup sub k.1 * sup k := by
  have hlt := hoff k
  have hsub_ne : sub k ≠ 0 := fun h0 ↦ by simp [h0] at hlt
  dsimp [symWeight]
  split_ifs with hk'
  · field_simp
  · exact False.elim (hk' k.2)

private lemma ofReal_normSq_eq (c : ℂ) : ((Complex.normSq c : ℝ) : ℂ) = star c * c := by
  rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']

private lemma re_eigenvalue_ge_of_le_diag_irreducible {N : ℕ} (hN : 1 ≤ N)
    {diag : Fin N → ℝ} {sup sub : Fin (N - 1) → ℝ} (hoff : ∀ k, sup k * sub k < 0)
    {mu : ℝ} (hmu : ∀ k, mu ≤ diag k) {z : ℂ} {v : Fin N → ℂ} (hv0 : v ≠ 0)
    (hv : (tridiagMatrix diag sup sub).map (algebraMap ℝ ℂ) *ᵥ v = z • v) :
    mu ≤ z.re := by
  let w : Fin N → ℝ := fun i ↦ symWeight sup sub i.1
  have hw_pos : ∀ i, 0 < w i := fun i ↦ symWeight_pos hoff i.1
  let M : Fin N → Fin N → ℝ := fun i j ↦ w i * tridiagMatrix diag sup sub i j
  have hM_sym : ∀ i j : Fin N, M i j + M j i = if i = j then 2 * w i * diag i else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [M]; ring
    · simp only [hij, ↓reduceIte]
      by_cases h1 : j.1 = i.1 + 1
      · simp only [M, tridiagMatrix_apply_sup _ _ _ h1, tridiagMatrix_apply_sub _ _ _ h1]
        have hrel := symWeight_succ_mul_sub hoff ⟨i.1, by omega⟩
        have hweq : w j = symWeight sup sub (i.1 + 1) := by dsimp [w]; rw [h1]
        rw [hweq]
        dsimp [w]
        linarith
      · by_cases h2 : i.1 = j.1 + 1
        · simp only [M, tridiagMatrix_apply_sub _ _ _ h2, tridiagMatrix_apply_sup _ _ _ h2]
          have hrel := symWeight_succ_mul_sub hoff ⟨j.1, by omega⟩
          have hweq : w i = symWeight sup sub (j.1 + 1) := by dsimp [w]; rw [h2]
          rw [hweq]
          dsimp [w]
          linarith
        · have hji : j ≠ i := fun h ↦ hij h.symm
          simp [M, tridiagMatrix_apply_zero _ _ _ hij h1 h2,
            tridiagMatrix_apply_zero _ _ _ hji h2 h1]
  let S : ℂ := ∑ i : Fin N, ∑ j : Fin N, ((M i j : ℝ) : ℂ) * (star (v i) * v j)
  have hS_lhs : S = z * ((∑ i : Fin N, w i * Complex.normSq (v i) : ℝ) : ℂ) := by
    have hsum : S = ∑ i : Fin N, (w i : ℂ) * star (v i) *
        (((tridiagMatrix diag sup sub).map (algebraMap ℝ ℂ) *ᵥ v) i) := by
      simp only [S, M, Matrix.mulVec, dotProduct, Matrix.map_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((w i * tridiagMatrix diag sup sub i j : ℝ) : ℂ) * (star (v i) * v j) =
        (w i : ℂ) * star (v i) * (((tridiagMatrix diag sup sub i j : ℝ) : ℂ) * v j)
      push_cast; ring
    rw [hsum, hv]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ofReal_normSq_eq]; ring
  have hS_re_lhs : S.re = z.re * (∑ i : Fin N, w i * Complex.normSq (v i)) := by
    rw [hS_lhs, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hS_add : S + star S = ((2 * ∑ i : Fin N, w i * diag i * Complex.normSq (v i) : ℝ) : ℂ) := by
    have hstar : star S = ∑ i : Fin N, ∑ j : Fin N, ((M j i : ℝ) : ℂ) * (star (v i) * v j) := by
      dsimp [S]
      simp only [map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hstar]
    simp only [S, ← Finset.sum_add_distrib]
    have hpair : ∑ i : Fin N, ∑ j : Fin N,
        (((M i j : ℝ) : ℂ) * (star (v i) * v j) + ((M j i : ℝ) : ℂ) * (star (v i) * v j)) =
        ∑ i : Fin N, ((2 * w i * diag i : ℝ) : ℂ) * (star (v i) * v i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrow : ∑ j : Fin N,
          (((M i j : ℝ) : ℂ) * (star (v i) * v j) + ((M j i : ℝ) : ℂ) * (star (v i) * v j)) =
          ∑ j : Fin N, if i = j then ((2 * w i * diag i : ℝ) : ℂ) * (star (v i) * v j) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hM := congrArg (fun r : ℝ ↦ (r : ℂ) * (star (v i) * v j)) (hM_sym i j)
        split_ifs with hij'
        · subst hij'; simp only [↓reduceIte] at hM; simpa [add_mul] using hM
        · simp only [hij', ↓reduceIte, Complex.ofReal_zero, zero_mul] at hM
          simpa [add_mul] using hM
      rw [hrow, Finset.sum_ite_eq Finset.univ i]
      simp
    rw [hpair]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ofReal_normSq_eq]; ring
  have hS_re_rhs : S.re = ∑ i : Fin N, w i * diag i * Complex.normSq (v i) := by
    have hre := congrArg Complex.re hS_add
    rw [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.ofReal_re] at hre
    linarith
  have hsum_pos : 0 < ∑ i : Fin N, w i * Complex.normSq (v i) := by
    have hne : ∃ i₀ : Fin N, v i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    have hterm_pos : 0 < w i₀ * Complex.normSq (v i₀) :=
      mul_pos (hw_pos i₀) (Complex.normSq_pos.mpr hi₀)
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ w i * Complex.normSq (v i) := fun i _ ↦
      mul_nonneg (hw_pos i).le (Complex.normSq_nonneg _)
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hnonneg (Finset.mem_univ i₀))
  have hineq : mu * (∑ i : Fin N, w i * Complex.normSq (v i)) ≤
      z.re * (∑ i : Fin N, w i * Complex.normSq (v i)) := by
    rw [← hS_re_lhs, hS_re_rhs, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnn : 0 ≤ w i * Complex.normSq (v i) :=
      mul_nonneg (hw_pos i).le (Complex.normSq_nonneg _)
    nlinarith [hmu i]
  exact le_of_mul_le_mul_right hineq hsum_pos

private lemma tridiagMatrix_split_sum {N m n : ℕ} (hm : m + n = N) (f : Fin N → ℂ) :
    ∑ j : Fin N, f j =
      (∑ j : Fin m, f ⟨j.1, by omega⟩) + ∑ j : Fin n, f ⟨m + j.1, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr hm), Fin.sum_univ_add]
  rfl

private lemma re_eigenvalue_ge_of_le_diag_aux :
    ∀ N : ℕ, 1 ≤ N →
      ∀ {diag : Fin N → ℝ} {sup sub : Fin (N - 1) → ℝ},
        (∀ k, sup k * sub k ≤ 0) →
        ∀ {mu : ℝ}, (∀ k, mu ≤ diag k) →
        ∀ {z : ℂ} {v : Fin N → ℂ}, v ≠ 0 →
          (tridiagMatrix diag sup sub).map (algebraMap ℝ ℂ) *ᵥ v = z • v →
          mu ≤ z.re := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN diag sup sub hoff mu hmu z v hv0 hv
    by_cases hsplit : ∃ k : Fin (N - 1), sup k * sub k = 0
    · obtain ⟨k, hk⟩ := hsplit
      let m : ℕ := k.1 + 1
      let n : ℕ := N - m
      have hm1 : 1 ≤ m := by omega
      have hmN : m < N := by omega
      have hn1 : 1 ≤ n := by omega
      have hnN : n < N := by omega
      have hmn : m + n = N := by omega
      let diag₁ : Fin m → ℝ := fun i ↦ diag ⟨i.1, by omega⟩
      let sup₁ : Fin (m - 1) → ℝ := fun i ↦ sup ⟨i.1, by omega⟩
      let sub₁ : Fin (m - 1) → ℝ := fun i ↦ sub ⟨i.1, by omega⟩
      let v₁ : Fin m → ℂ := fun i ↦ v ⟨i.1, by omega⟩
      let diag₂ : Fin n → ℝ := fun i ↦ diag ⟨m + i.1, by omega⟩
      let sup₂ : Fin (n - 1) → ℝ := fun i ↦ sup ⟨m + i.1, by omega⟩
      let sub₂ : Fin (n - 1) → ℝ := fun i ↦ sub ⟨m + i.1, by omega⟩
      let v₂ : Fin n → ℂ := fun i ↦ v ⟨m + i.1, by omega⟩
      have htop_eig : (sup k = 0 ∨ v₂ = 0) →
          (tridiagMatrix diag₁ sup₁ sub₁).map (algebraMap ℝ ℂ) *ᵥ v₁ = z • v₁ := by
        intro hcond
        ext i
        have hrow := congrFun hv ⟨i.1, by omega⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply,
          smul_eq_mul] at hrow ⊢
        rw [tridiagMatrix_split_sum hmn] at hrow
        have hcross : ∑ j : Fin n,
            (algebraMap ℝ ℂ) (tridiagMatrix diag sup sub ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩) *
              v ⟨m + j.1, by omega⟩ = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rcases hcond with hsup | hv2
          · by_cases h1 : m + j.1 = i.1 + 1
            · have hik : i.1 = k.1 := by omega
              change ((tridiagMatrix diag sup sub ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩ : ℝ) : ℂ) *
                v ⟨m + j.1, by omega⟩ = 0
              rw [tridiagMatrix_apply_sup _ _ _ h1]
              have hkeq : (⟨i.1, by omega⟩ : Fin (N - 1)) = k := Fin.ext hik
              rw [hkeq, hsup]; simp
            · have hne : (⟨i.1, by omega⟩ : Fin N) ≠ ⟨m + j.1, by omega⟩ :=
                fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
              have h2 : i.1 ≠ (m + j.1) + 1 := by omega
              change ((tridiagMatrix diag sup sub ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩ : ℝ) : ℂ) *
                v ⟨m + j.1, by omega⟩ = 0
              rw [tridiagMatrix_apply_zero _ _ _ hne h1 h2]; simp
          · have hvj : v ⟨m + j.1, by omega⟩ = 0 := congrFun hv2 j
            rw [hvj, mul_zero]
        rw [hcross, add_zero] at hrow
        convert hrow using 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2
        dsimp only [diag₁, sup₁, sub₁, tridiagMatrix, Matrix.of_apply]
        split_ifs <;> first | rfl | (exfalso; simp only [Fin.ext_iff] at *; omega)
      have hbot_eig : (sub k = 0 ∨ v₁ = 0) →
          (tridiagMatrix diag₂ sup₂ sub₂).map (algebraMap ℝ ℂ) *ᵥ v₂ = z • v₂ := by
        intro hcond
        ext i
        have hrow := congrFun hv ⟨m + i.1, by omega⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply,
          smul_eq_mul] at hrow ⊢
        rw [tridiagMatrix_split_sum hmn] at hrow
        have hcross : ∑ j : Fin m,
            (algebraMap ℝ ℂ) (tridiagMatrix diag sup sub ⟨m + i.1, by omega⟩ ⟨j.1, by omega⟩) *
              v ⟨j.1, by omega⟩ = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rcases hcond with hsub | hv1
          · by_cases h2 : m + i.1 = j.1 + 1
            · have hjk : j.1 = k.1 := by omega
              change ((tridiagMatrix diag sup sub ⟨m + i.1, by omega⟩ ⟨j.1, by omega⟩ : ℝ) : ℂ) *
                v ⟨j.1, by omega⟩ = 0
              rw [tridiagMatrix_apply_sub _ _ _ h2]
              have hkeq : (⟨j.1, by omega⟩ : Fin (N - 1)) = k := Fin.ext hjk
              rw [hkeq, hsub]; simp
            · have hne : (⟨m + i.1, by omega⟩ : Fin N) ≠ ⟨j.1, by omega⟩ :=
                fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
              have h1 : j.1 ≠ (m + i.1) + 1 := by omega
              change ((tridiagMatrix diag sup sub ⟨m + i.1, by omega⟩ ⟨j.1, by omega⟩ : ℝ) : ℂ) *
                v ⟨j.1, by omega⟩ = 0
              rw [tridiagMatrix_apply_zero _ _ _ hne h1 h2]; simp
          · have hvj : v ⟨j.1, by omega⟩ = 0 := congrFun hv1 j
            rw [hvj, mul_zero]
        rw [hcross, zero_add] at hrow
        convert hrow using 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2
        dsimp only [diag₂, sup₂, sub₂, tridiagMatrix, Matrix.of_apply]
        split_ifs <;> first | rfl | (exfalso; simp only [Fin.ext_iff] at *; omega)
      have hv_ne : v₁ ≠ 0 ∨ v₂ ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hv0
        ext j
        by_cases hj : j.1 < m
        · exact congrFun hboth.1 ⟨j.1, hj⟩
        · have := congrFun hboth.2 ⟨j.1 - m, by omega⟩
          simpa [v₂, show m + (j.1 - m) = j.1 by omega] using this
      rcases mul_eq_zero.mp hk with hsup | hsub
      · by_cases hv1 : v₁ = 0
        · have hv2 : v₂ ≠ 0 := hv_ne.resolve_left (not_not.mpr hv1)
          exact ih n hnN hn1 (fun j ↦ hoff _) (fun j ↦ hmu _) hv2 (hbot_eig (Or.inr hv1))
        · exact ih m hmN hm1 (fun j ↦ hoff _) (fun j ↦ hmu _) hv1 (htop_eig (Or.inl hsup))
      · by_cases hv2 : v₂ = 0
        · have hv1 : v₁ ≠ 0 := hv_ne.resolve_right (not_not.mpr hv2)
          exact ih m hmN hm1 (fun j ↦ hoff _) (fun j ↦ hmu _) hv1 (htop_eig (Or.inr hv2))
        · exact ih n hnN hn1 (fun j ↦ hoff _) (fun j ↦ hmu _) hv2 (hbot_eig (Or.inl hsub))
    · push Not at hsplit
      exact re_eigenvalue_ge_of_le_diag_irreducible hN
        (fun k ↦ lt_of_le_of_ne (hoff k) (hsplit k)) hmu hv0 hv

/-- Every complex eigenvalue of a real tridiagonal matrix with `sup k * sub k ≤ 0` has real part
at least any lower bound `mu` on its diagonal entries. -/
theorem re_eigenvalue_ge_of_le_diag {N : ℕ} (hN : 1 ≤ N)
    {diag : Fin N → ℝ} {sup sub : Fin (N - 1) → ℝ}
    (hoff : ∀ k, sup k * sub k ≤ 0) {mu : ℝ} (hmu : ∀ k, mu ≤ diag k)
    {z : ℂ} {v : Fin N → ℂ} (hv0 : v ≠ 0)
    (hv : (tridiagMatrix diag sup sub).map (algebraMap ℝ ℂ) *ᵥ v = z • v) :
    mu ≤ z.re :=
  re_eigenvalue_ge_of_le_diag_aux N hN hoff hmu hv0 hv

/-- Every complex eigenvalue of a real tridiagonal matrix with `sup k * sub k ≤ 0` has real part
at least the minimum of its diagonal entries. -/
theorem re_eigenvalue_ge_min_diag {N : ℕ} (hN : 1 ≤ N)
    {diag : Fin N → ℝ} {sup sub : Fin (N - 1) → ℝ}
    (hoff : ∀ k, sup k * sub k ≤ 0) {z : ℂ} {v : Fin N → ℂ} (hv0 : v ≠ 0)
    (hv : (tridiagMatrix diag sup sub).map (algebraMap ℝ ℂ) *ᵥ v = z • v) :
    Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ diag ≤ z.re :=
  re_eigenvalue_ge_of_le_diag hN hoff
    (fun k ↦ Finset.inf'_le diag (Finset.mem_univ k)) hv0 hv

/-- A real tridiagonal matrix with positive diagonal entries and `sup k * sub k ≤ 0` has no
eigenvalues in `openSectorRegion mu delta` for `0 < delta ≤ (π / 2) * (∑ k, (diag k)⁻¹)⁻¹` and
`mu := min_k diag k`. -/
theorem tridiag_no_eigenvalue_in_sector {N : ℕ} (hN : 1 ≤ N)
    {diag : Fin N → ℝ} {sup sub : Fin (N - 1) → ℝ}
    (hdiag : ∀ k, 0 < diag k) (hoff : ∀ k, sup k * sub k ≤ 0)
    {delta : ℝ} (hdelta : 0 < delta ∧ delta ≤ Real.pi / 2 * (∑ k : Fin N, (diag k)⁻¹)⁻¹)
    {z : ℂ}
    (hz : z ∈ openSectorRegion (Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ diag) delta) :
    ¬ ∃ v : Fin N → ℂ, v ≠ 0 ∧ (tridiagMatrix diag sup sub).map (algebraMap ℝ ℂ) *ᵥ v = z • v := by
  rintro ⟨v, hv0, hv⟩
  have hge := re_eigenvalue_ge_min_diag hN hoff hv0 hv
  have hmu_pos : 0 < Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ diag :=
    (Finset.lt_inf'_iff _).mpr fun k _ ↦ hdiag k
  have hsub_le : 1 - z.re / Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ diag ≤ 0 := by
    linarith [(one_le_div hmu_pos).mpr hge]
  have hmul_le : delta * (1 - z.re / Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ diag) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hdelta.1.le hsub_le
  exact not_lt.mpr (abs_nonneg z.im) ((mem_openSectorRegion_iff.mp hz).2.trans_le hmul_le)

/-- Counterexample to the intermediate claim that `z ↦ diag k - z` maps the entire open sector
`openSectorRegion μ δ` into `{w : ℂ | 0 < w.re ∧ |w.im| < (δ / diag k) * w.re}`: for the
diagonal `2 × 2` real tridiagonal matrix with diagonal `![1, 4]` and `δ = 4 / 5`, the point
`z = -4 + 3i` belongs to `openSectorRegion 1 (4 / 5)`, yet `(4 : ℂ) - z` violates
`|(4 - z).im| < ((4 / 5) / 4) * (4 - z).re`. -/
theorem tridiag_sector_map_counterexample :
    let diag : Fin 2 → ℝ := ![1, 4]
    let sup : Fin 1 → ℝ := ![0]
    let sub : Fin 1 → ℝ := ![0]
    (∀ k, 0 < diag k) ∧ (∀ k, sup k * sub k ≤ 0) ∧
      (0 < (4 : ℝ) / 5 ∧ (4 : ℝ) / 5 ≤ Real.pi / 2 * (∑ k : Fin 2, (diag k)⁻¹)⁻¹) ∧
      ∃ z ∈ openSectorRegion (Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ diag) (4 / 5),
        ¬ (0 < ((diag 1 : ℂ) - z).re ∧
          |((diag 1 : ℂ) - z).im| < ((4 / 5) / diag 1) * ((diag 1 : ℂ) - z).re) := by
  let diag : Fin 2 → ℝ := ![1, 4]
  let sup : Fin 1 → ℝ := ![0]
  let sub : Fin 1 → ℝ := ![0]
  have hdiag : ∀ k, 0 < diag k := fun k ↦ by fin_cases k <;> norm_num [diag]
  have hoff : ∀ k, sup k * sub k ≤ 0 := fun k ↦ by fin_cases k; norm_num [sup, sub]
  have hsum : ∑ k : Fin 2, (diag k)⁻¹ = 5 / 4 := by
    rw [Fin.sum_univ_two]; norm_num [diag]
  have hinf : Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ diag = 1 := by
    refine le_antisymm (Finset.inf'_le diag (Finset.mem_univ 0)) ?_
    exact Finset.le_inf' ⟨0, Finset.mem_univ _⟩ _ fun k _ ↦ by fin_cases k <;> norm_num [diag]
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hdelta : 0 < (4 : ℝ) / 5 ∧
      (4 : ℝ) / 5 ≤ Real.pi / 2 * (∑ k : Fin 2, (diag k)⁻¹)⁻¹ := by
    refine ⟨by norm_num, ?_⟩
    rw [hsum]
    linarith
  refine ⟨hdiag, hoff, hdelta, ?_⟩
  let z : ℂ := -4 + 3 * Complex.I
  refine ⟨z, ?_, ?_⟩
  · change z ∈ openSectorRegion (Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ diag) (4 / 5)
    rw [hinf, mem_openSectorRegion_iff]
    have hre : z.re = -4 := by simp [z]
    have him : z.im = 3 := by simp [z]
    rw [hre, him]
    norm_num
  · rintro ⟨_, hbad⟩
    change |((diag 1 : ℂ) - z).im| < ((4 / 5) / diag 1) * ((diag 1 : ℂ) - z).re at hbad
    have hd1 : diag 1 = 4 := rfl
    have hre : ((4 : ℂ) - z).re = 8 := by simp [z]; norm_num
    have him : ((4 : ℂ) - z).im = -3 := by simp [z]
    rw [hd1, show ((4 : ℝ) : ℂ) = (4 : ℂ) by norm_num] at hbad
    rw [hre, him] at hbad
    norm_num at hbad

/-- Sharp repair of the intermediate sector-inclusion claim on the right half-plane `0 ≤ z.re`:
if `z ∈ openSectorRegion μ δ` and `0 ≤ z.re`, then `(diag k : ℂ) - z` lies in the open sector
`{w : ℂ | 0 < w.re ∧ |w.im| < (δ / diag k) * w.re}`. -/
theorem tridiag_sector_map_of_re_nonneg {N : ℕ} (hN : 1 ≤ N)
    {diag : Fin N → ℝ} (hdiag : ∀ k, 0 < diag k)
    {delta : ℝ} (hdelta : 0 < delta)
    {z : ℂ} (hz_re : 0 ≤ z.re)
    (hz : z ∈ openSectorRegion (Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ diag) delta)
    (k : Fin N) :
    0 < ((diag k : ℂ) - z).re ∧
      |((diag k : ℂ) - z).im| < (delta / diag k) * ((diag k : ℂ) - z).re := by
  let mu := Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ diag
  have hmu_pos : 0 < mu := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hdiag j
  have hmu_le : mu ≤ diag k := Finset.inf'_le diag (Finset.mem_univ k)
  have hz_re_lt : z.re < mu := (mem_openSectorRegion_iff.mp hz).1
  have hz_im_lt : |z.im| < delta * (1 - z.re / mu) := (mem_openSectorRegion_iff.mp hz).2
  have hre_pos : 0 < ((diag k : ℂ) - z).re := by simp; linarith
  have hslope : 1 - z.re / mu ≤ (diag k - z.re) / diag k := by
    have hdiv : z.re / diag k ≤ z.re / mu := div_le_div_of_nonneg_left hz_re hmu_pos hmu_le
    rw [show (diag k - z.re) / diag k = 1 - z.re / diag k by field_simp [(hdiag k).ne']]
    linarith
  refine ⟨hre_pos, ?_⟩
  have him : |((diag k : ℂ) - z).im| = |z.im| := by simp [abs_neg]
  rw [him]
  calc |z.im| < delta * (1 - z.re / mu) := hz_im_lt
    _ ≤ delta * ((diag k - z.re) / diag k) := mul_le_mul_of_nonneg_left hslope hdelta.le
    _ = (delta / diag k) * ((diag k : ℂ) - z).re := by simp; ring

/-! ## 2. Infinite Ince Matrix and Principal Minors -/

/-- Coordinatewise action of the infinite tridiagonal Ince matrix $\mathcal{I}(a)$ on a sequence
`c : ℕ → ℂ` (with 0-based index `n` corresponding to 1-based index `k = n + 1`). -/
@[expose]
def inceAction (a : ℝ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  match n with
  | 0 => c 0 + ((2 * a : ℝ) : ℂ) * c 1
  | m + 1 =>
      (-(((m + 1 : ℝ) * a : ℝ) : ℂ)) * c m +
        ((((m + 2 : ℝ) ^ 2 : ℝ) : ℂ)) * c (m + 1) +
        ((((m + 3 : ℝ) * a : ℝ) : ℂ)) * c (m + 2)

@[simp]
theorem inceAction_zero (a : ℝ) (c : ℕ → ℂ) :
    inceAction a c 0 = c 0 + ((2 * a : ℝ) : ℂ) * c 1 :=
  rfl

@[simp]
theorem inceAction_succ (a : ℝ) (c : ℕ → ℂ) (m : ℕ) :
    inceAction a c (m + 1) =
      (-(((m + 1 : ℝ) * a : ℝ) : ℂ)) * c m +
        ((((m + 2 : ℝ) ^ 2 : ℝ) : ℂ)) * c (m + 1) +
        ((((m + 3 : ℝ) * a : ℝ) : ℂ)) * c (m + 2) :=
  rfl

/-- The $N$-th principal minor $\mathcal{I}_N(a)$ of the infinite Ince matrix $\mathcal{I}(a)$. -/
@[expose]
def inceFiniteMatrix (a : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  tridiagMatrix
    (fun k : Fin N ↦ (k.1 + 1 : ℝ) ^ 2)
    (fun k : Fin (N - 1) ↦ (k.1 + 2 : ℝ) * a)
    (fun k : Fin (N - 1) ↦ -((k.1 + 1 : ℝ) * a))

theorem inceFiniteMatrix_def (a : ℝ) (N : ℕ) :
    inceFiniteMatrix a N =
      tridiagMatrix
        (fun k : Fin N ↦ (k.1 + 1 : ℝ) ^ 2)
        (fun k : Fin (N - 1) ↦ (k.1 + 2 : ℝ) * a)
        (fun k : Fin (N - 1) ↦ -((k.1 + 1 : ℝ) * a)) :=
  rfl

private lemma inceFiniteMatrix_off_nonpos (a : ℝ) (N : ℕ) (k : Fin (N - 1)) :
    ((k.1 + 2 : ℝ) * a) * (-((k.1 + 1 : ℝ) * a)) ≤ 0 := by
  have h1 : (0 : ℝ) ≤ (k.1 + 2 : ℝ) * (k.1 + 1 : ℝ) * a ^ 2 := by positivity
  linarith

private lemma inceFiniteMatrix_min_diag (N : ℕ) (hN : 1 ≤ N) :
    Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun k : Fin N ↦ (k.1 + 1 : ℝ) ^ 2) = 1 := by
  refine le_antisymm ?_ ?_
  · refine (Finset.inf'_le (fun k : Fin N ↦ (k.1 + 1 : ℝ) ^ 2)
      (Finset.mem_univ ⟨0, hN⟩)).trans_eq ?_
    norm_num
  · refine Finset.le_inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ _ fun k _ ↦ ?_
    have hk : (1 : ℝ) ≤ k.1 + 1 := by exact_mod_cast Nat.succ_pos k.1
    nlinarith

/-- For `N ≥ 1`, every complex eigenvalue of $\mathcal{I}_N(a)$ has real part at least `1`. -/
theorem inceFiniteMatrix_eigenvalue_re_ge_one {a : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {E : ℂ} {v : Fin N → ℂ} (hv0 : v ≠ 0)
    (hv : (inceFiniteMatrix a N).map (algebraMap ℝ ℂ) *ᵥ v = E • v) :
    1 ≤ E.re := by
  have hmin := inceFiniteMatrix_min_diag N hN
  rw [← hmin]
  exact re_eigenvalue_ge_min_diag hN (inceFiniteMatrix_off_nonpos a N) hv0 hv

/-- For `N ≥ 1`, $\mathcal{I}_N(a)$ has no eigenvalues in `openSectorRegion 1 (3 / Real.pi)`. -/
theorem inceFiniteMatrix_no_eigenvalue_in_sector {a : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {E : ℂ} (hE : E ∈ openSectorRegion 1 (3 / Real.pi)) :
    ¬ ∃ v : Fin N → ℂ, v ≠ 0 ∧ (inceFiniteMatrix a N).map (algebraMap ℝ ℂ) *ᵥ v = E • v := by
  have hdiag : ∀ k : Fin N, (0 : ℝ) < (k.1 + 1 : ℝ) ^ 2 := fun k ↦ by positivity
  have hsum_pos : 0 < ∑ k : Fin N, ((k.1 + 1 : ℝ) ^ 2)⁻¹ :=
    Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hdiag k)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hsum_le : ∑ k : Fin N, ((k.1 + 1 : ℝ) ^ 2)⁻¹ ≤ Real.pi ^ 2 / 6 := by
    have heq : ∑ k : Fin N, ((k.1 + 1 : ℝ) ^ 2)⁻¹ =
        ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (n : ℝ) ^ 2 := by
      rw [Finset.sum_range_succ',
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)⁻¹) N]
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero, add_zero]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [one_div, Nat.cast_add, Nat.cast_one]
    rw [heq]
    exact hasSum_zeta_two.summable.sum_le_tsum (Finset.range (N + 1))
      (fun n _ ↦ by positivity) |>.trans_eq hasSum_zeta_two.tsum_eq
  have hdelta_pos : 0 < 3 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have hdelta_le : 3 / Real.pi ≤ Real.pi / 2 * (∑ k : Fin N, ((k.1 + 1 : ℝ) ^ 2)⁻¹)⁻¹ := by
    have hinv : (Real.pi ^ 2 / 6)⁻¹ ≤ (∑ k : Fin N, ((k.1 + 1 : ℝ) ^ 2)⁻¹)⁻¹ :=
      inv_anti₀ hsum_pos hsum_le
    have hpi_eq : 3 / Real.pi = Real.pi / 2 * (Real.pi ^ 2 / 6)⁻¹ := by
      field_simp [Real.pi_ne_zero]
      ring
    rw [hpi_eq]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  rw [← inceFiniteMatrix_min_diag N hN] at hE
  exact tridiag_no_eigenvalue_in_sector hN hdiag (inceFiniteMatrix_off_nonpos a N)
    ⟨hdelta_pos, hdelta_le⟩ hE

/-! ## 3. Spectral Approximation of the Infinite Ince Matrix -/

private abbrev l2C := lp (fun _ : ℕ ↦ ℂ) 2

private lemma two_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private lemma memℓp_of_finset_bound {f : ℕ → ℂ} {C : ℝ}
    (hf : ∀ s : Finset ℕ, ∑ n ∈ s, ‖f n‖ ^ (2 : ℝ) ≤ C) : Memℓp f 2 := by
  refine memℓp_gen' (p := 2) (C := C) ?_
  simpa only [two_toReal] using hf

private lemma lp_norm_le_of_finset_bound {f : l2C} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ s : Finset ℕ, ∑ n ∈ s, ‖f n‖ ^ (2 : ℝ) ≤ C ^ (2 : ℝ)) : ‖f‖ ≤ C :=
  lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) hC (by simpa only [two_toReal] using hf)

private lemma lp_weighted_finset_le {C : ℝ} (hC : 0 ≤ C) (x : l2C) (s : Finset ℕ)
    (f : ℕ → ℂ) (g : ℕ → ℕ) (hg : Set.InjOn g s) (hf : ∀ n ∈ s, ‖f n‖ ≤ C * ‖x (g n)‖) :
    ∑ n ∈ s, ‖f n‖ ^ (2 : ℝ) ≤ (C * ‖x‖) ^ (2 : ℝ) := by
  calc ∑ n ∈ s, ‖f n‖ ^ (2 : ℝ)
      ≤ ∑ n ∈ s, (C * ‖x (g n)‖) ^ (2 : ℝ) := by
        refine Finset.sum_le_sum fun n hn ↦
          Real.rpow_le_rpow (norm_nonneg _) (hf n hn) (by norm_num)
    _ = C ^ (2 : ℝ) * ∑ n ∈ s, ‖x (g n)‖ ^ (2 : ℝ) := by
        simp_rw [Real.mul_rpow hC (norm_nonneg _), Finset.mul_sum]
    _ = C ^ (2 : ℝ) * ∑ m ∈ s.image g, ‖x m‖ ^ (2 : ℝ) := by rw [Finset.sum_image hg]
    _ ≤ C ^ (2 : ℝ) * ‖x‖ ^ (2 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa only [two_toReal] using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x (s.image g)
    _ = (C * ‖x‖) ^ (2 : ℝ) := (Real.mul_rpow hC (norm_nonneg x)).symm

private def diagCLM (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) :
    l2C →L[ℂ] l2C :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ d n * x n, memℓp_of_finset_bound fun s ↦
        lp_weighted_finset_le hC x s (fun n ↦ d n * x n) id (fun _ _ _ _ h ↦ h)
          fun n _ ↦ (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hd n) (norm_nonneg _))⟩
      map_add' := fun x y ↦ by ext n; exact mul_add (d n) (x n) (y n)
      map_smul' := fun c x ↦ by ext n; change d n * (c * x n) = c * (d n * x n); ring }
    C fun x ↦ lp_norm_le_of_finset_bound (mul_nonneg hC (norm_nonneg x)) fun s ↦
      lp_weighted_finset_le hC x s (fun n ↦ d n * x n) id (fun _ _ _ _ h ↦ h)
        fun n _ ↦ (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hd n) (norm_nonneg _))

@[simp]
private lemma diagCLM_apply (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C)
    (x : l2C) (n : ℕ) : (diagCLM d hC hd x) n = d n * x n :=
  rfl

private lemma diagCLM_norm_le (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) :
    ‖diagCLM d hC hd‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

private def upperShiftCLM (u : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hu : ∀ n, ‖u n‖ ≤ C) :
    l2C →L[ℂ] l2C :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ u n * x (n + 1), memℓp_of_finset_bound fun s ↦
        lp_weighted_finset_le hC x s (fun n ↦ u n * x (n + 1)) Nat.succ
          (fun _ _ _ _ h ↦ Nat.succ.inj h)
          fun n _ ↦ (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hu n) (norm_nonneg _))⟩
      map_add' := fun x y ↦ by ext n; exact mul_add (u n) (x (n + 1)) (y (n + 1))
      map_smul' := fun c x ↦ by ext n; change u n * (c * x (n + 1)) = c * (u n * x (n + 1)); ring }
    C fun x ↦ lp_norm_le_of_finset_bound (mul_nonneg hC (norm_nonneg x)) fun s ↦
      lp_weighted_finset_le hC x s (fun n ↦ u n * x (n + 1)) Nat.succ
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        fun n _ ↦ (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hu n) (norm_nonneg _))

@[simp]
private lemma upperShiftCLM_apply (u : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hu : ∀ n, ‖u n‖ ≤ C)
    (x : l2C) (n : ℕ) : (upperShiftCLM u hC hu x) n = u n * x (n + 1) :=
  rfl

private lemma upperShiftCLM_norm_le (u : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hu : ∀ n, ‖u n‖ ≤ C) :
    ‖upperShiftCLM u hC hu‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

private lemma lowerShift_finset_bound (l : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hl : ∀ n, ‖l n‖ ≤ C)
    (x : l2C) (s : Finset ℕ) :
    ∑ n ∈ s, ‖if n = 0 then (0 : ℂ) else l (n - 1) * x (n - 1)‖ ^ (2 : ℝ) ≤
      (C * ‖x‖) ^ (2 : ℝ) := by
  have hinj : Set.InjOn (fun n : ℕ ↦ n - 1) (s.filter (· ≠ 0)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    have ha0 : a ≠ 0 := ha.2
    have hb0 : b ≠ 0 := hb.2
    dsimp only at hab
    omega
  have hfilter : ∑ n ∈ s, ‖if n = 0 then (0 : ℂ) else l (n - 1) * x (n - 1)‖ ^ (2 : ℝ) =
      ∑ n ∈ s.filter (· ≠ 0), ‖l (n - 1) * x (n - 1)‖ ^ (2 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases h0 : n = 0 <;> simp [h0]
  rw [hfilter]
  exact lp_weighted_finset_le hC x (s.filter (· ≠ 0)) (fun n ↦ l (n - 1) * x (n - 1))
    (fun n ↦ n - 1) hinj
    fun n _ ↦ (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hl (n - 1)) (norm_nonneg _))

private def lowerShiftCLM (l : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hl : ∀ n, ‖l n‖ ≤ C) :
    l2C →L[ℂ] l2C :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ if n = 0 then 0 else l (n - 1) * x (n - 1),
        memℓp_of_finset_bound fun s ↦ lowerShift_finset_bound l hC hl x s⟩
      map_add' := fun x y ↦ by
        ext n
        change (if n = 0 then (0 : ℂ) else l (n - 1) * (x (n - 1) + y (n - 1))) =
          (if n = 0 then (0 : ℂ) else l (n - 1) * x (n - 1)) +
            (if n = 0 then (0 : ℂ) else l (n - 1) * y (n - 1))
        split_ifs <;> simp [mul_add]
      map_smul' := fun c x ↦ by
        ext n
        change (if n = 0 then (0 : ℂ) else l (n - 1) * (c * x (n - 1))) =
          c * (if n = 0 then (0 : ℂ) else l (n - 1) * x (n - 1))
        split_ifs <;> simp; ring }
    C fun x ↦ lp_norm_le_of_finset_bound (mul_nonneg hC (norm_nonneg x)) fun s ↦
      lowerShift_finset_bound l hC hl x s

@[simp]
private lemma lowerShiftCLM_apply_zero (l : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hl : ∀ n, ‖l n‖ ≤ C)
    (x : l2C) : (lowerShiftCLM l hC hl x) 0 = 0 :=
  rfl

@[simp]
private lemma lowerShiftCLM_apply_succ (l : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hl : ∀ n, ‖l n‖ ≤ C)
    (x : l2C) (n : ℕ) : (lowerShiftCLM l hC hl x) (n + 1) = l n * x n :=
  rfl

private lemma lowerShiftCLM_norm_le (l : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hl : ∀ n, ‖l n‖ ≤ C) :
    ‖lowerShiftCLM l hC hl‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

private lemma uCoef_bound (a α : ℝ) (hα : 16 * a ^ 2 + 1 ≤ α) (n : ℕ) :
    ‖(((n + 2 : ℝ) * a / ((n + 1 : ℝ) ^ 2 + α) : ℝ) : ℂ)‖ ≤ 1 / 4 := by
  have hα0 : 0 < α := by linarith [sq_nonneg a]
  have hden : 0 < (n + 1 : ℝ) ^ 2 + α := by positivity
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hden, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < n + 2), div_le_iff₀ hden]
  have hsq : 0 ≤ ((n + 1 : ℝ) - 4 * |a|) ^ 2 := sq_nonneg _
  have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
  have hmul : (n + 2 : ℝ) * |a| ≤ 2 * (n + 1 : ℝ) * |a| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg a)
  nlinarith

private lemma lCoef_bound (a α : ℝ) (hα : 16 * a ^ 2 + 1 ≤ α) (n : ℕ) :
    ‖((-((n + 1 : ℝ) * a) / ((n + 2 : ℝ) ^ 2 + α) : ℝ) : ℂ)‖ ≤ 1 / 8 := by
  have hα0 : 0 < α := by linarith [sq_nonneg a]
  have hden : 0 < (n + 2 : ℝ) ^ 2 + α := by positivity
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hden, abs_neg, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < n + 1), div_le_iff₀ hden]
  have hsq : 0 ≤ ((n + 2 : ℝ) - 4 * |a|) ^ 2 := sq_nonneg _
  have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
  have hmul : (n + 1 : ℝ) * |a| ≤ (n + 2 : ℝ) * |a| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg a)
  nlinarith

private lemma rDiag_bound (α : ℝ) (hα : 1 ≤ α) (n : ℕ) :
    ‖((((n + 1 : ℝ) ^ 2 + α)⁻¹ : ℝ) : ℂ)‖ ≤ 1 / 2 := by
  have hn1 : (1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_pos n
  have hden : 2 ≤ (n + 1 : ℝ) ^ 2 + α := by nlinarith
  rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith)]
  exact (inv_anti₀ (by norm_num) hden).trans (by norm_num)

private lemma uCoef_tail_bound (a α : ℝ) (hα : 1 ≤ α) {N n : ℕ} (hN : 1 ≤ N) (hn : N ≤ n + 1) :
    ‖(((n + 2 : ℝ) * a / ((n + 1 : ℝ) ^ 2 + α) : ℝ) : ℂ)‖ ≤ 2 * |a| / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hn1 : (N : ℝ) ≤ n + 1 := by exact_mod_cast hn
  have hden : 0 < (n + 1 : ℝ) ^ 2 + α := by positivity
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < n + 2), abs_of_pos hden]
  have h1 : (n + 2 : ℝ) * |a| ≤ 2 * (n + 1 : ℝ) * |a| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg a)
  have h2 : (n + 1 : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ 2 + α := by linarith
  calc (n + 2 : ℝ) * |a| / ((n + 1 : ℝ) ^ 2 + α)
      ≤ (2 * (n + 1 : ℝ) * |a|) / (n + 1 : ℝ) ^ 2 :=
        div_le_div₀ (by positivity) h1 (by positivity) h2
    _ = 2 * |a| / (n + 1 : ℝ) := by field_simp
    _ ≤ 2 * |a| / (N : ℝ) := div_le_div_of_nonneg_left (by positivity) hN_pos hn1

private lemma lCoef_tail_bound (a α : ℝ) (hα : 1 ≤ α) {N m : ℕ} (hN : 1 ≤ N) (hm : N ≤ m + 2) :
    ‖((-((m + 1 : ℝ) * a) / ((m + 2 : ℝ) ^ 2 + α) : ℝ) : ℂ)‖ ≤ |a| / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hm2 : (N : ℝ) ≤ m + 2 := by exact_mod_cast hm
  have hden : 0 < (m + 2 : ℝ) ^ 2 + α := by positivity
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < m + 1), abs_of_pos hden]
  have h1 : (m + 1 : ℝ) * |a| ≤ (m + 2 : ℝ) * |a| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg a)
  have h2 : (m + 2 : ℝ) ^ 2 ≤ (m + 2 : ℝ) ^ 2 + α := by linarith
  calc (m + 1 : ℝ) * |a| / ((m + 2 : ℝ) ^ 2 + α)
      ≤ ((m + 2 : ℝ) * |a|) / (m + 2 : ℝ) ^ 2 :=
        div_le_div₀ (by positivity) h1 (by positivity) h2
    _ = |a| / (m + 2 : ℝ) := by field_simp
    _ ≤ |a| / (N : ℝ) := div_le_div_of_nonneg_left (abs_nonneg a) hN_pos hm2

private lemma isUnit_one_add_of_norm_le_half {B : l2C →L[ℂ] l2C} (hB : ‖B‖ ≤ 1 / 2) :
    IsUnit (1 + B) := by
  have hlt : ‖-B‖ < 1 := by rw [norm_neg]; linarith
  simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hlt

private lemma norm_inv_one_add_le_two {B : l2C →L[ℂ] l2C} (hB : ‖B‖ ≤ 1 / 2)
    (hu : IsUnit (1 + B)) : ‖(↑(hu.unit⁻¹) : l2C →L[ℂ] l2C)‖ ≤ 2 := by
  set U : l2C →L[ℂ] l2C := ↑(hu.unit⁻¹)
  have hmul : (1 + B) * U = 1 := hu.mul_val_inv
  rw [add_mul, one_mul] at hmul
  have hU : U = 1 - B * U := eq_sub_of_add_eq hmul
  have hle : ‖U‖ ≤ ‖(1 : l2C →L[ℂ] l2C)‖ + (1 / 2) * ‖U‖ :=
    (congrArg norm hU).trans_le ((norm_sub_le _ _).trans
      (add_le_add le_rfl ((norm_mul_le B U).trans
        (mul_le_mul_of_nonneg_right hB (norm_nonneg U)))))
  have hone : ‖(1 : l2C →L[ℂ] l2C)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  linarith

private lemma isCompactOperator_proj (N : ℕ) :
    IsCompactOperator (diagCLM (fun n ↦ if n < N then (1 : ℂ) else 0) zero_le_one
      fun n ↦ by split_ifs <;> norm_num) := by
  let P := diagCLM (fun n ↦ if n < N then (1 : ℂ) else 0) zero_le_one
    fun n ↦ by split_ifs <;> norm_num
  have hrange : LinearMap.range P.toLinearMap ≤
      Submodule.span ℂ
        (Set.range fun i : Fin N ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ)) := by
    rintro _ ⟨x, rfl⟩
    have hsum : P x = ∑ i : Fin N, x i.1 • lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ) := by
      ext n
      rw [lp.coeFn_sum, Finset.sum_apply]
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single, Pi.single_apply]
      dsimp only [P]
      rw [diagCLM_apply]
      by_cases hn : n < N
      · rw [show (if n < N then (1 : ℂ) else 0) = 1 by split_ifs; rfl, one_mul,
          Finset.sum_eq_single ⟨n, hn⟩]
        · simp
        · intro j _ hj
          have hne : n ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
          simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · rw [show (if n < N then (1 : ℂ) else 0) = 0 by split_ifs; rfl, zero_mul]
        refine Eq.symm (Finset.sum_eq_zero fun j _ ↦ ?_)
        have hne : n ≠ j.1 := fun h ↦ hn (h ▸ j.2)
        simp [hne]
    change P x ∈ _
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfd_span : FiniteDimensional ℂ
      (Submodule.span ℂ
        (Set.range fun i : Fin N ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.1 (1 : ℂ))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hfd_range : FiniteDimensional ℂ (LinearMap.range P.toLinearMap) :=
    Submodule.finiteDimensional_of_le hrange
  exact LinearMap.HasFiniteRange.isCompactOperator
    ((Submodule.fg_iff_finiteDimensional _).mpr hfd_range)

private lemma isCollectivelyCompact_of_tendsto_of_isCompactOperator
    {A : ℕ → l2C →L[ℂ] l2C} {A₀ : l2C →L[ℂ] l2C}
    (hlim : Tendsto A atTop (𝓝 A₀)) (hA : ∀ n, IsCompactOperator (A n))
    (hA₀ : IsCompactOperator A₀) :
    ContinuousLinearMap.IsCollectivelyCompact (Set.range A) := by
  rw [ContinuousLinearMap.isCollectivelyCompact_iff, Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  obtain ⟨t₀, ht₀_fin, ht₀⟩ := Metric.totallyBounded_iff.mp
    ((isCompactOperator_iff_totallyBounded_image_closedBall (A₀ : l2C →ₗ[ℂ] l2C) one_pos).mp hA₀)
    (ε / 2) (half_pos hε)
  choose t ht_fin ht using fun n : ℕ ↦ Metric.totallyBounded_iff.mp
    ((isCompactOperator_iff_totallyBounded_image_closedBall (A n : l2C →ₗ[ℂ] l2C) one_pos).mp
      (hA n)) ε hε
  refine ⟨t₀ ∪ ⋃ n ∈ Finset.range M, t n,
    (ht₀_fin.union ((Finset.range M).finite_toSet.biUnion fun n _ ↦ ht_fin n)), fun y hy ↦ ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, x, hx, rfl⟩ := mem_iUnion₂.mp hy
  by_cases hn : n < M
  · obtain ⟨c, hc, hcb⟩ := mem_iUnion₂.mp (ht n ⟨x, hx, rfl⟩)
    exact mem_iUnion₂.mpr ⟨c, Or.inr (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, hc⟩), hcb⟩
  · obtain ⟨c, hc, hcb⟩ := mem_iUnion₂.mp (ht₀ ⟨x, hx, rfl⟩)
    have hnormx : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hdiff : dist (A n x) (A₀ x) < ε / 2 := by
      rw [dist_eq_norm]
      have hAn := hM n (not_lt.mp hn)
      rw [dist_eq_norm] at hAn
      calc ‖A n x - A₀ x‖ = ‖(A n - A₀) x‖ := rfl
        _ ≤ ‖A n - A₀‖ * ‖x‖ := (A n - A₀).le_opNorm x
        _ ≤ ‖A n - A₀‖ * 1 := mul_le_mul_of_nonneg_left hnormx (norm_nonneg _)
        _ < ε / 2 := by linarith
    refine mem_iUnion₂.mpr ⟨c, Or.inl hc, ?_⟩
    rw [Metric.mem_ball] at hcb ⊢
    exact (dist_triangle (A n x) (A₀ x) c).trans_lt ((add_lt_add hdiff hcb).trans_eq (add_halves ε))

private lemma inceAction_eq_of_support_lt {a : ℝ} {N : ℕ} {y : ℕ → ℂ}
    (hy : ∀ n, N ≤ n → y n = 0) (v : Fin N → ℂ) (hv : ∀ i : Fin N, v i = y i.1) (i : Fin N) :
    ((inceFiniteMatrix a N).map (algebraMap ℝ ℂ) *ᵥ v) i = inceAction a y i.1 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  have hsum_eq : ∑ j : Fin N, ((algebraMap ℝ ℂ) (inceFiniteMatrix a N i j)) * v j =
      ∑ j : Fin N, ((inceFiniteMatrix a N i j : ℝ) : ℂ) * y j.1 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hv j]; rfl
  rw [hsum_eq]
  rcases hi0 : i.1 with _ | m
  · have hdiag : ((inceFiniteMatrix a N i i : ℝ) : ℂ) * y i.1 = y 0 := by
      rw [inceFiniteMatrix_def, tridiagMatrix_apply_self, hi0]
      norm_num
    by_cases h1N : 1 < N
    · let j1 : Fin N := ⟨1, h1N⟩
      have hj1_ne : j1 ≠ i := fun h ↦ by have := congrArg Fin.val h; simp [j1, hi0] at this
      have hsplit : ∑ j : Fin N, ((inceFiniteMatrix a N i j : ℝ) : ℂ) * y j.1 =
          ((inceFiniteMatrix a N i i : ℝ) : ℂ) * y i.1 +
            ((inceFiniteMatrix a N i j1 : ℝ) : ℂ) * y j1.1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ _⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase i).erase j1,
            ((inceFiniteMatrix a N i j : ℝ) : ℂ) * y j.1 = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hji : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1.symm
          have hjj1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
          have h1 : j.1 ≠ i.1 + 1 := fun h ↦ hjj1 (Fin.ext (by simp [j1, hi0, h]))
          have h2 : i.1 ≠ j.1 + 1 := by omega
          rw [inceFiniteMatrix_def, tridiagMatrix_apply_zero _ _ _ hji h1 h2]; simp
        rw [hrest, add_zero]
      have hsup : ((inceFiniteMatrix a N i j1 : ℝ) : ℂ) * y j1.1 = ((2 * a : ℝ) : ℂ) * y 1 := by
        have hs : j1.1 = i.1 + 1 := by simp [j1, hi0]
        rw [inceFiniteMatrix_def, tridiagMatrix_apply_sup _ _ _ hs]
        dsimp [j1]; rw [hi0]; push_cast; ring
      rw [hsplit, hdiag, hsup, inceAction_zero]
    · have hy1 : y 1 = 0 := hy 1 (by omega)
      have hsing : ∑ j : Fin N, ((inceFiniteMatrix a N i j : ℝ) : ℂ) * y j.1 =
          ((inceFiniteMatrix a N i i : ℝ) : ℂ) * y i.1 := by
        refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)
        exfalso; apply hj; ext; omega
      rw [hsing, hdiag, inceAction_zero, hy1, mul_zero, add_zero]
  · let j0 : Fin N := ⟨m, by omega⟩
    have hj0_ne : j0 ≠ i := fun h ↦ by have := congrArg Fin.val h; simp [j0, hi0] at this
    have hdiag : ((inceFiniteMatrix a N i i : ℝ) : ℂ) * y i.1 =
        (((m + 2 : ℝ) ^ 2 : ℝ) : ℂ) * y (m + 1) := by
      rw [inceFiniteMatrix_def, tridiagMatrix_apply_self, hi0]
      push_cast; ring
    have hsub : ((inceFiniteMatrix a N i j0 : ℝ) : ℂ) * y j0.1 =
        (-(((m + 1 : ℝ) * a : ℝ) : ℂ)) * y m := by
      have hs : i.1 = j0.1 + 1 := by simp [j0, hi0]
      rw [inceFiniteMatrix_def, tridiagMatrix_apply_sub _ _ _ hs]
      simp [j0]
    by_cases hm2 : m + 2 < N
    · let j2 : Fin N := ⟨m + 2, hm2⟩
      have hj2_ne_i : j2 ≠ i := fun h ↦ by have := congrArg Fin.val h; simp [j2, hi0] at this
      have hj2_ne_j0 : j2 ≠ j0 := fun h ↦ by have := congrArg Fin.val h; simp [j2, j0] at this
      have hsplit : ∑ j : Fin N, ((inceFiniteMatrix a N i j : ℝ) : ℂ) * y j.1 =
          ((inceFiniteMatrix a N i j0 : ℝ) : ℂ) * y j0.1 +
            (((inceFiniteMatrix a N i i : ℝ) : ℂ) * y i.1 +
              ((inceFiniteMatrix a N i j2 : ℝ) : ℂ) * y j2.1) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0),
          ← Finset.add_sum_erase (Finset.univ.erase j0) _
            (Finset.mem_erase.mpr ⟨hj0_ne.symm, Finset.mem_univ _⟩),
          ← Finset.add_sum_erase ((Finset.univ.erase j0).erase i) _
            (Finset.mem_erase.mpr ⟨hj2_ne_i, Finset.mem_erase.mpr ⟨hj2_ne_j0, Finset.mem_univ _⟩⟩)]
        have hrest : ∑ j ∈ (((Finset.univ.erase j0).erase i).erase j2),
            ((inceFiniteMatrix a N i j : ℝ) : ℂ) * y j.1 = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjj2 : j ≠ j2 := (Finset.mem_erase.mp hj).1
          have hji : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1.symm
          have hjj0 : j ≠ j0 :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
          have h1 : j.1 ≠ i.1 + 1 := fun h ↦ hjj2 (Fin.ext (by simp [j2, hi0, h]))
          have h2 : i.1 ≠ j.1 + 1 := fun h ↦ hjj0 (Fin.ext (by simp [j0]; omega))
          rw [inceFiniteMatrix_def, tridiagMatrix_apply_zero _ _ _ hji h1 h2]; simp
        rw [hrest, add_zero]
      have hsup : ((inceFiniteMatrix a N i j2 : ℝ) : ℂ) * y j2.1 =
          ((((m + 3 : ℝ) * a : ℝ) : ℂ)) * y (m + 2) := by
        have hs : j2.1 = i.1 + 1 := by simp [j2, hi0]
        rw [inceFiniteMatrix_def, tridiagMatrix_apply_sup _ _ _ hs]
        dsimp [j2]; rw [hi0]; push_cast; ring
      rw [hsplit, hsub, hdiag, hsup, inceAction_succ]
      ring
    · have hym2 : y (m + 2) = 0 := hy (m + 2) (by omega)
      have hsplit : ∑ j : Fin N, ((inceFiniteMatrix a N i j : ℝ) : ℂ) * y j.1 =
          ((inceFiniteMatrix a N i j0 : ℝ) : ℂ) * y j0.1 +
            ((inceFiniteMatrix a N i i : ℝ) : ℂ) * y i.1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0),
          ← Finset.add_sum_erase (Finset.univ.erase j0) _
            (Finset.mem_erase.mpr ⟨hj0_ne.symm, Finset.mem_univ _⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase j0).erase i,
            ((inceFiniteMatrix a N i j : ℝ) : ℂ) * y j.1 = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hjj0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have h1 : j.1 ≠ i.1 + 1 := fun h ↦ by omega
          have h2 : i.1 ≠ j.1 + 1 := fun h ↦ hjj0 (Fin.ext (by simp [j0]; omega))
          rw [inceFiniteMatrix_def, tridiagMatrix_apply_zero _ _ _ hji h1 h2]; simp
        rw [hrest, add_zero]
      rw [hsplit, hsub, hdiag, inceAction_succ, hym2, mul_zero, add_zero]

private lemma shift_relation (a α : ℝ) (hα : 16 * a ^ 2 + 1 ≤ α) (x : l2C) (n : ℕ)
    (S_up : l2C →L[ℂ] l2C) (S_dn : l2C →L[ℂ] l2C)
    (hup : ∀ y m, (S_up y) m = (((m + 2 : ℝ) * a / ((m + 1 : ℝ) ^ 2 + α) : ℝ) : ℂ) * y (m + 1))
    (hdn0 : ∀ y, (S_dn y) 0 = 0)
    (hdns : ∀ y m, (S_dn y) (m + 1) =
      ((-((m + 1 : ℝ) * a) / ((m + 2 : ℝ) ^ 2 + α) : ℝ) : ℂ) * y m) :
    ((((n + 1 : ℝ) ^ 2 + α : ℝ) : ℂ)) * (x n + (S_up x n + S_dn x n)) =
      inceAction a x n + (α : ℂ) * x n := by
  have hα0 : 0 < α := by linarith [sq_nonneg a]
  cases n with
  | zero =>
    have hdenC : (1 : ℂ) + (α : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + α).ne'
    rw [hup, hdn0, inceAction_zero]
    push_cast
    norm_num
    field_simp [hdenC]
    ring
  | succ m =>
    have hdenC : ((m : ℂ) + 2) ^ 2 + (α : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < (m + 2 : ℝ) ^ 2 + α).ne'
    rw [hup, hdns, inceAction_succ]
    push_cast
    simp only [add_assoc]
    norm_num
    field_simp [hdenC]
    ring

/-- **Jacobi matrix spectral approximation**: every $\ell^2(\mathbb{N}, \mathbb{C})$ eigenvalue
`E` of $\mathcal{I}(a)$ is a limit of eigenvalues `E_seq N` of the finite principal minors
$\mathcal{I}_N(a)$. -/
theorem inceMatrix_eigenvalue_tendsto (a : ℝ) (E : ℂ) (c : lp (fun _ : ℕ ↦ ℂ) 2)
    (hc0 : c ≠ 0) (hc : ∀ n : ℕ, inceAction a c n = E * c n) :
    ∃ (E_seq : ℕ → ℂ) (N₀ : ℕ),
      (∀ N, N₀ ≤ N → ∃ v : Fin N → ℂ, v ≠ 0 ∧
        (inceFiniteMatrix a N).map (algebraMap ℝ ℂ) *ᵥ v = E_seq N • v) ∧
      Filter.Tendsto E_seq Filter.atTop (nhds E) := by
  let α : ℝ := 16 * a ^ 2 + ‖E‖ + 2
  have hα_bound : 16 * a ^ 2 + 1 ≤ α := by
    have := norm_nonneg E
    linarith
  have hα1 : 1 ≤ α := by
    have := sq_nonneg a
    linarith
  have hEα_ne : E + (α : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    have hre_ge : -‖E‖ ≤ E.re := neg_le_of_abs_le (Complex.abs_re_le_norm E)
    have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    linarith
  let rDiag : ℕ → ℂ := fun n ↦ ((((n + 1 : ℝ) ^ 2 + α)⁻¹ : ℝ) : ℂ)
  let R_α : l2C →L[ℂ] l2C := diagCLM rDiag (by norm_num) (rDiag_bound α hα1)
  let uFn : ℕ → ℂ := fun n ↦ (((n + 2 : ℝ) * a / ((n + 1 : ℝ) ^ 2 + α) : ℝ) : ℂ)
  let lFn : ℕ → ℂ := fun n ↦ ((-((n + 1 : ℝ) * a) / ((n + 2 : ℝ) ^ 2 + α) : ℝ) : ℂ)
  let S_up : l2C →L[ℂ] l2C := upperShiftCLM uFn (by norm_num) (uCoef_bound a α hα_bound)
  let S_dn : l2C →L[ℂ] l2C := lowerShiftCLM lFn (by norm_num) (lCoef_bound a α hα_bound)
  let T_L : l2C →L[ℂ] l2C := S_up + S_dn
  have hT_L_norm : ‖T_L‖ ≤ 1 / 2 := by
    have h1 : ‖S_up‖ ≤ 1 / 4 := upperShiftCLM_norm_le uFn (by norm_num) (uCoef_bound a α hα_bound)
    have h2 : ‖S_dn‖ ≤ 1 / 8 := lowerShiftCLM_norm_le lFn (by norm_num) (lCoef_bound a α hα_bound)
    exact (norm_add_le S_up S_dn).trans (by linarith)
  let P : ℕ → l2C →L[ℂ] l2C := fun N ↦
    diagCLM (fun n ↦ if n < N then (1 : ℂ) else 0) zero_le_one
      fun n ↦ by split_ifs <;> norm_num
  have hP_norm : ∀ N, ‖P N‖ ≤ 1 := fun N ↦
    diagCLM_norm_le _ zero_le_one fun n ↦ by split_ifs <;> norm_num
  have hPN_norm : ∀ N, ‖P N * T_L * P N‖ ≤ 1 / 2 := fun N ↦ by
    calc ‖P N * T_L * P N‖
        ≤ ‖P N * T_L‖ * ‖P N‖ := norm_mul_le _ _
      _ ≤ (‖P N‖ * ‖T_L‖) * ‖P N‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * (1 / 2)) * 1 := by gcongr <;> exact hP_norm N
      _ = 1 / 2 := by ring
  have hu0 : IsUnit (1 + T_L) := isUnit_one_add_of_norm_le_half hT_L_norm
  have huN : ∀ N, IsUnit (1 + P N * T_L * P N) := fun N ↦
    isUnit_one_add_of_norm_le_half (hPN_norm N)
  let U0_inv : l2C →L[ℂ] l2C := ↑(hu0.unit⁻¹)
  let UN_inv : ℕ → l2C →L[ℂ] l2C := fun N ↦ ↑((huN N).unit⁻¹)
  have hU0_norm : ‖U0_inv‖ ≤ 2 := norm_inv_one_add_le_two hT_L_norm hu0
  have hUN_norm : ∀ N, ‖UN_inv N‖ ≤ 2 := fun N ↦ norm_inv_one_add_le_two (hPN_norm N) (huN N)
  let K_0 : l2C →L[ℂ] l2C := U0_inv * R_α
  let K : ℕ → l2C →L[ℂ] l2C := fun N ↦ UN_inv N * (P N * R_α)
  have hPR_lim : Tendsto (fun N ↦ ‖R_α - P N * R_α‖) atTop (𝓝 0) := by
    have hbound : ∀ N, ‖R_α - P N * R_α‖ ≤ (N + 1 : ℝ)⁻¹ := fun N ↦ by
      let rem := diagCLM (fun n ↦ if n < N then (0 : ℂ) else rDiag n)
        (by positivity : (0 : ℝ) ≤ (N + 1 : ℝ)⁻¹) fun n ↦ by
          split_ifs with hn
          · rw [norm_zero]; positivity
          · have hnN : N ≤ n := not_lt.mp hn
            have hden : (N + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 + α := by
              have h1 : (N + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hnN
              have h2 : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by
                have : (1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_pos n
                nlinarith
              linarith
            dsimp [rDiag]
            rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
            exact inv_anti₀ (by positivity) hden
      have heq : R_α - P N * R_α = rem := by
        ext x n
        simp only [sub_apply, mul_apply_eq_comp, lp.coeFn_sub, Pi.sub_apply]
        dsimp only [P, R_α, rem]
        simp only [diagCLM_apply]
        split_ifs <;> ring
      rw [heq]
      exact diagCLM_norm_le _ _ _
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [one_div] using hlim
  have hPT_lim : Tendsto (fun N ↦ ‖T_L - P N * T_L * P N‖) atTop (𝓝 0) := by
    have hbound : ∀ N, 1 ≤ N → ‖T_L - P N * T_L * P N‖ ≤ 6 * |a| / (N : ℝ) := fun N hN ↦ by
      have hdecomp : T_L - P N * T_L * P N =
          (1 - P N) * T_L + P N * (T_L * (1 - P N)) := by
        simp only [sub_mul, one_mul, mul_sub, mul_one]; abel
      have hC1_nn : (0 : ℝ) ≤ 2 * |a| / (N : ℝ) := by positivity
      have hC2_nn : (0 : ℝ) ≤ |a| / (N : ℝ) := by positivity
      have hb_up1 : ∀ n, ‖if n < N then (0 : ℂ) else uFn n‖ ≤ 2 * |a| / (N : ℝ) := fun n ↦ by
        split_ifs with hn
        · simpa using hC1_nn
        · exact uCoef_tail_bound a α hα1 hN ((not_lt.mp hn).trans (Nat.le_succ n))
      have hb_dn1 : ∀ m, ‖if m + 1 < N then (0 : ℂ) else lFn m‖ ≤ |a| / (N : ℝ) := fun m ↦ by
        split_ifs with hm
        · simpa using hC2_nn
        · exact lCoef_tail_bound a α hα1 hN ((not_lt.mp hm).trans (Nat.le_succ (m + 1)))
      have hb_up2 : ∀ n, ‖if n + 1 < N then (0 : ℂ) else uFn n‖ ≤ 2 * |a| / (N : ℝ) := fun n ↦ by
        split_ifs with hn
        · simpa using hC1_nn
        · exact uCoef_tail_bound a α hα1 hN (not_lt.mp hn)
      have hb_dn2 : ∀ m, ‖if m < N then (0 : ℂ) else lFn m‖ ≤ |a| / (N : ℝ) := fun m ↦ by
        split_ifs with hm
        · simpa using hC2_nn
        · exact lCoef_tail_bound a α hα1 hN ((not_lt.mp hm).trans (by omega))
      have hleft_norm : ‖(1 - P N) * T_L‖ ≤ 3 * |a| / (N : ℝ) := by
        have heq : (1 - P N) * T_L =
            upperShiftCLM (fun n ↦ if n < N then (0 : ℂ) else uFn n) hC1_nn hb_up1 +
              lowerShiftCLM (fun m ↦ if m + 1 < N then (0 : ℂ) else lFn m) hC2_nn hb_dn1 := by
          ext x n
          simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, add_apply,
            lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply]
          dsimp only [T_L, S_up, S_dn, P]
          simp only [add_apply, lp.coeFn_add, Pi.add_apply, diagCLM_apply]
          cases n with
          | zero =>
            simp only [upperShiftCLM_apply, lowerShiftCLM_apply_zero, add_zero]
            split_ifs <;> ring
          | succ m =>
            simp only [upperShiftCLM_apply, lowerShiftCLM_apply_succ]
            split_ifs <;> ring
        rw [heq]
        have hn1 := upperShiftCLM_norm_le _ hC1_nn hb_up1
        have hn2 := lowerShiftCLM_norm_le _ hC2_nn hb_dn1
        have hsum3 : 2 * |a| / (N : ℝ) + |a| / (N : ℝ) = 3 * |a| / (N : ℝ) := by ring
        exact (norm_add_le _ _).trans (by linarith)
      have hright_norm : ‖T_L * (1 - P N)‖ ≤ 3 * |a| / (N : ℝ) := by
        have heq : T_L * (1 - P N) =
            upperShiftCLM (fun n ↦ if n + 1 < N then (0 : ℂ) else uFn n) hC1_nn hb_up2 +
              lowerShiftCLM (fun m ↦ if m < N then (0 : ℂ) else lFn m) hC2_nn hb_dn2 := by
          ext x n
          simp only [mul_apply_eq_comp, add_apply, lp.coeFn_add, Pi.add_apply]
          dsimp only [T_L, S_up, S_dn, P]
          simp only [add_apply, lp.coeFn_add, Pi.add_apply]
          cases n with
          | zero =>
            simp only [upperShiftCLM_apply, lowerShiftCLM_apply_zero, add_zero, sub_apply,
              one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, diagCLM_apply]
            split_ifs <;> ring
          | succ m =>
            simp only [upperShiftCLM_apply, lowerShiftCLM_apply_succ, sub_apply,
              one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, diagCLM_apply]
            split_ifs <;> ring
        rw [heq]
        have hn1 := upperShiftCLM_norm_le _ hC1_nn hb_up2
        have hn2 := lowerShiftCLM_norm_le _ hC2_nn hb_dn2
        have hsum3 : 2 * |a| / (N : ℝ) + |a| / (N : ℝ) = 3 * |a| / (N : ℝ) := by ring
        exact (norm_add_le _ _).trans (by linarith)
      rw [hdecomp]
      calc ‖(1 - P N) * T_L + P N * (T_L * (1 - P N))‖
          ≤ ‖(1 - P N) * T_L‖ + ‖P N * (T_L * (1 - P N))‖ := norm_add_le _ _
        _ ≤ 3 * |a| / (N : ℝ) + ‖P N‖ * ‖T_L * (1 - P N)‖ :=
            add_le_add hleft_norm (norm_mul_le _ _)
        _ ≤ 3 * |a| / (N : ℝ) + 1 * (3 * |a| / (N : ℝ)) := by
            gcongr; exact hP_norm N
        _ = 6 * |a| / (N : ℝ) := by ring
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨1, hbound⟩) ?_
    simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hK_lim : Tendsto K atTop (𝓝 K_0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hinv_diff : ∀ N, ‖UN_inv N - U0_inv‖ ≤ 4 * ‖T_L - P N * T_L * P N‖ := fun N ↦ by
      have hid : UN_inv N - U0_inv = UN_inv N * (T_L - P N * T_L * P N) * U0_inv := by
        have h1 : UN_inv N * (1 + P N * T_L * P N) = 1 := (huN N).val_inv_mul
        have h2 : (1 + T_L) * U0_inv = 1 := hu0.mul_val_inv
        have hdiff : T_L - P N * T_L * P N = (1 + T_L) - (1 + P N * T_L * P N) := by abel
        rw [hdiff, mul_sub, sub_mul, mul_assoc (UN_inv N), h2, mul_one, h1, one_mul]
      rw [hid]
      calc ‖UN_inv N * (T_L - P N * T_L * P N) * U0_inv‖
          ≤ ‖UN_inv N * (T_L - P N * T_L * P N)‖ * ‖U0_inv‖ := norm_mul_le _ _
        _ ≤ (‖UN_inv N‖ * ‖T_L - P N * T_L * P N‖) * ‖U0_inv‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (2 * ‖T_L - P N * T_L * P N‖) * 2 := by
            gcongr; exact hUN_norm N
        _ = 4 * ‖T_L - P N * T_L * P N‖ := by ring
    have hK_bound : ∀ N, ‖K N - K_0‖ ≤
        4 * ‖T_L - P N * T_L * P N‖ * ‖R_α‖ + 2 * ‖R_α - P N * R_α‖ := fun N ↦ by
      have hsplit : K N - K_0 = (UN_inv N - U0_inv) * (P N * R_α) - U0_inv * (R_α - P N * R_α) := by
        dsimp [K, K_0]
        simp only [sub_mul, mul_sub]; abel
      rw [hsplit]
      have hPR_norm : ‖P N * R_α‖ ≤ ‖R_α‖ :=
        (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (hP_norm N) (norm_nonneg _)).trans
          (by rw [one_mul]))
      calc ‖(UN_inv N - U0_inv) * (P N * R_α) - U0_inv * (R_α - P N * R_α)‖
          ≤ ‖(UN_inv N - U0_inv) * (P N * R_α)‖ + ‖U0_inv * (R_α - P N * R_α)‖ :=
            norm_sub_le _ _
        _ ≤ ‖UN_inv N - U0_inv‖ * ‖P N * R_α‖ + ‖U0_inv‖ * ‖R_α - P N * R_α‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ (4 * ‖T_L - P N * T_L * P N‖) * ‖R_α‖ + 2 * ‖R_α - P N * R_α‖ := by
            gcongr; exact hinv_diff N
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hK_bound ?_
    simpa using ((tendsto_const_nhds.mul hPT_lim).mul tendsto_const_nhds).add
      (tendsto_const_nhds.mul hPR_lim)
  have hKN_comp : ∀ N, IsCompactOperator (K N) := fun N ↦
    ((isCompactOperator_proj N).comp_clm R_α).clm_comp (UN_inv N)
  have hK0_comp : IsCompactOperator K_0 :=
    isCompactOperator_of_tendsto hK_lim (Eventually.of_forall hKN_comp)
  have hK_coll : ContinuousLinearMap.IsCollectivelyCompact (Set.range K) :=
    isCollectivelyCompact_of_tendsto_of_isCompactOperator hK_lim hKN_comp hK0_comp
  have hK_strong : ∀ x, Tendsto (fun N ↦ K N x) atTop (𝓝 (K_0 x)) := fun x ↦
    (ContinuousLinearMap.apply ℂ l2C x).continuous.tendsto _ |>.comp hK_lim
  let μ₀ : ℂ := (E + (α : ℂ))⁻¹
  have hμ₀_ne : μ₀ ≠ 0 := inv_ne_zero hEα_ne
  have hK0_eig : K_0 c = μ₀ • c := by
    have hrel : (1 + T_L) c = (E + (α : ℂ)) • (R_α c) := by
      ext n
      have hden_ne : ((((n + 1 : ℝ) ^ 2 + α : ℝ) : ℂ)) ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ 2 + α).ne'
      have hmul := shift_relation a α hα_bound c n S_up S_dn
        (fun y m ↦ by dsimp only [S_up]; rw [upperShiftCLM_apply])
        (fun y ↦ by dsimp only [S_dn]; rw [lowerShiftCLM_apply_zero])
        (fun y m ↦ by dsimp only [S_dn]; rw [lowerShiftCLM_apply_succ])
      have hc' : c n + (T_L c) n = (E + (α : ℂ)) * (R_α c) n := by
        apply mul_left_cancel₀ hden_ne
        calc ((((n + 1 : ℝ) ^ 2 + α : ℝ) : ℂ)) * (c n + (T_L c) n)
            = inceAction a c n + (α : ℂ) * c n := hmul
          _ = E * c n + (α : ℂ) * c n := by rw [hc n]
          _ = (E + (α : ℂ)) * ((((n + 1 : ℝ) ^ 2 + α : ℝ) : ℂ) * (R_α c) n) := by
            dsimp only [R_α]; rw [diagCLM_apply]
            dsimp [rDiag]
            push_cast
            have hdenC : ((n : ℂ) + 1) ^ 2 + (α : ℂ) ≠ 0 := by
              exact_mod_cast (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ 2 + α).ne'
            field_simp [hdenC]
          _ = ((((n + 1 : ℝ) ^ 2 + α : ℝ) : ℂ)) * ((E + (α : ℂ)) * (R_α c) n) := by ring
      exact hc'
    have hinv_c : U0_inv ((1 + T_L) c) = c :=
      DFunLike.congr_fun hu0.val_inv_mul c
    calc K_0 c = U0_inv (R_α c) := rfl
      _ = U0_inv ((E + (α : ℂ))⁻¹ • (E + (α : ℂ)) • (R_α c)) := by
          rw [smul_smul, inv_mul_cancel₀ hEα_ne, one_smul]
      _ = μ₀ • U0_inv ((1 + T_L) c) := by rw [← hrel, map_smul]
      _ = μ₀ • c := by rw [hinv_c]
  have hμ₀_spec : μ₀ ∈ spectrum ℂ K_0 := by
    rw [spectrum.mem_iff]
    intro hu
    have hc_zero : c = 0 := by
      have h1 :
          (↑(hu.unit⁻¹) : l2C →L[ℂ] l2C) ((algebraMap ℂ (l2C →L[ℂ] l2C) μ₀ - K_0) c) = c :=
        DFunLike.congr_fun hu.val_inv_mul c
      have h2 : (algebraMap ℂ (l2C →L[ℂ] l2C) μ₀ - K_0) c = 0 := by
        simp [Algebra.algebraMap_eq_smul_one, hK0_eig]
      rw [h2, map_zero] at h1
      exact h1.symm
    exact hc0 hc_zero
  have hspec_to_eig : ∀ N, 1 ≤ N → ∀ ν : ℂ, ν ≠ 0 → ν ∈ spectrum ℂ (K N) →
      ∃ v : Fin N → ℂ, v ≠ 0 ∧
        (inceFiniteMatrix a N).map (algebraMap ℝ ℂ) *ᵥ v = (ν⁻¹ - (α : ℂ)) • v := by
    intro N hN ν hν0 hν
    have heig : Module.End.HasEigenvalue (K N : Module.End ℂ l2C) ν :=
      ((hKN_comp N).hasEigenvalue_iff_mem_spectrum hν0).mpr hν
    obtain ⟨y, hy⟩ := heig.exists_hasEigenvector
    have hy0 : y ≠ 0 := hy.2
    have hKy : K N y = ν • y := hy.apply_eq_smul
    have hUNy : P N (R_α y) = ν • (y + P N (T_L (P N y))) := by
      have h1 : (1 + P N * T_L * P N) (K N y) = P N (R_α y) := by
        change ((1 + P N * T_L * P N) * UN_inv N) (P N (R_α y)) = P N (R_α y)
        rw [(huN N).mul_val_inv]; rfl
      rw [hKy, map_smul] at h1
      exact h1.symm
    have hy_supp : ∀ n, N ≤ n → y n = 0 := fun n hn ↦ by
      have hn' := congrArg (fun z : l2C ↦ z n) hUNy
      have hPn : ∀ z : l2C, (P N z) n = 0 := fun z ↦ by
        dsimp only [P]; rw [diagCLM_apply]
        rw [show (if n < N then (1 : ℂ) else 0) = 0 by split_ifs <;> first | omega | rfl, zero_mul]
      rw [hPn, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply, hPn, add_zero,
        smul_eq_mul] at hn'
      exact (mul_eq_zero.mp hn'.symm).resolve_left hν0
    have hPy : P N y = y := by
      ext n
      dsimp only [P]; rw [diagCLM_apply]
      by_cases hn : n < N
      · rw [show (if n < N then (1 : ℂ) else 0) = 1 by split_ifs; rfl, one_mul]
      · rw [show (if n < N then (1 : ℂ) else 0) = 0 by split_ifs; rfl, zero_mul,
          hy_supp n (not_lt.mp hn)]
    let v : Fin N → ℂ := fun i ↦ y i.1
    have hv0 : v ≠ 0 := by
      intro hv_zero
      apply hy0
      ext n
      by_cases hn : n < N
      · exact congrFun hv_zero ⟨n, hn⟩
      · exact hy_supp n (not_lt.mp hn)
    refine ⟨v, hv0, ?_⟩
    ext i
    have hi := congrArg (fun z : l2C ↦ z i.1) hUNy
    have hPi : ∀ z : l2C, (P N z) i.1 = z i.1 := fun z ↦ by
      dsimp only [P]; rw [diagCLM_apply]
      rw [show (if i.1 < N then (1 : ℂ) else 0) = 1 by split_ifs <;> first | rfl | omega, one_mul]
    rw [hPi, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply, hPi, hPy,
      smul_eq_mul] at hi
    have hmul_ν : ν⁻¹ * (R_α y) i.1 = y i.1 + (T_L y) i.1 := by
      have h1 := congrArg (ν⁻¹ * ·) hi
      simpa only [← mul_assoc, inv_mul_cancel₀ hν0, one_mul] using h1
    have hmul_den : ν⁻¹ * y i.1 =
        ((((i.1 + 1 : ℝ) ^ 2 + α : ℝ) : ℂ)) * (y i.1 + (T_L y) i.1) := by
      rw [← hmul_ν]
      dsimp only [R_α]; rw [diagCLM_apply]
      dsimp [rDiag]
      push_cast
      have hdenC : ((i.1 : ℂ) + 1) ^ 2 + (α : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < (i.1 + 1 : ℝ) ^ 2 + α).ne'
      field_simp [hdenC]
    have hrel := shift_relation a α hα_bound y i.1 S_up S_dn
      (fun w m ↦ by dsimp only [S_up]; rw [upperShiftCLM_apply])
      (fun w ↦ by dsimp only [S_dn]; rw [lowerShiftCLM_apply_zero])
      (fun w m ↦ by dsimp only [S_dn]; rw [lowerShiftCLM_apply_succ])
    have hT : (T_L y) i.1 = (S_up y) i.1 + (S_dn y) i.1 := rfl
    rw [← hT] at hrel
    have hince := inceAction_eq_of_support_lt (a := a) hy_supp v (fun _ ↦ rfl) i
    have hsum : inceAction a y i.1 + (α : ℂ) * y i.1 = ν⁻¹ * y i.1 := by
      rw [← hrel, hmul_den]
    change ((inceFiniteMatrix a N).map (algebraMap ℝ ℂ) *ᵥ v) i = (ν⁻¹ - (α : ℂ)) * v i
    rw [hince]
    rw [eq_sub_of_add_eq hsum]
    dsimp [v]
    ring
  have hev : ∀ k : ℕ, ∃ M : ℕ, ∀ N, M ≤ N →
      ∃ ν ∈ spectrum ℂ (K N), ν ∈ Metric.ball μ₀ (min (‖μ₀‖ / 2) (1 / (k + 1 : ℝ))) := fun k ↦
    eventually_atTop.mp (ContinuousLinearMap.eventually_exists_mem_spectrum_ball
      hK_coll hK0_comp hK_strong hμ₀_ne hμ₀_spec
      (lt_min (half_pos (norm_pos_iff.mpr hμ₀_ne)) (by positivity)))
  choose M hM using hev
  let N₀ : ℕ := max 1 (M 0)
  let good (N k : ℕ) : Prop :=
    ∃ ν ∈ spectrum ℂ (K N), ν ∈ Metric.ball μ₀ (min (‖μ₀‖ / 2) (1 / (k + 1 : ℝ)))
  classical
  let kMax (N : ℕ) : ℕ :=
    if hne : ((Finset.range (N + 1)).filter (fun k ↦ good N k)).Nonempty
    then ((Finset.range (N + 1)).filter (fun k ↦ good N k)).max' hne
    else 0
  have hkMax_good : ∀ N, N₀ ≤ N → good N (kMax N) := fun N hN ↦ by
    have h0_mem : 0 ∈ (Finset.range (N + 1)).filter (fun k ↦ good N k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos N),
        hM 0 N ((le_max_right 1 (M 0)).trans hN)⟩
    have hne : ((Finset.range (N + 1)).filter (fun k ↦ good N k)).Nonempty := ⟨0, h0_mem⟩
    have hmem := Finset.max'_mem _ hne
    have hval : kMax N = ((Finset.range (N + 1)).filter (fun k ↦ good N k)).max' hne := by
      dsimp [kMax]
      split_ifs
      rfl
    rw [hval]
    exact (Finset.mem_filter.mp hmem).2
  have hkMax_ge : ∀ K₀ : ℕ, ∀ N, max N₀ (max K₀ (M K₀)) ≤ N → K₀ ≤ kMax N := fun K₀ N hN ↦ by
    have hK_mem : K₀ ∈ (Finset.range (N + 1)).filter (fun k ↦ good N k) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hM K₀ N ?_⟩
      · exact Nat.lt_succ_of_le ((le_max_left K₀ (M K₀)).trans ((le_max_right N₀ _).trans hN))
      · exact (le_max_right K₀ (M K₀)).trans ((le_max_right N₀ _).trans hN)
    have hne : ((Finset.range (N + 1)).filter (fun k ↦ good N k)).Nonempty := ⟨K₀, hK_mem⟩
    have hval : kMax N = ((Finset.range (N + 1)).filter (fun k ↦ good N k)).max' hne := by
      dsimp [kMax]
      split_ifs
      rfl
    rw [hval]
    exact Finset.le_max' _ K₀ hK_mem
  let νSeq : ℕ → ℂ := fun N ↦
    if h : good N (kMax N) then Classical.choose h else μ₀
  let E_seq : ℕ → ℂ := fun N ↦ (νSeq N)⁻¹ - (α : ℂ)
  refine ⟨E_seq, N₀, ?_, ?_⟩
  · intro N hN
    have hg : good N (kMax N) := hkMax_good N hN
    have hν_spec := (Classical.choose_spec hg).1
    have hν_ball := (Classical.choose_spec hg).2
    have hν_eq : νSeq N = Classical.choose hg := by
      dsimp [νSeq]
      split_ifs
      rfl
    have hν_ne : νSeq N ≠ 0 := by
      intro h0
      rw [← hν_eq, Metric.mem_ball, h0, dist_zero_left] at hν_ball
      have hlt : ‖μ₀‖ < ‖μ₀‖ / 2 := hν_ball.trans_le (min_le_left _ _)
      have hpos := norm_pos_iff.mpr hμ₀_ne
      linarith
    have hN1 : 1 ≤ N := (le_max_left 1 (M 0)).trans hN
    simpa only [E_seq] using hspec_to_eig N hN1 (νSeq N) hν_ne (hν_eq ▸ hν_spec)
  · have hν_lim : Tendsto νSeq atTop (𝓝 μ₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hε
      refine ⟨max N₀ (max K₀ (M K₀)), fun N hN ↦ ?_⟩
      have hg : good N (kMax N) := hkMax_good N ((le_max_left _ _).trans hN)
      have hν_ball := (Classical.choose_spec hg).2
      have hν_eq : νSeq N = Classical.choose hg := by
        dsimp [νSeq]
        split_ifs
        rfl
      rw [← hν_eq, Metric.mem_ball] at hν_ball
      have hle_k : K₀ ≤ kMax N := hkMax_ge K₀ N hN
      have hle_div : 1 / ((kMax N : ℝ) + 1) ≤ 1 / ((K₀ : ℝ) + 1) := by
        gcongr
      exact hν_ball.trans_le ((min_le_right _ _).trans (hle_div.trans hK₀.le))
    have hlim_sub : Tendsto (fun N ↦ (νSeq N)⁻¹ - (α : ℂ)) atTop (𝓝 (μ₀⁻¹ - (α : ℂ))) :=
      (hν_lim.inv₀ hμ₀_ne).sub tendsto_const_nhds
    have hμ₀_inv : μ₀⁻¹ - (α : ℂ) = E := by
      dsimp [μ₀]
      rw [inv_inv]
      ring
    rwa [hμ₀_inv] at hlim_sub

/-! ## 4. Main Eigenvalue Lower Bound for the Infinite Ince Matrix -/

/-- Every complex $\ell^2(\mathbb{N}, \mathbb{C})$ eigenvalue of $\mathcal{I}(a)$ has real part
at least `1`. -/
theorem inceMatrix_eigenvalue_re_ge_one (a : ℝ) (E : ℂ) (c : lp (fun _ : ℕ ↦ ℂ) 2)
    (hc0 : c ≠ 0) (hc : ∀ n : ℕ, inceAction a c n = E * c n) :
    1 ≤ E.re := by
  obtain ⟨E_seq, N₀, heig, hlim⟩ := inceMatrix_eigenvalue_tendsto a E c hc0 hc
  have hge : ∀ᶠ N in atTop, (1 : ℝ) ≤ (E_seq N).re := by
    rw [eventually_atTop]
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    obtain ⟨v, hv0, hv⟩ := heig N ((le_max_left N₀ 1).trans hN)
    exact inceFiniteMatrix_eigenvalue_re_ge_one ((le_max_right N₀ 1).trans hN) hv0 hv
  exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlim) hge

/-- Every real $\ell^2(\mathbb{N}, \mathbb{C})$ eigenvalue of $\mathcal{I}(a)$ satisfies
$E \ge 1$. -/
theorem inceMatrix_real_eigenvalue_ge_one (a E : ℝ) (c : lp (fun _ : ℕ ↦ ℂ) 2)
    (hc0 : c ≠ 0) (hc : ∀ n : ℕ, inceAction a c n = (E : ℂ) * c n) :
    1 ≤ E := by
  simpa only [Complex.ofReal_re] using inceMatrix_eigenvalue_re_ge_one a (E : ℂ) c hc0 hc

end Papers.arxiv_2110_06704

end
