module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cintia T. Willemyns, Claude Semay, "Some
   specific solutions to the translation-invariant $N$-body harmonic oscillator Hamiltonian",
   arXiv:2108.05171 (v1), https://arxiv.org/abs/2108.05171, DOI:
   https://doi.org/10.1088/2399-6528/ac314e. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05171.MatrixElements

import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Analytical Diagonal Solutions and Specializations

Permutation invariance, analytical diagonalization conditions for the Jacobi interaction matrices
$\mathbb{F}$, $\mathbb{G}$, and $\mathbb{J}$, exact classical and quantum decoupling, one-body,
two-body, and mass-product specializations (`main.tex` Eqs.
(123)–(136), arXiv:2108.05171v1), and concrete three-body non-vacuity witnesses, verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `nBodyHarmonicPotential_comp_equiv`, `nBodyHarmonicClassicalH_comp_equiv`,
  `nBodyRelKineticOp_comp_equiv`, `nBodyHarmonicOp_comp_equiv`: permutation invariance capturing
  the freedom of assigning particle `1`.
* `matF_eq_diagonal_of_proportional`, `isHermitian_matF_eigenvalues_of_proportional`:
  diagonalization and eigenvalues of $\mathbb{F}$ when $k_i = \rho m_i$.
* `twoBodyPropEigenvalue`, `matG_eq_diagonal_of_proportional`,
  `isHermitian_matG_eigenvalues_multiset_of_proportional`,
  `isHermitian_matG_spectrum_of_proportional`, `isHermitian_matG_eigenvalues_of_proportional_mem`:
  diagonalization and spectrum of $\mathbb{G}$ when $g_{ij} = g_{1j} \alpha_i / \alpha_1$.
* `matJ_eq_diagonal_of_proportional`, `nBodyHarmonicClassicalH_of_diagonal`,
  `nBodyHarmonicClassicalH_of_proportional`, `exists_nBodyHarmonicEigenfun_of_proportional`:
  combined diagonalization and exact classical/quantum solutions (Eqs. (123)–(126)).
* `exists_nBodyHarmonicEigenfun_oneBody`, `exists_nBodyHarmonicEigenfun_twoBody`,
  `twoBodyPropEigenvalue_of_massProd`, `matG_eq_diagonal_of_massProd`,
  `exists_nBodyHarmonicEigenfun_of_massProd`: one-body, two-body, and mass-product
  specializations (Eqs. (130), (131), (136)).
* `combined_pos_three_witness`, `combined_neg_k_three_witness`, `massProd_oneD_three_witness`:
  concrete three-body non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2108_05171

open Dynamics Finset InnerProductSpace Laplacian MeasureTheory

/-! ### 1. Particle-Permutation Invariance -/

private lemma two_mul_sum_Ioi_eq_sum_univ {N : ℕ} (G : Fin N → Fin N → ℝ)
    (hG_symm : ∀ a b, G a b = G b a) (hG_diag : ∀ a, G a a = 0) :
    2 * ∑ i : Fin N, ∑ j ∈ Ioi i, G i j = ∑ i : Fin N, ∑ j : Fin N, G i j := by
  have hsplit (i j : Fin N) :
      G i j = (if i < j then G i j else 0) + (if j < i then G i j else 0) := by
    rcases lt_trichotomy i j with h | rfl | h <;> simp [*, lt_asymm]
  have h1 : (∑ i : Fin N, ∑ j : Fin N, if i < j then G i j else 0) =
      ∑ i : Fin N, ∑ j ∈ Ioi i, G i j :=
    sum_congr rfl fun i _ ↦ by rw [← sum_filter]; congr 1; ext j; simp
  have h2 : (∑ i : Fin N, ∑ j : Fin N, if j < i then G i j else 0) =
      ∑ j : Fin N, ∑ i ∈ Ioi j, G j i := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ by
      rw [← sum_filter]; exact sum_congr (by ext i; simp) fun i _ ↦ hG_symm i j
  calc 2 * ∑ i : Fin N, ∑ j ∈ Ioi i, G i j
      = (∑ i : Fin N, ∑ j : Fin N, if i < j then G i j else 0) +
          ∑ i : Fin N, ∑ j : Fin N, if j < i then G i j else 0 := by rw [h1, h2]; ring
    _ = ∑ i : Fin N, ∑ j : Fin N, G i j := by simp_rw [← sum_add_distrib, ← hsplit]

private lemma sum_Ioi_symm_comp_equiv {N : ℕ} (σ : Equiv.Perm (Fin N)) (F : Fin N → Fin N → ℝ)
    (hF_symm : ∀ a b, F a b = F b a) (hF_diag : ∀ a, F a a = 0) :
    ∑ i : Fin N, ∑ j ∈ Ioi i, F (σ i) (σ j) = ∑ i : Fin N, ∑ j ∈ Ioi i, F i j := by
  have h1 := two_mul_sum_Ioi_eq_sum_univ (fun a b ↦ F (σ a) (σ b))
    (fun a b ↦ hF_symm (σ a) (σ b)) (fun a ↦ hF_diag (σ a))
  have h2 := two_mul_sum_Ioi_eq_sum_univ F hF_symm hF_diag
  have hsum : ∑ i : Fin N, ∑ j : Fin N, F (σ i) (σ j) = ∑ i : Fin N, ∑ j : Fin N, F i j := by
    rw [Equiv.sum_comp σ fun x ↦ ∑ j : Fin N, F x (σ j)]
    exact sum_congr rfl fun x _ ↦ Equiv.sum_comp σ (F x)
  linarith

/-- Permutation invariance of `nBodyHarmonicPotential` under any particle relabeling `σ`,
with pairwise couplings ordered via `if σ i < σ j then g (σ i) (σ j) else g (σ j) (σ i)`. -/
theorem nBodyHarmonicPotential_comp_equiv {N D : ℕ} (σ : Equiv.Perm (Fin N))
    (k : Fin N → ℝ) (g : Fin N → Fin N → ℝ) (m : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin D)) :
    nBodyHarmonicPotential (k ∘ σ)
        (fun i j ↦ if σ i < σ j then g (σ i) (σ j) else g (σ j) (σ i)) (m ∘ σ) (r ∘ σ) =
      nBodyHarmonicPotential k g m r := by
  simp only [nBodyHarmonicPotential_apply, Function.comp_apply, barycenter_comp_equiv σ m r]
  congr 1
  · exact Equiv.sum_comp σ fun a ↦ k a * ‖r a - barycenter m r‖ ^ 2
  · let F : Fin N → Fin N → ℝ := fun a b ↦ (if a < b then g a b else g b a) * ‖r a - r b‖ ^ 2
    have hF_symm : ∀ a b, F a b = F b a := fun a b ↦ by
      rcases lt_trichotomy a b with h | rfl | h <;> simp [F, *, lt_asymm, norm_sub_rev]
    have hlhs :
        (∑ i : Fin N, ∑ j ∈ Ioi i,
          (if σ i < σ j then g (σ i) (σ j) else g (σ j) (σ i)) * ‖r (σ i) - r (σ j)‖ ^ 2) =
          ∑ i : Fin N, ∑ j ∈ Ioi i, F (σ i) (σ j) :=
      sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by simp [F]
    have hrhs : (∑ i : Fin N, ∑ j ∈ Ioi i, g i j * ‖r i - r j‖ ^ 2) =
        ∑ i : Fin N, ∑ j ∈ Ioi i, F i j :=
      sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ by simp [F, mem_Ioi.mp hj]
    rw [hlhs, hrhs]
    exact sum_Ioi_symm_comp_equiv σ F hF_symm fun a ↦ by simp [F]

/-- Permutation invariance of `nBodyHarmonicPotential` for symmetric pairwise couplings `g`. -/
theorem nBodyHarmonicPotential_comp_equiv_of_symm {N D : ℕ} (σ : Equiv.Perm (Fin N))
    (k : Fin N → ℝ) {g : Fin N → Fin N → ℝ} (hg : ∀ a b, g a b = g b a) (m : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin D)) :
    nBodyHarmonicPotential (k ∘ σ) (fun i j ↦ g (σ i) (σ j)) (m ∘ σ) (r ∘ σ) =
      nBodyHarmonicPotential k g m r := by
  simpa only [show (fun i j ↦ if σ i < σ j then g (σ i) (σ j) else g (σ j) (σ i)) =
      fun i j ↦ g (σ i) (σ j) from funext₂ fun i j ↦ by split_ifs <;> [rfl; exact hg _ _]] using
    nBodyHarmonicPotential_comp_equiv σ k g m r

/-- Permutation invariance of the classical translation-invariant Hamiltonian
`nBodyHarmonicClassicalH`. -/
theorem nBodyHarmonicClassicalH_comp_equiv {N D : ℕ} (σ : Equiv.Perm (Fin N))
    (m k : Fin N → ℝ) (g : Fin N → Fin N → ℝ) (r p : Fin N → EuclideanSpace ℝ (Fin D)) :
    nBodyHarmonicClassicalH (m ∘ σ) (k ∘ σ)
        (fun i j ↦ if σ i < σ j then g (σ i) (σ j) else g (σ j) (σ i)) (r ∘ σ) (p ∘ σ) =
      nBodyHarmonicClassicalH m k g r p := by
  rw [nBodyHarmonicClassicalH_apply, nBodyHarmonicClassicalH_apply,
    nBodyHarmonicPotential_comp_equiv]
  congr 1; simp only [Function.comp_apply, totalMass_comp_equiv σ m]
  rw [Equiv.sum_comp σ fun a ↦ ‖p a‖ ^ 2 / (2 * m a), Equiv.sum_comp σ p]

/-- Permutation invariance of `nBodyHarmonicClassicalH` for symmetric pairwise couplings `g`. -/
theorem nBodyHarmonicClassicalH_comp_equiv_of_symm {N D : ℕ} (σ : Equiv.Perm (Fin N))
    (m k : Fin N → ℝ) {g : Fin N → Fin N → ℝ} (hg : ∀ a b, g a b = g b a)
    (r p : Fin N → EuclideanSpace ℝ (Fin D)) :
    nBodyHarmonicClassicalH (m ∘ σ) (k ∘ σ) (fun i j ↦ g (σ i) (σ j)) (r ∘ σ) (p ∘ σ) =
      nBodyHarmonicClassicalH m k g r p := by
  simpa only [show (fun i j ↦ if σ i < σ j then g (σ i) (σ j) else g (σ j) (σ i)) =
      fun i j ↦ g (σ i) (σ j) from funext₂ fun i j ↦ by split_ifs <;> [rfl; exact hg _ _]] using
    nBodyHarmonicClassicalH_comp_equiv σ m k g r p

private lemma update_comp_equiv_symm {N : ℕ} {E : Type*} (σ : Equiv.Perm (Fin N))
    (r : Fin N → E) (i : Fin N) (x : E) :
    (Function.update (r ∘ σ) i x) ∘ σ.symm = Function.update r (σ i) x := by
  ext j; by_cases hj : j = σ i
  · subst hj; simp
  · have hne : σ.symm j ≠ i := fun h ↦ hj (by simpa using congrArg σ h)
    simp [Function.update_of_ne hne, Function.update_of_ne hj]

/-- Permutation invariance of the relative kinetic operator `Dynamics.nBodyRelKineticOp`. -/
theorem nBodyRelKineticOp_comp_equiv {N D : ℕ} (σ : Equiv.Perm (Fin N)) (m : Fin N → ℝ)
    (Φ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin D)) :
    nBodyRelKineticOp (m ∘ σ) (fun q ↦ Φ (q ∘ σ.symm)) (r ∘ σ) = nBodyRelKineticOp m Φ r := by
  rw [nBodyRelKineticOp_def, nBodyRelKineticOp_def, totalMass_comp_equiv σ m]
  have h1 :
      (∑ i : Fin N, (1 / (2 * (m ∘ σ) i)) *
          Δ (fun x ↦ Φ ((Function.update (r ∘ σ) i x) ∘ σ.symm)) ((r ∘ σ) i)) =
        ∑ j : Fin N, (1 / (2 * m j)) * Δ (fun x ↦ Φ (Function.update r j x)) (r j) := by
    have hterm (i : Fin N) :
        (1 / (2 * (m ∘ σ) i)) *
            Δ (fun x ↦ Φ ((Function.update (r ∘ σ) i x) ∘ σ.symm)) ((r ∘ σ) i) =
          (1 / (2 * m (σ i))) * Δ (fun x ↦ Φ (Function.update r (σ i) x)) (r (σ i)) := by
      simp_rw [update_comp_equiv_symm]; rfl
    rw [sum_congr rfl fun i _ ↦ hterm i]
    exact Equiv.sum_comp σ fun j ↦ (1 / (2 * m j)) * Δ (fun x ↦ Φ (Function.update r j x)) (r j)
  rw [h1, show (fun t : EuclideanSpace ℝ (Fin D) ↦ Φ ((fun i ↦ (r ∘ σ) i + t) ∘ σ.symm)) =
      fun t ↦ Φ (fun j ↦ r j + t) from funext fun t ↦ congrArg Φ (funext fun j ↦ by simp)]

/-- Permutation invariance of the relative quantum Schrödinger operator `nBodyHarmonicOp`. -/
theorem nBodyHarmonicOp_comp_equiv {N D : ℕ} (σ : Equiv.Perm (Fin N)) (m k : Fin N → ℝ)
    (g : Fin N → Fin N → ℝ) (Φ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin D)) :
    nBodyHarmonicOp (m ∘ σ) (k ∘ σ)
        (fun i j ↦ if σ i < σ j then g (σ i) (σ j) else g (σ j) (σ i))
        (fun q ↦ Φ (q ∘ σ.symm)) (r ∘ σ) =
      nBodyHarmonicOp m k g Φ r := by
  rw [nBodyHarmonicOp_apply, nBodyHarmonicOp_apply, nBodyRelKineticOp_comp_equiv,
    nBodyHarmonicPotential_comp_equiv, show (r ∘ σ) ∘ σ.symm = r from funext fun j ↦ by simp]

/-- Permutation invariance of `nBodyHarmonicOp` for symmetric pairwise couplings `g`. -/
theorem nBodyHarmonicOp_comp_equiv_of_symm {N D : ℕ} (σ : Equiv.Perm (Fin N)) (m k : Fin N → ℝ)
    {g : Fin N → Fin N → ℝ} (hg : ∀ a b, g a b = g b a)
    (Φ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin D)) :
    nBodyHarmonicOp (m ∘ σ) (k ∘ σ) (fun i j ↦ g (σ i) (σ j))
        (fun q ↦ Φ (q ∘ σ.symm)) (r ∘ σ) =
      nBodyHarmonicOp m k g Φ r := by
  simpa only [show (fun i j ↦ if σ i < σ j then g (σ i) (σ j) else g (σ j) (σ i)) =
      fun i j ↦ g (σ i) (σ j) from funext₂ fun i j ↦ by split_ifs <;> [rfl; exact hg _ _]] using
    nBodyHarmonicOp_comp_equiv σ m k g Φ r

/-- Smoothness and eigenfunction transfer under particle relabeling `σ`. -/
theorem nBodyHarmonicEigenfun_comp_equiv {N D : ℕ} (σ : Equiv.Perm (Fin N)) (m k : Fin N → ℝ)
    (g : Fin N → Fin N → ℝ) {Φ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ} {E : ℝ}
    (hΦ_smooth : ContDiff ℝ ⊤ Φ) (hΦ_trans : ∀ r c, Φ (fun i ↦ r i + c) = Φ r)
    (hΦ_ne : ∃ r, Φ r ≠ 0) (hΦ_eig : ∀ r, nBodyHarmonicOp m k g Φ r = E * Φ r) :
    let Φσ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ := fun q ↦ Φ (q ∘ σ.symm)
    ContDiff ℝ ⊤ Φσ ∧ (∀ r c, Φσ (fun i ↦ r i + c) = Φσ r) ∧ (∃ r, Φσ r ≠ 0) ∧
      ∀ r, nBodyHarmonicOp (m ∘ σ) (k ∘ σ)
        (fun i j ↦ if σ i < σ j then g (σ i) (σ j) else g (σ j) (σ i)) Φσ r = E * Φσ r := by
  let L := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin D)) σ
  have hL : (fun q ↦ Φ (q ∘ σ.symm)) = Φ ∘ L := funext fun q ↦ congrArg Φ <| by
    ext j; simp [L, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft]
  refine ⟨hL ▸ hΦ_smooth.comp L.toContinuousLinearMap.contDiff, fun r c ↦ ?_, ?_, fun r ↦ ?_⟩
  · simpa [Function.comp_def] using hΦ_trans (r ∘ σ.symm) c
  · obtain ⟨r₀, hr₀⟩ := hΦ_ne
    exact ⟨r₀ ∘ σ, by simpa [show (r₀ ∘ σ) ∘ σ.symm = r₀ from funext fun j ↦ by simp] using hr₀⟩
  · rw [show r = (r ∘ σ.symm) ∘ σ from funext fun j ↦ by simp,
      nBodyHarmonicOp_comp_equiv σ m k g Φ, hΦ_eig]
    exact congrArg (E * Φ ·) (funext fun j ↦ by simp)

/-! ### 2. One-Body Proportionality (`k i = ρ * (m₀ * α i)`) -/

private lemma sum_Iic_eq_seqJacobiPartialSum {N : ℕ} (f : Fin N → ℝ) (m : Fin N) :
    ∑ l ∈ Iic m, f l = seqJacobiPartialSum f (m.1 + 1) := by
  rw [seqJacobiPartialSum_def, ← sum_filter]; congr 1; ext l
  simp only [mem_Iic, mem_filter, mem_univ, true_and, Fin.le_def]; omega

private lemma matF_off_factor_zero {N : ℕ} {α : Fin N → ℝ} (ρ m₀ : ℝ) (j : Fin (N - 1)) :
    (∑ l ∈ Iic (⟨j.1, by omega⟩ : Fin N), ρ * (m₀ * α l)) * α ⟨j.1 + 1, by omega⟩ -
      (ρ * (m₀ * α ⟨j.1 + 1, by omega⟩)) * seqJacobiPartialSum α (j.1 + 1) = 0 := by
  have hsum : ∑ l ∈ Iic (⟨j.1, by omega⟩ : Fin N), ρ * (m₀ * α l) =
      ρ * m₀ * seqJacobiPartialSum α (j.1 + 1) := by
    simp_rw [← mul_assoc, ← mul_sum, sum_Iic_eq_seqJacobiPartialSum]
  rw [hsum]; ring

/-- Diagonalization of `matF` under the one-body proportionality condition
`k i = ρ * (m₀ * α i)`: `matF α k = Matrix.diagonal (fun _ ↦ ρ * m₀)`. -/
theorem matF_eq_diagonal_of_proportional {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a)
    (ρ m₀ : ℝ) :
    matF α (fun i ↦ ρ * (m₀ * α i)) = Matrix.diagonal (fun _ ↦ ρ * m₀) := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [matF_of_gt hα _ i j hij, matF_off_factor_zero, zero_div, mul_zero,
      Matrix.diagonal_apply_ne _ hij.ne]
  · have hN : 0 < N := by have := i.isLt; omega
    have hM1 := seqJacobiPartialSum_ne_zero hα (by omega : 0 < i.1 + 1) hN
    have hM2 := seqJacobiPartialSum_ne_zero hα (by omega : 0 < i.1 + 2) hN
    have ha : α ⟨i.1 + 1, by omega⟩ ≠ 0 := (hα _).ne'
    have hsum : ∑ l ∈ Iic (⟨i.1, by omega⟩ : Fin N), ρ * (m₀ * α l) =
        ρ * m₀ * seqJacobiPartialSum α (i.1 + 1) := by
      simp_rw [← mul_assoc, ← mul_sum, sum_Iic_eq_seqJacobiPartialSum]
    rw [matF_diag hα _ i, hsum, Matrix.diagonal_apply_eq,
      seqJacobiPartialSum_succ α (by omega : i.1 + 1 < N)]
    rw [seqJacobiPartialSum_succ α (by omega : i.1 + 1 < N)] at hM2
    field_simp [hM1, hM2, ha]
  · rw [matF_of_lt hα _ i j hji, matF_off_factor_zero, zero_div, mul_zero,
      Matrix.diagonal_apply_ne _ hji.ne']

/-- Every eigenvalue of `matF` under `k i = ρ * (m₀ * α i)` equals `ρ * m₀`. -/
theorem isHermitian_matF_eigenvalues_of_proportional {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a)
    (ρ m₀ : ℝ) (i : Fin (N - 1)) :
    (isHermitian_matF α (fun a ↦ ρ * (m₀ * α a))).eigenvalues i = ρ * m₀ :=
  isHermitian_diagonal_const_eigenvalues (isHermitian_matF α _)
    (matF_eq_diagonal_of_proportional hα ρ m₀) i

/-! ### 3. Two-Body Proportionality (`g i j = g 0 j * (α i / α 0)`) -/

/-- Closed-form diagonal eigenvalues of $\mathbb{G}$ under the two-body proportionality condition
$g_{ij} = g_{1j} \alpha_i / \alpha_1$ (`main.tex` line 118). -/
noncomputable def twoBodyPropEigenvalue {N : ℕ} (α : Fin N → ℝ) (g : Fin N → Fin N → ℝ)
    (i : Fin (N - 1)) : ℝ :=
  ((∑ l ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), g ⟨0, by have := i.isLt; omega⟩ l) *
        α ⟨i.1 + 1, by omega⟩ +
      g ⟨0, by have := i.isLt; omega⟩ ⟨i.1 + 1, by omega⟩ * seqJacobiPartialSum α (i.1 + 2)) /
    (α ⟨0, by have := i.isLt; omega⟩ * α ⟨i.1 + 1, by omega⟩)

/-- Defining equation for `twoBodyPropEigenvalue`. -/
theorem twoBodyPropEigenvalue_def {N : ℕ} (α : Fin N → ℝ) (g : Fin N → Fin N → ℝ) :
    twoBodyPropEigenvalue α g = fun i ↦
      ((∑ l ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), g ⟨0, by have := i.isLt; omega⟩ l) *
            α ⟨i.1 + 1, by omega⟩ +
          g ⟨0, by have := i.isLt; omega⟩ ⟨i.1 + 1, by omega⟩ *
            seqJacobiPartialSum α (i.1 + 2)) /
        (α ⟨0, by have := i.isLt; omega⟩ * α ⟨i.1 + 1, by omega⟩) :=
  funext fun i ↦ twoBodyPropEigenvalue.eq_1 α g i

/-- Evaluation formula for `twoBodyPropEigenvalue`. -/
@[simp, grind =]
theorem twoBodyPropEigenvalue_apply {N : ℕ} (α : Fin N → ℝ) (g : Fin N → Fin N → ℝ)
    (i : Fin (N - 1)) :
    twoBodyPropEigenvalue α g i =
      ((∑ l ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), g ⟨0, by have := i.isLt; omega⟩ l) *
            α ⟨i.1 + 1, by omega⟩ +
          g ⟨0, by have := i.isLt; omega⟩ ⟨i.1 + 1, by omega⟩ *
            seqJacobiPartialSum α (i.1 + 2)) /
        (α ⟨0, by have := i.isLt; omega⟩ * α ⟨i.1 + 1, by omega⟩) :=
  twoBodyPropEigenvalue.eq_1 α g i

private lemma sum_Iic_prop {N : ℕ} {α : Fin N → ℝ} {g : Fin N → Fin N → ℝ}
    (hg : ∀ i j : Fin N, i < j → g i j = g ⟨0, Fin.pos i⟩ j * (α i / α ⟨0, Fin.pos i⟩))
    {m p : Fin N} (hm : m < p) :
    ∑ l ∈ Iic m, g l p =
      (g ⟨0, Fin.pos m⟩ p / α ⟨0, Fin.pos m⟩) * seqJacobiPartialSum α (m.1 + 1) := by
  calc ∑ l ∈ Iic m, g l p
      = ∑ l ∈ Iic m, (g ⟨0, Fin.pos m⟩ p / α ⟨0, Fin.pos m⟩) * α l :=
          sum_congr rfl fun l hl ↦ by
            rw [hg l p (lt_of_le_of_lt (mem_Iic.mp hl) hm)]; ring
    _ = (g ⟨0, Fin.pos m⟩ p / α ⟨0, Fin.pos m⟩) * seqJacobiPartialSum α (m.1 + 1) := by
          rw [← mul_sum, sum_Iic_eq_seqJacobiPartialSum]

private lemma sum_Ioi_prop {N : ℕ} {α : Fin N → ℝ} {g : Fin N → Fin N → ℝ}
    (hg : ∀ i j : Fin N, i < j → g i j = g ⟨0, Fin.pos i⟩ j * (α i / α ⟨0, Fin.pos i⟩))
    (a b : Fin N) (hab : a ≤ b) :
    ∑ l ∈ Ioi b, g a l = (α a / α ⟨0, Fin.pos a⟩) * ∑ l ∈ Ioi b, g ⟨0, Fin.pos a⟩ l := by
  rw [mul_sum]; refine sum_congr rfl fun l hl ↦ ?_
  rw [hg a l (lt_of_le_of_lt hab (mem_Ioi.mp hl))]; ring

private lemma sum_Ici_sum_Iic_prop {N : ℕ} {α : Fin N → ℝ} {g : Fin N → Fin N → ℝ}
    (hg : ∀ i j : Fin N, i < j → g i j = g ⟨0, Fin.pos i⟩ j * (α i / α ⟨0, Fin.pos i⟩))
    (m k : Fin (N - 1)) (hmk : m.1 ≤ k.1) :
    ∑ p ∈ Ici (⟨k.1 + 1, by omega⟩ : Fin N), ∑ l ∈ Iic (⟨m.1, by omega⟩ : Fin N), g l p =
      ((g ⟨0, by have := k.isLt; omega⟩ ⟨k.1 + 1, by omega⟩ +
          ∑ p ∈ Ioi (⟨k.1 + 1, by omega⟩ : Fin N), g ⟨0, by have := k.isLt; omega⟩ p) /
          α ⟨0, by have := k.isLt; omega⟩) * seqJacobiPartialSum α (m.1 + 1) := by
  have hinner (p : Fin N) (hp : p ∈ Ici (⟨k.1 + 1, by omega⟩ : Fin N)) :
      ∑ l ∈ Iic (⟨m.1, by omega⟩ : Fin N), g l p =
        (g ⟨0, by have := k.isLt; omega⟩ p / α ⟨0, by have := k.isLt; omega⟩) *
          seqJacobiPartialSum α (m.1 + 1) := by
    have hp_ge : k.1 + 1 ≤ p.1 := by simpa using Fin.le_def.mp (mem_Ici.mp hp)
    exact sum_Iic_prop hg (Fin.lt_def.mpr (by dsimp; omega))
  rw [sum_congr rfl hinner, ← sum_mul, ← sum_div,
    show Ici (⟨k.1 + 1, by omega⟩ : Fin N) =
        insert ⟨k.1 + 1, by omega⟩ (Ioi (⟨k.1 + 1, by omega⟩ : Fin N)) from by
      ext p; simp [le_iff_eq_or_lt],
    sum_insert (by simp)]

private lemma matG_off_factor_zero {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a)
    {g : Fin N → Fin N → ℝ}
    (hg : ∀ i j : Fin N, i < j → g i j = g ⟨0, Fin.pos i⟩ j * (α i / α ⟨0, Fin.pos i⟩))
    {j i : Fin (N - 1)} (hji : j < i) :
    α ⟨j.1 + 1, by omega⟩ * seqJacobiPartialSum α (i.1 + 1) *
        (∑ l ∈ Iic (⟨j.1, by omega⟩ : Fin N), g l ⟨i.1 + 1, by omega⟩) -
      α ⟨i.1 + 1, by omega⟩ * seqJacobiPartialSum α (j.1 + 1) *
        (∑ l ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), g ⟨j.1 + 1, by omega⟩ l) +
      α ⟨i.1 + 1, by omega⟩ * α ⟨j.1 + 1, by omega⟩ *
        (∑ m ∈ Ici (⟨i.1 + 1, by omega⟩ : Fin N), ∑ l ∈ Iic (⟨j.1, by omega⟩ : Fin N), g l m) -
      seqJacobiPartialSum α (i.1 + 2) * seqJacobiPartialSum α (j.1 + 1) *
        g ⟨j.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩ = 0 := by
  have hlt_ji : j.1 < i.1 := Fin.lt_def.mp hji
  have ha0 : α ⟨0, by have := i.isLt; omega⟩ ≠ 0 := (hα _).ne'
  rw [sum_Iic_prop hg (Fin.lt_def.mpr (by dsimp; omega)),
    sum_Ioi_prop hg ⟨j.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Fin.le_def.mpr (by dsimp; omega)),
    sum_Ici_sum_Iic_prop hg j i hlt_ji.le,
    hg ⟨j.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega)),
    seqJacobiPartialSum_succ α (by omega : i.1 + 1 < N)]
  ring

/-- Diagonalization of `matG` under the two-body proportionality condition
`g i j = g 0 j * (α i / α 0)` (`i < j`). -/
theorem matG_eq_diagonal_of_proportional {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a)
    {g : Fin N → Fin N → ℝ}
    (hg : ∀ i j : Fin N, i < j → g i j = g ⟨0, Fin.pos i⟩ j * (α i / α ⟨0, Fin.pos i⟩)) :
    matG α g = Matrix.diagonal (twoBodyPropEigenvalue α g) := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [matG_of_gt hα g i j hij, matG_off_factor_zero hα hg hij, mul_zero,
      Matrix.diagonal_apply_ne _ hij.ne]
  · have hN : 0 < N := by have := i.isLt; omega
    have ha0 : α ⟨0, hN⟩ ≠ 0 := (hα _).ne'
    have hai : α ⟨i.1 + 1, by omega⟩ ≠ 0 := (hα _).ne'
    have hM1 := seqJacobiPartialSum_ne_zero hα (by omega : 0 < i.1 + 1) hN
    have hM2 := seqJacobiPartialSum_ne_zero hα (by omega : 0 < i.1 + 2) hN
    have hS2 :
        ∑ m ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N),
            ∑ l ∈ Iic (⟨i.1 + 1, by omega⟩ : Fin N), g l m =
          ((∑ m ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), g ⟨0, hN⟩ m) / α ⟨0, hN⟩) *
            seqJacobiPartialSum α (i.1 + 2) := by
      rw [sum_congr rfl fun m hm ↦ sum_Iic_prop hg (mem_Ioi.mp hm), ← sum_mul, ← sum_div]
    rw [matG_diag hα g i, sum_Ici_sum_Iic_prop hg i i le_rfl, hS2,
      sum_Iic_prop hg (Fin.lt_def.mpr (by dsimp; omega)),
      sum_Ioi_prop hg ⟨i.1 + 1, by omega⟩ _ le_rfl, Matrix.diagonal_apply_eq,
      twoBodyPropEigenvalue_apply]
    rw [seqJacobiPartialSum_succ α (by omega : i.1 + 1 < N)] at hM2 ⊢
    field_simp [ha0, hai, hM1, hM2]; ring
  · rw [matG_of_lt hα g i j hji, matG_off_factor_zero hα hg hji, mul_zero,
      Matrix.diagonal_apply_ne _ hji.ne']

/-- The multiset of eigenvalues of `matG α g` under two-body proportionality coincides with the
multiset of values of `twoBodyPropEigenvalue α g`. -/
theorem isHermitian_matG_eigenvalues_multiset_of_proportional {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ a, 0 < α a) {g : Fin N → Fin N → ℝ}
    (hg : ∀ i j : Fin N, i < j → g i j = g ⟨0, Fin.pos i⟩ j * (α i / α ⟨0, Fin.pos i⟩)) :
    Multiset.map (isHermitian_matG α g).eigenvalues univ.val =
      Multiset.map (twoBodyPropEigenvalue α g) univ.val :=
  isHermitian_diagonal_eigenvalues_multiset (isHermitian_matG α g)
    (matG_eq_diagonal_of_proportional hα hg)

/-- The real spectrum of `matG α g` under two-body proportionality equals
`Set.range (twoBodyPropEigenvalue α g)`. -/
theorem isHermitian_matG_spectrum_of_proportional {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a)
    {g : Fin N → Fin N → ℝ}
    (hg : ∀ i j : Fin N, i < j → g i j = g ⟨0, Fin.pos i⟩ j * (α i / α ⟨0, Fin.pos i⟩)) :
    spectrum ℝ (matG α g) = Set.range (twoBodyPropEigenvalue α g) :=
  isHermitian_diagonal_spectrum (isHermitian_matG α g) (matG_eq_diagonal_of_proportional hα hg)

/-- Every eigenvalue of `matG α g` under two-body proportionality lies in
`Set.range (twoBodyPropEigenvalue α g)`. -/
theorem isHermitian_matG_eigenvalues_of_proportional_mem {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ a, 0 < α a) {g : Fin N → Fin N → ℝ}
    (hg : ∀ i j : Fin N, i < j → g i j = g ⟨0, Fin.pos i⟩ j * (α i / α ⟨0, Fin.pos i⟩))
    (i : Fin (N - 1)) :
    (isHermitian_matG α g).eigenvalues i ∈ Set.range (twoBodyPropEigenvalue α g) := by
  rw [← isHermitian_matG_spectrum_of_proportional hα hg]
  exact (isHermitian_matG α g).eigenvalues_mem_spectrum_real i

/-! ### 4. Combined Diagonalization, Classical Decoupling, and Quantum Energies -/

/-- Diagonalization of the total Jacobi interaction matrix `matJ` under both proportionality
conditions (`main.tex` Eqs. (123)–(126)). -/
theorem matJ_eq_diagonal_of_proportional {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a)
    (ρ m₀ : ℝ) {g : Fin N → Fin N → ℝ}
    (hg : ∀ i j : Fin N, i < j → g i j = g ⟨0, Fin.pos i⟩ j * (α i / α ⟨0, Fin.pos i⟩)) :
    matJ α (fun i ↦ ρ * (m₀ * α i)) g =
      Matrix.diagonal (fun i ↦ ρ * m₀ + twoBodyPropEigenvalue α g i) := by
  rw [matJ_def, matF_eq_diagonal_of_proportional hα ρ m₀, matG_eq_diagonal_of_proportional hα hg,
    Matrix.diagonal_add]

/-- Direct classical Hamiltonian decoupling without eigenbasis rotation whenever
`matJ α k g = Matrix.diagonal d` with `∀ i, 0 ≤ d i`. -/
theorem nBodyHarmonicClassicalH_of_diagonal {N D : ℕ} {m₀ : ℝ} (hm₀ : 0 < m₀)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (k : Fin N → ℝ) (g : Fin N → Fin N → ℝ)
    {d : Fin (N - 1) → ℝ} (hdiag : matJ α k g = Matrix.diagonal d)
    (hd : ∀ i : Fin (N - 1), 0 ≤ d i) (r p : Fin N → EuclideanSpace ℝ (Fin D)) :
    let z := seqJacobiWeightedCoord α r
    let σ := seqJacobiWeightedMomentum α p
    let ω : Fin (N - 1) → ℝ := fun i ↦ Real.sqrt (2 * d i / m₀)
    nBodyHarmonicClassicalH (fun i ↦ m₀ * α i) k g r p =
      ∑ i : Fin (N - 1), (‖σ i‖ ^ 2 / (2 * m₀) + (1 / 2) * m₀ * ω i ^ 2 * ‖z i‖ ^ 2) := by
  dsimp only
  have hkin :
      ∑ i : Fin N, ‖p i‖ ^ 2 / (2 * (m₀ * α i)) -
          ‖∑ i : Fin N, p i‖ ^ 2 / (2 * totalMass (fun i ↦ m₀ * α i)) =
        ∑ i : Fin (N - 1), ‖seqJacobiWeightedMomentum α p i‖ ^ 2 / (2 * m₀) := by
    rw [sum_norm_sq_div_two_mul_mass_sub_totalMass_eq_seqJacobi hm₀ hα p, sum_div]
  have hpot :
      nBodyHarmonicPotential k g (fun i ↦ m₀ * α i) r =
        ∑ i : Fin (N - 1),
          (1 / 2) * m₀ * (Real.sqrt (2 * d i / m₀)) ^ 2 * ‖seqJacobiWeightedCoord α r i‖ ^ 2 := by
    rw [nBodyHarmonicPotential_eq_quadForm hm₀ hα k g r, hdiag]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_eq_single i (fun s _ hs ↦ by simp [Matrix.diagonal_apply_ne _ hs.symm]) (by simp),
      Matrix.diagonal_apply_eq, real_inner_self_eq_norm_sq,
      Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two (hd i)) hm₀.le)]
    field_simp [hm₀.ne']
  rw [nBodyHarmonicClassicalH_apply, hkin, hpot, ← sum_add_distrib]

/-- Direct classical Hamiltonian decoupling under the combined one-body and two-body
proportionality conditions. -/
theorem nBodyHarmonicClassicalH_of_proportional {N D : ℕ} {m₀ : ℝ} (hm₀ : 0 < m₀)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (ρ : ℝ) {g : Fin N → Fin N → ℝ}
    (hg : ∀ i j : Fin N, i < j → g i j = g ⟨0, Fin.pos i⟩ j * (α i / α ⟨0, Fin.pos i⟩))
    (hd : ∀ i : Fin (N - 1), 0 ≤ ρ + twoBodyPropEigenvalue α g i / m₀)
    (r p : Fin N → EuclideanSpace ℝ (Fin D)) :
    let z := seqJacobiWeightedCoord α r
    let σ := seqJacobiWeightedMomentum α p
    let ω : Fin (N - 1) → ℝ := fun i ↦ Real.sqrt (2 * (ρ + twoBodyPropEigenvalue α g i / m₀))
    nBodyHarmonicClassicalH (fun i ↦ m₀ * α i) (fun i ↦ ρ * (m₀ * α i)) g r p =
      ∑ i : Fin (N - 1), (‖σ i‖ ^ 2 / (2 * m₀) + (1 / 2) * m₀ * ω i ^ 2 * ‖z i‖ ^ 2) := by
  have hd' : ∀ i : Fin (N - 1), 0 ≤ ρ * m₀ + twoBodyPropEigenvalue α g i := fun i ↦ by
    have hmul := mul_nonneg hm₀.le (hd i)
    rwa [mul_add, mul_div_cancel₀ _ hm₀.ne', mul_comm m₀ ρ] at hmul
  refine (nBodyHarmonicClassicalH_of_diagonal hm₀ hα (fun i ↦ ρ * (m₀ * α i)) g
    (matJ_eq_diagonal_of_proportional hα ρ m₀ hg) hd' r p).trans (sum_congr rfl fun i _ ↦ ?_)
  dsimp only
  rw [show 2 * (ρ * m₀ + twoBodyPropEigenvalue α g i) / m₀ =
      2 * (ρ + twoBodyPropEigenvalue α g i / m₀) by field_simp [hm₀.ne']]

/-- Exact smooth normalized translation-invariant quantum eigenfunctions of `nBodyHarmonicOp`
under the combined proportionality conditions (`main.tex` Eqs. (123)–(126)). -/
theorem exists_nBodyHarmonicEigenfun_of_proportional {N D : ℕ} (hD : 1 ≤ D) {m₀ : ℝ}
    (hm₀ : 0 < m₀) {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (ρ : ℝ) {g : Fin N → Fin N → ℝ}
    (hg : ∀ i j : Fin N, i < j → g i j = g ⟨0, Fin.pos i⟩ j * (α i / α ⟨0, Fin.pos i⟩))
    (hd : ∀ i : Fin (N - 1), 0 < ρ + twoBodyPropEigenvalue α g i / m₀)
    (n l : Fin (N - 1) → ℕ) :
    ∃ (Φ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ)
      (Ψ : PiLp 2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin D)) → ℝ),
      (Φ = fun r ↦ Ψ (WithLp.toLp 2 (seqJacobiWeightedCoord α r))) ∧
      ContDiff ℝ ⊤ Ψ ∧ Integrable (fun z ↦ (Ψ z) ^ 2) ∧ (∫ z, (Ψ z) ^ 2 = 1) ∧
      ContDiff ℝ ⊤ Φ ∧ (∀ r c, Φ (fun i ↦ r i + c) = Φ r) ∧ (∃ r, Φ r ≠ 0) ∧
      ∀ r, nBodyHarmonicOp (fun i ↦ m₀ * α i) (fun i ↦ ρ * (m₀ * α i)) g Φ r =
        (Real.sqrt 2 *
          ∑ i : Fin (N - 1), Real.sqrt (ρ + twoBodyPropEigenvalue α g i / m₀) *
            Real.harmonicOscillatorQuantumFactor D (n i) (l i)) * Φ r := by
  have hd' : ∀ i : Fin (N - 1), 0 < ρ * m₀ + twoBodyPropEigenvalue α g i := fun i ↦ by
    have hmul := mul_pos hm₀ (hd i)
    rwa [mul_add, mul_div_cancel₀ _ hm₀.ne', mul_comm m₀ ρ] at hmul
  obtain ⟨Φ, Ψ, hΦ, hΨ_s, hΨ_i, hΨ_n, hΦ_s, hΦ_t, hΦ_ne, hΦ_e⟩ :=
    exists_nBodyHarmonicEigenfun_of_diagonal hD hm₀ hα (fun i ↦ ρ * (m₀ * α i)) g
      (matJ_eq_diagonal_of_proportional hα ρ m₀ hg) hd' n l
  refine ⟨Φ, Ψ, hΦ, hΨ_s, hΨ_i, hΨ_n, hΦ_s, hΦ_t, hΦ_ne, fun r ↦ ?_⟩
  rw [hΦ_e r]; congr 1; rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [show 2 * (ρ * m₀ + twoBodyPropEigenvalue α g i) / m₀ =
      2 * (ρ + twoBodyPropEigenvalue α g i / m₀) by field_simp [hm₀.ne'],
    Real.sqrt_mul zero_le_two, mul_assoc]

/-! ### 5. One-Body, Two-Body, and Mass-Product Specializations (Eqs. (130), (131), (136)) -/

private lemma twoBodyPropEigenvalue_zero {N : ℕ} (α : Fin N → ℝ) (i : Fin (N - 1)) :
    twoBodyPropEigenvalue α 0 i = 0 := by simp

/-- Pure one-body specialization (`g = 0`, `k i = ρ * (m₀ * α i)`, `0 < ρ`), recovering the
exact energy formula `main.tex` Eq. (130). -/
theorem exists_nBodyHarmonicEigenfun_oneBody {N D : ℕ} (hD : 1 ≤ D) {m₀ : ℝ} (hm₀ : 0 < m₀)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) {ρ : ℝ} (hρ : 0 < ρ) (n l : Fin (N - 1) → ℕ) :
    ∃ (Φ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ)
      (Ψ : PiLp 2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin D)) → ℝ),
      (Φ = fun r ↦ Ψ (WithLp.toLp 2 (seqJacobiWeightedCoord α r))) ∧
      ContDiff ℝ ⊤ Ψ ∧ Integrable (fun z ↦ (Ψ z) ^ 2) ∧ (∫ z, (Ψ z) ^ 2 = 1) ∧
      ContDiff ℝ ⊤ Φ ∧ (∀ r c, Φ (fun i ↦ r i + c) = Φ r) ∧ (∃ r, Φ r ≠ 0) ∧
      ∀ r, nBodyHarmonicOp (fun i ↦ m₀ * α i) (fun i ↦ ρ * (m₀ * α i)) 0 Φ r =
        (Real.sqrt (2 * ρ) *
          ∑ i : Fin (N - 1), Real.harmonicOscillatorQuantumFactor D (n i) (l i)) * Φ r := by
  obtain ⟨Φ, Ψ, hΦ, hΨ_s, hΨ_i, hΨ_n, hΦ_s, hΦ_t, hΦ_ne, hΦ_e⟩ :=
    exists_nBodyHarmonicEigenfun_of_proportional hD hm₀ hα ρ (g := 0)
      (fun _ _ _ ↦ by simp) (fun i ↦ by simpa [twoBodyPropEigenvalue_zero] using hρ) n l
  refine ⟨Φ, Ψ, hΦ, hΨ_s, hΨ_i, hΨ_n, hΦ_s, hΦ_t, hΦ_ne, fun r ↦ ?_⟩
  rw [hΦ_e r]
  simp_rw [twoBodyPropEigenvalue_zero, zero_div, add_zero, ← mul_sum, ← mul_assoc,
    ← Real.sqrt_mul zero_le_two]

/-- Pure two-body specialization (`k = 0`, `g i j = g 0 j * (α i / α 0)`), recovering the
exact energy formula `main.tex` Eq. (131) verbatim. -/
theorem exists_nBodyHarmonicEigenfun_twoBody {N D : ℕ} (hD : 1 ≤ D) {m₀ : ℝ} (hm₀ : 0 < m₀)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) {g : Fin N → Fin N → ℝ}
    (hg : ∀ i j : Fin N, i < j → g i j = g ⟨0, Fin.pos i⟩ j * (α i / α ⟨0, Fin.pos i⟩))
    (hd : ∀ i : Fin (N - 1), 0 < twoBodyPropEigenvalue α g i) (n l : Fin (N - 1) → ℕ) :
    ∃ (Φ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ)
      (Ψ : PiLp 2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin D)) → ℝ),
      (Φ = fun r ↦ Ψ (WithLp.toLp 2 (seqJacobiWeightedCoord α r))) ∧
      ContDiff ℝ ⊤ Ψ ∧ Integrable (fun z ↦ (Ψ z) ^ 2) ∧ (∫ z, (Ψ z) ^ 2 = 1) ∧
      ContDiff ℝ ⊤ Φ ∧ (∀ r c, Φ (fun i ↦ r i + c) = Φ r) ∧ (∃ r, Φ r ≠ 0) ∧
      ∀ r, nBodyHarmonicOp (fun i ↦ m₀ * α i) 0 g Φ r =
        (∑ i : Fin (N - 1),
          Real.sqrt (2 *
            ((∑ l ∈ Ioi (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin N),
                  g ⟨0, by have := i.isLt; omega⟩ l) *
                α ⟨i.1 + 1, by have := i.isLt; omega⟩ +
              g ⟨0, by have := i.isLt; omega⟩ ⟨i.1 + 1, by have := i.isLt; omega⟩ *
                seqJacobiPartialSum α (i.1 + 2)) /
            (m₀ * α ⟨0, by have := i.isLt; omega⟩ * α ⟨i.1 + 1, by have := i.isLt; omega⟩)) *
            Real.harmonicOscillatorQuantumFactor D (n i) (l i)) * Φ r := by
  obtain ⟨Φ, Ψ, hΦ, hΨ_s, hΨ_i, hΨ_n, hΦ_s, hΦ_t, hΦ_ne, hΦ_e⟩ :=
    exists_nBodyHarmonicEigenfun_of_proportional hD hm₀ hα 0 hg
      (fun i ↦ by simpa only [zero_add] using div_pos (hd i) hm₀) n l
  refine ⟨Φ, Ψ, hΦ, hΨ_s, hΨ_i, hΨ_n, hΦ_s, hΦ_t, hΦ_ne, fun r ↦ ?_⟩
  rw [show (fun i : Fin N ↦ (0 : ℝ) * (m₀ * α i)) = 0 from funext fun _ ↦ zero_mul _] at hΦ_e
  rw [hΦ_e r]; congr 1; rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [zero_add, ← mul_assoc, ← Real.sqrt_mul zero_le_two, twoBodyPropEigenvalue_apply]
  congr 2; ring

private lemma sum_Ioi_add_seqJacobiPartialSum {N : ℕ} (f : Fin N → ℝ) (i : Fin (N - 1)) :
    (∑ l ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), f l) + seqJacobiPartialSum f (i.1 + 2) =
      totalMass f := by
  rw [← sum_Iic_eq_seqJacobiPartialSum f ⟨i.1 + 1, by omega⟩, totalMass_def, add_comm]
  rw [← sum_union (disjoint_left.mpr fun l hl1 hl2 ↦ (mem_Iic.mp hl1).not_gt (mem_Ioi.mp hl2)),
    show Iic (⟨i.1 + 1, by omega⟩ : Fin N) ∪ Ioi (⟨i.1 + 1, by omega⟩ : Fin N) = univ by
      ext l; simp [le_or_gt]]

/-- Simplification of `twoBodyPropEigenvalue` for mass-product couplings
`g i j = β * (m₀ * α i) * (m₀ * α j)`. -/
theorem twoBodyPropEigenvalue_of_massProd {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a)
    (β m₀ : ℝ) (i : Fin (N - 1)) :
    twoBodyPropEigenvalue α (fun a b ↦ β * (m₀ * α a) * (m₀ * α b)) i =
      β * m₀ * totalMass (fun a ↦ m₀ * α a) := by
  have ha0 : α ⟨0, by have := i.isLt; omega⟩ ≠ 0 := (hα _).ne'
  have hai : α ⟨i.1 + 1, by omega⟩ ≠ 0 := (hα _).ne'
  rw [twoBodyPropEigenvalue_apply, totalMass_def,
    show ∑ l ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N),
        β * (m₀ * α ⟨0, by have := i.isLt; omega⟩) * (m₀ * α l) =
      β * m₀ ^ 2 * α ⟨0, by have := i.isLt; omega⟩ *
        ∑ l ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), α l by
      rw [mul_sum]; exact sum_congr rfl fun l _ ↦ by ring,
    show ∑ a : Fin N, m₀ * α a =
      m₀ * ((∑ l ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), α l) + seqJacobiPartialSum α (i.1 + 2)) by
      rw [← mul_sum, ← totalMass_def, sum_Ioi_add_seqJacobiPartialSum]]
  field_simp [ha0, hai]

/-- Diagonalization of `matG` for mass-product couplings `g i j = β * (m₀ * α i) * (m₀ * α j)`. -/
theorem matG_eq_diagonal_of_massProd {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a) (β m₀ : ℝ) :
    matG α (fun i j ↦ β * (m₀ * α i) * (m₀ * α j)) =
      Matrix.diagonal (fun _ ↦ β * m₀ * totalMass (fun i ↦ m₀ * α i)) := by
  have hg : ∀ i j : Fin N, i < j →
      β * (m₀ * α i) * (m₀ * α j) =
        (β * (m₀ * α ⟨0, Fin.pos i⟩) * (m₀ * α j)) * (α i / α ⟨0, Fin.pos i⟩) :=
    fun i j _ ↦ by field_simp [(hα ⟨0, Fin.pos i⟩).ne']
  rw [matG_eq_diagonal_of_proportional hα hg]
  ext a b; by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, twoBodyPropEigenvalue_of_massProd hα]
  · simp [Matrix.diagonal_apply_ne _ hab]

/-- Mass-product specialization (`k = 0`, `g i j = β * (m₀ * α i) * (m₀ * α j)`, `0 < β`),
recovering `main.tex` Eq. (136). -/
theorem exists_nBodyHarmonicEigenfun_of_massProd {N D : ℕ} (hD : 1 ≤ D) {m₀ : ℝ} (hm₀ : 0 < m₀)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) {β : ℝ} (hβ : 0 < β) (n l : Fin (N - 1) → ℕ) :
    ∃ (Φ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ)
      (Ψ : PiLp 2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin D)) → ℝ),
      (Φ = fun r ↦ Ψ (WithLp.toLp 2 (seqJacobiWeightedCoord α r))) ∧
      ContDiff ℝ ⊤ Ψ ∧ Integrable (fun z ↦ (Ψ z) ^ 2) ∧ (∫ z, (Ψ z) ^ 2 = 1) ∧
      ContDiff ℝ ⊤ Φ ∧ (∀ r c, Φ (fun i ↦ r i + c) = Φ r) ∧ (∃ r, Φ r ≠ 0) ∧
      ∀ r, nBodyHarmonicOp (fun i ↦ m₀ * α i) 0 (fun i j ↦ β * (m₀ * α i) * (m₀ * α j)) Φ r =
        (Real.sqrt (2 * β * totalMass (fun i ↦ m₀ * α i)) *
          ∑ i : Fin (N - 1), Real.harmonicOscillatorQuantumFactor D (n i) (l i)) * Φ r := by
  let g : Fin N → Fin N → ℝ := fun i j ↦ β * (m₀ * α i) * (m₀ * α j)
  have hg : ∀ i j : Fin N, i < j → g i j = g ⟨0, Fin.pos i⟩ j * (α i / α ⟨0, Fin.pos i⟩) :=
    fun i j _ ↦ by dsimp only [g]; field_simp [(hα ⟨0, Fin.pos i⟩).ne']
  have hd : ∀ i : Fin (N - 1), 0 < (0 : ℝ) + twoBodyPropEigenvalue α g i / m₀ := fun i ↦ by
    have hN : 0 < N := by have := i.isLt; omega
    have hM := totalMass_pos hN fun a ↦ mul_pos hm₀ (hα a)
    rw [zero_add, twoBodyPropEigenvalue_of_massProd hα β m₀ i]
    exact div_pos (mul_pos (mul_pos hβ hm₀) hM) hm₀
  obtain ⟨Φ, Ψ, hΦ, hΨ_s, hΨ_i, hΨ_n, hΦ_s, hΦ_t, hΦ_ne, hΦ_e⟩ :=
    exists_nBodyHarmonicEigenfun_of_proportional hD hm₀ hα 0 hg hd n l
  refine ⟨Φ, Ψ, hΦ, hΨ_s, hΨ_i, hΨ_n, hΦ_s, hΦ_t, hΦ_ne, fun r ↦ ?_⟩
  rw [show (fun i : Fin N ↦ (0 : ℝ) * (m₀ * α i)) = 0 from funext fun _ ↦ zero_mul _] at hΦ_e
  rw [hΦ_e r]; congr 1
  have hsum :
      (∑ i : Fin (N - 1), Real.sqrt (0 + twoBodyPropEigenvalue α g i / m₀) *
          Real.harmonicOscillatorQuantumFactor D (n i) (l i)) =
        Real.sqrt (β * totalMass (fun a ↦ m₀ * α a)) *
          ∑ i : Fin (N - 1), Real.harmonicOscillatorQuantumFactor D (n i) (l i) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
    rw [zero_add, twoBodyPropEigenvalue_of_massProd hα β m₀ i,
      show β * m₀ * totalMass (fun a ↦ m₀ * α a) / m₀ =
        β * totalMass (fun a ↦ m₀ * α a) by field_simp [hm₀.ne']]
  rw [hsum, ← mul_assoc (Real.sqrt 2), ← Real.sqrt_mul zero_le_two, ← mul_assoc 2 β]

/-! ### 6. Concrete Three-Body Non-Vacuity Witnesses (`α = ![1, 2, 3]`, `m₀ = 1`) -/

private lemma alpha3_pos : ∀ a : Fin 3, 0 < (![1, 2, 3] : Fin 3 → ℝ) a := fun a ↦ by
  fin_cases a <;> norm_num

private lemma twoBodyPropEigenvalue_three (g : Fin 3 → Fin 3 → ℝ) :
    twoBodyPropEigenvalue (![1, 2, 3] : Fin 3 → ℝ) g 0 = (g 0 2 * 2 + g 0 1 * 3) / 2 ∧
      twoBodyPropEigenvalue (![1, 2, 3] : Fin 3 → ℝ) g 1 = 2 * g 0 2 := by
  have hp2 : seqJacobiPartialSum (![1, 2, 3] : Fin 3 → ℝ) 2 = 3 := by
    simp only [seqJacobiPartialSum_def, Fin.sum_univ_three]; norm_num
  have hp3 : seqJacobiPartialSum (![1, 2, 3] : Fin 3 → ℝ) 3 = 6 := by
    simp only [seqJacobiPartialSum_def, Fin.sum_univ_three]; norm_num
  constructor
  · rw [twoBodyPropEigenvalue_apply]; dsimp
    rw [hp2, show Ioi (1 : Fin 3) = {2} from by decide, sum_singleton]; norm_num
  · rw [twoBodyPropEigenvalue_apply]; dsimp
    rw [hp3, show Ioi (2 : Fin 3) = ∅ from by decide, sum_empty]; norm_num; ring

private lemma combined_three_witness_aux (ρ a b : ℝ) (ha0 : 0 < ρ + (b + 3 / 2 * a))
    (hb0 : 0 < ρ + 2 * b) :
    let α : Fin 3 → ℝ := ![1, 2, 3]
    let k : Fin 3 → ℝ := fun i ↦ ρ * (1 * α i)
    let g : Fin 3 → Fin 3 → ℝ := ![![0, a, b], ![a, 0, 2 * b], ![b, 2 * b, 0]]
    matJ α k g = Matrix.diagonal ![ρ + (b + 3 / 2 * a), ρ + 2 * b] ∧
      (∀ i : Fin 2, 0 < ρ + twoBodyPropEigenvalue α g i / 1) ∧
      ∃ Φ : (Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ,
        ContDiff ℝ ⊤ Φ ∧ (∀ r c, Φ (fun i ↦ r i + c) = Φ r) ∧ (∃ r, Φ r ≠ 0) ∧
        ∀ r, nBodyHarmonicOp (fun i ↦ 1 * α i) k g Φ r =
          (Real.sqrt 2 * (Real.sqrt (ρ + (b + 3 / 2 * a)) + Real.sqrt (ρ + 2 * b)) *
            (3 / 2)) * Φ r := by
  intro α k g
  have hg : ∀ i j : Fin 3, i < j → g i j = g ⟨0, Fin.pos i⟩ j * (α i / α ⟨0, Fin.pos i⟩) :=
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [α, g]
      ring
  have hlam0 : twoBodyPropEigenvalue α g 0 = b + 3 / 2 * a := by
    rw [(twoBodyPropEigenvalue_three g).1]; dsimp [g]; ring
  have hlam1 : twoBodyPropEigenvalue α g 1 = 2 * b := by
    rw [(twoBodyPropEigenvalue_three g).2]; dsimp [g]
  have hd : ∀ i : Fin 2, 0 < ρ + twoBodyPropEigenvalue α g i / 1 := fun i ↦ by
    fin_cases i <;> dsimp <;> [rw [hlam0]; rw [hlam1]] <;> simpa [div_one]
  refine ⟨?_, hd, ?_⟩
  · rw [matJ_eq_diagonal_of_proportional alpha3_pos ρ 1 hg]
    ext p q
    fin_cases p <;> fin_cases q <;> dsimp <;>
      simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true]
    · simp only [Matrix.cons_val_zero]; rw [hlam0]; ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; rw [hlam1]; ring
  · obtain ⟨Φ, -, -, -, -, -, hΦ_s, hΦ_t, hΦ_ne, hΦ_e⟩ :=
      exists_nBodyHarmonicEigenfun_of_proportional (D := 3) (by decide) one_pos alpha3_pos ρ hg
        hd (fun _ ↦ 0) (fun _ ↦ 0)
    refine ⟨Φ, hΦ_s, hΦ_t, hΦ_ne, fun r ↦ ?_⟩
    rw [hΦ_e r]; congr 1; rw [Fin.sum_univ_two, hlam0, hlam1]
    simp only [Real.harmonicOscillatorQuantumFactor_of_two_le (by decide : 2 ≤ 3), div_one]
    norm_num; ring

/-- Non-vacuity witness for the combined proportional case on `N = 3`, `α = ![1, 2, 3]`,
`m₀ = 1`, `D = 3` with strictly positive couplings `k_i > 0` and `g_{ij} ≥ 0`. -/
theorem combined_pos_three_witness :
    let α : Fin 3 → ℝ := ![1, 2, 3]
    let m₀ : ℝ := 1
    let ρ : ℝ := 1
    let k : Fin 3 → ℝ := fun i ↦ ρ * (m₀ * α i)
    let g : Fin 3 → Fin 3 → ℝ := ![![0, 2, 4], ![2, 0, 8], ![4, 8, 0]]
    (∀ i, 0 < k i) ∧ (∀ i j, 0 ≤ g i j) ∧ matJ α k g = Matrix.diagonal ![8, 9] ∧
      (∀ i : Fin 2, 0 < ρ + twoBodyPropEigenvalue α g i / m₀) ∧
      ∃ Φ : (Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ,
        ContDiff ℝ ⊤ Φ ∧ (∀ r c, Φ (fun i ↦ r i + c) = Φ r) ∧ (∃ r, Φ r ≠ 0) ∧
        ∀ r, nBodyHarmonicOp (fun i ↦ m₀ * α i) k g Φ r = (6 + 9 / 2 * Real.sqrt 2) * Φ r := by
  obtain ⟨hJ, hd, Φ, hΦ_s, hΦ_t, hΦ_ne, hΦ_e⟩ :=
    combined_three_witness_aux (ρ := 1) (a := 2) (b := 4) (by norm_num) (by norm_num)
  rw [show (1 + (4 + 3 / 2 * 2) : ℝ) = 8 by norm_num,
    show (1 + 2 * 4 : ℝ) = 9 by norm_num, show (2 * 4 : ℝ) = 8 by norm_num] at hJ hΦ_e
  refine ⟨fun i ↦ by fin_cases i <;> norm_num,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num, by exact hJ, hd,
    Φ, hΦ_s, hΦ_t, hΦ_ne, fun r ↦ ?_⟩
  rw [hΦ_e r]; congr 1
  have h8 : Real.sqrt 2 * Real.sqrt 8 = 4 := by
    rw [← Real.sqrt_mul zero_le_two, show (2 : ℝ) * 8 = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [mul_add, h8, h9]; ring

/-- Non-vacuity witness for negative one-body couplings `k_i < 0` (`ρ = -1`, `g 0 1 = 6`,
`g 0 2 = 12`) yielding strictly positive squared frequencies `ω_i^2 > 0` (`main.tex` line 85). -/
theorem combined_neg_k_three_witness :
    let α : Fin 3 → ℝ := ![1, 2, 3]
    let m₀ : ℝ := 1
    let ρ : ℝ := -1
    let k : Fin 3 → ℝ := fun i ↦ ρ * (m₀ * α i)
    let g : Fin 3 → Fin 3 → ℝ := ![![0, 6, 12], ![6, 0, 24], ![12, 24, 0]]
    (∀ i, k i < 0) ∧ matJ α k g = Matrix.diagonal ![20, 23] ∧
      (∀ i : Fin 2, 0 < 2 * (ρ + twoBodyPropEigenvalue α g i / m₀)) ∧
      ∃ Φ : (Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ,
        ContDiff ℝ ⊤ Φ ∧ (∀ r c, Φ (fun i ↦ r i + c) = Φ r) ∧ (∃ r, Φ r ≠ 0) ∧
        ∀ r, nBodyHarmonicOp (fun i ↦ m₀ * α i) k g Φ r =
          (3 * Real.sqrt 10 + 3 / 2 * Real.sqrt 46) * Φ r := by
  obtain ⟨hJ, hd, Φ, hΦ_s, hΦ_t, hΦ_ne, hΦ_e⟩ :=
    combined_three_witness_aux (ρ := -1) (a := 6) (b := 12) (by norm_num) (by norm_num)
  rw [show (-1 + (12 + 3 / 2 * 6) : ℝ) = 20 by norm_num,
    show (-1 + 2 * 12 : ℝ) = 23 by norm_num, show (2 * 12 : ℝ) = 24 by norm_num] at hJ hΦ_e
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, by exact hJ,
    fun i ↦ mul_pos zero_lt_two (by simpa [show (2 * 12 : ℝ) = 24 by norm_num] using hd i),
    Φ, hΦ_s, hΦ_t, hΦ_ne, fun r ↦ ?_⟩
  rw [hΦ_e r]; congr 1
  have h40 : Real.sqrt 2 * Real.sqrt 20 = 2 * Real.sqrt 10 := by
    rw [← Real.sqrt_mul zero_le_two, show (2 : ℝ) * 20 = 2 ^ 2 * 10 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h46 : Real.sqrt 2 * Real.sqrt 23 = Real.sqrt 46 := by
    rw [← Real.sqrt_mul zero_le_two]; norm_num
  rw [mul_add, h40, h46]; ring

/-- Non-vacuity witness for the 1D mass-product specialization (`D = 1`, `β = 1`, `N = 3`,
`α = ![1, 2, 3]`, `m₀ = 1`). -/
theorem massProd_oneD_three_witness :
    let α : Fin 3 → ℝ := ![1, 2, 3]
    let m₀ : ℝ := 1
    let β : ℝ := 1
    let g : Fin 3 → Fin 3 → ℝ := fun i j ↦ β * (m₀ * α i) * (m₀ * α j)
    totalMass (fun i ↦ m₀ * α i) = 6 ∧ matG α g = Matrix.diagonal (fun _ ↦ 6) ∧
      ∃ Φ : (Fin 3 → EuclideanSpace ℝ (Fin 1)) → ℝ,
        ContDiff ℝ ⊤ Φ ∧ (∀ r c, Φ (fun i ↦ r i + c) = Φ r) ∧ (∃ r, Φ r ≠ 0) ∧
        ∀ r, nBodyHarmonicOp (fun i ↦ m₀ * α i) 0 g Φ r = (2 * Real.sqrt 3) * Φ r := by
  intro α m₀ β g
  have hM : totalMass (fun i ↦ m₀ * α i) = 6 := by
    simp only [totalMass_def, Fin.sum_univ_three]; norm_num [α, m₀]
  refine ⟨hM, ?_, ?_⟩
  · rw [matG_eq_diagonal_of_massProd alpha3_pos β m₀, hM]; norm_num [β, m₀]
  · obtain ⟨Φ, -, -, -, -, -, hΦ_s, hΦ_t, hΦ_ne, hΦ_e⟩ :=
      exists_nBodyHarmonicEigenfun_of_massProd (D := 1) le_rfl one_pos alpha3_pos
        (β := 1) one_pos (fun _ ↦ 0) (fun _ ↦ 0)
    refine ⟨Φ, hΦ_s, hΦ_t, hΦ_ne, fun r ↦ ?_⟩
    rw [hΦ_e r, hM, Fin.sum_univ_two]
    simp only [Real.harmonicOscillatorQuantumFactor_one]
    have h12 : Real.sqrt (2 * 1 * 6) = 2 * Real.sqrt 3 := by
      rw [show (2 * 1 * 6 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h12]; norm_num

end Papers.arxiv_2108_05171
