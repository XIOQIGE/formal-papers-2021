module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuzana Gavorová, "Topologically driven
   no-superposing theorem with a tight error bound", arXiv:2111.02391,
   https://arxiv.org/abs/2111.02391, DOI: https://doi.org/10.22331/q-2025-11-20-1916. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02391.VectorTomography
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup

/-!
# Explicit Pure-State Trace-Norm Tomography (`arXiv:2111.02391`, Appendix B.1)

Constructs an unconditional finite-sample pure-state trace-norm tomography algorithm (`eq:tom_tr`)
on `ℂ^d` (`d > 0`) under standard Lean axioms using explicit product-basis projective measurements
(`tomoBasisUnitary`, `tomoProdUnitary`) and Chebyshev concentration (`tomoProd_chebyshev_bound`).
Combining this with Theorem 3 yields unconditional existence of relaxed vector tomography
(`exists_relaxedVectorTomography`), and the product-basis unitary is reused directly in the
deferred-measurement random superposition circuit of Theorem 4 (`RandomSuperposition.lean`).
-/

public section

namespace Papers.arxiv_2111_02391

open Matrix Finset Metric Filter Topology
open scoped Kronecker ComplexOrder

/-! ### Unconditional Existence of Finite-Sample Pure-State Trace-Norm Tomography -/

section ExplicitTomography

/-- Single-copy tomography basis-change unitary `U_b ∈ U(d)` for `b = (j, k) ∈ Fin d × Fin d`:
- for `j = k`: the identity `I_d` (computational basis);
- for `j < k`: the real Hadamard rotation on `{j, k}` (extracting `Re ρ_{j,k}`);
- for `j > k`: the complex `Y`-basis rotation on `{k, j}` (extracting `Im ρ_{k,j}`). -/
noncomputable def tomoBasisUnitary (d : ℕ) (b : Fin d × Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun r c ↦
    if b.1 = b.2 then
      if r = c then 1 else 0
    else if b.1 < b.2 then
      if r = b.1 ∧ c = b.1 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if r = b.1 ∧ c = b.2 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if r = b.2 ∧ c = b.1 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if r = b.2 ∧ c = b.2 then -((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if r = c ∧ r ≠ b.1 ∧ r ≠ b.2 then 1
      else 0
    else
      if r = b.2 ∧ c = b.2 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if r = b.2 ∧ c = b.1 then Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if r = b.1 ∧ c = b.2 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if r = b.1 ∧ c = b.1 then -(Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))
      else if r = c ∧ r ≠ b.2 ∧ r ≠ b.1 then 1
      else 0

private theorem inv_sqrt_two_mul_self :
    (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  rfl

/-- Every single-copy tomography basis matrix `tomoBasisUnitary d b` is unitary. -/
theorem tomoBasisUnitary_mem_unitaryGroup (d : ℕ) (b : Fin d × Fin d) :
    tomoBasisUnitary d b ∈ unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext r₁ r₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ c : Fin d, tomoBasisUnitary d b r₁ c * (tomoBasisUnitary d b)ᴴ c r₂) =
    if r₁ = r₂ then 1 else 0
  have hstar_s : star (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    simp
  have hstar_I : star (Complex.I : ℂ) = -Complex.I := by simp
  by_cases heq : b.1 = b.2
  · have hsum : (∑ c : Fin d, tomoBasisUnitary d b r₁ c * (tomoBasisUnitary d b)ᴴ c r₂) =
        if r₁ = r₂ then 1 else 0 := by
      rw [Finset.sum_eq_single r₁]
      · simp [tomoBasisUnitary, heq, eq_comm]
      · intro c _ hc
        simp [tomoBasisUnitary, heq, Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hsum
  · by_cases hlt : b.1 < b.2
    · have hne : b.1 ≠ b.2 := ne_of_lt hlt
      by_cases hr1a : r₁ = b.1
      · subst hr1a
        have hsupp : ∀ c : Fin d, c ≠ b.1 → c ≠ b.2 →
            tomoBasisUnitary d b b.1 c * (tomoBasisUnitary d b)ᴴ c r₂ = 0 := fun c hc1 hc2 ↦ by
          simp [tomoBasisUnitary, heq, hlt, hc1, hc2]
        rw [Finset.sum_eq_add b.1 b.2 hne (fun c _ ⟨hc1, hc2⟩ ↦ hsupp c hc1 hc2)
          (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
        by_cases hr2a : r₂ = b.1
        · subst hr2a
          simp only [conjTranspose_apply, tomoBasisUnitary, Matrix.of_apply, heq, hlt,
            hne.symm, ↓reduceIte, and_self, and_false, hstar_s]
          rw [inv_sqrt_two_mul_self]; ring
        · by_cases hr2b : r₂ = b.2
          · subst hr2b
            simp only [conjTranspose_apply, tomoBasisUnitary, Matrix.of_apply, heq, hlt,
              hne.symm, ↓reduceIte, and_self, and_true, and_false, star_neg, hstar_s]
            ring
          · simp [conjTranspose_apply, tomoBasisUnitary, heq, hlt, hne.symm, hr2a, hr2b,
              Ne.symm hr2a]
      · by_cases hr1b : r₁ = b.2
        · subst hr1b
          have hsupp : ∀ c : Fin d, c ≠ b.1 → c ≠ b.2 →
              tomoBasisUnitary d b b.2 c * (tomoBasisUnitary d b)ᴴ c r₂ = 0 := fun c hc1 hc2 ↦ by
            simp [tomoBasisUnitary, heq, hlt, hc1, hc2, hne.symm]
          rw [Finset.sum_eq_add b.1 b.2 hne (fun c _ ⟨hc1, hc2⟩ ↦ hsupp c hc1 hc2)
            (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
          by_cases hr2a : r₂ = b.1
          · subst hr2a
            simp only [conjTranspose_apply, tomoBasisUnitary, Matrix.of_apply, heq, hlt,
              hne.symm, ↓reduceIte, and_self, and_true, and_false, hstar_s]
            ring
          · by_cases hr2b : r₂ = b.2
            · subst hr2b
              simp only [conjTranspose_apply, tomoBasisUnitary, Matrix.of_apply, heq, hlt,
                hne.symm, ↓reduceIte, and_self, and_true, and_false, star_neg, hstar_s]
              rw [mul_neg, neg_mul, neg_neg, inv_sqrt_two_mul_self]
              ring
            · simp [conjTranspose_apply, tomoBasisUnitary, heq, hlt, hne.symm, hr2a, hr2b,
                Ne.symm hr2b]
        · rw [Finset.sum_eq_single r₁]
          · by_cases hr : r₁ = r₂
            · subst hr
              simp [tomoBasisUnitary, heq, hlt, hr1a, hr1b]
            · simp [tomoBasisUnitary, heq, hlt, hr1a, hr1b, hr, Ne.symm hr]
          · intro c _ hc
            simp [tomoBasisUnitary, heq, hlt, hr1a, hr1b, Ne.symm hc]
          · intro h; exact absurd (Finset.mem_univ _) h
    · have hgt : b.2 < b.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hne : b.2 ≠ b.1 := ne_of_lt hgt
      by_cases hr1a : r₁ = b.2
      · subst hr1a
        have hsupp : ∀ c : Fin d, c ≠ b.2 → c ≠ b.1 →
            tomoBasisUnitary d b b.2 c * (tomoBasisUnitary d b)ᴴ c r₂ = 0 := fun c hc1 hc2 ↦ by
          simp [tomoBasisUnitary, heq, hlt, hc1, hc2]
        rw [Finset.sum_eq_add b.2 b.1 hne (fun c _ ⟨hc1, hc2⟩ ↦ hsupp c hc1 hc2)
          (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
        by_cases hr2a : r₂ = b.2
        · subst hr2a
          simp only [conjTranspose_apply, tomoBasisUnitary, Matrix.of_apply, heq, hlt,
            ↓reduceIte, and_self, and_false, star_mul, hstar_s, hstar_I]
          linear_combination (1 - Complex.I ^ 2) * inv_sqrt_two_mul_self -
            (2 : ℂ)⁻¹ * Complex.I_sq
        · by_cases hr2b : r₂ = b.1
          · subst hr2b
            simp only [conjTranspose_apply, tomoBasisUnitary, Matrix.of_apply, heq, hlt, hne,
              ↓reduceIte, and_self, and_true, and_false, star_neg, star_mul, hstar_s, hstar_I]
            linear_combination ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 * Complex.I_sq
          · simp [conjTranspose_apply, tomoBasisUnitary, heq, hlt, hne, hr2a, hr2b, Ne.symm hr2a]
      · by_cases hr1b : r₁ = b.1
        · subst hr1b
          have hsupp : ∀ c : Fin d, c ≠ b.2 → c ≠ b.1 →
              tomoBasisUnitary d b b.1 c * (tomoBasisUnitary d b)ᴴ c r₂ = 0 := fun c hc1 hc2 ↦ by
            simp [tomoBasisUnitary, heq, hlt, hc1, hc2]
          rw [Finset.sum_eq_add b.2 b.1 hne (fun c _ ⟨hc1, hc2⟩ ↦ hsupp c hc1 hc2)
            (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
          by_cases hr2a : r₂ = b.2
          · subst hr2a
            simp only [conjTranspose_apply, tomoBasisUnitary, Matrix.of_apply, heq, hlt, hne,
              ↓reduceIte, and_self, and_true, and_false, star_mul, hstar_s, hstar_I]
            linear_combination ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 * Complex.I_sq
          · by_cases hr2b : r₂ = b.1
            · subst hr2b
              simp only [conjTranspose_apply, tomoBasisUnitary, Matrix.of_apply, heq, hlt, hne,
                ↓reduceIte, and_self, and_true, and_false, star_neg, star_mul, hstar_s, hstar_I]
              linear_combination (1 - Complex.I ^ 2) * inv_sqrt_two_mul_self -
                (2 : ℂ)⁻¹ * Complex.I_sq
            · simp [conjTranspose_apply, tomoBasisUnitary, heq, hlt, hne, hr2a, hr2b, Ne.symm hr2b]
        · rw [Finset.sum_eq_single r₁]
          · by_cases hr : r₁ = r₂
            · subst hr
              simp [tomoBasisUnitary, heq, hlt, hr1a, hr1b]
            · simp [tomoBasisUnitary, heq, hlt, hr1a, hr1b, hr, Ne.symm hr]
          · intro c _ hc
            simp [tomoBasisUnitary, heq, hlt, hr1a, hr1b, Ne.symm hc]
          · intro h; exact absurd (Finset.mem_univ _) h

/-- Outcome probability `p_{b,ρ}(a) = (U_b ρ U_bᴴ)_{a,a}.re` when measuring `ρ` in basis `b`. -/
noncomputable def tomoBasisProb {d : ℕ} (b : Fin d × Fin d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (a : Fin d) : ℝ :=
  ((tomoBasisUnitary d b * ρ * (tomoBasisUnitary d b)ᴴ) a a).re

private theorem tomoBasisProb_diag {d : ℕ} (j : Fin d) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    tomoBasisProb (j, j) ρ j = (ρ j j).re := by
  have h1 : tomoBasisUnitary d (j, j) = 1 := by
    ext r c; simp [tomoBasisUnitary, Matrix.one_apply]
  simp [tomoBasisProb, h1]

private theorem tomoBasisProb_re_offdiag {d : ℕ} {j k : Fin d} (hjk : j < k)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hH : ρ.IsHermitian) :
    (tomoBasisProb (j, k) ρ j - tomoBasisProb (j, k) ρ k) / 2 = (ρ j k).re := by
  have hne : j ≠ k := ne_of_lt hjk
  have hstar_s : star (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    simp
  have hkj : ρ k j = star (ρ j k) := by
    have := congrFun (congrFun hH.eq k) j
    simpa [conjTranspose_apply] using this.symm
  let U := tomoBasisUnitary d (j, k)
  have hrow_j : ∀ c : Fin d, U j c =
      if c = j then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if c = k then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else 0 := fun c ↦ by
    by_cases h1 : c = j
    · subst h1; simp [U, tomoBasisUnitary, hne, hjk]
    · by_cases h2 : c = k
      · subst h2; simp [U, tomoBasisUnitary, hne, hjk, h1]
      · simp [U, tomoBasisUnitary, hne, hjk, h1, h2]
  have hrow_k : ∀ c : Fin d, U k c =
      if c = j then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if c = k then -((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else 0 := fun c ↦ by
    by_cases h1 : c = j
    · subst h1; simp [U, tomoBasisUnitary, hne, hne.symm, hjk]
    · by_cases h2 : c = k
      · subst h2; simp [U, tomoBasisUnitary, hne, hne.symm, hjk]
      · simp [U, tomoBasisUnitary, hne, hne.symm, hjk, h1, h2]
  have hcalc_j : (U * ρ * Uᴴ) j j =
      (2 : ℂ)⁻¹ * (ρ j j + ρ j k + ρ k j + ρ k k) := by
    rw [Matrix.mul_apply, Finset.sum_eq_add j k hne
      (fun c _ ⟨hc1, hc2⟩ ↦ by
        rw [conjTranspose_apply, hrow_j c, ite_eq_right hc1, ite_eq_right hc2, star_zero, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Matrix.mul_apply, conjTranspose_apply, hrow_j, hne.symm, ↓reduceIte, hstar_s]
    rw [Finset.sum_eq_add j k hne (fun c _ ⟨hc1, hc2⟩ ↦ by simp [hc1, hc2])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_add j k hne (fun c _ ⟨hc1, hc2⟩ ↦ by simp [hc1, hc2])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [hne.symm, ↓reduceIte]
    linear_combination (ρ j j + ρ j k + ρ k j + ρ k k) * inv_sqrt_two_mul_self
  have hcalc_k : (U * ρ * Uᴴ) k k =
      (2 : ℂ)⁻¹ * (ρ j j - ρ j k - ρ k j + ρ k k) := by
    rw [Matrix.mul_apply, Finset.sum_eq_add j k hne
      (fun c _ ⟨hc1, hc2⟩ ↦ by
        rw [conjTranspose_apply, hrow_k c, ite_eq_right hc1, ite_eq_right hc2, star_zero, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Matrix.mul_apply, conjTranspose_apply, hrow_k, hne.symm, ↓reduceIte,
      star_neg, hstar_s]
    rw [Finset.sum_eq_add j k hne (fun c _ ⟨hc1, hc2⟩ ↦ by simp [hc1, hc2])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_add j k hne (fun c _ ⟨hc1, hc2⟩ ↦ by simp [hc1, hc2])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [hne.symm, ↓reduceIte]
    linear_combination (ρ j j - ρ j k - ρ k j + ρ k k) * inv_sqrt_two_mul_self
  unfold tomoBasisProb
  change (((U * ρ * Uᴴ) j j).re - ((U * ρ * Uᴴ) k k).re) / 2 = (ρ j k).re
  have hsub : (U * ρ * Uᴴ) j j - (U * ρ * Uᴴ) k k = ρ j k + star (ρ j k) := by
    rw [hcalc_j, hcalc_k, hkj]; ring
  have hre : ((U * ρ * Uᴴ) j j).re - ((U * ρ * Uᴴ) k k).re = 2 * (ρ j k).re := by
    have := congrArg Complex.re hsub
    simp only [Complex.sub_re, Complex.add_re, Complex.star_def, Complex.conj_re] at this
    linarith
  linarith

private theorem tomoBasisProb_im_offdiag {d : ℕ} {j k : Fin d} (hjk : j < k)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hH : ρ.IsHermitian) :
    (tomoBasisProb (k, j) ρ j - tomoBasisProb (k, j) ρ k) / 2 = (ρ j k).im := by
  have hne : j ≠ k := ne_of_lt hjk
  have hnotlt : ¬ k < j := not_lt.mpr hjk.le
  have hstar_s : star (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    simp
  have hstar_I : star (Complex.I : ℂ) = -Complex.I := by simp
  have hkj : ρ k j = star (ρ j k) := by
    have := congrFun (congrFun hH.eq k) j
    simpa [conjTranspose_apply] using this.symm
  let U := tomoBasisUnitary d (k, j)
  have hrow_j : ∀ c : Fin d, U j c =
      if c = j then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if c = k then Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else 0 := fun c ↦ by
    by_cases h1 : c = j
    · subst h1; simp [U, tomoBasisUnitary, hne.symm, hnotlt]
    · by_cases h2 : c = k
      · subst h2; simp [U, tomoBasisUnitary, hne.symm, hnotlt]
      · simp [U, tomoBasisUnitary, hne.symm, hnotlt, h1, h2]
  have hrow_k : ∀ c : Fin d, U k c =
      if c = j then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      else if c = k then -(Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))
      else 0 := fun c ↦ by
    by_cases h1 : c = j
    · subst h1; simp [U, tomoBasisUnitary, hne, hne.symm, hnotlt]
    · by_cases h2 : c = k
      · subst h2; simp [U, tomoBasisUnitary, hne.symm, hnotlt]
      · simp [U, tomoBasisUnitary, hne.symm, hnotlt, h1, h2]
  have hcalc_j : (U * ρ * Uᴴ) j j =
      (2 : ℂ)⁻¹ * (ρ j j + ρ k k - Complex.I * ρ j k + Complex.I * ρ k j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_add j k hne
      (fun c _ ⟨hc1, hc2⟩ ↦ by
        rw [conjTranspose_apply, hrow_j c, ite_eq_right hc1, ite_eq_right hc2, star_zero, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Matrix.mul_apply, conjTranspose_apply, hrow_j, hne.symm, ↓reduceIte,
      star_mul, hstar_s, hstar_I]
    rw [Finset.sum_eq_add j k hne (fun c _ ⟨hc1, hc2⟩ ↦ by simp [hc1, hc2])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_add j k hne (fun c _ ⟨hc1, hc2⟩ ↦ by simp [hc1, hc2])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [hne.symm, ↓reduceIte]
    linear_combination (ρ j j + ρ k k - Complex.I * ρ j k + Complex.I * ρ k j) *
      inv_sqrt_two_mul_self - ρ k k * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 * Complex.I_sq
  have hcalc_k : (U * ρ * Uᴴ) k k =
      (2 : ℂ)⁻¹ * (ρ j j + ρ k k + Complex.I * ρ j k - Complex.I * ρ k j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_add j k hne
      (fun c _ ⟨hc1, hc2⟩ ↦ by
        rw [conjTranspose_apply, hrow_k c, ite_eq_right hc1, ite_eq_right hc2, star_zero, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Matrix.mul_apply, conjTranspose_apply, hrow_k, hne.symm, ↓reduceIte,
      star_neg, star_mul, hstar_s, hstar_I]
    rw [Finset.sum_eq_add j k hne (fun c _ ⟨hc1, hc2⟩ ↦ by simp [hc1, hc2])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_add j k hne (fun c _ ⟨hc1, hc2⟩ ↦ by simp [hc1, hc2])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [hne.symm, ↓reduceIte]
    linear_combination (ρ j j + ρ k k + Complex.I * ρ j k - Complex.I * ρ k j) *
      inv_sqrt_two_mul_self - ρ k k * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 * Complex.I_sq
  unfold tomoBasisProb
  change (((U * ρ * Uᴴ) j j).re - ((U * ρ * Uᴴ) k k).re) / 2 = (ρ j k).im
  have hsub : (U * ρ * Uᴴ) j j - (U * ρ * Uᴴ) k k =
      -Complex.I * (ρ j k - star (ρ j k)) := by
    rw [hcalc_j, hcalc_k, hkj]; ring
  have hre : ((U * ρ * Uᴴ) j j).re - ((U * ρ * Uᴴ) k k).re = 2 * (ρ j k).im := by
    have := congrArg Complex.re hsub
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im,
      Complex.I_im, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at this
    linarith
  linarith

/-- Product unitary on `Fin K × (Fin d × Fin d)` copies of `ℂ^d`, applying `tomoBasisUnitary d b`
to every copy `(t, b)`. -/
noncomputable def tomoProdUnitary (d K : ℕ) :
    Matrix ((Fin K × (Fin d × Fin d)) → Fin d) ((Fin K × (Fin d × Fin d)) → Fin d) ℂ :=
  Matrix.of fun w v ↦ ∏ p : Fin K × (Fin d × Fin d), tomoBasisUnitary d p.2 (w p) (v p)

/-- The product tomography unitary is unitary. -/
theorem tomoProdUnitary_mem_unitaryGroup (d K : ℕ) :
    tomoProdUnitary d K ∈ unitaryGroup ((Fin K × (Fin d × Fin d)) → Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext w₁ w₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ v : (Fin K × (Fin d × Fin d)) → Fin d,
      tomoProdUnitary d K w₁ v * (tomoProdUnitary d K)ᴴ v w₂) = if w₁ = w₂ then 1 else 0
  have hprod : (∑ v : (Fin K × (Fin d × Fin d)) → Fin d,
      tomoProdUnitary d K w₁ v * (tomoProdUnitary d K)ᴴ v w₂) =
      ∏ p : Fin K × (Fin d × Fin d),
        ∑ c : Fin d, tomoBasisUnitary d p.2 (w₁ p) c * (tomoBasisUnitary d p.2)ᴴ c (w₂ p) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [tomoProdUnitary, Matrix.of_apply, conjTranspose_apply, star_prod,
      Finset.prod_mul_distrib]
  rw [hprod]
  have hfac : ∀ p : Fin K × (Fin d × Fin d),
      (∑ c : Fin d, tomoBasisUnitary d p.2 (w₁ p) c * (tomoBasisUnitary d p.2)ᴴ c (w₂ p)) =
        if w₁ p = w₂ p then 1 else 0 := by
    intro p
    have hU := (Matrix.mem_unitaryGroup_iff).mp (tomoBasisUnitary_mem_unitaryGroup d p.2)
    have hent := congrFun (congrFun hU (w₁ p)) (w₂ p)
    simpa [Matrix.mul_apply, Matrix.one_apply] using hent
  simp_rw [hfac]
  by_cases hw : w₁ = w₂
  · subst hw; simp
  · rw [ite_eq_right hw]
    obtain ⟨p₀, hp₀⟩ : ∃ p, w₁ p ≠ w₂ p := Function.ne_iff.mp hw
    exact Finset.prod_eq_zero (Finset.mem_univ p₀) (ite_eq_right hp₀)

/-- Reindexed product unitary on `Fin (K * (d * d)) → Fin d`. -/
noncomputable def tomoIndexEquiv (d K : ℕ) : Fin K × (Fin d × Fin d) ≃ Fin (K * (d * d)) :=
  (Equiv.prodCongr (Equiv.refl (Fin K)) finProdFinEquiv).trans finProdFinEquiv

/-- The diagonal entry of `tomoProdUnitary` applied to the tensor power of `ρ` factors as the
product of single-copy basis probabilities `tomoBasisProb`. -/
theorem tomoProd_diag_prob {d K : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (w : (Fin K × (Fin d × Fin d)) → Fin d) :
    let ρPow : Matrix ((Fin K × (Fin d × Fin d)) → Fin d) ((Fin K × (Fin d × Fin d)) → Fin d) ℂ :=
      fun a b ↦ ∏ p, ρ (a p) (b p)
    (tomoProdUnitary d K * ρPow * (tomoProdUnitary d K)ᴴ) w w =
      ∏ p : Fin K × (Fin d × Fin d),
        (tomoBasisUnitary d p.2 * ρ * (tomoBasisUnitary d p.2)ᴴ) (w p) (w p) := by
  intro ρPow
  have h1 : ∀ a : (Fin K × (Fin d × Fin d)) → Fin d,
      (tomoProdUnitary d K * ρPow) w a =
        ∏ p : Fin K × (Fin d × Fin d), (tomoBasisUnitary d p.2 * ρ) (w p) (a p) := by
    intro a
    rw [Matrix.mul_apply]
    have : (∑ b : (Fin K × (Fin d × Fin d)) → Fin d, tomoProdUnitary d K w b * ρPow b a) =
        ∏ p : Fin K × (Fin d × Fin d),
          ∑ c : Fin d, tomoBasisUnitary d p.2 (w p) c * ρ c (a p) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [tomoProdUnitary, Matrix.of_apply, ρPow, Finset.prod_mul_distrib]
    simpa only [Matrix.mul_apply] using this
  rw [Matrix.mul_apply]
  have : (∑ a : (Fin K × (Fin d × Fin d)) → Fin d,
      (tomoProdUnitary d K * ρPow) w a * (tomoProdUnitary d K)ᴴ a w) =
      ∏ p : Fin K × (Fin d × Fin d),
        ∑ c : Fin d, (tomoBasisUnitary d p.2 * ρ) (w p) c * (tomoBasisUnitary d p.2)ᴴ c (w p) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [h1 a]
    simp only [tomoProdUnitary, Matrix.of_apply, conjTranspose_apply, star_prod,
      Finset.prod_mul_distrib]
  simpa only [Matrix.mul_apply] using this

/-- Real-part factorization of the product tomography distribution on a density matrix `ρ`. -/
theorem tomoProd_prob_eq_prod {d K : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (w : (Fin K × (Fin d × Fin d)) → Fin d) :
    let ρPow : Matrix ((Fin K × (Fin d × Fin d)) → Fin d) ((Fin K × (Fin d × Fin d)) → Fin d) ℂ :=
      fun a b ↦ ∏ p, ρ (a p) (b p)
    ((tomoProdUnitary d K * ρPow * (tomoProdUnitary d K)ᴴ) w w).re =
      ∏ p : Fin K × (Fin d × Fin d), tomoBasisProb p.2 ρ (w p) := by
  intro ρPow
  rw [tomoProd_diag_prob]
  have hreal : ∀ p : Fin K × (Fin d × Fin d),
      (tomoBasisUnitary d p.2 * ρ * (tomoBasisUnitary d p.2)ᴴ) (w p) (w p) =
        (tomoBasisProb p.2 ρ (w p) : ℂ) := by
    intro p
    have hpsd : (tomoBasisUnitary d p.2 * ρ * (tomoBasisUnitary d p.2)ᴴ).PosSemidef :=
      hρ.posSemidef.mul_mul_conjTranspose_same _
    have hdiag := Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := w p))
    exact Complex.ext rfl (by simpa using hdiag.2.symm)
  simp_rw [hreal, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- Empirical frequency of outcome `a` in basis `b` over `K` independent trials. -/
noncomputable def empFreq {d K : ℕ} (w : (Fin K × (Fin d × Fin d)) → Fin d)
    (b : Fin d × Fin d) (a : Fin d) : ℝ :=
  (∑ t : Fin K, if w (t, b) = a then (1 : ℝ) else 0) / (K : ℝ)

/-- Raw empirical Hermitian matrix reconstructed from product-basis measurement outcomes `w`. -/
noncomputable def empMatrix {d K : ℕ} (w : (Fin K × (Fin d × Fin d)) → Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun j k ↦
    if j = k then (empFreq w (j, j) j : ℂ)
    else if j < k then
      (((empFreq w (j, k) j - empFreq w (j, k) k) / 2 : ℝ) : ℂ) +
        Complex.I * (((empFreq w (k, j) j - empFreq w (k, j) k) / 2 : ℝ) : ℂ)
    else
      (((empFreq w (k, j) k - empFreq w (k, j) j) / 2 : ℝ) : ℂ) -
        Complex.I * (((empFreq w (j, k) k - empFreq w (j, k) j) / 2 : ℝ) : ℂ)

/-- Projection of the raw empirical matrix `empMatrix w` onto a closest pure state in `D_pure(ℂ^d)`
with respect to trace norm. -/
noncomputable def tomoEstimate (d : ℕ) (hd : 0 < d) (K : ℕ)
    (w : (Fin K × (Fin d × Fin d)) → Fin d) : pureStates (Fin d) := by
  classical
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hcomp : IsCompact (pureStates (Fin d)) := isCompact_pureStates
  have hne : (pureStates (Fin d)).Nonempty := nonempty_pureStates
  have hcont : ContinuousOn (fun y : Matrix (Fin d) (Fin d) ℂ ↦ (y - empMatrix w).traceNorm)
      (pureStates (Fin d)) :=
    (continuous_traceNorm.comp (continuous_id.sub continuous_const)).continuousOn
  have hex := hcomp.exists_isMinOn hne hcont
  exact ⟨hex.choose, hex.choose_spec.1⟩

private theorem tomoEstimate_dist_le {d : ℕ} (hd : 0 < d) (K : ℕ)
    (w : (Fin K × (Fin d × Fin d)) → Fin d) (ρ : pureStates (Fin d)) :
    ((tomoEstimate d hd K w).1 - ρ.1).traceNorm ≤ 2 * (empMatrix w - ρ.1).traceNorm := by
  classical
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hmin : ((tomoEstimate d hd K w).1 - empMatrix w).traceNorm ≤
      (ρ.1 - empMatrix w).traceNorm := by
    unfold tomoEstimate
    exact (isCompact_pureStates.exists_isMinOn nonempty_pureStates
      (continuous_traceNorm.comp (continuous_id.sub continuous_const)).continuousOn).choose_spec.2
      ρ.2
  have hsplit : (tomoEstimate d hd K w).1 - ρ.1 =
      ((tomoEstimate d hd K w).1 - empMatrix w) + (empMatrix w - ρ.1) := by abel
  have hsym : (ρ.1 - empMatrix w).traceNorm = (empMatrix w - ρ.1).traceNorm := by
    rw [← Matrix.traceNorm_neg, neg_sub]
  rw [hsplit]
  calc
    (((tomoEstimate d hd K w).1 - empMatrix w) + (empMatrix w - ρ.1)).traceNorm
        ≤ ((tomoEstimate d hd K w).1 - empMatrix w).traceNorm +
            (empMatrix w - ρ.1).traceNorm := Matrix.traceNorm_add_le _ _
    _ ≤ (empMatrix w - ρ.1).traceNorm + (empMatrix w - ρ.1).traceNorm := by
      rw [← hsym]; exact add_le_add hmin le_rfl
    _ = 2 * (empMatrix w - ρ.1).traceNorm := by ring

/-- Exact finite-sum variance identity for `K` i.i.d. categorical draws with distribution `q`. -/
private theorem iid_empFreq_variance {α : Type*} [Fintype α] [DecidableEq α]
    {K : ℕ} (hK : 0 < K) (q : α → ℝ) (hq_sum : ∑ a : α, q a = 1) (a₀ : α) :
    ∑ f : Fin K → α, (∏ t : Fin K, q (f t)) *
        ((∑ t : Fin K, if f t = a₀ then (1 : ℝ) else 0) / (K : ℝ) - q a₀) ^ 2 =
      q a₀ * (1 - q a₀) / (K : ℝ) := by
  let X : Fin K → (Fin K → α) → ℝ := fun t f ↦ (if f t = a₀ then (1 : ℝ) else 0) - q a₀
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hrew : ∀ f : Fin K → α,
      ((∑ t : Fin K, if f t = a₀ then (1 : ℝ) else 0) / (K : ℝ) - q a₀) ^ 2 =
        (∑ t : Fin K, ∑ s : Fin K, X t f * X s f) / ((K : ℝ) ^ 2) := by
    intro f
    have hnum : (∑ t : Fin K, if f t = a₀ then (1 : ℝ) else 0) / (K : ℝ) - q a₀ =
        (∑ t : Fin K, X t f) / (K : ℝ) := by
      simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hK_ne]
    rw [hnum, div_pow, sq, Finset.sum_mul_sum]
  simp_rw [hrew, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ t : Fin K, ∑ f : Fin K → α, ∑ s : Fin K, (∏ r : Fin K, q (f r)) * (X t f * X s f)) =
      ∑ t : Fin K, ∑ s : Fin K, ∑ f : Fin K → α, (∏ r : Fin K, q (f r)) * (X t f * X s f) :=
    Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm
  rw [hswap]
  have hmean : ∑ a : α, q a * ((if a = a₀ then (1 : ℝ) else 0) - q a₀) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, hq_sum, one_mul,
      sub_self]
  have hvar : ∑ a : α, q a * (((if a = a₀ then (1 : ℝ) else 0) - q a₀) ^ 2) =
      q a₀ * (1 - q a₀) := by
    have hexp : ∀ a : α, q a * (((if a = a₀ then (1 : ℝ) else 0) - q a₀) ^ 2) =
        (if a = a₀ then q a else 0) * (1 - 2 * q a₀) + q a * (q a₀) ^ 2 := by
      intro a
      by_cases ha : a = a₀ <;> simp [ha]; ring
    simp only [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hq_sum]
    ring
  have hpair : ∀ t s : Fin K,
      ∑ f : Fin K → α, (∏ r : Fin K, q (f r)) * (X t f * X s f) =
        if t = s then q a₀ * (1 - q a₀) else 0 := by
    intro t s
    by_cases hts : t = s
    · subst hts
      simp only [↓reduceIte]
      have hfac : ∀ f : Fin K → α,
          (∏ r : Fin K, q (f r)) * (X t f * X t f) =
            ∏ r : Fin K, if r = t then q (f r) * ((if f r = a₀ then (1 : ℝ) else 0) - q a₀) ^ 2
              else q (f r) := by
        intro f
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
        simp only [↓reduceIte, X]
        have heq : ∏ r ∈ Finset.univ.erase t,
            (if r = t then q (f r) * ((if f r = a₀ then (1 : ℝ) else 0) - q a₀) ^ 2
              else q (f r)) = ∏ r ∈ Finset.univ.erase t, q (f r) :=
          Finset.prod_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]
        rw [heq]; ring
      simp_rw [hfac]
      rw [← Fintype.prod_sum (fun r a ↦
        if r = t then q a * ((if a = a₀ then (1 : ℝ) else 0) - q a₀) ^ 2 else q a),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
      simp only [↓reduceIte, hvar]
      have hrest : ∏ r ∈ Finset.univ.erase t,
          (∑ a : α, if r = t then q a * ((if a = a₀ then (1 : ℝ) else 0) - q a₀) ^ 2
            else q a) = 1 :=
        Finset.prod_eq_one fun r hr ↦ by simp [Finset.ne_of_mem_erase hr, hq_sum]
      rw [hrest, mul_one]
    · simp only [hts, ↓reduceIte]
      have hfac : ∀ f : Fin K → α,
          (∏ r : Fin K, q (f r)) * (X t f * X s f) =
            ∏ r : Fin K,
              if r = t then q (f r) * ((if f r = a₀ then (1 : ℝ) else 0) - q a₀)
              else if r = s then q (f r) * ((if f r = a₀ then (1 : ℝ) else 0) - q a₀)
              else q (f r) := by
        intro f
        have hs_mem : s ∈ Finset.univ.erase t :=
          Finset.mem_erase.mpr ⟨Ne.symm hts, Finset.mem_univ s⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
          ← Finset.mul_prod_erase _ _ hs_mem,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
          ← Finset.mul_prod_erase _ _ hs_mem]
        simp only [↓reduceIte, Ne.symm hts, X]
        have heq : ∏ r ∈ (Finset.univ.erase t).erase s,
            (if r = t then q (f r) * ((if f r = a₀ then (1 : ℝ) else 0) - q a₀)
             else if r = s then q (f r) * ((if f r = a₀ then (1 : ℝ) else 0) - q a₀)
             else q (f r)) = ∏ r ∈ (Finset.univ.erase t).erase s, q (f r) :=
          Finset.prod_congr rfl fun r hr ↦ by
            have hrs : r ≠ s := Finset.ne_of_mem_erase hr
            have hrt : r ≠ t := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
            simp [hrt, hrs]
        rw [heq]; ring
      simp_rw [hfac]
      rw [← Fintype.prod_sum (fun r a ↦
        if r = t then q a * ((if a = a₀ then (1 : ℝ) else 0) - q a₀)
        else if r = s then q a * ((if a = a₀ then (1 : ℝ) else 0) - q a₀)
        else q a)]
      refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
      simp [hmean]
  simp only [hpair, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  field_simp [hK_ne]

/-- Product-basis Chebyshev tail bound for `tomoEstimate`: for every `K ≥ 1`, `η > 0`, and pure
state `ρ ∈ D_pure(ℂ^d)`, with probability at least `1 - d³ / (4 K η²)` we have
`‖tomoEstimate(w) - ρ‖_tr ≤ 4 d² η`. -/
theorem tomoProd_chebyshev_bound {d K : ℕ} (hd : 0 < d) (hK : 0 < K) {η : ℝ} (hη : 0 < η)
    (ρ : pureStates (Fin d)) :
    1 - (d : ℝ) ^ 3 / (4 * (K : ℝ) * η ^ 2) ≤
      ∑ w : (Fin K × (Fin d × Fin d)) → Fin d,
        if ((tomoEstimate d hd K w).1 - ρ.1).traceNorm ≤ 4 * (d : ℝ) ^ 2 * η then
          ∏ p : Fin K × (Fin d × Fin d), tomoBasisProb p.2 ρ.1 (w p)
        else 0 := by
  let P : ((Fin K × (Fin d × Fin d)) → Fin d) → ℝ :=
    fun w ↦ ∏ p : Fin K × (Fin d × Fin d), tomoBasisProb p.2 ρ.1 (w p)
  have hρD : Cslib.Quantum.IsDensityMatrix ρ.1 := isDensityMatrix_of_mem_pureStates ρ.2
  have hq_nn : ∀ b : Fin d × Fin d, ∀ a : Fin d, 0 ≤ tomoBasisProb b ρ.1 a := by
    intro b a
    have hpsd : (tomoBasisUnitary d b * ρ.1 * (tomoBasisUnitary d b)ᴴ).PosSemidef :=
      hρD.posSemidef.mul_mul_conjTranspose_same _
    exact (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := a))).1
  have hq_sum : ∀ b : Fin d × Fin d, ∑ a : Fin d, tomoBasisProb b ρ.1 a = 1 := by
    intro b
    have hU := tomoBasisUnitary_mem_unitaryGroup d b
    have hdm := hρD.conj_unitary hU
    have htr := congrArg Complex.re hdm.trace_eq_one
    simpa [tomoBasisProb, Matrix.trace, Matrix.diag_apply] using htr
  have hP_nn : ∀ w, 0 ≤ P w := fun w ↦ Finset.prod_nonneg fun p _ ↦ hq_nn p.2 (w p)
  have hP_sum : ∑ w, P w = 1 := by
    simp only [P, ← Fintype.prod_sum]
    exact Finset.prod_eq_one fun p _ ↦ hq_sum p.2
  -- Marginal tail bound for one `(b, a)`: `Pr[|empFreq w b a - p_b(a)| > η] ≤ 1 / (4 K η²)`.
  have hsingle_tail : ∀ (b : Fin d × Fin d) (a : Fin d),
      (∑ w, if η < |empFreq w b a - tomoBasisProb b ρ.1 a| then P w else 0) ≤
        1 / (4 * (K : ℝ) * η ^ 2) := by
    intro b a
    have hmarkov : η ^ 2 * (∑ w, if η < |empFreq w b a - tomoBasisProb b ρ.1 a| then P w else 0) ≤
        ∑ w, P w * (empFreq w b a - tomoBasisProb b ρ.1 a) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      split_ifs with hw
      · rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (hP_nn w)
        have : η ^ 2 ≤ |empFreq w b a - tomoBasisProb b ρ.1 a| ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (empFreq w b a - tomoBasisProb b ρ.1 a)]) hw.le
        simpa [sq_abs] using this
      · rw [mul_zero]
        exact mul_nonneg (hP_nn w) (sq_nonneg _)
    -- Factor out all blocks `b' ≠ b`.
    let eBlock : ((Fin K × (Fin d × Fin d)) → Fin d) ≃
        ((Fin K → Fin d) × ({b' : Fin d × Fin d // b' ≠ b} → Fin K → Fin d)) :=
      { toFun := fun w ↦ (fun t ↦ w (t, b), fun b' t ↦ w (t, b'.1))
        invFun := fun p q ↦ if h : q.2 = b then p.1 q.1 else p.2 ⟨q.2, h⟩ q.1
        left_inv := fun w ↦ by
          funext ⟨t, b'⟩
          by_cases h : b' = b
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨f, g⟩ ↦ by
          ext t
          · simp
          · simp [t.2] }
    have hvar_eq : (∑ w, P w * (empFreq w b a - tomoBasisProb b ρ.1 a) ^ 2) =
        tomoBasisProb b ρ.1 a * (1 - tomoBasisProb b ρ.1 a) / (K : ℝ) := by
      rw [← eBlock.symm.sum_comp, Fintype.sum_prod_type]
      have hterm_fac : ∀ (f : Fin K → Fin d)
          (g : {b' : Fin d × Fin d // b' ≠ b} → Fin K → Fin d),
          P (eBlock.symm (f, g)) *
            (empFreq (eBlock.symm (f, g)) b a - tomoBasisProb b ρ.1 a) ^ 2 =
          ((∏ t : Fin K, tomoBasisProb b ρ.1 (f t)) *
            ((∑ t : Fin K, if f t = a then (1 : ℝ) else 0) / (K : ℝ) -
              tomoBasisProb b ρ.1 a) ^ 2) *
          (∏ b' : {b' : Fin d × Fin d // b' ≠ b},
            ∏ t : Fin K, tomoBasisProb b'.1 ρ.1 (g b' t)) := by
        intro f g
        have hemp : empFreq (eBlock.symm (f, g)) b a =
            (∑ t : Fin K, if f t = a then (1 : ℝ) else 0) / (K : ℝ) := by
          simp [empFreq, eBlock]
        have hP_fac : P (eBlock.symm (f, g)) =
            (∏ t : Fin K, tomoBasisProb b ρ.1 (f t)) *
            (∏ b' : {b' : Fin d × Fin d // b' ≠ b},
              ∏ t : Fin K, tomoBasisProb b'.1 ρ.1 (g b' t)) := by
          dsimp only [P]
          rw [Fintype.prod_prod_type_right, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
          congr 1
          · refine Finset.prod_congr rfl fun t _ ↦ ?_; simp [eBlock]
          · refine Finset.prod_bij (fun x hx ↦ (⟨x, (Finset.mem_erase.mp hx).1⟩ :
                {b' : Fin d × Fin d // b' ≠ b}))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun b' _ ↦ ⟨b'.1, Finset.mem_erase.mpr ⟨b'.2, Finset.mem_univ _⟩, rfl⟩)
              (fun x hx ↦ Finset.prod_congr rfl fun t _ ↦ ?_)
            simp [eBlock, (Finset.mem_erase.mp hx).1]
        rw [hemp, hP_fac]
        ring
      simp_rw [hterm_fac, ← Finset.mul_sum]
      have hother : ∑ g : {b' : Fin d × Fin d // b' ≠ b} → Fin K → Fin d,
          ∏ b' : {b' : Fin d × Fin d // b' ≠ b},
            ∏ t : Fin K, tomoBasisProb b'.1 ρ.1 (g b' t) = 1 := by
        rw [← Fintype.prod_sum
          (fun (b' : {b' : Fin d × Fin d // b' ≠ b}) (v : Fin K → Fin d) ↦
            ∏ t : Fin K, tomoBasisProb b'.1 ρ.1 (v t))]
        refine Finset.prod_eq_one fun b' _ ↦ ?_
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun _ _ ↦ hq_sum b'.1
      simp_rw [hother, mul_one]
      exact iid_empFreq_variance hK (tomoBasisProb b ρ.1) (hq_sum b) a
    have hp1p : tomoBasisProb b ρ.1 a * (1 - tomoBasisProb b ρ.1 a) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (tomoBasisProb b ρ.1 a - 1 / 2)]
    have hdiv : tomoBasisProb b ρ.1 a * (1 - tomoBasisProb b ρ.1 a) / (K : ℝ) ≤
        1 / (4 * (K : ℝ)) := by
      have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
      calc
        tomoBasisProb b ρ.1 a * (1 - tomoBasisProb b ρ.1 a) / (K : ℝ)
            ≤ (1 / 4) / (K : ℝ) := div_le_div_of_nonneg_right hp1p hKpos.le
        _ = 1 / (4 * (K : ℝ)) := by ring
    rw [hvar_eq] at hmarkov
    have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
    have hle : ∑ w, (if η < |empFreq w b a - tomoBasisProb b ρ.1 a| then P w else 0) ≤
        (1 / (4 * (K : ℝ))) / η ^ 2 :=
      (le_div_iff₀' hη2).mpr (hmarkov.trans hdiv)
    have hring : (1 / (4 * (K : ℝ))) / η ^ 2 = 1 / (4 * (K : ℝ) * η ^ 2) := by ring
    linarith
  -- Deterministic bound: if every `(b, a)` is within `η`, then `‖tomoEstimate w - ρ‖_tr ≤ 4 d² η`.
  have hdet : ∀ w, (∀ b : Fin d × Fin d, ∀ a : Fin d,
      |empFreq w b a - tomoBasisProb b ρ.1 a| ≤ η) →
      ((tomoEstimate d hd K w).1 - ρ.1).traceNorm ≤ 4 * (d : ℝ) ^ 2 * η := by
    intro w hall
    have hent : ∀ j k : Fin d, ‖empMatrix w j k - ρ.1 j k‖ ≤ 2 * η := by
      intro j k
      have hH : ρ.1.IsHermitian := hρD.posSemidef.isHermitian
      by_cases hjk : j = k
      · subst hjk
        have hdiag_im : (ρ.1 j j).im = 0 :=
          (Complex.nonneg_iff.mp (hρD.posSemidef.diag_nonneg (i := j))).2.symm
        have hρ_eq : ρ.1 j j = ((ρ.1 j j).re : ℂ) := Complex.ext rfl (by simpa using hdiag_im)
        simp only [empMatrix, Matrix.of_apply, ↓reduceIte]
        rw [hρ_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          ← tomoBasisProb_diag j ρ.1]
        linarith [hall (j, j) j]
      · by_cases hlt : j < k
        · simp only [empMatrix, Matrix.of_apply, hjk, hlt, ↓reduceIte]
          have hre_err : |(empFreq w (j, k) j - empFreq w (j, k) k) / 2 - (ρ.1 j k).re| ≤ η := by
            rw [← tomoBasisProb_re_offdiag hlt hH]
            have h1 := hall (j, k) j
            have h2 := hall (j, k) k
            have hrew : (empFreq w (j, k) j - empFreq w (j, k) k) / 2 -
                (tomoBasisProb (j, k) ρ.1 j - tomoBasisProb (j, k) ρ.1 k) / 2 =
                ((empFreq w (j, k) j - tomoBasisProb (j, k) ρ.1 j) -
                  (empFreq w (j, k) k - tomoBasisProb (j, k) ρ.1 k)) / 2 := by ring
            rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have := abs_sub (empFreq w (j, k) j - tomoBasisProb (j, k) ρ.1 j)
              (empFreq w (j, k) k - tomoBasisProb (j, k) ρ.1 k)
            linarith
          have him_err : |(empFreq w (k, j) j - empFreq w (k, j) k) / 2 - (ρ.1 j k).im| ≤ η := by
            rw [← tomoBasisProb_im_offdiag hlt hH]
            have h1 := hall (k, j) j
            have h2 := hall (k, j) k
            have hrew : (empFreq w (k, j) j - empFreq w (k, j) k) / 2 -
                (tomoBasisProb (k, j) ρ.1 j - tomoBasisProb (k, j) ρ.1 k) / 2 =
                ((empFreq w (k, j) j - tomoBasisProb (k, j) ρ.1 j) -
                  (empFreq w (k, j) k - tomoBasisProb (k, j) ρ.1 k)) / 2 := by ring
            rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have := abs_sub (empFreq w (k, j) j - tomoBasisProb (k, j) ρ.1 j)
              (empFreq w (k, j) k - tomoBasisProb (k, j) ρ.1 k)
            linarith
          have hcz : ∀ z : ℂ, ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im
          have hsub := hcz ((((empFreq w (j, k) j - empFreq w (j, k) k) / 2 : ℝ) : ℂ) +
            Complex.I * (((empFreq w (k, j) j - empFreq w (k, j) k) / 2 : ℝ) : ℂ) - ρ.1 j k)
          simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero,
            sub_zero, add_zero, Complex.sub_im, Complex.add_im, one_mul, zero_add] at hsub
          linarith
        · have hgt : k < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hjk)
          simp only [empMatrix, Matrix.of_apply, hjk, hlt, ↓reduceIte]
          have hρ_conj : ρ.1 j k = star (ρ.1 k j) := by
            have := congrFun (congrFun hH.eq j) k
            simpa [conjTranspose_apply] using this.symm
          have hre_err : |(empFreq w (k, j) k - empFreq w (k, j) j) / 2 - (ρ.1 k j).re| ≤ η := by
            rw [← tomoBasisProb_re_offdiag hgt hH]
            have h1 := hall (k, j) k
            have h2 := hall (k, j) j
            have hrew : (empFreq w (k, j) k - empFreq w (k, j) j) / 2 -
                (tomoBasisProb (k, j) ρ.1 k - tomoBasisProb (k, j) ρ.1 j) / 2 =
                ((empFreq w (k, j) k - tomoBasisProb (k, j) ρ.1 k) -
                  (empFreq w (k, j) j - tomoBasisProb (k, j) ρ.1 j)) / 2 := by ring
            rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have := abs_sub (empFreq w (k, j) k - tomoBasisProb (k, j) ρ.1 k)
              (empFreq w (k, j) j - tomoBasisProb (k, j) ρ.1 j)
            linarith
          have him_err : |(empFreq w (j, k) k - empFreq w (j, k) j) / 2 - (ρ.1 k j).im| ≤ η := by
            rw [← tomoBasisProb_im_offdiag hgt hH]
            have h1 := hall (j, k) k
            have h2 := hall (j, k) j
            have hrew : (empFreq w (j, k) k - empFreq w (j, k) j) / 2 -
                (tomoBasisProb (j, k) ρ.1 k - tomoBasisProb (j, k) ρ.1 j) / 2 =
                ((empFreq w (j, k) k - tomoBasisProb (j, k) ρ.1 k) -
                  (empFreq w (j, k) j - tomoBasisProb (j, k) ρ.1 j)) / 2 := by ring
            rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have := abs_sub (empFreq w (j, k) k - tomoBasisProb (j, k) ρ.1 k)
              (empFreq w (j, k) j - tomoBasisProb (j, k) ρ.1 j)
            linarith
          rw [hρ_conj]
          have hsub := Complex.norm_le_abs_re_add_abs_im
            ((((empFreq w (k, j) k - empFreq w (k, j) j) / 2 : ℝ) : ℂ) -
              Complex.I * (((empFreq w (j, k) k - empFreq w (j, k) j) / 2 : ℝ) : ℂ) -
              star (ρ.1 k j))
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_add,
            Complex.star_def, Complex.conj_re, Complex.sub_im, one_mul, zero_sub,
            Complex.conj_im, sub_neg_eq_add] at hsub
          have habs_neg' : |-((empFreq w (j, k) k - empFreq w (j, k) j) / 2) + (ρ.1 k j).im| =
              |(empFreq w (j, k) k - empFreq w (j, k) j) / 2 - (ρ.1 k j).im| := by
            rw [← abs_neg]; congr 1; ring
          rw [habs_neg', ← Complex.star_def] at hsub
          linarith
    have htr_emp : (empMatrix w - ρ.1).traceNorm ≤ 2 * (d : ℝ) ^ 2 * η := by
      calc
        (empMatrix w - ρ.1).traceNorm
            ≤ ∑ j : Fin d, ∑ k : Fin d, ‖(empMatrix w - ρ.1) j k‖ := traceNorm_le_sum_norm _
        _ ≤ ∑ _j : Fin d, ∑ _k : Fin d, (2 * η) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hent j k
        _ = 2 * (d : ℝ) ^ 2 * η := by
          simp [Finset.sum_const, sq]; ring
    linarith [tomoEstimate_dist_le hd K w ρ, htr_emp]
  -- Union bound over all `d³` pairs `(b, a)`.
  have hbad_le : (∑ w, if ((tomoEstimate d hd K w).1 - ρ.1).traceNorm ≤ 4 * (d : ℝ) ^ 2 * η
        then 0 else P w) ≤ (d : ℝ) ^ 3 / (4 * (K : ℝ) * η ^ 2) := by
    have hpt : ∀ w, (if ((tomoEstimate d hd K w).1 - ρ.1).traceNorm ≤ 4 * (d : ℝ) ^ 2 * η
        then 0 else P w) ≤
        ∑ b : Fin d × Fin d, ∑ a : Fin d,
          if η < |empFreq w b a - tomoBasisProb b ρ.1 a| then P w else 0 := by
      intro w
      by_cases hgood : ((tomoEstimate d hd K w).1 - ρ.1).traceNorm ≤ 4 * (d : ℝ) ^ 2 * η
      · simp only [hgood, ↓reduceIte]
        exact Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun a _ ↦ by
          split_ifs
          · exact hP_nn w
          · exact le_rfl
      · simp only [hgood, ↓reduceIte]
        have hex : ∃ b : Fin d × Fin d, ∃ a : Fin d,
            η < |empFreq w b a - tomoBasisProb b ρ.1 a| := by
          by_contra hall
          push Not at hall
          exact hgood (hdet w hall)
        obtain ⟨b₀, a₀, hba⟩ := hex
        have h1 : P w ≤ ∑ a : Fin d,
            if η < |empFreq w b₀ a - tomoBasisProb b₀ ρ.1 a| then P w else 0 := by
          have := Finset.single_le_sum (f := fun a ↦
              if η < |empFreq w b₀ a - tomoBasisProb b₀ ρ.1 a| then P w else 0)
            (fun a _ ↦ by split_ifs <;> [exact hP_nn w; exact le_rfl]) (Finset.mem_univ a₀)
          simpa [hba] using this
        have h2 : (∑ a : Fin d,
            if η < |empFreq w b₀ a - tomoBasisProb b₀ ρ.1 a| then P w else 0) ≤
            ∑ b : Fin d × Fin d, ∑ a : Fin d,
              if η < |empFreq w b a - tomoBasisProb b ρ.1 a| then P w else 0 :=
          Finset.single_le_sum (f := fun b ↦ ∑ a : Fin d,
              if η < |empFreq w b a - tomoBasisProb b ρ.1 a| then P w else 0)
            (fun b _ ↦ Finset.sum_nonneg fun a _ ↦ by split_ifs <;> [exact hP_nn w; exact le_rfl])
            (Finset.mem_univ b₀)
        exact h1.trans h2
    calc
      (∑ w, if ((tomoEstimate d hd K w).1 - ρ.1).traceNorm ≤ 4 * (d : ℝ) ^ 2 * η then 0 else P w)
          ≤ ∑ w, ∑ b : Fin d × Fin d, ∑ a : Fin d,
              if η < |empFreq w b a - tomoBasisProb b ρ.1 a| then P w else 0 :=
        Finset.sum_le_sum fun w _ ↦ hpt w
      _ = ∑ b : Fin d × Fin d, ∑ a : Fin d,
            ∑ w, if η < |empFreq w b a - tomoBasisProb b ρ.1 a| then P w else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
      _ ≤ ∑ _b : Fin d × Fin d, ∑ _a : Fin d, (1 / (4 * (K : ℝ) * η ^ 2)) :=
        Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun a _ ↦ hsingle_tail b a
      _ = (d : ℝ) ^ 3 / (4 * (K : ℝ) * η ^ 2) := by
        simp [Finset.sum_const]
        ring
  have htot : (∑ w, if ((tomoEstimate d hd K w).1 - ρ.1).traceNorm ≤ 4 * (d : ℝ) ^ 2 * η
        then P w else 0) +
      (∑ w, if ((tomoEstimate d hd K w).1 - ρ.1).traceNorm ≤ 4 * (d : ℝ) ^ 2 * η
        then 0 else P w) = 1 := by
    rw [← Finset.sum_add_distrib]
    have : (∑ w, ((if ((tomoEstimate d hd K w).1 - ρ.1).traceNorm ≤ 4 * (d : ℝ) ^ 2 * η
          then P w else 0) +
        (if ((tomoEstimate d hd K w).1 - ρ.1).traceNorm ≤ 4 * (d : ℝ) ^ 2 * η
          then 0 else P w))) = ∑ w, P w :=
      Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
    rw [this, hP_sum]
  linarith

/-- Nonnegativity of the single-copy tomography basis probability on a density matrix. -/
theorem tomoBasisProb_nonneg {d : ℕ} (b : Fin d × Fin d) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (a : Fin d) :
    0 ≤ tomoBasisProb b ρ a := by
  have hpsd : (tomoBasisUnitary d b * ρ * (tomoBasisUnitary d b)ᴴ).PosSemidef :=
    hρ.posSemidef.mul_mul_conjTranspose_same _
  exact (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := a))).1

/-- The single-copy tomography basis probabilities sum to `1` on any density matrix. -/
theorem tomoBasisProb_sum_one {d : ℕ} (b : Fin d × Fin d) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ∑ a : Fin d, tomoBasisProb b ρ a = 1 := by
  have hdm := hρ.conj_unitary (tomoBasisUnitary_mem_unitaryGroup d b)
  have htr := congrArg Complex.re hdm.trace_eq_one
  simpa [tomoBasisProb, Matrix.trace, Matrix.diag_apply] using htr

private noncomputable def tomoSplitEquiv (d N : ℕ) :
    (Fin N → Fin d) ≃
      ((Fin (N / (d * d)) × (Fin d × Fin d)) → Fin d) ×
        (Fin (N - N / (d * d) * (d * d)) → Fin d) :=
  have hMN : N / (d * d) * (d * d) ≤ N := Nat.div_mul_le_self N (d * d)
  { toFun := fun f ↦
      (fun p ↦ f ⟨(tomoIndexEquiv d (N / (d * d)) p).1,
          lt_of_lt_of_le (tomoIndexEquiv d (N / (d * d)) p).2 hMN⟩,
       fun r ↦ f ⟨N / (d * d) * (d * d) + r.1, by omega⟩)
    invFun := fun fg i ↦
      if hi : i.1 < N / (d * d) * (d * d) then
        fg.1 ((tomoIndexEquiv d (N / (d * d))).symm ⟨i.1, hi⟩)
      else fg.2 ⟨i.1 - N / (d * d) * (d * d), by omega⟩
    left_inv := fun f ↦ by
      funext i
      by_cases hi : i.1 < N / (d * d) * (d * d)
      · simp [hi]
      · simp only [hi, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
    right_inv := fun ⟨f, g⟩ ↦ by
      ext p
      · have hlt : (tomoIndexEquiv d (N / (d * d)) p).1 < N / (d * d) * (d * d) :=
          (tomoIndexEquiv d (N / (d * d)) p).2
        simp [hlt]
      · have hnot : ¬ N / (d * d) * (d * d) + p.1 < N / (d * d) * (d * d) := by omega
        simp [hnot] }

private noncomputable def tomoMeasUnitary (d N : ℕ) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  Matrix.reindex (tomoSplitEquiv d N).symm (tomoSplitEquiv d N).symm
    (tomoProdUnitary d (N / (d * d)) ⊗ₖ 1)

private theorem tomoMeasUnitary_mem_unitaryGroup (d N : ℕ) :
    tomoMeasUnitary d N ∈ unitaryGroup (Fin N → Fin d) ℂ := by
  let A : Matrix
      (((Fin (N / (d * d)) × (Fin d × Fin d)) → Fin d) ×
        (Fin (N - N / (d * d) * (d * d)) → Fin d))
      (((Fin (N / (d * d)) × (Fin d × Fin d)) → Fin d) ×
        (Fin (N - N / (d * d) * (d * d)) → Fin d)) ℂ :=
    tomoProdUnitary d (N / (d * d)) ⊗ₖ 1
  have hprodU : A ∈ unitaryGroup _ ℂ :=
    Matrix.kronecker_mem_unitary (tomoProdUnitary_mem_unitaryGroup d (N / (d * d))) (one_mem _)
  rw [Matrix.mem_unitaryGroup_iff] at hprodU ⊢
  change A * Aᴴ = 1 at hprodU
  change Matrix.reindexAlgEquiv ℂ ℂ (tomoSplitEquiv d N).symm A *
      (Matrix.reindexAlgEquiv ℂ ℂ (tomoSplitEquiv d N).symm A)ᴴ = 1
  have hconj : (Matrix.reindexAlgEquiv ℂ ℂ (tomoSplitEquiv d N).symm A)ᴴ =
      Matrix.reindexAlgEquiv ℂ ℂ (tomoSplitEquiv d N).symm Aᴴ := by
    ext i j; simp [Matrix.coe_reindexAlgEquiv]
  rw [hconj, ← map_mul, hprodU, map_one]

private noncomputable def tomoMeasPOVM (d N : ℕ) :
    Cslib.Quantum.POVM ((Fin (N / (d * d)) × (Fin d × Fin d)) → Fin d) (Fin N → Fin d) where
  effect w :=
    (tomoMeasUnitary d N)ᴴ *
      Matrix.diagonal (fun f : Fin N → Fin d ↦
        if (tomoSplitEquiv d N f).1 = w then (1 : ℂ) else 0) *
      tomoMeasUnitary d N
  posSemidef w := by
    let D : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
      Matrix.diagonal fun f ↦ if (tomoSplitEquiv d N f).1 = w then (1 : ℂ) else 0
    have hD : D.PosSemidef := by
      have hsq : Dᴴ * D = D := by
        rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        congr 1; funext f
        by_cases hf : (tomoSplitEquiv d N f).1 = w <;> simp [hf]
      rw [← hsq]
      exact posSemidef_conjTranspose_mul_self D
    simpa [conjTranspose_conjTranspose] using
      hD.mul_mul_conjTranspose_same (tomoMeasUnitary d N)ᴴ
  sum_effect := by
    have hsumD : (∑ w : (Fin (N / (d * d)) × (Fin d × Fin d)) → Fin d,
        Matrix.diagonal (fun f : Fin N → Fin d ↦
          if (tomoSplitEquiv d N f).1 = w then (1 : ℂ) else 0)) = 1 := by
      ext f₁ f₂
      rw [Matrix.sum_apply, Matrix.one_apply]
      by_cases hf : f₁ = f₂
      · subst hf
        simp
      · simp [hf]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hsumD, Matrix.mul_one]
    exact (Matrix.mem_unitaryGroup_iff').mp (tomoMeasUnitary_mem_unitaryGroup d N)

private theorem tomoMeasPOVM_densityProb {d N : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (w : (Fin (N / (d * d)) × (Fin d × Fin d)) → Fin d) :
    (tomoMeasPOVM d N).densityProb (kronPow N ρ) w =
      ∏ p : Fin (N / (d * d)) × (Fin d × Fin d), tomoBasisProb p.2 ρ (w p) := by
  have hMN : N / (d * d) * (d * d) ≤ N := Nat.div_mul_le_self N (d * d)
  let eSplit := tomoSplitEquiv d N
  let ρPow : Matrix ((Fin (N / (d * d)) × (Fin d × Fin d)) → Fin d)
      ((Fin (N / (d * d)) × (Fin d × Fin d)) → Fin d) ℂ := fun a b ↦ ∏ p, ρ (a p) (b p)
  have hkron_split : Matrix.reindex eSplit eSplit (kronPow N ρ) =
      ρPow ⊗ₖ kronPow (N - N / (d * d) * (d * d)) ρ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, kronPow_apply, ρPow]
    let eIdx : Fin N ≃ (Fin (N / (d * d)) × (Fin d × Fin d)) ⊕ Fin (N - N / (d * d) * (d * d)) :=
      { toFun := fun i ↦
          if hi : i.1 < N / (d * d) * (d * d) then
            Sum.inl ((tomoIndexEquiv d (N / (d * d))).symm ⟨i.1, hi⟩)
          else Sum.inr ⟨i.1 - N / (d * d) * (d * d), by omega⟩
        invFun := fun s ↦ match s with
          | Sum.inl p => ⟨(tomoIndexEquiv d (N / (d * d)) p).1,
              lt_of_lt_of_le (tomoIndexEquiv d (N / (d * d)) p).2 hMN⟩
          | Sum.inr r => ⟨N / (d * d) * (d * d) + r.1, by omega⟩
        left_inv := fun i ↦ by
          by_cases hi : i.1 < N / (d * d) * (d * d)
          · simp [hi]
          · simp only [hi, ↓reduceDIte]; apply Fin.ext; dsimp; omega
        right_inv := fun s ↦ by
          cases s with
          | inl p =>
            have hlt : (tomoIndexEquiv d (N / (d * d)) p).1 < N / (d * d) * (d * d) :=
              (tomoIndexEquiv d (N / (d * d)) p).2
            simp [hlt]
          | inr r =>
            have hnot : ¬ N / (d * d) * (d * d) + r.1 < N / (d * d) * (d * d) := by omega
            simp [hnot] }
    change (∏ k : Fin N, ρ (eSplit.symm (a₁, b₁) k) (eSplit.symm (a₂, b₂) k)) =
      (∏ p, ρ (a₁ p) (a₂ p)) * kronPow (N - N / (d * d) * (d * d)) ρ b₁ b₂
    rw [kronPow_apply, ← eIdx.symm.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hlt : (tomoIndexEquiv d (N / (d * d)) p).1 < N / (d * d) * (d * d) :=
        (tomoIndexEquiv d (N / (d * d)) p).2
      simp [eSplit, tomoSplitEquiv, eIdx, hlt]
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hnot : ¬ N / (d * d) * (d * d) + r.1 < N / (d * d) * (d * d) := by omega
      simp [eSplit, tomoSplitEquiv, eIdx, hnot]
  have hprob_eq : (tomoMeasPOVM d N).densityProb (kronPow N ρ) w =
      (Matrix.diagonal (fun f : Fin N → Fin d ↦ if (eSplit f).1 = w then (1 : ℂ) else 0) *
        (tomoMeasUnitary d N * kronPow N ρ * (tomoMeasUnitary d N)ᴴ)).trace.re := by
    simp only [Cslib.Quantum.POVM.densityProb, tomoMeasPOVM, eSplit]
    congr 1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (tomoMeasUnitary d N)ᴴ]
    simp only [Matrix.mul_assoc]
  rw [hprob_eq]
  have hUconj : tomoMeasUnitary d N * kronPow N ρ * (tomoMeasUnitary d N)ᴴ =
      Matrix.reindex eSplit.symm eSplit.symm
        ((tomoProdUnitary d (N / (d * d)) * ρPow * (tomoProdUnitary d (N / (d * d)))ᴴ) ⊗ₖ
          kronPow (N - N / (d * d) * (d * d)) ρ) := by
    have hkron' : kronPow N ρ =
        Matrix.reindex eSplit.symm eSplit.symm (ρPow ⊗ₖ kronPow (N - N / (d * d) * (d * d)) ρ) := by
      rw [← hkron_split]
      ext f₁ f₂
      simp [Matrix.reindex_apply]
    conv_lhs => rw [hkron']
    change Matrix.reindexAlgEquiv ℂ ℂ eSplit.symm (tomoProdUnitary d (N / (d * d)) ⊗ₖ 1) *
        Matrix.reindexAlgEquiv ℂ ℂ eSplit.symm (ρPow ⊗ₖ kronPow (N - N / (d * d) * (d * d)) ρ) *
        (Matrix.reindexAlgEquiv ℂ ℂ eSplit.symm (tomoProdUnitary d (N / (d * d)) ⊗ₖ 1))ᴴ = _
    have hconj :
        (Matrix.reindexAlgEquiv ℂ ℂ eSplit.symm (tomoProdUnitary d (N / (d * d)) ⊗ₖ 1))ᴴ =
        Matrix.reindexAlgEquiv ℂ ℂ eSplit.symm
          ((tomoProdUnitary d (N / (d * d)))ᴴ ⊗ₖ 1) := by
      ext i j
      simp only [conjTranspose_apply, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, Matrix.kroneckerMap_apply, Matrix.one_apply,
        star_mul]
      by_cases h : (eSplit i).2 = (eSplit j).2
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hconj, ← map_mul, ← map_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
    rfl
  rw [hUconj]
  have htr_diag :
      (Matrix.diagonal (fun f : Fin N → Fin d ↦ if (eSplit f).1 = w then (1 : ℂ) else 0) *
        Matrix.reindex eSplit.symm eSplit.symm
          ((tomoProdUnitary d (N / (d * d)) * ρPow * (tomoProdUnitary d (N / (d * d)))ᴴ) ⊗ₖ
            kronPow (N - N / (d * d) * (d * d)) ρ)).trace =
      ((tomoProdUnitary d (N / (d * d)) * ρPow * (tomoProdUnitary d (N / (d * d)))ᴴ) w w) *
        (kronPow (N - N / (d * d) * (d * d)) ρ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
      zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Matrix.kroneckerMap_apply]
    rw [Finset.sum_eq_single w]
    · simp only [↓reduceIte, ← Finset.mul_sum]
      rfl
    · intro w' _ hw'
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [hw']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [htr_diag, trace_kronPow, hρ.trace_eq_one, one_pow, mul_one]
  exact tomoProd_prob_eq_prod hρ w

/-- **Unconditional existence of pure-state trace-norm tomography** (`eq:tom_tr`) on `ℂ^d` (`d > 0`)
under standard Lean axioms, constructed from explicit product-basis projective measurements and
Chebyshev concentration. -/
theorem exists_traceNormTomography {d : ℕ} (hd : 0 < d) :
    Nonempty (TraceNormTomography (Fin d)) := by
  have hd2_pos : 0 < d * d := Nat.mul_pos hd hd
  let epsTr : ℕ → ℝ := fun N ↦
    if N / (d * d) = 0 then 2
    else 4 * (d : ℝ) ^ 2 / Real.sqrt (Real.sqrt ((N / (d * d) : ℕ) : ℝ))
  let deltaTr : ℕ → ℝ := fun N ↦
    if N / (d * d) = 0 then 0
    else (d : ℝ) ^ 3 / (4 * Real.sqrt ((N / (d * d) : ℕ) : ℝ))
  have hK_tend : Tendsto (fun N : ℕ ↦ ((N / (d * d) : ℕ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨n, hn⟩ := exists_nat_gt b
    refine ⟨n * (d * d), fun N hN ↦ ?_⟩
    have hdiv : n ≤ N / (d * d) := (Nat.le_div_iff_mul_le hd2_pos).mpr hN
    exact hn.le.trans (Nat.cast_le.mpr hdiv)
  have hsqrtK_tend : Tendsto (fun N : ℕ ↦ Real.sqrt ((N / (d * d) : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hK_tend
  have hssqrtK_tend :
      Tendsto (fun N : ℕ ↦ Real.sqrt (Real.sqrt ((N / (d * d) : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hsqrtK_tend
  have htend_eps : Tendsto epsTr atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ 4 * (d : ℝ) ^ 2 / Real.sqrt (Real.sqrt ((N / (d * d) : ℕ) : ℝ)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hssqrtK_tend
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (d * d)] with N hN
    have hKpos : N / (d * d) ≠ 0 := by
      have : 1 ≤ N / (d * d) := (Nat.le_div_iff_mul_le hd2_pos).mpr (by simpa using hN)
      omega
    simp only [epsTr, hKpos, ↓reduceIte]
  have htend_delta : Tendsto deltaTr atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ (d : ℝ) ^ 3 / (4 * Real.sqrt ((N / (d * d) : ℕ) : ℝ)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hsqrtK_tend.const_mul_atTop (by norm_num))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (d * d)] with N hN
    have hKpos : N / (d * d) ≠ 0 := by
      have : 1 ≤ N / (d * d) := (Nat.le_div_iff_mul_le hd2_pos).mpr (by simpa using hN)
      omega
    simp only [deltaTr, hKpos, ↓reduceIte]
  refine ⟨{
    Outcome := fun N ↦ (Fin (N / (d * d)) × (Fin d × Fin d)) → Fin d
    fintypeOutcome := fun _ ↦ inferInstance
    decEqOutcome := fun _ ↦ inferInstance
    estimate := fun N x ↦ tomoEstimate d hd (N / (d * d)) x
    meas := fun N ↦ tomoMeasPOVM d N
    epsTr := epsTr
    deltaTr := deltaTr
    tendsto_epsTr := htend_eps
    tendsto_deltaTr := htend_delta
    guarantee := fun N ρ ↦ ?_
  }⟩
  have hρD : Cslib.Quantum.IsDensityMatrix ρ.1 := isDensityMatrix_of_mem_pureStates ρ.2
  have hρN : Cslib.Quantum.IsDensityMatrix (kronPow N ρ.1) := isDensityMatrix_kronPow N hρD
  by_cases h0 : N / (d * d) = 0
  · simp only [deltaTr, epsTr, h0, ↓reduceIte, sub_zero]
    have hle2 : ∀ x : (Fin (N / (d * d)) × (Fin d × Fin d)) → Fin d,
        ((tomoEstimate d hd (N / (d * d)) x).1 - ρ.1).traceNorm ≤ 2 := fun x ↦ by
      have hdm := isDensityMatrix_of_mem_pureStates (tomoEstimate d hd (N / (d * d)) x).2
      rw [sub_eq_add_neg]
      calc
        ((tomoEstimate d hd (N / (d * d)) x).1 + -ρ.1).traceNorm
            ≤ (tomoEstimate d hd (N / (d * d)) x).1.traceNorm + (-ρ.1).traceNorm :=
          Matrix.traceNorm_add_le _ _
        _ = 1 + 1 := by
          rw [Matrix.traceNorm_neg, traceNorm_of_isDensityMatrix hdm,
            traceNorm_of_isDensityMatrix hρD]
        _ = 2 := by norm_num
    have hsum : (∑ x : (Fin (N / (d * d)) × (Fin d × Fin d)) → Fin d,
        if ((tomoEstimate d hd (N / (d * d)) x).1 - ρ.1).traceNorm ≤ 2 then
          (tomoMeasPOVM d N).densityProb (kronPow N ρ.1) x
        else 0) =
        ∑ x : (Fin (N / (d * d)) × (Fin d × Fin d)) → Fin d,
          (tomoMeasPOVM d N).densityProb (kronPow N ρ.1) x :=
      Finset.sum_congr rfl fun x _ ↦ ite_eq_left (hle2 x)
    rw [hsum, (tomoMeasPOVM d N).sum_densityProb, hρN.trace_eq_one, Complex.one_re]
  · have hKpos : 0 < N / (d * d) := Nat.pos_of_ne_zero h0
    let η : ℝ := (Real.sqrt (Real.sqrt ((N / (d * d) : ℕ) : ℝ)))⁻¹
    have hη_pos : 0 < η := by positivity
    have hcheb := tomoProd_chebyshev_bound hd hKpos hη_pos ρ
    have hη_eps : 4 * (d : ℝ) ^ 2 * η = epsTr N := by
      simp only [η, epsTr, h0, ↓reduceIte, div_eq_mul_inv]
    have hη_del : (d : ℝ) ^ 3 / (4 * ((N / (d * d) : ℕ) : ℝ) * η ^ 2) = deltaTr N := by
      simp only [η, deltaTr, h0, ↓reduceIte, inv_pow]
      have hsq : Real.sqrt (Real.sqrt ((N / (d * d) : ℕ) : ℝ)) ^ 2 =
          Real.sqrt ((N / (d * d) : ℕ) : ℝ) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      rw [hsq]
      have hsq2 : ((N / (d * d) : ℕ) : ℝ) =
          Real.sqrt ((N / (d * d) : ℕ) : ℝ) * Real.sqrt ((N / (d * d) : ℕ) : ℝ) :=
        (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      have hspos : Real.sqrt ((N / (d * d) : ℕ) : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hKpos)).ne'
      conv_lhs => rw [hsq2]
      field_simp [hspos]
      exact Real.sqrt_sq (Real.sqrt_nonneg _)
    rw [hη_eps, hη_del] at hcheb
    refine hcheb.trans_eq ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [tomoMeasPOVM_densityProb hρD x]

/-- **Unconditional existence of relaxed vector tomography** (`def_sttom2`) on `ℂ^d` (`d > 0`),
combining `exists_traceNormTomography` with Theorem 3 (`toRelaxedVectorTomography`). -/
theorem exists_relaxedVectorTomography {d : ℕ} (hd : 0 < d) :
    Nonempty (RelaxedVectorTomography (Fin d) (Fin d) (fun i ↦ vecAt hd i) (dominantIndex hd)) :=
  let ⟨T⟩ := exists_traceNormTomography hd
  ⟨T.toRelaxedVectorTomography hd⟩

end ExplicitTomography

end Papers.arxiv_2111_02391
