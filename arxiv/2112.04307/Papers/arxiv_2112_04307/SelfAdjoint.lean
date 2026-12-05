module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Baddoo, Benjamin Herrmann,
   Beverley J. McKeon, J. Nathan Kutz, Steven L. Brunton, "Physics-informed dynamic mode
   decomposition (piDMD)", arXiv:2112.04307 (v1), https://arxiv.org/abs/2112.04307. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import Papers.arxiv_2112_04307.Defs

/-!
# Self-Adjoint and Skew-Adjoint piDMD (`arXiv:2112.04307v1`, Section 4.3 & Appendix B.1)

This module formalizes Section 4.3 (`selfadjoint.tex`) and Appendix B.1 (`appendices.tex`) of
Baddoo–Herrmann–McKeon–Kutz–Brunton on physics-informed dynamic mode decomposition (piDMD) for
self-adjoint (symmetric/Hermitian) and skew-adjoint (skew-symmetric/skew-Hermitian) systems:

- Unitary-coordinate reduction of the Frobenius residual and symmetry constraints
  (`isHermitian_conj_unitary_iff`, `skewHermitian_conj_unitary_iff`) under an SVD
  `X = U * Σ * Vᴴ` (`Eq:sym1`).
- Closed-form minimum-Frobenius-norm Hermitian piDMD solution `A = U * L * Uᴴ` (`Eq:sym1`,
  `Eq:symL`) over any `RCLike` scalar field `𝕜` (unifying real symmetric and complex Hermitian
  problems), together with its exact Pythagorean optimality decomposition, uniqueness of the
  minimum-norm minimizer, and unconditional existence via `Matrix.exists_unitary_full_svd` and
  `Matrix.canonicalFullSVD`.
- Closed-form minimum-Frobenius-norm skew-Hermitian piDMD solution `A = U * S * Uᴴ` (`Eq:symS`,
  Appendix B.1) and its real skew-symmetric specialization, with uniqueness and existence.
- Low-rank rank-`r` truncated Hermitian piDMD (`U_r * L_r * U_rᴴ`), preserving self-adjointness,
  real spectrum and unitary diagonalizability (`Matrix.IsHermitian.spectral_theorem`), and solving
  the projected `r × r` Hermitian piDMD problem on `(U_rᴴ * X, U_rᴴ * Y)`.
- Concrete `2 × 2` nontrivial real symmetric and skew-symmetric piDMD witnesses.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2112_04307

open Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder

public section

/-! ### Unitary-Coordinate Reduction -/

private lemma conjTranspose_mem_unitaryGroup {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) :
    Uᴴ ∈ Matrix.unitaryGroup n 𝕜 :=
  Matrix.mem_unitaryGroup_iff.mpr <| by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU

private lemma conjTranspose_eq_smul_conj_unitary_iff {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜)
    (ε : 𝕜) (A : Matrix n n 𝕜) :
    Aᴴ = ε • A ↔ (Uᴴ * A * U)ᴴ = ε • (Uᴴ * A * U) := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  constructor
  · intro hA
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  · intro hB
    have hconj : U * (Uᴴ * A * U)ᴴ * Uᴴ = U * (ε • (Uᴴ * A * U)) * Uᴴ := by rw [hB]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_smul, Matrix.smul_mul] at hconj
    have hL : U * (Uᴴ * (Aᴴ * U)) * Uᴴ = Aᴴ := by
      calc
        U * (Uᴴ * (Aᴴ * U)) * Uᴴ = (U * Uᴴ) * Aᴴ * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = Aᴴ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    have hR : U * (Uᴴ * A * U) * Uᴴ = A := by
      calc
        U * (Uᴴ * A * U) * Uᴴ = (U * Uᴴ) * A * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = A := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    rw [hL, hR] at hconj
    exact hconj

/-- Unitary conjugation preserves the Hermitian condition `Aᴴ = A`. -/
theorem isHermitian_conj_unitary_iff {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) (A : Matrix n n 𝕜) :
    A.IsHermitian ↔ (Uᴴ * A * U).IsHermitian := by
  simpa [Matrix.IsHermitian] using conjTranspose_eq_smul_conj_unitary_iff hU (1 : 𝕜) A

/-- Unitary conjugation preserves the skew-Hermitian condition `Aᴴ = -A`. -/
theorem skewHermitian_conj_unitary_iff {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) (A : Matrix n n 𝕜) :
    Aᴴ = -A ↔ (Uᴴ * A * U)ᴴ = -(Uᴴ * A * U) := by
  simpa using conjTranspose_eq_smul_conj_unitary_iff hU (-1 : 𝕜) A

/-- Unitary conjugation preserves the Frobenius norm of a square matrix. -/
theorem frobenius_norm_conj_unitary {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) (A : Matrix n n 𝕜) :
    ‖Uᴴ * A * U‖ = ‖A‖ := by
  rw [frobenius_norm_mul_unitary_right _ hU,
    frobenius_norm_mul_unitary_left (conjTranspose_mem_unitaryGroup hU)]

/-- Unitary similarity `U * L * Uᴴ` preserves the Frobenius norm. -/
theorem frobenius_norm_mul_unitary_conj {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) (L : Matrix n n 𝕜) :
    ‖U * L * Uᴴ‖ = ‖L‖ := by
  rw [frobenius_norm_mul_unitary_right _ (conjTranspose_mem_unitaryGroup hU),
    frobenius_norm_mul_unitary_left hU]

/-- Unitary-coordinate reduction of the squared Frobenius residual under `X = U * S * Vᴴ`. -/
theorem frobenius_norm_sq_sub_mul_svd {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {X Y S : Matrix n m 𝕜} {U : Matrix n n 𝕜} {V : Matrix m m 𝕜}
    (hU : U ∈ Matrix.unitaryGroup n 𝕜) (hV : V ∈ Matrix.unitaryGroup m 𝕜)
    (hX : X = U * S * Vᴴ) (A : Matrix n n 𝕜) :
    ‖Y - A * X‖ ^ 2 = ‖Uᴴ * Y * V - (Uᴴ * A * U) * S‖ ^ 2 := by
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hrew : Uᴴ * (Y - A * X) * V = Uᴴ * Y * V - (Uᴴ * A * U) * S := by
    rw [hX, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc
      Uᴴ * (A * (U * S * Vᴴ)) * V
        = (Uᴴ * A * U) * S * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * A * U) * S := by rw [hVV, Matrix.mul_one]
  rw [← hrew, frobenius_norm_sq_mul_unitary_right _ hV,
    frobenius_norm_sq_mul_unitary_left (conjTranspose_mem_unitaryGroup hU)]

/-- Unitary-coordinate reduction of the Frobenius residual under `X = U * S * Vᴴ`. -/
theorem frobenius_norm_sub_mul_svd {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {X Y S : Matrix n m 𝕜} {U : Matrix n n 𝕜} {V : Matrix m m 𝕜}
    (hU : U ∈ Matrix.unitaryGroup n 𝕜) (hV : V ∈ Matrix.unitaryGroup m 𝕜)
    (hX : X = U * S * Vᴴ) (A : Matrix n n 𝕜) :
    ‖Y - A * X‖ = ‖Uᴴ * Y * V - (Uᴴ * A * U) * S‖ := by
  have h := frobenius_norm_sq_sub_mul_svd (Y := Y) hU hV hX A
  nlinarith [norm_nonneg (Y - A * X), norm_nonneg (Uᴴ * Y * V - (Uᴴ * A * U) * S)]

/-! ### Private Unified Signed Procrustes Engine (`ε = 1` Hermitian, `ε = -1` Skew-Hermitian) -/

private def padS {n m : ℕ} (σ : Fin (min n m) → ℝ) (i : Fin n) : ℝ :=
  if hi : i.1 < m then σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ else 0

private def padC {𝕜 : Type*} [Zero 𝕜] {n m : ℕ} (C : Matrix (Fin n) (Fin m) 𝕜)
    (i j : Fin n) : 𝕜 :=
  if hj : j.1 < m then C i ⟨j.1, hj⟩ else 0

private def signedProcrustes {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} (ε : 𝕜)
    (σ : Fin (min n m) → ℝ) (C : Matrix (Fin n) (Fin m) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦
    (ε * ((padS σ i : 𝕜) * star (padC C j i)) + (padS σ j : 𝕜) * padC C i j) /
      ((padS σ i ^ 2 + padS σ j ^ 2 : ℝ) : 𝕜)

private lemma norm_sq_sub_rclike {𝕜 : Type*} [RCLike 𝕜] (u v : 𝕜) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * RCLike.re (star u * v) + ‖v‖ ^ 2 := by
  have hnorm : ∀ x : 𝕜, ‖x‖ ^ 2 = RCLike.re (star x * x) := fun x ↦ by
    rw [mul_comm, RCLike.star_def, RCLike.mul_conj]
    simp
  rw [hnorm (u - v), hnorm u, hnorm v, star_sub, sub_mul, mul_sub, mul_sub,
    map_sub, map_sub, map_sub]
  have hcross : RCLike.re (star v * u) = RCLike.re (star u * v) := by
    have hconj : star (star u * v) = star v * u := by simp [mul_comm]
    rw [← hconj, RCLike.star_def, RCLike.conj_re]
  linarith

private lemma scalar_pair_pythagoras {𝕜 : Type*} [RCLike 𝕜] {ε : 𝕜}
    (hε : ε = 1 ∨ ε = -1) (σ₁ σ₂ : ℝ) (z₁ z₂ b : 𝕜) :
    let l : 𝕜 := (ε * ((σ₁ : 𝕜) * star z₂) + (σ₂ : 𝕜) * z₁) / ((σ₁ ^ 2 + σ₂ ^ 2 : ℝ) : 𝕜)
    ‖z₁ - b * (σ₂ : 𝕜)‖ ^ 2 + ‖z₂ - ε * star b * (σ₁ : 𝕜)‖ ^ 2 =
      (‖z₁ - l * (σ₂ : 𝕜)‖ ^ 2 + ‖z₂ - ε * star l * (σ₁ : 𝕜)‖ ^ 2) +
        (σ₁ ^ 2 + σ₂ ^ 2) * ‖b - l‖ ^ 2 := by
  intro l
  have hε_star : star ε = ε := by rcases hε with rfl | rfl <;> simp
  have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
  have hε_norm : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hrewrite : ∀ x : 𝕜, ‖z₂ - ε * star x * (σ₁ : 𝕜)‖ = ‖ε * star z₂ - x * (σ₁ : 𝕜)‖ := by
    intro x
    have hstep : ε * star (z₂ - ε * star x * (σ₁ : 𝕜)) = ε * star z₂ - x * (σ₁ : 𝕜) := by
      rw [star_sub, star_mul, star_mul, hε_star, star_star, RCLike.star_def, RCLike.conj_ofReal,
        ← RCLike.star_def, mul_sub]
      congr 1
      calc
        ε * ((σ₁ : 𝕜) * (x * ε)) = (ε * ε) * (x * (σ₁ : 𝕜)) := by ring
        _ = x * (σ₁ : 𝕜) := by rw [hε_sq, one_mul]
    calc
      ‖z₂ - ε * star x * (σ₁ : 𝕜)‖ = ‖star (z₂ - ε * star x * (σ₁ : 𝕜))‖ := (norm_star _).symm
      _ = ‖ε‖ * ‖star (z₂ - ε * star x * (σ₁ : 𝕜))‖ := by rw [hε_norm, one_mul]
      _ = ‖ε * star (z₂ - ε * star x * (σ₁ : 𝕜))‖ := (norm_mul _ _).symm
      _ = ‖ε * star z₂ - x * (σ₁ : 𝕜)‖ := by rw [hstep]
  rw [hrewrite b, hrewrite l]
  set d : 𝕜 := b - l
  set u₁ : 𝕜 := z₁ - l * (σ₂ : 𝕜)
  set u₂ : 𝕜 := ε * star z₂ - l * (σ₁ : 𝕜)
  have h1 : z₁ - b * (σ₂ : 𝕜) = u₁ - d * (σ₂ : 𝕜) := by simp only [u₁, d]; ring
  have h2 : ε * star z₂ - b * (σ₁ : 𝕜) = u₂ - d * (σ₁ : 𝕜) := by simp only [u₂, d]; ring
  rw [h1, h2, norm_sq_sub_rclike u₁, norm_sq_sub_rclike u₂]
  have hquad : ‖d * (σ₂ : 𝕜)‖ ^ 2 + ‖d * (σ₁ : 𝕜)‖ ^ 2 = (σ₁ ^ 2 + σ₂ ^ 2) * ‖d‖ ^ 2 := by
    rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, mul_pow, mul_pow,
      sq_abs, sq_abs]
    ring
  have horth_vec : u₁ * (σ₂ : 𝕜) + u₂ * (σ₁ : 𝕜) = 0 := by
    have hexp : u₁ * (σ₂ : 𝕜) + u₂ * (σ₁ : 𝕜) =
        (ε * ((σ₁ : 𝕜) * star z₂) + (σ₂ : 𝕜) * z₁) - l * ((σ₁ ^ 2 + σ₂ ^ 2 : ℝ) : 𝕜) := by
      simp only [u₁, u₂]
      push_cast
      ring
    rw [hexp]
    by_cases hden : σ₁ ^ 2 + σ₂ ^ 2 = 0
    · have hσ₁ : σ₁ = 0 := by nlinarith
      have hσ₂ : σ₂ = 0 := by nlinarith
      simp [hσ₁, hσ₂]
    · have hden' : ((σ₁ ^ 2 + σ₂ ^ 2 : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hden
      rw [show l * ((σ₁ ^ 2 + σ₂ ^ 2 : ℝ) : 𝕜) = ε * ((σ₁ : 𝕜) * star z₂) + (σ₂ : 𝕜) * z₁ from
        div_mul_cancel₀ _ hden', sub_self]
  have hcross : star u₁ * (d * (σ₂ : 𝕜)) + star u₂ * (d * (σ₁ : 𝕜)) = 0 := by
    have hfactor : star u₁ * (d * (σ₂ : 𝕜)) + star u₂ * (d * (σ₁ : 𝕜)) =
        star (u₁ * (σ₂ : 𝕜) + u₂ * (σ₁ : 𝕜)) * d := by
      simp only [star_add, star_mul, RCLike.star_def, RCLike.conj_ofReal]
      ring
    rw [hfactor, horth_vec, star_zero, zero_mul]
  have hre : RCLike.re (star u₁ * (d * (σ₂ : 𝕜))) + RCLike.re (star u₂ * (d * (σ₁ : 𝕜))) = 0 := by
    rw [← map_add, hcross, map_zero]
  linarith

private lemma signedProcrustes_conjTranspose {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {ε : 𝕜}
    (hε : ε = 1 ∨ ε = -1) (σ : Fin (min n m) → ℝ) (C : Matrix (Fin n) (Fin m) 𝕜) :
    (signedProcrustes ε σ C)ᴴ = ε • signedProcrustes ε σ C := by
  have hε_star : star ε = ε := by rcases hε with rfl | rfl <;> simp
  have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, signedProcrustes,
    Matrix.of_apply]
  rw [star_div₀, star_add, star_mul, star_mul, star_mul, hε_star, star_star,
    RCLike.star_def, RCLike.conj_ofReal, RCLike.conj_ofReal, RCLike.conj_ofReal,
    ← RCLike.star_def, add_comm (padS σ j ^ 2), mul_div_assoc']
  congr 1
  calc
    padC C i j * (padS σ j : 𝕜) * ε + star (padC C j i) * (padS σ i : 𝕜)
      = (ε * ε) * ((padS σ i : 𝕜) * star (padC C j i)) +
          ε * ((padS σ j : 𝕜) * padC C i j) := by rw [hε_sq]; ring
    _ = ε * (ε * ((padS σ i : 𝕜) * star (padC C j i)) +
          (padS σ j : 𝕜) * padC C i j) := by ring

private lemma mul_rectDiagMatrix_apply {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (B : Matrix (Fin n) (Fin n) 𝕜) (σ : Fin (min n m) → ℝ) (i : Fin n) (j : Fin m) :
    (B * Matrix.rectDiagMatrix (fun k ↦ (σ k : 𝕜))) i j =
      if hj : j.1 < n then B i ⟨j.1, hj⟩ * (σ ⟨j.1, Nat.lt_min.2 ⟨hj, j.2⟩⟩ : 𝕜) else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
    · simp [Matrix.rectDiagMatrix_apply]
    · intro k _ hk
      have hne : k.1 ≠ j.1 := fun h ↦ hk (Fin.ext h)
      simp [Matrix.rectDiagMatrix_apply, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : k.1 ≠ j.1 := fun h ↦ hj (h ▸ k.2)
    simp [Matrix.rectDiagMatrix_apply, hne]

private lemma frobenius_norm_sq_sub_mul_rectDiag {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (B : Matrix (Fin n) (Fin n) 𝕜) (σ : Fin (min n m) → ℝ) (C : Matrix (Fin n) (Fin m) 𝕜) :
    ‖C - B * Matrix.rectDiagMatrix (fun k ↦ (σ k : 𝕜))‖ ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, ‖padC C i j - B i j * (padS σ j : 𝕜)‖ ^ 2) +
      (∑ i : Fin n, ∑ j : Fin m, if n ≤ j.1 then ‖C i j‖ ^ 2 else 0) := by
  rw [frobenius_norm_sq_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit_m :
      ∑ j : Fin m, ‖(C - B * Matrix.rectDiagMatrix (fun k ↦ (σ k : 𝕜))) i j‖ ^ 2 =
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < n),
          ‖C i j - (B * Matrix.rectDiagMatrix (fun k ↦ (σ k : 𝕜))) i j‖ ^ 2) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < n),
          ‖C i j - (B * Matrix.rectDiagMatrix (fun k ↦ (σ k : 𝕜))) i j‖ ^ 2) := by
    simpa [Matrix.sub_apply] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ j.1 < n)
        (fun j ↦ ‖C i j - (B * Matrix.rectDiagMatrix (fun k ↦ (σ k : 𝕜))) i j‖ ^ 2)).symm
  rw [hsplit_m]
  congr 1
  · have hsplit_n :
        ∑ k : Fin n, ‖padC C i k - B i k * (padS σ k : 𝕜)‖ ^ 2 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < m),
          ‖padC C i k - B i k * (padS σ k : 𝕜)‖ ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 < m)]
      have hzero :
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < m),
            ‖padC C i k - B i k * (padS σ k : 𝕜)‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hnot : ¬ k.1 < m := (Finset.mem_filter.mp hk).2
        simp [padC, padS, hnot]
      rw [hzero, add_zero]
    rw [hsplit_n]
    refine Finset.sum_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    · intro k hk
      refine ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩
    · intro j hj
      have hjlt : j.1 < n := (Finset.mem_filter.mp hj).2
      rw [mul_rectDiagMatrix_apply, dite_eq_left hjlt]
      simp [padC, padS, j.2]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < n
    · have hge : ¬ n ≤ j.1 := not_le.mpr hj
      simp [hj, hge]
    · have hge : n ≤ j.1 := le_of_not_gt hj
      rw [mul_rectDiagMatrix_apply, dite_eq_right hj]
      simp [hj, hge]

private lemma frobenius_norm_sq_sub_mul_signedProcrustes {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    {ε : 𝕜} (hε : ε = 1 ∨ ε = -1) (σ : Fin (min n m) → ℝ) (C : Matrix (Fin n) (Fin m) 𝕜)
    {B : Matrix (Fin n) (Fin n) 𝕜} (hB : Bᴴ = ε • B) :
    ‖C - B * Matrix.rectDiagMatrix (fun k ↦ (σ k : 𝕜))‖ ^ 2 =
      ‖C - signedProcrustes ε σ C * Matrix.rectDiagMatrix (fun k ↦ (σ k : 𝕜))‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          (padS σ i ^ 2 + padS σ j ^ 2) * ‖B i j - signedProcrustes ε σ C i j‖ ^ 2 := by
  set L := signedProcrustes ε σ C
  have hL : Lᴴ = ε • L := signedProcrustes_conjTranspose hε σ C
  have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
  have hflip : ∀ M : Matrix (Fin n) (Fin n) 𝕜, Mᴴ = ε • M →
      ∀ i j : Fin n, M j i = ε * star (M i j) := by
    intro M hM i j
    have h := congrArg (fun N : Matrix (Fin n) (Fin n) 𝕜 ↦ N j i) hM
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul] at h
    calc
      M j i = (ε * ε) * M j i := by rw [hε_sq, one_mul]
      _ = ε * (ε * M j i) := by rw [mul_assoc]
      _ = ε * star (M i j) := by rw [← h]
  rw [frobenius_norm_sq_sub_mul_rectDiag B σ C, frobenius_norm_sq_sub_mul_rectDiag L σ C]
  have hdouble :
      2 * (∑ i : Fin n, ∑ j : Fin n, ‖padC C i j - B i j * (padS σ j : 𝕜)‖ ^ 2) =
        2 * (∑ i : Fin n, ∑ j : Fin n, ‖padC C i j - L i j * (padS σ j : 𝕜)‖ ^ 2) +
          ∑ i : Fin n, ∑ j : Fin n, (padS σ i ^ 2 + padS σ j ^ 2) * ‖B i j - L i j‖ ^ 2 := by
    have hsym : ∀ f : Fin n → Fin n → ℝ,
        2 * (∑ i : Fin n, ∑ j : Fin n, f i j) =
          ∑ i : Fin n, ∑ j : Fin n, (f i j + f j i) := fun f ↦ by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j ↦ f j i), two_mul]
    rw [hsym (fun i j ↦ ‖padC C i j - B i j * (padS σ j : 𝕜)‖ ^ 2),
      hsym (fun i j ↦ ‖padC C i j - L i j * (padS σ j : 𝕜)‖ ^ 2),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hflip B hB i j, hflip L hL i j]
    exact scalar_pair_pythagoras hε (padS σ i) (padS σ j) (padC C i j) (padC C j i) (B i j)
  linarith

private lemma frobenius_norm_sq_eq_signedProcrustes_add {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    {ε : 𝕜} (hε : ε = 1 ∨ ε = -1) (σ : Fin (min n m) → ℝ) (C : Matrix (Fin n) (Fin m) 𝕜)
    {B : Matrix (Fin n) (Fin n) 𝕜} (hB : Bᴴ = ε • B)
    (heq : ‖C - B * Matrix.rectDiagMatrix (fun k ↦ (σ k : 𝕜))‖ =
      ‖C - signedProcrustes ε σ C * Matrix.rectDiagMatrix (fun k ↦ (σ k : 𝕜))‖) :
    ‖B‖ ^ 2 = ‖signedProcrustes ε σ C‖ ^ 2 + ‖B - signedProcrustes ε σ C‖ ^ 2 := by
  set L := signedProcrustes ε σ C
  have hpyth := frobenius_norm_sq_sub_mul_signedProcrustes hε σ C hB
  rw [heq] at hpyth
  have hsum_zero :
      ∑ i : Fin n, ∑ j : Fin n, (padS σ i ^ 2 + padS σ j ^ 2) * ‖B i j - L i j‖ ^ 2 = 0 := by
    linarith
  have hentry_zero : ∀ i j : Fin n,
      (padS σ i ^ 2 + padS σ j ^ 2) * ‖B i j - L i j‖ ^ 2 = 0 := by
    intro i j
    have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (sq_nonneg _)).mp hsum_zero i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)).mp hi_zero j
        (Finset.mem_univ j)
  rw [frobenius_norm_sq_eq_sum B, frobenius_norm_sq_eq_sum L, frobenius_norm_sq_eq_sum (B - L),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.sub_apply]
  rcases mul_eq_zero.mp (hentry_zero i j) with hden | hdiff
  · have hLij : L i j = 0 := by
      simp only [L, signedProcrustes, Matrix.of_apply]
      rw [hden, RCLike.ofReal_zero, div_zero]
    rw [hLij, sub_zero, norm_zero, zero_pow two_ne_zero, zero_add]
  · have hEq : B i j = L i j := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
    rw [hEq, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]

private lemma isMinNormPiDMDMin_signedPiDMD {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    {ε : 𝕜} (hε : ε = 1 ∨ ε = -1)
    {X Y : Matrix (Fin n) (Fin m) 𝕜}
    {U : Matrix (Fin n) (Fin n) 𝕜} {V : Matrix (Fin m) (Fin m) 𝕜}
    {σ : Fin (min n m) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) 𝕜) (hV : V ∈ Matrix.unitaryGroup (Fin m) 𝕜)
    (hX : X = U * Matrix.rectDiagMatrix (fun k ↦ (σ k : 𝕜)) * Vᴴ) :
    let A := U * signedProcrustes ε σ (Uᴴ * Y * V) * Uᴴ
    IsMinNormPiDMDMin {B : Matrix (Fin n) (Fin n) 𝕜 | Bᴴ = ε • B} X Y A ∧
      ∀ B, IsMinNormPiDMDMin {M : Matrix (Fin n) (Fin n) 𝕜 | Mᴴ = ε • M} X Y B → B = A := by
  intro A
  set C := Uᴴ * Y * V
  set L := signedProcrustes ε σ C
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hL : Lᴴ = ε • L := signedProcrustes_conjTranspose hε σ C
  have hUAU : Uᴴ * A * U = L := by
    calc
      Uᴴ * (U * L * Uᴴ) * U = (Uᴴ * U) * L * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = L := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
  have hA_mem : Aᴴ = ε • A :=
    (conjTranspose_eq_smul_conj_unitary_iff hU ε A).mpr (by rw [hUAU]; exact hL)
  have hmin : IsPiDMDMin {B : Matrix (Fin n) (Fin n) 𝕜 | Bᴴ = ε • B} X Y A := by
    rw [isPiDMDMin_iff]
    refine ⟨hA_mem, fun B hB ↦ ?_⟩
    have hpyth := frobenius_norm_sq_sub_mul_signedProcrustes hε σ C
      ((conjTranspose_eq_smul_conj_unitary_iff hU ε B).mp hB)
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (padS σ i ^ 2 + padS σ j ^ 2) * ‖(Uᴴ * B * U) i j - L i j‖ ^ 2 := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    have hsqA := frobenius_norm_sq_sub_mul_svd (Y := Y) hU hV hX A
    have hsqB := frobenius_norm_sq_sub_mul_svd (Y := Y) hU hV hX B
    rw [hUAU] at hsqA
    nlinarith [norm_nonneg (Y - A * X), norm_nonneg (Y - B * X)]
  have hpyth_norm : ∀ B, IsPiDMDMin {M : Matrix (Fin n) (Fin n) 𝕜 | Mᴴ = ε • M} X Y B →
      ‖B‖ ^ 2 = ‖A‖ ^ 2 + ‖B - A‖ ^ 2 := by
    intro B hB
    have hB' := isPiDMDMin_iff.mp hB
    have hmin' := isPiDMDMin_iff.mp hmin
    have hEq_res : ‖Y - B * X‖ = ‖Y - A * X‖ := le_antisymm (hB'.2 A hA_mem) (hmin'.2 B hB'.1)
    rw [frobenius_norm_sub_mul_svd hU hV hX B, frobenius_norm_sub_mul_svd hU hV hX A,
      hUAU] at hEq_res
    have hnorm := frobenius_norm_sq_eq_signedProcrustes_add hε σ C
      ((conjTranspose_eq_smul_conj_unitary_iff hU ε B).mp hB'.1) hEq_res
    have hsub : Uᴴ * (B - A) * U = Uᴴ * B * U - L := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hUAU]
    rw [← frobenius_norm_conj_unitary hU B, ← frobenius_norm_conj_unitary hU A,
      ← frobenius_norm_conj_unitary hU (B - A), hUAU, hsub]
    exact hnorm
  have hminNorm : IsMinNormPiDMDMin {B : Matrix (Fin n) (Fin n) 𝕜 | Bᴴ = ε • B} X Y A := by
    rw [isMinNormPiDMDMin_iff]
    refine ⟨hmin, fun B hB ↦ ?_⟩
    have h := hpyth_norm B hB
    nlinarith [norm_nonneg A, norm_nonneg B, sq_nonneg ‖B - A‖]
  refine ⟨hminNorm, fun B hB ↦ ?_⟩
  have hB' := isMinNormPiDMDMin_iff.mp hB
  have hminNorm' := isMinNormPiDMDMin_iff.mp hminNorm
  have hnorm_eq : ‖B‖ = ‖A‖ := le_antisymm (hB'.2 A hmin) (hminNorm'.2 B hB'.1)
  have h := hpyth_norm B hB'.1
  rw [hnorm_eq] at h
  have hzero : ‖B - A‖ = 0 := by nlinarith [norm_nonneg (B - A)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-! ### Self-Adjoint (Symmetric / Hermitian) piDMD (`Eq:sym1`, `Eq:symL`) -/

/-- Closed-form SVD-coordinate factor `L` for the symmetric/Hermitian Procrustes problem
(`Eq:symL`, `selfadjoint.tex:24-29`):
`L i j = (σ_i * conj(C_{j,i}) + σ_j * C_{i,j}) / (σ_i^2 + σ_j^2)` when `σ_i^2 + σ_j^2 ≠ 0`
(and `0` otherwise, with `σ_k = 0` and `C_{a,k} = 0` for `k ≥ m`). -/
def hermitianProcrustesL {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (σ : Fin (min n m) → ℝ) (C : Matrix (Fin n) (Fin m) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦
    let si : ℝ := if hi : i.1 < m then σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ else 0
    let sj : ℝ := if hj : j.1 < m then σ ⟨j.1, Nat.lt_min.2 ⟨j.2, hj⟩⟩ else 0
    let cij : 𝕜 := if hj : j.1 < m then C i ⟨j.1, hj⟩ else 0
    let cji : 𝕜 := if hi : i.1 < m then C j ⟨i.1, hi⟩ else 0
    ((si : 𝕜) * star cji + (sj : 𝕜) * cij) / ((si ^ 2 + sj ^ 2 : ℝ) : 𝕜)

/-- Definitional expansion of `hermitianProcrustesL`. -/
theorem hermitianProcrustesL_def {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (σ : Fin (min n m) → ℝ) (C : Matrix (Fin n) (Fin m) 𝕜) :
    hermitianProcrustesL σ C =
      Matrix.of fun i j ↦
        let si : ℝ := if hi : i.1 < m then σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ else 0
        let sj : ℝ := if hj : j.1 < m then σ ⟨j.1, Nat.lt_min.2 ⟨j.2, hj⟩⟩ else 0
        let cij : 𝕜 := if hj : j.1 < m then C i ⟨j.1, hj⟩ else 0
        let cji : 𝕜 := if hi : i.1 < m then C j ⟨i.1, hi⟩ else 0
        ((si : 𝕜) * star cji + (sj : 𝕜) * cij) / ((si ^ 2 + sj ^ 2 : ℝ) : 𝕜) := by
  rfl

/-- Entrywise evaluation of `hermitianProcrustesL`. -/
theorem hermitianProcrustesL_apply {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (σ : Fin (min n m) → ℝ) (C : Matrix (Fin n) (Fin m) 𝕜) (i j : Fin n) :
    hermitianProcrustesL σ C i j =
      ((if hi : i.1 < m then σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ else 0 : ℝ) *
          star (if hi : i.1 < m then C j ⟨i.1, hi⟩ else 0) +
        (if hj : j.1 < m then σ ⟨j.1, Nat.lt_min.2 ⟨j.2, hj⟩⟩ else 0 : ℝ) *
          (if hj : j.1 < m then C i ⟨j.1, hj⟩ else 0)) /
        (((if hi : i.1 < m then σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ else 0) ^ 2 +
          (if hj : j.1 < m then σ ⟨j.1, Nat.lt_min.2 ⟨j.2, hj⟩⟩ else 0) ^ 2 : ℝ) : 𝕜) := by
  rfl

private lemma hermitianProcrustesL_eq_signedProcrustes {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (σ : Fin (min n m) → ℝ) (C : Matrix (Fin n) (Fin m) 𝕜) :
    hermitianProcrustesL σ C = signedProcrustes 1 σ C := by
  ext i j
  simp [hermitianProcrustesL_apply, signedProcrustes, padS, padC]

/-- For indices `i, j < m`, `hermitianProcrustesL σ C i j` matches `Eq:symL`. -/
theorem hermitianProcrustesL_apply_of_lt {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (σ : Fin (min n m) → ℝ) (C : Matrix (Fin n) (Fin m) 𝕜)
    {i j : Fin n} (hi : i.1 < m) (hj : j.1 < m) :
    hermitianProcrustesL σ C i j =
      ((σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ : 𝕜) * star (C j ⟨i.1, hi⟩) +
        (σ ⟨j.1, Nat.lt_min.2 ⟨j.2, hj⟩⟩ : 𝕜) * C i ⟨j.1, hj⟩) /
        ((σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 +
          σ ⟨j.1, Nat.lt_min.2 ⟨j.2, hj⟩⟩ ^ 2 : ℝ) : 𝕜) := by
  simp [hermitianProcrustesL_apply, hi, hj]

/-- The Procrustes factor `hermitianProcrustesL σ C` is Hermitian (`Lᴴ = L`). -/
theorem hermitianProcrustesL_isHermitian {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (σ : Fin (min n m) → ℝ) (C : Matrix (Fin n) (Fin m) 𝕜) :
    (hermitianProcrustesL σ C).IsHermitian := by
  rw [Matrix.IsHermitian, hermitianProcrustesL_eq_signedProcrustes,
    signedProcrustes_conjTranspose (Or.inl rfl), one_smul]

/-- Closed-form symmetric/Hermitian piDMD operator `A = U * L * Uᴴ` (`Eq:sym1`, `Eq:symL`). -/
def hermitianPiDMD {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (U : Matrix (Fin n) (Fin n) 𝕜) (V : Matrix (Fin m) (Fin m) 𝕜)
    (σ : Fin (min n m) → ℝ) (Y : Matrix (Fin n) (Fin m) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  U * hermitianProcrustesL σ (Uᴴ * Y * V) * Uᴴ

/-- Definitional expansion of `hermitianPiDMD`. -/
theorem hermitianPiDMD_def {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (U : Matrix (Fin n) (Fin n) 𝕜) (V : Matrix (Fin m) (Fin m) 𝕜)
    (σ : Fin (min n m) → ℝ) (Y : Matrix (Fin n) (Fin m) 𝕜) :
    hermitianPiDMD U V σ Y = U * hermitianProcrustesL σ (Uᴴ * Y * V) * Uᴴ := by
  rfl

/-- `hermitianPiDMD U V σ Y` is always Hermitian (self-adjoint). -/
theorem hermitianPiDMD_isHermitian {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (U : Matrix (Fin n) (Fin n) 𝕜) (V : Matrix (Fin m) (Fin m) 𝕜)
    (σ : Fin (min n m) → ℝ) (Y : Matrix (Fin n) (Fin m) 𝕜) :
    (hermitianPiDMD U V σ Y).IsHermitian := by
  rw [hermitianPiDMD_def, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (hermitianProcrustesL_isHermitian σ _).eq,
    ← Matrix.mul_assoc]

/-- Exact Pythagorean residual identity for any Hermitian candidate `B` under an SVD
`X = U * rectDiagMatrix σ * Vᴴ` (`selfadjoint.tex`, `Eq:sym1`, `Eq:symL`). -/
theorem frobenius_norm_sq_sub_mul_hermitianPiDMD {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    {X Y : Matrix (Fin n) (Fin m) 𝕜}
    {U : Matrix (Fin n) (Fin n) 𝕜} {V : Matrix (Fin m) (Fin m) 𝕜}
    {σ : Fin (min n m) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) 𝕜) (hV : V ∈ Matrix.unitaryGroup (Fin m) 𝕜)
    (hX : X = U * Matrix.rectDiagMatrix (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    {B : Matrix (Fin n) (Fin n) 𝕜} (hB : B.IsHermitian) :
    ‖Y - B * X‖ ^ 2 =
      ‖Y - hermitianPiDMD U V σ Y * X‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          ((if hi : i.1 < m then σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ else 0) ^ 2 +
           (if hj : j.1 < m then σ ⟨j.1, Nat.lt_min.2 ⟨j.2, hj⟩⟩ else 0) ^ 2) *
            ‖(Uᴴ * B * U) i j - hermitianProcrustesL σ (Uᴴ * Y * V) i j‖ ^ 2 := by
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUAU : Uᴴ * hermitianPiDMD U V σ Y * U = hermitianProcrustesL σ (Uᴴ * Y * V) := by
    rw [hermitianPiDMD_def]
    calc
      Uᴴ * (U * hermitianProcrustesL σ (Uᴴ * Y * V) * Uᴴ) * U
        = (Uᴴ * U) * hermitianProcrustesL σ (Uᴴ * Y * V) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = hermitianProcrustesL σ (Uᴴ * Y * V) := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
  have hB' : (Uᴴ * B * U)ᴴ = (1 : 𝕜) • (Uᴴ * B * U) := by
    rw [one_smul]
    exact ((isHermitian_conj_unitary_iff hU B).mp hB).eq
  rw [frobenius_norm_sq_sub_mul_svd (Y := Y) hU hV hX B,
    frobenius_norm_sq_sub_mul_svd (Y := Y) hU hV hX (hermitianPiDMD U V σ Y), hUAU,
    hermitianProcrustesL_eq_signedProcrustes]
  exact frobenius_norm_sq_sub_mul_signedProcrustes (Or.inl rfl) σ (Uᴴ * Y * V) hB'

/-- Main Hermitian piDMD optimality theorem (`Eq:sym1`, `Eq:symL`): given an SVD
`X = U * rectDiagMatrix σ * Vᴴ` with unitary `U, V`, `hermitianPiDMD U V σ Y` is a
minimum-Frobenius-norm minimizer over Hermitian matrices `{A | A.IsHermitian}`. -/
theorem isMinNormPiDMDMin_hermitianPiDMD {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    {X Y : Matrix (Fin n) (Fin m) 𝕜}
    {U : Matrix (Fin n) (Fin n) 𝕜} {V : Matrix (Fin m) (Fin m) 𝕜}
    {σ : Fin (min n m) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) 𝕜) (hV : V ∈ Matrix.unitaryGroup (Fin m) 𝕜)
    (hX : X = U * Matrix.rectDiagMatrix (fun k ↦ (σ k : 𝕜)) * Vᴴ) :
    IsMinNormPiDMDMin {A : Matrix (Fin n) (Fin n) 𝕜 | A.IsHermitian} X Y
      (hermitianPiDMD U V σ Y) := by
  have hset : {A : Matrix (Fin n) (Fin n) 𝕜 | A.IsHermitian} =
      {A : Matrix (Fin n) (Fin n) 𝕜 | Aᴴ = (1 : 𝕜) • A} := by
    ext A; simp [Matrix.IsHermitian]
  rw [hset, hermitianPiDMD_def, hermitianProcrustesL_eq_signedProcrustes]
  exact (isMinNormPiDMDMin_signedPiDMD (Or.inl rfl) hU hV hX).1

/-- Uniqueness of the minimum-Frobenius-norm Hermitian piDMD solution. -/
theorem eq_hermitianPiDMD_of_isMinNormPiDMDMin {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    {X Y : Matrix (Fin n) (Fin m) 𝕜}
    {U : Matrix (Fin n) (Fin n) 𝕜} {V : Matrix (Fin m) (Fin m) 𝕜}
    {σ : Fin (min n m) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) 𝕜) (hV : V ∈ Matrix.unitaryGroup (Fin m) 𝕜)
    (hX : X = U * Matrix.rectDiagMatrix (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsMinNormPiDMDMin {B : Matrix (Fin n) (Fin n) 𝕜 | B.IsHermitian} X Y A) :
    A = hermitianPiDMD U V σ Y := by
  have hset : {B : Matrix (Fin n) (Fin n) 𝕜 | B.IsHermitian} =
      {B : Matrix (Fin n) (Fin n) 𝕜 | Bᴴ = (1 : 𝕜) • B} := by
    ext B; simp [Matrix.IsHermitian]
  rw [hset] at hA
  rw [hermitianPiDMD_def, hermitianProcrustesL_eq_signedProcrustes]
  exact (isMinNormPiDMDMin_signedPiDMD (Or.inl rfl) hU hV hX).2 A hA

/-- Unconditional existence and uniqueness of the minimum-norm Hermitian piDMD solution over any
`RCLike` field `𝕜` (`ℝ` or `ℂ`), constructed via `Matrix.exists_unitary_full_svd`. -/
theorem existsUnique_isMinNormPiDMDMin_isHermitian {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (X Y : Matrix (Fin n) (Fin m) 𝕜) :
    ∃! A : Matrix (Fin n) (Fin n) 𝕜,
      IsMinNormPiDMDMin {B : Matrix (Fin n) (Fin n) 𝕜 | B.IsHermitian} X Y A := by
  rcases Matrix.exists_unitary_full_svd X with ⟨U, V, σ, hSVD, _⟩
  have hX := (Matrix.isUnitaryFullSVD_iff.mp hSVD).2.2
  exact ⟨hermitianPiDMD U.1 V.1 σ Y, isMinNormPiDMDMin_hermitianPiDMD U.2 V.2 hX,
    fun A hA ↦ eq_hermitianPiDMD_of_isMinNormPiDMDMin U.2 V.2 hX hA⟩

/-- Explicit real symmetric piDMD solution via `Matrix.canonicalFullSVD`: with
`D := Matrix.canonicalFullSVD X`, `D.U * hermitianProcrustesL D.s (D.Uᵀ * Y * D.V) * D.Uᵀ`
is symmetric and is the unique minimum-norm symmetric piDMD minimizer (`Eq:sym1`, `Eq:symL`). -/
theorem isMinNormPiDMDMin_isSymm_canonicalFullSVD {n m : ℕ}
    (X Y : Matrix (Fin n) (Fin m) ℝ) :
    let D := Matrix.canonicalFullSVD X
    IsMinNormPiDMDMin {A : Matrix (Fin n) (Fin n) ℝ | A.IsSymm} X Y
      (D.U * hermitianProcrustesL D.s (D.Uᵀ * Y * D.V) * D.Uᵀ) := by
  intro D
  rcases (Matrix.FullSVD.isFullSVD_iff D X).mp (Matrix.isFullSVD_canonicalFullSVD X) with
    ⟨hU, hV, _, _, hX⟩
  have hsig : D.sigmaMatrix = Matrix.rectDiagMatrix (fun k ↦ (D.s k : ℝ)) := by
    ext i j; simp [Matrix.FullSVD.sigmaMatrix_apply, Matrix.rectDiagMatrix_apply]
  have hX' : X = D.U * Matrix.rectDiagMatrix (fun k ↦ (D.s k : ℝ)) * D.Vᴴ := by
    rw [hX, Matrix.FullSVD.eval_def, hsig, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hset : {A : Matrix (Fin n) (Fin n) ℝ | A.IsSymm} =
      {A : Matrix (Fin n) (Fin n) ℝ | A.IsHermitian} := by
    ext A; exact Matrix.isHermitian_iff_isSymm.symm
  rw [hset]
  simpa [hermitianPiDMD_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    isMinNormPiDMDMin_hermitianPiDMD hU hV hX'

/-- Existence of a real symmetric minimum-norm piDMD minimizer for arbitrary real data matrices
`X, Y : Matrix (Fin n) (Fin m) ℝ`. -/
theorem exists_isMinNormPiDMDMin_isSymm_real {n m : ℕ}
    (X Y : Matrix (Fin n) (Fin m) ℝ) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      IsMinNormPiDMDMin {B : Matrix (Fin n) (Fin n) ℝ | B.IsSymm} X Y A :=
  ⟨_, isMinNormPiDMDMin_isSymm_canonicalFullSVD X Y⟩

/-! ### Skew-Adjoint (Skew-Symmetric / Skew-Hermitian) piDMD (Appendix B.1, `Eq:symS`) -/

/-- Closed-form SVD-coordinate factor `S` for the skew-symmetric/skew-Hermitian Procrustes problem
(`Eq:symS`, Appendix B.1):
`S i j = (-σ_i * conj(C_{j,i}) + σ_j * C_{i,j}) / (σ_i^2 + σ_j^2)` when `σ_i^2 + σ_j^2 ≠ 0`
(and `0` otherwise). -/
def skewHermitianProcrustesS {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (σ : Fin (min n m) → ℝ) (C : Matrix (Fin n) (Fin m) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦
    let si : ℝ := if hi : i.1 < m then σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ else 0
    let sj : ℝ := if hj : j.1 < m then σ ⟨j.1, Nat.lt_min.2 ⟨j.2, hj⟩⟩ else 0
    let cij : 𝕜 := if hj : j.1 < m then C i ⟨j.1, hj⟩ else 0
    let cji : 𝕜 := if hi : i.1 < m then C j ⟨i.1, hi⟩ else 0
    (-((si : 𝕜) * star cji) + (sj : 𝕜) * cij) / ((si ^ 2 + sj ^ 2 : ℝ) : 𝕜)

/-- Definitional expansion of `skewHermitianProcrustesS`. -/
theorem skewHermitianProcrustesS_def {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (σ : Fin (min n m) → ℝ) (C : Matrix (Fin n) (Fin m) 𝕜) :
    skewHermitianProcrustesS σ C =
      Matrix.of fun i j ↦
        let si : ℝ := if hi : i.1 < m then σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ else 0
        let sj : ℝ := if hj : j.1 < m then σ ⟨j.1, Nat.lt_min.2 ⟨j.2, hj⟩⟩ else 0
        let cij : 𝕜 := if hj : j.1 < m then C i ⟨j.1, hj⟩ else 0
        let cji : 𝕜 := if hi : i.1 < m then C j ⟨i.1, hi⟩ else 0
        (-((si : 𝕜) * star cji) + (sj : 𝕜) * cij) / ((si ^ 2 + sj ^ 2 : ℝ) : 𝕜) := by
  rfl

/-- Entrywise evaluation of `skewHermitianProcrustesS`. -/
theorem skewHermitianProcrustesS_apply {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (σ : Fin (min n m) → ℝ) (C : Matrix (Fin n) (Fin m) 𝕜) (i j : Fin n) :
    skewHermitianProcrustesS σ C i j =
      (-((if hi : i.1 < m then σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ else 0 : ℝ) *
          star (if hi : i.1 < m then C j ⟨i.1, hi⟩ else 0)) +
        (if hj : j.1 < m then σ ⟨j.1, Nat.lt_min.2 ⟨j.2, hj⟩⟩ else 0 : ℝ) *
          (if hj : j.1 < m then C i ⟨j.1, hj⟩ else 0)) /
        (((if hi : i.1 < m then σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ else 0) ^ 2 +
          (if hj : j.1 < m then σ ⟨j.1, Nat.lt_min.2 ⟨j.2, hj⟩⟩ else 0) ^ 2 : ℝ) : 𝕜) := by
  rfl

private lemma skewHermitianProcrustesS_eq_signedProcrustes {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (σ : Fin (min n m) → ℝ) (C : Matrix (Fin n) (Fin m) 𝕜) :
    skewHermitianProcrustesS σ C = signedProcrustes (-1) σ C := by
  ext i j
  simp [skewHermitianProcrustesS_apply, signedProcrustes, padS, padC]

/-- The skew-Hermitian Procrustes factor `skewHermitianProcrustesS σ C` satisfies `Sᴴ = -S`. -/
theorem skewHermitianProcrustesS_skew {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (σ : Fin (min n m) → ℝ) (C : Matrix (Fin n) (Fin m) 𝕜) :
    (skewHermitianProcrustesS σ C)ᴴ = -skewHermitianProcrustesS σ C := by
  rw [skewHermitianProcrustesS_eq_signedProcrustes,
    signedProcrustes_conjTranspose (Or.inr rfl), neg_one_smul]

/-- Closed-form skew-symmetric/skew-Hermitian piDMD operator `A = U * S * Uᴴ` (`Eq:symS`). -/
def skewHermitianPiDMD {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (U : Matrix (Fin n) (Fin n) 𝕜) (V : Matrix (Fin m) (Fin m) 𝕜)
    (σ : Fin (min n m) → ℝ) (Y : Matrix (Fin n) (Fin m) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  U * skewHermitianProcrustesS σ (Uᴴ * Y * V) * Uᴴ

/-- Definitional expansion of `skewHermitianPiDMD`. -/
theorem skewHermitianPiDMD_def {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (U : Matrix (Fin n) (Fin n) 𝕜) (V : Matrix (Fin m) (Fin m) 𝕜)
    (σ : Fin (min n m) → ℝ) (Y : Matrix (Fin n) (Fin m) 𝕜) :
    skewHermitianPiDMD U V σ Y = U * skewHermitianProcrustesS σ (Uᴴ * Y * V) * Uᴴ := by
  rfl

/-- `skewHermitianPiDMD U V σ Y` is always skew-Hermitian (`Aᴴ = -A`). -/
theorem skewHermitianPiDMD_skew {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (U : Matrix (Fin n) (Fin n) 𝕜) (V : Matrix (Fin m) (Fin m) 𝕜)
    (σ : Fin (min n m) → ℝ) (Y : Matrix (Fin n) (Fin m) 𝕜) :
    (skewHermitianPiDMD U V σ Y)ᴴ = -skewHermitianPiDMD U V σ Y := by
  rw [skewHermitianPiDMD_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, skewHermitianProcrustesS_skew,
    Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]

/-- Main skew-Hermitian piDMD optimality theorem (Appendix B.1, `Eq:symS`): given an SVD
`X = U * rectDiagMatrix σ * Vᴴ` with unitary `U, V`, `skewHermitianPiDMD U V σ Y` is a
minimum-Frobenius-norm minimizer over skew-Hermitian matrices `{A | Aᴴ = -A}`. -/
theorem isMinNormPiDMDMin_skewHermitianPiDMD {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    {X Y : Matrix (Fin n) (Fin m) 𝕜}
    {U : Matrix (Fin n) (Fin n) 𝕜} {V : Matrix (Fin m) (Fin m) 𝕜}
    {σ : Fin (min n m) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) 𝕜) (hV : V ∈ Matrix.unitaryGroup (Fin m) 𝕜)
    (hX : X = U * Matrix.rectDiagMatrix (fun k ↦ (σ k : 𝕜)) * Vᴴ) :
    IsMinNormPiDMDMin {A : Matrix (Fin n) (Fin n) 𝕜 | Aᴴ = -A} X Y
      (skewHermitianPiDMD U V σ Y) := by
  have hset : {A : Matrix (Fin n) (Fin n) 𝕜 | Aᴴ = -A} =
      {A : Matrix (Fin n) (Fin n) 𝕜 | Aᴴ = (-1 : 𝕜) • A} := by
    ext A; simp
  rw [hset, skewHermitianPiDMD_def, skewHermitianProcrustesS_eq_signedProcrustes]
  exact (isMinNormPiDMDMin_signedPiDMD (Or.inr rfl) hU hV hX).1

/-- Uniqueness of the minimum-Frobenius-norm skew-Hermitian piDMD solution. -/
theorem eq_skewHermitianPiDMD_of_isMinNormPiDMDMin {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    {X Y : Matrix (Fin n) (Fin m) 𝕜}
    {U : Matrix (Fin n) (Fin n) 𝕜} {V : Matrix (Fin m) (Fin m) 𝕜}
    {σ : Fin (min n m) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) 𝕜) (hV : V ∈ Matrix.unitaryGroup (Fin m) 𝕜)
    (hX : X = U * Matrix.rectDiagMatrix (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsMinNormPiDMDMin {B : Matrix (Fin n) (Fin n) 𝕜 | Bᴴ = -B} X Y A) :
    A = skewHermitianPiDMD U V σ Y := by
  have hset : {B : Matrix (Fin n) (Fin n) 𝕜 | Bᴴ = -B} =
      {B : Matrix (Fin n) (Fin n) 𝕜 | Bᴴ = (-1 : 𝕜) • B} := by
    ext B; simp
  rw [hset] at hA
  rw [skewHermitianPiDMD_def, skewHermitianProcrustesS_eq_signedProcrustes]
  exact (isMinNormPiDMDMin_signedPiDMD (Or.inr rfl) hU hV hX).2 A hA

/-- Unconditional existence and uniqueness of the minimum-norm skew-Hermitian piDMD solution over
any `RCLike` field `𝕜` (`ℝ` or `ℂ`). -/
theorem existsUnique_isMinNormPiDMDMin_skewHermitian {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (X Y : Matrix (Fin n) (Fin m) 𝕜) :
    ∃! A : Matrix (Fin n) (Fin n) 𝕜,
      IsMinNormPiDMDMin {B : Matrix (Fin n) (Fin n) 𝕜 | Bᴴ = -B} X Y A := by
  rcases Matrix.exists_unitary_full_svd X with ⟨U, V, σ, hSVD, _⟩
  have hX := (Matrix.isUnitaryFullSVD_iff.mp hSVD).2.2
  exact ⟨skewHermitianPiDMD U.1 V.1 σ Y, isMinNormPiDMDMin_skewHermitianPiDMD U.2 V.2 hX,
    fun A hA ↦ eq_skewHermitianPiDMD_of_isMinNormPiDMDMin U.2 V.2 hX hA⟩

/-- Explicit real skew-symmetric piDMD solution via `Matrix.canonicalFullSVD`. -/
theorem isMinNormPiDMDMin_skewSymm_canonicalFullSVD {n m : ℕ}
    (X Y : Matrix (Fin n) (Fin m) ℝ) :
    let D := Matrix.canonicalFullSVD X
    IsMinNormPiDMDMin {A : Matrix (Fin n) (Fin n) ℝ | Aᵀ = -A} X Y
      (D.U * skewHermitianProcrustesS D.s (D.Uᵀ * Y * D.V) * D.Uᵀ) := by
  intro D
  rcases (Matrix.FullSVD.isFullSVD_iff D X).mp (Matrix.isFullSVD_canonicalFullSVD X) with
    ⟨hU, hV, _, _, hX⟩
  have hsig : D.sigmaMatrix = Matrix.rectDiagMatrix (fun k ↦ (D.s k : ℝ)) := by
    ext i j; simp [Matrix.FullSVD.sigmaMatrix_apply, Matrix.rectDiagMatrix_apply]
  have hX' : X = D.U * Matrix.rectDiagMatrix (fun k ↦ (D.s k : ℝ)) * D.Vᴴ := by
    rw [hX, Matrix.FullSVD.eval_def, hsig, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hset : {A : Matrix (Fin n) (Fin n) ℝ | Aᵀ = -A} =
      {A : Matrix (Fin n) (Fin n) ℝ | Aᴴ = -A} := by
    ext A; simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hset]
  simpa [skewHermitianPiDMD_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    isMinNormPiDMDMin_skewHermitianPiDMD hU hV hX'

/-! ### Low-Rank Truncated Self-Adjoint piDMD and Spectral Diagonalizability -/

/-- Rank-`r` truncated self-adjoint operator `A_r = U_r * L_r * U_rᴴ` (`selfadjoint.tex:37-40`). -/
def truncatedHermitianPiDMD {𝕜 : Type*} [RCLike 𝕜] {n r : ℕ}
    (U_r : Matrix (Fin n) (Fin r) 𝕜) (L_r : Matrix (Fin r) (Fin r) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  U_r * L_r * U_rᴴ

/-- Definitional expansion of `truncatedHermitianPiDMD`. -/
theorem truncatedHermitianPiDMD_def {𝕜 : Type*} [RCLike 𝕜] {n r : ℕ}
    (U_r : Matrix (Fin n) (Fin r) 𝕜) (L_r : Matrix (Fin r) (Fin r) 𝕜) :
    truncatedHermitianPiDMD U_r L_r = U_r * L_r * U_rᴴ := by
  rfl

/-- Truncating to a rank-`r` basis `U_r` with a Hermitian reduced factor `L_r` preserves
self-adjointness (`selfadjoint.tex:37-40`). -/
theorem truncatedHermitianPiDMD_isHermitian {𝕜 : Type*} [RCLike 𝕜] {n r : ℕ}
    (U_r : Matrix (Fin n) (Fin r) 𝕜) {L_r : Matrix (Fin r) (Fin r) 𝕜}
    (hL : L_r.IsHermitian) :
    (truncatedHermitianPiDMD U_r L_r).IsHermitian := by
  rw [truncatedHermitianPiDMD_def, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hL.eq, ← Matrix.mul_assoc]

/-- Spectral theorem for `truncatedHermitianPiDMD U_r L_r`: when `L_r` is Hermitian,
`A_r = U_r * L_r * U_rᴴ` is unitarily diagonalizable with real eigenvalues
(`selfadjoint.tex:10, 40`). -/
theorem spectral_theorem_truncatedHermitianPiDMD {𝕜 : Type*} [RCLike 𝕜] {n r : ℕ}
    (U_r : Matrix (Fin n) (Fin r) 𝕜) {L_r : Matrix (Fin r) (Fin r) 𝕜}
    (hL : L_r.IsHermitian) :
    truncatedHermitianPiDMD U_r L_r =
      Unitary.conjStarAlgAut 𝕜 _ (truncatedHermitianPiDMD_isHermitian U_r hL).eigenvectorUnitary
        (Matrix.diagonal
          (RCLike.ofReal ∘ (truncatedHermitianPiDMD_isHermitian U_r hL).eigenvalues)) :=
  (truncatedHermitianPiDMD_isHermitian U_r hL).spectral_theorem

/-- Spectral theorem for the full Hermitian piDMD operator `hermitianPiDMD U V σ Y`: it is
unitarily diagonalizable with real eigenvalues (`selfadjoint.tex:10`). -/
theorem spectral_theorem_hermitianPiDMD {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (U : Matrix (Fin n) (Fin n) 𝕜) (V : Matrix (Fin m) (Fin m) 𝕜)
    (σ : Fin (min n m) → ℝ) (Y : Matrix (Fin n) (Fin m) 𝕜) :
    hermitianPiDMD U V σ Y =
      Unitary.conjStarAlgAut 𝕜 _ (hermitianPiDMD_isHermitian U V σ Y).eigenvectorUnitary
        (Matrix.diagonal
          (RCLike.ofReal ∘ (hermitianPiDMD_isHermitian U V σ Y).eigenvalues)) :=
  (hermitianPiDMD_isHermitian U V σ Y).spectral_theorem

/-- When `U_r` has orthonormal columns (`U_rᴴ * U_r = 1`), the Frobenius norm of the rank-`r`
truncated operator `U_r * L_r * U_rᴴ` equals `‖L_r‖`. -/
theorem frobenius_norm_truncatedHermitianPiDMD {𝕜 : Type*} [RCLike 𝕜] {n r : ℕ}
    {U_r : Matrix (Fin n) (Fin r) 𝕜} (hUr : U_rᴴ * U_r = 1)
    (L_r : Matrix (Fin r) (Fin r) 𝕜) :
    ‖truncatedHermitianPiDMD U_r L_r‖ = ‖L_r‖ := by
  have hsq : ‖truncatedHermitianPiDMD U_r L_r‖ ^ 2 = ‖L_r‖ ^ 2 := by
    rw [truncatedHermitianPiDMD_def, frobenius_norm_sq_eq_re_trace, frobenius_norm_sq_eq_re_trace]
    have htr : ((U_r * L_r * U_rᴴ)ᴴ * (U_r * L_r * U_rᴴ)).trace = (L_rᴴ * L_r).trace := by
      calc
        ((U_r * L_r * U_rᴴ)ᴴ * (U_r * L_r * U_rᴴ)).trace
          = (U_r * (L_rᴴ * (U_rᴴ * U_r) * L_r * U_rᴴ)).trace := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
        _ = (U_r * (L_rᴴ * L_r * U_rᴴ)).trace := by
            rw [hUr, Matrix.mul_one]
        _ = (L_rᴴ * L_r * (U_rᴴ * U_r)).trace := by
            rw [Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
        _ = (L_rᴴ * L_r).trace := by rw [hUr, Matrix.mul_one]
    rw [htr]
  nlinarith [norm_nonneg (truncatedHermitianPiDMD U_r L_r), norm_nonneg L_r]

/-- Projected rank-`r` Hermitian piDMD (`selfadjoint.tex:37-40`): given a full SVD
`X = U * rectDiagMatrix σ * Vᴴ` and `r ≤ min n m`, let `U_r` consist of the leading `r` columns of
`U` and `σ_r` the leading `r` singular values. Then `U_r` has orthonormal columns
(`U_rᴴ * U_r = 1`), the reduced `r × r` Procrustes factor
`L_r := hermitianProcrustesL σ_r (U_rᴴ * Y * V)` equals the leading `r × r` principal submatrix of
`hermitianProcrustesL σ (Uᴴ * Y * V)`, and `L_r` is the unique minimum-norm Hermitian piDMD
minimizer for the projected data `(U_rᴴ * X, U_rᴴ * Y)`. -/
theorem truncatedHermitianProcrustesL_isMinNormPiDMDMin {𝕜 : Type*} [RCLike 𝕜] {n m r : ℕ}
    (hr : r ≤ min n m)
    {X Y : Matrix (Fin n) (Fin m) 𝕜}
    {U : Matrix (Fin n) (Fin n) 𝕜} {V : Matrix (Fin m) (Fin m) 𝕜}
    {σ : Fin (min n m) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) 𝕜) (hV : V ∈ Matrix.unitaryGroup (Fin m) 𝕜)
    (hX : X = U * Matrix.rectDiagMatrix (fun k ↦ (σ k : 𝕜)) * Vᴴ) :
    let incl : Fin r → Fin n := Fin.castLE (hr.trans (min_le_left n m))
    let U_r : Matrix (Fin n) (Fin r) 𝕜 := U.submatrix id incl
    let σ_r : Fin (min r m) → ℝ :=
      fun k ↦ σ ⟨k.1, lt_of_lt_of_le (lt_of_lt_of_le k.2 (min_le_left r m)) hr⟩
    let L_r : Matrix (Fin r) (Fin r) 𝕜 := hermitianProcrustesL σ_r (U_rᴴ * Y * V)
    U_rᴴ * U_r = 1 ∧
      L_r = (hermitianProcrustesL σ (Uᴴ * Y * V)).submatrix incl incl ∧
      IsMinNormPiDMDMin {B : Matrix (Fin r) (Fin r) 𝕜 | B.IsHermitian}
        (U_rᴴ * X) (U_rᴴ * Y) L_r := by
  intro incl U_r σ_r L_r
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUr_orth : U_rᴴ * U_r = 1 := by
    ext i j
    have hmul : (U_rᴴ * U_r) i j = (Uᴴ * U) (incl i) (incl j) := by
      simp [U_r, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    rw [hmul, hUU', Matrix.one_apply, Matrix.one_apply]
    have hiff : incl i = incl j ↔ i = j :=
      ⟨fun h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h), fun h ↦ by rw [h]⟩
    simp [hiff]
  have hUr_U : U_rᴴ * U = Matrix.of fun (i : Fin r) (j : Fin n) ↦ if incl i = j then 1 else 0 := by
    ext i j
    have hmul : (U_rᴴ * U) i j = (Uᴴ * U) (incl i) j := by
      simp [U_r, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    rw [hmul, hUU', Matrix.one_apply, Matrix.of_apply]
  have hXr_svd :
      U_rᴴ * X = (1 : Matrix (Fin r) (Fin r) 𝕜) *
        Matrix.rectDiagMatrix (fun k ↦ (σ_r k : 𝕜)) * Vᴴ := by
    rw [hX, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUr_U]
    congr 1
    ext i j
    rw [Matrix.mul_apply, Matrix.rectDiagMatrix_apply, Finset.sum_eq_single (incl i)]
    · simp only [Matrix.of_apply, ↓reduceIte, one_mul, Matrix.rectDiagMatrix_apply]
      by_cases h1 : (i : ℕ) = (j : ℕ) <;> simp [incl, σ_r, h1]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hCsub : ∀ (i : Fin r) (j : Fin m), (U_rᴴ * Y * V) i j = (Uᴴ * Y * V) (incl i) j := by
    intro i j
    simp [U_r, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  have hLsub : L_r = (hermitianProcrustesL σ (Uᴴ * Y * V)).submatrix incl incl := by
    ext i j
    have hi : i.1 < m := lt_of_lt_of_le i.2 (hr.trans (min_le_right n m))
    have hj : j.1 < m := lt_of_lt_of_le j.2 (hr.trans (min_le_right n m))
    dsimp only [L_r]
    rw [Matrix.submatrix_apply, hermitianProcrustesL_apply_of_lt σ_r _ hi hj,
      hermitianProcrustesL_apply_of_lt σ _ (by exact hi) (by exact hj)]
    simp only [hCsub, σ_r, incl, Fin.val_castLE]
  have hopt := isMinNormPiDMDMin_hermitianPiDMD (Y := U_rᴴ * Y) (one_mem _) hV hXr_svd
  simp only [hermitianPiDMD_def, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hopt
  exact ⟨hUr_orth, hLsub, hopt⟩

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness for real symmetric piDMD: on `2 × 2` real matrices with
`X = diagonal ![1, 2]` and non-symmetric `Y = !![2, 1; 3, 8]`, the unique minimum-norm symmetric
piDMD minimizer is the non-diagonal symmetric matrix `A = !![2, 1; 1, 4]`. -/
theorem exists_isMinNormPiDMDMin_isSymm_witness :
    ∃ (X Y A : Matrix (Fin 2) (Fin 2) ℝ),
      X ≠ 0 ∧ Y ≠ 0 ∧ A ≠ 0 ∧ A 0 1 ≠ 0 ∧
        IsMinNormPiDMDMin {B : Matrix (Fin 2) (Fin 2) ℝ | B.IsSymm} X Y A := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let Y : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 3, 8]
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 4]
  let σ : Fin (min 2 2) → ℝ := ![1, 2]
  refine ⟨X, Y, A, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; norm_num [X] at h00
  · intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; norm_num [Y] at h00
  · intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; norm_num [A] at h00
  · norm_num [A]
  · have hX : X = (1 : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.rectDiagMatrix (fun k ↦ (σ k : ℝ)) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X, σ, Matrix.rectDiagMatrix_apply]
    have hA : hermitianPiDMD (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) σ Y =
        A := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hermitianPiDMD_def, hermitianProcrustesL_apply, σ, Y, A] <;> norm_num
    have hset : {B : Matrix (Fin 2) (Fin 2) ℝ | B.IsSymm} =
        {B : Matrix (Fin 2) (Fin 2) ℝ | B.IsHermitian} := by
      ext B; exact Matrix.isHermitian_iff_isSymm.symm
    rw [hset, ← hA]
    exact isMinNormPiDMDMin_hermitianPiDMD (one_mem _) (one_mem _) hX

/-- Non-vacuity witness for real skew-symmetric piDMD: on `2 × 2` real matrices with
`X = diagonal ![1, 2]` and `Y = !![2, 3; 1, 8]`, the unique minimum-norm skew-symmetric piDMD
minimizer is `A = !![0, 1; -1, 0]`. -/
theorem exists_isMinNormPiDMDMin_skewSymm_witness :
    ∃ (X Y A : Matrix (Fin 2) (Fin 2) ℝ),
      X ≠ 0 ∧ Y ≠ 0 ∧ A ≠ 0 ∧
        IsMinNormPiDMDMin {B : Matrix (Fin 2) (Fin 2) ℝ | Bᵀ = -B} X Y A := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let Y : Matrix (Fin 2) (Fin 2) ℝ := !![2, 3; 1, 8]
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  let σ : Fin (min 2 2) → ℝ := ![1, 2]
  refine ⟨X, Y, A, ?_, ?_, ?_, ?_⟩
  · intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; norm_num [X] at h00
  · intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; norm_num [Y] at h00
  · intro h; have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h; norm_num [A] at h01
  · have hX : X = (1 : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.rectDiagMatrix (fun k ↦ (σ k : ℝ)) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X, σ, Matrix.rectDiagMatrix_apply]
    have hA : skewHermitianPiDMD (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) σ Y = A := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [skewHermitianPiDMD_def, skewHermitianProcrustesS_apply, σ, Y, A] <;> norm_num
    have hset : {B : Matrix (Fin 2) (Fin 2) ℝ | Bᵀ = -B} =
        {B : Matrix (Fin 2) (Fin 2) ℝ | Bᴴ = -B} := by
      ext B; simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hset, ← hA]
    exact isMinNormPiDMDMin_skewHermitianPiDMD (one_mem _) (one_mem _) hX

end

end Papers.arxiv_2112_04307
