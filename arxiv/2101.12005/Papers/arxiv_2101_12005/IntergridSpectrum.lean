module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adem Kaya, "Multigrid as an exact solver",
   arXiv:2101.12005 (v1), https://arxiv.org/abs/2101.12005. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import «Papers».arxiv_2101_12005.Defs

/-!
# Spectra of the Fine Stiffness, Weighted-Jacobi Smoother, and Galerkin Coarse Operator

Derives the spectral properties of the 1D Dirichlet stiffness matrix `A^h`, the diagonal splitting
`A^h = D + K` and weighted-Jacobi smoother `S_J(ω₁, …, ω_m)`, the intergrid mode identities for
prolongation `I_{2h}^h` and restriction `I_h^{2h}`, and the exact spectrum and rediscretization
identity for the Galerkin coarse-grid matrix `A^{2h} = I_h^{2h} A^h I_{2h}^h`.

## Main declarations

- `Papers.arxiv_2101_12005.gridSpacing_pos`, `Papers.arxiv_2101_12005.gridSpacing_ne_zero`,
  `Papers.arxiv_2101_12005.isSymm_fineStiffness`,
  `Papers.arxiv_2101_12005.posDef_fineStiffness`,
  `Papers.arxiv_2101_12005.fineEig_eq_four_div_sq_mul_sin_sq`,
  `Papers.arxiv_2101_12005.fineEig_pos`,
  `Papers.arxiv_2101_12005.mulVec_fineStiffness_fineSineMode`,
  `Papers.arxiv_2101_12005.fineEig_compMode`: spectral properties of `A^h` and complementary
  mode `n - 1 - k`.
- `Papers.arxiv_2101_12005.fineStiffness_eq_diag_add_offDiag`,
  `Papers.arxiv_2101_12005.stiffnessDiag_eq_smul_one`,
  `Papers.arxiv_2101_12005.mulVec_weightedJacobiStep_fineSineMode`,
  `Papers.arxiv_2101_12005.mulVec_weightedJacobiSmoother_fineSineMode`,
  `Papers.arxiv_2101_12005.weightedJacobiStepEig_compMode`: diagonal splitting `A = D + K` and
  Fourier eigenvalues of `R_J^ω` and `S_J(ω₁, …, ω_m)`.
- `Papers.arxiv_2101_12005.mulVec_prolongation1D_coarseSineMode`,
  `Papers.arxiv_2101_12005.mulVec_restriction1D_fineSineMode_low`,
  `Papers.arxiv_2101_12005.mulVec_restriction1D_fineSineMode_high`,
  `Papers.arxiv_2101_12005.mulVec_restriction1D_fineSineMode_mid`: intergrid action on coarse
  and fine sine modes.
- `Papers.arxiv_2101_12005.prolongation1D_mulVec_injective`,
  `Papers.arxiv_2101_12005.isSymm_coarseStiffness`,
  `Papers.arxiv_2101_12005.posDef_coarseStiffness`,
  `Papers.arxiv_2101_12005.mulVec_coarseStiffness_coarseSineMode`,
  `Papers.arxiv_2101_12005.coarseEig_eq`,
  `Papers.arxiv_2101_12005.coarseStiffness_eq_two_smul_dirichletLaplacian1D`: Galerkin coarse-grid
  positive definiteness, exact spectrum, and rediscretization proportionality
  `A^{2h} = 2 A_{\mathrm{coarse}}`.

## Source correspondence

- `manuscript.tex` (`arXiv:2101.12005v1`):
  - Section 1 (``): `fineEig_eq_four_div_sq_mul_sin_sq`,
    `mulVec_fineStiffness_fineSineMode`, `fineEig_compMode`.
  - Section 2 (``): `fineStiffness_eq_diag_add_offDiag`,
    `mulVec_weightedJacobiStep_fineSineMode`, `mulVec_weightedJacobiSmoother_fineSineMode`.
  - Section 3 (``, ``, ``,
    ``, ``):
    `mulVec_prolongation1D_coarseSineMode`, `mulVec_restriction1D_fineSineMode_low`,
    `mulVec_restriction1D_fineSineMode_high`, `mulVec_restriction1D_fineSineMode_mid`,
    `mulVec_coarseStiffness_coarseSineMode`, `coarseEig_eq`,
    `coarseStiffness_eq_two_smul_dirichletLaplacian1D`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2101_12005

/-! ### 1. Fine Stiffness Spectrum and Complementary Modes -/

/-- The fine grid spacing `h = 1 / (2p + 2)` is strictly positive. -/
theorem gridSpacing_pos (p : ℕ) : 0 < gridSpacing p := by
  rw [gridSpacing_def]
  positivity

/-- The fine grid spacing `h = 1 / (2p + 2)` is nonzero. -/
theorem gridSpacing_ne_zero (p : ℕ) : gridSpacing p ≠ 0 :=
  ne_of_gt (gridSpacing_pos p)

/-- The fine stiffness matrix `A^h` is symmetric. -/
theorem isSymm_fineStiffness (p : ℕ) : (fineStiffness p).IsSymm := by
  rw [fineStiffness_def]
  exact Matrix.isSymm_dirichletLaplacian1D (2 * p + 1) (gridSpacing p)

/-- The fine stiffness matrix `A^h` is symmetric positive definite. -/
theorem posDef_fineStiffness (p : ℕ) : (fineStiffness p).PosDef := by
  rw [fineStiffness_def]
  exact Matrix.posDef_dirichletLaplacian1D (2 * p + 1) (gridSpacing_ne_zero p)

/-- Explicit sine-squared formula `λ_k(A^h) = (4 / h²) sin²(k π / (2(n - 1)))`. -/
theorem fineEig_eq_four_div_sq_mul_sin_sq (p : ℕ) (k : Fin (2 * p + 1)) :
    fineEig p k = (4 / gridSpacing p ^ 2) * Real.sin (modeAngle p k) ^ 2 := by
  rw [fineEig_def, Matrix.poissonTridiagEig_def, modeAngle_def]
  ring

/-- Every eigenvalue `λ_k(A^h)` is strictly positive. -/
theorem fineEig_pos (p : ℕ) (k : Fin (2 * p + 1)) : 0 < fineEig p k := by
  rw [fineEig_def]
  exact mul_pos (div_pos one_pos (sq_pos_of_ne_zero (gridSpacing_ne_zero p)))
    (Matrix.poissonTridiagEig_pos (2 * p + 1) k)

/-- `v_k^h` is an eigenvector of `A^h` with eigenvalue `λ_k(A^h)`. -/
theorem mulVec_fineStiffness_fineSineMode (p : ℕ) (k : Fin (2 * p + 1)) :
    fineStiffness p *ᵥ fineSineMode p k = fineEig p k • fineSineMode p k := by
  rw [fineStiffness_def, fineSineMode_def, fineEig_def, Matrix.dirichletLaplacian1D_def,
    Matrix.smul_mulVec, Matrix.mulVec_poissonTridiag_discreteSineMode,
    Matrix.poissonTridiagEig_def, smul_smul]

/-- Half-angle identity for the complementary mode `n - 1 - k`:
`θ_{n-1-k} = π / 2 - θ_k`. -/
theorem modeAngle_compMode (p : ℕ) (k : Fin (2 * p + 1)) :
    modeAngle p (compMode p k) = Real.pi / 2 - modeAngle p k := by
  rw [modeAngle_def, modeAngle_def, val_compMode]
  have hk : k.1 ≤ 2 * p := Nat.lt_succ_iff.mp k.isLt
  have hcast : ((2 * p - k.1 : ℕ) : ℝ) = 2 * (p : ℝ) - (k.1 : ℝ) := by
    rw [Nat.cast_sub hk]
    push_cast
    ring
  rw [hcast]
  have hden : (2 : ℝ) * ((2 * p + 1 : ℕ) + 1) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

/-- `sin(θ_{n-1-k}) = cos(θ_k)`. -/
@[simp, grind =]
theorem sin_modeAngle_compMode (p : ℕ) (k : Fin (2 * p + 1)) :
    Real.sin (modeAngle p (compMode p k)) = Real.cos (modeAngle p k) := by
  rw [modeAngle_compMode, Real.sin_pi_div_two_sub]

/-- `cos(θ_{n-1-k}) = sin(θ_k)`. -/
@[simp, grind =]
theorem cos_modeAngle_compMode (p : ℕ) (k : Fin (2 * p + 1)) :
    Real.cos (modeAngle p (compMode p k)) = Real.sin (modeAngle p k) := by
  rw [modeAngle_compMode, Real.cos_pi_div_two_sub]

/-- Complementary eigenvalue formula `λ_{n-1-k}(A^h) = (4 / h²) cos²(k π h / 2)`. -/
theorem fineEig_compMode (p : ℕ) (k : Fin (2 * p + 1)) :
    fineEig p (compMode p k) = (4 / gridSpacing p ^ 2) * Real.cos (modeAngle p k) ^ 2 := by
  rw [fineEig_eq_four_div_sq_mul_sin_sq, sin_modeAngle_compMode]

/-! ### 2. Diagonal Splitting and Weighted-Jacobi Smoother Eigenvalues -/

/-- Diagonal splitting `A^h = D + K`. -/
theorem fineStiffness_eq_diag_add_offDiag (p : ℕ) :
    fineStiffness p = stiffnessDiag p + stiffnessOffDiag p := by
  rw [stiffnessOffDiag_def, add_sub_cancel]

/-- The diagonal part `D` of `A^h` equals `(2 / h²) • I`. -/
theorem stiffnessDiag_eq_smul_one (p : ℕ) :
    stiffnessDiag p =
      (2 / gridSpacing p ^ 2) • (1 : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ) := by
  ext i j
  rw [stiffnessDiag_def, Matrix.diagPart_def]
  by_cases hij : i = j
  · subst hij
    simp
    ring
  · simp [hij]

/-- Normalized stiffness matrix `D⁻¹ A^h = (1 / 2) • T_{2p+1}`. -/
theorem stiffnessDiag_inv_mul_fineStiffness (p : ℕ) :
    (stiffnessDiag p)⁻¹ * fineStiffness p = (1 / 2 : ℝ) • Matrix.poissonTridiag (2 * p + 1) := by
  have hc_ne : (2 / gridSpacing p ^ 2 : ℝ) ≠ 0 :=
    div_ne_zero two_ne_zero (pow_ne_zero 2 (gridSpacing_ne_zero p))
  have hinv : (stiffnessDiag p)⁻¹ =
      (gridSpacing p ^ 2 / 2) • (1 : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ) := by
    rw [stiffnessDiag_eq_smul_one]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    have h1 : (2 / gridSpacing p ^ 2) * (gridSpacing p ^ 2 / 2) = 1 := by
      field_simp [gridSpacing_ne_zero p]
    rw [h1, one_smul]
  rw [hinv, fineStiffness_def, Matrix.dirichletLaplacian1D_def, Matrix.smul_mul, Matrix.one_mul,
    smul_smul]
  have h2 : (gridSpacing p ^ 2 / 2) * (1 / gridSpacing p ^ 2) = 1 / 2 := by
    field_simp [gridSpacing_ne_zero p]
  rw [h2]

/-- Single-step weighted-Jacobi `R_J^ω` acts on `v_k^h` with eigenvalue
`1 - 2 ω sin²(k π h / 2)`. -/
theorem mulVec_weightedJacobiStep_fineSineMode (p : ℕ) (ω : ℝ) (k : Fin (2 * p + 1)) :
    weightedJacobiStep p ω *ᵥ fineSineMode p k =
      weightedJacobiStepEig p ω k • fineSineMode p k := by
  rw [weightedJacobiStep_def, stiffnessDiag_inv_mul_fineStiffness, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, fineSineMode_def,
    Matrix.mulVec_poissonTridiag_discreteSineMode, smul_smul, smul_smul]
  conv_lhs =>
    arg 1
    rw [← one_smul ℝ (Matrix.discreteSineMode (2 * p + 1) k)]
  rw [← sub_smul, weightedJacobiStepEig_def, modeAngle_def]
  congr 1
  ring

/-- Multi-step weighted-Jacobi smoother `S_J(ω₁, …, ω_m)` acts on `v_k^h` with eigenvalue
`∏_{r=1}^m (1 - 2 ω_r sin²(k π h / 2))`. -/
theorem mulVec_weightedJacobiSmoother_fineSineMode (p : ℕ) (ωs : List ℝ) (k : Fin (2 * p + 1)) :
    weightedJacobiSmoother p ωs *ᵥ fineSineMode p k =
      weightedJacobiSmootherEig p ωs k • fineSineMode p k := by
  induction ωs with
  | nil => simp
  | cons ω ωs ih =>
    rw [weightedJacobiSmoother_cons, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      mulVec_weightedJacobiStep_fineSineMode, smul_smul,
      mul_comm (weightedJacobiSmootherEig p ωs k), weightedJacobiSmootherEig_cons]

/-- Complementary smoother eigenvalue `λ_{n-1-k}(R_J^ω) = 1 - 2 ω cos²(k π h / 2)`. -/
theorem weightedJacobiStepEig_compMode (p : ℕ) (ω : ℝ) (k : Fin (2 * p + 1)) :
    weightedJacobiStepEig p ω (compMode p k) = 1 - 2 * ω * Real.cos (modeAngle p k) ^ 2 := by
  rw [weightedJacobiStepEig_def, sin_modeAngle_compMode]

/-! ### 3. Intergrid Mode Identities for Prolongation and Restriction -/

private lemma prolongation1D_mulVec_odd (p : ℕ) (u : Fin p → ℝ) (m : ℕ) (hm : m < p) :
    (prolongation1D p *ᵥ u) ⟨2 * m + 1, by omega⟩ = u ⟨m, hm⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have hsingle : ∀ j : Fin p,
      prolongation1D p ⟨2 * m + 1, by omega⟩ j * u j =
        if j = ⟨m, hm⟩ then u ⟨m, hm⟩ else 0 := fun j ↦ by
    rw [prolongation1D_apply]
    by_cases hjm : j = ⟨m, hm⟩
    · subst hjm
      have h1 : ¬ (2 * m + 1 = 2 * m ∨ 2 * m + 1 = 2 * m + 2) := by omega
      simp only [h1, ↓reduceIte, one_mul]
    · have hval : j.1 ≠ m := fun h ↦ hjm (Fin.ext h)
      have h1 : ¬ (2 * m + 1 = 2 * j.1 ∨ 2 * m + 1 = 2 * j.1 + 2) := by omega
      have h2 : ¬ (2 * m + 1 = 2 * j.1 + 1) := by omega
      simp only [h1, h2, hjm, ↓reduceIte, zero_mul]
  simp_rw [hsingle]
  simp

private lemma prolongation1D_mulVec_even (p : ℕ) (u : Fin p → ℝ) (m : ℕ) (hm : m ≤ p) :
    (prolongation1D p *ᵥ u) ⟨2 * m, by omega⟩ =
      (if hlo : 0 < m then (1 / 2 : ℝ) * u ⟨m - 1, by omega⟩ else 0) +
        (if hhi : m < p then (1 / 2 : ℝ) * u ⟨m, hhi⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∀ j : Fin p,
      prolongation1D p ⟨2 * m, by omega⟩ j * u j =
        (if j.1 + 1 = m then (1 / 2 : ℝ) * u j else 0) +
          (if j.1 = m then (1 / 2 : ℝ) * u j else 0) := fun j ↦ by
    rw [prolongation1D_apply]
    by_cases h1 : j.1 + 1 = m
    · have h2 : j.1 ≠ m := by omega
      have hcond : 2 * m = 2 * j.1 + 2 := by omega
      simp only [hcond, or_true, h1, h2, ↓reduceIte, add_zero]
    · by_cases h2 : j.1 = m
      · have hcond : 2 * m = 2 * j.1 := by omega
        have hm1 : m + 1 ≠ m := by omega
        simp only [hcond, true_or, h2, hm1, ↓reduceIte, zero_add]
      · have hcond1 : ¬ (2 * m = 2 * j.1 ∨ 2 * m = 2 * j.1 + 2) := by omega
        have hcond2 : ¬ (2 * m = 2 * j.1 + 1) := by omega
        simp only [hcond1, hcond2, h1, h2, ↓reduceIte, zero_mul, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · split_ifs with hlo
    · have heq : ∀ j : Fin p,
          (if j.1 + 1 = m then (1 / 2 : ℝ) * u j else 0) =
            if j = ⟨m - 1, by omega⟩ then (1 / 2 : ℝ) * u ⟨m - 1, by omega⟩ else 0 := fun j ↦ by
        by_cases hj : j = ⟨m - 1, by omega⟩
        · subst hj
          have hv : (⟨m - 1, by omega⟩ : Fin p).1 + 1 = m := by dsimp only; omega
          simp only [hv, ↓reduceIte]
        · have hv : j.1 + 1 ≠ m := fun h ↦ hj (Fin.ext (by dsimp only; omega))
          simp only [hv, hj, ↓reduceIte]
      simp_rw [heq]
      simp
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hv : j.1 + 1 ≠ m := by omega
      simp only [hv, ↓reduceIte]
  · split_ifs with hhi
    · have heq : ∀ j : Fin p,
          (if j.1 = m then (1 / 2 : ℝ) * u j else 0) =
            if j = ⟨m, hhi⟩ then (1 / 2 : ℝ) * u ⟨m, hhi⟩ else 0 := fun j ↦ by
        by_cases hj : j = ⟨m, hhi⟩
        · subst hj
          simp only [↓reduceIte]
        · have hv : j.1 ≠ m := fun h ↦ hj (Fin.ext h)
          simp only [hv, hj, ↓reduceIte]
      simp_rw [heq]
      simp
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hv : j.1 ≠ m := by omega
      simp only [hv, ↓reduceIte]

/-- **Prolongation action on coarse sine modes**:
`I_{2h}^h v_k^{2h} = cos²(k π / (2(n - 1))) v_k^h - sin²(k π / (2(n - 1))) v_{n-1-k}^h`
for every `1 ≤ k ≤ (n - 3) / 2` (`k : Fin p`). -/
theorem mulVec_prolongation1D_coarseSineMode (p : ℕ) (k : Fin p) :
    let kf : Fin (2 * p + 1) := ⟨k.1, by omega⟩
    prolongation1D p *ᵥ coarseSineMode p k =
      Real.cos (modeAngle p kf) ^ 2 • fineSineMode p kf -
        Real.sin (modeAngle p kf) ^ 2 • fineSineMode p (compMode p kf) := by
  intro kf
  let θ : ℝ := modeAngle p kf
  have hp_ne : (p : ℝ) + 1 ≠ 0 := by positivity
  have hden : ((2 * p + 1 : ℕ) : ℝ) + 1 = 2 * ((p : ℝ) + 1) := by
    push_cast
    ring
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rcases Nat.even_or_odd i.1 with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmp : m ≤ p := by omega
    have hi_eq : i = ⟨2 * m, by omega⟩ := Fin.ext (show i.1 = 2 * m by omega)
    rw [hi_eq, prolongation1D_mulVec_even p _ m hmp]
    have hlo_term :
        (if hlo : 0 < m then (1 / 2 : ℝ) * coarseSineMode p k ⟨m - 1, by omega⟩ else 0) =
        (1 / 2 : ℝ) * Real.sin ((2 * (m : ℝ)) * (2 * θ)) := by
      split_ifs with hlo
      · rw [coarseSineMode_apply]
        congr 2
        have hcast : (((⟨m - 1, by omega⟩ : Fin p).1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
          dsimp only
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (Nat.succ_le_of_lt hlo), Nat.cast_one]
          ring
        dsimp [θ, kf]
        rw [Nat.cast_mul, hcast, modeAngle_def, hden]
        push_cast
        field_simp
      · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hlo
        subst hm0
        simp
    have hhi_term : (if hhi : m < p then (1 / 2 : ℝ) * coarseSineMode p k ⟨m, hhi⟩ else 0) =
        (1 / 2 : ℝ) * Real.sin ((2 * (m : ℝ) + 2) * (2 * θ)) := by
      split_ifs with hhi
      · rw [coarseSineMode_apply]
        congr 2
        dsimp [θ, kf]
        rw [modeAngle_def, hden]
        push_cast
        field_simp
      · have hmp_eq : m = p := Nat.le_antisymm hmp (Nat.not_lt.mp hhi)
        subst m
        have harg : (2 * (p : ℝ) + 2) * (2 * θ) = ((k.1 + 1 : ℕ) : ℝ) * Real.pi := by
          dsimp [θ, kf]
          rw [modeAngle_def, hden]
          push_cast
          field_simp
        rw [harg, Real.sin_nat_mul_pi, mul_zero]
    rw [hlo_term, hhi_term]
    have harg_fine :
        (((((⟨2 * m, by omega⟩ : Fin (2 * p + 1)).1 + 1) * (kf.1 + 1) : ℕ) : ℝ) * Real.pi /
          ((2 * p + 1 : ℕ) + 1)) = (2 * (m : ℝ) + 1) * (2 * θ) := by
      dsimp [θ, kf]
      rw [modeAngle_def, hden]
      push_cast
      field_simp
    have harg_comp :
        (((((⟨2 * m, by omega⟩ : Fin (2 * p + 1)).1 + 1) * ((compMode p kf).1 + 1) : ℕ) : ℝ) *
          Real.pi / ((2 * p + 1 : ℕ) + 1)) =
          ((2 * m + 1 : ℕ) : ℝ) * Real.pi - (2 * (m : ℝ) + 1) * (2 * θ) := by
      rw [val_compMode]
      have hsub : ((2 * p - kf.1 : ℕ) : ℝ) = 2 * (p : ℝ) - (kf.1 : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      dsimp [θ, kf]
      rw [modeAngle_def, hden]
      push_cast
      rw [hsub]
      field_simp
      ring
    have hfine_val : fineSineMode p kf ⟨2 * m, by omega⟩ =
        Real.sin ((2 * (m : ℝ) + 1) * (2 * θ)) := by
      rw [fineSineMode_apply, harg_fine]
    have hcomp_val : fineSineMode p (compMode p kf) ⟨2 * m, by omega⟩ =
        Real.sin ((2 * (m : ℝ) + 1) * (2 * θ)) := by
      rw [fineSineMode_apply, harg_comp, Real.sin_nat_mul_pi_sub]
      have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
      rw [hpow]
      ring
    rw [hfine_val, hcomp_val]
    have hsum_sin : Real.sin ((2 * (m : ℝ)) * (2 * θ)) + Real.sin ((2 * (m : ℝ) + 2) * (2 * θ)) =
        2 * Real.sin ((2 * (m : ℝ) + 1) * (2 * θ)) * Real.cos (2 * θ) := by
      have ha : (2 * (m : ℝ)) * (2 * θ) = (2 * (m : ℝ) + 1) * (2 * θ) - 2 * θ := by ring
      have hb : (2 * (m : ℝ) + 2) * (2 * θ) = (2 * (m : ℝ) + 1) * (2 * θ) + 2 * θ := by ring
      rw [ha, hb, Real.sin_sub, Real.sin_add]
      ring
    have hcos_2θ : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul, Real.cos_sq']
      ring
    calc (1 / 2 : ℝ) * Real.sin ((2 * (m : ℝ)) * (2 * θ)) +
            (1 / 2 : ℝ) * Real.sin ((2 * (m : ℝ) + 2) * (2 * θ))
        = (1 / 2 : ℝ) * (Real.sin ((2 * (m : ℝ)) * (2 * θ)) +
            Real.sin ((2 * (m : ℝ) + 2) * (2 * θ))) := by ring
      _ = Real.cos (2 * θ) * Real.sin ((2 * (m : ℝ) + 1) * (2 * θ)) := by
            rw [hsum_sin]; ring
      _ = Real.cos θ ^ 2 * Real.sin ((2 * (m : ℝ) + 1) * (2 * θ)) -
            Real.sin θ ^ 2 * Real.sin ((2 * (m : ℝ) + 1) * (2 * θ)) := by
            rw [hcos_2θ]; ring
  · have hmp : m < p := by omega
    have hi_eq : i = ⟨2 * m + 1, by omega⟩ := Fin.ext (show i.1 = 2 * m + 1 by omega)
    rw [hi_eq, prolongation1D_mulVec_odd p _ m hmp, coarseSineMode_apply]
    have harg_coarse :
        ((((m + 1) * (k.1 + 1) : ℕ) : ℝ) * Real.pi / ((p : ℝ) + 1)) =
          (2 * (m : ℝ) + 2) * (2 * θ) := by
      dsimp [θ, kf]
      rw [modeAngle_def, hden]
      push_cast
      field_simp
    have harg_fine :
        (((((⟨2 * m + 1, by omega⟩ : Fin (2 * p + 1)).1 + 1) * (kf.1 + 1) : ℕ) : ℝ) * Real.pi /
          ((2 * p + 1 : ℕ) + 1)) = (2 * (m : ℝ) + 2) * (2 * θ) := by
      dsimp [θ, kf]
      rw [modeAngle_def, hden]
      push_cast
      field_simp
      ring
    have harg_comp :
        (((((⟨2 * m + 1, by omega⟩ : Fin (2 * p + 1)).1 + 1) * ((compMode p kf).1 + 1) : ℕ) : ℝ) *
          Real.pi / ((2 * p + 1 : ℕ) + 1)) =
          ((2 * m + 2 : ℕ) : ℝ) * Real.pi - (2 * (m : ℝ) + 2) * (2 * θ) := by
      rw [val_compMode]
      have hsub : ((2 * p - kf.1 : ℕ) : ℝ) = 2 * (p : ℝ) - (kf.1 : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      dsimp [θ, kf]
      rw [modeAngle_def, hden]
      push_cast
      rw [hsub]
      field_simp
      ring
    have hfine_val : fineSineMode p kf ⟨2 * m + 1, by omega⟩ =
        Real.sin ((2 * (m : ℝ) + 2) * (2 * θ)) := by
      rw [fineSineMode_apply, harg_fine]
    have hcomp_val : fineSineMode p (compMode p kf) ⟨2 * m + 1, by omega⟩ =
        -Real.sin ((2 * (m : ℝ) + 2) * (2 * θ)) := by
      rw [fineSineMode_apply, harg_comp, Real.sin_nat_mul_pi_sub]
      have hpow : (-1 : ℝ) ^ (2 * m + 2) = 1 := Even.neg_one_pow ⟨m + 1, by omega⟩
      rw [hpow]
      ring
    rw [harg_coarse, hfine_val, hcomp_val]
    have hpyth := Real.sin_sq_add_cos_sq θ
    calc Real.sin ((2 * (m : ℝ) + 2) * (2 * θ))
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * Real.sin ((2 * (m : ℝ) + 2) * (2 * θ)) := by
            rw [hpyth, one_mul]
      _ = Real.cos θ ^ 2 * Real.sin ((2 * (m : ℝ) + 2) * (2 * θ)) -
            Real.sin θ ^ 2 * -Real.sin ((2 * (m : ℝ) + 2) * (2 * θ)) := by ring

private lemma eq_zero_of_forall_dotProduct_coarseSineMode {p : ℕ} {w : Fin p → ℝ}
    (hw : ∀ l : Fin p, dotProduct w (coarseSineMode p l) = 0) : w = 0 := by
  have hmul : Matrix.dstOneMatrix p *ᵥ w = 0 := by
    ext l
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hterm : ∀ j : Fin p,
        Matrix.dstOneMatrix p l j * w j =
          Real.sqrt (2 / ((p : ℝ) + 1)) * (w j * coarseSineMode p l j) := fun j ↦ by
      rw [Matrix.dstOneMatrix_apply, coarseSineMode_apply, Matrix.discreteSineMode_apply]
      have hcomm : ((j.1 + 1) * (l.1 + 1) : ℕ) = (l.1 + 1) * (j.1 + 1) := Nat.mul_comm _ _
      rw [hcomm]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    change Real.sqrt (2 / ((p : ℝ) + 1)) * dotProduct w (coarseSineMode p l) = 0
    rw [hw l, mul_zero]
  calc w = (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
    _ = (Matrix.dstOneMatrix p * Matrix.dstOneMatrix p) *ᵥ w := by
          rw [Matrix.dstOneMatrix_mul_self]
    _ = Matrix.dstOneMatrix p *ᵥ (Matrix.dstOneMatrix p *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hmul, Matrix.mulVec_zero]

private lemma dotProduct_restriction1D_mulVec_coarseSineMode (p : ℕ) (v : Fin (2 * p + 1) → ℝ)
    (l : Fin p) :
    let lf : Fin (2 * p + 1) := ⟨l.1, by omega⟩
    dotProduct (restriction1D p *ᵥ v) (coarseSineMode p l) =
      Real.cos (modeAngle p lf) ^ 2 * dotProduct v (fineSineMode p lf) -
        Real.sin (modeAngle p lf) ^ 2 * dotProduct v (fineSineMode p (compMode p lf)) := by
  intro lf
  rw [restriction1D_def, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.transpose_transpose, mulVec_prolongation1D_coarseSineMode p l, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- **Restriction action on low-frequency fine sine modes**:
`I_h^{2h} v_k^h = 2 cos²(k π / (2(n - 1))) v_k^{2h}` for `1 ≤ k ≤ (n - 3) / 2` (`k : Fin p`). -/
theorem mulVec_restriction1D_fineSineMode_low (p : ℕ) (k : Fin p) :
    let kf : Fin (2 * p + 1) := ⟨k.1, by omega⟩
    restriction1D p *ᵥ fineSineMode p kf =
      (2 * Real.cos (modeAngle p kf) ^ 2) • coarseSineMode p k := by
  intro kf
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_dotProduct_coarseSineMode
  intro l
  rw [sub_dotProduct, dotProduct_restriction1D_mulVec_coarseSineMode, smul_dotProduct, smul_eq_mul]
  let lf : Fin (2 * p + 1) := ⟨l.1, by omega⟩
  have hne_comp : kf ≠ compMode p lf := by
    intro h
    have hval := congrArg Fin.val h
    simp [kf, lf] at hval
    omega
  simp only [fineSineMode_def, coarseSineMode_def]
  rw [Matrix.dotProduct_discreteSineMode_eq_zero hne_comp, mul_zero, sub_zero]
  by_cases hlk : l = k
  · subst hlk
    rw [Matrix.dotProduct_discreteSineMode_self, Matrix.dotProduct_discreteSineMode_self]
    push_cast
    ring
  · have hne_lf : kf ≠ lf := fun h ↦ hlk (Fin.ext (congrArg Fin.val h).symm)
    rw [Matrix.dotProduct_discreteSineMode_eq_zero hne_lf,
      Matrix.dotProduct_discreteSineMode_eq_zero (Ne.symm hlk)]
    ring

/-- **Restriction action on high-frequency fine sine modes**:
`I_h^{2h} v_{n-1-k}^h = -2 sin²(k π / (2(n - 1))) v_k^{2h}` for `1 ≤ k ≤ (n - 3) / 2`
(`k : Fin p`). -/
theorem mulVec_restriction1D_fineSineMode_high (p : ℕ) (k : Fin p) :
    let kf : Fin (2 * p + 1) := ⟨k.1, by omega⟩
    restriction1D p *ᵥ fineSineMode p (compMode p kf) =
      (-2 * Real.sin (modeAngle p kf) ^ 2) • coarseSineMode p k := by
  intro kf
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_dotProduct_coarseSineMode
  intro l
  rw [sub_dotProduct, dotProduct_restriction1D_mulVec_coarseSineMode, smul_dotProduct, smul_eq_mul]
  let lf : Fin (2 * p + 1) := ⟨l.1, by omega⟩
  have hne_lf : compMode p kf ≠ lf := by
    intro h
    have hval := congrArg Fin.val h
    simp [kf, lf] at hval
    omega
  simp only [fineSineMode_def, coarseSineMode_def]
  rw [Matrix.dotProduct_discreteSineMode_eq_zero hne_lf, mul_zero, zero_sub]
  by_cases hlk : l = k
  · subst hlk
    rw [Matrix.dotProduct_discreteSineMode_self, Matrix.dotProduct_discreteSineMode_self]
    push_cast
    ring
  · have hne_comp : compMode p kf ≠ compMode p lf := by
      intro h
      have hval := congrArg Fin.val h
      simp [kf, lf] at hval
      exact hlk (Fin.ext (by omega))
    rw [Matrix.dotProduct_discreteSineMode_eq_zero hne_comp,
      Matrix.dotProduct_discreteSineMode_eq_zero (Ne.symm hlk)]
    ring

/-- **Restriction annihilates the middle mode `k = (n - 1) / 2`**:
`I_h^{2h} v_{(n-1)/2}^h = 0` (`k.1 = p`). -/
theorem mulVec_restriction1D_fineSineMode_mid (p : ℕ) :
    restriction1D p *ᵥ fineSineMode p ⟨p, by omega⟩ = 0 := by
  apply eq_zero_of_forall_dotProduct_coarseSineMode
  intro l
  rw [dotProduct_restriction1D_mulVec_coarseSineMode]
  let lf : Fin (2 * p + 1) := ⟨l.1, by omega⟩
  have hne1 : (⟨p, by omega⟩ : Fin (2 * p + 1)) ≠ lf := by
    intro h
    have hval := congrArg Fin.val h
    simp [lf] at hval
    omega
  have hne2 : (⟨p, by omega⟩ : Fin (2 * p + 1)) ≠ compMode p lf := by
    intro h
    have hval := congrArg Fin.val h
    simp [lf] at hval
    omega
  simp only [fineSineMode_def]
  rw [Matrix.dotProduct_discreteSineMode_eq_zero hne1,
    Matrix.dotProduct_discreteSineMode_eq_zero hne2]
  ring

/-! ### 4. Galerkin Coarse-Grid Matrix Positive Definiteness and Spectrum -/

/-- The linear prolongation operator `I_{2h}^h` is injective (`(I_{2h}^h u)_{2j} = u_j`). -/
theorem prolongation1D_mulVec_injective (p : ℕ) :
    Function.Injective (prolongation1D p).mulVec := by
  intro u v huv
  ext j
  have hj := congrFun huv ⟨2 * j.1 + 1, by omega⟩
  simpa only [prolongation1D_mulVec_odd p _ j.1 j.isLt] using hj

/-- The Galerkin coarse-grid matrix `A^{2h} = I_h^{2h} A^h I_{2h}^h` is symmetric. -/
theorem isSymm_coarseStiffness (p : ℕ) : (coarseStiffness p).IsSymm := by
  rw [coarseStiffness_def, restriction1D_def]
  have h :=
    Matrix.isHermitian_amgCoarseMatrix (posDef_fineStiffness p).isHermitian (prolongation1D p)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- The Galerkin coarse-grid matrix `A^{2h}` is symmetric positive definite. -/
theorem posDef_coarseStiffness (p : ℕ) : (coarseStiffness p).PosDef := by
  rw [coarseStiffness_def, restriction1D_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posDef_amgCoarseMatrix (posDef_fineStiffness p) (prolongation1D_mulVec_injective p)

/-- The Galerkin coarse-grid matrix `A^{2h}` is invertible (`IsUnit`). -/
theorem isUnit_coarseStiffness (p : ℕ) : IsUnit (coarseStiffness p) :=
  (posDef_coarseStiffness p).isUnit

/-- **Spectrum of the Galerkin coarse matrix `A^{2h}`**:
`A^{2h} v_k^{2h} = (2 λ_k(A^h) cos⁴(k π h / 2) + 2 λ_{n-1-k}(A^h) sin⁴(k π h / 2)) v_k^{2h}`. -/
theorem mulVec_coarseStiffness_coarseSineMode (p : ℕ) (k : Fin p) :
    coarseStiffness p *ᵥ coarseSineMode p k = coarseEig p k • coarseSineMode p k := by
  let kf : Fin (2 * p + 1) := ⟨k.1, by omega⟩
  rw [coarseStiffness_def, Matrix.amgCoarseMatrix_def, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, mulVec_prolongation1D_coarseSineMode p k,
    Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    mulVec_fineStiffness_fineSineMode, mulVec_fineStiffness_fineSineMode,
    smul_smul, smul_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    mulVec_restriction1D_fineSineMode_low p k, mulVec_restriction1D_fineSineMode_high p k,
    smul_smul, smul_smul, ← sub_smul, coarseEig_def]
  congr 1
  dsimp [kf]
  ring

/-- Simplified formula for the coarse-grid eigenvalues:
`λ_k(A^{2h}) = (8 / h²) sin²(k π h / 2) cos²(k π h / 2) = (2 / h²) sin²(k π h)`. -/
theorem coarseEig_eq (p : ℕ) (k : Fin p) :
    let kf : Fin (2 * p + 1) := ⟨k.1, by omega⟩
    coarseEig p k =
      (8 / gridSpacing p ^ 2) * Real.sin (modeAngle p kf) ^ 2 * Real.cos (modeAngle p kf) ^ 2 ∧
    coarseEig p k = (2 / gridSpacing p ^ 2) * Real.sin (2 * modeAngle p kf) ^ 2 := by
  intro kf
  have h1 : coarseEig p k =
      (8 / gridSpacing p ^ 2) * Real.sin (modeAngle p kf) ^ 2 * Real.cos (modeAngle p kf) ^ 2 := by
    rw [coarseEig_def]
    dsimp only [kf]
    rw [fineEig_eq_four_div_sq_mul_sin_sq, fineEig_compMode]
    have hpyth := Real.sin_sq_add_cos_sq (modeAngle p kf)
    calc 2 * ((4 / gridSpacing p ^ 2) * Real.sin (modeAngle p kf) ^ 2) *
            Real.cos (modeAngle p kf) ^ 4 +
          2 * ((4 / gridSpacing p ^ 2) * Real.cos (modeAngle p kf) ^ 2) *
            Real.sin (modeAngle p kf) ^ 4
        = (8 / gridSpacing p ^ 2) * Real.sin (modeAngle p kf) ^ 2 * Real.cos (modeAngle p kf) ^ 2 *
            (Real.sin (modeAngle p kf) ^ 2 + Real.cos (modeAngle p kf) ^ 2) := by ring
      _ = (8 / gridSpacing p ^ 2) * Real.sin (modeAngle p kf) ^ 2 *
            Real.cos (modeAngle p kf) ^ 2 := by
          rw [hpyth, mul_one]
  refine ⟨h1, ?_⟩
  rw [h1, Real.sin_two_mul]
  ring

/-- Every coarse-grid eigenvalue `λ_k(A^{2h})` is strictly positive. -/
theorem coarseEig_pos (p : ℕ) (k : Fin p) : 0 < coarseEig p k := by
  let kf : Fin (2 * p + 1) := ⟨k.1, by omega⟩
  rw [(coarseEig_eq p k).1]
  have hang_pos : 0 < modeAngle p kf := by
    rw [modeAngle_def]
    positivity
  have hang_lt : modeAngle p kf < Real.pi / 2 := by
    rw [modeAngle_def, div_lt_div_iff₀ (by positivity) two_pos]
    have hk_lt : (kf.1 : ℝ) + 1 < (2 * p + 1 : ℕ) + 1 := by
      exact_mod_cast Nat.succ_lt_succ kf.isLt
    nlinarith [Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hang_pos (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hang_lt⟩
  have hh := gridSpacing_ne_zero p
  positivity

/-- **Galerkin coarse matrix is twice the coarse rediscretized Laplacian**:
`A^{2h} = 2 • dirichletLaplacian1D p (2 h)` (since `I_h^{2h} = (I_{2h}^h)^T` omits the `1 / 2`
full-weighting scaling). -/
theorem coarseStiffness_eq_two_smul_dirichletLaplacian1D (p : ℕ) :
    coarseStiffness p =
      (2 : ℝ) • Matrix.dirichletLaplacian1D p (coarseGridSpacing p) := by
  have hspec : ∀ k : Fin p,
      coarseStiffness p *ᵥ coarseSineMode p k =
        ((2 : ℝ) • Matrix.dirichletLaplacian1D p (coarseGridSpacing p)) *ᵥ
          coarseSineMode p k := by
    intro k
    rw [mulVec_coarseStiffness_coarseSineMode, (coarseEig_eq p k).2,
      Matrix.smul_mulVec, coarseSineMode_def, Matrix.dirichletLaplacian1D_def,
      Matrix.smul_mulVec, Matrix.mulVec_poissonTridiag_discreteSineMode, smul_smul, smul_smul]
    congr 1
    rw [coarseGridSpacing_def, modeAngle_def]
    have hh := gridSpacing_ne_zero p
    have hp_ne : (p : ℝ) + 1 ≠ 0 := by positivity
    have hden : ((2 * p + 1 : ℕ) : ℝ) + 1 = 2 * ((p : ℝ) + 1) := by
      push_cast
      ring
    have harg : 2 * (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((2 * p + 1 : ℕ) + 1))) =
        ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((p : ℝ) + 1)) := by
      rw [hden]
      field_simp
    rw [harg]
    field_simp
    ring
  ext i j
  have hcol : (coarseStiffness p -
      (2 : ℝ) • Matrix.dirichletLaplacian1D p (coarseGridSpacing p)) *ᵥ Pi.single j 1 = 0 := by
    have hbasis : ∃ c : Fin p → ℝ,
        (Pi.single j 1 : Fin p → ℝ) = ∑ k : Fin p, c k • coarseSineMode p k := by
      refine ⟨fun k ↦ (2 / ((p : ℝ) + 1)) * coarseSineMode p k j, ?_⟩
      ext r
      rw [Finset.sum_apply, Pi.single_apply]
      have hterm : ∀ k : Fin p,
          (((2 / ((p : ℝ) + 1)) * coarseSineMode p k j) • coarseSineMode p k) r =
            Matrix.dstOneMatrix p r k * Matrix.dstOneMatrix p k j := fun k ↦ by
        have hcomm : Matrix.discreteSineMode p j k = Matrix.discreteSineMode p k j := by
          simp only [Matrix.discreteSineMode_apply, mul_comm (j.1 + 1)]
        have hsq : Real.sqrt (2 / ((p : ℝ) + 1)) * Real.sqrt (2 / ((p : ℝ) + 1)) =
            2 / ((p : ℝ) + 1) := Real.mul_self_sqrt (by positivity)
        calc (((2 / ((p : ℝ) + 1)) * coarseSineMode p k j) • coarseSineMode p k) r
            = (2 / ((p : ℝ) + 1)) *
                (Matrix.discreteSineMode p k r * Matrix.discreteSineMode p k j) := by
                simp only [Pi.smul_apply, smul_eq_mul, coarseSineMode_def]
                ring
          _ = (Real.sqrt (2 / ((p : ℝ) + 1)) * Real.sqrt (2 / ((p : ℝ) + 1))) *
                (Matrix.discreteSineMode p k r * Matrix.discreteSineMode p k j) := by rw [hsq]
          _ = Matrix.dstOneMatrix p r k * Matrix.dstOneMatrix p k j := by
                simp only [Matrix.dstOneMatrix_apply]
                rw [hcomm]
                ring
      simp_rw [hterm]
      have hmul := congrFun (congrFun (Matrix.dstOneMatrix_mul_self p) r) j
      rw [Matrix.mul_apply, Matrix.one_apply, eq_comm] at hmul
      exact hmul
    obtain ⟨c, hc⟩ := hbasis
    rw [hc, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.sub_mulVec, hspec k, sub_self, smul_zero]
  have hij := congrFun hcol i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.sub_apply,
    Pi.zero_apply, sub_eq_zero] at hij
  exact hij

end Papers.arxiv_2101_12005
