module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Roberto C. Budzinski,
   Jacqueline Doan, Federico W. Pasini, Jan Minac, Lyle E. Muller, "Equilibria in Kuramoto
   oscillator networks: An algebraic approach", arXiv:2111.02568,
   https://arxiv.org/abs/2111.02568, DOI: https://doi.org/10.1137/21m1457321. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GroupCirculant
public import Papers.arxiv_2111_02568.PhaseLag

/-!
# Phase-Lag Directed-Ring Benchmark and Generalized Circulant Kuramoto Networks

This module formalizes Section 4 Example 1 and Section 5 of `arXiv:2111.02568`
(`main_arXiv.tex`), studying the non-symmetric $4$-oscillator
circulant phase-lag benchmark together with general finite-group circulant networks
`Matrix.groupCirculant c` under standard Lean axioms:

1. **Non-symmetric $4$-node circulant phase-lag benchmark**: explicit $4 \times 4$ non-symmetric
   circulant network `example1Matrix` with complex eigenvalue
   $-(1 + \mathrm{i}) = \sqrt{2} e^{-3\pi\mathrm{i}/4}$, rotated by $\phi = \pi / 4$ to
   $-\sqrt{2} \in \mathbb{R}$, yielding both analytical and classical equilibria at $\phi = \pi / 4$
   while failing both at $\phi = 0$ whenever $\varepsilon \neq 0$.
2. **Real-to-complex coercion and cyclic specialization**: entrywise embedding
   `(Matrix.groupCirculant c).map Complex.ofReal` as a complex `G`-circulant matrix, and recovery
   of column-circulant (`Matrix.circulant`) and row-circulant (`Matrix.rowCirculant`) matrices on
   `G = Multiplicative (Fin n)`, coinciding when `c g⁻¹ = c g`.
3. **One-dimensional character eigenvectors and argument quantization**: the character eigenvalue
   `groupCirculantEigenvalue c χ = ∑ σ, c σ * χ σ`, eigenvector identities
   `groupCirculant_mulVec_char` and `hasEigenvector_groupCirculant_char`, Lagrange's root-of-unity
   identity `((χ σ : ℂ)) ^ Fintype.card G = 1`, unit modulus `‖(χ σ : ℂ)‖ = 1`, reconstruction
   `phaseVec (fun σ ↦ Complex.arg (χ σ : ℂ)) = fun σ ↦ χ σ`, and `(2 * π / |G|)ℤ` quantization of
   `Complex.arg (χ σ : ℂ)`.
4. **Generalized circulant Kuramoto equilibria and witnesses**: unconditional equilibrium theorems
   for both `phaseLagKuramotoField` and `IsPhaseLagAnalyticalEquilibrium` at phase lag
   `ϕ = Complex.arg (∑ σ, (c σ : ℂ) * χ σ)` over arbitrary finite groups `G` (not necessarily
   abelian), validated on non-abelian `S₃ = Equiv.Perm (Fin 3)` and on `Multiplicative (Fin 4)`
   recovering `example1Matrix` and `example1Phases`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2111_02568`:

- `example1Matrix`, `example1Phases`, `example1Matrix_mulVec_phaseVec`,
  `example1_eigenvalue_polar`, `example1_eigenvalue_mul_exp`,
  `example1_phaseLagKuramotoField_eq_ode_system`, `example1_isPhaseLagAnalyticalEquilibrium`,
  `example1_isEquilibriumPoint_phaseLag`, `not_isEquilibriumPoint_kuramotoField_example1`,
  `not_isAnalyticalEquilibrium_example1`: non-symmetric $4$-oscillator circulant phase-lag
  benchmark separating $\phi = \pi / 4$ from $\phi = 0$.
- `groupCirculant_eq_map_ofReal`, `reindex_multiplicative_groupCirculant_eq_circulant_rev`,
  `reindex_multiplicative_groupCirculant_symm_eq_circulant`: real-to-complex entrywise map identity
  and cyclic specialization from `Multiplicative (Fin n)` to `Matrix.circulant` and
  `Matrix.rowCirculant`.
- `groupCirculantEigenvalue`, `groupCirculantEigenvalue_def`, `groupCirculant_mulVec_char`,
  `hasEigenvector_groupCirculant_char`, `char_pow_card_eq_one`, `norm_units_apply_eq_one`,
  `phaseVec_arg_units`, `exists_int_arg_char_eq_mul_two_pi_div_card`,
  `realGroupCirculant_mulVec_phaseVec_arg_char`: character eigenvalues, eigenvectors, and
  `(2 * π / |G|)ℤ` argument quantization.
- `isEquilibriumPoint_phaseLagKuramotoField_groupCirculant`,
  `isPhaseLagAnalyticalEquilibrium_groupCirculant`, `fin4QuadChar`,
  `groupCirculant_perm_fin3_kuramoto_witness`, `groupCirculant_fin4_complex_phaseLag_witness`:
  classical and analytical phase-lag Kuramoto equilibrium theorems for real `G`-circulant networks
  and `S₃` / `Multiplicative (Fin 4)` witnesses.

## Source correspondence

Corresponds to Section 4 `\label{exp:example_1}` (lines 563--590) and Section 5
(`\label{sec:eq_points_generalized_circulant}`, lines 592--645) of `arXiv:2111.02568`
(`main_arXiv.tex`):
- `\label{exp:example_1}` (lines 563--590): `example1Matrix`, `example1Phases`,
  `example1Matrix_mulVec_phaseVec`, `example1_eigenvalue_polar`, `example1_eigenvalue_mul_exp`,
  `example1_phaseLagKuramotoField_eq_ode_system`, `example1_isPhaseLagAnalyticalEquilibrium`,
  `example1_isEquilibriumPoint_phaseLag`, `not_isEquilibriumPoint_kuramotoField_example1`,
  `not_isAnalyticalEquilibrium_example1`.
- Definition and Remark (lines 596--604): `Matrix.groupCirculant` (from
  `PaperLib.LinearAlgebra.Matrix.GroupCirculant`), `groupCirculant_eq_map_ofReal`,
  `reindex_multiplicative_groupCirculant_eq_circulant_rev`,
  `reindex_multiplicative_groupCirculant_symm_eq_circulant`.
- `\label{prop:eigen_circulant}` and root-of-unity quantization (lines 608--630):
  `groupCirculantEigenvalue`, `groupCirculant_mulVec_char`, `hasEigenvector_groupCirculant_char`,
  `char_pow_card_eq_one`, `norm_units_apply_eq_one`, `phaseVec_arg_units`,
  `exists_int_arg_char_eq_mul_two_pi_div_card`, `realGroupCirculant_mulVec_phaseVec_arg_char`.
- `\label{prop:generalized_equilibrium}` (lines 634--645):
  `isEquilibriumPoint_phaseLagKuramotoField_groupCirculant`,
  `isPhaseLagAnalyticalEquilibrium_groupCirculant`, `groupCirculant_perm_fin3_kuramoto_witness`,
  `groupCirculant_fin4_complex_phaseLag_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_02568

open scoped BigOperators Matrix

/-! ### 1. Non-Symmetric 4-Node Circulant Phase-Lag Benchmark -/

section PhaseLagExample

/-- The non-symmetric `4 × 4` circulant adjacency matrix with first column `![0, 1, 1, 0]`. -/
noncomputable def example1Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.circulant ![0, 1, 1, 0]

theorem example1Matrix_def : example1Matrix = Matrix.circulant ![0, 1, 1, 0] := by rfl

/-- Row-by-row verification of `example1Matrix`. -/
theorem example1Matrix_eq_entries :
    example1Matrix 0 = ![0, 0, 1, 1] ∧
      example1Matrix 1 = ![1, 0, 0, 1] ∧
      example1Matrix 2 = ![1, 1, 0, 0] ∧
      example1Matrix 3 = ![0, 1, 1, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext j; fin_cases j <;> simp [example1Matrix_def])

/-- `example1Matrix` is not symmetric. -/
theorem not_isSymm_example1Matrix : ¬ example1Matrix.IsSymm := by
  intro h; have h01 := h.apply 1 0; simp [example1Matrix_def] at h01

/-- The `4`-oscillator phase configuration `![0, π / 2, π, -(π / 2)]`. -/
noncomputable def example1Phases : Fin 4 → ℝ :=
  ![0, Real.pi / 2, Real.pi, -(Real.pi / 2)]

theorem example1Phases_def : example1Phases = ![0, Real.pi / 2, Real.pi, -(Real.pi / 2)] := by rfl

/-- The complex phase vector of `example1Phases` equals `![1, I, -1, -I]`. -/
theorem phaseVec_example1Phases_eq :
    phaseVec example1Phases = ![1, Complex.I, -1, -Complex.I] := by
  ext k; fin_cases k <;> rw [phaseVec_eq_cos_add_I_mul_sin] <;> simp [example1Phases_def]

/-- `phaseVec example1Phases` is a right eigenvector of `example1Matrix` with complex eigenvalue
`-(1 + Complex.I)`. -/
theorem example1Matrix_mulVec_phaseVec :
    (example1Matrix.map Complex.ofReal) *ᵥ phaseVec example1Phases =
      (-(1 + Complex.I)) • phaseVec example1Phases := by
  rw [phaseVec_example1Phases_eq]; ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, example1Matrix_def]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, example1Matrix_def]
    ring_nf; rw [Complex.I_sq]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, example1Matrix_def]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, example1Matrix_def]
    ring_nf; rw [Complex.I_sq]; ring

/-- Polar decomposition of the eigenvalue `-(1 + I) = √2 * exp (I * (-3 * π / 4))`. -/
theorem example1_eigenvalue_polar :
    -(1 + Complex.I) =
      (Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * ((-3 * Real.pi / 4 : ℝ) : ℂ)) := by
  have hangle : -3 * Real.pi / 4 = -(Real.pi - Real.pi / 4) := by ring
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    hangle, Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 := by
    norm_cast; rw [mul_div_assoc', ← Real.sqrt_mul (by norm_num), Real.sqrt_mul_self (by norm_num)]
    norm_num
  push_cast
  calc -(1 + Complex.I) = -(1 : ℂ) - 1 * Complex.I := by ring
    _ = -((Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2)) -
          ((Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2)) * Complex.I := by
        simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
          congrArg (fun z : ℂ ↦ -z - z * Complex.I) hsq.symm
    _ = (Real.sqrt 2 : ℂ) *
          (-((Real.sqrt 2 : ℂ) / 2) + -((Real.sqrt 2 : ℂ) / 2) * Complex.I) := by ring

/-- Multiplying the eigenvalue `-(1 + I)` by `exp (-I * (π / 4))` yields `-√2`. -/
theorem example1_eigenvalue_mul_exp :
    (-(1 + Complex.I)) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      (-Real.sqrt 2 : ℂ) := by
  have hexp : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  rw [hexp]
  calc (-(1 + Complex.I)) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) -
        Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ))
      = -((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I ^ 2) := by ring
    _ = -((Real.sqrt 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring

private lemma example1_eigenvalue_mul_exp_im :
    ((-(1 + Complex.I)) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))).im = 0 := by
  rw [example1_eigenvalue_mul_exp, Complex.neg_im, Complex.ofReal_im, neg_zero]

/-- Explicit `4`-component ODE right-hand side of `phaseLagKuramotoField example1Matrix 1 (π / 4)`
at each oscillator index `0, 1, 2, 3`. -/
theorem example1_phaseLagKuramotoField_eq_ode_system (θ : Fin 4 → ℝ) :
    phaseLagKuramotoField example1Matrix 1 (Real.pi / 4) θ 0 =
        Real.sin (θ 2 - θ 0 - Real.pi / 4) + Real.sin (θ 3 - θ 0 - Real.pi / 4) ∧
      phaseLagKuramotoField example1Matrix 1 (Real.pi / 4) θ 1 =
        Real.sin (θ 0 - θ 1 - Real.pi / 4) + Real.sin (θ 3 - θ 1 - Real.pi / 4) ∧
      phaseLagKuramotoField example1Matrix 1 (Real.pi / 4) θ 2 =
        Real.sin (θ 0 - θ 2 - Real.pi / 4) + Real.sin (θ 1 - θ 2 - Real.pi / 4) ∧
      phaseLagKuramotoField example1Matrix 1 (Real.pi / 4) θ 3 =
        Real.sin (θ 1 - θ 3 - Real.pi / 4) + Real.sin (θ 2 - θ 3 - Real.pi / 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [phaseLagKuramotoField_apply, Fin.sum_univ_four,
    example1Matrix_def]

/-- For every `ε : ℝ`, `example1Phases` is an analytical equilibrium of the phase-lag analytical
Kuramoto model for `example1Matrix` at phase lag `ϕ = π / 4`. -/
theorem example1_isPhaseLagAnalyticalEquilibrium (ε : ℝ) :
    IsPhaseLagAnalyticalEquilibrium example1Matrix ε (Real.pi / 4) example1Phases :=
  isPhaseLagAnalyticalEquilibrium_of_mulVec_phaseVec example1Matrix_mulVec_phaseVec
    example1_eigenvalue_mul_exp_im ε

/-- For every `ε : ℝ`, `example1Phases` is an equilibrium point of the phase-lag Kuramoto vector
field for `example1Matrix` at phase lag `ϕ = π / 4`. -/
theorem example1_isEquilibriumPoint_phaseLag (ε : ℝ) :
    IsEquilibriumPoint (phaseLagKuramotoField example1Matrix ε (Real.pi / 4)) example1Phases :=
  isEquilibriumPoint_phaseLagKuramotoField_of_mulVec_phaseVec example1Matrix_mulVec_phaseVec
    example1_eigenvalue_mul_exp_im ε

/-- Without phase lag (`ϕ = 0`), `example1Phases` is not an equilibrium point of the homogeneous
Kuramoto vector field for `example1Matrix` whenever `ε ≠ 0`. -/
theorem not_isEquilibriumPoint_kuramotoField_example1 {ε : ℝ} (hε : ε ≠ 0) :
    ¬ IsEquilibriumPoint (kuramotoField example1Matrix ε) example1Phases := by
  intro h; rw [isEquilibriumPoint_iff] at h
  have h0 := congrFun h 0
  rw [kuramotoField_apply, Pi.zero_apply, Fin.sum_univ_four] at h0
  have h0' : -ε = 0 := by
    simpa [example1Matrix_def, example1Phases_def, show (0 - 1 : Fin 4) = 3 by decide,
      show (0 - 2 : Fin 4) = 2 by decide, show (0 - 3 : Fin 4) = 1 by decide] using h0
  exact hε (neg_eq_zero.mp h0')

/-- Without phase lag (`ϕ = 0`), `example1Phases` is not an analytical equilibrium of
`example1Matrix` whenever `ε ≠ 0`. -/
theorem not_isAnalyticalEquilibrium_example1 {ε : ℝ} (hε : ε ≠ 0) :
    ¬ IsAnalyticalEquilibrium example1Matrix ε example1Phases := by
  intro h; rw [isAnalyticalEquilibrium_iff] at h
  set t : ℝ := Real.pi / (2 * |ε|)
  obtain ⟨_, harg0⟩ := h t (by positivity) 0
  have htraj : analyticalTrajectory example1Matrix ε example1Phases t =
      Complex.exp ((t : ℂ) * (ε : ℂ) * (-(1 + Complex.I))) • phaseVec example1Phases := by
    rw [← phaseLagAnalyticalTrajectory_zero_lag,
      phaseLagAnalyticalTrajectory_eq_of_mulVec_phaseVec example1Matrix_mulVec_phaseVec ε 0 t]
    simp [mul_assoc]
  have h0_eq : analyticalTrajectory example1Matrix ε example1Phases t 0 =
      ((Real.exp (-(t * ε)) : ℝ) : ℂ) * Complex.exp ((-(t * ε) : ℝ) * Complex.I) := by
    rw [htraj, Pi.smul_apply, smul_eq_mul, phaseVec_example1Phases_eq]
    simp only [Fin.isValue, Matrix.cons_val_zero, mul_one]
    have hsplit : (t : ℂ) * (ε : ℂ) * (-(1 + Complex.I)) =
        ((-(t * ε) : ℝ) : ℂ) + (((-(t * ε) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp]
  have harg_zero : Complex.arg (phaseVec example1Phases 0) = 0 := by
    rw [phaseVec_example1Phases_eq]; simp
  rw [h0_eq, Complex.arg_real_mul _ (Real.exp_pos _), harg_zero] at harg0
  rcases lt_or_gt_of_ne hε with hlt | hgt
  · have hval : -(t * ε) = Real.pi / 2 := by
      dsimp only [t]; rw [abs_of_neg hlt]; field_simp [hlt.ne]
    rw [hval, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at harg0
    simp only [Real.cos_pi_div_two, Complex.ofReal_zero, Real.sin_pi_div_two, Complex.ofReal_one,
      one_mul, zero_add, Complex.arg_I] at harg0
    linarith [Real.pi_pos]
  · have hval : -(t * ε) = -(Real.pi / 2) := by
      dsimp only [t]; rw [abs_of_pos hgt]; field_simp [hgt.ne']
    rw [hval, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at harg0
    simp only [Real.cos_neg, Real.cos_pi_div_two, Complex.ofReal_zero, Real.sin_neg,
      Real.sin_pi_div_two, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, zero_add,
      Complex.arg_neg_I] at harg0
    linarith [Real.pi_pos]

end PhaseLagExample

/-! ### 2. Complex Embedding and Cyclic Specialization of Group-Circulant Matrices -/

/-- Entrywise complexification `(Matrix.groupCirculant c).map Complex.ofReal` of a real
`G`-circulant matrix equals the complex `G`-circulant matrix
`Matrix.groupCirculant (fun g ↦ (c g : ℂ))`. -/
@[simp]
theorem groupCirculant_eq_map_ofReal {G : Type*} [Group G] (c : G → ℝ) :
    (Matrix.groupCirculant c).map Complex.ofReal =
      Matrix.groupCirculant (fun g : G ↦ (c g : ℂ)) :=
  Matrix.map_groupCirculant c Complex.ofReal

/-- Reindexing `Matrix.groupCirculant c` on `Multiplicative (Fin n)` (`[NeZero n]`) along
`Multiplicative.toAdd` recovers the column-circulant matrix `Matrix.circulant` with first column
`fun k : Fin n ↦ c (Multiplicative.ofAdd (-k))`. -/
theorem reindex_multiplicative_groupCirculant_eq_circulant_rev {R : Type*} {n : ℕ} [NeZero n]
    (c : Multiplicative (Fin n) → R) :
    Matrix.reindex Multiplicative.toAdd Multiplicative.toAdd (Matrix.groupCirculant c) =
      Matrix.circulant (fun k : Fin n ↦ c (Multiplicative.ofAdd (-k))) := by
  simpa [neg_neg] using
    Matrix.reindex_multiplicative_neg_toAdd_groupCirculant
      (fun k : Fin n ↦ c (Multiplicative.ofAdd (-k)))

/-- When a coefficient family `c : Multiplicative (Fin n) → R` (`[NeZero n]`) satisfies the
involution symmetry `c g⁻¹ = c g`, reindexing `Matrix.groupCirculant c` along
`Multiplicative.toAdd` recovers both the row-circulant and column-circulant matrices generated by
`fun k ↦ c (Multiplicative.ofAdd k)`. -/
theorem reindex_multiplicative_groupCirculant_symm_eq_circulant {R : Type*} {n : ℕ} [NeZero n]
    {c : Multiplicative (Fin n) → R} (hc : ∀ g : Multiplicative (Fin n), c g⁻¹ = c g) :
    Matrix.reindex Multiplicative.toAdd Multiplicative.toAdd (Matrix.groupCirculant c) =
        Matrix.circulant (fun k : Fin n ↦ c (Multiplicative.ofAdd k)) ∧
      Matrix.rowCirculant (fun k : Fin n ↦ c (Multiplicative.ofAdd k)) =
        Matrix.circulant (fun k : Fin n ↦ c (Multiplicative.ofAdd k)) := by
  have hc' : (fun g : Multiplicative (Fin n) ↦ c g⁻¹) = c := funext hc
  have hcirc :
      Matrix.reindex Multiplicative.toAdd Multiplicative.toAdd (Matrix.groupCirculant c) =
        Matrix.circulant (fun k : Fin n ↦ c (Multiplicative.ofAdd k)) := by
    simpa [hc'] using Matrix.reindex_multiplicative_groupCirculant_inv_eq_circulant c
  refine ⟨hcirc, ?_⟩
  rw [← Matrix.reindex_multiplicative_groupCirculant_eq_rowCirculant c, hcirc]

/-! ### 3. One-Dimensional Character Eigenvalues and Eigenvectors -/

/-- The scalar eigenvalue `∑ σ : G, c σ * (χ σ : ℂ)` associated with a `1`-dimensional
character `χ : G →* ℂˣ` and complex `G`-circulant matrix `Matrix.groupCirculant c`. -/
def groupCirculantEigenvalue {G : Type*} [Group G] [Fintype G]
    (c : G → ℂ) (χ : G →* ℂˣ) : ℂ :=
  ∑ σ : G, c σ * (χ σ : ℂ)

/-- Definitional unfolding of `groupCirculantEigenvalue`. -/
theorem groupCirculantEigenvalue_def {G : Type*} [Group G] [Fintype G]
    (c : G → ℂ) (χ : G →* ℂˣ) :
    groupCirculantEigenvalue c χ = ∑ σ : G, c σ * (χ σ : ℂ) := by rfl

/-- For any finite group `G`, complex coefficient family `c : G → ℂ`, and `1`-dimensional
character `χ : G →* ℂˣ`, `fun σ ↦ (χ σ : ℂ)` satisfies the right-eigenvector equation for
`Matrix.groupCirculant c` with eigenvalue `groupCirculantEigenvalue c χ`. -/
theorem groupCirculant_mulVec_char {G : Type*} [Group G] [Fintype G]
    (c : G → ℂ) (χ : G →* ℂˣ) :
    Matrix.groupCirculant c *ᵥ (fun σ : G ↦ (χ σ : ℂ)) =
      groupCirculantEigenvalue c χ • (fun σ : G ↦ (χ σ : ℂ)) := by
  rw [groupCirculantEigenvalue_def]
  exact Matrix.groupCirculant_mulVec_units c χ

/-- For any finite group `G`, complex coefficient family `c : G → ℂ`, and `1`-dimensional
character `χ : G →* ℂˣ`, `fun σ ↦ (χ σ : ℂ)` is a genuine nonzero eigenvector of
`Matrix.toLin' (Matrix.groupCirculant c)` with eigenvalue `groupCirculantEigenvalue c χ`. -/
theorem hasEigenvector_groupCirculant_char {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (c : G → ℂ) (χ : G →* ℂˣ) :
    Module.End.HasEigenvector (Matrix.toLin' (Matrix.groupCirculant c))
      (groupCirculantEigenvalue c χ) (fun σ : G ↦ (χ σ : ℂ)) := by
  rw [groupCirculantEigenvalue_def]
  exact Matrix.hasEigenvector_groupCirculant_units c χ

/-! ### 4. Root-of-Unity, Argument Quantization, and Phase-Vector Specialization -/

/-- For any finite group `G`, character `χ : G →* ℂˣ`, and `σ : G`, the character value
`(χ σ : ℂ)` is a `Fintype.card G`-th root of unity. -/
theorem char_pow_card_eq_one {G : Type*} [Group G] [Fintype G] (χ : G →* ℂˣ) (σ : G) :
    ((χ σ : ℂ)) ^ Fintype.card G = 1 :=
  Matrix.units_apply_pow_card_eq_one χ σ

/-- Every character value `(χ σ : ℂ)` of a finite group `G` lies on the complex unit circle:
`‖(χ σ : ℂ)‖ = 1`. -/
theorem norm_units_apply_eq_one {G : Type*} [Group G] [Finite G] (χ : G →* ℂˣ) (σ : G) :
    ‖(χ σ : ℂ)‖ = 1 := by
  let instFintype : Fintype G := Fintype.ofFinite G
  have hpow : ‖(χ σ : ℂ)‖ ^ Fintype.card G = 1 := by
    rw [← norm_pow, char_pow_card_eq_one χ σ, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hpow

/-- The unit-circle phase vector formed from the principal arguments `Complex.arg (χ σ : ℂ)` of a
finite-group character `χ : G →* ℂˣ` recovers `fun σ ↦ (χ σ : ℂ)`. -/
theorem phaseVec_arg_units {G : Type*} [Group G] [Finite G] (χ : G →* ℂˣ) :
    phaseVec (fun σ : G ↦ Complex.arg (χ σ : ℂ)) = fun σ : G ↦ (χ σ : ℂ) := by
  ext σ
  rw [phaseVec_apply, mul_comm]
  simpa [norm_units_apply_eq_one χ σ] using Complex.norm_mul_exp_arg_mul_I (χ σ : ℂ)

/-- For any finite group `G`, character `χ : G →* ℂˣ`, and `σ : G`, the principal argument
`Complex.arg (χ σ : ℂ)` is an integer multiple of `2 * π / |G|`. -/
theorem exists_int_arg_char_eq_mul_two_pi_div_card {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℂˣ) (σ : G) :
    ∃ k : ℤ, Complex.arg (χ σ : ℂ) = k * (2 * Real.pi / (Fintype.card G : ℝ)) := by
  have hexp_val : Complex.exp ((Complex.arg (χ σ : ℂ) : ℂ) * Complex.I) = (χ σ : ℂ) := by
    simpa [phaseVec_apply, mul_comm] using congrFun (phaseVec_arg_units χ) σ
  have hexp_pow :
      Complex.exp (((Fintype.card G : ℕ) * Complex.arg (χ σ : ℂ) : ℝ) * Complex.I) = 1 := by
    calc
      Complex.exp (((Fintype.card G : ℕ) * Complex.arg (χ σ : ℂ) : ℝ) * Complex.I)
          = Complex.exp
              ((Fintype.card G : ℕ) * ((Complex.arg (χ σ : ℂ) : ℂ) * Complex.I)) := by
            push_cast; ring_nf
      _ = Complex.exp ((Complex.arg (χ σ : ℂ) : ℂ) * Complex.I) ^ Fintype.card G := by
            rw [Complex.exp_nat_mul]
      _ = ((χ σ : ℂ)) ^ Fintype.card G := by rw [hexp_val]
      _ = 1 := char_pow_card_eq_one χ σ
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_pow
  have him := congrArg Complex.im hk
  have hmul : (Fintype.card G : ℝ) * Complex.arg (χ σ : ℂ) = (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      using him
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨k, ?_⟩
  rw [mul_div_assoc', eq_div_iff hcard]
  linarith

/-- For any finite group `G`, real coefficient family `c : G → ℝ`, and `1`-dimensional character
`χ : G →* ℂˣ`, `phaseVec (fun σ ↦ Complex.arg (χ σ : ℂ))` is a right eigenvector of
`(Matrix.groupCirculant c).map Complex.ofReal` with eigenvalue `∑ σ : G, (c σ : ℂ) * (χ σ : ℂ)`. -/
theorem realGroupCirculant_mulVec_phaseVec_arg_char {G : Type*} [Group G] [Fintype G]
    (c : G → ℝ) (χ : G →* ℂˣ) :
    (Matrix.groupCirculant c).map Complex.ofReal *ᵥ
        phaseVec (fun σ : G ↦ Complex.arg (χ σ : ℂ)) =
      (∑ σ : G, (c σ : ℂ) * (χ σ : ℂ)) • phaseVec (fun σ : G ↦ Complex.arg (χ σ : ℂ)) := by
  rw [groupCirculant_eq_map_ofReal, phaseVec_arg_units, Matrix.groupCirculant_mulVec_units]

/-! ### 5. Generalized Circulant Phase-Lag Kuramoto Equilibria and Witnesses -/

private lemma im_mul_exp_neg_I_arg_eq_zero (z : ℂ) :
    (z * Complex.exp (-Complex.I * (Complex.arg z : ℂ))).im = 0 :=
  im_mul_exp_neg_I_mul_eq_zero_of_exists_int_mul_pi ⟨0, by simp⟩

/-- Unconditionally for every finite group `G`, real coefficient family `c : G → ℝ`, coupling
strength `ε : ℝ`, and `1`-dimensional character `χ : G →* ℂˣ`, the argument vector
`fun σ ↦ Complex.arg (χ σ : ℂ)` is an equilibrium point of the classical phase-lag Kuramoto
vector field on `Matrix.groupCirculant c` with phase lag
`Complex.arg (∑ σ : G, (c σ : ℂ) * (χ σ : ℂ))`. -/
theorem isEquilibriumPoint_phaseLagKuramotoField_groupCirculant {G : Type*} [Group G] [Fintype G]
    (c : G → ℝ) (ε : ℝ) (χ : G →* ℂˣ) :
    IsEquilibriumPoint
      (phaseLagKuramotoField (Matrix.groupCirculant c) ε
        (Complex.arg (∑ σ : G, (c σ : ℂ) * (χ σ : ℂ))))
      (fun σ : G ↦ Complex.arg (χ σ : ℂ)) :=
  isEquilibriumPoint_phaseLagKuramotoField_of_mulVec_phaseVec
    (realGroupCirculant_mulVec_phaseVec_arg_char c χ)
    (im_mul_exp_neg_I_arg_eq_zero _) ε

/-- Unconditionally for every finite group `G`, real coefficient family `c : G → ℝ`, coupling
strength `ε : ℝ`, and `1`-dimensional character `χ : G →* ℂˣ`, the argument vector
`fun σ ↦ Complex.arg (χ σ : ℂ)` is an analytical equilibrium of the phase-lag analytical Kuramoto
model on `Matrix.groupCirculant c` with phase lag
`Complex.arg (∑ σ : G, (c σ : ℂ) * (χ σ : ℂ))`. -/
theorem isPhaseLagAnalyticalEquilibrium_groupCirculant {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (c : G → ℝ) (ε : ℝ) (χ : G →* ℂˣ) :
    IsPhaseLagAnalyticalEquilibrium (Matrix.groupCirculant c) ε
      (Complex.arg (∑ σ : G, (c σ : ℂ) * (χ σ : ℂ)))
      (fun σ : G ↦ Complex.arg (χ σ : ℂ)) :=
  isPhaseLagAnalyticalEquilibrium_of_mulVec_phaseVec
    (realGroupCirculant_mulVec_phaseVec_arg_char c χ)
    (im_mul_exp_neg_I_arg_eq_zero _) ε

/-- Non-vacuity witness on the non-abelian symmetric group `Equiv.Perm (Fin 3)` of order `6` with
unit coupling `ε = 1` and alternating sign character `σ ↦ (Equiv.Perm.sign σ : ℂˣ)`: choosing
asymmetric weights `3` on `swap 0 1` and `1` on the `3`-cycle `swap 0 1 * swap 1 2` produces a
non-symmetric `S₃`-circulant adjacency matrix with nonzero negative eigenvalue `Y_χ = -2`, nonzero
phase lag `arg Y_χ = π`, non-constant phases `θ_χ ∈ {0, π}`, and genuine classical and analytical
phase-lag Kuramoto equilibria. -/
theorem groupCirculant_perm_fin3_kuramoto_witness :
    let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let c : Equiv.Perm (Fin 3) → ℝ :=
      fun σ ↦ (if σ = s then (3 : ℝ) else 0) + (if σ = g then (1 : ℝ) else 0)
    let χ : Equiv.Perm (Fin 3) →* ℂˣ :=
      (Units.map (Int.castRingHom ℂ).toMonoidHom).comp Equiv.Perm.sign
    let Yχ : ℂ := ∑ σ : Equiv.Perm (Fin 3), (c σ : ℂ) * (χ σ : ℂ)
    let θχ : Equiv.Perm (Fin 3) → ℝ := fun σ ↦ Complex.arg (χ σ : ℂ)
    Fintype.card (Equiv.Perm (Fin 3)) = 6 ∧
      (∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a) ∧
      ¬ (Matrix.groupCirculant c).IsSymm ∧
      Yχ = (-2 : ℂ) ∧
      Yχ ≠ 0 ∧
      Complex.arg Yχ = Real.pi ∧
      θχ 1 = 0 ∧
      θχ s = Real.pi ∧
      IsEquilibriumPoint
        (phaseLagKuramotoField (Matrix.groupCirculant c) 1 (Complex.arg Yχ)) θχ ∧
      IsPhaseLagAnalyticalEquilibrium (Matrix.groupCirculant c) 1 (Complex.arg Yχ) θχ := by
  intro s g c χ Yχ θχ
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]; rfl
  have hnonab : ∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a :=
    ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩
  have hinv_ne_s : g⁻¹ ≠ s := by decide
  have hinv_ne_g : g⁻¹ ≠ g := by decide
  have hg_ne_s : g ≠ s := by decide
  have hnonsym : ¬ (Matrix.groupCirculant c).IsSymm := by
    rw [Matrix.isSymm_groupCirculant_iff, not_forall]
    refine ⟨g, ?_⟩; simp [c, hinv_ne_s, hinv_ne_g, hg_ne_s]
  have hχs : (χ s : ℂ) = -1 := by
    change ((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) : ℂ) = -1
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]; norm_num
  have hχg : (χ g : ℂ) = 1 := by
    change ((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) : ℤ) : ℂ) = 1
    rw [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]; norm_num
  have hY : Yχ = (-2 : ℂ) := by
    have hsplit : (fun σ : Equiv.Perm (Fin 3) ↦ (c σ : ℂ) * (χ σ : ℂ)) =
        fun σ ↦ (if σ = s then (3 : ℂ) * (χ s : ℂ) else 0) +
          (if σ = g then (χ g : ℂ) else 0) := by
      ext σ
      by_cases hσs : σ = s <;> by_cases hσg : σ = g <;> simp [c, hσs, hσg, hg_ne_s, hg_ne_s.symm]
    calc Yχ = ∑ σ : Equiv.Perm (Fin 3),
            ((if σ = s then (3 : ℂ) * (χ s : ℂ) else 0) +
              (if σ = g then (χ g : ℂ) else 0)) := by simp only [Yχ, hsplit]
      _ = (3 : ℂ) * (χ s : ℂ) + (χ g : ℂ) := by simp [Finset.sum_add_distrib]
      _ = (-2 : ℂ) := by rw [hχs, hχg]; norm_num
  have hY_ne : Yχ ≠ 0 := by rw [hY]; norm_num
  have hargY : Complex.arg Yχ = Real.pi := by
    rw [hY]; simpa using Complex.arg_ofReal_of_neg (by norm_num : (-2 : ℝ) < 0)
  refine ⟨hcard, hnonab, hnonsym, hY, hY_ne, hargY, by simp [θχ], by simp [θχ, hχs],
    isEquilibriumPoint_phaseLagKuramotoField_groupCirculant c 1 χ,
    isPhaseLagAnalyticalEquilibrium_groupCirculant c 1 χ⟩

/-- Order-`4` cyclic character `Multiplicative (Fin 4) →* ℂˣ` sending `Multiplicative.ofAdd k`
to `Complex.I ^ (k : ℕ)`. -/
def fin4QuadChar : Multiplicative (Fin 4) →* ℂˣ where
  toFun g := (⟨Complex.I, -Complex.I, by simp, by simp⟩ : ℂˣ) ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' g₁ g₂ := by
    let uI : ℂˣ := ⟨Complex.I, -Complex.I, by simp, by simp⟩
    have hpow4 : uI ^ 4 = 1 := by ext; simp [uI, pow_succ]
    have hmod (m : ℕ) : uI ^ (m % 4) = uI ^ m := by
      conv_rhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, hpow4, one_pow, one_mul]
    change uI ^ (g₁.toAdd + g₂.toAdd).val = uI ^ g₁.toAdd.val * uI ^ g₂.toAdd.val
    rw [Fin.val_add, hmod, pow_add]

/-- Pointwise complex value `(fin4QuadChar g : ℂ) = Complex.I ^ (Multiplicative.toAdd g).val`. -/
@[simp, grind =]
theorem fin4QuadChar_apply (g : Multiplicative (Fin 4)) :
    (fin4QuadChar g : ℂ) = Complex.I ^ (Multiplicative.toAdd g).val := by rfl

/-- Evaluation of `fin4QuadChar` on `Multiplicative.ofAdd k` for `k : Fin 4`. -/
theorem fin4QuadChar_ofAdd (k : Fin 4) :
    (fin4QuadChar (Multiplicative.ofAdd k) : ℂ) = Complex.I ^ k.val := by rfl

/-- Non-vacuity witness on `Multiplicative (Fin 4)` with generator `![0, 0, 1, 1]` and cyclic
character `fin4QuadChar`: cyclic reindexing recovers the non-symmetric `4 × 4` directed ring
matrix `Matrix.rowCirculant ![0, 0, 1, 1] = example1Matrix`, the eigenvalue `Y_χ = -(1 + I)` is
genuinely complex with `arg Y_χ = -(3 * π / 4)`, classical and analytical phase-lag Kuramoto
equilibria hold at nonzero coupling `ε = 1` both for `ϕ₀ = arg Y_χ` and for `ϕ = π / 4`, and
reindexing to `Fin 4` yields the `4`-oscillator equilibrium `example1Phases`. -/
theorem groupCirculant_fin4_complex_phaseLag_witness :
    let a : Fin 4 → ℝ := ![0, 0, 1, 1]
    let c : Multiplicative (Fin 4) → ℝ := fun g ↦ a (Multiplicative.toAdd g)
    let Yχ : ℂ := ∑ σ : Multiplicative (Fin 4), (c σ : ℂ) * (fin4QuadChar σ : ℂ)
    let θχ : Multiplicative (Fin 4) → ℝ := fun σ ↦ Complex.arg (fin4QuadChar σ : ℂ)
    let A₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.rowCirculant a
    let θ₀ : Fin 4 → ℝ := ![0, Real.pi / 2, Real.pi, -(Real.pi / 2)]
    Matrix.reindex Multiplicative.toAdd Multiplicative.toAdd (Matrix.groupCirculant c) = A₀ ∧
      A₀ = example1Matrix ∧
      ¬ (Matrix.groupCirculant c).IsSymm ∧
      Yχ = -(1 + Complex.I) ∧
      Yχ.im ≠ 0 ∧
      Complex.arg Yχ = -(3 * Real.pi / 4) ∧
      IsEquilibriumPoint
        (phaseLagKuramotoField (Matrix.groupCirculant c) 1 (Complex.arg Yχ)) θχ ∧
      IsPhaseLagAnalyticalEquilibrium (Matrix.groupCirculant c) 1 (Complex.arg Yχ) θχ ∧
      IsEquilibriumPoint (phaseLagKuramotoField (Matrix.groupCirculant c) 1 (Real.pi / 4)) θχ ∧
      IsPhaseLagAnalyticalEquilibrium (Matrix.groupCirculant c) 1 (Real.pi / 4) θχ ∧
      IsEquilibriumPoint (phaseLagKuramotoField A₀ 1 (Real.pi / 4)) θ₀ ∧
      IsPhaseLagAnalyticalEquilibrium A₀ 1 (Real.pi / 4) θ₀ := by
  intro a c Yχ θχ A₀ θ₀
  have hreidx :
      Matrix.reindex Multiplicative.toAdd Multiplicative.toAdd (Matrix.groupCirculant c) = A₀ :=
    Matrix.reindex_multiplicative_toAdd_groupCirculant a
  have hA₀_eq : A₀ = example1Matrix := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, a, example1Matrix_def]
  have hnonsym : ¬ (Matrix.groupCirculant c).IsSymm := by
    rw [Matrix.isSymm_groupCirculant_iff, not_forall]
    refine ⟨Multiplicative.ofAdd 1, ?_⟩
    have hinv : (Multiplicative.ofAdd (1 : Fin 4))⁻¹ = Multiplicative.ofAdd 3 := by decide
    simp [c, a, hinv]
  have hY : Yχ = -(1 + Complex.I) := by
    have hsum :
        (∑ σ : Multiplicative (Fin 4), (c σ : ℂ) * (fin4QuadChar σ : ℂ)) =
          ∑ k : Fin 4, (a k : ℂ) * Complex.I ^ k.val :=
      Fintype.sum_equiv Multiplicative.toAdd _ _ fun σ ↦ by simp [c, fin4QuadChar_apply]
    change (∑ σ : Multiplicative (Fin 4), (c σ : ℂ) * (fin4QuadChar σ : ℂ)) = -(1 + Complex.I)
    rw [hsum, Fin.sum_univ_four]; simp [a, pow_succ]; ring
  have harg_one_add_I : Complex.arg (1 + Complex.I) = Real.pi / 4 := by
    have hr : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hmem : Real.pi / 4 ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have harg_eq := Complex.arg_mul_cos_add_sin_mul_I hr hmem
    have hval : (Real.sqrt 2 : ℂ) *
        (Complex.cos ((Real.pi / 4 : ℝ) : ℂ) +
          Complex.sin ((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = 1 + Complex.I := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
      push_cast
      have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      calc (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * Complex.I)
          = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) / 2 +
              ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) / 2 * Complex.I := by ring
        _ = 1 + Complex.I := by rw [hsq]; norm_num
    rw [hval] at harg_eq; exact harg_eq
  have hargY : Complex.arg Yχ = -(3 * Real.pi / 4) := by
    rw [hY, Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simp), harg_one_add_I]; ring
  have harg_sub : ∃ k : ℤ, -(Real.pi / 4) + Complex.arg Yχ = k * Real.pi :=
    ⟨-1, by rw [hargY]; ring⟩
  have hvec_group :
      (Matrix.groupCirculant c).map Complex.ofReal *ᵥ phaseVec θχ = Yχ • phaseVec θχ :=
    realGroupCirculant_mulVec_phaseVec_arg_char c fin4QuadChar
  have hθ_eq : θ₀ = example1Phases := by ext k; fin_cases k <;> simp [θ₀, example1Phases_def]
  refine ⟨hreidx, hA₀_eq, hnonsym, hY, by rw [hY]; simp, hargY,
    isEquilibriumPoint_phaseLagKuramotoField_groupCirculant c 1 fin4QuadChar,
    isPhaseLagAnalyticalEquilibrium_groupCirculant c 1 fin4QuadChar,
    isEquilibriumPoint_phaseLagKuramotoField_of_arg_sub hvec_group harg_sub 1,
    isPhaseLagAnalyticalEquilibrium_of_arg_sub hvec_group harg_sub 1, ?_, ?_⟩
  · rw [hA₀_eq, hθ_eq]; exact example1_isEquilibriumPoint_phaseLag 1
  · rw [hA₀_eq, hθ_eq]; exact example1_isPhaseLagAnalyticalEquilibrium 1

end Papers.arxiv_2111_02568
