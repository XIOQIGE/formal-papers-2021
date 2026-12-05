module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn,
"Absolute compatibility and poincaré sphere", arXiv:2110.13108 (v1),
https://arxiv.org/abs/2110.13108. Original paper copyright (c) 2021 Anil Kumar Karn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2110_13108.MainCorollary

/-!
# Strict Unitaries, Strict Projections, and Absolute Compatibility in $\mathbb{M}_2$

This module formalizes the characterization of strict elements in $\mathbb{C}$, strict unitaries
and strict projections in $\mathbb{M}_2$, and Theorem 4.1 of `arXiv:2110.13108v1`.

## Main declarations

- `scalarOp`, `matEntry`, `ofMatEntries`, `opTwoEquivMatrixTwo`: explicit identification of
  $\mathcal{B}(\ell^2_2(\mathbb{C}))$ (`Hn ℂ 2 →L[ℂ] Hn ℂ 2`) with $\mathbb{M}_2 = M_2(\mathbb{C})$.
- `isStrict_top_complex_iff`, `isStrictUnitary_top_iff`: characterizations of strict elements in
  $\mathbb{C}$ and strict unitaries in $\mathbb{M}_2$.
- `IsRankOneProjectionTwo`, `isRankOneProjectionTwo_iff_entries`,
  `isStrictProjection_top_iff_entries`, `isStrictProjection_top_iff_isRankOneProjectionTwo`:
  characterizations of rank-one projections and strict projections in $\mathbb{M}_2$.
- `isStrict_and_isAbsolutelyCompatible_matrixTwo_iff`: Theorem 4.1, characterizing
  strict absolutely compatible pairs in $\mathbb{M}_2$ (which automatically lie in
  $[0, I_2]_{\mathbb{M}_2}$) as convex combinations $(1 - \lambda) P + \lambda Q$ and
  $(1 - \lambda) P + \lambda Q'$ of rank-one projections $P \notin \{Q, Q'\}$ with
  $0 < \lambda < 1$.

## Source correspondence

* `main.tex` (`arXiv:2110.13108v1`, Section 4, lines 259–267):
  * Line 259: `isStrict_top_complex_iff`, `isStrictUnitary_top_iff`,
    `isStrictProjection_top_iff_entries`, `isStrictProjection_top_iff_isRankOneProjectionTwo`.
  * Lines 260–267 (Theorem 4.1):
    `isStrict_and_isAbsolutelyCompatible_matrixTwo_iff`.

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace ComplexOrder NNReal Matrix Papers.arxiv_2110_13108

namespace Papers.arxiv_2110_13108

open VonNeumannAlgebra ContinuousLinearMap

section ComplexAndMatrixTwoEntries

/-- Scalar multiplication operator $w \mapsto z w$ on $\mathbb{C}$. -/
noncomputable def scalarOp (z : ℂ) : ℂ →L[ℂ] ℂ :=
  z • (1 : ℂ →L[ℂ] ℂ)

/-- Definitional unfolding of `scalarOp`. -/
theorem scalarOp_def (z : ℂ) : scalarOp z = z • (1 : ℂ →L[ℂ] ℂ) := by rfl

/-- Evaluation of `scalarOp z` on `w : ℂ`. -/
@[simp, grind =] theorem scalarOp_apply (z w : ℂ) : scalarOp z w = z * w := by rfl

/-- Every bounded `ℂ`-linear operator on `ℂ` has the form `scalarOp (T 1)`. -/
theorem eq_scalarOp (T : ℂ →L[ℂ] ℂ) : T = scalarOp (T 1) := by
  ext; simp [mul_comm]

@[simp] theorem scalarOp_inj {z w : ℂ} : scalarOp z = scalarOp w ↔ z = w :=
  ⟨fun h ↦ by simpa using congrArg (fun T ↦ T 1) h, fun h ↦ by rw [h]⟩

@[simp] theorem scalarOp_zero : scalarOp 0 = 0 := by ext; simp
@[simp] theorem scalarOp_one : scalarOp 1 = 1 := by ext; simp

@[simp] theorem scalarOp_add (z w : ℂ) : scalarOp (z + w) = scalarOp z + scalarOp w := by
  ext; simp

@[simp] theorem scalarOp_sub (z w : ℂ) : scalarOp (z - w) = scalarOp z - scalarOp w := by
  ext; simp

@[simp] theorem scalarOp_neg (z : ℂ) : scalarOp (-z) = -scalarOp z := by
  ext; simp

@[simp] theorem scalarOp_mul (z w : ℂ) : scalarOp (z * w) = scalarOp z * scalarOp w := by
  ext; simp

@[simp] theorem scalarOp_star (z : ℂ) : star (scalarOp z) = scalarOp (star z) := by
  ext; refine ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp [mul_comm]

theorem scalarOp_nonneg_iff {z : ℂ} : 0 ≤ scalarOp z ↔ ∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨fun ⟨hsa, hpos⟩ ↦ ?_, fun ⟨r, hr0, hzr⟩ ↦ ?_⟩
  · have hstar : star z = z := by
      have h1 : star (scalarOp z) = scalarOp z := hsa.star_eq
      rw [scalarOp_star, scalarOp_inj] at h1; exact h1
    have him : z.im = 0 := by
      have := congrArg Complex.im hstar; simp at this; linarith
    have hre : 0 ≤ z.re := by
      have h1 := hpos 1
      simpa [ContinuousLinearMap.reApplyInnerSelf, Complex.inner] using h1
    exact ⟨z.re, hre, Complex.ext rfl him⟩
  · subst hzr
    refine ⟨?_, fun w ↦ ?_⟩
    · rw [isSelfAdjoint_iff, scalarOp_star]; simp
    · simp only [ContinuousLinearMap.reApplyInnerSelf, scalarOp_apply, RCLike.re_to_complex,
        RCLike.inner_apply]
      have h1 : (w * (starRingEnd ℂ) ((r : ℂ) * w)).re = r * Complex.normSq w := by
        simp [Complex.normSq_apply]; ring
      rw [h1]; exact mul_nonneg hr0 (Complex.normSq_nonneg w)

theorem scalarOp_le_one_iff {r : ℝ} : scalarOp (r : ℂ) ≤ 1 ↔ r ≤ 1 := by
  rw [← sub_nonneg, ← scalarOp_one, ← show scalarOp (1 - r : ℝ) = scalarOp 1 - scalarOp r by
    rw [Complex.ofReal_sub, scalarOp_sub, Complex.ofReal_one], scalarOp_nonneg_iff]
  refine ⟨fun ⟨s, hs0, hsr⟩ ↦ ?_, fun hr1 ↦ ⟨1 - r, sub_nonneg.mpr hr1, rfl⟩⟩
  have h1 : 1 - r = s := Complex.ofReal_inj.mp hsr
  linarith

/-- On `ℂ`, the matrix von Neumann algebra `(⊤ : VonNeumannAlgebra ℂ).matrixVNA 2` equals
`⊤ = \mathcal{B}(\mathbb{C}^2)`. -/
theorem matrixVNA_top_eq_top :
    (⊤ : VonNeumannAlgebra ℂ).matrixVNA 2 = (⊤ : VonNeumannAlgebra (Hn ℂ 2)) := by
  ext T; simp [mem_matrixVNA_iff]

/-- **Section 4 (`main.tex` line 259).** Strict elements in $\mathbb{C}$ (as $\top \subseteq
\mathcal{B}(\mathbb{C})$) are precisely operators $z \in \mathbb{C}$ with $0 < \|z\| < 1$. -/
theorem isStrict_top_complex_iff (T : ℂ →L[ℂ] ℂ) :
    IsStrict (⊤ : VonNeumannAlgebra ℂ) T ↔ 0 < ‖T 1‖ ∧ ‖T 1‖ < 1 := by
  rw [isStrict_iff_ker_eq_bot (mem_top : T ∈ (⊤ : VonNeumannAlgebra ℂ))]
  have hT : T = scalarOp (T 1) := eq_scalarOp T
  have habs_sq : star T * T = scalarOp (‖T 1‖ : ℂ) * scalarOp (‖T 1‖ : ℂ) := by
    rw [hT, scalarOp_star, ← scalarOp_mul, ← scalarOp_mul]
    congr 1
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq,
      Complex.ofReal_mul]
    simp
  have habs : CFC.abs T = scalarOp (‖T 1‖ : ℂ) := by
    rw [CFC.abs]
    exact CFC.sqrt_unique habs_sq.symm
      (scalarOp_nonneg_iff.mpr ⟨‖T 1‖, norm_nonneg _, rfl⟩)
  rw [habs]
  have hle1 : scalarOp (‖T 1‖ : ℂ) ≤ 1 ↔ ‖T 1‖ ≤ 1 := scalarOp_le_one_iff
  have hker0 : T.ker = ⊥ ↔ 0 < ‖T 1‖ := by
    rw [Submodule.eq_bot_iff]
    refine ⟨fun h ↦ ?_, fun hpos v hv ↦ ?_⟩
    · by_contra hle; push Not at hle
      have hz : T 1 = 0 := norm_le_zero_iff.mp hle
      exact one_ne_zero (h 1 (by simp [hz]))
    · rw [hT] at hv
      exact (mul_eq_zero.mp (by simpa using hv)).resolve_left (norm_ne_zero_iff.mp hpos.ne')
  have hker1 : (1 - scalarOp (‖T 1‖ : ℂ)).ker = ⊥ ↔ ‖T 1‖ ≠ 1 := by
    rw [Submodule.eq_bot_iff]
    refine ⟨fun h heq ↦ one_ne_zero (h 1 (by simp [heq])), fun hne v hv ↦ ?_⟩
    have hsub : (1 - (‖T 1‖ : ℂ)) * v = 0 := by simpa [sub_mul] using hv
    have h0 : (1 : ℂ) - (‖T 1‖ : ℂ) ≠ 0 := fun h0 ↦
      hne (Complex.ofReal_inj.mp (sub_eq_zero.mp h0)).symm
    exact (mul_eq_zero.mp hsub).resolve_left h0
  rw [hle1, hker0, hker1]
  exact ⟨fun ⟨h1, h0, hne⟩ ↦ ⟨h0, lt_of_le_of_ne h1 hne⟩,
    fun ⟨h0, hlt⟩ ↦ ⟨hlt.le, h0, hlt.ne⟩⟩

/-- Scalar specialization of `isStrict_top_complex_iff`. -/
theorem isStrict_top_scalarOp_iff (z : ℂ) :
    IsStrict (⊤ : VonNeumannAlgebra ℂ) (scalarOp z) ↔ 0 < ‖z‖ ∧ ‖z‖ < 1 := by
  rw [isStrict_top_complex_iff]; simp

/-- Positive real scalars are strict in $\mathbb{C}$ iff $0 < r < 1$. -/
theorem isStrict_and_nonneg_top_complex_iff (T : ℂ →L[ℂ] ℂ) :
    (IsStrict (⊤ : VonNeumannAlgebra ℂ) T ∧ 0 ≤ T) ↔
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ T = scalarOp (r : ℂ) := by
  refine ⟨fun ⟨hst, h0⟩ ↦ ?_, fun ⟨r, hr0, hr1, hT⟩ ↦ ?_⟩
  · rw [eq_scalarOp T, scalarOp_nonneg_iff] at h0
    obtain ⟨r, hr0, hzr⟩ := h0
    have hT : T = scalarOp (r : ℂ) := by rw [eq_scalarOp T, hzr]
    rw [hT, isStrict_top_scalarOp_iff, Complex.norm_real, Real.norm_of_nonneg hr0] at hst
    exact ⟨r, hst.1, hst.2, hT⟩
  · subst hT
    refine ⟨?_, scalarOp_nonneg_iff.mpr ⟨r, hr0.le, rfl⟩⟩
    rw [isStrict_top_scalarOp_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact ⟨hr0, hr1⟩

/-- Complex `(i, j)` matrix entry of an operator on `Hn ℂ 2`. -/
noncomputable def matEntry (A : Hn ℂ 2 →L[ℂ] Hn ℂ 2) (i j : Fin 2) : ℂ :=
  (A.piLpEntry i j) 1

/-- Definitional unfolding of `matEntry`. -/
theorem matEntry_def (A : Hn ℂ 2 →L[ℂ] Hn ℂ 2) (i j : Fin 2) :
    matEntry A i j = (A.piLpEntry i j) 1 := by rfl

@[simp] theorem matEntry_zero (i j : Fin 2) :
    matEntry (0 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) i j = 0 := by simp [matEntry_def]

@[simp] theorem matEntry_one (i j : Fin 2) :
    matEntry (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) i j = if i = j then 1 else 0 := by
  rw [matEntry_def, piLpEntry_one]; split_ifs <;> simp

@[simp] theorem matEntry_add (A B : Hn ℂ 2 →L[ℂ] Hn ℂ 2) (i j : Fin 2) :
    matEntry (A + B) i j = matEntry A i j + matEntry B i j := by simp [matEntry_def]

@[simp] theorem matEntry_sub (A B : Hn ℂ 2 →L[ℂ] Hn ℂ 2) (i j : Fin 2) :
    matEntry (A - B) i j = matEntry A i j - matEntry B i j := by simp [matEntry_def]

@[simp] theorem matEntry_neg (A : Hn ℂ 2 →L[ℂ] Hn ℂ 2) (i j : Fin 2) :
    matEntry (-A) i j = -matEntry A i j := by simp [matEntry_def]

@[simp] theorem matEntry_star (A : Hn ℂ 2 →L[ℂ] Hn ℂ 2) (i j : Fin 2) :
    matEntry (star A) i j = star (matEntry A j i) := by
  rw [matEntry_def, piLpEntry_star, eq_scalarOp (A.piLpEntry j i), scalarOp_star,
    scalarOp_apply, mul_one, matEntry_def]

/-- Construct an operator on `Hn ℂ 2` from four complex matrix entries. -/
noncomputable def ofMatEntries (a b c d : ℂ) : Hn ℂ 2 →L[ℂ] Hn ℂ 2 :=
  mkMatrixTwo (scalarOp a) (scalarOp b) (scalarOp c) (scalarOp d)

/-- Definitional unfolding of `ofMatEntries`. -/
theorem ofMatEntries_def (a b c d : ℂ) :
    ofMatEntries a b c d =
      mkMatrixTwo (scalarOp a) (scalarOp b) (scalarOp c) (scalarOp d) := by rfl

@[simp, grind =] theorem ofMatEntries_apply_zero (a b c d : ℂ) (w : Hn ℂ 2) :
    ofMatEntries a b c d w 0 = a * w 0 + b * w 1 := by simp [ofMatEntries_def]

@[simp, grind =] theorem ofMatEntries_apply_one (a b c d : ℂ) (w : Hn ℂ 2) :
    ofMatEntries a b c d w 1 = c * w 0 + d * w 1 := by simp [ofMatEntries_def]

@[simp, grind =] theorem matEntry_ofMatEntries_00 (a b c d : ℂ) :
    matEntry (ofMatEntries a b c d) 0 0 = a := by simp [matEntry_def, ofMatEntries_def]

@[simp, grind =] theorem matEntry_ofMatEntries_01 (a b c d : ℂ) :
    matEntry (ofMatEntries a b c d) 0 1 = b := by simp [matEntry_def, ofMatEntries_def]

@[simp, grind =] theorem matEntry_ofMatEntries_10 (a b c d : ℂ) :
    matEntry (ofMatEntries a b c d) 1 0 = c := by simp [matEntry_def, ofMatEntries_def]

@[simp, grind =] theorem matEntry_ofMatEntries_11 (a b c d : ℂ) :
    matEntry (ofMatEntries a b c d) 1 1 = d := by simp [matEntry_def, ofMatEntries_def]

theorem eq_ofMatEntries (A : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    A = ofMatEntries (matEntry A 0 0) (matEntry A 0 1) (matEntry A 1 0) (matEntry A 1 1) := by
  rw [ofMatEntries_def]
  conv_lhs => rw [eq_mkMatrixTwo_piLpEntry A]
  rw [eq_scalarOp (A.piLpEntry 0 0), eq_scalarOp (A.piLpEntry 0 1),
    eq_scalarOp (A.piLpEntry 1 0), eq_scalarOp (A.piLpEntry 1 1)]
  rfl

@[simp] theorem ofMatEntries_inj {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ} :
    ofMatEntries a₁ b₁ c₁ d₁ = ofMatEntries a₂ b₂ c₂ d₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  simp [ofMatEntries_def]

@[simp] theorem ofMatEntries_zero : ofMatEntries 0 0 0 0 = 0 := by simp [ofMatEntries_def]
@[simp] theorem ofMatEntries_one : ofMatEntries 1 0 0 1 = 1 := by simp [ofMatEntries_def]

@[simp] theorem ofMatEntries_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    ofMatEntries (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) =
      ofMatEntries a₁ b₁ c₁ d₁ + ofMatEntries a₂ b₂ c₂ d₂ := by
  simp [ofMatEntries_def]

@[simp] theorem ofMatEntries_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    ofMatEntries (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) =
      ofMatEntries a₁ b₁ c₁ d₁ - ofMatEntries a₂ b₂ c₂ d₂ := by
  simp [ofMatEntries_def]

@[simp] theorem ofMatEntries_smul (z a b c d : ℂ) :
    z • ofMatEntries a b c d = ofMatEntries (z * a) (z * b) (z * c) (z * d) := by
  ext w i; fin_cases i <;> simp [mul_add, mul_assoc]

@[simp] theorem ofMatEntries_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    ofMatEntries a₁ b₁ c₁ d₁ * ofMatEntries a₂ b₂ c₂ d₂ =
      ofMatEntries (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  simp [ofMatEntries_def]

@[simp] theorem ofMatEntries_star (a b c d : ℂ) :
    star (ofMatEntries a b c d) = ofMatEntries (star a) (star c) (star b) (star d) := by
  simp [ofMatEntries_def]

theorem pivotalProjZero_eq_ofMatEntries :
    (pivotalProjZero : Hn ℂ 2 →L[ℂ] Hn ℂ 2) = ofMatEntries 0 0 0 1 := by
  simp [pivotalProjZero_def, ofMatEntries_def]

theorem pivotalProjOne_eq_ofMatEntries :
    (pivotalProjOne : Hn ℂ 2 →L[ℂ] Hn ℂ 2) = ofMatEntries 1 0 0 0 := by
  simp [pivotalProjOne_def, ofMatEntries_def]

/-- Unital `⋆`-algebra equivalence
$\mathbb{M}_2 = \mathcal{B}(\ell^2_2(\mathbb{C})) \simeq_{\star a} M_2(\mathbb{C})$. -/
noncomputable def opTwoEquivMatrixTwo :
    (Hn ℂ 2 →L[ℂ] Hn ℂ 2) ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun A := Matrix.of fun i j ↦ matEntry A i j
  invFun M := ofMatEntries (M 0 0) (M 0 1) (M 1 0) (M 1 1)
  left_inv A := (eq_ofMatEntries A).symm
  right_inv M := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := by
    have hAB : A * B = ofMatEntries
        (matEntry A 0 0 * matEntry B 0 0 + matEntry A 0 1 * matEntry B 1 0)
        (matEntry A 0 0 * matEntry B 0 1 + matEntry A 0 1 * matEntry B 1 1)
        (matEntry A 1 0 * matEntry B 0 0 + matEntry A 1 1 * matEntry B 1 0)
        (matEntry A 1 0 * matEntry B 0 1 + matEntry A 1 1 * matEntry B 1 1) := by
      conv_lhs => rw [eq_ofMatEntries A, eq_ofMatEntries B, ofMatEntries_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hAB, Matrix.mul_apply, Fin.sum_univ_two]
  map_add' A B := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' z A := by ext i j; fin_cases i <;> fin_cases j <;> simp [matEntry_def]
  map_star' A := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

@[simp, grind =] theorem opTwoEquivMatrixTwo_apply (A : Hn ℂ 2 →L[ℂ] Hn ℂ 2) (i j : Fin 2) :
    opTwoEquivMatrixTwo A i j = matEntry A i j := by rfl

@[simp, grind =] theorem opTwoEquivMatrixTwo_symm_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    opTwoEquivMatrixTwo.symm M = ofMatEntries (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by rfl

theorem det_opTwoEquivMatrixTwo (A : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    Matrix.det (opTwoEquivMatrixTwo A) =
      matEntry A 0 0 * matEntry A 1 1 - matEntry A 0 1 * matEntry A 1 0 := by
  simp [Matrix.det_fin_two]

theorem trace_opTwoEquivMatrixTwo (A : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    Matrix.trace (opTwoEquivMatrixTwo A) = matEntry A 0 0 + matEntry A 1 1 := by
  simp [Matrix.trace, Fin.sum_univ_two]

end ComplexAndMatrixTwoEntries

section StrictProjectionsMatrixTwo

/-- **Section 4 (`main.tex` line 259).** A unitary $U \in \mathbb{M}_2$ is strict iff all four of
its complex entries satisfy $0 < \|z_{ij}\| < 1$. -/
theorem isStrictUnitary_top_iff (U : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    IsStrictUnitary (⊤ : VonNeumannAlgebra ℂ) U ↔
      star U * U = 1 ∧ U * star U = 1 ∧
        ∀ i j : Fin 2, 0 < ‖matEntry U i j‖ ∧ ‖matEntry U i j‖ < 1 := by
  rw [isStrictUnitary_iff]
  have hmem : U ∈ (⊤ : VonNeumannAlgebra ℂ).matrixVNA 2 := by
    rw [matrixVNA_top_eq_top]; exact mem_top
  simp only [hmem, true_and, isStrict_top_complex_iff, matEntry_def]
  refine ⟨fun ⟨h1, h2, h00, h01, h10, h11⟩ ↦ ⟨h1, h2, fun i j ↦ ?_⟩,
    fun ⟨h1, h2, h⟩ ↦ ⟨h1, h2, h 0 0, h 0 1, h 1 0, h 1 1⟩⟩
  fin_cases i <;> fin_cases j <;> assumption

/-- A projection $P \in \mathbb{M}_2$ is **rank-one** if $P$ is a $*$-projection and
$\dim_{\mathbb{C}} \mathrm{ran}(P) = 1$. -/
def IsRankOneProjectionTwo (P : Hn ℂ 2 →L[ℂ] Hn ℂ 2) : Prop :=
  IsStarProjection P ∧ Module.finrank ℂ (LinearMap.range (P : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2)) = 1

/-- Definitional unfolding of `IsRankOneProjectionTwo`. -/
theorem isRankOneProjectionTwo_def (P : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    IsRankOneProjectionTwo P =
      (IsStarProjection P ∧
        Module.finrank ℂ (LinearMap.range (P : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2)) = 1) := by rfl

/-- Characterization of `IsRankOneProjectionTwo`. -/
@[simp, grind =] theorem isRankOneProjectionTwo_iff {P : Hn ℂ 2 →L[ℂ] Hn ℂ 2} :
    IsRankOneProjectionTwo P ↔
      IsStarProjection P ∧
        Module.finrank ℂ (LinearMap.range (P : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2)) = 1 := Iff.rfl

/-- Underlying `*`-projection property of a rank-one projection in $\mathbb{M}_2$. -/
theorem IsRankOneProjectionTwo.isStarProjection {P : Hn ℂ 2 →L[ℂ] Hn ℂ 2}
    (hP : IsRankOneProjectionTwo P) : IsStarProjection P := hP.1

/-- Range dimension $\dim_{\mathbb{C}} \mathrm{ran}(P) = 1$ of a rank-one projection. -/
theorem IsRankOneProjectionTwo.finrank_range {P : Hn ℂ 2 →L[ℂ] Hn ℂ 2}
    (hP : IsRankOneProjectionTwo P) :
    Module.finrank ℂ (LinearMap.range (P : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2)) = 1 := hP.2

private lemma finrank_hn_two : Module.finrank ℂ (Hn ℂ 2) = 2 :=
  finrank_euclideanSpace_fin

/-- Orthogonal complement $I_2 - P$ of a rank-one projection in $\mathbb{M}_2$ is rank-one. -/
theorem IsRankOneProjectionTwo.one_sub {P : Hn ℂ 2 →L[ℂ] Hn ℂ 2}
    (hP : IsRankOneProjectionTwo P) : IsRankOneProjectionTwo (1 - P) := by
  refine ⟨hP.1.one_sub, ?_⟩
  have hker :
      LinearMap.range ((1 - P : Hn ℂ 2 →L[ℂ] Hn ℂ 2) : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2) =
      LinearMap.ker (P : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2) := by
    ext v
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, sub_apply, LinearMap.mem_ker]
    refine ⟨?_, fun hv ↦ ⟨v, by simp [hv]⟩⟩
    rintro ⟨w, rfl⟩
    have hP2 : P (P w) = P w :=
      congrArg (fun T : Hn ℂ 2 →L[ℂ] Hn ℂ 2 ↦ T w) hP.1.isIdempotentElem.eq
    rw [map_sub]
    have h1w : (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) w = w := rfl
    rw [h1w, hP2, sub_self]
  rw [hker]
  have hrk := LinearMap.finrank_range_add_finrank_ker (P : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2)
  rw [hP.2, finrank_hn_two] at hrk
  omega

/-- Conjugating a rank-one projection in $\mathbb{M}_2$ by a unitary preserves rank-one. -/
theorem IsRankOneProjectionTwo.conj {P : Hn ℂ 2 →L[ℂ] Hn ℂ 2}
    (hP : IsRankOneProjectionTwo P) (W : Hn ℂ 2 ≃ₗᵢ[ℂ] Hn ℂ 2) :
    IsRankOneProjectionTwo (W.conjStarAlgEquiv P) := by
  have hrange : LinearMap.range ((W.conjStarAlgEquiv P : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
      Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2) =
      Submodule.map W.toLinearEquiv.toLinearMap
        (LinearMap.range (P : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2)) := by
    ext v
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, Submodule.mem_map]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨P (W.symm x), ⟨W.symm x, rfl⟩, hx⟩,
      fun ⟨_, ⟨y, rfl⟩, hy⟩ ↦ ⟨W y, by simpa using hy⟩⟩
  refine ⟨hP.1.map W.conjStarAlgEquiv, ?_⟩
  rw [hrange, LinearEquiv.finrank_map_eq, hP.2]

/-- A projection $P \in \mathbb{M}_2$ is rank-one iff $P \ne 0$ and $P \ne I_2$. -/
theorem isRankOneProjectionTwo_iff_ne_zero_ne_one {P : Hn ℂ 2 →L[ℂ] Hn ℂ 2}
    (hP : IsStarProjection P) :
    IsRankOneProjectionTwo P ↔ P ≠ 0 ∧ P ≠ 1 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (P : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2)
  rw [finrank_hn_two] at hrk
  refine ⟨fun ⟨_, hr1⟩ ↦ ⟨fun h0 ↦ by
    have hbot : LinearMap.range (P : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2) = ⊥ :=
      LinearMap.range_eq_bot.mpr (by rw [h0]; rfl)
    rw [hbot, finrank_bot] at hr1
    exact one_ne_zero hr1.symm, fun h1 ↦ by
    have : LinearMap.range (P : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2) = ⊤ :=
      LinearMap.range_eq_top.mpr fun v ↦ ⟨v, by rw [h1]; rfl⟩
    rw [this, finrank_top, finrank_hn_two] at hr1; omega⟩, fun ⟨h0, h1⟩ ↦ ⟨hP, ?_⟩⟩
  have hpos : 0 < Module.finrank ℂ (LinearMap.range (P : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2)) := by
    by_contra hle; push Not at hle
    have hbot := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hle)
    apply h0; ext v
    have hv : P v ∈ LinearMap.range (P : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2) := ⟨v, rfl⟩
    rw [hbot, Submodule.mem_bot] at hv
    change (P v).ofLp _ = ((0 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) v).ofLp _
    rw [hv]; rfl
  have hlt : Module.finrank ℂ (LinearMap.range (P : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2)) < 2 := by
    by_contra hge; push Not at hge
    have htop : LinearMap.range (P : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_hn_two]; omega)
    apply h1; ext v
    obtain ⟨w, hw⟩ : v ∈ LinearMap.range (P : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2) := by rw [htop]; trivial
    have hP2 : P (P w) = P w := congrArg (fun T : Hn ℂ 2 →L[ℂ] Hn ℂ 2 ↦ T w) hP.isIdempotentElem.eq
    have hw' : P w = v := hw
    have hPv : P v = v := by rw [← hw', hP2]
    change (P v).ofLp _ = ((1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) v).ofLp _
    rw [hPv]; rfl
  omega

/-- **Entry parameterization of rank-one projections in $\mathbb{M}_2$ (`main.tex` line 269).**
$P \in \mathbb{M}_2$ is a rank-one projection iff
$P = \begin{bmatrix} a & \alpha \\ \bar{\alpha} & 1 - a \end{bmatrix}$ for some $a \in [0, 1]$ and
$\alpha \in \mathbb{C}$ with $|\alpha|^2 = a (1 - a)$. -/
theorem isRankOneProjectionTwo_iff_entries (P : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    IsRankOneProjectionTwo P ↔
      ∃ (a : ℝ) (α : ℂ), 0 ≤ a ∧ a ≤ 1 ∧ Complex.normSq α = a * (1 - a) ∧
        P = ofMatEntries (a : ℂ) α (star α) ((1 - a : ℝ) : ℂ) := by
  refine ⟨fun hP ↦ ?_, fun ⟨a, α, ha0, ha1, hnorm, hP⟩ ↦ ?_⟩
  · have hstar : star P = P := hP.1.isSelfAdjoint.star_eq
    have hidem : P * P = P := hP.1.isIdempotentElem.eq
    conv_lhs at hstar => rw [eq_ofMatEntries P]
    conv_rhs at hstar => rw [eq_ofMatEntries P]
    rw [ofMatEntries_star, ofMatEntries_inj] at hstar
    obtain ⟨hs00, hs01, hs10, hs11⟩ := hstar
    have ha_im : (matEntry P 0 0).im = 0 := by
      have := congrArg Complex.im hs00; simp at this; linarith
    have hd_im : (matEntry P 1 1).im = 0 := by
      have := congrArg Complex.im hs11; simp at this; linarith
    set a := (matEntry P 0 0).re
    set d := (matEntry P 1 1).re
    set α := matEntry P 0 1
    have h00_eq : matEntry P 0 0 = (a : ℂ) := Complex.ext rfl ha_im
    have h11_eq : matEntry P 1 1 = (d : ℂ) := Complex.ext rfl hd_im
    have hP_mat : P = ofMatEntries (a : ℂ) α (star α) (d : ℂ) := by
      conv_lhs => rw [eq_ofMatEntries P]
      rw [h00_eq, h11_eq, ← hs10]
    rw [hP_mat, ofMatEntries_mul, ofMatEntries_inj] at hidem
    obtain ⟨hm00, hm01, _, hm11⟩ := hidem
    have hm00_r : a * a + Complex.normSq α = a := by
      simpa [Complex.normSq_apply, sq] using congrArg Complex.re hm00
    have hm11_r : Complex.normSq α + d * d = d := by
      simpa [Complex.normSq_apply, sq] using congrArg Complex.re hm11
    have had_sum : a + d = 1 := by
      obtain ⟨hne0, hne1⟩ := (isRankOneProjectionTwo_iff_ne_zero_ne_one hP.1).mp hP
      by_cases hα : α = 0
      · rw [hα, Complex.normSq_zero, add_zero] at hm00_r
        rw [hα, Complex.normSq_zero, zero_add] at hm11_r
        have ha_idem : a = 0 ∨ a = 1 := by
          have : a * (a - 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (sub_eq_zero.mp h1)
        have hd_idem : d = 0 ∨ d = 1 := by
          have : d * (d - 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (sub_eq_zero.mp h1)
        rcases ha_idem with ha0' | ha1' <;> rcases hd_idem with hd0' | hd1'
        · exfalso; apply hne0; simp [hP_mat, hα, ha0', hd0']
        · linarith
        · linarith
        · exfalso; apply hne1; simp [hP_mat, hα, ha1', hd1']
      · have h1 : α * ((a : ℂ) + (d : ℂ) - 1) = 0 := by linear_combination hm01
        have h2 : (a : ℂ) + (d : ℂ) - 1 = 0 := (mul_eq_zero.mp h1).resolve_left hα
        exact Complex.ofReal_inj.mp (by simpa [sub_eq_zero] using h2)
    have hd1a : d = 1 - a := eq_sub_of_add_eq' had_sum
    refine ⟨a, α, by nlinarith [Complex.normSq_nonneg α], by nlinarith [Complex.normSq_nonneg α],
      by linarith, ?_⟩
    rw [hP_mat, hd1a]
  · subst hP
    have hsa_p : IsSelfAdjoint (ofMatEntries (a : ℂ) α (star α) ((1 - a : ℝ) : ℂ)) := by
      rw [isSelfAdjoint_iff, ofMatEntries_star, ofMatEntries_inj]; simp
    have hid_p : IsIdempotentElem (ofMatEntries (a : ℂ) α (star α) ((1 - a : ℝ) : ℂ)) := by
      rw [isIdempotentElem_iff, ofMatEntries_mul, ofMatEntries_inj]
      have hαc : α * star α = ((a * (1 - a) : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj, hnorm]
      have hcα : star α * α = ((a * (1 - a) : ℝ) : ℂ) := by rw [mul_comm, hαc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hαc, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_inj]; ring
      · apply Complex.ext <;> simp <;> ring
      · apply Complex.ext <;> simp <;> ring
      · rw [hcα, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_inj]; ring
    have hproj : IsStarProjection
        (ofMatEntries (a : ℂ) α (star α) ((1 - a : ℝ) : ℂ)) :=
      { isSelfAdjoint := hsa_p, isIdempotentElem := hid_p }
    rw [isRankOneProjectionTwo_iff_ne_zero_ne_one hproj]
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · rw [← ofMatEntries_zero, ofMatEntries_inj] at h0
      linarith [Complex.ofReal_inj.mp h0.1, Complex.ofReal_inj.mp h0.2.2.2]
    · rw [← ofMatEntries_one, ofMatEntries_inj] at h1
      linarith [Complex.ofReal_inj.mp h1.1, Complex.ofReal_inj.mp h1.2.2.2]

/-- **Section 4 (`main.tex` line 259).** Strict projections in $\mathbb{M}_2$ are precisely
matrices $\begin{bmatrix} a & \alpha \\ \bar{\alpha} & 1 - a \end{bmatrix}$ with $0 < a < 1$ and
$|\alpha|^2 = a(1 - a)$. -/
theorem isStrictProjection_top_iff_entries (P : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    IsStrictProjection (⊤ : VonNeumannAlgebra ℂ) P ↔
      ∃ (a : ℝ) (α : ℂ), 0 < a ∧ a < 1 ∧ Complex.normSq α = a * (1 - a) ∧
        P = ofMatEntries (a : ℂ) α (star α) ((1 - a : ℝ) : ℂ) := by
  refine ⟨fun hP ↦ ?_, fun ⟨a, α, ha0, ha1, hnorm, hP⟩ ↦ ?_⟩
  · have hP_rk : IsRankOneProjectionTwo P := by
      rw [isRankOneProjectionTwo_iff_ne_zero_ne_one hP.isStarProjection]
      refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
      · have hs := hP.isStrict_piLpEntry_00
        rw [h0, piLpEntry_zero, isStrict_top_complex_iff] at hs; simp at hs
      · have hs := hP.isStrict_piLpEntry_00
        rw [h1, piLpEntry_one] at hs
        simp only [↓reduceIte, isStrict_top_complex_iff] at hs
        simp at hs
    obtain ⟨a, α, ha0, ha1, hnorm, hP_eq⟩ := (isRankOneProjectionTwo_iff_entries P).mp hP_rk
    have hs0 := hP.isStrict_piLpEntry_00
    rw [hP_eq, ofMatEntries_def, piLpEntry_mkMatrixTwo_00, isStrict_top_scalarOp_iff,
      Complex.norm_real] at hs0
    refine ⟨a, α, lt_of_le_of_ne ha0 (abs_pos.mp hs0.1).symm,
      lt_of_le_of_ne ha1 fun heq ↦ ?_, hnorm, hP_eq⟩
    rw [heq, norm_one] at hs0; exact lt_irrefl 1 hs0.2
  · subst hP
    have hP_rk : IsRankOneProjectionTwo (ofMatEntries (a : ℂ) α (star α) ((1 - a : ℝ) : ℂ)) :=
      (isRankOneProjectionTwo_iff_entries _).mpr ⟨a, α, ha0.le, ha1.le, hnorm, rfl⟩
    rw [isStrictProjection_iff]
    refine ⟨by rw [matrixVNA_top_eq_top]; exact mem_top, hP_rk.1, ?_, ?_⟩
    · rw [ofMatEntries_def, piLpEntry_mkMatrixTwo_00, isStrict_top_scalarOp_iff,
        Complex.norm_real, Real.norm_of_nonneg ha0.le]
      exact ⟨ha0, ha1⟩
    · simp only [ofMatEntries_def, piLpEntry_mkMatrixTwo_00, piLpEntry_mkMatrixTwo_11]
      rw [← scalarOp_add, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, scalarOp_one]

/-- **Section 4 (`main.tex` line 259).** Strict projections in $\mathbb{M}_2$ are precisely rank-one
projections other than the pivotal projections $P_0$ and $P_1$. -/
theorem isStrictProjection_top_iff_isRankOneProjectionTwo (P : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    IsStrictProjection (⊤ : VonNeumannAlgebra ℂ) P ↔
      IsRankOneProjectionTwo P ∧ P ≠ pivotalProjZero ∧ P ≠ pivotalProjOne := by
  rw [isStrictProjection_top_iff_entries, isRankOneProjectionTwo_iff_entries]
  refine ⟨fun ⟨a, α, ha0, ha1, hnorm, hP⟩ ↦ ?_,
    fun ⟨⟨a, α, ha0, ha1, hnorm, hP⟩, hne0, hne1⟩ ↦ ?_⟩
  · refine ⟨⟨a, α, ha0.le, ha1.le, hnorm, hP⟩, fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · rw [hP, pivotalProjZero_eq_ofMatEntries, ofMatEntries_inj] at h0
      linarith [Complex.ofReal_inj.mp h0.1]
    · rw [hP, pivotalProjOne_eq_ofMatEntries, ofMatEntries_inj] at h1
      linarith [Complex.ofReal_inj.mp h1.1]
  · refine ⟨a, α, lt_of_le_of_ne ha0 fun heq ↦ hne0 ?_,
      lt_of_le_of_ne ha1 fun heq ↦ hne1 ?_, hnorm, hP⟩
    · subst heq
      have hα0 : α = 0 := Complex.normSq_eq_zero.mp (by simp [hnorm])
      simp [hP, hα0, pivotalProjZero_eq_ofMatEntries]
    · subst heq
      have hα0 : α = 0 := Complex.normSq_eq_zero.mp (by simp [hnorm])
      simp [hP, hα0, pivotalProjOne_eq_ofMatEntries]

private noncomputable def unitaryEquivOfEntries {u₁ u₂ u₃ u₄ : ℂ}
    (h11 : star u₁ * u₁ + star u₃ * u₃ = 1) (h12 : star u₁ * u₂ + star u₃ * u₄ = 0)
    (h22 : star u₂ * u₂ + star u₄ * u₄ = 1)
    (hr11 : u₁ * star u₁ + u₂ * star u₂ = 1) (hr12 : u₁ * star u₃ + u₂ * star u₄ = 0)
    (hr22 : u₃ * star u₃ + u₄ * star u₄ = 1) :
    Hn ℂ 2 ≃ₗᵢ[ℂ] Hn ℂ 2 :=
  let U := ofMatEntries u₁ u₂ u₃ u₄
  have hUl : star U * U = 1 := by
    dsimp only [U]
    rw [ofMatEntries_star, ofMatEntries_mul, ← ofMatEntries_one, ofMatEntries_inj]
    exact ⟨h11, h12, by simpa [star_add, star_mul] using congrArg star h12, h22⟩
  have hUr : U * star U = 1 := by
    dsimp only [U]
    rw [ofMatEntries_star, ofMatEntries_mul, ← ofMatEntries_one, ofMatEntries_inj]
    exact ⟨hr11, hr12, by simpa [star_add, star_mul] using congrArg star hr12, hr22⟩
  { toLinearEquiv :=
      { toFun := U
        invFun := (star U : Hn ℂ 2 →L[ℂ] Hn ℂ 2)
        map_add' := map_add U
        map_smul' := map_smul U
        left_inv v := by
          have h1 : (star U * U) v = v := by rw [hUl]; rfl
          exact h1
        right_inv v := by
          have h1 : (U * star U) v = v := by rw [hUr]; rfl
          exact h1 }
    norm_map' v := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      have hadj : ⟪U v, U v⟫_ℂ = ⟪(star U * U) v, v⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
          ContinuousLinearMap.adjoint_inner_left]
      have h1 : (star U * U) v = v := by rw [hUl]; rfl
      have h2 : ⟪U v, U v⟫_ℂ = ⟪v, v⟫_ℂ := hadj.trans (congrArg (fun x ↦ ⟪x, v⟫_ℂ) h1)
      exact congrArg RCLike.re h2 }

private lemma unitaryEquivOfEntries_conjStarAlgEquiv {u₁ u₂ u₃ u₄ : ℂ}
    (h11 : star u₁ * u₁ + star u₃ * u₃ = 1) (h12 : star u₁ * u₂ + star u₃ * u₄ = 0)
    (h22 : star u₂ * u₂ + star u₄ * u₄ = 1)
    (hr11 : u₁ * star u₁ + u₂ * star u₂ = 1) (hr12 : u₁ * star u₃ + u₂ * star u₄ = 0)
    (hr22 : u₃ * star u₃ + u₄ * star u₄ = 1)
    (P : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    (unitaryEquivOfEntries h11 h12 h22 hr11 hr12 hr22).conjStarAlgEquiv P =
      ofMatEntries u₁ u₂ u₃ u₄ * P * star (ofMatEntries u₁ u₂ u₃ u₄) := by
  ext w i
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  have h1 : (unitaryEquivOfEntries h11 h12 h22 hr11 hr12 hr22).symm w =
      star (ofMatEntries u₁ u₂ u₃ u₄) w := rfl
  have h2 : ∀ x : Hn ℂ 2,
      unitaryEquivOfEntries h11 h12 h22 hr11 hr12 hr22 x = ofMatEntries u₁ u₂ u₃ u₄ x :=
    fun _ ↦ rfl
  rw [h1, h2]; rfl

/-- Every rank-one projection $P \in \mathbb{M}_2$ is unitarily conjugate to $P_0$. -/
theorem IsRankOneProjectionTwo.exists_unitary_conj_eq_pivotalProjZero
    {P : Hn ℂ 2 →L[ℂ] Hn ℂ 2} (hP : IsRankOneProjectionTwo P) :
    ∃ W : Hn ℂ 2 ≃ₗᵢ[ℂ] Hn ℂ 2, W.conjStarAlgEquiv P = pivotalProjZero := by
  obtain ⟨a, α, _, ha1, hnorm, hP_eq⟩ := (isRankOneProjectionTwo_iff_entries P).mp hP
  by_cases ha_eq1 : a = 1
  · subst ha_eq1
    have hα0 : α = 0 := Complex.normSq_eq_zero.mp (by simp [hnorm])
    let W := unitaryEquivOfEntries (u₁ := 0) (u₂ := 1) (u₃ := 1) (u₄ := 0)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    refine ⟨W, ?_⟩
    rw [unitaryEquivOfEntries_conjStarAlgEquiv, hP_eq, hα0]
    simp [pivotalProjZero_eq_ofMatEntries]
  · have h1a_pos : 0 < 1 - a := sub_pos.mpr (lt_of_le_of_ne ha1 ha_eq1)
    set s := Real.sqrt (1 - a)
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1a_pos).ne'
    have hs_sq : (s : ℂ) ^ 2 = ((1 - a : ℝ) : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt h1a_pos.le]
    have hα_conj : α * star α = ((a * (1 - a) : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, hnorm]
    let u₁ : ℂ := (s : ℂ)
    let u₂ : ℂ := -α / (s : ℂ)
    let u₃ : ℂ := star α / (s : ℂ)
    have h11 : star u₁ * u₁ + star u₃ * u₃ = 1 := by
      dsimp only [u₁, u₃]
      simp only [star_div₀, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
      field_simp [hs_ne]
      have h4 : (s : ℂ) ^ 4 = ((s : ℂ) ^ 2) ^ 2 := by ring
      have ha1' : α * (starRingEnd ℂ) α = α * star α := rfl
      rw [h4, ha1', hs_sq, hα_conj, ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_inj]
      ring
    have h12 : star u₁ * u₂ + star u₃ * u₁ = 0 := by
      dsimp only [u₁, u₂, u₃]
      simp only [star_div₀, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
      field_simp [hs_ne]; ring
    have h22 : star u₂ * u₂ + star u₁ * u₁ = 1 := by
      dsimp only [u₁, u₂]
      simp only [star_div₀, star_neg, Complex.star_def, Complex.conj_ofReal]
      field_simp [hs_ne]
      have h4 : (s : ℂ) ^ 4 = ((s : ℂ) ^ 2) ^ 2 := by ring
      have ha1' : (starRingEnd ℂ) α * α = α * star α := mul_comm (star α) α
      rw [h4, ha1', hα_conj, hs_sq, ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_inj]
      ring
    have hr11 : u₁ * star u₁ + u₂ * star u₂ = 1 := by
      calc u₁ * star u₁ + u₂ * star u₂
          = star u₂ * u₂ + star u₁ * u₁ := by ring
        _ = 1 := h22
    have hr12 : u₁ * star u₃ + u₂ * star u₁ = 0 := by
      calc u₁ * star u₃ + u₂ * star u₁
          = star u₁ * u₂ + star u₃ * u₁ := by ring
        _ = 0 := h12
    have hr22 : u₃ * star u₃ + u₁ * star u₁ = 1 := by
      calc u₃ * star u₃ + u₁ * star u₁
          = star u₁ * u₁ + star u₃ * u₃ := by ring
        _ = 1 := h11
    let W := unitaryEquivOfEntries h11 h12 h22 hr11 hr12 hr22
    refine ⟨W, ?_⟩
    rw [unitaryEquivOfEntries_conjStarAlgEquiv, hP_eq, pivotalProjZero_eq_ofMatEntries,
      ofMatEntries_star, ofMatEntries_mul, ofMatEntries_mul, ofMatEntries_inj]
    dsimp only [u₁, u₂, u₃]
    simp only [star_div₀, star_neg, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
    have ha1' : α * (starRingEnd ℂ) α = ((a * (1 - a) : ℝ) : ℂ) := hα_conj
    have ha2' : (starRingEnd ℂ) α * α = ((a * (1 - a) : ℝ) : ℂ) := (mul_comm _ _).trans hα_conj
    have hid_alg : ∀ x y : ℝ, x * (x * y + -(y * x)) + -(y * x * (x + -x)) = x * 0 := fun x y ↦ by
      ring
    have hid_alg2 : ∀ x y : ℝ, x * y + -(y * x) + x * (x + -x) = 0 := fun x y ↦ by ring
    have hid_alg3 : ∀ x y : ℝ, x * (y + x) + -(y * x + x * x) = 0 := fun x y ↦ by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [hs_ne]
      rw [hs_sq, ha1']
      exact_mod_cast hid_alg (1 - a) a
    · field_simp [hs_ne]
      rw [hs_sq, ha1']
      have hzero : ((1 - a : ℝ) : ℂ) * (a : ℂ) + -((a * (1 - a) : ℝ) : ℂ) +
          ((1 - a : ℝ) : ℂ) * (((1 - a : ℝ) : ℂ) + -((1 - a : ℝ) : ℂ)) = 0 := by
        exact_mod_cast hid_alg2 (1 - a) a
      rw [hzero, mul_zero, mul_zero]
    · field_simp [hs_ne]
      rw [hs_sq, ha2']
      have hzero : ((1 - a : ℝ) : ℂ) * ((a : ℂ) + ((1 - a : ℝ) : ℂ)) +
          -(((a * (1 - a) : ℝ) : ℂ) + ((1 - a : ℝ) : ℂ) * ((1 - a : ℝ) : ℂ)) = 0 := by
        exact_mod_cast hid_alg3 (1 - a) a
      rw [hzero, mul_zero, mul_zero]
    · field_simp [hs_ne]
      rw [hs_sq, ha2']
      have h11_alg :
          ((a * (1 - a) : ℝ) : ℂ) * ((a : ℂ) + ((1 - a : ℝ) : ℂ)) +
            ((1 - a : ℝ) : ℂ) * (((a * (1 - a) : ℝ) : ℂ) +
              ((1 - a : ℝ) : ℂ) * ((1 - a : ℝ) : ℂ)) =
          ((1 - a : ℝ) : ℂ) := by
        rw [← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_inj]
        ring
      have hreorder :
          (starRingEnd ℂ) α * ((a : ℂ) + ((1 - a : ℝ) : ℂ)) * α +
            ((1 - a : ℝ) : ℂ) * (((a * (1 - a) : ℝ) : ℂ) +
              ((1 - a : ℝ) : ℂ) * ((1 - a : ℝ) : ℂ)) =
          ((a * (1 - a) : ℝ) : ℂ) * ((a : ℂ) + ((1 - a : ℝ) : ℂ)) +
            ((1 - a : ℝ) : ℂ) * (((a * (1 - a) : ℝ) : ℂ) +
              ((1 - a : ℝ) : ℂ) * ((1 - a : ℝ) : ℂ)) := by
        rw [mul_right_comm ((starRingEnd ℂ) α) ((a : ℂ) + ((1 - a : ℝ) : ℂ)) α, ha2']
      exact hreorder.trans h11_alg

end StrictProjectionsMatrixTwo

section TheoremEleven

private lemma diagTwoHom_scalarOp_real (r : ℝ) :
    diagTwoHom (scalarOp (r : ℂ)) = (r : ℂ) • (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) := by
  ext w i; fin_cases i <;> simp [diagTwoHom_eq_mkMatrixTwo]

private lemma corner_finrank_eq_one_of_halving {p : Hn ℂ 2 →L[ℂ] Hn ℂ 2}
    (hp_halv : IsHalvingProjection (⊤ : VonNeumannAlgebra (Hn ℂ 2)) p)
    (hp : IsStarProjection p) :
    Module.finrank ℂ (cornerSubspace p) = 1 := by
  rw [isHalvingProjection_iff] at hp_halv
  obtain ⟨_, _, u, _, hu_init, hu_fin⟩ := hp_halv
  have hdim_eq :
      Module.finrank ℂ (cornerSubspace p) =
        Module.finrank ℂ (cornerSubspace (1 - p)) :=
    (halvingRangeEquiv hp hu_init hu_fin).toLinearEquiv.finrank_eq
  have hker : LinearMap.range ((1 - p : Hn ℂ 2 →L[ℂ] Hn ℂ 2) : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2) =
      LinearMap.ker (p : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2) := by
    ext v
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, sub_apply, LinearMap.mem_ker]
    refine ⟨?_, fun hv ↦ ⟨v, by simp [hv]⟩⟩
    rintro ⟨w, rfl⟩
    have hp2 : p (p w) = p w :=
      congrArg (fun T : Hn ℂ 2 →L[ℂ] Hn ℂ 2 ↦ T w) hp.isIdempotentElem.eq
    have h1w : (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) w = w := rfl
    rw [map_sub, h1w, hp2, sub_self]
  have hrk := LinearMap.finrank_range_add_finrank_ker (p : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2)
  have hr1 : LinearMap.range (p : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2) = cornerSubspace p :=
    range_eq_cornerSubspace hp
  have hr2 : LinearMap.range ((1 - p : Hn ℂ 2 →L[ℂ] Hn ℂ 2) : Hn ℂ 2 →ₗ[ℂ] Hn ℂ 2) =
      cornerSubspace (1 - p) :=
    range_eq_cornerSubspace hp.one_sub
  rw [hr1, ← hker, hr2, ← hdim_eq, finrank_hn_two] at hrk
  omega

private lemma vna_one_dim_eq_top {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [CompleteSpace K'] (M₀ : VonNeumannAlgebra K') (bK : OrthonormalBasis (Fin 1) ℂ K') :
    M₀ = ⊤ := by
  rw [eq_top_iff]; intro T _
  have hspan : ∀ w : K', ∃ c : ℂ, w = c • bK 0 := fun w ↦
    ⟨(bK.repr w) 0, by simpa using (bK.sum_repr w).symm⟩
  obtain ⟨c, hc⟩ := hspan (T (bK 0))
  have hT_eq : T = c • (1 : K' →L[ℂ] K') := by
    ext w; obtain ⟨d, rfl⟩ := hspan w
    have h1 : T (d • bK 0) = (c * d) • bK 0 := by
      rw [map_smul, hc, smul_smul, mul_comm c d]
    have h2 : (c • (1 : K' →L[ℂ] K')) (d • bK 0) = (c * d) • bK 0 := by
      simp [smul_smul, mul_comm]
    rw [h1, h2]
  rw [hT_eq]; exact Subalgebra.smul_mem M₀.toSubalgebra (one_mem M₀) c

private lemma conjStarAlgEquiv_real_smul (W : Hn ℂ 2 ≃ₗᵢ[ℂ] Hn ℂ 2)
    (r : ℝ) (X : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    W.conjStarAlgEquiv (r • X) = r • W.conjStarAlgEquiv X := by
  rw [← IsScalarTower.algebraMap_smul ℂ r X,
    ← IsScalarTower.algebraMap_smul ℂ r (W.conjStarAlgEquiv X), map_smul]

private lemma conjStarAlgEquiv_symm_real_smul (W : Hn ℂ 2 ≃ₗᵢ[ℂ] Hn ℂ 2)
    (r : ℝ) (X : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    W.conjStarAlgEquiv.symm (r • X) = r • W.conjStarAlgEquiv.symm X := by
  rw [← IsScalarTower.algebraMap_smul ℂ r X,
    ← IsScalarTower.algebraMap_smul ℂ r (W.conjStarAlgEquiv.symm X), map_smul]

private lemma piLpCongrRight_conj_diag {K' : Type*} [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [CompleteSpace K'] (φ : K' ≃ₗᵢ[ℂ] ℂ) (y : K' →L[ℂ] K') :
    (LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin 2 ↦ φ).conjStarAlgEquiv (diagTwoHom y) =
      diagTwoHom (φ.conjStarAlgEquiv y) := by
  ext w i; fin_cases i <;>
    simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, diagTwoHom_eq_mkMatrixTwo,
      LinearIsometryEquiv.piLpCongrRight_symm]

private lemma piLpCongrRight_conj_pivotalProjZero {K' : Type*} [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [CompleteSpace K'] (φ : K' ≃ₗᵢ[ℂ] ℂ) :
    (LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin 2 ↦ φ).conjStarAlgEquiv pivotalProjZero =
      pivotalProjZero := by
  ext w i; fin_cases i <;>
    simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, pivotalProjZero_def,
      LinearIsometryEquiv.piLpCongrRight_symm]

private lemma piLpCongrRight_conj_piLpEntry {K' : Type*} [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [CompleteSpace K'] (φ : K' ≃ₗᵢ[ℂ] ℂ)
    (R : Hn K' 2 →L[ℂ] Hn K' 2) (i j : Fin 2) :
    ((LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin 2 ↦ φ).conjStarAlgEquiv R).piLpEntry
        i j =
      φ.conjStarAlgEquiv (R.piLpEntry i j) := by
  rw [ContinuousLinearMap.ext_iff]
  intro z
  simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.piLpCongrRight_symm]

private lemma theoremEleven_conj_of_finrank_one
    {K' : Type} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    (hK'_finrank : Module.finrank ℂ K' = 1)
    {A B : Hn ℂ 2 →L[ℂ] Hn ℂ 2}
    (U : Hn ℂ 2 ≃ₗᵢ[ℂ] Hn K' 2)
    (M₀ : VonNeumannAlgebra K') (R : Hn K' 2 →L[ℂ] Hn K' 2) (x₀ : K' →L[ℂ] K')
    (hR_st : IsStrictProjection M₀ R) (hx₀_st : IsStrict M₀ x₀) (hx₀0 : 0 ≤ x₀)
    (hA_rep : U.conjStarAlgEquiv A =
      diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * R)
    (hB_rep : U.conjStarAlgEquiv B =
      diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * (1 - R)) :
    ∃ (U₂ : Hn ℂ 2 ≃ₗᵢ[ℂ] Hn ℂ 2) (R₂ : Hn ℂ 2 →L[ℂ] Hn ℂ 2) (lam : ℝ),
      IsRankOneProjectionTwo R₂ ∧ R₂ ≠ pivotalProjZero ∧ R₂ ≠ pivotalProjOne ∧
      0 < lam ∧ lam < 1 ∧
      U₂.conjStarAlgEquiv A = (1 - lam) • pivotalProjZero + lam • R₂ ∧
      U₂.conjStarAlgEquiv B = (1 - lam) • pivotalProjZero + lam • (1 - R₂) := by
  have : FiniteDimensional ℂ K' := Module.finite_of_finrank_eq_succ hK'_finrank
  obtain ⟨bK⟩ : Nonempty (OrthonormalBasis (Fin 1) ℂ K') := by
    rw [← hK'_finrank]; exact ⟨stdOrthonormalBasis ℂ K'⟩
  obtain ⟨φ, _⟩ : ∃ φ : K' ≃ₗᵢ[ℂ] ℂ, ∀ x : K', φ x = (bK.repr x) 0 :=
    ⟨{ toLinearEquiv :=
        { toFun x := (bK.repr x) 0
          invFun c := c • bK 0
          map_add' x y := by simp
          map_smul' c x := by simp
          left_inv x := by simpa using bK.sum_repr x
          right_inv c := by simp }
       norm_map' x := by
        have h1 : ‖bK.repr x‖ = ‖x‖ := bK.repr.norm_map x
        have h2 : ‖bK.repr x‖ ^ 2 = ‖(bK.repr x) 0‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          (h2.symm.trans (congrArg (· ^ 2) h1)) },
      fun _ ↦ rfl⟩
  obtain ⟨Φ_eq, hΦ_eq⟩ : ∃ Φ_eq : Hn K' 2 ≃ₗᵢ[ℂ] Hn ℂ 2,
      Φ_eq = LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ φ := ⟨_, rfl⟩
  obtain ⟨U₂, hU₂_eq⟩ : ∃ U₂ : Hn ℂ 2 ≃ₗᵢ[ℂ] Hn ℂ 2, U₂ = U.trans Φ_eq := ⟨_, rfl⟩
  have hM₀_top : M₀ = ⊤ := vna_one_dim_eq_top M₀ bK
  have hmap_φ : (⊤ : VonNeumannAlgebra K').mapLinearIsometryEquiv φ = ⊤ := by ext T; simp
  have hx₀_top : IsStrict (⊤ : VonNeumannAlgebra ℂ) (φ.conjStarAlgEquiv x₀) ∧
      0 ≤ φ.conjStarAlgEquiv x₀ := by
    refine ⟨?_, by simpa using OrderHomClass.mono φ.conjStarAlgEquiv hx₀0⟩
    rw [← hmap_φ, isStrict_conjStarAlgEquiv_iff]; rwa [hM₀_top] at hx₀_st
  obtain ⟨lam, hlam0, hlam1, hφx₀⟩ :=
    (isStrict_and_nonneg_top_complex_iff (φ.conjStarAlgEquiv x₀)).mp hx₀_top
  obtain ⟨R₂, hR₂_eq⟩ : ∃ R₂ : Hn ℂ 2 →L[ℂ] Hn ℂ 2, R₂ = Φ_eq.conjStarAlgEquiv R := ⟨_, rfl⟩
  have hR₂_st : IsStrictProjection (⊤ : VonNeumannAlgebra ℂ) R₂ := by
    have hR_st' : IsStrictProjection (⊤ : VonNeumannAlgebra K') R := by rwa [hM₀_top] at hR_st
    rw [hR₂_eq, hΦ_eq, isStrictProjection_iff]
    refine ⟨by rw [matrixVNA_top_eq_top]; exact mem_top,
      hR_st'.isStarProjection.map _, ?_, ?_⟩
    · rw [piLpCongrRight_conj_piLpEntry φ R 0 0, ← hmap_φ, isStrict_conjStarAlgEquiv_iff]
      exact hR_st'.isStrict_piLpEntry_00
    · rw [piLpCongrRight_conj_piLpEntry φ R 0 0, piLpCongrRight_conj_piLpEntry φ R 1 1,
        ← map_add, hR_st'.piLpEntry_00_add_piLpEntry_11, map_one]
  obtain ⟨hR₂_rk, hR₂_ne0, hR₂_ne1⟩ :=
    (isStrictProjection_top_iff_isRankOneProjectionTwo R₂).mp hR₂_st
  have hU₂_conj (X : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
      U₂.conjStarAlgEquiv X = Φ_eq.conjStarAlgEquiv (U.conjStarAlgEquiv X) := by
    rw [hU₂_eq]
    ext w
    simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  have hUAU₂ : U₂.conjStarAlgEquiv A = (1 - lam) • pivotalProjZero + lam • R₂ := by
    rw [hU₂_conj, hA_rep, map_add, map_mul, map_mul, hR₂_eq, hΦ_eq,
      piLpCongrRight_conj_diag φ, piLpCongrRight_conj_diag φ,
      piLpCongrRight_conj_pivotalProjZero φ, map_sub φ.conjStarAlgEquiv, map_one, hφx₀,
      ← scalarOp_one, ← scalarOp_sub, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      diagTwoHom_scalarOp_real, diagTwoHom_scalarOp_real, smul_mul_assoc, one_mul,
      smul_mul_assoc, one_mul, ← Complex.coe_algebraMap, IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul]
  have hUBU₂ : U₂.conjStarAlgEquiv B = (1 - lam) • pivotalProjZero + lam • (1 - R₂) := by
    rw [hU₂_conj, hB_rep, map_add, map_mul, map_mul, hR₂_eq, hΦ_eq,
      piLpCongrRight_conj_diag φ, piLpCongrRight_conj_diag φ,
      piLpCongrRight_conj_pivotalProjZero φ,
      map_sub (LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin 2 ↦ φ).conjStarAlgEquiv,
      map_one, map_sub φ.conjStarAlgEquiv, map_one, hφx₀, ← scalarOp_one, ← scalarOp_sub,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, diagTwoHom_scalarOp_real,
      diagTwoHom_scalarOp_real, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
      ← Complex.coe_algebraMap, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
  exact ⟨U₂, R₂, lam, hR₂_rk, hR₂_ne0, hR₂_ne1, hlam0, hlam1, hUAU₂, hUBU₂⟩

private lemma theoremEleven_forward_aux1 {A B : Hn ℂ 2 →L[ℂ] Hn ℂ 2}
    (hA_st : IsStrict (⊤ : VonNeumannAlgebra (Hn ℂ 2)) A)
    (hB_st : IsStrict (⊤ : VonNeumannAlgebra (Hn ℂ 2)) B)
    (hAB : IsAbsolutelyCompatible A B) :
    ∃ (U₂ : Hn ℂ 2 ≃ₗᵢ[ℂ] Hn ℂ 2) (R₂ : Hn ℂ 2 →L[ℂ] Hn ℂ 2) (lam : ℝ),
      IsRankOneProjectionTwo R₂ ∧ R₂ ≠ pivotalProjZero ∧ R₂ ≠ pivotalProjOne ∧
      0 < lam ∧ lam < 1 ∧
      U₂.conjStarAlgEquiv A = (1 - lam) • pivotalProjZero + lam • R₂ ∧
      U₂.conjStarAlgEquiv B = (1 - lam) • pivotalProjZero + lam • (1 - R₂) := by
  obtain ⟨hp_halv, _, hp, U, M₀, _, _, _, _, R, x₀, hR_st, hx₀_st, hx₀0, _, hA_rep, hB_rep⟩ :=
    exists_strictProjection_decomposition_of_isAbsolutelyCompatible hA_st hB_st hAB
  exact theoremEleven_conj_of_finrank_one (corner_finrank_eq_one_of_halving hp_halv hp)
    U M₀ R x₀ hR_st hx₀_st hx₀0 hA_rep hB_rep

private lemma theoremEleven_forward {A B : Hn ℂ 2 →L[ℂ] Hn ℂ 2}
    (hA_st : IsStrict (⊤ : VonNeumannAlgebra (Hn ℂ 2)) A)
    (hB_st : IsStrict (⊤ : VonNeumannAlgebra (Hn ℂ 2)) B)
    (hAB : IsAbsolutelyCompatible A B) :
    ∃ (P Q : Hn ℂ 2 →L[ℂ] Hn ℂ 2) (lam : ℝ),
      IsRankOneProjectionTwo P ∧ IsRankOneProjectionTwo Q ∧
      P ≠ Q ∧ P ≠ 1 - Q ∧ 0 < lam ∧ lam < 1 ∧
      A = (1 - lam) • P + lam • Q ∧
      B = (1 - lam) • P + lam • (1 - Q) := by
  obtain ⟨U₂, R₂, lam, hR₂_rk, hR₂_ne0, hR₂_ne1, hlam0, hlam1, hUAU₂, hUBU₂⟩ :=
    theoremEleven_forward_aux1 hA_st hB_st hAB
  let P := U₂.conjStarAlgEquiv.symm pivotalProjZero
  let Q := U₂.conjStarAlgEquiv.symm R₂
  have hP0_rk : IsRankOneProjectionTwo pivotalProjZero :=
    (isRankOneProjectionTwo_iff_entries _).mpr
      ⟨0, 0, le_rfl, zero_le_one, by simp, by simp [pivotalProjZero_eq_ofMatEntries]⟩
  have hP_rk : IsRankOneProjectionTwo P := by
    simpa [P, LinearIsometryEquiv.symm_conjStarAlgEquiv] using hP0_rk.conj U₂.symm
  have hQ_rk : IsRankOneProjectionTwo Q := by
    simpa [Q, LinearIsometryEquiv.symm_conjStarAlgEquiv] using hR₂_rk.conj U₂.symm
  have hPQ : P ≠ Q := fun hPQ ↦ hR₂_ne0 (U₂.conjStarAlgEquiv.symm.injective hPQ).symm
  have hPQ' : P ≠ 1 - Q := by
    intro hPQ'
    apply hR₂_ne1
    have h1 : U₂.conjStarAlgEquiv.symm pivotalProjZero = U₂.conjStarAlgEquiv.symm (1 - R₂) := by
      simpa [P, Q, map_sub, map_one] using hPQ'
    have h2 : (pivotalProjZero : Hn ℂ 2 →L[ℂ] Hn ℂ 2) = 1 - R₂ :=
      U₂.conjStarAlgEquiv.symm.injective h1
    have hadd : R₂ + pivotalProjZero = 1 := by rw [h2]; abel
    have hsub1 : R₂ = 1 - pivotalProjZero := eq_sub_of_add_eq hadd
    exact hsub1.trans pivotalProjOne_eq_one_sub.symm
  have hA_eq : A = (1 - lam) • P + lam • Q := by
    have h := congrArg U₂.conjStarAlgEquiv.symm hUAU₂
    rw [StarAlgEquiv.symm_apply_apply, map_add,
      conjStarAlgEquiv_symm_real_smul U₂, conjStarAlgEquiv_symm_real_smul U₂] at h
    exact h
  have hB_eq : B = (1 - lam) • P + lam • (1 - Q) := by
    have h := congrArg U₂.conjStarAlgEquiv.symm hUBU₂
    rw [StarAlgEquiv.symm_apply_apply, map_add,
      conjStarAlgEquiv_symm_real_smul U₂, conjStarAlgEquiv_symm_real_smul U₂, map_sub, map_one] at h
    exact h
  exact ⟨P, Q, lam, hP_rk, hQ_rk, hPQ, hPQ', hlam0, hlam1, hA_eq, hB_eq⟩

private lemma theoremEleven_backward {A B P Q : Hn ℂ 2 →L[ℂ] Hn ℂ 2} {lam : ℝ}
    (hP : IsRankOneProjectionTwo P) (hQ : IsRankOneProjectionTwo Q)
    (hPQ : P ≠ Q) (hPQ' : P ≠ 1 - Q) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hA_eq : A = (1 - lam) • P + lam • Q)
    (hB_eq : B = (1 - lam) • P + lam • (1 - Q)) :
    IsStrict (⊤ : VonNeumannAlgebra (Hn ℂ 2)) A ∧
      IsStrict (⊤ : VonNeumannAlgebra (Hn ℂ 2)) B ∧
      IsAbsolutelyCompatible A B := by
  obtain ⟨W, hWP⟩ := hP.exists_unitary_conj_eq_pivotalProjZero
  let R := W.conjStarAlgEquiv Q
  have hR_rk : IsRankOneProjectionTwo R := hQ.conj W
  have hR_ne0 : R ≠ pivotalProjZero := fun h0 ↦ hPQ <|
    W.conjStarAlgEquiv.injective (hWP.trans h0.symm)
  have hR_ne1 : R ≠ pivotalProjOne := fun h1 ↦ hPQ' <| W.conjStarAlgEquiv.injective <| by
    have hsub : W.conjStarAlgEquiv (1 - Q) = 1 - R := by rw [map_sub, map_one]
    have hp0 : pivotalProjZero = (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) - pivotalProjOne := by
      rw [pivotalProjOne_eq_one_sub]; abel
    have hrhs : (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) - R = pivotalProjZero := by rw [h1, hp0]
    exact hWP.trans (hrhs.symm.trans hsub.symm)
  have hR_st : IsStrictProjection (⊤ : VonNeumannAlgebra ℂ) R :=
    (isStrictProjection_top_iff_isRankOneProjectionTwo R).mpr ⟨hR_rk, hR_ne0, hR_ne1⟩
  have hM₀_abel : (⊤ : VonNeumannAlgebra ℂ).IsAbelian := by
    rw [VonNeumannAlgebra.isAbelian_iff]; intro x _ y _
    rw [eq_scalarOp x, eq_scalarOp y, ← scalarOp_mul, ← scalarOp_mul, mul_comm]
  have hx₀_st : IsStrict (⊤ : VonNeumannAlgebra ℂ) (scalarOp (lam : ℂ)) := by
    rw [isStrict_top_scalarOp_iff, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
    exact ⟨hlam0, hlam1⟩
  have hx₀0 : 0 ≤ scalarOp (lam : ℂ) := scalarOp_nonneg_iff.mpr ⟨lam, hlam0.le, rfl⟩
  obtain ⟨_, _, _, _, _, _, hWA_st, hWB_st, hWAB⟩ :=
    isStrict_and_isAbsolutelyCompatible_of_strictProjection hM₀_abel hx₀_st hx₀0 hR_st
  rw [matrixVNA_top_eq_top] at hWA_st hWB_st
  have hWA_eq : W.conjStarAlgEquiv A =
      diagTwoHom (1 - scalarOp (lam : ℂ)) * pivotalProjZero +
        diagTwoHom (scalarOp (lam : ℂ)) * R := by
    rw [hA_eq, map_add, conjStarAlgEquiv_real_smul, conjStarAlgEquiv_real_smul, hWP,
      ← scalarOp_one, ← scalarOp_sub, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      diagTwoHom_scalarOp_real, diagTwoHom_scalarOp_real, smul_mul_assoc, one_mul,
      smul_mul_assoc, one_mul, ← Complex.coe_algebraMap, IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul]
  have hWB_eq : W.conjStarAlgEquiv B =
      diagTwoHom (1 - scalarOp (lam : ℂ)) * pivotalProjZero +
        diagTwoHom (scalarOp (lam : ℂ)) * (1 - R) := by
    rw [hB_eq, map_add, conjStarAlgEquiv_real_smul, conjStarAlgEquiv_real_smul, map_sub, map_one,
      hWP, ← scalarOp_one, ← scalarOp_sub, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      diagTwoHom_scalarOp_real, diagTwoHom_scalarOp_real, smul_mul_assoc, one_mul,
      smul_mul_assoc, one_mul, ← Complex.coe_algebraMap, IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul]
  rw [← hWA_eq] at hWA_st hWAB
  rw [← hWB_eq] at hWB_st hWAB
  have hmap_top : (⊤ : VonNeumannAlgebra (Hn ℂ 2)).mapLinearIsometryEquiv W = ⊤ := by ext T; simp
  rw [← hmap_top] at hWA_st hWB_st
  refine ⟨?_, ?_, ?_⟩
  · exact (isStrict_conjStarAlgEquiv_iff W (⊤ : VonNeumannAlgebra (Hn ℂ 2)) A).mp hWA_st
  · exact (isStrict_conjStarAlgEquiv_iff W (⊤ : VonNeumannAlgebra (Hn ℂ 2)) B).mp hWB_st
  · exact (isAbsolutelyCompatible_conjStarAlgEquiv_iff W).mp hWAB

/-- **Theorem 4.1 (`main.tex` lines 260–267).** Two operators $A, B \in \mathbb{M}_2$
are strict and absolutely compatible in $\mathbb{M}_2^+$ (note that $0 \le A, B \le I_2$ is
automatically implied by either side) if and only if there exist rank-one projections $P$ and $Q$ in
$\mathbb{M}_2$ with $P \notin \{Q, I_2 - Q\}$ and a real number $0 < \lambda < 1$ such that
$$A = (1 - \lambda) P + \lambda Q \qquad\text{and}\qquad B =
  (1 - \lambda) P + \lambda (I_2 - Q).$$ -/
theorem isStrict_and_isAbsolutelyCompatible_matrixTwo_iff
    {A B : Hn ℂ 2 →L[ℂ] Hn ℂ 2} :
    (IsStrict (⊤ : VonNeumannAlgebra (Hn ℂ 2)) A ∧
      IsStrict (⊤ : VonNeumannAlgebra (Hn ℂ 2)) B ∧
      IsAbsolutelyCompatible A B) ↔
      ∃ (P Q : Hn ℂ 2 →L[ℂ] Hn ℂ 2) (lam : ℝ),
        IsRankOneProjectionTwo P ∧ IsRankOneProjectionTwo Q ∧
        P ≠ Q ∧ P ≠ 1 - Q ∧ 0 < lam ∧ lam < 1 ∧
        A = (1 - lam) • P + lam • Q ∧
        B = (1 - lam) • P + lam • (1 - Q) :=
  ⟨fun ⟨hA, hB, hAB⟩ ↦ theoremEleven_forward hA hB hAB,
    fun ⟨_, _, _, hP, hQ, hPQ, hPQ', hlam0, hlam1, hA, hB⟩ ↦
      theoremEleven_backward hP hQ hPQ hPQ' hlam0 hlam1 hA hB⟩

end TheoremEleven

end Papers.arxiv_2110_13108
