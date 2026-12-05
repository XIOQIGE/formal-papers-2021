module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Waruszewski, Jeremy E. Kozdon, Lucas
   C. Wilcox, Thomas H. Gibson, Francis X. Giraldo, "Entropy Stable Discontinuous Galerkin
   Methods for Balance Laws in Non-Conservative Form: Applications to the Euler Equations with
   Gravity", arXiv:2110.15920, https://arxiv.org/abs/2110.15920, DOI:
   https://doi.org/10.1016/j.jcp.2022.111507. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2110_15920.AtmosFluxDefs

/-!
# Winters-Style Matrix Dissipation and Surface Entropy-Shuffle Analysis (`arXiv:2110.15920v2`)

Basis-independent orthonormal eigenvector factorization, symmetry, normal-flip swap invariance,
positive semidefiniteness, interface entropy dissipation identity, and discrepancy counterexamples
for the atmospheric Euler matrix dissipation operator in Sec. 4.5 and App. A of Waruszewski et al.
(`arXiv:2110.15920v2`, `blesdg.tex`, ll. 1411–1426, 2308–2408).

## Main declarations
- `Papers.arxiv_2110_15920`: `transpose_atmosTangentialProj`, `isSymm_atmosTangentialProj`,
  `atmosTangentialProj_neg`, `atmosTangentialProj_mul_self`,
  `orthonormal3_tangent_sum_eq_atmosTangentialProj`, `atmosMatrixDissMatrix_mulVec`,
  `atmosRightEigenvectors_mulVec_eq_atmosMatrixDissAction`, `atmosRightEigenvectors_factorization`,
  `dotProduct_atmosMatrixDissMatrix_mulVec`, `transpose_atmosMatrixDissMatrix`,
  `isSymm_atmosMatrixDissMatrix`, `atmosMatrixDiss_quadForm_nonneg`,
  `posSemidef_atmosMatrixDissMatrix`, `atmosMatrixDissMatrix_neg_swap`,
  `atmosMatrixDissFlux_interface_jump_identity`, `atmosMatrixDissFlux_interface_dissipation_nonneg`,
  `printedAtmosMatrixDissAction`, `erratum_reversed_surface_shuffle`,
  `erratum_appendixA_printed_formulas`.

## Source correspondence (`blesdg.tex`)
- Sec. 4.5 (Eq. (61b), ll. 1411–1426):
  `atmosMatrixDissFlux_interface_jump_identity`, `atmosMatrixDissFlux_interface_dissipation_nonneg`,
  `erratum_reversed_surface_shuffle`.
- App. A (Eqs. (A.1)–(A.5) and componentwise matrix-dissipation action, ll. 2308–2408):
  `transpose_atmosTangentialProj`, `isSymm_atmosTangentialProj`, `atmosTangentialProj_neg`,
  `atmosTangentialProj_mul_self`, `orthonormal3_tangent_sum_eq_atmosTangentialProj`,
  `atmosMatrixDissMatrix_mulVec`, `atmosRightEigenvectors_mulVec_eq_atmosMatrixDissAction`,
  `atmosRightEigenvectors_factorization`, `dotProduct_atmosMatrixDissMatrix_mulVec`,
  `transpose_atmosMatrixDissMatrix`, `isSymm_atmosMatrixDissMatrix`,
  `atmosMatrixDiss_quadForm_nonneg`, `posSemidef_atmosMatrixDissMatrix`,
  `atmosMatrixDissMatrix_neg_swap`, `printedAtmosMatrixDissAction`,
  `erratum_appendixA_printed_formulas`.

## Formalization notes
1. **Reversed inequality sign `≤` vs `≥` in Sec. 4.5, Eq. (61b) (ll. 1411–1426)**: the compiled
   display writes `≤` instead of `≥` for dissipative surface fluxes; documented on explicit 3D
   admissible atmospheric states in `erratum_reversed_surface_shuffle`.
2. **Transposed eigenvector product `R_nᵀ |Λ_n| T_n R_n` vs `R_n |Λ_n| T_n R_nᵀ` in App. A,
   Eq. (A.2) (l. 2320)**: since columns of `R_n` map wave strengths to conservative variables, the
   dissipation matrix on entropy jumps is `R_n |Λ_n| T_n R_nᵀ`; documented in
   `erratum_appendixA_printed_formulas`.
3. **Velocity jump `[[u]]` vs average `{{u}}` in acoustic weights `w_1, w_3` (App. A, ll. 2395,
   2402) and `-` vs `+` signs in tangential shear terms (App. A, ll. 2377–2378, 2386)**: both
   independently destroy positive semidefiniteness on explicit 3D admissible entropy jumps in
   `erratum_appendixA_printed_formulas`, amended in `atmosWaveWeight1`, `atmosWaveWeight3`, and
   `atmosMatrixDissAction`.
-/

public section
namespace Papers.arxiv_2110_15920
open Set
open scoped Matrix
noncomputable section

private lemma vec3_zero {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma vec3_one {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma vec3_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl
private lemma vec5_zero {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 0 = a := rfl
private lemma vec5_one {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 1 = b := rfl
private lemma vec5_two {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 2 = c := rfl
private lemma vec5_three {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 3 = d := rfl
private lemma vec5_four {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 4 = e := rfl
private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

/-! ### 1. Tangential Projector and Orthonormal Frame Completeness -/

/-- The tangential projector `I - n ⊗ n` equals its transpose. -/
@[simp] theorem transpose_atmosTangentialProj (n : Fin 3 → ℝ) :
    (atmosTangentialProj n)ᵀ = atmosTangentialProj n := by
  ext i j; simp [atmosTangentialProj_apply, eq_comm, mul_comm]

/-- Symmetry of the tangential projector `atmosTangentialProj n`. -/
theorem isSymm_atmosTangentialProj (n : Fin 3 → ℝ) : (atmosTangentialProj n).IsSymm :=
  transpose_atmosTangentialProj n

/-- Negating the normal vector leaves the tangential projector `I - n ⊗ n` unchanged. -/
@[simp] theorem atmosTangentialProj_neg (n : Fin 3 → ℝ) :
    atmosTangentialProj (-n) = atmosTangentialProj n := by ext i j; simp [atmosTangentialProj_apply]

private lemma vecMulVec_mul_self (n : Fin 3 → ℝ) :
    Matrix.vecMulVec n n * Matrix.vecMulVec n n = (n ⬝ᵥ n) • Matrix.vecMulVec n n := by
  ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Idempotence `T * T = T` of `atmosTangentialProj n` for any unit normal `n` (`n ⬝ᵥ n = 1`). -/
theorem atmosTangentialProj_mul_self {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    atmosTangentialProj n * atmosTangentialProj n = atmosTangentialProj n := by
  simp only [atmosTangentialProj_def, mul_sub, sub_mul, Matrix.one_mul, Matrix.mul_one,
    vecMulVec_mul_self, hn, one_smul]; abel

private lemma dotProduct_atmosTangentialProj_comm (n u v : Fin 3 → ℝ) :
    (atmosTangentialProj n *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (atmosTangentialProj n *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_atmosTangentialProj,
    dotProduct_comm]
private lemma dotProduct_atmosTangentialProj_self {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (u v : Fin 3 → ℝ) : (atmosTangentialProj n *ᵥ u) ⬝ᵥ (atmosTangentialProj n *ᵥ v) =
      u ⬝ᵥ (atmosTangentialProj n *ᵥ v) := by
  rw [dotProduct_atmosTangentialProj_comm, Matrix.mulVec_mulVec, atmosTangentialProj_mul_self hn]

/-- Completeness of any orthonormal frame `(n, m, ell)` in `ℝ³`: `m ⊗ m + ell ⊗ ell = I - n ⊗ n`. -/
theorem orthonormal3_tangent_sum_eq_atmosTangentialProj {n m ell : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) (hell : ell ⬝ᵥ ell = 1)
    (hnm : n ⬝ᵥ m = 0) (hnell : n ⬝ᵥ ell = 0) (hmell : m ⬝ᵥ ell = 0) :
    Matrix.vecMulVec m m + Matrix.vecMulVec ell ell = atmosTangentialProj n := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![n, m, ell]
  simp only [dotProduct, Fin.sum_univ_three] at hn hm hell hnm hnell hmell
  have hQtQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp <| by
    ext i j; rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      · simp only [Q, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.transpose_apply,
          Matrix.one_apply, vec3_zero, vec3_one, vec3_two]; norm_num; linarith
  ext i j; have hij := congr_fun (congr_fun hQtQ i) j
  simp only [Q, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply,
    vec3_zero, vec3_one, vec3_two, Matrix.one_apply] at hij
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, atmosTangentialProj_apply]; linarith

/-! ### 2. Matrix-Vector Action and Basis-Independent Orthonormal Factorization -/

section ActionSlots
variable (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ)
  (qM : Fin 5 → ℝ) (xM : Fin 3 → ℝ) (qP : Fin 5 → ℝ) (xP : Fin 3 → ℝ) (v : Fin 5 → ℝ)
private lemma atmosMatrixDissAction_zero : atmosMatrixDissAction γ φ n qM xM qP xP v 0 =
    atmosWaveWeight1 γ φ n qM xM qP xP v + atmosWaveWeight2 γ φ n qM xM qP xP v +
      atmosWaveWeight3 γ φ n qM xM qP xP v := by rw [atmosMatrixDissAction_def]; rfl
private lemma atmosMatrixDissAction_momIdx (i : Fin 3) :
    let uAvg : Fin 3 → ℝ := fun j ↦ twoPointAvg (atmosVelocity qM j) (atmosVelocity qP j)
    let cStar := atmosSoundSpeedStar γ φ qM xM qP xP
    atmosMatrixDissAction γ φ n qM xM qP xP v (momIdx i) =
      atmosWaveWeight1 γ φ n qM xM qP xP v * (uAvg i - cStar * n i) +
        atmosWaveWeight2 γ φ n qM xM qP xP v * uAvg i +
        atmosWaveWeight3 γ φ n qM xM qP xP v * (uAvg i + cStar * n i) +
        (|atmosNormalVel n qM qP| * atmosPressureStar γ φ qM xM qP xP) *
          (atmosTangentialProj n *ᵥ ((fun j ↦ v (momIdx j)) + v 4 • uAvg)) i := by
  fin_cases i <;> · rw [atmosMatrixDissAction_def]; rfl
private lemma atmosMatrixDissAction_four :
    let uAvg : Fin 3 → ℝ := fun j ↦ twoPointAvg (atmosVelocity qM j) (atmosVelocity qP j)
    let un := atmosNormalVel n qM qP; let cStar := atmosSoundSpeedStar γ φ qM xM qP xP
    let Tu := atmosTangentialProj n *ᵥ uAvg
    atmosMatrixDissAction γ φ n qM xM qP xP v 4 =
      atmosWaveWeight1 γ φ n qM xM qP xP v * (atmosEnthalpyStar γ φ qM xM qP xP - cStar * un) +
        atmosWaveWeight2 γ φ n qM xM qP xP v *
          (atmosKinEnergyBar qM qP / 2 + twoPointAvg (φ xM) (φ xP)) +
        atmosWaveWeight3 γ φ n qM xM qP xP v * (atmosEnthalpyStar γ φ qM xM qP xP + cStar * un) +
        |un| * atmosPressureStar γ φ qM xM qP xP *
          ((Tu ⬝ᵥ fun j ↦ v (momIdx j)) + (Tu ⬝ᵥ Tu) * v 4) := by
  rw [atmosMatrixDissAction_def]; rfl
end ActionSlots

private lemma mulVec_single_apply (M : Matrix (Fin 5) (Fin 5) ℝ) (r c : Fin 5) :
    (M *ᵥ Pi.single c 1) r = M r c := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
private lemma mulVec_five (M : Matrix (Fin 5) (Fin 5) ℝ) (y : Fin 5 → ℝ) (r : Fin 5) :
    (M *ᵥ y) r = M r 0 * y 0 + M r 1 * y 1 + M r 2 * y 2 + M r 3 * y 3 + M r 4 * y 4 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- Matrix-vector multiplication by `atmosMatrixDissMatrix` agrees with `atmosMatrixDissAction`. -/
theorem atmosMatrixDissMatrix_mulVec (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ)
    (v : Fin 5 → ℝ) : atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus *ᵥ v =
      atmosMatrixDissAction γ φ n qMinus xMinus qPlus xPlus v := by
  refine fin5_ext ?_ (fun i ↦ ?_) ?_
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three,
      atmosMatrixDissMatrix_apply, atmosMatrixDissAction_zero, atmosWaveWeight1_def,
      atmosWaveWeight2_def, atmosWaveWeight3_def, momIdx_zero, momIdx_one, momIdx_two,
      Pi.single_apply]; norm_num; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three,
      atmosMatrixDissMatrix_apply, atmosMatrixDissAction_momIdx, atmosWaveWeight1_def,
      atmosWaveWeight2_def, atmosWaveWeight3_def, momIdx_zero, momIdx_one, momIdx_two,
      Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; norm_num; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three,
      atmosMatrixDissMatrix_apply, atmosMatrixDissAction_four, atmosWaveWeight1_def,
      atmosWaveWeight2_def, atmosWaveWeight3_def, momIdx_zero, momIdx_one, momIdx_two,
      Pi.single_apply]; norm_num; ring

/-- For any orthonormal frame `(n, m, ell)` in `ℝ³`, applying the factored matrix product
`R_n |Λ_n| T_n R_nᵀ` to `v` yields the basis-independent action `atmosMatrixDissAction`. -/
theorem atmosRightEigenvectors_mulVec_eq_atmosMatrixDissAction (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    {n m ell : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) (hell : ell ⬝ᵥ ell = 1)
    (hnm : n ⬝ᵥ m = 0) (hnell : n ⬝ᵥ ell = 0) (hmell : m ⬝ᵥ ell = 0)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ)
    (v : Fin 5 → ℝ) :
    (atmosRightEigenvectors γ φ n m ell qMinus xMinus qPlus xPlus *
      (atmosAbsEigenvalues γ φ n qMinus xMinus qPlus xPlus *
        (atmosEntropyScaling γ φ qMinus xMinus qPlus xPlus *
          (atmosRightEigenvectors γ φ n m ell qMinus xMinus qPlus xPlus)ᵀ))) *ᵥ v =
      atmosMatrixDissAction γ φ n qMinus xMinus qPlus xPlus v := by
  let R := atmosRightEigenvectors γ φ n m ell qMinus xMinus qPlus xPlus
  let Λ := atmosAbsEigenvalues γ φ n qMinus xMinus qPlus xPlus
  let S := atmosEntropyScaling γ φ qMinus xMinus qPlus xPlus
  let uAvg : Fin 3 → ℝ := fun i ↦ twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i)
  let un := atmosNormalVel n qMinus qPlus
  let pStar := atmosPressureStar γ φ qMinus xMinus qPlus xPlus
  let vm : Fin 3 → ℝ := fun i ↦ v (momIdx i); let w : Fin 3 → ℝ := vm + v 4 • uAvg
  let y : Fin 5 → ℝ := Λ *ᵥ (S *ᵥ (Rᵀ *ᵥ v))
  rw [show (R * (Λ * (S * Rᵀ))) *ᵥ v = R *ᵥ y by simp only [y, ← Matrix.mulVec_mulVec]]
  have hy_diag : ∀ k : Fin 5, y k =
      ![|un - atmosSoundSpeedStar γ φ qMinus xMinus qPlus xPlus|, |un|, |un|, |un|,
        |un + atmosSoundSpeedStar γ φ qMinus xMinus qPlus xPlus|] k *
      ![Real.logarithmicMean (qMinus 0) (qPlus 0) / (2 * γ),
        (γ - 1) * Real.logarithmicMean (qMinus 0) (qPlus 0) / γ, pStar, pStar,
        Real.logarithmicMean (qMinus 0) (qPlus 0) / (2 * γ)] k * (Rᵀ *ᵥ v) k := fun k ↦ by
    dsimp only [y, Λ, S, un, pStar]; rw [atmosAbsEigenvalues_def, atmosEntropyScaling_def,
      Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]; ring
  have ⟨hy0, hy1, hy2, hy3, hy4⟩ : y 0 = atmosWaveWeight1 γ φ n qMinus xMinus qPlus xPlus v ∧
      y 1 = atmosWaveWeight2 γ φ n qMinus xMinus qPlus xPlus v ∧ y 2 = |un| * pStar * (m ⬝ᵥ w) ∧
      y 3 = |un| * pStar * (ell ⬝ᵥ w) ∧
      y 4 = atmosWaveWeight3 γ φ n qMinus xMinus qPlus xPlus v := by
    rw [hy_diag 0, hy_diag 1, hy_diag 2, hy_diag 3, hy_diag 4, atmosWaveWeight1_def,
      atmosWaveWeight2_def, atmosWaveWeight3_def]
    simp only [un, R, w, vm, uAvg, atmosRightEigenvectors_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, momIdx_zero, momIdx_one, momIdx_two, vec5_zero, vec5_one,
      vec5_two, vec5_three, vec5_four]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  have hframe := orthonormal3_tangent_sum_eq_atmosTangentialProj hn hm hell hnm hnell hmell
  have htan_vec : ∀ i : Fin 3,
      (m ⬝ᵥ w) * m i + (ell ⬝ᵥ w) * ell i = (atmosTangentialProj n *ᵥ w) i := fun i ↦ by
    rw [← hframe]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply,
      Matrix.vecMulVec_apply]; ring
  have htan_eng : (m ⬝ᵥ w) * (m ⬝ᵥ uAvg) + (ell ⬝ᵥ w) * (ell ⬝ᵥ uAvg) =
      ((atmosTangentialProj n *ᵥ uAvg) ⬝ᵥ vm) +
        ((atmosTangentialProj n *ᵥ uAvg) ⬝ᵥ (atmosTangentialProj n *ᵥ uAvg)) * v 4 := by
    trans (atmosTangentialProj n *ᵥ w) ⬝ᵥ uAvg
    · trans ∑ i : Fin 3, ((m ⬝ᵥ w) * m i + (ell ⬝ᵥ w) * ell i) * uAvg i
      · simp only [dotProduct, Fin.sum_univ_three]; ring
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [htan_vec i]
    · change (atmosTangentialProj n *ᵥ (vm + v 4 • uAvg)) ⬝ᵥ uAvg = _
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct, smul_eq_mul,
        dotProduct_atmosTangentialProj_comm n vm uAvg, dotProduct_comm vm _,
        dotProduct_atmosTangentialProj_self hn uAvg uAvg,
        dotProduct_atmosTangentialProj_comm n uAvg uAvg]; ring
  refine fin5_ext ?_ (fun i ↦ ?_) ?_
  · rw [mulVec_five, atmosMatrixDissAction_zero, hy0, hy1, hy4]; simp only [R,
      atmosRightEigenvectors_def, Matrix.of_apply, vec5_zero, vec5_one, vec5_two, vec5_three,
      vec5_four]; ring
  · rcases fin3_eq i with rfl | rfl | rfl <;>
      · rw [mulVec_five, atmosMatrixDissAction_momIdx, hy0, hy1, hy2, hy3, hy4]; dsimp only
        simp only [momIdx_zero, momIdx_one, momIdx_two, R, atmosRightEigenvectors_def,
          Matrix.of_apply, vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four]
        first
        | linear_combination (|un| * pStar) * htan_vec 0
        | linear_combination (|un| * pStar) * htan_vec 1
        | linear_combination (|un| * pStar) * htan_vec 2
  · rw [mulVec_five, atmosMatrixDissAction_four, hy0, hy1, hy2, hy3, hy4]
    simp only [R, atmosRightEigenvectors_def, Matrix.of_apply, vec5_zero, vec5_one, vec5_two,
      vec5_three, vec5_four]; linear_combination (|un| * pStar) * htan_eng

/-- Basis-independent matrix factorization `R_n |Λ_n| T_n R_nᵀ = H_n` for any orthonormal frame. -/
theorem atmosRightEigenvectors_factorization (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    {n m ell : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) (hell : ell ⬝ᵥ ell = 1)
    (hnm : n ⬝ᵥ m = 0) (hnell : n ⬝ᵥ ell = 0) (hmell : m ⬝ᵥ ell = 0)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosRightEigenvectors γ φ n m ell qMinus xMinus qPlus xPlus *
      (atmosAbsEigenvalues γ φ n qMinus xMinus qPlus xPlus *
        (atmosEntropyScaling γ φ qMinus xMinus qPlus xPlus *
          (atmosRightEigenvectors γ φ n m ell qMinus xMinus qPlus xPlus)ᵀ)) =
      atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus := by
  ext r c; have h := congr_fun (atmosRightEigenvectors_mulVec_eq_atmosMatrixDissAction γ φ
    hn hm hell hnm hnell hmell qMinus xMinus qPlus xPlus (Pi.single c 1)) r
  rw [← atmosMatrixDissMatrix_mulVec, mulVec_single_apply, mulVec_single_apply] at h; exact h

/-! ### 3. Bilinear Form, Symmetry, Normal-Flip Invariance, and Positive Semidefiniteness -/

/-- Symmetric four-wave bilinear decomposition of `u ⬝ᵥ (H_n *ᵥ v)` for any unit normal `n`. -/
theorem dotProduct_atmosMatrixDissMatrix_mulVec (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ)
    (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) (u v : Fin 5 → ℝ) :
    let uAvg : Fin 3 → ℝ := fun i ↦ twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i)
    let un := atmosNormalVel n qMinus qPlus
    let cStar := atmosSoundSpeedStar γ φ qMinus xMinus qPlus xPlus
    let pStar := atmosPressureStar γ φ qMinus xMinus qPlus xPlus
    let hStar := atmosEnthalpyStar γ φ qMinus xMinus qPlus xPlus
    let eKinPhi := atmosKinEnergyBar qMinus qPlus / 2 + twoPointAvg (φ xMinus) (φ xPlus)
    let ρLog := Real.logarithmicMean (qMinus 0) (qPlus 0); let T := atmosTangentialProj n
    let L₁ : (Fin 5 → ℝ) → ℝ := fun w ↦
      w 0 + (∑ i : Fin 3, (uAvg i - cStar * n i) * w (momIdx i)) + (hStar - cStar * un) * w 4
    let L₂ : (Fin 5 → ℝ) → ℝ := fun w ↦ w 0 + (∑ i : Fin 3, uAvg i * w (momIdx i)) + eKinPhi * w 4
    let L₃ : (Fin 5 → ℝ) → ℝ := fun w ↦
      w 0 + (∑ i : Fin 3, (uAvg i + cStar * n i) * w (momIdx i)) + (hStar + cStar * un) * w 4
    u ⬝ᵥ (atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus *ᵥ v) =
      (|un - cStar| * (ρLog / (2 * γ))) * L₁ u * L₁ v +
        (|un| * ((γ - 1) * ρLog / γ)) * L₂ u * L₂ v +
        (|un + cStar| * (ρLog / (2 * γ))) * L₃ u * L₃ v +
        (|un| * pStar) * ((T *ᵥ ((fun i ↦ u (momIdx i)) + u 4 • uAvg)) ⬝ᵥ
          (T *ᵥ ((fun i ↦ v (momIdx i)) + v 4 • uAvg))) := by
  intro uAvg un cStar pStar hStar eKinPhi ρLog T L₁ L₂ L₃
  let um : Fin 3 → ℝ := fun i ↦ u (momIdx i); let vm : Fin 3 → ℝ := fun i ↦ v (momIdx i)
  have hshear : um ⬝ᵥ (T *ᵥ (vm + v 4 • uAvg)) +
      u 4 * (((T *ᵥ uAvg) ⬝ᵥ vm) + ((T *ᵥ uAvg) ⬝ᵥ (T *ᵥ uAvg)) * v 4) =
      (T *ᵥ (um + u 4 • uAvg)) ⬝ᵥ (T *ᵥ (vm + v 4 • uAvg)) := by
    simp only [T, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_atmosTangentialProj_self hn um vm, dotProduct_atmosTangentialProj_self hn um
      uAvg, dotProduct_atmosTangentialProj_self hn uAvg vm,
      dotProduct_atmosTangentialProj_comm n uAvg vm]; ring
  rw [atmosMatrixDissMatrix_mulVec, dotProduct_fin5, atmosMatrixDissAction_zero,
    atmosMatrixDissAction_four]
  have hmom : (∑ i : Fin 3, u (momIdx i) *
      atmosMatrixDissAction γ φ n qMinus xMinus qPlus xPlus v (momIdx i)) =
      (∑ i : Fin 3, u (momIdx i) *
        (atmosWaveWeight1 γ φ n qMinus xMinus qPlus xPlus v * (uAvg i - cStar * n i) +
          atmosWaveWeight2 γ φ n qMinus xMinus qPlus xPlus v * uAvg i +
          atmosWaveWeight3 γ φ n qMinus xMinus qPlus xPlus v * (uAvg i + cStar * n i))) +
      (|un| * pStar) * (um ⬝ᵥ (T *ᵥ (vm + v 4 • uAvg))) := by
    simp only [atmosMatrixDissAction_momIdx, dotProduct, Fin.sum_univ_three, um, vm, T, uAvg, un,
      cStar, pStar]; ring
  rw [hmom]; dsimp only [L₁, L₂, L₃]
  rw [atmosWaveWeight1_def, atmosWaveWeight2_def, atmosWaveWeight3_def]
  simp only [Fin.sum_univ_three]; linear_combination (|un| * pStar) * hshear

/-- For any unit normal `n`, `atmosMatrixDissMatrix` equals its transpose. -/
theorem transpose_atmosMatrixDissMatrix (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ)
    (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    (atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus)ᵀ =
      atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus := by
  let H := atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus
  have hsymm : ∀ u v : Fin 5 → ℝ, u ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ u) := fun u v ↦ by
    rw [dotProduct_atmosMatrixDissMatrix_mulVec γ φ hn qMinus xMinus qPlus xPlus u v,
      dotProduct_atmosMatrixDissMatrix_mulVec γ φ hn qMinus xMinus qPlus xPlus v u,
      dotProduct_comm (atmosTangentialProj n *ᵥ _) (atmosTangentialProj n *ᵥ _)]; ring
  ext r c; have hrc := hsymm (Pi.single c 1) (Pi.single r 1)
  rw [single_dotProduct, single_dotProduct, one_mul, one_mul, mulVec_single_apply,
    mulVec_single_apply] at hrc; exact hrc

/-- Symmetry (`Matrix.IsSymm`) of `atmosMatrixDissMatrix` for any unit normal `n`. -/
theorem isSymm_atmosMatrixDissMatrix (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ)
    (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    (atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus).IsSymm :=
  transpose_atmosMatrixDissMatrix γ φ hn qMinus xMinus qPlus xPlus

/-- Nonnegativity of `v ⬝ᵥ (H_n *ᵥ v)` for `1 < γ`, unit `n`, and admissible state pairs. -/
theorem atmosMatrixDiss_quadForm_nonneg {γ : ℝ} (hγ : 1 < γ) {φ : (Fin 3 → ℝ) → ℝ}
    {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {qMinus : Fin 5 → ℝ} {xMinus : Fin 3 → ℝ}
    (hMinus : (qMinus, xMinus) ∈ atmosStatePosAdmissibleSet φ)
    {qPlus : Fin 5 → ℝ} {xPlus : Fin 3 → ℝ}
    (hPlus : (qPlus, xPlus) ∈ atmosStatePosAdmissibleSet φ) (v : Fin 5 → ℝ) :
    0 ≤ v ⬝ᵥ (atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus *ᵥ v) := by
  have hqM := mem_atmosStatePosAdmissibleSet_iff.mp hMinus
  have hqP := mem_atmosStatePosAdmissibleSet_iff.mp hPlus
  have hρM : 0 < qMinus 0 := (mem_atmosAdmissibleSet_iff.mp hqM).1
  have hρP : 0 < qPlus 0 := (mem_atmosAdmissibleSet_iff.mp hqP).1
  have hρLog := (Real.logarithmicMean_pos hρM hρP).le
  have hpStar : 0 ≤ atmosPressureStar γ φ qMinus xMinus qPlus xPlus := by
    rw [atmosPressureStar_def]; exact (div_pos (twoPointAvg_pos hρM hρP)
      (mul_pos two_pos (twoPointAvg_pos (atmosInvTemp_pos hγ hqM) (atmosInvTemp_pos hγ hqP)))).le
  have hc1 := div_nonneg hρLog (by linarith : (0 : ℝ) ≤ 2 * γ)
  have hc2 := div_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ γ - 1) hρLog) (by linarith : 0 ≤ γ)
  rw [dotProduct_atmosMatrixDissMatrix_mulVec γ φ hn qMinus xMinus qPlus xPlus v v]
  have hsq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ a * b * b := fun a b ha ↦ by
    rw [mul_assoc]; exact mul_nonneg ha (mul_self_nonneg b)
  exact add_nonneg (add_nonneg (add_nonneg (hsq _ _ (mul_nonneg (abs_nonneg _) hc1))
      (hsq _ _ (mul_nonneg (abs_nonneg _) hc2))) (hsq _ _ (mul_nonneg (abs_nonneg _) hc1)))
    (mul_nonneg (mul_nonneg (abs_nonneg _) hpStar) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _))

/-- Positive semidefiniteness (`Matrix.PosSemidef`) of `atmosMatrixDissMatrix` for `1 < γ`, unit
normal `n`, and admissible left/right state-position pairs. -/
theorem posSemidef_atmosMatrixDissMatrix {γ : ℝ} (hγ : 1 < γ) {φ : (Fin 3 → ℝ) → ℝ}
    {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {qMinus : Fin 5 → ℝ} {xMinus : Fin 3 → ℝ}
    (hMinus : (qMinus, xMinus) ∈ atmosStatePosAdmissibleSet φ)
    {qPlus : Fin 5 → ℝ} {xPlus : Fin 3 → ℝ}
    (hPlus : (qPlus, xPlus) ∈ atmosStatePosAdmissibleSet φ) :
    (atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  exact ⟨isSymm_atmosMatrixDissMatrix γ φ hn qMinus xMinus qPlus xPlus, fun v ↦ by
    simpa only [star_trivial] using atmosMatrixDiss_quadForm_nonneg hγ hn hMinus hPlus v⟩

section SwapHelpers
variable (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ)
  (qM : Fin 5 → ℝ) (xM : Fin 3 → ℝ) (qP : Fin 5 → ℝ) (xP : Fin 3 → ℝ) (v : Fin 5 → ℝ)
private lemma atmosNormalVel_neg_swap : atmosNormalVel (-n) qP qM = -atmosNormalVel n qM qP := by
  simp only [atmosNormalVel_def, Pi.neg_apply, twoPointAvg_comm, neg_mul, Finset.sum_neg_distrib]
private lemma atmosKinEnergyBar_comm : atmosKinEnergyBar qP qM = atmosKinEnergyBar qM qP := by
  rw [atmosKinEnergyBar_def, atmosKinEnergyBar_def, atmosVelAvgNormSq_comm, atmosVelNormSqAvg_comm]
private lemma atmosSoundSpeedStar_comm :
    atmosSoundSpeedStar γ φ qP xP qM xM = atmosSoundSpeedStar γ φ qM xM qP xP := by
  rw [atmosSoundSpeedStar_def, atmosSoundSpeedStar_def, atmosPressureStar_comm,
    Real.logarithmicMean_comm]
private lemma atmosEnthalpyStar_comm :
    atmosEnthalpyStar γ φ qP xP qM xM = atmosEnthalpyStar γ φ qM xM qP xP := by
  rw [atmosEnthalpyStar_def, atmosEnthalpyStar_def, Real.logarithmicMean_comm,
    atmosKinEnergyBar_comm, twoPointAvg_comm]
private lemma atmosWaveWeight1_neg_swap :
    atmosWaveWeight1 γ φ (-n) qP xP qM xM v = atmosWaveWeight3 γ φ n qM xM qP xP v := by
  rw [atmosWaveWeight1_def, atmosWaveWeight3_def]
  simp only [atmosNormalVel_neg_swap, atmosSoundSpeedStar_comm, atmosEnthalpyStar_comm,
    Real.logarithmicMean_comm (qP 0) (qM 0), twoPointAvg_comm (atmosVelocity qP _) _,
    Fin.sum_univ_three, Pi.neg_apply]
  rw [show -atmosNormalVel n qM qP - atmosSoundSpeedStar γ φ qM xM qP xP =
      -(atmosNormalVel n qM qP + atmosSoundSpeedStar γ φ qM xM qP xP) by ring, abs_neg]; ring
private lemma atmosWaveWeight2_neg_swap :
    atmosWaveWeight2 γ φ (-n) qP xP qM xM v = atmosWaveWeight2 γ φ n qM xM qP xP v := by
  rw [atmosWaveWeight2_def, atmosWaveWeight2_def]; simp_rw [atmosNormalVel_neg_swap, abs_neg,
    atmosKinEnergyBar_comm, twoPointAvg_comm (φ xP) (φ xM), Real.logarithmicMean_comm (qP 0) (qM 0),
    twoPointAvg_comm (atmosVelocity qP _) (atmosVelocity qM _)]
private lemma atmosWaveWeight3_neg_swap :
    atmosWaveWeight3 γ φ (-n) qP xP qM xM v = atmosWaveWeight1 γ φ n qM xM qP xP v := by
  simpa only [neg_neg] using (atmosWaveWeight1_neg_swap γ φ (-n) qP xP qM xM v).symm
private lemma atmosMatrixDissAction_neg_swap :
    atmosMatrixDissAction γ φ (-n) qP xP qM xM v = atmosMatrixDissAction γ φ n qM xM qP xP v := by
  refine fin5_ext ?_ (fun i ↦ ?_) ?_
  · rw [atmosMatrixDissAction_zero, atmosMatrixDissAction_zero, atmosWaveWeight1_neg_swap,
      atmosWaveWeight2_neg_swap, atmosWaveWeight3_neg_swap]; ring
  · rw [atmosMatrixDissAction_momIdx, atmosMatrixDissAction_momIdx]
    simp_rw [atmosWaveWeight1_neg_swap, atmosWaveWeight2_neg_swap, atmosWaveWeight3_neg_swap,
      atmosNormalVel_neg_swap, abs_neg, atmosPressureStar_comm, atmosSoundSpeedStar_comm,
      atmosTangentialProj_neg, twoPointAvg_comm (atmosVelocity qP _) (atmosVelocity qM _),
      Pi.neg_apply]; ring
  · rw [atmosMatrixDissAction_four, atmosMatrixDissAction_four]
    simp_rw [atmosWaveWeight1_neg_swap, atmosWaveWeight2_neg_swap, atmosWaveWeight3_neg_swap,
      atmosNormalVel_neg_swap, abs_neg, atmosPressureStar_comm, atmosSoundSpeedStar_comm,
      atmosEnthalpyStar_comm, atmosKinEnergyBar_comm, twoPointAvg_comm (φ xP) (φ xM),
      atmosTangentialProj_neg, twoPointAvg_comm (atmosVelocity qP _) (atmosVelocity qM _)]; ring
end SwapHelpers

/-- Normal-flip and state-swap invariance `H_{-n}(q⁺, x⁺, q⁻, x⁻) = H_n(q⁻, x⁻, q⁺, x⁺)`. -/
theorem atmosMatrixDissMatrix_neg_swap (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosMatrixDissMatrix γ φ (-n) qPlus xPlus qMinus xMinus =
      atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus := by
  ext r c; simp only [atmosMatrixDissMatrix_apply, atmosMatrixDissAction_neg_swap]

/-- Interface entropy-jump decomposition for `atmosMatrixDissFlux`: pairing left/right entropy
variables across an interface adds `(1 / 2) [[β]]ᵀ H_n [[β]]` to the normal EC pairing. -/
theorem atmosMatrixDissFlux_interface_jump_identity (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    (n : Fin 3 → ℝ) (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ)
    (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    let βMinus := atmosEntropyVars γ φ qMinus xMinus; let βPlus := atmosEntropyVars γ φ qPlus xPlus
    βMinus ⬝ᵥ atmosMatrixDissFlux γ φ n qMinus xMinus qPlus xPlus +
        βPlus ⬝ᵥ atmosMatrixDissFlux γ φ (-n) qPlus xPlus qMinus xMinus =
      (βMinus ⬝ᵥ atmosNormalECFlux γ φ n qMinus xMinus qPlus xPlus +
          βPlus ⬝ᵥ atmosNormalECFlux γ φ (-n) qPlus xPlus qMinus xMinus) +
        (2⁻¹ : ℝ) * ((βPlus - βMinus) ⬝ᵥ
          (atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus *ᵥ (βPlus - βMinus))) := by
  intro βMinus βPlus; rw [atmosMatrixDissFlux_def, atmosMatrixDissFlux_def,
    atmosMatrixDissMatrix_neg_swap, show βMinus - βPlus = -(βPlus - βMinus) by abel,
    Matrix.mulVec_neg]
  simp only [dotProduct_sub, dotProduct_smul, dotProduct_neg, sub_dotProduct, smul_eq_mul]; ring

/-- Nonnegativity of the interface matrix-dissipation entropy term `(1 / 2) [[β]]ᵀ H_n [[β]] ≥ 0`
on admissible left/right state-position pairs for `1 < γ` and unit normal `n`. -/
theorem atmosMatrixDissFlux_interface_dissipation_nonneg {γ : ℝ} (hγ : 1 < γ)
    {φ : (Fin 3 → ℝ) → ℝ} {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {qMinus : Fin 5 → ℝ} {xMinus : Fin 3 → ℝ}
    (hMinus : (qMinus, xMinus) ∈ atmosStatePosAdmissibleSet φ)
    {qPlus : Fin 5 → ℝ} {xPlus : Fin 3 → ℝ}
    (hPlus : (qPlus, xPlus) ∈ atmosStatePosAdmissibleSet φ) :
    let βMinus := atmosEntropyVars γ φ qMinus xMinus; let βPlus := atmosEntropyVars γ φ qPlus xPlus
    0 ≤ (2⁻¹ : ℝ) * ((βPlus - βMinus) ⬝ᵥ
          (atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus *ᵥ (βPlus - βMinus))) ∧
      βMinus ⬝ᵥ atmosNormalECFlux γ φ n qMinus xMinus qPlus xPlus +
          βPlus ⬝ᵥ atmosNormalECFlux γ φ (-n) qPlus xPlus qMinus xMinus ≤
        βMinus ⬝ᵥ atmosMatrixDissFlux γ φ n qMinus xMinus qPlus xPlus +
          βPlus ⬝ᵥ atmosMatrixDissFlux γ φ (-n) qPlus xPlus qMinus xMinus := by
  intro βMinus βPlus
  have hd := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (atmosMatrixDiss_quadForm_nonneg hγ hn hMinus hPlus (βPlus - βMinus))
  have hid := atmosMatrixDissFlux_interface_jump_identity γ φ n qMinus xMinus qPlus xPlus
  exact ⟨hd, by dsimp only at hid; linarith⟩

/-! ### 4. Compiled-Source Discrepancy Counterexamples -/

/-- Verbatim transcription of the printed matrix-dissipation action with velocity jump `[[u]]` in
the acoustic wave weights and `-` signs in the tangential shear momentum and energy terms. -/
def printedAtmosMatrixDissAction (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ)
    (v : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let uAvg : Fin 3 → ℝ := fun i ↦ twoPointAvg (atmosVelocity qMinus i) (atmosVelocity qPlus i)
  let uJmp : Fin 3 → ℝ := fun i ↦ twoPointJump (atmosVelocity qMinus i) (atmosVelocity qPlus i)
  let un := atmosNormalVel n qMinus qPlus
  let cStar := atmosSoundSpeedStar γ φ qMinus xMinus qPlus xPlus
  let pStar := atmosPressureStar γ φ qMinus xMinus qPlus xPlus
  let hStar := atmosEnthalpyStar γ φ qMinus xMinus qPlus xPlus
  let eKinPhi := atmosKinEnergyBar qMinus qPlus / 2 + twoPointAvg (φ xMinus) (φ xPlus)
  let ρLog := Real.logarithmicMean (qMinus 0) (qPlus 0); let T := atmosTangentialProj n
  let w1 := |un - cStar| * (ρLog / (2 * γ)) *
    (v 0 + (∑ i : Fin 3, (uJmp i - cStar * n i) * v (momIdx i)) + (hStar - cStar * un) * v 4)
  let w2 := atmosWaveWeight2 γ φ n qMinus xMinus qPlus xPlus v
  let w3 := |un + cStar| * (ρLog / (2 * γ)) *
    (v 0 + (∑ i : Fin 3, (uJmp i + cStar * n i) * v (momIdx i)) + (hStar + cStar * un) * v 4)
  let vm : Fin 3 → ℝ := fun i ↦ v (momIdx i); let Tu := T *ᵥ uAvg
  let shearMom := (|un| * pStar) • (T *ᵥ (vm - v 4 • uAvg))
  let shearEng := |un| * pStar * ((Tu ⬝ᵥ vm) - (Tu ⬝ᵥ Tu) * v 4)
  ![w1 + w2 + w3,
    w1 * (uAvg 0 - cStar * n 0) + w2 * uAvg 0 + w3 * (uAvg 0 + cStar * n 0) + shearMom 0,
    w1 * (uAvg 1 - cStar * n 1) + w2 * uAvg 1 + w3 * (uAvg 1 + cStar * n 1) + shearMom 1,
    w1 * (uAvg 2 - cStar * n 2) + w2 * uAvg 2 + w3 * (uAvg 2 + cStar * n 2) + shearMom 2,
    w1 * (hStar - cStar * un) + w2 * eKinPhi + w3 * (hStar + cStar * un) + shearEng]

private abbrev errPhi : (Fin 3 → ℝ) → ℝ := sampleAtmosGeopotential
private abbrev errQ1 : Fin 5 → ℝ := ![1, 2, 0, 0, 1431 / 100]
private abbrev errQ2 : Fin 5 → ℝ := ![1, 0, 0, 0, 1231 / 100]
private abbrev errQ3 : Fin 5 → ℝ := ![1, 2, 20, 0, 21431 / 100]
private abbrev errQ4 : Fin 5 → ℝ := ![1, 1, 10, 0, 6156 / 100]
private abbrev errX : Fin 3 → ℝ := ![0, 0, 1]
private abbrev errN : Fin 3 → ℝ := ![1, 0, 0]
private lemma errPhi_X : errPhi errX = 981 / 100 := by
  rw [errPhi, sampleAtmosGeopotential_def]; norm_num [errX, vec3_two]
private lemma errState_adm_press (u1 u2 e p b : ℝ)
    (he : (2 / 5 : ℝ) * (e - (u1 ^ 2 + u2 ^ 2) / 2 - 981 / 100) = p) (hp : 0 < p)
    (hb : 1 / (2 * p) = b) :
    let q : Fin 5 → ℝ := ![1, u1, u2, 0, e]
    (q, errX) ∈ atmosStatePosAdmissibleSet errPhi ∧ atmosPressure (7 / 5) (errPhi errX) q = p ∧
      atmosInvTemp (7 / 5) (errPhi errX) q = b := by
  intro q; have hpr : atmosPressure (7 / 5) (errPhi errX) q = p := by
    rw [atmosPressure_def, errPhi_X, Fin.sum_univ_three]
    simp only [momIdx_zero, momIdx_one, momIdx_two, q, vec5_zero, vec5_one, vec5_two, vec5_three,
      vec5_four]; linear_combination he
  refine ⟨?_, hpr, by rw [atmosInvTemp_def, hpr, ← hb]; norm_num [q, vec5_zero]⟩
  rw [mem_atmosStatePosAdmissibleSet_iff, mem_atmosAdmissibleSet_iff, errPhi_X, Fin.sum_univ_three]
  refine ⟨by norm_num [q, vec5_zero], ?_⟩
  simp only [momIdx_zero, momIdx_one, momIdx_two, q, vec5_zero, vec5_one, vec5_two, vec5_three,
    vec5_four]; linarith [show e - 1 * (981 / 100) - (u1 ^ 2 + u2 ^ 2 + 0 ^ 2) / (2 * 1) =
      (5 / 2) * p by linear_combination (5 / 2) * he]
private lemma errKin_eval (u1 u2 e1 w1 w2 e2 unVal eKinVal : ℝ) (hun : (u1 + w1) / 2 = unVal)
    (heKin : ((u1 + w1) ^ 2 + (u2 + w2) ^ 2) / 4 - (u1 ^ 2 + w1 ^ 2 + u2 ^ 2 + w2 ^ 2) / 4 +
      981 / 100 = eKinVal) :
    let qM : Fin 5 → ℝ := ![1, u1, u2, 0, e1]; let qP : Fin 5 → ℝ := ![1, w1, w2, 0, e2]
    atmosNormalVel errN qM qP = unVal ∧
      atmosKinEnergyBar qM qP / 2 + twoPointAvg (errPhi errX) (errPhi errX) = eKinVal := by
  intro qM qP; constructor
  · rw [atmosNormalVel_def, Fin.sum_univ_three, ← hun]; simp only [twoPointAvg_def,
      atmosVelocity_apply, momIdx_zero, momIdx_one, momIdx_two, errN, qM, qP, vec3_zero, vec3_one,
      vec3_two, vec5_zero, vec5_one, vec5_two, vec5_three]; ring
  · rw [atmosKinEnergyBar_def, atmosVelAvgNormSq_def, atmosVelNormSqAvg_def, twoPointAvg_self,
      errPhi_X, ← heKin]; simp only [Fin.sum_univ_three, twoPointAvg_def, atmosVelocity_apply,
      momIdx_zero, momIdx_one, momIdx_two, qM, qP, vec5_zero, vec5_one, vec5_two, vec5_three]; ring
private lemma errPairA_eval :
    (errQ1, errX) ∈ atmosStatePosAdmissibleSet errPhi ∧
      (errQ2, errX) ∈ atmosStatePosAdmissibleSet errPhi ∧ errN ⬝ᵥ errN = 1 ∧
      atmosPressure (7 / 5) (errPhi errX) errQ1 = 1 ∧
      atmosPressure (7 / 5) (errPhi errX) errQ2 = 1 ∧
      atmosSpecificEntropy (7 / 5) (errPhi errX) errQ1 = 0 ∧
      atmosSpecificEntropy (7 / 5) (errPhi errX) errQ2 = 0 ∧
      atmosEntropyVars (7 / 5) errPhi errQ1 errX = ![1131 / 100, 2, 0, 0, -1] ∧
      atmosEntropyVars (7 / 5) errPhi errQ2 errX = ![1331 / 100, 0, 0, 0, -1] ∧
      atmosEntropyVars (7 / 5) errPhi errQ2 errX - atmosEntropyVars (7 / 5) errPhi errQ1 errX =
        ![2, -2, 0, 0, 0] ∧ Real.logarithmicMean (errQ1 0) (errQ2 0) = 1 ∧
      atmosPressureStar (7 / 5) errPhi errQ1 errX errQ2 errX = 1 ∧
      atmosSoundSpeedStar (7 / 5) errPhi errQ1 errX errQ2 errX = 1 ∧
      atmosNormalVel errN errQ1 errQ2 = 1 ∧
      atmosKinEnergyBar errQ1 errQ2 / 2 + twoPointAvg (errPhi errX) (errPhi errX) = 981 / 100 ∧
      atmosEnthalpyStar (7 / 5) errPhi errQ1 errX errQ2 errX = 1331 / 100 ∧
      atmosEnergyStar (7 / 5) errPhi errQ1 errX errQ2 errX = 1231 / 100 := by
  rcases errState_adm_press 2 0 (1431 / 100) 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    with ⟨hadm1, hp1, hb1⟩
  rcases errState_adm_press 0 0 (1231 / 100) 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    with ⟨hadm2, hp2, hb2⟩
  have hs1 : atmosSpecificEntropy (7 / 5) (errPhi errX) errQ1 = 0 := by
    rw [atmosSpecificEntropy_def, hp1]; simp
  have hs2 : atmosSpecificEntropy (7 / 5) (errPhi errX) errQ2 = 0 := by
    rw [atmosSpecificEntropy_def, hp2]; simp
  have hβ : ∀ (q : Fin 5 → ℝ) (β0 : ℝ), q 0 = 1 → q 2 = 0 → q 3 = 0 →
      atmosSpecificEntropy (7 / 5) (errPhi errX) q = 0 →
      atmosInvTemp (7 / 5) (errPhi errX) q = 1 / 2 → 7 / 2 - (q 1) ^ 2 / 2 + 981 / 100 = β0 →
      atmosEntropyVars (7 / 5) errPhi q errX = ![β0, q 1, 0, 0, -1] := by
    intro q β0 hq0 hq2 hq3 hs hb hβ0
    refine fin5_ext ?_ (fun i ↦ ?_) (by rw [atmosEntropyVars_four, hb]; norm_num [vec5_four])
    · rw [atmosEntropyVars_zero, hs, hb, errPhi_X, Fin.sum_univ_three]
      simp only [atmosVelocity_apply, momIdx_zero, momIdx_one, momIdx_two, hq0, hq2, hq3,
        vec5_zero]; linear_combination hβ0
    · fin_cases i <;> · rw [atmosEntropyVars_momIdx, hb]; simp [atmosVelocity_apply, hq0, hq2, hq3]
  have hβ1 := hβ errQ1 (1131 / 100) rfl rfl rfl hs1 hb1 (by norm_num [vec5_one])
  have hβ2 := hβ errQ2 (1331 / 100) rfl rfl rfl hs2 hb2 (by norm_num [vec5_one])
  have hρLog : Real.logarithmicMean (errQ1 0) (errQ2 0) = 1 := Real.logarithmicMean_self zero_le_one
  have hbLog : Real.logarithmicMean (atmosInvTemp (7 / 5) (errPhi errX) errQ1)
      (atmosInvTemp (7 / 5) (errPhi errX) errQ2) = 1 / 2 := by
    rw [hb1, hb2]; exact Real.logarithmicMean_self (by norm_num)
  have hpStar : atmosPressureStar (7 / 5) errPhi errQ1 errX errQ2 errX = 1 := by
    rw [atmosPressureStar_def, hb1, hb2, twoPointAvg_def, twoPointAvg_def]; norm_num [vec5_zero]
  rcases errKin_eval 2 0 (1431 / 100) 0 0 (1231 / 100) 1 (981 / 100) (by norm_num) (by norm_num)
    with ⟨hun, heKin⟩
  refine ⟨hadm1, hadm2, by simp [dotProduct, Fin.sum_univ_three], hp1, hp2, hs1, hs2, hβ1, hβ2, ?_,
    hρLog, hpStar, by rw [atmosSoundSpeedStar_def, hpStar, hρLog]; norm_num, hun, heKin,
    by rw [atmosEnthalpyStar_def, hbLog, add_assoc, heKin]; norm_num, ?_⟩
  · rw [hβ1, hβ2]; refine fin5_ext (by norm_num [vec5_zero]) (fun i ↦ ?_) (by norm_num [vec5_four])
    fin_cases i <;> norm_num [vec5_one, vec5_two, vec5_three]
  · rw [atmosEnergyStar_def, hbLog, atmosVelAvgNormSq_def, atmosVelNormSqAvg_def, twoPointAvg_self,
      errPhi_X]; simp only [Fin.sum_univ_three, twoPointAvg_def, atmosVelocity_apply]; norm_num
private lemma errPairB_shear_neg :
    let jmpβ' := atmosEntropyVars (7 / 5) errPhi errQ4 errX -
      atmosEntropyVars (7 / 5) errPhi errQ3 errX
    (errQ3, errX) ∈ atmosStatePosAdmissibleSet errPhi ∧
      (errQ4, errX) ∈ atmosStatePosAdmissibleSet errPhi ∧ (∀ i : Fin 3, jmpβ' (momIdx i) = 0) ∧
      jmpβ' ⬝ᵥ printedAtmosMatrixDissAction (7 / 5) errPhi errN errQ3 errX errQ4 errX jmpβ' <
        0 := by
  intro jmpβ'
  rcases errState_adm_press 2 20 (21431 / 100) 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    with ⟨hadm3, hp3, hb3⟩
  rcases errState_adm_press 1 10 (6156 / 100) (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
    with ⟨hadm4, hp4, hb4⟩
  let l₂ := Real.log 2; let c₀ := Real.sqrt (2 / 3); let bLog := Real.logarithmicMean (1 / 2) 1
  have hs3 : atmosSpecificEntropy (7 / 5) (errPhi errX) errQ3 = 0 := by
    rw [atmosSpecificEntropy_def, hp3]; simp
  have hs4 : atmosSpecificEntropy (7 / 5) (errPhi errX) errQ4 = -l₂ := by
    rw [atmosSpecificEntropy_def, hp4]; simp [Real.log_inv, l₂]
  have hjmpB_mom : ∀ i : Fin 3, jmpβ' (momIdx i) = 0 := fun i ↦ by
    fin_cases i <;> · simp only [jmpβ', Pi.sub_apply, atmosEntropyVars_momIdx, hb3, hb4,
      atmosVelocity_apply]; norm_num [vec5_zero, vec5_one, vec5_two, vec5_three]
  have hjmpB_4 : jmpβ' 4 = -1 := by
    simp only [jmpβ', Pi.sub_apply, atmosEntropyVars_four, hb3, hb4]; norm_num
  have hjmpB_0 : jmpβ' 0 = (5 / 2 : ℝ) * l₂ + 11081 / 100 := by
    dsimp only [jmpβ', Pi.sub_apply]; rw [atmosEntropyVars_zero, atmosEntropyVars_zero, hs3, hs4,
      hb3, hb4, errPhi_X]; simp only [Fin.sum_univ_three, atmosVelocity_apply]; norm_num; ring
  have hρLogB : Real.logarithmicMean (errQ3 0) (errQ4 0) = 1 :=
    Real.logarithmicMean_self zero_le_one
  rcases errKin_eval 2 20 (21431 / 100) 1 10 (6156 / 100) (3 / 2) (11081 / 100) (by norm_num)
    (by norm_num) with ⟨hunB, heKinB⟩
  have hpStarB : atmosPressureStar (7 / 5) errPhi errQ3 errX errQ4 errX = 2 / 3 := by
    rw [atmosPressureStar_def, hb3, hb4, twoPointAvg_def, twoPointAvg_def]; norm_num [vec5_zero]
  have hcStarB : atmosSoundSpeedStar (7 / 5) errPhi errQ3 errX errQ4 errX = c₀ := by
    rw [atmosSoundSpeedStar_def, hpStarB, hρLogB, div_one]
  have hhStarB : atmosEnthalpyStar (7 / 5) errPhi errQ3 errX errQ4 errX =
      7 / (4 * bLog) + 11081 / 100 := by
    rw [atmosEnthalpyStar_def, hb3, hb4, add_assoc, heKinB]; norm_num; ring
  have hb_lo : 1 / 2 ≤ bLog := le_trans (by norm_num)
    (Real.min_le_logarithmicMean (by norm_num) (by norm_num))
  have hb_hi : bLog ≤ 1 := le_trans (Real.logarithmicMean_le_max (by norm_num) (by norm_num))
    (by norm_num)
  have hinv_lo : (7 / 4 : ℝ) ≤ 7 / (4 * bLog) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hinv_hi : 7 / (4 * bLog) ≤ 7 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hlog_lo : 0 ≤ l₂ := Real.log_nonneg (by norm_num)
  have hlog_hi : l₂ ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hc_lo : 0 ≤ c₀ := Real.sqrt_nonneg _
  have hc_hi : c₀ ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  have hprintB_eq : jmpβ' ⬝ᵥ printedAtmosMatrixDissAction (7 / 5) errPhi errN errQ3 errX errQ4
      errX jmpβ' = (3 / 2 - c₀) * (5 / 14) * ((5 / 2) * l₂ - 7 / (4 * bLog) + (3 / 2) * c₀) ^ 2 +
        (3 / 7) * ((5 / 2) * l₂) ^ 2 +
        (3 / 2 + c₀) * (5 / 14) * ((5 / 2) * l₂ - 7 / (4 * bLog) - (3 / 2) * c₀) ^ 2 - 225 := by
    rw [dotProduct_fin5, show (∑ i : Fin 3, jmpβ' (momIdx i) * printedAtmosMatrixDissAction (7 / 5)
      errPhi errN errQ3 errX errQ4 errX jmpβ' (momIdx i)) = 0 from
      Finset.sum_eq_zero fun i _ ↦ by rw [hjmpB_mom i, zero_mul], add_zero]
    dsimp only [printedAtmosMatrixDissAction]; rw [vec5_zero, vec5_four, atmosWaveWeight2_def]
    have hTu : (atmosTangentialProj errN *ᵥ
        fun j ↦ twoPointAvg (atmosVelocity errQ3 j) (atmosVelocity errQ4 j)) ⬝ᵥ
        (atmosTangentialProj errN *ᵥ
          fun j ↦ twoPointAvg (atmosVelocity errQ3 j) (atmosVelocity errQ4 j)) = 225 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, atmosTangentialProj_apply,
        twoPointAvg_def, atmosVelocity_apply]; norm_num
    rw [hTu, show (atmosTangentialProj errN *ᵥ
      fun j ↦ twoPointAvg (atmosVelocity errQ3 j) (atmosVelocity errQ4 j)) ⬝ᵥ
      (fun i ↦ jmpβ' (momIdx i)) = 0 by simp [dotProduct, hjmpB_mom]]
    simp only [hjmpB_mom, mul_zero, Finset.sum_const_zero, add_zero, hjmpB_0, hjmpB_4, hunB,
      hcStarB, hρLogB, hpStarB, hhStarB, heKinB, abs_of_nonneg (by linarith : 0 ≤ 3 / 2 - c₀),
      abs_of_nonneg (by linarith : 0 ≤ 3 / 2 + c₀)]; norm_num; ring
  refine ⟨hadm3, hadm4, hjmpB_mom, ?_⟩; rw [hprintB_eq]
  have hsq1 : ((5 / 2) * l₂ - 7 / (4 * bLog) + (3 / 2) * c₀) ^ 2 ≤ (7 / 2) ^ 2 := by
    nlinarith only [hlog_lo, hlog_hi, hinv_lo, hinv_hi, hc_lo, hc_hi]
  have hsq3 : ((5 / 2) * l₂ - 7 / (4 * bLog) - (3 / 2) * c₀) ^ 2 ≤ 5 ^ 2 := by
    nlinarith only [hlog_lo, hlog_hi, hinv_lo, hinv_hi, hc_lo, hc_hi]
  have hw1 : (3 / 2 - c₀) * (5 / 14) * ((5 / 2) * l₂ - 7 / (4 * bLog) + (3 / 2) * c₀) ^ 2 ≤
      (3 / 2) * (5 / 14) * (7 / 2) ^ 2 := by nlinarith only [hc_lo, hc_hi, hsq1]
  have hw3 : (3 / 2 + c₀) * (5 / 14) * ((5 / 2) * l₂ - 7 / (4 * bLog) - (3 / 2) * c₀) ^ 2 ≤
      (5 / 2) * (5 / 14) * 5 ^ 2 := by nlinarith only [hc_lo, hc_hi, hsq3]
  have hw2 : ((5 / 2) * l₂) ^ 2 ≤ (5 / 2) ^ 2 := by nlinarith only [hlog_lo, hlog_hi]
  linarith only [hw1, hw2, hw3]

/-- Counterexample refuting the reversed `≤` surface shuffle inequality on concrete admissible 3D
atmospheric Euler states (`γ = 7 / 5`, `φ = sampleAtmosGeopotential`): the entropy-stable flux
`atmosMatrixDissFlux` satisfies the strict dissipative `>` inequality (`0 < 10 / 7`). -/
theorem erratum_reversed_surface_shuffle :
    let γ : ℝ := 7 / 5; let φ := sampleAtmosGeopotential
    let n : Fin 3 → ℝ := ![1, 0, 0]; let x : Fin 3 → ℝ := ![0, 0, 1]
    let q₁ : Fin 5 → ℝ := ![1, 2, 0, 0, 1431 / 100]
    let q₂ : Fin 5 → ℝ := ![1, 0, 0, 0, 1231 / 100]
    (q₁, x) ∈ atmosStatePosAdmissibleSet φ ∧ (q₂, x) ∈ atmosStatePosAdmissibleSet φ ∧
      n ⬝ᵥ n = 1 ∧ atmosEntropyVars γ φ q₂ x - atmosEntropyVars γ φ q₁ x ≠ 0 ∧
      ∑ i : Fin 3, n i * (atmosEntropyFlux γ φ i q₂ x - atmosEntropyFlux γ φ i q₁ x) <
        atmosEntropyVars γ φ q₁ x ⬝ᵥ atmosMatrixDissFlux γ φ n q₁ x q₂ x +
          atmosEntropyVars γ φ q₂ x ⬝ᵥ atmosMatrixDissFlux γ φ (-n) q₂ x q₁ x ∧
      ¬(atmosEntropyVars γ φ q₁ x ⬝ᵥ atmosMatrixDissFlux γ φ n q₁ x q₂ x +
          atmosEntropyVars γ φ q₂ x ⬝ᵥ atmosMatrixDissFlux γ φ (-n) q₂ x q₁ x ≤
        ∑ i : Fin 3, n i * (atmosEntropyFlux γ φ i q₂ x - atmosEntropyFlux γ φ i q₁ x)) := by
  intro γ φ n x q₁ q₂
  rw [show q₁ = errQ1 from rfl, show q₂ = errQ2 from rfl, show x = errX from rfl,
    show n = errN from rfl, show γ = 7 / 5 from rfl, show φ = errPhi from rfl]
  rcases errPairA_eval with
    ⟨hadm1, hadm2, hn, hp1, hp2, hs1, hs2, hβ1, hβ2, hjmp, hρLog, hpStar, hcStar, hun, _, _, heStar⟩
  have hjmp_ne : atmosEntropyVars (7 / 5) errPhi errQ2 errX -
      atmosEntropyVars (7 / 5) errPhi errQ1 errX ≠ 0 := by
    rw [hjmp]; intro h; have h0 := congr_fun h 0; norm_num [vec5_zero] at h0
  have hζ : ∑ i : Fin 3, errN i * (atmosEntropyFlux (7 / 5) errPhi i errQ2 errX -
      atmosEntropyFlux (7 / 5) errPhi i errQ1 errX) = 0 := by
    simp [atmosEntropyFlux_def, atmosEntropy_def, hs1, hs2]
  have hec : atmosEntropyVars (7 / 5) errPhi errQ1 errX ⬝ᵥ
      atmosNormalECFlux (7 / 5) errPhi errN errQ1 errX errQ2 errX +
      atmosEntropyVars (7 / 5) errPhi errQ2 errX ⬝ᵥ
      atmosNormalECFlux (7 / 5) errPhi (-errN) errQ2 errX errQ1 errX = 0 := by
    rw [hβ1, hβ2, dotProduct_fin5, dotProduct_fin5]
    simp only [Fin.sum_univ_three, momIdx_zero, momIdx_one, momIdx_two, vec5_zero, vec5_one,
      vec5_two, vec5_three, vec5_four, atmosNormalECFlux_apply, Pi.neg_apply, errN, vec3_zero,
      vec3_one, vec3_two, one_mul, neg_zero, zero_mul, add_zero, atmosECFlux_apply,
      atmosEulerLeftFlux_apply]
    rw [atmosECCoreFlux_zero, atmosECCoreFlux_zero, atmosECCoreFlux_four, atmosECCoreFlux_four,
      show (1 : Fin 5) = momIdx 0 from rfl, atmosECCoreFlux_momIdx, Fin.castSucc_zero, atmosH_zero,
      atmosH_zero, atmosH_momIdx, show (4 : Fin 5).castSucc = 4 from rfl, atmosH_four, atmosH_four]
    simp only [atmosMassFluxStar_comm errQ1 errQ2, atmosMassFluxStar_def, hρLog,
      atmosPressureStar_comm _ _ errQ1 errX errQ2 errX, hpStar,
      atmosEnergyStar_comm _ _ errQ1 errX errQ2 errX, heStar, twoPointJump_self, hp1, hp2,
      twoPointAvg_def, atmosVelocity_apply, momIdx_zero]
    norm_num [vec5_zero, vec5_one, vec5_four]
  have hquad : (![2, -2, 0, 0, 0] : Fin 5 → ℝ) ⬝ᵥ
      (atmosMatrixDissMatrix (7 / 5) errPhi errN errQ1 errX errQ2 errX *ᵥ ![2, -2, 0, 0, 0]) =
      20 / 7 := by
    rw [dotProduct_atmosMatrixDissMatrix_mulVec _ _ hn errQ1 errX errQ2 errX]; dsimp only
    rw [hun, hcStar, hρLog, hpStar]; simp only [Fin.sum_univ_three, momIdx_zero, momIdx_one,
      momIdx_two, vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four, Matrix.mulVec, dotProduct,
      atmosTangentialProj_apply, twoPointAvg_def, atmosVelocity_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, errN, vec3_zero, vec3_one, vec3_two]; norm_num
  have htot : atmosEntropyVars (7 / 5) errPhi errQ1 errX ⬝ᵥ
      atmosMatrixDissFlux (7 / 5) errPhi errN errQ1 errX errQ2 errX +
      atmosEntropyVars (7 / 5) errPhi errQ2 errX ⬝ᵥ
      atmosMatrixDissFlux (7 / 5) errPhi (-errN) errQ2 errX errQ1 errX = 10 / 7 := by
    rw [atmosMatrixDissFlux_interface_jump_identity, hec, hjmp, hquad]; norm_num
  refine ⟨hadm1, hadm2, hn, hjmp_ne, ?_, ?_⟩ <;> { rw [hζ, htot]; norm_num }

/-- Counterexample refuting the three printed matrix-dissipation discrepancies on explicit
admissible 3D atmospheric Euler state pairs (`γ = 7 / 5`, `φ = sampleAtmosGeopotential`,
orthonormal frame `n = ![1, 0, 0], m = ![0, 1, 0], ell = ![0, 0, 1]`):
1. `R_nᵀ |Λ_n| T_n R_n` differs from `R_n |Λ_n| T_n R_nᵀ` both as a matrix and on `[[β]]`.
2. On `(q₁, q₂)` with zero shear, `[[u]]` in `w₁, w₃` gives negative dissipation `-40 / 7 < 0`.
3. On `(q₃, q₄)` with zero momentum jump, `-` shear signs give strictly negative dissipation. -/
theorem erratum_appendixA_printed_formulas :
    let γ : ℝ := 7 / 5; let φ := sampleAtmosGeopotential
    let n : Fin 3 → ℝ := ![1, 0, 0]; let m : Fin 3 → ℝ := ![0, 1, 0]
    let ell : Fin 3 → ℝ := ![0, 0, 1]; let x : Fin 3 → ℝ := ![0, 0, 1]
    let q₁ : Fin 5 → ℝ := ![1, 2, 0, 0, 1431 / 100]
    let q₂ : Fin 5 → ℝ := ![1, 0, 0, 0, 1231 / 100]
    let q₃ : Fin 5 → ℝ := ![1, 2, 20, 0, 21431 / 100]
    let q₄ : Fin 5 → ℝ := ![1, 1, 10, 0, 6156 / 100]
    let R := atmosRightEigenvectors γ φ n m ell q₁ x q₂ x
    let Λ := atmosAbsEigenvalues γ φ n q₁ x q₂ x; let S := atmosEntropyScaling γ φ q₁ x q₂ x
    let jmpβ := atmosEntropyVars γ φ q₂ x - atmosEntropyVars γ φ q₁ x
    let jmpβ' := atmosEntropyVars γ φ q₄ x - atmosEntropyVars γ φ q₃ x
    (q₁, x) ∈ atmosStatePosAdmissibleSet φ ∧ (q₂, x) ∈ atmosStatePosAdmissibleSet φ ∧
      (q₃, x) ∈ atmosStatePosAdmissibleSet φ ∧ (q₄, x) ∈ atmosStatePosAdmissibleSet φ ∧
      Rᵀ * (Λ * (S * R)) ≠ R * (Λ * (S * Rᵀ)) ∧
      (Rᵀ * (Λ * (S * R))) *ᵥ jmpβ ≠ (R * (Λ * (S * Rᵀ))) *ᵥ jmpβ ∧
      jmpβ ⬝ᵥ printedAtmosMatrixDissAction γ φ n q₁ x q₂ x jmpβ = -40 / 7 ∧
      jmpβ ⬝ᵥ printedAtmosMatrixDissAction γ φ n q₁ x q₂ x jmpβ < 0 ∧
      (∀ i : Fin 3, jmpβ' (momIdx i) = 0) ∧
      jmpβ' ⬝ᵥ printedAtmosMatrixDissAction γ φ n q₃ x q₄ x jmpβ' < 0 := by
  intro γ φ n m ell x q₁ q₂ q₃ q₄ R Λ S jmpβ jmpβ'
  rcases errPairA_eval with
    ⟨hadm1, hadm2, hn, _, _, _, _, _, _, hjmpA, hρLog, hpStar, hcStar, hun, heKin12, hhStar, _⟩
  rcases errPairB_shear_neg with ⟨hadm3, hadm4, hjmpB_mom, hprintB_lt⟩
  have ⟨hm, hell, hnm, hnell, hmell⟩ :
      m ⬝ᵥ m = 1 ∧ ell ⬝ᵥ ell = 1 ∧ errN ⬝ᵥ m = 0 ∧ errN ⬝ᵥ ell = 0 ∧ m ⬝ᵥ ell = 0 := by
    simp [dotProduct, Fin.sum_univ_three, errN, m, ell]
  have hR : R = atmosRightEigenvectors (7 / 5) errPhi errN m ell errQ1 errX errQ2 errX := rfl
  have hΛ : Λ = atmosAbsEigenvalues (7 / 5) errPhi errN errQ1 errX errQ2 errX := rfl
  have hS : S = atmosEntropyScaling (7 / 5) errPhi errQ1 errX errQ2 errX := rfl
  have hjmp : jmpβ = ![2, -2, 0, 0, 0] := hjmpA
  have hgood0 : ((R * (Λ * (S * Rᵀ))) *ᵥ jmpβ) 0 = -10 / 7 := by
    rw [hR, hΛ, hS,
      atmosRightEigenvectors_mulVec_eq_atmosMatrixDissAction _ _ hn hm hell hnm hnell hmell, hjmp,
      atmosMatrixDissAction_zero, atmosWaveWeight1_def, atmosWaveWeight2_def, atmosWaveWeight3_def]
    dsimp only; rw [hun, hcStar, hρLog]; simp only [Fin.sum_univ_three, momIdx_zero, momIdx_one,
      momIdx_two, vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four, twoPointAvg_def,
      atmosVelocity_apply, errN, vec3_zero, vec3_one, vec3_two]; norm_num
  have hbad0 : ((Rᵀ * (Λ * (S * R))) *ᵥ jmpβ) 0 = 1231 / 28 := by
    rw [twoPointAvg_self] at heKin12
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hR, hΛ, hS, hjmp,
      atmosAbsEigenvalues_def, atmosEntropyScaling_def]
    dsimp only
    simp only [atmosRightEigenvectors_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, hcStar,
      hhStar, hun, heKin12, hpStar, vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four,
      twoPointAvg_self, twoPointAvg_def, atmosVelocity_apply, momIdx_zero, momIdx_one, momIdx_two,
      errN, m, ell, vec3_zero, vec3_one, vec3_two]
    norm_num
  have hvec_ne : (Rᵀ * (Λ * (S * R))) *ᵥ jmpβ ≠ (R * (Λ * (S * Rᵀ))) *ᵥ jmpβ := fun heq ↦ by
    have h0 := congr_fun heq 0; rw [hbad0, hgood0] at h0; norm_num at h0
  have hprintA : jmpβ ⬝ᵥ printedAtmosMatrixDissAction γ φ n q₁ x q₂ x jmpβ = -40 / 7 := by
    rw [hjmp, show γ = 7 / 5 from rfl, show φ = errPhi from rfl, show n = errN from rfl,
      show q₁ = errQ1 from rfl, show q₂ = errQ2 from rfl, show x = errX from rfl, dotProduct_fin5]
    simp only [Fin.sum_univ_three, momIdx_zero, momIdx_one, momIdx_two, vec5_zero, vec5_one,
      vec5_two, vec5_three, vec5_four, zero_mul, add_zero]
    dsimp only [printedAtmosMatrixDissAction]; rw [atmosWaveWeight2_def, hun, hcStar, hρLog, hpStar]
    simp only [Fin.sum_univ_three, momIdx_zero, momIdx_one, momIdx_two, vec5_zero, vec5_one,
      vec5_two, vec5_three, vec5_four, Matrix.mulVec, dotProduct, atmosTangentialProj_apply,
      twoPointAvg_def, twoPointJump_def, atmosVelocity_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, errN, vec3_zero, vec3_one, vec3_two]; norm_num
  exact ⟨hadm1, hadm2, hadm3, hadm4, fun heq ↦ hvec_ne (congr_arg (· *ᵥ jmpβ) heq), hvec_ne,
    hprintA, by rw [hprintA]; norm_num, hjmpB_mom, hprintB_lt⟩

end
end Papers.arxiv_2110_15920
