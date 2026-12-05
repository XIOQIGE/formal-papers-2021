module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Michel Grundland, "Symmetries and
   Riemann Invariants", arXiv:2108.04767 (v1), https://arxiv.org/abs/2108.04767. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Papers.arxiv_2108_04767.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Coordinate Rectification and Conditional Symmetry System

This module formalizes the coordinate rectification of horizontal space-shear symmetry vector
fields, the characterization of invariant manifolds in rectified coordinates, the transformed
hydrodynamic-type PDE system, and the overdetermined conditional symmetry system for multiple
Riemann `k`-waves from A. Michel Grundland, *Symmetries and Riemann Invariants*
(`arXiv:2108.04767v1`, Section 2, Part 2).

All definitions and proofs in this module rely solely on standard Lean axioms.

## Source correspondence

- `transverseIdx`, `sum_fin_split`, `fin_ext_split`: splitting of spatial coordinates into leading
  indices `1, ..., k` and transverse indices `k + 1, ..., p` (`conference_pavel2021.tex`, lines
  376–397).
- `canonicalSymmetryDir`, `canonicalSymmetryField`, `linearIndependent_canonicalSymmetryField`,
  `sum_lam_mul_canonicalSymmetryDir_eq_zero`, `lieBracket_canonicalSymmetryField`: canonical
  symmetry vector fields `X_a = ∂/∂x^a - ∑_{ℓ,j=1}^k (Λ⁻¹)^ℓ_j λ^j_a ∂/∂x^ℓ`, their linear
  independence, wave orthogonality `λ^j_i ξ^i_a = 0`, and pairwise commutativity (`eqs. (2.11),
  (2.13)`, lines 376–397; note the slide writes subscript `i, j = 1` on the summation sign where
  the summed index in the summand is `ℓ, j = 1`).
- `rectifiedSpaceCoord`, `rectifyingCoordMap`, `invRectifiedSpaceCoord`, `invRectifyingCoordMap`,
  `rectifyingCoordEquiv`, `rectifyingOpenPartialHomeomorph`,
  `fderiv_rectifyingCoordMap_canonicalSymmetryField`, `pullback_rectifyingCoordMap_transverse`:
  rectifying coordinates `(x̄^1, ..., x̄^k, x̄^{k+1}, ..., x̄^p, ū) = (r^1(x, u), ..., r^k(x, u),
  x^{k+1}, ..., x^p, u)`, explicit closed-form inverse and `C^n` partial diffeomorphism structure,
  and rectification `X_a = ∂/∂x̄^a` (`eqs. (2.12)–(2.13)`, lines 389–397).
- `leadingProj`, `SatisfiesRectifiedInvariance`,
  `satisfiesRectifiedInvariance_of_leadingProfile`,
  `exists_leadingProfile_of_satisfiesRectifiedInvariance`,
  `satisfiesRectifiedInvariance_univ_iff`,
  `rectifiedGraph_mem_leadingProfile_iff_satisfiesKWaveEq`: invariant manifold `ū = f(x̄^1, ...,
  x̄^k)` as the general solution of the invariance conditions `ū_{k+1} = ... = ū_p = 0`, and
  equivalence with the Riemann `k`-wave equation (`eqs. (2.14)–(2.15)`, lines 398–413).
- `totalRiemannDeriv`, `rectifiedSystemMatrix`, `hydrodynamicSum_eq_rectifiedSystemSum`,
  `totalRiemannDeriv_eq_phiMatrix_inv_mul_lam`, `rectifiedPhiMatrix`,
  `SatisfiesConditionalSymmetrySystem`,
  `satisfiesHydrodynamicSystem_iff_conditionalSymmetrySystem`,
  `satisfiesHydrodynamicSystem_kWave_iff_conditionalSymmetrySystem`: transformed PDE
  `Ā^i(x̄, ū, ū_{x̄}) ū_i = 0`, evaluation
  `(Dr^i/Dx^j)|_{ū_{k+1}=...=ū_p=0} = (φ⁻¹)^i_ℓ λ^ℓ_j` (noting the slide writes superscripts
  `ū^{k+1}=...=ū^p=0` on line 421 for the partial derivatives `ū_{k+1}=...=ū_p=0`), and
  equivalence with the overdetermined conditional symmetry system (`eqs. (2.16)–(2.17)`, lines
  414–437).

## Formalization Notes

None (minor typographic slide subscripts/superscripts in `eq. (2.11)` and line 421 are noted in
`Source correspondence` above).
-/

public section

namespace Papers.arxiv_2108_04767

open scoped Matrix

/-! ### Leading and transverse spatial index splitting -/

/-- Embedding of the transverse index `a : Fin (p - k)` into `Fin p` as `k + a.1`. -/
def transverseIdx {p k : ℕ} (hk : k ≤ p) (a : Fin (p - k)) : Fin p := ⟨k + a.1, by omega⟩

/-- Unapplied functional definition of `transverseIdx`. -/
theorem transverseIdx_def {p k : ℕ} (hk : k ≤ p) :
    transverseIdx hk = fun a : Fin (p - k) ↦ ⟨k + a.1, by omega⟩ := by rfl

/-- Underlying natural number value of `transverseIdx hk a`. -/
@[simp, grind =]
theorem transverseIdx_val {p k : ℕ} (hk : k ≤ p) (a : Fin (p - k)) :
    (transverseIdx hk a).1 = k + a.1 := by rfl

/-- Injectivity of `transverseIdx hk`. -/
theorem transverseIdx_injective {p k : ℕ} (hk : k ≤ p) :
    Function.Injective (transverseIdx hk) := fun _ _ hab ↦ by
  ext; have h := congrArg Fin.val hab; simp only [transverseIdx_val] at h; omega

/-- Equality characterization for `transverseIdx hk`. -/
@[simp]
theorem transverseIdx_inj {p k : ℕ} (hk : k ≤ p) {a b : Fin (p - k)} :
    transverseIdx hk a = transverseIdx hk b ↔ a = b := (transverseIdx_injective hk).eq_iff

/-- Leading indices `Fin.castLE hk ℓ` and transverse indices `transverseIdx hk a` are disjoint. -/
@[simp]
theorem castLE_ne_transverseIdx {p k : ℕ} (hk : k ≤ p) (ℓ : Fin k) (a : Fin (p - k)) :
    Fin.castLE hk ℓ ≠ transverseIdx hk a := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [Fin.val_castLE, transverseIdx_val] at hv; omega

/-- Transverse indices `transverseIdx hk a` and leading indices `Fin.castLE hk ℓ` are disjoint. -/
@[simp]
theorem transverseIdx_ne_castLE {p k : ℕ} (hk : k ≤ p) (a : Fin (p - k)) (ℓ : Fin k) :
    transverseIdx hk a ≠ Fin.castLE hk ℓ := (castLE_ne_transverseIdx hk ℓ a).symm

private def finSplitEquiv {p k : ℕ} (hk : k ≤ p) : Fin k ⊕ Fin (p - k) ≃ Fin p :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

/-- Splits a finite sum over `Fin p` into its leading `k` terms and transverse `p - k` terms. -/
theorem sum_fin_split {M : Type*} [AddCommMonoid M] {p k : ℕ} (hk : k ≤ p) (g : Fin p → M) :
    ∑ i : Fin p, g i =
      (∑ ℓ : Fin k, g (Fin.castLE hk ℓ)) + ∑ a : Fin (p - k), g (transverseIdx hk a) := by
  rw [← Equiv.sum_comp (finSplitEquiv hk) g, Fintype.sum_sum_type]; rfl

/-- Extensionality on `Fin p → α` via leading `Fin k` and transverse `Fin (p - k)` indices. -/
theorem fin_ext_split {α : Type*} {p k : ℕ} (hk : k ≤ p) {v w : Fin p → α}
    (hlead : ∀ ℓ : Fin k, v (Fin.castLE hk ℓ) = w (Fin.castLE hk ℓ))
    (htrans : ∀ a : Fin (p - k), v (transverseIdx hk a) = w (transverseIdx hk a)) : v = w := by
  ext i
  by_cases hi : i.1 < k
  · exact (congrArg v (by ext; rfl : i = Fin.castLE hk ⟨i.1, hi⟩)).trans
      ((hlead _).trans (congrArg w (by ext; rfl)).symm)
  · rw [show i = transverseIdx hk ⟨i.1 - k, by omega⟩ by ext; simp; omega, htrans]

/-! ### Canonical horizontal symmetry vector fields -/

/-- Spatial direction vector `ξ_a(u)` of the `a`-th canonical horizontal symmetry generator
`∂/∂x^{k+a} - ∑_{ℓ,j=1}^k (Λ(u)⁻¹)^ℓ_j λ^j_{k+a}(u) ∂/∂x^ℓ`. -/
noncomputable def canonicalSymmetryDir {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (a : Fin (p - k)) (u : Fin q → ℝ) : Fin p → ℝ :=
  Pi.single (transverseIdx hk a) 1 -
    ∑ ℓ : Fin k, (∑ j : Fin k, (leadingWaveMatrix hk lam u)⁻¹ ℓ j * lam j u (transverseIdx hk a)) •
      Pi.single (Fin.castLE hk ℓ) 1

/-- Unapplied functional definition of `canonicalSymmetryDir`. -/
theorem canonicalSymmetryDir_def {p q k : ℕ} (hk : k ≤ p) :
    canonicalSymmetryDir (q := q) hk = fun lam a u ↦
      Pi.single (transverseIdx hk a) 1 -
        ∑ ℓ : Fin k,
          (∑ j : Fin k, (leadingWaveMatrix hk lam u)⁻¹ ℓ j * lam j u (transverseIdx hk a)) •
            Pi.single (Fin.castLE hk ℓ) 1 := by rfl

/-- Leading coordinate `Fin.castLE hk ℓ` of `canonicalSymmetryDir hk lam a u`. -/
@[simp, grind =]
theorem canonicalSymmetryDir_castLE {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (a : Fin (p - k)) (u : Fin q → ℝ) (ℓ : Fin k) :
    canonicalSymmetryDir hk lam a u (Fin.castLE hk ℓ) =
      -∑ j : Fin k, (leadingWaveMatrix hk lam u)⁻¹ ℓ j * lam j u (transverseIdx hk a) := by
  simp [canonicalSymmetryDir, Pi.single_apply, Fin.castLE_inj]

/-- Transverse coordinate `transverseIdx hk b` of `canonicalSymmetryDir hk lam a u`. -/
@[simp, grind =]
theorem canonicalSymmetryDir_transverseIdx {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (a b : Fin (p - k)) (u : Fin q → ℝ) :
    canonicalSymmetryDir hk lam a u (transverseIdx hk b) = if b = a then 1 else 0 := by
  simp [canonicalSymmetryDir, Pi.single_apply]

/-- Canonical horizontal symmetry vector field `X_a` on `(Fin p → ℝ) × (Fin q → ℝ)` built from
`canonicalSymmetryDir hk lam a`. -/
noncomputable def canonicalSymmetryField {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (a : Fin (p - k)) :
    (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin q → ℝ) :=
  spaceShearField (canonicalSymmetryDir hk lam a)

/-- Unapplied functional definition of `canonicalSymmetryField`. -/
theorem canonicalSymmetryField_def {p q k : ℕ} (hk : k ≤ p) :
    canonicalSymmetryField (q := q) hk =
      fun lam a ↦ spaceShearField (canonicalSymmetryDir hk lam a) := by rfl

/-- Evaluation of `canonicalSymmetryField` at `xu : (Fin p → ℝ) × (Fin q → ℝ)`. -/
@[simp, grind =]
theorem canonicalSymmetryField_apply {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (a : Fin (p - k))
    (xu : (Fin p → ℝ) × (Fin q → ℝ)) :
    canonicalSymmetryField hk lam a xu = (canonicalSymmetryDir hk lam a xu.2, 0) := by
  simp [canonicalSymmetryField]

/-- The `p - k` spatial symmetry directions `canonicalSymmetryDir hk lam a u` are linearly
independent over `ℝ` at every state `u`. -/
theorem linearIndependent_canonicalSymmetryDir {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) :
    LinearIndependent ℝ (fun a : Fin (p - k) ↦ canonicalSymmetryDir hk lam a u) :=
  Fintype.linearIndependent_iff.mpr fun _ hc b ↦ by simpa using congrFun hc (transverseIdx hk b)

/-- The `p - k` canonical symmetry vector fields `canonicalSymmetryField hk lam a xu` are linearly
independent over `ℝ` at every state-space point `xu`. -/
theorem linearIndependent_canonicalSymmetryField {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (xu : (Fin p → ℝ) × (Fin q → ℝ)) :
    LinearIndependent ℝ (fun a : Fin (p - k) ↦ canonicalSymmetryField hk lam a xu) :=
  Fintype.linearIndependent_iff.mpr fun _ hc b ↦ by
    simpa [Prod.fst_sum] using congrFun (congrArg Prod.fst hc) (transverseIdx hk b)

/-- Wave orthogonality `∑ i, lam m u i * canonicalSymmetryDir hk lam a u i = 0` whenever the
leading `k × k` wave matrix `leadingWaveMatrix hk lam u` is invertible. -/
theorem sum_lam_mul_canonicalSymmetryDir_eq_zero {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {u : Fin q → ℝ}
    (hΛ : IsUnit (leadingWaveMatrix hk lam u)) (m : Fin k) (a : Fin (p - k)) :
    ∑ i : Fin p, lam m u i * canonicalSymmetryDir hk lam a u i = 0 := by
  have hmul : leadingWaveMatrix hk lam u * (leadingWaveMatrix hk lam u)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΛ)
  rw [sum_fin_split hk]
  simp only [canonicalSymmetryDir_castLE, canonicalSymmetryDir_transverseIdx, mul_neg,
    Finset.sum_neg_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  have hlead : ∑ ℓ : Fin k, lam m u (Fin.castLE hk ℓ) *
      ∑ j : Fin k, (leadingWaveMatrix hk lam u)⁻¹ ℓ j * lam j u (transverseIdx hk a) =
      lam m u (transverseIdx hk a) := by
    trans ∑ j : Fin k, (leadingWaveMatrix hk lam u * (leadingWaveMatrix hk lam u)⁻¹) m j *
      lam j u (transverseIdx hk a)
    · simp_rw [Matrix.mul_apply, leadingWaveMatrix_apply, Finset.mul_sum, Finset.sum_mul,
        mul_assoc]; exact Finset.sum_comm
    · rw [hmul]; simp [Matrix.one_apply]
  rw [hlead, neg_add_cancel]

/-- Any two horizontal space-shear vector fields `(x, u) ↦ (ξ(u), 0)` and `(x, u) ↦ (η(u), 0)`
whose components depend only on `u` have vanishing Lie bracket at every `(x, u)` where `ξ` and `η`
are differentiable at `u`. -/
theorem lieBracket_spaceShearField {p q : ℕ} {xi eta : (Fin q → ℝ) → (Fin p → ℝ)}
    {xu : (Fin p → ℝ) × (Fin q → ℝ)}
    (hxi : DifferentiableAt ℝ xi xu.2) (heta : DifferentiableAt ℝ eta xu.2) :
    VectorField.lieBracket ℝ (spaceShearField xi) (spaceShearField eta) xu = 0 := by
  have hdir : ∀ {zeta : (Fin q → ℝ) → (Fin p → ℝ)}, DifferentiableAt ℝ zeta xu.2 →
      ∀ v : Fin p → ℝ, fderiv ℝ (spaceShearField zeta) xu (v, 0) = 0 := fun {zeta} hzeta v ↦ by
    have hf : HasFDerivAt (spaceShearField zeta)
        (((fderiv ℝ zeta xu.2).comp (ContinuousLinearMap.snd ℝ (Fin p → ℝ) (Fin q → ℝ))).prod
          (0 : ((Fin p → ℝ) × (Fin q → ℝ)) →L[ℝ] (Fin q → ℝ))) xu := by
      rw [spaceShearField_def]
      exact (hzeta.hasFDerivAt.comp xu
        (ContinuousLinearMap.snd ℝ (Fin p → ℝ) (Fin q → ℝ)).hasFDerivAt).prodMk
        (hasFDerivAt_const (0 : Fin q → ℝ) xu)
    rw [hf.fderiv]; simp
  rw [VectorField.lieBracket_eq]; simp [spaceShearField_apply, hdir hxi, hdir heta]

private theorem differentiableAt_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {M : E → Matrix (Fin m) (Fin m) ℝ} {z : E}
    (hM : ∀ i j : Fin m, DifferentiableAt ℝ (fun w ↦ M w i j) z) :
    DifferentiableAt ℝ (fun w ↦ (M w).det) z := by
  rw [show (fun w ↦ (M w).det) = fun w ↦
    ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, M w (σ i) i by
    ext w; simp [Matrix.det_apply']]
  refine DifferentiableAt.fun_sum fun σ _ ↦ (differentiableAt_const _).mul ?_
  exact (Finset.univ : Finset (Fin m)).induction_on (by simp)
    fun i s hi hs ↦ by simp_rw [Finset.prod_insert hi]; exact (hM (σ i) i).mul hs

private theorem differentiableAt_matrix_inv_entry {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {M : E → Matrix (Fin m) (Fin m) ℝ} {z : E}
    (hM : ∀ i j : Fin m, DifferentiableAt ℝ (fun w ↦ M w i j) z)
    (hunit : IsUnit (M z)) (ℓ j : Fin m) :
    DifferentiableAt ℝ (fun w ↦ (M w)⁻¹ ℓ j) z := by
  have hdet_ne : (M z).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hadj : DifferentiableAt ℝ (fun w ↦ (M w).adjugate ℓ j) z := by
    rw [show (fun w ↦ (M w).adjugate ℓ j) = fun w ↦ ((M w).updateRow j (Pi.single ℓ 1)).det by
      ext w; exact Matrix.adjugate_apply (M w) ℓ j]
    refine differentiableAt_matrix_det fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp [Matrix.updateRow_self]
    · simpa [Matrix.updateRow_ne hr] using hM r c
  rw [show (fun w ↦ (M w)⁻¹ ℓ j) = fun w ↦ ((M w).det)⁻¹ * (M w).adjugate ℓ j by
    ext w; rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]]
  exact ((differentiableAt_matrix_det hM).inv hdet_ne).mul hadj

private theorem differentiableAt_canonicalSymmetryDir {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {u : Fin q → ℝ}
    (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) u)
    (hΛ : IsUnit (leadingWaveMatrix hk lam u)) (a : Fin (p - k)) :
    DifferentiableAt ℝ (canonicalSymmetryDir hk lam a) u := by
  have hM : ∀ r c : Fin k, DifferentiableAt ℝ (fun w ↦ leadingWaveMatrix hk lam w r c) u :=
    fun r c ↦ by simp_rw [leadingWaveMatrix_apply]; exact differentiableAt_pi.mp (hlam r) _
  rw [show canonicalSymmetryDir hk lam a = fun w ↦ Pi.single (transverseIdx hk a) 1 -
      ∑ ℓ : Fin k, (∑ j : Fin k, (leadingWaveMatrix hk lam w)⁻¹ ℓ j *
        lam j w (transverseIdx hk a)) • Pi.single (Fin.castLE hk ℓ) 1 from rfl]
  exact (differentiableAt_const _).sub (DifferentiableAt.fun_sum fun ℓ _ ↦
    (DifferentiableAt.fun_sum fun j _ ↦ (differentiableAt_matrix_inv_entry hM hΛ ℓ j).mul
      (differentiableAt_pi.mp (hlam j) _)).smul_const _)

/-- The canonical symmetry vector fields `canonicalSymmetryField hk lam a` have vanishing Lie
bracket at every `(x, u)` where each `lam s` is differentiable at `u` and
`leadingWaveMatrix hk lam u` is invertible. -/
theorem lieBracket_canonicalSymmetryField {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {xu : (Fin p → ℝ) × (Fin q → ℝ)}
    (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) xu.2)
    (hΛ : IsUnit (leadingWaveMatrix hk lam xu.2)) (a b : Fin (p - k)) :
    VectorField.lieBracket ℝ
      (canonicalSymmetryField hk lam a) (canonicalSymmetryField hk lam b) xu = 0 :=
  lieBracket_spaceShearField (differentiableAt_canonicalSymmetryDir hk hlam hΛ a)
    (differentiableAt_canonicalSymmetryDir hk hlam hΛ b)

/-! ### Rectifying coordinate transformation and partial diffeomorphism structure -/

/-- Rectified spatial coordinates `x̄` mapping leading indices `ℓ < k` to `r^ℓ(x, u)` and leaving
transverse indices `k ≤ i < p` unchanged. -/
def rectifiedSpaceCoord {p q k : ℕ} (_hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (x : Fin p → ℝ) (u : Fin q → ℝ) : Fin p → ℝ :=
  fun i ↦ if h : i.1 < k then riemannInvariant (lam ⟨i.1, h⟩) x u else x i

/-- Unapplied functional definition of `rectifiedSpaceCoord`. -/
theorem rectifiedSpaceCoord_def {p q k : ℕ} (hk : k ≤ p) :
    rectifiedSpaceCoord (q := q) hk =
      fun lam x u i ↦ if h : i.1 < k then riemannInvariant (lam ⟨i.1, h⟩) x u else x i := by rfl

/-- Leading coordinate `Fin.castLE hk ℓ` of `rectifiedSpaceCoord hk lam x u`. -/
@[simp, grind =]
theorem rectifiedSpaceCoord_castLE {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (x : Fin p → ℝ) (u : Fin q → ℝ) (ℓ : Fin k) :
    rectifiedSpaceCoord hk lam x u (Fin.castLE hk ℓ) = riemannInvariant (lam ℓ) x u := by
  simp [rectifiedSpaceCoord, ℓ.isLt]

/-- Transverse coordinate `transverseIdx hk a` of `rectifiedSpaceCoord hk lam x u`. -/
@[simp, grind =]
theorem rectifiedSpaceCoord_transverseIdx {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (x : Fin p → ℝ) (u : Fin q → ℝ)
    (a : Fin (p - k)) :
    rectifiedSpaceCoord hk lam x u (transverseIdx hk a) = x (transverseIdx hk a) := by
  simp [rectifiedSpaceCoord]

/-- At the spatial origin `x = 0`, `rectifiedSpaceCoord` vanishes identically. -/
@[simp, grind =]
theorem rectifiedSpaceCoord_zero_left {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) :
    rectifiedSpaceCoord hk lam 0 u = 0 :=
  fin_ext_split hk (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Rectifying coordinate transformation `(x, u) ↦ (x̄, u)` on `(Fin p → ℝ) × (Fin q → ℝ)`. -/
def rectifyingCoordMap {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (xu : (Fin p → ℝ) × (Fin q → ℝ)) : (Fin p → ℝ) × (Fin q → ℝ) :=
  (rectifiedSpaceCoord hk lam xu.1 xu.2, xu.2)

/-- Unapplied functional definition of `rectifyingCoordMap`. -/
theorem rectifyingCoordMap_def {p q k : ℕ} (hk : k ≤ p) :
    rectifyingCoordMap (q := q) hk =
      fun lam xu ↦ (rectifiedSpaceCoord hk lam xu.1 xu.2, xu.2) := by rfl

/-- Evaluation of `rectifyingCoordMap` on `xu : (Fin p → ℝ) × (Fin q → ℝ)`. -/
@[simp, grind =]
theorem rectifyingCoordMap_apply {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (xu : (Fin p → ℝ) × (Fin q → ℝ)) :
    rectifyingCoordMap hk lam xu = (rectifiedSpaceCoord hk lam xu.1 xu.2, xu.2) := by rfl

/-- Closed-form inverse spatial coordinate map recovering `x` from `(x̄, u)` via `(Λ(u))⁻¹`. -/
noncomputable def invRectifiedSpaceCoord {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (barX : Fin p → ℝ) (u : Fin q → ℝ) : Fin p → ℝ :=
  fun i ↦
    if h : i.1 < k then
      ∑ j : Fin k,
        (leadingWaveMatrix hk lam u)⁻¹ ⟨i.1, h⟩ j *
          (barX (Fin.castLE hk j) -
            ∑ a : Fin (p - k), lam j u (transverseIdx hk a) * barX (transverseIdx hk a))
    else barX i

/-- Unapplied functional definition of `invRectifiedSpaceCoord`. -/
theorem invRectifiedSpaceCoord_def {p q k : ℕ} (hk : k ≤ p) :
    invRectifiedSpaceCoord (q := q) hk = fun lam barX u i ↦
      if h : i.1 < k then
        ∑ j : Fin k,
          (leadingWaveMatrix hk lam u)⁻¹ ⟨i.1, h⟩ j *
            (barX (Fin.castLE hk j) -
              ∑ a : Fin (p - k), lam j u (transverseIdx hk a) * barX (transverseIdx hk a))
      else barX i := by rfl

/-- Leading coordinate `Fin.castLE hk ℓ` of `invRectifiedSpaceCoord hk lam barX u`. -/
@[simp, grind =]
theorem invRectifiedSpaceCoord_castLE {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (barX : Fin p → ℝ) (u : Fin q → ℝ) (ℓ : Fin k) :
    invRectifiedSpaceCoord hk lam barX u (Fin.castLE hk ℓ) =
      ∑ j : Fin k,
        (leadingWaveMatrix hk lam u)⁻¹ ℓ j *
          (barX (Fin.castLE hk j) -
            ∑ a : Fin (p - k), lam j u (transverseIdx hk a) * barX (transverseIdx hk a)) := by
  simp [invRectifiedSpaceCoord, ℓ.isLt]

/-- Transverse coordinate `transverseIdx hk a` of `invRectifiedSpaceCoord hk lam barX u`. -/
@[simp, grind =]
theorem invRectifiedSpaceCoord_transverseIdx {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (barX : Fin p → ℝ) (u : Fin q → ℝ)
    (a : Fin (p - k)) :
    invRectifiedSpaceCoord hk lam barX u (transverseIdx hk a) = barX (transverseIdx hk a) := by
  simp [invRectifiedSpaceCoord]

/-- At `barX = 0`, `invRectifiedSpaceCoord` vanishes identically. -/
@[simp, grind =]
theorem invRectifiedSpaceCoord_zero_left {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) :
    invRectifiedSpaceCoord hk lam 0 u = 0 :=
  fin_ext_split hk (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Evaluating `invRectifiedSpaceCoord` on `Pi.single (transverseIdx hk a) 1` yields
`canonicalSymmetryDir hk lam a u`. -/
theorem invRectifiedSpaceCoord_single_transverseIdx {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (a : Fin (p - k)) (u : Fin q → ℝ) :
    invRectifiedSpaceCoord hk lam (Pi.single (transverseIdx hk a) 1) u =
      canonicalSymmetryDir hk lam a u :=
  fin_ext_split hk (fun _ ↦ by simp [Pi.single_apply]) (fun _ ↦ by simp [Pi.single_apply])

/-- Closed-form inverse rectifying coordinate map `(x̄, ū) ↦ (x, ū)` on
`(Fin p → ℝ) × (Fin q → ℝ)`. -/
noncomputable def invRectifyingCoordMap {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (barXU : (Fin p → ℝ) × (Fin q → ℝ)) : (Fin p → ℝ) × (Fin q → ℝ) :=
  (invRectifiedSpaceCoord hk lam barXU.1 barXU.2, barXU.2)

/-- Unapplied functional definition of `invRectifyingCoordMap`. -/
theorem invRectifyingCoordMap_def {p q k : ℕ} (hk : k ≤ p) :
    invRectifyingCoordMap (q := q) hk =
      fun lam barXU ↦ (invRectifiedSpaceCoord hk lam barXU.1 barXU.2, barXU.2) := by rfl

/-- Evaluation of `invRectifyingCoordMap` on `barXU : (Fin p → ℝ) × (Fin q → ℝ)`. -/
@[simp, grind =]
theorem invRectifyingCoordMap_apply {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (barXU : (Fin p → ℝ) × (Fin q → ℝ)) :
    invRectifyingCoordMap hk lam barXU =
      (invRectifiedSpaceCoord hk lam barXU.1 barXU.2, barXU.2) := by rfl

/-- Left inverse identity `invRectifiedSpaceCoord (rectifiedSpaceCoord x u) u = x` when
`leadingWaveMatrix hk lam u` is invertible. -/
theorem invRectifiedSpaceCoord_rectifiedSpaceCoord {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} (x : Fin p → ℝ) {u : Fin q → ℝ}
    (hΛ : IsUnit (leadingWaveMatrix hk lam u)) :
    invRectifiedSpaceCoord hk lam (rectifiedSpaceCoord hk lam x u) u = x := by
  have hmul : (leadingWaveMatrix hk lam u)⁻¹ * leadingWaveMatrix hk lam u = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hΛ)
  refine fin_ext_split hk (fun ℓ ↦ ?_) (fun _ ↦ by simp)
  rw [invRectifiedSpaceCoord_castLE]
  have hsub : ∀ j : Fin k,
      rectifiedSpaceCoord hk lam x u (Fin.castLE hk j) -
          ∑ a : Fin (p - k),
            lam j u (transverseIdx hk a) *
              rectifiedSpaceCoord hk lam x u (transverseIdx hk a) =
        ∑ m : Fin k, leadingWaveMatrix hk lam u j m * x (Fin.castLE hk m) := fun j ↦ by
    rw [rectifiedSpaceCoord_castLE, riemannInvariant_apply, sum_fin_split hk]
    simp [leadingWaveMatrix_apply]
  simp_rw [hsub, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  calc
    ∑ m : Fin k, ∑ j : Fin k,
        (leadingWaveMatrix hk lam u)⁻¹ ℓ j * leadingWaveMatrix hk lam u j m * x (Fin.castLE hk m)
      = ∑ m : Fin k,
          ((leadingWaveMatrix hk lam u)⁻¹ * leadingWaveMatrix hk lam u) ℓ m *
            x (Fin.castLE hk m) := by simp_rw [Matrix.mul_apply, Finset.sum_mul]
    _ = x (Fin.castLE hk ℓ) := by rw [hmul]; simp [Matrix.one_apply]

/-- Right inverse identity `rectifiedSpaceCoord (invRectifiedSpaceCoord barX u) u = barX` when
`leadingWaveMatrix hk lam u` is invertible. -/
theorem rectifiedSpaceCoord_invRectifiedSpaceCoord {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} (barX : Fin p → ℝ) {u : Fin q → ℝ}
    (hΛ : IsUnit (leadingWaveMatrix hk lam u)) :
    rectifiedSpaceCoord hk lam (invRectifiedSpaceCoord hk lam barX u) u = barX := by
  have hmul : leadingWaveMatrix hk lam u * (leadingWaveMatrix hk lam u)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΛ)
  refine fin_ext_split hk (fun m ↦ ?_) (fun _ ↦ by simp)
  rw [rectifiedSpaceCoord_castLE, riemannInvariant_apply, sum_fin_split hk]
  simp only [invRectifiedSpaceCoord_castLE, invRectifiedSpaceCoord_transverseIdx]
  have hlead : ∑ ℓ : Fin k, lam m u (Fin.castLE hk ℓ) *
      ∑ j : Fin k, (leadingWaveMatrix hk lam u)⁻¹ ℓ j * (barX (Fin.castLE hk j) -
        ∑ a : Fin (p - k), lam j u (transverseIdx hk a) * barX (transverseIdx hk a)) =
      barX (Fin.castLE hk m) -
        ∑ a : Fin (p - k), lam m u (transverseIdx hk a) * barX (transverseIdx hk a) := by
    trans ∑ j : Fin k, (leadingWaveMatrix hk lam u * (leadingWaveMatrix hk lam u)⁻¹) m j *
      (barX (Fin.castLE hk j) -
        ∑ a : Fin (p - k), lam j u (transverseIdx hk a) * barX (transverseIdx hk a))
    · simp_rw [Matrix.mul_apply, leadingWaveMatrix_apply, Finset.mul_sum, Finset.sum_mul,
        mul_assoc]; exact Finset.sum_comm
    · rw [hmul]; simp [Matrix.one_apply]
  rw [hlead, sub_add_cancel]

/-- Left inverse identity for `invRectifyingCoordMap` and `rectifyingCoordMap` on fibers where
`leadingWaveMatrix hk lam xu.2` is invertible. -/
theorem invRectifyingCoordMap_rectifyingCoordMap {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {xu : (Fin p → ℝ) × (Fin q → ℝ)}
    (hΛ : IsUnit (leadingWaveMatrix hk lam xu.2)) :
    invRectifyingCoordMap hk lam (rectifyingCoordMap hk lam xu) = xu := by
  ext <;> simp [invRectifiedSpaceCoord_rectifiedSpaceCoord hk xu.1 hΛ]

/-- Right inverse identity for `rectifyingCoordMap` and `invRectifyingCoordMap` on fibers where
`leadingWaveMatrix hk lam barXU.2` is invertible. -/
theorem rectifyingCoordMap_invRectifyingCoordMap {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {barXU : (Fin p → ℝ) × (Fin q → ℝ)}
    (hΛ : IsUnit (leadingWaveMatrix hk lam barXU.2)) :
    rectifyingCoordMap hk lam (invRectifyingCoordMap hk lam barXU) = barXU := by
  ext <;> simp [rectifiedSpaceCoord_invRectifiedSpaceCoord hk barXU.1 hΛ]

/-- Global coordinate equivalence on `(Fin p → ℝ) × (Fin q → ℝ)` when `leadingWaveMatrix hk lam u`
is invertible at every state `u`. -/
noncomputable def rectifyingCoordEquiv {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (hΛ : ∀ u : Fin q → ℝ, IsUnit (leadingWaveMatrix hk lam u)) :
    ((Fin p → ℝ) × (Fin q → ℝ)) ≃ ((Fin p → ℝ) × (Fin q → ℝ)) where
  toFun := rectifyingCoordMap hk lam
  invFun := invRectifyingCoordMap hk lam
  left_inv xu := invRectifyingCoordMap_rectifyingCoordMap hk (hΛ xu.2)
  right_inv barXU := rectifyingCoordMap_invRectifyingCoordMap hk (hΛ barXU.2)

/-- Evaluation of `rectifyingCoordEquiv` in the forward direction. -/
@[simp]
theorem rectifyingCoordEquiv_apply {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (hΛ : ∀ u : Fin q → ℝ, IsUnit (leadingWaveMatrix hk lam u))
    (xu : (Fin p → ℝ) × (Fin q → ℝ)) :
    rectifyingCoordEquiv hk lam hΛ xu = rectifyingCoordMap hk lam xu := by rfl

/-- Evaluation of `(rectifyingCoordEquiv hk lam hΛ).symm` in the inverse direction. -/
@[simp]
theorem rectifyingCoordEquiv_symm_apply {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (hΛ : ∀ u : Fin q → ℝ, IsUnit (leadingWaveMatrix hk lam u))
    (barXU : (Fin p → ℝ) × (Fin q → ℝ)) :
    (rectifyingCoordEquiv hk lam hΛ).symm barXU = invRectifyingCoordMap hk lam barXU := by rfl

private theorem contDiffOn_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {n : WithTop ℕ∞} {M : E → Matrix (Fin m) (Fin m) ℝ} {S : Set E}
    (hM : ∀ i j : Fin m, ContDiffOn ℝ n (fun z ↦ M z i j) S) :
    ContDiffOn ℝ n (fun z ↦ (M z).det) S := by
  rw [show (fun z ↦ (M z).det) = fun z ↦
    ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, M z (σ i) i by
    ext z; simp [Matrix.det_apply']]
  refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul ?_
  exact (Finset.univ : Finset (Fin m)).induction_on
    (by simpa using contDiffOn_const (c := (1 : ℝ)))
    fun i s hi hs ↦ by simpa [Finset.prod_insert hi] using (hM (σ i) i).mul hs

private theorem contDiffOn_matrix_inv_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {n : WithTop ℕ∞} {M : E → Matrix (Fin m) (Fin m) ℝ} {S : Set E}
    (hM : ∀ i j : Fin m, ContDiffOn ℝ n (fun z ↦ M z i j) S)
    (hunit : ∀ z ∈ S, IsUnit (M z)) (ℓ j : Fin m) :
    ContDiffOn ℝ n (fun z ↦ (M z)⁻¹ ℓ j) S := by
  have hdet_ne : ∀ z ∈ S, (M z).det ≠ 0 := fun z hz ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hunit z hz))
  have hadj : ContDiffOn ℝ n (fun z ↦ (M z).adjugate ℓ j) S := by
    rw [show (fun z ↦ (M z).adjugate ℓ j) = fun z ↦ ((M z).updateRow j (Pi.single ℓ 1)).det by
      ext z; exact Matrix.adjugate_apply (M z) ℓ j]
    refine contDiffOn_matrix_det fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simpa [Matrix.updateRow_self] using
        contDiffOn_const (c := (Pi.single ℓ (1 : ℝ) : Fin m → ℝ) c)
    · simpa [Matrix.updateRow_ne hr] using hM r c
  rw [show (fun z ↦ (M z)⁻¹ ℓ j) = fun z ↦ ((M z).det)⁻¹ * (M z).adjugate ℓ j by
    ext z; rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]]
  exact ((contDiffOn_matrix_det hM).inv hdet_ne).mul hadj

private theorem contDiffOn_fst_coord {p q : ℕ} {n : WithTop ℕ∞}
    {S : Set ((Fin p → ℝ) × (Fin q → ℝ))} (m : Fin p) :
    ContDiffOn ℝ n (fun xu : (Fin p → ℝ) × (Fin q → ℝ) ↦ xu.1 m) S :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) m).contDiff).comp
    contDiff_fst).contDiffOn

/-- `C^n` smoothness of `rectifyingCoordMap hk lam` on `Set.univ ×ˢ B` whenever each wave covector
`lam s` is `C^n` on `B`. -/
theorem contDiffOn_rectifyingCoordMap {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {n : WithTop ℕ∞} {B : Set (Fin q → ℝ)}
    (hlam : ∀ s : Fin k, ContDiffOn ℝ n (lam s) B) :
    ContDiffOn ℝ n (rectifyingCoordMap hk lam) ((Set.univ : Set (Fin p → ℝ)) ×ˢ B) := by
  refine ContDiffOn.prodMk (contDiffOn_pi.mpr fun i ↦ ?_) contDiffOn_snd
  by_cases hi : i.1 < k
  · simp only [rectifiedSpaceCoord, hi, ↓reduceDIte, riemannInvariant_apply]
    exact ContDiffOn.sum fun m _ ↦ ContDiffOn.mul
      (((contDiffOn_pi.mp (hlam ⟨i.1, hi⟩)) m).comp contDiffOn_snd fun _ hxu ↦ hxu.2)
      (contDiffOn_fst_coord m)
  · simp only [rectifiedSpaceCoord, hi, ↓reduceDIte]; exact contDiffOn_fst_coord i

/-- `C^n` smoothness of `invRectifyingCoordMap hk lam` on `Set.univ ×ˢ B` whenever each wave
covector `lam s` is `C^n` on `B` and `leadingWaveMatrix hk lam u` is invertible on `B`. -/
theorem contDiffOn_invRectifyingCoordMap {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {n : WithTop ℕ∞} {B : Set (Fin q → ℝ)}
    (hlam : ∀ s : Fin k, ContDiffOn ℝ n (lam s) B)
    (hΛ : ∀ u ∈ B, IsUnit (leadingWaveMatrix hk lam u)) :
    ContDiffOn ℝ n (invRectifyingCoordMap hk lam) ((Set.univ : Set (Fin p → ℝ)) ×ˢ B) := by
  have hM : ∀ r c : Fin k, ContDiffOn ℝ n (fun u ↦ leadingWaveMatrix hk lam u r c) B := fun r c ↦
    by simp_rw [leadingWaveMatrix_apply]; exact (contDiffOn_pi.mp (hlam r)) (Fin.castLE hk c)
  refine ContDiffOn.prodMk (contDiffOn_pi.mpr fun i ↦ ?_) contDiffOn_snd
  by_cases hi : i.1 < k
  · simp only [invRectifiedSpaceCoord, hi, ↓reduceDIte]
    refine ContDiffOn.sum fun j _ ↦ ContDiffOn.mul
      ((contDiffOn_matrix_inv_entry hM hΛ ⟨i.1, hi⟩ j).comp contDiffOn_snd fun _ hxu ↦ hxu.2) ?_
    refine ContDiffOn.sub (contDiffOn_fst_coord (Fin.castLE hk j))
      (ContDiffOn.sum fun a _ ↦ ContDiffOn.mul
        (((contDiffOn_pi.mp (hlam j)) (transverseIdx hk a)).comp contDiffOn_snd fun _ hxu ↦ hxu.2)
        (contDiffOn_fst_coord (transverseIdx hk a)))
  · simp only [invRectifiedSpaceCoord, hi, ↓reduceDIte]; exact contDiffOn_fst_coord i

/-- Open partial homeomorphism defined by `rectifyingCoordMap hk lam` and `invRectifyingCoordMap
hk lam` over `Set.univ ×ˢ B` for any open set `B` on which `lam` is continuous and
`leadingWaveMatrix` is invertible. -/
noncomputable def rectifyingOpenPartialHomeomorph {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    {B : Set (Fin q → ℝ)} (hB_open : IsOpen B)
    (hlam_cont : ∀ s : Fin k, ContinuousOn (lam s) B)
    (hΛ : ∀ u ∈ B, IsUnit (leadingWaveMatrix hk lam u)) :
    OpenPartialHomeomorph ((Fin p → ℝ) × (Fin q → ℝ)) ((Fin p → ℝ) × (Fin q → ℝ)) where
  toFun := rectifyingCoordMap hk lam
  invFun := invRectifyingCoordMap hk lam
  source := (Set.univ : Set (Fin p → ℝ)) ×ˢ B
  target := (Set.univ : Set (Fin p → ℝ)) ×ˢ B
  map_source' _ hxu := ⟨trivial, hxu.2⟩
  map_target' _ hxu := ⟨trivial, hxu.2⟩
  left_inv' _ hxu := invRectifyingCoordMap_rectifyingCoordMap hk (hΛ _ hxu.2)
  right_inv' _ hxu := rectifyingCoordMap_invRectifyingCoordMap hk (hΛ _ hxu.2)
  open_source := isOpen_univ.prod hB_open
  open_target := isOpen_univ.prod hB_open
  continuousOn_toFun := contDiffOn_zero.mp
    (contDiffOn_rectifyingCoordMap (n := (0 : WithTop ℕ∞)) hk fun s ↦
      contDiffOn_zero.mpr (hlam_cont s))
  continuousOn_invFun := contDiffOn_zero.mp
    (contDiffOn_invRectifyingCoordMap (n := (0 : WithTop ℕ∞)) hk
      (fun s ↦ contDiffOn_zero.mpr (hlam_cont s)) hΛ)

/-- Forward evaluation of `rectifyingOpenPartialHomeomorph`. -/
@[simp]
theorem rectifyingOpenPartialHomeomorph_apply {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    {B : Set (Fin q → ℝ)} (hB_open : IsOpen B)
    (hlam_cont : ∀ s : Fin k, ContinuousOn (lam s) B)
    (hΛ : ∀ u ∈ B, IsUnit (leadingWaveMatrix hk lam u))
    (xu : (Fin p → ℝ) × (Fin q → ℝ)) :
    rectifyingOpenPartialHomeomorph hk lam hB_open hlam_cont hΛ xu =
      rectifyingCoordMap hk lam xu := by simp [rectifyingOpenPartialHomeomorph]

/-- Inverse evaluation of `(rectifyingOpenPartialHomeomorph ...).symm`. -/
@[simp]
theorem rectifyingOpenPartialHomeomorph_symm_apply {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    {B : Set (Fin q → ℝ)} (hB_open : IsOpen B)
    (hlam_cont : ∀ s : Fin k, ContinuousOn (lam s) B)
    (hΛ : ∀ u ∈ B, IsUnit (leadingWaveMatrix hk lam u))
    (barXU : (Fin p → ℝ) × (Fin q → ℝ)) :
    (rectifyingOpenPartialHomeomorph hk lam hB_open hlam_cont hΛ).symm barXU =
      invRectifyingCoordMap hk lam barXU :=
  congrFun (OpenPartialHomeomorph.coe_mk_symm _ _ _ _ _) barXU

/-! ### Fréchet derivative and vector field rectification -/

private def rectifiedSpaceLinearMap {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) :
    (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) where
  toFun dy := rectifiedSpaceCoord hk lam dy u
  map_add' _ _ := fin_ext_split hk
    (fun _ ↦ by simp [riemannInvariant_apply, mul_add, Finset.sum_add_distrib]) (fun _ ↦ by simp)
  map_smul' _ _ := fin_ext_split hk
    (fun _ ↦ by simp [riemannInvariant_apply, Finset.mul_sum, mul_left_comm]) (fun _ ↦ by simp)

private noncomputable def invRectifiedSpaceLinearMap {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) :
    (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) where
  toFun dw := invRectifiedSpaceCoord hk lam dw u
  map_add' _ _ := fin_ext_split hk
    (fun _ ↦ by
      rw [invRectifiedSpaceCoord_castLE, Pi.add_apply, invRectifiedSpaceCoord_castLE,
        invRectifiedSpaceCoord_castLE, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (fun _ ↦ by simp)
  map_smul' c dw := fin_ext_split hk
    (fun _ ↦ by
      rw [invRectifiedSpaceCoord_castLE, Pi.smul_apply, invRectifiedSpaceCoord_castLE,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show ∑ a : Fin (p - k), lam j u (transverseIdx hk a) * (c • dw) (transverseIdx hk a) =
          c * ∑ a : Fin (p - k), lam j u (transverseIdx hk a) * dw (transverseIdx hk a) by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring]
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
    (fun _ ↦ by simp)

private noncomputable def rectifiedStateDerivLinearMap {p q k : ℕ} (_hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (x : Fin p → ℝ) (u : Fin q → ℝ) :
    (Fin q → ℝ) →ₗ[ℝ] (Fin p → ℝ) where
  toFun dv i := if h : i.1 < k then fderiv ℝ (riemannInvariant (lam ⟨i.1, h⟩) x) u dv else 0
  map_add' _ _ := by ext i; by_cases hi : i.1 < k <;> simp [hi]
  map_smul' _ _ := by ext i; by_cases hi : i.1 < k <;> simp [hi]

private noncomputable def rectifyingFDerivLinearEquiv {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (x : Fin p → ℝ) {u : Fin q → ℝ}
    (hΛ : IsUnit (leadingWaveMatrix hk lam u)) :
    ((Fin p → ℝ) × (Fin q → ℝ)) ≃L[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun dydv ↦
        (rectifiedSpaceLinearMap hk lam u dydv.1 + rectifiedStateDerivLinearMap hk lam x u dydv.2,
          dydv.2)
      invFun := fun wz ↦
        (invRectifiedSpaceLinearMap hk lam u (wz.1 - rectifiedStateDerivLinearMap hk lam x u wz.2),
          wz.2)
      map_add' := fun _ _ ↦ by ext <;> simp [map_add, add_add_add_comm]
      map_smul' := fun _ _ ↦ by ext <;> simp [map_smul, smul_add]
      left_inv := fun dydv ↦ Prod.ext
        (by simpa [rectifiedSpaceLinearMap, invRectifiedSpaceLinearMap] using
          invRectifiedSpaceCoord_rectifiedSpaceCoord hk dydv.1 hΛ) rfl
      right_inv := fun wz ↦ Prod.ext (by
        change rectifiedSpaceCoord hk lam (invRectifiedSpaceCoord hk lam
            (wz.1 - rectifiedStateDerivLinearMap hk lam x u wz.2) u) u +
            rectifiedStateDerivLinearMap hk lam x u wz.2 = wz.1
        rw [rectifiedSpaceCoord_invRectifiedSpaceCoord hk _ hΛ, sub_add_cancel]) rfl }

private theorem hasFDerivAt_rectifyingCoordMap {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} (x : Fin p → ℝ) {u : Fin q → ℝ}
    (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) u)
    (hΛ : IsUnit (leadingWaveMatrix hk lam u)) :
    HasFDerivAt (rectifyingCoordMap hk lam)
      (rectifyingFDerivLinearEquiv hk lam x hΛ :
        ((Fin p → ℝ) × (Fin q → ℝ)) →L[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (x, u) := by
  let E := (Fin p → ℝ) × (Fin q → ℝ)
  let fstL := ContinuousLinearMap.fst ℝ (Fin p → ℝ) (Fin q → ℝ)
  let sndL := ContinuousLinearMap.snd ℝ (Fin p → ℝ) (Fin q → ℝ)
  let M : E →L[ℝ] E := rectifyingFDerivLinearEquiv hk lam x hΛ
  have h1 : HasFDerivAt (fun yv : E ↦ rectifiedSpaceCoord hk lam yv.1 yv.2) (fstL.comp M) (x, u) :=
    (hasFDerivAt_pi.mpr fun i ↦ by
      by_cases hi : i.1 < k
      · let s : Fin k := ⟨i.1, hi⟩
        have hsum : HasFDerivAt (fun yv : E ↦ ∑ m : Fin p, lam s yv.2 m * yv.1 m)
            (∑ m : Fin p, (lam s u m •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) m).comp fstL) +
              x m • ((fderiv ℝ (fun v ↦ lam s v m) u).comp sndL))) (x, u) := by
          simpa [Finset.sum_fn] using HasFDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦ by
            have hm : DifferentiableAt ℝ (fun v ↦ lam s v m) u :=
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) m).differentiableAt.comp
                u (hlam s)
            exact ((hm.hasFDerivAt.comp (x, u) sndL.hasFDerivAt).mul
              (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) m).hasFDerivAt).comp
                (x, u) fstL.hasFDerivAt)).congr_fderiv rfl
        rw [show (fun yv : E ↦ rectifiedSpaceCoord hk lam yv.1 yv.2 i) =
            fun yv ↦ ∑ m : Fin p, lam s yv.2 m * yv.1 m by
          ext yv; simp [rectifiedSpaceCoord, hi, s, riemannInvariant_apply]]
        refine hsum.congr_fderiv (ContinuousLinearMap.ext fun yv ↦ ?_)
        have hrhs : (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).comp
            (fstL.comp M)) yv) =
            riemannInvariant (lam s) yv.1 u + fderiv ℝ (riemannInvariant (lam s) x) u yv.2 := by
          simp [M, fstL, rectifyingFDerivLinearEquiv, rectifiedSpaceLinearMap,
            rectifiedStateDerivLinearMap, rectifiedSpaceCoord, hi, s]
        rw [hrhs]
        simp only [fstL, sndL, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        have hr : fderiv ℝ (riemannInvariant (lam s) x) u yv.2 =
            ∑ m : Fin p, x m * fderiv ℝ (fun v ↦ lam s v m) u yv.2 := by
          rw [fderiv_apply_eq_sum_coordDeriv]
          simp_rw [smul_eq_mul, coordDeriv_riemannInvariant_state x (hlam s), Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [fderiv_apply_eq_sum_coordDeriv (fun v ↦ lam s v m) u yv.2]
          simp_rw [smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hr, riemannInvariant_apply, ← Finset.sum_add_distrib]; rfl
      · rw [show (fun yv : E ↦ rectifiedSpaceCoord hk lam yv.1 yv.2 i) = fun yv ↦ yv.1 i by
          ext yv; simp [rectifiedSpaceCoord, hi]]
        refine (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).hasFDerivAt).comp
          (x, u) fstL.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun yv ↦ ?_)
        simp [M, fstL, rectifyingFDerivLinearEquiv, rectifiedSpaceLinearMap,
          rectifiedStateDerivLinearMap, rectifiedSpaceCoord, hi]).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  exact (h1.prodMk sndL.hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ Prod.ext rfl rfl)

/-- At every `(x, u)` where each `lam s` is differentiable at `u` and `leadingWaveMatrix hk lam u`
is invertible, `fderiv ℝ (rectifyingCoordMap hk lam) (x, u)` is invertible as a continuous linear
map. -/
theorem isInvertible_fderiv_rectifyingCoordMap {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} (x : Fin p → ℝ) {u : Fin q → ℝ}
    (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) u)
    (hΛ : IsUnit (leadingWaveMatrix hk lam u)) :
    (fderiv ℝ (rectifyingCoordMap hk lam) (x, u)).IsInvertible := by
  rw [(hasFDerivAt_rectifyingCoordMap hk x hlam hΛ).fderiv]
  exact ⟨rectifyingFDerivLinearEquiv hk lam x hΛ, rfl⟩

/-- Pushforward rectification identity: `fderiv ℝ (rectifyingCoordMap hk lam) (x, u)` maps
`canonicalSymmetryField hk lam a (x, u)` to `(Pi.single (transverseIdx hk a) 1, 0)`. -/
theorem fderiv_rectifyingCoordMap_canonicalSymmetryField {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} (x : Fin p → ℝ) {u : Fin q → ℝ}
    (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) u)
    (hΛ : IsUnit (leadingWaveMatrix hk lam u)) (a : Fin (p - k)) :
    fderiv ℝ (rectifyingCoordMap hk lam) (x, u) (canonicalSymmetryField hk lam a (x, u)) =
      (Pi.single (transverseIdx hk a) 1, 0) := by
  rw [(hasFDerivAt_rectifyingCoordMap hk x hlam hΛ).fderiv, canonicalSymmetryField_apply,
    ← invRectifiedSpaceCoord_single_transverseIdx hk lam a u]
  simpa [rectifyingFDerivLinearEquiv, invRectifiedSpaceLinearMap] using
    (rectifyingFDerivLinearEquiv hk lam x hΛ).apply_symm_apply
      (Pi.single (transverseIdx hk a) 1, 0)

/-- Pullback rectification identity: pulling back the constant rectified coordinate vector field
`∂/∂x̄^{k+a}` along `rectifyingCoordMap hk lam` recovers `canonicalSymmetryField hk lam a` at `(x,
u)`. -/
theorem pullback_rectifyingCoordMap_transverse {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} (x : Fin p → ℝ) {u : Fin q → ℝ}
    (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) u)
    (hΛ : IsUnit (leadingWaveMatrix hk lam u)) (a : Fin (p - k)) :
    VectorField.pullback ℝ (rectifyingCoordMap hk lam)
        (fun _ ↦ (Pi.single (transverseIdx hk a) 1, 0)) (x, u) =
      canonicalSymmetryField hk lam a (x, u) := by
  rw [VectorField.pullback_eq_of_fderiv_eq
      (hasFDerivAt_rectifyingCoordMap hk x hlam hΛ).fderiv.symm,
    canonicalSymmetryField_apply, ← invRectifiedSpaceCoord_single_transverseIdx hk lam a u]
  simp [rectifyingFDerivLinearEquiv, invRectifiedSpaceLinearMap]

/-! ### Invariance conditions in rectified coordinates and general solution -/

/-- Projection of `barX : Fin p → ℝ` onto its leading `k` coordinates `(x̄^1, ..., x̄^k)`. -/
def leadingProj {p k : ℕ} (hk : k ≤ p) (barX : Fin p → ℝ) : Fin k → ℝ :=
  fun ℓ ↦ barX (Fin.castLE hk ℓ)

/-- Unapplied functional definition of `leadingProj`. -/
theorem leadingProj_def {p k : ℕ} (hk : k ≤ p) :
    leadingProj hk = fun (barX : Fin p → ℝ) (ℓ : Fin k) ↦ barX (Fin.castLE hk ℓ) := by rfl

/-- Evaluation of `leadingProj hk barX` at `ℓ : Fin k`. -/
@[simp, grind =]
theorem leadingProj_apply {p k : ℕ} (hk : k ≤ p) (barX : Fin p → ℝ) (ℓ : Fin k) :
    leadingProj hk barX ℓ = barX (Fin.castLE hk ℓ) := by rfl

/-- Applying `leadingProj hk` to `rectifiedSpaceCoord hk lam x u` yields `riemannInvariants lam x
u`. -/
@[simp, grind =]
theorem leadingProj_rectifiedSpaceCoord {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (x : Fin p → ℝ) (u : Fin q → ℝ) :
    leadingProj hk (rectifiedSpaceCoord hk lam x u) = riemannInvariants lam x u := by
  ext ℓ; simp

/-- Evaluating `riemannInvariants` at `invRectifiedSpaceCoord hk lam barX u` recovers `leadingProj
hk barX` whenever `leadingWaveMatrix hk lam u` is invertible. -/
theorem riemannInvariants_invRectifiedSpaceCoord {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} (barX : Fin p → ℝ) {u : Fin q → ℝ}
    (hΛ : IsUnit (leadingWaveMatrix hk lam u)) :
    riemannInvariants lam (invRectifiedSpaceCoord hk lam barX u) u = leadingProj hk barX := by
  rw [← leadingProj_rectifiedSpaceCoord hk, rectifiedSpaceCoord_invRectifiedSpaceCoord hk barX hΛ]

/-- Embedding of `r : Fin k → ℝ` into `Fin p → ℝ` using transverse coordinates from `x₀`. -/
def extendLeading {p k : ℕ} (_hk : k ≤ p) (r : Fin k → ℝ) (x₀ : Fin p → ℝ) : Fin p → ℝ :=
  fun i ↦ if h : i.1 < k then r ⟨i.1, h⟩ else x₀ i

/-- Unapplied functional definition of `extendLeading`. -/
theorem extendLeading_def {p k : ℕ} (hk : k ≤ p) :
    extendLeading hk =
      fun (r : Fin k → ℝ) (x₀ : Fin p → ℝ) (i : Fin p) ↦
        if h : i.1 < k then r ⟨i.1, h⟩ else x₀ i := by rfl

/-- Leading coordinate `Fin.castLE hk ℓ` of `extendLeading hk r x₀`. -/
@[simp, grind =]
theorem extendLeading_castLE {p k : ℕ} (hk : k ≤ p) (r : Fin k → ℝ) (x₀ : Fin p → ℝ)
    (ℓ : Fin k) : extendLeading hk r x₀ (Fin.castLE hk ℓ) = r ℓ := by
  simp [extendLeading, ℓ.isLt]

/-- Transverse coordinate `transverseIdx hk a` of `extendLeading hk r x₀`. -/
@[simp, grind =]
theorem extendLeading_transverseIdx {p k : ℕ} (hk : k ≤ p) (r : Fin k → ℝ) (x₀ : Fin p → ℝ)
    (a : Fin (p - k)) : extendLeading hk r x₀ (transverseIdx hk a) = x₀ (transverseIdx hk a) := by
  simp [extendLeading]

/-- Projecting `extendLeading hk r x₀` onto its leading `k` coordinates recovers `r`. -/
@[simp, grind =]
theorem leadingProj_extendLeading {p k : ℕ} (hk : k ≤ p) (r : Fin k → ℝ) (x₀ : Fin p → ℝ) :
    leadingProj hk (extendLeading hk r x₀) = r := by ext ℓ; simp

/-- Rectified invariance system asserting that `barU` is differentiable on `barE` and has vanishing
partial derivatives with respect to all transverse coordinates `x̄^{k+1}, ..., x̄^p`. -/
def SatisfiesRectifiedInvariance {p q k : ℕ} (hk : k ≤ p)
    (barU : (Fin p → ℝ) → (Fin q → ℝ)) (barE : Set (Fin p → ℝ)) : Prop :=
  ∀ barX ∈ barE,
    DifferentiableAt ℝ barU barX ∧
      ∀ a : Fin (p - k), coordDeriv barU barX (transverseIdx hk a) = 0

/-- Unapplied functional definition of `SatisfiesRectifiedInvariance`. -/
theorem satisfiesRectifiedInvariance_def {p q k : ℕ} (hk : k ≤ p) :
    SatisfiesRectifiedInvariance (q := q) hk = fun barU barE ↦
      ∀ barX ∈ barE,
        DifferentiableAt ℝ barU barX ∧
          ∀ a : Fin (p - k), coordDeriv barU barX (transverseIdx hk a) = 0 := by rfl

/-- Pointwise characterization of `SatisfiesRectifiedInvariance`. -/
@[simp, grind =]
theorem satisfiesRectifiedInvariance_iff {p q k : ℕ} (hk : k ≤ p)
    (barU : (Fin p → ℝ) → (Fin q → ℝ)) (barE : Set (Fin p → ℝ)) :
    SatisfiesRectifiedInvariance hk barU barE ↔
      ∀ barX ∈ barE,
        DifferentiableAt ℝ barU barX ∧
          ∀ a : Fin (p - k), coordDeriv barU barX (transverseIdx hk a) = 0 := by rfl

/-- Equivalence between `SatisfiesRectifiedInvariance hk barU barE` and graph tangency of `barU`
under all rectified coordinate fields `∂/∂x̄^{k+a}` on `barE`. -/
theorem satisfiesRectifiedInvariance_iff_isGraphTangentOn {p q k : ℕ} (hk : k ≤ p)
    (barU : (Fin p → ℝ) → (Fin q → ℝ)) (barE : Set (Fin p → ℝ)) :
    SatisfiesRectifiedInvariance hk barU barE ↔
      (∀ barX ∈ barE, DifferentiableAt ℝ barU barX) ∧
        ∀ a : Fin (p - k),
          IsGraphTangentOn (fun _ ↦ (Pi.single (transverseIdx hk a) 1, 0)) barU barE := by
  simp only [satisfiesRectifiedInvariance_iff, isGraphTangentOn_iff, coordDeriv_apply]
  exact ⟨fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun a x hx ↦ ⟨(h x hx).1, (h x hx).2 a⟩⟩,
    fun ⟨hd, ht⟩ x hx ↦ ⟨hd x hx, fun a ↦ (ht a x hx).2⟩⟩

private def leadingProjCLM {p k : ℕ} (hk : k ≤ p) : (Fin p → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun ℓ : Fin k ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) (Fin.castLE hk ℓ)

private theorem hasFDerivAt_leadingProj {p k : ℕ} (hk : k ≤ p) (barX : Fin p → ℝ) :
    HasFDerivAt (leadingProj hk) (leadingProjCLM hk) barX :=
  (leadingProjCLM hk).hasFDerivAt

/-- Leading coordinate partial derivative of `barX ↦ f (leadingProj hk barX)`. -/
theorem coordDeriv_leadingProfile_castLE {p q k : ℕ} (hk : k ≤ p)
    {f : (Fin k → ℝ) → (Fin q → ℝ)} {barX : Fin p → ℝ}
    (hf : DifferentiableAt ℝ f (leadingProj hk barX)) (ℓ : Fin k) :
    coordDeriv (fun y ↦ f (leadingProj hk y)) barX (Fin.castLE hk ℓ) =
      coordDeriv f (leadingProj hk barX) ℓ := by
  have hcomp := coordDeriv_comp (h := f) (g := leadingProj hk) hf
    (hasFDerivAt_leadingProj hk barX).differentiableAt (Fin.castLE hk ℓ)
  rw [Function.comp_def] at hcomp
  rw [hcomp]
  have hproj : ∀ m : Fin k,
      coordDeriv (leadingProj hk) barX (Fin.castLE hk ℓ) m = if m = ℓ then (1 : ℝ) else 0 :=
    fun m ↦ by
      rw [coordDeriv_pi_apply (hasFDerivAt_leadingProj hk barX).differentiableAt]
      simpa [leadingProj_apply, Pi.single_apply, Fin.castLE_inj] using
        coordDeriv_proj barX (Fin.castLE hk ℓ) (Fin.castLE hk m)
  simp_rw [hproj, ite_smul, one_smul, zero_smul]
  simp

/-- Transverse coordinate partial derivative of `barX ↦ f (leadingProj hk barX)` vanishes
whenever `f` is differentiable at `leadingProj hk barX`. -/
theorem coordDeriv_leadingProfile_transverseIdx {p q k : ℕ} (hk : k ≤ p)
    {f : (Fin k → ℝ) → (Fin q → ℝ)} {barX : Fin p → ℝ}
    (hf : DifferentiableAt ℝ f (leadingProj hk barX)) (a : Fin (p - k)) :
    coordDeriv (fun y ↦ f (leadingProj hk y)) barX (transverseIdx hk a) = 0 := by
  have hzero : leadingProjCLM hk (Pi.single (transverseIdx hk a) 1) = 0 := by
    ext ℓ; simp [leadingProjCLM]
  simpa [Function.comp_def, hzero] using coordDeriv_of_hasFDerivAt
    (hf.hasFDerivAt.comp barX (hasFDerivAt_leadingProj hk barX)) (transverseIdx hk a)

/-- Forward invariance theorem: for any profile `f : (Fin k → ℝ) → (Fin q → ℝ)` differentiable on
`leadingProj hk '' barE`, `barX ↦ f (leadingProj hk barX)` satisfies
`SatisfiesRectifiedInvariance hk · barE`. -/
theorem satisfiesRectifiedInvariance_of_leadingProfile {p q k : ℕ} (hk : k ≤ p)
    {f : (Fin k → ℝ) → (Fin q → ℝ)} {barE : Set (Fin p → ℝ)}
    (hf : ∀ barX ∈ barE, DifferentiableAt ℝ f (leadingProj hk barX)) :
    SatisfiesRectifiedInvariance hk (fun barX ↦ f (leadingProj hk barX)) barE :=
  (satisfiesRectifiedInvariance_iff hk _ _).mpr fun barX hX ↦
    ⟨(hf barX hX).comp barX (hasFDerivAt_leadingProj hk barX).differentiableAt,
      fun a ↦ coordDeriv_leadingProfile_transverseIdx hk (hf barX hX) a⟩

/-- Fiberwise constancy along convex transverse segments for solutions of
`SatisfiesRectifiedInvariance`. -/
theorem eq_of_satisfiesRectifiedInvariance_of_segment_subset {p q k : ℕ} (hk : k ≤ p)
    {barU : (Fin p → ℝ) → (Fin q → ℝ)} {barE : Set (Fin p → ℝ)}
    (hbarU : SatisfiesRectifiedInvariance hk barU barE)
    {x y : Fin p → ℝ} (hseg : segment ℝ x y ⊆ barE)
    (hproj : leadingProj hk x = leadingProj hk y) :
    barU x = barU y := by
  rw [satisfiesRectifiedInvariance_iff] at hbarU
  let γ : ℝ → Fin p → ℝ := fun t ↦ (1 - t) • x + t • y
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ barE := fun t ht ↦
    hseg (segment_eq_image ℝ x y ▸ ⟨t, ht, rfl⟩)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ barU (γ s)) 0 t := by
    intro t ht
    obtain ⟨hdiff, htrans⟩ := hbarU (γ t) (hγ_mem t ht)
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) ((-1 : ℝ) • x) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x
    have h2 : HasDerivAt (fun s : ℝ ↦ s • y) ((1 : ℝ) • y) t :=
      (hasDerivAt_id t).smul_const y
    have hγ' : HasDerivAt γ (y - x) t := by
      convert h1.add h2 using 1; simp [sub_eq_add_neg, add_comm]
    have hcomp : HasDerivAt (fun s ↦ barU (γ s)) (fderiv ℝ barU (γ t) (y - x)) t :=
      hdiff.hasFDerivAt.comp_hasDerivAt t hγ'
    have hzero : fderiv ℝ barU (γ t) (y - x) = 0 := by
      rw [fderiv_apply_eq_sum_coordDeriv, sum_fin_split hk]
      have hlead : ∀ ℓ : Fin k, (y - x) (Fin.castLE hk ℓ) = 0 := fun ℓ ↦
        sub_eq_zero.mpr (congrFun hproj ℓ).symm
      simp_rw [hlead, htrans]
      simp
    rwa [hzero] at hcomp
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have hf : HasFDerivWithinAt (fun s ↦ barU (γ s)) (0 : ℝ →L[ℝ] (Fin q → ℝ))
          (Set.Icc (0 : ℝ) 1) t := by
        simpa using (hderiv t ht).hasFDerivAt.hasFDerivWithinAt
      exact hf.fderivWithin (huniq t ht))
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [γ] using hconst

/-- General solution of the rectified invariance conditions on any domain `barE` with convex
transverse fibers: `SatisfiesRectifiedInvariance hk barU barE` implies `barU barX = f
(leadingProj hk barX)` for some `f : (Fin k → ℝ) → (Fin q → ℝ)`. -/
theorem exists_leadingProfile_of_satisfiesRectifiedInvariance {p q k : ℕ} (hk : k ≤ p)
    {barU : (Fin p → ℝ) → (Fin q → ℝ)} {barE : Set (Fin p → ℝ)}
    (hconv : ∀ x ∈ barE, ∀ y ∈ barE, leadingProj hk x = leadingProj hk y → segment ℝ x y ⊆ barE)
    (hbarU : SatisfiesRectifiedInvariance hk barU barE) :
    ∃ f : (Fin k → ℝ) → (Fin q → ℝ), ∀ barX ∈ barE, barU barX = f (leadingProj hk barX) := by
  classical
  refine ⟨fun r ↦ if h : ∃ y ∈ barE, leadingProj hk y = r then barU h.choose else 0, ?_⟩
  intro barX hX
  dsimp only
  split_ifs with hex
  · obtain ⟨hyE, hyproj⟩ := hex.choose_spec
    exact eq_of_satisfiesRectifiedInvariance_of_segment_subset hk hbarU
      (hconv barX hX hex.choose hyE hyproj.symm) hyproj.symm
  · exact False.elim (hex ⟨barX, hX, rfl⟩)

/-- Explicit global general solution on `Set.univ`: `SatisfiesRectifiedInvariance hk barU Set.univ`
holds if and only if `barU` is given by `barX ↦ f (leadingProj hk barX)` for a differentiable
profile `f : (Fin k → ℝ) → (Fin q → ℝ)`. -/
theorem satisfiesRectifiedInvariance_univ_iff {p q k : ℕ} (hk : k ≤ p)
    (barU : (Fin p → ℝ) → (Fin q → ℝ)) :
    SatisfiesRectifiedInvariance hk barU Set.univ ↔
      ∃ f : (Fin k → ℝ) → (Fin q → ℝ),
        Differentiable ℝ f ∧ ∀ barX : Fin p → ℝ, barU barX = f (leadingProj hk barX) := by
  constructor
  · intro hbarU
    refine ⟨fun r ↦ barU (extendLeading hk r 0), fun r ↦ ?_, fun barX ↦
      eq_of_satisfiesRectifiedInvariance_of_segment_subset hk hbarU (Set.subset_univ _) (by simp)⟩
    have hext : DifferentiableAt ℝ (fun r' : Fin k → ℝ ↦ extendLeading hk r' (0 : Fin p → ℝ)) r :=
      differentiableAt_pi.mpr fun i ↦ by
        by_cases hi : i.1 < k
        · simp only [extendLeading, hi, ↓reduceDIte]
          exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ)
            ⟨i.1, hi⟩).differentiableAt
        · simp only [extendLeading, hi, ↓reduceDIte]; exact differentiableAt_const _
    exact ((satisfiesRectifiedInvariance_iff hk _ _).mp hbarU _ trivial).1.comp r hext
  · rintro ⟨f, hf_diff, h_eq⟩
    rw [funext h_eq]
    exact satisfiesRectifiedInvariance_of_leadingProfile hk fun barX _ ↦
      hf_diff (leadingProj hk barX)

/-- The image of the graph of `u` over `E` under `rectifyingCoordMap hk lam` lies in the invariant
manifold `ū = f(x̄^1, ..., x̄^k)` if and only if `u` satisfies `SatisfiesKWaveEq lam f u E`. -/
theorem rectifiedGraph_mem_leadingProfile_iff_satisfiesKWaveEq {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (f : (Fin k → ℝ) → (Fin q → ℝ))
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (E : Set (Fin p → ℝ)) :
    (∀ x ∈ E,
        (rectifyingCoordMap hk lam (x, u x)).2 =
          f (leadingProj hk (rectifyingCoordMap hk lam (x, u x)).1)) ↔
      SatisfiesKWaveEq lam f u E := by
  simp [satisfiesKWaveEq_iff]

/-! ### Transformed hydrodynamic PDE and conditional symmetry system -/

/-- Total spatial derivative `Dr/Dx^j = ∂_j (y ↦ r(y, u(y)))(x)` of a linear Riemann invariant
along a state field `u : (Fin p → ℝ) → (Fin q → ℝ)`. -/
noncomputable def totalRiemannDeriv {p q : ℕ}
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (u : (Fin p → ℝ) → (Fin q → ℝ))
    (x : Fin p → ℝ) (j : Fin p) : ℝ :=
  coordDeriv (fun y ↦ riemannInvariant lam y (u y)) x j

/-- Unapplied functional definition of `totalRiemannDeriv`. -/
theorem totalRiemannDeriv_def {p q : ℕ} :
    totalRiemannDeriv (p := p) (q := q) =
      fun lam u x j ↦ coordDeriv (fun y ↦ riemannInvariant lam y (u y)) x j := by rfl

/-- Evaluation of `totalRiemannDeriv`. -/
@[simp, grind =]
theorem totalRiemannDeriv_apply {p q : ℕ}
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (u : (Fin p → ℝ) → (Fin q → ℝ))
    (x : Fin p → ℝ) (j : Fin p) :
    totalRiemannDeriv lam u x j = coordDeriv (fun y ↦ riemannInvariant lam y (u y)) x j := by rfl

/-- Explicit chain-rule expansion `Dr/Dx^j = λ_j(u(x)) + ∑ α, (∂r/∂u^α)(x, u(x)) ∂u^α/∂x^j(x)`. -/
theorem totalRiemannDeriv_eq {p q : ℕ}
    {lam : (Fin q → ℝ) → (Fin p → ℝ)} {u : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (hlam : DifferentiableAt ℝ lam (u x)) (hu : DifferentiableAt ℝ u x) (j : Fin p) :
    totalRiemannDeriv lam u x j =
      lam (u x) j +
        ∑ α : Fin q, coordDeriv (riemannInvariant lam x) (u x) α * coordDeriv u x j α := by
  have hsum : HasFDerivAt (fun y : Fin p → ℝ ↦ ∑ m : Fin p, lam (u y) m * y m)
      (∑ m : Fin p,
        ((x m • (fderiv ℝ (fun v ↦ lam v m) (u x)).comp (fderiv ℝ u x)) +
          lam (u x) m • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) m)) x := by
    simpa [Finset.sum_fn] using HasFDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦ by
      have hm : DifferentiableAt ℝ (fun v ↦ lam v m) (u x) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) m).differentiableAt.comp
          (u x) hlam
      have h1 := hm.hasFDerivAt.comp x hu.hasFDerivAt
      have h2 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) m).hasFDerivAt (x := x)
      simpa only [Pi.mul_def, Function.comp_def, ContinuousLinearMap.proj_apply,
        mul_comm (x m), add_comm] using h1.mul h2
  have hfun : (fun y ↦ riemannInvariant lam y (u y)) = fun y ↦ ∑ m : Fin p, lam (u y) m * y m := by
    ext y; simp
  rw [totalRiemannDeriv_apply, hfun, coordDeriv_of_hasFDerivAt hsum j]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ← coordDeriv_apply u x j]
  rw [add_comm]
  congr 1
  simp_rw [coordDeriv_riemannInvariant_state x hlam, Finset.sum_mul,
    fderiv_apply_eq_sum_coordDeriv (fun v ↦ lam v _) (u x) (coordDeriv u x j),
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Transformed `q × q` hydrodynamic system matrix `Ā^i` in rectified coordinates:
`∑ ℓ, (Dr^i/Dx^ℓ) A^ℓ(u(x))` for `i < k`, and `A^i(u(x))` for `k ≤ i < p`. -/
noncomputable def rectifiedSystemMatrix {p q k : ℕ} (_hk : k ≤ p)
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (x : Fin p → ℝ) (i : Fin p) : Matrix (Fin q) (Fin q) ℝ :=
  if h : i.1 < k then
    ∑ ℓ : Fin p, totalRiemannDeriv (lam ⟨i.1, h⟩) u x ℓ • A ℓ (u x)
  else
    A i (u x)

/-- Unapplied functional definition of `rectifiedSystemMatrix`. -/
theorem rectifiedSystemMatrix_def {p q k : ℕ} (hk : k ≤ p) :
    rectifiedSystemMatrix (q := q) hk = fun A lam u x i ↦
      if h : i.1 < k then
        ∑ ℓ : Fin p, totalRiemannDeriv (lam ⟨i.1, h⟩) u x ℓ • A ℓ (u x)
      else
        A i (u x) := by rfl

/-- Leading matrix `rectifiedSystemMatrix hk A lam u x (Fin.castLE hk s)`. -/
@[simp, grind =]
theorem rectifiedSystemMatrix_castLE {p q k : ℕ} (hk : k ≤ p)
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (x : Fin p → ℝ) (s : Fin k) :
    rectifiedSystemMatrix hk A lam u x (Fin.castLE hk s) =
      ∑ ℓ : Fin p, totalRiemannDeriv (lam s) u x ℓ • A ℓ (u x) := by
  simp [rectifiedSystemMatrix, s.isLt]

/-- Transverse matrix `rectifiedSystemMatrix hk A lam u x (transverseIdx hk a)`. -/
@[simp, grind =]
theorem rectifiedSystemMatrix_transverseIdx {p q k : ℕ} (hk : k ≤ p)
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (x : Fin p → ℝ) (a : Fin (p - k)) :
    rectifiedSystemMatrix hk A lam u x (transverseIdx hk a) = A (transverseIdx hk a) (u x) := by
  simp [rectifiedSystemMatrix]

private theorem differentiableAt_rectifiedComposite {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {u : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (fun y ↦ rectifiedSpaceCoord hk lam y (u y)) x :=
  differentiableAt_pi.mpr fun i ↦ by
    by_cases hi : i.1 < k
    · simp only [rectifiedSpaceCoord, hi, ↓reduceDIte, riemannInvariant_apply]
      exact DifferentiableAt.fun_sum fun m _ ↦ DifferentiableAt.mul
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) m).differentiableAt.comp
          (u x) (hlam ⟨i.1, hi⟩)).comp x hu)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) m).differentiableAt
    · simp only [rectifiedSpaceCoord, hi, ↓reduceDIte]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).differentiableAt

private theorem coordDeriv_u_of_rectifiedEq {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)}
    {u barU : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (heq : u =ᶠ[nhds x] fun y ↦ barU (rectifiedSpaceCoord hk lam y (u y)))
    (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hu : DifferentiableAt ℝ u x)
    (hbarU : DifferentiableAt ℝ barU (rectifiedSpaceCoord hk lam x (u x))) (ℓ : Fin p) :
    coordDeriv u x ℓ =
      (∑ s : Fin k,
          totalRiemannDeriv (lam s) u x ℓ •
            coordDeriv barU (rectifiedSpaceCoord hk lam x (u x)) (Fin.castLE hk s)) +
        ∑ a : Fin (p - k),
          (Pi.single ℓ (1 : ℝ) : Fin p → ℝ) (transverseIdx hk a) •
            coordDeriv barU (rectifiedSpaceCoord hk lam x (u x)) (transverseIdx hk a) := by
  let Ψ : (Fin p → ℝ) → (Fin p → ℝ) := fun y ↦ rectifiedSpaceCoord hk lam y (u y)
  have hΨ : DifferentiableAt ℝ Ψ x := differentiableAt_rectifiedComposite hk hlam hu
  have heq' : u =ᶠ[nhds x] barU ∘ Ψ := heq
  rw [coordDeriv_apply, heq'.fderiv_eq, ← coordDeriv_apply,
    coordDeriv_comp (h := barU) (g := Ψ) hbarU hΨ ℓ, sum_fin_split hk]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [coordDeriv_pi_apply hΨ ℓ (Fin.castLE hk s)]
    simp only [Ψ, rectifiedSpaceCoord_castLE, totalRiemannDeriv_apply]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [coordDeriv_pi_apply hΨ ℓ (transverseIdx hk a)]
    simp only [Ψ, rectifiedSpaceCoord_transverseIdx, coordDeriv_proj]

/-- Pointwise transformed PDE identity: when `u` agrees locally near `x` with `y ↦ barU
(rectifiedSpaceCoord hk lam y (u y))`, the hydrodynamic operator `∑ ℓ, A ℓ (u x) *ᵥ coordDeriv u x
ℓ` equals `∑ i, rectifiedSystemMatrix hk A lam u x i *ᵥ coordDeriv barU (rectifiedSpaceCoord hk lam
x (u x)) i`. -/
theorem hydrodynamicSum_eq_rectifiedSystemSum {p q k : ℕ} (hk : k ≤ p)
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)}
    {u barU : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (heq : u =ᶠ[nhds x] fun y ↦ barU (rectifiedSpaceCoord hk lam y (u y)))
    (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hu : DifferentiableAt ℝ u x)
    (hbarU : DifferentiableAt ℝ barU (rectifiedSpaceCoord hk lam x (u x))) :
    ∑ ℓ : Fin p, A ℓ (u x) *ᵥ coordDeriv u x ℓ =
      ∑ i : Fin p,
        rectifiedSystemMatrix hk A lam u x i *ᵥ
          coordDeriv barU (rectifiedSpaceCoord hk lam x (u x)) i := by
  simp_rw [coordDeriv_u_of_rectifiedEq hk heq hlam hu hbarU, Matrix.mulVec_add,
    Finset.sum_add_distrib]
  conv_rhs => rw [sum_fin_split hk]
  congr 1
  · simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [rectifiedSystemMatrix_castLE]; ext β
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · simp_rw [Matrix.mulVec_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [rectifiedSystemMatrix_transverseIdx]
    have hite : ∀ ℓ : Fin p,
        A ℓ (u x) *ᵥ ((Pi.single ℓ (1 : ℝ) : Fin p → ℝ) (transverseIdx hk a) •
          coordDeriv barU (rectifiedSpaceCoord hk lam x (u x)) (transverseIdx hk a)) =
        if ℓ = transverseIdx hk a then
          A ℓ (u x) *ᵥ coordDeriv barU (rectifiedSpaceCoord hk lam x (u x)) (transverseIdx hk a)
        else 0 := fun ℓ ↦ by
      by_cases h : ℓ = transverseIdx hk a
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [hite]; simp

/-- Linear relation `φ *ᵥ (fun m ↦ Dr^m/Dx^j) = fun i ↦ λ^i_j(u(x))` satisfied by the total
Riemann derivatives when `barU` satisfies the transverse invariance conditions at `barX`. -/
theorem phiMatrixFromPartials_mulVec_totalRiemannDeriv {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)}
    {u barU : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (heq : u =ᶠ[nhds x] fun y ↦ barU (rectifiedSpaceCoord hk lam y (u y)))
    (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hu : DifferentiableAt ℝ u x)
    (hbarU : DifferentiableAt ℝ barU (rectifiedSpaceCoord hk lam x (u x)))
    (htrans : ∀ a : Fin (p - k),
      coordDeriv barU (rectifiedSpaceCoord hk lam x (u x)) (transverseIdx hk a) = 0)
    (j : Fin p) :
    phiMatrixFromPartials lam x (u x)
        (fun m α ↦ coordDeriv barU (rectifiedSpaceCoord hk lam x (u x)) (Fin.castLE hk m) α) *ᵥ
        (fun m : Fin k ↦ totalRiemannDeriv (lam m) u x j) =
      fun i : Fin k ↦ lam i (u x) j := by
  let barX := rectifiedSpaceCoord hk lam x (u x)
  ext i
  have hu_j : coordDeriv u x j =
      ∑ m : Fin k, totalRiemannDeriv (lam m) u x j • coordDeriv barU barX (Fin.castLE hk m) := by
    rw [coordDeriv_u_of_rectifiedEq hk heq hlam hu hbarU j]
    simp_rw [htrans, smul_zero, Finset.sum_const_zero, add_zero]; rfl
  have htot := totalRiemannDeriv_eq (hlam i) hu j
  rw [hu_j] at htot
  simp only [Matrix.mulVec, dotProduct, phiMatrixFromPartials_apply, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [htot]
  have hsum : ∑ α : Fin q, coordDeriv (riemannInvariant (lam i) x) (u x) α *
      (∑ m : Fin k, totalRiemannDeriv (lam m) u x j • coordDeriv barU barX (Fin.castLE hk m)) α =
      ∑ m : Fin k, (∑ α : Fin q, coordDeriv (riemannInvariant (lam i) x) (u x) α *
        coordDeriv barU barX (Fin.castLE hk m) α) * totalRiemannDeriv (lam m) u x j := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Explicit formula `(Dr^i/Dx^j)|_{ū_{k+1}=...=ū_p=0} = ∑ ℓ, (φ⁻¹)^i_ℓ λ^ℓ_j(u(x))` whenever `φ`
is invertible. -/
theorem totalRiemannDeriv_eq_phiMatrix_inv_mul_lam {p q k : ℕ} (hk : k ≤ p)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)}
    {u barU : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (heq : u =ᶠ[nhds x] fun y ↦ barU (rectifiedSpaceCoord hk lam y (u y)))
    (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hu : DifferentiableAt ℝ u x)
    (hbarU : DifferentiableAt ℝ barU (rectifiedSpaceCoord hk lam x (u x)))
    (htrans : ∀ a : Fin (p - k),
      coordDeriv barU (rectifiedSpaceCoord hk lam x (u x)) (transverseIdx hk a) = 0)
    (hphi : IsUnit (phiMatrixFromPartials lam x (u x)
      (fun m α ↦ coordDeriv barU (rectifiedSpaceCoord hk lam x (u x)) (Fin.castLE hk m) α)))
    (i : Fin k) (j : Fin p) :
    totalRiemannDeriv (lam i) u x j =
      ∑ ℓ : Fin k,
        (phiMatrixFromPartials lam x (u x)
          (fun m α ↦
            coordDeriv barU (rectifiedSpaceCoord hk lam x (u x)) (Fin.castLE hk m) α))⁻¹ i ℓ *
          lam ℓ (u x) j := by
  set φ := phiMatrixFromPartials lam x (u x)
    (fun m α ↦ coordDeriv barU (rectifiedSpaceCoord hk lam x (u x)) (Fin.castLE hk m) α)
  have hdet : IsUnit φ.det := (Matrix.isUnit_iff_isUnit_det _).mp hphi
  have hinv := congrArg (fun v ↦ (φ⁻¹ *ᵥ v) i)
    (phiMatrixFromPartials_mulVec_totalRiemannDeriv hk heq hlam hu hbarU htrans j)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hinv
  exact hinv

/-- Implicit Jacobian matrix `φ(x̄)` expressed directly in rectified coordinates `(x̄, ū(x̄))` by
recovering `x = invRectifiedSpaceCoord hk lam barX (barU barX)`. -/
noncomputable def rectifiedPhiMatrix {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (barU : (Fin p → ℝ) → (Fin q → ℝ)) (barX : Fin p → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  phiMatrixFromPartials lam (invRectifiedSpaceCoord hk lam barX (barU barX)) (barU barX)
    (fun j α ↦ coordDeriv barU barX (Fin.castLE hk j) α)

/-- Unapplied functional definition of `rectifiedPhiMatrix`. -/
theorem rectifiedPhiMatrix_def {p q k : ℕ} (hk : k ≤ p) :
    rectifiedPhiMatrix (q := q) hk = fun lam barU barX ↦
      phiMatrixFromPartials lam (invRectifiedSpaceCoord hk lam barX (barU barX)) (barU barX)
        (fun j α ↦ coordDeriv barU barX (Fin.castLE hk j) α) := by rfl

/-- Evaluation of `rectifiedPhiMatrix hk lam barU barX` at entry `(i, j)`. -/
@[simp, grind =]
theorem rectifiedPhiMatrix_apply {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (barU : (Fin p → ℝ) → (Fin q → ℝ)) (barX : Fin p → ℝ) (i j : Fin k) :
    rectifiedPhiMatrix hk lam barU barX i j =
      (if i = j then (1 : ℝ) else 0) -
        ∑ α : Fin q,
          coordDeriv (riemannInvariant (lam i) (invRectifiedSpaceCoord hk lam barX (barU barX)))
            (barU barX) α * coordDeriv barU barX (Fin.castLE hk j) α := by
  simp only [rectifiedPhiMatrix, phiMatrixFromPartials_apply]

/-- Overdetermined conditional symmetry PDE system in rectified coordinates `(x̄, ū)` defining
Riemann `k`-wave solutions of `A^i(u) u_i = 0`. -/
def SatisfiesConditionalSymmetrySystem {p q k : ℕ} (hk : k ≤ p)
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (barU : (Fin p → ℝ) → (Fin q → ℝ)) (barE : Set (Fin p → ℝ)) : Prop :=
  SatisfiesRectifiedInvariance hk barU barE ∧
    ∀ barX ∈ barE, (∀ s : Fin k, DifferentiableAt ℝ (lam s) (barU barX)) ∧
      IsUnit (leadingWaveMatrix hk lam (barU barX)) ∧
      IsUnit (rectifiedPhiMatrix hk lam barU barX) ∧
      ∑ i : Fin k, ∑ j : Fin k, ∑ ℓ : Fin p,
        ((rectifiedPhiMatrix hk lam barU barX)⁻¹ i j * lam j (barU barX) ℓ) •
          (A ℓ (barU barX) *ᵥ coordDeriv barU barX (Fin.castLE hk i)) = 0

/-- Unapplied functional definition of `SatisfiesConditionalSymmetrySystem`. -/
theorem satisfiesConditionalSymmetrySystem_def {p q k : ℕ} (hk : k ≤ p) :
    SatisfiesConditionalSymmetrySystem (q := q) hk = fun A lam barU barE ↦
      SatisfiesRectifiedInvariance hk barU barE ∧
        ∀ barX ∈ barE, (∀ s : Fin k, DifferentiableAt ℝ (lam s) (barU barX)) ∧
          IsUnit (leadingWaveMatrix hk lam (barU barX)) ∧
          IsUnit (rectifiedPhiMatrix hk lam barU barX) ∧
          ∑ i : Fin k, ∑ j : Fin k, ∑ ℓ : Fin p,
            ((rectifiedPhiMatrix hk lam barU barX)⁻¹ i j * lam j (barU barX) ℓ) •
              (A ℓ (barU barX) *ᵥ coordDeriv barU barX (Fin.castLE hk i)) = 0 := by rfl

/-- Unfolding equivalence for `SatisfiesConditionalSymmetrySystem`. -/
@[simp, grind =]
theorem satisfiesConditionalSymmetrySystem_iff {p q k : ℕ} (hk : k ≤ p)
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (barU : (Fin p → ℝ) → (Fin q → ℝ)) (barE : Set (Fin p → ℝ)) :
    SatisfiesConditionalSymmetrySystem hk A lam barU barE ↔
      SatisfiesRectifiedInvariance hk barU barE ∧
        ∀ barX ∈ barE, (∀ s : Fin k, DifferentiableAt ℝ (lam s) (barU barX)) ∧
          IsUnit (leadingWaveMatrix hk lam (barU barX)) ∧
          IsUnit (rectifiedPhiMatrix hk lam barU barX) ∧
          ∑ i : Fin k, ∑ j : Fin k, ∑ ℓ : Fin p,
            ((rectifiedPhiMatrix hk lam barU barX)⁻¹ i j * lam j (barU barX) ℓ) •
              (A ℓ (barU barX) *ᵥ coordDeriv barU barX (Fin.castLE hk i)) = 0 := by rfl

/-- Main equivalence theorem for the conditional symmetry reduction: for a differentiable state
map `u` on an open domain `E` related to a rectified invariant map `barU` on `barE` via
`rectifiedSpaceCoord hk lam`, `u` solves `SatisfiesHydrodynamicSystem A u E` if and only if `barU`
solves `SatisfiesConditionalSymmetrySystem hk A lam barU barE`. -/
theorem satisfiesHydrodynamicSystem_iff_conditionalSymmetrySystem {p q k : ℕ} (hk : k ≤ p)
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)}
    {u barU : (Fin p → ℝ) → (Fin q → ℝ)} {E barE : Set (Fin p → ℝ)}
    (hE : IsOpen E) (hu_diff : ∀ x ∈ E, DifferentiableAt ℝ u x)
    (hlam_diff : ∀ x ∈ E, ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hΛ : ∀ x ∈ E, IsUnit (leadingWaveMatrix hk lam (u x)))
    (hbarU_inv : SatisfiesRectifiedInvariance hk barU barE)
    (hphi : ∀ barX ∈ barE, IsUnit (rectifiedPhiMatrix hk lam barU barX))
    (hmaps : Set.MapsTo (fun x ↦ rectifiedSpaceCoord hk lam x (u x)) E barE)
    (hsurj : Set.SurjOn (fun x ↦ rectifiedSpaceCoord hk lam x (u x)) E barE)
    (hu_eq : ∀ x ∈ E, u x = barU (rectifiedSpaceCoord hk lam x (u x))) :
    SatisfiesHydrodynamicSystem A u E ↔
      SatisfiesConditionalSymmetrySystem hk A lam barU barE := by
  have hpointwise : ∀ x ∈ E,
      let barX := rectifiedSpaceCoord hk lam x (u x)
      ∑ ℓ : Fin p, A ℓ (u x) *ᵥ coordDeriv u x ℓ =
        ∑ i : Fin k, ∑ j : Fin k, ∑ ℓ : Fin p,
          ((rectifiedPhiMatrix hk lam barU barX)⁻¹ i j * lam j (barU barX) ℓ) •
            (A ℓ (barU barX) *ᵥ coordDeriv barU barX (Fin.castLE hk i)) := by
    intro x hx; dsimp only
    set barX := rectifiedSpaceCoord hk lam x (u x)
    have hbarX : barX ∈ barE := hmaps hx
    obtain ⟨hbarU_d, htrans⟩ := (satisfiesRectifiedInvariance_iff hk _ _).mp hbarU_inv barX hbarX
    have hev : u =ᶠ[nhds x] fun y ↦ barU (rectifiedSpaceCoord hk lam y (u y)) :=
      Filter.eventually_of_mem (hE.mem_nhds hx) fun y hy ↦ hu_eq y hy
    have hinv_x : invRectifiedSpaceCoord hk lam barX (barU barX) = x := by
      rw [← hu_eq x hx]; exact invRectifiedSpaceCoord_rectifiedSpaceCoord hk x (hΛ x hx)
    have hphi_eq : rectifiedPhiMatrix hk lam barU barX =
        phiMatrixFromPartials lam x (u x)
          (fun m α ↦ coordDeriv barU barX (Fin.castLE hk m) α) := by
      rw [rectifiedPhiMatrix, hinv_x, ← hu_eq x hx]
    have hphi_x : IsUnit (phiMatrixFromPartials lam x (u x)
        (fun m α ↦ coordDeriv barU barX (Fin.castLE hk m) α)) := hphi_eq ▸ hphi barX hbarX
    rw [hydrodynamicSum_eq_rectifiedSystemSum hk A hev (hlam_diff x hx) (hu_diff x hx) hbarU_d,
      sum_fin_split hk]
    have htr_zero : ∑ a : Fin (p - k), rectifiedSystemMatrix hk A lam u x (transverseIdx hk a) *ᵥ
        coordDeriv barU barX (transverseIdx hk a) = 0 := by
      simp_rw [htrans, Matrix.mulVec_zero, Finset.sum_const_zero]
    rw [htr_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rectifiedSystemMatrix_castLE]
    have htot : ∀ ℓ : Fin p, totalRiemannDeriv (lam i) u x ℓ =
        ∑ j : Fin k, (rectifiedPhiMatrix hk lam barU barX)⁻¹ i j * lam j (u x) ℓ := fun ℓ ↦ by
      rw [totalRiemannDeriv_eq_phiMatrix_inv_mul_lam hk hev (hlam_diff x hx) (hu_diff x hx)
        hbarU_d htrans hphi_x i ℓ, ← hphi_eq]
    conv_rhs => enter [2, j, 2, ℓ]; rw [← hu_eq x hx]
    ext β
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
    have hlhs : ∑ α : Fin q, ∑ ℓ : Fin p,
          totalRiemannDeriv (lam i) u x ℓ * A ℓ (u x) β α *
            coordDeriv barU barX (Fin.castLE hk i) α =
        ∑ ℓ : Fin p, totalRiemannDeriv (lam i) u x ℓ *
          ∑ α : Fin q, A ℓ (u x) β α * coordDeriv barU barX (Fin.castLE hk i) α := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlhs]; simp_rw [htot, Finset.sum_mul]; exact Finset.sum_comm
  constructor
  · intro hhydro
    rw [satisfiesHydrodynamicSystem_iff] at hhydro
    refine ⟨hbarU_inv, fun barX hbarX ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := hsurj hbarX
    exact ⟨fun s ↦ by rw [← hu_eq x hx]; exact hlam_diff x hx s,
      by rw [← hu_eq x hx]; exact hΛ x hx, hphi _ hbarX,
      (hpointwise x hx).symm.trans (hhydro x hx).2⟩
  · intro hcond
    rw [satisfiesConditionalSymmetrySystem_iff] at hcond
    exact (satisfiesHydrodynamicSystem_iff A u E).mpr fun x hx ↦
      ⟨hu_diff x hx, (hpointwise x hx).trans (hcond.2 _ (hmaps hx)).2.2.2⟩

/-- Specialization of `satisfiesHydrodynamicSystem_iff_conditionalSymmetrySystem` to a Riemann
`k`-wave `u(x) = f(r^1(x, u(x)), ..., r^k(x, u(x)))` on an open domain `E`. -/
theorem satisfiesHydrodynamicSystem_kWave_iff_conditionalSymmetrySystem {p q k : ℕ} (hk : k ≤ p)
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {E : Set (Fin p → ℝ)}
    (hE : IsOpen E) (hkwave : SatisfiesKWaveEq lam f u E)
    (hu_diff : ∀ x ∈ E, DifferentiableAt ℝ u x)
    (hf_diff : ∀ x ∈ E, DifferentiableAt ℝ f (riemannInvariants lam x (u x)))
    (hlam_diff : ∀ x ∈ E, ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hΛ : ∀ x ∈ E, IsUnit (leadingWaveMatrix hk lam (u x)))
    (hphi : ∀ x ∈ E, IsUnit (phiMatrix lam f x (u x))) :
    SatisfiesHydrodynamicSystem A u E ↔
      SatisfiesConditionalSymmetrySystem hk A lam
        (fun barX ↦ f (leadingProj hk barX))
        ((fun x ↦ rectifiedSpaceCoord hk lam x (u x)) '' E) := by
  let barE := (fun x ↦ rectifiedSpaceCoord hk lam x (u x)) '' E
  let barU : (Fin p → ℝ) → (Fin q → ℝ) := fun barX ↦ f (leadingProj hk barX)
  rw [satisfiesKWaveEq_iff] at hkwave
  have hu_eq : ∀ x ∈ E, u x = barU (rectifiedSpaceCoord hk lam x (u x)) := fun x hx ↦ by
    simpa [barU] using hkwave x hx
  have hbarU_inv : SatisfiesRectifiedInvariance hk barU barE :=
    satisfiesRectifiedInvariance_of_leadingProfile hk
      (by rintro _ ⟨x, hx, rfl⟩; simpa using hf_diff x hx)
  have hphi_bar : ∀ barX ∈ barE, IsUnit (rectifiedPhiMatrix hk lam barU barX) := by
    rintro _ ⟨x, hx, rfl⟩
    have hinv_x : invRectifiedSpaceCoord hk lam (rectifiedSpaceCoord hk lam x (u x))
        (barU (rectifiedSpaceCoord hk lam x (u x))) = x := by
      rw [← hu_eq x hx]; exact invRectifiedSpaceCoord_rectifiedSpaceCoord hk x (hΛ x hx)
    have hderiv_f : (fun j α ↦
        coordDeriv barU (rectifiedSpaceCoord hk lam x (u x)) (Fin.castLE hk j) α) =
        coordDeriv f (riemannInvariants lam x (u x)) := by
      ext j α
      have hfd : DifferentiableAt ℝ f (leadingProj hk (rectifiedSpaceCoord hk lam x (u x))) := by
        simpa using hf_diff x hx
      rw [coordDeriv_leadingProfile_castLE hk hfd j, leadingProj_rectifiedSpaceCoord]
    have hrect : rectifiedPhiMatrix hk lam barU (rectifiedSpaceCoord hk lam x (u x)) =
        phiMatrix lam f x (u x) := by
      rw [phiMatrix_eq_phiMatrixFromPartials lam (hf_diff x hx), rectifiedPhiMatrix, hinv_x,
        ← hu_eq x hx, hderiv_f]
    exact hrect ▸ hphi x hx
  exact satisfiesHydrodynamicSystem_iff_conditionalSymmetrySystem hk A hE hu_diff hlam_diff hΛ
    hbarU_inv hphi_bar (Set.mapsTo_image _ E) (Set.surjOn_image _ E) hu_eq

end Papers.arxiv_2108_04767
