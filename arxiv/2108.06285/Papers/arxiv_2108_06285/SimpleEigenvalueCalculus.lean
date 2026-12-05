module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo S. Leite, Carlos Tomei, "The
   geometry of spectral interlacing", arXiv:2108.06285, https://arxiv.org/abs/2108.06285.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Smoothness and First-Order Derivative of Simple Symmetric Matrix Eigenvalues

Develops the local differential calculus for simple eigenvalues of real symmetric matrices used in
Sections 3 and 4 of Leite–Tomei (`` (ii) and ``
(ii), citing Lax):

- Existence of unit eigenvectors for each ascending eigenvalue `Matrix.IsHermitian.eigenvaluesInc`
  and construction of an orthonormal eigenbasis when the spectrum is simple (`StrictMono`).
- `C^k` (`1 ≤ k`) local regularity of `x ↦ (hA x).eigenvaluesInc idx` near any point `x₀` where
  `A x₀` has simple spectrum, proved via the inverse function theorem
  (`TauCeti.ContDiffOn.exists_openPartialHomeomorph`) applied to the eigenvector–eigenvalue system
  `(M, w, λ) ↦ (M, M w - λ w, ⟪w, w⟫ - 1)` together with Weyl continuity of ordered eigenvalues
  (`Matrix.continuous_eigenvalues₀`).
- First-order Fréchet derivative (Hellmann–Feynman formula):
  `D(λᵢ ∘ A)(x₀)(dx) = ⟪w, ((fderiv ℝ A x₀) dx).toEuclideanLin w⟫_ℝ = w ⬝ᵥ ((D A(x₀) dx) *ᵥ w)`.

## Main declarations

- `Papers.arxiv_2108_06285.exists_unit_eigenvector_eigenvaluesInc`: unit eigenvector for each
  ascending eigenvalue of a real symmetric matrix.
- `Papers.arxiv_2108_06285.eq_smul_of_simple_eigenvalue`: one-dimensionality of simple
  eigenspaces.
- `Papers.arxiv_2108_06285.orthonormal_of_simple_eigenvectors`,
  `Papers.arxiv_2108_06285.span_eq_top_of_simple_eigenvectors`,
  `Papers.arxiv_2108_06285.orthonormalBasisOfSimpleEigenvectors`,
  `Papers.arxiv_2108_06285.eigenvectorCoordEquivOfSimple`: orthonormal eigenbasis and isometric
  coordinate equivalence for simple real symmetric matrices.
- `Papers.arxiv_2108_06285.hellmannFeynmanCLM`: continuous linear functional
  `dx ↦ ⟪w, (L dx).toEuclideanLin w⟫_ℝ`.
- `Papers.arxiv_2108_06285.contDiffAt_eigenvaluesInc_of_simple`: `C^k` smoothness (`1 ≤ k`) of a
  simple ascending eigenvalue along a `C^k` symmetric matrix family.
- `Papers.arxiv_2108_06285.hasFDerivAt_eigenvaluesInc_of_simple`,
  `Papers.arxiv_2108_06285.hasFDerivAt_eigenvaluesInc_of_hasFDerivAt`,
  `Papers.arxiv_2108_06285.fderiv_eigenvaluesInc_of_simple_apply`,
  `Papers.arxiv_2108_06285.fderiv_eigenvaluesInc_of_simple_apply_dotProduct`: Hellmann–Feynman
  Fréchet derivative formulas.

## Source correspondence

- Section 3 (`` (ii)) & Section 4 (`` (ii)), citing
  Lax: `contDiffAt_eigenvaluesInc_of_simple`, `hasFDerivAt_eigenvaluesInc_of_simple`,
  `orthonormalBasisOfSimpleEigenvectors`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ContDiff InnerProductSpace Matrix.Norms.L2Operator
open Filter Matrix Set Topology

namespace Papers.arxiv_2108_06285

section EigenvectorBasis

private lemma toEuclideanLin_eq_smul_iff {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (w : EuclideanSpace ℝ (Fin m)) (μ : ℝ) :
    M.toEuclideanLin w = μ • w ↔ M *ᵥ w.ofLp = μ • w.ofLp :=
  ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by ext i; exact congrFun h i⟩

private lemma inner_toEuclideanLin_eq_dotProduct {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    ⟪w, B.toEuclideanLin w⟫_ℝ = w.ofLp ⬝ᵥ (B *ᵥ w.ofLp) := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, Matrix.toLpLin_apply, RCLike.inner_apply', conj_trivial, mul_comm]

/-- Every ascending eigenvalue of a real symmetric matrix admits a unit eigenvector. -/
theorem exists_unit_eigenvector_eigenvaluesInc {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) (i : Fin m) :
    ∃ w : EuclideanSpace ℝ (Fin m), ‖w‖ = 1 ∧
      M *ᵥ w.ofLp =
        (hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) • w.ofLp := by
  let j : Fin (Fintype.card (Fin m)) := (Fin.cast (Fintype.card_fin m).symm i).rev
  let k : Fin m := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))) j
  refine ⟨hM.eigenvectorBasis k, hM.eigenvectorBasis.orthonormal.1 k, ?_⟩
  rw [hM.mulVec_eigenvectorBasis k]
  congr 1
  rw [hM.eigenvalues_apply_equivOfCardEq j, ← hM.eigenvaluesInc_rev_eq_eigenvalues₀ j]
  simp [j]

/-- Any family of unit eigenvectors corresponding to the distinct ascending eigenvalues of a
real symmetric matrix with simple spectrum is orthonormal. -/
theorem orthonormal_of_simple_eigenvectors {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    (hsimple : StrictMono hM.eigenvaluesInc)
    {w : Fin m → EuclideanSpace ℝ (Fin m)}
    (hw_norm : ∀ i, ‖w i‖ = 1)
    (hw_eig : ∀ i, M *ᵥ (w i).ofLp =
      (hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) • (w i).ofLp) :
    Orthonormal ℝ w := by
  refine ⟨hw_norm, fun {i j} hij ↦ ?_⟩
  let μ : Fin m → ℝ := fun r ↦ hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm r)
  have hμ_ne : μ i ≠ μ j := by
    intro h
    apply hij
    have hcast : Fin.cast (Fintype.card_fin m).symm i = Fin.cast (Fintype.card_fin m).symm j :=
      hsimple.injective h
    exact Fin.ext (by simpa using congrArg Fin.val hcast)
  have hsym : M.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hM
  have hwi : M.toEuclideanLin (w i) = μ i • w i :=
    (toEuclideanLin_eq_smul_iff M (w i) (μ i)).mpr (hw_eig i)
  have hwj : M.toEuclideanLin (w j) = μ j • w j :=
    (toEuclideanLin_eq_smul_iff M (w j) (μ j)).mpr (hw_eig j)
  have hrel : μ i * ⟪w i, w j⟫_ℝ = μ j * ⟪w i, w j⟫_ℝ := by
    calc μ i * ⟪w i, w j⟫_ℝ
        = ⟪μ i • w i, w j⟫_ℝ := by rw [inner_smul_left, conj_trivial]
      _ = ⟪M.toEuclideanLin (w i), w j⟫_ℝ := by rw [hwi]
      _ = ⟪w i, M.toEuclideanLin (w j)⟫_ℝ := hsym (w i) (w j)
      _ = ⟪w i, μ j • w j⟫_ℝ := by rw [hwj]
      _ = μ j * ⟪w i, w j⟫_ℝ := by rw [inner_smul_right]
  have hprod : (μ i - μ j) * ⟪w i, w j⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hμ_ne)

/-- Any family of unit eigenvectors corresponding to the distinct ascending eigenvalues of a
real symmetric matrix with simple spectrum spans `EuclideanSpace ℝ (Fin m)`. -/
theorem span_eq_top_of_simple_eigenvectors {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    (hsimple : StrictMono hM.eigenvaluesInc)
    {w : Fin m → EuclideanSpace ℝ (Fin m)}
    (hw_norm : ∀ i, ‖w i‖ = 1)
    (hw_eig : ∀ i, M *ᵥ (w i).ofLp =
      (hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) • (w i).ofLp) :
    Submodule.span ℝ (Set.range w) = ⊤ := by
  have horth := orthonormal_of_simple_eigenvectors hM hsimple hw_norm hw_eig
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin, finrank_euclideanSpace_fin]

/-- Orthonormal eigenbasis formed by any choice of unit eigenvectors for a real symmetric matrix
with simple spectrum. -/
def orthonormalBasisOfSimpleEigenvectors {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    (hsimple : StrictMono hM.eigenvaluesInc)
    {w : Fin m → EuclideanSpace ℝ (Fin m)}
    (hw_norm : ∀ i, ‖w i‖ = 1)
    (hw_eig : ∀ i, M *ᵥ (w i).ofLp =
      (hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) • (w i).ofLp) :
    OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
  let horth := orthonormal_of_simple_eigenvectors hM hsimple hw_norm hw_eig
  let b := Module.Basis.mk horth.linearIndependent
    (span_eq_top_of_simple_eigenvectors hM hsimple hw_norm hw_eig).ge
  b.toOrthonormalBasis (by rwa [Module.Basis.coe_mk])

@[simp]
theorem orthonormalBasisOfSimpleEigenvectors_apply {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    (hsimple : StrictMono hM.eigenvaluesInc)
    {w : Fin m → EuclideanSpace ℝ (Fin m)}
    (hw_norm : ∀ i, ‖w i‖ = 1)
    (hw_eig : ∀ i, M *ᵥ (w i).ofLp =
      (hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) • (w i).ofLp)
    (i : Fin m) :
    orthonormalBasisOfSimpleEigenvectors hM hsimple hw_norm hw_eig i = w i := by
  simp [orthonormalBasisOfSimpleEigenvectors]

/-- Isometric coordinate equivalence `u ↦ WithLp.toLp 2 (fun i ↦ ⟪w i, u⟫_ℝ)` induced by an
orthonormal eigenbasis of unit eigenvectors for a simple real symmetric matrix. -/
def eigenvectorCoordEquivOfSimple {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    (hsimple : StrictMono hM.eigenvaluesInc)
    {w : Fin m → EuclideanSpace ℝ (Fin m)}
    (hw_norm : ∀ i, ‖w i‖ = 1)
    (hw_eig : ∀ i, M *ᵥ (w i).ofLp =
      (hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) • (w i).ofLp) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (orthonormalBasisOfSimpleEigenvectors hM hsimple hw_norm hw_eig).repr

@[simp]
theorem eigenvectorCoordEquivOfSimple_apply {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    (hsimple : StrictMono hM.eigenvaluesInc)
    {w : Fin m → EuclideanSpace ℝ (Fin m)}
    (hw_norm : ∀ i, ‖w i‖ = 1)
    (hw_eig : ∀ i, M *ᵥ (w i).ofLp =
      (hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) • (w i).ofLp)
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (eigenvectorCoordEquivOfSimple hM hsimple hw_norm hw_eig u).ofLp i = ⟪w i, u⟫_ℝ := by
  simp [eigenvectorCoordEquivOfSimple, OrthonormalBasis.repr_apply_apply]

/-- For a real symmetric matrix with simple spectrum, the eigenspace of each ascending eigenvalue
is spanned by any corresponding unit eigenvector `w₀`. -/
theorem eq_smul_of_simple_eigenvalue {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    (hsimple : StrictMono hM.eigenvaluesInc) (i : Fin m)
    {w₀ : EuclideanSpace ℝ (Fin m)} (hw₀_norm : ‖w₀‖ = 1)
    (hw₀_eig : M *ᵥ w₀.ofLp =
      (hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) • w₀.ofLp)
    {u : EuclideanSpace ℝ (Fin m)}
    (hu_eig : M *ᵥ u.ofLp =
      (hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) • u.ofLp) :
    u = ⟪w₀, u⟫_ℝ • w₀ := by
  classical
  choose wBase hwBase_norm hwBase_eig using exists_unit_eigenvector_eigenvaluesInc hM
  let w : Fin m → EuclideanSpace ℝ (Fin m) := fun j ↦ if j = i then w₀ else wBase j
  have hw_norm : ∀ j, ‖w j‖ = 1 := fun j ↦ by
    dsimp [w]
    split_ifs with h
    · exact hw₀_norm
    · exact hwBase_norm j
  have hw_eig : ∀ j, M *ᵥ (w j).ofLp =
      (hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j)) • (w j).ofLp := fun j ↦ by
    dsimp [w]
    split_ifs with h
    · subst h; exact hw₀_eig
    · exact hwBase_eig j
  let b := orthonormalBasisOfSimpleEigenvectors hM hsimple hw_norm hw_eig
  have hbi : b i = w₀ := by simp [b, w]
  have hsym : M.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hM
  let μ : Fin m → ℝ := fun r ↦ hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm r)
  have hu_lin : M.toEuclideanLin u = μ i • u :=
    (toEuclideanLin_eq_smul_iff M u (μ i)).mpr hu_eig
  have horth : ∀ j : Fin m, j ≠ i → ⟪b j, u⟫_ℝ = 0 := fun j hji ↦ by
    have hμ_ne : μ j ≠ μ i := by
      intro h
      apply hji
      have hcast : Fin.cast (Fintype.card_fin m).symm j = Fin.cast (Fintype.card_fin m).symm i :=
        hsimple.injective h
      exact Fin.ext (by simpa using congrArg Fin.val hcast)
    have hbj : M.toEuclideanLin (b j) = μ j • b j := by
      rw [orthonormalBasisOfSimpleEigenvectors_apply]
      exact (toEuclideanLin_eq_smul_iff M (w j) (μ j)).mpr (hw_eig j)
    have hrel : μ j * ⟪b j, u⟫_ℝ = μ i * ⟪b j, u⟫_ℝ := by
      calc μ j * ⟪b j, u⟫_ℝ
          = ⟪μ j • b j, u⟫_ℝ := by rw [inner_smul_left, conj_trivial]
        _ = ⟪M.toEuclideanLin (b j), u⟫_ℝ := by rw [hbj]
        _ = ⟪b j, M.toEuclideanLin u⟫_ℝ := hsym (b j) u
        _ = ⟪b j, μ i • u⟫_ℝ := by rw [hu_lin]
        _ = μ i * ⟪b j, u⟫_ℝ := by rw [inner_smul_right]
    have hprod : (μ j - μ i) * ⟪b j, u⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hμ_ne)
  calc u = ∑ j : Fin m, (b.repr u).ofLp j • b j := (b.sum_repr u).symm
    _ = ∑ j : Fin m, ⟪b j, u⟫_ℝ • b j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [OrthonormalBasis.repr_apply_apply]
    _ = ⟪b i, u⟫_ℝ • b i := Finset.sum_eq_single i
        (fun j _ hji ↦ by rw [horth j hji, zero_smul])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
    _ = ⟪w₀, u⟫_ℝ • w₀ := by rw [hbi]

end EigenvectorBasis

section SimpleEigenvalueImplicit

private abbrev MatSpace (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
private abbrev EigPair (m : ℕ) := EuclideanSpace ℝ (Fin m) × ℝ

private def applyMatCLM (m : ℕ) :
    MatSpace m →L[ℝ] (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
  LinearMap.toContinuousLinearMap
    { toFun M := M.toEuclideanLin.toContinuousLinearMap
      map_add' M₁ M₂ := by
        ext w i
        simp [Matrix.toLpLin_apply]
      map_smul' c M := by
        ext w i
        simp [Matrix.toLpLin_apply] }

private lemma applyMatCLM_apply {m : ℕ} (M : MatSpace m) (w : EuclideanSpace ℝ (Fin m)) :
    applyMatCLM m M w = M.toEuclideanLin w := rfl

private def eigMap (m : ℕ) (p : MatSpace m × EigPair m) : EigPair m :=
  (applyMatCLM m p.1 p.2.1 - p.2.2 • p.2.1, ⟪p.2.1, p.2.1⟫_ℝ - 1)

private def eigAugMap (m : ℕ) (p : MatSpace m × EigPair m) : MatSpace m × EigPair m :=
  (p.1, eigMap m p)

private lemma contDiff_eigMap (m : ℕ) : ContDiff ℝ ⊤ (eigMap m) := by
  have h1 : ContDiff ℝ ⊤ (fun p : MatSpace m × EigPair m ↦ applyMatCLM m p.1 p.2.1) :=
    ((applyMatCLM m).contDiff.comp contDiff_fst).clm_apply (contDiff_fst.comp contDiff_snd)
  have h2 : ContDiff ℝ ⊤ (fun p : MatSpace m × EigPair m ↦ p.2.2 • p.2.1) :=
    (contDiff_snd.comp contDiff_snd).smul (contDiff_fst.comp contDiff_snd)
  have h3 : ContDiff ℝ ⊤ (fun p : MatSpace m × EigPair m ↦ ⟪p.2.1, p.2.1⟫_ℝ - 1) :=
    ((contDiff_fst.comp contDiff_snd).inner ℝ (contDiff_fst.comp contDiff_snd)).sub contDiff_const
  exact (h1.sub h2).prodMk h3

private lemma contDiff_eigAugMap (m : ℕ) : ContDiff ℝ ⊤ (eigAugMap m) :=
  contDiff_fst.prodMk (contDiff_eigMap m)

private def eigMatDerivCLM {m : ℕ} (w₀ : EuclideanSpace ℝ (Fin m)) :
    MatSpace m →L[ℝ] EigPair m :=
  ((applyMatCLM m).flip w₀).prod 0

private def eigPairDerivLin {m : ℕ} (M₀ : MatSpace m) (w₀ : EuclideanSpace ℝ (Fin m)) (μ₀ : ℝ) :
    EigPair m →ₗ[ℝ] EigPair m where
  toFun dy := (M₀.toEuclideanLin dy.1 - μ₀ • dy.1 - dy.2 • w₀, 2 * ⟪w₀, dy.1⟫_ℝ)
  map_add' dy₁ dy₂ := by
    ext r
    · change (M₀ *ᵥ (dy₁.1.ofLp + dy₂.1.ofLp)) r - μ₀ * (dy₁.1.ofLp r + dy₂.1.ofLp r) -
          (dy₁.2 + dy₂.2) * w₀.ofLp r =
        ((M₀ *ᵥ dy₁.1.ofLp) r - μ₀ * dy₁.1.ofLp r - dy₁.2 * w₀.ofLp r) +
          ((M₀ *ᵥ dy₂.1.ofLp) r - μ₀ * dy₂.1.ofLp r - dy₂.2 * w₀.ofLp r)
      simp only [Matrix.mulVec_add, Pi.add_apply]
      ring
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
      ring
  map_smul' c dy := by
    ext r
    · change (M₀ *ᵥ (c • dy.1.ofLp)) r - μ₀ * (c * dy.1.ofLp r) -
          (c * dy.2) * w₀.ofLp r =
        c * ((M₀ *ᵥ dy.1.ofLp) r - μ₀ * dy.1.ofLp r - dy.2 * w₀.ofLp r)
      simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, RingHom.id_apply, smul_eq_mul]
      ring

private lemma eigPairDerivLin_injective {m : ℕ}
    {M₀ : MatSpace m} (hM₀ : M₀.IsHermitian)
    (hsimple : StrictMono hM₀.eigenvaluesInc) (i : Fin m)
    {w₀ : EuclideanSpace ℝ (Fin m)} (hw₀_norm : ‖w₀‖ = 1)
    (hw₀_eig : M₀ *ᵥ w₀.ofLp =
      (hM₀.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) • w₀.ofLp) :
    Function.Injective
      (eigPairDerivLin M₀ w₀ (hM₀.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i))) := by
  let μ₀ := hM₀.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨dw, dlam⟩ hmem
  rw [LinearMap.mem_ker, Prod.mk_eq_zero] at hmem
  obtain ⟨h1, h2⟩ := hmem
  have h1' : M₀.toEuclideanLin dw - μ₀ • dw - dlam • w₀ = 0 := h1
  have h2' : 2 * ⟪w₀, dw⟫_ℝ = 0 := h2
  have hinner0 : ⟪w₀, dw⟫_ℝ = 0 := (mul_eq_zero.mp h2').resolve_left two_ne_zero
  have hw₀_lin : M₀.toEuclideanLin w₀ = μ₀ • w₀ :=
    (toEuclideanLin_eq_smul_iff M₀ w₀ μ₀).mpr hw₀_eig
  have hsym : M₀.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hM₀
  have hnorm1 : ⟪w₀, w₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hw₀_norm, one_pow]
  have hdlam0 : dlam = 0 := by
    have hsub : M₀.toEuclideanLin dw - μ₀ • dw = dlam • w₀ := sub_eq_zero.mp h1'
    have hcalc := congrArg (fun v ↦ ⟪w₀, v⟫_ℝ) hsub
    rw [inner_sub_right, ← hsym w₀ dw, hw₀_lin, inner_smul_left, conj_trivial,
      inner_smul_right, hinner0, inner_smul_right, hnorm1] at hcalc
    linarith
  have hdw_eig : M₀ *ᵥ dw.ofLp = μ₀ • dw.ofLp := by
    apply (toEuclideanLin_eq_smul_iff M₀ dw μ₀).mp
    rw [hdlam0, zero_smul, sub_zero] at h1'
    exact sub_eq_zero.mp h1'
  have hdw0 : dw = 0 := by
    rw [eq_smul_of_simple_eigenvalue hM₀ hsimple i hw₀_norm hw₀_eig hdw_eig, hinner0, zero_smul]
  exact Prod.ext hdw0 hdlam0

private def eigPairDerivEquiv {m : ℕ}
    {M₀ : MatSpace m} (hM₀ : M₀.IsHermitian)
    (hsimple : StrictMono hM₀.eigenvaluesInc) (i : Fin m)
    {w₀ : EuclideanSpace ℝ (Fin m)} (hw₀_norm : ‖w₀‖ = 1)
    (hw₀_eig : M₀ *ᵥ w₀.ofLp =
      (hM₀.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) • w₀.ofLp) :
    EigPair m ≃L[ℝ] EigPair m :=
  (LinearEquiv.ofInjectiveEndo
    (eigPairDerivLin M₀ w₀ (hM₀.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)))
    (eigPairDerivLin_injective hM₀ hsimple i hw₀_norm hw₀_eig)).toContinuousLinearEquiv

private def eigAugDerivEquiv {m : ℕ}
    {M₀ : MatSpace m} (hM₀ : M₀.IsHermitian)
    (hsimple : StrictMono hM₀.eigenvaluesInc) (i : Fin m)
    {w₀ : EuclideanSpace ℝ (Fin m)} (hw₀_norm : ‖w₀‖ = 1)
    (hw₀_eig : M₀ *ᵥ w₀.ofLp =
      (hM₀.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) • w₀.ofLp) :
    (MatSpace m × EigPair m) ≃L[ℝ] (MatSpace m × EigPair m) :=
  let L := eigPairDerivEquiv hM₀ hsimple i hw₀_norm hw₀_eig
  let B := eigMatDerivCLM w₀
  { toFun p := (p.1, B p.1 + L p.2)
    map_add' p q := by ext <;> simp [map_add] <;> abel
    map_smul' c p := by ext <;> simp [map_smul]
    invFun q := (q.1, L.symm (q.2 - B q.1))
    left_inv p := by ext <;> simp
    right_inv q := by ext <;> simp
    continuous_toFun := continuous_fst.prodMk
      ((B.continuous.comp continuous_fst).add (L.continuous.comp continuous_snd))
    continuous_invFun := continuous_fst.prodMk
      (L.symm.continuous.comp (continuous_snd.sub (B.continuous.comp continuous_fst))) }

private lemma hasFDerivAt_eigAugMap {m : ℕ}
    {M₀ : MatSpace m} (hM₀ : M₀.IsHermitian)
    (hsimple : StrictMono hM₀.eigenvaluesInc) (i : Fin m)
    {w₀ : EuclideanSpace ℝ (Fin m)} (hw₀_norm : ‖w₀‖ = 1)
    (hw₀_eig : M₀ *ᵥ w₀.ofLp =
      (hM₀.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) • w₀.ofLp) :
    HasFDerivAt (eigAugMap m)
      (eigAugDerivEquiv hM₀ hsimple i hw₀_norm hw₀_eig :
        (MatSpace m × EigPair m) →L[ℝ] (MatSpace m × EigPair m))
      (M₀, (w₀, hM₀.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i))) := by
  let μ₀ := hM₀.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)
  let p₀ : MatSpace m × EigPair m := (M₀, (w₀, μ₀))
  have hw_fderiv : HasFDerivAt (fun p : MatSpace m × EigPair m ↦ p.2.1)
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
        (ContinuousLinearMap.snd ℝ (MatSpace m) (EigPair m))) p₀ :=
    hasFDerivAt_fst.comp p₀ hasFDerivAt_snd
  have hlam_fderiv : HasFDerivAt (fun p : MatSpace m × EigPair m ↦ p.2.2)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
        (ContinuousLinearMap.snd ℝ (MatSpace m) (EigPair m))) p₀ :=
    hasFDerivAt_snd.comp p₀ hasFDerivAt_snd
  have h1 := ((applyMatCLM m).hasFDerivAt.comp p₀ hasFDerivAt_fst).clm_apply hw_fderiv
  have h2 := hlam_fderiv.smul hw_fderiv
  have h3 := (hw_fderiv.inner ℝ hw_fderiv).sub_const 1
  have hall := hasFDerivAt_fst.prodMk ((h1.sub h2).prodMk h3)
  refine hall.congr_fderiv (ContinuousLinearMap.ext fun ⟨dM, ⟨dw, dlam⟩⟩ ↦ ?_)
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp [eigAugDerivEquiv, eigPairDerivEquiv, eigPairDerivLin, eigMatDerivCLM,
      applyMatCLM_apply]
    abel
  · simp [eigAugDerivEquiv, eigPairDerivEquiv, eigPairDerivLin, eigMatDerivCLM,
      fderivInnerCLM_apply, real_inner_comm, two_mul, p₀]

private lemma exists_eigenvaluesInc_eq_of_eigenvector {m : ℕ}
    {M : MatSpace m} (hM : M.IsHermitian)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ≠ 0) {r : ℝ}
    (heig : M.toEuclideanLin w = r • w) :
    ∃ k : Fin m, hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm k) = r := by
  let b := hM.eigenvectorBasis
  have hex : ∃ a : Fin m, ⟪b a, w⟫_ℝ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hw
    have hrepr := (b.sum_repr w).symm
    simp only [OrthonormalBasis.repr_apply_apply] at hrepr
    rw [hrepr]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [hall a, zero_smul]
  obtain ⟨a, ha⟩ := hex
  have hsym : M.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hM
  have hba : M.toEuclideanLin (b a) = hM.eigenvalues a • b a :=
    (toEuclideanLin_eq_smul_iff M (b a) (hM.eigenvalues a)).mpr (hM.mulVec_eigenvectorBasis a)
  have hrel : hM.eigenvalues a * ⟪b a, w⟫_ℝ = r * ⟪b a, w⟫_ℝ := by
    calc hM.eigenvalues a * ⟪b a, w⟫_ℝ
        = ⟪hM.eigenvalues a • b a, w⟫_ℝ := by rw [inner_smul_left, conj_trivial]
      _ = ⟪M.toEuclideanLin (b a), w⟫_ℝ := by rw [hba]
      _ = ⟪b a, M.toEuclideanLin w⟫_ℝ := hsym (b a) w
      _ = ⟪b a, r • w⟫_ℝ := by rw [heig]
      _ = r * ⟪b a, w⟫_ℝ := by rw [inner_smul_right]
  have hev : hM.eigenvalues a = r := mul_right_cancel₀ ha hrel
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let k : Fin m := Fin.cast (Fintype.card_fin m) (e.symm a).rev
  refine ⟨k, ?_⟩
  have hcast : Fin.cast (Fintype.card_fin m).symm k = (e.symm a).rev := by
    ext; simp [k]
  rw [hcast, hM.eigenvaluesInc_rev_eq_eigenvalues₀, ← hM.eigenvalues_apply_equivOfCardEq,
    e.apply_symm_apply, hev]

private lemma eventually_eigenvaluesInc_near {m : ℕ}
    {M₀ : MatSpace m} (hM₀ : M₀.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in 𝓝 M₀, ∀ (hM : M.IsHermitian) (j : Fin m),
      |hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j) -
        hM₀.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j)| < ε := by
  let f : {A : MatSpace m // A.IsHermitian} → (Fin m → ℝ) :=
    fun A j ↦ A.2.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j)
  have hf_cont : Continuous f := by
    refine continuous_pi fun j ↦ ?_
    simpa only [f, IsHermitian.eigenvaluesInc_def, Function.comp_def] using
      (continuous_apply _).comp (Matrix.continuous_eigenvalues₀ (n := Fin m) (𝕜 := ℝ))
  have hsub_nhds :
      ∀ᶠ B : {A : MatSpace m // A.IsHermitian} in 𝓝 ⟨M₀, hM₀⟩,
        ∀ j : Fin m, |f B j - f ⟨M₀, hM₀⟩ j| < ε := by
    rw [eventually_all]
    intro j
    exact Metric.tendsto_nhds.mp ((continuous_apply j).comp hf_cont).continuousAt ε hε
  rw [Filter.Eventually, nhds_induced] at hsub_nhds
  obtain ⟨U, hU_nhds, hU_sub⟩ := hsub_nhds
  refine Filter.eventually_of_mem hU_nhds fun M hM_mem hM j ↦ ?_
  have hmem : (⟨M, hM⟩ : {A : MatSpace m // A.IsHermitian}) ∈ Subtype.val ⁻¹' U := hM_mem
  exact hU_sub hmem j

private lemma exists_smooth_local_eigenpair {m : ℕ}
    {M₀ : MatSpace m} (hM₀ : M₀.IsHermitian)
    (hsimple : StrictMono hM₀.eigenvaluesInc) (i : Fin m)
    {w₀ : EuclideanSpace ℝ (Fin m)} (hw₀_norm : ‖w₀‖ = 1)
    (hw₀_eig : M₀ *ᵥ w₀.ofLp =
      (hM₀.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) • w₀.ofLp) :
    ∃ (wMap : MatSpace m → EuclideanSpace ℝ (Fin m)) (lamMap : MatSpace m → ℝ),
      ContDiffAt ℝ ⊤ wMap M₀ ∧ ContDiffAt ℝ ⊤ lamMap M₀ ∧
      wMap M₀ = w₀ ∧
      lamMap M₀ = hM₀.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i) ∧
      (∀ᶠ M in 𝓝 M₀,
        M.toEuclideanLin (wMap M) = lamMap M • wMap M ∧ ⟪wMap M, wMap M⟫_ℝ = 1) ∧
      (∀ᶠ M in 𝓝 M₀, ∀ hM : M.IsHermitian,
        hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i) = lamMap M) := by
  let μ : Fin m → ℝ := fun r ↦ hM₀.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm r)
  let μ₀ := μ i
  let p₀ : MatSpace m × EigPair m := (M₀, (w₀, μ₀))
  let eΨ := eigAugDerivEquiv hM₀ hsimple i hw₀_norm hw₀_eig
  have heΨ : (eΨ : (MatSpace m × EigPair m) →L[ℝ] (MatSpace m × EigPair m)) =
      fderiv ℝ (eigAugMap m) p₀ :=
    (hasFDerivAt_eigAugMap hM₀ hsimple i hw₀_norm hw₀_eig).fderiv.symm
  obtain ⟨Θ, hΘ, hp₀Θ, _, hΘ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph
      (contDiff_eigAugMap m).contDiffOn isOpen_univ (Set.mem_univ p₀) le_top heΨ
  let ι : MatSpace m → MatSpace m × EigPair m := fun M ↦ (M, (0, 0))
  have hι_contDiff : ContDiff ℝ ⊤ ι :=
    contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)
  have hΦp₀ : eigAugMap m p₀ = ι M₀ := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext r
      change (M₀ *ᵥ w₀.ofLp) r - μ₀ * w₀.ofLp r = 0
      rw [hw₀_eig]
      exact sub_self _
    · change ⟪w₀, w₀⟫_ℝ - 1 = 0
      rw [real_inner_self_eq_norm_sq, hw₀_norm]
      norm_num
  have hιM₀ : ι M₀ ∈ Θ.target := by
    rw [← hΦp₀, ← hΘ]
    exact Θ.map_source hp₀Θ
  let g : MatSpace m → MatSpace m × EigPair m := fun M ↦ Θ.symm (ι M)
  have hg_contDiff : ContDiffAt ℝ ⊤ g M₀ :=
    (hΘ_symm.contDiffAt (Θ.open_target.mem_nhds hιM₀)).comp M₀ hι_contDiff.contDiffAt
  let wMap : MatSpace m → EuclideanSpace ℝ (Fin m) := fun M ↦ (g M).2.1
  let lamMap : MatSpace m → ℝ := fun M ↦ (g M).2.2
  have hw_contDiff : ContDiffAt ℝ ⊤ wMap M₀ :=
    contDiff_fst.contDiffAt.comp M₀ (contDiff_snd.contDiffAt.comp M₀ hg_contDiff)
  have hlam_contDiff : ContDiffAt ℝ ⊤ lamMap M₀ :=
    contDiff_snd.contDiffAt.comp M₀ (contDiff_snd.contDiffAt.comp M₀ hg_contDiff)
  have hgM₀ : g M₀ = p₀ := by
    have hΘp₀ : Θ p₀ = ι M₀ := by rw [hΘ, hΦp₀]
    simp only [g, ← hΘp₀, Θ.left_inv hp₀Θ]
  have hU₁ : ∀ᶠ M in 𝓝 M₀,
      M.toEuclideanLin (wMap M) = lamMap M • wMap M ∧ ⟪wMap M, wMap M⟫_ℝ = 1 := by
    refine Filter.eventually_of_mem
      (hι_contDiff.continuous.continuousAt.preimage_mem_nhds (Θ.open_target.mem_nhds hιM₀))
      fun M hM_mem ↦ ?_
    have hright : eigAugMap m (g M) = ι M := by
      simpa only [g, hΘ] using Θ.right_inv hM_mem
    have hfst : (g M).1 = M := congrArg Prod.fst hright
    have hsnd : eigMap m (g M) = (0, 0) := congrArg Prod.snd hright
    have heq1 := congrArg Prod.fst hsnd
    have heq2 := congrArg Prod.snd hsnd
    dsimp [eigMap, wMap, lamMap] at heq1 heq2 ⊢
    rw [hfst, applyMatCLM_apply] at heq1
    exact ⟨sub_eq_zero.mp heq1, sub_eq_zero.mp heq2⟩
  let gap : Fin m → ℝ := fun j ↦ if j = i then 1 else |μ j - μ i| / 2
  have hgap_pos : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 < gap j := by
    intro j _
    dsimp [gap]
    split_ifs with hji
    · exact zero_lt_one
    · have hne : μ j ≠ μ i := by
        intro h
        apply hji
        have hcast : Fin.cast (Fintype.card_fin m).symm j = Fin.cast (Fintype.card_fin m).symm i :=
          hsimple.injective h
        exact Fin.ext (by simpa using congrArg Fin.val hcast)
      exact half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  let ε : ℝ := Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ gap
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff _).mpr hgap_pos
  have hU₂ := eventually_eigenvaluesInc_near hM₀ (half_pos hε_pos)
  have hU₃ : ∀ᶠ M in 𝓝 M₀, |lamMap M - μ i| < ε / 2 := by
    have hlamM₀ : lamMap M₀ = μ i := congrArg (fun p : MatSpace m × EigPair m ↦ p.2.2) hgM₀
    have hcont := Metric.tendsto_nhds.mp hlam_contDiff.continuousAt (ε / 2) (half_pos hε_pos)
    filter_upwards [hcont] with M hM
    simpa only [hlamM₀, Real.dist_eq] using hM
  refine ⟨wMap, lamMap, hw_contDiff, hlam_contDiff,
    congrArg (fun p : MatSpace m × EigPair m ↦ p.2.1) hgM₀,
    congrArg (fun p : MatSpace m × EigPair m ↦ p.2.2) hgM₀, hU₁, ?_⟩
  filter_upwards [hU₁, hU₂, hU₃] with M ⟨heigM, hnormM⟩ hnearM hlamM hM
  have hw_ne : wMap M ≠ 0 := by
    intro hw0
    rw [hw0, inner_zero_left] at hnormM
    exact zero_ne_one hnormM
  obtain ⟨k, hk⟩ := exists_eigenvaluesInc_eq_of_eigenvector hM hw_ne heigM
  have hki : k = i := by
    by_contra hne
    have hε_le : ε ≤ |μ k - μ i| / 2 := by
      have hle := Finset.inf'_le gap (Finset.mem_univ k)
      dsimp [ε, gap] at hle
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hle
      exact hle
    have hk_near := hnearM hM k
    dsimp [μ] at hk_near hε_le hlamM
    rw [hk] at hk_near
    have htri : |μ k - μ i| ≤ |lamMap M - μ k| + |lamMap M - μ i| := by
      calc |μ k - μ i| = |(μ k - lamMap M) + (lamMap M - μ i)| := by ring_nf
        _ ≤ |μ k - lamMap M| + |lamMap M - μ i| := abs_add_le _ _
        _ = |lamMap M - μ k| + |lamMap M - μ i| := by rw [abs_sub_comm]
    linarith
  rw [← hki, hk]

end SimpleEigenvalueImplicit

section PublicCalculusAPI

/-- Continuous linear functional `dx ↦ ⟪w, (L dx).toEuclideanLin w⟫_ℝ` appearing in the
Hellmann–Feynman derivative of a simple symmetric matrix eigenvalue. -/
def hellmannFeynmanCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (w : EuclideanSpace ℝ (Fin m)) (L : E →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :
    E →L[ℝ] ℝ :=
  let φ : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ :=
    { toFun B := ⟪w, B.toEuclideanLin w⟫_ℝ
      map_add' B₁ B₂ := by simp [map_add, inner_add_right]
      map_smul' c B := by simp [map_smul, inner_smul_right] }
  φ.toContinuousLinearMap.comp L

@[simp]
theorem hellmannFeynmanCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (w : EuclideanSpace ℝ (Fin m)) (L : E →L[ℝ] Matrix (Fin m) (Fin m) ℝ) (dx : E) :
    hellmannFeynmanCLM w L dx = ⟪w, (L dx).toEuclideanLin w⟫_ℝ := rfl

theorem hellmannFeynmanCLM_apply_eq_dotProduct {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (w : EuclideanSpace ℝ (Fin m)) (L : E →L[ℝ] Matrix (Fin m) (Fin m) ℝ) (dx : E) :
    hellmannFeynmanCLM w L dx = w.ofLp ⬝ᵥ ((L dx) *ᵥ w.ofLp) :=
  inner_toEuclideanLin_eq_dotProduct (L dx) w

/-- **Smoothness of simple symmetric matrix eigenvalues**: if `A : E → Matrix (Fin m) (Fin m) ℝ`
is `C^k` (`1 ≤ k`) near `x₀` with symmetric values and `A x₀` has simple spectrum (`StrictMono`),
then each ascending eigenvalue `x ↦ (hA x).eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)`
is `C^k` at `x₀`. -/
theorem contDiffAt_eigenvaluesInc_of_simple {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℝ} (hA : ∀ x, (A x).IsHermitian)
    {k : WithTop ℕ∞} {x₀ : E} (hA_diff : ContDiffAt ℝ k A x₀) (_hk : 1 ≤ k)
    (hsimple : StrictMono (hA x₀).eigenvaluesInc) (i : Fin m) :
    ContDiffAt ℝ k
      (fun x ↦ (hA x).eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) x₀ := by
  obtain ⟨w₀, hw₀_norm, hw₀_eig⟩ := exists_unit_eigenvector_eigenvaluesInc (hA x₀) i
  obtain ⟨_, lamMap, _, hlam_diff, _, _, _, hev_eq⟩ :=
    exists_smooth_local_eigenpair (hA x₀) hsimple i hw₀_norm hw₀_eig
  have hcomp : ContDiffAt ℝ k (lamMap ∘ A) x₀ :=
    (hlam_diff.of_le le_top).comp x₀ hA_diff
  have hev_x : (fun x ↦ (hA x).eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) =ᶠ[𝓝 x₀]
      lamMap ∘ A := by
    have hpre : ∀ᶠ x in 𝓝 x₀, ∀ hM : (A x).IsHermitian,
        hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i) = lamMap (A x) :=
      hA_diff.continuousAt.eventually
        (p := fun M : MatSpace m ↦ ∀ hM : M.IsHermitian,
          hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i) = lamMap M) hev_eq
    filter_upwards [hpre] with x hx
    exact hx (hA x)
  exact hcomp.congr_of_eventuallyEq hev_x

/-- **Hellmann–Feynman derivative formula (given `HasFDerivAt A A' x₀`)**: at a point `x₀` where
`A x₀` has simple spectrum, the `i`-th ascending eigenvalue has Fréchet derivative
`dx ↦ ⟪w, (A' dx).toEuclideanLin w⟫_ℝ` for any unit eigenvector `w` of `A x₀` with eigenvalue
`(hA x₀).eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)`. -/
theorem hasFDerivAt_eigenvaluesInc_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℝ} (hA : ∀ x, (A x).IsHermitian)
    {k : WithTop ℕ∞} {x₀ : E} (hA_diff : ContDiffAt ℝ k A x₀) (_hk : 1 ≤ k)
    {A' : E →L[ℝ] Matrix (Fin m) (Fin m) ℝ} (hA_fderiv : HasFDerivAt A A' x₀)
    (hsimple : StrictMono (hA x₀).eigenvaluesInc) (i : Fin m)
    {w : EuclideanSpace ℝ (Fin m)} (hw_norm : ‖w‖ = 1)
    (hw_eig : (A x₀) *ᵥ w.ofLp =
      ((hA x₀).eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) • w.ofLp) :
    HasFDerivAt
      (fun x ↦ (hA x).eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i))
      (hellmannFeynmanCLM w A') x₀ := by
  let M₀ := A x₀
  let hM₀ := hA x₀
  let μ₀ := hM₀.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)
  obtain ⟨wMap, lamMap, hw_diff, hlam_diff, hwM₀, hlamM₀, heig_rel, hev_eq⟩ :=
    exists_smooth_local_eigenpair hM₀ hsimple i hw_norm hw_eig
  have hw_fderiv : HasFDerivAt wMap (fderiv ℝ wMap M₀) M₀ :=
    (hw_diff.differentiableAt (by simp)).hasFDerivAt
  have hlam_fderiv : HasFDerivAt lamMap (fderiv ℝ lamMap M₀) M₀ :=
    (hlam_diff.differentiableAt (by simp)).hasFDerivAt
  have hLHS := ((applyMatCLM m).hasFDerivAt.comp M₀ (hasFDerivAt_id M₀)).clm_apply hw_fderiv
  have hRHS := hlam_fderiv.smul hw_fderiv
  have hev_prod : (fun M : MatSpace m ↦ applyMatCLM m M (wMap M)) =ᶠ[𝓝 M₀]
      (fun M : MatSpace m ↦ lamMap M • wMap M) := by
    filter_upwards [heig_rel] with M hM
    exact hM.1
  have hderiv_eq := (hLHS.congr_of_eventuallyEq hev_prod.symm).unique hRHS
  have hsym : M₀.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hM₀
  have hw_lin : M₀.toEuclideanLin w = μ₀ • w :=
    (toEuclideanLin_eq_smul_iff M₀ w μ₀).mpr hw_eig
  have hnorm1 : ⟪w, w⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
  have hlam_M₀ :
      HasFDerivAt lamMap (hellmannFeynmanCLM w (ContinuousLinearMap.id ℝ (MatSpace m))) M₀ := by
    convert hlam_fderiv using 1
    ext dM
    have hpt := congrArg (fun L : MatSpace m →L[ℝ] EuclideanSpace ℝ (Fin m) ↦ ⟪w, L dM⟫_ℝ) hderiv_eq
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply,
      Function.comp_apply, id_eq, applyMatCLM_apply] at hpt
    rw [hwM₀, hlamM₀] at hpt
    rw [inner_add_right, inner_add_right, ← hsym w (fderiv ℝ wMap M₀ dM), hw_lin,
      inner_smul_left, conj_trivial, inner_smul_right, inner_smul_right, hnorm1] at hpt
    change μ₀ * ⟪w, fderiv ℝ wMap M₀ dM⟫_ℝ + ⟪w, dM.toEuclideanLin w⟫_ℝ =
      μ₀ * ⟪w, fderiv ℝ wMap M₀ dM⟫_ℝ + fderiv ℝ lamMap M₀ dM * 1 at hpt
    simp only [hellmannFeynmanCLM_apply, ContinuousLinearMap.id_apply]
    linarith
  have hcomp : HasFDerivAt (lamMap ∘ A)
      ((hellmannFeynmanCLM w (ContinuousLinearMap.id ℝ (MatSpace m))).comp A') x₀ :=
    hlam_M₀.comp x₀ hA_fderiv
  have hev_x : (fun x ↦ (hA x).eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) =ᶠ[𝓝 x₀]
      lamMap ∘ A := by
    have hpre : ∀ᶠ x in 𝓝 x₀, ∀ hM : (A x).IsHermitian,
        hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i) = lamMap (A x) :=
      hA_diff.continuousAt.eventually
        (p := fun M : MatSpace m ↦ ∀ hM : M.IsHermitian,
          hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i) = lamMap M) hev_eq
    filter_upwards [hpre] with x hx
    exact hx (hA x)
  have hclm_eq : (hellmannFeynmanCLM w (ContinuousLinearMap.id ℝ (MatSpace m))).comp A' =
      hellmannFeynmanCLM w A' := by
    ext dx
    rfl
  rw [← hclm_eq]
  exact hcomp.congr_of_eventuallyEq hev_x

/-- **Hellmann–Feynman derivative formula**: at a point `x₀` where `A x₀` has simple spectrum,
the `i`-th ascending eigenvalue has Fréchet derivative
`dx ↦ ⟪w, ((fderiv ℝ A x₀) dx).toEuclideanLin w⟫_ℝ` for any unit eigenvector `w` of `A x₀`. -/
theorem hasFDerivAt_eigenvaluesInc_of_simple {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℝ} (hA : ∀ x, (A x).IsHermitian)
    {k : WithTop ℕ∞} {x₀ : E} (hA_diff : ContDiffAt ℝ k A x₀) (hk : 1 ≤ k)
    (hsimple : StrictMono (hA x₀).eigenvaluesInc) (i : Fin m)
    {w : EuclideanSpace ℝ (Fin m)} (hw_norm : ‖w‖ = 1)
    (hw_eig : (A x₀) *ᵥ w.ofLp =
      ((hA x₀).eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) • w.ofLp) :
    HasFDerivAt
      (fun x ↦ (hA x).eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i))
      (hellmannFeynmanCLM w (fderiv ℝ A x₀)) x₀ := by
  have hn0 : k ≠ 0 := by
    rintro rfl
    exact absurd hk (by simp)
  exact hasFDerivAt_eigenvaluesInc_of_hasFDerivAt hA hA_diff hk
    ((hA_diff.differentiableAt hn0).hasFDerivAt) hsimple i hw_norm hw_eig

/-- Pointwise evaluation of `fderiv ℝ (fun x ↦ (hA x).eigenvaluesInc ...) x₀ dx` via the inner
product `⟪w, ((fderiv ℝ A x₀) dx).toEuclideanLin w⟫_ℝ`. -/
theorem fderiv_eigenvaluesInc_of_simple_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℝ} (hA : ∀ x, (A x).IsHermitian)
    {k : WithTop ℕ∞} {x₀ : E} (hA_diff : ContDiffAt ℝ k A x₀) (hk : 1 ≤ k)
    (hsimple : StrictMono (hA x₀).eigenvaluesInc) (i : Fin m)
    {w : EuclideanSpace ℝ (Fin m)} (hw_norm : ‖w‖ = 1)
    (hw_eig : (A x₀) *ᵥ w.ofLp =
      ((hA x₀).eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) • w.ofLp)
    (dx : E) :
    fderiv ℝ (fun x ↦ (hA x).eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) x₀ dx =
      ⟪w, ((fderiv ℝ A x₀) dx).toEuclideanLin w⟫_ℝ := by
  rw [(hasFDerivAt_eigenvaluesInc_of_simple hA hA_diff hk hsimple i hw_norm hw_eig).fderiv]
  rfl

/-- Pointwise evaluation of `fderiv ℝ (fun x ↦ (hA x).eigenvaluesInc ...) x₀ dx` via dot product
`w.ofLp ⬝ᵥ (((fderiv ℝ A x₀) dx) *ᵥ w.ofLp)`. -/
theorem fderiv_eigenvaluesInc_of_simple_apply_dotProduct {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℝ} (hA : ∀ x, (A x).IsHermitian)
    {k : WithTop ℕ∞} {x₀ : E} (hA_diff : ContDiffAt ℝ k A x₀) (hk : 1 ≤ k)
    (hsimple : StrictMono (hA x₀).eigenvaluesInc) (i : Fin m)
    {w : EuclideanSpace ℝ (Fin m)} (hw_norm : ‖w‖ = 1)
    (hw_eig : (A x₀) *ᵥ w.ofLp =
      ((hA x₀).eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) • w.ofLp)
    (dx : E) :
    fderiv ℝ (fun x ↦ (hA x).eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) x₀ dx =
      w.ofLp ⬝ᵥ (((fderiv ℝ A x₀) dx) *ᵥ w.ofLp) := by
  rw [fderiv_eigenvaluesInc_of_simple_apply hA hA_diff hk hsimple i hw_norm hw_eig]
  exact inner_toEuclideanLin_eq_dotProduct ((fderiv ℝ A x₀) dx) w

end PublicCalculusAPI

end Papers.arxiv_2108_06285

end
