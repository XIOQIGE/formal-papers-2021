module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Neri, Paolo Santonastaso,
   Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric",
   arXiv:2112.04989, https://arxiv.org/abs/2112.04989, DOI:
   https://doi.org/10.1016/j.jcta.2022.105703. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SingerCycle.Conjugacy
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Papers.arxiv_2112_04989.SystemSections

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Orbital Construction of Constant Rank-Profile Codes

Formalization of Section 6.1 (`sec:orbital`, Lemma `lem:phi_transitive`, and
Theorem `thm:orbit_construction`) of Alessandro Neri, Paolo Santonastaso, and Ferdinando Zullo,
"The geometry of one-weight codes in the sum-rank metric" (`arXiv:2112.04989`, JCTA 2023),
under standard Lean axioms.

## Main declarations

* `phiVec`, `phiVecLinearEquiv`, `phiSubspace`, `transposeSubgroup`, `glTranspose`, `phiProj`,
  `phiHyperplane`, `dotProduct_phiVec_glTranspose`, `orthHyperplane_phiVec_glTranspose`,
  `orthHyperplane_phiVec`, `finrank_orthHyperplane_glTranspose_inf_eq`
* `IsProjectivelyTransitive`, `isProjectivelyTransitive_transposeSubgroup`,
  `phiHyperplane_transitive_of_isProjectivelyTransitive` (`lem:phi_transitive`),
  `isProjectivelyTransitive_of_isSingerSubgroup`, `iSup_span_phiSubspace_eq_top`
* `scaledSubspaceSetoid`, `ScaledSubspace`, `scaledSubspaceAct`, `IsOrbitalFamily`,
  `IsOrbitalFamily.exists_perm_phiSubspace`
* `isConstantRankProfile_of_equivariant_subspaces`, `isConstantRankProfile_of_isOrbitalFamily`
  (`thm:orbit_construction`)

## Source correspondence

* `main.tex` (Section 6.1, Lemma `lem:phi_transitive` and
  Theorem `thm:orbit_construction`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_04989

open Matrix
open scoped LinearAlgebra.Projectivization

/-! ### 1. Row-vector action, transpose subgroup, and projective transitivity (Lemma 6.1) -/

section OrbitalActions

/-- Right row-vector action $\phi_{\mathcal{G}}(A, v) = v A$ of $A \in \mathrm{GL}_k(E)$ on
$v \in E^k$. -/
def phiVec {k : ℕ} {E : Type*} [CommRing E] (A : GL (Fin k) E) (v : Fin k → E) : Fin k → E :=
  v ᵥ* (A : Matrix (Fin k) (Fin k) E)

theorem phiVec_def {k : ℕ} {E : Type*} [CommRing E] (A : GL (Fin k) E) (v : Fin k → E) :
    phiVec A v = v ᵥ* (A : Matrix (Fin k) (Fin k) E) := rfl

@[simp, grind =] theorem phiVec_apply {k : ℕ} {E : Type*} [CommRing E] (A : GL (Fin k) E)
    (v : Fin k → E) : phiVec A v = v ᵥ* (A : Matrix (Fin k) (Fin k) E) := rfl

theorem phiVec_one {k : ℕ} {E : Type*} [CommRing E] (v : Fin k → E) :
    phiVec (1 : GL (Fin k) E) v = v := by simp [phiVec]

theorem phiVec_mul {k : ℕ} {E : Type*} [CommRing E] (A B : GL (Fin k) E) (v : Fin k → E) :
    phiVec (A * B) v = phiVec B (phiVec A v) := by simp [phiVec, Matrix.vecMul_vecMul]

theorem phiVec_ne_zero {k : ℕ} {E : Type*} [CommRing E] (A : GL (Fin k) E) {v : Fin k → E}
    (hv : v ≠ 0) : phiVec A v ≠ 0 := fun h0 ↦ hv <| by
  have hmul := congrArg (phiVec A⁻¹) h0
  simpa [← phiVec_mul, phiVec_def] using hmul

/-- $R$-linear equivalence $v \mapsto v A$ on $E^k$ induced by $A \in \mathrm{GL}_k(E)$ for any
scalar ring $R$ with an algebra map to $E$. -/
def phiVecLinearEquiv (R : Type*) {k : ℕ} {E : Type*} [CommSemiring R] [CommRing E] [Algebra R E]
    (A : GL (Fin k) E) : (Fin k → E) ≃ₗ[R] (Fin k → E) where
  toFun := phiVec A
  invFun := phiVec A⁻¹
  left_inv v := by
    change (v ᵥ* (A : Matrix (Fin k) (Fin k) E)) ᵥ* (A⁻¹ : GL (Fin k) E).1 = v
    rw [Matrix.vecMul_vecMul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one]
  right_inv v := by
    change (v ᵥ* (A⁻¹ : GL (Fin k) E).1) ᵥ* (A : Matrix (Fin k) (Fin k) E) = v
    rw [Matrix.vecMul_vecMul, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one]
  map_add' u v := Matrix.add_vecMul _ u v
  map_smul' r v := by
    ext j; simp [phiVec, vecMul, dotProduct, Algebra.smul_def, Finset.mul_sum, mul_assoc]

@[simp] theorem phiVecLinearEquiv_apply (R : Type*) {k : ℕ} {E : Type*} [CommSemiring R]
    [CommRing E] [Algebra R E] (A : GL (Fin k) E) (v : Fin k → E) :
    phiVecLinearEquiv R A v = phiVec A v := by rfl

theorem phiVecLinearEquiv_symm (R : Type*) {k : ℕ} {E : Type*} [CommSemiring R]
    [CommRing E] [Algebra R E] (A : GL (Fin k) E) :
    (phiVecLinearEquiv R A).symm = phiVecLinearEquiv R A⁻¹ := by ext v j; rfl

/-- Induced action $\phi_{\mathcal{G}}(A, \mathcal{U}) = \mathcal{U} A$ of $A \in \mathrm{GL}_k(E)$
on $R$-subspaces $\mathcal{U} \le E^k$. -/
def phiSubspace {R : Type*} {k : ℕ} {E : Type*} [CommSemiring R] [CommRing E] [Algebra R E]
    (A : GL (Fin k) E) (U : Submodule R (Fin k → E)) : Submodule R (Fin k → E) :=
  U.map (phiVecLinearEquiv R A).toLinearMap

theorem phiSubspace_def {R : Type*} {k : ℕ} {E : Type*} [CommSemiring R] [CommRing E] [Algebra R E]
    (A : GL (Fin k) E) (U : Submodule R (Fin k → E)) :
    phiSubspace A U = U.map (phiVecLinearEquiv R A).toLinearMap := rfl

@[simp, grind =] theorem mem_phiSubspace_iff {R : Type*} {k : ℕ} {E : Type*} [CommSemiring R]
    [CommRing E] [Algebra R E] {A : GL (Fin k) E} {U : Submodule R (Fin k → E)} {w : Fin k → E} :
    w ∈ phiSubspace A U ↔ phiVec A⁻¹ w ∈ U := by
  rw [phiSubspace_def, Submodule.mem_map_equiv]; rfl

@[simp] theorem phiSubspace_one {R : Type*} {k : ℕ} {E : Type*} [CommSemiring R] [CommRing E]
    [Algebra R E] (U : Submodule R (Fin k → E)) :
    phiSubspace (1 : GL (Fin k) E) U = U := by ext w; simp

theorem phiSubspace_mul {R : Type*} {k : ℕ} {E : Type*} [CommSemiring R] [CommRing E] [Algebra R E]
    (A B : GL (Fin k) E) (U : Submodule R (Fin k → E)) :
    phiSubspace (A * B) U = phiSubspace B (phiSubspace A U) := by
  ext w; simp only [mem_phiSubspace_iff, _root_.mul_inv_rev, phiVec_mul]

@[simp] theorem finrank_phiSubspace {F E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}
    (A : GL (Fin k) E) (U : Submodule F (Fin k → E)) :
    Module.finrank F (phiSubspace A U) = Module.finrank F U :=
  (phiVecLinearEquiv F A).finrank_map_eq U

theorem span_phiSubspace {F E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}
    (A : GL (Fin k) E) (U : Submodule F (Fin k → E)) :
    Submodule.span E (phiSubspace A U : Set (Fin k → E)) =
      phiSubspace A (Submodule.span E (U : Set (Fin k → E))) := by
  have himg : (phiSubspace A U : Set (Fin k → E)) =
      (phiVecLinearEquiv E A).toLinearMap '' (U : Set (Fin k → E)) := by
    ext x; simp only [SetLike.mem_coe, mem_phiSubspace_iff, Set.mem_image]
    refine ⟨fun hx ↦ ⟨phiVec A⁻¹ x, hx, ?_⟩, ?_⟩
    · change phiVec A (phiVec A⁻¹ x) = x; rw [← phiVec_mul, inv_mul_cancel, phiVec_one]
    · rintro ⟨u, hu, rfl⟩
      change phiVec A⁻¹ (phiVec A u) ∈ U; rwa [← phiVec_mul, mul_inv_cancel, phiVec_one]
  rw [himg, ← Submodule.map_span, phiSubspace_def]

/-- The transpose subgroup $\mathcal{G}^\top = \{A^\top \mid A \in \mathcal{G}\} \le
\mathrm{GL}_k(E)$, defined via the contragredient automorphism $g \mapsto (g^{-1})^\top$. -/
def transposeSubgroup {k : ℕ} {E : Type*} [CommRing E] (G : Subgroup (GL (Fin k) E)) :
    Subgroup (GL (Fin k) E) :=
  G.map (SingerCycle.transposeInvAut (Fin k) E).toMonoidHom

theorem transposeSubgroup_def {k : ℕ} {E : Type*} [CommRing E] (G : Subgroup (GL (Fin k) E)) :
    transposeSubgroup G = G.map (SingerCycle.transposeInvAut (Fin k) E).toMonoidHom := rfl

/-- Explicit transpose unit $A^\top \in \mathrm{GL}_k(E)$ of $A \in \mathrm{GL}_k(E)$. -/
def glTranspose {k : ℕ} {E : Type*} [CommRing E] (A : GL (Fin k) E) : GL (Fin k) E :=
  SingerCycle.transposeInvAut (Fin k) E A⁻¹

@[simp, grind =] theorem coe_glTranspose {k : ℕ} {E : Type*} [CommRing E] (A : GL (Fin k) E) :
    (glTranspose A : Matrix (Fin k) (Fin k) E) = (A : Matrix (Fin k) (Fin k) E)ᵀ :=
  SingerCycle.coe_transposeInvAut_inv A

@[simp] theorem glTranspose_glTranspose {k : ℕ} {E : Type*} [CommRing E] (A : GL (Fin k) E) :
    glTranspose (glTranspose A) = A := by ext i j; simp

theorem glTranspose_inv {k : ℕ} {E : Type*} [CommRing E] (A : GL (Fin k) E) :
    (glTranspose A)⁻¹ = glTranspose A⁻¹ := by
  change (SingerCycle.transposeInvAut (Fin k) E A⁻¹)⁻¹ =
    SingerCycle.transposeInvAut (Fin k) E A⁻¹⁻¹
  rw [← map_inv]

@[simp, grind =] theorem mem_transposeSubgroup_iff {k : ℕ} {E : Type*} [CommRing E]
    {G : Subgroup (GL (Fin k) E)} {B : GL (Fin k) E} :
    B ∈ transposeSubgroup G ↔ ∃ A ∈ G, glTranspose A = B := by
  rw [transposeSubgroup_def, Subgroup.mem_map]
  refine ⟨fun ⟨g, hg, hgB⟩ ↦ ⟨g⁻¹, G.inv_mem hg, by simpa [glTranspose] using hgB⟩,
    fun ⟨A, hA, hAB⟩ ↦ ⟨A⁻¹, G.inv_mem hA, hAB⟩⟩

@[simp] theorem transposeSubgroup_transposeSubgroup {k : ℕ} {E : Type*} [CommRing E]
    (G : Subgroup (GL (Fin k) E)) :
    transposeSubgroup (transposeSubgroup G) = G := by
  ext B; simp only [mem_transposeSubgroup_iff]
  refine ⟨?_, fun hB ↦ ⟨glTranspose B, ⟨B, hB, rfl⟩, glTranspose_glTranspose B⟩⟩
  rintro ⟨C, ⟨A, hA, hCA⟩, hCB⟩
  rw [← hCB, ← hCA, glTranspose_glTranspose]; exact hA

/-- Projective action $\phi_{\mathcal{G}}^{m,1}(A, [v]) = [v A]$ on $\mathbb{P}(E^k)$. -/
def phiProj {k : ℕ} {E : Type*} [Field E] (A : GL (Fin k) E) :
    ℙ E (Fin k → E) → ℙ E (Fin k → E) :=
  Projectivization.map (phiVecLinearEquiv E A).toLinearMap (phiVecLinearEquiv E A).injective

@[simp] theorem phiProj_mk {k : ℕ} {E : Type*} [Field E] (A : GL (Fin k) E) {v : Fin k → E}
    (hv : v ≠ 0) :
    phiProj A (Projectivization.mk E v hv) =
      Projectivization.mk E (phiVec A v) (phiVec_ne_zero A hv) := by
  change Projectivization.mk E ((phiVecLinearEquiv E A).toLinearMap v) _ = _
  congr 1

@[simp] theorem phiProj_one {k : ℕ} {E : Type*} [Field E] (P : ℙ E (Fin k → E)) :
    phiProj (1 : GL (Fin k) E) P = P := by
  induction P using Projectivization.ind with | h v hv =>
  rw [phiProj_mk]; congr 1; exact phiVec_one v

theorem phiProj_mul {k : ℕ} {E : Type*} [Field E] (A B : GL (Fin k) E) (P : ℙ E (Fin k → E)) :
    phiProj (A * B) P = phiProj B (phiProj A P) := by
  induction P using Projectivization.ind with | h v hv =>
  rw [phiProj_mk, phiProj_mk, phiProj_mk]; congr 1; exact phiVec_mul A B v

@[instance_reducible]
private def glLeftProjAction (k : ℕ) (E : Type*) [Field E] :
    MulAction (GL (Fin k) E) (ℙ E (Fin k → E)) where
  smul A P := phiProj A⁻¹ P
  one_smul P := by change phiProj (1 : GL (Fin k) E)⁻¹ P = P; rw [inv_one, phiProj_one]
  mul_smul A B P := by
    change phiProj (A * B)⁻¹ P = phiProj A⁻¹ (phiProj B⁻¹ P)
    rw [_root_.mul_inv_rev, phiProj_mul]

/-- The induced action $\hat{\phi}_{\mathcal{G}}(A, H) = H A^\top$ of $A \in \mathrm{GL}_k(E)$ on
$E$-subspaces (in particular $E$-hyperplanes) of $E^k$. -/
def phiHyperplane {k : ℕ} {E : Type*} [Field E] (A : GL (Fin k) E)
    (H : Submodule E (Fin k → E)) : Submodule E (Fin k → E) :=
  phiSubspace (glTranspose A) H

theorem phiHyperplane_def {k : ℕ} {E : Type*} [Field E] (A : GL (Fin k) E)
    (H : Submodule E (Fin k → E)) :
    phiHyperplane A H = phiSubspace (glTranspose A) H := rfl

/-- Key duality identity `(v A^\top) \cdot u = v \cdot (u A)` used in Theorem 6.2. -/
theorem dotProduct_phiVec_glTranspose {k : ℕ} {E : Type*} [CommRing E]
    (A : GL (Fin k) E) (v u : Fin k → E) :
    phiVec (glTranspose A) v ⬝ᵥ u = v ⬝ᵥ phiVec A u := by
  simp only [phiVec_apply, coe_glTranspose, vecMul, dotProduct, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Orthogonal-hyperplane equivariance $(v A^\top)^\perp = \phi(A^{-1}, v^\perp)$. -/
theorem orthHyperplane_phiVec_glTranspose {k : ℕ} {E : Type*} [Field E]
    (A : GL (Fin k) E) (v : Fin k → E) :
    TauCeti.orthHyperplane (phiVec (glTranspose A) v) =
      phiSubspace A⁻¹ (TauCeti.orthHyperplane v) := by
  ext u
  rw [TauCeti.mem_orthHyperplane, mem_phiSubspace_iff, inv_inv, TauCeti.mem_orthHyperplane,
    dotProduct_phiVec_glTranspose]

/-- Orthogonal-hyperplane equivariance $(v A)^\perp = \hat{\phi}_{\mathcal{G}}(A^{-1}, v^\perp)$. -/
theorem orthHyperplane_phiVec {k : ℕ} {E : Type*} [Field E]
    (A : GL (Fin k) E) (v : Fin k → E) :
    TauCeti.orthHyperplane (phiVec A v) =
      phiHyperplane A⁻¹ (TauCeti.orthHyperplane v) := by
  simpa [phiHyperplane_def, glTranspose_inv] using
    orthHyperplane_phiVec_glTranspose (glTranspose A) v

/-- Section-dimension equivariance
$\dim_F((v A^\top)^\perp \cap \mathcal{U}) = \dim_F(v^\perp \cap \phi(A, \mathcal{U}))$
from the proof of Theorem 6.2 (`thm:orbit_construction`). -/
theorem finrank_orthHyperplane_glTranspose_inf_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k : ℕ} (A : GL (Fin k) E) (v : Fin k → E) (U : Submodule F (Fin k → E)) :
    Module.finrank F ↥((TauCeti.orthHyperplane (phiVec (glTranspose A) v)).restrictScalars F ⊓ U) =
      Module.finrank F ↥((TauCeti.orthHyperplane v).restrictScalars F ⊓ phiSubspace A U) := by
  let ψ : (Fin k → E) ≃ₗ[F] (Fin k → E) := phiVecLinearEquiv F A
  have hmap : (((TauCeti.orthHyperplane (phiVec (glTranspose A) v)).restrictScalars F ⊓ U).map
      ψ.toLinearMap) =
      (TauCeti.orthHyperplane v).restrictScalars F ⊓ phiSubspace A U := by
    ext w
    simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.restrictScalars_mem,
      TauCeti.mem_orthHyperplane, LinearEquiv.coe_coe, ψ, phiVecLinearEquiv_apply,
      mem_phiSubspace_iff]
    constructor
    · rintro ⟨u, ⟨hu_orth, huU⟩, rfl⟩
      rw [dotProduct_phiVec_glTranspose] at hu_orth
      refine ⟨hu_orth, ?_⟩
      rwa [← phiVec_mul, mul_inv_cancel, phiVec_one]
    · rintro ⟨hw_orth, hwU⟩
      refine ⟨phiVec A⁻¹ w, ⟨?_, hwU⟩, ?_⟩
      · rw [dotProduct_phiVec_glTranspose, ← phiVec_mul, inv_mul_cancel, phiVec_one]
        exact hw_orth
      · rw [← phiVec_mul, inv_mul_cancel, phiVec_one]
  rw [← hmap, ψ.finrank_map_eq]

/-- A subgroup $\mathcal{G} \le \mathrm{GL}_k(E)$ is *projectively transitive* ("transitive" in
Section 6.1 of the paper) if $\phi_{\mathcal{G}}^{m,1}$ acts transitively on $\mathbb{P}(E^k)$. -/
def IsProjectivelyTransitive {k : ℕ} {E : Type*} [Field E] (G : Subgroup (GL (Fin k) E)) : Prop :=
  ∀ P Q : ℙ E (Fin k → E), ∃ A ∈ G, phiProj A P = Q

theorem isProjectivelyTransitive_def {k : ℕ} {E : Type*} [Field E] (G : Subgroup (GL (Fin k) E)) :
    IsProjectivelyTransitive G ↔ ∀ P Q : ℙ E (Fin k → E), ∃ A ∈ G, phiProj A P = Q := Iff.rfl

@[simp, grind =] theorem isProjectivelyTransitive_iff {k : ℕ} {E : Type*} [Field E]
    {G : Subgroup (GL (Fin k) E)} :
    IsProjectivelyTransitive G ↔ ∀ P Q : ℙ E (Fin k → E), ∃ A ∈ G, phiProj A P = Q := Iff.rfl

private lemma fixedBy_phiProj_iff_eigenspace {k : ℕ} {E : Type*} [Field E]
    (A : GL (Fin k) E) {v : Fin k → E} (hv : v ≠ 0) :
    phiProj A (Projectivization.mk E v hv) = Projectivization.mk E v hv ↔
      ∃ c : E, v ∈ LinearMap.ker (Matrix.vecMulLinear
        ((A : Matrix (Fin k) (Fin k) E) - c • (1 : Matrix (Fin k) (Fin k) E))) := by
  rw [phiProj_mk, Projectivization.mk_eq_mk_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨(u : E), ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.vecMul_sub, Matrix.vecMul_smul,
      Matrix.vecMul_one, sub_eq_zero, ← phiVec_def, ← hu, Units.smul_def]
  · rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.vecMul_sub, Matrix.vecMul_smul,
      Matrix.vecMul_one, sub_eq_zero, ← phiVec_def] at hc
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact phiVec_ne_zero A hv hc
    exact ⟨Units.mk0 c hc0, by rw [Units.smul_def, Units.val_mk0, hc]⟩

private lemma finrank_ker_vecMulLinear_sub_scalar_transpose {k : ℕ} {E : Type*} [Field E]
    (M : Matrix (Fin k) (Fin k) E) (c : E) :
    Module.finrank E (LinearMap.ker (Matrix.vecMulLinear (Mᵀ - c • 1))) =
      Module.finrank E (LinearMap.ker (Matrix.vecMulLinear (M - c • 1))) := by
  let N := M - c • (1 : Matrix (Fin k) (Fin k) E)
  rw [show Mᵀ - c • (1 : Matrix (Fin k) (Fin k) E) = Nᵀ by
    dsimp [N]; rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]]
  have hr1 := (Matrix.vecMulLinear Nᵀ).finrank_range_add_finrank_ker
  have hr2 := (Matrix.vecMulLinear N).finrank_range_add_finrank_ker
  have hrg1 : Module.finrank E (LinearMap.range (Matrix.vecMulLinear Nᵀ)) = N.rank := by
    rw [← Matrix.mulVecLin_transpose, Matrix.transpose_transpose, ← Matrix.rank]
  have hrg2 : Module.finrank E (LinearMap.range (Matrix.vecMulLinear N)) = N.rank := by
    rw [← Matrix.mulVecLin_transpose, ← Matrix.rank, Matrix.rank_transpose]
  rw [hrg1] at hr1; rw [hrg2] at hr2
  exact Nat.add_left_cancel (hr1.trans hr2.symm)

private lemma card_fixedProj_eq_sum_eigenspaces {k : ℕ} {E : Type*} [Field E] [Fintype E]
    [Fintype (ℙ E (Fin k → E))] (A : GL (Fin k) E)
    [DecidablePred fun P : ℙ E (Fin k → E) ↦ phiProj A P = P] :
    (Finset.univ.filter fun P : ℙ E (Fin k → E) ↦ phiProj A P = P).card =
      ∑ c : E, Projectivization.qSum (Nat.card E)
        (Module.finrank E (LinearMap.ker (Matrix.vecMulLinear
          ((A : Matrix (Fin k) (Fin k) E) - c • (1 : Matrix (Fin k) (Fin k) E))))) := by
  classical
  let eigSub (c : E) : Submodule E (Fin k → E) :=
    LinearMap.ker (Matrix.vecMulLinear
      ((A : Matrix (Fin k) (Fin k) E) - c • (1 : Matrix (Fin k) (Fin k) E)))
  let fib (c : E) : Finset (ℙ E (Fin k → E)) :=
    Finset.univ.filter fun P : ℙ E (Fin k → E) ↦ P.submodule ≤ eigSub c
  have hfib_card (c : E) : (fib c).card =
      Projectivization.qSum (Nat.card E) (Module.finrank E (eigSub c)) := by
    let S : Projectivization.Subspace E (Fin k → E) :=
      (Projectivization.Subspace.submodule (K := E) (V := Fin k → E)).symm (eigSub c)
    have hS_sub : S.submodule = eigSub c :=
      (Projectivization.Subspace.submodule (K := E) (V := Fin k → E)).apply_symm_apply _
    have hcoe : ((fib c : Set (ℙ E (Fin k → E)))).ncard = (S : Set (ℙ E (Fin k → E))).ncard := by
      congr 1; ext P
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe]
      induction P using Projectivization.ind with | h v hv =>
      rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem, ← hS_sub,
        Projectivization.Subspace.mem_submodule_iff S hv]
    rw [← Set.ncard_coe_finset, hcoe, Projectivization.ncard_subspace_eq_qSum, hS_sub]
  have hdisj : ∀ c₁ ∈ (Finset.univ : Finset E), ∀ c₂ ∈ (Finset.univ : Finset E),
      c₁ ≠ c₂ → Disjoint (fib c₁) (fib c₂) := by
    intro c₁ _ c₂ _ hcne
    rw [Finset.disjoint_left]; intro P hP1 hP2
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hP1 hP2
    induction P using Projectivization.ind with | h v hv =>
    rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem] at hP1 hP2
    simp only [eigSub, LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.vecMul_sub,
      Matrix.vecMul_smul, Matrix.vecMul_one, sub_eq_zero] at hP1 hP2
    have hsub : (c₁ - c₂) • v = 0 := by rw [sub_smul, ← hP1, ← hP2, sub_self]
    exact hcne (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv))
  have hunion : (Finset.univ.filter fun P : ℙ E (Fin k → E) ↦ phiProj A P = P) =
      Finset.univ.biUnion fib := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fib]
    induction P using Projectivization.ind with | h v hv =>
    rw [fixedBy_phiProj_iff_eigenspace A hv]
    exact exists_congr fun c ↦ by
      rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
  rw [hunion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun c _ ↦ hfib_card c

/-- **Lemma 6.1(1) (`lem:phi_transitive`)**: over a finite field $E$, if $\mathcal{G} \le
\mathrm{GL}_k(E)$ acts transitively on $\mathbb{P}(E^k)$, then $\mathcal{G}^\top$ also acts
transitively on $\mathbb{P}(E^k)$ (proved via Burnside's lemma and eigenspace dimensions). -/
theorem isProjectivelyTransitive_transposeSubgroup {k : ℕ} {E : Type*} [Field E] [Finite E]
    {G : Subgroup (GL (Fin k) E)} (hG : IsProjectivelyTransitive G) :
    IsProjectivelyTransitive (transposeSubgroup G) := by
  classical
  cases nonempty_fintype E
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro P
    exact False.elim (P.rep_ne_zero (Subsingleton.elim _ _))
  · let _ : MulAction (GL (Fin k) E) (ℙ E (Fin k → E)) := glLeftProjAction k E
    let X := ℙ E (Fin k → E)
    let _ : Fintype X := Fintype.ofFinite X
    let P₀ : X := Projectivization.mk E (Pi.single (⟨0, hk⟩ : Fin k) (1 : E))
      (fun h ↦ one_ne_zero (α := E) (by simpa using congrFun h (⟨0, hk⟩ : Fin k)))
    have hG_pre : MulAction.IsPretransitive G X := ⟨fun P Q ↦ by
      obtain ⟨A, hA, hAP⟩ := hG P Q
      refine ⟨⟨A⁻¹, G.inv_mem hA⟩, ?_⟩
      change phiProj (A⁻¹)⁻¹ P = Q
      rwa [inv_inv]⟩
    let ΩG := MulAction.orbitRel.Quotient G X
    let ΩGT := MulAction.orbitRel.Quotient (transposeSubgroup G) X
    let q₀ : ΩG := Quotient.mk (MulAction.orbitRel G X) P₀
    have hΩG_card : Fintype.card ΩG = 1 := Fintype.card_eq_one_iff.mpr
      ⟨q₀, Quotient.ind fun P ↦ Quotient.sound (by
        obtain ⟨g, hg⟩ := hG_pre.exists_smul_eq P₀ P
        exact ⟨g, hg⟩)⟩
    have hburnG := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
    have hburnGT := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (transposeSubgroup G) X
    let eG : G ≃ transposeSubgroup G :=
      (Equiv.inv G).trans
        (G.equivMapOfInjective (SingerCycle.transposeInvAut (Fin k) E).toMonoidHom
          (SingerCycle.transposeInvAut (Fin k) E).injective).toEquiv
    have hcard_eq : Fintype.card (transposeSubgroup G) = Fintype.card G :=
      (Fintype.card_congr eG).symm
    have hfix_card (B : GL (Fin k) E) :
        Fintype.card (MulAction.fixedBy X B) =
          (Finset.univ.filter fun P : X ↦ phiProj B⁻¹ P = P).card := by
      rw [← Fintype.card_subtype]; exact Fintype.card_congr (Equiv.refl _)
    have hfix_transpose (g : G) :
        Fintype.card (MulAction.fixedBy X (eG g)) =
          Fintype.card (MulAction.fixedBy X g) := by
      have h1 : Fintype.card (MulAction.fixedBy X (eG g)) =
          Fintype.card (MulAction.fixedBy X (eG g : GL (Fin k) E)) := rfl
      have h2 : Fintype.card (MulAction.fixedBy X g) =
          Fintype.card (MulAction.fixedBy X (g : GL (Fin k) E)) := rfl
      rw [h1, h2, hfix_card, hfix_card, card_fixedProj_eq_sum_eigenspaces,
        card_fixedProj_eq_sum_eigenspaces]
      refine Finset.sum_congr rfl fun c _ ↦ congrArg (Projectivization.qSum (Nat.card E)) ?_
      have hmat : ((((eG g : transposeSubgroup G) : GL (Fin k) E)⁻¹ : GL (Fin k) E) :
          Matrix (Fin k) (Fin k) E) =
          (((g : GL (Fin k) E)⁻¹ : GL (Fin k) E) : Matrix (Fin k) (Fin k) E)ᵀ := by
        have heG : ((eG g : transposeSubgroup G) : GL (Fin k) E)⁻¹ =
            SingerCycle.transposeInvAut (Fin k) E g.1 := by
          change (SingerCycle.transposeInvAut (Fin k) E g.1⁻¹)⁻¹ = _
          rw [← map_inv, inv_inv]
        rw [heG, SingerCycle.coe_transposeInvAut]
      rw [hmat]
      exact finrank_ker_vecMulLinear_sub_scalar_transpose _ c
    have hsum_eq : (∑ h : transposeSubgroup G, Fintype.card (MulAction.fixedBy X h)) =
        ∑ g : G, Fintype.card (MulAction.fixedBy X g) :=
      (Fintype.sum_equiv eG _ _ fun g ↦ (hfix_transpose g).symm).symm
    have hΩGT_card : Fintype.card ΩGT = 1 := by
      have hbG : (∑ g : G, Fintype.card (MulAction.fixedBy X g)) =
          Fintype.card ΩG * Fintype.card G := hburnG
      have hbGT : (∑ h : transposeSubgroup G, Fintype.card (MulAction.fixedBy X h)) =
          Fintype.card ΩGT * Fintype.card (transposeSubgroup G) := hburnGT
      rw [hsum_eq, hbG, hΩG_card, hcard_eq] at hbGT
      exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos hbGT.symm
    have _ : Subsingleton ΩGT := Fintype.card_le_one_iff_subsingleton.mp hΩGT_card.le
    intro P Q
    have horb : (Quotient.mk (MulAction.orbitRel (transposeSubgroup G) X) P : ΩGT) =
        Quotient.mk (MulAction.orbitRel (transposeSubgroup G) X) Q := Subsingleton.elim _ _
    obtain ⟨⟨B, hB⟩, hBP⟩ := Quotient.exact horb
    refine ⟨B, hB, ?_⟩
    have hinv : phiProj B (phiProj B⁻¹ Q) = phiProj B P := congrArg (phiProj B) hBP
    rw [← phiProj_mul, inv_mul_cancel, phiProj_one] at hinv
    exact hinv.symm

/-- **Lemma 6.1(2) (`lem:phi_transitive`)**: over a finite field $E$, if $\mathcal{G} \le
\mathrm{GL}_k(E)$ is projectively transitive, then $\hat{\phi}_{\mathcal{G}}$ acts transitively
on all $E$-hyperplanes of $E^k$. -/
theorem phiHyperplane_transitive_of_isProjectivelyTransitive {k : ℕ} {E : Type*} [Field E]
    {G : Subgroup (GL (Fin k) E)} (hG : IsProjectivelyTransitive G)
    {H₁ H₂ : Submodule E (Fin k → E)} (hH₁ : Module.finrank E H₁ + 1 = k)
    (hH₂ : Module.finrank E H₂ + 1 = k) :
    ∃ A ∈ G, phiHyperplane A H₁ = H₂ := by
  obtain ⟨v₁, hv₁, rfl⟩ := TauCeti.exists_orthHyperplane_eq hH₁
  obtain ⟨v₂, hv₂, rfl⟩ := TauCeti.exists_orthHyperplane_eq hH₂
  obtain ⟨A, hA, hAP⟩ := hG (Projectivization.mk E v₁ hv₁) (Projectivization.mk E v₂ hv₂)
  rw [phiProj_mk, Projectivization.mk_eq_mk_iff] at hAP; obtain ⟨c, hc⟩ := hAP
  refine ⟨A⁻¹, G.inv_mem hA, ?_⟩
  have horth_smul : TauCeti.orthHyperplane ((c : E) • v₂) = TauCeti.orthHyperplane v₂ := by
    ext u; simp [TauCeti.mem_orthHyperplane, smul_dotProduct, c.ne_zero]
  rw [← horth_smul, ← Units.smul_def, hc, orthHyperplane_phiVec]

/-- Every Singer subgroup $\mathcal{G} \le \mathrm{GL}_k(E)$ is projectively transitive. -/
theorem isProjectivelyTransitive_of_isSingerSubgroup {k : ℕ} {E : Type*} [Field E] [Finite E]
    {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G) :
    IsProjectivelyTransitive G := fun P Q ↦ by
  obtain ⟨A, hA, hAP⟩ := hG.exists_projectivization_vecMul_eq P Q
  refine ⟨A, hA, ?_⟩
  induction P using Projectivization.ind with | h u hu =>
  rw [Projectivization.map_mk] at hAP
  rw [phiProj_mk, ← hAP]; congr 1

end OrbitalActions

/-! ### 2. Orbital action on $E^\times$-equivalence classes of subspaces & Theorem 6.2 -/

section OrbitalConstruction

/-- Equivalence relation on $K$-subspaces of $E^k$ identifying $\mathcal{U}$ and
$c \cdot \mathcal{U}$ for $c \in E^\times$ (the Grassmannian modulo $\mathcal{D}_{E}$ from
Section 6.1). -/
def scaledSubspaceSetoid (K E : Type*) [Field K] [Field E] [Algebra K E] (k : ℕ) :
    Setoid (Submodule K (Fin k → E)) where
  r U V := ∃ c : Eˣ,
    U.map (((c : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars K) = V
  iseqv :=
    { refl := fun U ↦ ⟨1, by ext x; simp⟩
      symm := fun {U V} ⟨c, hc⟩ ↦ ⟨c⁻¹, by
        ext x; rw [← hc]
        simp only [Submodule.mem_map, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
          LinearMap.id_apply]
        constructor
        · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
          simpa [smul_smul] using hu
        · intro hx
          exact ⟨(c : E) • x, ⟨x, hx, rfl⟩, by simp [smul_smul]⟩⟩
      trans := fun {U V W} ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₂ * c₁, by
        rw [← hc₂, ← hc₁, ← Submodule.map_comp]; congr 1; ext x j; simp [mul_assoc]⟩ }

/-- Quotient of $K$-subspaces of $E^k$ modulo $E^\times$-scaling. -/
abbrev ScaledSubspace (K E : Type*) [Field K] [Field E] [Algebra K E] (k : ℕ) :=
  Quotient (scaledSubspaceSetoid K E k)

/-- Induced right-inverse action $A \bullet [\mathcal{U}] = [\phi(A^{-1}, \mathcal{U})]$ of
$\mathrm{GL}_k(E)$ on `ScaledSubspace K E k`. -/
def scaledSubspaceAct {K E : Type*} [Field K] [Field E] [Algebra K E] {k : ℕ}
    (A : GL (Fin k) E) : ScaledSubspace K E k → ScaledSubspace K E k :=
  Quotient.map' (phiSubspace A⁻¹) fun U V ⟨c, hc⟩ ↦ ⟨c, by
    rw [← hc, phiSubspace_def, phiSubspace_def, ← Submodule.map_comp, ← Submodule.map_comp]
    congr 1; ext x j; simp [Matrix.smul_vecMul]⟩

instance instMulActionGLScaledSubspace (K E : Type*) [Field K] [Field E] [Algebra K E] (k : ℕ) :
    MulAction (GL (Fin k) E) (ScaledSubspace K E k) where
  smul := scaledSubspaceAct
  one_smul q := Quotient.inductionOn' q fun U ↦ Quotient.sound' ⟨1, by simp⟩
  mul_smul A B q := Quotient.inductionOn' q fun U ↦ Quotient.sound'
    ⟨1, by simp [_root_.mul_inv_rev, phiSubspace_mul]⟩

@[simp] theorem smul_scaledSubspace_mk {K E : Type*} [Field K] [Field E] [Algebra K E] {k : ℕ}
    (A : GL (Fin k) E) (U : Submodule K (Fin k → E)) :
    A • (Quotient.mk (scaledSubspaceSetoid K E k) U : ScaledSubspace K E k) =
      Quotient.mk (scaledSubspaceSetoid K E k) (phiSubspace A⁻¹ U) := rfl

/-- An ordered tuple $\mathcal{O} = (\mathcal{U}_1, \dots, \mathcal{U}_t)$ of $K$-subspaces of
$E^k$ is an *orbital family* under $\mathcal{G} \le \mathrm{GL}_k(E)$ (representing an orbit of
$\phi_{\mathcal{G}}^{r,s}$ in Section 6.1) if the map $i \mapsto [\mathcal{U}_i]$ is a bijection
from `Fin t` onto a single $\mathcal{G}$-orbit in `ScaledSubspace K E k`. -/
def IsOrbitalFamily (K E : Type*) [Field K] [Field E] [Algebra K E] {t k : ℕ}
    (G : Subgroup (GL (Fin k) E)) (O : Fin t → Submodule K (Fin k → E)) : Prop :=
  Function.Injective (fun i : Fin t ↦ (Quotient.mk (scaledSubspaceSetoid K E k) (O i) :
      ScaledSubspace K E k)) ∧
    ∃ q₀ : ScaledSubspace K E k,
      Set.range (fun i : Fin t ↦ (Quotient.mk (scaledSubspaceSetoid K E k) (O i) :
        ScaledSubspace K E k)) = MulAction.orbit G q₀

theorem isOrbitalFamily_def {K E : Type*} [Field K] [Field E] [Algebra K E] {t k : ℕ}
    (G : Subgroup (GL (Fin k) E)) (O : Fin t → Submodule K (Fin k → E)) :
    IsOrbitalFamily K E G O ↔
      Function.Injective (fun i : Fin t ↦ (Quotient.mk (scaledSubspaceSetoid K E k) (O i) :
          ScaledSubspace K E k)) ∧
        ∃ q₀ : ScaledSubspace K E k,
          Set.range (fun i : Fin t ↦ (Quotient.mk (scaledSubspaceSetoid K E k) (O i) :
            ScaledSubspace K E k)) = MulAction.orbit G q₀ := Iff.rfl

/-- Given an orbital family $\mathcal{O}$ of $\mathcal{G}$, every $A \in \mathcal{G}$ permutes the
$E^\times$-classes of $\mathcal{O}$: there exist $\sigma \in \mathcal{S}_t$ and
$a \in (E^\times)^t$ such that $\phi(A, \mathcal{O}_i) = a_i \cdot \mathcal{O}_{\sigma(i)}$ for
every $i$. -/
theorem IsOrbitalFamily.exists_perm_phiSubspace {K E : Type*} [Field K] [Field E] [Algebra K E]
    {t k : ℕ} {G : Subgroup (GL (Fin k) E)} {O : Fin t → Submodule K (Fin k → E)}
    (hO : IsOrbitalFamily K E G O) {A : GL (Fin k) E} (hA : A ∈ G) :
    ∃ (σ : Equiv.Perm (Fin t)) (a : Fin t → Eˣ),
      ∀ i : Fin t,
        phiSubspace A (O i) =
          (O (σ i)).map
            (((a i : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars K) := by
  obtain ⟨hinj, q₀, hrange⟩ := hO
  let qMap : Fin t → ScaledSubspace K E k := fun i ↦ Quotient.mk (scaledSubspaceSetoid K E k) (O i)
  have himg (i : Fin t) : ∃ j : Fin t,
      Quotient.mk (scaledSubspaceSetoid K E k) (phiSubspace A (O i)) = qMap j := by
    have hmem : qMap i ∈ MulAction.orbit G q₀ := hrange ▸ Set.mem_range_self i
    obtain ⟨g, hg⟩ := hmem
    have hact : (⟨A⁻¹, G.inv_mem hA⟩ : G) • qMap i ∈ MulAction.orbit G q₀ := by
      rw [← hg, ← mul_smul]; exact MulAction.mem_orbit _ _
    rw [← hrange] at hact; obtain ⟨j, hj⟩ := hact
    refine ⟨j, ?_⟩
    have hsmul : (⟨A⁻¹, G.inv_mem hA⟩ : G) • qMap i =
        Quotient.mk (scaledSubspaceSetoid K E k) (phiSubspace A (O i)) := by
      change A⁻¹ • Quotient.mk (scaledSubspaceSetoid K E k) (O i) = _
      rw [smul_scaledSubspace_mk, inv_inv]
    exact (hj.trans hsmul).symm
  choose σFun hσFun using himg
  have hσ_inj : Function.Injective σFun := fun i₁ i₂ heq ↦ by
    have hq : Quotient.mk (scaledSubspaceSetoid K E k) (phiSubspace A (O i₁)) =
        Quotient.mk (scaledSubspaceSetoid K E k) (phiSubspace A (O i₂)) :=
      (hσFun i₁).trans (heq ▸ (hσFun i₂).symm)
    have hback := congrArg ((A : GL (Fin k) E) • ·) hq
    simp only [smul_scaledSubspace_mk, ← phiSubspace_mul, mul_inv_cancel, phiSubspace_one] at hback
    exact hinj hback
  let σ : Equiv.Perm (Fin t) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  choose a ha using fun i ↦ Quotient.exact (hσFun i).symm
  exact ⟨σ, a, fun i ↦ (ha i).symm⟩

private lemma rankList_eq_of_hyperplane_section {F E : Type*} [Field F] [Field E] [Algebra F E]
    {t k : ℕ} {n : Fin t → ℕ} {C : Submodule E (VecSumRank E n)}
    (hnd : IsVecSumRankNondegenerate F C) (Gmat : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E)
    (hGmat : (flatCode C).IsGeneratorMatrix (blockMatrix Gmat)) (v : Fin k → E) (i : Fin t) :
    vecRankList F (vecFlatEquiv.symm (v ᵥ* blockMatrix Gmat)) i =
      n i - systemDimList F (systemOfGeneratorMatrix F Gmat) (TauCeti.orthHyperplane v) i := by
  have hli := (isVecSumRankNondegenerate_iff_forall_generatorMatrix_linearIndependent
    (F := F) C).mp hnd Gmat hGmat
  have hblock : (vecFlatEquiv.symm (v ᵥ* blockMatrix Gmat)) i = v ᵥ* Gmat i :=
    funext fun j ↦ by simp [vecMul, dotProduct]
  change vecRank F ((vecFlatEquiv.symm (v ᵥ* blockMatrix Gmat)) i) = _
  rw [hblock, ← finrank_vecBlockSupport (F := F)]
  have hdual := Submodule.finrank_add_finrank_euclideanDual (vecBlockSupport F (v ᵥ* Gmat i))
  rw [Fintype.card_fin] at hdual
  have heq : Module.finrank F ↥(vecBlockSupport F (v ᵥ* Gmat i)).euclideanDual =
      systemDimList F (systemOfGeneratorMatrix F Gmat) (TauCeti.orthHyperplane v) i := by
    rw [systemDimList_apply, systemSection_apply, systemOfGeneratorMatrix_apply,
      ← preimage_psiBlock_inter_orthHyperplane]
    have hsub : (genBlockSubspace F (Gmat i) ⊓ (TauCeti.orthHyperplane v).restrictScalars F) ≤
        LinearMap.range (psiBlock F (Gmat i)) := by rw [range_psiBlock]; exact inf_le_left
    have hinj := psiBlock_injective_of_linearIndependent (hli i)
    let S_pre := (genBlockSubspace F (Gmat i) ⊓
      (TauCeti.orthHyperplane v).restrictScalars F).comap (psiBlock F (Gmat i))
    have hmap_eq : LinearMap.range ((psiBlock F (Gmat i)).comp S_pre.subtype) =
        genBlockSubspace F (Gmat i) ⊓ (TauCeti.orthHyperplane v).restrictScalars F := by
      rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_comap_eq_of_le hsub]
    conv_rhs => rw [← hmap_eq]
    exact (LinearMap.finrank_range_of_inj
      (f := (psiBlock F (Gmat i)).comp S_pre.subtype) fun x y h ↦ Subtype.ext (hinj h)).symm
  omega

private def unitScaleEquiv {F E : Type*} [Field F] [Field E] [Algebra F E] (k : ℕ) (c : Eˣ) :
    (Fin k → E) ≃ₗ[F] (Fin k → E) where
  toFun x := (c : E) • x
  invFun x := (c⁻¹ : Eˣ).1 • x
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]
  map_add' x y := smul_add (c : E) x y
  map_smul' r x := by ext j; simp [Algebra.smul_def, mul_left_comm]

private lemma finrank_inf_map_unitScaleEquiv {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k : ℕ} (W : Submodule F (Fin k → E)) (H : Submodule E (Fin k → E)) (c : Eˣ) :
    Module.finrank F ↥(W ⊓ H.restrictScalars F) =
      Module.finrank F
        ↥((W.map (((c : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F)) ⊓
          H.restrictScalars F) := by
  let sE : (Fin k → E) ≃ₗ[F] (Fin k → E) := unitScaleEquiv k c
  have hs_eq : sE.toLinearMap =
      (((c : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F) := rfl
  have hmap : (W ⊓ H.restrictScalars F).map sE.toLinearMap =
      W.map sE.toLinearMap ⊓ H.restrictScalars F := by
    ext y; simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.restrictScalars_mem,
      LinearEquiv.coe_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨hxW, hxH⟩, rfl⟩; exact ⟨⟨x, hxW, rfl⟩, H.smul_mem (c : E) hxH⟩
    · rintro ⟨⟨x, hxW, rfl⟩, hyH⟩
      have hsm : (c⁻¹ : Eˣ).1 • ((c : E) • x) ∈ H := H.smul_mem (c⁻¹ : Eˣ).1 hyH
      exact ⟨x, ⟨hxW, by simpa [smul_smul] using hsm⟩, rfl⟩
  rw [← hs_eq, ← hmap]; exact (sE.finrank_map_eq _).symm

private lemma systemDimProfile_eq_of_areEquivalentSystems {F E : Type*} [Field F] [Field E]
    [Algebra F E] {t k : ℕ} {U V : (i : Fin t) → Submodule F (Fin k → E)}
    (heq : AreEquivalentSystems F E U V) :
    ∃ φ : (Fin k → E) ≃ₗ[E] (Fin k → E), ∀ H' : Submodule E (Fin k → E),
      systemDimProfile F U H' = systemDimProfile F V (H'.map φ.toLinearMap) := by
  obtain ⟨φ, a, σ, hφ⟩ := heq; refine ⟨φ, fun H' ↦ ?_⟩
  have hlist : systemDimList F U H' = systemDimList F V (H'.map φ.toLinearMap) ∘ σ := by
    ext i; rw [Function.comp_apply, systemDimList_apply, systemDimList_apply,
      systemSection_apply, systemSection_apply]
    let ψF : (Fin k → E) ≃ₗ[F] (Fin k → E) := φ.restrictScalars F
    have hmap1 : (U i ⊓ H'.restrictScalars F).map ψF.toLinearMap =
        (U i).map ψF.toLinearMap ⊓ (H'.map φ.toLinearMap).restrictScalars F := by
      ext y; simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.restrictScalars_mem,
        LinearEquiv.coe_coe]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨hxU, hxH⟩, rfl⟩; exact ⟨⟨x, hxU, rfl⟩, ⟨x, hxH, rfl⟩⟩
      · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx₁₂⟩⟩; cases ψF.injective hx₁₂.symm
        exact ⟨x₁, ⟨hx₁, hx₂⟩, rfl⟩
    rw [← ψF.finrank_map_eq (U i ⊓ H'.restrictScalars F), hmap1, hφ i,
      ← finrank_inf_map_unitScaleEquiv (V (σ i)) (H'.map φ.toLinearMap) (a i)]
  rw [systemDimProfile_def, systemDimProfile_def, hlist]
  exact Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc

/-- Equivariant orbital criterion for constant rank-profile: if $\mathcal{G} \le \mathrm{GL}_k(E)$
is projectively transitive and every $A \in \mathcal{G}$ permutes an $F$-subspace tuple
$\mathcal{O}$ up to $E^\times$-scalars, then every nondegenerate code $C$ whose system is
equivalent to $\mathcal{O}$ has constant rank-profile. -/
theorem isConstantRankProfile_of_equivariant_subspaces
    (F E : Type*) [Field F] [Field E] [Finite E] [Algebra F E]
    {t k n : ℕ} {G : Subgroup (GL (Fin k) E)} (hG : IsProjectivelyTransitive G)
    {OF : Fin t → Submodule F (Fin k → E)}
    (hO_perm : ∀ {A : GL (Fin k) E}, A ∈ G → ∃ (σ : Equiv.Perm (Fin t)) (a : Fin t → Eˣ),
      ∀ i : Fin t, phiSubspace A (OF i) = (OF (σ i)).map
        (((a i : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F))
    {C : Submodule E (VecSumRank E (fun _ : Fin t ↦ n))}
    (hnd : IsVecSumRankNondegenerate F C) (hk : Module.finrank E C = k) (hk1 : 1 ≤ k)
    (hsys : AreEquivalentSystems F E
      (systemOfGeneratorMatrix F (chooseBlockGenMatrix hk)) OF) :
    ∃ μ : Fin t → ℕ, IsConstantRankProfile F C μ := by
  have hO_hyp_prof : ∀ {H₁ H₂ : Submodule E (Fin k → E)},
      Module.finrank E H₁ + 1 = k → Module.finrank E H₂ + 1 = k →
        systemDimList F OF H₂ ∘ Tuple.sortDesc (systemDimList F OF H₂) =
          systemDimList F OF H₁ ∘ Tuple.sortDesc (systemDimList F OF H₁) := by
    intro H₁ H₂ hH₁ hH₂
    obtain ⟨v₁, hv₁, rfl⟩ := TauCeti.exists_orthHyperplane_eq hH₁
    obtain ⟨v₂, hv₂, rfl⟩ := TauCeti.exists_orthHyperplane_eq hH₂
    obtain ⟨B, hB, hBP⟩ := (isProjectivelyTransitive_transposeSubgroup hG)
      (Projectivization.mk E v₁ hv₁) (Projectivization.mk E v₂ hv₂)
    obtain ⟨A, hA, rfl⟩ := mem_transposeSubgroup_iff.mp hB
    rw [phiProj_mk, Projectivization.mk_eq_mk_iff] at hBP; obtain ⟨c, hc⟩ := hBP
    have horth_eq : TauCeti.orthHyperplane v₂ =
        TauCeti.orthHyperplane (phiVec (glTranspose A) v₁) := by
      ext u; rw [TauCeti.mem_orthHyperplane, TauCeti.mem_orthHyperplane, ← hc,
        Units.smul_def, smul_dotProduct, smul_eq_zero]; simp [c.ne_zero]
    obtain ⟨σ, a, hOA⟩ := hO_perm hA
    have hlist_perm : systemDimList F OF (TauCeti.orthHyperplane v₂) =
        systemDimList F OF (TauCeti.orthHyperplane v₁) ∘ σ := by
      ext i; rw [horth_eq, Function.comp_apply, systemDimList_apply, systemDimList_apply,
        systemSection_apply, systemSection_apply, inf_comm,
        finrank_orthHyperplane_glTranspose_inf_eq A v₁ (OF i), hOA i, inf_comm,
        ← finrank_inf_map_unitScaleEquiv (OF (σ i)) (TauCeti.orthHyperplane v₁) (a i)]
    rw [hlist_perm]; exact Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc
  let Gmat := chooseBlockGenMatrix hk
  have hGmat := chooseBlockGenMatrix_spec hk
  let U := systemOfGeneratorMatrix F Gmat
  obtain ⟨φ, hφ_prof⟩ := systemDimProfile_eq_of_areEquivalentSystems hsys
  let v₀ : Fin k → E := Pi.single (⟨0, hk1⟩ : Fin k) (1 : E)
  have hv₀ : v₀ ≠ 0 := fun h ↦
    one_ne_zero (α := E) (by simpa [v₀] using congrFun h (⟨0, hk1⟩ : Fin k))
  let H₀ := TauCeti.orthHyperplane v₀
  let c₀ : VecSumRank E (fun _ : Fin t ↦ n) := vecFlatEquiv.symm (v₀ ᵥ* blockMatrix Gmat)
  refine ⟨vecRankProfile F c₀, ?_⟩
  rw [isConstantRankProfile_def]; intro c hc hc0
  have hc_gen : vecFlatEquiv c ∈ (blockMatrix Gmat).generatedBy := by
    rw [(TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hGmat]
    exact mem_flatCode_iff.mpr (by simpa using hc)
  obtain ⟨v, hv_eq⟩ := Matrix.mem_generatedBy_iff.mp hc_gen
  have hv0 : v ≠ 0 := fun h0 ↦ hc0 (by
    apply vecFlatEquiv.injective; rw [map_zero, ← hv_eq, h0, Matrix.zero_vecMul])
  have hc_symm : c = vecFlatEquiv.symm (v ᵥ* blockMatrix Gmat) := by
    rw [hv_eq, LinearEquiv.symm_apply_apply]
  have hprof_U : systemDimProfile F U (TauCeti.orthHyperplane v) = systemDimProfile F U H₀ := by
    rw [hφ_prof (TauCeti.orthHyperplane v), hφ_prof H₀, systemDimProfile_def, systemDimProfile_def]
    exact hO_hyp_prof (by rw [φ.finrank_map_eq]; exact TauCeti.finrank_orthHyperplane_add_one hv₀)
      (by rw [φ.finrank_map_eq]; exact TauCeti.finrank_orthHyperplane_add_one hv0)
  let τ : Equiv.Perm (Fin t) :=
    (Tuple.sortDesc (systemDimList F U (TauCeti.orthHyperplane v))).symm.trans
      (Tuple.sortDesc (systemDimList F U H₀))
  have hτ : systemDimList F U (TauCeti.orthHyperplane v) = systemDimList F U H₀ ∘ τ := by
    ext i; have hpt := congrFun hprof_U
      ((Tuple.sortDesc (systemDimList F U (TauCeti.orthHyperplane v))).symm i)
    simpa [systemDimProfile_def, τ] using hpt
  have hrk_perm : vecRankList F c = vecRankList F c₀ ∘ τ := by
    ext i; rw [hc_symm, Function.comp_apply, rankList_eq_of_hyperplane_section hnd Gmat hGmat v i,
      rankList_eq_of_hyperplane_section hnd Gmat hGmat v₀ (τ i),
      ← Function.comp_apply (f := systemDimList F U H₀) (g := τ), ← hτ]
  rw [vecRankProfile_def, vecRankProfile_def, hrk_perm]
  exact Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc

/-- **Theorem 6.2 (`thm:orbit_construction`)**: over a tower of fields
$F \subseteq K \subseteq E$ with $E$ finite ($\mathbb{F}_q \subseteq \mathbb{F}_{q^r} \subseteq
\mathbb{F}_{q^m}$), let $\mathcal{G} \le \mathrm{GL}_k(E)$ be a projectively transitive subgroup
and let $\mathcal{O} = (\mathcal{U}_1, \dots, \mathcal{U}_t)$ be an orbit of
$\phi_{\mathcal{G}}^{r,s}$ on $K$-subspaces of $E^k$ of $F$-dimension $n$. Then every nondegenerate
$[(n, \dots, n), k]_{E/F}$ code $C$ whose associated system is equivalent to $\mathcal{O}$
(`C ∈ Φ([O])`) has constant rank-profile. -/
theorem isConstantRankProfile_of_isOrbitalFamily
    (F K E : Type*) [Field F] [Field K] [Field E] [Finite E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    {t k n : ℕ} {G : Subgroup (GL (Fin k) E)} (hG : IsProjectivelyTransitive G)
    {O : Fin t → Submodule K (Fin k → E)} (hO : IsOrbitalFamily K E G O)
    {C : Submodule E (VecSumRank E (fun _ : Fin t ↦ n))}
    (hnd : IsVecSumRankNondegenerate F C) (hk : Module.finrank E C = k) (hk1 : 1 ≤ k)
    (hsys : AreEquivalentSystems F E
      (systemOfGeneratorMatrix F (chooseBlockGenMatrix hk))
      (fun i ↦ (O i).restrictScalars F)) :
    ∃ μ : Fin t → ℕ, IsConstantRankProfile F C μ :=
  isConstantRankProfile_of_equivariant_subspaces F E hG
    (fun hA ↦ by
      obtain ⟨σ, a, hOA⟩ := hO.exists_perm_phiSubspace hA
      exact ⟨σ, a, fun i ↦ by
        ext x; simpa [mem_phiSubspace_iff, Submodule.mem_map] using SetLike.ext_iff.mp (hOA i) x⟩)
    hnd hk hk1 hsys

/-- Under a projectively transitive subgroup $\mathcal{G} \le \mathrm{GL}_k(E)$, the $E$-span of
the $\mathcal{G}$-translates of any nonzero subspace $U \le E^k$ equals all of $E^k$. -/
theorem iSup_span_phiSubspace_eq_top {F E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}
    {G : Subgroup (GL (Fin k) E)} (hG : IsProjectivelyTransitive G)
    {U : Submodule F (Fin k → E)} (hU : U ≠ ⊥) :
    (⨆ g : G, Submodule.span E (phiSubspace g.1 U : Set (Fin k → E))) = ⊤ := by
  obtain ⟨u₀, hu₀U, hu₀0⟩ := U.ne_bot_iff.mp hU; rw [eq_top_iff]; intro w _
  by_cases hw0 : w = 0
  · subst hw0; exact Submodule.zero_mem _
  · obtain ⟨A, hA, hAP⟩ := hG (Projectivization.mk E u₀ hu₀0) (Projectivization.mk E w hw0)
    rw [phiProj_mk, Projectivization.mk_eq_mk_iff] at hAP; obtain ⟨c, hc⟩ := hAP
    have hmem : phiVec A u₀ ∈ phiSubspace A U := by
      rw [mem_phiSubspace_iff, ← phiVec_mul, mul_inv_cancel, phiVec_one]; exact hu₀U
    have hw_eq : w = (c : E)⁻¹ • phiVec A u₀ := by
      rw [← hc, Units.smul_def, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
    rw [hw_eq]; exact Submodule.mem_iSup_of_mem ⟨A, hA⟩
      (Submodule.smul_mem _ _ (Submodule.subset_span hmem))

end OrbitalConstruction
end Papers.arxiv_2112_04989
