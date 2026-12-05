module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "Inner functions of matrix
   argument and conjugacy classes in unitary groups", arXiv:2109.09168,
   https://arxiv.org/abs/2109.09168, DOI: https://doi.org/10.4213/sm9673. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09168.RationalInnerMaps

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.MetricSpace.Isometry
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Grassmannian Realization and Boundary Strata

Grassmannian realization of $\mathrm{B}_n$, $\overline{\mathrm{B}}_n$, and $\mathrm{U}(n)$, and
the $\mathrm{U}(n, n)$-orbit and boundary-component decomposition of $\partial \mathrm{B}_n$ from
Yu. A. Neretin, *Inner functions of matrix argument and conjugacy classes in unitary groups*
(`arXiv:2109.09168v1`), proved under standard Lean axioms.

## Main declarations

* Grassmannian realization (Subsect. 2.2): `pseudoHermForm`, `pseudoHermQuad`, `grassmannNeg`,
  `grassmannNonpos`, `grassmannIso`, `rowGraphSubspace`, `bijOn_rowGraphSubspace_matrixBall`,
  `bijOn_rowGraphSubspace_closedMatrixBall`, `bijOn_rowGraphSubspace_unitaryGroup`,
  `map_vecMulLinear_rowGraphSubspace`.
* Boundary orbits and components (Subsect. 2.3): `isoKernel`, `boundaryBlockEquiv`,
  `canonicalBoundaryEmbed`, `canonicalBoundaryProj`, `canonicalBoundaryRep`,
  `canonicalBoundaryComponent`, `canonicalIsoSubspace`, `boundaryOrbit`, `boundaryComponent`,
  `matrixBallBoundary_eq_biUnion_boundaryOrbit`, `matrixBallBoundary_eq_biUnion_boundaryComponent`,
  `mem_boundaryOrbit_iff_exists_linFrac_canonicalBoundaryRep`,
  `exists_unitary_fromBlocks_reduce_boundaryComponent`,
  `isBiholomorphicOn_boundaryComponent_chart`, `closure_boundaryComponent_eq_image`,
  `homeomorph_closure_boundaryComponent`.

## Source correspondence

* Subsection 2.2: `pseudoHermForm`, `pseudoHermQuad`, `grassmannNeg`, `grassmannNonpos`,
  `grassmannIso`, `rowGraphSubspace`, `bijOn_rowGraphSubspace_matrixBall`,
  `bijOn_rowGraphSubspace_closedMatrixBall`, `bijOn_rowGraphSubspace_unitaryGroup`,
  `map_vecMulLinear_rowGraphSubspace`.
* Subsection 2.3: `isoKernel`, `canonicalBoundaryEmbed`,
  `canonicalBoundaryRep`, `canonicalBoundaryComponent`, `canonicalIsoSubspace`, `boundaryOrbit`,
  `boundaryComponent`, `matrixBallBoundary_eq_biUnion_boundaryOrbit`,
  `matrixBallBoundary_eq_biUnion_boundaryComponent`,
  `mem_boundaryOrbit_iff_exists_linFrac_canonicalBoundaryRep`,
  `exists_unitary_fromBlocks_reduce_boundaryComponent`,
  `isBiholomorphicOn_boundaryComponent_chart`, `closure_boundaryComponent_eq_image`,
  `homeomorph_closure_boundaryComponent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_09168

open Filter Function Matrix Metric Set
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.L2Operator
open scoped Topology

/-! ### 1. Grassmannian realization of $\mathrm{B}_n$, $\overline{\mathrm{B}}_n$, and
$\mathrm{U}(n)$ -/
section Grassmannian

/-- Signature-$(n, n)$ Hermitian form $\mathcal{M}_n(x, y) = \sum_i \overline{x_{+,i}} y_{+,i} -
\sum_i \overline{x_{-,i}} y_{-,i}$ on $\mathbb{C}^n \oplus \mathbb{C}^n$. -/
def pseudoHermForm (n : ℕ) (x y : Fin n ⊕ Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, conj (x (Sum.inr i)) * y (Sum.inr i) -
    ∑ i : Fin n, conj (x (Sum.inl i)) * y (Sum.inl i)

/-- Real quadratic value $\mathcal{M}_n(x, x) = \|x_+\|^2 - \|x_-\|^2$. -/
noncomputable def pseudoHermQuad (n : ℕ) (x : Fin n ⊕ Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, ‖x (Sum.inr i)‖ ^ 2 - ∑ i : Fin n, ‖x (Sum.inl i)‖ ^ 2

/-- Definitional unfolding of `pseudoHermForm`. -/
lemma pseudoHermForm_def (n : ℕ) (x y : Fin n ⊕ Fin n → ℂ) :
    pseudoHermForm n x y = ∑ i : Fin n, conj (x (Sum.inr i)) * y (Sum.inr i) -
      ∑ i : Fin n, conj (x (Sum.inl i)) * y (Sum.inl i) := by rfl

/-- Definitional unfolding of `pseudoHermQuad`. -/
lemma pseudoHermQuad_def (n : ℕ) (x : Fin n ⊕ Fin n → ℂ) :
    pseudoHermQuad n x =
      ∑ i : Fin n, ‖x (Sum.inr i)‖ ^ 2 - ∑ i : Fin n, ‖x (Sum.inl i)‖ ^ 2 := by rfl

/-- Diagonal evaluation of `pseudoHermForm` equals `(pseudoHermQuad n x : ℂ)`. -/
@[simp, grind =] lemma pseudoHermForm_self (n : ℕ) (x : Fin n ⊕ Fin n → ℂ) :
    pseudoHermForm n x x = (pseudoHermQuad n x : ℂ) := by
  rw [pseudoHermForm, pseudoHermQuad, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.conj_mul', Complex.ofReal_pow]

/-- Conjugate symmetry of `pseudoHermForm`. -/
lemma pseudoHermForm_conj (n : ℕ) (x y : Fin n ⊕ Fin n → ℂ) :
    conj (pseudoHermForm n x y) = pseudoHermForm n y x := by
  simp only [pseudoHermForm, map_sub, map_sum, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, mul_comm]

private lemma star_vecMul_eq_conjTranspose_mulVec {m n : Type*} [Fintype m]
    (x : m → ℂ) (M : Matrix m n ℂ) : star (x ᵥ* M) = Mᴴ *ᵥ star x := by
  ext j; simp only [Pi.star_apply, vecMul, dotProduct, mulVec, conjTranspose_apply, star_sum,
    star_mul, mul_comm]

private lemma pseudoHermForm_eq_dotProduct {n : ℕ} (x y : Fin n ⊕ Fin n → ℂ) :
    pseudoHermForm n x y = y ⬝ᵥ (pseudoUnitaryJ n *ᵥ star x) := by
  rw [pseudoHermForm, dotProduct, Fintype.sum_sum_type, add_comm, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by
    simp [pseudoUnitaryJ_def, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, mul_comm]

/-- Right-action invariance of `pseudoHermForm` under `g ∈ pseudoUnitarySet n`. -/
theorem pseudoHermForm_vecMul {n : ℕ} {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hg : g ∈ pseudoUnitarySet n) (x y : Fin n ⊕ Fin n → ℂ) :
    pseudoHermForm n (x ᵥ* g) (y ᵥ* g) = pseudoHermForm n x y := by
  rw [pseudoHermForm_eq_dotProduct, pseudoHermForm_eq_dotProduct,
    star_vecMul_eq_conjTranspose_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    mem_pseudoUnitarySet_iff.mp hg]

/-- Right-action invariance of `pseudoHermQuad` under `g ∈ pseudoUnitarySet n`. -/
theorem pseudoHermQuad_vecMul {n : ℕ} {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hg : g ∈ pseudoUnitarySet n) (x : Fin n ⊕ Fin n → ℂ) :
    pseudoHermQuad n (x ᵥ* g) = pseudoHermQuad n x :=
  Complex.ofReal_injective <| by
    rw [← pseudoHermForm_self, ← pseudoHermForm_self, pseudoHermForm_vecMul hg]

/-- Grassmannian $\mathrm{Gr}^{<0}(n)$ of $n$-dimensional strictly negative subspaces. -/
def grassmannNeg (n : ℕ) : Set (Submodule ℂ (Fin n ⊕ Fin n → ℂ)) :=
  {L | Module.finrank ℂ L = n ∧ ∀ x ∈ L, x ≠ 0 → pseudoHermQuad n x < 0}
/-- Grassmannian $\mathrm{Gr}^{\le 0}(n)$ of $n$-dimensional semi-negative subspaces. -/
def grassmannNonpos (n : ℕ) : Set (Submodule ℂ (Fin n ⊕ Fin n → ℂ)) :=
  {L | Module.finrank ℂ L = n ∧ ∀ x ∈ L, pseudoHermQuad n x ≤ 0}
/-- Grassmannian $\mathrm{Gr}^{0}(n)$ of $n$-dimensional isotropic subspaces. -/
def grassmannIso (n : ℕ) : Set (Submodule ℂ (Fin n ⊕ Fin n → ℂ)) :=
  {L | Module.finrank ℂ L = n ∧ ∀ x ∈ L, pseudoHermQuad n x = 0}
/-- Definitional unfolding of `grassmannNeg`. -/
lemma grassmannNeg_def (n : ℕ) : grassmannNeg n = {L : Submodule ℂ (Fin n ⊕ Fin n → ℂ) |
    Module.finrank ℂ L = n ∧ ∀ x ∈ L, x ≠ 0 → pseudoHermQuad n x < 0} := by rfl
/-- Definitional unfolding of `grassmannNonpos`. -/
lemma grassmannNonpos_def (n : ℕ) : grassmannNonpos n = {L : Submodule ℂ (Fin n ⊕ Fin n → ℂ) |
    Module.finrank ℂ L = n ∧ ∀ x ∈ L, pseudoHermQuad n x ≤ 0} := by rfl
/-- Definitional unfolding of `grassmannIso`. -/
lemma grassmannIso_def (n : ℕ) : grassmannIso n = {L : Submodule ℂ (Fin n ⊕ Fin n → ℂ) |
    Module.finrank ℂ L = n ∧ ∀ x ∈ L, pseudoHermQuad n x = 0} := by rfl
/-- Membership characterization of `grassmannNeg`. -/
@[simp, grind =] lemma mem_grassmannNeg_iff {n : ℕ} {L : Submodule ℂ (Fin n ⊕ Fin n → ℂ)} :
    L ∈ grassmannNeg n ↔ Module.finrank ℂ L = n ∧ ∀ x ∈ L, x ≠ 0 → pseudoHermQuad n x < 0 := by rfl
/-- Membership characterization of `grassmannNonpos`. -/
@[simp, grind =] lemma mem_grassmannNonpos_iff {n : ℕ} {L : Submodule ℂ (Fin n ⊕ Fin n → ℂ)} :
    L ∈ grassmannNonpos n ↔ Module.finrank ℂ L = n ∧ ∀ x ∈ L, pseudoHermQuad n x ≤ 0 := by rfl
/-- Membership characterization of `grassmannIso`. -/
@[simp, grind =] lemma mem_grassmannIso_iff {n : ℕ} {L : Submodule ℂ (Fin n ⊕ Fin n → ℂ)} :
    L ∈ grassmannIso n ↔ Module.finrank ℂ L = n ∧ ∀ x ∈ L, pseudoHermQuad n x = 0 := by rfl

/-- Row-graph linear map $v \mapsto (v, v z)$ from $\mathbb{C}^n$ into
$\mathbb{C}^n \oplus \mathbb{C}^n$. -/
def rowGraphLinear {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin n ⊕ Fin n → ℂ) where
  toFun v := Sum.elim v (v ᵥ* z)
  map_add' _ _ := by ext (i | i) <;> simp [add_vecMul]
  map_smul' _ _ := by ext (i | i) <;> simp [smul_vecMul]

/-- Row-graph subspace $L[z] = \{(v, v z) \mid v \in \mathbb{C}^n\}$. -/
def rowGraphSubspace {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ) :
    Submodule ℂ (Fin n ⊕ Fin n → ℂ) := LinearMap.range (rowGraphLinear z)
/-- Definitional unfolding of `rowGraphSubspace`. -/
lemma rowGraphSubspace_def {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ) :
    rowGraphSubspace z = LinearMap.range (rowGraphLinear z) := by rfl
/-- Membership characterization of `rowGraphSubspace`. -/
@[simp, grind =] lemma mem_rowGraphSubspace_iff {n : ℕ} {z : Matrix (Fin n) (Fin n) ℂ}
    {x : Fin n ⊕ Fin n → ℂ} :
    x ∈ rowGraphSubspace z ↔ ∃ v : Fin n → ℂ, Sum.elim v (v ᵥ* z) = x := by rfl

/-- `rowGraphSubspace` is injective on `Matrix (Fin n) (Fin n) ℂ`. -/
theorem rowGraphSubspace_injective (n : ℕ) : Function.Injective (@rowGraphSubspace n) := by
  intro z₁ z₂ h; ext i j
  obtain ⟨v, hv⟩ := mem_rowGraphSubspace_iff.mp
    (h ▸ mem_rowGraphSubspace_iff.mpr ⟨Pi.single i 1, rfl⟩)
  have hv_eq : v = Pi.single i (1 : ℂ) := funext fun k ↦ congrFun hv (Sum.inl k)
  simpa [hv_eq, vecMul, dotProduct, Pi.single_apply] using (congrFun hv (Sum.inr j)).symm

/-- Every row-graph subspace `rowGraphSubspace z` has complex dimension `n`. -/
theorem finrank_rowGraphSubspace {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ (rowGraphSubspace z) = n := by
  rw [rowGraphSubspace, LinearMap.finrank_range_of_inj (fun _ _ h ↦ funext fun i ↦
    congrFun h (Sum.inl i)), Module.finrank_fin_fun]

private lemma pseudoHermForm_rowGraph {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℂ) :
    pseudoHermForm n (Sum.elim v (v ᵥ* z)) (Sum.elim w (w ᵥ* z)) =
      -(w ⬝ᵥ ((1 - z * zᴴ) *ᵥ star v)) := by
  have h1 : ∑ i : Fin n, conj (v i) * w i = w ⬝ᵥ star v := by simp [dotProduct, mul_comm]
  have h2 : ∑ i : Fin n, conj ((v ᵥ* z) i) * (w ᵥ* z) i = w ⬝ᵥ ((z * zᴴ) *ᵥ star v) := by
    rw [show ∑ i, conj ((v ᵥ* z) i) * (w ᵥ* z) i = (w ᵥ* z) ⬝ᵥ star (v ᵥ* z) by
      simp [dotProduct, mul_comm], star_vecMul_eq_conjTranspose_mulVec, ← dotProduct_mulVec,
      mulVec_mulVec]
  rw [pseudoHermForm]; simp only [Sum.elim_inr, Sum.elim_inl]
  rw [h1, h2, sub_mulVec, one_mulVec, dotProduct_sub]; ring

private lemma pseudoHermQuad_rowGraph_cast {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    (pseudoHermQuad n (Sum.elim v (v ᵥ* z)) : ℂ) =
      -(star (star v) ⬝ᵥ ((1 - z * zᴴ) *ᵥ star v)) := by
  rw [← pseudoHermForm_self, pseudoHermForm_rowGraph, star_star]

private lemma eq_zero_of_inl_eq_zero_of_quad_le_zero {n : ℕ} {x : Fin n ⊕ Fin n → ℂ}
    (hxl : ∀ i : Fin n, x (Sum.inl i) = 0) (hq : pseudoHermQuad n x ≤ 0) : x = 0 := by
  have hl0 : ∑ i : Fin n, ‖x (Sum.inl i)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hxl i, norm_zero, zero_pow two_ne_zero]
  rw [pseudoHermQuad, hl0, sub_zero] at hq
  ext (i | i)
  · exact hxl i
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ sq_nonneg _).mp (le_antisymm hq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      i (Finset.mem_univ i)))

private lemma exists_rowGraphSubspace_eq_of_mem_grassmannNonpos {n : ℕ}
    {L : Submodule ℂ (Fin n ⊕ Fin n → ℂ)} (hL : L ∈ grassmannNonpos n) :
    ∃ z : Matrix (Fin n) (Fin n) ℂ, rowGraphSubspace z = L := by
  let π₁ : L →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x i ↦ x.1 (Sum.inl i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hπ₁_inj : Function.Injective π₁ := (injective_iff_map_eq_zero _).mpr fun x hx ↦
    Subtype.ext (eq_zero_of_inl_eq_zero_of_quad_le_zero (fun i ↦ congrFun hx i) (hL.2 x.1 x.2))
  let f := LinearEquiv.ofBijective π₁
    ⟨hπ₁_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hL.1, Module.finrank_fin_fun])).mp hπ₁_inj⟩
  let z : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ (f.symm (Pi.single i 1)).1 (Sum.inr j)
  have hvz : ∀ v : Fin n → ℂ, (f.symm v).1 = Sum.elim v (v ᵥ* z) := fun v ↦ by
    have hdec : v = ∑ i : Fin n, v i • Pi.single i (1 : ℂ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    ext (j | j)
    · exact congrFun (f.apply_symm_apply v) j
    · conv_lhs => rw [hdec, map_sum]
      simp [z, vecMul, dotProduct]
  refine ⟨z, le_antisymm (by rintro _ ⟨v, rfl⟩; exact (show rowGraphLinear z v = (f.symm v).1 from
    (hvz v).symm) ▸ (f.symm v).2) fun x hx ↦ ⟨π₁ ⟨x, hx⟩, ?_⟩⟩
  change Sum.elim (π₁ ⟨x, hx⟩) (π₁ ⟨x, hx⟩ ᵥ* z) = x
  rw [← hvz]; exact congrArg Subtype.val (f.symm_apply_apply ⟨x, hx⟩)

private lemma dotProduct_one_sub_mul_conjTranspose_eq_neg_quad {n : ℕ}
    (z : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    star x ⬝ᵥ (1 - z * zᴴ) *ᵥ x = (-(pseudoHermQuad n (Sum.elim (star x) (star x ᵥ* z))) : ℝ) := by
  have hc := pseudoHermQuad_rowGraph_cast z (star x); rw [star_star, star_star] at hc
  rw [Complex.ofReal_neg, hc, neg_neg]

/-- `rowGraphSubspace` maps `closedMatrixBall n` bijectively onto `grassmannNonpos n`. -/
theorem bijOn_rowGraphSubspace_closedMatrixBall (n : ℕ) :
    Set.BijOn rowGraphSubspace (closedMatrixBall n) (grassmannNonpos n) := by
  have hmem : ∀ z : Matrix (Fin n) (Fin n) ℂ,
      z ∈ closedMatrixBall n ↔ rowGraphSubspace z ∈ grassmannNonpos n := fun z ↦ by
    rw [mem_closedMatrixBall_iff_posSemidef_one_sub_mul_conjTranspose_self,
      posSemidef_iff_dotProduct_mulVec, mem_grassmannNonpos_iff]
    refine ⟨fun h ↦ ⟨finrank_rowGraphSubspace z, fun x hx ↦ ?_⟩, fun ⟨_, h⟩ ↦
      ⟨isHermitian_one.sub (isHermitian_mul_conjTranspose_self z), fun x ↦ by
        rw [dotProduct_one_sub_mul_conjTranspose_eq_neg_quad]
        exact RCLike.ofReal_nonneg.mpr (neg_nonneg.mpr (h _ ⟨star x, rfl⟩))⟩⟩
    obtain ⟨v, rfl⟩ := mem_rowGraphSubspace_iff.mp hx
    have h0 := (RCLike.nonneg_iff.mp (h.2 (star v))).1
    have hc := congrArg Complex.re (pseudoHermQuad_rowGraph_cast z v)
    simp only [RCLike.re_to_complex, Complex.ofReal_re, Complex.neg_re] at h0 hc; linarith
  exact ⟨fun z hz ↦ (hmem z).mp hz, (rowGraphSubspace_injective n).injOn, fun L hL ↦
    let ⟨z, hz⟩ := exists_rowGraphSubspace_eq_of_mem_grassmannNonpos hL
    ⟨z, (hmem z).mpr (hz ▸ hL), hz⟩⟩

/-- `rowGraphSubspace` maps `matrixBall n` bijectively onto `grassmannNeg n`. -/
theorem bijOn_rowGraphSubspace_matrixBall (n : ℕ) :
    Set.BijOn rowGraphSubspace (matrixBall n) (grassmannNeg n) := by
  have hmem : ∀ z : Matrix (Fin n) (Fin n) ℂ,
      z ∈ matrixBall n ↔ rowGraphSubspace z ∈ grassmannNeg n := fun z ↦ by
    rw [mem_matrixBall_iff_posDef_one_sub_mul_conjTranspose_self,
      posDef_iff_dotProduct_mulVec, mem_grassmannNeg_iff]
    refine ⟨fun h ↦ ⟨finrank_rowGraphSubspace z, fun x hx hx0 ↦ ?_⟩, fun ⟨_, h⟩ ↦
      ⟨isHermitian_one.sub (isHermitian_mul_conjTranspose_self z), fun x hx0 ↦ by
        rw [dotProduct_one_sub_mul_conjTranspose_eq_neg_quad]
        exact RCLike.ofReal_pos.mpr (neg_pos.mpr (h (Sum.elim (star x) (star x ᵥ* z)) ⟨star x, rfl⟩
          (fun h0 ↦ hx0 <| by ext i; simpa using congrFun h0 (Sum.inl i))))⟩⟩
    obtain ⟨v, rfl⟩ := mem_rowGraphSubspace_iff.mp hx
    have hv0 : star v ≠ 0 := fun hsv ↦ hx0 <| by
      have hv : v = 0 := by simpa using congrArg star hsv
      ext (i | i) <;> simp [hv]
    have h0 := (RCLike.pos_iff.mp (h.2 hv0)).1
    have hc := congrArg Complex.re (pseudoHermQuad_rowGraph_cast z v)
    simp only [RCLike.re_to_complex, Complex.ofReal_re, Complex.neg_re] at h0 hc; linarith
  exact ⟨fun z hz ↦ (hmem z).mp hz, (rowGraphSubspace_injective n).injOn, fun L hL ↦
    let ⟨z, hz⟩ := exists_rowGraphSubspace_eq_of_mem_grassmannNonpos
      ⟨hL.1, fun x hx ↦ if hx0 : x = 0 then by simp [hx0, pseudoHermQuad] else (hL.2 x hx hx0).le⟩
    ⟨z, (hmem z).mpr (hz ▸ hL), hz⟩⟩

/-- `rowGraphSubspace` maps `Matrix.unitaryGroup (Fin n) ℂ` bijectively onto `grassmannIso n`. -/
theorem bijOn_rowGraphSubspace_unitaryGroup (n : ℕ) :
    Set.BijOn rowGraphSubspace (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))
      (grassmannIso n) := by
  have hmem : ∀ z : Matrix (Fin n) (Fin n) ℂ,
      z ∈ Matrix.unitaryGroup (Fin n) ℂ ↔ rowGraphSubspace z ∈ grassmannIso n := fun z ↦ by
    rw [mem_grassmannIso_iff]
    refine ⟨fun hz ↦ ⟨finrank_rowGraphSubspace z, fun x hx ↦ ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
    · obtain ⟨v, rfl⟩ := mem_rowGraphSubspace_iff.mp hx
      have hc := pseudoHermQuad_rowGraph_cast z v
      have hz' : z * zᴴ = 1 := by
        simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hz
      rw [hz', sub_self, zero_mulVec, dotProduct_zero, neg_zero] at hc
      exact Complex.ofReal_eq_zero.mp hc
    · have hH := isHermitian_one.sub (isHermitian_mul_conjTranspose_self z)
      have heig : ∀ i : Fin n, hH.eigenvalues i = 0 := fun i ↦ by
        let v : Fin n → ℂ := (hH.eigenvectorBasis i).ofLp
        have hv : star v ⬝ᵥ (1 - z * zᴴ) *ᵥ v = 0 := by
          rw [dotProduct_one_sub_mul_conjTranspose_eq_neg_quad,
            h (Sum.elim (star v) (star v ᵥ* z)) ⟨star v, rfl⟩, neg_zero, Complex.ofReal_zero]
        rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, Complex.real_smul] at hv
        have hv1 : star v ⬝ᵥ v = 1 := by
          have hsq : ∑ j : Fin n, ‖v j‖ ^ 2 = 1 := by
            rw [← EuclideanSpace.norm_sq_eq, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
          rw [show star v ⬝ᵥ v = ((∑ j : Fin n, ‖v j‖ ^ 2 : ℝ) : ℂ) by
            push_cast; simp [dotProduct, Complex.conj_mul', v], hsq, Complex.ofReal_one]
        rw [hv1, mul_one] at hv; exact Complex.ofReal_eq_zero.mp hv
      have hu1 : z * zᴴ = 1 := (sub_eq_zero.mp <| by
        rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply,
          show diagonal (RCLike.ofReal ∘ hH.eigenvalues : Fin n → ℂ) = 0 by
            ext i j; simp [diagonal_apply, heig], Matrix.mul_zero, Matrix.zero_mul]).symm
      rw [Unitary.mem_iff, star_eq_conjTranspose]; exact ⟨mul_eq_one_comm.mp hu1, hu1⟩
  exact ⟨fun z hz ↦ (hmem z).mp hz, (rowGraphSubspace_injective n).injOn, fun L hL ↦
    let ⟨z, hz⟩ := exists_rowGraphSubspace_eq_of_mem_grassmannNonpos
      ⟨hL.1, fun x hx ↦ (hL.2 x hx).le⟩
    ⟨z, (hmem z).mpr (hz ▸ hL), hz⟩⟩

/-- $\mathrm{U}(n, n)$-equivariance of `rowGraphSubspace` with respect to `linFrac`. -/
theorem map_vecMulLinear_rowGraphSubspace {n : ℕ}
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} {z : Matrix (Fin n) (Fin n) ℂ}
    (hg : g ∈ pseudoUnitarySet n) (hz : z ∈ closedMatrixBall n) :
    (rowGraphSubspace z).map (Matrix.vecMulLinear g) = rowGraphSubspace (linFrac g z) := by
  set P := g.toBlocks₁₁ + z * g.toBlocks₂₁; set Q := g.toBlocks₁₂ + z * g.toBlocks₂₂
  have hP : IsUnit P.det := (isUnit_iff_isUnit_det P).mp (isUnit_linFrac_denom hg hz)
  have hact : ∀ v : Fin n → ℂ, Sum.elim v (v ᵥ* z) ᵥ* g = Sum.elim (v ᵥ* P) (v ᵥ* Q) := fun v ↦ by
    ext (j | j) <;>
      · simp only [vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          P, Q, Matrix.add_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
          mul_add, Finset.sum_add_distrib]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp [toBlocks₂₁, toBlocks₂₂]; ring
  ext x; simp only [Submodule.mem_map, mem_rowGraphSubspace_iff, Matrix.vecMulLinear_apply]
  exact ⟨fun ⟨_, ⟨v, rfl⟩, h⟩ ↦ ⟨v ᵥ* P, by
      rw [← h, hact v, linFrac_def, vecMul_vecMul, ← Matrix.mul_assoc, mul_nonsing_inv P hP,
        Matrix.one_mul]⟩,
    fun ⟨w, h⟩ ↦ ⟨Sum.elim (w ᵥ* P⁻¹) ((w ᵥ* P⁻¹) ᵥ* z), ⟨w ᵥ* P⁻¹, rfl⟩, by
      rw [← h, hact, vecMul_vecMul, nonsing_inv_mul P hP, vecMul_one, vecMul_vecMul, linFrac_def]⟩⟩

end Grassmannian

/-! ### 2. Boundary orbits and boundary components -/
section BoundaryComponents

/-- Predicate stating that `W` is an isotropic subspace for $\mathcal{M}_n$. -/
def IsIsotropicSubspace (n : ℕ) (W : Submodule ℂ (Fin n ⊕ Fin n → ℂ)) : Prop :=
  ∀ x ∈ W, pseudoHermQuad n x = 0
/-- Definitional unfolding of `IsIsotropicSubspace`. -/
lemma isIsotropicSubspace_def (n : ℕ) (W : Submodule ℂ (Fin n ⊕ Fin n → ℂ)) :
    IsIsotropicSubspace n W = (∀ x ∈ W, pseudoHermQuad n x = 0) := by rfl
/-- Characterization of `IsIsotropicSubspace`. -/
@[simp, grind =] lemma isIsotropicSubspace_iff {n : ℕ} {W : Submodule ℂ (Fin n ⊕ Fin n → ℂ)} :
    IsIsotropicSubspace n W ↔ ∀ x ∈ W, pseudoHermQuad n x = 0 := by rfl

/-- Every isotropic subspace of $\mathbb{C}^n \oplus \mathbb{C}^n$ has complex dimension `≤ n`. -/
theorem finrank_le_of_isIsotropicSubspace {n : ℕ} {W : Submodule ℂ (Fin n ⊕ Fin n → ℂ)}
    (hW : IsIsotropicSubspace n W) : Module.finrank ℂ W ≤ n := by
  let π₁ : W →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x i ↦ x.1 (Sum.inl i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective π₁ := (injective_iff_map_eq_zero _).mpr fun x hx ↦
    Subtype.ext (eq_zero_of_inl_eq_zero_of_quad_le_zero (fun i ↦ congrFun hx i) (hW x.1 x.2).le)
  simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hinj

/-- Isotropic kernel $\ker(\mathcal{M}_n|_L) = \{x \in L \mid \forall y \in L,
\mathcal{M}_n(x, y) = 0\}$. -/
def isoKernel (n : ℕ) (L : Submodule ℂ (Fin n ⊕ Fin n → ℂ)) :
    Submodule ℂ (Fin n ⊕ Fin n → ℂ) where
  carrier := {x ∈ L | ∀ y ∈ L, pseudoHermForm n x y = 0}
  add_mem' hx₁ hx₂ := ⟨L.add_mem hx₁.1 hx₂.1, fun y hy ↦ by
    have h1 := hx₁.2 y hy; have h2 := hx₂.2 y hy
    simp only [pseudoHermForm_eq_dotProduct, star_add, mulVec_add, dotProduct_add] at h1 h2 ⊢
    rw [h1, h2, add_zero]⟩
  zero_mem' := ⟨L.zero_mem, fun _ _ ↦ by simp [pseudoHermForm]⟩
  smul_mem' c _ hx := ⟨L.smul_mem c hx.1, fun y hy ↦ by
    have h1 := hx.2 y hy
    simp only [pseudoHermForm_eq_dotProduct, star_smul, mulVec_smul, dotProduct_smul,
      smul_eq_mul] at h1 ⊢
    rw [h1, mul_zero]⟩
/-- Definitional unfolding of `isoKernel`. -/
lemma isoKernel_def (n : ℕ) (L : Submodule ℂ (Fin n ⊕ Fin n → ℂ)) :
    (isoKernel n L : Set (Fin n ⊕ Fin n → ℂ)) = {x ∈ L | ∀ y ∈ L, pseudoHermForm n x y = 0} := by
  rfl
/-- Membership characterization of `isoKernel`. -/
@[simp, grind =] lemma mem_isoKernel_iff {n : ℕ} {L : Submodule ℂ (Fin n ⊕ Fin n → ℂ)}
    {x : Fin n ⊕ Fin n → ℂ} :
    x ∈ isoKernel n L ↔ x ∈ L ∧ ∀ y ∈ L, pseudoHermForm n x y = 0 := by rfl
/-- `isoKernel n L` is contained in `L`. -/
lemma isoKernel_le (n : ℕ) (L : Submodule ℂ (Fin n ⊕ Fin n → ℂ)) : isoKernel n L ≤ L :=
  fun _ hx ↦ hx.1
/-- `isoKernel n L` is always an isotropic subspace. -/
theorem isIsotropicSubspace_isoKernel (n : ℕ) (L : Submodule ℂ (Fin n ⊕ Fin n → ℂ)) :
    IsIsotropicSubspace n (isoKernel n L) := fun x hx ↦
  Complex.ofReal_eq_zero.mp <| by rw [← pseudoHermForm_self]; exact hx.2 x hx.1

/-- On `L ∈ grassmannNonpos n`, `isoKernel n L` coincides with `{x ∈ L | pseudoHermQuad n x = 0}`.
-/
theorem mem_isoKernel_iff_quad_eq_zero {n : ℕ} {L : Submodule ℂ (Fin n ⊕ Fin n → ℂ)}
    (hL : L ∈ grassmannNonpos n) {x : Fin n ⊕ Fin n → ℂ} :
    x ∈ isoKernel n L ↔ x ∈ L ∧ pseudoHermQuad n x = 0 := by
  refine ⟨fun hx ↦ ⟨hx.1, isIsotropicSubspace_isoKernel n L x hx⟩, fun ⟨hxL, hxq⟩ ↦ ⟨hxL, ?_⟩⟩
  intro y hyL; by_contra hne
  set α : ℂ := pseudoHermForm n x y; set q : ℝ := pseudoHermQuad n y
  set t : ℝ := (1 + |q|)⁻¹; let c : ℂ := (t : ℂ) * conj α
  have hle : pseudoHermQuad n (x + c • y) ≤ 0 := hL.2 _ (L.add_mem hxL (L.smul_mem c hyL))
  have hform : pseudoHermForm n (x + c • y) (x + c • y) =
      pseudoHermForm n x x + c * α + conj c * conj α + conj c * c * pseudoHermForm n y y := by
    rw [show conj α = pseudoHermForm n y x from pseudoHermForm_conj n x y]; dsimp only [α]
    simp only [pseudoHermForm_eq_dotProduct, star_add, star_smul, mulVec_add, mulVec_smul,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      RCLike.star_def]
    ring
  have hcα : c * α = ((t * ‖α‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [c]; rw [mul_assoc, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  have hcc : conj c * c = ((t ^ 2 * ‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [show conj c * c = ((t : ℂ) ^ 2) * (conj α * α) by
      simp only [c, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring, Complex.conj_mul']; push_cast; ring
  have hexp := congrArg Complex.re hform
  rw [pseudoHermForm_self, pseudoHermForm_self, pseudoHermForm_self, hxq,
    show conj c * conj α = ((t * ‖α‖ ^ 2 : ℝ) : ℂ) by rw [← map_mul, hcα, Complex.conj_ofReal],
    hcα, hcc, ← Complex.ofReal_mul] at hexp
  simp only [Complex.ofReal_re, Complex.add_re, zero_add] at hexp
  have ht_pos : 0 < t := inv_pos.mpr (by positivity)
  have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have htq : t * |q| < 1 := by
    rw [show t = (1 + |q|)⁻¹ from rfl, inv_mul_lt_iff₀ (by positivity)]; linarith
  have hpos : 0 < t * (2 + t * q) := mul_pos ht_pos (by nlinarith [neg_abs_le q])
  nlinarith

private noncomputable def vecMulEquiv {n : ℕ}
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hg : g ∈ pseudoUnitarySet n) :
    (Fin n ⊕ Fin n → ℂ) ≃ₗ[ℂ] (Fin n ⊕ Fin n → ℂ) :=
  LinearEquiv.ofLinearMap (Matrix.vecMulLinear g) (Matrix.vecMulLinear g⁻¹)
    (LinearMap.ext fun _ ↦ by
      simp [vecMul_vecMul, nonsing_inv_mul g
        ((isUnit_iff_isUnit_det g).mp (isUnit_of_mem_pseudoUnitarySet hg))])
    (LinearMap.ext fun _ ↦ by
      simp [vecMul_vecMul, mul_nonsing_inv g
        ((isUnit_iff_isUnit_det g).mp (isUnit_of_mem_pseudoUnitarySet hg))])

/-- Equivariance of `isoKernel` under `g ∈ pseudoUnitarySet n`. -/
theorem map_vecMulLinear_isoKernel {n : ℕ} {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hg : g ∈ pseudoUnitarySet n) (L : Submodule ℂ (Fin n ⊕ Fin n → ℂ)) :
    (isoKernel n L).map (Matrix.vecMulLinear g) = isoKernel n (L.map (Matrix.vecMulLinear g)) := by
  ext y; simp only [Submodule.mem_map, mem_isoKernel_iff, Matrix.vecMulLinear_apply]
  exact ⟨fun ⟨x, ⟨hxL, hx0⟩, h⟩ ↦ ⟨⟨x, hxL, h⟩, by
      rintro _ ⟨z, hzL, rfl⟩; rw [← h, pseudoHermForm_vecMul hg, hx0 z hzL]⟩,
    fun ⟨⟨x, hxL, h⟩, hy0⟩ ↦ ⟨x, ⟨hxL, fun z hzL ↦ by
      rw [← pseudoHermForm_vecMul hg, h]; exact hy0 _ ⟨z, hzL, rfl⟩⟩, h⟩⟩

/-- Characterization of `isoKernel n (rowGraphSubspace z)` via equality of row norms. -/
theorem mem_isoKernel_rowGraphSubspace_iff {n : ℕ} {z : Matrix (Fin n) (Fin n) ℂ}
    (hz : z ∈ closedMatrixBall n) (v : Fin n → ℂ) :
    Sum.elim v (v ᵥ* z) ∈ isoKernel n (rowGraphSubspace z) ↔
      ∑ i : Fin n, ‖(v ᵥ* z) i‖ ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 := by
  rw [mem_isoKernel_iff_quad_eq_zero ((bijOn_rowGraphSubspace_closedMatrixBall n).mapsTo hz)]
  simp only [mem_rowGraphSubspace_iff, exists_apply_eq_apply, true_and, pseudoHermQuad,
    Sum.elim_inr, Sum.elim_inl, sub_eq_zero]

/-- Characterization of `isoKernel n (rowGraphSubspace z)` via `ker (1 - z * zᴴ)`. -/
theorem mem_isoKernel_rowGraphSubspace_iff_ker_one_sub {n : ℕ} {z : Matrix (Fin n) (Fin n) ℂ}
    (_hz : z ∈ closedMatrixBall n) (v : Fin n → ℂ) :
    Sum.elim v (v ᵥ* z) ∈ isoKernel n (rowGraphSubspace z) ↔
      star v ∈ LinearMap.ker (Matrix.mulVecLin (1 - z * zᴴ)) := by
  rw [mem_isoKernel_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  simp only [mem_rowGraphSubspace_iff, exists_apply_eq_apply, true_and]
  exact ⟨fun h ↦ funext fun i ↦ by
      have hi := h (Sum.elim (Pi.single i 1) (Pi.single i 1 ᵥ* z)) ⟨Pi.single i 1, rfl⟩
      rw [pseudoHermForm_rowGraph, neg_eq_zero] at hi; simpa [dotProduct, Pi.single_apply] using hi,
    fun hv y hy ↦ by
      obtain ⟨w, rfl⟩ := hy; rw [pseudoHermForm_rowGraph, hv, dotProduct_zero, neg_zero]⟩

/-- Characterization of `isoKernel n (rowGraphSubspace z)` via `v ᵥ* (1 - z * zᴴ) = 0`. -/
theorem mem_isoKernel_rowGraphSubspace_iff_vecMul_one_sub {n : ℕ} {z : Matrix (Fin n) (Fin n) ℂ}
    (hz : z ∈ closedMatrixBall n) (v : Fin n → ℂ) :
    Sum.elim v (v ᵥ* z) ∈ isoKernel n (rowGraphSubspace z) ↔ v ᵥ* (1 - z * zᴴ) = 0 := by
  rw [mem_isoKernel_rowGraphSubspace_iff_ker_one_sub hz, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hh := isHermitian_one.sub (isHermitian_mul_conjTranspose_self z)
  exact ⟨fun hv ↦ by
      simpa using congrArg star (show star (v ᵥ* (1 - z * zᴴ)) = 0 by
        rw [star_vecMul_eq_conjTranspose_mulVec, hh.eq, hv]),
    fun hv ↦ by rw [← hh.eq, ← star_vecMul_eq_conjTranspose_mulVec, hv, star_zero]⟩

/-- Index splitting `Fin n ≃ Fin (n - k) ⊕ Fin k` for `k ≤ n`. -/
def boundaryBlockEquiv (n k : ℕ) (hk : k ≤ n) : Fin n ≃ Fin (n - k) ⊕ Fin k :=
  (finCongr (Nat.sub_add_cancel hk).symm).trans finSumFinEquiv.symm

/-- Definitional unfolding of `boundaryBlockEquiv`. -/
lemma boundaryBlockEquiv_def (n k : ℕ) (hk : k ≤ n) :
    boundaryBlockEquiv n k hk =
      (finCongr (Nat.sub_add_cancel hk).symm).trans finSumFinEquiv.symm := by rfl

private def blk {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) (D : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.fromBlocks A 0 0 D).submatrix (boundaryBlockEquiv n k hk) (boundaryBlockEquiv n k hk)

private lemma blk_mul {n k : ℕ} (hk : k ≤ n) (A₁ A₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℂ)
    (D₁ D₂ : Matrix (Fin k) (Fin k) ℂ) : blk hk A₁ D₁ * blk hk A₂ D₂ = blk hk (A₁ * A₂) (D₁ * D₂) :=
  by simp [blk, ← submatrix_mul _ _ _ _ _ (boundaryBlockEquiv n k hk).bijective,
      fromBlocks_multiply]

private lemma blk_conjTranspose {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) (D : Matrix (Fin k) (Fin k) ℂ) :
    (blk hk A D)ᴴ = blk hk Aᴴ Dᴴ := by simp [blk, conjTranspose_submatrix, fromBlocks_conjTranspose]

private lemma blk_add {n k : ℕ} (hk : k ≤ n) (A₁ A₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℂ)
    (D₁ D₂ : Matrix (Fin k) (Fin k) ℂ) : blk hk A₁ D₁ + blk hk A₂ D₂ = blk hk (A₁ + A₂) (D₁ + D₂) :=
  by ext i j; simp only [blk, Matrix.add_apply, submatrix_apply]
     cases boundaryBlockEquiv n k hk i <;> cases boundaryBlockEquiv n k hk j <;> simp

private lemma blk_sub {n k : ℕ} (hk : k ≤ n) (A₁ A₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℂ)
    (D₁ D₂ : Matrix (Fin k) (Fin k) ℂ) : blk hk A₁ D₁ - blk hk A₂ D₂ = blk hk (A₁ - A₂) (D₁ - D₂) :=
  by ext i j; simp only [blk, Matrix.sub_apply, submatrix_apply]
     cases boundaryBlockEquiv n k hk i <;> cases boundaryBlockEquiv n k hk j <;> simp

private lemma blk_one {n k : ℕ} (hk : k ≤ n) :
    blk hk (1 : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) (1 : Matrix (Fin k) (Fin k) ℂ) = 1 := by
  simp [blk, fromBlocks_one, submatrix_one_equiv]

private lemma dotProduct_blk_zero {n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin (n - k)) (Fin (n - k)) ℂ)
    (x : Fin n → ℂ) :
    star x ⬝ᵥ blk hk A 0 *ᵥ x =
      star (fun i ↦ x ((boundaryBlockEquiv n k hk).symm (Sum.inl i))) ⬝ᵥ
        A *ᵥ (fun i ↦ x ((boundaryBlockEquiv n k hk).symm (Sum.inl i))) := by
  let e := boundaryBlockEquiv n k hk
  simp only [blk, dotProduct, mulVec, submatrix_apply, Pi.star_apply]
  rw [← e.symm.sum_comp, Fintype.sum_sum_type]
  have hzero : ∑ j : Fin k, star (x (e.symm (Sum.inr j))) *
      ∑ b : Fin n, Matrix.fromBlocks A (0 : Matrix (Fin (n - k)) (Fin k) ℂ)
        (0 : Matrix (Fin k) (Fin (n - k)) ℂ) (0 : Matrix (Fin k) (Fin k) ℂ)
        (e (e.symm (Sum.inr j))) (e b) * x b = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [e.apply_symm_apply, Finset.sum_eq_zero fun b _ ↦ by cases e b <;> simp, mul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show boundaryBlockEquiv n k hk (e.symm (Sum.inl i)) = Sum.inl i from e.apply_symm_apply _]
  congr 1; rw [← e.symm.sum_comp, Fintype.sum_sum_type]; simp [e]

/-- Canonical block embedding $\mathrm{Mat}(n - k, \mathbb{C}) \hookrightarrow
\mathrm{Mat}(n, \mathbb{C})$ placing `u` in the upper-left block and `1_k` in the lower-right. -/
def canonicalBoundaryEmbed (n k : ℕ) (hk : k ≤ n)
    (u : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.fromBlocks u 0 0 (1 : Matrix (Fin k) (Fin k) ℂ)).submatrix
    (boundaryBlockEquiv n k hk) (boundaryBlockEquiv n k hk)
/-- Definitional unfolding of `canonicalBoundaryEmbed`. -/
lemma canonicalBoundaryEmbed_def (n k : ℕ) (hk : k ≤ n)
    (u : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) : canonicalBoundaryEmbed n k hk u =
    (Matrix.fromBlocks u 0 0 (1 : Matrix (Fin k) (Fin k) ℂ)).submatrix
      (boundaryBlockEquiv n k hk) (boundaryBlockEquiv n k hk) := by rfl
/-- Left-inverse block projection extracting the upper-left `(n - k) × (n - k)` block. -/
def canonicalBoundaryProj (n k : ℕ) (hk : k ≤ n)
    (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n - k)) (Fin (n - k)) ℂ :=
  (M.submatrix (boundaryBlockEquiv n k hk).symm (boundaryBlockEquiv n k hk).symm).toBlocks₁₁
/-- Definitional unfolding of `canonicalBoundaryProj`. -/
lemma canonicalBoundaryProj_def (n k : ℕ) (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℂ) :
    canonicalBoundaryProj n k hk M = (M.submatrix (boundaryBlockEquiv n k hk).symm
      (boundaryBlockEquiv n k hk).symm).toBlocks₁₁ := by rfl
/-- `canonicalBoundaryProj` is left inverse to `canonicalBoundaryEmbed`. -/
@[simp, grind =] lemma canonicalBoundaryProj_canonicalBoundaryEmbed (n k : ℕ) (hk : k ≤ n)
    (u : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) :
    canonicalBoundaryProj n k hk (canonicalBoundaryEmbed n k hk u) = u := by
  ext i j; simp [canonicalBoundaryProj, canonicalBoundaryEmbed]
/-- Canonical representative $\mathrm{diag}(0_{n-k}, 1_k)$ of the $k$-th boundary orbit. -/
def canonicalBoundaryRep (n k : ℕ) (hk : k ≤ n) : Matrix (Fin n) (Fin n) ℂ :=
  canonicalBoundaryEmbed n k hk 0
/-- Definitional unfolding of `canonicalBoundaryRep`. -/
lemma canonicalBoundaryRep_def (n k : ℕ) (hk : k ≤ n) :
    canonicalBoundaryRep n k hk = canonicalBoundaryEmbed n k hk 0 := by rfl

private lemma one_sub_canonicalBoundaryEmbed_mul_conjTranspose {n k : ℕ} (hk : k ≤ n)
    (u : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) :
    1 - canonicalBoundaryEmbed n k hk u * (canonicalBoundaryEmbed n k hk u)ᴴ =
      blk hk (1 - u * uᴴ) 0 := by
  change 1 - blk hk u 1 * (blk hk u 1)ᴴ = blk hk (1 - u * uᴴ) 0
  rw [blk_conjTranspose, blk_mul, conjTranspose_one, mul_one, ← blk_one hk, blk_sub, sub_self]

private lemma l2_opNorm_fromBlocks_zero {p q : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    ‖Matrix.fromBlocks A (0 : Matrix (Fin p) (Fin q) ℂ)
      (0 : Matrix (Fin q) (Fin p) ℂ) (0 : Matrix (Fin q) (Fin q) ℂ)‖ = ‖A‖ := by
  let M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := Matrix.fromBlocks A 0 0 0
  let TM := toEuclideanCLM (n := Fin p ⊕ Fin q) (𝕜 := ℂ) M
  let TA := toEuclideanCLM (n := Fin p) (𝕜 := ℂ) A
  have hnorm : ∀ x : EuclideanSpace ℂ (Fin p ⊕ Fin q),
      ‖TM x‖ = ‖TA (WithLp.toLp 2 (fun i ↦ x (Sum.inl i)))‖ :=
    fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp [TM, TA, M, mulVec, dotProduct, Fintype.sum_sum_type]
  rw [← l2_opNorm_toEuclideanCLM (n := Fin p ⊕ Fin q) (𝕜 := ℂ) M,
    ← l2_opNorm_toEuclideanCLM (n := Fin p) (𝕜 := ℂ) A]
  change ‖TM‖ = ‖TA‖
  refine le_antisymm (TM.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_)
    (TA.opNorm_le_bound (norm_nonneg _) fun x₁ ↦ ?_)
  · have hx₁ : ‖WithLp.toLp 2 (fun i ↦ x (Sum.inl i))‖ ≤ ‖x‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hnorm]; exact (TA.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx₁ (norm_nonneg _))
  · let x : EuclideanSpace ℂ (Fin p ⊕ Fin q) := WithLp.toLp 2 (Sum.elim x₁.ofLp 0)
    have hx : ‖x‖ = ‖x₁‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; simp [x]
    have hnx : ‖TM x‖ = ‖TA x₁‖ := by simpa [x] using hnorm x
    simpa [hnx, hx] using TM.le_opNorm x

/-- `canonicalBoundaryEmbed n k hk` is an isometry. -/
theorem isometry_canonicalBoundaryEmbed (n k : ℕ) (hk : k ≤ n) :
    Isometry (canonicalBoundaryEmbed n k hk) := Isometry.of_dist_eq fun u₁ u₂ ↦ by
  rw [dist_eq_norm, dist_eq_norm, show canonicalBoundaryEmbed n k hk u₁ -
      canonicalBoundaryEmbed n k hk u₂ = blk hk (u₁ - u₂) 0 by
    simpa [canonicalBoundaryEmbed, blk] using blk_sub hk u₁ u₂ 1 1,
    blk, l2_opNorm_submatrix_equiv, l2_opNorm_fromBlocks_zero]

/-- `canonicalBoundaryEmbed n k hk` is a closed topological embedding. -/
theorem isClosedEmbedding_canonicalBoundaryEmbed (n k : ℕ) (hk : k ≤ n) :
    Topology.IsClosedEmbedding (canonicalBoundaryEmbed n k hk) :=
  (isometry_canonicalBoundaryEmbed n k hk).isClosedEmbedding

/-- `canonicalBoundaryEmbed n k hk` is complex differentiable everywhere. -/
theorem differentiable_canonicalBoundaryEmbed (n k : ℕ) (hk : k ≤ n) :
    Differentiable ℂ (canonicalBoundaryEmbed n k hk) := fun u ↦
  differentiableAt_matrix_of_entries fun i j ↦ by
    dsimp only [canonicalBoundaryEmbed, submatrix_apply]
    cases boundaryBlockEquiv n k hk i <;> cases boundaryBlockEquiv n k hk j <;>
      first | simpa only [fromBlocks_apply₁₁] using differentiable_entry _ _ u | simp

/-- `canonicalBoundaryProj n k hk` is complex differentiable everywhere. -/
theorem differentiable_canonicalBoundaryProj (n k : ℕ) (hk : k ≤ n) :
    Differentiable ℂ (canonicalBoundaryProj n k hk) := fun M ↦
  differentiableAt_matrix_of_entries fun i j ↦ differentiable_entry
    ((boundaryBlockEquiv n k hk).symm (Sum.inl i)) ((boundaryBlockEquiv n k hk).symm (Sum.inl j)) M

/-- `canonicalBoundaryEmbed` sends `closedMatrixBall (n - k)` into `closedMatrixBall n`. -/
theorem canonicalBoundaryEmbed_mem_closedMatrixBall {n k : ℕ} (hk : k ≤ n)
    {u : Matrix (Fin (n - k)) (Fin (n - k)) ℂ} (hu : u ∈ closedMatrixBall (n - k)) :
    canonicalBoundaryEmbed n k hk u ∈ closedMatrixBall n := by
  rw [mem_closedMatrixBall_iff_posSemidef_one_sub_mul_conjTranspose_self] at hu ⊢
  rw [one_sub_canonicalBoundaryEmbed_mul_conjTranspose, posSemidef_iff_dotProduct_mulVec]
  exact ⟨by rw [IsHermitian, blk_conjTranspose, conjTranspose_zero,
      (isHermitian_one.sub (isHermitian_mul_conjTranspose_self u)).eq], fun x ↦ by
    rw [dotProduct_blk_zero]; exact (posSemidef_iff_dotProduct_mulVec.mp hu).2 _⟩

/-- `canonicalBoundaryEmbed n k hk u` lies in `closedMatrixBall n` iff
`u ∈ closedMatrixBall (n - k)`. -/
theorem canonicalBoundaryEmbed_mem_closedMatrixBall_iff {n k : ℕ} (hk : k ≤ n)
    {u : Matrix (Fin (n - k)) (Fin (n - k)) ℂ} :
    canonicalBoundaryEmbed n k hk u ∈ closedMatrixBall n ↔ u ∈ closedMatrixBall (n - k) := by
  refine ⟨fun h ↦ ?_, canonicalBoundaryEmbed_mem_closedMatrixBall hk⟩
  rw [mem_closedMatrixBall_iff_posSemidef_one_sub_mul_conjTranspose_self,
    posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_one.sub (isHermitian_mul_conjTranspose_self u), fun x ↦ ?_⟩
  let e := boundaryBlockEquiv n k hk
  let v : Fin n → ℂ := fun i ↦ match e i with | Sum.inl a => x a | Sum.inr _ => 0
  have hpsd := (posSemidef_iff_dotProduct_mulVec.mp
    (mem_closedMatrixBall_iff_posSemidef_one_sub_mul_conjTranspose_self.mp h)).2 v
  rw [one_sub_canonicalBoundaryEmbed_mul_conjTranspose, dotProduct_blk_zero] at hpsd
  simpa [v, e] using hpsd

/-- `canonicalBoundaryEmbed` sends `matrixBall (n - k)` into `closedMatrixBall n`. -/
theorem canonicalBoundaryEmbed_mem_closedMatrixBall_of_mem_matrixBall {n k : ℕ} (hk : k ≤ n)
    {u : Matrix (Fin (n - k)) (Fin (n - k)) ℂ} (hu : u ∈ matrixBall (n - k)) :
    canonicalBoundaryEmbed n k hk u ∈ closedMatrixBall n :=
  canonicalBoundaryEmbed_mem_closedMatrixBall hk (matrixBall_subset_closedMatrixBall (n - k) hu)

/-- `canonicalBoundaryEmbed n k hk u` is unitary iff `u` is unitary. -/
theorem canonicalBoundaryEmbed_mem_unitaryGroup_iff {n k : ℕ} (hk : k ≤ n)
    {u : Matrix (Fin (n - k)) (Fin (n - k)) ℂ} :
    canonicalBoundaryEmbed n k hk u ∈ Matrix.unitaryGroup (Fin n) ℂ ↔
      u ∈ Matrix.unitaryGroup (Fin (n - k)) ℂ := by
  let e := boundaryBlockEquiv n k hk
  have h1_iff : ∀ M : Matrix (Fin (n - k)) (Fin (n - k)) ℂ, blk hk M 1 = 1 ↔ M = 1 := fun M ↦
    ⟨fun h ↦ by
        ext a b
        simpa [blk, Matrix.one_apply, e] using
          congrFun (congrFun h (e.symm (Sum.inl a))) (e.symm (Sum.inl b)),
      fun h ↦ h ▸ blk_one hk⟩
  rw [Unitary.mem_iff, Unitary.mem_iff, star_eq_conjTranspose, star_eq_conjTranspose]
  change (blk hk u 1)ᴴ * blk hk u 1 = 1 ∧ blk hk u 1 * (blk hk u 1)ᴴ = 1 ↔ _
  rw [blk_conjTranspose, blk_mul, blk_mul, conjTranspose_one, mul_one, h1_iff, h1_iff]

/-- Canonical boundary component `canonicalBoundaryEmbed n k hk '' matrixBall (n - k)`. -/
def canonicalBoundaryComponent (n k : ℕ) (hk : k ≤ n) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  canonicalBoundaryEmbed n k hk '' matrixBall (n - k)
/-- Definitional unfolding of `canonicalBoundaryComponent`. -/
lemma canonicalBoundaryComponent_def (n k : ℕ) (hk : k ≤ n) :
    canonicalBoundaryComponent n k hk = canonicalBoundaryEmbed n k hk '' matrixBall (n - k) := by
  rfl
/-- Canonical $k$-dimensional isotropic subspace. -/
def canonicalIsoSubspace (n k : ℕ) (hk : k ≤ n) : Submodule ℂ (Fin n ⊕ Fin n → ℂ) :=
  isoKernel n (rowGraphSubspace (canonicalBoundaryRep n k hk))
/-- Definitional unfolding of `canonicalIsoSubspace`. -/
lemma canonicalIsoSubspace_def (n k : ℕ) (hk : k ≤ n) :
    canonicalIsoSubspace n k hk =
      isoKernel n (rowGraphSubspace (canonicalBoundaryRep n k hk)) := by rfl
/-- The $k$-th boundary orbit $\mathcal{O}_k$. -/
def boundaryOrbit (n k : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {z ∈ closedMatrixBall n | Module.finrank ℂ (isoKernel n (rowGraphSubspace z)) = k}
/-- Definitional unfolding of `boundaryOrbit`. -/
lemma boundaryOrbit_def (n k : ℕ) : boundaryOrbit n k =
    {z ∈ closedMatrixBall n | Module.finrank ℂ (isoKernel n (rowGraphSubspace z)) = k} := by rfl
/-- Membership characterization of `boundaryOrbit`. -/
@[simp, grind =] lemma mem_boundaryOrbit_iff {n k : ℕ} {z : Matrix (Fin n) (Fin n) ℂ} :
    z ∈ boundaryOrbit n k ↔
      z ∈ closedMatrixBall n ∧ Module.finrank ℂ (isoKernel n (rowGraphSubspace z)) = k := by rfl
/-- Boundary component indexed by an isotropic subspace `W`. -/
def boundaryComponent (n : ℕ) (W : Submodule ℂ (Fin n ⊕ Fin n → ℂ)) :
    Set (Matrix (Fin n) (Fin n) ℂ) :=
  {z ∈ closedMatrixBall n | isoKernel n (rowGraphSubspace z) = W}
/-- Definitional unfolding of `boundaryComponent`. -/
lemma boundaryComponent_def (n : ℕ) (W : Submodule ℂ (Fin n ⊕ Fin n → ℂ)) :
    boundaryComponent n W = {z ∈ closedMatrixBall n | isoKernel n (rowGraphSubspace z) = W} := by
  rfl
/-- Membership characterization of `boundaryComponent`. -/
@[simp, grind =] lemma mem_boundaryComponent_iff {n : ℕ} {W : Submodule ℂ (Fin n ⊕ Fin n → ℂ)}
    {z : Matrix (Fin n) (Fin n) ℂ} :
    z ∈ boundaryComponent n W ↔
      z ∈ closedMatrixBall n ∧ isoKernel n (rowGraphSubspace z) = W := by rfl

private lemma vecMul_blk {n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin (n - k)) (Fin (n - k)) ℂ)
    (D : Matrix (Fin k) (Fin k) ℂ) (v : Fin n → ℂ) (i : Fin n) :
    (v ᵥ* blk hk A D) i = match boundaryBlockEquiv n k hk i with
      | Sum.inl a => ((fun b ↦ v ((boundaryBlockEquiv n k hk).symm (Sum.inl b))) ᵥ* A) a
      | Sum.inr b => ((fun c ↦ v ((boundaryBlockEquiv n k hk).symm (Sum.inr c))) ᵥ* D) b := by
  let e := boundaryBlockEquiv n k hk
  simp only [vecMul, dotProduct, blk, submatrix_apply]
  rw [← e.symm.sum_comp, Fintype.sum_sum_type]; cases hi : e i <;> simp [e]

private lemma vecMul_canonicalBoundaryEmbed_eq_self {n k : ℕ} (hk : k ≤ n)
    (u : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) (v : Fin n → ℂ)
    (hv0 : ∀ a : Fin (n - k), v ((boundaryBlockEquiv n k hk).symm (Sum.inl a)) = 0) :
    v ᵥ* canonicalBoundaryEmbed n k hk u = v := by
  let e := boundaryBlockEquiv n k hk
  ext i; change (v ᵥ* blk hk u 1) i = v i; rw [vecMul_blk hk u 1 v i]
  cases hi : e i with
  | inl a =>
    rw [show i = e.symm (Sum.inl a) by rw [← hi, e.symm_apply_apply], hv0 a]
    simpa [vecMul, dotProduct] using Finset.sum_eq_zero fun b _ ↦ by rw [hv0 b, zero_mul]
  | inr b => simp only [vecMul_one]; exact congrArg v (by rw [← hi, e.symm_apply_apply])

private lemma mem_canonicalIsoSubspace_iff {n k : ℕ} (hk : k ≤ n) {x : Fin n ⊕ Fin n → ℂ} :
    x ∈ canonicalIsoSubspace n k hk ↔
      (∀ i : Fin n, x (Sum.inr i) = x (Sum.inl i)) ∧
        ∀ j : Fin (n - k), x (Sum.inl ((boundaryBlockEquiv n k hk).symm (Sum.inl j))) = 0 := by
  let e := boundaryBlockEquiv n k hk
  have hrep : canonicalBoundaryRep n k hk ∈ closedMatrixBall n :=
    canonicalBoundaryEmbed_mem_closedMatrixBall hk (zero_mem_closedMatrixBall (n - k))
  refine ⟨fun hx ↦ ?_, fun ⟨heq, hzero⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := mem_rowGraphSubspace_iff.mp (isoKernel_le n _ hx); rw [← hv] at hx
    have hker := (mem_isoKernel_rowGraphSubspace_iff_vecMul_one_sub hrep v).mp hx
    have hv0 : ∀ j : Fin (n - k), v (e.symm (Sum.inl j)) = 0 := fun j ↦ by
      have hj := congrFun hker (e.symm (Sum.inl j))
      rw [canonicalBoundaryRep, one_sub_canonicalBoundaryEmbed_mul_conjTranspose, zero_mul,
        sub_zero, vecMul_blk hk 1 0 v] at hj; simpa [e, vecMul_one] using hj
    refine ⟨fun i ↦ ?_, fun j ↦ by rw [← hv]; exact hv0 j⟩
    rw [← hv, Sum.elim_inr, Sum.elim_inl, canonicalBoundaryRep_def,
      vecMul_canonicalBoundaryEmbed_eq_self hk 0 v hv0]
  · let v : Fin n → ℂ := fun i ↦ x (Sum.inl i)
    have hv_eq := vecMul_canonicalBoundaryEmbed_eq_self hk 0 v hzero
    have hx_eq : Sum.elim v (v ᵥ* canonicalBoundaryRep n k hk) = x := by
      ext (i | i)
      · rfl
      · rw [Sum.elim_inr, canonicalBoundaryRep_def, hv_eq]; exact (heq i).symm
    rw [canonicalIsoSubspace_def, ← hx_eq, mem_isoKernel_rowGraphSubspace_iff hrep v,
      canonicalBoundaryRep_def, hv_eq]

/-- `canonicalIsoSubspace n k hk` has complex dimension `k`. -/
theorem finrank_canonicalIsoSubspace (n k : ℕ) (hk : k ≤ n) :
    Module.finrank ℂ (canonicalIsoSubspace n k hk) = k := by
  let e := boundaryBlockEquiv n k hk
  let ι : (Fin k → ℂ) →ₗ[ℂ] canonicalIsoSubspace n k hk :=
    { toFun := fun w ↦
        ⟨Sum.elim (fun i ↦ match e i with | Sum.inl _ => 0 | Sum.inr j => w j)
          (fun i ↦ match e i with | Sum.inl _ => 0 | Sum.inr j => w j),
          (mem_canonicalIsoSubspace_iff hk).mpr ⟨fun _ ↦ rfl, fun j ↦ by simp [e]⟩⟩
      map_add' := fun _ _ ↦ by ext (i | i) <;> dsimp <;> cases e i <;> simp
      map_smul' := fun _ _ ↦ by ext (i | i) <;> dsimp <;> cases e i <;> simp }
  have hbij : Function.Bijective ι :=
    ⟨fun _ _ h ↦ funext fun j ↦ by
      simpa [ι, e] using congrFun (congrArg Subtype.val h) (Sum.inl (e.symm (Sum.inr j))),
    fun x ↦ ⟨fun j ↦ x.1 (Sum.inl (e.symm (Sum.inr j))), by
      obtain ⟨heq, hzero⟩ := (mem_canonicalIsoSubspace_iff hk).mp x.2
      have hcoord : ∀ i : Fin n,
          (match e i with
            | Sum.inl _ => (0 : ℂ)
            | Sum.inr j => x.1 (Sum.inl (e.symm (Sum.inr j)))) = x.1 (Sum.inl i) := fun i ↦ by
        cases hi : e i with
        | inl a =>
          rw [show i = e.symm (Sum.inl a) by rw [← hi, e.symm_apply_apply]]; exact (hzero a).symm
        | inr b => exact congrArg (fun r ↦ x.1 (Sum.inl r)) (by rw [← hi, e.symm_apply_apply])
      ext (i | i)
      · exact hcoord i
      · exact (hcoord i).trans (heq i).symm⟩⟩
  rw [← (LinearEquiv.ofBijective ι hbij).finrank_eq, Module.finrank_fin_fun]

/-- The boundary component of `canonicalIsoSubspace n k hk` is `canonicalBoundaryComponent n k hk`.
-/
theorem boundaryComponent_canonicalIsoSubspace (n k : ℕ) (hk : k ≤ n) :
    boundaryComponent n (canonicalIsoSubspace n k hk) = canonicalBoundaryComponent n k hk := by
  let e := boundaryBlockEquiv n k hk
  ext z; simp only [mem_boundaryComponent_iff, canonicalBoundaryComponent, mem_image]
  constructor
  · rintro ⟨hz_cl, hker⟩
    let Z := z.submatrix e.symm e.symm
    have hZ_unit : ∀ j : Fin k, (Pi.single (e.symm (Sum.inr j)) (1 : ℂ)) ᵥ* z =
        Pi.single (e.symm (Sum.inr j)) (1 : ℂ) := fun j ↦ by
      let v : Fin n → ℂ := Pi.single (e.symm (Sum.inr j)) (1 : ℂ)
      have hv_mem : Sum.elim v v ∈ isoKernel n (rowGraphSubspace z) :=
        hker.symm ▸ (mem_canonicalIsoSubspace_iff hk).mpr ⟨fun _ ↦ rfl, fun a ↦ by simp [v, e]⟩
      obtain ⟨w, hw⟩ := mem_rowGraphSubspace_iff.mp (isoKernel_le n _ hv_mem)
      have hw_eq : w = v := funext fun i ↦ congrFun hw (Sum.inl i)
      ext i; have hr := congrFun hw (Sum.inr i); simpa only [Sum.elim_inr, hw_eq] using hr
    have hZ21 : Z.toBlocks₂₁ = 0 := by
      ext j a; simpa [Z, toBlocks₂₁, vecMul, dotProduct, Pi.single_apply, e] using
        congrFun (hZ_unit j) (e.symm (Sum.inl a))
    have hZ22 : Z.toBlocks₂₂ = 1 := by
      ext j j'; simpa [Z, toBlocks₂₂, vecMul, dotProduct, Pi.single_apply, Matrix.one_apply,
        eq_comm] using congrFun (hZ_unit j) (e.symm (Sum.inr j'))
    have hZ12 : Z.toBlocks₁₂ = 0 := by
      have hpsd' := (posSemidef_iff_dotProduct_mulVec.mp
        (mem_closedMatrixBall_iff_posSemidef_one_sub_conjTranspose_mul_self.mp hz_cl)).2
      ext a j
      have hdot := (RCLike.nonneg_iff.mp (hpsd' (Pi.single (e.symm (Sum.inr j)) 1))).1
      have hdot1 : star (Pi.single (e.symm (Sum.inr j)) (1 : ℂ)) ⬝ᵥ
          (1 - zᴴ * z) *ᵥ Pi.single (e.symm (Sum.inr j)) 1 =
          1 - ∑ b : Fin n, conj (z b (e.symm (Sum.inr j))) * z b (e.symm (Sum.inr j)) := by
        simp only [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec,
          vecMul_conjTranspose, star_star]
        simp [dotProduct, vecMul, col_apply, Pi.single_apply, RCLike.star_def]
      rw [RCLike.re_to_complex, hdot1, ← e.symm.sum_comp, Fintype.sum_sum_type, Complex.sub_re,
        Complex.one_re, Complex.add_re, Complex.re_sum, Complex.re_sum] at hdot
      have hs1 : ∑ r : Fin (n - k), (conj (z (e.symm (Sum.inl r)) (e.symm (Sum.inr j))) *
          z (e.symm (Sum.inl r)) (e.symm (Sum.inr j))).re =
          ∑ r : Fin (n - k), ‖Z.toBlocks₁₂ r j‖ ^ 2 := Finset.sum_congr rfl fun r _ ↦ by
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]; rfl
      have hs2 : ∑ b : Fin k, (conj (z (e.symm (Sum.inr b)) (e.symm (Sum.inr j))) *
          z (e.symm (Sum.inr b)) (e.symm (Sum.inr j))).re = 1 := by
        have h22 : ∀ b : Fin k, z (e.symm (Sum.inr b)) (e.symm (Sum.inr j)) =
            if b = j then 1 else 0 := fun b ↦ by
          simpa [Z, toBlocks₂₂, Matrix.one_apply] using congrFun (congrFun hZ22 b) j
        simp [h22, apply_ite Complex.re]
      rw [hs1, hs2] at hdot
      have hsum0 : ∑ r : Fin (n - k), ‖Z.toBlocks₁₂ r j‖ ^ 2 = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun _ _ ↦ sq_nonneg _).mp hsum0 a (Finset.mem_univ a)))
    let u : Matrix (Fin (n - k)) (Fin (n - k)) ℂ := Z.toBlocks₁₁
    have hz_eq : canonicalBoundaryEmbed n k hk u = z := by
      have hZ_eq : Z = Matrix.fromBlocks u 0 0 1 := by
        conv_lhs => rw [← fromBlocks_toBlocks Z]; rw [hZ12, hZ21, hZ22]
      ext i j; simpa [canonicalBoundaryEmbed, Z, e.symm_apply_apply] using
        (congrFun (congrFun hZ_eq (e i)) (e j)).symm
    refine ⟨u, ?_, hz_eq⟩
    rw [mem_matrixBall_iff_posDef_one_sub_mul_conjTranspose_self, posDef_iff_dotProduct_mulVec]
    have hpsd_z := (posSemidef_iff_dotProduct_mulVec.mp
      (mem_closedMatrixBall_iff_posSemidef_one_sub_mul_conjTranspose_self.mp hz_cl)).2
    refine ⟨isHermitian_one.sub (isHermitian_mul_conjTranspose_self u), fun x hx0 ↦ ?_⟩
    let v : Fin n → ℂ := fun i ↦ match e i with | Sum.inl a => x a | Sum.inr _ => 0
    have hdot_eq : star v ⬝ᵥ (1 - z * zᴴ) *ᵥ v = star x ⬝ᵥ (1 - u * uᴴ) *ᵥ x := by
      rw [← hz_eq, one_sub_canonicalBoundaryEmbed_mul_conjTranspose, dotProduct_blk_zero]
      simp [v, e]
    refine lt_of_le_of_ne (hdot_eq ▸ hpsd_z v) fun hzero ↦ hx0 ?_
    have hv_in : Sum.elim (star v) (star v ᵥ* z) ∈ canonicalIsoSubspace n k hk := by
      rw [← hker, mem_isoKernel_iff_quad_eq_zero
        ((bijOn_rowGraphSubspace_closedMatrixBall n).mapsTo hz_cl)]
      exact ⟨⟨star v, rfl⟩, Complex.ofReal_eq_zero.mp <| by
        rw [pseudoHermQuad_rowGraph_cast, star_star, star_star, hdot_eq, ← hzero, neg_zero]⟩
    ext a; simpa [v, e] using ((mem_canonicalIsoSubspace_iff hk).mp hv_in).2 a
  · rintro ⟨u, hu, rfl⟩
    have hz_cl := canonicalBoundaryEmbed_mem_closedMatrixBall_of_mem_matrixBall hk hu
    refine ⟨hz_cl, le_antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨v, hv⟩ := mem_rowGraphSubspace_iff.mp (isoKernel_le n _ hx); rw [← hv] at hx
      have hker := (mem_isoKernel_rowGraphSubspace_iff_vecMul_one_sub hz_cl v).mp hx
      let v₁ : Fin (n - k) → ℂ := fun a ↦ v (e.symm (Sum.inl a))
      have hv₁_ker : v₁ ᵥ* (1 - u * uᴴ) = 0 := by
        ext a; have ha := congrFun hker (e.symm (Sum.inl a))
        rw [one_sub_canonicalBoundaryEmbed_mul_conjTranspose, vecMul_blk hk (1 - u * uᴴ) 0 v] at ha
        simpa [e, v₁] using ha
      have hunit := (isUnit_iff_isUnit_det _).mp
        (mem_matrixBall_iff_posDef_one_sub_mul_conjTranspose_self.mp hu).isUnit
      have hv₁_zero : v₁ = 0 := by
        have h2 := congrArg (· ᵥ* (1 - u * uᴴ)⁻¹) hv₁_ker
        rwa [vecMul_vecMul, mul_nonsing_inv _ hunit, vecMul_one, zero_vecMul] at h2
      have hv0 : ∀ a, v (e.symm (Sum.inl a)) = 0 := fun a ↦ congrFun hv₁_zero a
      rw [← hv]; exact (mem_canonicalIsoSubspace_iff hk).mpr
        ⟨fun i ↦ by simp [vecMul_canonicalBoundaryEmbed_eq_self hk u v hv0], hv0⟩
    · intro x hx
      obtain ⟨heq, hzero⟩ := (mem_canonicalIsoSubspace_iff hk).mp hx
      let v : Fin n → ℂ := fun i ↦ x (Sum.inl i)
      have hv_eq := vecMul_canonicalBoundaryEmbed_eq_self hk u v hzero
      have hx_eq : Sum.elim v (v ᵥ* canonicalBoundaryEmbed n k hk u) = x := by
        ext (i | i)
        · rfl
        · rw [Sum.elim_inr, hv_eq]; exact (heq i).symm
      rw [← hx_eq, mem_isoKernel_rowGraphSubspace_iff hz_cl v, hv_eq]

/-- Boundary orbits `boundaryOrbit n k` are pairwise disjoint. -/
theorem pairwiseDisjoint_boundaryOrbit (n : ℕ) : Pairwise (Disjoint on boundaryOrbit n) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ hne (hz₁.2.symm.trans hz₂.2)

/-- Boundary components `boundaryComponent n W` are pairwise disjoint. -/
theorem pairwiseDisjoint_boundaryComponent (n : ℕ) :
    Pairwise (Disjoint on boundaryComponent n) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ hne (hz₁.2.symm.trans hz₂.2)

/-- The top boundary orbit `boundaryOrbit n n` is the unitary group $\mathrm{U}(n)$. -/
theorem boundaryOrbit_self_eq_unitaryGroup (n : ℕ) :
    boundaryOrbit n n = (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  ext z; simp only [mem_boundaryOrbit_iff]; constructor
  · rintro ⟨_, hdim⟩
    have heq := Submodule.eq_of_le_of_finrank_eq (isoKernel_le n (rowGraphSubspace z))
      (hdim.trans (finrank_rowGraphSubspace z).symm)
    obtain ⟨u, hu, heq'⟩ := (bijOn_rowGraphSubspace_unitaryGroup n).surjOn
      ⟨finrank_rowGraphSubspace z, fun x hx ↦ isIsotropicSubspace_isoKernel n _ x (heq.symm ▸ hx)⟩
    exact (rowGraphSubspace_injective n heq') ▸ hu
  · intro hu
    have hz_cl := unitaryGroup_subset_closedMatrixBall n hu
    refine ⟨hz_cl, ?_⟩
    have hiso := (bijOn_rowGraphSubspace_unitaryGroup n).mapsTo hu
    have heq : isoKernel n (rowGraphSubspace z) = rowGraphSubspace z :=
      le_antisymm (isoKernel_le n _) fun x hx ↦
        (mem_isoKernel_iff_quad_eq_zero
          ((bijOn_rowGraphSubspace_closedMatrixBall n).mapsTo hz_cl)).mpr ⟨hx, hiso.2 x hx⟩
    rw [heq, finrank_rowGraphSubspace]

/-- Orbit decomposition $\partial \mathrm{B}_n = \bigsqcup_{k=1}^n \mathcal{O}_k$. -/
theorem matrixBallBoundary_eq_biUnion_boundaryOrbit (n : ℕ) :
    matrixBallBoundary n = ⋃ k ∈ Finset.Icc 1 n, boundaryOrbit n k := by
  ext z; simp only [mem_matrixBallBoundary_iff, mem_iUnion, Finset.mem_Icc, mem_boundaryOrbit_iff]
  constructor
  · intro h1
    have hz_cl : z ∈ closedMatrixBall n := mem_closedMatrixBall_iff.mpr h1.le
    refine ⟨Module.finrank ℂ (isoKernel n (rowGraphSubspace z)), ⟨?_,
      finrank_le_of_isIsotropicSubspace (isIsotropicSubspace_isoKernel n _)⟩, hz_cl, rfl⟩
    by_contra hlt
    have hbot : isoKernel n (rowGraphSubspace z) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hneg : rowGraphSubspace z ∈ grassmannNeg n :=
      ⟨finrank_rowGraphSubspace z, fun x hx hx0 ↦ lt_of_le_of_ne
        (((bijOn_rowGraphSubspace_closedMatrixBall n).mapsTo hz_cl).2 x hx) fun hq0 ↦ hx0 <| by
          have hm := (mem_isoKernel_iff_quad_eq_zero
            ((bijOn_rowGraphSubspace_closedMatrixBall n).mapsTo hz_cl)).mpr ⟨hx, hq0⟩
          rwa [hbot, Submodule.mem_bot] at hm⟩
    obtain ⟨w, hw, heq⟩ := (bijOn_rowGraphSubspace_matrixBall n).surjOn hneg
    exact (mem_matrixBall_iff.mp ((rowGraphSubspace_injective n heq) ▸ hw)).ne h1
  · rintro ⟨k, ⟨hk1, _⟩, hz_cl, hdim⟩
    refine le_antisymm (mem_closedMatrixBall_iff.mp hz_cl) ?_; by_contra hlt
    have hneg := (bijOn_rowGraphSubspace_matrixBall n).mapsTo
      (mem_matrixBall_iff.mpr (lt_of_not_ge hlt))
    have hbot : isoKernel n (rowGraphSubspace z) = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
      by_contra hx0; exact (hneg.2 x hx.1 hx0).ne (isIsotropicSubspace_isoKernel n _ x hx)
    rw [hbot, finrank_bot] at hdim; omega

/-- Partition of `matrixBallBoundary n` into pairwise disjoint boundary components. -/
theorem matrixBallBoundary_eq_biUnion_boundaryComponent (n : ℕ) :
    matrixBallBoundary n =
      ⋃ W ∈ {W : Submodule ℂ (Fin n ⊕ Fin n → ℂ) |
        IsIsotropicSubspace n W ∧ 0 < Module.finrank ℂ W}, boundaryComponent n W := by
  rw [matrixBallBoundary_eq_biUnion_boundaryOrbit]; ext z
  simp only [mem_iUnion, Finset.mem_Icc, mem_boundaryOrbit_iff, mem_ofPred_eq,
    mem_boundaryComponent_iff]
  exact ⟨fun ⟨_, ⟨hk1, _⟩, hz_cl, hdim⟩ ↦
      ⟨isoKernel n (rowGraphSubspace z), ⟨isIsotropicSubspace_isoKernel n _, by omega⟩, hz_cl, rfl⟩,
    fun ⟨_, ⟨hW_iso, hW_pos⟩, hz_cl, rfl⟩ ↦
      ⟨Module.finrank ℂ (isoKernel n (rowGraphSubspace z)),
        ⟨hW_pos, finrank_le_of_isIsotropicSubspace hW_iso⟩, hz_cl, rfl⟩⟩

private lemma exists_unitary_sending_orthonormal {n k : ℕ} (hk : k ≤ n)
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hdim : Module.finrank ℂ S = k)
    (b : OrthonormalBasis (Fin k) ℂ S) :
    ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ,
      ∀ j : Fin k, (b j : EuclideanSpace ℂ (Fin n)).ofLp ᵥ* U =
        Pi.single ((boundaryBlockEquiv n k hk).symm (Sum.inr j)) 1 := by
  let e := boundaryBlockEquiv n k hk
  have hdimO : Module.finrank ℂ (Sᗮ : Submodule ℂ (EuclideanSpace ℂ (Fin n))) = n - k := by
    have h := Submodule.finrank_add_finrank_orthogonal S
    rw [hdim, finrank_euclideanSpace_fin] at h; omega
  let bO : OrthonormalBasis (Fin (n - k)) ℂ (Sᗮ : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :=
    (stdOrthonormalBasis ℂ (Sᗮ : Submodule ℂ (EuclideanSpace ℂ (Fin n)))).reindex (finCongr hdimO)
  let B : Fin n → EuclideanSpace ℂ (Fin n) := fun a ↦
    match e a with | Sum.inl i => (bO i).1 | Sum.inr j => (b j).1
  have hB : ∀ a a' : Fin n, ⟪B a, B a'⟫_ℂ = if a = a' then 1 else 0 := fun a a' ↦ by
    by_cases h : a = a'
    · subst h; simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, B]
      cases e a with
      | inl i => rw [show ‖(bO i : EuclideanSpace ℂ (Fin n))‖ = ‖bO i‖ from rfl, bO.orthonormal.1 i]
                 norm_num
      | inr j => rw [show ‖(b j : EuclideanSpace ℂ (Fin n))‖ = ‖b j‖ from rfl, b.orthonormal.1 j]
                 norm_num
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]; dsimp only [B]
      cases ha : e a <;> cases ha' : e a'
      · exact bO.orthonormal.2 fun hi ↦ h (e.injective (by rw [ha, ha', hi]))
      · exact inner_eq_zero_symm.mp ((bO _).2 (b _).1 (b _).2)
      · exact (bO _).2 (b _).1 (b _).2
      · exact b.orthonormal.2 fun hj ↦ h (e.injective (by rw [ha, ha', hj]))
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r a ↦ conj (B a r)
  have hmul : Uᴴ * U = 1 := by
    ext a a'; simp only [U, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Matrix.one_apply]
    have h := (hB a' a).symm; simp only [PiLp.inner_apply, RCLike.inner_apply, eq_comm] at h
    simpa only [mul_comm] using h.symm
  refine ⟨U, Unitary.mem_iff.mpr ⟨star_eq_conjTranspose U ▸ hmul,
    star_eq_conjTranspose U ▸ mul_eq_one_comm.mp hmul⟩, fun j ↦ ?_⟩
  ext a
  rw [show ((b j : EuclideanSpace ℂ (Fin n)).ofLp ᵥ* U) a = ⟪B a, B (e.symm (Sum.inr j))⟫_ℂ by
    simp [U, B, e, vecMul, dotProduct, PiLp.inner_apply, RCLike.inner_apply],
    hB, Pi.single_apply, eq_comm]

/-- **Canonical reduction of boundary components**: for any isotropic subspace `W` of dimension
`k ≤ n`, there exist `U₁, U₂ ∈ U(n)` such that `g = fromBlocks U₁ 0 0 U₂ ∈ U(n, n)` maps `W` onto
`canonicalIsoSubspace n k hk` and `boundaryComponent n W` onto `canonicalBoundaryComponent n k hk`.
-/
theorem exists_unitary_fromBlocks_reduce_boundaryComponent {n : ℕ}
    {W : Submodule ℂ (Fin n ⊕ Fin n → ℂ)} (hW : IsIsotropicSubspace n W) :
    ∃ U₁ ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ U₂ ∈ Matrix.unitaryGroup (Fin n) ℂ,
      let g := Matrix.fromBlocks U₁ 0 0 U₂
      let k := Module.finrank ℂ W
      let hk := finrank_le_of_isIsotropicSubspace hW
      g ∈ pseudoUnitarySet n ∧
        W.map (Matrix.vecMulLinear g) = canonicalIsoSubspace n k hk ∧
        linFrac g '' boundaryComponent n W = canonicalBoundaryComponent n k hk ∧
        ∀ z, z ∈ boundaryComponent n W ↔
          ∃ u ∈ matrixBall (n - k), linFrac g z = canonicalBoundaryEmbed n k hk u := by
  classical
  set k := Module.finrank ℂ W; have hk : k ≤ n := finrank_le_of_isIsotropicSubspace hW
  let e := boundaryBlockEquiv n k hk
  let π₁ : (Fin n ⊕ Fin n → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x (Sum.inl i))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let π₂ : (Fin n ⊕ Fin n → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x (Sum.inr i))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hnorm_eq : ∀ x ∈ W, ‖π₂ x‖ = ‖π₁ x‖ := fun x hx ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; exact sub_eq_zero.mp (hW x hx)
  have hπ₁_inj : Function.Injective (π₁.domRestrict W) := (injective_iff_map_eq_zero _).mpr
    fun x hx ↦ by
      have h2' : π₂ x.1 = 0 := norm_eq_zero.mp (by rw [hnorm_eq x.1 x.2, show π₁ x.1 = 0 from hx,
        norm_zero])
      ext (i | i) <;> [exact congrFun (congrArg WithLp.ofLp hx) i;
        exact congrFun (congrArg WithLp.ofLp h2') i]
  have hπ₂_inj : Function.Injective (π₂.domRestrict W) := (injective_iff_map_eq_zero _).mpr
    fun x hx ↦ by
      have h1' : π₁ x.1 = 0 := norm_eq_zero.mp (by rw [← hnorm_eq x.1 x.2, show π₂ x.1 = 0 from hx,
        norm_zero])
      ext (i | i) <;> [exact congrFun (congrArg WithLp.ofLp h1') i;
        exact congrFun (congrArg WithLp.ofLp hx) i]
  let W₁ := W.map π₁; let W₂ := W.map π₂
  have hdimW₁ : Module.finrank ℂ W₁ = k := by
    rw [show W₁ = LinearMap.range (π₁.domRestrict W) by ext; simp [W₁],
      LinearMap.finrank_range_of_inj hπ₁_inj]
  have hdimW₂ : Module.finrank ℂ W₂ = k := by
    rw [show W₂ = LinearMap.range (π₂.domRestrict W) by ext; simp [W₂],
      LinearMap.finrank_range_of_inj hπ₂_inj]
  let e₁ : W ≃ₗ[ℂ] W₁ := (LinearEquiv.ofInjective (π₁.domRestrict W) hπ₁_inj).trans
    (LinearEquiv.ofEq _ _ (by ext; simp [W₁]))
  let e₂ : W ≃ₗ[ℂ] W₂ := (LinearEquiv.ofInjective (π₂.domRestrict W) hπ₂_inj).trans
    (LinearEquiv.ofEq _ _ (by ext; simp [W₂]))
  let iso : W₁ ≃ₗᵢ[ℂ] W₂ :=
    { toLinearEquiv := e₁.symm.trans e₂
      norm_map' := fun v ↦ by
        change ‖π₂ (e₁.symm v).1‖ = ‖v.1‖; rw [hnorm_eq _ (e₁.symm v).2]
        exact congrArg norm (congrArg Subtype.val (e₁.apply_symm_apply v)) }
  let bW₁ : OrthonormalBasis (Fin k) ℂ W₁ := (stdOrthonormalBasis ℂ W₁).reindex (finCongr hdimW₁)
  let bW₂ : OrthonormalBasis (Fin k) ℂ W₂ := bW₁.map iso
  obtain ⟨U₁, hU₁, hU₁_act⟩ := exists_unitary_sending_orthonormal hk W₁ hdimW₁ bW₁
  obtain ⟨U₂, hU₂, hU₂_act⟩ := exists_unitary_sending_orthonormal hk W₂ hdimW₂ bW₂
  let g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks U₁ 0 0 U₂
  have hg : g ∈ pseudoUnitarySet n := fromBlocks_mem_pseudoUnitarySet hU₁ hU₂
  have hW_map : W.map (Matrix.vecMulLinear g) = canonicalIsoSubspace n k hk := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ <| by
      rw [show W.map (Matrix.vecMulLinear g) = W.map (vecMulEquiv hg).toLinearMap from rfl,
        (vecMulEquiv hg).finrank_map_eq, finrank_canonicalIsoSubspace]
    rintro _ ⟨x, hxW, rfl⟩
    have hact : x ᵥ* g = Sum.elim ((π₁ x).ofLp ᵥ* U₁) ((π₂ x).ofLp ᵥ* U₂) := by
      ext (a | a) <;> (simp [g, vecMul, dotProduct, Fintype.sum_sum_type]; rfl)
    let w₁ : W₁ := e₁ ⟨x, hxW⟩
    have hdecomp := (bW₁.sum_repr' w₁).symm
    have hu1 : (π₁ x).ofLp ᵥ* U₁ =
        ∑ j : Fin k, ⟪bW₁ j, w₁⟫_ℂ • Pi.single (e.symm (Sum.inr j)) (1 : ℂ) := by
      have h1 : (π₁ x).ofLp =
          ∑ j : Fin k, ⟪bW₁ j, w₁⟫_ℂ • (bW₁ j : EuclideanSpace ℂ (Fin n)).ofLp := by
        simpa [w₁, e₁] using congrArg (fun z : W₁ ↦ z.1.ofLp) hdecomp
      rw [h1, sum_vecMul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_vecMul, hU₁_act j]
    have hu2 : (π₂ x).ofLp ᵥ* U₂ =
        ∑ j : Fin k, ⟪bW₁ j, w₁⟫_ℂ • Pi.single (e.symm (Sum.inr j)) (1 : ℂ) := by
      have h2 : (π₂ x).ofLp =
          ∑ j : Fin k, ⟪bW₁ j, w₁⟫_ℂ • (bW₂ j : EuclideanSpace ℂ (Fin n)).ofLp := by
        have hv := congrArg (fun z : W₁ ↦ (iso z).1.ofLp) hdecomp
        have hw : (iso w₁).1 = π₂ x := by
          change (e₂ (e₁.symm (e₁ ⟨x, hxW⟩))).1 = π₂ x; simp [e₂]
        simpa [hw, map_sum, map_smul, bW₂] using hv
      rw [h2, sum_vecMul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_vecMul, hU₂_act j]
    rw [Matrix.vecMulLinear_apply, hact, hu1, hu2, mem_canonicalIsoSubspace_iff hk]
    refine ⟨fun _ ↦ rfl, fun i ↦ ?_⟩
    simp only [Sum.elim_inl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (e.symm.injective h) Sum.inl_ne_inr, mul_zero]
  have hiff : ∀ z : Matrix (Fin n) (Fin n) ℂ, z ∈ boundaryComponent n W ↔
      ∃ u ∈ matrixBall (n - k), linFrac g z = canonicalBoundaryEmbed n k hk u := fun z ↦ by
    have hcomp : z ∈ boundaryComponent n W ↔
        linFrac g z ∈ boundaryComponent n (canonicalIsoSubspace n k hk) := by
      simp only [mem_boundaryComponent_iff]; refine ⟨fun ⟨hz_cl, hker⟩ ↦
        ⟨linFrac_mem_closedMatrixBall hg hz_cl, by
          rw [← map_vecMulLinear_rowGraphSubspace hg hz_cl, ← map_vecMulLinear_isoKernel hg,
            hker, hW_map]⟩, fun ⟨hgz_cl, hker⟩ ↦ ?_⟩
      have hz_cl : z ∈ closedMatrixBall n := by
        have hg_lin : linFrac g z = U₁⁻¹ * z * U₂ := by rw [linFrac_def]; simp [g, Matrix.mul_assoc]
        have hU₁inv : U₁⁻¹ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
          rw [inv_eq_right_inv (Unitary.mul_star_self_of_mem hU₁)]; exact Unitary.star_mem hU₁
        rw [mem_closedMatrixBall_iff, ← l2_opNorm_unitary_mul hU₁inv z,
          ← l2_opNorm_mul_unitary _ hU₂, ← hg_lin]
        exact mem_closedMatrixBall_iff.mp hgz_cl
      refine ⟨hz_cl, (Submodule.map_injective_of_injective (vecMulEquiv hg).injective) ?_⟩
      change (isoKernel n (rowGraphSubspace z)).map (Matrix.vecMulLinear g) =
        W.map (Matrix.vecMulLinear g)
      rw [map_vecMulLinear_isoKernel hg, map_vecMulLinear_rowGraphSubspace hg hz_cl, hker, hW_map]
    rw [hcomp, boundaryComponent_canonicalIsoSubspace, canonicalBoundaryComponent, mem_image]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ ⟨u, hu, heq.symm⟩, fun ⟨u, hu, heq⟩ ↦ ⟨u, hu, heq.symm⟩⟩
  refine ⟨U₁, hU₁, U₂, hU₂, hg, hW_map, ?_, hiff⟩
  ext w; simp only [mem_image, canonicalBoundaryComponent]; constructor
  · rintro ⟨z, hz, rfl⟩; obtain ⟨u, hu, heq⟩ := (hiff z).mp hz; exact ⟨u, hu, heq.symm⟩
  · rintro ⟨u, hu, rfl⟩
    have hw := canonicalBoundaryEmbed_mem_closedMatrixBall_of_mem_matrixBall hk hu
    exact ⟨linFrac g⁻¹ (canonicalBoundaryEmbed n k hk u),
      (hiff _).mpr ⟨u, hu, linFrac_apply_inv hg hw⟩, linFrac_apply_inv hg hw⟩

/-- **Transitivity of $\mathrm{U}(n, n)$ on boundary orbits $\mathcal{O}_k$**. -/
theorem mem_boundaryOrbit_iff_exists_linFrac_canonicalBoundaryRep {n k : ℕ} (hk : k ≤ n)
    {z : Matrix (Fin n) (Fin n) ℂ} (hz : z ∈ closedMatrixBall n) :
    z ∈ boundaryOrbit n k ↔
      ∃ g ∈ pseudoUnitarySet n, linFrac g (canonicalBoundaryRep n k hk) = z := by
  have hrep_cl : canonicalBoundaryRep n k hk ∈ closedMatrixBall n :=
    canonicalBoundaryEmbed_mem_closedMatrixBall hk (zero_mem_closedMatrixBall (n - k))
  constructor
  · intro hz_orb
    set W := isoKernel n (rowGraphSubspace z); have hW_dim : Module.finrank ℂ W = k := hz_orb.2
    obtain ⟨U₁, _, U₂, _, hg₁, -, -, hiff⟩ :=
      exists_unitary_fromBlocks_reduce_boundaryComponent (isIsotropicSubspace_isoKernel n _)
    set g₁ := Matrix.fromBlocks U₁ 0 0 U₂
    obtain ⟨u', hu', hgz'⟩ := (hiff z).mp ⟨hz, rfl⟩
    let u : Matrix (Fin (n - k)) (Fin (n - k)) ℂ :=
      u'.submatrix (finCongr (by omega : n - k = n - Module.finrank ℂ W))
        (finCongr (by omega : n - k = n - Module.finrank ℂ W))
    have hu : u ∈ matrixBall (n - k) := by
      rw [mem_matrixBall_iff, l2_opNorm_submatrix_equiv]; exact mem_matrixBall_iff.mp hu'
    have hgz : linFrac g₁ z = canonicalBoundaryEmbed n k hk u := by
      rw [hgz']; subst hW_dim; ext i j; rfl
    obtain ⟨h, hh_mem, hh0⟩ := exists_mem_pseudoUnitarySet_linFrac_zero_eq hu
    let htilde : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
      Matrix.fromBlocks (blk hk h.toBlocks₁₁ 1) (blk hk h.toBlocks₁₂ 0)
        (blk hk h.toBlocks₂₁ 0) (blk hk h.toBlocks₂₂ 1)
    have hhtilde_mem : htilde ∈ pseudoUnitarySet n := by
      rw [mem_pseudoUnitarySet_iff, pseudoUnitaryJ_def]
      simp only [htilde, fromBlocks_conjTranspose, fromBlocks_multiply, blk_conjTranspose,
        blk_mul, conjTranspose_one, conjTranspose_zero, mul_neg, neg_mul, mul_one, mul_zero,
        add_zero, zero_add]
      have h11 := toBlocks₁₁_mul_conjTranspose_sub_toBlocks₁₂_mul_conjTranspose hh_mem
      have h22 := toBlocks₂₂_mul_conjTranspose_sub_toBlocks₂₁_mul_conjTranspose hh_mem
      have h12 := toBlocks₁₁_mul_toBlocks₂₁_conjTranspose hh_mem
      have h21 : h.toBlocks₂₁ * h.toBlocks₁₁ᴴ = h.toBlocks₂₂ * h.toBlocks₁₂ᴴ := by
        simpa [conjTranspose_mul] using congrArg conjTranspose h12
      rw [show -(blk hk (h.toBlocks₁₁ * h.toBlocks₁₁ᴴ) 1) +
            blk hk (h.toBlocks₁₂ * h.toBlocks₁₂ᴴ) 0 = -1 by
            rw [neg_add_eq_sub, ← neg_sub, blk_sub, h11, sub_zero, blk_one hk],
          show -(blk hk (h.toBlocks₁₁ * h.toBlocks₂₁ᴴ) 0) +
            blk hk (h.toBlocks₁₂ * h.toBlocks₂₂ᴴ) 0 = 0 by rw [h12, neg_add_cancel],
          show -(blk hk (h.toBlocks₂₁ * h.toBlocks₁₁ᴴ) 0) +
            blk hk (h.toBlocks₂₂ * h.toBlocks₁₂ᴴ) 0 = 0 by rw [h21, neg_add_cancel],
          show -(blk hk (h.toBlocks₂₁ * h.toBlocks₂₁ᴴ) 0) +
            blk hk (h.toBlocks₂₂ * h.toBlocks₂₂ᴴ) 1 = 1 by
            rw [neg_add_eq_sub, blk_sub, h22, sub_zero, blk_one hk]]
    have hhtilde_act : linFrac htilde (canonicalBoundaryRep n k hk) =
        canonicalBoundaryEmbed n k hk u := by
      have hA_det := (isUnit_iff_isUnit_det _).mp (isUnit_toBlocks₁₁_of_mem_pseudoUnitarySet hh_mem)
      have hinv : (blk hk h.toBlocks₁₁ 1)⁻¹ = blk hk h.toBlocks₁₁⁻¹ 1 := inv_eq_right_inv <| by
        rw [blk_mul, mul_nonsing_inv _ hA_det, Matrix.mul_one, blk_one hk]
      have hu_eq : h.toBlocks₁₁⁻¹ * h.toBlocks₁₂ = u := by rw [linFrac_def] at hh0; simpa using hh0
      rw [linFrac_def]; change (htilde.toBlocks₁₁ + blk hk 0 1 * htilde.toBlocks₂₁)⁻¹ *
        (htilde.toBlocks₁₂ + blk hk 0 1 * htilde.toBlocks₂₂) = blk hk u 1
      simp only [htilde, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂, blk_mul, zero_mul, Matrix.mul_zero, blk_add, add_zero, zero_add,
        hinv, mul_one, hu_eq]
    refine ⟨htilde * g₁⁻¹, mul_mem_pseudoUnitarySet hhtilde_mem (inv_mem_pseudoUnitarySet hg₁), ?_⟩
    rw [linFrac_mul hhtilde_mem (inv_mem_pseudoUnitarySet hg₁) hrep_cl,
      hhtilde_act, ← hgz, linFrac_inv_apply hg₁ hz]
  · rintro ⟨g, hg, rfl⟩
    refine ⟨linFrac_mem_closedMatrixBall hg hrep_cl, ?_⟩
    rw [← map_vecMulLinear_rowGraphSubspace hg hrep_cl, ← map_vecMulLinear_isoKernel hg,
      show (isoKernel n (rowGraphSubspace (canonicalBoundaryRep n k hk))).map
        (Matrix.vecMulLinear g) = (canonicalIsoSubspace n k hk).map (vecMulEquiv hg).toLinearMap
        from rfl, (vecMulEquiv hg).finrank_map_eq, finrank_canonicalIsoSubspace]

/-- **Biholomorphic chart on a boundary component** from `matrixBall (n - k)` onto
`boundaryComponent n W`. -/
theorem isBiholomorphicOn_boundaryComponent_chart {n k : ℕ} (hk : k ≤ n)
    {W : Submodule ℂ (Fin n ⊕ Fin n → ℂ)}
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hg : g ∈ pseudoUnitarySet n)
    (hred : linFrac g '' boundaryComponent n W = canonicalBoundaryComponent n k hk) :
    Complex.IsBiholomorphicOn (fun u ↦ linFrac g⁻¹ (canonicalBoundaryEmbed n k hk u))
      (matrixBall (n - k)) (boundaryComponent n W) := by
  refine Complex.IsBiholomorphicOn.of_inv
    (fun u hu ↦ ((differentiableAt_linFrac (inv_mem_pseudoUnitarySet hg)
      (canonicalBoundaryEmbed_mem_closedMatrixBall_of_mem_matrixBall hk hu)).comp u
        (differentiable_canonicalBoundaryEmbed n k hk u)).differentiableWithinAt)
    (fun z hzW ↦ ((differentiable_canonicalBoundaryProj n k hk (linFrac g z)).comp z
      (differentiableAt_linFrac hg hzW.1)).differentiableWithinAt)
    (fun u hu ↦ by
      obtain ⟨z, hzW, hgz⟩ : canonicalBoundaryEmbed n k hk u ∈ linFrac g '' boundaryComponent n W :=
        hred.symm ▸ ⟨u, hu, rfl⟩
      simpa only [← hgz, linFrac_inv_apply hg hzW.1] using hzW)
    (fun z hzW ↦ by
      obtain ⟨u, hu, hgz⟩ : linFrac g z ∈ canonicalBoundaryComponent n k hk :=
        hred ▸ ⟨z, hzW, rfl⟩
      simpa only [Function.comp_apply, ← hgz,
        canonicalBoundaryProj_canonicalBoundaryEmbed] using hu)
    (fun u hu ↦ by
      simp [linFrac_apply_inv hg
        (canonicalBoundaryEmbed_mem_closedMatrixBall_of_mem_matrixBall hk hu)])
    (fun z hzW ↦ by
      obtain ⟨u, _, hgz⟩ : linFrac g z ∈ canonicalBoundaryComponent n k hk :=
        hred ▸ ⟨z, hzW, rfl⟩
      simp only [Function.comp_apply]
      rw [← hgz, canonicalBoundaryProj_canonicalBoundaryEmbed, hgz, linFrac_inv_apply hg hzW.1])

/-- Closure of a boundary component equals the image of `closedMatrixBall (n - k)` under the
boundary chart. -/
theorem closure_boundaryComponent_eq_image {n k : ℕ} (hk : k ≤ n)
    {W : Submodule ℂ (Fin n ⊕ Fin n → ℂ)}
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hg : g ∈ pseudoUnitarySet n)
    (hred : linFrac g '' boundaryComponent n W = canonicalBoundaryComponent n k hk) :
    closure (boundaryComponent n W) =
      (fun u ↦ linFrac g⁻¹ (canonicalBoundaryEmbed n k hk u)) '' closedMatrixBall (n - k) := by
  let φ := fun u ↦ linFrac g⁻¹ (canonicalBoundaryEmbed n k hk u)
  have hφ_cont : ∀ u ∈ closedMatrixBall (n - k), ContinuousAt φ u := fun u hu ↦
    (differentiableAt_linFrac (inv_mem_pseudoUnitarySet hg)
      (canonicalBoundaryEmbed_mem_closedMatrixBall hk hu)).continuousAt.comp
        (differentiable_canonicalBoundaryEmbed n k hk u).continuousAt
  have hcomp_eq : φ '' matrixBall (n - k) = boundaryComponent n W :=
    (Complex.isBiholomorphicOn_iff.mp
      (isBiholomorphicOn_boundaryComponent_chart hk hg hred)).2.1.image_eq
  refine le_antisymm
    (closure_minimal (hcomp_eq ▸ image_mono (matrixBall_subset_closedMatrixBall (n - k)))
      ((isCompact_closedMatrixBall (n - k)).image_of_continuousOn
        fun u hu ↦ (hφ_cont u hu).continuousWithinAt).isClosed) ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp
    (closure_matrixBall_eq_closedMatrixBall (n - k) ▸ hu)
  exact mem_closure_of_tendsto ((hφ_cont u hu).tendsto.comp hseq_lim)
    (Eventually.of_forall fun m ↦ hcomp_eq ▸ ⟨seq m, hseq_mem m, rfl⟩)

/-- **Homeomorphism of closures**: the boundary chart extends to a homeomorphism from
`closedMatrixBall (n - k)` onto `closure (boundaryComponent n W)`. -/
noncomputable def homeomorph_closure_boundaryComponent {n k : ℕ} (hk : k ≤ n)
    {W : Submodule ℂ (Fin n ⊕ Fin n → ℂ)}
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hg : g ∈ pseudoUnitarySet n)
    (hred : linFrac g '' boundaryComponent n W = canonicalBoundaryComponent n k hk) :
    closedMatrixBall (n - k) ≃ₜ closure (boundaryComponent n W) where
  toFun u := ⟨linFrac g⁻¹ (canonicalBoundaryEmbed n k hk u.1), by
    rw [closure_boundaryComponent_eq_image hk hg hred]; exact ⟨u.1, u.2, rfl⟩⟩
  invFun z := ⟨canonicalBoundaryProj n k hk (linFrac g z.1), by
    rcases z with ⟨z, hz⟩; rw [closure_boundaryComponent_eq_image hk hg hred] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    simpa [linFrac_apply_inv hg (canonicalBoundaryEmbed_mem_closedMatrixBall hk hu)] using hu⟩
  left_inv u := Subtype.ext <| by
    simp [linFrac_apply_inv hg (canonicalBoundaryEmbed_mem_closedMatrixBall hk u.2)]
  right_inv z := Subtype.ext <| by
    rcases z with ⟨z, hz⟩; rw [closure_boundaryComponent_eq_image hk hg hred] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    simp [linFrac_apply_inv hg (canonicalBoundaryEmbed_mem_closedMatrixBall hk hu)]
  continuous_toFun := Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun u ↦
    ((differentiableAt_linFrac (inv_mem_pseudoUnitarySet hg)
      (canonicalBoundaryEmbed_mem_closedMatrixBall hk u.2)).continuousAt.comp
        (differentiable_canonicalBoundaryEmbed n k hk u.1).continuousAt).comp
          continuous_subtype_val.continuousAt) _
  continuous_invFun := Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun z ↦ by
    have hz_cl : z.1 ∈ closedMatrixBall n := by
      rcases z with ⟨z, hz⟩; rw [closure_boundaryComponent_eq_image hk hg hred] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      exact linFrac_mem_closedMatrixBall (inv_mem_pseudoUnitarySet hg)
        (canonicalBoundaryEmbed_mem_closedMatrixBall hk hu)
    exact ((differentiable_canonicalBoundaryProj n k hk (linFrac g z.1)).continuousAt.comp
      (differentiableAt_linFrac hg hz_cl).continuousAt).comp continuous_subtype_val.continuousAt) _

end BoundaryComponents

end Papers.arxiv_2109_09168

