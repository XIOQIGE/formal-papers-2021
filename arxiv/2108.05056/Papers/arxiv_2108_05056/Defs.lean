module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven T. Dougherty, Joe Gildea, Adrian
   Korban, Adam M. Roberts, "Group LCD and Group Reversible LCD Codes", arXiv:2108.05056 (v1),
   https://arxiv.org/abs/2108.05056. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import PaperLib.InformationTheory.Coding.Hull
public import PaperLib.InformationTheory.Coding.LCD
public import TauCeti.InformationTheory.Coding.Elementary.Basic

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Card

/-!
# Core Definitions for Group LCD and Group Reversible LCD Codes

This module defines the algebraic and coding-theoretic objects of Dougherty, Gildea, Korban, and
Roberts (`arXiv:2108.05056v1`, Sections 2–5) on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers:

1. **Group ring involution, coordinate equivalence, and annihilators**:
   `groupRingTranspose` ($v = \sum \alpha_g g \mapsto v^T = \sum \alpha_g g^{-1}$ on
   `MonoidAlgebra R G`), the canonical $R$-linear equivalence
   `psiEquiv : MonoidAlgebra R G ≃ₗ[R] (G → R)`, right annihilators `rightAnnihilator I`, and
   transposed right annihilators `rightAnnihilatorTranspose I`.
2. **Regular matrix representation and group codes**:
   the injective ring homomorphism `sigmaHom : MonoidAlgebra R G →+* Matrix G G R` with entries
   $(\sigma(v))_{g, h} = v(g^{-1} h)$, the generated linear group code
   `groupCode v : TauCeti.LinearCode R G`, left $G$-invariance `IsLeftGCode`, the code ideal
   `groupCodeIdeal v`, and the hull ideal `groupHullIdeal v`.
3. **Reverse-circulant matrices**:
   `revCirculant` with $(i, j)$-entry $v(i + j)$ and its basic transpose/symmetry properties.
4. **The finite Frobenius ring $R_k$ and linear Gray map $\phi_k$**:
   `RingRk k` constructed inductively via `DualNumber` starting from `RingRk 0 = ZMod 2`,
   the $\mathbb{F}_2$-linear Gray equivalence
   `grayMapRk k : RingRk k ≃ₗ[ZMod 2] (Fin (2 ^ k) → ZMod 2)`,
   and its coordinatewise extension `grayCodeImage k`.
5. **Reversible codes of index $\alpha$**:
   `IsReversibleOfIndex` and `IsReversible` (index $1$).

## Main declarations

* `groupRingTranspose`, `groupRingTranspose_def`, `groupRingTranspose_coeff`,
  `groupRingTranspose_single`, `groupRingTranspose_one`, `groupRingTranspose_mul`,
  `groupRingTranspose_involutive`.
* `psiEquiv`, `psiEquiv_apply`, `psiEquiv_symm_apply`, `psiEquiv_single`.
* `rightAnnihilator`, `mem_rightAnnihilator`, `mul_mem_rightAnnihilator`,
  `rightAnnihilatorTranspose`, `mem_rightAnnihilatorTranspose`,
  `smul_mem_rightAnnihilatorTranspose`, `mul_left_mem_rightAnnihilatorTranspose`.
* `sigmaMatrix`, `sigmaMatrix_apply`, `sigmaMatrix_add`, `sigmaMatrix_smul`, `sigmaMatrix_mul`,
  `sigmaHom`, `sigmaHom_apply`, `sigmaHom_injective`, `sigmaMatrix_transpose`, `groupCode`,
  `groupCode_def`, `groupCode_eq_range_vecMulLinear`, `IsLeftGCode`, `isLeftGCode_iff`,
  `isLeftGCode_groupCode`, `groupCodeIdeal`, `mem_groupCodeIdeal_iff`,
  `groupCodeIdeal_eq_span_single`, `mul_left_mem_groupCodeIdeal`, `groupHullIdeal`,
  `mem_groupHullIdeal`.
* `revCirculant`, `revCirculant_apply`, `revCirculant_transpose`.
* `RingRk`, `ringRkEquivProd`, `instCommRingRingRk`, `instFintypeRingRk`,
  `instDecidableEqRingRk`, `instCharPTwoRingRk`, `instAlgebraZMod2RingRk`, `card_ringRk`,
  `grayMapRkStep`, `grayMapRk`, `grayMapRk_zero`, `grayMapRk_succ`, `grayCodeImage`,
  `mem_grayCodeImage_iff`.
* `IsReversibleOfIndex`, `isReversibleOfIndex_iff`, `IsReversible`, `isReversible_iff`.

## Source correspondence

* `main.tex` (`arXiv:2108.05056v1`):
  * Section 2.1 (L133–157): `RingRk`, `card_ringRk`, `grayMapRk`, `grayCodeImage`.
  * Section 2.2 (L167–175): `revCirculant` (and `Matrix.circulant` from Mathlib).
  * Section 2.3 (L186–226): `sigmaMatrix`, `sigmaHom`, `groupCode`, `groupRingTranspose`.
  * Section 3 (L237–289): `IsLeftGCode`, `rightAnnihilator`, `psiEquiv`, `groupCodeIdeal`,
    `rightAnnihilatorTranspose`, `groupHullIdeal`.
  * Section 5 (L474–476): `IsReversibleOfIndex`, `IsReversible`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2108_05056

/-! ### 1. Group ring involution, coordinate equivalence, and annihilators -/

section GroupRingInvolution

variable {R G : Type*} [CommRing R] [Group G]

/-- The canonical group-ring involution $v = \sum \alpha_g g \mapsto v^T = \sum \alpha_g g^{-1}$
on `MonoidAlgebra R G`, implemented as an $R$-linear map. -/
@[expose] noncomputable def groupRingTranspose : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G where
  toFun := MonoidAlgebra.mapDomain (fun x : G ↦ x⁻¹)
  map_add' u v := by
    ext g
    change (Finsupp.mapDomain (fun x : G ↦ x⁻¹) (u.coeff + v.coeff)) g =
      (Finsupp.mapDomain (fun x : G ↦ x⁻¹) u.coeff) g +
        (Finsupp.mapDomain (fun x : G ↦ x⁻¹) v.coeff) g
    rw [Finsupp.mapDomain_add, Finsupp.add_apply]
  map_smul' r v := by
    ext g
    change (Finsupp.mapDomain (fun x : G ↦ x⁻¹) (r • v.coeff)) g =
      r * (Finsupp.mapDomain (fun x : G ↦ x⁻¹) v.coeff) g
    rw [Finsupp.mapDomain_smul, Finsupp.smul_apply, smul_eq_mul]

/-- Definitional unfolding of `groupRingTranspose`. -/
theorem groupRingTranspose_def (v : MonoidAlgebra R G) :
    groupRingTranspose v = MonoidAlgebra.mapDomain (fun x : G ↦ x⁻¹) v :=
  rfl

/-- The coefficient of $g$ in $v^T$ is the coefficient of $g^{-1}$ in $v$. -/
@[simp]
theorem groupRingTranspose_coeff (v : MonoidAlgebra R G) (g : G) :
    (groupRingTranspose v).coeff g = v.coeff g⁻¹ := by
  induction v using MonoidAlgebra.induction_on with
  | of x =>
    classical
    simp only [groupRingTranspose_def, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, inv_eq_iff_eq_inv]
  | add u w ihu ihw =>
    simp [map_add, ihu, ihw]
  | smul r w ih =>
    simp [map_smul, ih]

/-- Action of `groupRingTranspose` on a single monomial `MonoidAlgebra.single g r`. -/
@[simp]
theorem groupRingTranspose_single (g : G) (r : R) :
    groupRingTranspose (MonoidAlgebra.single g r) = MonoidAlgebra.single g⁻¹ r := by
  rw [groupRingTranspose_def, MonoidAlgebra.mapDomain_single]

/-- `groupRingTranspose` fixes `1`. -/
@[simp]
theorem groupRingTranspose_one :
    groupRingTranspose (1 : MonoidAlgebra R G) = 1 := by
  rw [MonoidAlgebra.one_def, groupRingTranspose_single, inv_one]

/-- `groupRingTranspose` is an anti-multiplicative involution: $(u v)^T = v^T u^T$. -/
theorem groupRingTranspose_mul (u v : MonoidAlgebra R G) :
    groupRingTranspose (u * v) = groupRingTranspose v * groupRingTranspose u := by
  induction u using MonoidAlgebra.induction_on with
  | of g =>
    induction v using MonoidAlgebra.induction_on with
    | of h =>
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single,
        groupRingTranspose_single, mul_inv_rev, mul_one]
    | add v₁ v₂ ih₁ ih₂ =>
      simp only [mul_add, add_mul, map_add, ih₁, ih₂]
    | smul s w ih =>
      simp only [mul_smul_comm, smul_mul_assoc, map_smul, ih]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [add_mul, mul_add, map_add, ih₁, ih₂]
  | smul r w ih =>
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, ih]

/-- Applying `groupRingTranspose` twice recovers the original group ring element. -/
@[simp]
theorem groupRingTranspose_involutive (v : MonoidAlgebra R G) :
    groupRingTranspose (groupRingTranspose v) = v := by
  ext g
  simp

end GroupRingInvolution

section PsiEquiv

variable {R G : Type*} [CommSemiring R] [Fintype G]

/-- The canonical $R$-linear equivalence $\Psi : RG \simeq_R (G \to R)$ sending
$\sum_{g \in G} \alpha_g g$ to the coordinate vector $(g \mapsto \alpha_g)$. -/
@[expose] noncomputable def psiEquiv : MonoidAlgebra R G ≃ₗ[R] (G → R) :=
  { toFun := fun v ↦ (Finsupp.linearEquivFunOnFinite R R G) v.coeff
    invFun := fun f ↦ MonoidAlgebra.ofCoeff ((Finsupp.linearEquivFunOnFinite R R G).symm f)
    left_inv := fun v ↦ by
      ext g
      simp
    right_inv := fun f ↦ by
      ext g
      simp
    map_add' := fun u v ↦ by
      ext g
      simp
    map_smul' := fun r v ↦ by
      ext g
      simp }

/-- Evaluating `psiEquiv v` at `g` returns the coefficient `v.coeff g`. -/
@[simp]
theorem psiEquiv_apply (v : MonoidAlgebra R G) (g : G) :
    psiEquiv v g = v.coeff g :=
  rfl

/-- Evaluating `psiEquiv.symm x` at `g` returns `x g`. -/
@[simp]
theorem psiEquiv_symm_apply (x : G → R) (g : G) :
    (psiEquiv.symm x).coeff g = x g :=
  rfl

/-- `psiEquiv` maps `MonoidAlgebra.single g r` to `Pi.single g r`. -/
@[simp]
theorem psiEquiv_single [DecidableEq G] (g : G) (r : R) :
    psiEquiv (MonoidAlgebra.single g r) = Pi.single g r := by
  ext h
  simp [psiEquiv_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]

end PsiEquiv

section Annihilators

variable {R G : Type*} [CommRing R] [Group G]

/-- The right annihilator $\mathcal{R}(I) = \{w \in RG \mid \forall u \in I,\ u w = 0\}$ of an
$R$-submodule $I \subseteq RG$. -/
def rightAnnihilator (I : Submodule R (MonoidAlgebra R G)) :
    Submodule R (MonoidAlgebra R G) where
  carrier := {w | ∀ u ∈ I, u * w = 0}
  add_mem' hw₁ hw₂ u hu := by rw [mul_add, hw₁ u hu, hw₂ u hu, add_zero]
  zero_mem' u _ := mul_zero u
  smul_mem' r w hw u hu := by rw [mul_smul_comm, hw u hu, smul_zero]

/-- Membership in `rightAnnihilator I`. -/
@[simp]
theorem mem_rightAnnihilator {I : Submodule R (MonoidAlgebra R G)} {w : MonoidAlgebra R G} :
    w ∈ rightAnnihilator I ↔ ∀ u ∈ I, u * w = 0 :=
  Iff.rfl

/-- `rightAnnihilator I` is closed under right multiplication by elements of `RG`. -/
theorem mul_mem_rightAnnihilator {I : Submodule R (MonoidAlgebra R G)}
    {w : MonoidAlgebra R G} (hw : w ∈ rightAnnihilator I) (r : MonoidAlgebra R G) :
    w * r ∈ rightAnnihilator I := by
  intro u hu
  rw [← mul_assoc, hw u hu, zero_mul]

/-- The transposed right annihilator $\mathcal{R}(I)^T = \{w^T \mid w \in \mathcal{R}(I)\}$,
realized as the image of `rightAnnihilator I` under `groupRingTranspose`. -/
noncomputable def rightAnnihilatorTranspose (I : Submodule R (MonoidAlgebra R G)) :
    Submodule R (MonoidAlgebra R G) :=
  (rightAnnihilator I).map groupRingTranspose

/-- Membership in `rightAnnihilatorTranspose I`:
$x \in \mathcal{R}(I)^T \iff x^T \in \mathcal{R}(I)$. -/
@[simp]
theorem mem_rightAnnihilatorTranspose {I : Submodule R (MonoidAlgebra R G)}
    {x : MonoidAlgebra R G} :
    x ∈ rightAnnihilatorTranspose I ↔ groupRingTranspose x ∈ rightAnnihilator I := by
  simp only [rightAnnihilatorTranspose, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [groupRingTranspose_involutive] using hw
  · intro hx
    exact ⟨groupRingTranspose x, hx, groupRingTranspose_involutive x⟩

/-- `rightAnnihilatorTranspose I` is closed under scalar multiplication. -/
theorem smul_mem_rightAnnihilatorTranspose {I : Submodule R (MonoidAlgebra R G)}
    (r : R) {x : MonoidAlgebra R G} (hx : x ∈ rightAnnihilatorTranspose I) :
    r • x ∈ rightAnnihilatorTranspose I :=
  (rightAnnihilatorTranspose I).smul_mem r hx

/-- `rightAnnihilatorTranspose I` is closed under left multiplication by elements of `RG`
(forming a left ideal of `RG`). -/
theorem mul_left_mem_rightAnnihilatorTranspose {I : Submodule R (MonoidAlgebra R G)}
    (r : MonoidAlgebra R G) {x : MonoidAlgebra R G} (hx : x ∈ rightAnnihilatorTranspose I) :
    r * x ∈ rightAnnihilatorTranspose I := by
  rw [mem_rightAnnihilatorTranspose, groupRingTranspose_mul]
  exact mul_mem_rightAnnihilator (mem_rightAnnihilatorTranspose.mp hx) (groupRingTranspose r)

end Annihilators

/-! ### 2. Regular matrix representation $\sigma(v)$ and group codes $C(v)$ -/

section SigmaAndGroupCode

variable {R G : Type*} [CommRing R] [Group G]

/-- The left regular matrix representation $\sigma(v) \in M_G(R)$ of $v \in RG$, whose $(g, h)$-th
entry is the coefficient of $g^{-1} h$ in $v$. -/
@[expose] noncomputable def sigmaMatrix (v : MonoidAlgebra R G) : Matrix G G R :=
  Matrix.of fun g h ↦ v.coeff (g⁻¹ * h)

/-- Entry formula for `sigmaMatrix v`. -/
@[simp]
theorem sigmaMatrix_apply (v : MonoidAlgebra R G) (g h : G) :
    sigmaMatrix v g h = v.coeff (g⁻¹ * h) :=
  rfl

/-- `sigmaMatrix` preserves addition. -/
theorem sigmaMatrix_add (u v : MonoidAlgebra R G) :
    sigmaMatrix (u + v) = sigmaMatrix u + sigmaMatrix v := by
  ext g h
  simp

/-- `sigmaMatrix` preserves scalar multiplication. -/
theorem sigmaMatrix_smul (r : R) (v : MonoidAlgebra R G) :
    sigmaMatrix (r • v) = r • sigmaMatrix v := by
  ext g h
  simp

/-- `sigmaMatrix` preserves multiplication over finite groups. -/
theorem sigmaMatrix_mul [Fintype G] (u v : MonoidAlgebra R G) :
    sigmaMatrix (u * v) = sigmaMatrix u * sigmaMatrix v := by
  induction u using MonoidAlgebra.induction_on with
  | of g =>
    induction v using MonoidAlgebra.induction_on with
    | of h =>
      classical
      ext x y
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one,
        sigmaMatrix_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single (x * g)]
      · simp only [inv_mul_cancel_left, ↓reduceIte, one_mul]
        have heq : (g * h = x⁻¹ * y) ↔ (h = (x * g)⁻¹ * y) := by
          rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← eq_inv_mul_iff_mul_eq, mul_inv_rev, mul_assoc]
        by_cases hgh : g * h = x⁻¹ * y
        · have hgh' : h = (x * g)⁻¹ * y := heq.mp hgh
          rw [hgh'] at hgh
          simp only [hgh', hgh, ↓reduceIte]
        · have hgh' : ¬ (h = (x * g)⁻¹ * y) := mt heq.mpr hgh
          simp only [hgh, hgh', ↓reduceIte]
      · intro z _ hz
        have hne : ¬ (g = x⁻¹ * z) := fun heq ↦ hz (eq_mul_of_inv_mul_eq heq.symm)
        simp only [hne, ↓reduceIte, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    | add v₁ v₂ ih₁ ih₂ =>
      simp only [mul_add, sigmaMatrix_add, ih₁, ih₂]
    | smul s w ih =>
      simp only [mul_smul_comm, sigmaMatrix_smul, ih]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [add_mul, sigmaMatrix_add, ih₁, ih₂]
  | smul r w ih =>
    simp only [smul_mul_assoc, sigmaMatrix_smul, ih]

/-- The injective ring homomorphism $\sigma : RG \to+* M_G(R)$ into square matrices over $R$. -/
@[expose] noncomputable def sigmaHom [Fintype G] [DecidableEq G] :
    MonoidAlgebra R G →+* Matrix G G R where
  toFun := sigmaMatrix
  map_one' := by
    ext g h
    simp [sigmaMatrix_apply, MonoidAlgebra.one_def, Finsupp.single_apply,
      Matrix.one_apply, inv_mul_eq_one, eq_comm]
  map_mul' := sigmaMatrix_mul
  map_zero' := by ext g h; rfl
  map_add' := sigmaMatrix_add

/-- Evaluation of `sigmaHom`. -/
@[simp]
theorem sigmaHom_apply [Fintype G] [DecidableEq G] (v : MonoidAlgebra R G) :
    sigmaHom v = sigmaMatrix v :=
  rfl

/-- `sigmaHom` is injective: $\sigma(u) = \sigma(v) \implies u = v$. -/
theorem sigmaHom_injective [Fintype G] [DecidableEq G] :
    Function.Injective (sigmaHom (R := R) (G := G)) := by
  intro u v huv
  ext g
  have h := congrFun (congrFun huv 1) g
  simpa only [sigmaHom_apply, sigmaMatrix_apply, inv_one, one_mul] using h

/-- Transposing $\sigma(v)$ corresponds to applying the group-ring involution $v^T$:
$\sigma(v)^T = \sigma(v^T)$. -/
theorem sigmaMatrix_transpose (v : MonoidAlgebra R G) :
    (sigmaMatrix v)ᵀ = sigmaMatrix (groupRingTranspose v) := by
  ext g h
  simp [sigmaMatrix_apply, groupRingTranspose_coeff, mul_inv_rev]

/-- The group code $C(v) = \langle \sigma(v) \rangle \le (G \to R)$, defined as the $R$-row space
of the matrix $\sigma(v)$. -/
@[expose] noncomputable def groupCode (v : MonoidAlgebra R G) : TauCeti.LinearCode R G :=
  Submodule.span R (Set.range (sigmaMatrix v))

/-- Definitional unfolding of `groupCode v`. -/
theorem groupCode_def (v : MonoidAlgebra R G) :
    groupCode v = Submodule.span R (Set.range (sigmaMatrix v)) :=
  rfl

/-- Over a finite group $G$, `groupCode v` equals the range of `(sigmaMatrix v).vecMulLinear`. -/
theorem groupCode_eq_range_vecMulLinear [Fintype G] (v : MonoidAlgebra R G) :
    groupCode v = LinearMap.range (sigmaMatrix v).vecMulLinear := by
  ext w
  rw [groupCode_def, LinearMap.mem_range]
  have hspan := Finsupp.mem_span_range_iff_exists_finsupp (R := R) (v := fun g ↦ sigmaMatrix v g)
    (x := w)
  change w ∈ Submodule.span R (Set.range fun g ↦ sigmaMatrix v g) ↔ _
  rw [hspan]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun g ↦ c g, ?_⟩
    ext h
    simp [Matrix.vecMul, dotProduct, Finsupp.sum_fintype]
  · rintro ⟨c, rfl⟩
    refine ⟨Finsupp.equivFunOnFinite.symm c, ?_⟩
    ext h
    simp [Matrix.vecMul, dotProduct, Finsupp.sum_fintype]

/-- A linear code $C \le (G \to R)$ is a *left $G$-code* when it is invariant under the left
regular translation $(g \cdot w)(h) = w(g^{-1} h)$ for all $g \in G$. -/
@[expose] def IsLeftGCode (C : TauCeti.LinearCode R G) : Prop :=
  ∀ g : G, ∀ w ∈ C, (fun h ↦ w (g⁻¹ * h)) ∈ C

/-- Characterization of `IsLeftGCode`. -/
theorem isLeftGCode_iff (C : TauCeti.LinearCode R G) :
    IsLeftGCode C ↔ ∀ g : G, ∀ w ∈ C, (fun h ↦ w (g⁻¹ * h)) ∈ C :=
  Iff.rfl

/-- Every code $C(v) = \langle \sigma(v) \rangle$ is a left $G$-code. -/
theorem isLeftGCode_groupCode (v : MonoidAlgebra R G) :
    IsLeftGCode (groupCode v) := by
  intro g w hw
  rw [groupCode_def] at hw ⊢
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k, rfl⟩
    apply Submodule.subset_span
    refine ⟨g * k, ?_⟩
    ext h
    simp [sigmaMatrix_apply, mul_inv_rev, mul_assoc]
  | zero =>
    exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    exact Submodule.add_mem _ ihx ihy
  | smul r x _ ihx =>
    exact Submodule.smul_mem _ r ihx

/-- The left ideal $I(v) = \Psi^{-1}(C(v)) \subseteq RG$ corresponding to $C(v)$. -/
noncomputable def groupCodeIdeal [Fintype G] (v : MonoidAlgebra R G) :
    Submodule R (MonoidAlgebra R G) :=
  (groupCode v).comap psiEquiv.toLinearMap

/-- Membership in `groupCodeIdeal v`. -/
@[simp]
theorem mem_groupCodeIdeal_iff [Fintype G] {v u : MonoidAlgebra R G} :
    u ∈ groupCodeIdeal v ↔ psiEquiv u ∈ groupCode v :=
  Iff.rfl

private theorem single_mul_coeff_group (g : G) (v : MonoidAlgebra R G) (h : G) :
    (MonoidAlgebra.single g (1 : R) * v).coeff h = v.coeff (g⁻¹ * h) := by
  classical
  rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := g⁻¹ * h)]
  · simp
  · intro m' _
    exact eq_inv_mul_iff_mul_eq.symm

/-- `groupCodeIdeal v` is the $R$-span of $\{g \cdot v \mid g \in G\}$, i.e., the principal left
ideal $RG \cdot v$. -/
theorem groupCodeIdeal_eq_span_single [Fintype G] (v : MonoidAlgebra R G) :
    groupCodeIdeal v =
      Submodule.span R (Set.range fun g : G ↦ MonoidAlgebra.single g (1 : R) * v) := by
  apply le_antisymm
  · intro u hu
    rw [mem_groupCodeIdeal_iff, groupCode_def] at hu
    have hmap :
        u ∈ (Submodule.span R (Set.range (sigmaMatrix v))).map psiEquiv.symm.toLinearMap := by
      rw [Submodule.mem_map]
      exact ⟨psiEquiv u, hu, psiEquiv.symm_apply_apply u⟩
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    refine ⟨g, ?_⟩
    ext h
    change ((fun g ↦ MonoidAlgebra.single g (1 : R) * v) g).coeff h =
      (psiEquiv.symm (sigmaMatrix v g)).coeff h
    rw [psiEquiv_symm_apply, single_mul_coeff_group, sigmaMatrix_apply]
  · rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    change psiEquiv (MonoidAlgebra.single g (1 : R) * v) ∈ groupCode v
    have heq : psiEquiv (MonoidAlgebra.single g (1 : R) * v) = sigmaMatrix v g := by
      ext h
      rw [psiEquiv_apply, single_mul_coeff_group, sigmaMatrix_apply]
    rw [heq]
    exact Submodule.subset_span ⟨g, rfl⟩

/-- `groupCodeIdeal v` is closed under left multiplication by elements of `RG`. -/
theorem mul_left_mem_groupCodeIdeal [Fintype G] (v r : MonoidAlgebra R G)
    {u : MonoidAlgebra R G} (hu : u ∈ groupCodeIdeal v) :
    r * u ∈ groupCodeIdeal v := by
  rw [groupCodeIdeal_eq_span_single] at hu ⊢
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      rw [MonoidAlgebra.of_apply, ← mul_assoc, MonoidAlgebra.single_mul_single, mul_one]
      exact Submodule.subset_span ⟨g * k, rfl⟩
    | zero =>
      rw [mul_zero]
      exact Submodule.zero_mem _
    | add x y _ _ ihx ihy =>
      rw [mul_add]
      exact Submodule.add_mem _ ihx ihy
    | smul a x _ ihx =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ a ihx
  | add r₁ r₂ ih₁ ih₂ =>
    rw [add_mul]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c r₁ ih =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c ih

/-- The hull ideal $\mathcal{H}(v) = I(v) \cap \mathcal{R}(I(v))^T \subseteq RG$. -/
noncomputable def groupHullIdeal [Fintype G] (v : MonoidAlgebra R G) :
    Submodule R (MonoidAlgebra R G) :=
  groupCodeIdeal v ⊓ rightAnnihilatorTranspose (groupCodeIdeal v)

/-- Membership in `groupHullIdeal v`. -/
@[simp]
theorem mem_groupHullIdeal [Fintype G] {v u : MonoidAlgebra R G} :
    u ∈ groupHullIdeal v ↔
      u ∈ groupCodeIdeal v ∧ u ∈ rightAnnihilatorTranspose (groupCodeIdeal v) :=
  Iff.rfl

end SigmaAndGroupCode

/-! ### 3. Reverse-circulant matrices -/

section RevCirculant

variable {α n : Type*}

/-- The reverse-circulant matrix `revCirculant v` with first row `v`, where each row is shifted
one position to the left relative to the preceding row: `(revCirculant v) i j = v (i + j)`. -/
@[expose] def revCirculant [Add n] (v : n → α) : Matrix n n α :=
  Matrix.of fun i j ↦ v (i + j)

/-- Entry evaluation of `revCirculant`. -/
@[simp]
theorem revCirculant_apply [Add n] (v : n → α) (i j : n) :
    revCirculant v i j = v (i + j) :=
  rfl

/-- Over an additive commutative magma, `revCirculant v` is symmetric:
`(revCirculant v)ᵀ = revCirculant v`. -/
theorem revCirculant_transpose [AddCommMagma n] (v : n → α) :
    (revCirculant v)ᵀ = revCirculant v := by
  ext i j
  simp [revCirculant_apply, add_comm]

end RevCirculant

/-! ### 4. The finite Frobenius ring $R_k$ and linear Gray map $\phi_k$ -/

section RingRkAndGray

/-- The finite commutative characteristic-2 ring
$R_k = \mathbb{F}_2[u_1, \dots, u_k] / \langle u_i^2, u_i u_j - u_j u_i \rangle$,
constructed inductively via `DualNumber` starting from `RingRk 0 = ZMod 2`. -/
@[expose] def RingRk : ℕ → Type
  | 0 => ZMod 2
  | k + 1 => DualNumber (RingRk k)

/-- `CommRing` instance on `RingRk k`. -/
@[instance_reducible] instance instCommRingRingRk : (k : ℕ) → CommRing (RingRk k)
  | 0 => inferInstanceAs (CommRing (ZMod 2))
  | k + 1 =>
    have := instCommRingRingRk k
    inferInstanceAs (CommRing (DualNumber (RingRk k)))

private theorem ringRk_fst_inl_add_inr (k : ℕ) (a b : RingRk k) :
    TrivSqZeroExt.fst
      ((TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : DualNumber (RingRk k)) : RingRk (k + 1)) =
      a := by
  simp

private theorem ringRk_snd_inl_add_inr (k : ℕ) (a b : RingRk k) :
    TrivSqZeroExt.snd
      ((TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : DualNumber (RingRk k)) : RingRk (k + 1)) =
      b := by
  simp

/-- Canonical equivalence `RingRk (k + 1) ≃ RingRk k × RingRk k` splitting `c₁ + u_{k+1} c₂`. -/
@[expose] def ringRkEquivProd (k : ℕ) : RingRk (k + 1) ≃ RingRk k × RingRk k where
  toFun c := (TrivSqZeroExt.fst c, TrivSqZeroExt.snd c)
  invFun p := (TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2 : DualNumber (RingRk k))
  left_inv c := by
    apply TrivSqZeroExt.ext
    · exact ringRk_fst_inl_add_inr k _ _
    · exact ringRk_snd_inl_add_inr k _ _
  right_inv p := by
    ext
    · exact ringRk_fst_inl_add_inr k p.1 p.2
    · exact ringRk_snd_inl_add_inr k p.1 p.2

/-- `Fintype` instance on `RingRk k`. -/
@[instance_reducible] instance instFintypeRingRk : (k : ℕ) → Fintype (RingRk k)
  | 0 => inferInstanceAs (Fintype (ZMod 2))
  | k + 1 =>
    have := instFintypeRingRk k
    Fintype.ofEquiv (RingRk k × RingRk k) (ringRkEquivProd k).symm

/-- `DecidableEq` instance on `RingRk k`. -/
@[instance_reducible] instance instDecidableEqRingRk : (k : ℕ) → DecidableEq (RingRk k)
  | 0 => inferInstanceAs (DecidableEq (ZMod 2))
  | k + 1 =>
    have := instDecidableEqRingRk k
    Equiv.decidableEq (ringRkEquivProd k)

/-- Characteristic-2 instance on `RingRk k`. -/
instance instCharPTwoRingRk : (k : ℕ) → CharP (RingRk k) 2
  | 0 => inferInstanceAs (CharP (ZMod 2) 2)
  | k + 1 =>
    have := instCharPTwoRingRk k
    ⟨fun n ↦ by
      change ((n : ℕ) : DualNumber (RingRk k)) = 0 ↔ 2 ∣ n
      rw [← CharP.cast_eq_zero_iff (RingRk k) 2]
      exact ⟨fun h ↦ congrArg TrivSqZeroExt.fst h,
        fun h ↦ TrivSqZeroExt.ext h (by simp)⟩⟩

/-- `Algebra (ZMod 2)` instance on `RingRk k`. -/
instance instAlgebraZMod2RingRk (k : ℕ) : Algebra (ZMod 2) (RingRk k) :=
  RingHom.toAlgebra (ZMod.castHom (dvd_refl 2) (RingRk k))

/-- Cardinality of $R_k$: $|R_k| = 2^{2^k}$. -/
theorem card_ringRk (k : ℕ) : Fintype.card (RingRk k) = 2 ^ (2 ^ k) := by
  induction k with
  | zero =>
    exact ZMod.card 2
  | succ k ih =>
    have hprod : Fintype.card (RingRk (k + 1)) =
        Fintype.card (RingRk k) * Fintype.card (RingRk k) := by
      rw [Fintype.card_congr (ringRkEquivProd k), Fintype.card_prod]
    rw [hprod, ih, ← pow_add, ← two_mul, pow_succ']

private theorem ringRk_fst_add (k : ℕ) (c d : RingRk (k + 1)) :
    TrivSqZeroExt.fst (c + d) = TrivSqZeroExt.fst c + TrivSqZeroExt.fst d :=
  rfl

private theorem ringRk_snd_add (k : ℕ) (c d : RingRk (k + 1)) :
    TrivSqZeroExt.snd (c + d) = TrivSqZeroExt.snd c + TrivSqZeroExt.snd d :=
  rfl

private theorem ringRk_fst_smul (k : ℕ) (r : ZMod 2) (c : RingRk (k + 1)) :
    TrivSqZeroExt.fst (r • c) = r • TrivSqZeroExt.fst c := by
  rcases r with ⟨_ | _ | n, hn⟩
  · rfl
  · change TrivSqZeroExt.fst ((1 : ZMod 2) • c) = (1 : ZMod 2) • TrivSqZeroExt.fst c
    simp
  · exact absurd hn (Nat.not_lt_of_ge (Nat.le_add_left 2 n))

private theorem ringRk_snd_smul (k : ℕ) (r : ZMod 2) (c : RingRk (k + 1)) :
    TrivSqZeroExt.snd (r • c) = r • TrivSqZeroExt.snd c := by
  rcases r with ⟨_ | _ | n, hn⟩
  · change TrivSqZeroExt.snd ((0 : ZMod 2) • c) = (0 : ZMod 2) • TrivSqZeroExt.snd c
    rw [zero_smul, zero_smul]
    rfl
  · change TrivSqZeroExt.snd ((1 : ZMod 2) • c) = (1 : ZMod 2) • TrivSqZeroExt.snd c
    simp
  · exact absurd hn (Nat.not_lt_of_ge (Nat.le_add_left 2 n))

/-- One inductive step $\phi_{k+1}$ of the $\mathbb{F}_2$-linear Gray equivalence on
`DualNumber (RingRk k)`. -/
@[expose] noncomputable def grayMapRkStep (k : ℕ)
    (ih : RingRk k ≃ₗ[ZMod 2] (Fin (2 ^ k) → ZMod 2)) :
    RingRk (k + 1) ≃ₗ[ZMod 2] (Fin (2 ^ (k + 1)) → ZMod 2) :=
  let eIdx : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
    finSumFinEquiv.trans (finCongr (by ring))
  { toFun := fun (c : RingRk (k + 1)) ↦
      (Sum.elim (ih (TrivSqZeroExt.snd c))
        (ih (TrivSqZeroExt.fst c) + ih (TrivSqZeroExt.snd c))) ∘ eIdx.symm
    invFun := fun w ↦
      let wL : Fin (2 ^ k) → ZMod 2 := fun i ↦ w (eIdx (Sum.inl i))
      let wR : Fin (2 ^ k) → ZMod 2 := fun i ↦ w (eIdx (Sum.inr i))
      (TrivSqZeroExt.inl (ih.symm (wR - wL)) + TrivSqZeroExt.inr (ih.symm wL) :
        DualNumber (RingRk k))
    left_inv := fun (c : RingRk (k + 1)) ↦ by
      apply TrivSqZeroExt.ext
      · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
          ringRk_fst_inl_add_inr]
        have hsub :
            (fun i ↦ (ih (TrivSqZeroExt.fst c) + ih (TrivSqZeroExt.snd c)) i) -
              (fun i ↦ ih (TrivSqZeroExt.snd c) i) = ih (TrivSqZeroExt.fst c) := by
          ext i
          simp
        rw [hsub, LinearEquiv.symm_apply_apply]
      · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
          ringRk_snd_inl_add_inr, LinearEquiv.symm_apply_apply]
    right_inv := fun w ↦ by
      ext j
      obtain ⟨s, rfl⟩ := eIdx.surjective j
      cases s with
      | inl i =>
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
          ringRk_snd_inl_add_inr, LinearEquiv.apply_symm_apply]
      | inr i =>
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
          ringRk_fst_inl_add_inr, ringRk_snd_inl_add_inr, LinearEquiv.apply_symm_apply,
          sub_add_cancel]
    map_add' := fun (c d : RingRk (k + 1)) ↦ by
      ext j
      obtain ⟨s, rfl⟩ := eIdx.surjective j
      cases s with
      | inl i =>
        simp [Function.comp_apply, Equiv.symm_apply_apply, ringRk_snd_add]
      | inr i =>
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
          ringRk_fst_add, ringRk_snd_add, map_add, Pi.add_apply]
        ring
    map_smul' := fun r (c : RingRk (k + 1)) ↦ by
      ext j
      obtain ⟨s, rfl⟩ := eIdx.surjective j
      cases s with
      | inl i =>
        simp [Function.comp_apply, Equiv.symm_apply_apply, ringRk_snd_smul]
      | inr i =>
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
          ringRk_fst_smul, ringRk_snd_smul, map_smul, Pi.add_apply, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul, mul_add] }

/-- The inductive $\mathbb{F}_2$-linear Gray equivalence
$\phi_k : R_k \simeq_{\mathbb{F}_2} \mathbb{F}_2^{2^k}$, defined by $\phi_0(a) = (a)$ and
$\phi_{k+1}(c_1 + u_{k+1} c_2) = (\phi_k(c_2), \phi_k(c_1) + \phi_k(c_2))$. -/
@[expose] noncomputable def grayMapRk :
    (k : ℕ) → RingRk k ≃ₗ[ZMod 2] (Fin (2 ^ k) → ZMod 2)
  | 0 =>
    { toFun := fun (a : ZMod 2) (_ : Fin 1) ↦ a
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by
        ext ⟨i, hi⟩
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r (a : ZMod 2) ↦ by
        ext i
        rcases r with ⟨_ | _ | n, hn⟩
        · change ((0 : ZMod 2) • a : ZMod 2) = ((0 : ZMod 2) • fun _ : Fin 1 ↦ a) i
          simp
        · change ((1 : ZMod 2) • a : ZMod 2) = ((1 : ZMod 2) • fun _ : Fin 1 ↦ a) i
          simp
        · exact absurd hn (Nat.not_lt_of_ge (Nat.le_add_left 2 n)) }
  | k + 1 => grayMapRkStep k (grayMapRk k)

/-- Evaluation of `grayMapRk 0`. -/
theorem grayMapRk_zero (a : ZMod 2) (i : Fin 1) :
    grayMapRk 0 a i = a :=
  rfl

/-- Inductive step of `grayMapRk` on `c = c₁ + u_{k+1} c₂ : DualNumber (RingRk k)`. -/
theorem grayMapRk_succ (k : ℕ) (c : DualNumber (RingRk k)) :
    grayMapRk (k + 1) c =
      (Sum.elim (grayMapRk k (TrivSqZeroExt.snd c))
        (grayMapRk k (TrivSqZeroExt.fst c) + grayMapRk k (TrivSqZeroExt.snd c))) ∘
        (finSumFinEquiv.trans (finCongr (by ring : 2 ^ k + 2 ^ k = 2 ^ (k + 1)))).symm :=
  rfl

/-- Coordinatewise Gray image $\phi_k(C) \le \mathbb{F}_2^{\iota \times \mathrm{Fin}(2^k)}$ of a
linear code $C \le (\iota \to R_k)$. -/
noncomputable def grayCodeImage (k : ℕ) {ι : Type*}
    (C : TauCeti.LinearCode (RingRk k) ι) :
    TauCeti.LinearCode (ZMod 2) (ι × Fin (2 ^ k)) :=
  (C.restrictScalars (ZMod 2)).map
    ((LinearEquiv.piCongrRight fun _ ↦ grayMapRk k).trans
      (LinearEquiv.curry (ZMod 2) (ZMod 2) ι (Fin (2 ^ k))).symm).toLinearMap

/-- Membership in `grayCodeImage k C`. -/
@[simp]
theorem mem_grayCodeImage_iff (k : ℕ) {ι : Type*}
    {C : TauCeti.LinearCode (RingRk k) ι} {w : ι × Fin (2 ^ k) → ZMod 2} :
    w ∈ grayCodeImage k C ↔
      ∃ c ∈ C, ∀ i j, grayMapRk k (c i) j = w (i, j) := by
  rw [grayCodeImage, Submodule.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c, hc, fun i j ↦ ?_⟩
    simp [LinearEquiv.curry]
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    ext ⟨i, j⟩
    simp [LinearEquiv.curry, h i j]

end RingRkAndGray

/-! ### 5. Reversible codes of index $\alpha$ -/

section Reversible

variable {R : Type*} [Semiring R]

/-- A linear code $C \le (\mathrm{Fin}\,s \times \mathrm{Fin}\,\alpha \to R)$ is *reversible of
index $\alpha$* when reversing the $s$ blocks of length $\alpha$ preserves membership in $C$:
$(\mathbf{a}_0, \mathbf{a}_1, \dots, \mathbf{a}_{s-1}) \in C \implies
(\mathbf{a}_{s-1}, \dots, \mathbf{a}_1, \mathbf{a}_0) \in C$. -/
def IsReversibleOfIndex {s : ℕ} (α : ℕ)
    (C : TauCeti.LinearCode R (Fin s × Fin α)) : Prop :=
  ∀ c ∈ C, (fun p : Fin s × Fin α ↦ c (p.1.rev, p.2)) ∈ C

/-- Characterization of `IsReversibleOfIndex`. -/
theorem isReversibleOfIndex_iff {s : ℕ} (α : ℕ)
    (C : TauCeti.LinearCode R (Fin s × Fin α)) :
    IsReversibleOfIndex α C ↔ ∀ c ∈ C, (fun p : Fin s × Fin α ↦ c (p.1.rev, p.2)) ∈ C :=
  Iff.rfl

/-- A linear code $C \le (\mathrm{Fin}\,n \to R)$ is *reversible* (reversible of index $1$) when
reversing the coordinates of any codeword yields a codeword:
$(c_0, \dots, c_{n-1}) \in C \implies (c_{n-1}, \dots, c_0) \in C$. -/
def IsReversible {n : ℕ} (C : TauCeti.LinearCode R (Fin n)) : Prop :=
  ∀ c ∈ C, (fun i : Fin n ↦ c i.rev) ∈ C

/-- Characterization of `IsReversible`. -/
theorem isReversible_iff {n : ℕ} (C : TauCeti.LinearCode R (Fin n)) :
    IsReversible C ↔ ∀ c ∈ C, (fun i : Fin n ↦ c i.rev) ∈ C :=
  Iff.rfl

end Reversible

end Papers.arxiv_2108_05056
