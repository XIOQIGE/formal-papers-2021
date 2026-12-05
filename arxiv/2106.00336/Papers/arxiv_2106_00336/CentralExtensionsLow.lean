module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jobir Adashev, Ivan Kaygorodov, Abror
   Khudoyberdiyev, Aloberdi Sattarov, "The algebraic and geometric classification of nilpotent
   left-symmetric algebras", arXiv:2106.00336, https://arxiv.org/abs/2106.00336, DOI:
   https://doi.org/10.1016/j.geomphys.2021.104287. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_00336.Cohomology3D
public import Papers.arxiv_2106_00336.Models

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional 4D Central Extensions (`L^{3*}_{01}`, `L^{3*}_{02}`, `L^{3*}_{03}`)

Formalization of the shared 3D-to-4D central extension bridge together with Sections 1.4.2–1.4.4
of Adashev–Kaygorodov–Khudoyberdiyev–Sattarov (`arXiv:2106.00336`):

1. **Shared 3D-to-4D Bridge**: `algEquiv_centralExtension_of_coords`, `algAutOfMatrix`,
   `autMatrix`, and `centralExtension_one_isomorphic_of_nonNovikovOrbit`.
2. **Section 1.4.2 (`L^{3*}_{01}`)**: characterization of `Aut(L^{3*}_{01})`, cohomology action,
   exhaustion and pairwise separation of the 4 non-Novikov orbits (`L^4_{01}`–`L^4_{04}`).
3. **Section 1.4.3 (`L^{3*}_{02}`)**: characterization of `Aut(L^{3*}_{02})` (`φ₁, φ₂`),
   cohomology action under both branches, errata counterexamples and repairs for lines 648/652/658
   and 663–665, and orbit classification (`L^4_{05}`–`L^4_{08}`).
4. **Section 1.4.4 (`L^{3*}_{03}`)**: characterization of `Aut(L^{3*}_{03})`, cohomology action,
   and orbit classification (`L^4_{09}`, `L^4_{10}`).

Results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2106_00336

open AlgebraVariety
open scoped Matrix Papers.arxiv_2106_00336

public section

/-! ### 1. Shared 3D-to-4D Central Extension Bridge -/

section Bridge

private lemma fin5_ext {α : Type*} {f g : Fin 5 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f 2 = g 2) (h3 : f 3 = g 3) (h4 : f 4 = g 4) : f = g := by
  ext k; fin_cases k <;> assumption

private lemma fin6_ext {α : Type*} {f g : Fin 6 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f 2 = g 2) (h3 : f 3 = g 3) (h4 : f 4 = g 4) (h5 : f 5 = g 5) : f = g := by
  ext k; fin_cases k <;> assumption

private lemma zero_iff_of_mul_eq_mul {p q c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (heq : c₂ * q = c₁ * p) : p = 0 ↔ q = 0 :=
  ⟨fun hp ↦ (mul_eq_zero.mp (by rw [heq, hp, mul_zero])).resolve_left hc₂,
    fun hq ↦ (mul_eq_zero.mp (by rw [← heq, hq, mul_zero])).resolve_left hc₁⟩

/-- Constructs `CentralExtension θ ≃ₙₐ[ℂ] c₄.Alg` when `c₄` extends `c₃` by `θ` in the 4th
coordinate `e₄`. -/
def algEquiv_centralExtension_of_coords {c₃ : AlgStruct ℂ 3} {c₄ : AlgStruct ℂ 4}
    {θ : c₃.Alg →ₗ[ℂ] c₃.Alg →ₗ[ℂ] ℂ}
    (hbase : ∀ i j k : Fin 3, c₄ (i.castSucc, j.castSucc, k.castSucc) = c₃ (i, j, k))
    (hθ : ∀ i j : Fin 3, c₄ (i.castSucc, j.castSucc, 3) = θ (c₃.basisElem i) (c₃.basisElem j))
    (hann : ∀ i k : Fin 4, c₄ (3, i, k) = 0 ∧ c₄ (i, 3, k) = 0) :
    CentralExtension θ ≃ₙₐ[ℂ] c₄.Alg where
  toFun p := LinearMap.toBilinAlg c₄.toBilinMap ![p.fst.val 0, p.fst.val 1, p.fst.val 2, p.snd]
  invFun y := ⟨LinearMap.toBilinAlg c₃.toBilinMap ![y.val 0, y.val 1, y.val 2], y.val 3⟩
  left_inv _ := CentralExtension.ext (by ext k; fin_cases k <;> rfl) rfl
  right_inv _ := by ext k; fin_cases k <;> rfl
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> rfl
  map_mul' p q := LinearMap.BilinAlg.ext <| funext fun k ↦ by
    have hθ_eq : θ p.fst q.fst = ∑ i : Fin 3, ∑ j : Fin 3,
        p.fst.val i * q.fst.val j * θ (c₃.basisElem i) (c₃.basisElem j) := by
      have h := congrArg (fun f : c₃.Alg →ₗ[ℂ] c₃.Alg →ₗ[ℂ] ℂ ↦ f p.fst q.fst)
        ((bilinFormEquiv c₃).symm_apply_apply θ)
      simpa only [bilinFormEquiv_symm_apply, bilinFormEquiv_apply] using h.symm
    have hsum4 (f : Fin 4 → ℂ) : ∑ i : Fin 4, f i = (∑ i : Fin 3, f i.castSucc) + f 3 :=
      Fin.sum_univ_castSucc f
    have hvec (v : Fin 3 → ℂ) (s : ℂ) (i : Fin 3) :
        ![v 0, v 1, v 2, s] i.castSucc = v i := by fin_cases i <;> rfl
    change _ = (LinearMap.toBilinAlg c₄.toBilinMap ![p.fst.val 0, p.fst.val 1, p.fst.val 2, p.snd]
      * LinearMap.toBilinAlg c₄.toBilinMap ![q.fst.val 0, q.fst.val 1, q.fst.val 2, q.snd]).val k
    simp only [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply, LinearMap.toBilinAlg_val]
    rw [hsum4]; simp_rw [hsum4]
    simp only [(hann _ k).1, (hann _ k).2, mul_zero, Finset.sum_const_zero, add_zero, hvec]
    induction k using Fin.lastCases with
    | last =>
      change θ p.fst q.fst = _
      simpa only [show Fin.last 3 = (3 : Fin 4) from rfl, hθ] using hθ_eq
    | cast r => simp only [hvec, hbase]; rfl

/-- Coordinate evaluation of `algEquiv_centralExtension_of_coords`. -/
@[simp] theorem algEquiv_centralExtension_of_coords_val {c₃ : AlgStruct ℂ 3} {c₄ : AlgStruct ℂ 4}
    {θ : c₃.Alg →ₗ[ℂ] c₃.Alg →ₗ[ℂ] ℂ}
    (hbase : ∀ i j k : Fin 3, c₄ (i.castSucc, j.castSucc, k.castSucc) = c₃ (i, j, k))
    (hθ : ∀ i j : Fin 3, c₄ (i.castSucc, j.castSucc, 3) = θ (c₃.basisElem i) (c₃.basisElem j))
    (hann : ∀ i k : Fin 4, c₄ (3, i, k) = 0 ∧ c₄ (i, 3, k) = 0) (p : CentralExtension θ) :
    (algEquiv_centralExtension_of_coords hbase hθ hann p).val =
      ![p.fst.val 0, p.fst.val 1, p.fst.val 2, p.snd] := by rfl
/-- First component of `(algEquiv_centralExtension_of_coords ...).symm`. -/
@[simp] theorem algEquiv_centralExtension_of_coords_symm_fst_val {c₃ : AlgStruct ℂ 3}
    {c₄ : AlgStruct ℂ 4} {θ : c₃.Alg →ₗ[ℂ] c₃.Alg →ₗ[ℂ] ℂ}
    (hbase : ∀ i j k : Fin 3, c₄ (i.castSucc, j.castSucc, k.castSucc) = c₃ (i, j, k))
    (hθ : ∀ i j : Fin 3, c₄ (i.castSucc, j.castSucc, 3) = θ (c₃.basisElem i) (c₃.basisElem j))
    (hann : ∀ i k : Fin 4, c₄ (3, i, k) = 0 ∧ c₄ (i, 3, k) = 0) (y : c₄.Alg) :
    ((algEquiv_centralExtension_of_coords hbase hθ hann).symm y).fst.val =
      ![y.val 0, y.val 1, y.val 2] := by rfl
/-- Second component of `(algEquiv_centralExtension_of_coords ...).symm`. -/
@[simp] theorem algEquiv_centralExtension_of_coords_symm_snd {c₃ : AlgStruct ℂ 3}
    {c₄ : AlgStruct ℂ 4} {θ : c₃.Alg →ₗ[ℂ] c₃.Alg →ₗ[ℂ] ℂ}
    (hbase : ∀ i j k : Fin 3, c₄ (i.castSucc, j.castSucc, k.castSucc) = c₃ (i, j, k))
    (hθ : ∀ i j : Fin 3, c₄ (i.castSucc, j.castSucc, 3) = θ (c₃.basisElem i) (c₃.basisElem j))
    (hann : ∀ i k : Fin 4, c₄ (3, i, k) = 0 ∧ c₄ (i, 3, k) = 0) (y : c₄.Alg) :
    ((algEquiv_centralExtension_of_coords hbase hθ hann).symm y).snd = y.val 3 := by rfl

/-- Column matrix of an algebra automorphism `φ : c₃.Alg ≃ₙₐ[ℂ] c₃.Alg` in the standard basis
`c₃.basisElem`, with `(autMatrix φ) i j = (φ (c₃.basisElem j)).val i`. -/
def autMatrix {c₃ : AlgStruct ℂ 3} (φ : c₃.Alg ≃ₙₐ[ℂ] c₃.Alg) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ (φ (c₃.basisElem j)).val i
/-- Entry evaluation of `autMatrix`. -/
@[simp] theorem autMatrix_apply {c₃ : AlgStruct ℂ 3} (φ : c₃.Alg ≃ₙₐ[ℂ] c₃.Alg)
    (i j : Fin 3) : autMatrix φ i j = (φ (c₃.basisElem j)).val i := by rfl

private lemma alg_eq_sum_basis {c₃ : AlgStruct ℂ 3} (x : c₃.Alg) :
    x = ∑ j : Fin 3, x.val j • c₃.basisElem j := by
  ext m; fin_cases m <;> simp [Fin.sum_univ_three]

/-- Action of `φ` in coordinates is left multiplication by `autMatrix φ`. -/
theorem autMatrix_mulVec {c₃ : AlgStruct ℂ 3} (φ : c₃.Alg ≃ₙₐ[ℂ] c₃.Alg) (x : c₃.Alg) :
    (φ x).val = autMatrix φ *ᵥ x.val := by
  rw [alg_eq_sum_basis x, map_sum, Fin.sum_univ_three, Fin.sum_univ_three]
  ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

/-- `autMatrix φ * autMatrix φ.symm = 1`. -/
theorem autMatrix_mul_symm {c₃ : AlgStruct ℂ 3} (φ : c₃.Alg ≃ₙₐ[ℂ] c₃.Alg) :
    autMatrix φ * autMatrix φ.symm = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have h := congrArg (fun x : c₃.Alg ↦ x.val i) (φ.apply_symm_apply (c₃.basisElem j))
  rw [autMatrix_mulVec] at h
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using h

/-- Every automorphism matrix has nonzero determinant. -/
theorem autMatrix_det_ne_zero {c₃ : AlgStruct ℂ 3} (φ : c₃.Alg ≃ₙₐ[ℂ] c₃.Alg) :
    (autMatrix φ).det ≠ 0 := by
  intro h0; have h1 := congrArg Matrix.det (autMatrix_mul_symm φ)
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1; exact zero_ne_one h1

private lemma cocycle_eval_basis_mulVec {c₃ : AlgStruct ℂ 3} (θ : c₃.Alg →ₗ[ℂ] c₃.Alg →ₗ[ℂ] ℂ)
    (φ : c₃.Alg ≃ₙₐ[ℂ] c₃.Alg) (i j : Fin 3) :
    θ (φ (c₃.basisElem i)) (φ (c₃.basisElem j)) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        autMatrix φ a i * autMatrix φ b j * θ (c₃.basisElem a) (c₃.basisElem b) := by
  have h := congrArg (fun f : c₃.Alg →ₗ[ℂ] c₃.Alg →ₗ[ℂ] ℂ ↦
    f (φ (c₃.basisElem i)) (φ (c₃.basisElem j))) ((bilinFormEquiv c₃).symm_apply_apply θ)
  simpa only [bilinFormEquiv_symm_apply, bilinFormEquiv_apply, autMatrix_apply] using h.symm

/-- Converts an invertible `3 × 3` matrix preserving multiplication of `c₃` into an algebra
automorphism `c₃.Alg ≃ₙₐ[ℂ] c₃.Alg`. -/
noncomputable def algAutOfMatrix {c₃ : AlgStruct ℂ 3} (P : Matrix (Fin 3) (Fin 3) ℂ)
    (hdet : P.det ≠ 0) (hmul : ∀ i j k : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3, P a i * P b j * c₃ (a, b, k)) =
        ∑ r : Fin 3, P k r * c₃ (i, j, r)) : c₃.Alg ≃ₙₐ[ℂ] c₃.Alg where
  toFun x := LinearMap.toBilinAlg c₃.toBilinMap (P *ᵥ x.val)
  invFun y := LinearMap.toBilinAlg c₃.toBilinMap (P⁻¹ *ᵥ y.val)
  left_inv x := LinearMap.BilinAlg.ext <| show P⁻¹ *ᵥ (P *ᵥ x.val) = x.val by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  right_inv y := LinearMap.BilinAlg.ext <| show P *ᵥ (P⁻¹ *ᵥ y.val) = y.val by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  map_add' x y := LinearMap.BilinAlg.ext <|
    show P *ᵥ (x.val + y.val) = P *ᵥ x.val + P *ᵥ y.val by rw [Matrix.mulVec_add]
  map_smul' r x := LinearMap.BilinAlg.ext <|
    show P *ᵥ (r • x.val) = r • (P *ᵥ x.val) by rw [Matrix.mulVec_smul]
  map_mul' x y := LinearMap.BilinAlg.ext <| funext fun k ↦ by
    change (P *ᵥ (x * y).val) k = ((LinearMap.toBilinAlg c₃.toBilinMap (P *ᵥ x.val)) *
      (LinearMap.toBilinAlg c₃.toBilinMap (P *ᵥ y.val))).val k
    simp only [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply, LinearMap.toBilinAlg_val,
      Matrix.mulVec, dotProduct]
    trans ∑ i : Fin 3, ∑ j : Fin 3, x.val i * y.val j * ∑ r : Fin 3, P k r * c₃ (i, j, r)
    · simp only [Fin.sum_univ_three]; ring
    · simp_rw [← hmul _ _ k]; simp only [Fin.sum_univ_three]; ring

/-- Forward coordinate formula for `algAutOfMatrix`. -/
@[simp] theorem algAutOfMatrix_val {c₃ : AlgStruct ℂ 3} (P : Matrix (Fin 3) (Fin 3) ℂ)
    (hdet : P.det ≠ 0) (hmul : ∀ i j k : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3, P a i * P b j * c₃ (a, b, k)) =
        ∑ r : Fin 3, P k r * c₃ (i, j, r)) (x : c₃.Alg) :
    (algAutOfMatrix P hdet hmul x).val = P *ᵥ x.val := by rfl
/-- Inverse coordinate formula for `algAutOfMatrix`. -/
@[simp] theorem algAutOfMatrix_symm_val {c₃ : AlgStruct ℂ 3} (P : Matrix (Fin 3) (Fin 3) ℂ)
    (hdet : P.det ≠ 0) (hmul : ∀ i j k : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3, P a i * P b j * c₃ (a, b, k)) =
        ∑ r : Fin 3, P k r * c₃ (i, j, r)) (y : c₃.Alg) :
    ((algAutOfMatrix P hdet hmul).symm y).val = P⁻¹ *ᵥ y.val := by rfl
/-- Image of `c₃.basisElem j` under `algAutOfMatrix P hdet hmul` has `i`-th coordinate `P i j`. -/
@[simp] theorem algAutOfMatrix_basisElem_val {c₃ : AlgStruct ℂ 3} (P : Matrix (Fin 3) (Fin 3) ℂ)
    (hdet : P.det ≠ 0) (hmul : ∀ i j k : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3, P a i * P b j * c₃ (a, b, k)) =
        ∑ r : Fin 3, P k r * c₃ (i, j, r)) (i j : Fin 3) :
    (algAutOfMatrix P hdet hmul (c₃.basisElem j)).val i = P i j := by
  rw [algAutOfMatrix_val]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Equality of automorphisms `c₃.Alg ≃ₙₐ[ℂ] c₃.Alg` reduces to `autMatrix` equality. -/
theorem algAut_eq_of_autMatrix_eq {c₃ : AlgStruct ℂ 3} {φ ψ : c₃.Alg ≃ₙₐ[ℂ] c₃.Alg}
    (h : autMatrix φ = autMatrix ψ) : φ = ψ :=
  NonUnitalAlgEquiv.ext fun _ ↦ LinearMap.BilinAlg.ext <| by
    rw [autMatrix_mulVec, autMatrix_mulVec, h]

/-- Constructs the 1-dimensional Grassmannian element `span {[θ]} ∈ G_1(H²_L(A, ℂ))` from a
non-coboundary cocycle `θ`. -/
def grassmannianOneOfCocycle {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (θ : cocycles ℂ A ℂ)
    (hne : cohomMk ℂ A ℂ θ ≠ 0) : Grassmannian ℂ 1 (SecondCohomology ℂ A ℂ) :=
  ⟨Submodule.span ℂ {cohomMk ℂ A ℂ θ},
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _), finrank_span_singleton hne⟩

/-- Underlying submodule of `grassmannianOneOfCocycle`. -/
@[simp] theorem grassmannianOneOfCocycle_submodule {A : Type*} [NonUnitalNonAssocRing A]
    [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (θ : cocycles ℂ A ℂ)
    (hne : cohomMk ℂ A ℂ θ ≠ 0) :
    (grassmannianOneOfCocycle θ hne).submodule = Submodule.span ℂ {cohomMk ℂ A ℂ θ} := by rfl

private lemma grassmannianOne_exists_cocycle {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (W : Grassmannian ℂ 1 (SecondCohomology ℂ A ℂ)) :
    ∃ θ : cocycles ℂ A ℂ, cohomMk ℂ A ℂ θ ≠ 0 ∧
      W.submodule = Submodule.span ℂ {cohomMk ℂ A ℂ θ} := by
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Grassmannian.submodule_ne_bot_of_one_le W le_rfl)
  obtain ⟨θ, rfl⟩ := cohomMk_surjective ℂ A ℂ v
  exact ⟨θ, hv0, (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr hvW))
    (by rw [finrank_span_singleton hv0, W.finrank_submodule])).symm⟩

private lemma cohomOrbit_eq_of_action_smul {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    {W Wrep : Grassmannian ℂ 1 (SecondCohomology ℂ A ℂ)} {c crep : SecondCohomology ℂ A ℂ}
    (hW : W.submodule = Submodule.span ℂ {c}) (hWrep : Wrep.submodule = Submodule.span ℂ {crep})
    (φ : A ≃ₙₐ[ℂ] A) {a : ℂ} (ha : a ≠ 0) (hact : cohomAction φ c = a • crep) :
    cohomOrbit ℂ A 1 W = cohomOrbit ℂ A 1 Wrep := by
  refine (cohomOrbit_eq_iff W Wrep).mpr ⟨φ, Grassmannian.ext ?_⟩
  rw [cohomGrassmannAction_submodule, hW, Submodule.map_span, Set.image_singleton,
    LinearEquiv.coe_coe, hact, Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha), hWrep]

private lemma cohomGrassmannAction_span_singleton {A : Type*} [NonUnitalNonAssocRing A]
    [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    {W : Grassmannian ℂ 1 (SecondCohomology ℂ A ℂ)} {θ : cocycles ℂ A ℂ}
    (hspan : W.submodule = Submodule.span ℂ {cohomMk ℂ A ℂ θ}) (φ : A ≃ₙₐ[ℂ] A) :
    (cohomGrassmannAction ℂ A φ W).submodule =
      Submodule.span ℂ {cohomMk ℂ A ℂ (cocycleAction φ θ)} := by
  rw [cohomGrassmannAction_submodule, hspan, Submodule.map_span, Set.image_singleton,
    LinearEquiv.coe_coe, cohomAction_mk]

private lemma exists_action_smul_of_cohomOrbit_eq {A : Type*} [NonUnitalNonAssocRing A]
    [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    {W₁ W₂ : Grassmannian ℂ 1 (SecondCohomology ℂ A ℂ)}
    {c₁ c₂ : SecondCohomology ℂ A ℂ} (hc₁ : c₁ ≠ 0)
    (hW₁ : W₁.submodule = Submodule.span ℂ {c₁}) (hW₂ : W₂.submodule = Submodule.span ℂ {c₂})
    (horb : cohomOrbit ℂ A 1 W₁ = cohomOrbit ℂ A 1 W₂) :
    ∃ (φ : A ≃ₙₐ[ℂ] A) (a : ℂ), a ≠ 0 ∧ cohomAction φ c₁ = a • c₂ := by
  obtain ⟨φ, hφ⟩ := (cohomOrbit_eq_iff W₁ W₂).mp horb
  have hmem : cohomAction φ c₁ ∈ W₂.submodule := by
    rw [← hφ, cohomGrassmannAction_submodule]
    exact Submodule.mem_map_of_mem (hW₁ ▸ Submodule.subset_span rfl)
  rcases (hW₂ ▸ Submodule.mem_span_singleton).mp hmem with ⟨a, ha⟩
  exact ⟨φ, a, fun h0 ↦ hc₁ ((cohomAction (V := ℂ) φ).injective
    (by rw [← ha, h0, zero_smul, map_zero])), ha.symm⟩

private lemma coordCocycle_singleton_eq {A : Type*} [AddCommGroup A] [Module ℂ A]
    (θ : A →ₗ[ℂ] A →ₗ[ℂ] ℂ) : coordCocycle (Module.Basis.singleton (Fin 1) ℂ) θ 0 = θ := by
  ext x y; rw [coordCocycle_apply, Module.Basis.coord_apply, Module.Basis.singleton_repr]

private lemma span_singleton_eq_span_range_coordCocycle {A : Type*} [NonUnitalNonAssocRing A]
    [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (θ : cocycles ℂ A ℂ) :
    Submodule.span ℂ {cohomMk ℂ A ℂ θ} = Submodule.span ℂ (Set.range fun j : Fin 1 ↦
      cohomMk ℂ A ℂ ⟨coordCocycle (Module.Basis.singleton (Fin 1) ℂ) θ.1 j,
        coordCocycle_mem_cocycles (Module.Basis.singleton (Fin 1) ℂ) θ.2 j⟩) := by
  rw [Set.range_unique]; congr 3; exact Subtype.ext (coordCocycle_singleton_eq θ.1).symm

private lemma mem_nonSplit_of_span_singleton {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    {W : Grassmannian ℂ 1 (SecondCohomology ℂ A ℂ)} {θ : cocycles ℂ A ℂ}
    (hgood : W ∈ goodGrassmannian ℂ A 1)
    (hspan : W.submodule = Submodule.span ℂ {cohomMk ℂ A ℂ θ}) :
    ∃ hns : θ.1 ∈ nonSplitExtensionCocycles ℂ A ℂ,
      W = cocycleGrassmannian (Module.Basis.singleton (Fin 1) ℂ) hns := by
  let eℂ := Module.Basis.singleton (Fin 1) ℂ
  have hspan' : W.submodule = Submodule.span ℂ (Set.range fun j : Fin 1 ↦
      cohomMk ℂ A ℂ ⟨coordCocycle eℂ θ.1 j, coordCocycle_mem_cocycles eℂ θ.2 j⟩) :=
    hspan.trans (span_singleton_eq_span_range_coordCocycle θ)
  exact ⟨(mem_nonSplitExtensionCocycles_iff_goodGrassmannian eℂ θ.2).mpr ⟨W, hgood, hspan'⟩,
    Grassmannian.ext (by rw [cocycleGrassmannian_submodule]; exact hspan')⟩

/-- Shared 1-dimensional non-Novikov central extension classification helper: given a family of
representative cocycles `reps` whose Grassmannian lines `Wrep` cover `U₁(A)` up to `Aut(A)` and
correspond to 4D models `models`, every non-split 1-dimensional non-Novikov central extension of
`A` is isomorphic to some `(models i).Alg`. -/
theorem centralExtension_one_isomorphic_of_nonNovikovOrbit
    {A : Type*} [LeftNovikovRing A] [LeftNovikovAlgebra ℂ A]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (hdim : Module.finrank ℂ V = 1)
    {θ : A →ₗ[ℂ] A →ₗ[ℂ] V} (hθ : θ ∈ nonSplitExtensionCocycles ℂ A V)
    (hnotNov : ¬ IsNovikovMul (CentralExtension θ)) {ι : Type*} (reps : ι → cocycles ℂ A ℂ)
    (Wrep : ι → Grassmannian ℂ 1 (SecondCohomology ℂ A ℂ))
    (hWrep_sub : ∀ i, (Wrep i).submodule = Submodule.span ℂ {cohomMk ℂ A ℂ (reps i)})
    (hWrep_good : ∀ i, Wrep i ∈ goodGrassmannian ℂ A 1)
    (hcover : ∀ W ∈ nonNovikovGoodGrassmannian ℂ A 1,
      ∃ i : ι, cohomOrbit ℂ A 1 W = cohomOrbit ℂ A 1 (Wrep i))
    (models : ι → AlgStruct ℂ 4)
    (hmodels : ∀ i, Nonempty (CentralExtension (reps i).1 ≃ₙₐ[ℂ] (models i).Alg)) :
    ∃ i : ι, Nonempty (CentralExtension θ ≃ₙₐ[ℂ] (models i).Alg) := by
  let _ : Module.Finite ℂ V := Module.finite_of_finrank_eq_succ hdim
  let eV : Module.Basis (Fin 1) ℂ V := Module.finBasisOfFinrankEq ℂ V hdim
  let eℂ : Module.Basis (Fin 1) ℂ ℂ := Module.Basis.singleton (Fin 1) ℂ
  let θ₀ : A →ₗ[ℂ] A →ₗ[ℂ] ℂ := coordCocycle eV θ 0
  let E₀ : CentralExtension θ ≃ₙₐ[ℂ] CentralExtension θ₀ :=
    { toFun := fun p ↦ ⟨p.fst, eV.coord 0 p.snd⟩
      invFun := fun q ↦ ⟨q.fst, q.snd • eV 0⟩
      left_inv := fun p ↦ CentralExtension.ext rfl
        (by simpa [Fin.sum_univ_one] using eV.sum_repr p.snd)
      right_inv := fun q ↦ CentralExtension.ext rfl (by simp)
      map_add' := fun _ _ ↦ CentralExtension.ext rfl (map_add _ _ _)
      map_smul' := fun r _ ↦ CentralExtension.ext rfl (map_smul _ r _)
      map_mul' := fun _ _ ↦ CentralExtension.ext rfl (coordCocycle_apply eV θ 0 _ _).symm }
  have hθ_mem := (mem_nonSplitExtensionCocycles_iff).mp hθ
  have hθ₀ : θ₀ ∈ nonSplitExtensionCocycles ℂ A ℂ := by
    rw [mem_nonSplitExtensionCocycles_iff]
    refine ⟨coordCocycle_mem_cocycles eV hθ_mem.1 0, ?_, ?_⟩
    · exact ((annihilatorBilin_eq_iInf_coord eV θ).trans
        (iInf_unique (f := fun i : Fin 1 ↦ annihilatorBilin ℂ (coordCocycle eV θ i)))).symm ▸
        hθ_mem.2.1
    · rw [isNonSplitCentralExtension_iff ℂ, ← hasAnnihilatorComponent_congr E₀]
      exact (isNonSplitCentralExtension_iff ℂ _).mp hθ_mem.2.2
  let W : Grassmannian ℂ 1 (SecondCohomology ℂ A ℂ) := cocycleGrassmannian eV hθ
  have hW_eq : W = cocycleGrassmannian eℂ hθ₀ := Grassmannian.ext <| by
    rw [cocycleGrassmannian_submodule, cocycleGrassmannian_submodule,
      Set.range_unique, Set.range_unique]
    congr 3; ext x y; simp [θ₀, coordCocycle_apply, eℂ, Module.Basis.coord_apply]
  obtain ⟨i, hi⟩ :=
    hcover W ((cocycleGrassmannian_mem_nonNovikovGoodGrassmannian_iff eV hθ).mpr hnotNov)
  obtain ⟨hrep_i, hWrep_eq⟩ := mem_nonSplit_of_span_singleton (hWrep_good i) (hWrep_sub i)
  obtain ⟨E₁⟩ := (nonempty_algEquiv_centralExtension_iff_cohomOrbit_eq eℂ hθ₀ hrep_i).mpr
    (hW_eq ▸ hWrep_eq ▸ hi)
  obtain ⟨E₂⟩ := hmodels i; exact ⟨i, ⟨E₀.trans (E₁.trans E₂)⟩⟩

private lemma goodGrassmannian_of_mem_nonNovikov {A : Type*} [LeftNovikovRing A]
    [LeftNovikovAlgebra ℂ A] {W : Grassmannian ℂ 1 (SecondCohomology ℂ A ℂ)}
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ A 1) : W ∈ goodGrassmannian ℂ A 1 :=
  (novikovGoodGrassmannian_union_nonNovikov ℂ A 1) ▸ Or.inr hW

private lemma not_mem_novikovCocycles_of_mem_nonNovikov {A : Type*} [LeftNovikovRing A]
    [LeftNovikovAlgebra ℂ A] {W : Grassmannian ℂ 1 (SecondCohomology ℂ A ℂ)}
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ A 1) {θ : cocycles ℂ A ℂ}
    (hspan : W.submodule = Submodule.span ℂ {cohomMk ℂ A ℂ θ}) :
    θ.1 ∉ novikovCocycles ℂ A ℂ := by
  obtain ⟨hθ_ns, hWeq⟩ :=
    mem_nonSplit_of_span_singleton (goodGrassmannian_of_mem_nonNovikov hW) hspan
  exact fun hN ↦ (cocycleGrassmannian_mem_nonNovikovGoodGrassmannian_iff _ hθ_ns).mp
    (hWeq ▸ hW) ((isNovikovMul_centralExtension_iff θ.2).mpr hN)

private lemma mem_nonNovikovGoodGrassmannian_of_rep {A : Type*} [LeftNovikovRing A]
    [LeftNovikovAlgebra ℂ A] {W : Grassmannian ℂ 1 (SecondCohomology ℂ A ℂ)}
    {θ : cocycles ℂ A ℂ} (hspan : W.submodule = Submodule.span ℂ {cohomMk ℂ A ℂ θ})
    (hAnn : annihilatorBilin ℂ θ.1 ⊓ NonAssocAlgebra.annihilator ℂ A = ⊥)
    (hnotNov : θ.1 ∉ novikovCocycles ℂ A ℂ) : W ∈ nonNovikovGoodGrassmannian ℂ A 1 := by
  have hgood : W ∈ goodGrassmannian ℂ A 1 := by
    rw [mem_goodGrassmannian_iff, hspan, ← Set.range_unique (f := fun _ : Fin 1 ↦ cohomMk ℂ A ℂ θ),
      cohomAnnihilator_span_eq, iInf_const, hAnn]
  obtain ⟨_, hWeq⟩ := mem_nonSplit_of_span_singleton hgood hspan
  rw [hWeq, cocycleGrassmannian_mem_nonNovikovGoodGrassmannian_iff]
  exact fun hN ↦ hnotNov ((isNovikovMul_centralExtension_iff θ.2).mp hN)

/-- Translates `centralExtension_one_isomorphic_of_nonNovikovOrbit` to `Isomorphic` on `AlgStruct`
models. -/
theorem isomorphic_of_algEquiv_centralExtension_one
    {A : Type*} [LeftNovikovRing A] [LeftNovikovAlgebra ℂ A]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (hdim : Module.finrank ℂ V = 1)
    {θ : A →ₗ[ℂ] A →ₗ[ℂ] V} (hθ : θ ∈ nonSplitExtensionCocycles ℂ A V)
    (hnotNov : ¬ IsNovikovMul (CentralExtension θ))
    {c₄ : AlgStruct ℂ 4} (hc₄ : Nonempty (c₄.Alg ≃ₙₐ[ℂ] CentralExtension θ))
    {ι : Type*} (reps : ι → cocycles ℂ A ℂ)
    (Wrep : ι → Grassmannian ℂ 1 (SecondCohomology ℂ A ℂ))
    (hWrep_sub : ∀ i, (Wrep i).submodule = Submodule.span ℂ {cohomMk ℂ A ℂ (reps i)})
    (hWrep_good : ∀ i, Wrep i ∈ goodGrassmannian ℂ A 1)
    (hcover : ∀ W ∈ nonNovikovGoodGrassmannian ℂ A 1,
      ∃ i : ι, cohomOrbit ℂ A 1 W = cohomOrbit ℂ A 1 (Wrep i))
    (models : ι → AlgStruct ℂ 4)
    (hmodels : ∀ i, Nonempty (CentralExtension (reps i).1 ≃ₙₐ[ℂ] (models i).Alg)) :
    ∃ i : ι, Isomorphic c₄ (models i) := by
  obtain ⟨i, ⟨E⟩⟩ := centralExtension_one_isomorphic_of_nonNovikovOrbit hdim hθ hnotNov
    reps Wrep hWrep_sub hWrep_good hcover models hmodels
  exact ⟨i, isomorphic_iff_nonempty_algEquiv.mpr ⟨(Classical.choice hc₄).trans E⟩⟩

/-- Distinct `Aut(A)`-orbits in `T₁(A)` give non-isomorphic 4D central extension models. -/
theorem not_isomorphic_of_cohomOrbit_ne
    {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] {ι : Type*} (reps : ι → cocycles ℂ A ℂ)
    (Wrep : ι → Grassmannian ℂ 1 (SecondCohomology ℂ A ℂ))
    (hWrep_sub : ∀ i, (Wrep i).submodule = Submodule.span ℂ {cohomMk ℂ A ℂ (reps i)})
    (hWrep_good : ∀ i, Wrep i ∈ goodGrassmannian ℂ A 1) (models : ι → AlgStruct ℂ 4)
    (hmodels : ∀ i, Nonempty (CentralExtension (reps i).1 ≃ₙₐ[ℂ] (models i).Alg))
    {i j : ι} (hne : cohomOrbit ℂ A 1 (Wrep i) ≠ cohomOrbit ℂ A 1 (Wrep j)) :
    ¬ Isomorphic (models i) (models j) := by
  intro hiso; obtain ⟨E⟩ := isomorphic_iff_nonempty_algEquiv.mp hiso
  obtain ⟨Ei⟩ := hmodels i; obtain ⟨Ej⟩ := hmodels j
  obtain ⟨hns_i, hWi⟩ := mem_nonSplit_of_span_singleton (hWrep_good i) (hWrep_sub i)
  obtain ⟨hns_j, hWj⟩ := mem_nonSplit_of_span_singleton (hWrep_good j) (hWrep_sub j)
  exact hne <| hWi ▸ hWj ▸ (nonempty_algEquiv_centralExtension_iff_cohomOrbit_eq
    (Module.Basis.singleton (Fin 1) ℂ) hns_i hns_j).mp ⟨Ei.trans (E.trans Ej.symm)⟩

end Bridge

/-! ### 2. Section 1.4.2: Central Extensions of `L^{3*}_{01}` -/

section Sec142

/-- Matrix of an automorphism of `L^{3*}_{01}` (`main.tex:506-511`). -/
def L3s_01_autMatrix (x y z u t : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![x, 0, 0; y, x ^ 2, u; z, 0, t]
/-- Definitional unfolding of `L3s_01_autMatrix`. -/
theorem L3s_01_autMatrix_def (x y z u t : ℂ) :
    L3s_01_autMatrix x y z u t = !![x, 0, 0; y, x ^ 2, u; z, 0, t] := by rfl
/-- Coordinate formula for `L3s_01_autMatrix`. -/
@[simp] theorem L3s_01_autMatrix_apply (x y z u t : ℂ) (i j : Fin 3) :
    L3s_01_autMatrix x y z u t i j = !![x, 0, 0; y, x ^ 2, u; z, 0, t] i j := by rfl
/-- Determinant of `L3s_01_autMatrix x y z u t` is `x ^ 3 * t`. -/
theorem L3s_01_autMatrix_det (x y z u t : ℂ) :
    (L3s_01_autMatrix x y z u t).det = x ^ 3 * t := by
  conv_lhs => rw [L3s_01_autMatrix_def, Matrix.det_fin_three]; simp
  ring

/-- Constructs an automorphism of `L^{3*}_{01}` from parameters `x ≠ 0, t ≠ 0, y, z, u`. -/
noncomputable def L3s_01_aut (x y z u t : ℂ) (hx : x ≠ 0) (ht : t ≠ 0) :
    L3s_01.Alg ≃ₙₐ[ℂ] L3s_01.Alg :=
  algAutOfMatrix (L3s_01_autMatrix x y z u t)
    (by rw [L3s_01_autMatrix_det]; exact mul_ne_zero (pow_ne_zero 3 hx) ht)
    (fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_three, sq])
/-- Action of `L3s_01_aut` on vectors. -/
@[simp] theorem L3s_01_aut_val (x y z u t : ℂ) (hx : x ≠ 0) (ht : t ≠ 0) (v : L3s_01.Alg) :
    (L3s_01_aut x y z u t hx ht v).val = L3s_01_autMatrix x y z u t *ᵥ v.val := by rfl
/-- Basis image coordinates of `L3s_01_aut`. -/
@[simp] theorem L3s_01_aut_basisElem_val (x y z u t : ℂ) (hx : x ≠ 0) (ht : t ≠ 0) (i j : Fin 3) :
    (L3s_01_aut x y z u t hx ht (L3s_01.basisElem j)).val i =
      L3s_01_autMatrix x y z u t i j := algAutOfMatrix_basisElem_val _ _ _ i j
/-- Matrix of `L3s_01_aut`. -/
@[simp] theorem autMatrix_L3s_01_aut (x y z u t : ℂ) (hx : x ≠ 0) (ht : t ≠ 0) :
    autMatrix (L3s_01_aut x y z u t hx ht) = L3s_01_autMatrix x y z u t := by
  ext i j; simp [L3s_01_aut]

/-- Exact characterization of `Aut(L^{3*}_{01})`: every automorphism has matrix
`[[x, 0, 0], [y, x^2, u], [z, 0, t]]` with `x ≠ 0` and `t ≠ 0`. -/
theorem L3s_01_aut_characterization (φ : L3s_01.Alg ≃ₙₐ[ℂ] L3s_01.Alg) :
    ∃ (x y z u t : ℂ) (hx : x ≠ 0) (ht : t ≠ 0), φ = L3s_01_aut x y z u t hx ht := by
  let M := autMatrix φ
  have h0j (j : Fin 3) (hj : j = 1 ∨ j = 2) : M 0 j = 0 := by
    have hAnn : φ (L3s_01.basisElem j) ∈ NonAssocAlgebra.annihilator ℂ L3s_01.Alg :=
      NonAssocAlgebra.annihilator_map φ ▸ Submodule.mem_map_of_mem
        (L3s_01_annihilator ▸ Submodule.subset_span (by rcases hj with rfl | rfl <;> simp))
    rcases (L3s_01_annihilator ▸ Submodule.mem_span_pair).mp hAnn with ⟨a, b, hab⟩
    simpa [M] using congrArg (fun v : L3s_01.Alg ↦ v.val 0) hab.symm
  have hmul00 : φ (L3s_01.basisElem 0) * φ (L3s_01.basisElem 0) = φ (L3s_01.basisElem 1) := by
    rw [← map_mul]; congr 1
    ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]
  have h11 : M 1 1 = (M 0 0) ^ 2 := by
    simpa [M, LinearMap.BilinAlg.mul_val, Fin.sum_univ_three, sq] using
      (congrArg (fun v : L3s_01.Alg ↦ v.val 1) hmul00).symm
  have h21 : M 2 1 = 0 := by
    simpa [M, LinearMap.BilinAlg.mul_val, Fin.sum_univ_three] using
      (congrArg (fun v : L3s_01.Alg ↦ v.val 2) hmul00).symm
  have hM : M = L3s_01_autMatrix (M 0 0) (M 1 0) (M 2 0) (M 1 2) (M 2 2) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [h0j 1 (Or.inl rfl), h0j 2 (Or.inr rfl), h11, h21]
  have hdet : (M 0 0) ^ 3 * M 2 2 ≠ 0 := fun h0 ↦ autMatrix_det_ne_zero φ
    (by change M.det = 0; rw [hM, L3s_01_autMatrix_det, h0])
  refine ⟨M 0 0, M 1 0, M 2 0, M 1 2, M 2 2, fun h0 ↦ hdet (by simp [h0]),
    fun h0 ↦ hdet (by simp [h0]),
    algAut_eq_of_autMatrix_eq (by simpa [autMatrix_L3s_01_aut] using hM)⟩

/-- Action of `L3s_01_aut x y z u t` on cocycle coordinates (`main.tex:532-539`). -/
theorem L3s_01_coords_cocycleAction (x y z u t : ℂ) (hx : x ≠ 0) (ht : t ≠ 0)
    (θ : cocycles ℂ L3s_01.Alg ℂ) :
    let α := L3s_01_coords θ.1
    L3s_01_coords (cocycleAction (L3s_01_aut x y z u t hx ht) θ).1 =
      ![α 0 * x ^ 3, α 0 * x * u + α 1 * x * t + α 4 * z * t + α 5 * y * t,
        α 2 * x ^ 3 + α 5 * x ^ 2 * z,
        α 2 * x * u + α 3 * x * t + α 4 * z * t + α 5 * z * u,
        α 4 * t ^ 2 + α 5 * t * u, α 5 * x ^ 2 * t] := by
  have hc := L3s_01_mem_cocycles_iff.mp θ.2
  simp only [L3s_01_coords_apply, cocycleAction_coe, bilinAction_apply, cocycle_eval_basis_mulVec,
    autMatrix_L3s_01_aut, Fin.sum_univ_three, L3s_01_autMatrix_apply]
  refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> · simp [hc.1, hc.2]; ring

/-- Representative cocycles for the four `Aut(L^{3*}_{01})`-orbits on `U₁(L^{3*}_{01})`. -/
def L3s_01_rep (i : Fin 4) : cocycles ℂ L3s_01.Alg ℂ := match i with
  | 0 => L3s_01_basisCocycles 0 + L3s_01_basisCocycles 3 + L3s_01_basisCocycles 5
  | 1 => L3s_01_basisCocycles 3 + L3s_01_basisCocycles 5
  | 2 => L3s_01_basisCocycles 0 + L3s_01_basisCocycles 5
  | 3 => L3s_01_basisCocycles 5
/-- Coordinates of `L3s_01_rep`. -/
theorem L3s_01_coords_rep (i : Fin 4) :
    L3s_01_coords (L3s_01_rep i).1 = match i with
      | 0 => ![1, 0, 0, 1, 0, 1] | 1 => ![0, 0, 0, 1, 0, 1]
      | 2 => ![1, 0, 0, 0, 0, 1] | 3 => ![0, 0, 0, 0, 0, 1] := by
  fin_cases i <;> refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [L3s_01_rep]

private lemma L3s_01_cohomMk_rep_ne_zero (i : Fin 4) :
    cohomMk ℂ L3s_01.Alg ℂ (L3s_01_rep i) ≠ 0 := by
  intro h; have h1 := congrFun (congrArg L3s_01_cohomEquiv h) 5
  rw [L3s_01_cohomEquiv_mk, L3s_01_coords_rep, map_zero] at h1
  fin_cases i <;> exact one_ne_zero h1

/-- Representative 1D subspaces `W₀₁..W₀₄` in `U₁(L^{3*}_{01})`. -/
def L3s_01_W (i : Fin 4) : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_01.Alg ℂ) :=
  grassmannianOneOfCocycle (L3s_01_rep i) (L3s_01_cohomMk_rep_ne_zero i)
/-- Underlying submodule of `L3s_01_W`. -/
@[simp] theorem L3s_01_W_submodule (i : Fin 4) :
    (L3s_01_W i).submodule = Submodule.span ℂ {cohomMk ℂ L3s_01.Alg ℂ (L3s_01_rep i)} := by rfl

/-- Each `L3s_01_W i` belongs to the non-Novikov good Grassmannian `U₁(L^{3*}_{01})`. -/
theorem L3s_01_W_mem (i : Fin 4) : L3s_01_W i ∈ nonNovikovGoodGrassmannian ℂ L3s_01.Alg 1 := by
  refine mem_nonNovikovGoodGrassmannian_of_rep (L3s_01_W_submodule i) (eq_bot_iff.mpr ?_) ?_
  · intro x ⟨hxθ, hxA⟩
    have hθ := mem_annihilatorBilin_iff.mp hxθ
    rcases (L3s_01_annihilator ▸ Submodule.mem_span_pair).mp hxA with ⟨a, b, rfl⟩
    have ha0 : a = 0 := by fin_cases i <;> simpa [L3s_01_rep] using (hθ (L3s_01.basisElem 2)).1
    have hb0 : b = 0 := by fin_cases i <;> simpa [L3s_01_rep] using (hθ (L3s_01.basisElem 1)).2
    simp [ha0, hb0]
  · intro hN; have h12 := (L3s_01_mem_novikovCocycles_iff.mp hN).2.2
    fin_cases i <;> simp [L3s_01_rep] at h12

/-- Target 4D non-Novikov models `L^4_{01}`–`L^4_{04}` for `L^{3*}_{01}`. -/
def L3s_01_model (i : Fin 4) : AlgStruct ℂ 4 :=
  match i with | 0 => L4_01 | 1 => L4_02 | 2 => L4_03 | 3 => L4_04
/-- Definitional values of `L3s_01_model`. -/
@[simp] theorem L3s_01_model_apply (i : Fin 4) :
    L3s_01_model i = match i with | 0 => L4_01 | 1 => L4_02 | 2 => L4_03 | 3 => L4_04 := by rfl

/-- Each representative central extension of `L^{3*}_{01}` is isomorphic to
`L^4_{01}`–`L^4_{04}`. -/
def L3s_01_centralExtension_equiv_model (i : Fin 4) :
    CentralExtension (L3s_01_rep i).1 ≃ₙₐ[ℂ] (L3s_01_model i).Alg :=
  algEquiv_centralExtension_of_coords
    (fun a b d ↦ by fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases d <;> simp)
    (fun a b ↦ by fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [L3s_01_rep])
    (fun a d ↦ by fin_cases i <;> fin_cases a <;> fin_cases d <;> simp)

/-- For any `W ∈ U₁(L^{3*}_{01})` with `W = span {[θ]}`, the `Δ_{23}`-coordinate `α₆` is
nonzero (`main.tex:541`). -/
theorem L3s_01_nonNovikov_alpha6_ne_zero
    {W : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_01.Alg ℂ)}
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ L3s_01.Alg 1)
    {θ : cocycles ℂ L3s_01.Alg ℂ}
    (hspan : W.submodule = Submodule.span ℂ {cohomMk ℂ L3s_01.Alg ℂ θ}) :
    L3s_01_coords θ.1 5 ≠ 0 := by
  intro h5; apply not_mem_novikovCocycles_of_mem_nonNovikov hW hspan
  rw [L3s_01_mem_novikovCocycles_iff]
  have hc := L3s_01_mem_cocycles_iff.mp θ.2; exact ⟨hc.1, hc.2, by simpa using h5⟩

/-- Orbit equality classification on `U₁(L^{3*}_{01})` (`main.tex:542-559`). -/
theorem L3s_01_nonNovikov_cohomOrbit_eq
    (W : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_01.Alg ℂ))
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ L3s_01.Alg 1) :
    ∃ i : Fin 4, cohomOrbit ℂ L3s_01.Alg 1 W = cohomOrbit ℂ L3s_01.Alg 1 (L3s_01_W i) := by
  obtain ⟨θ, _, hspan⟩ := grassmannianOne_exists_cocycle W
  set α := L3s_01_coords θ.1
  have hα5 : α 5 ≠ 0 := L3s_01_nonNovikov_alpha6_ne_zero hW hspan
  let z_of (x : ℂ) := -(α 2 * x) / α 5; let u_of (t : ℂ) := -(α 4 * t) / α 5
  let y_of (x : ℂ) := (α 2 * α 4 + α 0 * α 4 - α 1 * α 5) * x / α 5 ^ 2
  have hstep (x t : ℂ) (hx : x ≠ 0) (ht : t ≠ 0) :
      L3s_01_coords (cocycleAction (L3s_01_aut x (y_of x) (z_of x) (u_of t) t hx ht) θ).1 =
        ![α 0 * x ^ 3, 0, 0, (α 3 * α 5 - α 2 * α 4) * x * t / α 5, 0, α 5 * x ^ 2 * t] := by
    rw [L3s_01_coords_cocycleAction]
    refine fin6_ext rfl ?_ ?_ ?_ ?_ rfl <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      (dsimp only [z_of, u_of, y_of]; field_simp [hα5]; ring)
  set D := α 3 * α 5 - α 2 * α 4
  have hact {i : Fin 4} {x t a : ℂ} (hx : x ≠ 0) (ht : t ≠ 0) (ha : a ≠ 0)
      (h : ![α 0 * x ^ 3, 0, 0, D * x * t / α 5, 0, α 5 * x ^ 2 * t] =
        a • L3s_01_coords (L3s_01_rep i).1) :
      cohomOrbit ℂ L3s_01.Alg 1 W = cohomOrbit ℂ L3s_01.Alg 1 (L3s_01_W i) :=
    cohomOrbit_eq_of_action_smul hspan (L3s_01_W_submodule i) _ ha (L3s_01_cohomEquiv.injective
      (by rw [map_smul, L3s_01_cohomEquiv_mk, cohomAction_mk, L3s_01_cohomEquiv_mk,
        hstep x t hx ht, h]))
  by_cases h0 : α 0 = 0 <;> by_cases hD : D = 0
  · refine ⟨3, hact one_ne_zero one_ne_zero hα5 ?_⟩
    rw [L3s_01_coords_rep]; refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [h0, hD]
  · refine ⟨1, hact (div_ne_zero hD (pow_ne_zero 2 hα5)) one_ne_zero
      (div_ne_zero (pow_ne_zero 2 hD) (pow_ne_zero 3 hα5)) ?_⟩
    rw [L3s_01_coords_rep]; refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [h0] <;> field_simp [hα5]
  · refine ⟨2, hact one_ne_zero (div_ne_zero h0 hα5) h0 ?_⟩
    rw [L3s_01_coords_rep]; refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [hD]; field_simp [hα5]
  · refine ⟨0, hact (div_ne_zero hD (pow_ne_zero 2 hα5))
      (div_ne_zero (mul_ne_zero h0 hD) (pow_ne_zero 3 hα5))
      (div_ne_zero (mul_ne_zero h0 (pow_ne_zero 3 hD)) (pow_ne_zero 6 hα5)) ?_⟩
    rw [L3s_01_coords_rep]; refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> field_simp [hα5]

/-- Exhaustion of `Aut(L^{3*}_{01})`-orbits on `U₁(L^{3*}_{01})` (`main.tex:542-559`). -/
theorem L3s_01_nonNovikov_orbit_exhaustive
    (W : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_01.Alg ℂ))
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ L3s_01.Alg 1) :
    ∃ i : Fin 4, W ∈ cohomOrbit ℂ L3s_01.Alg 1 (L3s_01_W i) :=
  let ⟨i, hi⟩ := L3s_01_nonNovikov_cohomOrbit_eq W hW; ⟨i, hi ▸ mem_cohomOrbit_self W⟩

private lemma L3s_01_invariants_of_cohomOrbit_eq {i j : Fin 4}
    (horb : cohomOrbit ℂ L3s_01.Alg 1 (L3s_01_W i) = cohomOrbit ℂ L3s_01.Alg 1 (L3s_01_W j)) :
    (L3s_01_coords (L3s_01_rep i).1 0 = 0 ↔ L3s_01_coords (L3s_01_rep j).1 0 = 0) ∧
    (L3s_01_coords (L3s_01_rep i).1 3 * L3s_01_coords (L3s_01_rep i).1 5 -
      L3s_01_coords (L3s_01_rep i).1 2 * L3s_01_coords (L3s_01_rep i).1 4 = 0 ↔
      L3s_01_coords (L3s_01_rep j).1 3 * L3s_01_coords (L3s_01_rep j).1 5 -
      L3s_01_coords (L3s_01_rep j).1 2 * L3s_01_coords (L3s_01_rep j).1 4 = 0) := by
  obtain ⟨φ, a, ha, hact⟩ := exists_action_smul_of_cohomOrbit_eq
    (L3s_01_cohomMk_rep_ne_zero i) (L3s_01_W_submodule i) (L3s_01_W_submodule j) horb
  obtain ⟨x, y, z, u, t, hx, ht, rfl⟩ := L3s_01_aut_characterization φ
  have hco := congrArg L3s_01_cohomEquiv hact
  rw [map_smul, L3s_01_cohomEquiv_mk, cohomAction_mk, L3s_01_cohomEquiv_mk,
    L3s_01_coords_cocycleAction] at hco
  set αi := L3s_01_coords (L3s_01_rep i).1; set αj := L3s_01_coords (L3s_01_rep j).1
  have h0 := (congrFun hco 0).symm; have h2 := (congrFun hco 2).symm
  have h3 := (congrFun hco 3).symm; have h4 := (congrFun hco 4).symm
  have h5 := (congrFun hco 5).symm
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val] at h0 h2 h3 h4 h5
  refine ⟨zero_iff_of_mul_eq_mul (pow_ne_zero 3 hx) ha (by simpa [mul_comm] using h0),
    zero_iff_of_mul_eq_mul (mul_ne_zero (pow_ne_zero 3 hx) (pow_ne_zero 2 ht))
      (pow_ne_zero 2 ha) ?_⟩
  rw [show a ^ 2 * (αj 3 * αj 5 - αj 2 * αj 4) =
    (a * αj 3) * (a * αj 5) - (a * αj 2) * (a * αj 4) by ring, h3, h5, h2, h4]; ring

/-- All four `Aut(L^{3*}_{01})`-orbits `W₀₁..W₀₄` are pairwise distinct (`main.tex:561-566`). -/
theorem L3s_01_cohomOrbit_pairwise_distinct {i j : Fin 4} (hij : i ≠ j) :
    cohomOrbit ℂ L3s_01.Alg 1 (L3s_01_W i) ≠ cohomOrbit ℂ L3s_01.Alg 1 (L3s_01_W j) := by
  intro horb; have hinv := L3s_01_invariants_of_cohomOrbit_eq horb
  rw [L3s_01_coords_rep, L3s_01_coords_rep] at hinv
  fin_cases i <;> fin_cases j <;> simp at hij hinv

/-- Classification of all non-split 1-dimensional non-Novikov central extensions of `L^{3*}_{01}`
into `{L^4_{01}, L^4_{02}, L^4_{03}, L^4_{04}}` (`main.tex:568-578`). -/
theorem L3s_01_nonNovikov_centralExtension_classification
    {V : Type*} [AddCommGroup V] [Module ℂ V] (hdim : Module.finrank ℂ V = 1)
    {θ : L3s_01.Alg →ₗ[ℂ] L3s_01.Alg →ₗ[ℂ] V}
    (hθ : θ ∈ nonSplitExtensionCocycles ℂ L3s_01.Alg V)
    (hnotNov : ¬ IsNovikovMul (CentralExtension θ)) :
    Nonempty (CentralExtension θ ≃ₙₐ[ℂ] L4_01.Alg) ∨
      Nonempty (CentralExtension θ ≃ₙₐ[ℂ] L4_02.Alg) ∨
      Nonempty (CentralExtension θ ≃ₙₐ[ℂ] L4_03.Alg) ∨
      Nonempty (CentralExtension θ ≃ₙₐ[ℂ] L4_04.Alg) := by
  obtain ⟨i, hi⟩ := centralExtension_one_isomorphic_of_nonNovikovOrbit hdim hθ hnotNov
    L3s_01_rep L3s_01_W L3s_01_W_submodule
    (fun k ↦ goodGrassmannian_of_mem_nonNovikov (L3s_01_W_mem k))
    L3s_01_nonNovikov_cohomOrbit_eq L3s_01_model (fun k ↦ ⟨L3s_01_centralExtension_equiv_model k⟩)
  fin_cases i <;> first | exact Or.inl hi | exact Or.inr (Or.inl hi) |
    exact Or.inr (Or.inr (Or.inl hi)) | exact Or.inr (Or.inr (Or.inr hi))

/-- `L^4_{01}`, `L^4_{02}`, `L^4_{03}`, and `L^4_{04}` are pairwise non-isomorphic. -/
theorem L3s_01_models_pairwise_not_isomorphic :
    Pairwise fun i j : Fin 4 ↦ ¬ Isomorphic (L3s_01_model i) (L3s_01_model j) :=
  fun _ _ hij ↦ not_isomorphic_of_cohomOrbit_ne L3s_01_rep L3s_01_W L3s_01_W_submodule
    (fun k ↦ goodGrassmannian_of_mem_nonNovikov (L3s_01_W_mem k)) L3s_01_model
    (fun k ↦ ⟨L3s_01_centralExtension_equiv_model k⟩) (L3s_01_cohomOrbit_pairwise_distinct hij)

end Sec142

/-! ### 3. Section 1.4.3: Central Extensions of `L^{3*}_{02}` -/

section Sec143

/-- First automorphism matrix family `φ₁` of `L^{3*}_{02}` (`main.tex:589-594`). -/
def L3s_02_autMatrix1 (x y z t : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![x, -y, 0; y, x, 0; z, t, x ^ 2 + y ^ 2]
/-- Second automorphism matrix family `φ₂` of `L^{3*}_{02}` (`main.tex:595-600`). -/
def L3s_02_autMatrix2 (x y z t : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![x, y, 0; y, -x, 0; z, t, x ^ 2 + y ^ 2]
/-- Definitional unfolding of `L3s_02_autMatrix1`. -/
theorem L3s_02_autMatrix1_def (x y z t : ℂ) :
    L3s_02_autMatrix1 x y z t = !![x, -y, 0; y, x, 0; z, t, x ^ 2 + y ^ 2] := by rfl
/-- Definitional unfolding of `L3s_02_autMatrix2`. -/
theorem L3s_02_autMatrix2_def (x y z t : ℂ) :
    L3s_02_autMatrix2 x y z t = !![x, y, 0; y, -x, 0; z, t, x ^ 2 + y ^ 2] := by rfl
/-- Coordinate formula for `L3s_02_autMatrix1`. -/
@[simp] theorem L3s_02_autMatrix1_apply (x y z t : ℂ) (i j : Fin 3) :
    L3s_02_autMatrix1 x y z t i j = !![x, -y, 0; y, x, 0; z, t, x ^ 2 + y ^ 2] i j := by rfl
/-- Coordinate formula for `L3s_02_autMatrix2`. -/
@[simp] theorem L3s_02_autMatrix2_apply (x y z t : ℂ) (i j : Fin 3) :
    L3s_02_autMatrix2 x y z t i j = !![x, y, 0; y, -x, 0; z, t, x ^ 2 + y ^ 2] i j := by rfl
/-- Determinant of `L3s_02_autMatrix1 x y z t` is `(x ^ 2 + y ^ 2) ^ 2`. -/
theorem L3s_02_autMatrix1_det (x y z t : ℂ) :
    (L3s_02_autMatrix1 x y z t).det = (x ^ 2 + y ^ 2) ^ 2 := by
  conv_lhs => rw [L3s_02_autMatrix1_def, Matrix.det_fin_three]; simp
  ring
/-- Determinant of `L3s_02_autMatrix2 x y z t` is `-(x ^ 2 + y ^ 2) ^ 2`. -/
theorem L3s_02_autMatrix2_det (x y z t : ℂ) :
    (L3s_02_autMatrix2 x y z t).det = -(x ^ 2 + y ^ 2) ^ 2 := by
  conv_lhs => rw [L3s_02_autMatrix2_def, Matrix.det_fin_three]; simp
  ring

/-- First branch automorphism `φ₁(x, y, z, t)` of `L^{3*}_{02}` (`x ^ 2 + y ^ 2 ≠ 0`). -/
noncomputable def L3s_02_aut1 (x y z t : ℂ) (hxy : x ^ 2 + y ^ 2 ≠ 0) :
    L3s_02.Alg ≃ₙₐ[ℂ] L3s_02.Alg :=
  algAutOfMatrix (L3s_02_autMatrix1 x y z t)
    (by rw [L3s_02_autMatrix1_det]; exact pow_ne_zero 2 hxy) (fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_three] <;> ring)
/-- Second branch automorphism `φ₂(x, y, z, t)` of `L^{3*}_{02}` (`x ^ 2 + y ^ 2 ≠ 0`). -/
noncomputable def L3s_02_aut2 (x y z t : ℂ) (hxy : x ^ 2 + y ^ 2 ≠ 0) :
    L3s_02.Alg ≃ₙₐ[ℂ] L3s_02.Alg :=
  algAutOfMatrix (L3s_02_autMatrix2 x y z t)
    (by rw [L3s_02_autMatrix2_det]; exact neg_ne_zero.mpr (pow_ne_zero 2 hxy)) (fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_three] <;> ring)
/-- Action of `L3s_02_aut1` on vectors. -/
@[simp] theorem L3s_02_aut1_val (x y z t : ℂ) (hxy : x ^ 2 + y ^ 2 ≠ 0) (v : L3s_02.Alg) :
    (L3s_02_aut1 x y z t hxy v).val = L3s_02_autMatrix1 x y z t *ᵥ v.val := by rfl
/-- Action of `L3s_02_aut2` on vectors. -/
@[simp] theorem L3s_02_aut2_val (x y z t : ℂ) (hxy : x ^ 2 + y ^ 2 ≠ 0) (v : L3s_02.Alg) :
    (L3s_02_aut2 x y z t hxy v).val = L3s_02_autMatrix2 x y z t *ᵥ v.val := by rfl
/-- Basis image coordinates of `L3s_02_aut1`. -/
@[simp] theorem L3s_02_aut1_basisElem_val (x y z t : ℂ) (hxy : x ^ 2 + y ^ 2 ≠ 0) (i j : Fin 3) :
    (L3s_02_aut1 x y z t hxy (L3s_02.basisElem j)).val i =
      L3s_02_autMatrix1 x y z t i j := algAutOfMatrix_basisElem_val _ _ _ i j
/-- Basis image coordinates of `L3s_02_aut2`. -/
@[simp] theorem L3s_02_aut2_basisElem_val (x y z t : ℂ) (hxy : x ^ 2 + y ^ 2 ≠ 0) (i j : Fin 3) :
    (L3s_02_aut2 x y z t hxy (L3s_02.basisElem j)).val i =
      L3s_02_autMatrix2 x y z t i j := algAutOfMatrix_basisElem_val _ _ _ i j
/-- Matrix of `L3s_02_aut1`. -/
@[simp] theorem autMatrix_L3s_02_aut1 (x y z t : ℂ) (hxy : x ^ 2 + y ^ 2 ≠ 0) :
    autMatrix (L3s_02_aut1 x y z t hxy) = L3s_02_autMatrix1 x y z t := by
  ext i j; simp [L3s_02_aut1]
/-- Matrix of `L3s_02_aut2`. -/
@[simp] theorem autMatrix_L3s_02_aut2 (x y z t : ℂ) (hxy : x ^ 2 + y ^ 2 ≠ 0) :
    autMatrix (L3s_02_aut2 x y z t hxy) = L3s_02_autMatrix2 x y z t := by
  ext i j; simp [L3s_02_aut2]

/-- Exact characterization of `Aut(L^{3*}_{02})`: every automorphism has matrix `φ₁` or `φ₂`
with `x ^ 2 + y ^ 2 ≠ 0` (`main.tex:587-600`). -/
theorem L3s_02_aut_characterization (φ : L3s_02.Alg ≃ₙₐ[ℂ] L3s_02.Alg) :
    ∃ (x y z t : ℂ) (hxy : x ^ 2 + y ^ 2 ≠ 0),
      φ = L3s_02_aut1 x y z t hxy ∨ φ = L3s_02_aut2 x y z t hxy := by
  let M := autMatrix φ
  rcases (L3s_02_annihilator ▸ Submodule.mem_span_singleton).mp
      (NonAssocAlgebra.annihilator_map φ ▸ Submodule.mem_map_of_mem
        (L3s_02_annihilator ▸ Submodule.subset_span rfl)) with ⟨w, hw⟩
  have h02 : M 0 2 = 0 := by simpa [M] using congrArg (fun v : L3s_02.Alg ↦ v.val 0) hw.symm
  have h12 : M 1 2 = 0 := by simpa [M] using congrArg (fun v : L3s_02.Alg ↦ v.val 1) hw.symm
  set x := M 0 0; set y := M 1 0; set u := M 0 1; set v := M 1 1
  have hmul (r : Fin 3) (hr : r = 0 ∨ r = 1) :
      φ (L3s_02.basisElem r) * φ (L3s_02.basisElem r) = φ (L3s_02.basisElem 2) := by
    rw [← map_mul]; congr 1; rcases hr with rfl | rfl <;>
      ext k <;> fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]
  have hmul01 : φ (L3s_02.basisElem 0) * φ (L3s_02.basisElem 1) = 0 := by
    rw [← map_mul, show L3s_02.basisElem 0 * L3s_02.basisElem 1 = 0 from by
      ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three], map_zero]
  have h22 : M 2 2 = x ^ 2 + y ^ 2 := by
    simpa [M, x, y, LinearMap.BilinAlg.mul_val, Fin.sum_univ_three, sq] using
      (congrArg (fun z : L3s_02.Alg ↦ z.val 2) (hmul 0 (Or.inl rfl))).symm
  have huv_sq : u ^ 2 + v ^ 2 = x ^ 2 + y ^ 2 := h22.symm ▸ by
    simpa [M, u, v, LinearMap.BilinAlg.mul_val, Fin.sum_univ_three, sq] using
      congrArg (fun z : L3s_02.Alg ↦ z.val 2) (hmul 1 (Or.inr rfl))
  have hperp : x * u + y * v = 0 := by
    simpa [M, x, y, u, v, LinearMap.BilinAlg.mul_val, Fin.sum_univ_three] using
      congrArg (fun z : L3s_02.Alg ↦ z.val 2) hmul01
  have hxy : x ^ 2 + y ^ 2 ≠ 0 := fun h0 ↦ autMatrix_det_ne_zero φ <| by
    change M.det = 0; rw [Matrix.det_fin_three]; simp [h02, h12, h22, h0]
  have hsq : (x * v - y * u) ^ 2 = (x ^ 2 + y ^ 2) ^ 2 := by
    linear_combination (x ^ 2 + y ^ 2) * huv_sq - (x * u + y * v) * hperp
  refine ⟨x, y, M 2 0, M 2 1, hxy, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hdet2 | hdet2
  · have hu : u = -y := mul_left_cancel₀ hxy (by linear_combination x * hperp - y * hdet2)
    have hv : v = x := mul_left_cancel₀ hxy (by linear_combination y * hperp + x * hdet2)
    exact Or.inl <| algAut_eq_of_autMatrix_eq <| by
      rw [autMatrix_L3s_02_aut1]; ext i j; fin_cases i <;> fin_cases j <;>
        simp only [M, L3s_02_autMatrix1_apply, Matrix.of_apply] <;>
        first | exact h02 | exact h12 | exact h22 | exact hu | exact hv | rfl
  · have hu : u = y := mul_left_cancel₀ hxy (by linear_combination x * hperp - y * hdet2)
    have hv : v = -x := mul_left_cancel₀ hxy (by linear_combination y * hperp + x * hdet2)
    exact Or.inr <| algAut_eq_of_autMatrix_eq <| by
      rw [autMatrix_L3s_02_aut2]; ext i j; fin_cases i <;> fin_cases j <;>
        simp only [M, L3s_02_autMatrix2_apply, Matrix.of_apply] <;>
        first | exact h02 | exact h12 | exact h22 | exact hu | exact hv | rfl

/-- Action of `L3s_02_aut1 x y z t` on cocycle coordinates (`main.tex:621-626`). -/
theorem L3s_02_coords_cocycleAction1 (x y z t : ℂ) (hxy : x ^ 2 + y ^ 2 ≠ 0)
    (θ : cocycles ℂ L3s_02.Alg ℂ) :
    let α := L3s_02_coords θ.1
    L3s_02_coords (cocycleAction (L3s_02_aut1 x y z t hxy) θ).1 =
      ![α 0 * x ^ 2 - α 1 * y ^ 2 + α 2 * x * y - α 3 * y * z + α 4 * x * z,
        -α 0 * y ^ 2 + α 1 * x ^ 2 + α 2 * x * y + α 3 * x * t + α 4 * y * t,
        -2 * (α 0 + α 1) * x * y + α 2 * (x ^ 2 - y ^ 2) -
          α 3 * (x * z + y * t) - α 4 * (y * z - x * t),
        (α 3 * x + α 4 * y) * (x ^ 2 + y ^ 2),
        (-α 3 * y + α 4 * x) * (x ^ 2 + y ^ 2)] := by
  have hc := L3s_02_mem_cocycles_iff.mp θ.2
  simp only [L3s_02_coords_apply, cocycleAction_coe, bilinAction_apply, cocycle_eval_basis_mulVec,
    autMatrix_L3s_02_aut1, Fin.sum_univ_three, L3s_02_autMatrix1_apply]
  refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;> · simp [hc.1, hc.2.1, hc.2.2]; ring

/-- Action of `L3s_02_aut2 x y z t` on cocycle coordinates. -/
theorem L3s_02_coords_cocycleAction2 (x y z t : ℂ) (hxy : x ^ 2 + y ^ 2 ≠ 0)
    (θ : cocycles ℂ L3s_02.Alg ℂ) :
    let α := L3s_02_coords θ.1
    L3s_02_coords (cocycleAction (L3s_02_aut2 x y z t hxy) θ).1 =
      ![-α 0 * x ^ 2 + α 1 * y ^ 2 - α 2 * x * y + α 3 * y * z - α 4 * x * z,
        α 0 * y ^ 2 - α 1 * x ^ 2 - α 2 * x * y + α 3 * x * t + α 4 * y * t,
        -2 * (α 0 + α 1) * x * y + α 2 * (x ^ 2 - y ^ 2) +
          α 3 * (y * t - x * z) - α 4 * (x * t + y * z),
        (α 3 * x + α 4 * y) * (x ^ 2 + y ^ 2),
        (α 3 * y - α 4 * x) * (x ^ 2 + y ^ 2)] := by
  have hc := L3s_02_mem_cocycles_iff.mp θ.2
  simp only [L3s_02_coords_apply, cocycleAction_coe, bilinAction_apply, cocycle_eval_basis_mulVec,
    autMatrix_L3s_02_aut2, Fin.sum_univ_three, L3s_02_autMatrix2_apply]
  refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;> · simp [hc.1, hc.2.1, hc.2.2]; ring

/-- Representative cocycles for the four `Aut(L^{3*}_{02})`-orbits on `U₁(L^{3*}_{02})`. -/
def L3s_02_rep (i : Fin 4) : cocycles ℂ L3s_02.Alg ℂ := match i with
  | 0 => L3s_02_basisCocycles 3
  | 1 => L3s_02_basisCocycles 0 + L3s_02_basisCocycles 3
  | 2 => L3s_02_basisCocycles 3 + Complex.I • L3s_02_basisCocycles 4
  | 3 => L3s_02_basisCocycles 0 + L3s_02_basisCocycles 3 + Complex.I • L3s_02_basisCocycles 4
/-- Coordinates of `L3s_02_rep`. -/
theorem L3s_02_coords_rep (i : Fin 4) :
    L3s_02_coords (L3s_02_rep i).1 = match i with
      | 0 => ![0, 0, 0, 1, 0] | 1 => ![1, 0, 0, 1, 0]
      | 2 => ![0, 0, 0, 1, Complex.I] | 3 => ![1, 0, 0, 1, Complex.I] := by
  fin_cases i <;> refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;> simp [L3s_02_rep]

private lemma L3s_02_cohomMk_rep_ne_zero (i : Fin 4) :
    cohomMk ℂ L3s_02.Alg ℂ (L3s_02_rep i) ≠ 0 := by
  intro h; have h1 := congrFun (congrArg L3s_02_cohomEquiv h) 3
  rw [L3s_02_cohomEquiv_mk, L3s_02_coords_rep, map_zero] at h1
  fin_cases i <;> exact one_ne_zero h1

/-- Representative 1D subspaces `W₀₅..W₀₈` in `U₁(L^{3*}_{02})`. -/
def L3s_02_W (i : Fin 4) : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_02.Alg ℂ) :=
  grassmannianOneOfCocycle (L3s_02_rep i) (L3s_02_cohomMk_rep_ne_zero i)
/-- Underlying submodule of `L3s_02_W`. -/
@[simp] theorem L3s_02_W_submodule (i : Fin 4) :
    (L3s_02_W i).submodule = Submodule.span ℂ {cohomMk ℂ L3s_02.Alg ℂ (L3s_02_rep i)} := by rfl

/-- Each `L3s_02_W i` belongs to the non-Novikov good Grassmannian `U₁(L^{3*}_{02})`. -/
theorem L3s_02_W_mem (i : Fin 4) : L3s_02_W i ∈ nonNovikovGoodGrassmannian ℂ L3s_02.Alg 1 := by
  refine mem_nonNovikovGoodGrassmannian_of_rep (L3s_02_W_submodule i) (eq_bot_iff.mpr ?_) ?_
  · intro x ⟨hxθ, hxA⟩
    rcases (L3s_02_annihilator ▸ Submodule.mem_span_singleton).mp hxA with ⟨a, rfl⟩
    simp [show a = 0 by fin_cases i <;> simpa [L3s_02_rep] using
      (mem_annihilatorBilin_iff.mp hxθ (L3s_02.basisElem 0)).1]
  · intro hN; have h20 := (L3s_02_mem_novikovCocycles_iff.mp hN).2.2.2.1
    fin_cases i <;> simp [L3s_02_rep] at h20

/-- Target 4D non-Novikov models `L^4_{05}`–`L^4_{08}` for `L^{3*}_{02}`. -/
def L3s_02_model (i : Fin 4) : AlgStruct ℂ 4 :=
  match i with | 0 => L4_05 | 1 => L4_06 | 2 => L4_07 | 3 => L4_08
/-- Definitional values of `L3s_02_model`. -/
@[simp] theorem L3s_02_model_apply (i : Fin 4) :
    L3s_02_model i = match i with | 0 => L4_05 | 1 => L4_06 | 2 => L4_07 | 3 => L4_08 := by rfl

/-- Each representative central extension of `L^{3*}_{02}` is isomorphic to
`L^4_{05}`–`L^4_{08}`. -/
def L3s_02_centralExtension_equiv_model (i : Fin 4) :
    CentralExtension (L3s_02_rep i).1 ≃ₙₐ[ℂ] (L3s_02_model i).Alg :=
  algEquiv_centralExtension_of_coords
    (fun a b d ↦ by fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases d <;> simp)
    (fun a b ↦ by fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [L3s_02_rep])
    (fun a d ↦ by fin_cases i <;> fin_cases a <;> fin_cases d <;> simp)

/-- For any `W ∈ U₁(L^{3*}_{02})` with `W = span {[θ]}`, either `α₄ ≠ 0` or `α₅ ≠ 0`
(`main.tex:630`). -/
theorem L3s_02_nonNovikov_branch_ne_zero
    {W : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_02.Alg ℂ)}
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ L3s_02.Alg 1)
    {θ : cocycles ℂ L3s_02.Alg ℂ}
    (hspan : W.submodule = Submodule.span ℂ {cohomMk ℂ L3s_02.Alg ℂ θ}) :
    L3s_02_coords θ.1 3 ≠ 0 ∨ L3s_02_coords θ.1 4 ≠ 0 := by
  by_contra h; push Not at h; apply not_mem_novikovCocycles_of_mem_nonNovikov hW hspan
  rw [L3s_02_mem_novikovCocycles_iff]
  have hc := L3s_02_mem_cocycles_iff.mp θ.2
  exact ⟨hc.1, hc.2.1, hc.2.2, by simpa using h.1, by simpa using h.2⟩

/-- Printed formula in `main.tex:648` for `t` in Case 2 (`L^{3*}_{02}`). -/
noncomputable def sec143_printed_t (α : Fin 5 → ℂ) (x y s : ℂ) : ℂ :=
  (α 0 * y ^ 2 - α 1 * x ^ 2 - α 2 * x * y) / (α 3 * (x + s * Complex.I * y))
/-- Printed formula in `main.tex:648` for `z` in Case 2 (`L^{3*}_{02}`). -/
noncomputable def sec143_printed_z (α : Fin 5 → ℂ) (x y s : ℂ) : ℂ :=
  (-2 * α 0 * x * y - 2 * α 1 * x * y + α 2 * (x ^ 2 - y ^ 2) +
    α 3 * (-y + s * Complex.I * x)) / (α 3 * (x + s * Complex.I * y))

/-- Counterexample to `main.tex:648, 652` at `α = ![0, 0, 0, 1, i]` and `(x, y, s) = (1, 0, 1)`:
the printed `t, z` do not annihilate `α₃^*`. -/
theorem not_alpha3_zero_sec143_printed :
    let α := L3s_02_coords (L3s_02_rep 2).1
    L3s_02_coords (cocycleAction (L3s_02_aut1 1 0 (sec143_printed_z α 1 0 1)
      (sec143_printed_t α 1 0 1) (by norm_num)) (L3s_02_rep 2)).1 2 ≠ 0 := by
  dsimp only; rw [L3s_02_coords_cocycleAction1, L3s_02_coords_rep]
  simp [sec143_printed_z, sec143_printed_t]

/-- Corrected Case 2 reduction (`main.tex:648, 652, 658`): when `α₅ = s i α₄` (`s² = 1`,
`α₄ ≠ 0`), taking `y = 0`, `t = -α₂ x / α₄`, `z = (α₃ - s i α₂) x / α₄` yields
`α₂^* = α₃^* = 0` and `α₁^* = (α₁ + α₂ + s i α₃) x²`. -/
theorem L3s_02_case2_repair (θ : cocycles ℂ L3s_02.Alg ℂ) {s x : ℂ} (hs : s ^ 2 = 1)
    (hx : x ≠ 0) (hα3 : L3s_02_coords θ.1 3 ≠ 0)
    (hα4 : L3s_02_coords θ.1 4 = s * Complex.I * L3s_02_coords θ.1 3) :
    let α := L3s_02_coords θ.1; let t := -(α 1 * x) / α 3
    let z := (α 2 - s * Complex.I * α 1) * x / α 3
    L3s_02_coords (cocycleAction (L3s_02_aut1 x 0 z t (by simpa using pow_ne_zero 2 hx)) θ).1 =
      ![(α 0 + α 1 + s * Complex.I * α 2) * x ^ 2, 0, 0,
        α 3 * x ^ 3, s * Complex.I * α 3 * x ^ 3] := by
  dsimp only; let α := L3s_02_coords θ.1; rw [L3s_02_coords_cocycleAction1]
  refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [hα4]; field_simp [hα3]; ring_nf; simp only [hs, Complex.I_sq]; ring
  · field_simp [hα3]; ring
  · rw [hα4]; field_simp [hα3]; ring
  · ring
  · rw [hα4]; ring

/-- Counterexample to `main.tex:663-665`: `φ = diag(1, -1, 1)` maps `∇₄ + i ∇₅ ↦ ∇₄ - i ∇₅`,
but sends `∇₁ + ∇₄ + i ∇₅` to `-∇₁ + ∇₄ - i ∇₅ ∉ span {∇₁ + ∇₄ - i ∇₅}`. -/
theorem sec143_printed_diag_ne :
    cohomAction (L3s_02_aut2 1 0 0 0 (by norm_num))
        (cohomMk ℂ L3s_02.Alg ℂ (L3s_02_rep 2)) =
      cohomMk ℂ L3s_02.Alg ℂ (L3s_02_basisCocycles 3 - Complex.I • L3s_02_basisCocycles 4) ∧
    cohomAction (L3s_02_aut2 1 0 0 0 (by norm_num))
        (cohomMk ℂ L3s_02.Alg ℂ (L3s_02_rep 3)) ∉
      Submodule.span ℂ (Set.singleton (cohomMk ℂ L3s_02.Alg ℂ
        (L3s_02_basisCocycles 0 + L3s_02_basisCocycles 3 -
          Complex.I • L3s_02_basisCocycles 4))) := by
  refine ⟨?_, ?_⟩
  · apply L3s_02_cohomEquiv.injective
    rw [L3s_02_cohomEquiv_mk, cohomAction_mk, L3s_02_cohomEquiv_mk,
      L3s_02_coords_cocycleAction2, L3s_02_coords_rep]; refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;> simp
  · intro hmem; rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
    have hco := congrArg L3s_02_cohomEquiv ha
    rw [map_smul, L3s_02_cohomEquiv_mk, cohomAction_mk, L3s_02_cohomEquiv_mk,
      L3s_02_coords_cocycleAction2, L3s_02_coords_rep] at hco
    have h0 := congrFun hco 0; have h3 := congrFun hco 3
    simp only [Pi.smul_apply, smul_eq_mul, L3s_02_coords_apply, Submodule.coe_add,
      Submodule.coe_sub, SetLike.val_smul, L3s_02_basisCocycles_coe, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, deltaCocycle_basisElem,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h3
    norm_num at h0 h3; norm_num [h0] at h3

/-- Repair for `main.tex:663-665`: `φ₂(-1, 0, 0, 0) = diag(-1, 1, 1)` sends BOTH
`∇₄ + i ∇₅ ↦ -(∇₄ - i ∇₅)` and `∇₁ + ∇₄ + i ∇₅ ↦ -(∇₁ + ∇₄ - i ∇₅)`. -/
theorem sec143_diag_repair :
    cohomAction (L3s_02_aut2 (-1) 0 0 0 (by norm_num))
        (cohomMk ℂ L3s_02.Alg ℂ (L3s_02_rep 2)) =
      (-1 : ℂ) • cohomMk ℂ L3s_02.Alg ℂ
        (L3s_02_basisCocycles 3 - Complex.I • L3s_02_basisCocycles 4) ∧
    cohomAction (L3s_02_aut2 (-1) 0 0 0 (by norm_num))
        (cohomMk ℂ L3s_02.Alg ℂ (L3s_02_rep 3)) =
      (-1 : ℂ) • cohomMk ℂ L3s_02.Alg ℂ
        (L3s_02_basisCocycles 0 + L3s_02_basisCocycles 3 -
          Complex.I • L3s_02_basisCocycles 4) := by
  constructor <;> apply L3s_02_cohomEquiv.injective <;>
    · rw [map_smul, L3s_02_cohomEquiv_mk, cohomAction_mk, L3s_02_cohomEquiv_mk,
        L3s_02_coords_cocycleAction2, L3s_02_coords_rep]; refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;> simp

private lemma L3s_02_cohomOrbit_eq_of_alpha3_ne
    {W : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_02.Alg ℂ)} {θ : cocycles ℂ L3s_02.Alg ℂ}
    (hspan : W.submodule = Submodule.span ℂ {cohomMk ℂ L3s_02.Alg ℂ θ})
    (hα3 : L3s_02_coords θ.1 3 ≠ 0) :
    ∃ i : Fin 4, cohomOrbit ℂ L3s_02.Alg 1 W = cohomOrbit ℂ L3s_02.Alg 1 (L3s_02_W i) := by
  let α := L3s_02_coords θ.1
  have hact {W₀ : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_02.Alg ℂ)} {θ₀ : cocycles ℂ L3s_02.Alg ℂ}
      (hsp : W₀.submodule = Submodule.span ℂ {cohomMk ℂ L3s_02.Alg ℂ θ₀})
      (φ : L3s_02.Alg ≃ₙₐ[ℂ] L3s_02.Alg) {i : Fin 4} {a : ℂ} (ha : a ≠ 0)
      (h : L3s_02_coords (cocycleAction φ θ₀).1 = a • L3s_02_coords (L3s_02_rep i).1) :
      cohomOrbit ℂ L3s_02.Alg 1 W₀ = cohomOrbit ℂ L3s_02.Alg 1 (L3s_02_W i) :=
    cohomOrbit_eq_of_action_smul hsp (L3s_02_W_submodule i) φ ha (L3s_02_cohomEquiv.injective
      (by rw [map_smul, L3s_02_cohomEquiv_mk, cohomAction_mk, L3s_02_cohomEquiv_mk, h]))
  have hpos {W₀ : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_02.Alg ℂ)}
      {θ₀ : cocycles ℂ L3s_02.Alg ℂ}
      (hsp : W₀.submodule = Submodule.span ℂ {cohomMk ℂ L3s_02.Alg ℂ θ₀})
      (h3 : L3s_02_coords θ₀.1 3 ≠ 0)
      (h4 : L3s_02_coords θ₀.1 4 = 1 * Complex.I * L3s_02_coords θ₀.1 3) :
      ∃ i : Fin 4, cohomOrbit ℂ L3s_02.Alg 1 W₀ = cohomOrbit ℂ L3s_02.Alg 1 (L3s_02_W i) := by
    let β := L3s_02_coords θ₀.1
    by_cases hc : β 0 + β 1 + Complex.I * β 2 = 0
    · refine ⟨2, hact hsp (L3s_02_aut1 1 0 ((β 2 - 1 * Complex.I * β 1) * 1 / β 3)
        (-(β 1 * 1) / β 3) (by norm_num)) h3 ?_⟩
      rw [L3s_02_case2_repair θ₀ (s := 1) (by norm_num) one_ne_zero h3 h4, L3s_02_coords_rep]
      refine fin5_ext (by simpa only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        mul_zero, mul_one, one_pow, one_mul] using hc)
        (by simp) (by simp) (by simp) (by simp; ring)
    · let x := (β 0 + β 1 + Complex.I * β 2) / β 3; have hx : x ≠ 0 := div_ne_zero hc h3
      refine ⟨3, hact hsp (L3s_02_aut1 x 0 ((β 2 - 1 * Complex.I * β 1) * x / β 3)
        (-(β 1 * x) / β 3) (by simpa using pow_ne_zero 2 hx))
        (mul_ne_zero h3 (pow_ne_zero 3 hx)) ?_⟩
      rw [L3s_02_case2_repair θ₀ (s := 1) (by norm_num) hx h3 h4, L3s_02_coords_rep]
      refine fin5_ext ?_ (by simp) (by simp) (by simp) (by simp; ring)
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one]
      dsimp only [x, β]; field_simp [h3]
  by_cases hq : α 3 ^ 2 + α 4 ^ 2 = 0
  · have hfac : (α 4 - Complex.I * α 3) * (α 4 + Complex.I * α 3) = 0 := by
      rw [← hq]; ring_nf; simp [Complex.I_sq]
    rcases mul_eq_zero.mp hfac with hs1 | hs2
    · exact hpos hspan hα3 (by linear_combination hs1)
    · let φ₀ := L3s_02_aut2 (-1) 0 0 0 (by norm_num)
      have h3' : L3s_02_coords (cocycleAction φ₀ θ).1 3 ≠ 0 := by
        dsimp only [φ₀]; rw [L3s_02_coords_cocycleAction2]; simpa using hα3
      have h4' : L3s_02_coords (cocycleAction φ₀ θ).1 4 =
          1 * Complex.I * L3s_02_coords (cocycleAction φ₀ θ).1 3 := by
        dsimp only [φ₀]; rw [L3s_02_coords_cocycleAction2]
        simp only [Matrix.cons_val]; ring_nf; linear_combination hs2
      obtain ⟨i, hi⟩ := hpos (cohomGrassmannAction_span_singleton hspan φ₀) h3' h4'
      exact ⟨i, ((cohomOrbit_eq_iff W _).mpr ⟨φ₀, rfl⟩).trans hi⟩
  · let q := α 3 ^ 2 + α 4 ^ 2; let I₁ := α 0 * α 3 ^ 2 - α 1 * α 4 ^ 2 + α 2 * α 3 * α 4
    let y_of (x : ℂ) := x * α 4 / α 3
    let t_of (x : ℂ) := (α 0 * α 4 ^ 2 - α 1 * α 3 ^ 2 - α 2 * α 3 * α 4) * x / (α 3 * q)
    let z_of (x : ℂ) :=
      (α 2 * (α 3 ^ 2 - α 4 ^ 2) - 2 * α 3 * α 4 * (α 0 + α 1)) * x / (α 3 * q)
    have hq' : L3s_02_coords θ.1 3 ^ 2 + L3s_02_coords θ.1 4 ^ 2 ≠ 0 := hq
    have hq_comm : L3s_02_coords θ.1 4 ^ 2 + L3s_02_coords θ.1 3 ^ 2 ≠ 0 := by
      rw [add_comm]; exact hq'
    have hxy_ne (x : ℂ) (hx : x ≠ 0) : x ^ 2 + (y_of x) ^ 2 ≠ 0 := by
      rw [show x ^ 2 + (y_of x) ^ 2 = x ^ 2 * q / α 3 ^ 2 by
        dsimp only [y_of, q, α]; field_simp [hα3]]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hx) hq) (pow_ne_zero 2 hα3)
    let ψ (x : ℂ) (hx : x ≠ 0) := L3s_02_aut1 x (y_of x) (z_of x) (t_of x) (hxy_ne x hx)
    have hstep1 (x : ℂ) (hx : x ≠ 0) : L3s_02_coords (cocycleAction (ψ x hx) θ).1 =
        ![I₁ * x ^ 2 / α 3 ^ 2, 0, 0, x ^ 3 * q ^ 2 / α 3 ^ 3, 0] := by
      rw [L3s_02_coords_cocycleAction1]; refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        dsimp only [y_of, z_of, t_of, q, I₁, α] <;> field_simp [hα3, hq', hq_comm] <;> ring
    by_cases hI₁ : I₁ = 0
    · refine ⟨0, hact hspan (ψ 1 one_ne_zero)
        (div_ne_zero (pow_ne_zero 2 hq) (pow_ne_zero 3 hα3)) ?_⟩
      rw [hstep1 1 one_ne_zero, L3s_02_coords_rep]
      refine fin5_ext (by simp [hI₁]) (by simp) (by simp) (by simp [q, α]) (by simp)
    · let x := α 3 * I₁ / q ^ 2
      have hx : x ≠ 0 := div_ne_zero (mul_ne_zero hα3 hI₁) (pow_ne_zero 2 hq)
      refine ⟨1, hact hspan (ψ x hx)
        (div_ne_zero (mul_ne_zero hI₁ (pow_ne_zero 2 hx)) (pow_ne_zero 2 hα3)) ?_⟩
      rw [hstep1 x hx, L3s_02_coords_rep]
      refine fin5_ext ?_ (by simp) (by simp) ?_ (by simp)
      · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one]; rfl
      · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val, mul_one]
        dsimp only [x, q, I₁, α]; field_simp [hα3, hq', hq_comm]

/-- Orbit equality classification on `U₁(L^{3*}_{02})` (`main.tex:630-668`). -/
theorem L3s_02_nonNovikov_cohomOrbit_eq
    (W : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_02.Alg ℂ))
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ L3s_02.Alg 1) :
    ∃ i : Fin 4, cohomOrbit ℂ L3s_02.Alg 1 W = cohomOrbit ℂ L3s_02.Alg 1 (L3s_02_W i) := by
  obtain ⟨θ, _, hspan⟩ := grassmannianOne_exists_cocycle W
  by_cases h3 : L3s_02_coords θ.1 3 ≠ 0
  · exact L3s_02_cohomOrbit_eq_of_alpha3_ne hspan h3
  · have h4 := (L3s_02_nonNovikov_branch_ne_zero hW hspan).resolve_left h3
    let φ₀ := L3s_02_aut1 0 1 0 0 (by norm_num)
    have h3' : L3s_02_coords (cocycleAction φ₀ θ).1 3 ≠ 0 := by
      dsimp only [φ₀]; rw [L3s_02_coords_cocycleAction1]; simpa using h4
    obtain ⟨i, hi⟩ :=
      L3s_02_cohomOrbit_eq_of_alpha3_ne (cohomGrassmannAction_span_singleton hspan φ₀) h3'
    exact ⟨i, ((cohomOrbit_eq_iff W _).mpr ⟨φ₀, rfl⟩).trans hi⟩

/-- Exhaustion of `Aut(L^{3*}_{02})`-orbits on `U₁(L^{3*}_{02})` (`main.tex:630-677`). -/
theorem L3s_02_nonNovikov_orbit_exhaustive
    (W : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_02.Alg ℂ))
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ L3s_02.Alg 1) :
    ∃ i : Fin 4, W ∈ cohomOrbit ℂ L3s_02.Alg 1 (L3s_02_W i) :=
  let ⟨i, hi⟩ := L3s_02_nonNovikov_cohomOrbit_eq W hW; ⟨i, hi ▸ mem_cohomOrbit_self W⟩

private lemma L3s_02_invariants_of_cohomOrbit_eq {i j : Fin 4}
    (horb : cohomOrbit ℂ L3s_02.Alg 1 (L3s_02_W i) = cohomOrbit ℂ L3s_02.Alg 1 (L3s_02_W j)) :
    let αi := L3s_02_coords (L3s_02_rep i).1; let αj := L3s_02_coords (L3s_02_rep j).1
    (αi 3 ^ 2 + αi 4 ^ 2 = 0 ↔ αj 3 ^ 2 + αj 4 ^ 2 = 0) ∧
    (αi 0 * αi 3 ^ 2 - αi 1 * αi 4 ^ 2 + αi 2 * αi 3 * αi 4 = 0 ↔
      αj 0 * αj 3 ^ 2 - αj 1 * αj 4 ^ 2 + αj 2 * αj 3 * αj 4 = 0) ∧
    (αi 3 = 1 ∧ αi 4 = Complex.I →
      (αi 3 * (αi 0 + αi 1) + αi 4 * αi 2 = 0 ↔
        αj 3 * (αj 0 + αj 1) + αj 4 * αj 2 = 0)) := by
  obtain ⟨φ, a, ha, hact⟩ := exists_action_smul_of_cohomOrbit_eq
    (L3s_02_cohomMk_rep_ne_zero i) (L3s_02_W_submodule i) (L3s_02_W_submodule j) horb
  obtain ⟨x, y, z, t, hxy, rfl | rfl⟩ := L3s_02_aut_characterization φ
  all_goals
    dsimp only; let αi := L3s_02_coords (L3s_02_rep i).1; let αj := L3s_02_coords (L3s_02_rep j).1
    have hco := congrArg L3s_02_cohomEquiv hact
    rw [map_smul, L3s_02_cohomEquiv_mk, cohomAction_mk, L3s_02_cohomEquiv_mk] at hco
    first | rw [L3s_02_coords_cocycleAction1] at hco | rw [L3s_02_coords_cocycleAction2] at hco
    have h0 := (congrFun hco 0).symm; have h1 := (congrFun hco 1).symm
    have h2 := (congrFun hco 2).symm; have h3 := (congrFun hco 3).symm
    have h4 := (congrFun hco 4).symm
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2 h3 h4
    have hxIy : x - Complex.I * y ≠ 0 := fun h ↦ hxy <| by
      rw [show x ^ 2 + y ^ 2 = (x + Complex.I * y) * (x - Complex.I * y) by
        ring_nf; simp [Complex.I_sq], h, mul_zero]
    have hQ : a ^ 2 * (αj 3 ^ 2 + αj 4 ^ 2) = (x ^ 2 + y ^ 2) ^ 3 * (αi 3 ^ 2 + αi 4 ^ 2) := by
      rw [show a ^ 2 * (αj 3 ^ 2 + αj 4 ^ 2) = (a * αj 3) ^ 2 + (a * αj 4) ^ 2 by ring]
      dsimp only [αi, αj]; rw [h3, h4]; ring
    have hI1 : a ^ 3 * (αj 0 * αj 3 ^ 2 - αj 1 * αj 4 ^ 2 + αj 2 * αj 3 * αj 4) =
        (a * αj 0) * (a * αj 3) ^ 2 - (a * αj 1) * (a * αj 4) ^ 2 +
          (a * αj 2) * (a * αj 3) * (a * αj 4) := by ring
    have hI2 : a ^ 2 * (αj 3 * (αj 0 + αj 1) + αj 4 * αj 2) =
        (a * αj 3) * (a * αj 0 + a * αj 1) + (a * αj 4) * (a * αj 2) := by ring
    refine ⟨zero_iff_of_mul_eq_mul (pow_ne_zero 3 hxy) (pow_ne_zero 2 ha) hQ, ?_, ?_⟩
  · exact zero_iff_of_mul_eq_mul (pow_ne_zero 4 hxy) (pow_ne_zero 3 ha)
      (by dsimp only [αi, αj] at hI1 ⊢; rw [hI1, h0, h1, h2, h3, h4]; ring)
  · rintro ⟨h31, h4I⟩; refine zero_iff_of_mul_eq_mul
      (mul_ne_zero (pow_ne_zero 2 hxy) hxIy) (pow_ne_zero 2 ha) ?_
    dsimp only [αi, αj] at hI2 ⊢; rw [hI2, h0, h1, h2, h3, h4, h31, h4I]
    ring_nf; simp only [Complex.I_sq]; ring
  · exact zero_iff_of_mul_eq_mul (neg_ne_zero.mpr (pow_ne_zero 4 hxy)) (pow_ne_zero 3 ha)
      (by dsimp only [αi, αj] at hI1 ⊢; rw [hI1, h0, h1, h2, h3, h4]; ring)
  · rintro ⟨h31, h4I⟩; refine zero_iff_of_mul_eq_mul
      (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hxy) hxIy)) (pow_ne_zero 2 ha) ?_
    dsimp only [αi, αj] at hI2 ⊢; rw [hI2, h0, h1, h2, h3, h4, h31, h4I]
    ring_nf; simp only [Complex.I_sq]; ring

/-- All four `Aut(L^{3*}_{02})`-orbits `W₀₅..W₀₈` are pairwise distinct (`main.tex:671-677`). -/
theorem L3s_02_cohomOrbit_pairwise_distinct {i j : Fin 4} (hij : i ≠ j) :
    cohomOrbit ℂ L3s_02.Alg 1 (L3s_02_W i) ≠ cohomOrbit ℂ L3s_02.Alg 1 (L3s_02_W j) := by
  intro horb; have hinv := L3s_02_invariants_of_cohomOrbit_eq horb
  dsimp only at hinv; rw [L3s_02_coords_rep, L3s_02_coords_rep] at hinv
  fin_cases i <;> fin_cases j <;> simp [Complex.I_sq] at hij hinv

/-- Classification of all non-split 1-dimensional non-Novikov central extensions of `L^{3*}_{02}`
into `{L^4_{05}, L^4_{06}, L^4_{07}, L^4_{08}}` (`main.tex:678-689`). -/
theorem L3s_02_nonNovikov_centralExtension_classification
    {V : Type*} [AddCommGroup V] [Module ℂ V] (hdim : Module.finrank ℂ V = 1)
    {θ : L3s_02.Alg →ₗ[ℂ] L3s_02.Alg →ₗ[ℂ] V}
    (hθ : θ ∈ nonSplitExtensionCocycles ℂ L3s_02.Alg V)
    (hnotNov : ¬ IsNovikovMul (CentralExtension θ)) :
    Nonempty (CentralExtension θ ≃ₙₐ[ℂ] L4_05.Alg) ∨
      Nonempty (CentralExtension θ ≃ₙₐ[ℂ] L4_06.Alg) ∨
      Nonempty (CentralExtension θ ≃ₙₐ[ℂ] L4_07.Alg) ∨
      Nonempty (CentralExtension θ ≃ₙₐ[ℂ] L4_08.Alg) := by
  obtain ⟨i, hi⟩ := centralExtension_one_isomorphic_of_nonNovikovOrbit hdim hθ hnotNov
    L3s_02_rep L3s_02_W L3s_02_W_submodule
    (fun k ↦ goodGrassmannian_of_mem_nonNovikov (L3s_02_W_mem k))
    L3s_02_nonNovikov_cohomOrbit_eq L3s_02_model (fun k ↦ ⟨L3s_02_centralExtension_equiv_model k⟩)
  fin_cases i <;> first | exact Or.inl hi | exact Or.inr (Or.inl hi) |
    exact Or.inr (Or.inr (Or.inl hi)) | exact Or.inr (Or.inr (Or.inr hi))

/-- `L^4_{05}`, `L^4_{06}`, `L^4_{07}`, and `L^4_{08}` are pairwise non-isomorphic. -/
theorem L3s_02_models_pairwise_not_isomorphic :
    Pairwise fun i j : Fin 4 ↦ ¬ Isomorphic (L3s_02_model i) (L3s_02_model j) :=
  fun _ _ hij ↦ not_isomorphic_of_cohomOrbit_ne L3s_02_rep L3s_02_W L3s_02_W_submodule
    (fun k ↦ goodGrassmannian_of_mem_nonNovikov (L3s_02_W_mem k)) L3s_02_model
    (fun k ↦ ⟨L3s_02_centralExtension_equiv_model k⟩) (L3s_02_cohomOrbit_pairwise_distinct hij)

end Sec143

/-! ### 4. Section 1.4.4: Central Extensions of `L^{3*}_{03}` -/

section Sec144

/-- Matrix of an automorphism of `L^{3*}_{03}` (`main.tex:699-706`). -/
def L3s_03_autMatrix (x u y v z t : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![x, u, 0; y, v, 0; z, t, x * v - y * u]
/-- Definitional unfolding of `L3s_03_autMatrix`. -/
theorem L3s_03_autMatrix_def (x u y v z t : ℂ) :
    L3s_03_autMatrix x u y v z t = !![x, u, 0; y, v, 0; z, t, x * v - y * u] := by rfl
/-- Coordinate formula for `L3s_03_autMatrix`. -/
@[simp] theorem L3s_03_autMatrix_apply (x u y v z t : ℂ) (i j : Fin 3) :
    L3s_03_autMatrix x u y v z t i j = !![x, u, 0; y, v, 0; z, t, x * v - y * u] i j := by rfl
/-- Determinant of `L3s_03_autMatrix x u y v z t` is `(x * v - y * u) ^ 2`. -/
theorem L3s_03_autMatrix_det (x u y v z t : ℂ) :
    (L3s_03_autMatrix x u y v z t).det = (x * v - y * u) ^ 2 := by
  conv_lhs => rw [L3s_03_autMatrix_def, Matrix.det_fin_three]; simp
  ring

/-- Constructs an automorphism of `L^{3*}_{03}` from parameters `x * v - y * u ≠ 0`. -/
noncomputable def L3s_03_aut (x u y v z t : ℂ) (hdet : x * v - y * u ≠ 0) :
    L3s_03.Alg ≃ₙₐ[ℂ] L3s_03.Alg :=
  algAutOfMatrix (L3s_03_autMatrix x u y v z t)
    (by rw [L3s_03_autMatrix_det]; exact pow_ne_zero 2 hdet) (fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_three] <;> ring)
/-- Action of `L3s_03_aut` on vectors. -/
@[simp] theorem L3s_03_aut_val (x u y v z t : ℂ) (hdet : x * v - y * u ≠ 0) (w : L3s_03.Alg) :
    (L3s_03_aut x u y v z t hdet w).val = L3s_03_autMatrix x u y v z t *ᵥ w.val := by rfl
/-- Basis image coordinates of `L3s_03_aut`. -/
@[simp] theorem L3s_03_aut_basisElem_val (x u y v z t : ℂ) (hdet : x * v - y * u ≠ 0)
    (i j : Fin 3) :
    (L3s_03_aut x u y v z t hdet (L3s_03.basisElem j)).val i =
      L3s_03_autMatrix x u y v z t i j := algAutOfMatrix_basisElem_val _ _ _ i j
/-- Matrix of `L3s_03_aut`. -/
@[simp] theorem autMatrix_L3s_03_aut (x u y v z t : ℂ) (hdet : x * v - y * u ≠ 0) :
    autMatrix (L3s_03_aut x u y v z t hdet) = L3s_03_autMatrix x u y v z t := by
  ext i j; simp [L3s_03_aut]

/-- Exact characterization of `Aut(L^{3*}_{03})`: every automorphism has matrix
`[[x, u, 0], [y, v, 0], [z, t, x * v - y * u]]` with `x * v - y * u ≠ 0` (`main.tex:699-706`). -/
theorem L3s_03_aut_characterization (φ : L3s_03.Alg ≃ₙₐ[ℂ] L3s_03.Alg) :
    ∃ (x u y v z t : ℂ) (hdet : x * v - y * u ≠ 0), φ = L3s_03_aut x u y v z t hdet := by
  let M := autMatrix φ
  rcases (L3s_03_annihilator ▸ Submodule.mem_span_singleton).mp
      (NonAssocAlgebra.annihilator_map φ ▸ Submodule.mem_map_of_mem
        (L3s_03_annihilator ▸ Submodule.subset_span rfl)) with ⟨w, hw⟩
  have h02 : M 0 2 = 0 := by simpa [M] using congrArg (fun p : L3s_03.Alg ↦ p.val 0) hw.symm
  have h12 : M 1 2 = 0 := by simpa [M] using congrArg (fun p : L3s_03.Alg ↦ p.val 1) hw.symm
  have h22 : M 2 2 = M 0 0 * M 1 1 - M 1 0 * M 0 1 := by
    have hmul : φ (L3s_03.basisElem 0) * φ (L3s_03.basisElem 1) = φ (L3s_03.basisElem 2) := by
      rw [← map_mul]; congr 1
      ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]
    simpa [M, LinearMap.BilinAlg.mul_val, Fin.sum_univ_three, sub_eq_add_neg] using
      (congrArg (fun p : L3s_03.Alg ↦ p.val 2) hmul).symm
  have hM : M = L3s_03_autMatrix (M 0 0) (M 0 1) (M 1 0) (M 1 1) (M 2 0) (M 2 1) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [M, L3s_03_autMatrix_apply, Matrix.of_apply] <;>
      first | exact h02 | exact h12 | exact h22 | rfl
  have hdet : (M 0 0 * M 1 1 - M 1 0 * M 0 1) ^ 2 ≠ 0 :=
    fun h0 ↦ autMatrix_det_ne_zero φ (by change M.det = 0; rw [hM, L3s_03_autMatrix_det, h0])
  refine ⟨M 0 0, M 0 1, M 1 0, M 1 1, M 2 0, M 2 1, fun h0 ↦ hdet (by simp [h0]),
    algAut_eq_of_autMatrix_eq (by simpa [autMatrix_L3s_03_aut] using hM)⟩

/-- Action of `L3s_03_aut x u y v z t` on cocycle coordinates (`main.tex:727-731`). -/
theorem L3s_03_coords_cocycleAction (x u y v z t : ℂ) (hdet : x * v - y * u ≠ 0)
    (θ : cocycles ℂ L3s_03.Alg ℂ) :
    let α := L3s_03_coords θ.1
    L3s_03_coords (cocycleAction (L3s_03_aut x u y v z t hdet) θ).1 =
      ![α 0 * x ^ 2 + α 1 * x * y + α 2 * y ^ 2 - α 3 * x * z - α 4 * y * z,
        2 * α 0 * x * u + α 1 * (x * v + y * u) + 2 * α 2 * y * v -
          α 3 * (x * t + z * u) - α 4 * (y * t + z * v),
        α 0 * u ^ 2 + α 1 * u * v + α 2 * v ^ 2 - α 3 * u * t - α 4 * v * t,
        (α 3 * x + α 4 * y) * (x * v - y * u),
        (α 3 * u + α 4 * v) * (x * v - y * u)] := by
  have hc := L3s_03_mem_cocycles_iff.mp θ.2
  simp only [L3s_03_coords_apply, cocycleAction_coe, bilinAction_apply, cocycle_eval_basis_mulVec,
    autMatrix_L3s_03_aut, Fin.sum_univ_three, L3s_03_autMatrix_apply]
  refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;> · simp [hc.1, hc.2.1, hc.2.2]; ring

/-- Representative cocycles for the two `Aut(L^{3*}_{03})`-orbits on `U₁(L^{3*}_{03})`. -/
def L3s_03_rep (i : Fin 2) : cocycles ℂ L3s_03.Alg ℂ := match i with
  | 0 => L3s_03_basisCocycles 3
  | 1 => L3s_03_basisCocycles 2 + L3s_03_basisCocycles 3
/-- Coordinates of `L3s_03_rep`. -/
theorem L3s_03_coords_rep (i : Fin 2) :
    L3s_03_coords (L3s_03_rep i).1 =
      match i with | 0 => ![0, 0, 0, 1, 0] | 1 => ![0, 0, 1, 1, 0] := by
  fin_cases i <;> refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;> simp [L3s_03_rep]

private lemma L3s_03_cohomMk_rep_ne_zero (i : Fin 2) :
    cohomMk ℂ L3s_03.Alg ℂ (L3s_03_rep i) ≠ 0 := by
  intro h; have h1 := congrFun (congrArg L3s_03_cohomEquiv h) 3
  rw [L3s_03_cohomEquiv_mk, L3s_03_coords_rep, map_zero] at h1
  fin_cases i <;> exact one_ne_zero h1

/-- Representative 1D subspaces `W₀₉, W₁₀` in `U₁(L^{3*}_{03})`. -/
def L3s_03_W (i : Fin 2) : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_03.Alg ℂ) :=
  grassmannianOneOfCocycle (L3s_03_rep i) (L3s_03_cohomMk_rep_ne_zero i)
/-- Underlying submodule of `L3s_03_W`. -/
@[simp] theorem L3s_03_W_submodule (i : Fin 2) :
    (L3s_03_W i).submodule = Submodule.span ℂ {cohomMk ℂ L3s_03.Alg ℂ (L3s_03_rep i)} := by rfl

/-- Each `L3s_03_W i` belongs to the non-Novikov good Grassmannian `U₁(L^{3*}_{03})`. -/
theorem L3s_03_W_mem (i : Fin 2) : L3s_03_W i ∈ nonNovikovGoodGrassmannian ℂ L3s_03.Alg 1 := by
  refine mem_nonNovikovGoodGrassmannian_of_rep (L3s_03_W_submodule i) (eq_bot_iff.mpr ?_) ?_
  · intro x ⟨hxθ, hxA⟩
    rcases (L3s_03_annihilator ▸ Submodule.mem_span_singleton).mp hxA with ⟨a, rfl⟩
    simp [show a = 0 by fin_cases i <;> simpa [L3s_03_rep] using
      (mem_annihilatorBilin_iff.mp hxθ (L3s_03.basisElem 0)).1]
  · intro hN; have h20 := (L3s_03_mem_novikovCocycles_iff.mp hN).2.2.1
    fin_cases i <;> simp [L3s_03_rep] at h20

/-- Target 4D non-Novikov models `L^4_{09}, L^4_{10}` for `L^{3*}_{03}`. -/
def L3s_03_model (i : Fin 2) : AlgStruct ℂ 4 := match i with | 0 => L4_09 | 1 => L4_10
/-- Definitional values of `L3s_03_model`. -/
@[simp] theorem L3s_03_model_apply (i : Fin 2) :
    L3s_03_model i = match i with | 0 => L4_09 | 1 => L4_10 := by rfl

/-- Each representative central extension of `L^{3*}_{03}` is isomorphic to
`L^4_{09}, L^4_{10}`. -/
def L3s_03_centralExtension_equiv_model (i : Fin 2) :
    CentralExtension (L3s_03_rep i).1 ≃ₙₐ[ℂ] (L3s_03_model i).Alg :=
  algEquiv_centralExtension_of_coords
    (fun a b d ↦ by fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases d <;> simp)
    (fun a b ↦ by fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [L3s_03_rep])
    (fun a d ↦ by fin_cases i <;> fin_cases a <;> fin_cases d <;> simp)

/-- For any `W ∈ U₁(L^{3*}_{03})` with `W = span {[θ]}`, either `α₄ ≠ 0` or `α₅ ≠ 0`
(`main.tex:733`). -/
theorem L3s_03_nonNovikov_branch_ne_zero
    {W : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_03.Alg ℂ)}
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ L3s_03.Alg 1)
    {θ : cocycles ℂ L3s_03.Alg ℂ}
    (hspan : W.submodule = Submodule.span ℂ {cohomMk ℂ L3s_03.Alg ℂ θ}) :
    L3s_03_coords θ.1 3 ≠ 0 ∨ L3s_03_coords θ.1 4 ≠ 0 := by
  by_contra h; push Not at h; apply not_mem_novikovCocycles_of_mem_nonNovikov hW hspan
  rw [L3s_03_mem_novikovCocycles_iff]
  have hc := L3s_03_mem_cocycles_iff.mp θ.2
  exact ⟨by simpa [hc.1] using h.1, by simpa [hc.2.1] using h.2,
    by simpa using h.1, by simpa using h.2, hc.2.2⟩

private lemma L3s_03_cohomOrbit_eq_of_alpha3_ne
    {W : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_03.Alg ℂ)} {θ : cocycles ℂ L3s_03.Alg ℂ}
    (hspan : W.submodule = Submodule.span ℂ {cohomMk ℂ L3s_03.Alg ℂ θ})
    (hα3 : L3s_03_coords θ.1 3 ≠ 0) :
    ∃ i : Fin 2, cohomOrbit ℂ L3s_03.Alg 1 W = cohomOrbit ℂ L3s_03.Alg 1 (L3s_03_W i) := by
  let α := L3s_03_coords θ.1; let I₃ := α 0 * α 4 ^ 2 - α 1 * α 3 * α 4 + α 2 * α 3 ^ 2
  let u_of (v : ℂ) := -(α 4 * v) / α 3
  let t_of (v : ℂ) := (2 * α 0 * u_of v + α 1 * v) / α 3
  let φ (v : ℂ) (hv : v ≠ 0) :=
    L3s_03_aut 1 (u_of v) 0 v (α 0 / α 3) (t_of v) (by simpa using hv)
  have hstep (v : ℂ) (hv : v ≠ 0) : L3s_03_coords (cocycleAction (φ v hv) θ).1 =
      ![0, 0, I₃ * v ^ 2 / α 3 ^ 2, α 3 * v, 0] := by
    rw [L3s_03_coords_cocycleAction]; refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      dsimp only [u_of, t_of, I₃, α] <;> field_simp [hα3] <;> ring
  have hact {i : Fin 2} {v a : ℂ} (hv : v ≠ 0) (ha : a ≠ 0)
      (h : ![0, 0, I₃ * v ^ 2 / α 3 ^ 2, α 3 * v, 0] = a • L3s_03_coords (L3s_03_rep i).1) :
      cohomOrbit ℂ L3s_03.Alg 1 W = cohomOrbit ℂ L3s_03.Alg 1 (L3s_03_W i) :=
    cohomOrbit_eq_of_action_smul hspan (L3s_03_W_submodule i) (φ v hv) ha
      (L3s_03_cohomEquiv.injective (by rw [map_smul, L3s_03_cohomEquiv_mk, cohomAction_mk,
        L3s_03_cohomEquiv_mk, hstep v hv, h]))
  by_cases hI₃ : I₃ = 0
  · refine ⟨0, hact one_ne_zero hα3 ?_⟩
    rw [L3s_03_coords_rep]; refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;> simp [α, hI₃]
  · let v := α 3 ^ 3 / I₃; have hv : v ≠ 0 := div_ne_zero (pow_ne_zero 3 hα3) hI₃
    refine ⟨1, hact hv (mul_ne_zero hα3 hv) ?_⟩
    rw [L3s_03_coords_rep]; refine fin5_ext (by simp) (by simp) ?_ (by simp [α]) (by simp)
    dsimp only [v, α]; simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val, mul_one]
    field_simp [hα3, hI₃]

/-- Orbit equality classification on `U₁(L^{3*}_{03})` (`main.tex:733-757`). -/
theorem L3s_03_nonNovikov_cohomOrbit_eq
    (W : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_03.Alg ℂ))
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ L3s_03.Alg 1) :
    ∃ i : Fin 2, cohomOrbit ℂ L3s_03.Alg 1 W = cohomOrbit ℂ L3s_03.Alg 1 (L3s_03_W i) := by
  obtain ⟨θ, _, hspan⟩ := grassmannianOne_exists_cocycle W
  by_cases h3 : L3s_03_coords θ.1 3 ≠ 0
  · exact L3s_03_cohomOrbit_eq_of_alpha3_ne hspan h3
  · have h4 := (L3s_03_nonNovikov_branch_ne_zero hW hspan).resolve_left h3
    let φ₀ := L3s_03_aut 0 1 1 0 0 0 (by norm_num)
    have h3' : L3s_03_coords (cocycleAction φ₀ θ).1 3 ≠ 0 := by
      dsimp only [φ₀]; rw [L3s_03_coords_cocycleAction]; simpa using h4
    obtain ⟨i, hi⟩ :=
      L3s_03_cohomOrbit_eq_of_alpha3_ne (cohomGrassmannAction_span_singleton hspan φ₀) h3'
    exact ⟨i, ((cohomOrbit_eq_iff W _).mpr ⟨φ₀, rfl⟩).trans hi⟩

/-- Exhaustion of `Aut(L^{3*}_{03})`-orbits on `U₁(L^{3*}_{03})` (`main.tex:733-757`). -/
theorem L3s_03_nonNovikov_orbit_exhaustive
    (W : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_03.Alg ℂ))
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ L3s_03.Alg 1) :
    ∃ i : Fin 2, W ∈ cohomOrbit ℂ L3s_03.Alg 1 (L3s_03_W i) :=
  let ⟨i, hi⟩ := L3s_03_nonNovikov_cohomOrbit_eq W hW; ⟨i, hi ▸ mem_cohomOrbit_self W⟩

private lemma L3s_03_invariants_of_cohomOrbit_eq {i j : Fin 2}
    (horb : cohomOrbit ℂ L3s_03.Alg 1 (L3s_03_W i) = cohomOrbit ℂ L3s_03.Alg 1 (L3s_03_W j)) :
    let αi := L3s_03_coords (L3s_03_rep i).1; let αj := L3s_03_coords (L3s_03_rep j).1
    αi 0 * αi 4 ^ 2 - αi 1 * αi 3 * αi 4 + αi 2 * αi 3 ^ 2 = 0 ↔
      αj 0 * αj 4 ^ 2 - αj 1 * αj 3 * αj 4 + αj 2 * αj 3 ^ 2 = 0 := by
  obtain ⟨φ, a, ha, hact⟩ := exists_action_smul_of_cohomOrbit_eq
    (L3s_03_cohomMk_rep_ne_zero i) (L3s_03_W_submodule i) (L3s_03_W_submodule j) horb
  obtain ⟨x, u, y, v, z, t, hdet, rfl⟩ := L3s_03_aut_characterization φ
  dsimp only; let αi := L3s_03_coords (L3s_03_rep i).1; let αj := L3s_03_coords (L3s_03_rep j).1
  have hco := congrArg L3s_03_cohomEquiv hact
  rw [map_smul, L3s_03_cohomEquiv_mk, cohomAction_mk, L3s_03_cohomEquiv_mk,
    L3s_03_coords_cocycleAction] at hco
  have h0 := (congrFun hco 0).symm; have h1 := (congrFun hco 1).symm
  have h2 := (congrFun hco 2).symm; have h3 := (congrFun hco 3).symm
  have h4 := (congrFun hco 4).symm
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2 h3 h4
  refine zero_iff_of_mul_eq_mul (pow_ne_zero 4 hdet) (pow_ne_zero 3 ha) ?_
  rw [show a ^ 3 * (αj 0 * αj 4 ^ 2 - αj 1 * αj 3 * αj 4 + αj 2 * αj 3 ^ 2) = (a * αj 0) *
    (a * αj 4) ^ 2 - (a * αj 1) * (a * αj 3) * (a * αj 4) + (a * αj 2) * (a * αj 3) ^ 2 by ring]
  dsimp only [αi, αj]; rw [h0, h1, h2, h3, h4]; ring

/-- The two `Aut(L^{3*}_{03})`-orbits `W₀₉, W₁₀` are distinct (`main.tex:753-757`). -/
theorem L3s_03_cohomOrbit_pairwise_distinct {i j : Fin 2} (hij : i ≠ j) :
    cohomOrbit ℂ L3s_03.Alg 1 (L3s_03_W i) ≠ cohomOrbit ℂ L3s_03.Alg 1 (L3s_03_W j) := by
  intro horb; have hinv := L3s_03_invariants_of_cohomOrbit_eq horb
  dsimp only at hinv; rw [L3s_03_coords_rep, L3s_03_coords_rep] at hinv
  fin_cases i <;> fin_cases j <;> simp at hij hinv

/-- Classification of all non-split 1-dimensional non-Novikov central extensions of `L^{3*}_{03}`
into `{L^4_{09}, L^4_{10}}` (`main.tex:758-766`). -/
theorem L3s_03_nonNovikov_centralExtension_classification
    {V : Type*} [AddCommGroup V] [Module ℂ V] (hdim : Module.finrank ℂ V = 1)
    {θ : L3s_03.Alg →ₗ[ℂ] L3s_03.Alg →ₗ[ℂ] V}
    (hθ : θ ∈ nonSplitExtensionCocycles ℂ L3s_03.Alg V)
    (hnotNov : ¬ IsNovikovMul (CentralExtension θ)) :
    Nonempty (CentralExtension θ ≃ₙₐ[ℂ] L4_09.Alg) ∨
      Nonempty (CentralExtension θ ≃ₙₐ[ℂ] L4_10.Alg) := by
  obtain ⟨i, hi⟩ := centralExtension_one_isomorphic_of_nonNovikovOrbit hdim hθ hnotNov
    L3s_03_rep L3s_03_W L3s_03_W_submodule
    (fun k ↦ goodGrassmannian_of_mem_nonNovikov (L3s_03_W_mem k))
    L3s_03_nonNovikov_cohomOrbit_eq L3s_03_model (fun k ↦ ⟨L3s_03_centralExtension_equiv_model k⟩)
  fin_cases i <;> first | exact Or.inl hi | exact Or.inr hi

/-- `L^4_{09}` and `L^4_{10}` are non-isomorphic. -/
theorem L3s_03_models_pairwise_not_isomorphic :
    Pairwise fun i j : Fin 2 ↦ ¬ Isomorphic (L3s_03_model i) (L3s_03_model j) :=
  fun _ _ hij ↦ not_isomorphic_of_cohomOrbit_ne L3s_03_rep L3s_03_W L3s_03_W_submodule
    (fun k ↦ goodGrassmannian_of_mem_nonNovikov (L3s_03_W_mem k)) L3s_03_model
    (fun k ↦ ⟨L3s_03_centralExtension_equiv_model k⟩) (L3s_03_cohomOrbit_pairwise_distinct hij)

end Sec144

end

end Papers.arxiv_2106_00336
