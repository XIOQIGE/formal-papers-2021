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

public import Papers.arxiv_2106_00336.CentralExtensionsLow

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Sqrt

/-!
# Parametric 4D Central Extensions (`L^{3*}_{05}`)

Formalization of Section 1.4.6 of Adashev–Kaygorodov–Khudoyberdiyev–Sattarov
(`arXiv:2106.00336`):

- Characterization of `Aut(L^{3*}_{05})` and its induced cohomology action on `H²_L(L^{3*}_{05})`.
- Orbit exhaustion and pairwise separation (with `L^4_{21}(-α) ≅ L^4_{21}(α)`) across
  `L^4_{17}(α)`, `L^4_{18}`, `L^4_{19}`, `L^4_{20}`, and `L^4_{21}(α)`.
- Classification of all non-split 1-dimensional non-Novikov central extensions of `L^{3*}_{05}`.

Results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2106_00336

open AlgebraVariety
open scoped Matrix Papers.arxiv_2106_00336

public section

/-! ### 1. Local Helpers -/

section Helpers

private lemma fin4_ext {α : Type*} {f g : Fin 4 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  ext k; fin_cases k <;> assumption

private lemma zero_iff_of_mul_eq_mul {p q c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (heq : c₂ * q = c₁ * p) : p = 0 ↔ q = 0 :=
  ⟨fun hp ↦ (mul_eq_zero.mp (by rw [heq, hp, mul_zero])).resolve_left hc₂,
    fun hq ↦ (mul_eq_zero.mp (by rw [← heq, hq, mul_zero])).resolve_left hc₁⟩

private lemma cocycle_eval_basis_mulVec {c₃ : AlgStruct ℂ 3} (θ : c₃.Alg →ₗ[ℂ] c₃.Alg →ₗ[ℂ] ℂ)
    (φ : c₃.Alg ≃ₙₐ[ℂ] c₃.Alg) (i j : Fin 3) :
    θ (φ (c₃.basisElem i)) (φ (c₃.basisElem j)) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        autMatrix φ a i * autMatrix φ b j * θ (c₃.basisElem a) (c₃.basisElem b) := by
  have h := congrArg (fun f : c₃.Alg →ₗ[ℂ] c₃.Alg →ₗ[ℂ] ℂ ↦
    f (φ (c₃.basisElem i)) (φ (c₃.basisElem j))) ((bilinFormEquiv c₃).symm_apply_apply θ)
  simpa only [bilinFormEquiv_symm_apply, bilinFormEquiv_apply, autMatrix_apply] using h.symm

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

private lemma not_isomorphic_of_cohomOrbit_ne₂
    {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] {r₁ r₂ : cocycles ℂ A ℂ}
    {W₁ W₂ : Grassmannian ℂ 1 (SecondCohomology ℂ A ℂ)}
    (hW₁ : W₁.submodule = Submodule.span ℂ {cohomMk ℂ A ℂ r₁})
    (hW₂ : W₂.submodule = Submodule.span ℂ {cohomMk ℂ A ℂ r₂})
    (hg₁ : W₁ ∈ goodGrassmannian ℂ A 1) (hg₂ : W₂ ∈ goodGrassmannian ℂ A 1)
    {m₁ m₂ : AlgStruct ℂ 4}
    (hm₁ : Nonempty (CentralExtension r₁.1 ≃ₙₐ[ℂ] m₁.Alg))
    (hm₂ : Nonempty (CentralExtension r₂.1 ≃ₙₐ[ℂ] m₂.Alg))
    (hne : cohomOrbit ℂ A 1 W₁ ≠ cohomOrbit ℂ A 1 W₂) : ¬ Isomorphic m₁ m₂ :=
  not_isomorphic_of_cohomOrbit_ne ![r₁, r₂] ![W₁, W₂]
    (fun k ↦ by fin_cases k <;> assumption) (fun k ↦ by fin_cases k <;> assumption)
    ![m₁, m₂] (fun k ↦ by fin_cases k <;> assumption) (i := 0) (j := 1) hne

end Helpers

/-! ### 2. Section 1.4.6: Central Extensions of `L^{3*}_{05}` -/

section Sec146

/-- Matrix of an automorphism of `L^{3*}_{05}` (`main.tex:888-896`). -/
def L3s_05_autMatrix (x y z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![x, 0, 0; y, x ^ 2, 0; z, x * y, x ^ 3]
/-- Definitional unfolding of `L3s_05_autMatrix`. -/
theorem L3s_05_autMatrix_def (x y z : ℂ) :
    L3s_05_autMatrix x y z = !![x, 0, 0; y, x ^ 2, 0; z, x * y, x ^ 3] := by rfl
/-- Coordinate formula for `L3s_05_autMatrix`. -/
@[simp] theorem L3s_05_autMatrix_apply (x y z : ℂ) (i j : Fin 3) :
    L3s_05_autMatrix x y z i j = !![x, 0, 0; y, x ^ 2, 0; z, x * y, x ^ 3] i j := by rfl
/-- Determinant of `L3s_05_autMatrix x y z` is `x ^ 6`. -/
theorem L3s_05_autMatrix_det (x y z : ℂ) : (L3s_05_autMatrix x y z).det = x ^ 6 := by
  conv_lhs => rw [L3s_05_autMatrix_def, Matrix.det_fin_three]; simp
  ring

/-- Constructs an automorphism of `L^{3*}_{05}` from `x ≠ 0` (`y, z : ℂ`). -/
noncomputable def L3s_05_aut (x y z : ℂ) (hx : x ≠ 0) : L3s_05.Alg ≃ₙₐ[ℂ] L3s_05.Alg :=
  algAutOfMatrix (L3s_05_autMatrix x y z) (by rw [L3s_05_autMatrix_det]; exact pow_ne_zero 6 hx)
    (fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_three] <;> ring)
/-- Action of `L3s_05_aut` on vectors. -/
@[simp] theorem L3s_05_aut_val (x y z : ℂ) (hx : x ≠ 0) (v : L3s_05.Alg) :
    (L3s_05_aut x y z hx v).val = L3s_05_autMatrix x y z *ᵥ v.val :=
  algAutOfMatrix_val _ _ _ v
/-- Basis image coordinates of `L3s_05_aut`. -/
@[simp] theorem L3s_05_aut_basisElem_val (x y z : ℂ) (hx : x ≠ 0) (i j : Fin 3) :
    (L3s_05_aut x y z hx (L3s_05.basisElem j)).val i =
      L3s_05_autMatrix x y z i j := algAutOfMatrix_basisElem_val _ _ _ i j
/-- Matrix of `L3s_05_aut`. -/
@[simp] theorem autMatrix_L3s_05_aut (x y z : ℂ) (hx : x ≠ 0) :
    autMatrix (L3s_05_aut x y z hx) = L3s_05_autMatrix x y z := by
  ext i j; simp [L3s_05_aut]

/-- Exact characterization of `Aut(L^{3*}_{05})`: every automorphism has matrix
`[[x, 0, 0], [y, x², 0], [z, x y, x³]]` with `x ≠ 0` (`main.tex:888-896`). -/
theorem L3s_05_aut_characterization (φ : L3s_05.Alg ≃ₙₐ[ℂ] L3s_05.Alg) :
    ∃ (x y z : ℂ) (hx : x ≠ 0), φ = L3s_05_aut x y z hx := by
  let M := autMatrix φ
  rcases (L3s_05_annihilator ▸ Submodule.mem_span_singleton).mp
      (NonAssocAlgebra.annihilator_map φ ▸ Submodule.mem_map_of_mem
        (L3s_05_annihilator ▸ Submodule.subset_span rfl)) with ⟨a, ha⟩
  have h02 : M 0 2 = 0 := by simpa [M] using congrArg (fun v : L3s_05.Alg ↦ v.val 0) ha.symm
  have h12 : M 1 2 = 0 := by simpa [M] using congrArg (fun v : L3s_05.Alg ↦ v.val 1) ha.symm
  have h00 : φ (L3s_05.basisElem 0) * φ (L3s_05.basisElem 0) = φ (L3s_05.basisElem 1) := by
    rw [← map_mul]; congr 1
    ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]
  have h01 : M 0 1 = 0 := by
    simpa [M, LinearMap.BilinAlg.mul_val, Fin.sum_univ_three] using
      (congrArg (fun v : L3s_05.Alg ↦ v.val 0) h00).symm
  have h11 : M 1 1 = (M 0 0) ^ 2 := by
    simpa [M, LinearMap.BilinAlg.mul_val, Fin.sum_univ_three, sq] using
      (congrArg (fun v : L3s_05.Alg ↦ v.val 1) h00).symm
  have h21 : M 2 1 = M 0 0 * M 1 0 := by
    simpa [M, LinearMap.BilinAlg.mul_val, Fin.sum_univ_three, mul_comm] using
      (congrArg (fun v : L3s_05.Alg ↦ v.val 2) h00).symm
  have h10 : φ (L3s_05.basisElem 1) * φ (L3s_05.basisElem 0) = φ (L3s_05.basisElem 2) := by
    rw [← map_mul]; congr 1
    ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]
  have h22 : M 2 2 = (M 0 0) ^ 3 := by
    have hv := (congrArg (fun v : L3s_05.Alg ↦ v.val 2) h10).symm
    simp only [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply, Fin.sum_univ_three,
      L3s_05_apply] at hv
    have hv' : M 2 2 = M 1 1 * M 0 0 := by simpa [M] using hv
    rw [hv', h11]; ring
  have hM : M = L3s_05_autMatrix (M 0 0) (M 1 0) (M 2 0) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [M, L3s_05_autMatrix_apply, Matrix.of_apply] <;>
      first | exact h01 | exact h02 | exact h11 | exact h12 | exact h21 | exact h22 | rfl
  have hx : M 0 0 ≠ 0 := fun h0 ↦ autMatrix_det_ne_zero φ <| by
    change M.det = 0; rw [hM, L3s_05_autMatrix_det, h0]; norm_num
  exact ⟨M 0 0, M 1 0, M 2 0, hx,
    algAut_eq_of_autMatrix_eq (by simpa [autMatrix_L3s_05_aut] using hM)⟩

/-- Action of `L3s_05_aut x y z` on cocycle coordinates (`main.tex:915-918`). -/
theorem L3s_05_coords_cocycleAction (x y z : ℂ) (hx : x ≠ 0) (θ : cocycles ℂ L3s_05.Alg ℂ) :
    let α := L3s_05_coords θ.1
    L3s_05_coords (cocycleAction (L3s_05_aut x y z hx) θ).1 =
      ![α 0 * x ^ 3 + (α 1 + α 2) * x ^ 2 * y + α 3 * x * y ^ 2,
        α 1 * x ^ 4 + α 3 * x ^ 3 * y,
        α 2 * x ^ 4 + α 3 * x ^ 3 * y,
        α 3 * x ^ 5] := by
  have hc := L3s_05_mem_cocycles_iff.mp θ.2
  simp only [L3s_05_coords_apply, cocycleAction_coe, bilinAction_apply, cocycle_eval_basis_mulVec,
    autMatrix_L3s_05_aut, Fin.sum_univ_three, L3s_05_autMatrix_apply]
  refine fin4_ext ?_ ?_ ?_ ?_ <;> · simp [hc.1, hc.2.1, hc.2.2]; ring

/-- Representative cocycle for `L^4_{17}(α)`. -/
def L3s_05_rep17 (alpha : ℂ) : cocycles ℂ L3s_05.Alg ℂ :=
  alpha • L3s_05_basisCocycles 1 + L3s_05_basisCocycles 2
/-- Representative cocycle for `L^4_{18}`. -/
def L3s_05_rep18 : cocycles ℂ L3s_05.Alg ℂ :=
  L3s_05_basisCocycles 0 - L3s_05_basisCocycles 1 + L3s_05_basisCocycles 2
/-- Representative cocycle for `L^4_{19}`. -/
def L3s_05_rep19 : cocycles ℂ L3s_05.Alg ℂ := L3s_05_basisCocycles 3
/-- Representative cocycle for `L^4_{20}`. -/
def L3s_05_rep20 : cocycles ℂ L3s_05.Alg ℂ := L3s_05_basisCocycles 1 + L3s_05_basisCocycles 3
/-- Representative cocycle for `L^4_{21}(α)`. -/
def L3s_05_rep21 (alpha : ℂ) : cocycles ℂ L3s_05.Alg ℂ :=
  L3s_05_basisCocycles 0 + alpha • L3s_05_basisCocycles 1 + L3s_05_basisCocycles 3

/-- Coordinates of `L3s_05_rep17 alpha`. -/
theorem L3s_05_coords_rep17 (alpha : ℂ) :
    L3s_05_coords (L3s_05_rep17 alpha).1 = ![0, alpha, 1, 0] := by
  refine fin4_ext ?_ ?_ ?_ ?_ <;> simp [L3s_05_rep17]
/-- Coordinates of `L3s_05_rep18`. -/
theorem L3s_05_coords_rep18 : L3s_05_coords L3s_05_rep18.1 = ![1, -1, 1, 0] := by
  refine fin4_ext ?_ ?_ ?_ ?_ <;> simp [L3s_05_rep18]
/-- Coordinates of `L3s_05_rep19`. -/
theorem L3s_05_coords_rep19 : L3s_05_coords L3s_05_rep19.1 = ![0, 0, 0, 1] := by
  refine fin4_ext ?_ ?_ ?_ ?_ <;> simp [L3s_05_rep19]
/-- Coordinates of `L3s_05_rep20`. -/
theorem L3s_05_coords_rep20 : L3s_05_coords L3s_05_rep20.1 = ![0, 1, 0, 1] := by
  refine fin4_ext ?_ ?_ ?_ ?_ <;> simp [L3s_05_rep20]
/-- Coordinates of `L3s_05_rep21 alpha`. -/
theorem L3s_05_coords_rep21 (alpha : ℂ) :
    L3s_05_coords (L3s_05_rep21 alpha).1 = ![1, alpha, 0, 1] := by
  refine fin4_ext ?_ ?_ ?_ ?_ <;> simp [L3s_05_rep21]

private lemma L3s_05_cohomMk_ne_zero {θ : cocycles ℂ L3s_05.Alg ℂ}
    (h : L3s_05_coords θ.1 2 ≠ 0 ∨ L3s_05_coords θ.1 3 ≠ 0) :
    cohomMk ℂ L3s_05.Alg ℂ θ ≠ 0 := by
  intro hc
  have hco := congrArg L3s_05_cohomEquiv hc
  rw [L3s_05_cohomEquiv_mk, map_zero] at hco
  rcases h with h2 | h3
  · exact h2 (congrFun hco 2)
  · exact h3 (congrFun hco 3)

/-- Representative 1D subspace for `L^4_{17}(α)`. -/
def L3s_05_W17 (alpha : ℂ) : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_05.Alg ℂ) :=
  grassmannianOneOfCocycle (L3s_05_rep17 alpha)
    (L3s_05_cohomMk_ne_zero (Or.inl (by rw [L3s_05_coords_rep17]; simp)))
/-- Representative 1D subspace for `L^4_{18}`. -/
def L3s_05_W18 : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_05.Alg ℂ) :=
  grassmannianOneOfCocycle L3s_05_rep18
    (L3s_05_cohomMk_ne_zero (Or.inl (by rw [L3s_05_coords_rep18]; simp)))
/-- Representative 1D subspace for `L^4_{19}`. -/
def L3s_05_W19 : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_05.Alg ℂ) :=
  grassmannianOneOfCocycle L3s_05_rep19
    (L3s_05_cohomMk_ne_zero (Or.inr (by rw [L3s_05_coords_rep19]; simp)))
/-- Representative 1D subspace for `L^4_{20}`. -/
def L3s_05_W20 : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_05.Alg ℂ) :=
  grassmannianOneOfCocycle L3s_05_rep20
    (L3s_05_cohomMk_ne_zero (Or.inr (by rw [L3s_05_coords_rep20]; simp)))
/-- Representative 1D subspace for `L^4_{21}(α)`. -/
def L3s_05_W21 (alpha : ℂ) : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_05.Alg ℂ) :=
  grassmannianOneOfCocycle (L3s_05_rep21 alpha)
    (L3s_05_cohomMk_ne_zero (Or.inr (by rw [L3s_05_coords_rep21]; simp)))

/-- Submodule of `L3s_05_W17 alpha`. -/
@[simp] theorem L3s_05_W17_submodule (alpha : ℂ) : (L3s_05_W17 alpha).submodule =
    Submodule.span ℂ {cohomMk ℂ L3s_05.Alg ℂ (L3s_05_rep17 alpha)} :=
  grassmannianOneOfCocycle_submodule _ _
/-- Submodule of `L3s_05_W18`. -/
@[simp] theorem L3s_05_W18_submodule :
    L3s_05_W18.submodule = Submodule.span ℂ {cohomMk ℂ L3s_05.Alg ℂ L3s_05_rep18} :=
  grassmannianOneOfCocycle_submodule _ _
/-- Submodule of `L3s_05_W19`. -/
@[simp] theorem L3s_05_W19_submodule :
    L3s_05_W19.submodule = Submodule.span ℂ {cohomMk ℂ L3s_05.Alg ℂ L3s_05_rep19} :=
  grassmannianOneOfCocycle_submodule _ _
/-- Submodule of `L3s_05_W20`. -/
@[simp] theorem L3s_05_W20_submodule :
    L3s_05_W20.submodule = Submodule.span ℂ {cohomMk ℂ L3s_05.Alg ℂ L3s_05_rep20} :=
  grassmannianOneOfCocycle_submodule _ _
/-- Submodule of `L3s_05_W21 alpha`. -/
@[simp] theorem L3s_05_W21_submodule (alpha : ℂ) : (L3s_05_W21 alpha).submodule =
    Submodule.span ℂ {cohomMk ℂ L3s_05.Alg ℂ (L3s_05_rep21 alpha)} :=
  grassmannianOneOfCocycle_submodule _ _

private lemma L3s_05_W_mem_of_rep {W : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_05.Alg ℂ)}
    {θ : cocycles ℂ L3s_05.Alg ℂ}
    (hspan : W.submodule = Submodule.span ℂ {cohomMk ℂ L3s_05.Alg ℂ θ})
    (hbranch : L3s_05_coords θ.1 2 ≠ 0 ∨ L3s_05_coords θ.1 3 ≠ 0) :
    W ∈ nonNovikovGoodGrassmannian ℂ L3s_05.Alg 1 := by
  refine mem_nonNovikovGoodGrassmannian_of_rep hspan (eq_bot_iff.mpr ?_) ?_
  · intro x ⟨hxθ, hxA⟩
    rcases (L3s_05_annihilator ▸ Submodule.mem_span_singleton).mp hxA with ⟨a, rfl⟩
    have hθ := mem_annihilatorBilin_iff.mp hxθ
    have h1 := (hθ (L3s_05.basisElem 0)).1
    have h2 := (hθ (L3s_05.basisElem 0)).2
    have h3 := (hθ (L3s_05.basisElem 1)).2
    simp only [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul] at h1 h2 h3
    have hc := L3s_05_mem_cocycles_iff.mp θ.2
    have ha0 : a = 0 := by
      rcases hbranch with hc2 | hc3
      · apply (mul_eq_zero.mp _).resolve_right hc2
        simpa [L3s_05_coords_apply, hc.1] using
          show a * (θ.1 (L3s_05.basisElem 0) (L3s_05.basisElem 2) +
            θ.1 (L3s_05.basisElem 2) (L3s_05.basisElem 0)) = 0 by linear_combination h2 + h1
      · exact (mul_eq_zero.mp h3).resolve_right (by simpa [L3s_05_coords_apply] using hc3)
    simp [ha0]
  · intro hN; have hn := L3s_05_mem_novikovCocycles_iff.mp hN
    rcases hbranch with hc2 | hc3
    · exact hc2 (by simpa [L3s_05_coords_apply] using hn.2.1)
    · exact hc3 (by simpa [L3s_05_coords_apply] using hn.2.2.1)

/-- `L3s_05_W17 alpha` belongs to `U₁(L^{3*}_{05})`. -/
theorem L3s_05_W17_mem (alpha : ℂ) :
    L3s_05_W17 alpha ∈ nonNovikovGoodGrassmannian ℂ L3s_05.Alg 1 :=
  L3s_05_W_mem_of_rep (L3s_05_W17_submodule alpha)
    (Or.inl (by rw [L3s_05_coords_rep17]; simp))
/-- `L3s_05_W18` belongs to `U₁(L^{3*}_{05})`. -/
theorem L3s_05_W18_mem : L3s_05_W18 ∈ nonNovikovGoodGrassmannian ℂ L3s_05.Alg 1 :=
  L3s_05_W_mem_of_rep L3s_05_W18_submodule (Or.inl (by rw [L3s_05_coords_rep18]; simp))
/-- `L3s_05_W19` belongs to `U₁(L^{3*}_{05})`. -/
theorem L3s_05_W19_mem : L3s_05_W19 ∈ nonNovikovGoodGrassmannian ℂ L3s_05.Alg 1 :=
  L3s_05_W_mem_of_rep L3s_05_W19_submodule (Or.inr (by rw [L3s_05_coords_rep19]; simp))
/-- `L3s_05_W20` belongs to `U₁(L^{3*}_{05})`. -/
theorem L3s_05_W20_mem : L3s_05_W20 ∈ nonNovikovGoodGrassmannian ℂ L3s_05.Alg 1 :=
  L3s_05_W_mem_of_rep L3s_05_W20_submodule (Or.inr (by rw [L3s_05_coords_rep20]; simp))
/-- `L3s_05_W21 alpha` belongs to `U₁(L^{3*}_{05})`. -/
theorem L3s_05_W21_mem (alpha : ℂ) :
    L3s_05_W21 alpha ∈ nonNovikovGoodGrassmannian ℂ L3s_05.Alg 1 :=
  L3s_05_W_mem_of_rep (L3s_05_W21_submodule alpha)
    (Or.inr (by rw [L3s_05_coords_rep21]; simp))

/-- `CentralExtension (L3s_05_rep17 alpha).1 ≃ₙₐ[ℂ] (L4_17 alpha).Alg`. -/
def L3s_05_centralExtension_equiv_L4_17 (alpha : ℂ) :
    CentralExtension (L3s_05_rep17 alpha).1 ≃ₙₐ[ℂ] (L4_17 alpha).Alg :=
  algEquiv_centralExtension_of_coords
    (fun a b d ↦ by fin_cases a <;> fin_cases b <;> fin_cases d <;> simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [L3s_05_rep17]; ring)
    (fun a d ↦ by fin_cases a <;> fin_cases d <;> simp)
/-- `CentralExtension L3s_05_rep18.1 ≃ₙₐ[ℂ] L4_18.Alg`. -/
def L3s_05_centralExtension_equiv_L4_18 :
    CentralExtension L3s_05_rep18.1 ≃ₙₐ[ℂ] L4_18.Alg :=
  algEquiv_centralExtension_of_coords
    (fun a b d ↦ by fin_cases a <;> fin_cases b <;> fin_cases d <;> simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [L3s_05_rep18]; ring)
    (fun a d ↦ by fin_cases a <;> fin_cases d <;> simp)
/-- `CentralExtension L3s_05_rep19.1 ≃ₙₐ[ℂ] L4_19.Alg`. -/
def L3s_05_centralExtension_equiv_L4_19 :
    CentralExtension L3s_05_rep19.1 ≃ₙₐ[ℂ] L4_19.Alg :=
  algEquiv_centralExtension_of_coords
    (fun a b d ↦ by fin_cases a <;> fin_cases b <;> fin_cases d <;> simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [L3s_05_rep19])
    (fun a d ↦ by fin_cases a <;> fin_cases d <;> simp)
/-- `CentralExtension L3s_05_rep20.1 ≃ₙₐ[ℂ] L4_20.Alg`. -/
def L3s_05_centralExtension_equiv_L4_20 :
    CentralExtension L3s_05_rep20.1 ≃ₙₐ[ℂ] L4_20.Alg :=
  algEquiv_centralExtension_of_coords
    (fun a b d ↦ by fin_cases a <;> fin_cases b <;> fin_cases d <;> simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [L3s_05_rep20])
    (fun a d ↦ by fin_cases a <;> fin_cases d <;> simp)
/-- `CentralExtension (L3s_05_rep21 alpha).1 ≃ₙₐ[ℂ] (L4_21 alpha).Alg`. -/
def L3s_05_centralExtension_equiv_L4_21 (alpha : ℂ) :
    CentralExtension (L3s_05_rep21 alpha).1 ≃ₙₐ[ℂ] (L4_21 alpha).Alg :=
  algEquiv_centralExtension_of_coords
    (fun a b d ↦ by fin_cases a <;> fin_cases b <;> fin_cases d <;> simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [L3s_05_rep21])
    (fun a d ↦ by fin_cases a <;> fin_cases d <;> simp)

/-- For any `W ∈ U₁(L^{3*}_{05})` with `W = span {[θ]}`, `(α₃, α₄) ≠ (0, 0)` (`main.tex:922`). -/
theorem L3s_05_nonNovikov_branch_ne_zero
    {W : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_05.Alg ℂ)}
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ L3s_05.Alg 1)
    {θ : cocycles ℂ L3s_05.Alg ℂ}
    (hspan : W.submodule = Submodule.span ℂ {cohomMk ℂ L3s_05.Alg ℂ θ}) :
    L3s_05_coords θ.1 2 ≠ 0 ∨ L3s_05_coords θ.1 3 ≠ 0 := by
  by_contra h; push Not at h; apply not_mem_novikovCocycles_of_mem_nonNovikov hW hspan
  rw [L3s_05_mem_novikovCocycles_iff]
  have hc := L3s_05_mem_cocycles_iff.mp θ.2
  simp only [L3s_05_coords_apply, Matrix.cons_val] at h
  exact ⟨by linear_combination -hc.1 + h.1, h.1, h.2, hc.2.1, hc.2.2⟩

/-- Orbit equality classification on `U₁(L^{3*}_{05})` (`main.tex:922-960`). -/
theorem L3s_05_nonNovikov_cohomOrbit_eq
    (W : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_05.Alg ℂ))
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ L3s_05.Alg 1) :
    (∃ alpha : ℂ, cohomOrbit ℂ L3s_05.Alg 1 W =
      cohomOrbit ℂ L3s_05.Alg 1 (L3s_05_W17 alpha)) ∨
    cohomOrbit ℂ L3s_05.Alg 1 W = cohomOrbit ℂ L3s_05.Alg 1 L3s_05_W18 ∨
    cohomOrbit ℂ L3s_05.Alg 1 W = cohomOrbit ℂ L3s_05.Alg 1 L3s_05_W19 ∨
    cohomOrbit ℂ L3s_05.Alg 1 W = cohomOrbit ℂ L3s_05.Alg 1 L3s_05_W20 ∨
    (∃ alpha : ℂ, cohomOrbit ℂ L3s_05.Alg 1 W =
      cohomOrbit ℂ L3s_05.Alg 1 (L3s_05_W21 alpha)) := by
  obtain ⟨θ, _, hspan⟩ := grassmannianOne_exists_cocycle W
  let α := L3s_05_coords θ.1
  have hact {Wrep : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_05.Alg ℂ)}
      {rep : cocycles ℂ L3s_05.Alg ℂ}
      (hWrep : Wrep.submodule = Submodule.span ℂ {cohomMk ℂ L3s_05.Alg ℂ rep})
      (φ : L3s_05.Alg ≃ₙₐ[ℂ] L3s_05.Alg) {a : ℂ} (ha : a ≠ 0)
      (h : L3s_05_coords (cocycleAction φ θ).1 = a • L3s_05_coords rep.1) :
      cohomOrbit ℂ L3s_05.Alg 1 W = cohomOrbit ℂ L3s_05.Alg 1 Wrep :=
    cohomOrbit_eq_of_action_smul hspan hWrep φ ha (L3s_05_cohomEquiv.injective
      (by rw [map_smul, L3s_05_cohomEquiv_mk, cohomAction_mk, L3s_05_cohomEquiv_mk, h]))
  by_cases h3 : α 3 = 0
  · have h3' : L3s_05_coords θ.1 3 = 0 := h3
    have h2 : α 2 ≠ 0 := (L3s_05_nonNovikov_branch_ne_zero hW hspan).resolve_right (not_not.mpr h3)
    have h2' : L3s_05_coords θ.1 2 ≠ 0 := h2
    by_cases h12 : α 1 + α 2 ≠ 0
    · have h12' : L3s_05_coords θ.1 1 + L3s_05_coords θ.1 2 ≠ 0 := h12
      refine Or.inl ⟨α 1 / α 2, hact (L3s_05_W17_submodule (α 1 / α 2))
        (L3s_05_aut 1 (-α 0 / (α 1 + α 2)) 0 one_ne_zero) h2 ?_⟩
      rw [L3s_05_coords_cocycleAction, L3s_05_coords_rep17]
      refine fin4_ext ?_ ?_ ?_ ?_ <;>
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;> rw [h3']
      · dsimp only [α]; field_simp [h12']; ring
      · dsimp only [α]; field_simp [h2']; ring
      · ring
      · ring
    · have h1 : α 1 = -α 2 := eq_neg_of_add_eq_zero_left (not_not.mp h12)
      have h1' : L3s_05_coords θ.1 1 = -L3s_05_coords θ.1 2 := h1
      by_cases h0 : α 0 = 0
      · refine Or.inl ⟨-1, hact (L3s_05_W17_submodule (-1))
          (L3s_05_aut 1 0 0 one_ne_zero) h2 ?_⟩
        rw [L3s_05_coords_cocycleAction, L3s_05_coords_rep17]
        refine fin4_ext (by simp [α, h0]) (by simp [α, h1]) (by simp [α]) (by simp [α, h3])
      · let x := α 0 / α 2; have hx : x ≠ 0 := div_ne_zero h0 h2
        refine Or.inr (Or.inl (hact L3s_05_W18_submodule (L3s_05_aut x 0 0 hx)
          (mul_ne_zero h0 (pow_ne_zero 3 hx)) ?_))
        rw [L3s_05_coords_cocycleAction, L3s_05_coords_rep18]
        refine fin4_ext (by simp [α]) ?_ ?_ (by simp [α, h3]) <;>
          simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val] <;>
          dsimp only [x, α] <;> simp only [h1', h3'] <;> field_simp [h2'] <;> ring
  · have h3' : L3s_05_coords θ.1 3 ≠ 0 := h3
    let D := α 0 * α 3 - α 1 * α 2
    let y_of (x : ℂ) := -(α 2 * x) / α 3
    have hstep (x : ℂ) (hx : x ≠ 0) :
        L3s_05_coords (cocycleAction (L3s_05_aut x (y_of x) 0 hx) θ).1 =
          ![D * x ^ 3 / α 3, (α 1 - α 2) * x ^ 4, 0, α 3 * x ^ 5] := by
      rw [L3s_05_coords_cocycleAction]; refine fin4_ext ?_ ?_ ?_ ?_ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        dsimp only [y_of, D, α] <;> field_simp [h3'] <;> ring
    by_cases hD : D = 0
    · by_cases h12 : α 1 - α 2 = 0
      · refine Or.inr (Or.inr (Or.inl (hact L3s_05_W19_submodule
          (L3s_05_aut 1 (y_of 1) 0 one_ne_zero) h3 ?_)))
        rw [hstep 1 one_ne_zero, L3s_05_coords_rep19]
        refine fin4_ext (by simp [hD]) (by simp [h12]) (by simp) (by simp [α])
      · let x := (α 1 - α 2) / α 3; have hx : x ≠ 0 := div_ne_zero h12 h3
        refine Or.inr (Or.inr (Or.inr (Or.inl (hact L3s_05_W20_submodule
          (L3s_05_aut x (y_of x) 0 hx) (mul_ne_zero h3 (pow_ne_zero 5 hx)) ?_))))
        rw [hstep x hx, L3s_05_coords_rep20]
        refine fin4_ext (by simp [hD]) ?_ (by simp) (by simp [α])
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
        dsimp only [x]; field_simp [h3]
    · let x := Complex.sqrt (D / α 3 ^ 2)
      have hx_sq : x ^ 2 = D / α 3 ^ 2 := Complex.sq_sqrt (D / α 3 ^ 2)
      have hx : x ≠ 0 := fun hx0 ↦
        div_ne_zero hD (pow_ne_zero 2 h3) (by rw [← hx_sq, hx0]; norm_num)
      let beta := (α 1 - α 2) / (α 3 * x)
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨beta, hact (L3s_05_W21_submodule beta)
        (L3s_05_aut x (y_of x) 0 hx) (mul_ne_zero h3 (pow_ne_zero 5 hx)) ?_⟩)))
      rw [hstep x hx, L3s_05_coords_rep21]
      refine fin4_ext ?_ ?_ (by simp) (by simp [α]) <;>
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      · have hD' : D = α 3 ^ 2 * x ^ 2 := by rw [hx_sq]; field_simp [h3]
        rw [hD']; field_simp [h3]
      · dsimp only [beta]; field_simp [h3, hx]

/-- Exhaustion of `Aut(L^{3*}_{05})`-orbits on `U₁(L^{3*}_{05})`. -/
theorem L3s_05_nonNovikov_orbit_exhaustive
    (W : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_05.Alg ℂ))
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ L3s_05.Alg 1) :
    (∃ alpha : ℂ, W ∈ cohomOrbit ℂ L3s_05.Alg 1 (L3s_05_W17 alpha)) ∨
    W ∈ cohomOrbit ℂ L3s_05.Alg 1 L3s_05_W18 ∨
    W ∈ cohomOrbit ℂ L3s_05.Alg 1 L3s_05_W19 ∨
    W ∈ cohomOrbit ℂ L3s_05.Alg 1 L3s_05_W20 ∨
    (∃ alpha : ℂ, W ∈ cohomOrbit ℂ L3s_05.Alg 1 (L3s_05_W21 alpha)) := by
  rcases L3s_05_nonNovikov_cohomOrbit_eq W hW with ⟨a, ha⟩ | h | h | h | ⟨a, ha⟩
  · exact Or.inl ⟨a, ha ▸ mem_cohomOrbit_self W⟩
  · exact Or.inr (Or.inl (h ▸ mem_cohomOrbit_self W))
  · exact Or.inr (Or.inr (Or.inl (h ▸ mem_cohomOrbit_self W)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h ▸ mem_cohomOrbit_self W))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha ▸ mem_cohomOrbit_self W⟩)))

/-- `L^4_{21}(-α)` and `L^4_{21}(α)` lie in the same `Aut(L^{3*}_{05})`-orbit (`x = -1`). -/
theorem L3s_05_W21_neg_orbit_eq (alpha : ℂ) :
    cohomOrbit ℂ L3s_05.Alg 1 (L3s_05_W21 (-alpha)) =
      cohomOrbit ℂ L3s_05.Alg 1 (L3s_05_W21 alpha) :=
  cohomOrbit_eq_of_action_smul (a := (-1 : ℂ)) (L3s_05_W21_submodule (-alpha))
    (L3s_05_W21_submodule alpha) (L3s_05_aut (-1) 0 0 (by norm_num)) (by norm_num)
    (L3s_05_cohomEquiv.injective (by
      rw [map_smul, L3s_05_cohomEquiv_mk, cohomAction_mk, L3s_05_cohomEquiv_mk,
        L3s_05_coords_cocycleAction, L3s_05_coords_rep21, L3s_05_coords_rep21]
      refine fin4_ext ?_ ?_ ?_ ?_ <;> simp <;> ring))

/-- `L^4_{21}(-α)` and `L^4_{21}(α)` are isomorphic. -/
theorem L4_21_neg_isomorphic (alpha : ℂ) : Isomorphic (L4_21 (-alpha)) (L4_21 alpha) := by
  obtain ⟨hns₁, hW₁⟩ := mem_nonSplit_of_span_singleton
    (goodGrassmannian_of_mem_nonNovikov (L3s_05_W21_mem (-alpha)))
    (L3s_05_W21_submodule (-alpha))
  obtain ⟨hns₂, hW₂⟩ := mem_nonSplit_of_span_singleton
    (goodGrassmannian_of_mem_nonNovikov (L3s_05_W21_mem alpha))
    (L3s_05_W21_submodule alpha)
  obtain ⟨E⟩ := (nonempty_algEquiv_centralExtension_iff_cohomOrbit_eq
    (Module.Basis.singleton (Fin 1) ℂ) hns₁ hns₂).mpr
    (hW₁ ▸ hW₂ ▸ L3s_05_W21_neg_orbit_eq alpha)
  exact isomorphic_iff_nonempty_algEquiv.mpr
    ⟨(L3s_05_centralExtension_equiv_L4_21 (-alpha)).symm.trans
      (E.trans (L3s_05_centralExtension_equiv_L4_21 alpha))⟩

private lemma L3s_05_invariants_of_cohomOrbit_eq {r₁ r₂ : cocycles ℂ L3s_05.Alg ℂ}
    {W₁ W₂ : Grassmannian ℂ 1 (SecondCohomology ℂ L3s_05.Alg ℂ)}
    (hr₁ : cohomMk ℂ L3s_05.Alg ℂ r₁ ≠ 0)
    (hW₁ : W₁.submodule = Submodule.span ℂ {cohomMk ℂ L3s_05.Alg ℂ r₁})
    (hW₂ : W₂.submodule = Submodule.span ℂ {cohomMk ℂ L3s_05.Alg ℂ r₂})
    (horb : cohomOrbit ℂ L3s_05.Alg 1 W₁ = cohomOrbit ℂ L3s_05.Alg 1 W₂) :
    let α := L3s_05_coords r₁.1; let β := L3s_05_coords r₂.1
    (α 3 = 0 ↔ β 3 = 0) ∧
    (α 3 = 0 → β 3 = 0 → α 1 * β 2 = β 1 * α 2 ∧
      (α 1 + α 2 = 0 → (α 0 = 0 ↔ β 0 = 0))) ∧
    (α 0 * α 3 - α 1 * α 2 = 0 ↔ β 0 * β 3 - β 1 * β 2 = 0) ∧
    (α 1 - α 2 = 0 ↔ β 1 - β 2 = 0) ∧
    (α 2 = 0 → β 2 = 0 → α 3 = 1 → β 3 = 1 → α 0 = 1 → β 0 = 1 → α 1 ^ 2 = β 1 ^ 2) := by
  obtain ⟨φ, a, ha, hact⟩ := exists_action_smul_of_cohomOrbit_eq hr₁ hW₁ hW₂ horb
  obtain ⟨x, y, z, hx, rfl⟩ := L3s_05_aut_characterization φ
  have hco := congrArg L3s_05_cohomEquiv hact
  rw [map_smul, L3s_05_cohomEquiv_mk, cohomAction_mk, L3s_05_cohomEquiv_mk,
    L3s_05_coords_cocycleAction] at hco
  set α := L3s_05_coords r₁.1; set β := L3s_05_coords r₂.1
  have h0 := (congrFun hco 0).symm; have h1 := (congrFun hco 1).symm
  have h2 := (congrFun hco 2).symm; have h3 := (congrFun hco 3).symm
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2 h3
  refine ⟨zero_iff_of_mul_eq_mul (pow_ne_zero 5 hx) ha (by simpa [mul_comm] using h3),
    ?_, ?_, ?_, ?_⟩
  · intro hα3 hβ3
    have h1' : a * β 1 = α 1 * x ^ 4 := by simpa [hα3] using h1
    have h2' : a * β 2 = α 2 * x ^ 4 := by simpa [hα3] using h2
    refine ⟨mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero 4 hx)) (by
      linear_combination α 1 * x ^ 4 * h2' - α 2 * x ^ 4 * h1'), fun h12 ↦ ?_⟩
    exact zero_iff_of_mul_eq_mul (pow_ne_zero 3 hx) ha (by
      rw [h0, h12, hα3]; ring)
  · refine zero_iff_of_mul_eq_mul (pow_ne_zero 8 hx) (pow_ne_zero 2 ha) ?_
    rw [show a ^ 2 * (β 0 * β 3 - β 1 * β 2) = (a * β 0) * (a * β 3) - (a * β 1) * (a * β 2)
      by ring, h0, h1, h2, h3]; ring
  · refine zero_iff_of_mul_eq_mul (pow_ne_zero 4 hx) ha ?_
    rw [show a * (β 1 - β 2) = a * β 1 - a * β 2 by ring, h1, h2]; ring
  · intro hα2 hβ2 hα3 hβ3 hα0 hβ0
    have ha_eq : a = x ^ 5 := by simpa [hα3, hβ3] using h3
    have hy0 : y = 0 := by
      have hy' : a * 0 = (α 2 * x ^ 4 + α 3 * x ^ 3 * y) := by simpa [hβ2] using h2
      rw [hα2, hα3, zero_mul, zero_add, one_mul, mul_zero] at hy'
      exact (mul_eq_zero.mp hy'.symm).resolve_left (pow_ne_zero 3 hx)
    have h0' : x ^ 5 = x ^ 3 := by simpa [ha_eq, hα0, hβ0, hy0] using h0
    have hx2 : x ^ 2 = 1 := mul_right_cancel₀ (pow_ne_zero 3 hx) (by linear_combination h0')
    have h1' : x ^ 5 * β 1 = α 1 * x ^ 4 := by simpa [ha_eq, hy0] using h1
    have hxb : x * β 1 = α 1 := mul_right_cancel₀ (pow_ne_zero 4 hx) (by linear_combination h1')
    calc α 1 ^ 2 = (x * β 1) ^ 2 := by rw [hxb]
      _ = x ^ 2 * β 1 ^ 2 := by ring
      _ = β 1 ^ 2 := by rw [hx2, one_mul]

/-- Pairwise orbit distinctness across all five `L^{3*}_{05}` families (`main.tex:954-960`). -/
theorem L3s_05_cohomOrbit_pairwise_distinct :
    (∀ {alpha beta : ℂ}, alpha ≠ beta →
      cohomOrbit ℂ L3s_05.Alg 1 (L3s_05_W17 alpha) ≠
        cohomOrbit ℂ L3s_05.Alg 1 (L3s_05_W17 beta)) ∧
    (∀ alpha : ℂ,
      cohomOrbit ℂ L3s_05.Alg 1 (L3s_05_W17 alpha) ≠ cohomOrbit ℂ L3s_05.Alg 1 L3s_05_W18) ∧
    (∀ alpha : ℂ,
      cohomOrbit ℂ L3s_05.Alg 1 (L3s_05_W17 alpha) ≠ cohomOrbit ℂ L3s_05.Alg 1 L3s_05_W19) ∧
    (∀ alpha : ℂ,
      cohomOrbit ℂ L3s_05.Alg 1 (L3s_05_W17 alpha) ≠ cohomOrbit ℂ L3s_05.Alg 1 L3s_05_W20) ∧
    (∀ alpha beta : ℂ,
      cohomOrbit ℂ L3s_05.Alg 1 (L3s_05_W17 alpha) ≠
        cohomOrbit ℂ L3s_05.Alg 1 (L3s_05_W21 beta)) ∧
    (cohomOrbit ℂ L3s_05.Alg 1 L3s_05_W18 ≠ cohomOrbit ℂ L3s_05.Alg 1 L3s_05_W19) ∧
    (cohomOrbit ℂ L3s_05.Alg 1 L3s_05_W18 ≠ cohomOrbit ℂ L3s_05.Alg 1 L3s_05_W20) ∧
    (∀ alpha : ℂ,
      cohomOrbit ℂ L3s_05.Alg 1 L3s_05_W18 ≠ cohomOrbit ℂ L3s_05.Alg 1 (L3s_05_W21 alpha)) ∧
    (cohomOrbit ℂ L3s_05.Alg 1 L3s_05_W19 ≠ cohomOrbit ℂ L3s_05.Alg 1 L3s_05_W20) ∧
    (∀ alpha : ℂ,
      cohomOrbit ℂ L3s_05.Alg 1 L3s_05_W19 ≠ cohomOrbit ℂ L3s_05.Alg 1 (L3s_05_W21 alpha)) ∧
    (∀ alpha : ℂ,
      cohomOrbit ℂ L3s_05.Alg 1 L3s_05_W20 ≠ cohomOrbit ℂ L3s_05.Alg 1 (L3s_05_W21 alpha)) ∧
    (∀ {alpha beta : ℂ}, alpha ^ 2 ≠ beta ^ 2 →
      cohomOrbit ℂ L3s_05.Alg 1 (L3s_05_W21 alpha) ≠
        cohomOrbit ℂ L3s_05.Alg 1 (L3s_05_W21 beta)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro alpha beta hab horb
    have h := (L3s_05_invariants_of_cohomOrbit_eq
      (L3s_05_cohomMk_ne_zero (Or.inl (by rw [L3s_05_coords_rep17]; simp)))
      (L3s_05_W17_submodule alpha) (L3s_05_W17_submodule beta) horb).2.1
    simp only [L3s_05_coords_rep17, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    exact hab (by linear_combination (h trivial trivial).1)
  · intro alpha horb
    have h := (L3s_05_invariants_of_cohomOrbit_eq
      (L3s_05_cohomMk_ne_zero (Or.inl (by rw [L3s_05_coords_rep17]; simp)))
      (L3s_05_W17_submodule alpha) L3s_05_W18_submodule horb).2.1
    simp only [L3s_05_coords_rep17, L3s_05_coords_rep18, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    obtain ⟨h1, h2⟩ := h trivial trivial
    have ha : alpha = -1 := by linear_combination h1
    have h2' := h2 (by rw [ha]; norm_num)
    norm_num at h2'
  · intro alpha horb
    have h := (L3s_05_invariants_of_cohomOrbit_eq
      (L3s_05_cohomMk_ne_zero (Or.inl (by rw [L3s_05_coords_rep17]; simp)))
      (L3s_05_W17_submodule alpha) L3s_05_W19_submodule horb).1
    simp only [L3s_05_coords_rep17, L3s_05_coords_rep19, Matrix.cons_val] at h
    norm_num at h
  · intro alpha horb
    have h := (L3s_05_invariants_of_cohomOrbit_eq
      (L3s_05_cohomMk_ne_zero (Or.inl (by rw [L3s_05_coords_rep17]; simp)))
      (L3s_05_W17_submodule alpha) L3s_05_W20_submodule horb).1
    simp only [L3s_05_coords_rep17, L3s_05_coords_rep20, Matrix.cons_val] at h
    norm_num at h
  · intro alpha beta horb
    have h := (L3s_05_invariants_of_cohomOrbit_eq
      (L3s_05_cohomMk_ne_zero (Or.inl (by rw [L3s_05_coords_rep17]; simp)))
      (L3s_05_W17_submodule alpha) (L3s_05_W21_submodule beta) horb).1
    simp only [L3s_05_coords_rep17, L3s_05_coords_rep21, Matrix.cons_val] at h
    norm_num at h
  · intro horb
    have h := (L3s_05_invariants_of_cohomOrbit_eq
      (L3s_05_cohomMk_ne_zero (Or.inl (by rw [L3s_05_coords_rep18]; simp)))
      L3s_05_W18_submodule L3s_05_W19_submodule horb).1
    simp only [L3s_05_coords_rep18, L3s_05_coords_rep19, Matrix.cons_val] at h
    norm_num at h
  · intro horb
    have h := (L3s_05_invariants_of_cohomOrbit_eq
      (L3s_05_cohomMk_ne_zero (Or.inl (by rw [L3s_05_coords_rep18]; simp)))
      L3s_05_W18_submodule L3s_05_W20_submodule horb).1
    simp only [L3s_05_coords_rep18, L3s_05_coords_rep20, Matrix.cons_val] at h
    norm_num at h
  · intro alpha horb
    have h := (L3s_05_invariants_of_cohomOrbit_eq
      (L3s_05_cohomMk_ne_zero (Or.inl (by rw [L3s_05_coords_rep18]; simp)))
      L3s_05_W18_submodule (L3s_05_W21_submodule alpha) horb).1
    simp only [L3s_05_coords_rep18, L3s_05_coords_rep21, Matrix.cons_val] at h
    norm_num at h
  · intro horb
    have h := (L3s_05_invariants_of_cohomOrbit_eq
      (L3s_05_cohomMk_ne_zero (Or.inr (by rw [L3s_05_coords_rep19]; simp)))
      L3s_05_W19_submodule L3s_05_W20_submodule horb).2.2.2.1
    simp only [L3s_05_coords_rep19, L3s_05_coords_rep20, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    norm_num at h
  · intro alpha horb
    have h := (L3s_05_invariants_of_cohomOrbit_eq
      (L3s_05_cohomMk_ne_zero (Or.inr (by rw [L3s_05_coords_rep19]; simp)))
      L3s_05_W19_submodule (L3s_05_W21_submodule alpha) horb).2.2.1
    simp only [L3s_05_coords_rep19, L3s_05_coords_rep21, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    norm_num at h
  · intro alpha horb
    have h := (L3s_05_invariants_of_cohomOrbit_eq
      (L3s_05_cohomMk_ne_zero (Or.inr (by rw [L3s_05_coords_rep20]; simp)))
      L3s_05_W20_submodule (L3s_05_W21_submodule alpha) horb).2.2.1
    simp only [L3s_05_coords_rep20, L3s_05_coords_rep21, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    norm_num at h
  · intro alpha beta hab horb
    have h := (L3s_05_invariants_of_cohomOrbit_eq
      (L3s_05_cohomMk_ne_zero (Or.inr (by rw [L3s_05_coords_rep21]; simp)))
      (L3s_05_W21_submodule alpha) (L3s_05_W21_submodule beta) horb).2.2.2.2
    simp only [L3s_05_coords_rep21, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    exact hab (h trivial trivial trivial trivial trivial trivial)

/-- Pairwise non-isomorphism across all `L^{3*}_{05}` central extension models (with
`L^4_{21}(-α) ≅ L^4_{21}(α)`). -/
theorem L3s_05_models_pairwise_not_isomorphic :
    (∀ {alpha beta : ℂ}, alpha ≠ beta → ¬ Isomorphic (L4_17 alpha) (L4_17 beta)) ∧
    (∀ alpha : ℂ, ¬ Isomorphic (L4_17 alpha) L4_18) ∧
    (∀ alpha : ℂ, ¬ Isomorphic (L4_17 alpha) L4_19) ∧
    (∀ alpha : ℂ, ¬ Isomorphic (L4_17 alpha) L4_20) ∧
    (∀ alpha beta : ℂ, ¬ Isomorphic (L4_17 alpha) (L4_21 beta)) ∧
    ¬ Isomorphic L4_18 L4_19 ∧
    ¬ Isomorphic L4_18 L4_20 ∧
    (∀ alpha : ℂ, ¬ Isomorphic L4_18 (L4_21 alpha)) ∧
    ¬ Isomorphic L4_19 L4_20 ∧
    (∀ alpha : ℂ, ¬ Isomorphic L4_19 (L4_21 alpha)) ∧
    (∀ alpha : ℂ, ¬ Isomorphic L4_20 (L4_21 alpha)) ∧
    (∀ {alpha beta : ℂ}, alpha ^ 2 ≠ beta ^ 2 →
      ¬ Isomorphic (L4_21 alpha) (L4_21 beta)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro alpha beta hab
    exact not_isomorphic_of_cohomOrbit_ne₂ (L3s_05_W17_submodule alpha)
      (L3s_05_W17_submodule beta) (goodGrassmannian_of_mem_nonNovikov (L3s_05_W17_mem alpha))
      (goodGrassmannian_of_mem_nonNovikov (L3s_05_W17_mem beta))
      ⟨L3s_05_centralExtension_equiv_L4_17 alpha⟩ ⟨L3s_05_centralExtension_equiv_L4_17 beta⟩
      (L3s_05_cohomOrbit_pairwise_distinct.1 hab)
  · intro alpha
    exact not_isomorphic_of_cohomOrbit_ne₂ (L3s_05_W17_submodule alpha) L3s_05_W18_submodule
      (goodGrassmannian_of_mem_nonNovikov (L3s_05_W17_mem alpha))
      (goodGrassmannian_of_mem_nonNovikov L3s_05_W18_mem)
      ⟨L3s_05_centralExtension_equiv_L4_17 alpha⟩ ⟨L3s_05_centralExtension_equiv_L4_18⟩
      (L3s_05_cohomOrbit_pairwise_distinct.2.1 alpha)
  · intro alpha
    exact not_isomorphic_of_cohomOrbit_ne₂ (L3s_05_W17_submodule alpha) L3s_05_W19_submodule
      (goodGrassmannian_of_mem_nonNovikov (L3s_05_W17_mem alpha))
      (goodGrassmannian_of_mem_nonNovikov L3s_05_W19_mem)
      ⟨L3s_05_centralExtension_equiv_L4_17 alpha⟩ ⟨L3s_05_centralExtension_equiv_L4_19⟩
      (L3s_05_cohomOrbit_pairwise_distinct.2.2.1 alpha)
  · intro alpha
    exact not_isomorphic_of_cohomOrbit_ne₂ (L3s_05_W17_submodule alpha) L3s_05_W20_submodule
      (goodGrassmannian_of_mem_nonNovikov (L3s_05_W17_mem alpha))
      (goodGrassmannian_of_mem_nonNovikov L3s_05_W20_mem)
      ⟨L3s_05_centralExtension_equiv_L4_17 alpha⟩ ⟨L3s_05_centralExtension_equiv_L4_20⟩
      (L3s_05_cohomOrbit_pairwise_distinct.2.2.2.1 alpha)
  · intro alpha beta
    exact not_isomorphic_of_cohomOrbit_ne₂ (L3s_05_W17_submodule alpha)
      (L3s_05_W21_submodule beta) (goodGrassmannian_of_mem_nonNovikov (L3s_05_W17_mem alpha))
      (goodGrassmannian_of_mem_nonNovikov (L3s_05_W21_mem beta))
      ⟨L3s_05_centralExtension_equiv_L4_17 alpha⟩ ⟨L3s_05_centralExtension_equiv_L4_21 beta⟩
      (L3s_05_cohomOrbit_pairwise_distinct.2.2.2.2.1 alpha beta)
  · exact not_isomorphic_of_cohomOrbit_ne₂ L3s_05_W18_submodule L3s_05_W19_submodule
      (goodGrassmannian_of_mem_nonNovikov L3s_05_W18_mem)
      (goodGrassmannian_of_mem_nonNovikov L3s_05_W19_mem)
      ⟨L3s_05_centralExtension_equiv_L4_18⟩ ⟨L3s_05_centralExtension_equiv_L4_19⟩
      L3s_05_cohomOrbit_pairwise_distinct.2.2.2.2.2.1
  · exact not_isomorphic_of_cohomOrbit_ne₂ L3s_05_W18_submodule L3s_05_W20_submodule
      (goodGrassmannian_of_mem_nonNovikov L3s_05_W18_mem)
      (goodGrassmannian_of_mem_nonNovikov L3s_05_W20_mem)
      ⟨L3s_05_centralExtension_equiv_L4_18⟩ ⟨L3s_05_centralExtension_equiv_L4_20⟩
      L3s_05_cohomOrbit_pairwise_distinct.2.2.2.2.2.2.1
  · intro alpha
    exact not_isomorphic_of_cohomOrbit_ne₂ L3s_05_W18_submodule (L3s_05_W21_submodule alpha)
      (goodGrassmannian_of_mem_nonNovikov L3s_05_W18_mem)
      (goodGrassmannian_of_mem_nonNovikov (L3s_05_W21_mem alpha))
      ⟨L3s_05_centralExtension_equiv_L4_18⟩ ⟨L3s_05_centralExtension_equiv_L4_21 alpha⟩
      (L3s_05_cohomOrbit_pairwise_distinct.2.2.2.2.2.2.2.1 alpha)
  · exact not_isomorphic_of_cohomOrbit_ne₂ L3s_05_W19_submodule L3s_05_W20_submodule
      (goodGrassmannian_of_mem_nonNovikov L3s_05_W19_mem)
      (goodGrassmannian_of_mem_nonNovikov L3s_05_W20_mem)
      ⟨L3s_05_centralExtension_equiv_L4_19⟩ ⟨L3s_05_centralExtension_equiv_L4_20⟩
      L3s_05_cohomOrbit_pairwise_distinct.2.2.2.2.2.2.2.2.1
  · intro alpha
    exact not_isomorphic_of_cohomOrbit_ne₂ L3s_05_W19_submodule (L3s_05_W21_submodule alpha)
      (goodGrassmannian_of_mem_nonNovikov L3s_05_W19_mem)
      (goodGrassmannian_of_mem_nonNovikov (L3s_05_W21_mem alpha))
      ⟨L3s_05_centralExtension_equiv_L4_19⟩ ⟨L3s_05_centralExtension_equiv_L4_21 alpha⟩
      (L3s_05_cohomOrbit_pairwise_distinct.2.2.2.2.2.2.2.2.2.1 alpha)
  · intro alpha
    exact not_isomorphic_of_cohomOrbit_ne₂ L3s_05_W20_submodule (L3s_05_W21_submodule alpha)
      (goodGrassmannian_of_mem_nonNovikov L3s_05_W20_mem)
      (goodGrassmannian_of_mem_nonNovikov (L3s_05_W21_mem alpha))
      ⟨L3s_05_centralExtension_equiv_L4_20⟩ ⟨L3s_05_centralExtension_equiv_L4_21 alpha⟩
      (L3s_05_cohomOrbit_pairwise_distinct.2.2.2.2.2.2.2.2.2.2.1 alpha)
  · intro alpha beta hab
    exact not_isomorphic_of_cohomOrbit_ne₂ (L3s_05_W21_submodule alpha)
      (L3s_05_W21_submodule beta) (goodGrassmannian_of_mem_nonNovikov (L3s_05_W21_mem alpha))
      (goodGrassmannian_of_mem_nonNovikov (L3s_05_W21_mem beta))
      ⟨L3s_05_centralExtension_equiv_L4_21 alpha⟩ ⟨L3s_05_centralExtension_equiv_L4_21 beta⟩
      (L3s_05_cohomOrbit_pairwise_distinct.2.2.2.2.2.2.2.2.2.2.2 hab)

/-- Classification of all non-split 1-dimensional non-Novikov central extensions of `L^{3*}_{05}`
into `{L^4_{17}(α), L^4_{18}, L^4_{19}, L^4_{20}, L^4_{21}(α)}` (`main.tex:963-975`). -/
theorem L3s_05_nonNovikov_centralExtension_classification
    {V : Type*} [AddCommGroup V] [Module ℂ V] (hdim : Module.finrank ℂ V = 1)
    {θ : L3s_05.Alg →ₗ[ℂ] L3s_05.Alg →ₗ[ℂ] V}
    (hθ : θ ∈ nonSplitExtensionCocycles ℂ L3s_05.Alg V)
    (hnotNov : ¬ IsNovikovMul (CentralExtension θ)) :
    (∃ alpha : ℂ, Nonempty (CentralExtension θ ≃ₙₐ[ℂ] (L4_17 alpha).Alg)) ∨
      Nonempty (CentralExtension θ ≃ₙₐ[ℂ] L4_18.Alg) ∨
      Nonempty (CentralExtension θ ≃ₙₐ[ℂ] L4_19.Alg) ∨
      Nonempty (CentralExtension θ ≃ₙₐ[ℂ] L4_20.Alg) ∨
      (∃ alpha : ℂ, Nonempty (CentralExtension θ ≃ₙₐ[ℂ] (L4_21 alpha).Alg)) := by
  let ι := ℂ ⊕ Unit ⊕ Unit ⊕ Unit ⊕ ℂ
  let reps : ι → cocycles ℂ L3s_05.Alg ℂ :=
    Sum.elim L3s_05_rep17 (Sum.elim (fun _ ↦ L3s_05_rep18)
      (Sum.elim (fun _ ↦ L3s_05_rep19) (Sum.elim (fun _ ↦ L3s_05_rep20) L3s_05_rep21)))
  let Wrep : ι → Grassmannian ℂ 1 (SecondCohomology ℂ L3s_05.Alg ℂ) :=
    Sum.elim L3s_05_W17 (Sum.elim (fun _ ↦ L3s_05_W18)
      (Sum.elim (fun _ ↦ L3s_05_W19) (Sum.elim (fun _ ↦ L3s_05_W20) L3s_05_W21)))
  let models : ι → AlgStruct ℂ 4 :=
    Sum.elim L4_17 (Sum.elim (fun _ ↦ L4_18)
      (Sum.elim (fun _ ↦ L4_19) (Sum.elim (fun _ ↦ L4_20) L4_21)))
  have hcover : ∀ W ∈ nonNovikovGoodGrassmannian ℂ L3s_05.Alg 1,
      ∃ i : ι, cohomOrbit ℂ L3s_05.Alg 1 W = cohomOrbit ℂ L3s_05.Alg 1 (Wrep i) := by
    intro W hW
    rcases L3s_05_nonNovikov_cohomOrbit_eq W hW with ⟨a, ha⟩ | h | h | h | ⟨a, ha⟩
    · exact ⟨Sum.inl a, ha⟩
    · exact ⟨Sum.inr (Sum.inl ()), h⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl ())), h⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))), h⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr a))), ha⟩
  obtain ⟨i, hi⟩ := centralExtension_one_isomorphic_of_nonNovikovOrbit hdim hθ hnotNov
    reps Wrep (fun k ↦ by rcases k with a | ⟨⟩ | ⟨⟩ | ⟨⟩ | a <;> simp [Wrep, reps])
    (fun k ↦ by
      rcases k with a | ⟨⟩ | ⟨⟩ | ⟨⟩ | a
      · exact goodGrassmannian_of_mem_nonNovikov (L3s_05_W17_mem a)
      · exact goodGrassmannian_of_mem_nonNovikov L3s_05_W18_mem
      · exact goodGrassmannian_of_mem_nonNovikov L3s_05_W19_mem
      · exact goodGrassmannian_of_mem_nonNovikov L3s_05_W20_mem
      · exact goodGrassmannian_of_mem_nonNovikov (L3s_05_W21_mem a))
    hcover models (fun k ↦ by
      rcases k with a | ⟨⟩ | ⟨⟩ | ⟨⟩ | a
      · exact ⟨L3s_05_centralExtension_equiv_L4_17 a⟩
      · exact ⟨L3s_05_centralExtension_equiv_L4_18⟩
      · exact ⟨L3s_05_centralExtension_equiv_L4_19⟩
      · exact ⟨L3s_05_centralExtension_equiv_L4_20⟩
      · exact ⟨L3s_05_centralExtension_equiv_L4_21 a⟩)
  rcases i with a | ⟨⟩ | ⟨⟩ | ⟨⟩ | a
  · exact Or.inl ⟨a, hi⟩
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr (Or.inl hi))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, hi⟩)))

end Sec146

end

end Papers.arxiv_2106_00336
