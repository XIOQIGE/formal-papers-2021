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

public import Papers.arxiv_2106_00336.CentralExtensionsParam
public import Papers.arxiv_2106_00336.CentralExtensionsParam05

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Parametric 4D Central Extensions (`L^{3*}_{06}(λ)`)

Formalization of Section 1.4.7 of Adashev–Kaygorodov–Khudoyberdiyev–Sattarov
(`arXiv:2106.00336`):

- Characterization of `Aut(L^{3*}_{06}(λ))` and its induced cohomology action on
  `H²_L(L^{3*}_{06}(λ))`.
- Orbit exhaustion and pairwise distinctness across `λ = 0`, `λ = 1`, and `λ ∉ {0, 1}` for
  `L^4_{22}(α)`, `L^4_{23}(λ, α)`, and `L^4_{24}(λ)`.
- Classification of all non-split 1-dimensional non-Novikov central extensions of `L^{3*}_{06}(λ)`.

Results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2106_00336

open AlgebraVariety
open scoped Matrix Papers.arxiv_2106_00336

public section

/-! ### 1. Local Helpers -/

section Helpers

private lemma fin3_ext {α : Type*} {f g : Fin 3 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f 2 = g 2) : f = g := by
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

/-! ### 2. Section 1.4.7: Central Extensions of `L^{3*}_{06}(λ)` -/

section Sec147

/-- Matrix of an automorphism of `L^{3*}_{06}(λ)` (`main.tex:983-990`). -/
def L3s_06_autMatrix (lam x y z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![x, 0, 0; y, x ^ 2, 0; z, x * y * (1 + lam), x ^ 3]
/-- Definitional unfolding of `L3s_06_autMatrix`. -/
theorem L3s_06_autMatrix_def (lam x y z : ℂ) :
    L3s_06_autMatrix lam x y z = !![x, 0, 0; y, x ^ 2, 0; z, x * y * (1 + lam), x ^ 3] := by rfl
/-- Coordinate formula for `L3s_06_autMatrix`. -/
@[simp] theorem L3s_06_autMatrix_apply (lam x y z : ℂ) (i j : Fin 3) :
    L3s_06_autMatrix lam x y z i j =
      !![x, 0, 0; y, x ^ 2, 0; z, x * y * (1 + lam), x ^ 3] i j := by rfl
/-- Determinant of `L3s_06_autMatrix lam x y z` is `x ^ 6`. -/
theorem L3s_06_autMatrix_det (lam x y z : ℂ) : (L3s_06_autMatrix lam x y z).det = x ^ 6 := by
  conv_lhs => rw [L3s_06_autMatrix_def, Matrix.det_fin_three]; simp
  ring

/-- Constructs an automorphism of `L^{3*}_{06}(λ)` from `x ≠ 0` (`y, z : ℂ`). -/
noncomputable def L3s_06_aut (lam x y z : ℂ) (hx : x ≠ 0) :
    (L3s_06 lam).Alg ≃ₙₐ[ℂ] (L3s_06 lam).Alg :=
  algAutOfMatrix (L3s_06_autMatrix lam x y z)
    (by rw [L3s_06_autMatrix_det]; exact pow_ne_zero 6 hx)
    (fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [Fin.sum_univ_three, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      all_goals ring)
/-- Action of `L3s_06_aut` on vectors. -/
@[simp] theorem L3s_06_aut_val (lam x y z : ℂ) (hx : x ≠ 0) (v : (L3s_06 lam).Alg) :
    (L3s_06_aut lam x y z hx v).val = L3s_06_autMatrix lam x y z *ᵥ v.val :=
  algAutOfMatrix_val _ _ _ v
/-- Basis image coordinates of `L3s_06_aut`. -/
@[simp] theorem L3s_06_aut_basisElem_val (lam x y z : ℂ) (hx : x ≠ 0) (i j : Fin 3) :
    (L3s_06_aut lam x y z hx ((L3s_06 lam).basisElem j)).val i =
      L3s_06_autMatrix lam x y z i j := algAutOfMatrix_basisElem_val _ _ _ i j
/-- Matrix of `L3s_06_aut`. -/
@[simp] theorem autMatrix_L3s_06_aut (lam x y z : ℂ) (hx : x ≠ 0) :
    autMatrix (L3s_06_aut lam x y z hx) = L3s_06_autMatrix lam x y z := by
  ext i j; simp [L3s_06_aut]

/-- Exact characterization of `Aut(L^{3*}_{06}(λ))`: every automorphism has matrix
`[[x, 0, 0], [y, x², 0], [z, x y (1 + λ), x³]]` with `x ≠ 0` (`main.tex:983-990`). -/
theorem L3s_06_aut_characterization (lam : ℂ)
    (φ : (L3s_06 lam).Alg ≃ₙₐ[ℂ] (L3s_06 lam).Alg) :
    ∃ (x y z : ℂ) (hx : x ≠ 0), φ = L3s_06_aut lam x y z hx := by
  let M := autMatrix φ
  rcases (L3s_06_annihilator lam ▸ Submodule.mem_span_singleton).mp
      (NonAssocAlgebra.annihilator_map φ ▸ Submodule.mem_map_of_mem
        (L3s_06_annihilator lam ▸ Submodule.subset_span rfl)) with ⟨a, ha⟩
  have h02 : M 0 2 = 0 := by simpa [M] using congrArg (fun v : (L3s_06 lam).Alg ↦ v.val 0) ha.symm
  have h12 : M 1 2 = 0 := by simpa [M] using congrArg (fun v : (L3s_06 lam).Alg ↦ v.val 1) ha.symm
  have h00 : φ ((L3s_06 lam).basisElem 0) * φ ((L3s_06 lam).basisElem 0) =
      φ ((L3s_06 lam).basisElem 1) := by
    rw [← map_mul]; congr 1
    ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]
  have h01 : M 0 1 = 0 := by
    simpa [M, LinearMap.BilinAlg.mul_val, Fin.sum_univ_three] using
      (congrArg (fun v : (L3s_06 lam).Alg ↦ v.val 0) h00).symm
  have h11 : M 1 1 = (M 0 0) ^ 2 := by
    simpa [M, LinearMap.BilinAlg.mul_val, Fin.sum_univ_three, sq] using
      (congrArg (fun v : (L3s_06 lam).Alg ↦ v.val 1) h00).symm
  have h21 : M 2 1 = M 0 0 * M 1 0 * (1 + lam) := by
    have hv := (congrArg (fun v : (L3s_06 lam).Alg ↦ v.val 2) h00).symm
    simp only [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply, Fin.sum_univ_three,
      L3s_06_apply] at hv
    have hv' : M 2 1 = M 0 0 * M 1 0 + M 1 0 * M 0 0 * lam := by simpa [M] using hv
    rw [hv']; ring
  have h01_mul : φ ((L3s_06 lam).basisElem 0) * φ ((L3s_06 lam).basisElem 1) =
      φ ((L3s_06 lam).basisElem 2) := by
    rw [← map_mul]; congr 1
    ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]
  have h22 : M 2 2 = (M 0 0) ^ 3 := by
    have hv := (congrArg (fun v : (L3s_06 lam).Alg ↦ v.val 2) h01_mul).symm
    simp only [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply, Fin.sum_univ_three,
      L3s_06_apply] at hv
    have hv' : M 2 2 = M 0 0 * M 1 1 + M 1 0 * M 0 1 * lam := by simpa [M] using hv
    rw [hv', h01, h11]; ring
  have hM : M = L3s_06_autMatrix lam (M 0 0) (M 1 0) (M 2 0) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [M, L3s_06_autMatrix_apply, Matrix.of_apply] <;>
      first | exact h01 | exact h02 | exact h11 | exact h12 | exact h21 | exact h22 | rfl
  have hx : M 0 0 ≠ 0 := fun h0 ↦ autMatrix_det_ne_zero φ <| by
    change M.det = 0; rw [hM, L3s_06_autMatrix_det, h0]; norm_num
  exact ⟨M 0 0, M 1 0, M 2 0, hx,
    algAut_eq_of_autMatrix_eq (by simpa [autMatrix_L3s_06_aut] using hM)⟩

/-- Action of `L3s_06_aut lam x y z` on cocycle coordinates (`main.tex:1009-1011`). -/
theorem L3s_06_coords_cocycleAction (lam x y z : ℂ) (hx : x ≠ 0)
    (θ : cocycles ℂ (L3s_06 lam).Alg ℂ) :
    let α := L3s_06_coords lam θ.1
    L3s_06_coords lam (cocycleAction (L3s_06_aut lam x y z hx) θ).1 =
      ![α 0 * x ^ 3 + (α 1 * (lam ^ 3 - lam ^ 2) - α 2 * (lam ^ 2 + 3 * lam)) * x ^ 2 * y,
        α 1 * x ^ 4,
        α 2 * x ^ 4] := by
  have hc := (L3s_06_mem_cocycles_iff lam).mp θ.2
  simp only [L3s_06_coords_apply, cocycleAction_coe, bilinAction_apply, cocycle_eval_basis_mulVec,
    autMatrix_L3s_06_aut, Fin.sum_univ_three, L3s_06_autMatrix_apply]
  refine fin3_ext ?_ ?_ ?_ <;>
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; ring

/-- Representative cocycle for `L^4_{22}(α)` (over `L^{3*}_{06}(0)`). -/
def L3s_06_rep22 (alpha : ℂ) : cocycles ℂ (L3s_06 0).Alg ℂ :=
  L3s_06_basisCocycles 0 0 + alpha • L3s_06_basisCocycles 0 1 + L3s_06_basisCocycles 0 2
/-- Representative cocycle for `L^4_{23}(λ, α)`. -/
def L3s_06_rep23 (lam alpha : ℂ) : cocycles ℂ (L3s_06 lam).Alg ℂ :=
  alpha • L3s_06_basisCocycles lam 1 + L3s_06_basisCocycles lam 2
/-- Representative cocycle for `L^4_{24}(λ)`. -/
def L3s_06_rep24 (lam : ℂ) : cocycles ℂ (L3s_06 lam).Alg ℂ :=
  L3s_06_basisCocycles lam 0 + (lam + 3) • L3s_06_basisCocycles lam 1 +
    (lam * (lam - 1)) • L3s_06_basisCocycles lam 2

/-- Coordinates of `L3s_06_rep22 alpha`. -/
theorem L3s_06_coords_rep22 (alpha : ℂ) :
    L3s_06_coords 0 (L3s_06_rep22 alpha).1 = ![1, alpha, 1] := by
  refine fin3_ext ?_ ?_ ?_ <;> simp [L3s_06_rep22]
/-- Coordinates of `L3s_06_rep23 lam alpha`. -/
theorem L3s_06_coords_rep23 (lam alpha : ℂ) :
    L3s_06_coords lam (L3s_06_rep23 lam alpha).1 = ![0, alpha, 1] := by
  refine fin3_ext ?_ ?_ ?_ <;> simp [L3s_06_rep23]; ring
/-- Coordinates of `L3s_06_rep24 lam`. -/
theorem L3s_06_coords_rep24 (lam : ℂ) :
    L3s_06_coords lam (L3s_06_rep24 lam).1 = ![1, lam + 3, lam * (lam - 1)] := by
  refine fin3_ext ?_ ?_ ?_ <;> simp [L3s_06_rep24]; ring

private lemma L3s_06_cohomMk_ne_zero {lam : ℂ} {θ : cocycles ℂ (L3s_06 lam).Alg ℂ}
    (h : L3s_06_coords lam θ.1 2 ≠ 0) : cohomMk ℂ (L3s_06 lam).Alg ℂ θ ≠ 0 := by
  intro hc; have hco := congrArg (L3s_06_cohomEquiv lam) hc
  rw [L3s_06_cohomEquiv_mk, map_zero] at hco; exact h (congrFun hco 2)

/-- Representative 1D subspace for `L^4_{22}(α)`. -/
def L3s_06_W22 (alpha : ℂ) : Grassmannian ℂ 1 (SecondCohomology ℂ (L3s_06 0).Alg ℂ) :=
  grassmannianOneOfCocycle (L3s_06_rep22 alpha)
    (L3s_06_cohomMk_ne_zero (by rw [L3s_06_coords_rep22]; simp))
/-- Representative 1D subspace for `L^4_{23}(λ, α)`. -/
def L3s_06_W23 (lam alpha : ℂ) : Grassmannian ℂ 1 (SecondCohomology ℂ (L3s_06 lam).Alg ℂ) :=
  grassmannianOneOfCocycle (L3s_06_rep23 lam alpha)
    (L3s_06_cohomMk_ne_zero (by rw [L3s_06_coords_rep23]; simp))
/-- Representative 1D subspace for `L^4_{24}(λ)` (`λ ∉ {0, 1}`). -/
def L3s_06_W24 {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    Grassmannian ℂ 1 (SecondCohomology ℂ (L3s_06 lam).Alg ℂ) :=
  grassmannianOneOfCocycle (L3s_06_rep24 lam)
    (L3s_06_cohomMk_ne_zero
      (by rw [L3s_06_coords_rep24]; simp [mul_ne_zero h0 (sub_ne_zero.mpr h1)]))

@[simp] theorem L3s_06_W22_submodule (alpha : ℂ) : (L3s_06_W22 alpha).submodule =
    Submodule.span ℂ {cohomMk ℂ (L3s_06 0).Alg ℂ (L3s_06_rep22 alpha)} :=
  grassmannianOneOfCocycle_submodule _ _
@[simp] theorem L3s_06_W23_submodule (lam alpha : ℂ) : (L3s_06_W23 lam alpha).submodule =
    Submodule.span ℂ {cohomMk ℂ (L3s_06 lam).Alg ℂ (L3s_06_rep23 lam alpha)} :=
  grassmannianOneOfCocycle_submodule _ _
@[simp] theorem L3s_06_W24_submodule {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    (L3s_06_W24 h0 h1).submodule =
      Submodule.span ℂ {cohomMk ℂ (L3s_06 lam).Alg ℂ (L3s_06_rep24 lam)} :=
  grassmannianOneOfCocycle_submodule _ _

private lemma L3s_06_W_mem_of_rep {lam : ℂ}
    {W : Grassmannian ℂ 1 (SecondCohomology ℂ (L3s_06 lam).Alg ℂ)}
    {θ : cocycles ℂ (L3s_06 lam).Alg ℂ}
    (hspan : W.submodule = Submodule.span ℂ {cohomMk ℂ (L3s_06 lam).Alg ℂ θ})
    (hc2 : L3s_06_coords lam θ.1 2 ≠ 0) :
    W ∈ nonNovikovGoodGrassmannian ℂ (L3s_06 lam).Alg 1 := by
  refine mem_nonNovikovGoodGrassmannian_of_rep hspan (eq_bot_iff.mpr ?_) ?_
  · intro x ⟨hxθ, hxA⟩
    rcases (L3s_06_annihilator lam ▸ Submodule.mem_span_singleton).mp hxA with ⟨a, rfl⟩
    have hθ := mem_annihilatorBilin_iff.mp hxθ
    have hL := (hθ ((L3s_06 lam).basisElem 0)).1
    have hR := (hθ ((L3s_06 lam).basisElem 0)).2
    have hM := (hθ ((L3s_06 lam).basisElem 1)).1
    simp only [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul] at hL hR hM
    have hc := (L3s_06_mem_cocycles_iff lam).mp θ.2
    have h2c : θ.1 ((L3s_06 lam).basisElem 1) ((L3s_06 lam).basisElem 1) -
        θ.1 ((L3s_06 lam).basisElem 2) ((L3s_06 lam).basisElem 0) ≠ 0 := by
      intro h0; exact hc2 (by simp [h0])
    have ha0 : a = 0 := by
      have hsum : a * (θ.1 ((L3s_06 lam).basisElem 1) ((L3s_06 lam).basisElem 1) -
          θ.1 ((L3s_06 lam).basisElem 2) ((L3s_06 lam).basisElem 0)) = 0 := by
        rw [hc.1]
        have hlin : (lam - 2) * (a * θ.1 ((L3s_06 lam).basisElem 2) ((L3s_06 lam).basisElem 0)) +
            lam * (a * θ.1 ((L3s_06 lam).basisElem 0) ((L3s_06 lam).basisElem 2)) = 0 := by
          rw [hL, hR]; ring
        linear_combination hlin
      exact (mul_eq_zero.mp hsum).resolve_right h2c
    simp [ha0]
  · intro hN; have hn := (L3s_06_mem_novikovCocycles_iff lam).mp hN
    exact hc2 (by simp [hn.2])

/-- `L3s_06_W22`, `L3s_06_W23`, and `L3s_06_W24` lie in `U₁(L^{3*}_{06}(λ))`. -/
theorem L3s_06_W22_mem (alpha : ℂ) :
    L3s_06_W22 alpha ∈ nonNovikovGoodGrassmannian ℂ (L3s_06 0).Alg 1 :=
  L3s_06_W_mem_of_rep (L3s_06_W22_submodule alpha) (by rw [L3s_06_coords_rep22]; simp)
theorem L3s_06_W23_mem (lam alpha : ℂ) :
    L3s_06_W23 lam alpha ∈ nonNovikovGoodGrassmannian ℂ (L3s_06 lam).Alg 1 :=
  L3s_06_W_mem_of_rep (L3s_06_W23_submodule lam alpha) (by rw [L3s_06_coords_rep23]; simp)
theorem L3s_06_W24_mem {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    L3s_06_W24 h0 h1 ∈ nonNovikovGoodGrassmannian ℂ (L3s_06 lam).Alg 1 :=
  L3s_06_W_mem_of_rep (L3s_06_W24_submodule h0 h1)
    (by rw [L3s_06_coords_rep24]; simp [mul_ne_zero h0 (sub_ne_zero.mpr h1)])

/-- `CentralExtension (L3s_06_rep22 alpha).1 ≃ₙₐ[ℂ] (L4_22 alpha).Alg`. -/
def L3s_06_centralExtension_equiv_L4_22 (alpha : ℂ) :
    CentralExtension (L3s_06_rep22 alpha).1 ≃ₙₐ[ℂ] (L4_22 alpha).Alg :=
  algEquiv_centralExtension_of_coords
    (fun a b d ↦ by fin_cases a <;> fin_cases b <;> fin_cases d <;> simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [L3s_06_rep22]; ring)
    (fun a d ↦ by fin_cases a <;> fin_cases d <;> simp)
/-- `CentralExtension (L3s_06_rep23 lam alpha).1 ≃ₙₐ[ℂ] (L4_23 lam alpha).Alg`. -/
def L3s_06_centralExtension_equiv_L4_23 (lam alpha : ℂ) :
    CentralExtension (L3s_06_rep23 lam alpha).1 ≃ₙₐ[ℂ] (L4_23 lam alpha).Alg :=
  algEquiv_centralExtension_of_coords
    (fun a b d ↦ by fin_cases a <;> fin_cases b <;> fin_cases d <;> simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [L3s_06_rep23] <;> ring)
    (fun a d ↦ by fin_cases a <;> fin_cases d <;> simp)
/-- `CentralExtension (L3s_06_rep24 lam).1 ≃ₙₐ[ℂ] (L4_24 lam).Alg`. -/
def L3s_06_centralExtension_equiv_L4_24 (lam : ℂ) :
    CentralExtension (L3s_06_rep24 lam).1 ≃ₙₐ[ℂ] (L4_24 lam).Alg :=
  algEquiv_centralExtension_of_coords
    (fun a b d ↦ by fin_cases a <;> fin_cases b <;> fin_cases d <;> simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [L3s_06_rep24] <;> ring)
    (fun a d ↦ by fin_cases a <;> fin_cases d <;> simp)

/-- For any `W ∈ U₁(L^{3*}_{06}(λ))` with `W = span {[θ]}`, `α₃ ≠ 0` (`main.tex:1013`). -/
theorem L3s_06_nonNovikov_branch_ne_zero (lam : ℂ)
    {W : Grassmannian ℂ 1 (SecondCohomology ℂ (L3s_06 lam).Alg ℂ)}
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ (L3s_06 lam).Alg 1)
    {θ : cocycles ℂ (L3s_06 lam).Alg ℂ}
    (hspan : W.submodule = Submodule.span ℂ {cohomMk ℂ (L3s_06 lam).Alg ℂ θ}) :
    L3s_06_coords lam θ.1 2 ≠ 0 := by
  intro h2; apply not_mem_novikovCocycles_of_mem_nonNovikov hW hspan
  rw [L3s_06_mem_novikovCocycles_iff]
  simp only [L3s_06_coords_apply, Matrix.cons_val] at h2
  exact ⟨θ.2, sub_eq_zero.mp (div_eq_zero_iff.mp h2 |>.resolve_right two_ne_zero)⟩

/-- Orbit equality classification on `U₁(L^{3*}_{06}(λ))` (`main.tex:1013-1033`). -/
theorem L3s_06_nonNovikov_cohomOrbit_eq (lam : ℂ)
    (W : Grassmannian ℂ 1 (SecondCohomology ℂ (L3s_06 lam).Alg ℂ))
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ (L3s_06 lam).Alg 1) :
    (∃ (hl : lam = 0) (alpha : ℂ),
      cohomOrbit ℂ (L3s_06 0).Alg 1 (hl ▸ W) =
        cohomOrbit ℂ (L3s_06 0).Alg 1 (L3s_06_W22 alpha)) ∨
    (∃ alpha : ℂ, cohomOrbit ℂ (L3s_06 lam).Alg 1 W =
      cohomOrbit ℂ (L3s_06 lam).Alg 1 (L3s_06_W23 lam alpha)) ∨
    (∃ (h0 : lam ≠ 0) (h1 : lam ≠ 1), cohomOrbit ℂ (L3s_06 lam).Alg 1 W =
      cohomOrbit ℂ (L3s_06 lam).Alg 1 (L3s_06_W24 h0 h1)) := by
  obtain ⟨θ, _, hspan⟩ := grassmannianOne_exists_cocycle W
  let α := L3s_06_coords lam θ.1
  have h2 : α 2 ≠ 0 := L3s_06_nonNovikov_branch_ne_zero lam hW hspan
  have hact {lam' : ℂ} (hl : lam = lam')
      {Wrep : Grassmannian ℂ 1 (SecondCohomology ℂ (L3s_06 lam').Alg ℂ)}
      {rep : cocycles ℂ (L3s_06 lam').Alg ℂ}
      (hWrep : Wrep.submodule = Submodule.span ℂ {cohomMk ℂ (L3s_06 lam').Alg ℂ rep})
      (φ : (L3s_06 lam').Alg ≃ₙₐ[ℂ] (L3s_06 lam').Alg) {a : ℂ} (ha : a ≠ 0)
      (h : L3s_06_coords lam' (cocycleAction φ (hl ▸ θ)).1 = a • L3s_06_coords lam' rep.1) :
      cohomOrbit ℂ (L3s_06 lam').Alg 1 (hl ▸ W) = cohomOrbit ℂ (L3s_06 lam').Alg 1 Wrep := by
    subst hl
    exact cohomOrbit_eq_of_action_smul hspan hWrep φ ha ((L3s_06_cohomEquiv lam).injective
      (by rw [map_smul, L3s_06_cohomEquiv_mk, cohomAction_mk, L3s_06_cohomEquiv_mk, h]))
  by_cases hl0 : lam = 0
  · subst hl0
    have h2' : L3s_06_coords 0 θ.1 2 ≠ 0 := h2
    by_cases h0 : α 0 = 0
    · refine Or.inr (Or.inl ⟨α 1 / α 2, hact rfl (L3s_06_W23_submodule 0 (α 1 / α 2))
        (L3s_06_aut 0 1 0 0 one_ne_zero) h2 ?_⟩)
      rw [L3s_06_coords_cocycleAction, L3s_06_coords_rep23]
      refine fin3_ext ?_ ?_ ?_ <;>
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
      · have h0' : L3s_06_coords 0 θ.1 0 = 0 := h0; rw [h0']; ring
      · dsimp only [α]; field_simp [h2']
      · ring
    · let x := α 0 / α 2; have hx : x ≠ 0 := div_ne_zero h0 h2
      refine Or.inl ⟨rfl, α 1 / α 2, hact rfl (L3s_06_W22_submodule (α 1 / α 2))
        (L3s_06_aut 0 x 0 0 hx) (mul_ne_zero h0 (pow_ne_zero 3 hx)) ?_⟩
      rw [L3s_06_coords_cocycleAction, L3s_06_coords_rep22]
      refine fin3_ext ?_ ?_ ?_ <;>
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
      · dsimp only [α]; ring
      · dsimp only [x, α]; field_simp [h2']
      · dsimp only [x, α]; field_simp [h2']
  · by_cases hl1 : lam = 1
    · subst hl1
      have h2' : L3s_06_coords 1 θ.1 2 ≠ 0 := h2
      refine Or.inr (Or.inl ⟨α 1 / α 2, hact rfl (L3s_06_W23_submodule 1 (α 1 / α 2))
        (L3s_06_aut 1 1 (α 0 / (4 * α 2)) 0 one_ne_zero) h2 ?_⟩)
      rw [L3s_06_coords_cocycleAction, L3s_06_coords_rep23]
      refine fin3_ext ?_ ?_ ?_ <;>
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;>
        dsimp only [α]
      · field_simp [h2']; ring
      · field_simp [h2']
      · ring
    · have h2' : L3s_06_coords lam θ.1 2 ≠ 0 := h2
      let C := α 1 * (lam ^ 3 - lam ^ 2) - α 2 * (lam ^ 2 + 3 * lam)
      by_cases hC : C = 0
      · have hα1_eq : α 1 * lam * (lam - 1) = α 2 * (lam + 3) := mul_left_cancel₀ hl0 <| by
          linear_combination hC
        by_cases h0 : α 0 = 0
        · have h0' : L3s_06_coords lam θ.1 0 = 0 := h0
          refine Or.inr (Or.inl ⟨α 1 / α 2, hact rfl (L3s_06_W23_submodule lam (α 1 / α 2))
            (L3s_06_aut lam 1 0 0 one_ne_zero) h2 ?_⟩)
          rw [L3s_06_coords_cocycleAction, L3s_06_coords_rep23]
          refine fin3_ext ?_ ?_ ?_ <;>
            simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
          · rw [h0']; ring
          · dsimp only [α]; field_simp [h2']
          · ring
        · let m := lam * (lam - 1); have hm : m ≠ 0 := mul_ne_zero hl0 (sub_ne_zero.mpr hl1)
          let x := α 0 * m / α 2; have hx : x ≠ 0 := div_ne_zero (mul_ne_zero h0 hm) h2
          refine Or.inr (Or.inr ⟨hl0, hl1, hact rfl (L3s_06_W24_submodule hl0 hl1)
            (L3s_06_aut lam x 0 0 hx) (mul_ne_zero h0 (pow_ne_zero 3 hx)) ?_⟩)
          rw [L3s_06_coords_cocycleAction, L3s_06_coords_rep24]
          refine fin3_ext ?_ ?_ ?_ <;>
            simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
          · dsimp only [α]; ring
          · have h1_eq : L3s_06_coords lam θ.1 1 = α 2 * (lam + 3) / m := by
              change α 1 = _; rw [← hα1_eq]; dsimp only [m]; field_simp [hm]
            rw [h1_eq]; dsimp only [x, m, α]; field_simp [h2', hm]
          · dsimp only [x, m, α]; field_simp [h2']
      · refine Or.inr (Or.inl ⟨α 1 / α 2, hact rfl (L3s_06_W23_submodule lam (α 1 / α 2))
          (L3s_06_aut lam 1 (-α 0 / C) 0 one_ne_zero) h2 ?_⟩)
        rw [L3s_06_coords_cocycleAction, L3s_06_coords_rep23]
        refine fin3_ext ?_ ?_ ?_ <;>
          simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
        · have hCy : (α 1 * (lam ^ 3 - lam ^ 2) - α 2 * (lam ^ 2 + 3 * lam)) * (-α 0 / C) =
              -α 0 := mul_div_cancel₀ _ hC
          dsimp only [α] at hCy ⊢; simp only [one_pow, mul_one]; rw [hCy]; ring
        · dsimp only [α]; field_simp [h2']
        · ring

/-- Exhaustion of `Aut(L^{3*}_{06}(λ))`-orbits on `U₁(L^{3*}_{06}(λ))`. -/
theorem L3s_06_nonNovikov_orbit_exhaustive (lam : ℂ)
    (W : Grassmannian ℂ 1 (SecondCohomology ℂ (L3s_06 lam).Alg ℂ))
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ (L3s_06 lam).Alg 1) :
    (∃ (hl : lam = 0) (alpha : ℂ),
      (hl ▸ W) ∈ cohomOrbit ℂ (L3s_06 0).Alg 1 (L3s_06_W22 alpha)) ∨
    (∃ alpha : ℂ, W ∈ cohomOrbit ℂ (L3s_06 lam).Alg 1 (L3s_06_W23 lam alpha)) ∨
    (∃ (h0 : lam ≠ 0) (h1 : lam ≠ 1),
      W ∈ cohomOrbit ℂ (L3s_06 lam).Alg 1 (L3s_06_W24 h0 h1)) := by
  rcases L3s_06_nonNovikov_cohomOrbit_eq lam W hW with ⟨rfl, a, ha⟩ | ⟨a, ha⟩ | ⟨h0, h1, ha⟩
  · exact Or.inl ⟨rfl, a, ha ▸ mem_cohomOrbit_self W⟩
  · exact Or.inr (Or.inl ⟨a, ha ▸ mem_cohomOrbit_self W⟩)
  · exact Or.inr (Or.inr ⟨h0, h1, ha ▸ mem_cohomOrbit_self W⟩)

private lemma L3s_06_invariants_of_cohomOrbit_eq {lam : ℂ} {r₁ r₂ : cocycles ℂ (L3s_06 lam).Alg ℂ}
    {W₁ W₂ : Grassmannian ℂ 1 (SecondCohomology ℂ (L3s_06 lam).Alg ℂ)}
    (hr₁ : cohomMk ℂ (L3s_06 lam).Alg ℂ r₁ ≠ 0)
    (hW₁ : W₁.submodule = Submodule.span ℂ {cohomMk ℂ (L3s_06 lam).Alg ℂ r₁})
    (hW₂ : W₂.submodule = Submodule.span ℂ {cohomMk ℂ (L3s_06 lam).Alg ℂ r₂})
    (horb : cohomOrbit ℂ (L3s_06 lam).Alg 1 W₁ = cohomOrbit ℂ (L3s_06 lam).Alg 1 W₂) :
    let α := L3s_06_coords lam r₁.1; let β := L3s_06_coords lam r₂.1
    α 1 * β 2 = β 1 * α 2 ∧
      (α 1 * (lam ^ 3 - lam ^ 2) - α 2 * (lam ^ 2 + 3 * lam) = 0 → (α 0 = 0 ↔ β 0 = 0)) := by
  obtain ⟨φ, a, ha, hact⟩ := exists_action_smul_of_cohomOrbit_eq hr₁ hW₁ hW₂ horb
  obtain ⟨x, y, z, hx, rfl⟩ := L3s_06_aut_characterization lam φ
  have hco := congrArg (L3s_06_cohomEquiv lam) hact
  rw [map_smul, L3s_06_cohomEquiv_mk, cohomAction_mk, L3s_06_cohomEquiv_mk,
    L3s_06_coords_cocycleAction] at hco
  set α := L3s_06_coords lam r₁.1; set β := L3s_06_coords lam r₂.1
  have h0 := (congrFun hco 0).symm; have h1 := (congrFun hco 1).symm
  have h2 := (congrFun hco 2).symm
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  refine ⟨mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero 4 hx)) (by
    linear_combination α 1 * x ^ 4 * h2 - α 2 * x ^ 4 * h1),
    fun hC ↦ zero_iff_of_mul_eq_mul (pow_ne_zero 3 hx) ha (by rw [h0, hC]; ring)⟩

/-- Pairwise orbit distinctness across all `L^{3*}_{06}(λ)` families (`main.tex:1030-1033`). -/
theorem L3s_06_cohomOrbit_pairwise_distinct :
    (∀ {lam alpha beta : ℂ}, alpha ≠ beta →
      cohomOrbit ℂ (L3s_06 lam).Alg 1 (L3s_06_W23 lam alpha) ≠
        cohomOrbit ℂ (L3s_06 lam).Alg 1 (L3s_06_W23 lam beta)) ∧
    (∀ {alpha beta : ℂ}, alpha ≠ beta →
      cohomOrbit ℂ (L3s_06 0).Alg 1 (L3s_06_W22 alpha) ≠
        cohomOrbit ℂ (L3s_06 0).Alg 1 (L3s_06_W22 beta)) ∧
    (∀ alpha beta : ℂ,
      cohomOrbit ℂ (L3s_06 0).Alg 1 (L3s_06_W22 alpha) ≠
        cohomOrbit ℂ (L3s_06 0).Alg 1 (L3s_06_W23 0 beta)) ∧
    (∀ {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ 1) (alpha : ℂ),
      cohomOrbit ℂ (L3s_06 lam).Alg 1 (L3s_06_W23 lam alpha) ≠
        cohomOrbit ℂ (L3s_06 lam).Alg 1 (L3s_06_W24 h0 h1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam alpha beta hab horb
    have h := (L3s_06_invariants_of_cohomOrbit_eq
      (L3s_06_cohomMk_ne_zero (by rw [L3s_06_coords_rep23]; simp))
      (L3s_06_W23_submodule lam alpha) (L3s_06_W23_submodule lam beta) horb).1
    rw [L3s_06_coords_rep23, L3s_06_coords_rep23] at h
    simp only [Matrix.cons_val_one, Matrix.cons_val, mul_one] at h
    exact hab h
  · intro alpha beta hab horb
    have h := (L3s_06_invariants_of_cohomOrbit_eq
      (L3s_06_cohomMk_ne_zero (by rw [L3s_06_coords_rep22]; simp))
      (L3s_06_W22_submodule alpha) (L3s_06_W22_submodule beta) horb).1
    rw [L3s_06_coords_rep22, L3s_06_coords_rep22] at h
    simp only [Matrix.cons_val_one, Matrix.cons_val, mul_one] at h
    exact hab h
  · intro alpha beta horb
    have h := (L3s_06_invariants_of_cohomOrbit_eq
      (L3s_06_cohomMk_ne_zero (by rw [L3s_06_coords_rep22]; simp))
      (L3s_06_W22_submodule alpha) (L3s_06_W23_submodule 0 beta) horb).2
    simp only [L3s_06_coords_rep22, L3s_06_coords_rep23, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    have h10 := h (by ring)
    norm_num at h10
  · intro lam h0 h1 alpha horb
    obtain ⟨hmul, hdeg⟩ := L3s_06_invariants_of_cohomOrbit_eq
      (L3s_06_cohomMk_ne_zero (by rw [L3s_06_coords_rep23]; simp))
      (L3s_06_W23_submodule lam alpha) (L3s_06_W24_submodule h0 h1) horb
    simp only [L3s_06_coords_rep23, L3s_06_coords_rep24, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hmul hdeg
    have hC : alpha * (lam ^ 3 - lam ^ 2) - 1 * (lam ^ 2 + 3 * lam) = 0 := by
      rw [show alpha * (lam ^ 3 - lam ^ 2) - 1 * (lam ^ 2 + 3 * lam) =
          lam * (alpha * (lam * (lam - 1)) - (lam + 3)) by ring,
        show alpha * (lam * (lam - 1)) = lam + 3 by simpa using hmul, sub_self, mul_zero]
    have h0' := hdeg hC
    norm_num at h0'

/-- Classification of all non-split 1-dimensional non-Novikov central extensions of
`L^{3*}_{06}(λ)` (`main.tex:1035-1043`). -/
theorem L3s_06_nonNovikov_centralExtension_classification (lam : ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (hdim : Module.finrank ℂ V = 1)
    {θ : (L3s_06 lam).Alg →ₗ[ℂ] (L3s_06 lam).Alg →ₗ[ℂ] V}
    (hθ : θ ∈ nonSplitExtensionCocycles ℂ (L3s_06 lam).Alg V)
    (hnotNov : ¬ IsNovikovMul (CentralExtension θ)) :
    (lam = 0 ∧ ∃ alpha : ℂ, Nonempty (CentralExtension θ ≃ₙₐ[ℂ] (L4_22 alpha).Alg)) ∨
      (∃ alpha : ℂ, Nonempty (CentralExtension θ ≃ₙₐ[ℂ] (L4_23 lam alpha).Alg)) ∨
      (lam ≠ 0 ∧ lam ≠ 1 ∧ Nonempty (CentralExtension θ ≃ₙₐ[ℂ] (L4_24 lam).Alg)) := by
  by_cases hl0 : lam = 0
  · subst hl0
    let ι := ℂ ⊕ ℂ
    let reps : ι → cocycles ℂ (L3s_06 0).Alg ℂ := Sum.elim L3s_06_rep22 (L3s_06_rep23 0)
    let Wrep : ι → Grassmannian ℂ 1 (SecondCohomology ℂ (L3s_06 0).Alg ℂ) :=
      Sum.elim L3s_06_W22 (L3s_06_W23 0)
    let models : ι → AlgStruct ℂ 4 := Sum.elim L4_22 (L4_23 0)
    have hcover : ∀ W ∈ nonNovikovGoodGrassmannian ℂ (L3s_06 0).Alg 1,
        ∃ i : ι, cohomOrbit ℂ (L3s_06 0).Alg 1 W = cohomOrbit ℂ (L3s_06 0).Alg 1 (Wrep i) := by
      intro W hW
      rcases L3s_06_nonNovikov_cohomOrbit_eq 0 W hW with ⟨hl, a, ha⟩ | ⟨a, ha⟩ | ⟨h0, _⟩
      · exact ⟨Sum.inl a, by simpa [Wrep] using ha⟩
      · exact ⟨Sum.inr a, ha⟩
      · exact absurd rfl h0
    obtain ⟨i, hi⟩ := centralExtension_one_isomorphic_of_nonNovikovOrbit hdim hθ hnotNov
      reps Wrep (fun k ↦ by rcases k with a | a <;> simp [Wrep, reps])
      (fun k ↦ by rcases k with a | a
                  · exact goodGrassmannian_of_mem_nonNovikov (L3s_06_W22_mem a)
                  · exact goodGrassmannian_of_mem_nonNovikov (L3s_06_W23_mem 0 a))
      hcover models (fun k ↦ by rcases k with a | a
                                · exact ⟨L3s_06_centralExtension_equiv_L4_22 a⟩
                                · exact ⟨L3s_06_centralExtension_equiv_L4_23 0 a⟩)
    rcases i with a | a
    · exact Or.inl ⟨rfl, a, hi⟩
    · exact Or.inr (Or.inl ⟨a, hi⟩)
  · by_cases hl1 : lam = 1
    · subst hl1
      have hcover : ∀ W ∈ nonNovikovGoodGrassmannian ℂ (L3s_06 1).Alg 1,
          ∃ a : ℂ, cohomOrbit ℂ (L3s_06 1).Alg 1 W =
            cohomOrbit ℂ (L3s_06 1).Alg 1 (L3s_06_W23 1 a) := by
        intro W hW
        rcases L3s_06_nonNovikov_cohomOrbit_eq 1 W hW with ⟨h0, _⟩ | ⟨a, ha⟩ | ⟨_, h1, _⟩
        · exact absurd h0 one_ne_zero
        · exact ⟨a, ha⟩
        · exact absurd rfl h1
      obtain ⟨a, ha⟩ := centralExtension_one_isomorphic_of_nonNovikovOrbit hdim hθ hnotNov
        (L3s_06_rep23 1) (L3s_06_W23 1) (L3s_06_W23_submodule 1)
        (fun a ↦ goodGrassmannian_of_mem_nonNovikov (L3s_06_W23_mem 1 a))
        hcover (L4_23 1) (fun a ↦ ⟨L3s_06_centralExtension_equiv_L4_23 1 a⟩)
      exact Or.inr (Or.inl ⟨a, ha⟩)
    · let ι := Option ℂ
      let reps : ι → cocycles ℂ (L3s_06 lam).Alg ℂ :=
        Option.elim' (L3s_06_rep24 lam) (L3s_06_rep23 lam)
      let Wrep : ι → Grassmannian ℂ 1 (SecondCohomology ℂ (L3s_06 lam).Alg ℂ) :=
        Option.elim' (L3s_06_W24 hl0 hl1) (L3s_06_W23 lam)
      let models : ι → AlgStruct ℂ 4 := Option.elim' (L4_24 lam) (L4_23 lam)
      have hcover : ∀ W ∈ nonNovikovGoodGrassmannian ℂ (L3s_06 lam).Alg 1,
          ∃ i : ι, cohomOrbit ℂ (L3s_06 lam).Alg 1 W =
            cohomOrbit ℂ (L3s_06 lam).Alg 1 (Wrep i) := by
        intro W hW
        rcases L3s_06_nonNovikov_cohomOrbit_eq lam W hW with ⟨h0, _⟩ | ⟨a, ha⟩ | ⟨_, _, h24⟩
        · exact absurd h0 hl0
        · exact ⟨some a, ha⟩
        · exact ⟨none, h24⟩
      obtain ⟨i, hi⟩ := centralExtension_one_isomorphic_of_nonNovikovOrbit hdim hθ hnotNov
        reps Wrep (fun k ↦ by rcases k with _ | a <;> simp [Wrep, reps])
        (fun k ↦ by rcases k with _ | a
                    · exact goodGrassmannian_of_mem_nonNovikov (L3s_06_W24_mem hl0 hl1)
                    · exact goodGrassmannian_of_mem_nonNovikov (L3s_06_W23_mem lam a))
        hcover models (fun k ↦ by rcases k with _ | a
                                  · exact ⟨L3s_06_centralExtension_equiv_L4_24 lam⟩
                                  · exact ⟨L3s_06_centralExtension_equiv_L4_23 lam a⟩)
      rcases i with _ | a
      · exact Or.inr (Or.inr ⟨hl0, hl1, hi⟩)
      · exact Or.inr (Or.inl ⟨a, hi⟩)

/-- Pairwise non-isomorphism of the `L^{3*}_{06}(λ)` central extension models. -/
theorem L3s_06_models_pairwise_not_isomorphic :
    (∀ {lam alpha beta : ℂ}, alpha ≠ beta → ¬ Isomorphic (L4_23 lam alpha) (L4_23 lam beta)) ∧
    (∀ {alpha beta : ℂ}, alpha ≠ beta → ¬ Isomorphic (L4_22 alpha) (L4_22 beta)) ∧
    (∀ alpha beta : ℂ, ¬ Isomorphic (L4_22 alpha) (L4_23 0 beta)) ∧
    (∀ {lam : ℂ}, lam ≠ 0 → lam ≠ 1 → ∀ alpha : ℂ,
      ¬ Isomorphic (L4_23 lam alpha) (L4_24 lam)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam alpha beta hab
    exact not_isomorphic_of_cohomOrbit_ne₂ (L3s_06_W23_submodule lam alpha)
      (L3s_06_W23_submodule lam beta)
      (goodGrassmannian_of_mem_nonNovikov (L3s_06_W23_mem lam alpha))
      (goodGrassmannian_of_mem_nonNovikov (L3s_06_W23_mem lam beta))
      ⟨L3s_06_centralExtension_equiv_L4_23 lam alpha⟩
      ⟨L3s_06_centralExtension_equiv_L4_23 lam beta⟩
      (L3s_06_cohomOrbit_pairwise_distinct.1 hab)
  · intro alpha beta hab
    exact not_isomorphic_of_cohomOrbit_ne₂ (L3s_06_W22_submodule alpha)
      (L3s_06_W22_submodule beta) (goodGrassmannian_of_mem_nonNovikov (L3s_06_W22_mem alpha))
      (goodGrassmannian_of_mem_nonNovikov (L3s_06_W22_mem beta))
      ⟨L3s_06_centralExtension_equiv_L4_22 alpha⟩ ⟨L3s_06_centralExtension_equiv_L4_22 beta⟩
      (L3s_06_cohomOrbit_pairwise_distinct.2.1 hab)
  · intro alpha beta
    exact not_isomorphic_of_cohomOrbit_ne₂ (L3s_06_W22_submodule alpha)
      (L3s_06_W23_submodule 0 beta) (goodGrassmannian_of_mem_nonNovikov (L3s_06_W22_mem alpha))
      (goodGrassmannian_of_mem_nonNovikov (L3s_06_W23_mem 0 beta))
      ⟨L3s_06_centralExtension_equiv_L4_22 alpha⟩ ⟨L3s_06_centralExtension_equiv_L4_23 0 beta⟩
      (L3s_06_cohomOrbit_pairwise_distinct.2.2.1 alpha beta)
  · intro lam h0 h1 alpha
    exact not_isomorphic_of_cohomOrbit_ne₂ (L3s_06_W23_submodule lam alpha)
      (L3s_06_W24_submodule h0 h1) (goodGrassmannian_of_mem_nonNovikov (L3s_06_W23_mem lam alpha))
      (goodGrassmannian_of_mem_nonNovikov (L3s_06_W24_mem h0 h1))
      ⟨L3s_06_centralExtension_equiv_L4_23 lam alpha⟩ ⟨L3s_06_centralExtension_equiv_L4_24 lam⟩
      (L3s_06_cohomOrbit_pairwise_distinct.2.2.2 h0 h1 alpha)

end Sec147

end

end Papers.arxiv_2106_00336
