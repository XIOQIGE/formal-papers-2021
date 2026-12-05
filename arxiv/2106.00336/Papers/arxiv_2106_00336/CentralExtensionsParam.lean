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
# Parametric 4D Central Extensions (`L^{3*}_{04}(λ)`)

Formalization of Section 1.4.5 of Adashev–Kaygorodov–Khudoyberdiyev–Sattarov
(`arXiv:2106.00336`):

- Characterization of `Aut(L^{3*}_{04}(λ))`, paper coordinate dictionary, and cohomology action.
- Orbit exhaustion and pairwise distinctness (`λ ≠ 1/4`) for `L^4_{11}(λ)`–`L^4_{16}(λ)`, plus the
  `λ = 1/4` coincidence `L^4_{13}(1/4) = L^4_{15}(1/4)` and `L^4_{14}(1/4) = L^4_{16}(1/4)`.
- Classification of all non-split 1-dimensional non-Novikov central extensions of `L^{3*}_{04}(λ)`.

Results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2106_00336

open AlgebraVariety
open scoped Matrix Papers.arxiv_2106_00336

public section

/-! ### 1. Local Helpers -/

section Helpers

private lemma fin5_ext {α : Type*} {f g : Fin 5 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f 2 = g 2) (h3 : f 3 = g 3) (h4 : f 4 = g 4) : f = g := by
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

/-! ### 2. Section 1.4.5: Central Extensions of `L^{3*}_{04}(λ)_{λ ≠ 0}` -/

section Sec145

/-- Matrix of an automorphism of `L^{3*}_{04}(λ)` (`main.tex:776-782`). -/
def L3s_04_autMatrix (lam x y z t : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![x, y, 0; -lam * y, x - y, 0; z, t, x ^ 2 - x * y + lam * y ^ 2]
/-- Definitional unfolding of `L3s_04_autMatrix`. -/
theorem L3s_04_autMatrix_def (lam x y z t : ℂ) :
    L3s_04_autMatrix lam x y z t =
      !![x, y, 0; -lam * y, x - y, 0; z, t, x ^ 2 - x * y + lam * y ^ 2] := by rfl
/-- Coordinate formula for `L3s_04_autMatrix`. -/
@[simp] theorem L3s_04_autMatrix_apply (lam x y z t : ℂ) (i j : Fin 3) :
    L3s_04_autMatrix lam x y z t i j =
      !![x, y, 0; -lam * y, x - y, 0; z, t, x ^ 2 - x * y + lam * y ^ 2] i j := by rfl
/-- Determinant of `L3s_04_autMatrix lam x y z t` is `(x ^ 2 - x * y + lam * y ^ 2) ^ 2`. -/
theorem L3s_04_autMatrix_det (lam x y z t : ℂ) :
    (L3s_04_autMatrix lam x y z t).det = (x ^ 2 - x * y + lam * y ^ 2) ^ 2 := by
  conv_lhs => rw [L3s_04_autMatrix_def, Matrix.det_fin_three]; simp
  ring

/-- Constructs an automorphism of `L^{3*}_{04}(λ)` from `x ^ 2 - x * y + λ * y ^ 2 ≠ 0`. -/
noncomputable def L3s_04_aut (lam x y z t : ℂ) (hdet : x ^ 2 - x * y + lam * y ^ 2 ≠ 0) :
    (L3s_04 lam).Alg ≃ₙₐ[ℂ] (L3s_04 lam).Alg :=
  algAutOfMatrix (L3s_04_autMatrix lam x y z t)
    (by rw [L3s_04_autMatrix_det]; exact pow_ne_zero 2 hdet)
    (fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_three] <;> ring)
/-- Action of `L3s_04_aut` on vectors. -/
@[simp] theorem L3s_04_aut_val (lam x y z t : ℂ) (hdet : x ^ 2 - x * y + lam * y ^ 2 ≠ 0)
    (v : (L3s_04 lam).Alg) :
    (L3s_04_aut lam x y z t hdet v).val = L3s_04_autMatrix lam x y z t *ᵥ v.val :=
  algAutOfMatrix_val _ _ _ v
/-- Basis image coordinates of `L3s_04_aut`. -/
@[simp] theorem L3s_04_aut_basisElem_val (lam x y z t : ℂ)
    (hdet : x ^ 2 - x * y + lam * y ^ 2 ≠ 0) (i j : Fin 3) :
    (L3s_04_aut lam x y z t hdet ((L3s_04 lam).basisElem j)).val i =
      L3s_04_autMatrix lam x y z t i j := algAutOfMatrix_basisElem_val _ _ _ i j
/-- Matrix of `L3s_04_aut`. -/
@[simp] theorem autMatrix_L3s_04_aut (lam x y z t : ℂ)
    (hdet : x ^ 2 - x * y + lam * y ^ 2 ≠ 0) :
    autMatrix (L3s_04_aut lam x y z t hdet) = L3s_04_autMatrix lam x y z t := by
  ext i j; simp [L3s_04_aut]

/-- Exact characterization of `Aut(L^{3*}_{04}(λ))`: every automorphism has matrix
`[[x, y, 0], [-λ y, x - y, 0], [z, t, x² - x y + λ y²]]` with `x² - x y + λ y² ≠ 0`
(`main.tex:776-782`). -/
theorem L3s_04_aut_characterization (lam : ℂ)
    (φ : (L3s_04 lam).Alg ≃ₙₐ[ℂ] (L3s_04 lam).Alg) :
    ∃ (x y z t : ℂ) (hdet : x ^ 2 - x * y + lam * y ^ 2 ≠ 0),
      φ = L3s_04_aut lam x y z t hdet := by
  let M := autMatrix φ
  rcases (L3s_04_annihilator lam ▸ Submodule.mem_span_singleton).mp
      (NonAssocAlgebra.annihilator_map φ ▸ Submodule.mem_map_of_mem
        (L3s_04_annihilator lam ▸ Submodule.subset_span rfl)) with ⟨a, ha⟩
  have h02 : M 0 2 = 0 := by simpa [M] using congrArg (fun v : (L3s_04 lam).Alg ↦ v.val 0) ha.symm
  have h12 : M 1 2 = 0 := by simpa [M] using congrArg (fun v : (L3s_04 lam).Alg ↦ v.val 1) ha.symm
  set x := M 0 0; set y := M 0 1; set v₀ := M 1 0; set v₁ := M 1 1; set w := M 2 2
  have h01 : φ ((L3s_04 lam).basisElem 0) * φ ((L3s_04 lam).basisElem 1) = 0 := by
    rw [← map_mul, show (L3s_04 lam).basisElem 0 * (L3s_04 lam).basisElem 1 = 0 from by
      ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three], map_zero]
  have h10 : φ ((L3s_04 lam).basisElem 1) * φ ((L3s_04 lam).basisElem 0) =
      φ ((L3s_04 lam).basisElem 2) := by
    rw [← map_mul]; congr 1
    ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]
  have h11 : φ ((L3s_04 lam).basisElem 1) * φ ((L3s_04 lam).basisElem 1) =
      φ ((L3s_04 lam).basisElem 2) := by
    rw [← map_mul]; congr 1
    ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]
  have hmul_val (i j : Fin 3) :
      (φ ((L3s_04 lam).basisElem i) * φ ((L3s_04 lam).basisElem j)).val 2 =
        lam * M 0 i * M 0 j + M 1 i * M 0 j + M 1 i * M 1 j := by
    simp only [M, LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply, Fin.sum_univ_three,
      L3s_04_apply, autMatrix_apply]
    simp; ring
  have e1 : lam * x * y + v₀ * y + v₀ * v₁ = 0 := by
    have h := congrArg (fun p : (L3s_04 lam).Alg ↦ p.val 2) h01
    rw [hmul_val] at h; simpa [x, y, v₀, v₁, mul_assoc] using h
  have e3 : lam * y * x + v₁ * x + v₁ * v₀ = w := by
    have h := congrArg (fun p : (L3s_04 lam).Alg ↦ p.val 2) h10
    rw [hmul_val] at h; simpa [M, x, y, v₀, v₁, w, mul_assoc] using h
  have e4 : lam * y ^ 2 + v₁ * y + v₁ ^ 2 = w := by
    have h := congrArg (fun p : (L3s_04 lam).Alg ↦ p.val 2) h11
    rw [hmul_val] at h; simpa [M, x, y, v₀, v₁, w, sq, mul_assoc] using h
  have hw_ne : w ≠ 0 := fun hw0 ↦ autMatrix_det_ne_zero φ <| by
    change M.det = 0; rw [Matrix.det_fin_three]; simp [h02, h12, show M 2 2 = 0 from hw0]
  have hdet2 : x * v₁ - y * v₀ = w := by linear_combination e3 - e1
  have hv₀ : v₀ = -lam * y := mul_right_cancel₀ hw_ne <| by
    linear_combination v₁ * e1 - v₀ * e4 - lam * y * hdet2
  have hv₁ : v₁ = x - y := mul_right_cancel₀ hw_ne <| by
    linear_combination -y * e3 + x * e4 - v₁ * hdet2
  have hw_eq : w = x ^ 2 - x * y + lam * y ^ 2 := by rw [← hdet2, hv₀, hv₁]; ring
  have hM : M = L3s_04_autMatrix lam x y (M 2 0) (M 2 1) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [M, L3s_04_autMatrix_apply, Matrix.of_apply] <;>
      first | exact h02 | exact h12 | exact hv₀ | exact hv₁ | exact hw_eq | rfl
  exact ⟨x, y, M 2 0, M 2 1, hw_eq ▸ hw_ne,
    algAut_eq_of_autMatrix_eq (by simpa [autMatrix_L3s_04_aut] using hM)⟩

/-- Paper cohomology basis cocycles `∇₁..∇₅` for `L^{3*}_{04}(λ)` (`main.tex:771`). -/
def L3s_04_paperBasis (lam : ℂ) (i : Fin 5) : cocycles ℂ (L3s_04 lam).Alg ℂ :=
  ⟨![deltaCocycle (L3s_04 lam) 0 1, deltaCocycle (L3s_04 lam) 1 0,
      deltaCocycle (L3s_04 lam) 1 1,
      deltaCocycle (L3s_04 lam) 0 2 - deltaCocycle (L3s_04 lam) 2 0 -
        deltaCocycle (L3s_04 lam) 2 1,
      deltaCocycle (L3s_04 lam) 1 2 + lam • deltaCocycle (L3s_04 lam) 2 0] i,
    by fin_cases i <;> rw [L3s_04_mem_cocycles_iff] <;> simp⟩
/-- Coe formula for `L3s_04_paperBasis`. -/
@[simp] theorem L3s_04_paperBasis_coe (lam : ℂ) (i : Fin 5) :
    (L3s_04_paperBasis lam i : (L3s_04 lam).Alg →ₗ[ℂ] (L3s_04 lam).Alg →ₗ[ℂ] ℂ) =
      ![deltaCocycle (L3s_04 lam) 0 1, deltaCocycle (L3s_04 lam) 1 0,
        deltaCocycle (L3s_04 lam) 1 1,
        deltaCocycle (L3s_04 lam) 0 2 - deltaCocycle (L3s_04 lam) 2 0 -
          deltaCocycle (L3s_04 lam) 2 1,
        deltaCocycle (L3s_04 lam) 1 2 + lam • deltaCocycle (L3s_04 lam) 2 0] i := by rfl

/-- Paper coordinate projection `(α₁, α₂, α₃, α₄, α₅)` on bilinear forms over `L^{3*}_{04}(λ)`
for `λ ≠ 0`: `a₁ = c₁`, `a₂ = c₂ - c₀/λ`, `a₃ = -c₀/λ`, `a₄ = c₃`, `a₅ = c₄`. -/
noncomputable def L3s_04_paperCoords (lam : ℂ) :
    ((L3s_04 lam).Alg →ₗ[ℂ] (L3s_04 lam).Alg →ₗ[ℂ] ℂ) →ₗ[ℂ] (Fin 5 → ℂ) where
  toFun θ := let c := L3s_04_coords lam θ
    ![c 1, c 2 - c 0 / lam, -c 0 / lam, c 3, c 4]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
/-- Coordinate evaluation of `L3s_04_paperCoords`. -/
@[simp] theorem L3s_04_paperCoords_apply (lam : ℂ)
    (θ : (L3s_04 lam).Alg →ₗ[ℂ] (L3s_04 lam).Alg →ₗ[ℂ] ℂ) :
    L3s_04_paperCoords lam θ = let c := L3s_04_coords lam θ
      ![c 1, c 2 - c 0 / lam, -c 0 / lam, c 3, c 4] := by rfl

private lemma L3s_04_cohomMk_eq_of_paperCoords_eq {lam : ℂ} (hlam : lam ≠ 0)
    {θ₁ θ₂ : cocycles ℂ (L3s_04 lam).Alg ℂ}
    (h : L3s_04_paperCoords lam θ₁.1 = L3s_04_paperCoords lam θ₂.1) :
    cohomMk ℂ (L3s_04 lam).Alg ℂ θ₁ = cohomMk ℂ (L3s_04 lam).Alg ℂ θ₂ := by
  apply (L3s_04_cohomEquiv lam).injective
  rw [L3s_04_cohomEquiv_mk, L3s_04_cohomEquiv_mk]
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  have h3 := congrFun h 3; have h4 := congrFun h 4
  simp only [L3s_04_paperCoords_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2 h3 h4
  have hc0 : L3s_04_coords lam θ₁.1 0 = L3s_04_coords lam θ₂.1 0 :=
    mul_left_cancel₀ (div_ne_zero one_ne_zero hlam)
      (by linear_combination -h2)
  have hc2 : L3s_04_coords lam θ₁.1 2 = L3s_04_coords lam θ₂.1 2 := by
    linear_combination h1 - h2
  exact fin5_ext hc0 h0 hc2 h3 h4

private lemma L3s_04_paperCoords_eq_of_cohomMk_eq_smul {lam a : ℂ}
    {θ₁ θ₂ : cocycles ℂ (L3s_04 lam).Alg ℂ}
    (h : cohomMk ℂ (L3s_04 lam).Alg ℂ θ₁ = a • cohomMk ℂ (L3s_04 lam).Alg ℂ θ₂) :
    L3s_04_paperCoords lam θ₁.1 = a • L3s_04_paperCoords lam θ₂.1 := by
  have hco := congrArg (L3s_04_cohomEquiv lam) h
  rw [map_smul, L3s_04_cohomEquiv_mk, L3s_04_cohomEquiv_mk] at hco
  have h0 := congrFun hco 0; have h1 := congrFun hco 1; have h2 := congrFun hco 2
  have h3 := congrFun hco 3; have h4 := congrFun hco 4
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2 h3 h4
  refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;>
    simp only [L3s_04_paperCoords_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, h0, h1, h2, h3, h4] <;> ring

/-- Action of `L3s_04_aut lam x y z t` on paper cocycle coordinates (`main.tex:801-805`). -/
theorem L3s_04_paperCoords_cocycleAction {lam : ℂ} (hlam : lam ≠ 0) (x y z t : ℂ)
    (hdet : x ^ 2 - x * y + lam * y ^ 2 ≠ 0) (θ : cocycles ℂ (L3s_04 lam).Alg ℂ) :
    let α := L3s_04_paperCoords lam θ.1
    let w := x ^ 2 - x * y + lam * y ^ 2
    L3s_04_paperCoords lam (cocycleAction (L3s_04_aut lam x y z t hdet) θ).1 =
      ![α 0 * (x ^ 2 - x * y) - α 1 * lam * y ^ 2 - α 2 * (lam * x * y - lam * y ^ 2) +
          α 3 * (x * t - x * z) + α 4 * (lam * y * z - lam * y * t),
        α 0 * (x * y - lam * y ^ 2) + α 1 * x ^ 2 - α 2 * lam * x * y +
          α 3 * (lam * y * t - x * t) + α 4 * lam * x * t,
        (α 0 + α 1) * (2 * x * y - y ^ 2) + α 2 * ((x - y) ^ 2 - lam * y ^ 2) +
          α 3 * (y * t - x * t - y * z) +
          α 4 * (lam * y * t + x * t - y * t - x * z + y * z),
        (α 3 * x - α 4 * lam * y) * w,
        (α 3 * y + α 4 * (x - y)) * w] := by
  have hc := (L3s_04_mem_cocycles_iff lam).mp θ.2
  simp only [L3s_04_paperCoords_apply, L3s_04_coords_apply, cocycleAction_coe, bilinAction_apply,
    cocycle_eval_basis_mulVec, autMatrix_L3s_04_aut, Fin.sum_univ_three, L3s_04_autMatrix_apply]
  refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hc.1, hc.2.1, hc.2.2]
  · field_simp [hlam]; ring
  · field_simp [hlam]; ring
  · field_simp [hlam]; ring
  · ring
  · ring

/-- Representative cocycles for the six `Aut(L^{3*}_{04}(λ))`-orbits (`main.tex:850-855`). -/
noncomputable def L3s_04_rep (lam : ℂ) (i : Fin 6) : cocycles ℂ (L3s_04 lam).Alg ℂ :=
  let g := Complex.sqrt (1 - 4 * lam)
  match i with
  | 0 => L3s_04_paperBasis lam 4
  | 1 => L3s_04_paperBasis lam 0 + L3s_04_paperBasis lam 4
  | 2 => (2 * lam) • L3s_04_paperBasis lam 3 + (1 - g) • L3s_04_paperBasis lam 4
  | 3 => L3s_04_paperBasis lam 2 + (2 * lam) • L3s_04_paperBasis lam 3 +
      (1 - g) • L3s_04_paperBasis lam 4
  | 4 => (2 * lam) • L3s_04_paperBasis lam 3 + (1 + g) • L3s_04_paperBasis lam 4
  | 5 => L3s_04_paperBasis lam 2 + (2 * lam) • L3s_04_paperBasis lam 3 +
      (1 + g) • L3s_04_paperBasis lam 4
/-- Paper coordinates of `L3s_04_rep lam`. -/
theorem L3s_04_paperCoords_rep {lam : ℂ} (hlam : lam ≠ 0) (i : Fin 6) :
    let g := Complex.sqrt (1 - 4 * lam)
    L3s_04_paperCoords lam (L3s_04_rep lam i).1 = match i with
      | 0 => ![0, 0, 0, 0, 1]
      | 1 => ![1, 0, 0, 0, 1]
      | 2 => ![0, 0, 0, 2 * lam, 1 - g]
      | 3 => ![0, 0, 1, 2 * lam, 1 - g]
      | 4 => ![0, 0, 0, 2 * lam, 1 + g]
      | 5 => ![0, 0, 1, 2 * lam, 1 + g] := by
  fin_cases i <;> refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;> simp [L3s_04_rep, hlam]

private lemma L3s_04_cohomMk_rep_ne_zero {lam : ℂ} (hlam : lam ≠ 0) (i : Fin 6) :
    cohomMk ℂ (L3s_04 lam).Alg ℂ (L3s_04_rep lam i) ≠ 0 := by
  intro h
  have hco := congrArg (L3s_04_cohomEquiv lam) h
  rw [L3s_04_cohomEquiv_mk, map_zero] at hco
  fin_cases i
  · have h4 := congrFun hco 4; simp [L3s_04_rep] at h4
  · have h4 := congrFun hco 4; simp [L3s_04_rep] at h4
  · have h3 := congrFun hco 3; simp [L3s_04_rep, hlam] at h3
  · have h3 := congrFun hco 3; simp [L3s_04_rep, hlam] at h3
  · have h3 := congrFun hco 3; simp [L3s_04_rep, hlam] at h3
  · have h3 := congrFun hco 3; simp [L3s_04_rep, hlam] at h3

/-- Representative 1D subspaces `W₁₁..W₁₆` in `U₁(L^{3*}_{04}(λ))` for `λ ≠ 0`. -/
noncomputable def L3s_04_W {lam : ℂ} (hlam : lam ≠ 0) (i : Fin 6) :
    Grassmannian ℂ 1 (SecondCohomology ℂ (L3s_04 lam).Alg ℂ) :=
  grassmannianOneOfCocycle (L3s_04_rep lam i) (L3s_04_cohomMk_rep_ne_zero hlam i)
/-- Underlying submodule of `L3s_04_W`. -/
@[simp] theorem L3s_04_W_submodule {lam : ℂ} (hlam : lam ≠ 0) (i : Fin 6) :
    (L3s_04_W hlam i).submodule =
      Submodule.span ℂ {cohomMk ℂ (L3s_04 lam).Alg ℂ (L3s_04_rep lam i)} :=
  grassmannianOneOfCocycle_submodule _ _

/-- Each `L3s_04_W hlam i` belongs to `U₁(L^{3*}_{04}(λ))` when `λ ≠ 0`. -/
theorem L3s_04_W_mem {lam : ℂ} (hlam : lam ≠ 0) (i : Fin 6) :
    L3s_04_W hlam i ∈ nonNovikovGoodGrassmannian ℂ (L3s_04 lam).Alg 1 := by
  refine mem_nonNovikovGoodGrassmannian_of_rep (L3s_04_W_submodule hlam i) (eq_bot_iff.mpr ?_) ?_
  · intro x ⟨hxθ, hxA⟩
    rcases (L3s_04_annihilator lam ▸ Submodule.mem_span_singleton).mp hxA with ⟨a, rfl⟩
    have hθ := mem_annihilatorBilin_iff.mp hxθ
    have ha0 : a = 0 := by
      fin_cases i
      · simpa [L3s_04_rep] using (hθ ((L3s_04 lam).basisElem 1)).2
      · simpa [L3s_04_rep] using (hθ ((L3s_04 lam).basisElem 1)).2
      · simpa [L3s_04_rep, hlam] using (hθ ((L3s_04 lam).basisElem 0)).2
      · simpa [L3s_04_rep, hlam] using (hθ ((L3s_04 lam).basisElem 0)).2
      · simpa [L3s_04_rep, hlam] using (hθ ((L3s_04 lam).basisElem 0)).2
      · simpa [L3s_04_rep, hlam] using (hθ ((L3s_04 lam).basisElem 0)).2
    simp [ha0]
  · intro hN; have hnov := (L3s_04_mem_novikovCocycles_iff lam).mp hN
    fin_cases i
    · have := hnov.2.2; simp [L3s_04_rep, hlam] at this
    · have := hnov.2.2; simp [L3s_04_rep, hlam] at this
    · have := hnov.2.1; simp [L3s_04_rep, hlam] at this
    · have := hnov.2.1; simp [L3s_04_rep, hlam] at this
    · have := hnov.2.1; simp [L3s_04_rep, hlam] at this
    · have := hnov.2.1; simp [L3s_04_rep, hlam] at this

/-- Target 4D non-Novikov models `L^4_{11}(λ)`–`L^4_{16}(λ)` for `L^{3*}_{04}(λ)`. -/
noncomputable def L3s_04_model (lam : ℂ) (i : Fin 6) : AlgStruct ℂ 4 := match i with
  | 0 => L4_11 lam | 1 => L4_12 lam | 2 => L4_13 lam
  | 3 => L4_14 lam | 4 => L4_15 lam | 5 => L4_16 lam
/-- Definitional values of `L3s_04_model`. -/
@[simp] theorem L3s_04_model_apply (lam : ℂ) (i : Fin 6) : L3s_04_model lam i = match i with
    | 0 => L4_11 lam | 1 => L4_12 lam | 2 => L4_13 lam
    | 3 => L4_14 lam | 4 => L4_15 lam | 5 => L4_16 lam := by rfl

/-- Each representative central extension of `L^{3*}_{04}(λ)` is isomorphic to
`L^4_{11}(λ)`–`L^4_{16}(λ)`. -/
noncomputable def L3s_04_centralExtension_equiv_model (lam : ℂ) (i : Fin 6) :
    CentralExtension (L3s_04_rep lam i).1 ≃ₙₐ[ℂ] (L3s_04_model lam i).Alg :=
  algEquiv_centralExtension_of_coords
    (fun a b d ↦ by fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases d <;> simp)
    (fun a b ↦ by
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [L3s_04_rep] <;> ring)
    (fun a d ↦ by fin_cases i <;> fin_cases a <;> fin_cases d <;> simp)

/-- For any `W ∈ U₁(L^{3*}_{04}(λ))` (`λ ≠ 0`) with `W = span {[θ]}`, `(α₄, α₅) ≠ (0, 0)`
(`main.tex:807`). -/
theorem L3s_04_nonNovikov_branch_ne_zero {lam : ℂ}
    {W : Grassmannian ℂ 1 (SecondCohomology ℂ (L3s_04 lam).Alg ℂ)}
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ (L3s_04 lam).Alg 1)
    {θ : cocycles ℂ (L3s_04 lam).Alg ℂ}
    (hspan : W.submodule = Submodule.span ℂ {cohomMk ℂ (L3s_04 lam).Alg ℂ θ}) :
    L3s_04_paperCoords lam θ.1 3 ≠ 0 ∨ L3s_04_paperCoords lam θ.1 4 ≠ 0 := by
  by_contra h; push Not at h; apply not_mem_novikovCocycles_of_mem_nonNovikov hW hspan
  rw [L3s_04_mem_novikovCocycles_iff]
  simp only [L3s_04_paperCoords_apply, L3s_04_coords_apply, Matrix.cons_val] at h
  exact ⟨θ.2, by simp [h.1], by simp [h.2]⟩

private lemma L3s_04_cohomOrbit_eq_of_alpha4_zero {lam : ℂ} (hlam : lam ≠ 0)
    {W : Grassmannian ℂ 1 (SecondCohomology ℂ (L3s_04 lam).Alg ℂ)}
    {θ : cocycles ℂ (L3s_04 lam).Alg ℂ}
    (hspan : W.submodule = Submodule.span ℂ {cohomMk ℂ (L3s_04 lam).Alg ℂ θ})
    (hα3 : L3s_04_paperCoords lam θ.1 3 = 0) (hα4 : L3s_04_paperCoords lam θ.1 4 ≠ 0) :
    ∃ i : Fin 6, cohomOrbit ℂ (L3s_04 lam).Alg 1 W =
      cohomOrbit ℂ (L3s_04 lam).Alg 1 (L3s_04_W hlam i) := by
  let α := L3s_04_paperCoords lam θ.1
  let t_of (x : ℂ) := -(α 1 * x) / (lam * α 4)
  let z_of (x : ℂ) := (α 2 * lam - α 1) * x / (α 4 * lam)
  let φ (x : ℂ) (hx : x ≠ 0) :=
    L3s_04_aut lam x 0 (z_of x) (t_of x) (by simpa using pow_ne_zero 2 hx)
  have hstep (x : ℂ) (hx : x ≠ 0) :
      L3s_04_paperCoords lam (cocycleAction (φ x hx) θ).1 =
        ![α 0 * x ^ 2, 0, 0, 0, α 4 * x ^ 3] := by
    rw [L3s_04_paperCoords_cocycleAction hlam]
    refine fin5_ext ?_ ?_ ?_ ?_ ?_
    · simp only [Matrix.cons_val_zero]; dsimp only [α]; rw [hα3]; ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      dsimp only [t_of, z_of, α]; rw [hα3]; field_simp [hlam, hα4]; ring
    · simp only [Matrix.cons_val]
      dsimp only [t_of, z_of, α]; rw [hα3]; field_simp [hlam, hα4]; ring
    · simp only [Matrix.cons_val]; rw [hα3]; ring
    · simp only [Matrix.cons_val]; rw [hα3]; ring
  have hact {i : Fin 6} {x a : ℂ} (hx : x ≠ 0) (ha : a ≠ 0)
      (h : ![α 0 * x ^ 2, 0, 0, 0, α 4 * x ^ 3] = a • L3s_04_paperCoords lam (L3s_04_rep lam i).1) :
      cohomOrbit ℂ (L3s_04 lam).Alg 1 W = cohomOrbit ℂ (L3s_04 lam).Alg 1 (L3s_04_W hlam i) :=
    cohomOrbit_eq_of_action_smul hspan (L3s_04_W_submodule hlam i) (φ x hx) ha (by
      rw [cohomAction_mk, ← map_smul]; apply L3s_04_cohomMk_eq_of_paperCoords_eq hlam
      rw [SetLike.val_smul, map_smul, hstep x hx, h])
  by_cases h0 : α 0 = 0
  · refine ⟨0, hact one_ne_zero hα4 ?_⟩
    rw [L3s_04_paperCoords_rep hlam]; refine fin5_ext (by simp [h0]) (by simp) (by simp)
      (by simp) (by simp [α])
  · let x := α 0 / α 4; have hx : x ≠ 0 := div_ne_zero h0 hα4
    refine ⟨1, hact hx (mul_ne_zero hα4 (pow_ne_zero 3 hx)) ?_⟩
    rw [L3s_04_paperCoords_rep hlam]
    refine fin5_ext ?_ (by simp) (by simp) (by simp) (by simp [α])
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one]
    dsimp only [x, α]; field_simp [hα4]

/-- Orbit equality classification on `U₁(L^{3*}_{04}(λ))` for `λ ≠ 0` (`main.tex:807-857`). -/
theorem L3s_04_nonNovikov_cohomOrbit_eq {lam : ℂ} (hlam : lam ≠ 0)
    (W : Grassmannian ℂ 1 (SecondCohomology ℂ (L3s_04 lam).Alg ℂ))
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ (L3s_04 lam).Alg 1) :
    ∃ i : Fin 6, cohomOrbit ℂ (L3s_04 lam).Alg 1 W =
      cohomOrbit ℂ (L3s_04 lam).Alg 1 (L3s_04_W hlam i) := by
  obtain ⟨θ, _, hspan⟩ := grassmannianOne_exists_cocycle W
  let α := L3s_04_paperCoords lam θ.1
  by_cases hα3 : α 3 = 0
  · exact L3s_04_cohomOrbit_eq_of_alpha4_zero hlam hspan hα3
      ((L3s_04_nonNovikov_branch_ne_zero hW hspan).resolve_left (not_not.mpr hα3))
  · have hα3' : L3s_04_paperCoords lam θ.1 3 ≠ 0 := hα3
    by_cases hq : α 3 ^ 2 - α 3 * α 4 + α 4 ^ 2 * lam ≠ 0
    · let x₀ := lam * α 4 / α 3
      have hdet0 : x₀ ^ 2 - x₀ * 1 + lam * 1 ^ 2 ≠ 0 := by
        rw [show x₀ ^ 2 - x₀ * 1 + lam * 1 ^ 2 =
            lam * (α 3 ^ 2 - α 3 * α 4 + α 4 ^ 2 * lam) / α 3 ^ 2 by
          dsimp only [x₀, α]; field_simp [hα3']; ring]
        exact div_ne_zero (mul_ne_zero hlam hq) (pow_ne_zero 2 hα3)
      let φ₀ := L3s_04_aut lam x₀ 1 0 0 hdet0
      have h3' : L3s_04_paperCoords lam (cocycleAction φ₀ θ).1 3 = 0 := by
        dsimp only [φ₀]; rw [L3s_04_paperCoords_cocycleAction hlam]
        simp only [Matrix.cons_val]; dsimp only [x₀, α]; field_simp [hα3']; ring
      have h4' : L3s_04_paperCoords lam (cocycleAction φ₀ θ).1 4 ≠ 0 := by
        dsimp only [φ₀]; rw [L3s_04_paperCoords_cocycleAction hlam]
        simp only [Matrix.cons_val]
        rw [show (α 3 * 1 + α 4 * (x₀ - 1)) * (x₀ ^ 2 - x₀ * 1 + lam * 1 ^ 2) =
            (α 3 ^ 2 - α 3 * α 4 + α 4 ^ 2 * lam) *
              (x₀ ^ 2 - x₀ * 1 + lam * 1 ^ 2) / α 3 by
          dsimp only [x₀, α]; field_simp [hα3']; ring]
        exact div_ne_zero (mul_ne_zero hq hdet0) hα3
      obtain ⟨i, hi⟩ := L3s_04_cohomOrbit_eq_of_alpha4_zero hlam
        (cohomGrassmannAction_span_singleton hspan φ₀) h3' h4'
      exact ⟨i, ((cohomOrbit_eq_iff W _).mpr ⟨φ₀, rfl⟩).trans hi⟩
    · have hq0 : α 3 ^ 2 - α 3 * α 4 + α 4 ^ 2 * lam = 0 := not_not.mp hq
      have hsub_ne : α 3 - lam * α 4 ≠ 0 := fun hsub ↦ by
        have h1 : α 3 = lam * α 4 := sub_eq_zero.mp hsub
        rw [h1] at hq0
        have h2 : lam ^ 2 * α 4 ^ 2 = 0 := by linear_combination hq0
        have hα40 : α 4 = 0 := by
          rcases mul_eq_zero.mp h2 with hl | ha
          · exact absurd (sq_eq_zero_iff.mp hl) hlam
          · exact sq_eq_zero_iff.mp ha
        exact hα3 (by rw [h1, hα40, mul_zero])
      have hsub_ne' : L3s_04_paperCoords lam θ.1 3 - lam * L3s_04_paperCoords lam θ.1 4 ≠ 0 :=
        hsub_ne
      let t_of (x : ℂ) := α 1 * x / (α 3 - lam * α 4)
      let z_of (x : ℂ) :=
        (α 0 * α 3 - lam * α 0 * α 4 + α 1 * α 3) * x / (α 3 * (α 3 - lam * α 4))
      let K := ((α 3 - lam * α 4) * (α 2 * α 3 - α 0 * α 4) - α 1 * α 3 ^ 2) /
        (α 3 * (α 3 - lam * α 4))
      let φ (x : ℂ) (hx : x ≠ 0) :=
        L3s_04_aut lam x 0 (z_of x) (t_of x) (by simpa using pow_ne_zero 2 hx)
      have hstep (x : ℂ) (hx : x ≠ 0) :
          L3s_04_paperCoords lam (cocycleAction (φ x hx) θ).1 =
            ![0, 0, K * x ^ 2, α 3 * x ^ 3, α 4 * x ^ 3] := by
        rw [L3s_04_paperCoords_cocycleAction hlam]
        refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · dsimp only [t_of, z_of, α]; field_simp [hα3', hsub_ne']; ring
        · dsimp only [t_of, α]; field_simp [hsub_ne']; ring
        · dsimp only [t_of, z_of, K, α]; field_simp [hα3', hsub_ne']; ring
        · ring
        · ring
      have hact {i : Fin 6} {x a : ℂ} (hx : x ≠ 0) (ha : a ≠ 0)
          (h : ![0, 0, K * x ^ 2, α 3 * x ^ 3, α 4 * x ^ 3] =
            a • L3s_04_paperCoords lam (L3s_04_rep lam i).1) :
          cohomOrbit ℂ (L3s_04 lam).Alg 1 W =
            cohomOrbit ℂ (L3s_04 lam).Alg 1 (L3s_04_W hlam i) :=
        cohomOrbit_eq_of_action_smul hspan (L3s_04_W_submodule hlam i) (φ x hx) ha (by
          rw [cohomAction_mk, ← map_smul]; apply L3s_04_cohomMk_eq_of_paperCoords_eq hlam
          rw [SetLike.val_smul, map_smul, hstep x hx, h])
      set g := Complex.sqrt (1 - 4 * lam)
      have hg_sq : g ^ 2 = 1 - 4 * lam := Complex.sq_sqrt (1 - 4 * lam)
      have hfac : ((1 - g) * α 3 - 2 * lam * α 4) * ((1 + g) * α 3 - 2 * lam * α 4) = 0 := by
        rw [show ((1 - g) * α 3 - 2 * lam * α 4) * ((1 + g) * α 3 - 2 * lam * α 4) =
            (1 - g ^ 2) * α 3 ^ 2 - 4 * lam * α 3 * α 4 + 4 * lam ^ 2 * α 4 ^ 2 by ring, hg_sq]
        linear_combination 4 * lam * hq0
      have hcase (s : ℂ) (i₀ i₁ : Fin 6)
          (hs : (1 - s * g) * α 3 = 2 * lam * α 4)
          (hrep0 : L3s_04_paperCoords lam (L3s_04_rep lam i₀).1 =
            ![0, 0, 0, 2 * lam, 1 - s * g])
          (hrep1 : L3s_04_paperCoords lam (L3s_04_rep lam i₁).1 =
            ![0, 0, 1, 2 * lam, 1 - s * g]) :
          ∃ i : Fin 6, cohomOrbit ℂ (L3s_04 lam).Alg 1 W =
            cohomOrbit ℂ (L3s_04 lam).Alg 1 (L3s_04_W hlam i) := by
        have h2lam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam
        by_cases hK : K = 0
        · refine ⟨i₀, hact one_ne_zero (div_ne_zero hα3 h2lam) ?_⟩
          rw [hrep0]
          refine fin5_ext (by simp) (by simp) (by simp [hK]) ?_ ?_ <;>
            simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val, one_pow, mul_one]
          · dsimp only [α]; field_simp [h2lam]
          · dsimp only [α] at hs ⊢; field_simp [h2lam]; linear_combination -hs
        · let x := 2 * lam * K / α 3
          have hx : x ≠ 0 := div_ne_zero (mul_ne_zero h2lam hK) hα3
          refine ⟨i₁, hact hx (mul_ne_zero hK (pow_ne_zero 2 hx)) ?_⟩
          rw [hrep1]
          refine fin5_ext (by simp) (by simp) (by simp) ?_ ?_ <;>
            simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
          · dsimp only [x, α]; field_simp [hα3']
          · have hα4_eq : α 4 = (1 - s * g) * α 3 / (2 * lam) := by
              rw [hs]; field_simp [h2lam]
            rw [hα4_eq]; dsimp only [x, α]; field_simp [h2lam, hα3']
      rcases mul_eq_zero.mp hfac with hs | hs
      · exact hcase 1 2 3 (by linear_combination hs)
          (by rw [L3s_04_paperCoords_rep hlam]; simp [g])
          (by rw [L3s_04_paperCoords_rep hlam]; simp [g])
      · exact hcase (-1) 4 5 (by linear_combination hs)
          (by rw [L3s_04_paperCoords_rep hlam]; simp [g, sub_eq_add_neg])
          (by rw [L3s_04_paperCoords_rep hlam]; simp [g, sub_eq_add_neg])

/-- Exhaustion of `Aut(L^{3*}_{04}(λ))`-orbits on `U₁(L^{3*}_{04}(λ))` (`λ ≠ 0`). -/
theorem L3s_04_nonNovikov_orbit_exhaustive {lam : ℂ} (hlam : lam ≠ 0)
    (W : Grassmannian ℂ 1 (SecondCohomology ℂ (L3s_04 lam).Alg ℂ))
    (hW : W ∈ nonNovikovGoodGrassmannian ℂ (L3s_04 lam).Alg 1) :
    ∃ i : Fin 6, W ∈ cohomOrbit ℂ (L3s_04 lam).Alg 1 (L3s_04_W hlam i) :=
  let ⟨i, hi⟩ := L3s_04_nonNovikov_cohomOrbit_eq hlam W hW; ⟨i, hi ▸ mem_cohomOrbit_self W⟩

/-- At `λ = 1/4`, the `±` pairs coincide (`L4_13 (1/4) = L4_15 (1/4)` and
`L4_14 (1/4) = L4_16 (1/4)`). -/
theorem L3s_04_quarter_pairs_eq :
    L3s_04_W (by norm_num : (1 / 4 : ℂ) ≠ 0) 2 = L3s_04_W (by norm_num) 4 ∧
      L3s_04_W (by norm_num : (1 / 4 : ℂ) ≠ 0) 3 = L3s_04_W (by norm_num) 5 ∧
      L4_13 (1 / 4) = L4_15 (1 / 4) ∧ L4_14 (1 / 4) = L4_16 (1 / 4) := by
  refine ⟨Grassmannian.ext ?_, Grassmannian.ext ?_, ?_, ?_⟩
  · simp [L3s_04_rep]
  · simp [L3s_04_rep]
  · rw [L4_13_def, L4_15_def]; simp [L4_13_param_def, L4_15_param_def]
  · rw [L4_14_def, L4_16_def]; simp [L4_14_param_def, L4_16_param_def]

private lemma L3s_04_rep_3_or_4_ne_zero {lam : ℂ} (hlam : lam ≠ 0) (i : Fin 6) :
    L3s_04_paperCoords lam (L3s_04_rep lam i).1 3 ≠ 0 ∨
      L3s_04_paperCoords lam (L3s_04_rep lam i).1 4 ≠ 0 := by
  fin_cases i <;> simp [L3s_04_rep, hlam]

private lemma L3s_04_invariants_of_cohomOrbit_eq {lam : ℂ} (hlam : lam ≠ 0) {i j : Fin 6}
    (horb : cohomOrbit ℂ (L3s_04 lam).Alg 1 (L3s_04_W hlam i) =
      cohomOrbit ℂ (L3s_04 lam).Alg 1 (L3s_04_W hlam j)) :
    let αi := L3s_04_paperCoords lam (L3s_04_rep lam i).1
    let αj := L3s_04_paperCoords lam (L3s_04_rep lam j).1
    let g := Complex.sqrt (1 - 4 * lam)
    (αi 3 ^ 2 - αi 3 * αi 4 + lam * αi 4 ^ 2 = 0 ↔
      αj 3 ^ 2 - αj 3 * αj 4 + lam * αj 4 ^ 2 = 0) ∧
    (αi 3 = 0 → αj 3 = 0 → (αi 0 = 0 ↔ αj 0 = 0)) ∧
    (∀ s₁ s₂ : ℂ, s₁ ^ 2 = 1 → s₂ ^ 2 = 1 →
      (1 - s₁ * g) * αi 3 = 2 * lam * αi 4 → (1 - s₂ * g) * αj 3 = 2 * lam * αj 4 →
      2 * lam * (s₂ - s₁) * g = 0 ∨ αj 3 = 0) ∧
    (αi 0 = 0 → αi 1 = 0 → αj 0 = 0 → αj 1 = 0 →
      (αi 2 * αi 3 * (αi 3 - lam * αi 4) = 0 ↔
        αj 2 * αj 3 * (αj 3 - lam * αj 4) = 0)) := by
  obtain ⟨φ, a, ha, hact⟩ := exists_action_smul_of_cohomOrbit_eq
    (L3s_04_cohomMk_rep_ne_zero hlam i) (L3s_04_W_submodule hlam i)
    (L3s_04_W_submodule hlam j) horb
  obtain ⟨x, y, z, t, hdet, rfl⟩ := L3s_04_aut_characterization lam φ
  have hco := L3s_04_paperCoords_eq_of_cohomMk_eq_smul
    (by simpa [cohomAction_mk] using hact)
  rw [L3s_04_paperCoords_cocycleAction hlam] at hco
  set αi := L3s_04_paperCoords lam (L3s_04_rep lam i).1
  set αj := L3s_04_paperCoords lam (L3s_04_rep lam j).1
  set w := x ^ 2 - x * y + lam * y ^ 2
  have h0 := (congrFun hco 0).symm; have h1 := (congrFun hco 1).symm
  have h2 := (congrFun hco 2).symm; have h3 := (congrFun hco 3).symm
  have h4 := (congrFun hco 4).symm
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine zero_iff_of_mul_eq_mul (pow_ne_zero 3 hdet) (pow_ne_zero 2 ha) ?_
    rw [show a ^ 2 * (αj 3 ^ 2 - αj 3 * αj 4 + lam * αj 4 ^ 2) =
      (a * αj 3) ^ 2 - (a * αj 3) * (a * αj 4) + lam * (a * αj 4) ^ 2 by ring, h3, h4]
    dsimp only [w]; ring
  · intro hi3 hj3
    rw [hi3, hj3, zero_mul, mul_zero, zero_sub] at h3
    have h4mul : (αi 4 * lam * y) * w = 0 := by dsimp only [w]; linear_combination h3
    have h4' : αi 4 ≠ 0 → y = 0 := fun hi4 ↦
      (mul_eq_zero.mp ((mul_eq_zero.mp h4mul).resolve_right hdet)).resolve_left
        (mul_ne_zero hi4 hlam)
    by_cases hi4 : αi 4 = 0
    · exfalso
      rcases L3s_04_rep_3_or_4_ne_zero hlam i with h3' | h4''
      · exact h3' hi3
      · exact h4'' hi4
    · have hy : y = 0 := h4' hi4
      have hx : x ≠ 0 := fun hx0 ↦ hdet (by simp [w, hx0, hy])
      refine zero_iff_of_mul_eq_mul (pow_ne_zero 2 hx) ha ?_
      rw [h0, hi3, hy]; ring
  · intro s₁ s₂ hs₁ hs₂ hsi hsj
    set g := Complex.sqrt (1 - 4 * lam)
    have hg_sq : g ^ 2 = 1 - 4 * lam := Complex.sq_sqrt (1 - 4 * lam)
    have hcomb : (1 - s₁ * g) * (a * αj 3) - 2 * lam * (a * αj 4) = 0 := by
      rw [h3, h4]
      have hαi4 : 2 * lam * αi 4 = (1 - s₁ * g) * αi 3 := hsi.symm
      rw [show ((1 - s₁ * g) * ((αi 3 * x - αi 4 * lam * y) * w) -
          2 * lam * ((αi 3 * y + αi 4 * (x - y)) * w)) =
          w * ((1 - s₁ * g) * αi 3 * x - (1 - s₁ * g) * (lam * αi 4) * y -
            2 * lam * αi 3 * y - (2 * lam * αi 4) * (x - y)) by ring]
      rw [hαi4]
      have hsq1 : (1 - s₁ * g) ^ 2 = 2 - 4 * lam - 2 * s₁ * g := by
        calc (1 - s₁ * g) ^ 2 = 1 - 2 * s₁ * g + s₁ ^ 2 * g ^ 2 := by ring
          _ = 1 - 2 * s₁ * g + 1 * (1 - 4 * lam) := by rw [hs₁, hg_sq]
          _ = 2 - 4 * lam - 2 * s₁ * g := by ring
      have hlin : (1 - s₁ * g) * (lam * αi 4) =
          (1 / 2 : ℂ) * (1 - s₁ * g) ^ 2 * αi 3 := by
        linear_combination (1 / 2 : ℂ) * (1 - s₁ * g) * hsi.symm
      rw [hlin, hsq1]; ring
    have hcomb2 : a * ((2 * lam * (s₂ - s₁) * g) * αj 3) = 0 := by
      have h1 : 2 * lam * (a * αj 4) = (1 - s₂ * g) * (a * αj 3) := by
        linear_combination a * hsj.symm
      linear_combination 2 * lam * (hcomb + h1)
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hcomb2).resolve_left ha) with h0 | h0
    · exact Or.inl h0
    · exact Or.inr h0
  · intro hi0 hi1 hj0 hj1
    refine zero_iff_of_mul_eq_mul (pow_ne_zero 4 hdet) (pow_ne_zero 3 ha) ?_
    rw [show a ^ 3 * (αj 2 * αj 3 * (αj 3 - lam * αj 4)) =
        (a * αj 3 - lam * (a * αj 4)) * ((a * αj 2) * (a * αj 3) - (a * αj 0) * (a * αj 4)) -
          (a * αj 1) * (a * αj 3) ^ 2 by rw [hj0, hj1]; ring, h0, h1, h2, h3, h4, hi0, hi1]
    dsimp only [w]; ring

/-- All six `Aut(L^{3*}_{04}(λ))`-orbits `W₁₁..W₁₆` are pairwise distinct for `λ ≠ 0, 1/4`
(`main.tex:848-856`). -/
theorem L3s_04_cohomOrbit_pairwise_distinct {lam : ℂ} (hlam : lam ≠ 0) (hlam4 : lam ≠ 1 / 4)
    {i j : Fin 6} (hij : i ≠ j) :
    cohomOrbit ℂ (L3s_04 lam).Alg 1 (L3s_04_W hlam i) ≠
      cohomOrbit ℂ (L3s_04 lam).Alg 1 (L3s_04_W hlam j) := by
  intro horb
  obtain ⟨hQ, h01, hpm, hI3⟩ := L3s_04_invariants_of_cohomOrbit_eq hlam horb
  set g := Complex.sqrt (1 - 4 * lam)
  have hg_sq : g ^ 2 = 1 - 4 * lam := Complex.sq_sqrt (1 - 4 * lam)
  have hg_ne : g ≠ 0 := fun hg0 ↦ hlam4 <| by
    have h14 : 1 - 4 * lam = 0 := by rw [← hg_sq, hg0]; norm_num
    linear_combination -h14 / 4
  have h1pg : 1 + g ≠ 0 := fun h ↦ hlam <| by
    have h1 : g = -1 := eq_neg_of_add_eq_zero_right h
    have h2 : (1 : ℂ) = 1 - 4 * lam := by rw [← hg_sq, h1]; norm_num
    linear_combination h2 / 4
  have h1mg : 1 - g ≠ 0 := fun h ↦ hlam <| by
    have h1 : g = 1 := (sub_eq_zero.mp h).symm
    have h2 : (1 : ℂ) = 1 - 4 * lam := by rw [← hg_sq, h1]; norm_num
    linear_combination h2 / 4
  have hrep' (k : Fin 6) : L3s_04_paperCoords lam (L3s_04_rep lam k).1 = match k with
      | 0 => ![0, 0, 0, 0, 1]
      | 1 => ![1, 0, 0, 0, 1]
      | 2 => ![0, 0, 0, 2 * lam, 1 - g]
      | 3 => ![0, 0, 1, 2 * lam, 1 - g]
      | 4 => ![0, 0, 0, 2 * lam, 1 + g]
      | 5 => ![0, 0, 1, 2 * lam, 1 + g] := L3s_04_paperCoords_rep hlam k
  have hq_id (s : ℂ) (hs : s ^ 2 = 1) :
      (2 * lam) ^ 2 - 2 * lam * (1 - s * g) + lam * (1 - s * g) ^ 2 = 0 := by
    calc (2 * lam) ^ 2 - 2 * lam * (1 - s * g) + lam * (1 - s * g) ^ 2
        = 4 * lam ^ 2 - 2 * lam + 2 * lam * s * g +
            lam * (1 - 2 * s * g + s ^ 2 * g ^ 2) := by ring
      _ = 4 * lam ^ 2 - 2 * lam + 2 * lam * s * g +
            lam * (1 - 2 * s * g + 1 * (1 - 4 * lam)) := by rw [hs, hg_sq]
      _ = 0 := by ring
  have hq_m : (2 * lam) ^ 2 - 2 * lam * (1 - g) + lam * (1 - g) ^ 2 = 0 := by
    simpa using hq_id 1 (by norm_num)
  have hq_p : (2 * lam) ^ 2 - 2 * lam * (1 + g) + lam * (1 + g) ^ 2 = 0 := by
    convert hq_id (-1) (by norm_num) using 2 <;> ring
  have hpm_neg_contra : (2 * lam * (-1 - 1) * g = 0 ∨ 2 * lam = 0) → False := fun h ↦ by
    rcases h with h0 | h0
    · exact absurd h0 (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hlam)
        (by norm_num)) hg_ne)
    · exact hlam (by linear_combination h0 / 2)
  have hpm_pos_contra : (2 * lam * (1 - (-1)) * g = 0 ∨ 2 * lam = 0) → False := fun h ↦ by
    rcases h with h0 | h0
    · exact absurd h0 (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hlam)
        (by norm_num)) hg_ne)
    · exact hlam (by linear_combination h0 / 2)
  fin_cases i <;> fin_cases j
  all_goals
    simp only [hrep', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hQ h01 hpm hI3
  · exact absurd rfl hij
  · have hc := h01 trivial trivial; norm_num at hc
  · exact hlam (by linear_combination hQ.mpr hq_m)
  · exact hlam (by linear_combination hQ.mpr hq_m)
  · exact hlam (by linear_combination hQ.mpr hq_p)
  · exact hlam (by linear_combination hQ.mpr hq_p)
  · have hc := h01 trivial trivial; norm_num at hc
  · exact absurd rfl hij
  · exact hlam (by linear_combination hQ.mpr hq_m)
  · exact hlam (by linear_combination hQ.mpr hq_m)
  · exact hlam (by linear_combination hQ.mpr hq_p)
  · exact hlam (by linear_combination hQ.mpr hq_p)
  · exact hlam (by linear_combination hQ.mp hq_m)
  · exact hlam (by linear_combination hQ.mp hq_m)
  · exact absurd rfl hij
  · have hc := (hI3 trivial trivial trivial trivial).mp (by ring)
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hlam)) h1pg (by linear_combination hc)
  · exact hpm_neg_contra (hpm 1 (-1) (by norm_num) (by norm_num) (by ring) (by ring))
  · exact hpm_neg_contra (hpm 1 (-1) (by norm_num) (by norm_num) (by ring) (by ring))
  · exact hlam (by linear_combination hQ.mp hq_m)
  · exact hlam (by linear_combination hQ.mp hq_m)
  · have hc := (hI3 trivial trivial trivial trivial).mpr (by ring)
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hlam)) h1pg (by linear_combination hc)
  · exact absurd rfl hij
  · exact hpm_neg_contra (hpm 1 (-1) (by norm_num) (by norm_num) (by ring) (by ring))
  · exact hpm_neg_contra (hpm 1 (-1) (by norm_num) (by norm_num) (by ring) (by ring))
  · exact hlam (by linear_combination hQ.mp hq_p)
  · exact hlam (by linear_combination hQ.mp hq_p)
  · exact hpm_pos_contra (hpm (-1) 1 (by norm_num) (by norm_num) (by ring) (by ring))
  · exact hpm_pos_contra (hpm (-1) 1 (by norm_num) (by norm_num) (by ring) (by ring))
  · exact absurd rfl hij
  · have hc := (hI3 trivial trivial trivial trivial).mp (by ring)
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hlam)) h1mg (by linear_combination hc)
  · exact hlam (by linear_combination hQ.mp hq_p)
  · exact hlam (by linear_combination hQ.mp hq_p)
  · exact hpm_pos_contra (hpm (-1) 1 (by norm_num) (by norm_num) (by ring) (by ring))
  · exact hpm_pos_contra (hpm (-1) 1 (by norm_num) (by norm_num) (by ring) (by ring))
  · have hc := (hI3 trivial trivial trivial trivial).mpr (by ring)
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hlam)) h1mg (by linear_combination hc)
  · exact absurd rfl hij

/-- Classification of all non-split 1-dimensional non-Novikov central extensions of
`L^{3*}_{04}(λ)` (`λ ≠ 0`) into `{L^4_{11}(λ), ..., L^4_{16}(λ)}` (`main.tex:859-879`). -/
theorem L3s_04_nonNovikov_centralExtension_classification {lam : ℂ} (hlam : lam ≠ 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (hdim : Module.finrank ℂ V = 1)
    {θ : (L3s_04 lam).Alg →ₗ[ℂ] (L3s_04 lam).Alg →ₗ[ℂ] V}
    (hθ : θ ∈ nonSplitExtensionCocycles ℂ (L3s_04 lam).Alg V)
    (hnotNov : ¬ IsNovikovMul (CentralExtension θ)) :
    Nonempty (CentralExtension θ ≃ₙₐ[ℂ] (L4_11 lam).Alg) ∨
      Nonempty (CentralExtension θ ≃ₙₐ[ℂ] (L4_12 lam).Alg) ∨
      Nonempty (CentralExtension θ ≃ₙₐ[ℂ] (L4_13 lam).Alg) ∨
      Nonempty (CentralExtension θ ≃ₙₐ[ℂ] (L4_14 lam).Alg) ∨
      Nonempty (CentralExtension θ ≃ₙₐ[ℂ] (L4_15 lam).Alg) ∨
      Nonempty (CentralExtension θ ≃ₙₐ[ℂ] (L4_16 lam).Alg) := by
  obtain ⟨i, hi⟩ := centralExtension_one_isomorphic_of_nonNovikovOrbit hdim hθ hnotNov
    (L3s_04_rep lam) (L3s_04_W hlam) (L3s_04_W_submodule hlam)
    (fun k ↦ goodGrassmannian_of_mem_nonNovikov (L3s_04_W_mem hlam k))
    (L3s_04_nonNovikov_cohomOrbit_eq hlam) (L3s_04_model lam)
    (fun k ↦ ⟨L3s_04_centralExtension_equiv_model lam k⟩)
  fin_cases i <;> first
    | exact Or.inl hi | exact Or.inr (Or.inl hi) | exact Or.inr (Or.inr (Or.inl hi))
    | exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))

/-- `L^4_{11}(λ)`–`L^4_{16}(λ)` are pairwise non-isomorphic for `λ ≠ 0, 1/4`. -/
theorem L3s_04_models_pairwise_not_isomorphic {lam : ℂ} (hlam : lam ≠ 0) (hlam4 : lam ≠ 1 / 4) :
    Pairwise fun i j : Fin 6 ↦ ¬ Isomorphic (L3s_04_model lam i) (L3s_04_model lam j) :=
  fun _ _ hij ↦ not_isomorphic_of_cohomOrbit_ne (L3s_04_rep lam) (L3s_04_W hlam)
    (L3s_04_W_submodule hlam) (fun k ↦ goodGrassmannian_of_mem_nonNovikov (L3s_04_W_mem hlam k))
    (L3s_04_model lam) (fun k ↦ ⟨L3s_04_centralExtension_equiv_model lam k⟩)
    (L3s_04_cohomOrbit_pairwise_distinct hlam hlam4 hij)

end Sec145

end

end Papers.arxiv_2106_00336
