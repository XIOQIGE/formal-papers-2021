module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniyar Kozybaev, Ualbai Umirbaev, Viktor
   Zhelyabin, "Some examples of nonassociative coalgebras and supercoalgebras",
   arXiv:2111.13765, https://arxiv.org/abs/2111.13765, DOI:
   https://doi.org/10.1016/j.laa.2022.02.031. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Superalgebra.JordanKantor
public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Papers.arxiv_2111_13765.NovikovAndLie

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic.Abel

/-!
# Kantor Supercoalgebras, Non-Locally Finite Jordan Supercoalgebras, Example 7, and Theorem 5

First half of Section 5 ("Non locally finite Jordan supecoalgebras", lines 647–734) of Kozybaev,
Umirbaev, and Zhelyabin (`arXiv:2111.13765`) under standard Lean axioms:
1. `dualGrading`, `instDecompositionDualGrading`, `IsSupercoalgebra`,
   `IsSupercoalgebra.mul_mem_dualGrading`, `isSupercoalgebra_iff_mul_mem_dualGrading`, and
   `IsJordanSupercoalgebra` (bridged to `Superalgebra.IsJordanSuperalgebra`).
2. `kantorInl`, `kantorBar`, `kantorComul`, `isSupercoalgebra_kantorComul`,
   `dualAlgebraKantorLinearEquiv`, grading/multiplication compatibility (`dualAlgebraCommRing`,
   `dualAlgebraKantorLinearEquiv_map_mul`, `dualAlgebraKantorEquiv`), and Proposition 5
   (`prop5_kantor_jordanSupercoalgebra`, ``).
3. Example 7 (`ex7Grading`, `ex7Comul`, `ex7E`, `ex7F`, `ex7BarE`, `ex7BarF`, `ex7Comul_e`,
   `ex7Comul_f`, `ex7Comul_barE`, `ex7Comul_barF`), `ex7_subcoalgebraGenerated_barF0_eq_top`, and
   Theorem 5 (`thm5_ex7_jordanSupercoalgebra`, ``).

## Main declarations
- `Papers.arxiv_2111_13765.dualGrading`, `Papers.arxiv_2111_13765.IsSupercoalgebra`,
  `Papers.arxiv_2111_13765.isSupercoalgebra_iff_mul_mem_dualGrading`,
  `Papers.arxiv_2111_13765.IsJordanSupercoalgebra`.
- `Papers.arxiv_2111_13765.kantorInl`, `Papers.arxiv_2111_13765.kantorBar`,
  `Papers.arxiv_2111_13765.kantorComul`, `Papers.arxiv_2111_13765.isSupercoalgebra_kantorComul`,
  `Papers.arxiv_2111_13765.dualAlgebraKantorLinearEquiv`,
  `Papers.arxiv_2111_13765.dualAlgebraKantorEquiv`,
  `Papers.arxiv_2111_13765.prop5_kantor_jordanSupercoalgebra`.
- `Papers.arxiv_2111_13765.ex7Grading`, `Papers.arxiv_2111_13765.ex7Comul`,
  `Papers.arxiv_2111_13765.ex7Comul_e`, `Papers.arxiv_2111_13765.ex7Comul_f`,
  `Papers.arxiv_2111_13765.ex7Comul_barE`, `Papers.arxiv_2111_13765.ex7Comul_barF`,
  `Papers.arxiv_2111_13765.ex7_subcoalgebraGenerated_barF0_eq_top`,
  `Papers.arxiv_2111_13765.thm5_ex7_jordanSupercoalgebra`.

## Source correspondence
- `main.tex` (`arXiv:2111.13765`), Section 2 (lines 187–188) and
  Section 5 (lines 647–734): ``, Example 7, ``.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2111_13765
open TensorProduct

private lemma dualDistrib_map_apply {S M₁ M₂ N₁ N₂ : Type*} [CommSemiring S]
    [AddCommMonoid M₁] [Module S M₁] [AddCommMonoid M₂] [Module S M₂]
    [AddCommMonoid N₁] [Module S N₁] [AddCommMonoid N₂] [Module S N₂]
    (f : Module.Dual S M₂) (g : Module.Dual S N₂) (φ : M₁ →ₗ[S] M₂) (ψ : N₁ →ₗ[S] N₂)
    (t : M₁ ⊗[S] N₁) :
    TensorProduct.dualDistrib S M₂ N₂ (f ⊗ₜ[S] g) (TensorProduct.map φ ψ t) =
      TensorProduct.dualDistrib S M₁ N₁ ((f ∘ₗ φ) ⊗ₜ[S] (g ∘ₗ ψ)) t := by
  induction t using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ h₁ h₂ => simp [h₁, h₂]

private lemma map_mem_map₂_mk {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] {f : M →ₗ[R] P} {g : N →ₗ[R] P}
    {U V : Submodule R P} (hf : ∀ x, f x ∈ U) (hg : ∀ y, g y ∈ V) (t : M ⊗[R] N) :
    TensorProduct.map f g t ∈ Submodule.map₂ (TensorProduct.mk R P P) U V := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact Submodule.apply_mem_map₂ (TensorProduct.mk R P P) (hf x) (hg y)
  | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂

/-! ### 1. `ZMod 2`-graded supercoalgebras, dual gradings, and Jordan supercoalgebras -/
section Supercoalgebras
variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]

/-- Dual `ZMod 2`-grading on `DualAlgebra Δ` induced by `𝒞 : ZMod 2 → Submodule R C`: a functional
`f : DualAlgebra Δ` has parity `i` iff it vanishes on `𝒞 (i + 1)`. -/
def dualGrading (Δ : C →ₗ[R] C ⊗[R] C) (𝒞 : ZMod 2 → Submodule R C) (i : ZMod 2) :
    Submodule R (DualAlgebra Δ) where
  carrier := {f | ∀ c ∈ 𝒞 (i + 1), f c = 0}
  add_mem' hf hg c hc := by rw [DualAlgebra.add_apply, hf c hc, hg c hc, add_zero]
  zero_mem' _ _ := DualAlgebra.zero_apply _
  smul_mem' r f hf c hc := by rw [DualAlgebra.smul_apply, hf c hc, mul_zero]

theorem dualGrading_def (Δ : C →ₗ[R] C ⊗[R] C) (𝒞 : ZMod 2 → Submodule R C) (i : ZMod 2) :
    dualGrading Δ 𝒞 i =
      { carrier := {f | ∀ c ∈ 𝒞 (i + 1), f c = 0}
        add_mem' := fun hf hg c hc ↦ by rw [DualAlgebra.add_apply, hf c hc, hg c hc, add_zero]
        zero_mem' := fun _ _ ↦ DualAlgebra.zero_apply _
        smul_mem' := fun r _ hf c hc ↦ by
          rw [DualAlgebra.smul_apply, hf c hc, mul_zero] } := by rfl

@[grind =] theorem mem_dualGrading_iff {Δ : C →ₗ[R] C ⊗[R] C} {𝒞 : ZMod 2 → Submodule R C}
    {i : ZMod 2} {f : DualAlgebra Δ} :
    f ∈ dualGrading Δ 𝒞 i ↔ ∀ c ∈ 𝒞 (i + 1), f c = 0 := Iff.rfl
@[simp, grind =] theorem mem_dualGrading_zero_iff {Δ : C →ₗ[R] C ⊗[R] C}
    {𝒞 : ZMod 2 → Submodule R C} {f : DualAlgebra Δ} :
    f ∈ dualGrading Δ 𝒞 0 ↔ ∀ c ∈ 𝒞 1, f c = 0 := by rw [mem_dualGrading_iff, zero_add]
@[simp, grind =] theorem mem_dualGrading_one_iff {Δ : C →ₗ[R] C ⊗[R] C}
    {𝒞 : ZMod 2 → Submodule R C} {f : DualAlgebra Δ} :
    f ∈ dualGrading Δ 𝒞 1 ↔ ∀ c ∈ 𝒞 0, f c = 0 := by
  rw [mem_dualGrading_iff, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Pullback of any linear functional along `Superalgebra.proj 𝒞 i` lies in `dualGrading Δ 𝒞 i`. -/
theorem ofDual_comp_proj_mem_dualGrading (Δ : C →ₗ[R] C ⊗[R] C) (𝒞 : ZMod 2 → Submodule R C)
    [DirectSum.Decomposition 𝒞] (i : ZMod 2) (α : Module.Dual R C) :
    DualAlgebra.ofDual Δ (α ∘ₗ Superalgebra.proj 𝒞 i) ∈ dualGrading Δ 𝒞 i := by
  rw [mem_dualGrading_iff]; intro c hc
  have hne : i + 1 ≠ i := by rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;> decide
  rw [DualAlgebra.ofDual_apply, LinearMap.comp_apply, Superalgebra.proj_of_mem_ne 𝒞 hc hne,
    map_zero]

/-- Internal `ZMod 2` direct-sum decomposition of `DualAlgebra Δ` induced by `𝒞`. -/
instance instDecompositionDualGrading (Δ : C →ₗ[R] C ⊗[R] C) (𝒞 : ZMod 2 → Submodule R C)
    [DirectSum.Decomposition 𝒞] : DirectSum.Decomposition (dualGrading Δ 𝒞) :=
  let p (i : ZMod 2) : DualAlgebra Δ →ₗ[R] ↥(dualGrading Δ 𝒞 i) :=
    ((DualAlgebra.ofDual Δ).toLinearMap ∘ₗ (Superalgebra.proj 𝒞 i).dualMap ∘ₗ
      (DualAlgebra.toDualEquiv Δ).toLinearMap).codRestrict (dualGrading Δ 𝒞 i) fun f ↦ by
      rw [mem_dualGrading_iff]; intro c hc
      simpa using (mem_dualGrading_iff.mp (ofDual_comp_proj_mem_dualGrading Δ 𝒞 i f.toDual)) c hc
  DirectSum.Decomposition.ofLinearMap (dualGrading Δ 𝒞)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(dualGrading Δ 𝒞 i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(dualGrading Δ 𝒞 i)) 1).comp (p 1))
    (LinearMap.ext fun f ↦ DualAlgebra.ext fun c ↦ by
      simp only [p, LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.codRestrict_apply, LinearEquiv.coe_coe, DualAlgebra.toDualEquiv_apply,
        LinearMap.dualMap_apply, DualAlgebra.ofDual_apply, DualAlgebra.add_apply,
        DualAlgebra.toDual_apply, LinearMap.id_apply]
      rw [← map_add, Superalgebra.proj_zero_add_proj_one])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · have hy := mem_dualGrading_zero_iff.mp y.2
        have h0 : p 0 y.1 = y := Subtype.ext <| DualAlgebra.ext fun c ↦ by
          simp only [p, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            DualAlgebra.toDualEquiv_apply, LinearMap.dualMap_apply, DualAlgebra.ofDual_apply,
            DualAlgebra.toDual_apply]
          conv_rhs => rw [← Superalgebra.proj_zero_add_proj_one 𝒞 c]
          rw [map_add, hy _ (Superalgebra.proj_mem 𝒞 1 c), add_zero]
        have h1 : p 1 y.1 = 0 := Subtype.ext <| DualAlgebra.ext fun c ↦ by
          simp [p, hy _ (Superalgebra.proj_mem 𝒞 1 c)]
        rw [h0, h1, map_zero, add_zero]
      · have hy := mem_dualGrading_one_iff.mp y.2
        have h0 : p 0 y.1 = 0 := Subtype.ext <| DualAlgebra.ext fun c ↦ by
          simp [p, hy _ (Superalgebra.proj_mem 𝒞 0 c)]
        have h1 : p 1 y.1 = y := Subtype.ext <| DualAlgebra.ext fun c ↦ by
          simp only [p, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            DualAlgebra.toDualEquiv_apply, LinearMap.dualMap_apply, DualAlgebra.ofDual_apply,
            DualAlgebra.toDual_apply]
          conv_rhs => rw [← Superalgebra.proj_zero_add_proj_one 𝒞 c]
          rw [map_add, hy _ (Superalgebra.proj_mem 𝒞 0 c), zero_add]
        rw [h0, h1, map_zero, zero_add])

/-- `(C, 𝒞, Δ)` is a *supercoalgebra* if `Δ(𝒞 k) ⊆ 𝒞 0 ⊗ 𝒞 k ⊔ 𝒞 1 ⊗ 𝒞 (k + 1)` for all `k`. -/
def IsSupercoalgebra (𝒞 : ZMod 2 → Submodule R C) (Δ : C →ₗ[R] C ⊗[R] C) : Prop :=
  ∀ k : ZMod 2, ∀ c ∈ 𝒞 k, Δ c ∈ Submodule.map₂ (TensorProduct.mk R C C) (𝒞 0) (𝒞 k) ⊔
    Submodule.map₂ (TensorProduct.mk R C C) (𝒞 1) (𝒞 (k + 1))

theorem isSupercoalgebra_def (𝒞 : ZMod 2 → Submodule R C) (Δ : C →ₗ[R] C ⊗[R] C) :
    IsSupercoalgebra 𝒞 Δ = (∀ k : ZMod 2, ∀ c ∈ 𝒞 k,
      Δ c ∈ Submodule.map₂ (TensorProduct.mk R C C) (𝒞 0) (𝒞 k) ⊔
        Submodule.map₂ (TensorProduct.mk R C C) (𝒞 1) (𝒞 (k + 1))) := by rfl
@[simp, grind =] theorem isSupercoalgebra_iff {𝒞 : ZMod 2 → Submodule R C}
    {Δ : C →ₗ[R] C ⊗[R] C} : IsSupercoalgebra 𝒞 Δ ↔ ∀ k : ZMod 2, ∀ c ∈ 𝒞 k,
      Δ c ∈ Submodule.map₂ (TensorProduct.mk R C C) (𝒞 0) (𝒞 k) ⊔
        Submodule.map₂ (TensorProduct.mk R C C) (𝒞 1) (𝒞 (k + 1)) := Iff.rfl

/-- Over any commutative ring `R`, `IsSupercoalgebra 𝒞 Δ` implies graded closure of `*`. -/
theorem IsSupercoalgebra.mul_mem_dualGrading {𝒞 : ZMod 2 → Submodule R C} {Δ : C →ₗ[R] C ⊗[R] C}
    (h : IsSupercoalgebra 𝒞 Δ) (i j : ZMod 2) {f g : DualAlgebra Δ}
    (hf : f ∈ dualGrading Δ 𝒞 i) (hg : g ∈ dualGrading Δ 𝒞 j) :
    f * g ∈ dualGrading Δ 𝒞 (i + j) := by
  rw [mem_dualGrading_iff]; intro c hc; rw [DualAlgebra.mul_apply]
  let φ : C ⊗[R] C →ₗ[R] R := TensorProduct.dualDistrib R C C (f.toDual ⊗ₜ[R] g.toDual)
  suffices hker : Submodule.map₂ (TensorProduct.mk R C C) (𝒞 0) (𝒞 (i + j + 1)) ⊔
      Submodule.map₂ (TensorProduct.mk R C C) (𝒞 1) (𝒞 (i + j + 1 + 1)) ≤ LinearMap.ker φ from
    hker (h (i + j + 1) c hc)
  refine sup_le (Submodule.map₂_le.mpr fun x hx y hy ↦ ?_)
    (Submodule.map₂_le.mpr fun x hx y hy ↦ ?_) <;>
    simp only [φ, LinearMap.mem_ker, TensorProduct.mk_apply, TensorProduct.dualDistrib_apply,
      DualAlgebra.toDual_apply]
  · rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · rw [mem_dualGrading_zero_iff.mp hg y ((by decide : (0 + 0 + 1 : ZMod 2) = 1) ▸ hy), mul_zero]
    · rw [mem_dualGrading_one_iff.mp hg y ((by decide : (0 + 1 + 1 : ZMod 2) = 0) ▸ hy), mul_zero]
    · rw [mem_dualGrading_one_iff.mp hf x hx, zero_mul]
    · rw [mem_dualGrading_one_iff.mp hf x hx, zero_mul]
  · rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · rw [mem_dualGrading_zero_iff.mp hf x hx, zero_mul]
    · rw [mem_dualGrading_zero_iff.mp hf x hx, zero_mul]
    · rw [mem_dualGrading_zero_iff.mp hg y ((by decide : (1 + 0 + 1 + 1 : ZMod 2) = 1) ▸ hy),
        mul_zero]
    · rw [mem_dualGrading_one_iff.mp hg y ((by decide : (1 + 1 + 1 + 1 : ZMod 2) = 0) ▸ hy),
        mul_zero]

/-- Varietal Jordan supercoalgebra predicate (Section 2, lines 187–188; Section 5, lines 657–660):
`(C, 𝒞, Δ)` is a *Jordan supercoalgebra* if `(DualAlgebra Δ, dualGrading Δ 𝒞)` is a Jordan
superalgebra. -/
def IsJordanSupercoalgebra (𝒞 : ZMod 2 → Submodule R C) (Δ : C →ₗ[R] C ⊗[R] C) : Prop :=
  Superalgebra.IsJordanSuperalgebra (dualGrading Δ 𝒞)
theorem isJordanSupercoalgebra_def (𝒞 : ZMod 2 → Submodule R C) (Δ : C →ₗ[R] C ⊗[R] C) :
    IsJordanSupercoalgebra 𝒞 Δ = Superalgebra.IsJordanSuperalgebra (dualGrading Δ 𝒞) := by rfl
@[simp, grind =] theorem isJordanSupercoalgebra_iff {𝒞 : ZMod 2 → Submodule R C}
    {Δ : C →ₗ[R] C ⊗[R] C} :
    IsJordanSupercoalgebra 𝒞 Δ ↔ Superalgebra.IsJordanSuperalgebra (dualGrading Δ 𝒞) := Iff.rfl
end Supercoalgebras

section SupercoalgebrasField
variable {F C : Type*} [Field F] [AddCommGroup C] [Module F C]

/-- Over a field `F`, `(C, 𝒞, Δ)` is a supercoalgebra iff `dualGrading Δ 𝒞` is `*`-closed. -/
theorem isSupercoalgebra_iff_mul_mem_dualGrading (𝒞 : ZMod 2 → Submodule F C)
    [DirectSum.Decomposition 𝒞] (Δ : C →ₗ[F] C ⊗[F] C) :
    IsSupercoalgebra 𝒞 Δ ↔ ∀ i j : ZMod 2, ∀ f ∈ dualGrading Δ 𝒞 i, ∀ g ∈ dualGrading Δ 𝒞 j,
      f * g ∈ dualGrading Δ 𝒞 (i + j) := by
  refine ⟨fun h i j f hf g hg ↦ h.mul_mem_dualGrading i j hf hg, fun hmul k c hc ↦ ?_⟩
  have hid : Superalgebra.proj 𝒞 0 + Superalgebra.proj 𝒞 1 = LinearMap.id :=
    LinearMap.ext (Superalgebra.proj_zero_add_proj_one 𝒞)
  have hdecomp (t : C ⊗[F] C) : t =
      TensorProduct.map (Superalgebra.proj 𝒞 0) (Superalgebra.proj 𝒞 0) t +
        TensorProduct.map (Superalgebra.proj 𝒞 0) (Superalgebra.proj 𝒞 1) t +
        TensorProduct.map (Superalgebra.proj 𝒞 1) (Superalgebra.proj 𝒞 0) t +
        TensorProduct.map (Superalgebra.proj 𝒞 1) (Superalgebra.proj 𝒞 1) t := by
    conv_lhs => rw [← LinearMap.id_apply (R := F) t, ← TensorProduct.map_id, ← hid]
    simp only [TensorProduct.map_add_left, TensorProduct.map_add_right, LinearMap.add_apply]; abel
  have hzero (i j : ZMod 2) (hk : k = i + j + 1) :
      TensorProduct.map (Superalgebra.proj 𝒞 i) (Superalgebra.proj 𝒞 j) (Δ c) = 0 :=
    eq_zero_of_forall_dual_tmul_eq_zero fun α β ↦ by
      rw [rho2_def, dualDistrib_map_apply]
      have hfg := hmul i j _ (ofDual_comp_proj_mem_dualGrading Δ 𝒞 i α)
        _ (ofDual_comp_proj_mem_dualGrading Δ 𝒞 j β)
      simpa [DualAlgebra.mul_apply] using (mem_dualGrading_iff.mp hfg) c (hk ▸ hc)
  have hmem (i j : ZMod 2) :=
    map_mem_map₂_mk (Superalgebra.proj_mem 𝒞 i) (Superalgebra.proj_mem 𝒞 j) (Δ c)
  rw [hdecomp (Δ c)]; rcases Superalgebra.eq_zero_or_eq_one k with rfl | rfl
  · rw [hzero 0 1 rfl, hzero 1 0 rfl, add_zero, add_zero, zero_add]
    exact Submodule.add_mem_sup (hmem 0 0) (hmem 1 1)
  · rw [hzero 0 0 rfl, hzero 1 1 rfl, zero_add, add_zero, show (1 : ZMod 2) + 1 = 0 by decide]
    exact Submodule.add_mem_sup (hmem 0 1) (hmem 1 0)

/-- Over a field `F`, every Jordan supercoalgebra is a supercoalgebra. -/
theorem IsJordanSupercoalgebra.isSupercoalgebra {𝒞 : ZMod 2 → Submodule F C}
    [DirectSum.Decomposition 𝒞] {Δ : C →ₗ[F] C ⊗[F] C} (h : IsJordanSupercoalgebra 𝒞 Δ) :
    IsSupercoalgebra 𝒞 Δ :=
  (isSupercoalgebra_iff_mul_mem_dualGrading 𝒞 Δ).mpr ((isJordanSupercoalgebra_iff.mp h).mul_mem)
end SupercoalgebrasField

/-! ### 2. Kantor construction for coalgebras and Proposition 5 -/
section KantorConstruction
section Inclusions
variable (R C : Type*) [Semiring R] [AddCommMonoid C] [Module R C]

/-- Even `R`-linear inclusion `c ↦ (c, 0)` into the Kantor underlying module `C × C`. -/
def kantorInl : C →ₗ[R] C × C := LinearMap.inl R C C
theorem kantorInl_def : kantorInl R C = LinearMap.inl R C C := by rfl
theorem kantorInl_apply (c : C) : kantorInl R C c = (c, 0) := by rfl

/-- Odd `R`-linear inclusion `c ↦ c̄ = (0, c)` into the Kantor underlying module `C × C`. -/
def kantorBar : C →ₗ[R] C × C := LinearMap.inr R C C
theorem kantorBar_def : kantorBar R C = LinearMap.inr R C C := by rfl
theorem kantorBar_apply (c : C) : kantorBar R C c = (0, c) := by rfl

variable {R C}
@[simp, grind =] theorem kantorInl_fst (c : C) : (kantorInl R C c).1 = c := by rfl
@[simp, grind =] theorem kantorInl_snd (c : C) : (kantorInl R C c).2 = 0 := by rfl
@[simp, grind =] theorem kantorBar_fst (c : C) : (kantorBar R C c).1 = 0 := by rfl
@[simp, grind =] theorem kantorBar_snd (c : C) : (kantorBar R C c).2 = c := by rfl
@[simp, grind =] theorem kantorInl_add_kantorBar (p : C × C) :
    kantorInl R C p.1 + kantorBar R C p.2 = p := by ext <;> simp
/-- Evaluating `LinearMap.coprod f g` on `kantorInl R C c` yields `f c`. -/
@[grind =] theorem coprod_kantorInl {M : Type*} [AddCommMonoid M] [Module R M]
    (f g : C →ₗ[R] M) (c : C) : LinearMap.coprod f g (kantorInl R C c) = f c := by
  simp [kantorInl_apply]
/-- Evaluating `LinearMap.coprod f g` on `kantorBar R C c` yields `g c`. -/
@[grind =] theorem coprod_kantorBar {M : Type*} [AddCommMonoid M] [Module R M]
    (f g : C →ₗ[R] M) (c : C) : LinearMap.coprod f g (kantorBar R C c) = g c := by
  simp [kantorBar_apply]
/-- Every `kantorInl R C c` lies in the even component `prodGrading R C C 0`. -/
theorem kantorInl_mem_prodGrading_zero (c : C) :
    kantorInl R C c ∈ Superalgebra.prodGrading R C C 0 := by simp
/-- Every `kantorBar R C c` lies in the odd component `prodGrading R C C 1`. -/
theorem kantorBar_mem_prodGrading_one (c : C) :
    kantorBar R C c ∈ Superalgebra.prodGrading R C C 1 := by simp
/-- The even inclusion `kantorInl R C : C →ₗ[R] C × C` is injective. -/
theorem kantorInl_injective : Function.Injective (kantorInl R C) := fun _ _ h ↦ by
  simpa using congrArg Prod.fst h
/-- The odd inclusion `kantorBar R C : C →ₗ[R] C × C` is injective. -/
theorem kantorBar_injective : Function.Injective (kantorBar R C) := fun _ _ h ↦ by
  simpa using congrArg Prod.snd h
@[simp, grind =] theorem kantorInl_eq_zero_iff {c : C} : kantorInl R C c = 0 ↔ c = 0 :=
  ⟨fun h ↦ by simpa using congrArg Prod.fst h, fun h ↦ by rw [h, map_zero]⟩
@[simp, grind =] theorem kantorBar_eq_zero_iff {c : C} : kantorBar R C c = 0 ↔ c = 0 :=
  ⟨fun h ↦ by simpa using congrArg Prod.snd h, fun h ↦ by rw [h, map_zero]⟩
end Inclusions

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]

/-- Kantor coalgebra comultiplication `Δ_J` on `J(C, d) = C × C`. -/
def kantorComul (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) : (C × C) →ₗ[R] (C × C) ⊗[R] (C × C) :=
  LinearMap.coprod
    ((TensorProduct.map (kantorInl R C) (kantorInl R C) +
      TensorProduct.map (kantorBar R C) (kantorBar R C ∘ₗ d) -
      TensorProduct.map (kantorBar R C ∘ₗ d) (kantorBar R C)) ∘ₗ Δ)
    ((TensorProduct.map (kantorBar R C) (kantorInl R C) +
      TensorProduct.map (kantorInl R C) (kantorBar R C)) ∘ₗ Δ)

theorem kantorComul_def (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) :
    kantorComul Δ d = LinearMap.coprod
      ((TensorProduct.map (kantorInl R C) (kantorInl R C) +
        TensorProduct.map (kantorBar R C) (kantorBar R C ∘ₗ d) -
        TensorProduct.map (kantorBar R C ∘ₗ d) (kantorBar R C)) ∘ₗ Δ)
      ((TensorProduct.map (kantorBar R C) (kantorInl R C) +
        TensorProduct.map (kantorInl R C) (kantorBar R C)) ∘ₗ Δ) := by rfl

@[simp, grind =] theorem kantorComul_inl (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) (c : C) :
    kantorComul Δ d (kantorInl R C c) =
      TensorProduct.map (kantorInl R C) (kantorInl R C) (Δ c) +
        TensorProduct.map (kantorBar R C) (kantorBar R C ∘ₗ d) (Δ c) -
        TensorProduct.map (kantorBar R C ∘ₗ d) (kantorBar R C) (Δ c) := by simp [kantorComul_def]
@[simp, grind =] theorem kantorComul_bar (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) (c : C) :
    kantorComul Δ d (kantorBar R C c) =
      TensorProduct.map (kantorBar R C) (kantorInl R C) (Δ c) +
        TensorProduct.map (kantorInl R C) (kantorBar R C) (Δ c) := by simp [kantorComul_def]
@[simp, grind =] theorem kantorComul_fst_zero (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) (c : C) :
    kantorComul Δ d (c, 0) =
      TensorProduct.map (kantorInl R C) (kantorInl R C) (Δ c) +
        TensorProduct.map (kantorBar R C) (kantorBar R C ∘ₗ d) (Δ c) -
        TensorProduct.map (kantorBar R C ∘ₗ d) (kantorBar R C) (Δ c) := by
  rw [← kantorInl_apply R C c, kantorComul_inl]
@[simp, grind =] theorem kantorComul_zero_snd (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) (c : C) :
    kantorComul Δ d (0, c) =
      TensorProduct.map (kantorBar R C) (kantorInl R C) (Δ c) +
        TensorProduct.map (kantorInl R C) (kantorBar R C) (Δ c) := by
  rw [← kantorBar_apply R C c, kantorComul_bar]

/-- Expansion of `kantorComul Δ d (kantorInl R C c)` when `Δ c = x ⊗ₜ y`. -/
theorem kantorComul_inl_of_eq_tmul {Δ : C →ₗ[R] C ⊗[R] C} (d : C →ₗ[R] C) {c x y : C}
    (h : Δ c = x ⊗ₜ[R] y) :
    kantorComul Δ d (kantorInl R C c) = kantorInl R C x ⊗ₜ[R] kantorInl R C y +
      kantorBar R C x ⊗ₜ[R] kantorBar R C (d y) - kantorBar R C (d x) ⊗ₜ[R] kantorBar R C y := by
  rw [kantorComul_inl, h]; simp
/-- Expansion of `kantorComul Δ d (kantorBar R C c)` when `Δ c = x ⊗ₜ y`. -/
theorem kantorComul_bar_of_eq_tmul {Δ : C →ₗ[R] C ⊗[R] C} (d : C →ₗ[R] C) {c x y : C}
    (h : Δ c = x ⊗ₜ[R] y) :
    kantorComul Δ d (kantorBar R C c) =
      kantorBar R C x ⊗ₜ[R] kantorInl R C y + kantorInl R C x ⊗ₜ[R] kantorBar R C y := by
  rw [kantorComul_bar, h]; simp

/-- `(C × C, Superalgebra.prodGrading R C C, kantorComul Δ d)` is a `ZMod 2`-graded
supercoalgebra. -/
theorem isSupercoalgebra_kantorComul (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) :
    IsSupercoalgebra (Superalgebra.prodGrading R C C) (kantorComul Δ d) := by
  intro k p hp
  have hinl := kantorInl_mem_prodGrading_zero (R := R) (C := C)
  have hbar := kantorBar_mem_prodGrading_one (R := R) (C := C)
  rcases Superalgebra.eq_zero_or_eq_one k with rfl | rfl
  · have hp0 : p = kantorInl R C p.1 :=
      Prod.ext (by simp) (by simpa using (Superalgebra.mem_prodGrading_zero_iff R C C).mp hp)
    rw [hp0, kantorComul_inl, zero_add, add_sub_assoc]
    exact Submodule.add_mem_sup (map_mem_map₂_mk hinl hinl (Δ p.1))
      (sub_mem (map_mem_map₂_mk hbar (fun y ↦ hbar (d y)) (Δ p.1))
        (map_mem_map₂_mk (fun x ↦ hbar (d x)) hbar (Δ p.1)))
  · have hp1 : p = kantorBar R C p.2 :=
      Prod.ext (by simpa using (Superalgebra.mem_prodGrading_one_iff R C C).mp hp) (by simp)
    rw [hp1, kantorComul_bar, show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
    exact Submodule.add_mem_sup (map_mem_map₂_mk hinl hbar (Δ p.2))
      (map_mem_map₂_mk hbar hinl (Δ p.2))

/-- Canonical `R`-linear equivalence `(J(C, d), Δ_J)* ≃ₗ[R] J(C*, d*)`. -/
def dualAlgebraKantorLinearEquiv (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) :
    DualAlgebra (kantorComul Δ d) ≃ₗ[R]
      Superalgebra.KantorDouble R (DualAlgebra Δ) (dualDeriv Δ d) where
  toFun φ := ⟨DualAlgebra.ofDual Δ (φ.toDual ∘ₗ kantorInl R C),
    DualAlgebra.ofDual Δ (φ.toDual ∘ₗ kantorBar R C)⟩
  invFun z := DualAlgebra.ofDual (kantorComul Δ d) (LinearMap.coprod z.even.toDual z.odd.toDual)
  left_inv φ := DualAlgebra.ext fun p ↦ by
    simp only [DualAlgebra.ofDual_apply, LinearMap.coprod_apply, DualAlgebra.toDual_ofDual,
      LinearMap.comp_apply, DualAlgebra.toDual_apply]
    rw [← map_add, kantorInl_add_kantorBar]
  right_inv _ := Superalgebra.KantorDouble.ext (DualAlgebra.ext fun _ ↦ by simp)
    (DualAlgebra.ext fun _ ↦ by simp)
  map_add' _ _ := Superalgebra.KantorDouble.ext (DualAlgebra.ext fun _ ↦ by simp)
    (DualAlgebra.ext fun _ ↦ by simp)
  map_smul' _ _ := Superalgebra.KantorDouble.ext (DualAlgebra.ext fun _ ↦ by simp)
    (DualAlgebra.ext fun _ ↦ by simp)

@[simp, grind =] theorem dualAlgebraKantorLinearEquiv_even (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C)
    (φ : DualAlgebra (kantorComul Δ d)) : (dualAlgebraKantorLinearEquiv Δ d φ).even =
      DualAlgebra.ofDual Δ (φ.toDual ∘ₗ kantorInl R C) := by rfl
@[simp, grind =] theorem dualAlgebraKantorLinearEquiv_odd (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C)
    (φ : DualAlgebra (kantorComul Δ d)) : (dualAlgebraKantorLinearEquiv Δ d φ).odd =
      DualAlgebra.ofDual Δ (φ.toDual ∘ₗ kantorBar R C) := by rfl
@[simp, grind =] theorem dualAlgebraKantorLinearEquiv_symm_apply (Δ : C →ₗ[R] C ⊗[R] C)
    (d : C →ₗ[R] C) (z : Superalgebra.KantorDouble R (DualAlgebra Δ) (dualDeriv Δ d)) :
    (dualAlgebraKantorLinearEquiv Δ d).symm z =
      DualAlgebra.ofDual (kantorComul Δ d) (LinearMap.coprod z.even.toDual z.odd.toDual) := by rfl

/-- `dualAlgebraKantorLinearEquiv Δ d` intertwines `dualGrading` with `KantorDouble.grading`. -/
theorem dualAlgebraKantorLinearEquiv_mem_grading_iff (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C)
    (i : ZMod 2) (φ : DualAlgebra (kantorComul Δ d)) :
    dualAlgebraKantorLinearEquiv Δ d φ ∈
      Superalgebra.KantorDouble.grading R (DualAlgebra Δ) (dualDeriv Δ d) i ↔
      φ ∈ dualGrading (kantorComul Δ d) (Superalgebra.prodGrading R C C) i := by
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · rw [Superalgebra.KantorDouble.mem_grading_zero_iff, mem_dualGrading_zero_iff,
      DualAlgebra.ext_iff]
    refine ⟨fun h p hp ↦ ?_, fun h c ↦ by simpa using h _ (kantorBar_mem_prodGrading_one c)⟩
    have hp1 : p = kantorBar R C p.2 :=
      Prod.ext (by simpa using (Superalgebra.mem_prodGrading_one_iff R C C).mp hp) (by simp)
    rw [hp1]; simpa using h p.2
  · rw [Superalgebra.KantorDouble.mem_grading_one_iff, mem_dualGrading_one_iff,
      DualAlgebra.ext_iff]
    refine ⟨fun h p hp ↦ ?_, fun h c ↦ by simpa using h _ (kantorInl_mem_prodGrading_zero c)⟩
    have hp0 : p = kantorInl R C p.1 :=
      Prod.ext (by simp) (by simpa using (Superalgebra.mem_prodGrading_zero_iff R C C).mp hp)
    rw [hp0]; simpa using h p.1

/-- Even-component multiplication formula for `dualAlgebraKantorLinearEquiv`. -/
theorem dualAlgebraKantorLinearEquiv_mul_even (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C)
    (φ ψ : DualAlgebra (kantorComul Δ d)) :
    (dualAlgebraKantorLinearEquiv Δ d (φ * ψ)).even =
      (dualAlgebraKantorLinearEquiv Δ d φ).even * (dualAlgebraKantorLinearEquiv Δ d ψ).even +
        ((dualAlgebraKantorLinearEquiv Δ d φ).odd *
          dualDeriv Δ d (dualAlgebraKantorLinearEquiv Δ d ψ).odd -
          dualDeriv Δ d (dualAlgebraKantorLinearEquiv Δ d φ).odd *
            (dualAlgebraKantorLinearEquiv Δ d ψ).odd) :=
  DualAlgebra.ext fun c ↦ by
    simp only [dualAlgebraKantorLinearEquiv_even, dualAlgebraKantorLinearEquiv_odd,
      DualAlgebra.ofDual_apply, LinearMap.comp_apply, DualAlgebra.toDual_apply,
      DualAlgebra.mul_apply, kantorComul_inl, map_sub, map_add, dualDistrib_map_apply,
      DualAlgebra.add_apply, DualAlgebra.sub_apply, DualAlgebra.toDual_ofDual, dualDeriv_toDual]
    rw [add_sub_assoc]; rfl

/-- Odd-component multiplication formula for `dualAlgebraKantorLinearEquiv`. -/
theorem dualAlgebraKantorLinearEquiv_mul_odd (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C)
    (φ ψ : DualAlgebra (kantorComul Δ d)) :
    (dualAlgebraKantorLinearEquiv Δ d (φ * ψ)).odd =
      (dualAlgebraKantorLinearEquiv Δ d φ).even * (dualAlgebraKantorLinearEquiv Δ d ψ).odd +
        (dualAlgebraKantorLinearEquiv Δ d φ).odd * (dualAlgebraKantorLinearEquiv Δ d ψ).even :=
  DualAlgebra.ext fun c ↦ by
    simp only [dualAlgebraKantorLinearEquiv_even, dualAlgebraKantorLinearEquiv_odd,
      DualAlgebra.ofDual_apply, LinearMap.comp_apply, DualAlgebra.toDual_apply,
      DualAlgebra.mul_apply, kantorComul_bar, map_add, dualDistrib_map_apply,
      DualAlgebra.add_apply, DualAlgebra.toDual_ofDual]
    exact add_comm _ _

/-- Exposed `NonUnitalCommRing` structure on `DualAlgebra Δ` (agreeing with
`IsCocommutative.nonUnitalCommRing ha hc` while extending `DualAlgebra.instNonUnitalNonAssocRing`
definitionally for `Superalgebra.KantorDouble`). -/
@[expose, instance_reducible] def dualAlgebraCommRing {Δ : C →ₗ[R] C ⊗[R] C}
    (ha : IsCoassociative Δ) (hc : IsCocommutative Δ) : NonUnitalCommRing (DualAlgebra Δ) :=
  { DualAlgebra.instNonUnitalNonAssocRing with
    mul_assoc := ha.mul_assoc, mul_comm := hc.mul_comm }

/-- Multiplicative compatibility of `dualAlgebraKantorLinearEquiv`. -/
theorem dualAlgebraKantorLinearEquiv_map_mul {Δ : C →ₗ[R] C ⊗[R] C} (d : C →ₗ[R] C)
    (ha : IsCoassociative Δ) (hc : IsCocommutative Δ) (φ ψ : DualAlgebra (kantorComul Δ d)) :
    let _ : NonUnitalCommRing (DualAlgebra Δ) := dualAlgebraCommRing ha hc
    dualAlgebraKantorLinearEquiv Δ d (φ * ψ) =
      dualAlgebraKantorLinearEquiv Δ d φ * dualAlgebraKantorLinearEquiv Δ d ψ := by
  let _ : NonUnitalCommRing (DualAlgebra Δ) := dualAlgebraCommRing ha hc
  exact Superalgebra.KantorDouble.ext (dualAlgebraKantorLinearEquiv_mul_even Δ d φ ψ)
    (dualAlgebraKantorLinearEquiv_mul_odd Δ d φ ψ)

/-- Bundled non-unital `R`-algebra isomorphism `(J(C, d), Δ_J)* ≃ₙₐ[R] J(C*, d*)`. -/
def dualAlgebraKantorEquiv {Δ : C →ₗ[R] C ⊗[R] C} (d : C →ₗ[R] C)
    (ha : IsCoassociative Δ) (hc : IsCocommutative Δ) :
    let _ : NonUnitalCommRing (DualAlgebra Δ) := dualAlgebraCommRing ha hc
    DualAlgebra (kantorComul Δ d) ≃ₙₐ[R]
      Superalgebra.KantorDouble R (DualAlgebra Δ) (dualDeriv Δ d) :=
  let _ : NonUnitalCommRing (DualAlgebra Δ) := dualAlgebraCommRing ha hc
  { dualAlgebraKantorLinearEquiv Δ d with
    map_mul' := dualAlgebraKantorLinearEquiv_map_mul d ha hc }

/-- If `(C, Δ, d)` is a coassociative, cocommutative differential coalgebra, then
`(C × C, kantorComul Δ d)` is a Jordan supercoalgebra and
`KantorDouble R (DualAlgebra Δ) (dualDeriv Δ d)` is a vector-type Jordan superalgebra. -/
theorem prop5_kantor_jordanSupercoalgebra {Δ : C →ₗ[R] C ⊗[R] C} {d : C →ₗ[R] C}
    (ha : IsCoassociative Δ) (hc : IsCocommutative Δ) (hd : IsCoderivation Δ d) :
    let _ : NonUnitalCommRing (DualAlgebra Δ) := dualAlgebraCommRing ha hc
    IsJordanSupercoalgebra (Superalgebra.prodGrading R C C) (kantorComul Δ d) ∧
      Superalgebra.IsJordanSuperalgebra
        (Superalgebra.KantorDouble.grading R (DualAlgebra Δ) (dualDeriv Δ d)) := by
  let _ : NonUnitalCommRing (DualAlgebra Δ) := dualAlgebraCommRing ha hc
  have hder : Superalgebra.IsNonUnitalDerivation (dualDeriv Δ d) :=
    Superalgebra.isNonUnitalDerivation_iff.mpr (cor1_dualAlgebra_diffAlgebra ha hc hd).2.2
  have hKD := Superalgebra.KantorDouble.isJordanSuperalgebra hder
  exact ⟨isJordanSupercoalgebra_iff.mpr <| (Superalgebra.isJordanSuperalgebra_iff_of_linearEquiv
    (dualAlgebraKantorLinearEquiv Δ d) (dualAlgebraKantorLinearEquiv_map_mul d ha hc)
    (dualAlgebraKantorLinearEquiv_mem_grading_iff Δ d)).mpr hKD, hKD⟩
end KantorConstruction

/-! ### 3. Example 7 and Theorem 5 -/
section Example7AndTheorem5

/-- Underlying `ZMod 2`-grading on `(Option ℕ →₀ R) × (Option ℕ →₀ R)`. -/
noncomputable def ex7Grading (R : Type*) [Semiring R] :
    ZMod 2 → Submodule R ((Option ℕ →₀ R) × (Option ℕ →₀ R)) :=
  Superalgebra.prodGrading R (Option ℕ →₀ R) (Option ℕ →₀ R)
theorem ex7Grading_def (R : Type*) [Semiring R] :
    ex7Grading R = Superalgebra.prodGrading R (Option ℕ →₀ R) (Option ℕ →₀ R) := by rfl
/-- Internal `ZMod 2` direct-sum decomposition for `ex7Grading R`. -/
noncomputable instance instDecompositionEx7Grading (R : Type*) [Semiring R] :
    DirectSum.Decomposition (ex7Grading R) := by rw [ex7Grading_def]; infer_instance

/-- Kantor comultiplication `Δ_J` on `(Option ℕ →₀ R) × (Option ℕ →₀ R)` induced by
`(ex1Comul R, ex1Coderiv R)`. -/
noncomputable def ex7Comul (R : Type*) [CommRing R] :
    ((Option ℕ →₀ R) × (Option ℕ →₀ R)) →ₗ[R]
      ((Option ℕ →₀ R) × (Option ℕ →₀ R)) ⊗[R] ((Option ℕ →₀ R) × (Option ℕ →₀ R)) :=
  kantorComul (ex1Comul R) (ex1Coderiv R)
theorem ex7Comul_def (R : Type*) [CommRing R] :
    ex7Comul R = kantorComul (ex1Comul R) (ex1Coderiv R) := by rfl

/-- Even basis vector `e = (ex1E R, 0)` in `(Option ℕ →₀ R) × (Option ℕ →₀ R)`. -/
noncomputable def ex7E (R : Type*) [Semiring R] : (Option ℕ →₀ R) × (Option ℕ →₀ R) :=
  kantorInl R (Option ℕ →₀ R) (ex1E R)
theorem ex7E_def (R : Type*) [Semiring R] : ex7E R = kantorInl R (Option ℕ →₀ R) (ex1E R) := by rfl
/-- Even basis vector `f_{i+1} = (ex1F R i, 0)` (0-indexed by `i : ℕ`). -/
noncomputable def ex7F (R : Type*) [Semiring R] (i : ℕ) : (Option ℕ →₀ R) × (Option ℕ →₀ R) :=
  kantorInl R (Option ℕ →₀ R) (ex1F R i)
theorem ex7F_def (R : Type*) [Semiring R] (i : ℕ) :
    ex7F R i = kantorInl R (Option ℕ →₀ R) (ex1F R i) := by rfl
/-- Odd basis vector `ē = (0, ex1E R)` in `(Option ℕ →₀ R) × (Option ℕ →₀ R)`. -/
noncomputable def ex7BarE (R : Type*) [Semiring R] : (Option ℕ →₀ R) × (Option ℕ →₀ R) :=
  kantorBar R (Option ℕ →₀ R) (ex1E R)
theorem ex7BarE_def (R : Type*) [Semiring R] :
    ex7BarE R = kantorBar R (Option ℕ →₀ R) (ex1E R) := by rfl
/-- Odd basis vector `f̄_{i+1} = (0, ex1F R i)` (0-indexed by `i : ℕ`). -/
noncomputable def ex7BarF (R : Type*) [Semiring R] (i : ℕ) : (Option ℕ →₀ R) × (Option ℕ →₀ R) :=
  kantorBar R (Option ℕ →₀ R) (ex1F R i)
theorem ex7BarF_def (R : Type*) [Semiring R] (i : ℕ) :
    ex7BarF R i = kantorBar R (Option ℕ →₀ R) (ex1F R i) := by rfl

/-- `ex7E R` lies in the even component `ex7Grading R 0`. -/
theorem ex7E_mem_zero (R : Type*) [Semiring R] : ex7E R ∈ ex7Grading R 0 := by
  rw [ex7Grading_def, ex7E_def]; exact kantorInl_mem_prodGrading_zero _
/-- Each `ex7F R i` lies in the even component `ex7Grading R 0`. -/
theorem ex7F_mem_zero (R : Type*) [Semiring R] (i : ℕ) : ex7F R i ∈ ex7Grading R 0 := by
  rw [ex7Grading_def, ex7F_def]; exact kantorInl_mem_prodGrading_zero _
/-- `ex7BarE R` lies in the odd component `ex7Grading R 1`. -/
theorem ex7BarE_mem_one (R : Type*) [Semiring R] : ex7BarE R ∈ ex7Grading R 1 := by
  rw [ex7Grading_def, ex7BarE_def]; exact kantorBar_mem_prodGrading_one _
/-- Each `ex7BarF R i` lies in the odd component `ex7Grading R 1`. -/
theorem ex7BarF_mem_one (R : Type*) [Semiring R] (i : ℕ) : ex7BarF R i ∈ ex7Grading R 1 := by
  rw [ex7Grading_def, ex7BarF_def]; exact kantorBar_mem_prodGrading_one _

/-- Explicit coproduct formula `Δ_J(e) = e ⊗ e` for `ex7Comul R`. -/
@[simp, grind =] theorem ex7Comul_e (R : Type*) [CommRing R] :
    ex7Comul R (ex7E R) = ex7E R ⊗ₜ[R] ex7E R := by
  rw [ex7Comul_def, ex7E_def, kantorComul_inl_of_eq_tmul (ex1Coderiv R) (ex1Comul_e R),
    ex1Coderiv_e, map_zero, tmul_zero, zero_tmul]; abel

/-- Explicit coproduct formula `Δ_J(f_i) = e ⊗ f_i + f_i ⊗ e + ē ⊗ f̄_{i+1} - f̄_{i+1} ⊗ ē` for
`ex7Comul R`. -/
@[simp, grind =] theorem ex7Comul_f (R : Type*) [CommRing R] (i : ℕ) :
    ex7Comul R (ex7F R i) = ex7E R ⊗ₜ[R] ex7F R i + ex7F R i ⊗ₜ[R] ex7E R +
      ex7BarE R ⊗ₜ[R] ex7BarF R (i + 1) - ex7BarF R (i + 1) ⊗ₜ[R] ex7BarE R := by
  rw [ex7Comul_def, ex7F_def, kantorComul_inl, ex1Comul_f]
  simp only [map_add, TensorProduct.map_tmul, LinearMap.comp_apply, ex1Coderiv_e, ex1Coderiv_f,
    map_zero, tmul_zero, zero_tmul, ← ex7E_def, ← ex7F_def, ← ex7BarE_def, ← ex7BarF_def]; abel

/-- Explicit coproduct formula `Δ_J(ē) = e ⊗ ē + ē ⊗ e` for `ex7Comul R`. -/
@[simp, grind =] theorem ex7Comul_barE (R : Type*) [CommRing R] :
    ex7Comul R (ex7BarE R) = ex7E R ⊗ₜ[R] ex7BarE R + ex7BarE R ⊗ₜ[R] ex7E R := by
  rw [ex7Comul_def, ex7BarE_def, kantorComul_bar_of_eq_tmul (ex1Coderiv R) (ex1Comul_e R),
    ← ex7E_def, ← ex7BarE_def, add_comm]

/-- Explicit coproduct formula `Δ_J(f̄_i) = e ⊗ f̄_i + f̄_i ⊗ e + ē ⊗ f_i + f_i ⊗ ē` for
`ex7Comul R`. -/
@[simp, grind =] theorem ex7Comul_barF (R : Type*) [CommRing R] (i : ℕ) :
    ex7Comul R (ex7BarF R i) = ex7E R ⊗ₜ[R] ex7BarF R i + ex7BarF R i ⊗ₜ[R] ex7E R +
      ex7BarE R ⊗ₜ[R] ex7F R i + ex7F R i ⊗ₜ[R] ex7BarE R := by
  rw [ex7Comul_def, ex7BarF_def, kantorComul_bar, ex1Comul_f]
  simp only [map_add, TensorProduct.map_tmul, ← ex7E_def, ← ex7F_def, ← ex7BarE_def, ← ex7BarF_def]
  abel

/-- `((Option ℕ →₀ R) × (Option ℕ →₀ R), ex7Grading R, ex7Comul R)` is a Jordan supercoalgebra. -/
theorem ex7_isJordanSupercoalgebra (R : Type*) [CommRing R] :
    IsJordanSupercoalgebra (ex7Grading R) (ex7Comul R) := by
  obtain ⟨ha, hc, hd⟩ := lemma3_ex1_diffCoalgebra R
  rw [ex7Grading_def, ex7Comul_def]; exact (prop5_kantor_jordanSupercoalgebra ha hc hd).1

private def fourTuple {α : Type*} (u₀ u₁ u₂ u₃ : α) : Bool × Bool → α
  | (false, false) => u₀ | (false, true) => u₁ | (true, false) => u₂ | (true, true) => u₃

private lemma sum_fourTuple {M : Type*} [AddCommGroup M] (f : Bool × Bool → M) :
    (∑ k : Bool × Bool, f k) =
      f (false, false) + f (false, true) + f (true, false) + f (true, true) := by
  rw [Fintype.sum_prod_type]; simp only [Fintype.univ_bool, Finset.sum_insert,
    Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_singleton]; abel

private lemma four_right_mem_of_isSubcoalgebra {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {Δ : V →ₗ[F] V ⊗[F] V} {B : Submodule F V} (hB : IsSubcoalgebra Δ B)
    {b u₀ u₁ u₂ u₃ : V} (v₀ v₁ v₂ v₃ : V) (hb : b ∈ B)
    (hli : LinearIndependent F (fourTuple u₀ u₁ u₂ u₃))
    (hΔ : Δ b = u₀ ⊗ₜ[F] v₀ + u₁ ⊗ₜ[F] v₁ + u₂ ⊗ₜ[F] v₂ + u₃ ⊗ₜ[F] v₃) :
    v₀ ∈ B ∧ v₁ ∈ B ∧ v₂ ∈ B ∧ v₃ ∈ B := by
  have hmem : (∑ k : Bool × Bool, fourTuple u₀ u₁ u₂ u₃ k ⊗ₜ[F] fourTuple v₀ v₁ v₂ v₃ k) ∈
      LinearMap.range (TensorProduct.map B.subtype B.subtype) := by
    rw [sum_fourTuple]; dsimp [fourTuple]; rw [← hΔ]; exact (isSubcoalgebra_iff Δ B).mp hB b hb
  have hr := lemma2_right_mem hli hmem
  exact ⟨hr (false, false), hr (false, true), hr (true, false), hr (true, true)⟩

private lemma linearIndependent_ex7_four_f {F : Type*} [Field F] (i j : ℕ) :
    LinearIndependent F (fourTuple (ex7E F) (ex7F F i) (ex7BarE F) (ex7BarF F j)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg ⟨b₁, b₂⟩
  rw [sum_fourTuple] at hg; dsimp [fourTuple] at hg; cases b₁ <;> cases b₂
  · simpa [ex7E_def, ex7F_def, ex7BarE_def, ex7BarF_def, ex1E_def, ex1F_def] using
      congrArg (fun p : (Option ℕ →₀ F) × (Option ℕ →₀ F) ↦ p.1 none) hg
  · simpa [ex7E_def, ex7F_def, ex7BarE_def, ex7BarF_def, ex1E_def, ex1F_def] using
      congrArg (fun p : (Option ℕ →₀ F) × (Option ℕ →₀ F) ↦ p.1 (some i)) hg
  · simpa [ex7E_def, ex7F_def, ex7BarE_def, ex7BarF_def, ex1E_def, ex1F_def] using
      congrArg (fun p : (Option ℕ →₀ F) × (Option ℕ →₀ F) ↦ p.2 none) hg
  · simpa [ex7E_def, ex7F_def, ex7BarE_def, ex7BarF_def, ex1E_def, ex1F_def] using
      congrArg (fun p : (Option ℕ →₀ F) × (Option ℕ →₀ F) ↦ p.2 (some j)) hg

private lemma linearIndependent_ex7_four_bar {F : Type*} [Field F] (i : ℕ) :
    LinearIndependent F (fourTuple (ex7E F) (ex7BarF F i) (ex7BarE F) (ex7F F i)) := by
  have heq : fourTuple (ex7E F) (ex7BarF F i) (ex7BarE F) (ex7F F i) =
      fourTuple (ex7E F) (ex7F F i) (ex7BarE F) (ex7BarF F i) ∘
        Equiv.swap (false, true) (true, true) := by
    funext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> rfl
  rw [heq]; exact (linearIndependent_ex7_four_f i i).comp _ (Equiv.injective _)

private lemma ex7_step_bar {F : Type*} [Field F]
    {B : Submodule F ((Option ℕ →₀ F) × (Option ℕ →₀ F))}
    (hB : IsSubcoalgebra (ex7Comul F) B) {i : ℕ} (hbi : ex7BarF F i ∈ B) :
    ex7E F ∈ B ∧ ex7BarE F ∈ B ∧ ex7F F i ∈ B := by
  obtain ⟨_, h1, h2, h3⟩ := four_right_mem_of_isSubcoalgebra hB
    (ex7BarF F i) (ex7E F) (ex7F F i) (ex7BarE F) hbi
    (linearIndependent_ex7_four_bar i) (ex7Comul_barF F i)
  exact ⟨h1, h3, h2⟩

private lemma ex7_step_f {F : Type*} [Field F]
    {B : Submodule F ((Option ℕ →₀ F) × (Option ℕ →₀ F))}
    (hB : IsSubcoalgebra (ex7Comul F) B) {i : ℕ} (hfi : ex7F F i ∈ B) :
    ex7BarF F (i + 1) ∈ B := by
  have hΔ : ex7Comul F (ex7F F i) = ex7E F ⊗ₜ[F] ex7F F i + ex7F F i ⊗ₜ[F] ex7E F +
      ex7BarE F ⊗ₜ[F] ex7BarF F (i + 1) + ex7BarF F (i + 1) ⊗ₜ[F] (-ex7BarE F) := by
    rw [ex7Comul_f, sub_eq_add_neg, tmul_neg]
  exact (four_right_mem_of_isSubcoalgebra hB (ex7F F i) (ex7E F) (ex7BarF F (i + 1)) (-ex7BarE F)
    hfi (linearIndependent_ex7_four_f i (i + 1)) hΔ).2.2.1

private lemma map_finsupp_mem {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {B : Submodule F V} (ι : (Option ℕ →₀ F) →ₗ[F] V)
    (hnone : ι (ex1E F) ∈ B) (hsome : ∀ i, ι (ex1F F i) ∈ B) (u : Option ℕ →₀ F) : ι u ∈ B := by
  refine Finsupp.induction_linear u (by rw [map_zero]; exact B.zero_mem)
    (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact B.add_mem h₁ h₂) fun o r ↦ ?_
  rw [show Finsupp.single o r = r • Finsupp.single o (1 : F) by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one], LinearMap.map_smul]
  refine B.smul_mem r ?_; cases o with
  | none => rw [← ex1E_def]; exact hnone
  | some i => rw [← ex1F_def]; exact hsome i

private lemma ex7_submodule_eq_top {F : Type*} [Field F]
    {B : Submodule F ((Option ℕ →₀ F) × (Option ℕ →₀ F))}
    (hB : IsSubcoalgebra (ex7Comul F) B) (hbar0 : ex7BarF F 0 ∈ B) : B = ⊤ := by
  have hbar (i : ℕ) : ex7BarF F i ∈ B := by
    induction i with
    | zero => exact hbar0
    | succ i ih => exact ex7_step_f hB (ex7_step_bar hB ih).2.2
  rw [eq_top_iff]; intro p _; rw [← kantorInl_add_kantorBar (R := F) p]
  exact B.add_mem
    (map_finsupp_mem _ (by rw [← ex7E_def]; exact (ex7_step_bar hB hbar0).1)
      (fun i ↦ by rw [← ex7F_def]; exact (ex7_step_bar hB (hbar i)).2.2) p.1)
    (map_finsupp_mem _ (by rw [← ex7BarE_def]; exact (ex7_step_bar hB hbar0).2.1)
      (fun i ↦ by rw [← ex7BarF_def]; exact hbar i) p.2)

/-- Over any field `F`, the subcoalgebra of `((Option ℕ →₀ F) × (Option ℕ →₀ F), ex7Comul F)`
generated by `f̄_1` (`ex7BarF F 0`) is `⊤`. -/
theorem ex7_subcoalgebraGenerated_barF0_eq_top (F : Type*) [Field F] :
    subcoalgebraGenerated (ex7Comul F) {ex7BarF F 0} = ⊤ :=
  ex7_submodule_eq_top (isSubcoalgebra_subcoalgebraGenerated (ex7Comul F) {ex7BarF F 0})
    (subset_subcoalgebraGenerated (ex7Comul F) {ex7BarF F 0} rfl)

/-- Over any field `F`, `((Option ℕ →₀ F) × (Option ℕ →₀ F), ex7Comul F)` is not locally finite. -/
theorem ex7_not_isLocallyFinite (F : Type*) [Field F] : ¬ IsLocallyFinite (ex7Comul F) := by
  intro hlf
  have hfin := (isLocallyFinite_iff (ex7Comul F)).mp hlf {ex7BarF F 0} (Set.finite_singleton _)
  rw [ex7_subcoalgebraGenerated_barF0_eq_top F] at hfin
  have _ : Module.Finite F ((Option ℕ →₀ F) × (Option ℕ →₀ F)) :=
    Module.Finite.equiv (Submodule.topEquiv :
      (⊤ : Submodule F ((Option ℕ →₀ F) × (Option ℕ →₀ F))) ≃ₗ[F]
        (Option ℕ →₀ F) × (Option ℕ →₀ F))
  exact ex1Space_not_moduleFinite F
    (Module.Finite.of_injective (kantorInl F (Option ℕ →₀ F)) kantorInl_injective)

/-- Even-even commutativity `x * y = y * x` in `DualAlgebra (ex7Comul R)`. -/
theorem ex7_even_mul_even_comm {R : Type*} [CommRing R]
    {x y : DualAlgebra (ex7Comul R)} (hx : x ∈ dualGrading (ex7Comul R) (ex7Grading R) 0)
    (hy : y ∈ dualGrading (ex7Comul R) (ex7Grading R) 0) : x * y = y * x := by
  revert x y; rw [ex7Comul_def, ex7Grading_def]; intro x y hx hy
  obtain ⟨_, hc, _⟩ := lemma3_ex1_diffCoalgebra R
  let e := dualAlgebraKantorLinearEquiv (ex1Comul R) (ex1Coderiv R)
  have hxo : (e x).odd = 0 := Superalgebra.KantorDouble.mem_grading_zero_iff.mp
    ((dualAlgebraKantorLinearEquiv_mem_grading_iff _ _ 0 x).mpr hx)
  have hyo : (e y).odd = 0 := Superalgebra.KantorDouble.mem_grading_zero_iff.mp
    ((dualAlgebraKantorLinearEquiv_mem_grading_iff _ _ 0 y).mpr hy)
  apply e.injective; refine Superalgebra.KantorDouble.ext ?_ ?_ <;> dsimp only [e] at hxo hyo ⊢
  · rw [dualAlgebraKantorLinearEquiv_mul_even, dualAlgebraKantorLinearEquiv_mul_even, hxo, hyo]
    simp [hc.mul_comm]
  · rw [dualAlgebraKantorLinearEquiv_mul_odd, dualAlgebraKantorLinearEquiv_mul_odd, hxo, hyo]; simp

/-- Even-odd commutativity `x * z = z * x` in `DualAlgebra (ex7Comul R)`. -/
theorem ex7_even_mul_odd_comm {R : Type*} [CommRing R]
    {x z : DualAlgebra (ex7Comul R)} (hx : x ∈ dualGrading (ex7Comul R) (ex7Grading R) 0)
    (hz : z ∈ dualGrading (ex7Comul R) (ex7Grading R) 1) : x * z = z * x := by
  revert x z; rw [ex7Comul_def, ex7Grading_def]; intro x z hx hz
  obtain ⟨_, hc, _⟩ := lemma3_ex1_diffCoalgebra R
  let e := dualAlgebraKantorLinearEquiv (ex1Comul R) (ex1Coderiv R)
  have hxo : (e x).odd = 0 := Superalgebra.KantorDouble.mem_grading_zero_iff.mp
    ((dualAlgebraKantorLinearEquiv_mem_grading_iff _ _ 0 x).mpr hx)
  have hze : (e z).even = 0 := Superalgebra.KantorDouble.mem_grading_one_iff.mp
    ((dualAlgebraKantorLinearEquiv_mem_grading_iff _ _ 1 z).mpr hz)
  apply e.injective; refine Superalgebra.KantorDouble.ext ?_ ?_ <;> dsimp only [e] at hxo hze ⊢
  · rw [dualAlgebraKantorLinearEquiv_mul_even, dualAlgebraKantorLinearEquiv_mul_even, hxo, hze]
    simp
  · rw [dualAlgebraKantorLinearEquiv_mul_odd, dualAlgebraKantorLinearEquiv_mul_odd, hxo, hze]
    simp [hc.mul_comm]

/-- Odd degree-4 nilpotency `(z₁ * z₂) * (z₃ * z₄) = 0` in `DualAlgebra (ex7Comul R)`, deduced
from `(d*(C*))^2 = 0` (`ex1_dualDeriv_mul_dualDeriv_eq_zero`). -/
theorem ex7_odd_mul4_eq_zero {R : Type*} [CommRing R]
    {z₁ z₂ z₃ z₄ : DualAlgebra (ex7Comul R)}
    (hz₁ : z₁ ∈ dualGrading (ex7Comul R) (ex7Grading R) 1)
    (hz₂ : z₂ ∈ dualGrading (ex7Comul R) (ex7Grading R) 1)
    (hz₃ : z₃ ∈ dualGrading (ex7Comul R) (ex7Grading R) 1)
    (hz₄ : z₄ ∈ dualGrading (ex7Comul R) (ex7Grading R) 1) :
    (z₁ * z₂) * (z₃ * z₄) = 0 := by
  revert z₁ z₂ z₃ z₄; rw [ex7Comul_def, ex7Grading_def]; intro z₁ z₂ z₃ z₄ hz₁ hz₂ hz₃ hz₄
  obtain ⟨ha, hc, _⟩ := lemma3_ex1_diffCoalgebra R
  let _ : NonUnitalCommRing (DualAlgebra (ex1Comul R)) := dualAlgebraCommRing ha hc
  let e := dualAlgebraKantorLinearEquiv (ex1Comul R) (ex1Coderiv R)
  let D := dualDeriv (ex1Comul R) (ex1Coderiv R)
  have he {z} (hz : z ∈ dualGrading (kantorComul (ex1Comul R) (ex1Coderiv R))
      (Superalgebra.prodGrading R (Ex1Space R) (Ex1Space R)) 1) : (e z).even = 0 :=
    Superalgebra.KantorDouble.mem_grading_one_iff.mp
      ((dualAlgebraKantorLinearEquiv_mem_grading_iff _ _ 1 z).mpr hz)
  have h1 := he hz₁; have h2 := he hz₂; have h3 := he hz₃; have h4 := he hz₄
  have hmul_term (p q r s : DualAlgebra (ex1Comul R)) : (p * D q) * (r * D s) = 0 := by
    rw [show (p * D q) * (r * D s) = (p * r) * (D q * D s) by
      rw [mul_assoc, ← mul_assoc (D q), mul_comm (D q) r, mul_assoc r, ← mul_assoc],
      ex1_dualDeriv_mul_dualDeriv_eq_zero, mul_zero]
  apply e.injective; rw [map_zero]
  refine Superalgebra.KantorDouble.ext ?_ ?_ <;> dsimp only [e] at h1 h2 h3 h4 ⊢
  · rw [dualAlgebraKantorLinearEquiv_mul_even, dualAlgebraKantorLinearEquiv_mul_even,
      dualAlgebraKantorLinearEquiv_mul_even, dualAlgebraKantorLinearEquiv_mul_odd,
      dualAlgebraKantorLinearEquiv_mul_odd, h1, h2, h3, h4]
    simp only [zero_mul, mul_zero, add_zero, zero_add, map_zero, sub_self,
      Superalgebra.KantorDouble.zero_even]
    change (_ * D _ - D _ * _) * (_ * D _ - D _ * _) = 0
    rw [mul_comm (D _) ((dualAlgebraKantorLinearEquiv _ _ z₂).odd),
      mul_comm (D _) ((dualAlgebraKantorLinearEquiv _ _ z₄).odd),
      sub_mul, mul_sub, mul_sub, hmul_term, hmul_term, hmul_term, hmul_term, sub_zero, sub_zero]
  · rw [dualAlgebraKantorLinearEquiv_mul_odd, dualAlgebraKantorLinearEquiv_mul_odd,
      dualAlgebraKantorLinearEquiv_mul_odd, h1, h2, h3, h4]; simp

/-- Over any field `F`, the Kantor Jordan supercoalgebra
`((Option ℕ →₀ F) × (Option ℕ →₀ F), ex7Grading F, ex7Comul F)` is not locally finite, and its
dual Jordan superalgebra satisfies `x * y = y * x`, `x * z = z * x`, and
`(z₁ * z₂) * (z₃ * z₄) = 0` for all even `x, y` and odd `z, z₁, z₂, z₃, z₄`. -/
theorem thm5_ex7_jordanSupercoalgebra (F : Type*) [Field F] :
    IsJordanSupercoalgebra (ex7Grading F) (ex7Comul F) ∧
      ¬ IsLocallyFinite (ex7Comul F) ∧
      (∀ x ∈ dualGrading (ex7Comul F) (ex7Grading F) 0,
        ∀ y ∈ dualGrading (ex7Comul F) (ex7Grading F) 0, x * y = y * x) ∧
      (∀ x ∈ dualGrading (ex7Comul F) (ex7Grading F) 0,
        ∀ z ∈ dualGrading (ex7Comul F) (ex7Grading F) 1, x * z = z * x) ∧
      (∀ z₁ ∈ dualGrading (ex7Comul F) (ex7Grading F) 1,
        ∀ z₂ ∈ dualGrading (ex7Comul F) (ex7Grading F) 1,
        ∀ z₃ ∈ dualGrading (ex7Comul F) (ex7Grading F) 1,
        ∀ z₄ ∈ dualGrading (ex7Comul F) (ex7Grading F) 1,
        (z₁ * z₂) * (z₃ * z₄) = 0) :=
  ⟨ex7_isJordanSupercoalgebra F, ex7_not_isLocallyFinite F,
    fun _ hx _ hy ↦ ex7_even_mul_even_comm hx hy,
    fun _ hx _ hz ↦ ex7_even_mul_odd_comm hx hz,
    fun _ hz₁ _ hz₂ _ hz₃ _ hz₄ ↦ ex7_odd_mul4_eq_zero hz₁ hz₂ hz₃ hz₄⟩

end Example7AndTheorem5
end Papers.arxiv_2111_13765
