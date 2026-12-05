module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandr A. Pypka, "Relationships between the generalized central series of Leibniz algebras",
arXiv:2105.02610 (2021-05-06), https://arxiv.org/abs/2105.02610. Original paper copyright (c)
2021 Aleksandr A. Pypka, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_02610.TheoremB

/-!
# Infinite-Dimensional Outer-Derivation Witness for Theorems A and B

Concrete infinite-dimensional non-Lie left Leibniz `ℚ`-algebra witness accompanying Aleksandr A.
Pypka, *Relationships between the generalized central series of Leibniz algebras*
(`main.tex`, Sections 2–3; `arXiv:2105.02610v1` dated
`2021-05-06`).

`Papers.arxiv_2105_02610.InfiniteOuterHypercenterWitness` is
`CyclicLeibniz ℚ × CyclicLeibniz ℚ × (ℕ →₀ ℚ)` equipped with a 1-dimensional outer scaling
derivation extension `D = Ad^l ⊕ ℚ · outerScale` (`k = 1`), simultaneously satisfying all
hypotheses of `Papers.arxiv_2105_02610.theoremA` (`t_A = 3`, `dim [L, D] = 3 ≤ 12`) and
`Papers.arxiv_2105_02610.theoremB_explicit` (`m = 2`, infinite-dimensional `upperDHypercenter`,
`t = 2`, and nontrivial `γ_3(L, D)` of dimension `2 ≤ Papers.arxiv_2105_02610.baerBound 1 2 2`).

## Main declarations

- `Papers.arxiv_2105_02610.InfiniteOuterHypercenterWitness`,
  `Papers.arxiv_2105_02610.InfiniteOuterHypercenterWitness.outerScale`,
  `Papers.arxiv_2105_02610.InfiniteOuterHypercenterWitness.adPlusScale`,
  `Papers.arxiv_2105_02610.InfiniteOuterHypercenterWitness.theoremA_and_theoremB_nonvacuity`:
  infinite-dimensional non-Lie witness with outer derivation (`k = 1`), `m = 2`,
  infinite-dimensional `upperDHypercenter`, and `dim γ_3(L, D) = 2`.

## Source correspondence

- `main.tex`, Section 1 (lines 73, 85), Section 2 (lines 88–155),
  and Section 3 (lines 180–208):
  `Papers.arxiv_2105_02610.InfiniteOuterHypercenterWitness.theoremA_and_theoremB_nonvacuity`.
-/

public section

namespace Papers.arxiv_2105_02610

open LeftLeibnizAlgebra LeftLeibnizDerivation

private theorem cyclicLeibniz_zero_snd {R : Type*} [CommRing R] :
    (0 : CyclicLeibniz R).2 = 0 := rfl

/-- Infinite-dimensional non-Lie left Leibniz `ℚ`-algebra
`CyclicLeibniz ℚ × CyclicLeibniz ℚ × (ℕ →₀ ℚ)` with product bracket on the two `CyclicLeibniz ℚ`
factors and trivial bracket on the `ℕ →₀ ℚ` factor. -/
@[expose] def InfiniteOuterHypercenterWitness : Type :=
  CyclicLeibniz ℚ × CyclicLeibniz ℚ × (ℕ →₀ ℚ)

namespace InfiniteOuterHypercenterWitness

noncomputable section

/-- Triple constructor `(x₁, x₂, f)` on `InfiniteOuterHypercenterWitness`. -/
@[expose] def mk (x₁ x₂ : CyclicLeibniz ℚ) (f : ℕ →₀ ℚ) :
    InfiniteOuterHypercenterWitness := (x₁, x₂, f)

@[simp] theorem fst_mk (x₁ x₂ : CyclicLeibniz ℚ) (f : ℕ →₀ ℚ) : (mk x₁ x₂ f).1 = x₁ := rfl
@[simp] theorem snd_fst_mk (x₁ x₂ : CyclicLeibniz ℚ) (f : ℕ →₀ ℚ) : (mk x₁ x₂ f).2.1 = x₂ := rfl
@[simp] theorem snd_snd_mk (x₁ x₂ : CyclicLeibniz ℚ) (f : ℕ →₀ ℚ) : (mk x₁ x₂ f).2.2 = f := rfl

@[ext] theorem ext {u v : InfiniteOuterHypercenterWitness}
    (h₁ : u.1 = v.1) (h₂ : u.2.1 = v.2.1) (h₃ : u.2.2 = v.2.2) : u = v :=
  Prod.ext h₁ (Prod.ext h₂ h₃)

/-- Additive commutative group structure on `InfiniteOuterHypercenterWitness`. -/
instance instAddCommGroup : AddCommGroup InfiniteOuterHypercenterWitness :=
  inferInstanceAs (AddCommGroup (CyclicLeibniz ℚ × CyclicLeibniz ℚ × (ℕ →₀ ℚ)))

/-- `ℚ`-module structure on `InfiniteOuterHypercenterWitness`. -/
instance instModule : Module ℚ InfiniteOuterHypercenterWitness :=
  inferInstanceAs (Module ℚ (CyclicLeibniz ℚ × CyclicLeibniz ℚ × (ℕ →₀ ℚ)))

/-- Componentwise bracket `(⁅u.1, v.1⁆, ⁅u.2.1, v.2.1⁆, 0)` on `InfiniteOuterHypercenterWitness`. -/
instance instBracket :
    Bracket InfiniteOuterHypercenterWitness InfiniteOuterHypercenterWitness where
  bracket u v := (⁅u.1, v.1⁆, ⁅u.2.1, v.2.1⁆, 0)

@[simp] theorem zero_fst : (0 : InfiniteOuterHypercenterWitness).1 = 0 := rfl
@[simp] theorem zero_snd_fst : (0 : InfiniteOuterHypercenterWitness).2.1 = 0 := rfl
@[simp] theorem zero_snd_snd : (0 : InfiniteOuterHypercenterWitness).2.2 = 0 := rfl
@[simp] theorem add_fst (u v : InfiniteOuterHypercenterWitness) : (u + v).1 = u.1 + v.1 := rfl
@[simp] theorem add_snd_fst (u v : InfiniteOuterHypercenterWitness) :
    (u + v).2.1 = u.2.1 + v.2.1 := rfl
@[simp] theorem add_snd_snd (u v : InfiniteOuterHypercenterWitness) :
    (u + v).2.2 = u.2.2 + v.2.2 := rfl
@[simp] theorem smul_fst (r : ℚ) (u : InfiniteOuterHypercenterWitness) :
    (r • u).1 = r • u.1 := rfl
@[simp] theorem smul_snd_fst (r : ℚ) (u : InfiniteOuterHypercenterWitness) :
    (r • u).2.1 = r • u.2.1 := rfl
@[simp] theorem smul_snd_snd (r : ℚ) (u : InfiniteOuterHypercenterWitness) :
    (r • u).2.2 = r • u.2.2 := rfl
@[simp] theorem fst_lie (u v : InfiniteOuterHypercenterWitness) :
    (⁅u, v⁆ : InfiniteOuterHypercenterWitness).1 = ⁅u.1, v.1⁆ := rfl
@[simp] theorem snd_fst_lie (u v : InfiniteOuterHypercenterWitness) :
    (⁅u, v⁆ : InfiniteOuterHypercenterWitness).2.1 = ⁅u.2.1, v.2.1⁆ := rfl
@[simp] theorem snd_snd_lie (u v : InfiniteOuterHypercenterWitness) :
    (⁅u, v⁆ : InfiniteOuterHypercenterWitness).2.2 = 0 := rfl
@[simp] theorem mk_lie_mk (x₁ x₂ y₁ y₂ : CyclicLeibniz ℚ) (f g : ℕ →₀ ℚ) :
    ⁅mk x₁ x₂ f, mk y₁ y₂ g⁆ = mk ⁅x₁, y₁⁆ ⁅x₂, y₂⁆ 0 := rfl

/-- `LeftLeibnizRing` instance on `InfiniteOuterHypercenterWitness`. -/
instance instLeftLeibnizRing : LeftLeibnizRing InfiniteOuterHypercenterWitness where
  add_lie _ _ _ := ext (LeftLeibnizRing.add_lie _ _ _) (LeftLeibnizRing.add_lie _ _ _)
    (add_zero 0).symm
  lie_add _ _ _ := ext (LeftLeibnizRing.lie_add _ _ _) (LeftLeibnizRing.lie_add _ _ _)
    (add_zero 0).symm
  leibniz_lie _ _ _ := ext (leibniz_lie _ _ _) (leibniz_lie _ _ _) (add_zero 0).symm

/-- `LeftLeibnizAlgebra ℚ` instance on `InfiniteOuterHypercenterWitness`. -/
instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra ℚ InfiniteOuterHypercenterWitness where
  smul_lie r _ _ := ext (LeftLeibnizAlgebra.smul_lie r _ _) (LeftLeibnizAlgebra.smul_lie r _ _)
    (smul_zero r).symm
  lie_smul r _ _ := ext (LeftLeibnizAlgebra.lie_smul r _ _) (LeftLeibnizAlgebra.lie_smul r _ _)
    (smul_zero r).symm

/-- `InfiniteOuterHypercenterWitness` is infinite-dimensional over `ℚ`. -/
theorem not_finiteDimensional : ¬ FiniteDimensional ℚ InfiniteOuterHypercenterWitness := by
  intro hFin
  let emb : (ℕ →₀ ℚ) →ₗ[ℚ] InfiniteOuterHypercenterWitness :=
    { toFun := fun f ↦ mk 0 0 f
      map_add' := fun _ _ ↦ ext (add_zero 0).symm (add_zero 0).symm rfl
      map_smul' := fun r _ ↦ ext (smul_zero r).symm (smul_zero r).symm rfl }
  have hFinFinsupp : FiniteDimensional ℚ (ℕ →₀ ℚ) :=
    FiniteDimensional.of_injective emb (fun _ _ h ↦ congrArg (fun u ↦ u.2.2) h)
  have hFinNat : Finite ℕ :=
    Module.Basis.finite_index_of_rank_lt_aleph0 (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
      (Module.rank_lt_aleph0 ℚ (ℕ →₀ ℚ))
  exact not_finite ℕ

/-- `InfiniteOuterHypercenterWitness` has a nonzero diagonal bracket and is therefore non-Lie. -/
theorem exists_lie_self_ne_zero : ∃ x : InfiniteOuterHypercenterWitness, ⁅x, x⁆ ≠ 0 := by
  refine ⟨mk (CyclicLeibniz.mk (1 : ℚ) 0) 0 0, fun h ↦ one_ne_zero (α := ℚ) ?_⟩
  have h1 := congrArg (fun u : InfiniteOuterHypercenterWitness ↦ u.1.2) h
  simp [cyclicLeibniz_zero_snd] at h1

/-- Outer scaling derivation `(x₁, x₂, f) ↦ (CyclicLeibniz.scaleDeriv ℚ x₁, 0, 0)` on
`InfiniteOuterHypercenterWitness`. -/
@[expose] def outerScale : LeftLeibnizDerivation ℚ InfiniteOuterHypercenterWitness where
  toLinearMap :=
    { toFun := fun u ↦ mk (CyclicLeibniz.scaleDeriv ℚ u.1) 0 0
      map_add' := fun _ _ ↦ ext (map_add _ _ _) (add_zero 0).symm (add_zero 0).symm
      map_smul' := fun r _ ↦ ext (map_smul _ r _) (smul_zero r).symm (smul_zero r).symm }
  leibniz' u v := ext ((CyclicLeibniz.scaleDeriv ℚ).map_lie u.1 v.1)
    (by
      change (0 : CyclicLeibniz ℚ) =
        ⁅(0 : CyclicLeibniz ℚ), v.2.1⁆ + ⁅u.2.1, (0 : CyclicLeibniz ℚ)⁆
      rw [LeftLeibnizRing.zero_lie, LeftLeibnizRing.lie_zero, add_zero])
    (add_zero 0).symm

@[simp] theorem outerScale_mk (x₁ x₂ : CyclicLeibniz ℚ) (f : ℕ →₀ ℚ) :
    outerScale (mk x₁ x₂ f) = mk (CyclicLeibniz.scaleDeriv ℚ x₁) 0 0 := rfl
@[simp] theorem outerScale_fst (u : InfiniteOuterHypercenterWitness) :
    (outerScale u).1 = CyclicLeibniz.scaleDeriv ℚ u.1 := rfl
@[simp] theorem outerScale_snd_fst (u : InfiniteOuterHypercenterWitness) :
    (outerScale u).2.1 = 0 := rfl
@[simp] theorem outerScale_snd_snd (u : InfiniteOuterHypercenterWitness) :
    (outerScale u).2.2 = 0 := rfl

/-- `outerScale` is not an inner left-adjoint derivation of `InfiniteOuterHypercenterWitness`. -/
theorem outerScale_notMem_adIdeal :
    outerScale ∉ LeftLeibnizAlgebra.adIdeal ℚ InfiniteOuterHypercenterWitness := by
  rw [LeftLeibnizAlgebra.mem_adIdeal_iff]
  rintro ⟨u, hu⟩
  let e := mk (CyclicLeibniz.mk (1 : ℚ) 0) 0 0
  have h1 := congrArg (fun w : InfiniteOuterHypercenterWitness ↦ w.1.1)
    (DFunLike.congr_fun hu e)
  simp [e] at h1

/-- Lie subalgebra `Ad^l ⊕ ℚ · outerScale` of derivations on `InfiniteOuterHypercenterWitness`. -/
def adPlusScale : LieSubalgebra ℚ (LeftLeibnizDerivation ℚ InfiniteOuterHypercenterWitness) where
  carrier := {α | ∃ u : InfiniteOuterHypercenterWitness, ∃ c : ℚ,
    α = LeftLeibnizAlgebra.leftMulDeriv ℚ InfiniteOuterHypercenterWitness u + c • outerScale}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨u₁, c₁, rfl⟩ ⟨u₂, c₂, rfl⟩
    exact ⟨u₁ + u₂, c₁ + c₂, by rw [map_add, add_smul]; abel⟩
  smul_mem' := by
    rintro r _ ⟨u, c, rfl⟩
    exact ⟨r • u, r * c, by rw [map_smul, smul_add, mul_smul]⟩
  lie_mem' := by
    rintro _ _ ⟨u₁, c₁, rfl⟩ ⟨u₂, c₂, rfl⟩
    refine ⟨⁅u₁, u₂⁆ - c₂ • outerScale u₁ + c₁ • outerScale u₂, 0, ?_⟩
    rw [zero_smul, add_zero, map_add, map_sub, map_smul, map_smul,
      add_lie, lie_add, lie_add, lie_smul, _root_.smul_lie, lie_smul, _root_.smul_lie, lie_self,
      ← (LeftLeibnizAlgebra.leftMulDeriv ℚ InfiniteOuterHypercenterWitness).map_lie u₁ u₂,
      ← lie_skew (LeftLeibnizAlgebra.leftMulDeriv ℚ InfiniteOuterHypercenterWitness u₁)
        outerScale,
      LeftLeibnizAlgebra.bracket_leftMulDeriv, LeftLeibnizAlgebra.bracket_leftMulDeriv]
    simp only [smul_zero, add_zero, smul_neg]
    abel

/-- `adPlusScale` contains the inner derivation subalgebra `adSubalgebra`. -/
theorem adSubalgebra_le_adPlusScale :
    LeftLeibnizAlgebra.adSubalgebra ℚ InfiniteOuterHypercenterWitness ≤ adPlusScale := by
  intro α hα
  obtain ⟨u, rfl⟩ :=
    (LeftLeibnizAlgebra.mem_adSubalgebra_iff ℚ InfiniteOuterHypercenterWitness).mp hα
  exact ⟨u, 0, by simp⟩

/-- `outerScale` belongs to `adPlusScale`. -/
theorem outerScale_mem_adPlusScale : outerScale ∈ adPlusScale := ⟨0, 1, by simp⟩

/-- Linear equivalence `(adPlusScale ⧸ adIdealOfLe ...) ≃ₗ[ℚ] ℚ` reading the coefficient of
`outerScale`. -/
def adPlusScaleQuotEquiv :
    (adPlusScale ⧸
      LeftLeibnizAlgebra.adIdealOfLe adPlusScale adSubalgebra_le_adPlusScale) ≃ₗ[ℚ] ℚ :=
  let J := LeftLeibnizAlgebra.adIdealOfLe adPlusScale adSubalgebra_le_adPlusScale
  let e : InfiniteOuterHypercenterWitness := mk (CyclicLeibniz.mk (1 : ℚ) 0) 0 0
  let coeffMap : adPlusScale →ₗ[ℚ] ℚ :=
    { toFun := fun α ↦ (α.1 e).1.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  quotEquivOfRetract J.toSubmodule coeffMap
    (LinearMap.toSpanSingleton ℚ adPlusScale ⟨outerScale, outerScale_mem_adPlusScale⟩)
    (fun α hα ↦ by
      obtain ⟨u, hu⟩ := (LeftLeibnizAlgebra.mem_adIdeal_iff ℚ _).mp
        ((LeftLeibnizAlgebra.mem_adIdealOfLe_iff adSubalgebra_le_adPlusScale).mp hα)
      change (α.1 e).1.1 = 0
      rw [← hu]; rfl)
    (fun c ↦ by
      change (c • (outerScale e)).1.1 = c
      simp only [outerScale_mk, CyclicLeibniz.scaleDeriv_apply, mul_zero, smul_fst, fst_mk, e]
      exact mul_one c)
    (fun α ↦ by
      obtain ⟨u, c, hα⟩ := α.2
      have hcoeff : coeffMap α = c := by
        change (α.1 e).1.1 = c
        rw [hα]
        simp only [LeftLeibnizDerivation.add_apply, leftMulDeriv_apply,
          LeftLeibnizDerivation.smul_apply, outerScale_mk, CyclicLeibniz.scaleDeriv_apply, mul_zero,
          add_fst, fst_lie, fst_mk, smul_fst, e]
        change ⁅u.1, CyclicLeibniz.mk (1 : ℚ) 0⁆.1 + c * 1 = c
        rw [CyclicLeibniz.fst_lie, zero_add, mul_one]
      rw [LieSubmodule.mem_toSubmodule, LeftLeibnizAlgebra.mem_adIdealOfLe_iff,
        LeftLeibnizAlgebra.mem_adIdeal_iff]
      refine ⟨-u, ?_⟩
      change LeftLeibnizAlgebra.leftMulDeriv ℚ _ (-u) = coeffMap α • outerScale - α.1
      rw [hcoeff, hα, map_neg]; abel)

/-- `adPlusScale ⧸ adIdealOfLe ...` is finite-dimensional over `ℚ`. -/
instance instFiniteDimensionalAdPlusScaleQuot :
    FiniteDimensional ℚ
      (adPlusScale ⧸ LeftLeibnizAlgebra.adIdealOfLe adPlusScale adSubalgebra_le_adPlusScale) :=
  adPlusScaleQuotEquiv.symm.finiteDimensional

/-- The outer derivation quotient `adPlusScale ⧸ adIdealOfLe ...` has dimension `1`. -/
theorem finrank_adPlusScale_quot_adIdealOfLe :
    Module.finrank ℚ
      (adPlusScale ⧸ LeftLeibnizAlgebra.adIdealOfLe adPlusScale adSubalgebra_le_adPlusScale) = 1 :=
  adPlusScaleQuotEquiv.finrank_eq.trans (Module.finrank_self ℚ)

/-- Characterization of the `adPlusScale`-center of `InfiniteOuterHypercenterWitness`. -/
theorem mem_dCenter_iff {w : InfiniteOuterHypercenterWitness} :
    w ∈ LeftLeibnizAlgebra.dCenter InfiniteOuterHypercenterWitness adPlusScale
        adSubalgebra_le_adPlusScale ↔
      w.1 = 0 ∧ w.2.1.1 = 0 := by
  rw [LeftLeibnizAlgebra.mem_dCenter_iff]
  constructor
  · rintro ⟨hL, hD⟩
    have hScale := hD outerScale outerScale_mem_adPlusScale
    have hw11 : w.1.1 = 0 := congrArg (fun u : InfiniteOuterHypercenterWitness ↦ u.1.1) hScale
    have hw12_mul : (2 : ℚ) * w.1.2 = 0 :=
      congrArg (fun u : InfiniteOuterHypercenterWitness ↦ u.1.2) hScale
    have hw12 : w.1.2 = 0 := (mul_eq_zero.mp hw12_mul).resolve_left two_ne_zero
    have hw21 : w.2.1.1 = 0 := by
      have h := congrArg (fun u : InfiniteOuterHypercenterWitness ↦ u.2.1.2)
        (hL (mk 0 (CyclicLeibniz.mk (1 : ℚ) 0) 0))
      simpa [cyclicLeibniz_zero_snd] using h
    exact ⟨Prod.ext hw11 hw12, hw21⟩
  · rintro ⟨hw1, hw21⟩
    refine ⟨fun y ↦ ?_, fun α hα ↦ ?_⟩
    · refine ext (by rw [fst_lie, hw1, LeftLeibnizRing.zero_lie, zero_fst]) ?_ rfl
      rw [snd_fst_lie]
      exact Prod.ext rfl (by simp [hw21, cyclicLeibniz_zero_snd])
    · obtain ⟨u, c, rfl⟩ := hα
      rw [LeftLeibnizDerivation.add_apply, LeftLeibnizDerivation.smul_apply,
        LeftLeibnizAlgebra.leftMulDeriv_apply]
      have hlu : ⁅u, w⁆ = 0 :=
        ext (by rw [fst_lie, hw1, LeftLeibnizRing.lie_zero, zero_fst])
          (by rw [snd_fst_lie]; exact Prod.ext rfl (by simp [hw21, cyclicLeibniz_zero_snd])) rfl
      have hsc : outerScale w = 0 :=
        ext (by rw [outerScale_fst, hw1, map_zero, zero_fst]) rfl rfl
      rw [hlu, hsc, smul_zero, add_zero]

/-- Linear equivalence `(L ⧸ dCenter L adPlusScale ...) ≃ₗ[ℚ] (Fin 3 → ℚ)`. -/
def quotientDCenterEquiv :
    (InfiniteOuterHypercenterWitness ⧸
      LeftLeibnizAlgebra.dCenter InfiniteOuterHypercenterWitness adPlusScale
        adSubalgebra_le_adPlusScale) ≃ₗ[ℚ] (Fin 3 → ℚ) :=
  let Z₁ := LeftLeibnizAlgebra.dCenter InfiniteOuterHypercenterWitness adPlusScale
    adSubalgebra_le_adPlusScale
  let proj : InfiniteOuterHypercenterWitness →ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun w ↦ ![w.1.1, w.1.2, w.2.1.1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  let sect : (Fin 3 → ℚ) →ₗ[ℚ] InfiniteOuterHypercenterWitness :=
    { toFun := fun v ↦ mk (CyclicLeibniz.mk (v 0) (v 1)) (CyclicLeibniz.mk (v 2) 0) 0
      map_add' := fun _ _ ↦ ext (Prod.ext rfl rfl) (Prod.ext rfl (add_zero 0).symm)
        (add_zero 0).symm
      map_smul' := fun r _ ↦ ext (Prod.ext rfl rfl) (Prod.ext rfl (mul_zero r).symm)
        (smul_zero r).symm }
  quotEquivOfRetract Z₁.toSubmodule proj sect
    (fun w hw ↦ by
      obtain ⟨hw1, hw21⟩ := mem_dCenter_iff.mp hw
      ext i; fin_cases i
      · exact congrArg Prod.fst hw1
      · exact congrArg Prod.snd hw1
      · exact hw21)
    (fun v ↦ by ext i; fin_cases i <;> rfl)
    (fun w ↦ mem_dCenter_iff.mpr
      ⟨Prod.ext (sub_self w.1.1) (sub_self w.1.2), sub_self w.2.1.1⟩)

/-- `L ⧸ dCenter L adPlusScale ...` is finite-dimensional over `ℚ`. -/
instance instFiniteDimensionalQuotientDCenter :
    FiniteDimensional ℚ
      (InfiniteOuterHypercenterWitness ⧸
        LeftLeibnizAlgebra.dCenter InfiniteOuterHypercenterWitness adPlusScale
          adSubalgebra_le_adPlusScale) :=
  quotientDCenterEquiv.symm.finiteDimensional

/-- `L ⧸ dCenter L adPlusScale ...` has dimension `3`. -/
theorem finrank_quotient_dCenter :
    Module.finrank ℚ
      (InfiniteOuterHypercenterWitness ⧸
        LeftLeibnizAlgebra.dCenter InfiniteOuterHypercenterWitness adPlusScale
          adSubalgebra_le_adPlusScale) = 3 :=
  quotientDCenterEquiv.finrank_eq.trans (Module.finrank_fin_fun ℚ)

/-- Characterization of `dDerived` of `InfiniteOuterHypercenterWitness` under `adPlusScale`. -/
theorem mem_dDerived_iff {w : InfiniteOuterHypercenterWitness} :
    w ∈ LeftLeibnizAlgebra.dDerived InfiniteOuterHypercenterWitness adPlusScale ↔
      w.2.1.1 = 0 ∧ w.2.2 = 0 := by
  let target : Submodule ℚ InfiniteOuterHypercenterWitness :=
    { carrier := {u | u.2.1.1 = 0 ∧ u.2.2 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun ha hb ↦ ⟨by change _ + _ = 0; rw [ha.1, hb.1, add_zero],
        by rw [add_snd_snd, ha.2, hb.2, add_zero]⟩
      smul_mem' := fun r _ ha ↦ ⟨by change r * _ = 0; rw [ha.1, mul_zero],
        by rw [smul_snd_snd, ha.2, smul_zero]⟩ }
  constructor
  · intro hw
    have hle :
        LeftLeibnizAlgebra.dDerived InfiniteOuterHypercenterWitness adPlusScale ≤ target := by
      rw [LeftLeibnizAlgebra.dDerived_le_iff]
      rintro α ⟨u, c, rfl⟩ x
      refine ⟨?_, ?_⟩
      · change (⁅u.2.1, x.2.1⁆ + c • (0 : CyclicLeibniz ℚ)).1 = 0
        simp
      · change (0 : ℕ →₀ ℚ) + c • 0 = 0; simp
    exact hle hw
  · rintro ⟨hw21, hw22⟩
    have hdecomp : w = outerScale (mk (CyclicLeibniz.mk w.1.1 (w.1.2 / 2)) 0 0) +
        LeftLeibnizAlgebra.leftMulDeriv ℚ InfiniteOuterHypercenterWitness
          (mk 0 (CyclicLeibniz.mk (1 : ℚ) 0) 0) (mk 0 (CyclicLeibniz.mk w.2.1.2 0) 0) :=
      ext (Prod.ext (by simp) (by simp [mul_div_cancel₀ w.1.2 two_ne_zero]))
        (Prod.ext (by simp [hw21]) (by simp)) (by simp [hw22])
    rw [hdecomp]
    exact Submodule.add_mem _
      (LeftLeibnizAlgebra.apply_mem_dDerived _ outerScale_mem_adPlusScale _)
      (LeftLeibnizAlgebra.apply_mem_dDerived _
        (adSubalgebra_le_adPlusScale (LeftLeibnizAlgebra.leftMulDeriv_mem_adIdeal ℚ _ _)) _)

/-- Linear equivalence `dDerived L adPlusScale ≃ₗ[ℚ] (Fin 3 → ℚ)`. -/
def dDerivedEquiv :
    LeftLeibnizAlgebra.dDerived InfiniteOuterHypercenterWitness adPlusScale ≃ₗ[ℚ] (Fin 3 → ℚ) where
  toFun w := ![w.1.1.1, w.1.1.2, w.1.2.1.2]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun v := ⟨mk (CyclicLeibniz.mk (v 0) (v 1)) (CyclicLeibniz.mk 0 (v 2)) 0,
    mem_dDerived_iff.mpr ⟨rfl, rfl⟩⟩
  left_inv w := by
    obtain ⟨hw21, hw22⟩ := mem_dDerived_iff.mp w.2
    exact Subtype.ext (ext (Prod.ext rfl rfl) (Prod.ext hw21.symm rfl) hw22.symm)
  right_inv v := by ext i; fin_cases i <;> rfl

/-- `dDerived L adPlusScale` has dimension `3`. -/
theorem finrank_dDerived :
    Module.finrank ℚ
      (LeftLeibnizAlgebra.dDerived InfiniteOuterHypercenterWitness adPlusScale) = 3 :=
  dDerivedEquiv.finrank_eq.trans (Module.finrank_fin_fun ℚ)

/-- Characterization of the second upper `adPlusScale`-central ideal (`w.1 = 0`). -/
theorem mem_upperDCentralSeries_two_iff {w : InfiniteOuterHypercenterWitness} :
    w ∈ LeftLeibnizAlgebra.upperDCentralSeries InfiniteOuterHypercenterWitness adPlusScale
        adSubalgebra_le_adPlusScale 2 ↔
      w.1 = 0 := by
  rw [← one_add_one_eq_two, LeftLeibnizAlgebra.upperDCentralSeries_add_one,
    LeftLeibnizAlgebra.upperDCentralSeries_one, LeftLeibnizAlgebra.mem_upperDCentralStep_iff]
  constructor
  · rintro ⟨hD, _⟩
    obtain ⟨h1, _⟩ := mem_dCenter_iff.mp (hD outerScale outerScale_mem_adPlusScale)
    have hw11 : w.1.1 = 0 := congrArg Prod.fst h1
    have hw12 : w.1.2 = 0 :=
      (mul_eq_zero.mp
        (by simpa [cyclicLeibniz_zero_snd] using congrArg Prod.snd h1)).resolve_left two_ne_zero
    exact Prod.ext hw11 hw12
  · intro hw1
    refine ⟨fun α hα ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨u, c, rfl⟩ := hα
      rw [mem_dCenter_iff]
      refine ⟨?_, ?_⟩
      · change (⁅u.1, w.1⁆ + c • CyclicLeibniz.scaleDeriv ℚ w.1) = 0
        rw [hw1, LeftLeibnizRing.lie_zero, map_zero, smul_zero, add_zero]
      · change (⁅u.2.1, w.2.1⁆ + c • (0 : CyclicLeibniz ℚ)).1 = 0
        simp
    · exact mem_dCenter_iff.mpr ⟨by rw [fst_lie, hw1, LeftLeibnizRing.zero_lie], rfl⟩

/-- Stabilization of the upper `adPlusScale`-central series at step `2`. -/
theorem upperDCentralSeries_two_eq_three :
    LeftLeibnizAlgebra.upperDCentralSeries InfiniteOuterHypercenterWitness adPlusScale
        adSubalgebra_le_adPlusScale 2 =
      LeftLeibnizAlgebra.upperDCentralSeries InfiniteOuterHypercenterWitness adPlusScale
        adSubalgebra_le_adPlusScale (2 + 1) := by
  refine le_antisymm (LeftLeibnizAlgebra.upperDCentralSeries_le_add_one _ _ _ 2) fun w hw ↦ ?_
  rw [LeftLeibnizAlgebra.upperDCentralSeries_add_one,
    LeftLeibnizAlgebra.mem_upperDCentralStep_iff] at hw
  have hsc := mem_upperDCentralSeries_two_iff.mp (hw.1 outerScale outerScale_mem_adPlusScale)
  have hw11 : w.1.1 = 0 := congrArg Prod.fst hsc
  have hw12 : w.1.2 = 0 :=
    (mul_eq_zero.mp
      (by simpa [cyclicLeibniz_zero_snd] using congrArg Prod.snd hsc)).resolve_left two_ne_zero
  exact mem_upperDCentralSeries_two_iff.mpr (Prod.ext hw11 hw12)

/-- The upper `adPlusScale`-central length of `InfiniteOuterHypercenterWitness` is `2`. -/
theorem upperDCentralLength_eq_two :
    LeftLeibnizAlgebra.upperDCentralLength InfiniteOuterHypercenterWitness adPlusScale
      adSubalgebra_le_adPlusScale = 2 := by
  refine upperDCentralLength_eq_two_of_stabilize adPlusScale
    adSubalgebra_le_adPlusScale upperDCentralSeries_two_eq_three (fun hbot ↦ ?_) (fun h21 ↦ ?_)
  · have hmem : mk 0 (CyclicLeibniz.mk 0 (1 : ℚ)) 0 ∈
        LeftLeibnizAlgebra.dCenter InfiniteOuterHypercenterWitness adPlusScale
          adSubalgebra_le_adPlusScale := mem_dCenter_iff.mpr ⟨rfl, rfl⟩
    rw [hbot, LeftLeibnizIdeal.mem_bot] at hmem
    exact one_ne_zero (congrArg (fun u : InfiniteOuterHypercenterWitness ↦ u.2.1.2) hmem)
  · have hmem : mk 0 (CyclicLeibniz.mk (1 : ℚ) 0) 0 ∈
        LeftLeibnizAlgebra.upperDCentralSeries InfiniteOuterHypercenterWitness adPlusScale
          adSubalgebra_le_adPlusScale 2 := mem_upperDCentralSeries_two_iff.mpr rfl
    rw [h21, mem_dCenter_iff] at hmem
    exact one_ne_zero hmem.2

/-- The upper `adPlusScale`-hypercenter equals the second upper central ideal (`w.1 = 0`). -/
theorem mem_upperDHypercenter_iff {w : InfiniteOuterHypercenterWitness} :
    w ∈ LeftLeibnizAlgebra.upperDHypercenter InfiniteOuterHypercenterWitness adPlusScale
        adSubalgebra_le_adPlusScale ↔
      w.1 = 0 := by
  rw [LeftLeibnizAlgebra.upperDHypercenter_def, upperDCentralLength_eq_two,
    mem_upperDCentralSeries_two_iff]

/-- The upper `adPlusScale`-hypercenter is infinite-dimensional over `ℚ`. -/
theorem not_finiteDimensional_upperDHypercenter :
    ¬ FiniteDimensional ℚ
      (LeftLeibnizAlgebra.upperDHypercenter InfiniteOuterHypercenterWitness adPlusScale
        adSubalgebra_le_adPlusScale) := by
  intro hFin
  let Z := LeftLeibnizAlgebra.upperDHypercenter InfiniteOuterHypercenterWitness adPlusScale
    adSubalgebra_le_adPlusScale
  let emb : (ℕ →₀ ℚ) →ₗ[ℚ] Z :=
    { toFun := fun f ↦ ⟨mk 0 0 f, mem_upperDHypercenter_iff.mpr rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (ext (add_zero 0).symm (add_zero 0).symm rfl)
      map_smul' := fun r _ ↦ Subtype.ext (ext (smul_zero r).symm (smul_zero r).symm rfl) }
  have hFinFinsupp : FiniteDimensional ℚ (ℕ →₀ ℚ) :=
    FiniteDimensional.of_injective emb (fun _ _ h ↦ congrArg (fun u : Z ↦ u.1.2.2) h)
  have hFinNat : Finite ℕ :=
    Module.Basis.finite_index_of_rank_lt_aleph0 (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
      (Module.rank_lt_aleph0 ℚ (ℕ →₀ ℚ))
  exact not_finite ℕ

/-- Linear equivalence `(L ⧸ upperDHypercenter L adPlusScale ...) ≃ₗ[ℚ] (Fin 2 → ℚ)`. -/
def quotientUpperDHypercenterEquiv :
    (InfiniteOuterHypercenterWitness ⧸
      LeftLeibnizAlgebra.upperDHypercenter InfiniteOuterHypercenterWitness adPlusScale
        adSubalgebra_le_adPlusScale) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  let Z := LeftLeibnizAlgebra.upperDHypercenter InfiniteOuterHypercenterWitness adPlusScale
    adSubalgebra_le_adPlusScale
  let proj : InfiniteOuterHypercenterWitness →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun w ↦ ![w.1.1, w.1.2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  let sect : (Fin 2 → ℚ) →ₗ[ℚ] InfiniteOuterHypercenterWitness :=
    { toFun := fun v ↦ mk (CyclicLeibniz.mk (v 0) (v 1)) 0 0
      map_add' := fun _ _ ↦ ext (Prod.ext rfl rfl) (add_zero 0).symm (add_zero 0).symm
      map_smul' := fun r _ ↦ ext (Prod.ext rfl rfl) (smul_zero r).symm (smul_zero r).symm }
  quotEquivOfRetract Z.toSubmodule proj sect
    (fun w hw ↦ by
      have hw1 := mem_upperDHypercenter_iff.mp hw
      ext i; fin_cases i
      · exact congrArg Prod.fst hw1
      · exact congrArg Prod.snd hw1)
    (fun v ↦ by ext i; fin_cases i <;> rfl)
    (fun w ↦ mem_upperDHypercenter_iff.mpr (Prod.ext (sub_self w.1.1) (sub_self w.1.2)))

/-- `L ⧸ upperDHypercenter L adPlusScale ...` is finite-dimensional over `ℚ`. -/
instance instFiniteDimensionalQuotientUpperDHypercenter :
    FiniteDimensional ℚ
      (InfiniteOuterHypercenterWitness ⧸
        LeftLeibnizAlgebra.upperDHypercenter InfiniteOuterHypercenterWitness adPlusScale
          adSubalgebra_le_adPlusScale) :=
  quotientUpperDHypercenterEquiv.symm.finiteDimensional

/-- `L ⧸ upperDHypercenter L adPlusScale ...` has dimension `2`. -/
theorem finrank_quotient_upperDHypercenter :
    Module.finrank ℚ
      (InfiniteOuterHypercenterWitness ⧸
        LeftLeibnizAlgebra.upperDHypercenter InfiniteOuterHypercenterWitness adPlusScale
          adSubalgebra_le_adPlusScale) = 2 :=
  quotientUpperDHypercenterEquiv.finrank_eq.trans (Module.finrank_fin_fun ℚ)

/-- Characterization of the third lower `adPlusScale`-central submodule (`w.2 = 0`). -/
theorem mem_lowerDCentralSeries_three_iff {w : InfiniteOuterHypercenterWitness} :
    w ∈ LeftLeibnizAlgebra.lowerDCentralSeries InfiniteOuterHypercenterWitness adPlusScale 3 ↔
      w.2.1 = 0 ∧ w.2.2 = 0 := by
  have h3 : (3 : Ordinal.{0}) = ((1 + 2 : ℕ) : Ordinal.{0}) := by norm_num
  have h2 : ((1 + 1 : ℕ) : Ordinal.{0}) = 2 := by norm_num
  rw [h3, LeftLeibnizAlgebra.lowerDCentralSeries_nat_succ_succ, h2,
    LeftLeibnizAlgebra.lowerDCentralSeries_two]
  let target : Submodule ℚ InfiniteOuterHypercenterWitness :=
    { carrier := {u | u.2.1 = 0 ∧ u.2.2 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun ha hb ↦ ⟨by rw [add_snd_fst, ha.1, hb.1, add_zero],
        by rw [add_snd_snd, ha.2, hb.2, add_zero]⟩
      smul_mem' := fun r _ ha ↦ ⟨by rw [smul_snd_fst, ha.1, smul_zero],
        by rw [smul_snd_snd, ha.2, smul_zero]⟩ }
  constructor
  · intro hw
    have hle : LeftLeibnizAlgebra.dBracket InfiniteOuterHypercenterWitness adPlusScale
        (LeftLeibnizAlgebra.dDerived InfiniteOuterHypercenterWitness adPlusScale) ≤ target := by
      rw [LeftLeibnizAlgebra.dBracket_le_iff]
      rintro α ⟨u, c, rfl⟩ x hx
      obtain ⟨hx21, _⟩ := mem_dDerived_iff.mp hx
      refine ⟨?_, ?_⟩
      · change ⁅u.2.1, x.2.1⁆ + c • (0 : CyclicLeibniz ℚ) = 0
        rw [smul_zero, add_zero]
        exact Prod.ext rfl (by simp [hx21, cyclicLeibniz_zero_snd])
      · change (0 : ℕ →₀ ℚ) + c • 0 = 0; simp
    exact hle hw
  · rintro ⟨hw21, hw22⟩
    have hx : mk (CyclicLeibniz.mk w.1.1 (w.1.2 / 2)) 0 0 ∈
        LeftLeibnizAlgebra.dDerived InfiniteOuterHypercenterWitness adPlusScale :=
      mem_dDerived_iff.mpr ⟨rfl, rfl⟩
    have hEq : outerScale (mk (CyclicLeibniz.mk w.1.1 (w.1.2 / 2)) 0 0) = w :=
      ext (Prod.ext rfl (mul_div_cancel₀ w.1.2 two_ne_zero)) hw21.symm hw22.symm
    rw [← hEq]
    exact LeftLeibnizAlgebra.apply_mem_dBracket _ outerScale_mem_adPlusScale hx

/-- Linear equivalence `lowerDCentralSeries L adPlusScale 3 ≃ₗ[ℚ] (Fin 2 → ℚ)`. -/
def lowerDCentralSeriesThreeEquiv :
    LeftLeibnizAlgebra.lowerDCentralSeries InfiniteOuterHypercenterWitness adPlusScale 3 ≃ₗ[ℚ]
      (Fin 2 → ℚ) where
  toFun w := ![w.1.1.1, w.1.1.2]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun v := ⟨mk (CyclicLeibniz.mk (v 0) (v 1)) 0 0,
    mem_lowerDCentralSeries_three_iff.mpr ⟨rfl, rfl⟩⟩
  left_inv w := by
    obtain ⟨hw21, hw22⟩ := mem_lowerDCentralSeries_three_iff.mp w.2
    exact Subtype.ext (ext (Prod.ext rfl rfl) hw21.symm hw22.symm)
  right_inv v := by ext i; fin_cases i <;> rfl

/-- `lowerDCentralSeries L adPlusScale 3` is nontrivial (`≠ ⊥`). -/
theorem lowerDCentralSeries_three_ne_bot :
    LeftLeibnizAlgebra.lowerDCentralSeries InfiniteOuterHypercenterWitness adPlusScale 3 ≠ ⊥ := by
  intro hbot
  have hmem : mk (CyclicLeibniz.mk (1 : ℚ) 0) 0 0 ∈
      LeftLeibnizAlgebra.lowerDCentralSeries InfiniteOuterHypercenterWitness adPlusScale 3 :=
    mem_lowerDCentralSeries_three_iff.mpr ⟨rfl, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrArg (fun u : InfiniteOuterHypercenterWitness ↦ u.1.1) hmem)

/-- `lowerDCentralSeries L adPlusScale 3` has dimension `2`. -/
theorem finrank_lowerDCentralSeries_three :
    Module.finrank ℚ
      (LeftLeibnizAlgebra.lowerDCentralSeries InfiniteOuterHypercenterWitness adPlusScale 3) = 2 :=
  lowerDCentralSeriesThreeEquiv.finrank_eq.trans (Module.finrank_fin_fun ℚ)

/-- Joint intended-domain non-vacuity witness simultaneously verifying all hypotheses and
conclusions of `Papers.arxiv_2105_02610.theoremA` and
`Papers.arxiv_2105_02610.theoremB_explicit` on `InfiniteOuterHypercenterWitness` (`k = 1`,
`t_A = 3`, `dim [L, D] = 3 ≤ 12`, `m = 2`, infinite-dimensional `upperDHypercenter`, `t = 2`, and
`dim γ_3(L, D) = 2 ≤ baerBound 1 2 2`). -/
theorem theoremA_and_theoremB_nonvacuity :
    ¬ FiniteDimensional ℚ InfiniteOuterHypercenterWitness ∧
      (∃ x : InfiniteOuterHypercenterWitness, ⁅x, x⁆ ≠ 0) ∧
      Module.finrank ℚ
          (adPlusScale ⧸
            LeftLeibnizAlgebra.adIdealOfLe adPlusScale adSubalgebra_le_adPlusScale) = 1 ∧
      Module.finrank ℚ
          (InfiniteOuterHypercenterWitness ⧸
            LeftLeibnizAlgebra.dCenter InfiniteOuterHypercenterWitness adPlusScale
              adSubalgebra_le_adPlusScale) = 3 ∧
      Module.finrank ℚ
          (LeftLeibnizAlgebra.dDerived InfiniteOuterHypercenterWitness adPlusScale) = 3 ∧
      Module.finrank ℚ
          (LeftLeibnizAlgebra.dDerived InfiniteOuterHypercenterWitness adPlusScale) ≤
        3 * (1 + 3) ∧
      LeftLeibnizAlgebra.upperDCentralLength InfiniteOuterHypercenterWitness adPlusScale
          adSubalgebra_le_adPlusScale = 2 ∧
      ¬ FiniteDimensional ℚ
          (LeftLeibnizAlgebra.upperDHypercenter InfiniteOuterHypercenterWitness adPlusScale
            adSubalgebra_le_adPlusScale) ∧
      Module.finrank ℚ
          (InfiniteOuterHypercenterWitness ⧸
            LeftLeibnizAlgebra.upperDHypercenter InfiniteOuterHypercenterWitness adPlusScale
              adSubalgebra_le_adPlusScale) = 2 ∧
      LeftLeibnizAlgebra.lowerDCentralSeries InfiniteOuterHypercenterWitness adPlusScale 3 ≠ ⊥ ∧
      Module.finrank ℚ
          (LeftLeibnizAlgebra.lowerDCentralSeries InfiniteOuterHypercenterWitness adPlusScale 3) =
        2 ∧
      Module.finrank ℚ
          (LeftLeibnizAlgebra.lowerDCentralSeries InfiniteOuterHypercenterWitness adPlusScale 3) ≤
        baerBound 1 2 2 := by
  refine ⟨not_finiteDimensional, exists_lie_self_ne_zero, finrank_adPlusScale_quot_adIdealOfLe,
    finrank_quotient_dCenter, finrank_dDerived, ?_, upperDCentralLength_eq_two,
    not_finiteDimensional_upperDHypercenter, finrank_quotient_upperDHypercenter,
    lowerDCentralSeries_three_ne_bot, finrank_lowerDCentralSeries_three, ?_⟩
  · rw [finrank_dDerived]; omega
  · rw [finrank_lowerDCentralSeries_three, baerBound_two]; omega

end

end InfiniteOuterHypercenterWitness

end Papers.arxiv_2105_02610
