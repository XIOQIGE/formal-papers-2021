module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McCarthy, Kalle Mikkola, Teruji
   Thomas, "Expected utility theory on mixture spaces without the completeness axiom",
   arXiv:2102.06898 (v1), https://arxiv.org/abs/2102.06898. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Papers.arxiv_2102_06898.EfficientEmbedding
public import Papers.arxiv_2102_06898.MixturePreorder
public import Papers.arxiv_2102_06898.MixtureSpace

/-!
# Linear Preorders, Positive Cones, and Multi-Representation Half-Space Intersection

This module formalizes linear preorders on real vector spaces, the positive cone `C` and linear
extension `≿_V` associated to an efficient embedding `e : EfficientEmbedding M V`, the three-way
bijections between mixture preorders on `M`, pointed cones `C ⊆ V`, and linear preorders on `V`,
and the half-space intersection characterization of `MR` from McCarthy, Mikkola, and Thomas
(`arXiv:2102.06898v1`, Section 4.1).

## Main declarations

* `IsLinearPreorder`, `isMixturePreorder_iff_isLinearPreorder`: linear preorders on vector spaces
  and equivalence with mixture preorders under `IsModuleMixtureSpace`.
* `coneOfLinearPreorder`, `preorderOfCone`, `pointedConeEquivLinearPreorder`: 1-to-1 correspondence
  between pointed cones in `V` and linear preorders on `V` (`\eqref{eq:CseVdef}`).
* `positiveCone`, `le_iff_sub_mem_positiveCone`, `lt_iff_sub_mem_positiveCone`: positive cone `C`
  and `x ≿ y ↔ e x - e y ∈ C` (`\eqref{eq:mspace}`).
* `linearExtension`, `preorderInduced`, `mixturePreorderEquivPositiveCone`,
  `mixturePreorderEquivLinearExtension`: 1-to-1 correspondences between mixture preorders on `M`,
  pointed cones `C ⊆ V`, and linear preorders on `V`.
* `isMultiRep_iff_isMultiRep_linearExtension`,
  `isMultiRep_iff_positiveCone_eq_iInter`: extension of multi-representations to `≿_V` and
  half-space intersection (`\eqref{eq:intersection}`).

## Source correspondence

* `main.tex`:
  * Section 4.1 (lines 1570–1605): `IsLinearPreorder`, `isMixturePreorder_iff_isLinearPreorder`,
    `pointedConeEquivLinearPreorder`, `positiveCone`, `le_iff_sub_mem_positiveCone`
    (`\eqref{eq:mspace}`), `linearExtension` (`\eqref{eq:CseVdef}`),
    `mixturePreorderEquivPositiveCone`, `isMultiRep_iff_isMultiRep_linearExtension`,
    `isMultiRep_iff_positiveCone_eq_iInter` (`\eqref{eq:intersection}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06898

open Set unitInterval

/-! ### Linear Preorders and Pointed Cones -/

/-- A linear preorder on a real vector space `V`: a preorder compatible with vector addition and
positive scalar multiplication (`v ≤ v' ↔ l • v + w ≤ l • v' + w` for `l > 0`). -/
class IsLinearPreorder (V : Type*) [AddCommGroup V] [Module ℝ V] [Preorder V] : Prop where
  /-- Compatibility with positive scaling and translation. -/
  smul_add_le_iff : ∀ (v v' w : V) (l : ℝ), 0 < l → (v ≤ v' ↔ l • v + w ≤ l • v' + w)

section LinearPreorder

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem isLinearPreorder_iff [Preorder V] :
    IsLinearPreorder V ↔
      ∀ (v v' w : V) (l : ℝ), 0 < l → (v ≤ v' ↔ l • v + w ≤ l • v' + w) :=
  ⟨fun h ↦ h.smul_add_le_iff, fun h ↦ ⟨h⟩⟩

/-- Every linear preorder on a module-compatible mixture space is a mixture preorder. -/
theorem IsLinearPreorder.toIsMixturePreorder [MixtureSpace V] [MixtureSpace.IsModuleMixtureSpace V]
    [Preorder V] [IsLinearPreorder V] :
    IsMixturePreorder V where
  mix_le_mix_iff x y z α h0 _ := by
    rw [MixtureSpace.module_mix_eq, MixtureSpace.module_mix_eq]
    exact IsLinearPreorder.smul_add_le_iff x y ((1 - (α : ℝ)) • z) α h0

/-- Every mixture preorder on a module-compatible vector space is a linear preorder. -/
theorem IsMixturePreorder.toIsLinearPreorder [MixtureSpace V] [MixtureSpace.IsModuleMixtureSpace V]
    [Preorder V] [IsMixturePreorder V] :
    IsLinearPreorder V where
  smul_add_le_iff v v' w l hl := by
    have hl1 : 0 < 1 + l := by linarith
    let α : unitInterval := ⟨l / (1 + l),
      ⟨div_nonneg hl.le hl1.le, (div_le_one hl1).mpr (by linarith)⟩⟩
    have hα0 : 0 < α := by
      change (0 : ℝ) < l / (1 + l)
      exact div_pos hl hl1
    have hα1 : α < 1 := by
      change l / (1 + l) < 1
      exact (div_lt_one hl1).mpr (by linarith)
    let β : unitInterval := ⟨1 / (1 + l),
      ⟨one_div_nonneg.mpr hl1.le, (div_le_one hl1).mpr (by linarith)⟩⟩
    have hβ0 : 0 < β := by
      change (0 : ℝ) < 1 / (1 + l)
      exact one_div_pos.mpr hl1
    have hβ1 : β < 1 := by
      change 1 / (1 + l) < 1
      exact (div_lt_one hl1).mpr (by linarith)
    have hm1 : ∀ u : V, MixtureSpace.mix u w α = MixtureSpace.mix (l • u + w) 0 β := fun u ↦ by
      rw [MixtureSpace.module_mix_eq, MixtureSpace.module_mix_eq]
      change (l / (1 + l)) • u + (1 - l / (1 + l)) • w =
        (1 / (1 + l)) • (l • u + w) + (1 - 1 / (1 + l)) • (0 : V)
      have h1α : 1 - l / (1 + l) = 1 / (1 + l) := by
        field_simp [hl1.ne']
        ring
      have hmul : (1 / (1 + l)) * l = l / (1 + l) := by ring
      rw [h1α, smul_zero, add_zero, smul_add, smul_smul, hmul]
    calc v ≤ v'
        ↔ MixtureSpace.mix v w α ≤ MixtureSpace.mix v' w α :=
          IsMixturePreorder.mix_le_mix_iff v v' w α hα0 hα1
      _ ↔ MixtureSpace.mix (l • v + w) 0 β ≤ MixtureSpace.mix (l • v' + w) 0 β := by
          rw [hm1 v, hm1 v']
      _ ↔ l • v + w ≤ l • v' + w :=
          (IsMixturePreorder.mix_le_mix_iff (l • v + w) (l • v' + w) 0 β hβ0 hβ1).symm

/-- On a real vector space viewed as a mixture space, mixture preorders and linear preorders
coincide (`main.tex` line 1570). -/
theorem isMixturePreorder_iff_isLinearPreorder
    [MixtureSpace V] [MixtureSpace.IsModuleMixtureSpace V] [Preorder V] :
    IsMixturePreorder V ↔ IsLinearPreorder V :=
  ⟨fun _ ↦ IsMixturePreorder.toIsLinearPreorder, fun _ ↦ IsLinearPreorder.toIsMixturePreorder⟩

/-- The positive cone `{v ∈ V | 0 ≤ v}` of a linear preorder. -/
def coneOfLinearPreorder [Preorder V] [IsLinearPreorder V] : PointedCone ℝ V where
  carrier := {v : V | 0 ≤ v}
  zero_mem' := le_rfl
  add_mem' {u v} hu hv := by
    have hu' : u ≤ u + v := by
      simpa [add_comm] using (IsLinearPreorder.smul_add_le_iff 0 v u 1 one_pos).mp hv
    exact hu.trans hu'
  smul_mem' c u hu := by
    rcases eq_or_lt_of_le c.2 with hc0 | hcpos
    · have hc : (c : ℝ) = 0 := hc0.symm
      change 0 ≤ (c : ℝ) • u
      rw [hc, zero_smul]
    · have h := (IsLinearPreorder.smul_add_le_iff 0 u 0 c hcpos).mp hu
      simpa using h

@[simp]
theorem mem_coneOfLinearPreorder_iff [Preorder V] [IsLinearPreorder V] (v : V) :
    v ∈ coneOfLinearPreorder (V := V) ↔ 0 ≤ v :=
  Iff.rfl

theorem le_iff_sub_mem_coneOfLinearPreorder [Preorder V] [IsLinearPreorder V] (u v : V) :
    u ≤ v ↔ v - u ∈ coneOfLinearPreorder (V := V) := by
  rw [mem_coneOfLinearPreorder_iff]
  simpa [sub_eq_add_neg] using IsLinearPreorder.smul_add_le_iff u v (-u) 1 one_pos

/-- Preorder on `V` induced by a pointed cone `C : PointedCone ℝ V` via `u ≤ v ↔ v - u ∈ C`. -/
@[instance_reducible]
def preorderOfCone (C : PointedCone ℝ V) : Preorder V where
  le u v := v - u ∈ C
  le_refl u := by simp
  le_trans u v w huv hvw := by
    have hadd : w - u = (w - v) + (v - u) := by abel
    rw [hadd]
    exact C.add_mem hvw huv

@[simp]
theorem preorderOfCone_le_iff (C : PointedCone ℝ V) (u v : V) :
    (preorderOfCone C).le u v ↔ v - u ∈ C :=
  Iff.rfl

theorem isLinearPreorder_preorderOfCone (C : PointedCone ℝ V) :
    @IsLinearPreorder V _ _ (preorderOfCone C) := by
  let _ := preorderOfCone C
  refine ⟨fun v v' w l hl ↦ ?_⟩
  change v' - v ∈ C ↔ (l • v' + w) - (l • v + w) ∈ C
  have heq : (l • v' + w) - (l • v + w) = l • (v' - v) := by
    rw [smul_sub]
    abel
  rw [heq]
  constructor
  · exact C.smul_mem hl.le
  · intro h
    have hinv := C.smul_mem (inv_nonneg.mpr hl.le) h
    rwa [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] at hinv

end LinearPreorder

/-- Bijection between pointed cones in `V` and linear preorders on `V` (`\eqref{eq:CseVdef}`). -/
def pointedConeEquivLinearPreorder (V : Type*) [AddCommGroup V] [Module ℝ V] :
    PointedCone ℝ V ≃ {P : Preorder V // @IsLinearPreorder V _ _ P} where
  toFun C := ⟨preorderOfCone C, isLinearPreorder_preorderOfCone C⟩
  invFun P := @coneOfLinearPreorder V _ _ P.1 P.2
  left_inv C := by
    ext v
    change v - 0 ∈ C ↔ v ∈ C
    simp
  right_inv P := by
    rcases P with ⟨P, hP⟩
    ext u v
    exact (@le_iff_sub_mem_coneOfLinearPreorder V _ _ P hP u v).symm

/-! ### Positive Cones and Linear Extensions of Mixture Preorders -/

section PositiveCone

variable {M V : Type*} [MixtureSpace M] [AddCommGroup V] [Module ℝ V]

/-- The positive cone `C = {λ(e x - e y) | λ > 0, y ≤ x}` of a mixture preorder under an
efficient embedding `e : EfficientEmbedding M V` (`\eqref{eq:CseVdef}`). -/
def positiveCone (e : EfficientEmbedding M V) [Preorder M] [IsMixturePreorder M] :
    PointedCone ℝ V where
  carrier := {v : V | ∃ l : ℝ, 0 < l ∧ ∃ x y : M, y ≤ x ∧ v = l • (e x - e y)}
  zero_mem' := by
    obtain ⟨x₀⟩ := MixtureSpace.nonempty (M := M)
    exact ⟨1, one_pos, x₀, x₀, le_rfl, by simp⟩
  add_mem' := by
    rintro u v ⟨l₁, hl₁, x₁, y₁, hxy₁, rfl⟩ ⟨l₂, hl₂, x₂, y₂, hxy₂, rfl⟩
    have hl12 : 0 < l₁ + l₂ := add_pos hl₁ hl₂
    let α : unitInterval := ⟨l₁ / (l₁ + l₂),
      ⟨div_nonneg hl₁.le hl12.le, (div_le_one hl12).mpr (le_add_of_nonneg_right hl₂.le)⟩⟩
    refine ⟨l₁ + l₂, hl12, MixtureSpace.mix x₁ x₂ α, MixtureSpace.mix y₁ y₂ α,
      mix_le_mix_of_le hxy₁ hxy₂ α, ?_⟩
    rw [e.map_mix x₁ x₂ α, e.map_mix y₁ y₂ α]
    have h1 : (l₁ + l₂) * (α : ℝ) = l₁ := by
      change (l₁ + l₂) * (l₁ / (l₁ + l₂)) = l₁
      field_simp [hl12.ne']
    have h2 : (l₁ + l₂) * (1 - (α : ℝ)) = l₂ := by
      change (l₁ + l₂) * (1 - l₁ / (l₁ + l₂)) = l₂
      field_simp [hl12.ne']
      ring
    simp only [smul_sub, smul_add, smul_smul, h1, h2]
    abel
  smul_mem' c v hv := by
    rcases hv with ⟨l, hl, x, y, hxy, rfl⟩
    rcases eq_or_lt_of_le c.2 with hc0 | hcpos
    · have hc : (c : ℝ) = 0 := hc0.symm
      obtain ⟨x₀⟩ := MixtureSpace.nonempty (M := M)
      change (c : ℝ) • (l • (e x - e y)) ∈ _
      rw [hc, zero_smul]
      exact ⟨1, one_pos, x₀, x₀, le_rfl, by simp⟩
    · refine ⟨(c : ℝ) * l, mul_pos hcpos hl, x, y, hxy, ?_⟩
      change (c : ℝ) • (l • (e x - e y)) = ((c : ℝ) * l) • (e x - e y)
      rw [smul_smul]

theorem mem_positiveCone_iff (e : EfficientEmbedding M V) [Preorder M] [IsMixturePreorder M]
    (v : V) :
    v ∈ positiveCone e ↔ ∃ l : ℝ, 0 < l ∧ ∃ x y : M, y ≤ x ∧ v = l • (e x - e y) :=
  Iff.rfl

theorem mem_positiveCone_of_le (e : EfficientEmbedding M V) [Preorder M] [IsMixturePreorder M]
    {x y : M} (hxy : y ≤ x) : e x - e y ∈ positiveCone e :=
  ⟨1, one_pos, x, y, hxy, (one_smul ℝ _).symm⟩

/-- Fundamental equivalence `x ≿ y ↔ e x - e y ∈ C` (`\eqref{eq:mspace}`). -/
theorem le_iff_sub_mem_positiveCone (e : EfficientEmbedding M V)
    [Preorder M] [IsMixturePreorder M] (x y : M) :
    y ≤ x ↔ e x - e y ∈ positiveCone e := by
  constructor
  · exact mem_positiveCone_of_le e
  · rintro ⟨l, hl, s, t, hst, heq⟩
    have hl1 : 0 < 1 + l := by linarith
    let α : unitInterval := ⟨1 / (1 + l),
      ⟨one_div_nonneg.mpr hl1.le, (div_le_one hl1).mpr (by linarith)⟩⟩
    have hα0 : (0 : ℝ) < α := one_div_pos.mpr hl1
    have hα1 : (α : ℝ) < 1 := (div_lt_one hl1).mpr (by linarith)
    have hmix_eq : e (MixtureSpace.mix y s α) = e (MixtureSpace.mix x t α) := by
      rw [e.map_mix y s α, e.map_mix x t α]
      have h1α : 1 - (α : ℝ) = l / (1 + l) := by
        change 1 - 1 / (1 + l) = l / (1 + l)
        field_simp [hl1.ne']
        ring
      have hαval : (α : ℝ) = 1 / (1 + l) := rfl
      rw [hαval, h1α, ← sub_eq_zero]
      calc ((1 / (1 + l)) • e y + (l / (1 + l)) • e s) -
            ((1 / (1 + l)) • e x + (l / (1 + l)) • e t)
          = (1 / (1 + l)) • (l • (e s - e t) - (e x - e y)) := by
              simp only [smul_sub, smul_smul]
              have hmul : (1 / (1 + l)) * l = l / (1 + l) := by ring
              rw [hmul]
              abel
        _ = (1 / (1 + l)) • ((e x - e y) - (e x - e y)) := by rw [heq]
        _ = 0 := by simp
    have hmix_M : MixtureSpace.mix y s α = MixtureSpace.mix x t α := e.injective hmix_eq
    have hle1 : MixtureSpace.mix y t α ≤ MixtureSpace.mix y s α :=
      (mix_le_mix_iff_right t s y hα0 hα1).mp hst
    rw [hmix_M] at hle1
    exact (IsMixturePreorder.mix_le_mix_iff y x t α hα0 hα1).mpr hle1

theorem lt_iff_sub_mem_positiveCone (e : EfficientEmbedding M V)
    [Preorder M] [IsMixturePreorder M] (x y : M) :
    y < x ↔ e x - e y ∈ positiveCone e ∧ e y - e x ∉ positiveCone e := by
  rw [lt_iff_le_not_ge, le_iff_sub_mem_positiveCone e x y, le_iff_sub_mem_positiveCone e y x]

/-- The linear extension `≿_V` of a mixture preorder `≿` on `M` along `e : EfficientEmbedding M V`
(`\eqref{eq:mspace}`, `\eqref{eq:CseVdef}`). -/
@[instance_reducible]
def linearExtension (e : EfficientEmbedding M V) [Preorder M] [IsMixturePreorder M] :
    Preorder V :=
  preorderOfCone (positiveCone e)

theorem isLinearPreorder_linearExtension (e : EfficientEmbedding M V)
    [Preorder M] [IsMixturePreorder M] :
    @IsLinearPreorder V _ _ (linearExtension e) :=
  isLinearPreorder_preorderOfCone (positiveCone e)

/-- Equivalence `x ≿ y ↔ e x ≿_V e y` (`\eqref{eq:mspace}`). -/
theorem le_iff_linearExtension_le (e : EfficientEmbedding M V)
    [Preorder M] [IsMixturePreorder M] (x y : M) :
    y ≤ x ↔ (linearExtension e).le (e y) (e x) :=
  le_iff_sub_mem_positiveCone e x y

/-- Equivalence `v ≿_V 0 ↔ v ∈ C` (`\eqref{eq:CseVdef}`). -/
theorem zero_le_linearExtension_iff (e : EfficientEmbedding M V)
    [Preorder M] [IsMixturePreorder M] (v : V) :
    (linearExtension e).le 0 v ↔ v ∈ positiveCone e := by
  change v - 0 ∈ positiveCone e ↔ v ∈ positiveCone e
  simp

/-- Mixture preorder on `M` induced from a pointed cone `C ⊆ V` via `y ≤ x ↔ e x - e y ∈ C`. -/
@[instance_reducible]
def preorderInduced (e : EfficientEmbedding M V) (C : PointedCone ℝ V) : Preorder M where
  le y x := e x - e y ∈ C
  le_refl x := by simp
  le_trans z y x hzy hyx := by
    have hadd : e x - e z = (e x - e y) + (e y - e z) := by abel
    rw [hadd]
    exact C.add_mem hyx hzy

@[simp]
theorem preorderInduced_le_iff (e : EfficientEmbedding M V) (C : PointedCone ℝ V) (x y : M) :
    (preorderInduced e C).le y x ↔ e x - e y ∈ C :=
  Iff.rfl

theorem isMixturePreorder_preorderInduced (e : EfficientEmbedding M V)
    (C : PointedCone ℝ V) :
    @IsMixturePreorder M _ (preorderInduced e C) := by
  let _ := preorderInduced e C
  refine ⟨fun x y z α h0 _ ↦ ?_⟩
  change e y - e x ∈ C ↔ e (MixtureSpace.mix y z α) - e (MixtureSpace.mix x z α) ∈ C
  rw [e.map_mix y z α, e.map_mix x z α]
  have heq : ((α : ℝ) • e y + (1 - (α : ℝ)) • e z) -
      ((α : ℝ) • e x + (1 - (α : ℝ)) • e z) = (α : ℝ) • (e y - e x) := by
    simp only [smul_sub]
    abel
  rw [heq]
  constructor
  · exact C.smul_mem α.2.1
  · intro h
    have hα_pos : (0 : ℝ) < α := h0
    have hinv := C.smul_mem (inv_nonneg.mpr α.2.1) h
    rwa [smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul] at hinv

/-- Bijection between mixture preorders on `M` and pointed cones in `V` (`\eqref{eq:mspace}`). -/
def mixturePreorderEquivPositiveCone (e : EfficientEmbedding M V) :
    {P : Preorder M // @IsMixturePreorder M _ P} ≃ PointedCone ℝ V where
  toFun P := @positiveCone M V _ _ _ e P.1 P.2
  invFun C := ⟨preorderInduced e C, isMixturePreorder_preorderInduced e C⟩
  left_inv P := by
    rcases P with ⟨P, hP⟩
    ext y x
    exact (@le_iff_sub_mem_positiveCone M V _ _ _ e P hP x y).symm
  right_inv C := by
    ext v
    rw [@mem_positiveCone_iff M V _ _ _ e (preorderInduced e C)
      (isMixturePreorder_preorderInduced e C)]
    constructor
    · rintro ⟨l, hl, x, y, hxy, rfl⟩
      exact C.smul_mem hl.le hxy
    · intro hv
      rcases e.eq_pos_smul_sub v with ⟨l, hl, x, y, rfl⟩
      refine ⟨l, hl, x, y, ?_, rfl⟩
      change e x - e y ∈ C
      have hinv := C.smul_mem (inv_nonneg.mpr hl.le) hv
      rwa [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] at hinv

/-- Bijection between mixture preorders on `M` and linear preorders on `V`
(`\eqref{eq:mspace}`, `\eqref{eq:CseVdef}`). -/
def mixturePreorderEquivLinearExtension (e : EfficientEmbedding M V) :
    {P : Preorder M // @IsMixturePreorder M _ P} ≃
      {P : Preorder V // @IsLinearPreorder V _ _ P} :=
  (mixturePreorderEquivPositiveCone e).trans (pointedConeEquivLinearPreorder V)

/-- Correspondence between multi-representations of `(M, ≿)` and affine multi-representations
of the linear extension `(V, ≿_V)` (`main.tex` line 1601). -/
theorem isMultiRep_iff_isMultiRep_linearExtension (e : EfficientEmbedding M V)
    [Preorder M] [IsMixturePreorder M] (U : Set (MixtureHom M ℝ)) :
    let _ := MixtureSpace.ofModule (V := V)
    let _ := MixtureSpace.isModuleMixtureSpace_ofModule V
    IsMultiRep M U ↔
      @IsMultiRep V MixtureSpace.ofModule (linearExtension e)
        ((fun u : MixtureHom M ℝ ↦
          (EfficientEmbedding.self V).affineEquivMixtureHom ℝ (e.affineExtend u)) '' U) := by
  let _ := MixtureSpace.ofModule (V := V)
  let _ := MixtureSpace.isModuleMixtureSpace_ofModule V
  dsimp only
  let toMix : (V →ᵃ[ℝ] ℝ) → MixtureHom V ℝ :=
    (EfficientEmbedding.self V).affineEquivMixtureHom ℝ
  rw [isMultiRep_iff, @isMultiRep_iff V MixtureSpace.ofModule (linearExtension e)]
  constructor
  · rintro ⟨⟨u₀, hu₀⟩, hU⟩
    refine ⟨⟨toMix (e.affineExtend u₀), u₀, hu₀, rfl⟩, fun v₂ v₁ ↦ ?_⟩
    change v₂ - v₁ ∈ positiveCone e ↔
      ∀ g ∈ (fun u : MixtureHom M ℝ ↦ toMix (e.affineExtend u)) '' U, g v₁ ≤ g v₂
    constructor
    · rintro ⟨l, hl, x, y, hxy, heq⟩ g ⟨u, hu, rfl⟩
      have hsub : e.affineExtend u v₂ - e.affineExtend u v₁ = e.linearExtend u (v₂ - v₁) := by
        have h1 : v₂ = (v₂ -ᵥ v₁) +ᵥ v₁ := (vsub_vadd v₂ v₁).symm
        nth_rw 1 [h1]
        rw [(e.affineExtend u).map_vadd, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]
        rfl
      have h0 : 0 ≤ e.affineExtend u v₂ - e.affineExtend u v₁ := by
        rw [hsub, heq, map_smul, e.linearExtend_sub]
        exact mul_nonneg hl.le (sub_nonneg.mpr ((hU x y).mp hxy u hu))
      change e.affineExtend u v₁ ≤ e.affineExtend u v₂
      linarith
    · intro h
      rcases e.eq_pos_smul_sub (v₂ - v₁) with ⟨l, hl, x, y, hxy⟩
      refine ⟨l, hl, x, y, (hU x y).mpr fun u hu ↦ ?_, hxy⟩
      have hle := h (toMix (e.affineExtend u)) ⟨u, hu, rfl⟩
      change e.affineExtend u v₁ ≤ e.affineExtend u v₂ at hle
      have hsub : e.affineExtend u v₂ - e.affineExtend u v₁ = e.linearExtend u (v₂ - v₁) := by
        have h1 : v₂ = (v₂ -ᵥ v₁) +ᵥ v₁ := (vsub_vadd v₂ v₁).symm
        nth_rw 1 [h1]
        rw [(e.affineExtend u).map_vadd, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]
        rfl
      rw [hxy, map_smul, e.linearExtend_sub, smul_eq_mul] at hsub
      have hpos : 0 ≤ l * (u x - u y) := by linarith
      have hu_sub : 0 ≤ u x - u y := nonneg_of_mul_nonneg_right hpos hl
      linarith
  · rintro ⟨⟨_, u₀, hu₀, rfl⟩, hV⟩
    refine ⟨⟨u₀, hu₀⟩, fun x y ↦ ?_⟩
    rw [le_iff_linearExtension_le e x y, hV (e x) (e y)]
    constructor
    · intro h u hu
      simpa [toMix, e.affineExtend_apply] using h (toMix (e.affineExtend u)) ⟨u, hu, rfl⟩
    · rintro h _ ⟨u, hu, rfl⟩
      simpa [toMix, e.affineExtend_apply] using h u hu

/-- Characterization of multi-representations via intersection of half-spaces in `V`
(`\eqref{eq:intersection}`). -/
theorem isMultiRep_iff_positiveCone_eq_iInter (e : EfficientEmbedding M V)
    [Preorder M] [IsMixturePreorder M] (U : Set (MixtureHom M ℝ)) :
    IsMultiRep M U ↔
      U.Nonempty ∧
      (positiveCone e : Set V) = ⋂ u ∈ U, {v : V | e.affineExtend u 0 ≤ e.affineExtend u v} := by
  have hle_iff : ∀ u : MixtureHom M ℝ, ∀ v : V,
      e.affineExtend u 0 ≤ e.affineExtend u v ↔ 0 ≤ e.linearExtend u v := fun u v ↦ by
    rw [e.linearExtend_apply_eq_sub, sub_nonneg]
  rw [isMultiRep_iff]
  simp_rw [hle_iff]
  constructor
  · rintro ⟨hUne, hU⟩
    refine ⟨hUne, ?_⟩
    ext v
    simp only [SetLike.mem_coe, mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨l, hl, x, y, hxy, rfl⟩ u hu
      rw [map_smul, e.linearExtend_sub]
      exact mul_nonneg hl.le (sub_nonneg.mpr ((hU x y).mp hxy u hu))
    · intro hv
      rcases e.eq_pos_smul_sub v with ⟨l, hl, x, y, rfl⟩
      refine ⟨l, hl, x, y, (hU x y).mpr fun u hu ↦ ?_, rfl⟩
      have hlu := hv u hu
      rw [map_smul, e.linearExtend_sub, smul_eq_mul] at hlu
      have hnonneg : 0 ≤ u x - u y := by
        nlinarith [inv_pos.mpr hl, mul_inv_cancel₀ hl.ne']
      linarith
  · rintro ⟨hUne, hcone⟩
    refine ⟨hUne, fun x y ↦ ?_⟩
    rw [le_iff_sub_mem_positiveCone e x y, ← SetLike.mem_coe, hcone]
    simp only [mem_iInter, Set.mem_ofPred_eq, e.linearExtend_sub, sub_nonneg]

end PositiveCone

end Papers.arxiv_2102_06898
