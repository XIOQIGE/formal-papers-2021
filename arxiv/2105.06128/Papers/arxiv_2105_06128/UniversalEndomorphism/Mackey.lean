module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Ardakov, Peter Schneider, "The
   Bernstein center in natural characteristic", arXiv:2105.06128,
   https://arxiv.org/abs/2105.06128. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06128.UniversalEndomorphism.CompactInduction

/-!
# Mackey Decomposition and Second Frobenius Reciprocity

This module formalizes parts (C) and (D) of Section 4 of Ardakov and Schneider, *The Bernstein
center in natural characteristic* (`arXiv:2105.06128`), proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.06128».IsDoubleCosetTransversal`,
  `Papers.«arxiv-2105.06128».exists_doubleCosetTransversal`: double-coset transversals for
  subgroups.
* `Papers.«arxiv-2105.06128».conjInterOpenSubgroup`, `Papers.«arxiv-2105.06128».conjHom`,
  `Papers.«arxiv-2105.06128».conjTwistRep`, `Papers.«arxiv-2105.06128».conjTwistObj`:
  conjugation open subgroup `U_w = U ∩ w U w⁻¹` and twisted representation `w_* σ`.
* `Papers.«arxiv-2105.06128».indDoubleCosetEquiv`, `Papers.«arxiv-2105.06128».mackeyLinearEquiv`,
  `Papers.«arxiv-2105.06128».indTargetRightRep`, `Papers.«arxiv-2105.06128».mackeyObj`,
  `Papers.«arxiv-2105.06128».mackeyIso`: double-coset Mackey decomposition and `U_r`-equivariance.
* `Papers.«arxiv-2105.06128».frobEvalOne`, `Papers.«arxiv-2105.06128».frobRecSecondEquiv`,
  `Papers.«arxiv-2105.06128».frobRecSecondEquiv_comm_right_iff`: second Frobenius reciprocity
  and `U_r`-equivariance compatibility.

## Source correspondence

* `main.tex`:
  * Section 4: `indDoubleCosetEquiv`, `mackeyIso` (`f:mackey`), `frobEvalOne`,
    `frobRecSecondEquiv` (`f:frob2`, `f:frob2iso`).

## Formalization notes

None.
-/

public section

open CategoryTheory
open scoped Pointwise Topology DirectSum

universe u v w

namespace Papers.arxiv_2105_06128

/-! ### 4. Mackey Decomposition -/

section MackeyDecomposition

section DoubleCosetTransversal
variable {G : Type v} [Group G]

theorem mem_doubleCoset_iff {U : Subgroup G} {w g : G} :
    g ∈ (U : Set G) * ({w} : Set G) * (U : Set G) ↔ ∃ u₁ ∈ U, ∃ u₂ ∈ U, u₁ * w * u₂ = g := by
  constructor
  · rintro ⟨_, ⟨u₁, hu₁, x, hx, rfl⟩, u₂, hu₂, rfl⟩
    rw [Set.mem_singleton_iff.mp hx]; exact ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩; exact ⟨u₁ * w, ⟨u₁, hu₁, w, rfl, rfl⟩, u₂, hu₂, rfl⟩

theorem mem_self_doubleCoset (U : Subgroup G) (w : G) :
    w ∈ (U : Set G) * ({w} : Set G) * (U : Set G) :=
  mem_doubleCoset_iff.mpr ⟨1, U.one_mem, 1, U.one_mem, by simp⟩

/-- A subset `W ⊆ G` is a set of double-coset representatives for `U` in `G` if every `g : G`
belongs to `(U : Set G) * {(w : G)} * (U : Set G)` for a unique `w : W`. -/
def IsDoubleCosetTransversal (U : Subgroup G) (W : Set G) : Prop :=
  ∀ g : G, ∃! w : W, g ∈ (U : Set G) * ({(w : G)} : Set G) * (U : Set G)

theorem isDoubleCosetTransversal_iff {U : Subgroup G} {W : Set G} :
    IsDoubleCosetTransversal U W ↔
      ∀ g : G, ∃! w : W, g ∈ (U : Set G) * ({(w : G)} : Set G) * (U : Set G) := by rfl

private def doubleCosetSetoid (U : Subgroup G) : Setoid G where
  r a b := ∃ u₁ ∈ U, ∃ u₂ ∈ U, u₁ * a * u₂ = b
  iseqv :=
    { refl := fun _ ↦ ⟨1, U.one_mem, 1, U.one_mem, by simp⟩
      symm := fun ⟨u₁, hu₁, u₂, hu₂, h⟩ ↦
        ⟨u₁⁻¹, U.inv_mem hu₁, u₂⁻¹, U.inv_mem hu₂, by rw [← h]; group⟩
      trans := fun ⟨u₁, hu₁, u₂, hu₂, h₁⟩ ⟨v₁, hv₁, v₂, hv₂, h₂⟩ ↦
        ⟨v₁ * u₁, U.mul_mem hv₁ hu₁, u₂ * v₂, U.mul_mem hu₂ hv₂, by rw [← h₂, ← h₁]; group⟩ }

/-- Every subgroup `U ≤ G` admits a double-coset transversal `W ⊆ G`. -/
theorem exists_doubleCosetTransversal (U : Subgroup G) :
    ∃ W : Set G, IsDoubleCosetTransversal U W := by
  refine ⟨Set.range (Quotient.out (s := doubleCosetSetoid U)), fun g ↦ ?_⟩
  let q : Quotient (doubleCosetSetoid U) := Quotient.mk (doubleCosetSetoid U) g
  refine ⟨⟨q.out, q, rfl⟩, mem_doubleCoset_iff.mpr (Quotient.exact (Quotient.out_eq q)), ?_⟩
  rintro ⟨_, q', rfl⟩ hmem; apply Subtype.ext
  have hq : q' = q := by
    rw [← Quotient.out_eq q']; exact Quotient.sound (mem_doubleCoset_iff.mp hmem)
  rw [hq]

private noncomputable def wOf {U : Subgroup G} {W : Set G}
    (hW : IsDoubleCosetTransversal U W) (g : G) : W := (hW g).choose

private theorem mem_wOf {U : Subgroup G} {W : Set G}
    (hW : IsDoubleCosetTransversal U W) (g : G) :
    g ∈ (U : Set G) * ({(wOf hW g : G)} : Set G) * (U : Set G) := (hW g).choose_spec.1

private theorem eq_wOf_of_mem {U : Subgroup G} {W : Set G}
    (hW : IsDoubleCosetTransversal U W) {g : G} {w : W}
    (hg : g ∈ (U : Set G) * ({(w : G)} : Set G) * (U : Set G)) : w = wOf hW g :=
  (hW g).choose_spec.2 w hg

private noncomputable def wOfCoset {U : Subgroup G} {W : Set G}
    (hW : IsDoubleCosetTransversal U W) : G ⧸ U → W :=
  Quotient.lift (wOf hW) fun a b hab ↦ by
    have hrel : a⁻¹ * b ∈ U := QuotientGroup.leftRel_apply.mp hab
    obtain ⟨u₁, hu₁, u₂, hu₂, ha⟩ := mem_doubleCoset_iff.mp (mem_wOf hW a)
    exact eq_wOf_of_mem hW (mem_doubleCoset_iff.mpr ⟨u₁, hu₁, u₂ * (a⁻¹ * b), U.mul_mem hu₂ hrel,
      by rw [← mul_assoc, ha, mul_inv_cancel_left]⟩)

end DoubleCosetTransversal

section ConjTwistAndMackey
variable {k : Type u} [CommRing k] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- The open subgroup `U_w = U ∩ w U w⁻¹` viewed as an open subgroup of `U`. -/
@[expose] def conjInterOpenSubgroup (U : OpenSubgroup G) (w : G) : OpenSubgroup U where
  carrier := {u : U | w⁻¹ * (u : G) * w ∈ U}
  mul_mem' {u₁ u₂} h₁ h₂ := by
    have heq : w⁻¹ * ((u₁ * u₂ : U) : G) * w =
        (w⁻¹ * (u₁ : G) * w) * (w⁻¹ * (u₂ : G) * w) := by simp [mul_assoc]
    change w⁻¹ * ((u₁ * u₂ : U) : G) * w ∈ U; rw [heq]; exact U.mul_mem h₁ h₂
  one_mem' := by change w⁻¹ * ((1 : U) : G) * w ∈ U; simp
  inv_mem' {u} h := by
    have heq : w⁻¹ * ((u⁻¹ : U) : G) * w = (w⁻¹ * (u : G) * w)⁻¹ := by simp [mul_assoc]
    change w⁻¹ * ((u⁻¹ : U) : G) * w ∈ U; rw [heq]; exact U.inv_mem h
  isOpen' := U.isOpen.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)

@[simp, grind =] theorem mem_conjInterOpenSubgroup_iff (U : OpenSubgroup G) (w : G) (u : U) :
    u ∈ conjInterOpenSubgroup U w ↔ w⁻¹ * (u : G) * w ∈ U := by rfl

/-- The conjugation homomorphism `conjInterOpenSubgroup U w →* U` sending `u ↦ w⁻¹ * u * w`. -/
@[expose] def conjHom (U : OpenSubgroup G) (w : G) : conjInterOpenSubgroup U w →* U where
  toFun u := ⟨w⁻¹ * ((u : U) : G) * w, (mem_conjInterOpenSubgroup_iff U w u.1).mp u.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])

@[simp, grind =] theorem coe_conjHom_apply (U : OpenSubgroup G) (w : G)
    (u : conjInterOpenSubgroup U w) :
    ((conjHom U w u : U) : G) = w⁻¹ * ((u : U) : G) * w := by rfl

theorem continuous_conjHom (U : OpenSubgroup G) (w : G) : Continuous (conjHom U w) :=
  Continuous.subtype_mk
    ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
      continuous_const) _

/-- Twisted representation `w_* σ` of `U_w`, where `u : U_w` acts via `conjHom U w u`. -/
@[expose] def conjTwistRep (U : OpenSubgroup G) (w : G) {Y : Type*} [AddCommGroup Y] [Module k Y]
    (σ : Representation k U Y) : Representation k (conjInterOpenSubgroup U w) Y :=
  σ.comp (conjHom U w)

@[simp, grind =] theorem conjTwistRep_apply (U : OpenSubgroup G) (w : G) {Y : Type*}
    [AddCommGroup Y] [Module k Y] (σ : Representation k U Y) (u : conjInterOpenSubgroup U w)
    (y : Y) : conjTwistRep U w σ u y = σ (conjHom U w u) y := by rfl

theorem isSmooth_conjTwistRep (U : OpenSubgroup G) (w : G) {Y : Type*} [AddCommGroup Y]
    [Module k Y] {σ : Representation k U Y} (hσ : σ.IsSmooth) :
    (conjTwistRep U w σ).IsSmooth :=
  isSmooth_comp_of_continuous hσ (conjHom U w) (continuous_conjHom U w)

/-- Twisted smooth `U_w`-representation `w_* Y` bundled in `ModG k (conjInterOpenSubgroup U w)`. -/
abbrev conjTwistObj (U : OpenSubgroup G) (w : G) (Y : ModG k U) :
    ModG k (conjInterOpenSubgroup U w) :=
  ⟨Rep.of (conjTwistRep U w Y.obj.ρ), isSmooth_conjTwistRep U w Y.property⟩

omit [IsTopologicalGroup G] in
/-- The `k`-submodule `ind_{U_ℓ}^{(U w U)_ℓ}(Y)` of `indLeftSubmodule U σ` consisting of functions
supported in the double coset `U w U`. -/
def indDoubleCosetSubmodule (U : OpenSubgroup G) {Y : Type*} [AddCommGroup Y] [Module k Y]
    (σ : Representation k U Y) (w : G) : Submodule k (indLeftSubmodule U σ) where
  carrier := {φ : indLeftSubmodule U σ |
    Function.support (φ : G → Y) ⊆ (U : Set G) * ({w} : Set G) * (U : Set G)}
  zero_mem' := by simp
  add_mem' {φ₁ φ₂} h₁ h₂ := (Function.support_add φ₁.1 φ₂.1).trans (Set.union_subset h₁ h₂)
  smul_mem' c φ h := fun g hg ↦ h fun h0 ↦ hg (by
    change c • (φ : G → Y) g = 0; rw [h0, smul_zero])

omit [IsTopologicalGroup G] in
@[simp] theorem mem_indDoubleCosetSubmodule_iff (U : OpenSubgroup G) {Y : Type*} [AddCommGroup Y]
    [Module k Y] (σ : Representation k U Y) (w : G) (φ : indLeftSubmodule U σ) :
    φ ∈ indDoubleCosetSubmodule U σ w ↔
      Function.support (φ : G → Y) ⊆ (U : Set G) * ({w} : Set G) * (U : Set G) := by rfl

omit [IsTopologicalGroup G] in
/-- The `U_ℓ`-representation on `indDoubleCosetSubmodule U σ w`. -/
def indDoubleCosetRep (U : OpenSubgroup G) {Y : Type*} [AddCommGroup Y] [Module k Y]
    (σ : Representation k U Y) (w : G) :
    Representation k U (indDoubleCosetSubmodule U σ w) where
  toFun u₀ :=
    { toFun := fun φ ↦ ⟨indLeftRep U σ (u₀ : G) φ.1,
        (mem_indDoubleCosetSubmodule_iff U σ w _).mpr fun g hg ↦ by
          have hg' : (u₀ : G)⁻¹ * g ∈ Function.support (φ.1 : G → Y) := by
            intro h0; exact hg (by rw [coe_indLeftRep_apply, h0])
          obtain ⟨u₁, hu₁, u₂, hu₂, hmul⟩ := mem_doubleCoset_iff.mp
            ((mem_indDoubleCosetSubmodule_iff U σ w φ).mp φ.2 hg')
          exact mem_doubleCoset_iff.mpr ⟨(u₀ : G) * u₁, U.mul_mem u₀.2 hu₁, u₂, hu₂,
            by rw [mul_assoc, mul_assoc, ← mul_assoc u₁, hmul, mul_inv_cancel_left]⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  map_one' := LinearMap.ext fun _ ↦ Subtype.ext (by simp)
  map_mul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (by simp [map_mul])

private def cosetMapMulW (U : OpenSubgroup G) (w : G) :
    U ⧸ (conjInterOpenSubgroup U w).toSubgroup → G ⧸ U.toSubgroup :=
  Quotient.lift (fun u : U ↦ QuotientGroup.mk ((u : G) * w)) fun u₁ u₂ hrel ↦ by
    have hmem : u₁⁻¹ * u₂ ∈ conjInterOpenSubgroup U w := QuotientGroup.leftRel_apply.mp hrel
    refine Quotient.sound <| QuotientGroup.leftRel_apply.mpr ?_
    have heq : ((u₁ : G) * w)⁻¹ * ((u₂ : G) * w) = w⁻¹ * ((u₁⁻¹ * u₂ : U) : G) * w := by
      simp [mul_assoc]
    rw [heq]; exact (mem_conjInterOpenSubgroup_iff U w (u₁⁻¹ * u₂)).mp hmem

private theorem cosetMapMulW_injective (U : OpenSubgroup G) (w : G) :
    Function.Injective (cosetMapMulW U w) := by
  intro q₁ q₂
  induction q₁ using Quotient.inductionOn with | h u₁ => ?_
  induction q₂ using Quotient.inductionOn with | h u₂ => ?_
  intro heq
  have hrel : ((u₁ : G) * w)⁻¹ * ((u₂ : G) * w) ∈ U :=
    QuotientGroup.leftRel_apply.mp (Quotient.exact heq)
  refine Quotient.sound <| QuotientGroup.leftRel_apply.mpr ?_
  change u₁⁻¹ * u₂ ∈ conjInterOpenSubgroup U w
  rw [mem_conjInterOpenSubgroup_iff]
  have hmul : w⁻¹ * ((u₁⁻¹ * u₂ : U) : G) * w = ((u₁ : G) * w)⁻¹ * ((u₂ : G) * w) := by
    simp [mul_assoc]
  rwa [hmul]

private theorem restrictMulW_mem (U : OpenSubgroup G) {Y : Type*} [AddCommGroup Y] [Module k Y]
    (σ : Representation k U Y) (w : G) (φ : indLeftSubmodule U σ) :
    (fun u : U ↦ (φ : G → Y) ((u : G) * w)) ∈
      indLeftSubmodule (conjInterOpenSubgroup U w) (conjTwistRep U w σ) := by
  rw [mem_indLeftSubmodule_iff]
  refine ⟨fun u v ↦ ?_, ?_⟩
  · have hmul : ((u * (v : U) : U) : G) * w = ((u : G) * w) * (conjHom U w v : G) := by
      simp [mul_assoc]
    rw [hmul, indLeftSubmodule_apply_mul_right φ ((u : G) * w) (conjHom U w v),
      ← map_inv (conjHom U w) v]
    rfl
  · refine Set.Finite.of_finite_image ?_ (cosetMapMulW_injective U w).injOn
    refine (indLeftSubmodule_finite_coset_support φ).subset ?_
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨(u : G) * w, hu, rfl⟩

private theorem indDoubleCosetInv_wellDef (U : OpenSubgroup G) {Y : Type*} [AddCommGroup Y]
    [Module k Y] (σ : Representation k U Y) (w : G)
    (ψ : indLeftSubmodule (conjInterOpenSubgroup U w) (conjTwistRep U w σ))
    {u₁ u₂ u₁' u₂' : U} (heq : (u₁ : G) * w * (u₂ : G) = (u₁' : G) * w * (u₂' : G)) :
    σ u₂⁻¹ (ψ.1 u₁) = σ u₂'⁻¹ (ψ.1 u₁') := by
  have hv_eq : w⁻¹ * ((u₁⁻¹ * u₁' : U) : G) * w = ((u₂ * u₂'⁻¹ : U) : G) := by
    calc
      w⁻¹ * ((u₁⁻¹ * u₁' : U) : G) * w = w⁻¹ * (u₁ : G)⁻¹ * ((u₁' : G) * w * (u₂' : G)) *
          (u₂' : G)⁻¹ := by simp [mul_assoc]
      _ = w⁻¹ * (u₁ : G)⁻¹ * ((u₁ : G) * w * (u₂ : G)) * (u₂' : G)⁻¹ := by rw [← heq]
      _ = ((u₂ * u₂'⁻¹ : U) : G) := by simp [mul_assoc]
  let v : conjInterOpenSubgroup U w := ⟨u₁⁻¹ * u₁', by
    rw [mem_conjInterOpenSubgroup_iff, hv_eq]; exact (u₂ * u₂'⁻¹).2⟩
  have hconj : conjHom U w v = u₂ * u₂'⁻¹ := Subtype.ext hv_eq
  have hu₁' : u₁' = u₁ * (v : U) := Subtype.ext (by simp [v])
  rw [hu₁', indLeftSubmodule_apply_mul_right ψ u₁ v, conjTwistRep_apply,
    map_inv (conjHom U w) v, hconj, mul_inv_rev, inv_inv, ← mul_apply_eq_comp, ← map_mul]
  congr 2; group

private noncomputable def indDoubleCosetInvFun (U : OpenSubgroup G) {Y : Type*} [AddCommGroup Y]
    [Module k Y] (σ : Representation k U Y) (w : G)
    (ψ : indLeftSubmodule (conjInterOpenSubgroup U w) (conjTwistRep U w σ)) (g : G) : Y := by
  classical
  exact if hg : g ∈ (U : Set G) * ({w} : Set G) * (U : Set G) then
    let h := mem_doubleCoset_iff.mp hg
    σ ⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1⟩⁻¹ (ψ.1 ⟨h.choose, h.choose_spec.1⟩)
  else 0

private theorem indDoubleCosetInvFun_eq_of_mul (U : OpenSubgroup G) {Y : Type*} [AddCommGroup Y]
    [Module k Y] (σ : Representation k U Y) (w : G)
    (ψ : indLeftSubmodule (conjInterOpenSubgroup U w) (conjTwistRep U w σ))
    (u₁ u₂ : U) :
    indDoubleCosetInvFun U σ w ψ ((u₁ : G) * w * (u₂ : G)) = σ u₂⁻¹ (ψ.1 u₁) := by
  classical
  have hg : (u₁ : G) * w * (u₂ : G) ∈ (U : Set G) * ({w} : Set G) * (U : Set G) :=
    mem_doubleCoset_iff.mpr ⟨u₁, u₁.2, u₂, u₂.2, rfl⟩
  dsimp only [indDoubleCosetInvFun]; rw [dite_eq_left hg]
  exact indDoubleCosetInv_wellDef U σ w ψ (mem_doubleCoset_iff.mp hg).choose_spec.2.choose_spec.2

private theorem indDoubleCosetInvFun_eq_zero_of_notMem (U : OpenSubgroup G) {Y : Type*}
    [AddCommGroup Y] [Module k Y] (σ : Representation k U Y) (w : G)
    (ψ : indLeftSubmodule (conjInterOpenSubgroup U w) (conjTwistRep U w σ))
    {g : G} (hg : g ∉ (U : Set G) * ({w} : Set G) * (U : Set G)) :
    indDoubleCosetInvFun U σ w ψ g = 0 := by
  classical dsimp only [indDoubleCosetInvFun]; rw [dite_eq_right hg]

private theorem indDoubleCosetInvFun_mem (U : OpenSubgroup G) {Y : Type*} [AddCommGroup Y]
    [Module k Y] (σ : Representation k U Y) (w : G)
    (ψ : indLeftSubmodule (conjInterOpenSubgroup U w) (conjTwistRep U w σ)) :
    indDoubleCosetInvFun U σ w ψ ∈ indLeftSubmodule U σ := by
  rw [mem_indLeftSubmodule_iff]; refine ⟨fun g u ↦ ?_, ?_⟩
  · by_cases hg : g ∈ (U : Set G) * ({w} : Set G) * (U : Set G)
    · obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_doubleCoset_iff.mp hg
      have hmul : (u₁ : G) * w * (u₂ : G) * (u : G) =
          (⟨u₁, hu₁⟩ : U) * w * ((⟨u₂, hu₂⟩ * u : U) : G) := by simp [mul_assoc]
      rw [hmul, indDoubleCosetInvFun_eq_of_mul U σ w ψ ⟨u₁, hu₁⟩ (⟨u₂, hu₂⟩ * u),
        indDoubleCosetInvFun_eq_of_mul U σ w ψ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩,
        mul_inv_rev, map_mul, mul_apply_eq_comp]
    · have hgu : g * (u : G) ∉ (U : Set G) * ({w} : Set G) * (U : Set G) := fun hm ↦ by
        obtain ⟨u₁, hu₁, u₂, hu₂, heq⟩ := mem_doubleCoset_iff.mp hm
        exact hg <| mem_doubleCoset_iff.mpr ⟨u₁, hu₁, u₂ * (u : G)⁻¹,
          U.mul_mem hu₂ (U.inv_mem u.2), by rw [← mul_assoc, heq, mul_inv_cancel_right]⟩
      rw [indDoubleCosetInvFun_eq_zero_of_notMem U σ w ψ hg,
        indDoubleCosetInvFun_eq_zero_of_notMem U σ w ψ hgu, map_zero]
  · refine ((indLeftSubmodule_finite_coset_support ψ).image (cosetMapMulW U w)).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    have hg_dc : g ∈ (U : Set G) * ({w} : Set G) * (U : Set G) := by
      by_contra hnot; exact hg (indDoubleCosetInvFun_eq_zero_of_notMem U σ w ψ hnot)
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_doubleCoset_iff.mp hg_dc
    have hu₁_supp : (⟨u₁, hu₁⟩ : U) ∈ Function.support ψ.1 := fun h0 ↦ hg <| by
      rw [indDoubleCosetInvFun_eq_of_mul U σ w ψ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩, h0, map_zero]
    refine ⟨QuotientGroup.mk ⟨u₁, hu₁⟩, ⟨⟨u₁, hu₁⟩, hu₁_supp, rfl⟩, ?_⟩
    exact Quotient.sound (QuotientGroup.leftRel_apply.mpr (by simpa [mul_assoc] using hu₂))

/-- Double-coset Mackey isomorphism
`ind_{U_ℓ}^{(U w U)_ℓ}(Y) ≃ ind_{(U_w)_ℓ}^{U_ℓ}(w_* Y)` sending `φ ↦ (u ↦ φ(u * w))`. -/
noncomputable def indDoubleCosetEquiv (U : OpenSubgroup G) {Y : Type*} [AddCommGroup Y]
    [Module k Y] (σ : Representation k U Y) (w : G) :
    (indDoubleCosetRep U σ w).Equiv
      (indLeftRep (conjInterOpenSubgroup U w) (conjTwistRep U w σ)) where
  toLinearEquiv :=
    { toFun := fun φ ↦ ⟨fun u : U ↦ φ.1.1 ((u : G) * w), restrictMulW_mem U σ w φ.1⟩
      invFun := fun ψ ↦ ⟨⟨indDoubleCosetInvFun U σ w ψ, indDoubleCosetInvFun_mem U σ w ψ⟩,
        (mem_indDoubleCosetSubmodule_iff U σ w _).mpr fun g hg ↦ by
          by_contra hnot; exact hg (indDoubleCosetInvFun_eq_zero_of_notMem U σ w ψ hnot)⟩
      left_inv := fun φ ↦ Subtype.ext <| Subtype.ext <| funext fun g ↦ by
        by_cases hg : g ∈ (U : Set G) * ({w} : Set G) * (U : Set G)
        · obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_doubleCoset_iff.mp hg
          change indDoubleCosetInvFun U σ w _ (u₁ * w * u₂) = φ.1.1 (u₁ * w * u₂)
          rw [indDoubleCosetInvFun_eq_of_mul U σ w _ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩]
          exact (indLeftSubmodule_apply_mul_right φ.1 (u₁ * w) ⟨u₂, hu₂⟩).symm
        · change indDoubleCosetInvFun U σ w _ g = φ.1.1 g
          rw [indDoubleCosetInvFun_eq_zero_of_notMem U σ w _ hg]; symm
          by_contra hne; exact hg ((mem_indDoubleCosetSubmodule_iff U σ w φ).mp φ.2 hne)
      right_inv := fun ψ ↦ Subtype.ext <| funext fun u ↦ by
        change indDoubleCosetInvFun U σ w ψ ((u : G) * w) = ψ.1 u
        have hmul : (u : G) * w = (u : G) * w * ((1 : U) : G) := by simp
        rw [hmul, indDoubleCosetInvFun_eq_of_mul U σ w ψ u 1, inv_one, map_one, one_apply_eq_self]
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  isIntertwining' u₀ := LinearMap.ext fun φ ↦ Subtype.ext <| funext fun u ↦ by
    change ((indDoubleCosetRep U σ w u₀ φ).1 : G → Y) ((u : G) * w) =
      (indLeftRep (conjInterOpenSubgroup U w) (conjTwistRep U w σ) u₀
        ⟨fun u' : U ↦ φ.1.1 ((u' : G) * w), _⟩ : U → Y) u
    rw [coe_indLeftRep_apply]
    change (indLeftRep U σ (u₀ : G) φ.1 : G → Y) ((u : G) * w) = _
    rw [coe_indLeftRep_apply]
    simp [mul_assoc]

@[simp] theorem coe_indDoubleCosetEquiv_apply (U : OpenSubgroup G) {Y : Type*} [AddCommGroup Y]
    [Module k Y] (σ : Representation k U Y) (w : G) (φ : indDoubleCosetSubmodule U σ w) (u : U) :
    (indDoubleCosetEquiv U σ w φ : U → Y) u = (φ.1 : G → Y) ((u : G) * w) := by rfl

private def mackeyToSummand (U : OpenSubgroup G) {Y : Type w} [AddCommGroup Y] [Module k Y]
    (σ : Representation k U Y) (x : G) :
    indLeftSubmodule U σ →ₗ[k] indLeftSubmodule (conjInterOpenSubgroup U x) (conjTwistRep U x σ)
    where
  toFun φ := ⟨fun u : U ↦ φ.1 ((u : G) * x), restrictMulW_mem U σ x φ⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)

private theorem mackey_supp_fin (U : OpenSubgroup G) {Y : Type w}
    [AddCommGroup Y] [Module k Y] (σ : Representation k U Y) {W : Set G}
    (hW : IsDoubleCosetTransversal U.toSubgroup W) (φ : indLeftSubmodule U σ) :
    ({x : W | mackeyToSummand U σ x.1 φ ≠ 0}).Finite := by
  refine ((indLeftSubmodule_finite_coset_support φ).image (wOfCoset hW)).subset ?_
  rintro x hx
  have hex : ∃ u : U, φ.1 ((u : G) * x.1) ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : mackeyToSummand U σ x.1 φ = 0 := Subtype.ext (funext hall)
    exact hx h0
  obtain ⟨u, hu⟩ := hex
  refine ⟨QuotientGroup.mk ((u : G) * x.1), ⟨(u : G) * x.1, hu, rfl⟩, ?_⟩
  change wOf hW ((u : G) * x.1) = x
  exact (eq_wOf_of_mem hW (mem_doubleCoset_iff.mpr ⟨u, u.2, 1, U.one_mem, mul_one _⟩)).symm

private noncomputable def mackeyFwdFun (U : OpenSubgroup G) {Y : Type w}
    [AddCommGroup Y] [Module k Y] (σ : Representation k U Y) {W : Set G}
    (hW : IsDoubleCosetTransversal U.toSubgroup W) (φ : indLeftSubmodule U σ) :
    ⨁ x : W, indLeftSubmodule (conjInterOpenSubgroup U x.1) (conjTwistRep U x.1 σ) := by
  classical
  exact DFinsupp.mk (mackey_supp_fin U σ hW φ).toFinset fun x ↦ mackeyToSummand U σ x.1.1 φ

private theorem mackeyFwdFun_apply (U : OpenSubgroup G) {Y : Type w}
    [AddCommGroup Y] [Module k Y] (σ : Representation k U Y) {W : Set G}
    (hW : IsDoubleCosetTransversal U.toSubgroup W) (φ : indLeftSubmodule U σ) (x : W) :
    mackeyFwdFun U σ hW φ x = mackeyToSummand U σ x.1 φ := by
  classical
  dsimp only [mackeyFwdFun]; rw [DFinsupp.mk_apply]; split_ifs with hmem
  · rfl
  · symm; simpa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hmem

/-- Full Mackey `k`-linear isomorphism
`ind_{U_ℓ}^{G_ℓ}(Y) ≃ₗ[k] ⨁ x : W, ind_{(U_x)_ℓ}^{U_ℓ}(x_* Y)` sending
`φ ↦ (u ↦ φ((u : G) * x))_x`. -/
noncomputable def mackeyLinearEquiv (U : OpenSubgroup G) {Y : Type w} [AddCommGroup Y]
    [Module k Y] (σ : Representation k U Y) (W : Set G)
    (hW : IsDoubleCosetTransversal U.toSubgroup W) :
    indLeftSubmodule U σ ≃ₗ[k]
      ⨁ x : W, indLeftSubmodule (conjInterOpenSubgroup U x.1) (conjTwistRep U x.1 σ) := by
  classical
  let M : W → Type (max w v) := fun x ↦
    indLeftSubmodule (conjInterOpenSubgroup U x.1) (conjTwistRep U x.1 σ)
  let fromSummand : ∀ x : W, M x →ₗ[k] indLeftSubmodule U σ := fun x ↦
    (indDoubleCosetSubmodule U σ x.1).subtype.comp
      (indDoubleCosetEquiv U σ x.1).symm.toLinearEquiv.toLinearMap
  let bwd : (⨁ x : W, M x) →ₗ[k] indLeftSubmodule U σ :=
    DirectSum.toModule k W (indLeftSubmodule U σ) fromSummand
  let fwd : indLeftSubmodule U σ →ₗ[k] ⨁ x : W, M x :=
    { toFun := mackeyFwdFun U σ hW
      map_add' := fun φ₁ φ₂ ↦ DFinsupp.ext fun x ↦ by
        rw [DFinsupp.coe_add, Pi.add_apply, mackeyFwdFun_apply, mackeyFwdFun_apply,
          mackeyFwdFun_apply]
        exact map_add (mackeyToSummand U σ x.1) φ₁ φ₂
      map_smul' := fun c φ ↦ DFinsupp.ext fun x ↦ by
        rw [RingHom.id_apply, DFinsupp.coe_smul, Pi.smul_apply, mackeyFwdFun_apply,
          mackeyFwdFun_apply]
        exact map_smul (mackeyToSummand U σ x.1) c φ }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · refine LinearMap.ext fun Ψ ↦ ?_
    induction Ψ using DirectSum.induction_on with
    | zero => simp
    | of x ψ =>
      change fwd (bwd (DirectSum.lof k W M x ψ)) = DirectSum.lof k W M x ψ
      rw [DirectSum.toModule_lof]
      refine DFinsupp.ext fun x' ↦ ?_
      change mackeyFwdFun U σ hW (fromSummand x ψ) x' = DirectSum.lof k W M x ψ x'
      rw [mackeyFwdFun_apply]
      by_cases hxx : x' = x
      · subst hxx; rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
        exact (indDoubleCosetEquiv U σ x'.1).apply_symm_apply ψ
      · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hxx]
        apply Subtype.ext; funext u
        have hnot : (u : G) * x'.1 ∉ (U : Set G) * ({x.1} : Set G) * (U : Set G) := fun hm ↦
          hxx <| (eq_wOf_of_mem hW (mem_doubleCoset_iff.mpr
            ⟨u, u.2, 1, U.one_mem, mul_one _⟩)).trans (eq_wOf_of_mem hW hm).symm
        exact indDoubleCosetInvFun_eq_zero_of_notMem U σ x.1 ψ hnot
    | add a b iha ihb => simp [map_add, iha, ihb]
  · refine LinearMap.ext fun φ ↦ Subtype.ext <| funext fun g ↦ ?_
    change (bwd (fwd φ) : G → Y) g = φ.1 g
    have hsum : bwd (fwd φ) = ∑ x ∈ (fwd φ).support, fromSummand x (fwd φ x) := by
      change DFinsupp.sumAddHom (fun x : W ↦ (fromSummand x).toAddMonoidHom) (fwd φ) = _
      rw [DFinsupp.sumAddHom_apply, DFinsupp.sum]; rfl
    rw [hsum]
    have heval : ∀ s : Finset W,
        ((∑ x ∈ s, fromSummand x (fwd φ x) : indLeftSubmodule U σ) : G → Y) g =
          ∑ x ∈ s, ((fromSummand x (fwd φ x) : indLeftSubmodule U σ) : G → Y) g := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => simp [Finset.sum_insert ha]
    rw [heval]
    let x₀ : W := wOf hW g
    obtain ⟨u₁, hu₁, u₂, hu₂, hg_eq⟩ := mem_doubleCoset_iff.mp (mem_wOf hW g)
    have hother : ∀ x : W, x ≠ x₀ →
        ((fromSummand x (fwd φ x) : indLeftSubmodule U σ) : G → Y) g = 0 := fun x hne ↦
      indDoubleCosetInvFun_eq_zero_of_notMem U σ x.1 (fwd φ x) fun hm ↦ hne (eq_wOf_of_mem hW hm)
    by_cases hx₀ : x₀ ∈ (fwd φ).support
    · rw [Finset.sum_eq_single x₀ (fun x _ hne ↦ hother x hne) (fun habs ↦ False.elim (habs hx₀))]
      change indDoubleCosetInvFun U σ x₀.1 (mackeyFwdFun U σ hW φ x₀) g = φ.1 g
      rw [mackeyFwdFun_apply, ← hg_eq,
        indDoubleCosetInvFun_eq_of_mul U σ x₀.1 (mackeyToSummand U σ x₀.1 φ) ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩]
      exact (indLeftSubmodule_apply_mul_right φ (u₁ * x₀.1) ⟨u₂, hu₂⟩).symm
    · rw [Finset.sum_eq_zero fun x hx ↦ hother x (fun h ↦ hx₀ (h ▸ hx))]
      have hzero : fwd φ x₀ = 0 := DFinsupp.notMem_support_iff.mp hx₀
      change mackeyFwdFun U σ hW φ x₀ = 0 at hzero
      rw [mackeyFwdFun_apply] at hzero
      have hu₁0 : φ.1 (u₁ * x₀.1) = 0 :=
        congrArg (fun ψ : M x₀ ↦ ψ.1 ⟨u₁, hu₁⟩) hzero
      change 0 = φ.1 g
      rw [← hg_eq]
      change 0 = φ.1 (u₁ * x₀.1 * u₂)
      rw [indLeftSubmodule_apply_mul_right φ (u₁ * x₀.1) ⟨u₂, hu₂⟩, hu₁0, map_zero]

@[simp, grind =] theorem coe_mackeyLinearEquiv_apply (U : OpenSubgroup G) {Y : Type w}
    [AddCommGroup Y] [Module k Y] (σ : Representation k U Y) (W : Set G)
    (hW : IsDoubleCosetTransversal U.toSubgroup W) (φ : indLeftSubmodule U σ) (x : W) (u : U) :
    (mackeyLinearEquiv U σ W hW φ x : U → Y) u = (φ : G → Y) ((u : G) * x.1) := by
  change (mackeyFwdFun U σ hW φ x : U → Y) u = _
  rw [mackeyFwdFun_apply]
  rfl

/-- `U_ℓ`-equivariance of `mackeyLinearEquiv`. -/
theorem mackeyLinearEquiv_indLeftRep (U : OpenSubgroup G) {Y : Type w} [AddCommGroup Y]
    [Module k Y] (σ : Representation k U Y) (W : Set G)
    (hW : IsDoubleCosetTransversal U.toSubgroup W) (u₀ : U) (φ : indLeftSubmodule U σ) :
    mackeyLinearEquiv U σ W hW (indLeftRep U σ (u₀ : G) φ) =
      Representation.directSum
        (fun x : W ↦ indLeftRep (conjInterOpenSubgroup U x.1) (conjTwistRep U x.1 σ))
        u₀ (mackeyLinearEquiv U σ W hW φ) := by
  classical
  refine DFinsupp.ext fun x ↦ Subtype.ext <| funext fun u ↦ ?_
  rw [coe_mackeyLinearEquiv_apply, coe_indLeftRep_apply,
    Representation.directSum_apply, DirectSum.lmap_apply, coe_indLeftRep_apply,
    coe_mackeyLinearEquiv_apply]
  simp [mul_assoc]

variable (k G) in
/-- Pointwise `U_r`-action on `ind_{(U_w)_ℓ}^{U_ℓ}(w_* C^∞(U, k))` induced by `rightRegularRep`. -/
@[expose] def indTargetRightRep (U : OpenSubgroup G) (w : G) :
    Representation k U
      (indLeftSubmodule (conjInterOpenSubgroup U w) (conjTwistRep U w (leftRegularRep k U))) where
  toFun v :=
    { toFun := fun ψ ↦ ⟨fun u ↦ rightRegularRep k U v (ψ.1 u),
        mem_indLeftSubmodule_iff.mpr ⟨fun u u' ↦ by
          rw [indLeftSubmodule_apply_mul_right ψ u u', conjTwistRep_apply, conjTwistRep_apply,
            leftRegularRep_comm_rightRegularRep],
          (indLeftSubmodule_finite_coset_support ψ).subset <| Set.image_mono fun u hu h0 ↦
            hu (by dsimp; rw [h0, map_zero])⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add _ _ _)
      map_smul' := fun c ψ ↦ Subtype.ext (funext fun u ↦ by
        change rightRegularRep k U v (c • ψ.1 u) = c • rightRegularRep k U v (ψ.1 u)
        rw [map_smul]) }
  map_one' := LinearMap.ext fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
  map_mul' _ _ := LinearMap.ext fun ψ ↦ Subtype.ext (funext fun u ↦ by
    change rightRegularRep k U (_ * _) (ψ.1 u) =
      rightRegularRep k U _ (rightRegularRep k U _ (ψ.1 u))
    rw [map_mul, mul_apply_eq_comp])

@[simp] theorem coe_indTargetRightRep_apply (U : OpenSubgroup G) (w : G) (v : U)
    (ψ : indLeftSubmodule (conjInterOpenSubgroup U w) (conjTwistRep U w (leftRegularRep k U)))
    (u : U) :
    (indTargetRightRep k G U w v ψ : U → SmoothCompactlySupported U k) u =
      rightRegularRep k U v ((ψ : U → SmoothCompactlySupported U k) u) := rfl

/-- `U_r`-equivariance of `mackeyLinearEquiv` for `σ = leftRegularRep k U`. -/
theorem mackeyLinearEquiv_indRightAction (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (W : Set G) (hW : IsDoubleCosetTransversal U.toSubgroup W) (v : U)
    (φ : indLeftSubmodule U (leftRegularRep k U)) :
    mackeyLinearEquiv U (leftRegularRep k U) W hW (indRightAction k G U hU (v : G) φ) =
      Representation.directSum (fun x : W ↦ indTargetRightRep k G U x.1) v
        (mackeyLinearEquiv U (leftRegularRep k U) W hW φ) := by
  classical
  refine DFinsupp.ext fun x ↦ Subtype.ext <| funext fun u ↦ ?_
  rw [coe_mackeyLinearEquiv_apply, coe_indRightAction_of_mem U hU v φ,
    Representation.directSum_apply, DirectSum.lmap_apply, coe_indTargetRightRep_apply,
    coe_mackeyLinearEquiv_apply]

section MackeyModG
variable (k G) [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- Target direct sum `⨁ x : W, ind_{(U_x)_ℓ}^{U_ℓ}(x_* C^∞(U, k))` bundled in `ModG k U`. -/
noncomputable abbrev mackeyObj (U : OpenSubgroup G) (W : Set G) : ModG k U :=
  ⟨Rep.of (Representation.directSum fun x : W ↦
      indLeftRep (conjInterOpenSubgroup U x.1) (conjTwistRep U x.1 (leftRegularRep k U))),
    (Representation.isSmooth_directSum_iff (ρ := fun x : W ↦
      indLeftRep (conjInterOpenSubgroup U x.1)
        (conjTwistRep U x.1 (leftRegularRep k U)))).mpr fun (x : W) ↦
      isSmooth_indLeftRep (conjInterOpenSubgroup U x.1)
        (isSmooth_conjTwistRep U x.1 isSmooth_leftRegularRep)⟩

private noncomputable def mackeyRepEquiv (U : OpenSubgroup G) (W : Set G)
    (hW : IsDoubleCosetTransversal U.toSubgroup W) :
    Representation.Equiv
      ((indLeftRep U (leftRegularRep k U)).comp U.toSubgroup.subtype)
      (Representation.directSum fun x : W ↦
        indLeftRep (conjInterOpenSubgroup U x.1) (conjTwistRep U x.1 (leftRegularRep k U))) where
  toLinearEquiv := mackeyLinearEquiv U (leftRegularRep k U) W hW
  isIntertwining' u₀ := LinearMap.ext fun φ ↦
    mackeyLinearEquiv_indLeftRep U (leftRegularRep k U) W hW u₀ φ

/-- Mackey isomorphism `resModG U (indLeftObj k G U (ccSmoothLeftObj k U)) ≅ mackeyObj k G U W`
in `ModG k U`. -/
noncomputable def mackeyIso (U : OpenSubgroup G) (W : Set G)
    (hW : IsDoubleCosetTransversal U.toSubgroup W) :
    resModG U (indLeftObj k G U (ccSmoothLeftObj k U)) ≅ mackeyObj k G U W where
  hom := ObjectProperty.homMk <| Rep.ofHom (mackeyRepEquiv k G U W hW).toIntertwiningMap
  inv := ObjectProperty.homMk <| Rep.ofHom (mackeyRepEquiv k G U W hW).symm.toIntertwiningMap
  hom_inv_id := Rep.Smooth.hom_ext_apply fun φ ↦
    (mackeyLinearEquiv U (leftRegularRep k U) W hW).symm_apply_apply φ
  inv_hom_id := Rep.Smooth.hom_ext_apply fun Ψ ↦
    (mackeyLinearEquiv U (leftRegularRep k U) W hW).apply_symm_apply Ψ

@[simp] theorem mackeyIso_hom_apply (U : OpenSubgroup G) (W : Set G)
    (hW : IsDoubleCosetTransversal U.toSubgroup W)
    (φ : indLeftSubmodule U (leftRegularRep k U)) :
    (mackeyIso k G U W hW).hom.hom.hom φ = mackeyLinearEquiv U (leftRegularRep k U) W hW φ := by
  rfl

@[simp] theorem mackeyIso_inv_apply (U : OpenSubgroup G) (W : Set G)
    (hW : IsDoubleCosetTransversal U.toSubgroup W)
    (Ψ : (mackeyObj k G U W).obj.V) :
    (mackeyIso k G U W hW).inv.hom.hom Ψ =
      (mackeyLinearEquiv U (leftRegularRep k U) W hW).symm Ψ := by
  rfl

end MackeyModG
end ConjTwistAndMackey
end MackeyDecomposition

/-! ### 5. Second Frobenius Reciprocity -/

section SecondFrobeniusReciprocity
variable {k : Type u} [CommRing k] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- Evaluation at `1 : U` as an `H`-equivariant morphism
`resModG H (indLeftObj k U H Y) ⟶ Y` in `ModG k H`. -/
def frobEvalOne {U : OpenSubgroup G} (H : OpenSubgroup U) (Y : ModG k H) :
    resModG H (indLeftObj k U H Y) ⟶ Y :=
  ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap :=
        { toFun := fun φ ↦ (φ : U → Y.obj.V) 1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      isIntertwining' := fun v ↦ LinearMap.ext fun φ ↦ by
        change (indLeftRep H Y.obj.ρ (v : U) φ : U → Y.obj.V) 1 = Y.obj.ρ v (φ.1 1)
        rw [coe_indLeftRep_apply]
        have hmul : (v : U)⁻¹ * 1 = (1 : U) * ((v⁻¹ : H) : U) := by simp
        rw [hmul, indLeftSubmodule_apply_mul_right φ 1 v⁻¹, inv_inv] }

@[simp] theorem frobEvalOne_apply {U : OpenSubgroup G} (H : OpenSubgroup U) (Y : ModG k H)
    (φ : indLeftSubmodule H Y.obj.ρ) :
    (frobEvalOne H Y).hom.hom φ = (φ : U → Y.obj.V) 1 := by rfl

private def frobRecSecondToFun {U : OpenSubgroup G} (H : OpenSubgroup U) (X : ModG k U)
    (Y : ModG k H) (β : X ⟶ indLeftObj k U H Y) : resModG H X ⟶ Y :=
  resModGMap H β ≫ frobEvalOne H Y

private def frobRecSecondInvFun {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    (H : OpenSubgroup U) (X : ModG k U) (Y : ModG k H) (γ : resModG H X ⟶ Y) :
    X ⟶ indLeftObj k U H Y :=
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have : DiscreteTopology (U ⧸ H.toSubgroup) := QuotientGroup.discreteTopology_iff.mpr H.isOpen
  have : Finite (U ⧸ H.toSubgroup) :=
    Set.finite_univ_iff.mp
      (isCompact_univ : IsCompact (Set.univ : Set (U ⧸ H.toSubgroup))).finite_of_discrete
  ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap :=
        { toFun := fun x ↦ ⟨fun u : U ↦ γ.hom.hom (X.obj.ρ u⁻¹ x),
            mem_indLeftSubmodule_iff.mpr ⟨fun u v ↦ by
              have hmul : (u * (v : U))⁻¹ = ((v⁻¹ : H) : U) * u⁻¹ := by simp
              rw [hmul, map_mul, mul_apply_eq_comp]
              exact Rep.hom_comm_apply γ.hom v⁻¹ (X.obj.ρ u⁻¹ x),
              Set.toFinite _⟩⟩
          map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by simp
          map_smul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by simp }
      isIntertwining' := fun u₀ ↦ LinearMap.ext fun x ↦ Subtype.ext <| funext fun u ↦ by
        change γ.hom.hom (X.obj.ρ u⁻¹ (X.obj.ρ u₀ x)) =
          (indLeftRep H Y.obj.ρ u₀ ⟨fun u' : U ↦ γ.hom.hom (X.obj.ρ u'⁻¹ x),
            mem_indLeftSubmodule_iff.mpr ⟨fun u' v ↦ by
              have hmul : (u' * (v : U))⁻¹ = ((v⁻¹ : H) : U) * u'⁻¹ := by simp
              rw [hmul, map_mul, mul_apply_eq_comp]
              exact Rep.hom_comm_apply γ.hom v⁻¹ (X.obj.ρ u'⁻¹ x),
              Set.toFinite _⟩⟩ : U → Y.obj.V) u
        rw [coe_indLeftRep_apply]
        change γ.hom.hom (X.obj.ρ u⁻¹ (X.obj.ρ u₀ x)) = γ.hom.hom (X.obj.ρ (u₀⁻¹ * u)⁻¹ x)
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_rev, inv_inv] }

/-- Second Frobenius Reciprocity for an open subgroup `H ≤ U` of a compact open subgroup `U ≤ G`:
`Hom_{Mod(U_ℓ)}(X, ind_H^U(Y)) ≃ₗ[k] Hom_{Mod(H_ℓ)}(res_H^U X, Y)` sending `β ↦ (x ↦ β x 1)`. -/
def frobRecSecondEquiv {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    (H : OpenSubgroup U) (X : ModG k U) (Y : ModG k H) :
    (X ⟶ indLeftObj k U H Y) ≃ₗ[k] (resModG H X ⟶ Y) where
  toFun := frobRecSecondToFun H X Y
  invFun := frobRecSecondInvFun hU H X Y
  left_inv β := Rep.Smooth.hom_ext_apply fun x ↦ Subtype.ext <| funext fun u ↦ by
    have hL : ((frobRecSecondInvFun hU H X Y (frobRecSecondToFun H X Y β)).hom.hom x :
        U → Y.obj.V) u = (β.hom.hom (X.obj.ρ u⁻¹ x) : U → Y.obj.V) 1 := by
      change (frobEvalOne H Y).hom.hom ((resModGMap H β).hom.hom (X.obj.ρ u⁻¹ x)) = _
      rw [frobEvalOne_apply, resModGMap_apply]
    rw [hL, Rep.hom_comm_apply β.hom u⁻¹ x]
    change (indLeftRep H Y.obj.ρ u⁻¹ (β.hom.hom x) : U → Y.obj.V) 1 = _
    rw [coe_indLeftRep_apply, inv_inv, mul_one]
  right_inv γ := Rep.Smooth.hom_ext_apply fun x ↦ by
    have hL : (frobRecSecondToFun H X Y (frobRecSecondInvFun hU H X Y γ)).hom.hom x =
        γ.hom.hom (X.obj.ρ (1 : U)⁻¹ x) := by
      change (frobEvalOne H Y).hom.hom
        ((resModGMap H (frobRecSecondInvFun hU H X Y γ)).hom.hom x) = _
      rw [frobEvalOne_apply, resModGMap_apply]; rfl
    rw [hL, inv_one, map_one, one_apply_eq_self]
  map_add' β₁ β₂ := Rep.Smooth.hom_ext_apply fun x ↦ by
    change (frobEvalOne H Y).hom.hom ((resModGMap H (β₁ + β₂)).hom.hom x) =
      (frobEvalOne H Y).hom.hom ((resModGMap H β₁).hom.hom x) +
        (frobEvalOne H Y).hom.hom ((resModGMap H β₂).hom.hom x)
    rw [frobEvalOne_apply, frobEvalOne_apply, frobEvalOne_apply,
      resModGMap_apply, resModGMap_apply, resModGMap_apply]
    rfl
  map_smul' c β := Rep.Smooth.hom_ext_apply fun x ↦ by
    change (frobEvalOne H Y).hom.hom ((resModGMap H (c • β)).hom.hom x) =
      c • (frobEvalOne H Y).hom.hom ((resModGMap H β).hom.hom x)
    rw [frobEvalOne_apply, frobEvalOne_apply, resModGMap_apply, resModGMap_apply]
    rfl

@[simp, grind =] theorem frobRecSecondEquiv_apply_apply {U : OpenSubgroup G}
    (hU : IsCompact (U : Set G)) (H : OpenSubgroup U) (X : ModG k U) (Y : ModG k H)
    (β : X ⟶ indLeftObj k U H Y) (x : X.obj.V) :
    (frobRecSecondEquiv hU H X Y β).hom.hom x = (β.hom.hom x : U → Y.obj.V) 1 := by
  have heq : (frobRecSecondEquiv hU H X Y β).hom.hom x =
      (frobEvalOne H Y).hom.hom ((resModGMap H β).hom.hom x) := rfl
  rw [heq, frobEvalOne_apply, resModGMap_apply]

@[simp, grind =] theorem coe_frobRecSecondEquiv_symm_apply {U : OpenSubgroup G}
    (hU : IsCompact (U : Set G)) (H : OpenSubgroup U) (X : ModG k U) (Y : ModG k H)
    (γ : resModG H X ⟶ Y) (x : X.obj.V) (u : U) :
    ((frobRecSecondEquiv hU H X Y).symm γ |>.hom.hom x : U → Y.obj.V) u =
      γ.hom.hom (X.obj.ρ u⁻¹ x) := by rfl

/-- For `X = ccSmoothLeftObj k U` and `Y = conjTwistObj U w (ccSmoothLeftObj k U)`,
`frobRecSecondEquiv` preserves `U_r`-equivariance in both directions. -/
theorem frobRecSecondEquiv_comm_right_iff [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (w : G)
    (β : ccSmoothLeftObj k U ⟶
      indLeftObj k U (conjInterOpenSubgroup U w) (conjTwistObj U w (ccSmoothLeftObj k U)))
    (v : U) :
    (∀ f, β.hom.hom (rightRegularRep k U v f) = indTargetRightRep k G U w v (β.hom.hom f)) ↔
      (∀ f, (frobRecSecondEquiv hU (conjInterOpenSubgroup U w) (ccSmoothLeftObj k U)
          (conjTwistObj U w (ccSmoothLeftObj k U)) β).hom.hom (rightRegularRep k U v f) =
        rightRegularRep k U v ((frobRecSecondEquiv hU (conjInterOpenSubgroup U w)
          (ccSmoothLeftObj k U) (conjTwistObj U w (ccSmoothLeftObj k U)) β).hom.hom f)) := by
  let e := frobRecSecondEquiv hU (conjInterOpenSubgroup U w) (ccSmoothLeftObj k U)
    (conjTwistObj U w (ccSmoothLeftObj k U))
  refine ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · change (e β).hom.hom (rightRegularRep k U v f) =
      rightRegularRep k U v ((e β).hom.hom f)
    rw [frobRecSecondEquiv_apply_apply, frobRecSecondEquiv_apply_apply, h f,
      coe_indTargetRightRep_apply]
  · have hsymm : β = e.symm (e β) := (e.symm_apply_apply β).symm
    rw [hsymm]; apply Subtype.ext; funext u
    rw [coe_frobRecSecondEquiv_symm_apply, coe_indTargetRightRep_apply,
      coe_frobRecSecondEquiv_symm_apply]
    change (e β).hom.hom (leftRegularRep k U u⁻¹ (rightRegularRep k U v f)) =
      rightRegularRep k U v ((e β).hom.hom (leftRegularRep k U u⁻¹ f))
    rw [leftRegularRep_comm_rightRegularRep, h]

end SecondFrobeniusReciprocity

end Papers.arxiv_2105_06128
