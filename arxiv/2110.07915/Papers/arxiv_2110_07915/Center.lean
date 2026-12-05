module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Huajun Lu, Yu Ye, Chi Zhang,
   "Centers of multilinear forms and applications", arXiv:2110.07915,
   https://arxiv.org/abs/2110.07915, DOI: https://doi.org/10.1016/j.laa.2023.05.012. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Multilinear.Derivation
public import PaperLib.LinearAlgebra.Multilinear.Radical
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Centers, Joint Radicals, and Commutativity for Multilinear Maps and Forms

Given a `d`-linear map `Θ : (Fin d → V) →ₘₗ[k] T` on a `k`-module `V` with values in a `k`-module
`T` (with `d`-linear forms corresponding to the specialization `T = k`), this module develops the
center algebra `Z(V, T, Θ)`, centrality criteria, the joint radical and quotient reduction, and
commutativity of the center for jointly nondegenerate `d`-linear maps with `3 ≤ d`.

## Main declarations

* `centerSubmodule`, `center`, `IsCentral`:
  the center submodule `Z(V, T, Θ) ≤ Module.End k V`, its `k`-subalgebra structure for
  `3 ≤ d`, conjugation equivalence under domain `LinearEquiv`, and centrality
  `Nonempty (center Θ hd ≃ₐ[k] k)` together with `⊥` and `finrank = 1` criteria.
* `jointRadical`, `IsJointNondegenerate`, `quotientJointRadical`:
  the joint radical `⨅ i, Θ.slotRadical i`, joint nondegeneracy `jointRadical Θ = ⊥`,
  invariance under invertible linear maps and injective postcomposition, and nondegenerate
  descent to `V ⧸ jointRadical Θ`.
* `mul_comm_of_mem_center`, `IsJointNondegenerate.commRingCenter`, `center_mul_comm`,
  `form_center_mul_comm`: commutativity of the center of a jointly nondegenerate `d`-linear map
  (`3 ≤ d`) and its diamond-free `CommRing` enrichment.

## Source correspondence

Corresponds to `main.tex`:
* `\label{cc}`, `\label{cmm}`: `centerSubmodule`, `center`, `IsCentral`,
  `isCentral_iff_center_eq_bot`, `isCentral_iff_finrank_centerSubmodule_eq_one`,
  `isCentral_of_finrank_eq_one`.
* `\eqref{rad}`, `\label{mm}` (2): `jointRadical`, `IsJointNondegenerate`,
  `quotientJointRadical`, `isJointNondegenerate_quotientJointRadical`.
* `\label{cd}` (1), `\label{mcd}` (1): `mul_comm_of_mem_center`,
  `IsJointNondegenerate.commRingCenter`, `center_mul_comm`, `form_center_mul_comm`.
-/

@[expose] public section

namespace Papers.arxiv_2110_07915

open MultilinearMap

/-! ### Combinatorial index helpers -/

private theorem exists_ne_and_ne_of_three_le {d : ℕ} (hd : 3 ≤ d) (i j : Fin d) :
    ∃ l : Fin d, l ≠ i ∧ l ≠ j := by
  have hcard : ({i, j} : Finset (Fin d)).card < (Finset.univ : Finset (Fin d)).card := by
    have hle : ({i, j} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  exact ⟨l, hl.1, hl.2⟩

/-! ### 1. Centers of multilinear maps and forms -/

section CenterSemiring

variable {k V T : Type*} {d : ℕ} [CommSemiring k] [AddCommMonoid V] [Module k V]
  [AddCommMonoid T] [Module k T]

/-- The **center submodule** `Z(V, T, Θ)` of a `d`-linear map `Θ : (Fin d → V) →ₘₗ[k] T`,
consisting of all `k`-linear endomorphisms `φ : Module.End k V` whose single-slot action on `Θ` is
independent of the chosen slot. -/
def centerSubmodule (Θ : (Fin d → V) →ₘₗ[k] T) : Submodule k (Module.End k V) where
  carrier := {φ : Module.End k V |
    ∀ (i j : Fin d) (v : Fin d → V),
      Θ (Function.update v i (φ (v i))) = Θ (Function.update v j (φ (v j)))}
  zero_mem' i j v := by
    simp only [LinearMap.zero_apply]
    rw [Θ.map_coord_zero i (Function.update_self i 0 v),
      Θ.map_coord_zero j (Function.update_self j 0 v)]
  add_mem' {φ ψ} hφ hψ i j v := by
    simp only [LinearMap.add_apply, Θ.map_update_add, hφ i j v, hψ i j v]
  smul_mem' c {φ} hφ i j v := by
    simp only [LinearMap.smul_apply, Θ.map_update_smul, hφ i j v]

theorem centerSubmodule_def (Θ : (Fin d → V) →ₘₗ[k] T) :
    (centerSubmodule Θ : Set (Module.End k V)) =
      {φ : Module.End k V |
        ∀ (i j : Fin d) (v : Fin d → V),
          Θ (Function.update v i (φ (v i))) = Θ (Function.update v j (φ (v j)))} :=
  rfl

@[simp, grind =]
theorem mem_centerSubmodule_iff {Θ : (Fin d → V) →ₘₗ[k] T} {φ : Module.End k V} :
    φ ∈ centerSubmodule Θ ↔
      ∀ (i j : Fin d) (v : Fin d → V),
        Θ (Function.update v i (φ (v i))) = Θ (Function.update v j (φ (v j))) :=
  Iff.rfl

/-- Characterization of `centerSubmodule` via single-slot precomposition
`MultilinearMap.compSlot`. -/
theorem mem_centerSubmodule_iff_compSlot {Θ : (Fin d → V) →ₘₗ[k] T} {φ : Module.End k V} :
    φ ∈ centerSubmodule Θ ↔ ∀ i j : Fin d, compSlot i φ Θ = compSlot j φ Θ := by
  simp only [mem_centerSubmodule_iff, MultilinearMap.ext_iff, compSlot_apply]

theorem id_mem_centerSubmodule (Θ : (Fin d → V) →ₘₗ[k] T) :
    LinearMap.id ∈ centerSubmodule Θ := by
  intro i j v
  simp

theorem one_mem_centerSubmodule (Θ : (Fin d → V) →ₘₗ[k] T) :
    (1 : Module.End k V) ∈ centerSubmodule Θ :=
  id_mem_centerSubmodule Θ

theorem smul_mem_centerSubmodule (Θ : (Fin d → V) →ₘₗ[k] T) (c : k) {φ : Module.End k V}
    (hφ : φ ∈ centerSubmodule Θ) : c • φ ∈ centerSubmodule Θ :=
  (centerSubmodule Θ).smul_mem c hφ

theorem algebraMap_mem_centerSubmodule (Θ : (Fin d → V) →ₘₗ[k] T) (c : k) :
    algebraMap k (Module.End k V) c ∈ centerSubmodule Θ := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact smul_mem_centerSubmodule Θ c (one_mem_centerSubmodule Θ)

@[simp]
theorem zero_centerSubmodule :
    centerSubmodule (0 : (Fin d → V) →ₘₗ[k] T) = ⊤ := by
  ext φ
  simp

theorem le_centerSubmodule_smul (Θ : (Fin d → V) →ₘₗ[k] T) (c : k) :
    centerSubmodule Θ ≤ centerSubmodule (c • Θ) := by
  intro φ hφ i j v
  simp only [smul_apply, mem_centerSubmodule_iff.mp hφ i j v]

theorem centerSubmodule_smul_of_isUnit (Θ : (Fin d → V) →ₘₗ[k] T) {c : k} (hc : IsUnit c) :
    centerSubmodule (c • Θ) = centerSubmodule Θ := by
  refine le_antisymm ?_ (le_centerSubmodule_smul Θ c)
  obtain ⟨u, rfl⟩ := hc
  intro φ hφ
  have h := le_centerSubmodule_smul ((u : k) • Θ) (↑u⁻¹ : k) hφ
  rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h

theorem centerSubmodule_compMultilinearMap_of_injective {S : Type*} [AddCommMonoid S] [Module k S]
    (ψ : S →ₗ[k] T) (hψ : Function.Injective ψ) (Δ : (Fin d → V) →ₘₗ[k] S) :
    centerSubmodule (ψ.compMultilinearMap Δ) = centerSubmodule Δ := by
  ext φ
  simp only [mem_centerSubmodule_iff, LinearMap.compMultilinearMap_apply, hψ.eq_iff]

/-- Single-slot precompositions of `φ * ψ` and `ψ * φ` coincide on any `d`-linear map with `3 ≤ d`
whenever `φ, ψ ∈ centerSubmodule Θ`. -/
theorem compSlot_mul_eq_of_mem_centerSubmodule {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d)
    {φ ψ : Module.End k V} (hφ : φ ∈ centerSubmodule Θ) (hψ : ψ ∈ centerSubmodule Θ)
    (i : Fin d) :
    compSlot i (φ * ψ) Θ = compSlot i (ψ * φ) Θ := by
  have hφc := mem_centerSubmodule_iff_compSlot.mp hφ
  have hψc := mem_centerSubmodule_iff_compSlot.mp hψ
  obtain ⟨j, _, hji⟩ := exists_ne_and_ne_of_three_le hd i i
  obtain ⟨l, hli, hlj⟩ := exists_ne_and_ne_of_three_le hd i j
  calc
    compSlot i (φ * ψ) Θ = compSlot i ψ (compSlot i φ Θ) :=
      (compSlot_comp_same i ψ φ Θ).symm
    _ = compSlot i ψ (compSlot j φ Θ) := by rw [hφc i j]
    _ = compSlot j φ (compSlot i ψ Θ) := compSlot_comp_of_ne hji.symm ψ φ Θ
    _ = compSlot j φ (compSlot l ψ Θ) := by rw [hψc i l]
    _ = compSlot l ψ (compSlot j φ Θ) := compSlot_comp_of_ne hlj.symm φ ψ Θ
    _ = compSlot l ψ (compSlot i φ Θ) := by rw [hφc j i]
    _ = compSlot i φ (compSlot l ψ Θ) := compSlot_comp_of_ne hli ψ φ Θ
    _ = compSlot i φ (compSlot i ψ Θ) := by rw [hψc l i]
    _ = compSlot i (ψ * φ) Θ := compSlot_comp_same i φ ψ Θ

/-- For `3 ≤ d`, `centerSubmodule Θ` is closed under endomorphism multiplication. -/
theorem mul_mem_centerSubmodule {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d)
    {φ ψ : Module.End k V} (hφ : φ ∈ centerSubmodule Θ) (hψ : ψ ∈ centerSubmodule Θ) :
    φ * ψ ∈ centerSubmodule Θ := by
  rw [mem_centerSubmodule_iff_compSlot]
  have hφc := mem_centerSubmodule_iff_compSlot.mp hφ
  have hψc := mem_centerSubmodule_iff_compSlot.mp hψ
  intro i j
  obtain ⟨l, hli, hlj⟩ := exists_ne_and_ne_of_three_le hd i j
  calc
    compSlot i (φ * ψ) Θ = compSlot i ψ (compSlot i φ Θ) :=
      (compSlot_comp_same i ψ φ Θ).symm
    _ = compSlot i ψ (compSlot l φ Θ) := by rw [hφc i l]
    _ = compSlot l φ (compSlot i ψ Θ) := compSlot_comp_of_ne hli.symm ψ φ Θ
    _ = compSlot l φ (compSlot j ψ Θ) := by rw [hψc i j]
    _ = compSlot j ψ (compSlot l φ Θ) := compSlot_comp_of_ne hlj φ ψ Θ
    _ = compSlot j ψ (compSlot j φ Θ) := by rw [hφc l j]
    _ = compSlot j (φ * ψ) Θ := compSlot_comp_same j ψ φ Θ

/-- The **center subalgebra** `Z(V, T, Θ) ≤ Module.End k V` of a `d`-linear map `Θ` for `3 ≤ d`,
whose underlying `k`-submodule is `centerSubmodule Θ`. -/
def center (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) : Subalgebra k (Module.End k V) where
  __ := centerSubmodule Θ
  one_mem' := one_mem_centerSubmodule Θ
  mul_mem' hφ hψ := mul_mem_centerSubmodule hd hφ hψ
  algebraMap_mem' := algebraMap_mem_centerSubmodule Θ

theorem center_def (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) :
    (center Θ hd : Set (Module.End k V)) = centerSubmodule Θ :=
  rfl

@[simp, grind =]
theorem mem_center_iff {Θ : (Fin d → V) →ₘₗ[k] T} {hd : 3 ≤ d} {φ : Module.End k V} :
    φ ∈ center Θ hd ↔
      ∀ (i j : Fin d) (v : Fin d → V),
        Θ (Function.update v i (φ (v i))) = Θ (Function.update v j (φ (v j))) :=
  Iff.rfl

theorem mem_center_iff_mem_centerSubmodule {Θ : (Fin d → V) →ₘₗ[k] T} {hd : 3 ≤ d}
    {φ : Module.End k V} :
    φ ∈ center Θ hd ↔ φ ∈ centerSubmodule Θ :=
  Iff.rfl

@[simp]
theorem toSubmodule_center (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) :
    Subalgebra.toSubmodule (center Θ hd) = centerSubmodule Θ :=
  rfl

@[simp]
theorem zero_center (hd : 3 ≤ d) :
    center (0 : (Fin d → V) →ₘₗ[k] T) hd = ⊤ := by
  ext φ
  simp

theorem center_smul_of_isUnit (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) {c : k} (hc : IsUnit c) :
    center (c • Θ) hd = center Θ hd :=
  Subalgebra.toSubmodule_injective (centerSubmodule_smul_of_isUnit Θ hc)

theorem center_compMultilinearMap_of_injective {S : Type*} [AddCommMonoid S] [Module k S]
    (ψ : S →ₗ[k] T) (hψ : Function.Injective ψ) (Δ : (Fin d → V) →ₘₗ[k] S) (hd : 3 ≤ d) :
    center (ψ.compMultilinearMap Δ) hd = center Δ hd :=
  Subalgebra.toSubmodule_injective (centerSubmodule_compMultilinearMap_of_injective ψ hψ Δ)

/-- Applying the same central endomorphism `b ∈ center Θ hd` across all `d` slots equals applying
`b ^ d` in any single slot `i₀`. -/
theorem map_pow_mem_center {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d) (b : center Θ hd)
    (i₀ : Fin d) (v : Fin d → V) :
    Θ (fun r ↦ (b : Module.End k V) (v r)) =
      Θ (Function.update v i₀ (((b ^ d : center Θ hd) : Module.End k V) (v i₀))) := by
  have hfin : ∀ (s : Finset (Fin d)) (w : Fin d → V),
      Θ (fun r ↦ if r ∈ s then (b : Module.End k V) (w r) else w r) =
        Θ (Function.update w i₀ (((b ^ s.card : center Θ hd) : Module.End k V) (w i₀))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro w
      simp
    | insert j t hj ih =>
      intro w
      have hfun : (fun r ↦ if r ∈ insert j t then (b : Module.End k V) (w r) else w r) =
          fun r ↦
            if r ∈ t then (b : Module.End k V) (Function.update w j ((b : Module.End k V) (w j)) r)
            else Function.update w j ((b : Module.End k V) (w j)) r := by
        ext r
        rcases eq_or_ne r j with rfl | hrj
        · simp [hj]
        · simp [hrj]
      rw [hfun, ih (Function.update w j ((b : Module.End k V) (w j))),
        Finset.card_insert_of_notMem hj]
      rcases eq_or_ne j i₀ with rfl | hji
      · rw [Function.update_self, Function.update_idem, pow_succ, Subalgebra.coe_mul]
        simp only [mul_apply_eq_comp]
      · rw [Function.update_of_ne hji.symm, Function.update_comm hji]
        have hbt : (b : Module.End k V) (w j) =
            (b : Module.End k V)
              (Function.update w i₀ (((b ^ t.card : center Θ hd) : Module.End k V) (w i₀)) j) := by
          rw [Function.update_of_ne hji]
        rw [hbt, mem_center_iff.mp b.2 j i₀, Function.update_self, Function.update_idem,
          pow_succ', Subalgebra.coe_mul]
        simp only [mul_apply_eq_comp]
  simpa using hfin Finset.univ v

/-- Base-change `k`-algebra isomorphism of centers induced by a `k`-linear equivalence
`e : U ≃ₗ[k] V`. -/
def centerEquivOfLinearEquiv {U : Type*} [AddCommMonoid U] [Module k U]
    (e : U ≃ₗ[k] V) (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) :
    center (Θ.compLinearMap fun _ ↦ e.toLinearMap) hd ≃ₐ[k] center Θ hd where
  toFun φ := ⟨e.conj φ.1, by
    intro i j v
    have h := mem_center_iff.mp φ.2 i j (fun r ↦ e.symm (v r))
    simp only [compLinearMap_apply, LinearEquiv.coe_coe] at h
    have hupd (l : Fin d) :
        (fun r ↦ e (Function.update (fun s ↦ e.symm (v s)) l (φ.1 (e.symm (v l))) r)) =
          Function.update v l ((e.conj φ.1) (v l)) := by
      ext r
      rcases eq_or_ne r l with rfl | hrl <;> simp [LinearEquiv.conj_apply, *]
    simpa only [hupd] using h⟩
  invFun ψ := ⟨e.symm.conj ψ.1, by
    intro i j u
    have h := mem_center_iff.mp ψ.2 i j (fun r ↦ e (u r))
    have hupd (l : Fin d) :
        (fun r ↦ e (Function.update u l ((e.symm.conj ψ.1) (u l)) r)) =
          Function.update (fun s ↦ e (u s)) l (ψ.1 (e (u l))) := by
      ext r
      rcases eq_or_ne r l with rfl | hrl <;> simp [LinearEquiv.conj_apply, *]
    simp only [compLinearMap_apply, LinearEquiv.coe_coe]
    simpa only [hupd] using h⟩
  left_inv φ := Subtype.ext (by ext x; simp)
  right_inv ψ := Subtype.ext (by ext x; simp)
  map_mul' _ _ := Subtype.ext (by ext x; simp)
  map_add' _ _ := Subtype.ext (by ext x; simp)
  commutes' _ := Subtype.ext (LinearMap.ext fun x ↦ by
    simp [Algebra.algebraMap_eq_smul_one, LinearEquiv.conj_apply])

@[simp]
theorem coe_centerEquivOfLinearEquiv_apply {U : Type*} [AddCommMonoid U] [Module k U]
    (e : U ≃ₗ[k] V) (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d)
    (φ : center (Θ.compLinearMap fun _ ↦ e.toLinearMap) hd) :
    ((centerEquivOfLinearEquiv e Θ hd φ : center Θ hd) : Module.End k V) = e.conj φ.1 :=
  rfl

@[simp]
theorem coe_centerEquivOfLinearEquiv_symm_apply {U : Type*} [AddCommMonoid U] [Module k U]
    (e : U ≃ₗ[k] V) (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) (ψ : center Θ hd) :
    (((centerEquivOfLinearEquiv e Θ hd).symm ψ :
      center (Θ.compLinearMap fun _ ↦ e.toLinearMap) hd) : Module.End k U) = e.symm.conj ψ.1 :=
  rfl

/-- A `d`-linear map `Θ` (`3 ≤ d`) is **central** when its center `k`-algebra `center Θ hd` is
isomorphic as a `k`-algebra to the ground ring `k`. -/
def IsCentral (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) : Prop :=
  Nonempty (center Θ hd ≃ₐ[k] k)

theorem isCentral_def (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) :
    IsCentral Θ hd ↔ Nonempty (center Θ hd ≃ₐ[k] k) :=
  Iff.rfl

theorem isCentral_iff {Θ : (Fin d → V) →ₘₗ[k] T} {hd : 3 ≤ d} :
    IsCentral Θ hd ↔ Nonempty (center Θ hd ≃ₐ[k] k) :=
  Iff.rfl

theorem isCentral_smul_of_isUnit (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) {c : k}
    (hc : IsUnit c) : IsCentral (c • Θ) hd ↔ IsCentral Θ hd := by
  rw [isCentral_iff, isCentral_iff, center_smul_of_isUnit Θ hd hc]

theorem isCentral_compMultilinearMap_of_injective {S : Type*} [AddCommMonoid S] [Module k S]
    (ψ : S →ₗ[k] T) (hψ : Function.Injective ψ) (Δ : (Fin d → V) →ₘₗ[k] S) (hd : 3 ≤ d) :
    IsCentral (ψ.compMultilinearMap Δ) hd ↔ IsCentral Δ hd := by
  rw [isCentral_iff, isCentral_iff, center_compMultilinearMap_of_injective ψ hψ Δ hd]

theorem isCentral_compLinearMap_equiv {U : Type*} [AddCommMonoid U] [Module k U]
    (e : U ≃ₗ[k] V) (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) :
    IsCentral (Θ.compLinearMap fun _ ↦ e.toLinearMap) hd ↔ IsCentral Θ hd := by
  refine ⟨fun ⟨h⟩ ↦ ⟨(centerEquivOfLinearEquiv e Θ hd).symm.trans h⟩,
    fun ⟨h⟩ ↦ ⟨(centerEquivOfLinearEquiv e Θ hd).trans h⟩⟩

end CenterSemiring

section CenterField

variable {k V T : Type*} {d : ℕ} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup T] [Module k T]

/-- Over a field `k` and nontrivial vector space `V`, `Θ` is central if and only if
`center Θ hd = ⊥` (the subalgebra of scalar multiples of `id_V`). -/
theorem isCentral_iff_center_eq_bot [Nontrivial V] (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) :
    IsCentral Θ hd ↔ center Θ hd = ⊥ := by
  have _ : FaithfulSMul k (Module.End k V) :=
    (faithfulSMul_iff_algebraMap_injective k (Module.End k V)).mpr
      fun c₁ c₂ h ↦ by
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        have hv' : c₁ • v = c₂ • v := congrArg (fun f : Module.End k V ↦ f v) h
        exact smul_left_injective k hv hv'
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hbot ↦ ?_⟩
  · have hsurj : Function.Surjective (Algebra.ofId k (center Θ hd)) := fun y ↦
      ⟨e y, e.injective (by simp)⟩
    rw [eq_bot_iff]
    intro φ hφ
    obtain ⟨c, hc⟩ := hsurj ⟨φ, hφ⟩
    rw [Algebra.mem_bot, Set.mem_range]
    exact ⟨c, congrArg Subtype.val hc⟩
  · have htop : (⊥ : Subalgebra k (Module.End k V)) ≃ₐ[k] center Θ hd :=
      Subalgebra.equivOfEq _ _ hbot.symm
    exact ⟨htop.symm.trans (Algebra.botEquiv k (Module.End k V))⟩

/-- Over a field `k` and nontrivial vector space `V`, `Θ` is central if and only if
`Module.finrank k centerSubmodule Θ = 1`. -/
theorem isCentral_iff_finrank_centerSubmodule_eq_one [Nontrivial V]
    (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) :
    IsCentral Θ hd ↔ Module.finrank k (centerSubmodule Θ) = 1 := by
  have hinj : Function.Injective (algebraMap k (Module.End k V)) := fun c₁ c₂ h ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact smul_left_injective k hv (congrArg (fun f : Module.End k V ↦ f v) h)
  rw [isCentral_iff_center_eq_bot Θ hd, ← toSubmodule_center Θ hd]
  have hbot : (⊥ : Subalgebra k (Module.End k V)).toSubmodule =
      LinearMap.range (Algebra.linearMap k (Module.End k V)) := by
    ext φ
    simp [Algebra.mem_bot, Set.mem_range, LinearMap.mem_range]
  have hle : LinearMap.range (Algebra.linearMap k (Module.End k V)) ≤
      (center Θ hd).toSubmodule := by
    rw [← hbot]
    exact Subalgebra.toSubmodule.monotone (bot_le : ⊥ ≤ center Θ hd)
  have hr1 : Module.finrank k (LinearMap.range (Algebra.linearMap k (Module.End k V))) = 1 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self]
  refine ⟨fun h ↦ ?_, fun h1 ↦ ?_⟩
  · rw [h, hbot, hr1]
  · have _ : Module.Finite k (center Θ hd).toSubmodule := Module.finite_of_finrank_eq_succ h1
    rw [← Subalgebra.toSubmodule_injective.eq_iff, hbot]
    exact (Submodule.eq_of_le_of_finrank_eq hle (hr1.trans h1.symm)).symm

/-- Sufficient condition for centrality on any nontrivial vector space:
`finrank k (center Θ hd) = 1` implies `IsCentral Θ hd`. -/
theorem isCentral_of_finrank_eq_one [Nontrivial V] {Θ : (Fin d → V) →ₘₗ[k] T} {hd : 3 ≤ d}
    (h1 : Module.finrank k (center Θ hd) = 1) : IsCentral Θ hd :=
  (isCentral_iff_finrank_centerSubmodule_eq_one Θ hd).mpr h1

end CenterField

/-! ### 2. Joint radical and nondegeneracy -/

section JointRadicalSemiring

variable {k V T : Type*} {d : ℕ} [CommSemiring k] [AddCommMonoid V] [Module k V]
  [AddCommMonoid T] [Module k T]

/-- The **joint radical** of a `d`-linear map `Θ : (Fin d → V) →ₘₗ[k] T`, consisting of vectors
`u : V` that lie in `Θ.slotRadical i` for every slot `i : Fin d`. -/
def jointRadical (Θ : (Fin d → V) →ₘₗ[k] T) : Submodule k V :=
  ⨅ i : Fin d, Θ.slotRadical i

theorem jointRadical_def (Θ : (Fin d → V) →ₘₗ[k] T) :
    jointRadical Θ = ⨅ i : Fin d, Θ.slotRadical i :=
  rfl

@[simp, grind =]
theorem mem_jointRadical_iff {Θ : (Fin d → V) →ₘₗ[k] T} {u : V} :
    u ∈ jointRadical Θ ↔ ∀ i : Fin d, u ∈ Θ.slotRadical i := by
  simp [jointRadical]

theorem mem_jointRadical_iff_update {Θ : (Fin d → V) →ₘₗ[k] T} {u : V} :
    u ∈ jointRadical Θ ↔ ∀ (i : Fin d) (v : Fin d → V), Θ (Function.update v i u) = 0 := by
  simp_rw [mem_jointRadical_iff, mem_slotRadical_iff_update]

theorem jointRadical_le_slotRadical (Θ : (Fin d → V) →ₘₗ[k] T) (i : Fin d) :
    jointRadical Θ ≤ Θ.slotRadical i :=
  iInf_le _ i

/-- A `d`-linear map `Θ : (Fin d → V) →ₘₗ[k] T` is **jointly nondegenerate** when its joint
radical `jointRadical Θ` vanishes. -/
def IsJointNondegenerate (Θ : (Fin d → V) →ₘₗ[k] T) : Prop :=
  jointRadical Θ = ⊥

theorem isJointNondegenerate_def (Θ : (Fin d → V) →ₘₗ[k] T) :
    IsJointNondegenerate Θ ↔ jointRadical Θ = ⊥ :=
  Iff.rfl

@[simp, grind =]
theorem isJointNondegenerate_iff {Θ : (Fin d → V) →ₘₗ[k] T} :
    IsJointNondegenerate Θ ↔
      ∀ u : V, (∀ (i : Fin d) (v : Fin d → V), Θ (Function.update v i u) = 0) → u = 0 := by
  rw [isJointNondegenerate_def, eq_bot_iff]
  refine ⟨fun h u hu ↦ (Submodule.mem_bot k).mp (h (mem_jointRadical_iff_update.mpr hu)),
    fun h u hu ↦ (Submodule.mem_bot k).mpr (h u (mem_jointRadical_iff_update.mp hu))⟩

theorem IsJointNondegenerate.eq_zero_of_mem_jointRadical {Θ : (Fin d → V) →ₘₗ[k] T}
    (hΘ : IsJointNondegenerate Θ) {u : V} (hu : u ∈ jointRadical Θ) : u = 0 := by
  rw [hΘ] at hu
  exact (Submodule.mem_bot k).mp hu

theorem IsNondegenerate.isJointNondegenerate {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 1 ≤ d)
    (hΘ : Θ.IsNondegenerate) : IsJointNondegenerate Θ := by
  rw [isJointNondegenerate_def, jointRadical_def, eq_bot_iff]
  intro u hu
  rw [Submodule.mem_iInf] at hu
  exact hΘ.eq_zero_of_mem_slotRadical (hu ⟨0, hd⟩)

theorem isJointNondegenerate_smul_of_isUnit (Θ : (Fin d → V) →ₘₗ[k] T) {c : k} (hc : IsUnit c) :
    IsJointNondegenerate (c • Θ) ↔ IsJointNondegenerate Θ := by
  obtain ⟨u, rfl⟩ := hc
  simp only [isJointNondegenerate_iff, smul_apply]
  have hzero (t : T) : (u : k) • t = 0 ↔ t = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have h1 := congrArg (fun x ↦ (↑u⁻¹ : k) • x) h
    simpa [smul_smul] using h1
  simp_rw [hzero]

theorem isJointNondegenerate_compMultilinearMap_of_injective {S : Type*} [AddCommMonoid S]
    [Module k S] (ψ : S →ₗ[k] T) (hψ : Function.Injective ψ) (Δ : (Fin d → V) →ₘₗ[k] S) :
    IsJointNondegenerate (ψ.compMultilinearMap Δ) ↔ IsJointNondegenerate Δ := by
  simp only [isJointNondegenerate_iff, LinearMap.compMultilinearMap_apply]
  refine ⟨fun h u hu ↦ h u fun i v ↦ ?_, fun h u hu ↦ h u fun i v ↦ hψ ?_⟩
  · rw [hu i v, LinearMap.map_zero]
  · simpa only [LinearMap.map_zero] using hu i v

theorem isJointNondegenerate_compLinearMap_equiv {U : Type*} [AddCommMonoid U] [Module k U]
    (e : U ≃ₗ[k] V) (Θ : (Fin d → V) →ₘₗ[k] T) :
    IsJointNondegenerate (Θ.compLinearMap fun _ ↦ e.toLinearMap) ↔ IsJointNondegenerate Θ := by
  simp only [isJointNondegenerate_iff, compLinearMap_apply, LinearEquiv.coe_coe]
  refine ⟨fun h v hv ↦ ?_, fun h u hu ↦ ?_⟩
  · apply e.symm.injective
    rw [LinearEquiv.map_zero]
    refine h (e.symm v) fun i u ↦ ?_
    have hupd : (fun j ↦ e (Function.update u i (e.symm v) j)) =
        Function.update (fun j ↦ e (u j)) i v := by
      ext j
      rcases eq_or_ne j i with rfl | hji <;> simp [*]
    rw [hupd]
    exact hv i (fun j ↦ e (u j))
  · apply e.injective
    rw [LinearEquiv.map_zero]
    refine h (e u) fun i v ↦ ?_
    have hupd : (fun j ↦ e (Function.update (fun r ↦ e.symm (v r)) i u j)) =
        Function.update v i (e u) := by
      ext j
      rcases eq_or_ne j i with rfl | hji <;> simp [*]
    rw [← hupd]
    exact hu i (fun r ↦ e.symm (v r))

end JointRadicalSemiring

section JointRadicalRing

variable {k V T : Type*} {d : ℕ} [CommRing k] [AddCommGroup V] [Module k V]
  [AddCommMonoid T] [Module k T]

/-- Descent of `Θ : (Fin d → V) →ₘₗ[k] T` to the quotient module `V ⧸ jointRadical Θ`. -/
noncomputable def quotientJointRadical (Θ : (Fin d → V) →ₘₗ[k] T) :
    (Fin d → V ⧸ jointRadical Θ) →ₘₗ[k] T :=
  Θ.liftQ (fun _ ↦ jointRadical Θ) fun m i x hx ↦
    mem_jointRadical_iff.mp hx i (Function.update m i x) (Function.update_self i x m)

@[simp]
theorem quotientJointRadical_apply (Θ : (Fin d → V) →ₘₗ[k] T) (v : Fin d → V) :
    quotientJointRadical Θ (fun i ↦ Submodule.Quotient.mk (v i)) = Θ v :=
  Θ.liftQ_apply (fun _ ↦ jointRadical Θ)
    (fun m i x hx ↦
      mem_jointRadical_iff.mp hx i (Function.update m i x) (Function.update_self i x m)) v

/-- The descended map `quotientJointRadical Θ` on `V ⧸ jointRadical Θ` is always jointly
nondegenerate. -/
theorem isJointNondegenerate_quotientJointRadical (Θ : (Fin d → V) →ₘₗ[k] T) :
    IsJointNondegenerate (quotientJointRadical Θ) := by
  change jointRadical (quotientJointRadical Θ) = ⊥
  rw [eq_bot_iff]
  intro q hq
  rw [mem_jointRadical_iff] at hq
  obtain ⟨v, rfl⟩ := (jointRadical Θ).mkQ_surjective q
  have hv : v ∈ jointRadical Θ := by
    rw [mem_jointRadical_iff]
    intro i
    have hslot :
        (quotientJointRadical Θ).slotRadical i = (Θ.slotRadical i).map (jointRadical Θ).mkQ :=
      slotRadical_liftQ Θ (fun _ ↦ jointRadical Θ)
        (fun m i x hx ↦
          mem_jointRadical_iff.mp hx i (Function.update m i x) (Function.update_self i x m)) i
    have hi := hq i
    rw [hslot, Submodule.mem_map] at hi
    obtain ⟨w, hw, hweq⟩ := hi
    have hdiff : v - w ∈ jointRadical Θ := (Submodule.Quotient.eq _).mp (by
      simpa [Submodule.mkQ_apply] using hweq.symm)
    have hv_eq : v = (v - w) + w := by abel
    rw [hv_eq]
    exact (Θ.slotRadical i).add_mem (jointRadical_le_slotRadical Θ i hdiff) hw
  exact (Submodule.Quotient.mk_eq_zero _).mpr hv

end JointRadicalRing

/-! ### 3. Commutativity of the center (`\label{cd}`(1) and `\label{mcd}`(1)) -/

section CenterComm

variable {k V T : Type*} {d : ℕ} [CommRing k] [AddCommGroup V] [Module k V]
  [AddCommGroup T] [Module k T]

/-- If `Θ` is jointly nondegenerate and `3 ≤ d`, any two elements of `center Θ hd` commute in
`Module.End k V`. -/
theorem mul_comm_of_mem_center {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d)
    (hnd : IsJointNondegenerate Θ) {φ ψ : Module.End k V} (hφ : φ ∈ center Θ hd)
    (hψ : ψ ∈ center Θ hd) : φ * ψ = ψ * φ := by
  ext x
  rw [← sub_eq_zero]
  apply hnd.eq_zero_of_mem_jointRadical
  rw [mem_jointRadical_iff_update]
  intro i v
  have hzero := congrArg (fun (g : (Fin d → V) →ₘₗ[k] T) ↦ g (Function.update v i x))
    (compSlot_mul_eq_of_mem_centerSubmodule hd hφ hψ i)
  have h1 : compSlot i (φ * ψ) Θ (Function.update v i x) =
      Θ (Function.update v i ((φ * ψ) x)) := by
    simp [compSlot_apply, Function.update_self, Function.update_idem]
  have h2 : compSlot i (ψ * φ) Θ (Function.update v i x) =
      Θ (Function.update v i ((ψ * φ) x)) := by
    simp [compSlot_apply, Function.update_self, Function.update_idem]
  rw [h1, h2] at hzero
  change Θ (Function.update v i ((φ * ψ) x - (ψ * φ) x)) = 0
  rw [Θ.map_update_sub, hzero, sub_self]

/-- Any two elements of `center Θ hd` commute when `Θ` is jointly nondegenerate and `3 ≤ d`. -/
theorem center_mul_comm {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d) (hnd : IsJointNondegenerate Θ)
    (a b : center Θ hd) : a * b = b * a :=
  Subtype.ext (mul_comm_of_mem_center hd hnd a.2 b.2)

/-- Diamond-free `CommRing` instance on `center Θ hd` when `Θ` is jointly nondegenerate and
`3 ≤ d`. -/
@[instance_reducible]
def IsJointNondegenerate.commRingCenter {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d)
    (hnd : IsJointNondegenerate Θ) : CommRing (center Θ hd) :=
  { __ := (inferInstance : Ring (center Θ hd)), mul_comm := center_mul_comm hd hnd }

/-- Specialization of `center_mul_comm` to `d`-linear forms (`T = k`). -/
theorem form_center_mul_comm {Θ : (Fin d → V) →ₘₗ[k] k} (hd : 3 ≤ d)
    (hnd : IsJointNondegenerate Θ) (a b : center Θ hd) : a * b = b * a :=
  center_mul_comm hd hnd a b

end CenterComm

end Papers.arxiv_2110_07915
