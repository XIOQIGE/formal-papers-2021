/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ra-Zakee Muhammad, Javier Santiago, Eyob
   Tsegaye, "Explicit Constructions of Finite Groups as Monodromy Groups", arXiv:2103.10407,
   https://arxiv.org/abs/2103.10407. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Modular.LevelTwoDomain
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.GroupTheory.TriangleGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.Topology.Algebra.GroupAction.FreeLocus

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic.FinCases

/-!
# Core definitions for `arxiv-2103.10407`

Defines Fuchsian subgroups of `PSL(2, ℝ)`, quotient projections on the upper half-plane and on
the free locus, the level-2 congruence subgroup generators `genA` and `genB` and free subgroups
`freeSubgroup r`, paper-order triangle group generators `(γ₀, γ₁, γ_∞)` in
`TauCeti.TriangleGroup m n k`, and the explicit homomorphism `triangleToPerm` from
`Δ(2, n, n - 1)` to `Equiv.Perm (Fin n)`.
-/

public section

namespace Papers.arxiv_2103_10407

open Matrix Matrix.SpecialLinearGroup MulAction UpperHalfPlane
open scoped MatrixGroups

/-! ### Fuchsian groups and quotient projections -/

/-- A subgroup `Γ ≤ PSL(2, ℝ)` is **Fuchsian** if the subspace topology induced on `Γ` from
`PSL(2, ℝ)` is discrete (`main.tex:109-111`). -/
def IsFuchsian (Γ : Subgroup PSL(2, ℝ)) : Prop :=
  DiscreteTopology Γ

theorem isFuchsian_def (Γ : Subgroup PSL(2, ℝ)) :
    IsFuchsian Γ ↔ DiscreteTopology Γ := by
  rfl

@[simp]
theorem isFuchsian_iff (Γ : Subgroup PSL(2, ℝ)) :
    IsFuchsian Γ ↔ DiscreteTopology Γ := by
  rfl

/-- For `Γ' ≤ Γ`, the free locus `TauCeti.freeLocus Γ ℍ` viewed as a `Γ'`-invariant subset of
`ℍ`. -/
noncomputable def restrictedFreeLocus {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ) :
    SubMulAction Γ' ℍ where
  carrier := (TauCeti.freeLocus Γ ℍ : Set ℍ)
  smul_mem' g' _ hz := (TauCeti.freeLocus Γ ℍ).smul_mem ⟨(g' : PSL(2, ℝ)), hle g'.2⟩ hz

theorem restrictedFreeLocus_carrier {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ) :
    (restrictedFreeLocus hle : Set ℍ) = (TauCeti.freeLocus Γ ℍ : Set ℍ) := by
  rfl

@[simp]
theorem mem_restrictedFreeLocus_iff {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ) {z : ℍ} :
    z ∈ restrictedFreeLocus hle ↔ z ∈ TauCeti.freeLocus Γ ℍ := by
  rfl

/-- Canonical identification of `restrictedFreeLocus hle` with `TauCeti.freeLocus Γ ℍ`. -/
noncomputable def restrictedFreeLocusToFreeLocus {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ)
    (z : restrictedFreeLocus hle) : TauCeti.freeLocus Γ ℍ :=
  ⟨z.1, (mem_restrictedFreeLocus_iff hle).mp z.2⟩

@[simp]
theorem coe_restrictedFreeLocusToFreeLocus {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ)
    (z : restrictedFreeLocus hle) :
    (restrictedFreeLocusToFreeLocus hle z : ℍ) = z.1 := by
  rfl

/-- Inverse identification from `TauCeti.freeLocus Γ ℍ` to `restrictedFreeLocus hle`. -/
noncomputable def freeLocusToRestricted {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ)
    (z : TauCeti.freeLocus Γ ℍ) : restrictedFreeLocus hle :=
  ⟨z.1, (mem_restrictedFreeLocus_iff hle).mpr z.2⟩

@[simp]
theorem coe_freeLocusToRestricted {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ)
    (z : TauCeti.freeLocus Γ ℍ) :
    (freeLocusToRestricted hle z : ℍ) = z.1 := by
  rfl

@[simp]
theorem restrictedFreeLocusToFreeLocus_symm {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ)
    (z : TauCeti.freeLocus Γ ℍ) :
    restrictedFreeLocusToFreeLocus hle (freeLocusToRestricted hle z) = z := by
  ext; rfl

@[simp]
theorem freeLocusToRestricted_symm {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ)
    (z : restrictedFreeLocus hle) :
    freeLocusToRestricted hle (restrictedFreeLocusToFreeLocus hle z) = z := by
  ext; rfl

/-- The canonical projection `π : Γ' \ ℍ → Γ \ ℍ` on full upper half-plane quotients for
`Γ' ≤ Γ`. -/
noncomputable def branchQuotientProj {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ) :
    orbitRel.Quotient Γ' ℍ → orbitRel.Quotient Γ ℍ :=
  Quotient.map' id fun _ _ ⟨g', hg'⟩ ↦ ⟨⟨(g' : PSL(2, ℝ)), hle g'.2⟩, hg'⟩

@[simp]
theorem branchQuotientProj_mk {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ) (z : ℍ) :
    branchQuotientProj hle (Quotient.mk (orbitRel Γ' ℍ) z) = Quotient.mk (orbitRel Γ ℍ) z := by
  rfl

/-- Inclusion of the free-locus quotient `Γ \ freeLocus Γ ℍ` into the full quotient `Γ \ ℍ`. -/
noncomputable def freeLocusToQuotient (Γ : Subgroup PSL(2, ℝ)) :
    orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ) → orbitRel.Quotient Γ ℍ :=
  Quotient.map' Subtype.val fun _ _ ⟨g, hg⟩ ↦ ⟨g, congrArg Subtype.val hg⟩

@[simp]
theorem freeLocusToQuotient_mk (Γ : Subgroup PSL(2, ℝ)) (z : TauCeti.freeLocus Γ ℍ) :
    freeLocusToQuotient Γ (Quotient.mk (orbitRel Γ (TauCeti.freeLocus Γ ℍ)) z) =
      Quotient.mk (orbitRel Γ ℍ) z.1 := by
  rfl

/-- Inclusion of `Γ' \ freeLocus Γ ℍ` into the full quotient `Γ' \ ℍ` when `Γ' ≤ Γ`. -/
noncomputable def restrictedFreeLocusToQuotient {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ) :
    orbitRel.Quotient Γ' (restrictedFreeLocus hle) → orbitRel.Quotient Γ' ℍ :=
  Quotient.map' Subtype.val fun _ _ ⟨g', hg'⟩ ↦ ⟨g', congrArg Subtype.val hg'⟩

@[simp]
theorem restrictedFreeLocusToQuotient_mk {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ)
    (z : restrictedFreeLocus hle) :
    restrictedFreeLocusToQuotient hle
        (Quotient.mk (orbitRel Γ' (restrictedFreeLocus hle)) z) =
      Quotient.mk (orbitRel Γ' ℍ) z.1 := by
  rfl

/-- The unbranched covering projection `π_free : Γ' \ freeLocus Γ ℍ → Γ \ freeLocus Γ ℍ`
restricting `π : Γ' \ ℍ → Γ \ ℍ` to the free locus of `Γ`. -/
noncomputable def freeQuotientProj {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ) :
    orbitRel.Quotient Γ' (restrictedFreeLocus hle) →
      orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ) :=
  Quotient.map' (restrictedFreeLocusToFreeLocus hle) fun _ _ ⟨g', hg'⟩ ↦
    ⟨⟨(g' : PSL(2, ℝ)), hle g'.2⟩, Subtype.ext (congrArg Subtype.val hg')⟩

@[simp]
theorem freeQuotientProj_mk {Γ' Γ : Subgroup PSL(2, ℝ)} (hle : Γ' ≤ Γ)
    (z : restrictedFreeLocus hle) :
    freeQuotientProj hle (Quotient.mk (orbitRel Γ' (restrictedFreeLocus hle)) z) =
      Quotient.mk (orbitRel Γ (TauCeti.freeLocus Γ ℍ))
        (restrictedFreeLocusToFreeLocus hle z) := by
  rfl

theorem branchQuotientProj_comp_restrictedFreeLocusToQuotient {Γ' Γ : Subgroup PSL(2, ℝ)}
    (hle : Γ' ≤ Γ) (q : orbitRel.Quotient Γ' (restrictedFreeLocus hle)) :
    branchQuotientProj hle (restrictedFreeLocusToQuotient hle q) =
      freeLocusToQuotient Γ (freeQuotientProj hle q) := by
  induction q using Quotient.inductionOn' with | h z =>
  rfl

/-! ### Level-two congruence subgroup `Γ(2)` and free subgroups `F_r` -/

/-- The image of `CongruenceSubgroup.Gamma 2 ≤ SL(2, ℤ)` inside `PSL(2, ℝ)`. -/
noncomputable def gammaTwoPSL : Subgroup PSL(2, ℝ) :=
  (CongruenceSubgroup.Gamma 2).map sl2zToPSL2R

theorem gammaTwoPSL_def :
    gammaTwoPSL = (CongruenceSubgroup.Gamma 2).map sl2zToPSL2R := by
  rfl

/-- The upper shear generator `A = ± [[1, 2], [0, 1]] ∈ Γ(2) ≤ PSL(2, ℝ)`. -/
noncomputable def genA : PSL(2, ℝ) :=
  sl2zToPSL2R (ModularGroup.T ^ (2 : ℤ))

/-- The lower shear generator `B = ± [[1, 0], [2, 1]] ∈ Γ(2) ≤ PSL(2, ℝ)`. -/
noncomputable def genB : PSL(2, ℝ) :=
  sl2zToPSL2R ModularGroup.lowerShearTwo

theorem genA_def : genA = sl2zToPSL2R (ModularGroup.T ^ (2 : ℤ)) := by
  rfl

theorem genB_def : genB = sl2zToPSL2R ModularGroup.lowerShearTwo := by
  rfl

theorem genA_mem_gammaTwoPSL : genA ∈ gammaTwoPSL := by
  refine Subgroup.mem_map.mpr ⟨ModularGroup.T ^ (2 : ℤ), ?_, by rw [genA_def]⟩
  simpa using CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma 2 2 dvd_rfl

theorem genB_mem_gammaTwoPSL : genB ∈ gammaTwoPSL :=
  Subgroup.mem_map.mpr
    ⟨ModularGroup.lowerShearTwo, ModularGroup.lowerShearTwo_mem_Gamma_two, by rw [genB_def]⟩

/-- The `j`-th conjugated generator `X_j = B ^ (-j) * A * B ^ j` for `0 ≤ j < r`
(`main.tex:125`). -/
noncomputable def freeSubgroupGen (j : ℕ) : PSL(2, ℝ) :=
  genB ^ (-(j : ℤ)) * genA * genB ^ (j : ℤ)

theorem freeSubgroupGen_def (j : ℕ) :
    freeSubgroupGen j = genB ^ (-(j : ℤ)) * genA * genB ^ (j : ℤ) := by
  rfl

theorem freeSubgroupGen_mem_gammaTwoPSL (j : ℕ) : freeSubgroupGen j ∈ gammaTwoPSL := by
  rw [freeSubgroupGen_def]
  exact gammaTwoPSL.mul_mem
    (gammaTwoPSL.mul_mem (gammaTwoPSL.zpow_mem genB_mem_gammaTwoPSL _) genA_mem_gammaTwoPSL)
    (gammaTwoPSL.zpow_mem genB_mem_gammaTwoPSL _)

/-- The explicit rank-`r` free subgroup `F_r = ⟨ B ^ (-j) * A * B ^ j | 0 ≤ j < r ⟩ ≤ Γ(2)`
(`main.tex:125`). -/
noncomputable def freeSubgroup (r : ℕ) : Subgroup PSL(2, ℝ) :=
  Subgroup.closure (Set.range fun j : Fin r ↦ freeSubgroupGen j)

theorem freeSubgroup_def (r : ℕ) :
    freeSubgroup r = Subgroup.closure (Set.range fun j : Fin r ↦ freeSubgroupGen j) := by
  rfl

theorem freeSubgroupGen_mem_freeSubgroup {r : ℕ} (j : Fin r) :
    freeSubgroupGen j ∈ freeSubgroup r :=
  Subgroup.subset_closure ⟨j, rfl⟩

theorem freeSubgroup_le_gammaTwoPSL (r : ℕ) : freeSubgroup r ≤ gammaTwoPSL := by
  rw [freeSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  exact freeSubgroupGen_mem_gammaTwoPSL j

/-! ### Triangle group generators in paper order `(γ₀, γ₁, γ_∞)` -/

/-- The first generator `γ₀` of `Δ(m, n, k)` in the paper's presentation
`⟨ γ₀, γ₁, γ_∞ | γ₀^m = γ₁^n = γ_∞^k = γ₀ γ₁ γ_∞ = 1 ⟩` (`main.tex:140`), realized inside
`TauCeti.TriangleGroup m n k` as `x⁻¹`. -/
def triGen0 (m n k : ℕ) : TauCeti.TriangleGroup m n k :=
  (TauCeti.TriangleGroup.x m n k)⁻¹

/-- The second generator `γ₁` of `Δ(m, n, k)` in the paper's presentation (`main.tex:140`),
realized inside `TauCeti.TriangleGroup m n k` as `y⁻¹`. -/
def triGen1 (m n k : ℕ) : TauCeti.TriangleGroup m n k :=
  (TauCeti.TriangleGroup.y m n k)⁻¹

/-- The third generator `γ_∞` of `Δ(m, n, k)` in the paper's presentation (`main.tex:140`),
realized inside `TauCeti.TriangleGroup m n k` as `z⁻¹`. -/
def triGenInfty (m n k : ℕ) : TauCeti.TriangleGroup m n k :=
  (TauCeti.TriangleGroup.z m n k)⁻¹

theorem triGen0_def (m n k : ℕ) :
    triGen0 m n k = (TauCeti.TriangleGroup.x m n k)⁻¹ := by
  rfl

theorem triGen1_def (m n k : ℕ) :
    triGen1 m n k = (TauCeti.TriangleGroup.y m n k)⁻¹ := by
  rfl

theorem triGenInfty_def (m n k : ℕ) :
    triGenInfty m n k = (TauCeti.TriangleGroup.z m n k)⁻¹ := by
  rfl

@[simp]
theorem triGen0_pow (m n k : ℕ) : triGen0 m n k ^ m = 1 := by
  rw [triGen0_def, inv_pow, TauCeti.TriangleGroup.x_pow, inv_one]

@[simp]
theorem triGen1_pow (m n k : ℕ) : triGen1 m n k ^ n = 1 := by
  rw [triGen1_def, inv_pow, TauCeti.TriangleGroup.y_pow, inv_one]

@[simp]
theorem triGenInfty_pow (m n k : ℕ) : triGenInfty m n k ^ k = 1 := by
  rw [triGenInfty_def, inv_pow, TauCeti.TriangleGroup.z_pow, inv_one]

@[simp]
theorem triGen0_mul_triGen1_mul_triGenInfty (m n k : ℕ) :
    triGen0 m n k * triGen1 m n k * triGenInfty m n k = 1 := by
  have h := congrArg Inv.inv (TauCeti.TriangleGroup.z_mul_y_mul_x (a := m) (b := n) (c := k))
  simpa only [triGen0_def, triGen1_def, triGenInfty_def, _root_.mul_inv_rev, inv_one,
    mul_assoc] using h

theorem closure_triGen0_triGen1 (m n k : ℕ) :
    Subgroup.closure
      ({triGen0 m n k, triGen1 m n k} : Set (TauCeti.TriangleGroup m n k)) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← TauCeti.TriangleGroup.closure_x_y, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · have hx : (TauCeti.TriangleGroup.x m n k)⁻¹ ∈
        Subgroup.closure ({triGen0 m n k, triGen1 m n k} : Set (TauCeti.TriangleGroup m n k)) :=
      Subgroup.subset_closure (by rw [triGen0_def]; simp)
    simpa using Subgroup.inv_mem _ hx
  · have hy : (TauCeti.TriangleGroup.y m n k)⁻¹ ∈
        Subgroup.closure ({triGen0 m n k, triGen1 m n k} : Set (TauCeti.TriangleGroup m n k)) :=
      Subgroup.subset_closure (by rw [triGen1_def]; simp)
    simpa using Subgroup.inv_mem _ hy

/-- Universal property of `Δ(m, n, k)` in terms of the paper's generators `(γ₀, γ₁, γ_∞)`
satisfying `g₀ ^ m = 1`, `g₁ ^ n = 1`, `g∞ ^ k = 1`, and `g₀ * g₁ * g∞ = 1`. -/
def liftTriangle {m n k : ℕ} {G : Type*} [Group G] (g0 g1 ginf : G)
    (h0 : g0 ^ m = 1) (h1 : g1 ^ n = 1) (hinf : ginf ^ k = 1)
    (hprod : g0 * g1 * ginf = 1) : TauCeti.TriangleGroup m n k →* G :=
  TauCeti.TriangleGroup.lift g0⁻¹ g1⁻¹ ginf⁻¹
    (by rw [inv_pow, h0, inv_one])
    (by rw [inv_pow, h1, inv_one])
    (by rw [inv_pow, hinf, inv_one])
    (by
      have h := congrArg Inv.inv hprod
      simpa only [_root_.mul_inv_rev, inv_one, mul_assoc] using h)

@[simp]
theorem liftTriangle_triGen0 {m n k : ℕ} {G : Type*} [Group G] (g0 g1 ginf : G)
    (h0 : g0 ^ m = 1) (h1 : g1 ^ n = 1) (hinf : ginf ^ k = 1)
    (hprod : g0 * g1 * ginf = 1) :
    liftTriangle g0 g1 ginf h0 h1 hinf hprod (triGen0 m n k) = g0 := by
  rw [triGen0_def, liftTriangle, map_inv, TauCeti.TriangleGroup.lift_x, inv_inv]

@[simp]
theorem liftTriangle_triGen1 {m n k : ℕ} {G : Type*} [Group G] (g0 g1 ginf : G)
    (h0 : g0 ^ m = 1) (h1 : g1 ^ n = 1) (hinf : ginf ^ k = 1)
    (hprod : g0 * g1 * ginf = 1) :
    liftTriangle g0 g1 ginf h0 h1 hinf hprod (triGen1 m n k) = g1 := by
  rw [triGen1_def, liftTriangle, map_inv, TauCeti.TriangleGroup.lift_y, inv_inv]

@[simp]
theorem liftTriangle_triGenInfty {m n k : ℕ} {G : Type*} [Group G] (g0 g1 ginf : G)
    (h0 : g0 ^ m = 1) (h1 : g1 ^ n = 1) (hinf : ginf ^ k = 1)
    (hprod : g0 * g1 * ginf = 1) :
    liftTriangle g0 g1 ginf h0 h1 hinf hprod (triGenInfty m n k) = ginf := by
  rw [triGenInfty_def, liftTriangle, map_inv, TauCeti.TriangleGroup.lift_z, inv_inv]

theorem triangleHomExt {m n k : ℕ} {M : Type*} [Monoid M]
    {f g : TauCeti.TriangleGroup m n k →* M}
    (h0 : f (triGen0 m n k) = g (triGen0 m n k))
    (h1 : f (triGen1 m n k) = g (triGen1 m n k)) : f = g := by
  apply TauCeti.TriangleGroup.hom_ext
  · have hx : f (TauCeti.TriangleGroup.x m n k)⁻¹ = g (TauCeti.TriangleGroup.x m n k)⁻¹ := by
      simpa [triGen0_def] using h0
    calc
      f (TauCeti.TriangleGroup.x m n k)
          = f (TauCeti.TriangleGroup.x m n k) *
              (g (TauCeti.TriangleGroup.x m n k)⁻¹ * g (TauCeti.TriangleGroup.x m n k)) := by
            rw [← map_mul, inv_mul_cancel, map_one, mul_one]
      _ = (f (TauCeti.TriangleGroup.x m n k) * f (TauCeti.TriangleGroup.x m n k)⁻¹) *
              g (TauCeti.TriangleGroup.x m n k) := by
            rw [← mul_assoc, hx]
      _ = g (TauCeti.TriangleGroup.x m n k) := by
            rw [← map_mul, mul_inv_cancel, map_one, one_mul]
  · have hy : f (TauCeti.TriangleGroup.y m n k)⁻¹ = g (TauCeti.TriangleGroup.y m n k)⁻¹ := by
      simpa [triGen1_def] using h1
    calc
      f (TauCeti.TriangleGroup.y m n k)
          = f (TauCeti.TriangleGroup.y m n k) *
              (g (TauCeti.TriangleGroup.y m n k)⁻¹ * g (TauCeti.TriangleGroup.y m n k)) := by
            rw [← map_mul, inv_mul_cancel, map_one, mul_one]
      _ = (f (TauCeti.TriangleGroup.y m n k) * f (TauCeti.TriangleGroup.y m n k)⁻¹) *
              g (TauCeti.TriangleGroup.y m n k) := by
            rw [← mul_assoc, hy]
      _ = g (TauCeti.TriangleGroup.y m n k) := by
            rw [← map_mul, mul_inv_cancel, map_one, one_mul]

/-! ### The homomorphism `φ : Δ(2, n, n - 1) → S_n` (`mainResultTriangle`) -/

/-- The transposition `(1 2)` inside `Equiv.Perm (Fin n)` (for `n ≥ 2`). -/
def permTransp (n : ℕ) (hn : 2 ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩

theorem permTransp_def (n : ℕ) (hn : 2 ≤ n) :
    permTransp n hn = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  rfl

@[simp]
theorem permTransp_sq (n : ℕ) (hn : 2 ≤ n) : permTransp n hn ^ 2 = 1 := by
  rw [permTransp_def, sq, Equiv.swap_mul_self]

/-- The `n`-cycle `(1 2 ... n)` inside `Equiv.Perm (Fin n)` (`finRotate n`). -/
def permCycle (n : ℕ) : Equiv.Perm (Fin n) :=
  finRotate n

theorem permCycle_def (n : ℕ) : permCycle n = finRotate n := by
  rfl

private lemma finRotate_pow_val (n t : ℕ) (i : Fin n) :
    ((finRotate n ^ t) i).1 = (i.1 + t) % n := by
  have : NeZero n := i.neZero
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih]
    simp [add_assoc]

@[simp]
theorem permCycle_pow_card (n : ℕ) : permCycle n ^ n = 1 := by
  rw [permCycle_def]
  ext i
  rw [Equiv.Perm.one_apply, finRotate_pow_val, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- The `(n - 1)`-cycle `(n ... 3 2)` inside `Equiv.Perm (Fin n)` fixing `0` (`main.tex:87`). -/
def permTailCycle (n : ℕ) (hn : 2 ≤ n) : Equiv.Perm (Fin n) :=
  (permTransp n hn * permCycle n)⁻¹

theorem permTailCycle_def (n : ℕ) (hn : 2 ≤ n) :
    permTailCycle n hn = (permTransp n hn * permCycle n)⁻¹ := by
  rfl

private lemma val_permTransp_mul_permCycle (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    ((permTransp n hn * permCycle n) i).1 =
      if i.1 = 0 then 0 else if i.1 + 1 < n then i.1 + 1 else 1 := by
  have : NeZero n := ⟨by omega⟩
  change (permTransp n hn (permCycle n i)).1 = _
  rw [permTransp_def, permCycle_def, finRotate_apply]
  rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
  · have hrot : (i + 1 : Fin n) = ⟨1, by omega⟩ := by
      ext; simp [Fin.val_add, h0, Nat.mod_eq_of_lt (by omega : 1 < n)]
    rw [hrot, Equiv.swap_apply_right]
    simp [h0]
  · have hne0 : i.1 ≠ 0 := Nat.ne_of_gt hpos
    by_cases hlt : i.1 + 1 < n
    · have hrot : (i + 1 : Fin n) = ⟨i.1 + 1, hlt⟩ := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hlt]
      rw [hrot, Equiv.swap_apply_of_ne_of_ne]
      · simp [hne0, hlt]
      · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    · have hilast : i.1 = n - 1 := by omega
      have hrot : (i + 1 : Fin n) = ⟨0, by omega⟩ := by
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), hilast,
          show n - 1 + 1 = n from by omega]
      rw [hrot, Equiv.swap_apply_left]
      simp [hne0, hlt]

private lemma permTransp_mul_permCycle_pow_zero (n : ℕ) (hn : 2 ≤ n) (t : ℕ) :
    (((permTransp n hn * permCycle n) ^ t) ⟨0, by omega⟩).1 = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_permTransp_mul_permCycle, ih]
    simp

private lemma permTransp_mul_permCycle_pow_pos (n : ℕ) (hn : 2 ≤ n) (t : ℕ) (i : Fin n)
    (hi : 1 ≤ i.1) :
    (((permTransp n hn * permCycle n) ^ t) i).1 = 1 + (i.1 - 1 + t) % (n - 1) := by
  induction t with
  | zero =>
    have hlt : i.1 - 1 < n - 1 := by omega
    simp [Nat.mod_eq_of_lt hlt]; omega
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_permTransp_mul_permCycle]
    have hge1 : 1 ≤ (((permTransp n hn * permCycle n) ^ t) i).1 := by
      rw [ih]; omega
    have hne0 : (((permTransp n hn * permCycle n) ^ t) i).1 ≠ 0 := by omega
    rw [ite_eq_right (fun h ↦ absurd h hne0)]
    split_ifs with hlt
    · simp only [ih]
      have hmod : (i.1 - 1 + t) % (n - 1) + 1 < n - 1 := by rw [ih] at hlt; omega
      rw [show i.1 - 1 + (t + 1) = (i.1 - 1 + t) + 1 by omega,
        ← Nat.mod_add_mod (i.1 - 1 + t) (n - 1) 1, Nat.mod_eq_of_lt hmod]
      omega
    · have heq : (i.1 - 1 + t) % (n - 1) = n - 2 := by
        have hm := Nat.mod_lt (i.1 - 1 + t) (show 0 < n - 1 by omega)
        rw [ih] at hlt; omega
      have h0 : (i.1 - 1 + (t + 1)) % (n - 1) = 0 := by
        rw [show i.1 - 1 + (t + 1) = (i.1 - 1 + t) + 1 by omega,
          ← Nat.mod_add_mod (i.1 - 1 + t) (n - 1) 1, heq,
          show n - 2 + 1 = n - 1 by omega, Nat.mod_self]
      simp [h0]

@[simp]
theorem permTailCycle_pow_sub_one (n : ℕ) (hn : 2 ≤ n) :
    permTailCycle n hn ^ (n - 1) = 1 := by
  rw [permTailCycle_def, inv_pow, inv_eq_one]
  ext i
  rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi0]
    exact permTransp_mul_permCycle_pow_zero n hn (n - 1)
  · change (((permTransp n hn * permCycle n) ^ (n - 1)) i).1 = i.1
    rw [permTransp_mul_permCycle_pow_pos n hn (n - 1) i hpos]
    have hlt : i.1 - 1 < n - 1 := by omega
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    omega

theorem permTailCycle_apply_of_val_eq_zero (n : ℕ) (hn : 2 ≤ n) {i : Fin n} (hi : i.1 = 0) :
    (permTailCycle n hn i).1 = 0 := by
  have hiff : permTailCycle n hn i = i := by
    rw [permTailCycle_def, Equiv.Perm.inv_eq_iff_eq]
    refine Fin.ext ?_
    rw [val_permTransp_mul_permCycle, hi]
    simp
  simpa [hi] using congrArg Fin.val hiff

theorem permTailCycle_apply_zero (n : ℕ) (hn : 2 ≤ n) :
    permTailCycle n hn ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
  Fin.ext (permTailCycle_apply_of_val_eq_zero n hn rfl)

theorem permTailCycle_apply_of_val_eq_one (n : ℕ) (hn : 2 ≤ n) {i : Fin n} (hi : i.1 = 1) :
    (permTailCycle n hn i).1 = n - 1 := by
  have hiff : permTailCycle n hn i = ⟨n - 1, by omega⟩ := by
    rw [permTailCycle_def, Equiv.Perm.inv_eq_iff_eq]
    refine Fin.ext ?_
    rw [val_permTransp_mul_permCycle]
    have h0 : ¬ (n - 1 = 0) := by omega
    have hlt : ¬ (n - 1 + 1 < n) := by omega
    simp [h0, hlt, hi]
  exact congrArg Fin.val hiff

theorem permTailCycle_apply_one (n : ℕ) (hn : 2 ≤ n) :
    permTailCycle n hn ⟨1, by omega⟩ = ⟨n - 1, by omega⟩ :=
  Fin.ext (permTailCycle_apply_of_val_eq_one n hn rfl)

theorem permTailCycle_apply_of_two_le (n : ℕ) (hn : 2 ≤ n) {i : Fin n} (hi2 : 2 ≤ i.1) :
    (permTailCycle n hn i).1 = i.1 - 1 := by
  have hiff : permTailCycle n hn i = ⟨i.1 - 1, by omega⟩ := by
    rw [permTailCycle_def, Equiv.Perm.inv_eq_iff_eq]
    refine Fin.ext ?_
    rw [val_permTransp_mul_permCycle]
    have h0 : ¬ (i.1 - 1 = 0) := by omega
    have hlt : i.1 - 1 + 1 < n := by omega
    rw [ite_eq_right (fun h ↦ absurd h h0)]
    simp [hlt]
    omega
  exact congrArg Fin.val hiff

theorem permTailCycle_eq_formPerm (n : ℕ) (hn : 2 ≤ n) :
    permTailCycle n hn = ((List.finRange n).tail.reverse).formPerm := by
  have hnodup : ((List.finRange n).tail.reverse).Nodup :=
    List.nodup_reverse.mpr (List.nodup_finRange n).tail
  have htail : (List.finRange n).tail = (List.finRange (n - 1)).map
      (fun j : Fin (n - 1) ↦ (⟨j.1 + 1, by omega⟩ : Fin n)) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_tail, List.getElem_finRange, List.getElem_map, Fin.ext_iff,
        Fin.val_cast]
  ext i
  rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
  · rw [permTailCycle_apply_of_val_eq_zero n hn h0, List.formPerm_apply_of_notMem]
    · simp [h0]
    · simp only [List.mem_reverse, htail, List.mem_map, List.mem_finRange, true_and]
      rintro ⟨j, hj⟩
      have hv := congrArg Fin.val hj
      simp only at hv
      omega
  · have hrev : (List.finRange n).tail.reverse =
        ((List.finRange (n - 1)).reverse).map
          (fun j : Fin (n - 1) ↦ (⟨j.1 + 1, by omega⟩ : Fin n)) := by
      rw [htail, List.map_reverse]
    have hlen : ((List.finRange n).tail.reverse).length = n - 1 := by simp
    let idx : ℕ := n - 1 - i.1
    have hidx : idx < ((List.finRange n).tail.reverse).length := by
      rw [hlen]; dsimp [idx]; omega
    have hcur : ((List.finRange n).tail.reverse)[idx]'hidx = i := by
      ext
      simp only [hrev, List.getElem_map, List.getElem_reverse, List.getElem_finRange,
        List.length_finRange, Fin.val_cast]
      dsimp [idx]; omega
    conv_rhs => rw [← hcur, List.formPerm_apply_getElem _ hnodup idx hidx]
    by_cases hi1 : i.1 = 1
    · rw [permTailCycle_apply_of_val_eq_one n hn hi1]
      have hmod0 : (idx + 1) % ((List.finRange n).tail.reverse).length = 0 := by
        rw [hlen]; dsimp [idx]; rw [hi1, show n - 1 - 1 + 1 = n - 1 by omega, Nat.mod_self]
      simp only [hmod0]
      simp only [hrev, List.getElem_map, List.getElem_reverse, List.getElem_finRange,
        List.length_finRange, Fin.val_cast]
      omega
    · have hi2 : 2 ≤ i.1 := by omega
      rw [permTailCycle_apply_of_two_le n hn hi2]
      have hmod : (idx + 1) % ((List.finRange n).tail.reverse).length = idx + 1 := by
        rw [hlen]
        apply Nat.mod_eq_of_lt
        dsimp [idx]; omega
      simp only [hmod]
      simp only [hrev, List.getElem_map, List.getElem_reverse, List.getElem_finRange,
        List.length_finRange, Fin.val_cast]
      dsimp [idx]; omega

/-- The explicit group homomorphism `φ : Δ(2, n, n - 1) →* S_n` (`main.tex:85-88`) sending
`γ₀ ↦ (1 2)`, `γ₁ ↦ (1 2 ... n)`, `γ_∞ ↦ (n ... 3 2)`. -/
def triangleToPerm (n : ℕ) (hn : 2 ≤ n) :
    TauCeti.TriangleGroup 2 n (n - 1) →* Equiv.Perm (Fin n) :=
  liftTriangle (permTransp n hn) (permCycle n) (permTailCycle n hn)
    (permTransp_sq n hn) (permCycle_pow_card n) (permTailCycle_pow_sub_one n hn)
    (by rw [permTailCycle_def, mul_inv_cancel])

@[simp]
theorem triangleToPerm_triGen0 (n : ℕ) (hn : 2 ≤ n) :
    triangleToPerm n hn (triGen0 2 n (n - 1)) = permTransp n hn :=
  liftTriangle_triGen0 ..

@[simp]
theorem triangleToPerm_triGen1 (n : ℕ) (hn : 2 ≤ n) :
    triangleToPerm n hn (triGen1 2 n (n - 1)) = permCycle n :=
  liftTriangle_triGen1 ..

@[simp]
theorem triangleToPerm_triGenInfty (n : ℕ) (hn : 2 ≤ n) :
    triangleToPerm n hn (triGenInfty 2 n (n - 1)) = permTailCycle n hn :=
  liftTriangle_triGenInfty ..

end Papers.arxiv_2103_10407
