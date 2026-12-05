module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niccolò Castronuovo, "On the number of
   fixed points of the map $\gamma$", arXiv:2102.02739, https://arxiv.org/abs/2102.02739.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2102_02739.MatrixDef

import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Affine Action, $\mathrm{SL}_3(\mathbb{Z})$ Realization, and Orbit Characterization

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
affine transformations $\hat G, \hat S$, their $\mathrm{SL}_3(\mathbb{Z})$ realization, and the
orbit characterization of positive entries of $F$ in Section 2 of Niccolò Castronuovo,
*On the number of fixed points of the map $\gamma$* (`arXiv:2102.02739`).

## Main declarations

* `affG`, `affS`, `affGReal`, `affSReal`, `affGAffineMap`, `affSAffineMap`, `affGRealAffineMap`,
  `affSRealAffineMap`, `affGReal_fixed_iff`, `affSReal_fixed_iff`, `affReal_common_fixed_iff`:
  affine transformations on `ℤ × ℤ` and `ℝ × ℝ`, their canonical `AffineMap` representations, and
  their fixed-point loci.
* `matG`, `matS`, `coe_matS_inv`, `matG_mul_matS_inv_pow_four`,
  `freeGroup_lift_matG_matS_not_injective`: homogeneous $\mathrm{SL}_3(\mathbb{Z})$ matrices and
  non-freeness of the generated subgroup.
* `H`, `groupSG`, `affSubgroup`, `H_le_groupSG`, `groupSG_le_affSubgroup`, `H_le_affSubgroup`,
  `groupSG_torsion_element`, `H_common_fixed_real_iff`: submonoid $H$, subgroup
  $\langle G, S \rangle$, affine subgroup, and induced actions on `ℤ × ℤ` and `ℝ × ℝ`.
* `evalWord`, `evalWordReal`, `evalMat`, `mem_stepChanged_succ_iff`,
  `isCreatedAtStep_zero_iff`, `isCreatedAtStep_succ_iff`, `stepF_pos_iff_mem_orbit`,
  `F_pos_iff_mem_orbit`, `F_pos_iff_mem_orbit_gt_one`, `F_pos_iff_mem_H_orbit`: word evaluation
  and orbit characterization of positive entries of $F$.
-/

@[expose] public section

namespace Papers.arxiv_2102_02739

/-- Affine transformation `\hat G(x, y) = (x + y, y)` on `ℤ × ℤ`. -/
def affG (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + p.2, p.2)
theorem affG_def (p : ℤ × ℤ) : affG p = (p.1 + p.2, p.2) := rfl
@[simp, grind =] theorem affG_fst (p : ℤ × ℤ) : (affG p).1 = p.1 + p.2 := rfl
@[simp, grind =] theorem affG_snd (p : ℤ × ℤ) : (affG p).2 = p.2 := rfl
@[simp] theorem affG_mk (x y : ℤ) : affG (x, y) = (x + y, y) := rfl

/-- Affine transformation `\hat S(x, y) = (3x - 2y + 1, 2x - y + 1)` on `ℤ × ℤ`. -/
def affS (p : ℤ × ℤ) : ℤ × ℤ := (3 * p.1 - 2 * p.2 + 1, 2 * p.1 - p.2 + 1)
theorem affS_def (p : ℤ × ℤ) : affS p = (3 * p.1 - 2 * p.2 + 1, 2 * p.1 - p.2 + 1) := rfl
@[simp, grind =] theorem affS_fst (p : ℤ × ℤ) : (affS p).1 = 3 * p.1 - 2 * p.2 + 1 := rfl
@[simp, grind =] theorem affS_snd (p : ℤ × ℤ) : (affS p).2 = 2 * p.1 - p.2 + 1 := rfl
@[simp] theorem affS_mk (x y : ℤ) : affS (x, y) = (3 * x - 2 * y + 1, 2 * x - y + 1) := rfl

/-- Real-plane affine transformation corresponding to `G`. -/
def affGReal (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + p.2, p.2)
theorem affGReal_def (p : ℝ × ℝ) : affGReal p = (p.1 + p.2, p.2) := rfl
@[simp, grind =] theorem affGReal_fst (p : ℝ × ℝ) : (affGReal p).1 = p.1 + p.2 := rfl
@[simp, grind =] theorem affGReal_snd (p : ℝ × ℝ) : (affGReal p).2 = p.2 := rfl
@[simp] theorem affGReal_mk (x y : ℝ) : affGReal (x, y) = (x + y, y) := rfl

/-- Real-plane affine transformation corresponding to `S`. -/
def affSReal (p : ℝ × ℝ) : ℝ × ℝ := (3 * p.1 - 2 * p.2 + 1, 2 * p.1 - p.2 + 1)
theorem affSReal_def (p : ℝ × ℝ) : affSReal p = (3 * p.1 - 2 * p.2 + 1, 2 * p.1 - p.2 + 1) := rfl
@[simp, grind =] theorem affSReal_fst (p : ℝ × ℝ) :
    (affSReal p).1 = 3 * p.1 - 2 * p.2 + 1 := rfl
@[simp, grind =] theorem affSReal_snd (p : ℝ × ℝ) :
    (affSReal p).2 = 2 * p.1 - p.2 + 1 := rfl
@[simp] theorem affSReal_mk (x y : ℝ) :
    affSReal (x, y) = (3 * x - 2 * y + 1, 2 * x - y + 1) := rfl

/-- Canonical `AffineMap` on `ℤ × ℤ` realizing `\hat G`. -/
def affGAffineMap : (ℤ × ℤ) →ᵃ[ℤ] (ℤ × ℤ) :=
  let lin : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
    { toFun := affG
      map_add' := fun p q ↦ by ext <;> simp; ring
      map_smul' := fun c p ↦ by ext <;> simp; ring }
  { toFun := affG
    linear := lin
    map_vadd' := fun p v ↦ by simpa [lin, vadd_eq_add] using lin.map_add v p }

@[simp] theorem coe_affGAffineMap : (affGAffineMap : ℤ × ℤ → ℤ × ℤ) = affG := rfl

/-- Canonical `AffineMap` on `ℤ × ℤ` realizing `\hat S`. -/
def affSAffineMap : (ℤ × ℤ) →ᵃ[ℤ] (ℤ × ℤ) :=
  let lin : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
    { toFun := fun p ↦ (3 * p.1 - 2 * p.2, 2 * p.1 - p.2)
      map_add' := fun p q ↦ by ext <;> simp <;> ring
      map_smul' := fun c p ↦ by ext <;> simp <;> ring }
  { toFun := affS
    linear := lin
    map_vadd' := fun p v ↦ by ext <;> { simp [lin, vadd_eq_add]; ring } }

@[simp] theorem coe_affSAffineMap : (affSAffineMap : ℤ × ℤ → ℤ × ℤ) = affS := rfl

/-- Canonical `AffineMap` on `ℝ × ℝ` realizing `\hat G`. -/
def affGRealAffineMap : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
  let lin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := affGReal
      map_add' := fun p q ↦ by ext <;> simp; ring
      map_smul' := fun c p ↦ by ext <;> simp; ring }
  { toFun := affGReal
    linear := lin
    map_vadd' := fun p v ↦ by simpa [lin, vadd_eq_add] using lin.map_add v p }

@[simp] theorem coe_affGRealAffineMap : (affGRealAffineMap : ℝ × ℝ → ℝ × ℝ) = affGReal := rfl

/-- Canonical `AffineMap` on `ℝ × ℝ` realizing `\hat S`. -/
def affSRealAffineMap : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
  let lin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p ↦ (3 * p.1 - 2 * p.2, 2 * p.1 - p.2)
      map_add' := fun p q ↦ by ext <;> simp <;> ring
      map_smul' := fun c p ↦ by ext <;> simp <;> ring }
  { toFun := affSReal
    linear := lin
    map_vadd' := fun p v ↦ by ext <;> { simp [lin, vadd_eq_add]; ring } }

@[simp] theorem coe_affSRealAffineMap : (affSRealAffineMap : ℝ × ℝ → ℝ × ℝ) = affSReal := rfl

theorem affG_injective : Function.Injective affG := fun _ _ h ↦ by
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [affG_fst, affG_snd] at h1 h2; ext <;> omega

theorem affS_injective : Function.Injective affS := fun _ _ h ↦ by
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [affS_fst, affS_snd] at h1 h2; ext <;> omega

theorem affGReal_injective : Function.Injective affGReal := fun _ _ h ↦ by
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [affGReal_fst, affGReal_snd] at h1 h2; ext <;> linarith

theorem affSReal_injective : Function.Injective affSReal := fun _ _ h ↦ by
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [affSReal_fst, affSReal_snd] at h1 h2; ext <;> linarith

/-- Fixed-point locus of `affGReal`: the horizontal line `y = 0`. -/
theorem affGReal_fixed_iff (p : ℝ × ℝ) : affGReal p = p ↔ p.2 = 0 := by
  rw [Prod.ext_iff, affGReal_fst, affGReal_snd]
  exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, rfl⟩⟩

/-- Fixed-point locus of `affSReal`: the line `y = x + 1 / 2`. -/
theorem affSReal_fixed_iff (p : ℝ × ℝ) : affSReal p = p ↔ p.2 = p.1 + 1 / 2 := by
  rw [Prod.ext_iff, affSReal_fst, affSReal_snd]
  exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- Unique common fixed point `(-1 / 2, 0)` of `affGReal` and `affSReal`. -/
theorem affReal_common_fixed_iff (p : ℝ × ℝ) :
    (affGReal p = p ∧ affSReal p = p) ↔ p = (-1 / 2, 0) := by
  rw [affGReal_fixed_iff, affSReal_fixed_iff, Prod.ext_iff]
  exact ⟨fun h ↦ ⟨by linarith, h.1⟩, fun h ↦ ⟨h.2, by linarith⟩⟩

/-- Matrix `G ∈ SL(3, ℤ)` realizing `affG` in homogeneous coordinates. -/
def matG : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], by rw [Matrix.det_fin_three]; norm_num⟩
theorem matG_def :
    matG = ⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], by rw [Matrix.det_fin_three]; norm_num⟩ := rfl
@[simp] theorem coe_matG :
    (matG : Matrix (Fin 3) (Fin 3) ℤ) = !![1, 1, 0; 0, 1, 0; 0, 0, 1] := rfl

/-- Matrix `S ∈ SL(3, ℤ)` realizing `affS` in homogeneous coordinates. -/
def matS : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![3, -2, 1; 2, -1, 1; 0, 0, 1], by rw [Matrix.det_fin_three]; norm_num⟩
theorem matS_def :
    matS = ⟨!![3, -2, 1; 2, -1, 1; 0, 0, 1], by rw [Matrix.det_fin_three]; norm_num⟩ := rfl
@[simp] theorem coe_matS :
    (matS : Matrix (Fin 3) (Fin 3) ℤ) = !![3, -2, 1; 2, -1, 1; 0, 0, 1] := rfl

theorem coe_matS_inv :
    (matS⁻¹.1 : Matrix (Fin 3) (Fin 3) ℤ) = !![-1, 2, -1; -2, 3, -1; 0, 0, 1] := by
  let sInv : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
    ⟨!![-1, 2, -1; -2, 3, -1; 0, 0, 1], by rw [Matrix.det_fin_three]; norm_num⟩
  have hmul : matS * sInv = 1 := by
    apply Subtype.ext; ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [sInv]
  rw [← eq_inv_of_mul_eq_one_right hmul]

/-- The group generated by `matG` and `matS` is not free: `(matG * matS⁻¹) ^ 4 = 1`. -/
theorem matG_mul_matS_inv_pow_four : (matG * matS⁻¹) ^ 4 = 1 := by
  let gs : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
    ⟨!![-3, 5, -2; -2, 3, -1; 0, 0, 1], by rw [Matrix.det_fin_three]; norm_num⟩
  have hgs : matG * matS⁻¹ = gs := by
    apply Subtype.ext; ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, coe_matS_inv]
    fin_cases i <;> fin_cases j <;> simp [gs]
  let gs2 : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
    ⟨!![-1, 0, -1; 0, -1, 0; 0, 0, 1], by rw [Matrix.det_fin_three]; norm_num⟩
  have hgs2 : gs ^ 2 = gs2 := by
    apply Subtype.ext; ext i j
    rw [sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [gs, gs2]
  rw [hgs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hgs2]
  apply Subtype.ext; ext i j
  rw [sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [gs2]

/-- The group homomorphism `FreeGroup Bool →* SL(3, ℤ)` sending `false ↦ matG` and `true ↦ matS`
is not injective because `(matG * matS⁻¹) ^ 4 = 1`. -/
theorem freeGroup_lift_matG_matS_not_injective :
    ¬ Function.Injective (FreeGroup.lift (Bool.rec matG matS)) := by
  intro hinj
  let w : FreeGroup Bool := FreeGroup.of false * (FreeGroup.of true)⁻¹
  have hmap : FreeGroup.lift (Bool.rec matG matS) (w ^ 4) =
      FreeGroup.lift (Bool.rec matG matS) 1 := by
    simp only [w, map_pow, map_mul, map_inv, FreeGroup.lift_apply_of, map_one]
    exact matG_mul_matS_inv_pow_four
  have hw4 : w ^ 4 = 1 := hinj hmap
  have hlen1 : (w ^ 4).toWord.length = 0 := by rw [hw4, FreeGroup.toWord_one]; rfl
  have hlen2 : (w ^ 4).toWord.length = 8 := by decide
  omega

/-- Submonoid `H ⊆ SL(3, ℤ)` generated by `matG` and `matS`. -/
def H : Submonoid (Matrix.SpecialLinearGroup (Fin 3) ℤ) := Submonoid.closure {matG, matS}
theorem H_def : H = Submonoid.closure {matG, matS} := rfl
@[simp] theorem matG_mem_H : matG ∈ H := Submonoid.subset_closure (by simp)
@[simp] theorem matS_mem_H : matS ∈ H := Submonoid.subset_closure (by simp)

/-- Subgroup `⟨G, S⟩ ⊆ SL(3, ℤ)` generated by `matG` and `matS`. -/
def groupSG : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ) := Subgroup.closure {matG, matS}
theorem groupSG_def : groupSG = Subgroup.closure {matG, matS} := rfl
@[simp] theorem matG_mem_groupSG : matG ∈ groupSG := Subgroup.subset_closure (by simp)
@[simp] theorem matS_mem_groupSG : matS ∈ groupSG := Subgroup.subset_closure (by simp)

theorem groupSG_torsion_element :
    (⟨matG, matG_mem_groupSG⟩ * (⟨matS, matS_mem_groupSG⟩)⁻¹ : groupSG) ^ 4 = 1 ∧
      (⟨matG, matG_mem_groupSG⟩ * (⟨matS, matS_mem_groupSG⟩)⁻¹ : groupSG) ≠ 1 := by
  refine ⟨Subtype.ext ?_, fun heq ↦ ?_⟩
  · simp only [Subgroup.coe_pow, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one]
    exact matG_mul_matS_inv_pow_four
  · have hmat := congrArg (fun g : groupSG ↦ (g.1 : Matrix (Fin 3) (Fin 3) ℤ) 0 1) heq
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, coe_matG,
      coe_matS_inv] at hmat
    norm_num at hmat

/-- Subgroup of `SL(3, ℤ)` consisting of affine matrices with bottom row `![0, 0, 1]`. -/
def affSubgroup : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ) where
  carrier := {g | g.1 2 0 = 0 ∧ g.1 2 1 = 0 ∧ g.1 2 2 = 1}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    rcases hg with ⟨hg0, hg1, hg2⟩; rcases hh with ⟨hh0, hh1, hh2⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hg0, hg1, hg2, hh0, hh1, hh2]
  inv_mem' {g} hg := by
    rcases hg with ⟨hg0, hg1, hg2⟩
    have hmul : (g⁻¹).1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have heq0 : ((g⁻¹).1 * g.1) 2 0 = 0 := by rw [hmul]; simp
    have heq1 : ((g⁻¹).1 * g.1) 2 1 = 0 := by rw [hmul]; simp
    have heq2 : ((g⁻¹).1 * g.1) 2 2 = 1 := by rw [hmul]; simp
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hg0, hg1, hg2, mul_zero, add_zero,
      mul_one] at heq0 heq1 heq2
    have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      have hd := g.det_coe; rw [Matrix.det_fin_three] at hd
      simp only [hg0, hg1, hg2] at hd; linarith
    have ha : (g⁻¹).1 2 0 = 0 := by
      calc (g⁻¹).1 2 0
          = (g⁻¹).1 2 0 * (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) := by rw [hdet, mul_one]
        _ = g.1 1 1 * ((g⁻¹).1 2 0 * g.1 0 0 + (g⁻¹).1 2 1 * g.1 1 0) -
            g.1 1 0 * ((g⁻¹).1 2 0 * g.1 0 1 + (g⁻¹).1 2 1 * g.1 1 1) := by ring
        _ = 0 := by rw [heq0, heq1]; ring
    have hb : (g⁻¹).1 2 1 = 0 := by
      calc (g⁻¹).1 2 1
          = (g⁻¹).1 2 1 * (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) := by rw [hdet, mul_one]
        _ = g.1 0 0 * ((g⁻¹).1 2 0 * g.1 0 1 + (g⁻¹).1 2 1 * g.1 1 1) -
            g.1 0 1 * ((g⁻¹).1 2 0 * g.1 0 0 + (g⁻¹).1 2 1 * g.1 1 0) := by ring
        _ = 0 := by rw [heq0, heq1]; ring
    refine ⟨ha, hb, ?_⟩; rw [ha, hb] at heq2; linarith

@[simp] theorem mem_affSubgroup_iff {g : Matrix.SpecialLinearGroup (Fin 3) ℤ} :
    g ∈ affSubgroup ↔ g.1 2 0 = 0 ∧ g.1 2 1 = 0 ∧ g.1 2 2 = 1 := Iff.rfl
theorem matG_mem_affSubgroup : matG ∈ affSubgroup := by simp
theorem matS_mem_affSubgroup : matS ∈ affSubgroup := by simp
theorem H_le_affSubgroup : H ≤ affSubgroup.toSubmonoid := Submonoid.closure_le.mpr fun _ hg ↦ by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg; rcases hg with rfl | rfl <;> simp
theorem groupSG_le_affSubgroup : groupSG ≤ affSubgroup :=
  (Subgroup.closure_le affSubgroup).mpr fun _ hg ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg; rcases hg with rfl | rfl <;> simp
theorem H_le_groupSG : H ≤ groupSG.toSubmonoid := Submonoid.closure_le.mpr fun _ hg ↦ by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg; rcases hg with rfl | rfl <;> simp
theorem mem_H_bottom_row {w : Matrix.SpecialLinearGroup (Fin 3) ℤ} (hw : w ∈ H) :
    w.1 2 = ![0, 0, 1] := by
  obtain ⟨h0, h1, h2⟩ := H_le_affSubgroup hw; ext j; fin_cases j <;> simp [h0, h1, h2]
theorem mem_affSubgroup_preserves_z_int {w : Matrix.SpecialLinearGroup (Fin 3) ℤ}
    (hw : w ∈ affSubgroup) {v : Fin 3 → ℤ} (hv : v 2 = 1) : (w • v) 2 = 1 := by
  obtain ⟨h0, h1, h2⟩ := hw
  rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  simp [h0, h1, h2, hv]
theorem mem_H_preserves_z_int {w : Matrix.SpecialLinearGroup (Fin 3) ℤ} (hw : w ∈ H)
    {v : Fin 3 → ℤ} (hv : v 2 = 1) : (w • v) 2 = 1 :=
  mem_affSubgroup_preserves_z_int (H_le_affSubgroup hw) hv
theorem mem_affSubgroup_preserves_z_real {w : Matrix.SpecialLinearGroup (Fin 3) ℤ}
    (hw : w ∈ affSubgroup) {v : Fin 3 → ℝ} (hv : v 2 = 1) :
    ((w : Matrix.SpecialLinearGroup (Fin 3) ℝ) • v) 2 = 1 := by
  obtain ⟨h0, h1, h2⟩ := hw
  rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec,
    Matrix.SpecialLinearGroup.coe_matrix_coe, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp [Matrix.map_apply, h0, h1, h2, hv]
theorem mem_H_preserves_z_real {w : Matrix.SpecialLinearGroup (Fin 3) ℤ} (hw : w ∈ H)
    {v : Fin 3 → ℝ} (hv : v 2 = 1) :
    ((w : Matrix.SpecialLinearGroup (Fin 3) ℝ) • v) 2 = 1 :=
  mem_affSubgroup_preserves_z_real (H_le_affSubgroup hw) hv

/-- Induced action of `affSubgroup` on `ℤ × ℤ` via the plane `z = 1`. -/
instance instMulActionAffSubgroupIntProd : MulAction affSubgroup (ℤ × ℤ) where
  smul g p := ((g.1 • ![p.1, p.2, 1]) 0, (g.1 • ![p.1, p.2, 1]) 1)
  one_smul p := by
    change (((1 : affSubgroup).1 • ![p.1, p.2, 1]) 0,
      ((1 : affSubgroup).1 • ![p.1, p.2, 1]) 1) = p
    rw [Subgroup.coe_one, one_smul]; rfl
  mul_smul g₁ g₂ p := by
    have hz : (g₂.1 • ![p.1, p.2, 1]) 2 = 1 := mem_affSubgroup_preserves_z_int g₂.2 rfl
    have hvec : g₂.1 • ![p.1, p.2, 1] =
        ![(g₂.1 • ![p.1, p.2, 1]) 0, (g₂.1 • ![p.1, p.2, 1]) 1, 1] := by
      ext i; fin_cases i <;> simp [hz]
    change (((g₁ * g₂).1 • ![p.1, p.2, 1]) 0, ((g₁ * g₂).1 • ![p.1, p.2, 1]) 1) = _
    rw [Subgroup.coe_mul, mul_smul, hvec]; rfl

/-- Induced action of `H` on `ℤ × ℤ` via the plane `z = 1`. -/
instance instMulActionHIntProd : MulAction H (ℤ × ℤ) where
  smul w p := ((w.1 • ![p.1, p.2, 1]) 0, (w.1 • ![p.1, p.2, 1]) 1)
  one_smul p := by
    change (((1 : H).1 • ![p.1, p.2, 1]) 0, ((1 : H).1 • ![p.1, p.2, 1]) 1) = p
    rw [Submonoid.coe_one, one_smul]; rfl
  mul_smul w₁ w₂ p := by
    have hz : (w₂.1 • ![p.1, p.2, 1]) 2 = 1 := mem_H_preserves_z_int w₂.2 rfl
    have hvec : w₂.1 • ![p.1, p.2, 1] =
        ![(w₂.1 • ![p.1, p.2, 1]) 0, (w₂.1 • ![p.1, p.2, 1]) 1, 1] := by
      ext i; fin_cases i <;> simp [hz]
    change (((w₁ * w₂).1 • ![p.1, p.2, 1]) 0, ((w₁ * w₂).1 • ![p.1, p.2, 1]) 1) = _
    rw [Submonoid.coe_mul, mul_smul, hvec]; rfl

/-- Induced action of `groupSG` on `ℤ × ℤ` via the plane `z = 1`. -/
instance instMulActionGroupSGIntProd : MulAction groupSG (ℤ × ℤ) :=
  MulAction.compHom (ℤ × ℤ) (Subgroup.inclusion groupSG_le_affSubgroup)

/-- Induced action of `affSubgroup` on `ℝ × ℝ` via the plane `z = 1`. -/
instance instMulActionAffSubgroupRealProd : MulAction affSubgroup (ℝ × ℝ) where
  smul g p :=
    (((g.1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) • ![p.1, p.2, 1]) 0,
     ((g.1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) • ![p.1, p.2, 1]) 1)
  one_smul p := by
    have h1 : ((1 : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
        Matrix.SpecialLinearGroup (Fin 3) ℝ) = 1 :=
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)).map_one
    change ((((1 : affSubgroup).1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) • ![p.1, p.2, 1]) 0,
      (((1 : affSubgroup).1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) • ![p.1, p.2, 1]) 1) = p
    rw [Subgroup.coe_one, h1, one_smul]; rfl
  mul_smul g₁ g₂ p := by
    have hz : ((g₂.1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) • ![p.1, p.2, 1]) 2 = 1 :=
      mem_affSubgroup_preserves_z_real g₂.2 rfl
    have hvec : (g₂.1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) • ![p.1, p.2, 1] =
        ![((g₂.1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) • ![p.1, p.2, 1]) 0,
          ((g₂.1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) • ![p.1, p.2, 1]) 1, 1] := by
      ext i; fin_cases i <;> simp [hz]
    have hcast : (((g₁ * g₂).1 : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
        Matrix.SpecialLinearGroup (Fin 3) ℝ) =
        (g₁.1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) *
          (g₂.1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) := by
      rw [Subgroup.coe_mul]
      exact (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)).map_mul g₁.1 g₂.1
    change ((((g₁ * g₂).1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) • ![p.1, p.2, 1]) 0,
      (((g₁ * g₂).1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) • ![p.1, p.2, 1]) 1) = _
    rw [hcast, mul_smul, hvec]; rfl

/-- Induced action of `H` on `ℝ × ℝ` via the plane `z = 1`. -/
instance instMulActionHRealProd : MulAction H (ℝ × ℝ) :=
  MulAction.compHom (ℝ × ℝ)
    ({ toFun := fun w ↦ ⟨w.1, H_le_affSubgroup w.2⟩,
       map_one' := rfl, map_mul' := fun _ _ ↦ rfl } : H →* affSubgroup)

/-- Induced action of `groupSG` on `ℝ × ℝ` via the plane `z = 1`. -/
instance instMulActionGroupSGRealProd : MulAction groupSG (ℝ × ℝ) :=
  MulAction.compHom (ℝ × ℝ) (Subgroup.inclusion groupSG_le_affSubgroup)

@[simp] theorem matG_H_smul (p : ℤ × ℤ) : (⟨matG, matG_mem_H⟩ : H) • p = affG p := by
  change ((matG • ![p.1, p.2, 1]) 0, (matG • ![p.1, p.2, 1]) 1) = affG p
  ext <;> simp [Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp] theorem matS_H_smul (p : ℤ × ℤ) : (⟨matS, matS_mem_H⟩ : H) • p = affS p := by
  change ((matS • ![p.1, p.2, 1]) 0, (matS • ![p.1, p.2, 1]) 1) = affS p
  ext <;>
    (simp [Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
@[simp] theorem matG_groupSG_smul (p : ℤ × ℤ) :
    (⟨matG, matG_mem_groupSG⟩ : groupSG) • p = affG p := matG_H_smul p
@[simp] theorem matS_groupSG_smul (p : ℤ × ℤ) :
    (⟨matS, matS_mem_groupSG⟩ : groupSG) • p = affS p := matS_H_smul p
@[simp] theorem matG_affSubgroup_smul_real (p : ℝ × ℝ) :
    (⟨matG, matG_mem_affSubgroup⟩ : affSubgroup) • p = affGReal p := by
  change (((matG : Matrix.SpecialLinearGroup (Fin 3) ℝ) • ![p.1, p.2, 1]) 0,
    ((matG : Matrix.SpecialLinearGroup (Fin 3) ℝ) • ![p.1, p.2, 1]) 1) = affGReal p
  ext <;> simp [Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp] theorem matS_affSubgroup_smul_real (p : ℝ × ℝ) :
    (⟨matS, matS_mem_affSubgroup⟩ : affSubgroup) • p = affSReal p := by
  change (((matS : Matrix.SpecialLinearGroup (Fin 3) ℝ) • ![p.1, p.2, 1]) 0,
    ((matS : Matrix.SpecialLinearGroup (Fin 3) ℝ) • ![p.1, p.2, 1]) 1) = affSReal p
  ext <;>
    (simp [Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
@[simp] theorem matG_H_smul_real (p : ℝ × ℝ) :
    (⟨matG, matG_mem_H⟩ : H) • p = affGReal p := matG_affSubgroup_smul_real p
@[simp] theorem matS_H_smul_real (p : ℝ × ℝ) :
    (⟨matS, matS_mem_H⟩ : H) • p = affSReal p := matS_affSubgroup_smul_real p
@[simp] theorem matG_groupSG_smul_real (p : ℝ × ℝ) :
    (⟨matG, matG_mem_groupSG⟩ : groupSG) • p = affGReal p := matG_affSubgroup_smul_real p
@[simp] theorem matS_groupSG_smul_real (p : ℝ × ℝ) :
    (⟨matS, matS_mem_groupSG⟩ : groupSG) • p = affSReal p := matS_affSubgroup_smul_real p


/-- Unique common fixed point `(-1 / 2, 0)` of the `H`-action on `ℝ × ℝ`. -/
theorem H_common_fixed_real_iff (p : ℝ × ℝ) :
    (∀ w : H, w • p = p) ↔ p = (-1 / 2, 0) := by
  constructor
  · intro h
    have hG : affGReal p = p := by simpa [matG_H_smul_real] using h ⟨matG, matG_mem_H⟩
    have hS : affSReal p = p := by simpa [matS_H_smul_real] using h ⟨matS, matS_mem_H⟩
    exact (affReal_common_fixed_iff p).mp ⟨hG, hS⟩
  · intro hp ⟨m, hm⟩
    obtain ⟨hG, hS⟩ := (affReal_common_fixed_iff p).mpr hp
    induction hm using Submonoid.closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · simpa [matG_H_smul_real] using hG
      · simpa [matS_H_smul_real] using hS
    | one => exact one_smul H p
    | mul x y hx hy ihx ihy =>
      have hmul : (⟨x * y, H.mul_mem hx hy⟩ : H) = (⟨x, hx⟩ : H) * (⟨y, hy⟩ : H) := rfl
      rw [hmul, mul_smul, ihy, ihx]

/-- Evaluation of a word `w : FreeMonoid Bool` as an affine transformation on `ℤ × ℤ`. -/
def evalWord (w : FreeMonoid Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  w.toList.foldr (fun b q ↦ Bool.rec affG affS b q) p
theorem evalWord_def (w : FreeMonoid Bool) (p : ℤ × ℤ) :
    evalWord w p = w.toList.foldr (fun b q ↦ Bool.rec affG affS b q) p := rfl
@[simp] theorem evalWord_one (p : ℤ × ℤ) : evalWord 1 p = p := rfl
@[simp] theorem evalWord_of_false (p : ℤ × ℤ) : evalWord (FreeMonoid.of false) p = affG p := rfl
@[simp] theorem evalWord_of_true (p : ℤ × ℤ) : evalWord (FreeMonoid.of true) p = affS p := rfl
@[simp] theorem evalWord_mul (w₁ w₂ : FreeMonoid Bool) (p : ℤ × ℤ) :
    evalWord (w₁ * w₂) p = evalWord w₁ (evalWord w₂ p) := by
  simp [evalWord_def, List.foldr_append]

/-- Evaluation of a word `w : FreeMonoid Bool` on `ℝ × ℝ`. -/
def evalWordReal (w : FreeMonoid Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  w.toList.foldr (fun b q ↦ Bool.rec affGReal affSReal b q) p
theorem evalWordReal_def (w : FreeMonoid Bool) (p : ℝ × ℝ) :
    evalWordReal w p = w.toList.foldr (fun b q ↦ Bool.rec affGReal affSReal b q) p := rfl
@[simp] theorem evalWordReal_one (p : ℝ × ℝ) : evalWordReal 1 p = p := rfl
@[simp] theorem evalWordReal_of_false (p : ℝ × ℝ) :
    evalWordReal (FreeMonoid.of false) p = affGReal p := rfl
@[simp] theorem evalWordReal_of_true (p : ℝ × ℝ) :
    evalWordReal (FreeMonoid.of true) p = affSReal p := rfl
@[simp] theorem evalWordReal_mul (w₁ w₂ : FreeMonoid Bool) (p : ℝ × ℝ) :
    evalWordReal (w₁ * w₂) p = evalWordReal w₁ (evalWordReal w₂ p) := by
  simp [evalWordReal_def, List.foldr_append]

theorem evalWordReal_intCast (w : FreeMonoid Bool) (p : ℤ × ℤ) :
    evalWordReal w ((p.1 : ℝ), (p.2 : ℝ)) =
      (((evalWord w p).1 : ℝ), ((evalWord w p).2 : ℝ)) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul b u ih =>
    rw [evalWordReal_mul, evalWord_mul, ih]
    cases b <;> simp [affGReal, affSReal, affG, affS]

/-- Monoid homomorphism `FreeMonoid Bool →* SL(3, ℤ)` sending `false ↦ matG` and `true ↦ matS`. -/
def evalMat (w : FreeMonoid Bool) : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  FreeMonoid.lift (Bool.rec matG matS) w
theorem evalMat_def (w : FreeMonoid Bool) :
    evalMat w = FreeMonoid.lift (Bool.rec matG matS) w := rfl
@[simp] theorem evalMat_one : evalMat 1 = 1 := rfl
@[simp] theorem evalMat_of_false : evalMat (FreeMonoid.of false) = matG := rfl
@[simp] theorem evalMat_of_true : evalMat (FreeMonoid.of true) = matS := rfl
@[simp] theorem evalMat_mul (w₁ w₂ : FreeMonoid Bool) :
    evalMat (w₁ * w₂) = evalMat w₁ * evalMat w₂ := by
  rw [evalMat_def, evalMat_def, evalMat_def, map_mul]

theorem evalMat_mem_H (w : FreeMonoid Bool) : evalMat w ∈ H := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp [H.one_mem]
  | of_mul b u ih =>
    rw [evalMat_mul]; cases b
    · exact H.mul_mem matG_mem_H ih
    · exact H.mul_mem matS_mem_H ih

private lemma exists_evalMat_of_mem_H {m : Matrix.SpecialLinearGroup (Fin 3) ℤ} (hm : m ∈ H) :
    ∃ u : FreeMonoid Bool, evalMat u = m := by
  induction hm using Submonoid.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨FreeMonoid.of false, evalMat_of_false⟩
    · exact ⟨FreeMonoid.of true, evalMat_of_true⟩
  | one => exact ⟨1, evalMat_one⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨ux, rfl⟩ := ihx; obtain ⟨uy, rfl⟩ := ihy
    exact ⟨ux * uy, evalMat_mul ux uy⟩

theorem evalMat_smul_vec (w : FreeMonoid Bool) (p : ℤ × ℤ) :
    evalMat w • ![p.1, p.2, 1] = ![(evalWord w p).1, (evalWord w p).2, 1] := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul b u ih =>
    rw [evalMat_mul, mul_smul, ih, evalWord_mul]
    cases b
    · rw [evalMat_of_false, evalWord_of_false]
      ext i; fin_cases i <;>
        simp [Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · rw [evalMat_of_true, evalWord_of_true]
      ext i; fin_cases i <;>
        simp [Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        ring

theorem evalMat_smul_intProd (w : FreeMonoid Bool) (p : ℤ × ℤ) :
    (⟨evalMat w, evalMat_mem_H w⟩ : H) • p = evalWord w p := by
  change ((evalMat w • ![p.1, p.2, 1]) 0, (evalMat w • ![p.1, p.2, 1]) 1) = evalWord w p
  rw [evalMat_smul_vec]; rfl

theorem evalWord_wedge_bounds {p : ℤ × ℤ} (h1 : 1 ≤ p.2) (h2 : p.2 ≤ p.1) (w : FreeMonoid Bool) :
    1 ≤ (evalWord w p).2 ∧ (evalWord w p).2 ≤ (evalWord w p).1 := by
  induction w using FreeMonoid.inductionOn' with
  | one => exact ⟨h1, h2⟩
  | of_mul b u ih =>
    rw [evalWord_mul]
    cases b <;> simp only [evalWord_of_false, evalWord_of_true, affG_fst, affG_snd,
      affS_fst, affS_snd] <;> omega

theorem evalWord_one_one_bounds (w : FreeMonoid Bool) :
    1 ≤ (evalWord w (1, 1)).2 ∧ (evalWord w (1, 1)).2 ≤ (evalWord w (1, 1)).1 :=
  evalWord_wedge_bounds le_rfl le_rfl w

/-- Exact characterization of `stepChanged (i + 1)` as the `evalWord`-orbit of `(1, 1)` of
word length `i`. -/
theorem mem_stepChanged_succ_iff (i n k : ℕ) :
    (n, k) ∈ stepChanged (i + 1) ↔
      ∃ w : FreeMonoid Bool, w.toList.length = i ∧ evalWord w (1, 1) = ((n : ℤ), (k : ℤ)) := by
  induction i generalizing n k with
  | zero =>
    rw [stepChanged_one, Finset.mem_singleton]; constructor
    · intro heq; cases heq; exact ⟨1, rfl, rfl⟩
    · rintro ⟨w, hlen, heval⟩
      have hw1 : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp hlen)
      subst hw1; rw [evalWord_one] at heval
      have hn : n = 1 := by have h := congrArg Prod.fst heval; dsimp at h; omega
      have hk : k = 1 := by have h := congrArg Prod.snd heval; dsimp at h; omega
      subst hn; subst hk; rfl
  | succ i ih =>
    rw [stepChanged_succ, Finset.mem_union, Finset.mem_image, Finset.mem_image]; constructor
    · rintro (⟨ab, hab, heq⟩ | ⟨ab, hab, heq⟩)
      · rw [Finset.mem_filter] at hab
        obtain ⟨u, hlen, hu⟩ := (ih ab.1 ab.2).mp hab.1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        refine ⟨FreeMonoid.of false * u, by simp [hlen], ?_⟩
        rw [evalWord_mul, hu, evalWord_of_false, affG_mk]; ext <;> simp
      · obtain ⟨u, hlen, hu⟩ := (ih ab.1 ab.2).mp hab
        have hle : ab.2 ≤ ab.1 := by
          rcases stepChanged_bounds (i + 1) hab with ⟨h0, _⟩ | ⟨_, _, _, hle⟩
          · exact absurd h0 (Nat.succ_ne_zero i)
          · exact hle
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        refine ⟨FreeMonoid.of true * u, by simp [hlen], ?_⟩
        rw [evalWord_mul, hu, evalWord_of_true, affS_mk]; ext <;> dsimp <;> omega
    · rintro ⟨w, hlen, heval⟩
      cases w using FreeMonoid.mulCasesOn with
      | one => simp at hlen
      | of_mul b u =>
        have hulen : u.toList.length = i := by simpa using hlen
        obtain ⟨hb, hba⟩ := evalWord_one_one_bounds u
        let a : ℕ := (evalWord u (1, 1)).1.toNat; let c : ℕ := (evalWord u (1, 1)).2.toNat
        have hu : evalWord u (1, 1) = ((a : ℤ), (c : ℤ)) := by ext <;> dsimp [a, c] <;> omega
        have hmem : (a, c) ∈ stepChanged (i + 1) := (ih a c).mpr ⟨u, hulen, hu⟩
        rw [evalWord_mul, hu] at heval; cases b
        · rw [evalWord_of_false, affG_mk] at heval; obtain ⟨hfst, hsnd⟩ := Prod.mk.inj heval
          refine Or.inl ⟨(a, c), Finset.mem_filter.mpr ⟨hmem, by dsimp [c]; omega⟩, ?_⟩
          ext <;> omega
        · rw [evalWord_of_true, affS_mk] at heval; obtain ⟨hfst, hsnd⟩ := Prod.mk.inj heval
          refine Or.inr ⟨(a, c), hmem, ?_⟩; ext <;> omega

theorem isCreatedAtStep_zero_iff {n k : ℕ} : isCreatedAtStep 0 n k ↔ n = 0 ∧ k = 0 := by
  rw [isCreatedAtStep_iff_mem_stepChanged]; simp

theorem isCreatedAtStep_succ_iff {j n k : ℕ} :
    isCreatedAtStep (j + 1) n k ↔ 0 < F n k ∧ stepF (j + 1) n k ≠ stepF j n k := by
  rw [isCreatedAtStep_iff, stepF_def, stepF_def, stepState_succ_ne_iff]

theorem stepF_pos_iff_mem_orbit {i n k : ℕ} (hne : (n, k) ≠ (0, 0)) :
    0 < stepF i n k ↔
      ∃ w : FreeMonoid Bool, w.toList.length < i ∧ evalWord w (1, 1) = ((n : ℤ), (k : ℤ)) := by
  rw [stepF_pos_iff_exists_stepChanged]; constructor
  · rintro ⟨j, hj, hmem⟩; cases j with
    | zero => rw [stepChanged_zero, Finset.mem_singleton] at hmem; exact absurd hmem hne
    | succ m =>
      obtain ⟨w, _, heval⟩ := (mem_stepChanged_succ_iff m n k).mp hmem; exact ⟨w, by omega, heval⟩
  · rintro ⟨w, hlt, heval⟩
    exact ⟨w.toList.length + 1, by omega, (mem_stepChanged_succ_iff _ n k).mpr ⟨w, rfl, heval⟩⟩

/-- For `0 < n` and `0 < k`, `0 < F n k` iff `(n, k)` lies in the `FreeMonoid Bool`-orbit
of `(1, 1)`. -/
theorem F_pos_iff_mem_orbit {n k : ℕ} :
    0 < n → 0 < k →
      (0 < F n k ↔ ∃ w : FreeMonoid Bool, evalWord w (1, 1) = ((n : ℤ), (k : ℤ))) := by
  intro hn hk
  rw [F_def, stepF_pos_iff_mem_orbit (fun h ↦ hk.ne' (congrArg Prod.snd h))]
  refine ⟨fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  have hmem : (n, k) ∈ stepChanged (w.toList.length + 1) :=
    (mem_stepChanged_succ_iff _ n k).mpr ⟨w, rfl, hw⟩
  rcases stepChanged_bounds (w.toList.length + 1) hmem with ⟨h0, _⟩ | ⟨_, hle, _, _⟩
  · exact absurd h0 (Nat.succ_ne_zero _)
  · dsimp at hle; exact ⟨w, by omega, hw⟩

/-- For `1 < n` and `1 < k`, `0 < F n k` iff `(n, k)` is reached from `(1, 1)` by a non-empty
word `w ≠ 1` in `FreeMonoid Bool` (Section 2, line 168). -/
theorem F_pos_iff_mem_orbit_gt_one {n k : ℕ} (hn : 1 < n) (hk : 1 < k) :
    0 < F n k ↔ ∃ w : FreeMonoid Bool, w ≠ 1 ∧ evalWord w (1, 1) = ((n : ℤ), (k : ℤ)) := by
  rw [F_pos_iff_mem_orbit (by omega) (by omega)]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, fun h1 ↦ by subst h1; simp at hw; omega, hw⟩,
    fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩⟩

/-- For `0 < n` and `0 < k`, `0 < F n k` iff `(n, k)` lies in the `H`-orbit of `(1, 1)`. -/
theorem F_pos_iff_mem_H_orbit {n k : ℕ} :
    0 < n → 0 < k →
      (0 < F n k ↔ ∃ w : H, w • ((1, 1) : ℤ × ℤ) = ((n : ℤ), (k : ℤ))) := by
  intro hn hk
  rw [F_pos_iff_mem_orbit hn hk]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨⟨evalMat u, evalMat_mem_H u⟩, by rw [evalMat_smul_intProd, hu]⟩
  · rintro ⟨⟨m, hm⟩, hsmul⟩
    obtain ⟨u, rfl⟩ := exists_evalMat_of_mem_H hm
    exact ⟨u, by rw [← evalMat_smul_intProd]; exact hsmul⟩

end Papers.arxiv_2102_02739
