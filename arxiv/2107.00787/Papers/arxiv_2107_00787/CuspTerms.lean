module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Sums of
   triangular numbers and sums of squares", arXiv:2107.00787, https://arxiv.org/abs/2107.00787,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126580. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00787.GeneratingForms
public import TauCeti.Algebra.Module.ZLattice.GaussSum
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
public import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm
import Mathlib.Data.Nat.Totient
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Asymptotics

/-!
# Cusp Representatives `R(12)`, `R(48)` and Theta Cusp Constant Terms

This module formalizes the inequivalent cusp representative lists `R(12)` (6 cusps of `Γ₀(12)`)
and `R(48)` (12 cusps of `Γ₀(48)`), proves the cusp-orbit completeness and cuspidality criteria
for modular forms with nebentypus character at levels `12` and `48`, derives the cusp constant
term formula for rank-2 diagonal lattice theta forms `thetaForm2D` in terms of rank-1 lattice
Gauss sums, and establishes the core 1D quadratic Gauss sum `ZMod` and reduction lemmas used to
evaluate cusp constant terms of `φ(z)^a φ(3z)^b` and `Ψ₈(z)^a Ψ₈(3z)^b`.

## Main declarations

* `Papers.arxiv_2107_00787.cuspMat1`, `cuspMat_3_4`, `cuspMat_7_12`, `cuspsR12`, `cuspsR48`:
  explicit `SL(2, ℤ)` cusp representatives for `R(12)` and `R(48)` (`main.tex:1248-1255`).
* `Papers.arxiv_2107_00787.mem_cuspFormSubmodule_of_cuspsR12`,
  `Papers.arxiv_2107_00787.mem_cuspFormSubmodule_of_cuspsR48`: cuspidality criterion via
  vanishing of `ModularForm.constantTermAt` on `cuspsR12` and `cuspsR48`.
* `Papers.arxiv_2107_00787.constantTermAt_thetaForm2D`,
  `Papers.arxiv_2107_00787.gaussSum_L1D`: cusp constant terms of `thetaForm2D` via explicit
  finite `ZMod c` Gauss sums of `L1D`.
-/

public section

open Complex Real Filter Matrix Matrix.SpecialLinearGroup Topology
open UpperHalfPlane hiding I
open CongruenceSubgroup
open scoped BigOperators MatrixGroups ModularForm Pointwise UpperHalfPlane

namespace Papers.arxiv_2107_00787

/-! ### Explicit `SL(2, ℤ)` cusp representatives for `R(12)` and `R(48)` -/

/-- The `SL(2, ℤ)` matrix `!![1, 0; c, 1]` representing the cusp `1 / c`. -/
def cuspMat1 (c : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; (c : ℤ), 1], by simp⟩

/-- Underlying matrix of `cuspMat1 c`. -/
theorem cuspMat1_def (c : ℕ) :
    (cuspMat1 c : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (c : ℤ), 1] := by
  rw [cuspMat1]

/-- Top-left entry of `cuspMat1 c`. -/
@[simp] theorem cuspMat1_zero_zero (c : ℕ) : cuspMat1 c 0 0 = 1 := by
  rw [cuspMat1]; rfl

/-- Top-right entry of `cuspMat1 c`. -/
@[simp] theorem cuspMat1_zero_one (c : ℕ) : cuspMat1 c 0 1 = 0 := by
  rw [cuspMat1]; rfl

/-- Bottom-left entry of `cuspMat1 c`. -/
@[simp] theorem cuspMat1_one_zero (c : ℕ) : cuspMat1 c 1 0 = (c : ℤ) := by
  rw [cuspMat1]; rfl

/-- Bottom-right entry of `cuspMat1 c`. -/
@[simp] theorem cuspMat1_one_one (c : ℕ) : cuspMat1 c 1 1 = 1 := by
  rw [cuspMat1]; rfl

/-- The `SL(2, ℤ)` matrix `!![3, 2; 4, 3]` representing the cusp `3 / 4`. -/
def cuspMat_3_4 : SL(2, ℤ) :=
  ⟨!![3, 2; 4, 3], by decide⟩

/-- Underlying matrix of `cuspMat_3_4`. -/
theorem cuspMat_3_4_def :
    (cuspMat_3_4 : Matrix (Fin 2) (Fin 2) ℤ) = !![3, 2; 4, 3] := by
  rw [cuspMat_3_4]

/-- Top-left entry of `cuspMat_3_4`. -/
@[simp] theorem cuspMat_3_4_zero_zero : cuspMat_3_4 0 0 = 3 := by
  rw [cuspMat_3_4]; rfl

/-- Top-right entry of `cuspMat_3_4`. -/
@[simp] theorem cuspMat_3_4_zero_one : cuspMat_3_4 0 1 = 2 := by
  rw [cuspMat_3_4]; rfl

/-- Bottom-left entry of `cuspMat_3_4`. -/
@[simp] theorem cuspMat_3_4_one_zero : cuspMat_3_4 1 0 = 4 := by
  rw [cuspMat_3_4]; rfl

/-- Bottom-right entry of `cuspMat_3_4`. -/
@[simp] theorem cuspMat_3_4_one_one : cuspMat_3_4 1 1 = 3 := by
  rw [cuspMat_3_4]; rfl

/-- The `SL(2, ℤ)` matrix `!![7, 4; 12, 7]` representing the cusp `7 / 12`. -/
def cuspMat_7_12 : SL(2, ℤ) :=
  ⟨!![7, 4; 12, 7], by decide⟩

/-- Underlying matrix of `cuspMat_7_12`. -/
theorem cuspMat_7_12_def :
    (cuspMat_7_12 : Matrix (Fin 2) (Fin 2) ℤ) = !![7, 4; 12, 7] := by
  rw [cuspMat_7_12]

/-- Top-left entry of `cuspMat_7_12`. -/
@[simp] theorem cuspMat_7_12_zero_zero : cuspMat_7_12 0 0 = 7 := by
  rw [cuspMat_7_12]; rfl

/-- Top-right entry of `cuspMat_7_12`. -/
@[simp] theorem cuspMat_7_12_zero_one : cuspMat_7_12 0 1 = 4 := by
  rw [cuspMat_7_12]; rfl

/-- Bottom-left entry of `cuspMat_7_12`. -/
@[simp] theorem cuspMat_7_12_one_zero : cuspMat_7_12 1 0 = 12 := by
  rw [cuspMat_7_12]; rfl

/-- Bottom-right entry of `cuspMat_7_12`. -/
@[simp] theorem cuspMat_7_12_one_one : cuspMat_7_12 1 1 = 7 := by
  rw [cuspMat_7_12]; rfl

/-- The list `R(12)` of 6 inequivalent cusp representatives of `Γ₀(12)`:
`1/1, 1/2, 1/3, 1/4, 1/6, 1/12`. -/
def cuspsR12 : List SL(2, ℤ) :=
  [cuspMat1 1, cuspMat1 2, cuspMat1 3, cuspMat1 4, cuspMat1 6, cuspMat1 12]

/-- Unfolding lemma for `cuspsR12`. -/
theorem cuspsR12_def :
    cuspsR12 = [cuspMat1 1, cuspMat1 2, cuspMat1 3, cuspMat1 4, cuspMat1 6, cuspMat1 12] := by
  rw [cuspsR12]

/-- The list `R(48)` of 12 inequivalent cusp representatives of `Γ₀(48)`:
`1/1, 1/2, 1/3, 1/4, 3/4, 1/6, 1/8, 1/12, 7/12, 1/16, 1/24, 1/48`. -/
def cuspsR48 : List SL(2, ℤ) :=
  [cuspMat1 1, cuspMat1 2, cuspMat1 3, cuspMat1 4, cuspMat_3_4, cuspMat1 6, cuspMat1 8,
    cuspMat1 12, cuspMat_7_12, cuspMat1 16, cuspMat1 24, cuspMat1 48]

/-- Unfolding lemma for `cuspsR48`. -/
theorem cuspsR48_def :
    cuspsR48 = [cuspMat1 1, cuspMat1 2, cuspMat1 3, cuspMat1 4, cuspMat_3_4, cuspMat1 6,
      cuspMat1 8, cuspMat1 12, cuspMat_7_12, cuspMat1 16, cuspMat1 24, cuspMat1 48] := by
  rw [cuspsR48]

/-! ### Cusp-orbit completeness and cuspidality criterion -/

private def notSameGamma0Cusp (N : ℕ) (γ γ' : SL(2, ℤ)) : Prop :=
  ∀ j : ZMod N,
    ((γ 1 0 * γ' 1 1 - γ' 1 0 * γ 1 1 : ℤ) : ZMod N) + j * ((γ 1 0 * γ' 1 0 : ℤ) : ZMod N) ≠ 0

private instance instDecidableNotSameGamma0Cusp (N : ℕ) [NeZero N] (γ γ' : SL(2, ℤ)) :
    Decidable (notSameGamma0Cusp N γ γ') := by
  unfold notSameGamma0Cusp
  infer_instance

private lemma cuspOrbitOfSL2Z_ne_of_notSameGamma0Cusp {N : ℕ} [NeZero N] {γ γ' : SL(2, ℤ)}
    (h : notSameGamma0Cusp N γ γ') :
    (Gamma0 N).cuspOrbitOfSL2Z γ ≠ (Gamma0 N).cuspOrbitOfSL2Z γ' := by
  intro heq
  obtain ⟨j, hj⟩ := (TauCeti.cuspOrbitOfSL2Z_Gamma0_eq_iff (N := N) γ γ').mp heq
  have hzero : ((γ 1 0 * γ' 1 1 - γ' 1 0 * γ 1 1 + j * γ 1 0 * γ' 1 0 : ℤ) : ZMod N) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hj
  refine h (j : ZMod N) ?_
  push_cast at hzero ⊢
  linear_combination hzero

private lemma complete_cuspOrbit_of_nodup {N : ℕ} [NeZero N] {L : List SL(2, ℤ)}
    (hpos : 0 < L.length) (hcard : Nat.card ((Gamma0 N).map sl2zToPSL2R).CuspOrbit = L.length)
    (hnodup : (L.map (Gamma0 N).cuspOrbitOfSL2Z).Nodup) :
    ∀ γ : SL(2, ℤ), ∃ γ₀ ∈ L,
      (Gamma0 N).cuspOrbitOfSL2Z γ = (Gamma0 N).cuspOrbitOfSL2Z γ₀ := by
  classical
  have hfin : Finite ((Gamma0 N).map sl2zToPSL2R).CuspOrbit :=
    Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype ((Gamma0 N).map sl2zToPSL2R).CuspOrbit := Fintype.ofFinite _
  have hscard : (L.map (Gamma0 N).cuspOrbitOfSL2Z).toFinset.card =
      Fintype.card ((Gamma0 N).map sl2zToPSL2R).CuspOrbit := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, ← hcard, Nat.card_eq_fintype_card]
  have huniv := Finset.eq_univ_of_card _ hscard
  intro γ
  have hmem : (Gamma0 N).cuspOrbitOfSL2Z γ ∈ L.map (Gamma0 N).cuspOrbitOfSL2Z := by
    rw [← List.mem_toFinset, huniv]
    exact Finset.mem_univ _
  obtain ⟨γ₀, hγ₀, heq⟩ := List.mem_map.mp hmem
  exact ⟨γ₀, hγ₀, heq.symm⟩

private lemma mem_cuspFormSubmodule_of_complete {N : ℕ} [NeZero N] {k : ℤ}
    {χ : (ZMod N)ˣ →* ℂˣ} {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ TauCeti.modFormCharSpace k χ) {L : List SL(2, ℤ)}
    (hcomp : ∀ γ : SL(2, ℤ), ∃ γ₀ ∈ L,
      (Gamma0 N).cuspOrbitOfSL2Z γ = (Gamma0 N).cuspOrbitOfSL2Z γ₀) :
    f ∈ ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) k ↔
      ∀ γ ∈ L, ModularForm.constantTermAt γ f = 0 := by
  rw [ModularForm.mem_cuspFormSubmodule_iff_constantTermAt_eq_zero]
  refine ⟨fun h γ _ ↦ h γ, fun h γ ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, horb⟩ := hcomp γ
  rw [Subgroup.cuspOrbitOfSL2Z_eq_iff] at horb
  rcases horb with ⟨g, hg, hm⟩
  let g₀ : ↥(Gamma0 N) := ⟨g, hg⟩
  let m : SL(2, ℤ) := γ⁻¹ * g * γ₀
  have hγ : (g₀ : SL(2, ℤ)) * γ₀ = γ * m := by
    change g * γ₀ = γ * (γ⁻¹ * g * γ₀)
    group
  have h1 := ModularForm.constantTermAt_mul_left_of_mem_modFormCharSpace χ hf g₀ γ₀
  rw [hγ, ModularForm.constantTermAt_mul_of_c_eq_zero γ hm f, h γ₀ hγ₀, mul_zero] at h1
  have hu : (m 0 0 : ℂ) ^ k ≠ 0 := by
    have hdet := m.det_coe
    rw [Matrix.det_fin_two, show m 1 0 = 0 from hm, mul_zero, sub_zero] at hdet
    exact zpow_ne_zero _ (Int.cast_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet))
  have h1' : (m 0 0 : ℂ) ^ k * ModularForm.constantTermAt γ f = 0 := by
    simpa only [m] using h1
  exact (mul_eq_zero.mp h1').resolve_left hu

/-- The 6 matrices in `cuspsR12` represent pairwise distinct `Γ₀(12)`-cusp orbits. -/
theorem cuspsR12_nodup_cuspOrbit : (cuspsR12.map (Gamma0 12).cuspOrbitOfSL2Z).Nodup := by
  have hp : cuspsR12.Pairwise (notSameGamma0Cusp 12) := by
    rw [cuspsR12_def]
    decide
  exact List.Pairwise.map _ (fun _ _ ↦ cuspOrbitOfSL2Z_ne_of_notSameGamma0Cusp) hp

/-- Every cusp of `Γ₀(12)` is equivalent to one of the 6 representatives in `cuspsR12`. -/
theorem cuspsR12_complete_cuspOrbit (γ : SL(2, ℤ)) :
    ∃ γ₀ ∈ cuspsR12, (Gamma0 12).cuspOrbitOfSL2Z γ = (Gamma0 12).cuspOrbitOfSL2Z γ₀ := by
  refine complete_cuspOrbit_of_nodup (by rw [cuspsR12_def]; decide) ?_ cuspsR12_nodup_cuspOrbit γ
  rw [TauCeti.card_cuspOrbit_Gamma0, cuspsR12_def]
  decide

/-- The 12 matrices in `cuspsR48` represent pairwise distinct `Γ₀(48)`-cusp orbits. -/
theorem cuspsR48_nodup_cuspOrbit : (cuspsR48.map (Gamma0 48).cuspOrbitOfSL2Z).Nodup := by
  have hp : cuspsR48.Pairwise (notSameGamma0Cusp 48) := by
    rw [cuspsR48_def]
    decide
  exact List.Pairwise.map _ (fun _ _ ↦ cuspOrbitOfSL2Z_ne_of_notSameGamma0Cusp) hp

/-- Every cusp of `Γ₀(48)` is equivalent to one of the 12 representatives in `cuspsR48`. -/
theorem cuspsR48_complete_cuspOrbit (γ : SL(2, ℤ)) :
    ∃ γ₀ ∈ cuspsR48, (Gamma0 48).cuspOrbitOfSL2Z γ = (Gamma0 48).cuspOrbitOfSL2Z γ₀ := by
  refine complete_cuspOrbit_of_nodup (by rw [cuspsR48_def]; decide) ?_ cuspsR48_nodup_cuspOrbit γ
  rw [TauCeti.card_cuspOrbit_Gamma0, cuspsR48_def]
  decide

/-- A modular form in `M_k(Γ₀(12), χ)` is a cusp form if and only if its constant term vanishes
at all 6 cusp representatives in `cuspsR12`. -/
theorem mem_cuspFormSubmodule_of_cuspsR12 {k : ℤ} {χ : (ZMod 12)ˣ →* ℂˣ}
    {f : ModularForm ((Gamma1 12).map (mapGL ℝ)) k}
    (hf : f ∈ TauCeti.modFormCharSpace k χ) :
    f ∈ ModularForm.cuspFormSubmodule ((Gamma1 12).map (mapGL ℝ)) k ↔
      ∀ γ ∈ cuspsR12, ModularForm.constantTermAt γ f = 0 :=
  mem_cuspFormSubmodule_of_complete hf cuspsR12_complete_cuspOrbit

/-- A modular form in `M_k(Γ₀(48), χ)` is a cusp form if and only if its constant term vanishes
at all 12 cusp representatives in `cuspsR48`. -/
theorem mem_cuspFormSubmodule_of_cuspsR48 {k : ℤ} {χ : (ZMod 48)ˣ →* ℂˣ}
    {f : ModularForm ((Gamma1 48).map (mapGL ℝ)) k}
    (hf : f ∈ TauCeti.modFormCharSpace k χ) :
    f ∈ ModularForm.cuspFormSubmodule ((Gamma1 48).map (mapGL ℝ)) k ↔
      ∀ γ ∈ cuspsR48, ModularForm.constantTermAt γ f = 0 :=
  mem_cuspFormSubmodule_of_complete hf cuspsR48_complete_cuspOrbit

/-! ### Constant term of `thetaForm2D` and 1D lattice Gauss sums -/

private lemma sl2z_det_eq_one (γ : SL(2, ℤ)) :
    γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.prop
  rwa [Matrix.det_fin_two] at h

/-- Cusp constant term of `thetaForm2D m₁ m₂ hL` at any `γ ∈ SL(2, ℤ)` with positive lower-left
entry `γ 1 0 = c`, expressed via the 1D lattice Gauss sums of `L1D m₁` and `L1D m₂`. -/
theorem constantTermAt_thetaForm2D (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] {N : ℕ} [NeZero N]
    (hL : ZLattice.level (L2D m₁ m₂) ∣ N) (γ : SL(2, ℤ)) {c : ℕ} [NeZero c]
    (hc : γ 1 0 = (c : ℤ)) :
    ModularForm.constantTermAt γ (thetaForm2D m₁ m₂ hL) =
      (-I) * (ZLattice.gaussSum (L1D m₁) (isEven_L1D m₁) (γ 0 0) c *
        ZLattice.gaussSum (L1D m₂) (isEven_L1D m₂) (γ 0 0) c) /
      ((c : ℂ) * (Real.sqrt (2 * m₁ : ℝ) * Real.sqrt (2 * m₂ : ℝ))) := by
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  set a := γ 0 0
  set b := γ 0 1
  set d := γ 1 1
  have hdet : (a : ℂ) * d - (b : ℂ) * c = 1 := by
    have hd := congrArg (Int.cast : ℤ → ℂ) (sl2z_det_eq_one γ)
    simpa only [a, b, d, hc, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one] using hd
  let w : ℝ → ℍ := fun y ↦ ofComplex (((-(d : ℝ) / c : ℝ) : ℂ) + I * y)
  have hw_coe {y : ℝ} (hy : 0 < y) : (w y : ℂ) = -(d : ℂ) / c + I * y := by
    have him : 0 < (((-(d : ℝ) / c : ℝ) : ℂ) + I * y).im := by simpa using hy
    change ((ofComplex (((-(d : ℝ) / c : ℝ) : ℂ) + I * y) : ℍ) : ℂ) = _
    rw [ofComplex_apply_of_im_pos him]
    push_cast
    ring
  have hw_im : Tendsto w atTop atImInfty := by
    rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    change y = ((w y : ℂ)).im
    rw [hw_coe hy]
    simp
  have hlim1 := (ModularForm.tendsto_translate_constantTermAt γ (thetaForm2D m₁ m₂ hL)).comp hw_im
  let t : ℝ → ℝ := fun y ↦ ((c : ℝ) ^ 2 * y)⁻¹
  have ht : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (Tendsto.const_mul_atTop (sq_pos_of_pos hc_pos) tendsto_id)
  have hlim2 :=
    ((ZLattice.IsEven.tendsto_pow_mul_thetaSeries_nhdsGT (isEven_L2D m₁ m₂) finrank_L2D_space
      a c).comp ht).const_mul (-I * (c : ℂ))
  have heq : ((ModularForm.translate (thetaForm2D m₁ m₂ hL) (mapGL ℝ γ)) ∘ w) =ᶠ[atTop]
      fun y ↦ (-I * (c : ℂ)) * ((t y : ℂ) ^ 1 *
        ZLattice.thetaSeries (L2D m₁ m₂) (ofComplex ((a : ℂ) / c + I * t y))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hty_pos : 0 < t y := inv_pos.mpr (mul_pos (sq_pos_of_pos hc_pos) hy)
    have hdenom : denom (γ : GL (Fin 2) ℝ) (w y) = I * c * y := by
      change (γ 1 0 : ℂ) * (w y : ℂ) + (γ 1 1 : ℂ) = I * c * y
      rw [hc, Int.cast_natCast, hw_coe hy]
      field_simp [hc_ne]
      ring
    have hsmul_val : ((γ • w y : ℍ) : ℂ) = (a : ℂ) / c + I * t y := by
      rw [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul_of_det_pos (by simp),
        UpperHalfPlane.coe_mk, hdenom]
      change ((a : ℂ) * (w y : ℂ) + b) / (I * c * y) = (a : ℂ) / c + I * t y
      rw [hw_coe hy]
      simp only [t, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_natCast]
      have hI : I ≠ 0 := I_ne_zero
      have hII : I * I = -1 := Complex.I_mul_I
      field_simp [hc_ne, hyC, hI]
      calc (a : ℂ) * (-(d : ℂ) + c * I * y) + c * b
          = -((a : ℂ) * d - (b : ℂ) * c) + I * (a : ℂ) * c * y := by ring
        _ = -1 + I * (a : ℂ) * c * y := by rw [hdet]
        _ = I * I + I * (a : ℂ) * c * y := by rw [hII]
        _ = I * ((a : ℂ) * c * y + I) := by ring
    have hsmul : γ • w y = ofComplex ((a : ℂ) / c + I * t y) := by
      have him2 : 0 < ((a : ℂ) / c + I * t y).im := by simpa using hty_pos
      ext
      rw [hsmul_val, ofComplex_apply_of_im_pos him2]
    rw [Function.comp_apply, ModularForm.coe_translate,
      ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      ModularForm.SL_slash_apply, thetaForm2D_def, ModularForm.coe_restrict,
      ZLattice.coe_thetaFormOfLevel, hsmul]
    change _ * denom (γ : GL (Fin 2) ℝ) (w y) ^ (-1 : ℤ) = _
    rw [hdenom, _root_.zpow_neg_one, pow_one]
    simp only [t, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    have harg : (a : ℂ) / c + I * ((c : ℂ) ^ 2 * y)⁻¹ =
        ((a : ℂ) * c * y + I) / ((c : ℂ) ^ 2 * y) := by
      field_simp [hc_ne, hyC]
    rw [harg]
    have hI : I ≠ 0 := I_ne_zero
    field_simp [hc_ne, hyC, hI]
    rw [Complex.I_sq]
    ring
  have hval := tendsto_nhds_unique hlim1 (hlim2.congr' heq.symm)
  have hgauss : ZLattice.gaussSum (L2D m₁ m₂) (isEven_L2D m₁ m₂) a c =
      ZLattice.gaussSum (L1D m₁) (isEven_L1D m₁) a c *
        ZLattice.gaussSum (L1D m₂) (isEven_L1D m₂) a c := by
    have h2 : L2D m₁ m₂ = ZLattice.orthSum (L1D m₁) (L1D m₂) := L2D_def m₁ m₂
    convert ZLattice.gaussSum_orthSum (isEven_L1D m₁) (isEven_L1D m₂) a c using 2
  rw [hval, hgauss, covolume_L2D m₁ m₂]
  push_cast
  have hcov : (Real.sqrt (2 * m₁ : ℝ) : ℂ) * (Real.sqrt (2 * m₂ : ℝ) : ℂ) ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) (Complex.ofReal_ne_zero.mpr ?_)
    · exact Real.sqrt_ne_zero'.mpr (mul_pos two_pos (Nat.cast_pos.mpr (NeZero.pos m₁)))
    · exact Real.sqrt_ne_zero'.mpr (mul_pos two_pos (Nat.cast_pos.mpr (NeZero.pos m₂)))
  field_simp [hc_ne, hcov]

private noncomputable def basisSpanOne :
    Module.Basis Unit ℤ (Submodule.span ℤ ({1} : Set ℝ)) :=
  (Module.Basis.singleton Unit ℤ).map (LinearEquiv.toSpanNonzeroSingleton ℤ ℝ 1 one_ne_zero)

private lemma coe_basisSpanOne :
    ((basisSpanOne () : Submodule.span ℤ ({1} : Set ℝ)) : ℝ) = 1 := by
  simp [basisSpanOne]

/-- The lattice Gauss sum of `L1D m` equals the explicit finite quadratic Gauss sum over
`ZMod c`. -/
theorem gaussSum_L1D (m : ℕ) [NeZero m] (a : ℤ) (c : ℕ) [NeZero c] :
    ZLattice.gaussSum (L1D m) (isEven_L1D m) a c =
      ∑ x : ZMod c, cexp (2 * π * I * ((a * (m : ℤ) * (x.val : ℤ) ^ 2 : ℤ) : ℂ) / c) := by
  have hmR : (0 : ℝ) < 2 * m := mul_pos two_pos (Nat.cast_pos.mpr (NeZero.pos m))
  have hsq : Real.sqrt (2 * m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hmR
  let b : Module.Basis Unit ℤ (L1D m) :=
    (ZLattice.basisSmul basisSpanOne hsq).map (LinearEquiv.ofEq _ _ (L1D_def m).symm)
  have hb : ((b () : L1D m) : ℝ) = Real.sqrt (2 * m : ℝ) := by
    simp [b, ZLattice.coe_basisSmul_apply, coe_basisSpanOne]
  let e : (L1D m ⧸ ((c : ℝ) • L1D m).submoduleOf (L1D m)) ≃ ZMod c :=
    (b.quotientSmulEquivPiZMod c).toEquiv.trans (Equiv.funUnique Unit (ZMod c))
  rw [ZLattice.gaussSum_def, ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have he : e.symm x = Submodule.Quotient.mk ((x.val : ℤ) • b ()) := by
    simp [e, Module.Basis.quotientSmulEquivPiZMod_symm_apply]
  rw [he, ZLattice.gaussTerm_mk, ZeroMemClass.coe_zero, inner_zero_right, add_zero,
    SetLike.val_smul, hb, zsmul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hmR.le]
  congr 1
  push_cast
  ring

/-! ### Evaluation of 1D Gauss sums for `m ∈ {1, 3, 4, 12}` and `c ∣ 48` -/

private noncomputable def e1 (z : ℂ) : ℂ :=
  cexp (2 * π * I * z)

private lemma e1_zero : e1 0 = 1 := by
  simp [e1]

private lemma e1_add (z w : ℂ) : e1 (z + w) = e1 z * e1 w := by
  rw [e1, e1, e1, mul_add, Complex.exp_add]

private lemma e1_add_int (z : ℂ) (n : ℤ) : e1 (z + n) = e1 z :=
  Complex.exp_two_pi_mul_I_mul_add_intCast z n

private lemma e1_int (n : ℤ) : e1 n = 1 := by
  simpa [e1_zero] using e1_add_int 0 n

private lemma e1_half : e1 (1 / 2) = -1 := by
  rw [e1, show 2 * (π : ℂ) * I * (1 / 2) = π * I by ring, Complex.exp_pi_mul_I]

private lemma e1_odd_div_two {k : ℤ} (hk : Odd k) : e1 ((k : ℂ) / 2) = -1 := by
  obtain ⟨m, rfl⟩ := hk
  rw [show ((2 * m + 1 : ℤ) : ℂ) / 2 = (1 / 2 : ℂ) + (m : ℤ) by push_cast; ring,
    e1_add_int, e1_half]

private lemma e1_quarter : e1 (1 / 4) = I := by
  rw [e1, show 2 * (π : ℂ) * I * (1 / 4) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

private lemma e1_three_quarters : e1 (3 / 4) = -I := by
  rw [show (3 / 4 : ℂ) = 1 / 2 + 1 / 4 by norm_num, e1_add, e1_half, e1_quarter]
  ring

private lemma e1_eighth : e1 (1 / 8) = (Real.sqrt 2 / 2 : ℂ) * (1 + I) := by
  rw [e1, show 2 * (π : ℂ) * I * (1 / 8) = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast
  ring

private lemma e1_three_eighths : e1 (3 / 8) = (Real.sqrt 2 / 2 : ℂ) * (-1 + I) := by
  rw [show (3 / 8 : ℂ) = 1 / 4 + 1 / 8 by norm_num, e1_add, e1_quarter, e1_eighth]
  linear_combination (Real.sqrt 2 / 2 : ℂ) * Complex.I_sq

private lemma e1_third : e1 (1 / 3) = -1 / 2 + (Real.sqrt 3 / 2 : ℂ) * I := by
  have hcos : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hsin : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [e1, show 2 * (π : ℂ) * I * (1 / 3) = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast
  ring

private lemma e1_two_thirds : e1 (2 / 3) = -1 / 2 - (Real.sqrt 3 / 2 : ℂ) * I := by
  have h1 : e1 (2 / 3) * e1 (1 / 3) = 1 := by
    rw [← e1_add, show (2 / 3 : ℂ) + 1 / 3 = (1 : ℤ) by push_cast; norm_num, e1_int]
  have h2 : (-1 / 2 - (Real.sqrt 3 / 2 : ℂ) * I) * e1 (1 / 3) = 1 := by
    rw [e1_third]
    have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    calc (-1 / 2 - (Real.sqrt 3 / 2 : ℂ) * I) * (-1 / 2 + (Real.sqrt 3 / 2 : ℂ) * I)
        = (1 / 4 : ℂ) - (1 / 4 : ℂ) * (Real.sqrt 3 : ℂ) ^ 2 * (I * I) := by ring
      _ = (1 / 4 : ℂ) - (1 / 4 : ℂ) * 3 * (-1) := by rw [hs3, Complex.I_mul_I]
      _ = 1 := by norm_num
  have hne : e1 (1 / 3) ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

/-- Finite 1D quadratic Gauss sum `∑_{x=0}^{c-1} exp(2πi k x² / c)`. -/
noncomputable def quadGaussSum (k : ℤ) (c : ℕ) : ℂ :=
  ∑ x ∈ Finset.range c, cexp (2 * π * I * ((k * (x : ℤ) ^ 2 : ℤ) : ℂ) / c)

/-- Unfolding lemma for `quadGaussSum`. -/
theorem quadGaussSum_def (k : ℤ) (c : ℕ) :
    quadGaussSum k c =
      ∑ x ∈ Finset.range c, cexp (2 * π * I * ((k * (x : ℤ) ^ 2 : ℤ) : ℂ) / c) := by
  rw [quadGaussSum]

private lemma quadGaussSum_eq_e1 (k : ℤ) (c : ℕ) :
    quadGaussSum k c = ∑ x ∈ Finset.range c, e1 (((k * (x : ℤ) ^ 2 : ℤ) : ℂ) / c) := by
  rw [quadGaussSum_def]
  simp only [e1, mul_div_assoc]

/-- Evaluation of the 1D lattice Gauss sum `gaussSum (L1D m)` as `quadGaussSum (a * m) c`. -/
theorem gaussSum_L1D_eq_quadGaussSum (m : ℕ) [NeZero m] (a : ℤ) (c : ℕ) [NeZero c] :
    ZLattice.gaussSum (L1D m) (isEven_L1D m) a c = quadGaussSum (a * m) c := by
  rw [gaussSum_L1D, quadGaussSum_def]
  rcases c with _ | c'
  · exact absurd rfl (NeZero.ne 0)
  · rw [← Fin.sum_univ_eq_sum_range]
    rfl

private lemma e1_sq_modEq {k : ℤ} {c : ℕ} (hc : c ≠ 0) {x y : ℤ} (hxy : x ≡ y [ZMOD c]) :
    e1 (((k * x ^ 2 : ℤ) : ℂ) / c) = e1 (((k * y ^ 2 : ℤ) : ℂ) / c) := by
  have hdvd : (c : ℤ) ∣ k * x ^ 2 - k * y ^ 2 :=
    Int.modEq_iff_dvd.mp ((hxy.symm.pow 2).mul_left k)
  obtain ⟨q, hq⟩ := hdvd
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have hsplit : ((k * x ^ 2 : ℤ) : ℂ) / c = ((k * y ^ 2 : ℤ) : ℂ) / c + (q : ℤ) := by
    have hqC := congrArg (Int.cast : ℤ → ℂ) hq
    push_cast at hqC ⊢
    field_simp [hcC]
    linear_combination hqC
  rw [hsplit, e1_add_int]

/-- Modular invariance of `quadGaussSum k c` in `k (mod c)`. -/
theorem quadGaussSum_modEq {k k' : ℤ} {c : ℕ} (hc : c ≠ 0) (hk : k ≡ k' [ZMOD c]) :
    quadGaussSum k c = quadGaussSum k' c := by
  rw [quadGaussSum_eq_e1, quadGaussSum_eq_e1]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hk.symm
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have hsplit : ((k * (x : ℤ) ^ 2 : ℤ) : ℂ) / c =
      ((k' * (x : ℤ) ^ 2 : ℤ) : ℂ) / c + ((q * (x : ℤ) ^ 2 : ℤ) : ℂ) := by
    have hqC := congrArg (Int.cast : ℤ → ℂ) hq
    push_cast at hqC ⊢
    field_simp [hcC]
    linear_combination (x : ℂ) ^ 2 * hqC
  rw [hsplit, e1_add_int]

private lemma sum_range_mul_periodic {f : ℕ → ℂ} {c : ℕ} (hper : ∀ x, f (x + c) = f x) :
    ∀ d : ℕ, ∑ x ∈ Finset.range (d * c), f x = (d : ℂ) * ∑ x ∈ Finset.range c, f x
  | 0 => by simp
  | d + 1 => by
    have hshift : ∀ q x, f (q * c + x) = f x := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        intro x
        rw [Nat.succ_mul, add_right_comm, hper, ih]
    rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul_periodic hper d]
    have h2 : ∑ x ∈ Finset.range c, f (d * c + x) = ∑ x ∈ Finset.range c, f x :=
      Finset.sum_congr rfl fun x _ ↦ hshift d x
    rw [h2]
    push_cast
    ring

/-- Scaling property `quadGaussSum (d * k) (d * c) = d * quadGaussSum k c`. -/
theorem quadGaussSum_mul_dvd (d : ℕ) (hd : d ≠ 0) (k : ℤ) (c : ℕ) (hc : c ≠ 0) :
    quadGaussSum ((d : ℤ) * k) (d * c) = (d : ℂ) * quadGaussSum k c := by
  rw [quadGaussSum_eq_e1, quadGaussSum_eq_e1]
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hterm : ∀ x : ℕ, e1 (((((d : ℤ) * k) * (x : ℤ) ^ 2 : ℤ) : ℂ) / (d * c : ℕ)) =
      e1 (((k * (x : ℤ) ^ 2 : ℤ) : ℂ) / c) := fun x ↦ by
    congr 1
    push_cast
    rw [mul_assoc (d : ℂ), mul_div_mul_left _ _ hdC]
  simp_rw [hterm]
  refine sum_range_mul_periodic (fun x ↦ ?_) d
  exact e1_sq_modEq hc (by
    rw [Int.modEq_iff_dvd, Nat.cast_add]
    exact ⟨-1, by ring⟩)

private lemma quadGaussSum_eq_sum_zmod (k : ℤ) (c : ℕ) [NeZero c] :
    quadGaussSum k c = ∑ x : ZMod c, e1 (((k * (x.val : ℤ) ^ 2 : ℤ) : ℂ) / c) := by
  rw [quadGaussSum_eq_e1]
  rcases c with _ | c'
  · exact absurd rfl (NeZero.ne 0)
  · symm
    rw [← Fin.sum_univ_eq_sum_range]
    rfl

/-- Chinese Remainder Theorem factorization of `quadGaussSum` for coprime moduli. -/
theorem quadGaussSum_coprime_mul (k : ℤ) (c₁ c₂ : ℕ) [NeZero c₁] [NeZero c₂]
    (hcop : Nat.Coprime c₁ c₂) :
    quadGaussSum k (c₁ * c₂) = quadGaussSum (k * c₂) c₁ * quadGaussSum (k * c₁) c₂ := by
  have : NeZero (c₁ * c₂) := ⟨mul_ne_zero (NeZero.ne c₁) (NeZero.ne c₂)⟩
  rw [quadGaussSum_eq_sum_zmod k (c₁ * c₂), quadGaussSum_eq_sum_zmod (k * c₂) c₁,
    quadGaussSum_eq_sum_zmod (k * c₁) c₂]
  let φ : ZMod c₁ × ZMod c₂ → ZMod (c₁ * c₂) :=
    fun p ↦ ((c₂ * p.1.val + c₁ * p.2.val : ℕ) : ZMod (c₁ * c₂))
  have hinj : Function.Injective φ := by
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hφ
    have hdvd : ((c₁ * c₂ : ℕ) : ℤ) ∣
        ((c₂ * x₁.val + c₁ * x₂.val : ℕ) : ℤ) - ((c₂ * y₁.val + c₁ * y₂.val : ℕ) : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr (by simpa [φ] using hφ)
    have h1 : (c₂ : ZMod c₁) * x₁ = (c₂ : ZMod c₁) * y₁ := by
      have hd1 : (c₁ : ℤ) ∣
          ((c₂ * x₁.val + c₁ * x₂.val : ℕ) : ℤ) - ((c₂ * y₁.val + c₁ * y₂.val : ℕ) : ℤ) :=
        (Int.natCast_dvd_natCast.mpr (dvd_mul_right c₁ c₂)).trans hdvd
      have hz1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ c₁).mpr hd1
      push_cast at hz1
      simp only [CharP.cast_eq_zero, zero_mul, add_zero, ZMod.natCast_val, ZMod.cast_id',
        id_eq] at hz1
      exact sub_eq_zero.mp hz1
    have h2 : (c₁ : ZMod c₂) * x₂ = (c₁ : ZMod c₂) * y₂ := by
      have hd2 : (c₂ : ℤ) ∣
          ((c₂ * x₁.val + c₁ * x₂.val : ℕ) : ℤ) - ((c₂ * y₁.val + c₁ * y₂.val : ℕ) : ℤ) :=
        (Int.natCast_dvd_natCast.mpr (dvd_mul_left c₂ c₁)).trans hdvd
      have hz2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ c₂).mpr hd2
      push_cast at hz2
      simp only [CharP.cast_eq_zero, zero_mul, zero_add, ZMod.natCast_val, ZMod.cast_id',
        id_eq] at hz2
      exact sub_eq_zero.mp hz2
    have hu1 : IsUnit (c₂ : ZMod c₁) := (ZMod.isUnit_iff_coprime c₂ c₁).mpr hcop.symm
    have hu2 : IsUnit (c₁ : ZMod c₂) := (ZMod.isUnit_iff_coprime c₁ c₂).mpr hcop
    exact Prod.ext (hu1.mul_left_cancel h1) (hu2.mul_left_cancel h2)
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp [ZMod.card]
  let eqv := Equiv.ofBijective φ hbij
  rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
  have hmod :
      ((eqv (x₁, x₂)).val : ℤ) ≡ ((c₂ * x₁.val + c₁ * x₂.val : ℕ) : ℤ) [ZMOD (c₁ * c₂)] := by
    change (((eqv (x₁, x₂)).val : ℕ) : ℤ) ≡ (((c₂ * x₁.val + c₁ * x₂.val : ℕ) : ℤ))
      [ZMOD ((c₁ * c₂ : ℕ) : ℤ)]
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [eqv, φ]
  rw [e1_sq_modEq (NeZero.ne (c₁ * c₂)) hmod]
  have hc1 : (c₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c₁)
  have hc2 : (c₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c₂)
  have hsplit : ((k * (((c₂ * x₁.val + c₁ * x₂.val : ℕ) : ℤ) ^ 2) : ℤ) : ℂ) / (c₁ * c₂ : ℕ) =
      (((k * c₂ * (x₁.val : ℤ) ^ 2 : ℤ) : ℂ) / c₁ +
        ((k * c₁ * (x₂.val : ℤ) ^ 2 : ℤ) : ℂ) / c₂) +
      ((2 * k * (x₁.val : ℤ) * (x₂.val : ℤ) : ℤ) : ℂ) := by
    push_cast
    field_simp [hc1, hc2]
    ring
  rw [hsplit, e1_add_int, e1_add]

/-- Evaluation of `quadGaussSum 0 c`. -/
@[simp] theorem quadGaussSum_zero (c : ℕ) : quadGaussSum 0 c = c := by
  simp [quadGaussSum_eq_e1, e1_zero]

/-- Evaluation of `quadGaussSum k 1`. -/
@[simp] theorem quadGaussSum_one (k : ℤ) : quadGaussSum k 1 = 1 := by
  simp [quadGaussSum_eq_e1, e1_zero]

/-- Evaluation of `quadGaussSum 1 2`. -/
@[simp] theorem quadGaussSum_two_one : quadGaussSum 1 2 = 0 := by
  rw [quadGaussSum_eq_e1, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : e1 (((1 * ((0 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (2 : ℕ)) = 1 := by simp [e1_zero]
  have h1 : e1 (((1 * ((1 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (2 : ℕ)) = -1 := by
    simpa using e1_half
  rw [h0, h1]
  ring

private lemma quadGaussSum_three_formula (k : ℤ) :
    quadGaussSum k 3 = 1 + 2 * e1 ((k : ℂ) / 3) := by
  rw [quadGaussSum_eq_e1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : e1 (((k * ((0 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (3 : ℕ)) = 1 := by simp [e1_zero]
  have h1 : e1 (((k * ((1 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (3 : ℕ)) = e1 ((k : ℂ) / 3) := by
    congr 1; push_cast; ring
  have h2 : e1 (((k * ((2 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (3 : ℕ)) = e1 ((k : ℂ) / 3) := by
    rw [show ((k * ((2 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (3 : ℕ) = (k : ℂ) / 3 + (k : ℤ) by
      push_cast; ring, e1_add_int]
  rw [h0, h1, h2]
  ring

/-- Evaluation of `quadGaussSum 1 3`. -/
theorem quadGaussSum_three_one : quadGaussSum 1 3 = I * Real.sqrt 3 := by
  rw [quadGaussSum_three_formula, show ((1 : ℤ) : ℂ) / 3 = 1 / 3 by norm_num, e1_third]
  ring

/-- Evaluation of `quadGaussSum 2 3`. -/
theorem quadGaussSum_three_two : quadGaussSum 2 3 = -I * Real.sqrt 3 := by
  rw [quadGaussSum_three_formula, show ((2 : ℤ) : ℂ) / 3 = 2 / 3 by norm_num, e1_two_thirds]
  ring

private lemma quadGaussSum_four_formula (k : ℤ) :
    quadGaussSum k 4 = 2 * (1 + e1 ((k : ℂ) / 4)) := by
  rw [quadGaussSum_eq_e1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h0 : e1 (((k * ((0 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (4 : ℕ)) = 1 := by simp [e1_zero]
  have h1 : e1 (((k * ((1 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (4 : ℕ)) = e1 ((k : ℂ) / 4) := by
    congr 1; push_cast; ring
  have h2 : e1 (((k * ((2 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (4 : ℕ)) = 1 := by
    rw [show ((k * ((2 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (4 : ℕ) = (k : ℤ) by push_cast; ring, e1_int]
  have h3 : e1 (((k * ((3 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (4 : ℕ)) = e1 ((k : ℂ) / 4) := by
    rw [show ((k * ((3 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (4 : ℕ) =
      (k : ℂ) / 4 + ((2 * k : ℤ) : ℂ) by push_cast; ring, e1_add_int]
  rw [h0, h1, h2, h3]
  ring

/-- Evaluation of `quadGaussSum 1 4`. -/
theorem quadGaussSum_four_one : quadGaussSum 1 4 = 2 * (1 + I) := by
  rw [quadGaussSum_four_formula, show ((1 : ℤ) : ℂ) / 4 = 1 / 4 by norm_num, e1_quarter]

/-- Evaluation of `quadGaussSum 2 4`. -/
@[simp] theorem quadGaussSum_four_two : quadGaussSum 2 4 = 0 := by
  rw [quadGaussSum_four_formula, show ((2 : ℤ) : ℂ) / 4 = 1 / 2 by norm_num, e1_half]
  ring

/-- Evaluation of `quadGaussSum 3 4`. -/
theorem quadGaussSum_four_three : quadGaussSum 3 4 = 2 * (1 - I) := by
  rw [quadGaussSum_four_formula, show ((3 : ℤ) : ℂ) / 4 = 3 / 4 by norm_num, e1_three_quarters]
  ring

private lemma quadGaussSum_eight_of_odd {k : ℤ} (hk : Odd k) :
    quadGaussSum k 8 = 4 * e1 ((k : ℂ) / 8) := by
  rw [quadGaussSum_eq_e1]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : e1 (((k * ((0 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (8 : ℕ)) = 1 := by simp [e1_zero]
  have h1 : e1 (((k * ((1 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (8 : ℕ)) = e1 ((k : ℂ) / 8) := by
    congr 1; push_cast; ring
  have h2 : e1 (((k * ((2 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (8 : ℕ)) = -1 := by
    rw [show ((k * ((2 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (8 : ℕ) = (k : ℂ) / 2 by push_cast; ring,
      e1_odd_div_two hk]
  have h3 : e1 (((k * ((3 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (8 : ℕ)) = e1 ((k : ℂ) / 8) := by
    rw [show ((k * ((3 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (8 : ℕ) = (k : ℂ) / 8 + (k : ℤ) by
      push_cast; ring, e1_add_int]
  have h4 : e1 (((k * ((4 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (8 : ℕ)) = 1 := by
    rw [show ((k * ((4 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (8 : ℕ) = ((2 * k : ℤ) : ℂ) by
      push_cast; ring, e1_int]
  have h5 : e1 (((k * ((5 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (8 : ℕ)) = e1 ((k : ℂ) / 8) := by
    rw [show ((k * ((5 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (8 : ℕ) =
      (k : ℂ) / 8 + ((3 * k : ℤ) : ℂ) by push_cast; ring, e1_add_int]
  have h6 : e1 (((k * ((6 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (8 : ℕ)) = -1 := by
    rw [show ((k * ((6 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (8 : ℕ) =
      (k : ℂ) / 2 + ((4 * k : ℤ) : ℂ) by push_cast; ring, e1_add_int, e1_odd_div_two hk]
  have h7 : e1 (((k * ((7 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (8 : ℕ)) = e1 ((k : ℂ) / 8) := by
    rw [show ((k * ((7 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (8 : ℕ) =
      (k : ℂ) / 8 + ((6 * k : ℤ) : ℂ) by push_cast; ring, e1_add_int]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  ring

/-- Evaluation of `quadGaussSum 1 8`. -/
theorem quadGaussSum_eight_one : quadGaussSum 1 8 = 2 * Real.sqrt 2 * (1 + I) := by
  rw [quadGaussSum_eight_of_odd odd_one, show ((1 : ℤ) : ℂ) / 8 = 1 / 8 by norm_num, e1_eighth]
  ring

/-- Evaluation of `quadGaussSum 3 8`. -/
theorem quadGaussSum_eight_three : quadGaussSum 3 8 = 2 * Real.sqrt 2 * (-1 + I) := by
  rw [quadGaussSum_eight_of_odd (by decide), show ((3 : ℤ) : ℂ) / 8 = 3 / 8 by norm_num,
    e1_three_eighths]
  ring

/-- Reduction `quadGaussSum k 16 = 2 * quadGaussSum k 4` for odd `k`. -/
theorem quadGaussSum_sixteen_of_odd {k : ℤ} (hk : Odd k) :
    quadGaussSum k 16 = 2 * quadGaussSum k 4 := by
  have hper : ∀ x : ℕ, e1 (((k * ((x + 8 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (16 : ℕ)) =
      e1 (((k * (x : ℤ) ^ 2 : ℤ) : ℂ) / (16 : ℕ)) := fun x ↦ by
    rw [show ((k * ((x + 8 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (16 : ℕ) =
      ((k * (x : ℤ) ^ 2 : ℤ) : ℂ) / (16 : ℕ) + ((k * ((x : ℤ) + 4) : ℤ) : ℂ) by
      push_cast; ring, e1_add_int]
  have h16 : quadGaussSum k 16 = (2 : ℂ) * ∑ x ∈ Finset.range 8,
      e1 (((k * (x : ℤ) ^ 2 : ℤ) : ℂ) / (16 : ℕ)) := by
    rw [quadGaussSum_eq_e1, show (16 : ℕ) = 2 * 8 by rfl, sum_range_mul_periodic hper 2]
    norm_num
  rw [h16, quadGaussSum_four_formula]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  let w := e1 ((k : ℂ) / 16)
  have t0 : e1 (((k * ((0 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (16 : ℕ)) = 1 := by simp [e1_zero]
  have t1 : e1 (((k * ((1 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (16 : ℕ)) = w := by
    dsimp only [w]; congr 1; push_cast; ring
  have t2 : e1 (((k * ((2 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (16 : ℕ)) = e1 ((k : ℂ) / 4) := by
    congr 1; push_cast; ring
  have t3 : e1 (((k * ((3 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (16 : ℕ)) = -w := by
    dsimp only [w]
    rw [show ((k * ((3 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (16 : ℕ) = (k : ℂ) / 16 + (k : ℂ) / 2 by
      push_cast; ring, e1_add, e1_odd_div_two hk]
    ring
  have t4 : e1 (((k * ((4 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (16 : ℕ)) = 1 := by
    rw [show ((k * ((4 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (16 : ℕ) = (k : ℤ) by push_cast; ring, e1_int]
  have t5 : e1 (((k * ((5 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (16 : ℕ)) = -w := by
    dsimp only [w]
    rw [show ((k * ((5 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (16 : ℕ) =
      ((k : ℂ) / 16 + (k : ℂ) / 2) + (k : ℤ) by push_cast; ring, e1_add_int, e1_add,
      e1_odd_div_two hk]
    ring
  have t6 : e1 (((k * ((6 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (16 : ℕ)) = e1 ((k : ℂ) / 4) := by
    rw [show ((k * ((6 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (16 : ℕ) =
      (k : ℂ) / 4 + ((2 * k : ℤ) : ℂ) by push_cast; ring, e1_add_int]
  have t7 : e1 (((k * ((7 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (16 : ℕ)) = w := by
    dsimp only [w]
    rw [show ((k * ((7 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / (16 : ℕ) =
      (k : ℂ) / 16 + ((3 * k : ℤ) : ℂ) by push_cast; ring, e1_add_int]
  rw [t0, t1, t2, t3, t4, t5, t6, t7]
  ring

end Papers.arxiv_2107_00787
