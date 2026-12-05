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

public import PaperLib.Analysis.Complex.Fuchsian.Sanov
public import PaperLib.GroupTheory.FreeGroup.SchreierRank
public import Mathlib.GroupTheory.Rank
public import Papers.arxiv_2103_10407.Defs
public import Papers.arxiv_2103_10407.FuchsianMonodromy

import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.FreeGroup.PingPong

/-!
# Free group construction inside `Γ(2)` for `arxiv-2103.10407`

Formalizes the level-two congruence subgroup identification `Γ(2) = ⟨A, B⟩ ≃* F_2 ≃* Δ(0, 0, 0)`
(`main.tex:123-124, 152-154`), the explicit rank-`r` free subgroup `F_r ≤ Γ(2)` of Lemma
`frContainsFtwo` (`main.tex:125-126`) via ping-pong on `ℤ × ℤ`, Theorem `mainResultFree`
(`main.tex:168-183`) combining Fuchsianity, freeness, the Schreier index formula, and the
monodromy isomorphism `G ≃* Mon(π)`, Greenberg's realization `greenberg_via_freeGroup` via free
subgroups of `Γ(2)` (`main.tex:121, 160-183`), and the presentation-kernel remark
(`main.tex:185-187`).
-/

public section

namespace Papers.arxiv_2103_10407

open Matrix Matrix.SpecialLinearGroup MulAction UpperHalfPlane
open scoped MatrixGroups

/-! ### Identification of `Γ(2)` with `sanovSubgroup`, `FreeGroup (Fin 2)`, and `Δ(0, 0, 0)` -/

theorem genA_eq_sanovA : genA = Fuchsian.sanovA := by
  rw [genA_def, Fuchsian.sanovA_def]
  congr 1
  ext i j
  rw [ModularGroup.coe_T_zpow]
  fin_cases i <;> fin_cases j <;> simp [Fuchsian.sanovMatA_coe]

theorem genB_eq_sanovB : genB = Fuchsian.sanovB := by
  rw [genB_def, Fuchsian.sanovB_def]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_lowerShearTwo, Fuchsian.sanovMatB_coe]

private lemma sl2zToPSL2R_mem_sanovSubgroup_of_mem_gammaTwo :
    ∀ M ∈ CongruenceSubgroup.Gamma 2, sl2zToPSL2R M ∈ Fuchsian.sanovSubgroup := by
  suffices hmain : ∀ n : ℕ, ∀ M ∈ CongruenceSubgroup.Gamma 2,
      (M 0 0).natAbs + (M 1 0).natAbs = n → sl2zToPSL2R M ∈ Fuchsian.sanovSubgroup from
    fun M hM ↦ hmain _ M hM rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hM hsum
    have hmem := CongruenceSubgroup.Gamma_mem.mp hM
    have hdvd01 : 2 ∣ M 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (M 0 1) 2).mp hmem.2.1
    have hdvd10 : 2 ∣ M 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (M 1 0) 2).mp hmem.2.2.1
    have ha_odd : M 0 0 % 2 = 1 := by
      have hsub : ((M 0 0 - 1 : ℤ) : ZMod 2) = 0 := by
        push_cast
        rw [hmem.1, sub_self]
      obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (M 0 0 - 1) 2).mp hsub
      omega
    by_cases hc : M 1 0 = 0
    · have hdet : M 0 0 * M 1 1 = 1 := by
        have h := M.det_coe; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at h; exact h
      obtain ⟨k, hk⟩ := hdvd01
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩
      · have hEq : M = Fuchsian.sanovMatA ^ k := by
          ext i j
          rw [Fuchsian.sanovMatA_zpow_coe]
          fin_cases i <;> fin_cases j <;> simp [h00, hk, hc, h11]
        rw [hEq, map_zpow, ← Fuchsian.sanovA_def]
        exact Fuchsian.sanovSubgroup.zpow_mem Fuchsian.sanovA_mem_sanovSubgroup k
      · have hEq : -M = Fuchsian.sanovMatA ^ (-k) := by
          ext i j
          rw [coe_neg, Fuchsian.sanovMatA_zpow_coe]
          fin_cases i <;> fin_cases j <;> simp [h00, hk, hc, h11]
        rw [← sl2zToPSL2R_neg, hEq, map_zpow, ← Fuchsian.sanovA_def]
        exact Fuchsian.sanovSubgroup.zpow_mem Fuchsian.sanovA_mem_sanovSubgroup (-k)
    · have hA_mem : Fuchsian.sanovMatA ∈ CongruenceSubgroup.Gamma 2 := by
        rw [CongruenceSubgroup.Gamma_mem]
        simpa [Fuchsian.sanovMatA_coe] using (by decide : ((2 : ℤ) : ZMod 2) = 0)
      have hB_mem : Fuchsian.sanovMatB ∈ CongruenceSubgroup.Gamma 2 := by
        rw [CongruenceSubgroup.Gamma_mem]
        simpa [Fuchsian.sanovMatB_coe] using (by decide : ((2 : ℤ) : ZMod 2) = 0)
      have hne : (M 0 0).natAbs ≠ (M 1 0).natAbs := by
        obtain ⟨m, hm⟩ := hdvd10; omega
      let ε : ℤ := if (0 < M 0 0 ∧ 0 < M 1 0) ∨ (M 0 0 < 0 ∧ M 1 0 < 0) then -1 else 1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let M' : SL(2, ℤ) := Fuchsian.sanovMatB ^ ε * M
        have hM' : M' ∈ CongruenceSubgroup.Gamma 2 :=
          (CongruenceSubgroup.Gamma 2).mul_mem
            ((CongruenceSubgroup.Gamma 2).zpow_mem hB_mem ε) hM
        have h00' : M' 0 0 = M 0 0 := by
          simp [M', coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Fuchsian.sanovMatB_zpow_coe]
        have h10' : M' 1 0 = 2 * ε * M 0 0 + M 1 0 := by
          simp [M', coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Fuchsian.sanovMatB_zpow_coe]
        have hdec : (M' 0 0).natAbs + (M' 1 0).natAbs < n := by
          rw [← hsum, h00', h10']; dsimp only [ε]; split_ifs <;> omega
        have hM'S : sl2zToPSL2R M' ∈ Fuchsian.sanovSubgroup := ih _ hdec M' hM' rfl
        have hM_eq : M = (Fuchsian.sanovMatB ^ ε)⁻¹ * M' := by simp [M']
        rw [hM_eq, map_mul, map_inv, map_zpow, ← Fuchsian.sanovB_def]
        exact Fuchsian.sanovSubgroup.mul_mem (Fuchsian.sanovSubgroup.inv_mem
          (Fuchsian.sanovSubgroup.zpow_mem Fuchsian.sanovB_mem_sanovSubgroup ε)) hM'S
      · let M' : SL(2, ℤ) := Fuchsian.sanovMatA ^ ε * M
        have hM' : M' ∈ CongruenceSubgroup.Gamma 2 :=
          (CongruenceSubgroup.Gamma 2).mul_mem
            ((CongruenceSubgroup.Gamma 2).zpow_mem hA_mem ε) hM
        have h00' : M' 0 0 = M 0 0 + 2 * ε * M 1 0 := by
          simp [M', coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Fuchsian.sanovMatA_zpow_coe]
        have h10' : M' 1 0 = M 1 0 := by
          simp [M', coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Fuchsian.sanovMatA_zpow_coe]
        have hdec : (M' 0 0).natAbs + (M' 1 0).natAbs < n := by
          rw [← hsum, h00', h10']; dsimp only [ε]; split_ifs <;> omega
        have hM'S : sl2zToPSL2R M' ∈ Fuchsian.sanovSubgroup := ih _ hdec M' hM' rfl
        have hM_eq : M = (Fuchsian.sanovMatA ^ ε)⁻¹ * M' := by simp [M']
        rw [hM_eq, map_mul, map_inv, map_zpow, ← Fuchsian.sanovA_def]
        exact Fuchsian.sanovSubgroup.mul_mem (Fuchsian.sanovSubgroup.inv_mem
          (Fuchsian.sanovSubgroup.zpow_mem Fuchsian.sanovA_mem_sanovSubgroup ε)) hM'S

theorem gammaTwoPSL_eq_sanovSubgroup : gammaTwoPSL = Fuchsian.sanovSubgroup := by
  apply le_antisymm
  · rw [gammaTwoPSL_def]
    rintro _ ⟨M, hM, rfl⟩
    exact sl2zToPSL2R_mem_sanovSubgroup_of_mem_gammaTwo M hM
  · rw [Fuchsian.sanovSubgroup_eq_closure, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact genA_eq_sanovA ▸ genA_mem_gammaTwoPSL
    · exact genB_eq_sanovB ▸ genB_mem_gammaTwoPSL

theorem gammaTwoPSL_eq_closure : gammaTwoPSL = Subgroup.closure {genA, genB} := by
  rw [gammaTwoPSL_eq_sanovSubgroup, Fuchsian.sanovSubgroup_eq_closure, genA_eq_sanovA,
    genB_eq_sanovB]

/-- Explicit group isomorphism `Γ(2) ≃* FreeGroup (Fin 2)` sending `genA ↦ of 0` and
`genB ↦ of 1` (`main.tex:123-124`). -/
noncomputable def gammaTwoPSL_equiv_freeGroup : gammaTwoPSL ≃* FreeGroup (Fin 2) :=
  ((MonoidHom.ofInjective Fuchsian.sanov_free).trans
    (MulEquiv.subgroupCongr
      (Fuchsian.sanovSubgroup_def.symm.trans gammaTwoPSL_eq_sanovSubgroup.symm))).symm

@[simp]
theorem coe_gammaTwoPSL_equiv_freeGroup_symm_of_zero :
    (gammaTwoPSL_equiv_freeGroup.symm (FreeGroup.of 0) : PSL(2, ℝ)) = genA := by
  change (FreeGroup.lift Fuchsian.sanovGens (FreeGroup.of 0) : PSL(2, ℝ)) = genA
  rw [FreeGroup.lift_apply_of, Fuchsian.sanovGens_zero, genA_eq_sanovA]

@[simp]
theorem coe_gammaTwoPSL_equiv_freeGroup_symm_of_one :
    (gammaTwoPSL_equiv_freeGroup.symm (FreeGroup.of 1) : PSL(2, ℝ)) = genB := by
  change (FreeGroup.lift Fuchsian.sanovGens (FreeGroup.of 1) : PSL(2, ℝ)) = genB
  rw [FreeGroup.lift_apply_of, Fuchsian.sanovGens_one, genB_eq_sanovB]

@[simp]
theorem gammaTwoPSL_equiv_freeGroup_genA :
    gammaTwoPSL_equiv_freeGroup ⟨genA, genA_mem_gammaTwoPSL⟩ = FreeGroup.of 0 :=
  (gammaTwoPSL_equiv_freeGroup.eq_symm_apply).mp
    (Subtype.ext coe_gammaTwoPSL_equiv_freeGroup_symm_of_zero.symm)

@[simp]
theorem gammaTwoPSL_equiv_freeGroup_genB :
    gammaTwoPSL_equiv_freeGroup ⟨genB, genB_mem_gammaTwoPSL⟩ = FreeGroup.of 1 :=
  (gammaTwoPSL_equiv_freeGroup.eq_symm_apply).mp
    (Subtype.ext coe_gammaTwoPSL_equiv_freeGroup_symm_of_one.symm)

/-- Identification of `Γ(2)` with the ideal triangle group `Δ(0, 0, 0)` (`main.tex:152-154`). -/
noncomputable def gammaTwoPSL_equiv_triangleZero :
    gammaTwoPSL ≃* TauCeti.TriangleGroup 0 0 0 :=
  gammaTwoPSL_equiv_freeGroup.trans TauCeti.TriangleGroup.equivFreeGroup.symm

theorem gammaTwoPSL_equiv_triangleZero_def :
    gammaTwoPSL_equiv_triangleZero =
      gammaTwoPSL_equiv_freeGroup.trans TauCeti.TriangleGroup.equivFreeGroup.symm := by
  rfl

@[simp]
theorem gammaTwoPSL_equiv_triangleZero_genA :
    gammaTwoPSL_equiv_triangleZero ⟨genA, genA_mem_gammaTwoPSL⟩ =
      TauCeti.TriangleGroup.x 0 0 0 := by
  rw [gammaTwoPSL_equiv_triangleZero_def, MulEquiv.trans_apply, gammaTwoPSL_equiv_freeGroup_genA,
    TauCeti.TriangleGroup.equivFreeGroup_symm_of_zero]

@[simp]
theorem gammaTwoPSL_equiv_triangleZero_genB :
    gammaTwoPSL_equiv_triangleZero ⟨genB, genB_mem_gammaTwoPSL⟩ =
      TauCeti.TriangleGroup.y 0 0 0 := by
  rw [gammaTwoPSL_equiv_triangleZero_def, MulEquiv.trans_apply, gammaTwoPSL_equiv_freeGroup_genB,
    TauCeti.TriangleGroup.equivFreeGroup_symm_of_one]

@[simp]
theorem coe_gammaTwoPSL_equiv_triangleZero_symm_x :
    (gammaTwoPSL_equiv_triangleZero.symm (TauCeti.TriangleGroup.x 0 0 0) : PSL(2, ℝ)) = genA :=
  congrArg (fun g : gammaTwoPSL ↦ (g : PSL(2, ℝ)))
    (gammaTwoPSL_equiv_triangleZero.symm_apply_eq.mpr gammaTwoPSL_equiv_triangleZero_genA.symm)

@[simp]
theorem coe_gammaTwoPSL_equiv_triangleZero_symm_y :
    (gammaTwoPSL_equiv_triangleZero.symm (TauCeti.TriangleGroup.y 0 0 0) : PSL(2, ℝ)) = genB :=
  congrArg (fun g : gammaTwoPSL ↦ (g : PSL(2, ℝ)))
    (gammaTwoPSL_equiv_triangleZero.symm_apply_eq.mpr gammaTwoPSL_equiv_triangleZero_genB.symm)

theorem isFreeGroup_gammaTwoPSL : IsFreeGroup gammaTwoPSL :=
  IsFreeGroup.ofMulEquiv gammaTwoPSL_equiv_freeGroup.symm

instance instFG_gammaTwoPSL : Group.FG gammaTwoPSL :=
  Group.fg_of_surjective (f := gammaTwoPSL_equiv_freeGroup.symm.toMonoidHom)
    gammaTwoPSL_equiv_freeGroup.symm.surjective

theorem rank_gammaTwoPSL : Group.rank gammaTwoPSL = 2 := by
  rw [Group.rank_congr gammaTwoPSL_equiv_freeGroup, FreeGroup.rank_eq_card, Nat.card_fin]

/-! ### Explicit rank-`r` free subgroups `F_r ≤ Γ(2)` (`frContainsFtwo`) -/

private structure PingPongVec where
  x : ℤ
  y : ℤ

private def sl2zPairAct (M : SL(2, ℤ)) (v : PingPongVec) : PingPongVec :=
  ⟨M 0 0 * v.x + M 0 1 * v.y, M 1 0 * v.x + M 1 1 * v.y⟩

private lemma sl2zPairAct_one (v : PingPongVec) : sl2zPairAct 1 v = v := by
  rcases v with ⟨x, y⟩
  simp [sl2zPairAct]

private lemma sl2zPairAct_mul (M N : SL(2, ℤ)) (v : PingPongVec) :
    sl2zPairAct (M * N) v = sl2zPairAct M (sl2zPairAct N v) := by
  rcases v with ⟨x, y⟩
  simp only [sl2zPairAct, coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  congr 1 <;> ring

section PingPongAction

open scoped Pointwise

private def sanovMatHom : FreeGroup (Fin 2) →* SL(2, ℤ) :=
  FreeGroup.lift ![Fuchsian.sanovMatA, Fuchsian.sanovMatB]

private instance instSanovFreeGroupAction : MulAction (FreeGroup (Fin 2)) PingPongVec where
  smul w v := sl2zPairAct (sanovMatHom w) v
  one_smul v := by
    change sl2zPairAct (sanovMatHom 1) v = v
    rw [map_one]
    exact sl2zPairAct_one v
  mul_smul w₁ w₂ v := by
    change sl2zPairAct (sanovMatHom (w₁ * w₂)) v =
      sl2zPairAct (sanovMatHom w₁) (sl2zPairAct (sanovMatHom w₂) v)
    rw [map_mul]
    exact sl2zPairAct_mul _ _ v

private lemma sanovA_zpow_smul_pair (n x y : ℤ) :
    ((FreeGroup.of (0 : Fin 2)) ^ n) • (⟨x, y⟩ : PingPongVec) = ⟨x + 2 * n * y, y⟩ := by
  change sl2zPairAct (sanovMatHom ((FreeGroup.of (0 : Fin 2)) ^ n)) ⟨x, y⟩ = ⟨x + 2 * n * y, y⟩
  rw [sanovMatHom, map_zpow, FreeGroup.lift_apply_of]
  simp only [Matrix.cons_val_zero, sl2zPairAct, Fuchsian.sanovMatA_zpow_coe,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  congr 1 <;> ring

private lemma sanovB_zpow_smul_pair (n x y : ℤ) :
    ((FreeGroup.of (1 : Fin 2)) ^ n) • (⟨x, y⟩ : PingPongVec) = ⟨x, 2 * n * x + y⟩ := by
  change sl2zPairAct (sanovMatHom ((FreeGroup.of (1 : Fin 2)) ^ n)) ⟨x, y⟩ = ⟨x, 2 * n * x + y⟩
  rw [sanovMatHom, map_zpow, FreeGroup.lift_apply_of]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, sl2zPairAct,
    Fuchsian.sanovMatB_zpow_coe, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.empty_val']
  congr 1 <;> ring

private lemma natAbs_lt_add_two_mul {a b n : ℤ} (hn : n ≠ 0) (hab : a.natAbs < b.natAbs) :
    b.natAbs < (a + 2 * n * b).natAbs := by
  have htri : (2 * n * b).natAbs ≤ (a + 2 * n * b).natAbs + a.natAbs := by
    have hle := Int.natAbs_add_le (a + 2 * n * b) (-a)
    simpa [add_assoc, Int.natAbs_neg] using hle
  have hmul : 2 * b.natAbs ≤ (2 * n * b).natAbs := by
    have hn1 : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn
    rw [Int.natAbs_mul, Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl]
    calc 2 * b.natAbs = 2 * 1 * b.natAbs := by ring
      _ ≤ 2 * n.natAbs * b.natAbs := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hn1)
  omega

private lemma injective_freeGroup_conj_zpow_fin (r : ℕ) :
    Function.Injective
      (FreeGroup.lift fun j : Fin r ↦
        FreeGroup.of (1 : Fin 2) ^ (-(j : ℤ)) * FreeGroup.of (0 : Fin 2) *
          FreeGroup.of (1 : Fin 2) ^ (j : ℤ)) := by
  let X : Set PingPongVec := {v | v.y.natAbs < v.x.natAbs}
  let Y : Set PingPongVec := {v | v.x.natAbs < v.y.natAbs}
  have hX : X.Nonempty := ⟨⟨1, 0⟩, by simp [X]⟩
  have hXY : Disjoint X Y := by
    rw [Set.disjoint_left]
    intro v hvX hvY
    exact (Nat.lt_asymm hvX hvY).elim
  have ha : ∀ n : ℤ, n ≠ 0 → (FreeGroup.of (0 : Fin 2)) ^ n • Y ⊆ X := by
    rintro n hn _ ⟨⟨x, y⟩, hxy, rfl⟩
    dsimp only
    rw [sanovA_zpow_smul_pair]
    exact natAbs_lt_add_two_mul hn hxy
  have hb : ∀ n : ℤ, n ≠ 0 → (FreeGroup.of (1 : Fin 2)) ^ n • X ⊆ Y := by
    rintro n hn _ ⟨⟨x, y⟩, hxy, rfl⟩
    dsimp only
    rw [sanovB_zpow_smul_pair]
    change x.natAbs < (2 * n * x + y).natAbs
    rw [add_comm (2 * n * x) y]
    exact natAbs_lt_add_two_mul hn hxy
  have hk : Function.Injective (fun j : Fin r ↦ -(j : ℤ)) := fun i j hij ↦
    Fin.ext (Int.ofNat.inj (neg_inj.mp hij))
  have hpp := FreeGroup.injective_lift_conj_zpow_of_ping_pong hX hXY ha hb hk
  convert hpp using 3
  ext j
  congr 1
  rw [_root_.zpow_neg, inv_inv]

end PingPongAction

theorem injective_freeGroup_lift_freeSubgroupGen (r : ℕ) :
    Function.Injective (FreeGroup.lift (fun j : Fin r ↦ freeSubgroupGen j)) := by
  have hcomp : FreeGroup.lift (fun j : Fin r ↦ freeSubgroupGen j) =
      (FreeGroup.lift Fuchsian.sanovGens).comp
        (FreeGroup.lift fun j : Fin r ↦
          FreeGroup.of (1 : Fin 2) ^ (-(j : ℤ)) * FreeGroup.of (0 : Fin 2) *
            FreeGroup.of (1 : Fin 2) ^ (j : ℤ)) := by
    apply FreeGroup.ext_hom
    intro j
    simp [freeSubgroupGen_def, genA_eq_sanovA, genB_eq_sanovB]
  rw [hcomp, MonoidHom.coe_comp]
  exact Fuchsian.sanov_free.comp (injective_freeGroup_conj_zpow_fin r)

/-- Explicit group isomorphism `FreeGroup (Fin r) ≃* freeSubgroup r` sending
`FreeGroup.of j ↦ freeSubgroupGen j` (`main.tex:125-126`). -/
noncomputable def freeGroup_equiv_freeSubgroup (r : ℕ) :
    FreeGroup (Fin r) ≃* freeSubgroup r :=
  (MonoidHom.ofInjective (injective_freeGroup_lift_freeSubgroupGen r)).trans
    (MulEquiv.subgroupCongr (by rw [FreeGroup.range_lift_eq_closure, freeSubgroup_def]))

@[simp]
theorem coe_freeGroup_equiv_freeSubgroup_of {r : ℕ} (j : Fin r) :
    (freeGroup_equiv_freeSubgroup r (FreeGroup.of j) : PSL(2, ℝ)) = freeSubgroupGen j := by
  change FreeGroup.lift (fun i : Fin r ↦ freeSubgroupGen i) (FreeGroup.of j) = freeSubgroupGen j
  simp

@[simp]
theorem freeGroup_equiv_freeSubgroup_symm_gen {r : ℕ} (j : Fin r) :
    (freeGroup_equiv_freeSubgroup r).symm
      ⟨freeSubgroupGen j, freeSubgroupGen_mem_freeSubgroup j⟩ = FreeGroup.of j := by
  rw [MulEquiv.symm_apply_eq]
  exact Subtype.ext (coe_freeGroup_equiv_freeSubgroup_of j).symm

instance instIsFreeGroup_freeSubgroup (r : ℕ) : IsFreeGroup (freeSubgroup r) :=
  IsFreeGroup.ofMulEquiv (freeGroup_equiv_freeSubgroup r)

theorem isFreeGroup_freeSubgroup (r : ℕ) : IsFreeGroup (freeSubgroup r) :=
  instIsFreeGroup_freeSubgroup r

instance instFG_freeSubgroup (r : ℕ) : Group.FG (freeSubgroup r) :=
  Group.fg_of_surjective (f := (freeGroup_equiv_freeSubgroup r).toMonoidHom)
    (freeGroup_equiv_freeSubgroup r).surjective

theorem rank_freeSubgroup (r : ℕ) : Group.rank (freeSubgroup r) = r := by
  rw [Group.rank_congr (freeGroup_equiv_freeSubgroup r).symm, FreeGroup.rank_eq_card,
    Nat.card_fin]

theorem reducedRank_freeSubgroup (r : ℕ) : Group.reducedRank (freeSubgroup r) = r - 1 := by
  rw [Group.reducedRank_def, rank_freeSubgroup]

theorem reducedRankInt_freeSubgroup (r : ℕ) :
    Group.reducedRankInt (freeSubgroup r) = (r : ℤ) - 1 := by
  rw [Group.reducedRankInt_def, rank_freeSubgroup]

/-- **Lemma (`frContainsFtwo`, `main.tex:125-126`)**: for every `r : ℕ`, `freeSubgroup r` is a
Fuchsian free subgroup of rank `r` contained in `gammaTwoPSL`. -/
theorem frContainsFtwo (r : ℕ) :
    freeSubgroup r ≤ gammaTwoPSL ∧ IsFuchsian (freeSubgroup r) ∧
      IsFreeGroup (freeSubgroup r) ∧ Group.rank (freeSubgroup r) = r :=
  ⟨freeSubgroup_le_gammaTwoPSL r, isFuchsian_freeSubgroup r,
    isFreeGroup_freeSubgroup r, rank_freeSubgroup r⟩

/-! ### Algebraic, Fuchsian, and Schreier rank results for `mainResultFree` -/

private lemma subgroupOf_ker_map_subtype {r : ℕ} {G : Type*} [Group G]
    (φ : freeSubgroup r →* G) :
    (φ.ker.map (freeSubgroup r).subtype).subgroupOf (freeSubgroup r) = φ.ker := by
  ext x
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype, Subtype.coe_inj,
    exists_eq_right, MonoidHom.mem_ker]

private lemma finiteIndex_ker_of_finite {r : ℕ} {G : Type*} [Group G] [Finite G]
    (φ : freeSubgroup r →* G) : φ.ker.FiniteIndex := by
  have : Finite (freeSubgroup r ⧸ φ.ker) :=
    Finite.of_equiv φ.range (QuotientGroup.quotientKerEquivRange φ).toEquiv.symm
  exact Subgroup.finiteIndex_of_finite_quotient

theorem isFuchsian_ker_map_freeSubgroup {r : ℕ} {G : Type*} [Group G]
    (φ : freeSubgroup r →* G) :
    IsFuchsian (φ.ker.map (freeSubgroup r).subtype) :=
  IsFuchsian.mono (Subgroup.map_subtype_le φ.ker) (isFuchsian_freeSubgroup r)

theorem isFreeGroup_ker_map_freeSubgroup {r : ℕ} {G : Type*} [Group G]
    (φ : freeSubgroup r →* G) :
    IsFreeGroup (φ.ker.map (freeSubgroup r).subtype) :=
  let e : φ.ker ≃* φ.ker.map (freeSubgroup r).subtype :=
    Subgroup.equivMapOfInjective φ.ker (freeSubgroup r).subtype Subtype.coe_injective
  IsFreeGroup.ofMulEquiv e

theorem fg_ker_map_freeSubgroup {r : ℕ} {G : Type*} [Group G] [Finite G]
    (φ : freeSubgroup r →* G) :
    Group.FG (φ.ker.map (freeSubgroup r).subtype) := by
  have : φ.ker.FiniteIndex := finiteIndex_ker_of_finite φ
  have : Group.FG φ.ker := Subgroup.fg_of_index_ne_zero φ.ker
  let e : φ.ker ≃* φ.ker.map (freeSubgroup r).subtype :=
    Subgroup.equivMapOfInjective φ.ker (freeSubgroup r).subtype Subtype.coe_injective
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

theorem normal_ker_map_subgroupOf_freeSubgroup {r : ℕ} {G : Type*} [Group G]
    (φ : freeSubgroup r →* G) :
    ((φ.ker.map (freeSubgroup r).subtype).subgroupOf (freeSubgroup r)).Normal := by
  rw [subgroupOf_ker_map_subtype φ]
  infer_instance

scoped instance instNormal_ker_map_subgroupOf_freeSubgroup {r : ℕ} {G : Type*} [Group G]
    (φ : freeSubgroup r →* G) :
    ((φ.ker.map (freeSubgroup r).subtype).subgroupOf (freeSubgroup r)).Normal :=
  normal_ker_map_subgroupOf_freeSubgroup φ

/-- Quotient isomorphism `Γ ⧸ Γ'.subgroupOf Γ ≃* G` when `Γ = freeSubgroup r`,
`Γ' = φ.ker.map Γ.subtype`, and `φ : Γ →* G` is surjective. -/
noncomputable def freeQuotientKernelEquiv {r : ℕ} {G : Type*} [Group G]
    (φ : freeSubgroup r →* G) (hφ : Function.Surjective φ) :
    freeSubgroup r ⧸ ((φ.ker.map (freeSubgroup r).subtype).subgroupOf (freeSubgroup r)) ≃* G :=
  (QuotientGroup.quotientMulEquivOfEq (subgroupOf_ker_map_subtype φ)).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ)

@[simp]
theorem freeQuotientKernelEquiv_mk {r : ℕ} {G : Type*} [Group G]
    (φ : freeSubgroup r →* G) (hφ : Function.Surjective φ) (g : freeSubgroup r) :
    freeQuotientKernelEquiv φ hφ (QuotientGroup.mk g) = φ g := by
  rw [freeQuotientKernelEquiv]
  rfl

theorem index_ker_map_subgroupOf_freeSubgroup {r : ℕ} {G : Type*} [Group G]
    (φ : freeSubgroup r →* G) (hφ : Function.Surjective φ) :
    ((φ.ker.map (freeSubgroup r).subtype).subgroupOf (freeSubgroup r)).index = Nat.card G := by
  rw [Subgroup.index]
  exact Nat.card_congr (freeQuotientKernelEquiv φ hφ).toEquiv

theorem reducedRankInt_ker_map_freeSubgroup {r : ℕ} {G : Type*} [Group G] [Finite G]
    (φ : freeSubgroup r →* G) (hφ : Function.Surjective φ)
    [Group.FG (φ.ker.map (freeSubgroup r).subtype)] :
    Group.reducedRankInt (φ.ker.map (freeSubgroup r).subtype) =
      (Nat.card G : ℤ) * ((r : ℤ) - 1) := by
  have : φ.ker.FiniteIndex := finiteIndex_ker_of_finite φ
  have : Group.FG φ.ker := Subgroup.fg_of_index_ne_zero φ.ker
  let e : φ.ker ≃* φ.ker.map (freeSubgroup r).subtype :=
    Subgroup.equivMapOfInjective φ.ker (freeSubgroup r).subtype Subtype.coe_injective
  have hcongr : Group.reducedRankInt (φ.ker.map (freeSubgroup r).subtype) =
      Group.reducedRankInt φ.ker := Group.reducedRankInt_congr e.symm
  have hker_idx : φ.ker.index = Nat.card G := by
    rw [← subgroupOf_ker_map_subtype φ]
    exact index_ker_map_subgroupOf_freeSubgroup φ hφ
  rw [hcongr, IsFreeGroup.reducedRankInt_subgroup_eq φ.ker, hker_idx, reducedRankInt_freeSubgroup]

theorem rank_ker_map_freeSubgroup_of_pos {r : ℕ} (hr : 1 ≤ r) {G : Type*} [Group G] [Finite G]
    (φ : freeSubgroup r →* G) (hφ : Function.Surjective φ)
    [Group.FG (φ.ker.map (freeSubgroup r).subtype)] :
    Group.rank (φ.ker.map (freeSubgroup r).subtype) = 1 + Nat.card G * (r - 1) := by
  have : φ.ker.FiniteIndex := finiteIndex_ker_of_finite φ
  have : Group.FG φ.ker := Subgroup.fg_of_index_ne_zero φ.ker
  let e : φ.ker ≃* φ.ker.map (freeSubgroup r).subtype :=
    Subgroup.equivMapOfInjective φ.ker (freeSubgroup r).subtype Subtype.coe_injective
  have hcongr : Group.rank (φ.ker.map (freeSubgroup r).subtype) = Group.rank φ.ker :=
    Group.rank_congr e.symm
  have hpos : 1 ≤ Group.rank (freeSubgroup r) := by
    rw [rank_freeSubgroup]
    exact hr
  have hker_idx : φ.ker.index = Nat.card G := by
    rw [← subgroupOf_ker_map_subtype φ]
    exact index_ker_map_subgroupOf_freeSubgroup φ hφ
  rw [hcongr, IsFreeGroup.rank_subgroup_eq_of_pos φ.ker hpos, hker_idx, reducedRank_freeSubgroup]
  omega

theorem rank_ker_map_freeSubgroup_zero {G : Type*} [Group G] [Finite G]
    (φ : freeSubgroup 0 →* G) (hφ : Function.Surjective φ)
    [Group.FG (φ.ker.map (freeSubgroup 0).subtype)] :
    Group.rank (φ.ker.map (freeSubgroup 0).subtype) = 0 := by
  have hsub0 : Subsingleton (freeSubgroup 0) :=
    (freeGroup_equiv_freeSubgroup 0).symm.injective.subsingleton
  have hsubG : Subsingleton G := hφ.subsingleton
  have hcardG : Nat.card G = 1 := Nat.card_unique
  have hred := reducedRankInt_ker_map_freeSubgroup φ hφ
  rw [Group.reducedRankInt_def, hcardG] at hred
  omega

/-- Algebraic, Fuchsian, and Schreier rank assertions of Theorem `mainResultFree` (i)
(`main.tex:168-183`): for any surjective `φ : freeSubgroup r →* G` onto a finite group `G`,
setting `Γ = freeSubgroup r` and `Γ' = φ.ker.map Γ.subtype`, both `Γ` and `Γ'` are Fuchsian,
`Γ'` is a finitely generated free group with `(Γ'.subgroupOf Γ).Normal`, `Γ ⧸ Γ'.subgroupOf Γ ≃* G`,
and `Group.rank Γ' = 1 + Nat.card G * (r - 1)` when `1 ≤ r` (and `0` when `r = 0`, matching the
integer formula `(Group.rank Γ' : ℤ) = 1 + (Nat.card G : ℤ) * ((r : ℤ) - 1)`). -/
theorem mainResultFree_i {r : ℕ} {G : Type*} [Group G] [Finite G]
    (φ : freeSubgroup r →* G) (hφ : Function.Surjective φ) :
    let Γ := freeSubgroup r
    let Γ' := φ.ker.map Γ.subtype
    Γ' ≤ Γ ∧ IsFuchsian Γ ∧ IsFuchsian Γ' ∧ IsFreeGroup Γ' ∧
      (Γ'.subgroupOf Γ).Normal ∧ Nonempty (Γ ⧸ Γ'.subgroupOf Γ ≃* G) ∧
      Group.FG Γ' ∧
      (∀ [Group.FG Γ'],
        (Group.rank Γ' : ℤ) = 1 + (Nat.card G : ℤ) * ((r : ℤ) - 1) ∧
        (1 ≤ r → Group.rank Γ' = 1 + Nat.card G * (r - 1)) ∧
        (r = 0 → Group.rank Γ' = 0)) := by
  refine ⟨Subgroup.map_subtype_le φ.ker, isFuchsian_freeSubgroup r,
    isFuchsian_ker_map_freeSubgroup φ, isFreeGroup_ker_map_freeSubgroup φ,
    normal_ker_map_subgroupOf_freeSubgroup φ, ⟨freeQuotientKernelEquiv φ hφ⟩,
    fg_ker_map_freeSubgroup φ, ?_⟩
  intro _
  refine ⟨?_, fun hr ↦ rank_ker_map_freeSubgroup_of_pos hr φ hφ, fun hr0 ↦ ?_⟩
  · have hred := reducedRankInt_ker_map_freeSubgroup φ hφ
    rw [Group.reducedRankInt_def] at hred
    omega
  · subst hr0
    exact rank_ker_map_freeSubgroup_zero φ hφ

/-- Explicit monodromy isomorphism `G ≃* Mon(π)` for the free-group construction
(`mainResultFree` (ii), `main.tex:175, 182`). -/
noncomputable def mainResultFree_monodromyEquiv {r : ℕ} {G : Type*} [Group G]
    (φ : freeSubgroup r →* G) (hφ : Function.Surjective φ)
    (x₀ : orbitRel.Quotient (freeSubgroup r) (TauCeti.freeLocus (freeSubgroup r) ℍ)) :
    G ≃* ((isCoveringMap_freeQuotientProj (isFuchsian_freeSubgroup r)
      (Subgroup.map_subtype_le φ.ker)).monodromyPerm x₀).range :=
  monodromyGroup_freeQuotientProj_ker_equiv (isFuchsian_freeSubgroup r) φ hφ x₀

/-- Definitional unfolding of `mainResultFree_monodromyEquiv`. -/
theorem mainResultFree_monodromyEquiv_def {r : ℕ} {G : Type*} [Group G]
    (φ : freeSubgroup r →* G) (hφ : Function.Surjective φ)
    (x₀ : orbitRel.Quotient (freeSubgroup r) (TauCeti.freeLocus (freeSubgroup r) ℍ)) :
    mainResultFree_monodromyEquiv φ hφ x₀ =
      monodromyGroup_freeQuotientProj_ker_equiv (isFuchsian_freeSubgroup r) φ hφ x₀ := by
  rfl

/-- Monodromy assertion of Theorem `mainResultFree` (ii) (`main.tex:175, 182`): for any
surjective `φ : freeSubgroup r →* G`, setting `Γ = freeSubgroup r` and `Γ' = φ.ker.map Γ.subtype`,
the monodromy group of `freeQuotientProj` at any basepoint `x₀` is isomorphic to `G`. -/
theorem mainResultFree_ii {r : ℕ} {G : Type*} [Group G]
    (φ : freeSubgroup r →* G) (hφ : Function.Surjective φ)
    (x₀ : orbitRel.Quotient (freeSubgroup r) (TauCeti.freeLocus (freeSubgroup r) ℍ)) :
    Nonempty (G ≃* ((isCoveringMap_freeQuotientProj (isFuchsian_freeSubgroup r)
      (Subgroup.map_subtype_le φ.ker)).monodromyPerm x₀).range) :=
  ⟨mainResultFree_monodromyEquiv φ hφ x₀⟩

/-- **Theorem (`mainResultFree`, `main.tex:168-183`)**: for any finite group `G` and surjective
homomorphism `φ : freeSubgroup r →* G`, setting `Γ = freeSubgroup r` and `Γ' = φ.ker.map Γ.subtype`,
(i) `Γ' ≤ Γ`, `Γ` and `Γ'` are Fuchsian, `Γ'` is a finitely generated free group with
`(Γ'.subgroupOf Γ).Normal`, `Γ ⧸ Γ'.subgroupOf Γ ≃* G`, and `Group.rank Γ' = 1 + Nat.card G *
(r - 1)` when `1 ≤ r` (and `0` when `r = 0`); and (ii) `G` is isomorphic to the monodromy group
of the unbranched quotient covering `freeQuotientProj : Γ' \ freeLocus Γ ℍ → Γ \ freeLocus Γ ℍ` at
every basepoint `x₀`. -/
theorem mainResultFree {r : ℕ} {G : Type*} [Group G] [Finite G]
    (φ : freeSubgroup r →* G) (hφ : Function.Surjective φ) :
    let Γ := freeSubgroup r
    let Γ' := φ.ker.map Γ.subtype
    Γ' ≤ Γ ∧ IsFuchsian Γ ∧ IsFuchsian Γ' ∧ IsFreeGroup Γ' ∧
      (Γ'.subgroupOf Γ).Normal ∧ Nonempty (Γ ⧸ Γ'.subgroupOf Γ ≃* G) ∧
      Group.FG Γ' ∧
      (∀ [Group.FG Γ'],
        (Group.rank Γ' : ℤ) = 1 + (Nat.card G : ℤ) * ((r : ℤ) - 1) ∧
        (1 ≤ r → Group.rank Γ' = 1 + Nat.card G * (r - 1)) ∧
        (r = 0 → Group.rank Γ' = 0)) ∧
      (∀ (hle : Γ' ≤ Γ) (hΓ : IsFuchsian Γ)
        (x₀ : orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)),
        Nonempty (G ≃* ((isCoveringMap_freeQuotientProj hΓ hle).monodromyPerm x₀).range)) :=
  let h := mainResultFree_i φ hφ
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2, fun _ _ x₀ ↦ mainResultFree_ii φ hφ x₀⟩

/-- Every finite group `G` admits a surjective homomorphism from `freeSubgroup (Nat.card G)`. -/
theorem exists_surjective_freeSubgroup_of_finite (G : Type*) [Group G] [Finite G] :
    ∃ (r : ℕ) (φ : freeSubgroup r →* G), Function.Surjective φ := by
  classical
  let e : Fin (Nat.card G) ≃ G := (Finite.equivFin G).symm
  refine ⟨Nat.card G,
    (FreeGroup.lift e).comp (freeGroup_equiv_freeSubgroup (Nat.card G)).symm.toMonoidHom, ?_⟩
  rw [MonoidHom.coe_comp]
  refine Function.Surjective.comp ?_ (freeGroup_equiv_freeSubgroup (Nat.card G)).symm.surjective
  intro g
  exact ⟨FreeGroup.of (e.symm g), by simp⟩

/-- **Greenberg's monodromy realization theorem via free subgroups of `Γ(2)`**
(`main.tex:121, 160-183`): every finite group `G` is realized as the monodromy group of the
unbranched quotient covering `freeQuotientProj : Γ' \ freeLocus Γ ℍ → Γ \ freeLocus Γ ℍ` for a
pair of free Fuchsian subgroups `Γ' ≤ Γ ≤ gammaTwoPSL` with `(Γ'.subgroupOf Γ).Normal`. -/
theorem greenberg_via_freeGroup (G : Type*) [Group G] [Finite G] :
    ∃ (Γ' Γ : Subgroup PSL(2, ℝ)) (hle : Γ' ≤ Γ) (hΓ : IsFuchsian Γ),
      Γ ≤ gammaTwoPSL ∧ (Γ'.subgroupOf Γ).Normal ∧ IsFuchsian Γ' ∧
        IsFreeGroup Γ ∧ IsFreeGroup Γ' ∧
        ∀ x₀ : orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ),
          let hcov := isCoveringMap_freeQuotientProj hΓ hle
          Nonempty (G ≃* (hcov.monodromyPerm x₀).range) := by
  obtain ⟨r, φ, hφ⟩ := exists_surjective_freeSubgroup_of_finite G
  have h := mainResultFree φ hφ
  exact ⟨φ.ker.map (freeSubgroup r).subtype, freeSubgroup r, h.1, h.2.1,
    freeSubgroup_le_gammaTwoPSL r, h.2.2.2.2.1, h.2.2.1, isFreeGroup_freeSubgroup r,
    h.2.2.2.1, fun x₀ ↦ h.2.2.2.2.2.2.2.2 h.1 h.2.1 x₀⟩

/-! ### Presentation Remark (`main.tex:185-187`) -/

/-- **Presentation Remark (`main.tex:185-187`)**: given a presentation `e : G ≃* PresentedGroup R`
of `G` on `r` generators matching `φ : freeSubgroup r →* G` on the basis `freeSubgroupGen j`,
`φ.ker` equals the normal closure of the transported relators `R` in `freeSubgroup r`, and hence
is the smallest normal subgroup of `freeSubgroup r` containing those relators. -/
theorem ker_eq_normalClosure_of_presentedGroupEquiv {r : ℕ} {G : Type*} [Group G]
    {R : Set (FreeGroup (Fin r))} (e : G ≃* PresentedGroup R)
    (φ : freeSubgroup r →* G)
    (hφ : ∀ j : Fin r,
      e (φ ⟨freeSubgroupGen j, freeSubgroupGen_mem_freeSubgroup j⟩) = PresentedGroup.of j) :
    φ.ker = Subgroup.normalClosure ((freeGroup_equiv_freeSubgroup r) '' R) ∧
      ∀ N : Subgroup (freeSubgroup r), [N.Normal] →
        (φ.ker ≤ N ↔ ∀ w ∈ R, freeGroup_equiv_freeSubgroup r w ∈ N) := by
  have hcomp : e.toMonoidHom.comp φ =
      (PresentedGroup.mk R).comp (freeGroup_equiv_freeSubgroup r).symm.toMonoidHom := by
    have hpre : (e.toMonoidHom.comp φ).comp (freeGroup_equiv_freeSubgroup r).toMonoidHom =
        PresentedGroup.mk R := by
      apply FreeGroup.ext_hom
      intro j
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
      have hj : freeGroup_equiv_freeSubgroup r (FreeGroup.of j) =
          ⟨freeSubgroupGen j, freeSubgroupGen_mem_freeSubgroup j⟩ :=
        Subtype.ext (coe_freeGroup_equiv_freeSubgroup_of j)
      rw [hj]
      exact hφ j
    ext x
    have hx := DFunLike.congr_fun hpre ((freeGroup_equiv_freeSubgroup r).symm x)
    simpa only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      MulEquiv.apply_symm_apply] using hx
  have hker_comp : φ.ker = (e.toMonoidHom.comp φ).ker := by
    ext x
    simp [MonoidHom.mem_ker]
  have hker_mk : (PresentedGroup.mk R).ker = Subgroup.normalClosure R := by
    ext w
    simp [MonoidHom.mem_ker, PresentedGroup.mk_eq_one_iff]
  have hker_eq : φ.ker = Subgroup.normalClosure ((freeGroup_equiv_freeSubgroup r) '' R) := by
    rw [hker_comp, hcomp]
    have hmap : ((PresentedGroup.mk R).comp
        (freeGroup_equiv_freeSubgroup r).symm.toMonoidHom).ker =
        (PresentedGroup.mk R).ker.map (freeGroup_equiv_freeSubgroup r).toMonoidHom := by
      ext x
      simp [MonoidHom.mem_ker, Subgroup.mem_map]
    rw [hmap, hker_mk]
    exact Subgroup.map_normalClosure R (freeGroup_equiv_freeSubgroup r).toMonoidHom
      (freeGroup_equiv_freeSubgroup r).surjective
  refine ⟨hker_eq, fun N _ ↦ ?_⟩
  rw [hker_eq]
  exact ⟨fun hle w hw ↦ hle (Subgroup.subset_normalClosure ⟨w, hw, rfl⟩),
    fun hmem ↦ Subgroup.normalClosure_le_normal (by rintro _ ⟨w, hw, rfl⟩; exact hmem w hw)⟩

/-- Quotient-presentation variant of the Presentation Remark (`main.tex:185-187`): for any
normal subgroup `R ≤ FreeGroup (Fin r)` and `e : G ≃* FreeGroup (Fin r) ⧸ R` matching `φ` on
generators, `φ.ker` is the image of `R` in `freeSubgroup r`. -/
theorem ker_eq_map_of_quotientEquiv {r : ℕ} {G : Type*} [Group G]
    (R : Subgroup (FreeGroup (Fin r))) [R.Normal] (e : G ≃* FreeGroup (Fin r) ⧸ R)
    (φ : freeSubgroup r →* G)
    (hφ : ∀ j : Fin r,
      e (φ ⟨freeSubgroupGen j, freeSubgroupGen_mem_freeSubgroup j⟩) =
        QuotientGroup.mk (FreeGroup.of j)) :
    φ.ker = R.map (freeGroup_equiv_freeSubgroup r).toMonoidHom := by
  have hpre : (e.toMonoidHom.comp φ).comp (freeGroup_equiv_freeSubgroup r).toMonoidHom =
      QuotientGroup.mk' R := by
    apply FreeGroup.ext_hom
    intro j
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      QuotientGroup.mk'_apply]
    have hj : freeGroup_equiv_freeSubgroup r (FreeGroup.of j) =
        ⟨freeSubgroupGen j, freeSubgroupGen_mem_freeSubgroup j⟩ :=
      Subtype.ext (coe_freeGroup_equiv_freeSubgroup_of j)
    rw [hj]
    exact hφ j
  have hcomp : e.toMonoidHom.comp φ =
      (QuotientGroup.mk' R).comp (freeGroup_equiv_freeSubgroup r).symm.toMonoidHom := by
    ext x
    have hx := DFunLike.congr_fun hpre ((freeGroup_equiv_freeSubgroup r).symm x)
    simpa only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      MulEquiv.apply_symm_apply] using hx
  have hker_comp : φ.ker = (e.toMonoidHom.comp φ).ker := by
    ext x
    simp [MonoidHom.mem_ker]
  rw [hker_comp, hcomp]
  ext x
  simp [Subgroup.mem_map]

end Papers.arxiv_2103_10407
