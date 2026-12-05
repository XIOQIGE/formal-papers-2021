/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Mattioli, Adam Sawicki, "On the
   universality and membership problems for quantum gates", arXiv:2110.04210,
   https://arxiv.org/abs/2110.04210, DOI: https://doi.org/10.1063/5.0106615. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04210.SubgroupAndMembership

import PaperLib.Algebra.Lie.UnitarySimple

/-!
# Intended-Domain `SU(3)` Witnesses for Subgroup Universality and Gate Membership

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
intended-domain non-vacuity witnesses on `SU(3)` (`Fin 3`) for the subgroup universality and
quantum gate membership theorems in `Papers.arxiv_2110_04210.SubgroupAndMembership`.

## Main declarations

* `Papers.arxiv_2110_04210.suTwoToSuThree`,
  `Papers.arxiv_2110_04210.suTwoToSuThree_apply`,
  `Papers.arxiv_2110_04210.suTwoInThreeHom`,
  `Papers.arxiv_2110_04210.suTwoInThreeHom_def`,
  `Papers.arxiv_2110_04210.suTwoInThreeSubalgebra`,
  `Papers.arxiv_2110_04210.suTwoInThreeSubalgebra_def`,
  `Papers.arxiv_2110_04210.instIsSimpleSuTwoInThreeSubalgebra`:
  Upper-left `2 × 2` block Lie-algebra embedding `su(2) ↪ Lie(SU(3))` and simplicity of its
  image subalgebra `suTwoInThreeSubalgebra`.
* `Papers.arxiv_2110_04210.su_fin_three_proper_simple_subalgebra_witness`:
  Proper nontrivial simple Lie subalgebra `suTwoInThreeSubalgebra` and closed proper integral leaf
  subgroup `G₁ < SU(3)`.
* `Papers.arxiv_2110_04210.su_fin_three_subgroup_universality_witness`:
  Joint non-vacuity witness for `subgroup_universality_problem` on `SU(3)`.
* `Papers.arxiv_2110_04210.su_fin_three_membership_group_witness`:
  Joint non-vacuity witness for `membership_problem_group` on `SU(3)`.
* `Papers.arxiv_2110_04210.su_fin_three_membership_group2_witness`:
  Joint non-vacuity witness for `membership_problem_group2` on `SU(3)` with strict inclusion
  `G₁ < G₂ = SU(3)`.

## Source correspondence

In `Paper.tex` (`arXiv:2110.04210`), Subsections 3.2–3.3
(L627–1087):
* `` (L701–811):
  `su_fin_three_proper_simple_subalgebra_witness`, `su_fin_three_subgroup_universality_witness`.
* `` (L952–1001): `su_fin_three_membership_group_witness`.
* `` (L1003–1076): `su_fin_three_membership_group2_witness`.

## Formalization Notes

None; the `SU(3)` witnesses inhabit the hypotheses and conclusions of the formalized results in
`Papers.arxiv_2110_04210.SubgroupAndMembership`.
-/

public section

noncomputable section

open Filter Set Topology Manifold
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2110_04210

/-! ### Intended-Domain Non-Vacuity Witnesses in `SU(3)` (`Fin 3`) -/

section SU3Witnesses

open LieAlgebra.Unitary Matrix.SpecialUnitaryGroup TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
open scoped Matrix.SpecialUnitaryGroup

private def padBlock3 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if hi : i.1 < 2 then
      if hj : j.1 < 2 then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else 0

private lemma padBlock3_injective : Function.Injective padBlock3 := fun A B h ↦ by
  ext i j
  have hij := congrFun (congrFun h i.castSucc) j.castSucc
  fin_cases i <;> fin_cases j <;> simpa [padBlock3] using hij

private lemma padBlock3_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    padBlock3 (A + B) = padBlock3 A + padBlock3 B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [padBlock3]

private lemma padBlock3_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    padBlock3 (A - B) = padBlock3 A - padBlock3 B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [padBlock3]

private lemma padBlock3_smul (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    padBlock3 (r • A) = r • padBlock3 A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [padBlock3]

private lemma padBlock3_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    padBlock3 (A * B) = padBlock3 A * padBlock3 B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [padBlock3, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

private lemma padBlock3_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (padBlock3 A)ᴴ = padBlock3 Aᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [padBlock3, Matrix.conjTranspose_apply]

private lemma padBlock3_trace (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (padBlock3 A).trace = A.trace := by
  simp [padBlock3, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Fin.sum_univ_two]

/-- Upper-left `2 × 2` block Lie-algebra homomorphism `su (Fin 2) →ₗ⁅ℝ⁆ su (Fin 3)`. -/
def suTwoToSuThree : su (Fin 2) →ₗ⁅ℝ⁆ su (Fin 3) where
  toFun A := ⟨padBlock3 A.1, mem_su.mpr ⟨by
      rw [padBlock3_conjTranspose, conjTranspose_eq_neg_of_mem_su A.2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [padBlock3],
    by rw [padBlock3_trace, trace_eq_zero_of_mem_su A.2]⟩⟩
  map_add' A B := Subtype.ext (padBlock3_add A.1 B.1)
  map_smul' r A := Subtype.ext (padBlock3_smul r A.1)
  map_lie' {A B} := Subtype.ext <| by
    change padBlock3 (A.1 * B.1 - B.1 * A.1) =
      padBlock3 A.1 * padBlock3 B.1 - padBlock3 B.1 * padBlock3 A.1
    rw [padBlock3_sub, padBlock3_mul, padBlock3_mul]

/-- Entrywise characterization of `suTwoToSuThree`. -/
theorem suTwoToSuThree_apply (A : su (Fin 2)) (i j : Fin 3) :
    (suTwoToSuThree A : Matrix (Fin 3) (Fin 3) ℂ) i j =
      if hi : i.1 < 2 then
        if hj : j.1 < 2 then (A : Matrix (Fin 2) (Fin 2) ℂ) ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else 0 := (rfl)

private lemma suTwoToSuThree_injective : Function.Injective suTwoToSuThree :=
  fun _ _ h ↦ Subtype.ext (padBlock3_injective (congrArg Subtype.val h))

/-- Upper-left `2 × 2` block Lie-algebra homomorphism embedding `su (Fin 2)` into the Lie algebra
`LeftInvariantDerivation` of `SU(3)`. -/
def suTwoInThreeHom : su (Fin 2) →ₗ⁅ℝ⁆
    LeftInvariantDerivation
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su (Fin 3)))))
      (Matrix.specialUnitaryGroup (Fin 3) ℂ) :=
  (suEquivLeftInvariantDerivation (Fin 3)).toLieHom.comp suTwoToSuThree

/-- Definitional expansion of `suTwoInThreeHom`. -/
theorem suTwoInThreeHom_def :
    suTwoInThreeHom =
      (suEquivLeftInvariantDerivation (Fin 3)).toLieHom.comp suTwoToSuThree := (rfl)

private lemma suTwoInThreeHom_injective : Function.Injective suTwoInThreeHom :=
  (suEquivLeftInvariantDerivation (Fin 3)).injective.comp suTwoToSuThree_injective

/-- Proper simple `su(2)` block Lie subalgebra inside the Lie algebra of `SU(3)`. -/
def suTwoInThreeSubalgebra :
    LieSubalgebra ℝ (LeftInvariantDerivation
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su (Fin 3)))))
      (Matrix.specialUnitaryGroup (Fin 3) ℂ)) :=
  suTwoInThreeHom.range

/-- Definitional characterization of `suTwoInThreeSubalgebra` as `suTwoInThreeHom.range`. -/
theorem suTwoInThreeSubalgebra_def : suTwoInThreeSubalgebra = suTwoInThreeHom.range := (rfl)

private lemma isSimple_of_eq {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {g₁ g₂ : LieSubalgebra R L} (h : g₁ = g₂) [hs : LieAlgebra.IsSimple R g₂] :
    LieAlgebra.IsSimple R g₁ := by
  subst h; exact hs

private lemma isSimple_of_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂) [LieAlgebra.IsSimple ℝ L₁] :
    LieAlgebra.IsSimple ℝ L₂ where
  non_abelian h := LieAlgebra.IsSimple.non_abelian (R := ℝ) (L := L₁) ⟨fun a b ↦
    e.injective (by change e ⁅a, b⁆ = e 0; rw [e.map_lie, h.trivial, map_zero])⟩
  eq_bot_or_eq_top J := by
    let J₁ : LieIdeal ℝ L₁ :=
      { carrier := {x : L₁ | e x ∈ J}
        zero_mem' := by simp
        add_mem' := fun ha hb ↦ by change e (_ + _) ∈ J; rw [map_add]; exact J.add_mem ha hb
        smul_mem' := fun r {_} ha ↦ by
          change e (r • _) ∈ J; rw [map_smul]; exact J.smul_mem r ha
        lie_mem := fun {x _} hy ↦ by
          change e ⁅x, _⁆ ∈ J; rw [e.map_lie]; exact J.lie_mem hy }
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top J₁ with hbot | htop
    · left; rw [eq_bot_iff]; intro y hy
      have hy₁ : e.symm y ∈ J₁ := by change e (e.symm y) ∈ J; rwa [e.apply_symm_apply]
      rw [hbot, LieSubmodule.mem_bot] at hy₁
      rw [LieSubmodule.mem_bot, ← e.apply_symm_apply y, hy₁, map_zero]
    · right; rw [eq_top_iff]; intro y _
      have hy₁ : e.symm y ∈ J₁ := htop ▸ LieSubmodule.mem_top _
      change e (e.symm y) ∈ J at hy₁; rwa [e.apply_symm_apply] at hy₁

/-- The upper-left `2 × 2` block subalgebra `suTwoInThreeSubalgebra` in `Lie(SU(3))` is simple. -/
instance instIsSimpleSuTwoInThreeSubalgebra : LieAlgebra.IsSimple ℝ suTwoInThreeSubalgebra :=
  have _ : LieAlgebra.IsSimple ℝ (su (Fin 2)) := isSimple_su_fin_two
  isSimple_of_lieEquiv (LieEquiv.ofInjective suTwoInThreeHom suTwoInThreeHom_injective)

private instance instIsSimpleTopLieSU3 :
    LieAlgebra.IsSimple ℝ (⊤ : LieSubalgebra ℝ
      (LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su (Fin 3)))))
        (Matrix.specialUnitaryGroup (Fin 3) ℂ))) := by
  have _ : LieAlgebra.IsSimple ℝ (su (Fin 3)) := isSimple_su (by decide)
  exact isSimple_of_lieEquiv
    ((suEquivLeftInvariantDerivation (Fin 3)).trans LieSubalgebra.topEquiv.symm)

/-- **Proper simple Lie subalgebra and closed subgroup witness on `SU(3)`**:
`suTwoInThreeSubalgebra` is a nontrivial proper simple Lie subalgebra of `Lie(SU(3))`, and its
integral leaf subgroup `G₁` is a nontrivial closed proper subgroup of `SU(3)`. -/
theorem su_fin_three_proper_simple_subalgebra_witness :
    let K := Matrix.specialUnitaryGroup (Fin 3) ℂ
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su (Fin 3)))))
    let 𝔤₁ := suTwoInThreeSubalgebra
    let G₁ := 𝔤₁.integralLeafSubgroup (I := I)
    ⊥ < 𝔤₁ ∧ 𝔤₁ < ⊤ ∧ LieAlgebra.IsSimple ℝ 𝔤₁ ∧
      ⊥ < G₁ ∧ G₁ < ⊤ ∧ IsClosed (G₁ : Set K) := by
  intro K I 𝔤₁ G₁
  have hu_ne : suTwoInThreeHom ⟨diagI, diagI_mem_su⟩ ≠ 0 := fun h0 ↦
    diagI_ne_zero (congrArg Subtype.val (suTwoInThreeHom_injective (h0.trans (map_zero _).symm)))
  have h𝔤₁_bot : ⊥ < 𝔤₁ := bot_lt_iff_ne_bot.mpr fun hb ↦ hu_ne <| by
    have hmem : suTwoInThreeHom ⟨diagI, diagI_mem_su⟩ ∈ 𝔤₁ := ⟨⟨diagI, diagI_mem_su⟩, rfl⟩
    rwa [hb, LieSubalgebra.mem_bot] at hmem
  have hD_not_mem : suEquivLeftInvariantDerivation (Fin 3) (diagISingle 0 2) ∉ 𝔤₁ := by
    rintro ⟨A, hA⟩
    have hmat := congrArg Subtype.val ((suEquivLeftInvariantDerivation (Fin 3)).injective hA)
    have h22 := congrFun (congrFun hmat 2) 2
    simp [suTwoToSuThree, padBlock3, val_diagISingle] at h22
  have h𝔤₁_top : 𝔤₁ < ⊤ := lt_top_iff_ne_top.mpr fun ht ↦ hD_not_mem <| by
    rw [ht]; exact LieSubalgebra.mem_top _
  have hG₁_closed : IsClosed (G₁ : Set K) := isClosed_integralLeafSubgroup_of_isSemisimple 𝔤₁
  have hG₁_bot : ⊥ < G₁ := bot_lt_iff_ne_bot.mpr fun hGb ↦ h𝔤₁_bot.ne' <| by
    have h1 := lieSubalgebraOfSubgroup_integralLeafSubgroup_of_isSemisimple 𝔤₁
    have hbot_closed : IsClosed ((⊥ : Subgroup K) : Set K) := by
      rw [Subgroup.coe_bot]; exact isClosed_singleton
    have h2 : lieSubalgebraOfSubgroup (I := I) (⊥ : Subgroup K) = ⊥ :=
      (discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot hbot_closed).mp inferInstance
    exact h1.symm.trans ((congrArg (lieSubalgebraOfSubgroup (I := I)) hGb).trans h2)
  have hG₁_top : G₁ < ⊤ := lt_top_iff_ne_top.mpr fun hGt ↦ h𝔤₁_top.ne <| by
    have htop_G : (⊤ : LieSubalgebra ℝ (LeftInvariantDerivation I K)).integralLeafSubgroup
        (I := I) = ⊤ := eq_top_iff.mpr <| by
      rw [← hGt]; exact LieSubalgebra.integralLeafSubgroup_mono le_top
    have h1 := lieSubalgebraOfSubgroup_integralLeafSubgroup_of_isSemisimple 𝔤₁
    have h2 := lieSubalgebraOfSubgroup_integralLeafSubgroup_of_isSemisimple
      (⊤ : LieSubalgebra ℝ (LeftInvariantDerivation I K))
    rw [htop_G] at h2
    exact h1.symm.trans ((congrArg (lieSubalgebraOfSubgroup (I := I)) hGt).trans h2)
  exact ⟨h𝔤₁_bot, h𝔤₁_top, inferInstance, hG₁_bot, hG₁_top, hG₁_closed⟩

private lemma hypercharge_adCommutant_strict :
    let K := Matrix.specialUnitaryGroup (Fin 3) ℂ
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su (Fin 3)))))
    LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) Set.univ <
      LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) (suTwoInThreeSubalgebra : Set _) := by
  intro K I
  refine lt_of_le_of_ne (LieAlgebra.adCommutant_antitone (Set.subset_univ _)) fun heq ↦ ?_
  let e := suEquivLeftInvariantDerivation (Fin 3)
  let C₃ : su (Fin 3) := diagISingle 0 2 + diagISingle 1 2
  let c₃ := e C₃
  let T₀ : Module.End ℝ (LeftInvariantDerivation I K) := LieAlgebra.ad ℝ _ c₃
  have hC₃_comm : ∀ A : su (Fin 2), ⁅C₃, suTwoToSuThree A⁆ = 0 := fun A ↦ by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C₃, suTwoToSuThree, padBlock3, LieRing.of_associative_ring_bracket,
        Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hT₀_mem : T₀ ∈ LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K)
      (suTwoInThreeSubalgebra : Set _) := by
    rw [LieAlgebra.mem_adCommutant_iff_commute]
    intro y hy
    obtain ⟨A, rfl⟩ : ∃ A, suTwoInThreeHom A = y := hy
    apply LinearMap.ext; intro z
    simp only [T₀, Module.End.mul_eq_comp, LinearMap.comp_apply, LieAlgebra.ad_apply]
    have hc : ⁅c₃, suTwoInThreeHom A⁆ = 0 := by
      change ⁅e C₃, e (suTwoToSuThree A)⁆ = 0
      rw [← e.map_lie, hC₃_comm A, map_zero]
    calc ⁅c₃, ⁅suTwoInThreeHom A, z⁆⁆
        = ⁅⁅c₃, suTwoInThreeHom A⁆, z⁆ + ⁅suTwoInThreeHom A, ⁅c₃, z⁆⁆ :=
          leibniz_lie c₃ (suTwoInThreeHom A) z
      _ = ⁅(0 : LeftInvariantDerivation I K), z⁆ + ⁅suTwoInThreeHom A, ⁅c₃, z⁆⁆ :=
          congrArg (fun u ↦ ⁅u, z⁆ + ⁅suTwoInThreeHom A, ⁅c₃, z⁆⁆) hc
      _ = ⁅suTwoInThreeHom A, ⁅c₃, z⁆⁆ :=
          (congrArg (· + ⁅suTwoInThreeHom A, ⁅c₃, z⁆⁆) (zero_lie z)).trans (zero_add _)
  have hT₀_univ : T₀ ∈ LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) Set.univ :=
    (SetLike.ext_iff.mp heq.symm T₀).mp hT₀_mem
  let Y₃ : su (Fin 3) := offDiagRealSingle 0 2
  have hcomm_Y₃ := (LieAlgebra.mem_adCommutant_iff_commute ℝ (LeftInvariantDerivation I K)
    Set.univ).mp hT₀_univ (e Y₃) (Set.mem_univ _)
  have hval : ⁅c₃, ⁅e Y₃, c₃⁆⁆ = ⁅e Y₃, ⁅c₃, c₃⁆⁆ := LinearMap.congr_fun hcomm_Y₃.eq c₃
  have hlhs : ⁅c₃, ⁅e Y₃, c₃⁆⁆ = e ⁅C₃, ⁅Y₃, C₃⁆⁆ := by
    change ⁅e C₃, ⁅e Y₃, e C₃⁆⁆ = e ⁅C₃, ⁅Y₃, C₃⁆⁆
    exact (congrArg (⁅e C₃, ·⁆) (e.map_lie Y₃ C₃).symm).trans (e.map_lie C₃ ⁅Y₃, C₃⁆).symm
  have hrhs : ⁅e Y₃, ⁅c₃, c₃⁆⁆ = 0 :=
    (congrArg (⁅e Y₃, ·⁆) (lie_self c₃)).trans (lie_zero (e Y₃))
  have hbr0 : ⁅C₃, ⁅Y₃, C₃⁆⁆ = 0 :=
    e.injective ((hlhs.symm.trans (hval.trans hrhs)).trans (map_zero e).symm)
  have hmat := congrArg (fun D : su (Fin 3) ↦ (D : Matrix (Fin 3) (Fin 3) ℂ) 0 2) hbr0
  simp [C₃, Y₃, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_three] at hmat
  norm_num [Complex.ext_iff] at hmat

private lemma lieSpan_ball_of_pos {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    {K : Type*} [TopologicalSpace K] [ChartedSpace M K] [Group K] [LieGroup I ∞ K] [T2Space K]
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I K)) {r : ℝ} (hr : 0 < r) :
    LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) {z | z ∈ 𝔤 ∧ ‖z‖ < r / 2} = 𝔤 := by
  refine le_antisymm (LieSubalgebra.lieSpan_le.mpr fun _ hz ↦ hz.1) fun x hx ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0; exact (LieSubalgebra.lieSpan ℝ _ _).zero_mem
  · have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let s : ℝ := r / (4 * ‖x‖)
    have hs_pos : 0 < s := by positivity
    have hsx_mem : s • x ∈ {z | z ∈ 𝔤 ∧ ‖z‖ < r / 2} := ⟨𝔤.smul_mem s hx, by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      have heq : s * ‖x‖ = r / 4 := by dsimp [s]; field_simp [hx_norm.ne']
      linarith⟩
    have hx_eq : x = s⁻¹ • (s • x) := (inv_smul_smul₀ hs_pos.ne' x).symm
    rw [hx_eq]
    exact (LieSubalgebra.lieSpan ℝ _ _).smul_mem s⁻¹ (LieSubalgebra.subset_lieSpan hsx_mem)

private lemma gateClosure_ball_of_pos {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
    {K : Type*} [TopologicalSpace K] [ChartedSpace M K] [Group K] [IsTopologicalGroup K]
    [LieGroup I ∞ K] [CompactSpace K] [T2Space K]
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I K)) [LieAlgebra.IsSemisimple ℝ 𝔤]
    {r : ℝ} (hr : 0 < r) :
    gateClosure (lieExp (I := I) '' {z | z ∈ 𝔤 ∧ ‖z‖ < r / 2}) =
      𝔤.integralLeafSubgroup (I := I) := by
  have hG_closed : IsClosed (𝔤.integralLeafSubgroup (I := I) : Set K) :=
    isClosed_integralLeafSubgroup_of_isSemisimple 𝔤
  let B : Set (LeftInvariantDerivation I K) := {z | z ∈ 𝔤 ∧ ‖z‖ < r / 2}
  refine le_antisymm ((gateClosure_le_iff hG_closed).mpr (by
    rintro _ ⟨z, hz, rfl⟩
    exact LieSubalgebra.lieExp_mem_integralLeafSubgroup hz.1)) ?_
  rw [connectedLieSubgroup_eq_closure_lieExp, Subgroup.closure_le]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (‖x‖ / (r / 2))
  let c : ℝ := ((m + 1 : ℕ) : ℝ)
  have hc_pos : 0 < c := by positivity
  have hcz_mem : c⁻¹ • x ∈ B := ⟨𝔤.smul_mem c⁻¹ hx, by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_eq_div,
      div_lt_iff₀ hc_pos]
    have hm1 : ‖x‖ < (m : ℝ) * (r / 2) := (div_lt_iff₀ (half_pos hr)).mp hm
    have hc_eq : c = (m : ℝ) + 1 := by simp [c]
    rw [hc_eq]; nlinarith⟩
  have hexp_pow : (lieExp (I := I) (c⁻¹ • x)) ^ (m + 1) = lieExp (I := I) x := by
    rw [← lieExp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    change lieExp (I := I) (c • (c⁻¹ • x)) = lieExp (I := I) x
    rw [smul_inv_smul₀ hc_pos.ne']
  rw [← hexp_pow]
  exact (gateClosure (lieExp (I := I) '' B)).pow_mem
    (subset_gateClosure (lieExp (I := I) '' B) ⟨c⁻¹ • x, hcz_mem, rfl⟩) (m + 1)

private lemma with_ball_and_outside_witness {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
    {K : Type*} [TopologicalSpace K] [ChartedSpace M K] [Group K] [IsTopologicalGroup K]
    [LieGroup I ∞ K] [CompactSpace K] [T2Space K]
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I K)) [LieAlgebra.IsSemisimple ℝ 𝔤]
    {u : LeftInvariantDerivation I K} (hu_mem : u ∈ 𝔤) (hu_ne : u ≠ 0) {R : Prop}
    (k : ∀ X₁ Y : Set (LeftInvariantDerivation I K),
      ¬ (lieExp (I := I) '' Y ⊆ lieExp (I := I) '' X₁) →
      LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) X₁ = 𝔤 →
      LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) (X₁ ∪ Y) = 𝔤 →
      gateClosure (lieExp (I := I) '' X₁) = 𝔤.integralLeafSubgroup (I := I) →
      lieExp (I := I) '' Y ⊆ (𝔤.integralLeafSubgroup (I := I) : Set K) → R) : R := by
  obtain ⟨r, hr_pos, hr_log⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_lieLog_lieExp (I := I) (G := K))
  let X₁ : Set (LeftInvariantDerivation I K) := {z | z ∈ 𝔤 ∧ ‖z‖ < r / 2}
  have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let y₀ : LeftInvariantDerivation I K := ((3 * r) / (4 * ‖u‖)) • u
  let Y : Set (LeftInvariantDerivation I K) := {y₀}
  have hy₀_mem : y₀ ∈ 𝔤 := 𝔤.smul_mem _ hu_mem
  have hy₀_norm : ‖y₀‖ = (3 / 4) * r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hu_norm.ne']
  have h𝔤₁_eq := lieSpan_ball_of_pos 𝔤 hr_pos
  have hH₁_eq := gateClosure_ball_of_pos 𝔤 hr_pos
  have hT_not_sub : ¬ (lieExp (I := I) '' Y ⊆ lieExp (I := I) '' X₁) := by
    intro hsub
    obtain ⟨z, hz, hzeq⟩ := hsub ⟨y₀, Set.mem_singleton y₀, rfl⟩
    have hlog_z : lieLog (I := I) (G := K) (lieExp (I := I) z) = z :=
      hr_log (by rw [dist_zero_right]; linarith [hz.2])
    have hlog_y : lieLog (I := I) (G := K) (lieExp (I := I) y₀) = y₀ :=
      hr_log (by rw [dist_zero_right, hy₀_norm]; linarith)
    have hzy : z = y₀ := hlog_z.symm.trans ((congrArg _ hzeq).trans hlog_y)
    have hz_lt := hz.2; rw [hzy, hy₀_norm] at hz_lt; linarith
  have h𝔤_in_eq : LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) (X₁ ∪ Y) = 𝔤 :=
    le_antisymm (LieSubalgebra.lieSpan_le.mpr (Set.union_subset (fun _ hz ↦ hz.1)
      (Set.singleton_subset_iff.mpr hy₀_mem)))
      (h𝔤₁_eq.symm.trans_le (LieSubalgebra.lieSpan_mono Set.subset_union_left))
  have hT_sub_G₁ : lieExp (I := I) '' Y ⊆ (𝔤.integralLeafSubgroup (I := I) : Set K) := by
    rintro _ ⟨_, rfl, rfl⟩
    exact LieSubalgebra.lieExp_mem_integralLeafSubgroup hy₀_mem
  exact k X₁ Y hT_not_sub h𝔤₁_eq h𝔤_in_eq hH₁_eq hT_sub_G₁

private lemma suTwoInThree_universality_of_eq
    (X₁ : Set (LeftInvariantDerivation
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su (Fin 3)))))
      (Matrix.specialUnitaryGroup (Fin 3) ℂ)))
    (h𝔤₁_eq : LieSubalgebra.lieSpan ℝ _ X₁ = suTwoInThreeSubalgebra)
    (hH₁_eq : gateClosure
        (lieExp
          (I := 𝓘(ℝ,
            EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su (Fin 3)))))) ''
          X₁) =
      suTwoInThreeSubalgebra.integralLeafSubgroup
        (I := 𝓘(ℝ,
          EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su (Fin 3))))))) :
    let K := Matrix.specialUnitaryGroup (Fin 3) ℂ
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su (Fin 3)))))
    let S₁ : Set K := lieExp (I := I) '' X₁
    let 𝔤₁ := LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) X₁
    gateClosure S₁ = 𝔤₁.integralLeafSubgroup (I := I) ∧
      adGroupCentralizer (I := I) S₁ = LieAlgebra.adCommutant ℝ _ X₁ ∧
      ¬ GroupAlgebraCommute (I := I) ((gateClosure S₁ : Set K) ∩ suCenterBall (Fin 3)) X₁ := by
  intro K I S₁ 𝔤₁
  have : LieAlgebra.IsSimple ℝ 𝔤₁ := isSimple_of_eq h𝔤₁_eq
  have hH₁G₁ : gateClosure S₁ = 𝔤₁.integralLeafSubgroup (I := I) :=
    hH₁_eq.trans (congrArg (LieSubalgebra.integralLeafSubgroup (I := I)) h𝔤₁_eq.symm)
  have huniv1 := (subgroup_universality_problem X₁ LieSubalgebra.subset_lieSpan).mp hH₁G₁
  exact ⟨hH₁G₁, huniv1.1, huniv1.2⟩

/-- **Intended-domain non-vacuity witness for `subgroup_universality_problem` on `SU(3)`**:
exhibits a proper simple Lie subalgebra `𝔤₁ < Lie(SU(3))` and generating subset `X₁` jointly
satisfying all hypotheses and conclusions of `subgroup_universality_problem` on the proper closed
subgroup `G₁ < SU(3)`. -/
theorem su_fin_three_subgroup_universality_witness :
    let K := Matrix.specialUnitaryGroup (Fin 3) ℂ
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su (Fin 3)))))
    ∃ X₁ : Set (LeftInvariantDerivation I K),
      let S₁ : Set K := lieExp (I := I) '' X₁
      let 𝔤₁ := LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) X₁
      let G₁ := 𝔤₁.integralLeafSubgroup (I := I)
      let H₁ := gateClosure S₁
      𝔤₁ = suTwoInThreeSubalgebra ∧ LieAlgebra.IsSimple ℝ 𝔤₁ ∧ ⊥ < G₁ ∧ G₁ < ⊤ ∧
        adGroupCentralizer (I := I) S₁ = LieAlgebra.adCommutant ℝ _ X₁ ∧
        ¬ GroupAlgebraCommute (I := I) ((H₁ : Set K) ∩ suCenterBall (Fin 3)) X₁ ∧
        H₁ = G₁ := by
  intro K I
  let X₁ : Set (LeftInvariantDerivation I K) :=
    {z | z ∈ suTwoInThreeSubalgebra ∧ ‖z‖ < (1 : ℝ) / 2}
  have h𝔤₁_eq : LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) X₁ =
      suTwoInThreeSubalgebra := lieSpan_ball_of_pos suTwoInThreeSubalgebra one_pos
  have hwit := su_fin_three_proper_simple_subalgebra_witness
  have hH₁_eq : gateClosure (lieExp (I := I) '' X₁) =
      suTwoInThreeSubalgebra.integralLeafSubgroup (I := I) :=
    gateClosure_ball_of_pos suTwoInThreeSubalgebra one_pos
  have : LieAlgebra.IsSimple ℝ (LieSubalgebra.lieSpan ℝ _ X₁) := isSimple_of_eq h𝔤₁_eq
  have huniv1 := suTwoInThree_universality_of_eq X₁ h𝔤₁_eq hH₁_eq
  refine ⟨X₁, ?_⟩
  intro S₁ 𝔤₁ G₁ H₁
  exact ⟨h𝔤₁_eq, inferInstance,
    hwit.2.2.2.1.trans_eq (congrArg (LieSubalgebra.integralLeafSubgroup (I := I)) h𝔤₁_eq.symm),
    (congrArg (LieSubalgebra.integralLeafSubgroup (I := I)) h𝔤₁_eq).trans_lt hwit.2.2.2.2.1,
    huniv1.2.1, huniv1.2.2, huniv1.1⟩

/-- **Intended-domain non-vacuity witness for `membership_problem_group` on `SU(3)`**:
exhibits subsets `X₁, Y ⊆ Lie(SU(3))` generating the proper simple subalgebra
`suTwoInThreeSubalgebra` such that `T = lieExp '' Y` is not contained in `S₁ = lieExp '' X₁`, all
hypotheses of `membership_problem_group` hold jointly, and `T ⊆ H₁ = G₁ < SU(3)`. -/
theorem su_fin_three_membership_group_witness :
    let K := Matrix.specialUnitaryGroup (Fin 3) ℂ
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su (Fin 3)))))
    ∃ X₁ Y : Set (LeftInvariantDerivation I K),
      let S₁ : Set K := lieExp (I := I) '' X₁
      let T : Set K := lieExp (I := I) '' Y
      let 𝔤₂ := LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) (X₁ ∪ Y)
      let H₁ := gateClosure S₁
      let H₂ := gateClosure (S₁ ∪ T)
      ¬ (T ⊆ S₁) ∧ LieAlgebra.IsSimple ℝ 𝔤₂ ∧ H₁ < ⊤ ∧
        adGroupCentralizer (I := I) S₁ = adGroupCentralizer (I := I) (S₁ ∪ T) ∧
        adGroupCentralizer (I := I) S₁ = LieAlgebra.adCommutant ℝ _ X₁ ∧
        adGroupCentralizer (I := I) (S₁ ∪ T) = LieAlgebra.adCommutant ℝ _ (X₁ ∪ Y) ∧
        ¬ GroupAlgebraCommute (I := I) ((H₁ : Set K) ∩ suCenterBall (Fin 3)) X₁ ∧
        H₁ = H₂ ∧ T ⊆ (H₁ : Set K) := by
  intro K I
  let u₁ := suTwoInThreeHom ⟨diagI, diagI_mem_su⟩
  have hu₁_mem : u₁ ∈ suTwoInThreeSubalgebra := ⟨⟨diagI, diagI_mem_su⟩, rfl⟩
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦
    diagI_ne_zero (congrArg Subtype.val (suTwoInThreeHom_injective (h0.trans (map_zero _).symm)))
  refine with_ball_and_outside_witness (I := I) (K := ↥K) suTwoInThreeSubalgebra hu₁_mem
    hu₁_ne fun X₁ Y hT_not_sub h𝔤₁_eq h𝔤_in_eq hH₁_eq hT_sub_G₁ ↦ ?_
  have huniv1 := suTwoInThree_universality_of_eq X₁ h𝔤₁_eq hH₁_eq
  have : LieAlgebra.IsSimple ℝ (LieSubalgebra.lieSpan ℝ _ (X₁ ∪ Y)) :=
    isSimple_of_eq h𝔤_in_eq
  have hT_sub_H₁ : lieExp (I := I) '' Y ⊆ (gateClosure (lieExp (I := I) '' X₁) : Set K) :=
    hT_sub_G₁.trans (congrArg SetLike.coe hH₁_eq.symm).subset
  have hH_in_eq : gateClosure (lieExp (I := I) '' X₁) =
      gateClosure (lieExp (I := I) '' X₁ ∪ lieExp (I := I) '' Y) :=
    (subset_gateClosure_iff_gateClosure_eq_union _ _).mp hT_sub_H₁
  have hAd12 := adGroupCentralizer_eq_of_gateClosure_eq (I := I) hH_in_eq
  have hAd2 : adGroupCentralizer (I := I)
      (lieExp (I := I) '' X₁ ∪ lieExp (I := I) '' Y) =
      LieAlgebra.adCommutant ℝ _ (X₁ ∪ Y) :=
    hAd12.symm.trans <| huniv1.2.1.trans <| (LieAlgebra.adCommutant_lieSpan X₁).symm.trans <|
      (congrArg (fun g : LieSubalgebra ℝ (LeftInvariantDerivation I K) ↦
          LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K)
            (g : Set (LeftInvariantDerivation I K)))
        (h𝔤₁_eq.trans h𝔤_in_eq.symm)).trans
      (LieAlgebra.adCommutant_lieSpan (X₁ ∪ Y))
  have hmem1 := membership_problem_group X₁ Y hAd12 huniv1.2.1 hAd2 huniv1.2.2
  have hwit := su_fin_three_proper_simple_subalgebra_witness
  refine ⟨X₁, Y, ?_⟩
  intro S₁ T 𝔤₂ H₁ H₂
  exact ⟨hT_not_sub, inferInstance, hH₁_eq.trans_lt hwit.2.2.2.2.1,
    hAd12, huniv1.2.1, hAd2, huniv1.2.2, hmem1.2.2.2.1, hmem1.2.2.2.2⟩

/-- **Intended-domain non-vacuity witness for `membership_problem_group2` on `SU(3)`**:
exhibits subsets `X₁, Y ⊆ Lie(SU(3))` such that `𝔤₁ < 𝔤₂` are both simple, all hypotheses of
`membership_problem_group2` hold jointly, and `H₁ ≤ G₁ < G₂ = H₂ = SU(3)` with `¬ (T ⊆ H₁)`. -/
theorem su_fin_three_membership_group2_witness :
    let K := Matrix.specialUnitaryGroup (Fin 3) ℂ
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su (Fin 3)))))
    ∃ X₁ Y : Set (LeftInvariantDerivation I K),
      let S₁ : Set K := lieExp (I := I) '' X₁
      let T : Set K := lieExp (I := I) '' Y
      let 𝔤₁ := LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) X₁
      let 𝔤₂ := LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) (X₁ ∪ Y)
      let G₁ := 𝔤₁.integralLeafSubgroup (I := I)
      let G₂ := 𝔤₂.integralLeafSubgroup (I := I)
      let H₁ := gateClosure S₁
      let H₂ := gateClosure (S₁ ∪ T)
      LieAlgebra.IsSimple ℝ 𝔤₁ ∧ LieAlgebra.IsSimple ℝ 𝔤₂ ∧
        adGroupCentralizer (I := I) (S₁ ∪ T) = LieAlgebra.adCommutant ℝ _ (X₁ ∪ Y) ∧
        LieAlgebra.adCommutant ℝ _ (X₁ ∪ Y) < LieAlgebra.adCommutant ℝ _ X₁ ∧
        ¬ GroupAlgebraCommute (I := I) ((H₁ : Set K) ∩ suCenterBall (Fin 3)) X₁ ∧
        H₁ ≤ G₁ ∧ G₁ < G₂ ∧ G₂ = H₂ ∧ H₁ ≠ H₂ ∧ ¬ (T ⊆ (H₁ : Set K)) := by
  intro K I
  let X₁ : Set (LeftInvariantDerivation I K) :=
    {z | z ∈ suTwoInThreeSubalgebra ∧ ‖z‖ < (1 : ℝ) / 2}
  let Y : Set (LeftInvariantDerivation I K) := Set.univ
  have h𝔤₁_eq : LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) X₁ =
      suTwoInThreeSubalgebra := lieSpan_ball_of_pos suTwoInThreeSubalgebra one_pos
  have hH₁_eq : gateClosure (lieExp (I := I) '' X₁) =
      suTwoInThreeSubalgebra.integralLeafSubgroup (I := I) :=
    gateClosure_ball_of_pos suTwoInThreeSubalgebra one_pos
  have : LieAlgebra.IsSimple ℝ (LieSubalgebra.lieSpan ℝ _ X₁) := isSimple_of_eq h𝔤₁_eq
  have huniv1 := suTwoInThree_universality_of_eq X₁ h𝔤₁_eq hH₁_eq
  have hX_out_eq : X₁ ∪ Y = Set.univ := Set.union_univ X₁
  have h𝔤_out_eq : LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) (X₁ ∪ Y) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ LieSubalgebra.subset_lieSpan (Or.inr (Set.mem_univ x))
  have : LieAlgebra.IsSimple ℝ (LieSubalgebra.lieSpan ℝ _ (X₁ ∪ Y)) :=
    isSimple_of_eq h𝔤_out_eq
  have hAd2 : adGroupCentralizer (I := I)
      (lieExp (I := I) '' X₁ ∪ lieExp (I := I) '' Y) =
      LieAlgebra.adCommutant ℝ _ (X₁ ∪ Y) := by
    have hS_out : lieExp (I := I) '' X₁ ∪ lieExp (I := I) '' Y =
        lieExp (I := I) '' ((⊤ : LieSubalgebra ℝ (LeftInvariantDerivation I K)) : Set _) :=
      (Set.image_union _ X₁ Y).symm.trans (congrArg (Set.image (lieExp (I := I))) hX_out_eq)
    exact (congrArg (adGroupCentralizer (I := I)) hS_out).trans
      ((adGroupCentralizer_image_lieExp_subalgebra
        (⊤ : LieSubalgebra ℝ (LeftInvariantDerivation I K))).trans
        (congrArg (LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K)) hX_out_eq.symm))
  have hstrict : LieAlgebra.adCommutant ℝ _ (X₁ ∪ Y) < LieAlgebra.adCommutant ℝ _ X₁ := by
    have h1 : LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) (X₁ ∪ Y) =
        LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) Set.univ :=
      congrArg (LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K)) hX_out_eq
    have h2 : LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X₁ =
        LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) (suTwoInThreeSubalgebra : Set _) :=
      (LieAlgebra.adCommutant_lieSpan X₁).symm.trans
        (congrArg (fun g : LieSubalgebra ℝ (LeftInvariantDerivation I K) ↦
            LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K)
              (g : Set (LeftInvariantDerivation I K))) h𝔤₁_eq)
    exact h1.trans_lt (hypercharge_adCommutant_strict.trans_eq h2.symm)
  have hmem2 := membership_problem_group2 X₁ Y hAd2 hstrict huniv1.2.2
  refine ⟨X₁, Y, ?_⟩
  intro S₁ T 𝔤₁ 𝔤₂ G₁ G₂ H₁ H₂
  exact ⟨inferInstance, inferInstance, hAd2, hstrict, huniv1.2.2,
    hmem2.1, hmem2.2.1, hmem2.2.2.1, hmem2.2.2.2.1, hmem2.2.2.2.2.1⟩

end SU3Witnesses

end Papers.arxiv_2110_04210
