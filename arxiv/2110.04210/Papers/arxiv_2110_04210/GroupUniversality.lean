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

public import Papers.arxiv_2110_04210.GateDefs

import PaperLib.Algebra.Lie.UnitarySimple

/-!
# Quantum Gate Universality on `SU(N)`

Formalization under standard Lean axioms of Section 3.1 (`Paper.tex` L504–626) of
`arXiv:2110.04210`: closed-subgroup Lie-algebra dichotomy helpers, the necessary and sufficient
criterion for universality of a quantum gate set `S ⊆ SU(N)` (`2 ≤ Fintype.card N`), its
matrix-level companion on `su N`, the three remarks on failure for `U(2)`, finite word-length
detection via `S^n`, and the alternative `𝔞(H)`-ideal contradiction for finite subgroups, together
with an explicit two-gate universal gate-set witness on `SU(2)`.

## Main declarations

* `Papers.arxiv_2110_04210.Ad_mem_lieSubalgebraOfSubgroup_of_mem`,
  `Papers.arxiv_2110_04210.finite_of_isClosed_of_lieSubalgebraOfSubgroup_eq_bot`,
  `Papers.arxiv_2110_04210.finite_iff_lieSubalgebraOfSubgroup_eq_bot`,
  `Papers.arxiv_2110_04210.eq_top_of_isClosed_of_lieSubalgebraOfSubgroup_eq_top`,
  `Papers.arxiv_2110_04210.lieSubalgebraOfSubgroup_eq_top_iff`.
* `Papers.arxiv_2110_04210.suAd`, `Papers.arxiv_2110_04210.suAdCentralizer`,
  `Papers.arxiv_2110_04210.adGroupCentralizer_su_eq_scalar_iff_suAdCentralizer_eq_scalar`,
  `Papers.arxiv_2110_04210.adCommutant_su_leftInvariantDerivation_univ_eq`,
  `Papers.arxiv_2110_04210.adGroupCentralizer_su_univ_eq`.
* `Papers.arxiv_2110_04210.universality_problem_group`,
  `Papers.arxiv_2110_04210.universality_problem_group_matrix`.
* `Papers.arxiv_2110_04210.not_universality_criterion_unitaryGroup_fin_two`,
  `Papers.arxiv_2110_04210.inter_suCenterBall_not_subset_center_iff_exists_wordSet`,
  `Papers.arxiv_2110_04210.universality_problem_group_wordSet`,
  `Papers.arxiv_2110_04210.not_finite_of_adGroupCentralizer_scalar_of_not_subset_center`.
* `Papers.arxiv_2110_04210.su2RotZ`, `Papers.arxiv_2110_04210.su2RotY`,
  `Papers.arxiv_2110_04210.su2UniversalGateSet`,
  `Papers.arxiv_2110_04210.gateClosure_su2UniversalGateSet`,
  `Papers.arxiv_2110_04210.su_fin_two_universal_gate_set_witness`.

## Source correspondence

In `Paper.tex` (`arXiv:2110.04210`), Section 3.1 (L504–626):
* `` (L508–601): `universality_problem_group`,
  `universality_problem_group_matrix`.
* First remark (L602–606, non-extension to `U(d)`):
  `not_universality_criterion_unitaryGroup_fin_two`.
* Second remark (L607–621, finite word-length criterion `S^n ∩ B_K ⊈ C_K(K)`):
  `inter_suCenterBall_not_subset_center_iff_exists_wordSet`,
  `universality_problem_group_wordSet`.
* Third remark (L623–625, alternative finite-`H` contradiction via `𝔞(H)`):
  `not_finite_of_adGroupCentralizer_scalar_of_not_subset_center`.

## Formalization Notes

None (`2 ≤ d` is a standing assumption in `Paper.tex` L63).
-/

public section

noncomputable section

open Filter Set Topology Manifold
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2110_04210

/-! ### 1. Closed-subgroup finiteness and Lie-algebra dichotomy -/

section LieSubalgebraDichotomy

open TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {K : Type*} [TopologicalSpace K] [ChartedSpace M K] [Group K] [LieGroup I ∞ K] [T2Space K]

/-- For any subgroup `H` of a smooth finite-dimensional real Lie group `K`, its Lie algebra
`lieSubalgebraOfSubgroup H` is invariant under `Ad h` for every `h ∈ H`. -/
theorem Ad_mem_lieSubalgebraOfSubgroup_of_mem {H : Subgroup K} {h : K} (hh : h ∈ H)
    {x : LeftInvariantDerivation I K} (hx : x ∈ lieSubalgebraOfSubgroup (I := I) H) :
    Ad (I := I) h x ∈ lieSubalgebraOfSubgroup (I := I) H :=
  Ad_mem_lieSubalgebraOfSubgroup (Subgroup.le_normalizer hh) hx

/-- A closed subgroup `H` of a compact smooth finite-dimensional real Lie group `K` with trivial
Lie algebra `lieSubalgebraOfSubgroup H = ⊥` is finite. -/
theorem finite_of_isClosed_of_lieSubalgebraOfSubgroup_eq_bot [CompactSpace K] {H : Subgroup K}
    (hH : IsClosed (H : Set K)) (hbot : lieSubalgebraOfSubgroup (I := I) H = ⊥) :
    Finite H := by
  have _ : DiscreteTopology H :=
    (discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot (I := I) hH).mpr hbot
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  exact finite_of_compact_of_discrete

/-- For a closed subgroup `H` of a compact smooth finite-dimensional real Lie group `K`, `H` is
finite if and only if `lieSubalgebraOfSubgroup H = ⊥`. -/
theorem finite_iff_lieSubalgebraOfSubgroup_eq_bot [CompactSpace K] {H : Subgroup K}
    (hH : IsClosed (H : Set K)) :
    Finite H ↔ lieSubalgebraOfSubgroup (I := I) H = ⊥ := by
  refine ⟨fun hfin ↦ ?_, finite_of_isClosed_of_lieSubalgebraOfSubgroup_eq_bot (I := I) hH⟩
  have _ : Finite H := hfin
  exact (discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot (I := I) hH).mp inferInstance

/-- A closed subgroup `H` of a connected smooth finite-dimensional real Lie group `K` with full
Lie algebra `lieSubalgebraOfSubgroup H = ⊤` equals `⊤`. -/
theorem eq_top_of_isClosed_of_lieSubalgebraOfSubgroup_eq_top [ConnectedSpace K] {H : Subgroup K}
    (hH : IsClosed (H : Set K)) (htop : lieSubalgebraOfSubgroup (I := I) H = ⊤) :
    H = ⊤ := by
  let _ : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  have hle : (⊤ : LieSubalgebra ℝ (LeftInvariantDerivation I K)).integralLeafSubgroup (I := I) ≤
      H :=
    LieSubalgebra.integralLeafSubgroup_le_of_le_lieSubalgebraOfSubgroup hH htop.ge
  rw [LieSubalgebra.integralLeafSubgroup_top (I := I), Subgroup.connectedComponentOfOne_eq_top]
    at hle
  exact top_unique hle

/-- For a closed subgroup `H` of a connected smooth finite-dimensional real Lie group `K`,
`lieSubalgebraOfSubgroup H = ⊤` if and only if `H = ⊤`. -/
theorem lieSubalgebraOfSubgroup_eq_top_iff [ConnectedSpace K] {H : Subgroup K}
    (hH : IsClosed (H : Set K)) :
    lieSubalgebraOfSubgroup (I := I) H = ⊤ ↔ H = ⊤ :=
  ⟨eq_top_of_isClosed_of_lieSubalgebraOfSubgroup_eq_top (I := I) hH,
    fun h ↦ h ▸ lieSubalgebraOfSubgroup_top (I := I)⟩

end LieSubalgebraDichotomy

/-! ### 2. Matrix-level adjoint centralizer and group universality on `SU(N)` -/

section MatrixAdjointCentralizer

open LieAlgebra.Unitary Matrix.SpecialUnitaryGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : Type*} [Fintype N] [DecidableEq N]

private lemma su_mul_inv_coe (g : Matrix.specialUnitaryGroup N ℂ) :
    (g : Matrix N N ℂ) * ((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) = 1 := by
  simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using
    congrArg (fun x : Matrix.specialUnitaryGroup N ℂ ↦ (x : Matrix N N ℂ)) (mul_inv_cancel g)

private lemma su_inv_mul_coe (g : Matrix.specialUnitaryGroup N ℂ) :
    ((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) * (g : Matrix N N ℂ) = 1 := by
  simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using
    congrArg (fun x : Matrix.specialUnitaryGroup N ℂ ↦ (x : Matrix N N ℂ)) (inv_mul_cancel g)

/-- Matrix-level adjoint Lie algebra automorphism `X ↦ g * X * g⁻¹` of `su N` for `g ∈ SU(N)`. -/
def suAd (g : Matrix.specialUnitaryGroup N ℂ) : su N ≃ₗ⁅ℝ⁆ su N where
  toFun X := ⟨(g : Matrix N N ℂ) * (X : Matrix N N ℂ) *
      ((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ),
    specialUnitaryGroup_conj_mem_su N g X.2⟩
  invFun X := ⟨((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) * (X : Matrix N N ℂ) *
      (g : Matrix N N ℂ),
    by simpa only [inv_inv] using specialUnitaryGroup_conj_mem_su N g⁻¹ X.2⟩
  map_add' X Y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' r X := Subtype.ext (by
    change (g : Matrix N N ℂ) * (r • (X : Matrix N N ℂ)) * _ =
      r • ((g : Matrix N N ℂ) * (X : Matrix N N ℂ) * _)
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc])
  map_lie' {X Y} := Subtype.ext (by
    change (g : Matrix N N ℂ) * ((X : Matrix N N ℂ) * (Y : Matrix N N ℂ) -
        (Y : Matrix N N ℂ) * (X : Matrix N N ℂ)) *
        ((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) =
      ((g : Matrix N N ℂ) * (X : Matrix N N ℂ) *
        ((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ)) *
      ((g : Matrix N N ℂ) * (Y : Matrix N N ℂ) *
        ((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ)) -
      ((g : Matrix N N ℂ) * (Y : Matrix N N ℂ) *
        ((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ)) *
      ((g : Matrix N N ℂ) * (X : Matrix N N ℂ) *
        ((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ))
    have hm := su_inv_mul_coe g
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1 <;>
      · simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ)
          (g : Matrix N N ℂ), hm, Matrix.one_mul])
  left_inv X := Subtype.ext (by
    change ((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) *
      ((g : Matrix N N ℂ) * (X : Matrix N N ℂ) *
        ((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ)) *
      (g : Matrix N N ℂ) = (X : Matrix N N ℂ)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, su_inv_mul_coe g, Matrix.one_mul,
      Matrix.mul_assoc, su_inv_mul_coe g, Matrix.mul_one])
  right_inv X := Subtype.ext (by
    change (g : Matrix N N ℂ) *
      (((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) * (X : Matrix N N ℂ) *
        (g : Matrix N N ℂ)) *
      ((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) = (X : Matrix N N ℂ)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, su_mul_inv_coe g, Matrix.one_mul,
      Matrix.mul_assoc, su_mul_inv_coe g, Matrix.mul_one])

/-- Explicit matrix formula `g * X * g⁻¹` for `suAd g X`. -/
theorem suAd_def (g : Matrix.specialUnitaryGroup N ℂ) (X : su N) :
    (suAd g X : Matrix N N ℂ) =
      (g : Matrix N N ℂ) * (X : Matrix N N ℂ) *
        ((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) := (rfl)

@[simp, grind =] theorem coe_suAd (g : Matrix.specialUnitaryGroup N ℂ) (X : su N) :
    (suAd g X : Matrix N N ℂ) =
      (g : Matrix N N ℂ) * (X : Matrix N N ℂ) *
        ((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) := (rfl)

@[simp] theorem suAd_one : suAd (1 : Matrix.specialUnitaryGroup N ℂ) = LieEquiv.refl := by
  ext X i j; simp [coe_suAd]

@[simp] theorem suAd_mul (g h : Matrix.specialUnitaryGroup N ℂ) :
    suAd (g * h) = (suAd h).trans (suAd g) := by
  ext X i j; simp [coe_suAd, mul_inv_rev, Matrix.mul_assoc]

@[simp] theorem suAd_inv (g : Matrix.specialUnitaryGroup N ℂ) :
    suAd g⁻¹ = (suAd g).symm := by
  apply LieEquiv.ext; intro X; apply Subtype.ext
  change ((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) * (X : Matrix N N ℂ) *
      (((g⁻¹⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ)) =
    ((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) * (X : Matrix N N ℂ) *
      (g : Matrix N N ℂ)
  rw [inv_inv]

/-- Matrix-level centralizer `C_{gl(su(N))}(Ad_S)` in `Module.End ℝ (su N)`. -/
def suAdCentralizer (S : Set (Matrix.specialUnitaryGroup N ℂ)) :
    LieSubalgebra ℝ (Module.End ℝ (su N)) :=
  LieAlgebra.endCentralizer ℝ (su N) ((fun g ↦ (suAd g).toLinearEquiv.toLinearMap) '' S)

/-- Unfolded definition of `suAdCentralizer S` via `LieAlgebra.endCentralizer`. -/
theorem suAdCentralizer_def (S : Set (Matrix.specialUnitaryGroup N ℂ)) :
    suAdCentralizer S =
      LieAlgebra.endCentralizer ℝ (su N)
        ((fun g ↦ (suAd g).toLinearEquiv.toLinearMap) '' S) := (rfl)

@[simp, grind =] theorem mem_suAdCentralizer_iff {S : Set (Matrix.specialUnitaryGroup N ℂ)}
    {T : Module.End ℝ (su N)} :
    T ∈ suAdCentralizer S ↔
      ∀ g ∈ S, T ∘ₗ (suAd g).toLinearEquiv.toLinearMap =
        (suAd g).toLinearEquiv.toLinearMap ∘ₗ T := by
  rw [suAdCentralizer_def, LieAlgebra.mem_endCentralizer_iff_commute]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Commute,
    SemiconjBy, Module.End.mul_eq_comp]

/-- Pointwise equivariance characterization of membership in `suAdCentralizer S`. -/
theorem mem_suAdCentralizer_iff_apply {S : Set (Matrix.specialUnitaryGroup N ℂ)}
    {T : Module.End ℝ (su N)} :
    T ∈ suAdCentralizer S ↔
      ∀ g ∈ S, ∀ X : su N, T (suAd g X) = suAd g (T X) := by
  rw [mem_suAdCentralizer_iff]
  exact forall₂_congr fun _ _ ↦
    ⟨fun h X ↦ LinearMap.congr_fun h X, fun h ↦ LinearMap.ext fun X ↦ h X⟩

/-- Transporting Schur's lemma along an arbitrary Lie algebra equivalence `e : su N ≃ₗ⁅ℝ⁆ L`:
for `2 ≤ Fintype.card N`, `adCommutant ℝ L Set.univ` consists of real scalar multiples of
`LinearMap.id`. -/
private lemma adCommutant_univ_eq_of_equiv {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (hN : 2 ≤ Fintype.card N) (e : su N ≃ₗ⁅ℝ⁆ L) :
    (LieAlgebra.adCommutant ℝ L Set.univ : Set (Module.End ℝ L)) =
      {r • LinearMap.id | r : ℝ} := by
  ext T
  rw [SetLike.mem_coe, LieAlgebra.mem_adCommutant_iff_commute, Set.mem_ofPred_eq]
  let T₀ : su N →ₗ[ℝ] su N := e.symm.toLinearEquiv.toLinearMap ∘ₗ T ∘ₗ e.toLinearEquiv.toLinearMap
  have hcomm : (∀ y ∈ (Set.univ : Set L), Commute T (LieAlgebra.ad ℝ L y)) ↔
      ∀ X : su N, T₀ ∘ₗ LieAlgebra.ad ℝ (su N) X = LieAlgebra.ad ℝ (su N) X ∘ₗ T₀ := by
    refine ⟨fun h X ↦ LinearMap.ext fun Y ↦ e.injective ?_, fun h y _ ↦ LinearMap.ext fun z ↦ ?_⟩
    · have hy := LinearMap.congr_fun (h (e X) (Set.mem_univ _)).eq (e Y)
      simpa only [T₀, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LieEquiv.coe_toLinearEquiv, LieAlgebra.ad_apply, e.map_lie, LieEquiv.coe_toLieHom,
        e.apply_symm_apply] using hy
    · obtain ⟨X, rfl⟩ := e.surjective y
      obtain ⟨Y, rfl⟩ := e.surjective z
      have hX := congrArg (fun u ↦ e u) (LinearMap.congr_fun (h X) Y)
      simpa only [T₀, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LieEquiv.coe_toLinearEquiv, LieAlgebra.ad_apply, e.map_lie, LieEquiv.coe_toLieHom,
        e.apply_symm_apply, e.symm_apply_apply] using hX
  rw [hcomm, commute_ad_su_iff_exists_smul_id hN T₀]
  refine exists_congr fun r ↦ ⟨fun hr ↦ LinearMap.ext fun y ↦ ?_, fun hr ↦ LinearMap.ext fun X ↦ ?_⟩
  · obtain ⟨X, rfl⟩ := e.surjective y
    have hX := congrArg (fun u ↦ e u) (LinearMap.congr_fun hr X)
    simpa only [T₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv,
      LieEquiv.coe_toLieHom, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      e.apply_symm_apply] using hX.symm
  · have hX := congrArg (fun u ↦ e.symm u) (LinearMap.congr_fun hr (e X))
    simpa only [T₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul, e.symm_apply_apply] using hX.symm

/-- Equivariant linear transport of scalar centralizers along an abstract `ℝ`-linear equivalence
`e : su N ≃ₗ[ℝ] V`. -/
private lemma end_commutant_eq_scalar_iff_of_equiv {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : su N ≃ₗ[ℝ] V) (ρ : Matrix.specialUnitaryGroup N ℂ → V →ₗ[ℝ] V)
    (hρ : ∀ g X, e (suAd g X) = ρ g (e X))
    (S : Set (Matrix.specialUnitaryGroup N ℂ)) :
    {T : Module.End ℝ V | ∀ g ∈ S, ∀ v : V, T (ρ g v) = ρ g (T v)} =
      {r • LinearMap.id | r : ℝ} ↔
    (suAdCentralizer S : Set (Module.End ℝ (su N))) = {r • LinearMap.id | r : ℝ} := by
  have hmem_iff (T : Module.End ℝ V) :
      (∀ g ∈ S, ∀ v : V, T (ρ g v) = ρ g (T v)) ↔
        (e.symm.toLinearMap ∘ₗ T ∘ₗ e.toLinearMap) ∈ suAdCentralizer S := by
    rw [mem_suAdCentralizer_iff_apply]
    refine forall₂_congr fun g _ ↦ ⟨fun h X ↦ e.injective ?_, fun h v ↦ ?_⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.apply_symm_apply, hρ, h]
    · obtain ⟨X, rfl⟩ := e.surjective v
      have hX := congrArg e (h X)
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.apply_symm_apply, hρ]
        using hX
  refine ⟨fun h ↦ Set.ext fun T₀ ↦ ?_, fun h ↦ Set.ext fun T ↦ ?_⟩
  · rw [SetLike.mem_coe, Set.mem_ofPred_eq]
    let T : Module.End ℝ V := e.toLinearMap ∘ₗ T₀ ∘ₗ e.symm.toLinearMap
    have hT₀_eq : e.symm.toLinearMap ∘ₗ T ∘ₗ e.toLinearMap = T₀ :=
      LinearMap.ext fun X ↦ by simp [T]
    have hT := Set.ext_iff.mp h T
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hmem_iff T, hT₀_eq] at hT
    refine hT.trans (exists_congr fun r ↦ ⟨fun hr ↦ LinearMap.ext fun X ↦ ?_,
      fun hr ↦ LinearMap.ext fun v ↦ ?_⟩)
    · have hX := congrArg e.symm (LinearMap.congr_fun hr (e X))
      simpa [T] using hX
    · obtain ⟨X, rfl⟩ := e.surjective v
      have hX := congrArg e (LinearMap.congr_fun hr X)
      simpa [T] using hX
  · rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hmem_iff T]
    have hT₀ := Set.ext_iff.mp h (e.symm.toLinearMap ∘ₗ T ∘ₗ e.toLinearMap)
    rw [SetLike.mem_coe, Set.mem_ofPred_eq] at hT₀
    refine hT₀.trans (exists_congr fun r ↦ ⟨fun hr ↦ LinearMap.ext fun v ↦ ?_,
      fun hr ↦ LinearMap.ext fun X ↦ ?_⟩)
    · obtain ⟨X, rfl⟩ := e.surjective v
      have hX := congrArg e (LinearMap.congr_fun hr X)
      simpa using hX
    · have hX := congrArg e.symm (LinearMap.congr_fun hr (e X))
      simpa using hX

end MatrixAdjointCentralizer

section UniversalityTheorem

open TauCeti.Lie LieAlgebra.Unitary Matrix.SpecialUnitaryGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
open scoped Matrix.SpecialUnitaryGroup

variable {N : Type*} [Fintype N] [DecidableEq N]

@[simp] theorem suEquivLeftInvariantDerivation_suAd (g : Matrix.specialUnitaryGroup N ℂ)
    (X : su N) :
    suEquivLeftInvariantDerivation N (suAd g X) =
      Ad (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) g
        (suEquivLeftInvariantDerivation N X) :=
  (Ad_suEquivLeftInvariantDerivation N g X).symm

/-- Conjugation by `suEquivLeftInvariantDerivation N` identifies scalarity of
`adGroupCentralizer S` with scalarity of the matrix-level centralizer `suAdCentralizer S`. -/
theorem adGroupCentralizer_su_eq_scalar_iff_suAdCentralizer_eq_scalar
    (S : Set (Matrix.specialUnitaryGroup N ℂ)) :
    (adGroupCentralizer
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) S :
        Set (Module.End ℝ
          (LeftInvariantDerivation
            𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
            (Matrix.specialUnitaryGroup N ℂ)))) =
      {r • LinearMap.id | r : ℝ} ↔
    (suAdCentralizer S : Set (Module.End ℝ (su N))) = {r • LinearMap.id | r : ℝ} := by
  have hset :
      (adGroupCentralizer
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) S :
          Set _) =
        {T : Module.End ℝ _ | ∀ g ∈ S, ∀ v,
          T (Ad
              (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
              g v) =
            Ad
              (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
              g (T v)} := by
    ext T; exact mem_adGroupCentralizer_iff_apply
  rw [hset]
  exact end_commutant_eq_scalar_iff_of_equiv (suEquivLeftInvariantDerivation N).toLinearEquiv
    (fun g ↦ (Ad
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
      g).toLinearEquiv.toLinearMap)
    (fun g X ↦ suEquivLeftInvariantDerivation_suAd g X) S

/-- Schur's lemma on the intrinsic Lie algebra `LeftInvariantDerivation` of `SU(N)` for
`2 ≤ Fintype.card N`: the adjoint commutant of `Set.univ` consists precisely of real scalar
multiples of the identity. -/
theorem adCommutant_su_leftInvariantDerivation_univ_eq (hN : 2 ≤ Fintype.card N) :
    (LieAlgebra.adCommutant ℝ
        (LeftInvariantDerivation
          𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
          (Matrix.specialUnitaryGroup N ℂ)) Set.univ :
        Set (Module.End ℝ
          (LeftInvariantDerivation
            𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
            (Matrix.specialUnitaryGroup N ℂ)))) =
      {r • LinearMap.id | r : ℝ} :=
  adCommutant_univ_eq_of_equiv hN (suEquivLeftInvariantDerivation N)

/-- For `2 ≤ Fintype.card N`, the group adjoint centralizer `C_{gl(k)}(Ad_{SU(N)})` equals real
scalar multiples of the identity. -/
theorem adGroupCentralizer_su_univ_eq (hN : 2 ≤ Fintype.card N) :
    (adGroupCentralizer
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
        (Set.univ : Set (Matrix.specialUnitaryGroup N ℂ)) :
        Set (Module.End ℝ
          (LeftInvariantDerivation
            𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
            (Matrix.specialUnitaryGroup N ℂ)))) =
      {r • LinearMap.id | r : ℝ} :=
  (congrArg SetLike.coe
    (adGroupCentralizer_univ
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))))).trans
    (adCommutant_su_leftInvariantDerivation_univ_eq hN)

private lemma eq_bot_or_eq_top_of_lie_mem_of_equiv {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (hN : 2 ≤ Fintype.card N) (e : su N ≃ₗ⁅ℝ⁆ L) {W : Submodule ℝ L}
    (hW : ∀ x w : L, w ∈ W → ⁅x, w⁆ ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  let J : LieIdeal ℝ (su N) :=
    { carrier := {X : su N | e X ∈ W}
      zero_mem' := by change e 0 ∈ W; rw [map_zero]; exact W.zero_mem
      add_mem' := fun {X Y} hX hY ↦ by
        change e (X + Y) ∈ W; rw [map_add]; exact W.add_mem hX hY
      smul_mem' := fun r {X} hX ↦ by
        change e (r • X) ∈ W; rw [map_smul]; exact W.smul_mem r hX
      lie_mem := fun {X Y} hY ↦ by
        change e ⁅X, Y⁆ ∈ W; rw [e.map_lie]; exact hW (e X) (e Y) hY }
  rcases (isSimple_su hN).eq_bot_or_eq_top J with hbot | htop
  · left; rw [eq_bot_iff]; intro w hw; rw [Submodule.mem_bot]
    obtain ⟨X, rfl⟩ := e.surjective w
    have hX : X ∈ J := hw
    rw [hbot, LieSubmodule.mem_bot] at hX
    rw [hX, map_zero]
  · right; rw [eq_top_iff]; intro w _
    obtain ⟨X, rfl⟩ := e.surjective w
    have hX : X ∈ J := htop ▸ LieSubmodule.mem_top X
    exact hX

private lemma eq_bot_or_eq_top_of_lie_mem_su (hN : 2 ≤ Fintype.card N)
    {W : Submodule ℝ
      (LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
        (Matrix.specialUnitaryGroup N ℂ))}
    (hW : ∀ x w :
      LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
        (Matrix.specialUnitaryGroup N ℂ), w ∈ W → ⁅x, w⁆ ∈ W) :
    W = ⊥ ∨ W = ⊤ :=
  eq_bot_or_eq_top_of_lie_mem_of_equiv hN (suEquivLeftInvariantDerivation N) hW

private lemma inter_suCenterBall_subset_center_of_finite_of_adGroupCentralizer_eq
    (H : Subgroup (Matrix.specialUnitaryGroup N ℂ)) [Finite H]
    (hcent : adGroupCentralizer
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
        (H : Set (Matrix.specialUnitaryGroup N ℂ)) =
        LieAlgebra.adCommutant ℝ
          (LeftInvariantDerivation
            𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
            (Matrix.specialUnitaryGroup N ℂ))
          ((⊤ : LieSubalgebra ℝ
            (LeftInvariantDerivation
              𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
              (Matrix.specialUnitaryGroup N ℂ))) : Set _)) :
    (H : Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N ⊆
      (Subgroup.center (Matrix.specialUnitaryGroup N ℂ) :
        Set (Matrix.specialUnitaryGroup N ℂ)) := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))
  have hcomm_alg := groupAlgebraCommute_inter_suCenterBall_of_finite (N := N) ⊤ H hcent
  have hcomm_leaf :=
    (groupAlgebraCommute_iff_forall_commute_integralLeafSubgroup
      (E := E) (M := E) (I := 𝓘(ℝ, E)) (K := Matrix.specialUnitaryGroup N ℂ)
      ((H : Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N) ⊤).mp hcomm_alg
  have hleaf_top :
      (⊤ : LieSubalgebra ℝ
        (LeftInvariantDerivation 𝓘(ℝ, E) (Matrix.specialUnitaryGroup N ℂ))).integralLeafSubgroup
        (I := 𝓘(ℝ, E)) = ⊤ :=
    (LieSubalgebra.integralLeafSubgroup_top
      (E := E) (H := E) (I := 𝓘(ℝ, E))
      (G := Matrix.specialUnitaryGroup N ℂ)).trans Subgroup.connectedComponentOfOne_eq_top
  intro g hg
  refine Subgroup.mem_center_iff.mpr fun k ↦ ?_
  have hk : k ∈ (⊤ : LieSubalgebra ℝ
      (LeftInvariantDerivation 𝓘(ℝ, E) (Matrix.specialUnitaryGroup N ℂ))).integralLeafSubgroup
      (I := 𝓘(ℝ, E)) :=
    Eq.mpr (congrArg (k ∈ ·) hleaf_top) (Subgroup.mem_top k)
  exact (hcomm_leaf g hg k hk).symm

private lemma universality_problem_group_mp (hN : 2 ≤ Fintype.card N)
    (S : Set (Matrix.specialUnitaryGroup N ℂ)) (htop : gateClosure S = ⊤) :
    (adGroupCentralizer
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) S :
        Set (Module.End ℝ
          (LeftInvariantDerivation
            𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
            (Matrix.specialUnitaryGroup N ℂ)))) =
      {r • LinearMap.id | r : ℝ} ∧
    ¬ ((gateClosure S : Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N ⊆
        (Subgroup.center (Matrix.specialUnitaryGroup N ℂ) :
          Set (Matrix.specialUnitaryGroup N ℂ))) := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))
  have hH_univ : (gateClosure S : Set (Matrix.specialUnitaryGroup N ℂ)) = Set.univ := by
    rw [htop, Subgroup.coe_top]
  refine ⟨?_, ?_⟩
  · have hgc_eq : adGroupCentralizer (I := 𝓘(ℝ, E)) S =
        adGroupCentralizer (I := 𝓘(ℝ, E)) (Set.univ : Set (Matrix.specialUnitaryGroup N ℂ)) :=
      (adGroupCentralizer_gateClosure (E := E) (M := E) (I := 𝓘(ℝ, E))
        (K := Matrix.specialUnitaryGroup N ℂ) S).symm.trans
        (congrArg (adGroupCentralizer (E := E) (M := E) (I := 𝓘(ℝ, E))
          (K := Matrix.specialUnitaryGroup N ℂ)) hH_univ)
    exact (congrArg SetLike.coe hgc_eq).trans (adGroupCentralizer_su_univ_eq hN)
  · intro hsub
    obtain ⟨g, hgB, hgZ⟩ := exists_mem_suCenterBall_notMem_center hN
    exact hgZ (hsub ⟨hH_univ ▸ Set.mem_univ g, hgB⟩)

private lemma universality_problem_group_mpr (hN : 2 ≤ Fintype.card N)
    (S : Set (Matrix.specialUnitaryGroup N ℂ))
    (h : (adGroupCentralizer
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) S :
          Set (Module.End ℝ
            (LeftInvariantDerivation
              𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
              (Matrix.specialUnitaryGroup N ℂ)))) =
        {r • LinearMap.id | r : ℝ} ∧
      ¬ ((gateClosure S : Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N ⊆
          (Subgroup.center (Matrix.specialUnitaryGroup N ℂ) :
            Set (Matrix.specialUnitaryGroup N ℂ)))) :
    gateClosure S = ⊤ := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))
  rcases h with ⟨hscalar, hball⟩
  have hH_scalar :
      (adGroupCentralizer (I := 𝓘(ℝ, E))
        (gateClosure S : Set (Matrix.specialUnitaryGroup N ℂ)) :
        Set (Module.End ℝ
          (LeftInvariantDerivation 𝓘(ℝ, E) (Matrix.specialUnitaryGroup N ℂ)))) =
        {r • LinearMap.id | r : ℝ} :=
    (congrArg SetLike.coe
      (adGroupCentralizer_gateClosure (E := E) (M := E) (I := 𝓘(ℝ, E))
        (K := Matrix.specialUnitaryGroup N ℂ) S)).trans
      hscalar
  have hcent : adGroupCentralizer (I := 𝓘(ℝ, E))
      (gateClosure S : Set (Matrix.specialUnitaryGroup N ℂ)) =
      LieAlgebra.adCommutant ℝ
        (LeftInvariantDerivation 𝓘(ℝ, E) (Matrix.specialUnitaryGroup N ℂ))
        ((⊤ : LieSubalgebra ℝ
          (LeftInvariantDerivation 𝓘(ℝ, E) (Matrix.specialUnitaryGroup N ℂ))) : Set _) :=
    SetLike.ext' (hH_scalar.trans (adCommutant_su_leftInvariantDerivation_univ_eq hN).symm)
  let 𝔥 := lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) (gateClosure S)
  have h𝔥_ideal : ∀ x w : LeftInvariantDerivation 𝓘(ℝ, E) (Matrix.specialUnitaryGroup N ℂ),
      w ∈ 𝔥.toSubmodule → ⁅x, w⁆ ∈ 𝔥.toSubmodule :=
    fun x w hw ↦ lie_mem_of_adGroupCentralizer_eq_adCommutant hcent
      (fun _ hh _ hu ↦ Ad_mem_lieSubalgebraOfSubgroup_of_mem hh hu)
      x (LieSubalgebra.mem_top x) w hw
  rcases eq_bot_or_eq_top_of_lie_mem_su hN h𝔥_ideal with hbot | htop
  · exfalso
    have hbot' : 𝔥 = ⊥ := LieSubalgebra.toSubmodule_injective hbot
    have _ : Finite (gateClosure S) :=
      finite_of_isClosed_of_lieSubalgebraOfSubgroup_eq_bot
        (E := E) (M := E) (I := 𝓘(ℝ, E)) (K := Matrix.specialUnitaryGroup N ℂ)
        (isClosed_gateClosure S) hbot'
    exact hball
      (inter_suCenterBall_subset_center_of_finite_of_adGroupCentralizer_eq (gateClosure S) hcent)
  · have htop' : 𝔥 = ⊤ := LieSubalgebra.toSubmodule_injective htop
    exact eq_top_of_isClosed_of_lieSubalgebraOfSubgroup_eq_top
      (E := E) (M := E) (I := 𝓘(ℝ, E)) (K := Matrix.specialUnitaryGroup N ℂ)
      (isClosed_gateClosure S) htop'

/-- **Quantum gate universality theorem on `SU(N)`** (``):
for `2 ≤ Fintype.card N` and any subset `S ⊆ SU(N)` with `H = gateClosure S`, `H = ⊤` if and only
if `C_{gl(k)}(Ad_S) = {r • id | r ∈ ℝ}` and `H ∩ B_{SU(N)}` is not contained in the center of
`SU(N)`. -/
theorem universality_problem_group (hN : 2 ≤ Fintype.card N)
    (S : Set (Matrix.specialUnitaryGroup N ℂ)) :
    gateClosure S = ⊤ ↔
      (adGroupCentralizer
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) S :
          Set (Module.End ℝ
            (LeftInvariantDerivation
              𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
              (Matrix.specialUnitaryGroup N ℂ)))) =
        {r • LinearMap.id | r : ℝ} ∧
      ¬ ((gateClosure S : Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N ⊆
          (Subgroup.center (Matrix.specialUnitaryGroup N ℂ) :
            Set (Matrix.specialUnitaryGroup N ℂ))) :=
  ⟨universality_problem_group_mp hN S, universality_problem_group_mpr hN S⟩

/-! ### 3. Remarks on group universality (`Paper.tex` L602–625) -/

/-- **Second remark on group universality** (`Paper.tex` L607–621): because
`suCenterBall N \ Subgroup.center (SU(N))` is open and `gateClosure S = closure (⋃ n, wordSet S n)`,
`gateClosure S ∩ suCenterBall N` escapes `Subgroup.center (SU(N))` if and only if `wordSet S n`
already contains an element of `suCenterBall N \ Subgroup.center (SU(N))` at some finite word
length `n : ℕ`. -/
theorem inter_suCenterBall_not_subset_center_iff_exists_wordSet
    (S : Set (Matrix.specialUnitaryGroup N ℂ)) :
    ¬ ((gateClosure S : Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N ⊆
        (Subgroup.center (Matrix.specialUnitaryGroup N ℂ) :
          Set (Matrix.specialUnitaryGroup N ℂ))) ↔
      ∃ n : ℕ, ¬ (wordSet S n ∩ suCenterBall N ⊆
        (Subgroup.center (Matrix.specialUnitaryGroup N ℂ) :
          Set (Matrix.specialUnitaryGroup N ℂ))) := by
  let U : Set (Matrix.specialUnitaryGroup N ℂ) :=
    suCenterBall N \
      (Subgroup.center (Matrix.specialUnitaryGroup N ℂ) :
        Set (Matrix.specialUnitaryGroup N ℂ))
  have hZ_closed : IsClosed
      (Subgroup.center (Matrix.specialUnitaryGroup N ℂ) :
        Set (Matrix.specialUnitaryGroup N ℂ)) := by
    have hZ_eq : (Subgroup.center (Matrix.specialUnitaryGroup N ℂ) :
        Set (Matrix.specialUnitaryGroup N ℂ)) =
        ⋂ k : Matrix.specialUnitaryGroup N ℂ,
          {g : Matrix.specialUnitaryGroup N ℂ | k * g = g * k} := by
      ext g; rw [SetLike.mem_coe, Subgroup.mem_center_iff, Set.mem_iInter]
      exact forall_congr' fun _ ↦ Iff.rfl
    rw [hZ_eq]
    exact isClosed_iInter fun k ↦
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have hU_open : IsOpen U := (isOpen_suCenterBall N).sdiff hZ_closed
  have hnot_sub_iff (A : Set (Matrix.specialUnitaryGroup N ℂ)) :
      ¬ (A ∩ suCenterBall N ⊆
          (Subgroup.center (Matrix.specialUnitaryGroup N ℂ) :
            Set (Matrix.specialUnitaryGroup N ℂ))) ↔
        (A ∩ U).Nonempty := by
    refine ⟨fun h ↦ ?_, fun ⟨g, hgA, hgB, hgZ⟩ hsub ↦ hgZ (hsub ⟨hgA, hgB⟩)⟩
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    refine h fun g ⟨hgA, hgB⟩ ↦ ?_
    by_contra hgZ
    have hmem : g ∈ A ∩ U := ⟨hgA, hgB, hgZ⟩
    rw [hempty] at hmem; exact hmem
  rw [hnot_sub_iff, coe_gateClosure]
  refine ⟨fun ⟨g, hg_cl, hgU⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · obtain ⟨w, hwU, hw_wc⟩ := mem_closure_iff.mp hg_cl U hU_open hgU
    obtain ⟨n, hwn⟩ := mem_wordClosure_iff.mp hw_wc
    exact ⟨n, (hnot_sub_iff (wordSet S n)).mpr ⟨w, hwn, hwU⟩⟩
  · obtain ⟨g, hgw, hgU⟩ := (hnot_sub_iff (wordSet S n)).mp hn
    exact ⟨g, subset_closure (wordSet_subset_wordClosure S n hgw), hgU⟩

/-- Finite-word-length reformulation of `universality_problem_group` combining the group
universality criterion with `inter_suCenterBall_not_subset_center_iff_exists_wordSet`. -/
theorem universality_problem_group_wordSet (hN : 2 ≤ Fintype.card N)
    (S : Set (Matrix.specialUnitaryGroup N ℂ)) :
    gateClosure S = ⊤ ↔
      (adGroupCentralizer
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) S :
          Set (Module.End ℝ
            (LeftInvariantDerivation
              𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
              (Matrix.specialUnitaryGroup N ℂ)))) =
        {r • LinearMap.id | r : ℝ} ∧
      ∃ n : ℕ, ¬ (wordSet S n ∩ suCenterBall N ⊆
        (Subgroup.center (Matrix.specialUnitaryGroup N ℂ) :
          Set (Matrix.specialUnitaryGroup N ℂ))) :=
  (universality_problem_group hN S).trans
    (and_congr_right' (inter_suCenterBall_not_subset_center_iff_exists_wordSet S))

/-- **Third remark on group universality** (`Paper.tex` L623–625): direct refutation of `Finite H`
via the abelian auxiliary Lie subalgebra `auxLieSubalgebra H` (`𝔞(H)`). When `2 ≤ Fintype.card N`,
`C_{gl(k)}(Ad_H) = {r • id}`, and `H ∩ B_{SU(N)} ⊈ Z(SU(N))`, `H` cannot be finite because
`auxSubspace H` would be an abelian ideal of the simple Lie algebra `su N`, forcing
`auxSubspace H = ⊥` and hence `H ∩ B_{SU(N)} ⊆ Z(SU(N))`. -/
theorem not_finite_of_adGroupCentralizer_scalar_of_not_subset_center
    (hN : 2 ≤ Fintype.card N) (H : Subgroup (Matrix.specialUnitaryGroup N ℂ))
    (hscalar : (adGroupCentralizer
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
          (H : Set (Matrix.specialUnitaryGroup N ℂ)) :
        Set (Module.End ℝ
          (LeftInvariantDerivation
            𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
            (Matrix.specialUnitaryGroup N ℂ)))) =
      {r • LinearMap.id | r : ℝ})
    (hball : ¬ ((H : Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N ⊆
        (Subgroup.center (Matrix.specialUnitaryGroup N ℂ) :
          Set (Matrix.specialUnitaryGroup N ℂ)))) :
    ¬ Finite H := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))
  intro hfin
  have _ : Finite H := hfin
  let e := suEquivLeftInvariantDerivation N
  have hcent : adGroupCentralizer (I := 𝓘(ℝ, E))
      (H : Set (Matrix.specialUnitaryGroup N ℂ)) =
      LieAlgebra.adCommutant ℝ
        (LeftInvariantDerivation 𝓘(ℝ, E) (Matrix.specialUnitaryGroup N ℂ))
        ((⊤ : LieSubalgebra ℝ
          (LeftInvariantDerivation 𝓘(ℝ, E) (Matrix.specialUnitaryGroup N ℂ))) : Set _) :=
    SetLike.ext' (hscalar.trans (adCommutant_su_leftInvariantDerivation_univ_eq hN).symm)
  let W : Submodule ℝ
      (LeftInvariantDerivation 𝓘(ℝ, E) (Matrix.specialUnitaryGroup N ℂ)) :=
    (auxLieSubalgebra H).toSubmodule.map e.toLinearEquiv.toLinearMap
  have hW_inv : ∀ h ∈ H, ∀ w ∈ W, Ad (I := 𝓘(ℝ, E)) h w ∈ W := by
    rintro h hh _ ⟨Y, hY, rfl⟩
    rw [auxLieSubalgebra_toSubmodule] at hY
    refine ⟨suAd h Y, ?_, ?_⟩
    · rw [auxLieSubalgebra_toSubmodule]
      exact conj_mem_auxSubspace hh hY
    · simp only [e, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv,
        suEquivLeftInvariantDerivation_suAd]
  have hW_ideal : ∀ x w : LeftInvariantDerivation 𝓘(ℝ, E) (Matrix.specialUnitaryGroup N ℂ),
      w ∈ W → ⁅x, w⁆ ∈ W := fun x w hw ↦
    lie_mem_of_adGroupCentralizer_eq_adCommutant hcent hW_inv x (LieSubalgebra.mem_top x) w hw
  rcases eq_bot_or_eq_top_of_lie_mem_su hN hW_ideal with hbot | htop
  · have haux_bot : auxSubspace H = ⊥ := by
      rw [eq_bot_iff]; intro Y hY; rw [Submodule.mem_bot]
      have heY : e Y ∈ W := ⟨Y, by rwa [auxLieSubalgebra_toSubmodule], rfl⟩
      rw [hbot, Submodule.mem_bot] at heY
      exact e.injective (heY.trans (map_zero e).symm)
    exact hball (inter_suCenterBall_subset_center_of_auxSubspace_eq_bot haux_bot)
  · have haux_top : (auxLieSubalgebra H).toSubmodule = ⊤ := by
      rw [eq_top_iff]; intro Y _
      have heY : e Y ∈ W := htop ▸ Submodule.mem_top
      obtain ⟨Z, hZ, hZe⟩ := heY
      exact (e.injective hZe) ▸ hZ
    have habel_su : IsLieAbelian (su N) := ⟨fun X Y ↦ by
      have hX : X ∈ auxLieSubalgebra H := by
        rw [← LieSubalgebra.mem_toSubmodule, haux_top]; exact Submodule.mem_top
      have hY : Y ∈ auxLieSubalgebra H := by
        rw [← LieSubalgebra.mem_toSubmodule, haux_top]; exact Submodule.mem_top
      exact congrArg Subtype.val ((instIsLieAbelianAuxLieSubalgebra H).trivial ⟨X, hX⟩ ⟨Y, hY⟩)⟩
    exact (isSimple_su hN).non_abelian habel_su

end UniversalityTheorem

section MatrixUniversalityCompanion

open LieAlgebra.Unitary

/-- Matrix-level companion to `universality_problem_group`: for `2 ≤ Fintype.card N`, a gate set
`S ⊆ SU(N)` satisfies `gateClosure S = ⊤` if and only if its matrix conjugation centralizer
`suAdCentralizer S` in `Module.End ℝ (su N)` consists of real scalar multiples of `LinearMap.id`
and `gateClosure S ∩ suCenterBall N` is not contained in `Subgroup.center (SU(N))`. -/
theorem universality_problem_group_matrix {N : Type*} [Fintype N] [DecidableEq N]
    (hN : 2 ≤ Fintype.card N) (S : Set (Matrix.specialUnitaryGroup N ℂ)) :
    gateClosure S = ⊤ ↔
      (suAdCentralizer S : Set (Module.End ℝ (su N))) = {r • LinearMap.id | r : ℝ} ∧
      ¬ ((gateClosure S : Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N ⊆
          (Subgroup.center (Matrix.specialUnitaryGroup N ℂ) :
            Set (Matrix.specialUnitaryGroup N ℂ))) :=
  (universality_problem_group hN S).trans
    (and_congr_left' (adGroupCentralizer_su_eq_scalar_iff_suAdCentralizer_eq_scalar S))

end MatrixUniversalityCompanion

/-! ### 4. First remark (`U(2)` failure) and universal gate-set witness on `SU(2)` -/

section FinTwoGatesAndUnitaryRemark

open LieAlgebra.Unitary
open scoped Matrix.Norms.Frobenius

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma unitary_su2RotZ_aux :
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = j then
          if i = 0 then (12 / 13 : ℂ) + (5 / 13 : ℂ) * Complex.I
          else (12 / 13 : ℂ) - (5 / 13 : ℂ) * Complex.I
        else 0
    M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  intro M
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [M, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        map_ofNat] <;> norm_num
  · apply Complex.ext <;> simp [M, Matrix.det_fin_two] <;> norm_num

private lemma unitary_su2RotY_aux :
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = j then (12 / 13 : ℂ)
        else if i = 0 then (5 / 13 : ℂ) else -(5 / 13 : ℂ)
    M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  intro M
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [M, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        map_ofNat] <;> norm_num
  · apply Complex.ext
    · simp [M, Matrix.det_fin_two]; norm_num
    · simp [M, Matrix.det_fin_two]

/-- Explicit single-qubit diagonal Z-rotation gate `diag(12/13 + 5i/13, 12/13 - 5i/13)` in
`SU(2)`. -/
def su2RotZ : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      if i = j then
        if i = 0 then (12 / 13 : ℂ) + (5 / 13 : ℂ) * Complex.I
        else (12 / 13 : ℂ) - (5 / 13 : ℂ) * Complex.I
      else 0,
    unitary_su2RotZ_aux⟩

/-- Explicit `2 × 2` matrix entries of `su2RotZ`. -/
theorem su2RotZ_def :
    (su2RotZ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of fun i j : Fin 2 ↦
        if i = j then
          if i = 0 then (12 / 13 : ℂ) + (5 / 13 : ℂ) * Complex.I
          else (12 / 13 : ℂ) - (5 / 13 : ℂ) * Complex.I
        else 0 := (rfl)

@[simp, grind =] theorem coe_su2RotZ (i j : Fin 2) :
    (su2RotZ : Matrix (Fin 2) (Fin 2) ℂ) i j =
      if i = j then
        if i = 0 then (12 / 13 : ℂ) + (5 / 13 : ℂ) * Complex.I
        else (12 / 13 : ℂ) - (5 / 13 : ℂ) * Complex.I
      else 0 := (rfl)

/-- Explicit single-qubit real Y-rotation gate `[[12/13, 5/13], [-5/13, 12/13]]` in `SU(2)`. -/
def su2RotY : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      if i = j then (12 / 13 : ℂ)
      else if i = 0 then (5 / 13 : ℂ) else -(5 / 13 : ℂ),
    unitary_su2RotY_aux⟩

/-- Explicit `2 × 2` matrix entries of `su2RotY`. -/
theorem su2RotY_def :
    (su2RotY : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of fun i j : Fin 2 ↦
        if i = j then (12 / 13 : ℂ)
        else if i = 0 then (5 / 13 : ℂ) else -(5 / 13 : ℂ) := (rfl)

@[simp, grind =] theorem coe_su2RotY (i j : Fin 2) :
    (su2RotY : Matrix (Fin 2) (Fin 2) ℂ) i j =
      if i = j then (12 / 13 : ℂ)
      else if i = 0 then (5 / 13 : ℂ) else -(5 / 13 : ℂ) := (rfl)

/-- Explicit two-element universal single-qubit gate set `{su2RotZ, su2RotY}` in `SU(2)`. -/
def su2UniversalGateSet : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  {su2RotZ, su2RotY}

/-- Unfolded pair-set definition of `su2UniversalGateSet`. -/
theorem su2UniversalGateSet_def :
    su2UniversalGateSet = ({su2RotZ, su2RotY} : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
  (rfl)

@[simp, grind =] theorem mem_su2UniversalGateSet_iff {g : Matrix.specialUnitaryGroup (Fin 2) ℂ} :
    g ∈ su2UniversalGateSet ↔ g = su2RotZ ∨ g = su2RotY := by
  rw [su2UniversalGateSet_def, Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma frobenius_norm_su2RotZ_sub_one_lt :
    ‖(su2RotZ : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < 1 / Real.sqrt 2 := by
  have hsq : ‖(su2RotZ : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ^ 2 = 4 / 13 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two, Complex.sq_norm, Complex.normSq_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.sub_apply, coe_su2RotZ, Matrix.one_apply]
    norm_num
  have hrhs : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hpos : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
  refine lt_of_pow_lt_pow_left₀ 2 hpos ?_
  rw [hsq, hrhs]; norm_num

private lemma su2RotZ_mem_suCenterBall : su2RotZ ∈ suCenterBall (Fin 2) :=
  mem_suCenterBall_iff.mpr ⟨1, Subgroup.one_mem _, by simpa using frobenius_norm_su2RotZ_sub_one_lt⟩

private lemma su2RotZ_mul_su2RotY_ne :
    (su2RotZ : Matrix (Fin 2) (Fin 2) ℂ) * (su2RotY : Matrix (Fin 2) (Fin 2) ℂ) ≠
      (su2RotY : Matrix (Fin 2) (Fin 2) ℂ) * (su2RotZ : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro heq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).im) heq
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, coe_su2RotZ, coe_su2RotY] at h01
  norm_num at h01

private lemma su2RotZ_notMem_center :
    su2RotZ ∉ Subgroup.center (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  intro hz
  have hc := congrArg (fun g : Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
    (g : Matrix (Fin 2) (Fin 2) ℂ)) (Subgroup.mem_center_iff.mp hz su2RotY)
  exact su2RotZ_mul_su2RotY_ne hc.symm

/-- **First remark on group universality** (`Paper.tex` L602–606): the universality theorem does
not extend to `U(2)` because `u(2)` is not simple (`C_{gl(u(2))}(ad_{u(2)})` strictly contains
scalar multiples of the identity), and taking `S = SU(2) ⊂ U(2)` gives a closed proper subgroup
`gateClosure S = SU(2) ≠ ⊤` even though `gateClosure S ∩ centerBall ⊤` escapes `center U(2)`. -/
theorem not_universality_criterion_unitaryGroup_fin_two :
    let S : Set (Matrix.unitaryGroup (Fin 2) ℂ) :=
      (suUnitarySubgroup (Fin 2) : Set (Matrix.unitaryGroup (Fin 2) ℂ))
    let H : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) := gateClosure S
    ¬ LieAlgebra.IsSimple ℝ (u (Fin 2)) ∧
      (LieAlgebra.adCommutant ℝ (u (Fin 2)) Set.univ : Set (Module.End ℝ (u (Fin 2)))) ≠
        {r • LinearMap.id | r : ℝ} ∧
      H = suUnitarySubgroup (Fin 2) ∧
      H ≠ ⊤ ∧
      ¬ ((H : Set (Matrix.unitaryGroup (Fin 2) ℂ)) ∩
          (Subtype.val ''
            Matrix.UnitaryGroup.centerBall (⊤ : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ))) ⊆
          (Subgroup.center (Matrix.unitaryGroup (Fin 2) ℂ) :
            Set (Matrix.unitaryGroup (Fin 2) ℂ))) := by
  intro S H
  refine ⟨not_isSimple_u_fin_two, ?_, ?_, ?_, ?_⟩
  · intro heq
    obtain ⟨T, hT_comm, hT_not_smul⟩ := exists_commute_ad_u_fin_two_not_smul_id
    have hT_mem : T ∈ (LieAlgebra.adCommutant ℝ (u (Fin 2)) Set.univ : Set _) := by
      rw [SetLike.mem_coe, LieAlgebra.mem_adCommutant_iff_commute]
      exact fun X _ ↦ LinearMap.ext fun Y ↦ hT_comm X Y
    rw [heq, Set.mem_ofPred_eq] at hT_mem
    obtain ⟨r, hr⟩ := hT_mem
    exact hT_not_smul ⟨r, hr.symm⟩
  · have hclosed : IsClosed (suUnitarySubgroup (Fin 2) : Set (Matrix.unitaryGroup (Fin 2) ℂ)) := by
      rw [suUnitarySubgroup_def]
      exact isClosed_eq (Continuous.matrix_det continuous_subtype_val) continuous_const
    exact le_antisymm ((gateClosure_le_iff hclosed).mpr Subset.rfl) (subset_gateClosure S)
  · intro htop
    let gI_mat : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then Complex.I else 1) else 0
    have hgI_unit : gI_mat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [gI_mat, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply]
    let gI : Matrix.unitaryGroup (Fin 2) ℂ := ⟨gI_mat, hgI_unit⟩
    have hclosed : IsClosed (suUnitarySubgroup (Fin 2) : Set (Matrix.unitaryGroup (Fin 2) ℂ)) := by
      rw [suUnitarySubgroup_def]
      exact isClosed_eq (Continuous.matrix_det continuous_subtype_val) continuous_const
    have hH_eq : H = suUnitarySubgroup (Fin 2) :=
      le_antisymm ((gateClosure_le_iff hclosed).mpr Subset.rfl) (subset_gateClosure S)
    have hmem : gI ∈ suUnitarySubgroup (Fin 2) := hH_eq ▸ htop ▸ Subgroup.mem_top gI
    rw [mem_suUnitarySubgroup_iff] at hmem
    have him := congrArg Complex.im hmem
    simp [gI, gI_mat, Matrix.det_fin_two] at him
  · intro hsub
    let uZ : Matrix.unitaryGroup (Fin 2) ℂ := (suToUnitarySubgroup (Fin 2) su2RotZ).1
    let uY : Matrix.unitaryGroup (Fin 2) ℂ := (suToUnitarySubgroup (Fin 2) su2RotY).1
    have huZ_H : uZ ∈ H := subset_gateClosure S (suToUnitarySubgroup (Fin 2) su2RotZ).2
    have huZ_B : uZ ∈ Subtype.val ''
        Matrix.UnitaryGroup.centerBall (⊤ : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) := by
      refine ⟨⟨uZ, Subgroup.mem_top uZ⟩, ?_, rfl⟩
      rw [Matrix.UnitaryGroup.mem_centerBall_iff]
      exact ⟨1, Subgroup.one_mem _, by simpa [uZ] using frobenius_norm_su2RotZ_sub_one_lt⟩
    have huZ_Z := hsub ⟨huZ_H, huZ_B⟩
    have hc := congrArg (fun g : Matrix.unitaryGroup (Fin 2) ℂ ↦
      (g : Matrix (Fin 2) (Fin 2) ℂ)) (Subgroup.mem_center_iff.mp huZ_Z uY)
    rw [Submonoid.coe_mul, Submonoid.coe_mul] at hc
    dsimp only [uZ, uY] at hc
    rw [coe_suToUnitarySubgroup, coe_suToUnitarySubgroup] at hc
    exact su2RotZ_mul_su2RotY_ne hc.symm

private def offDiagImagFinTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else Complex.I

private lemma offDiagImagFinTwo_mem_su : offDiagImagFinTwo ∈ su (Fin 2) := by
  rw [mem_su]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [offDiagImagFinTwo, Matrix.conjTranspose_apply]
  · simp [offDiagImagFinTwo, Matrix.trace, Matrix.diag]

private def su2BasisE1 : su (Fin 2) := ⟨diagI, diagI_mem_su⟩
private def su2BasisE2 : su (Fin 2) := ⟨offDiagReal, offDiagReal_mem_su⟩
private def su2BasisE3 : su (Fin 2) := ⟨offDiagImagFinTwo, offDiagImagFinTwo_mem_su⟩

private lemma su2_linComb_entries (a b c : ℝ) :
    (((a • su2BasisE1 + b • su2BasisE2 + c • su2BasisE3 : su (Fin 2)) :
        Matrix (Fin 2) (Fin 2) ℂ) 0 0).im = a ∧
    (((a • su2BasisE1 + b • su2BasisE2 + c • su2BasisE3 : su (Fin 2)) :
        Matrix (Fin 2) (Fin 2) ℂ) 0 1).re = b ∧
    (((a • su2BasisE1 + b • su2BasisE2 + c • su2BasisE3 : su (Fin 2)) :
        Matrix (Fin 2) (Fin 2) ℂ) 0 1).im = c := by
  simp [su2BasisE1, su2BasisE2, su2BasisE3, offDiagImagFinTwo, diagI_apply, offDiagReal_apply,
    Complex.real_smul]

private lemma su2_linComb_eq_iff (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    a₁ • su2BasisE1 + b₁ • su2BasisE2 + c₁ • su2BasisE3 =
      a₂ • su2BasisE1 + b₂ • su2BasisE2 + c₂ • su2BasisE3 ↔
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb, hc⟩ ↦ by rw [ha, hb, hc]⟩
  have h1 := su2_linComb_entries a₁ b₁ c₁
  have h2 := su2_linComb_entries a₂ b₂ c₂
  rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2⟩

private lemma su2_basis_decomp (M : su (Fin 2)) :
    M = ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im • su2BasisE1 +
        ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re • su2BasisE2 +
        ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im • su2BasisE3 := by
  have hM_u : (M : Matrix (Fin 2) (Fin 2) ℂ) ∈ u (Fin 2) := su_le_u (Fin 2) M.2
  have hre00 : ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re = 0 := diag_re_eq_zero_of_mem_u hM_u 0
  have htr : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using trace_eq_zero_of_mem_su M.2
  have h11 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -(M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
    eq_neg_of_add_eq_zero_right htr
  have h10 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -star ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
    have hent := congrArg star ((mem_u_iff_entry.mp hM_u) 0 1)
    rw [star_star, star_neg] at hent; exact hent
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [su2BasisE1, su2BasisE2, su2BasisE3, offDiagImagFinTwo, diagI_apply, offDiagReal_apply,
      Complex.real_smul, h11, h10, hre00]

private lemma suAd_su2RotZ_basis :
    suAd su2RotZ su2BasisE1 = su2BasisE1 ∧
    suAd su2RotZ su2BasisE2 =
      (119 / 169 : ℝ) • su2BasisE2 + (120 / 169 : ℝ) • su2BasisE3 ∧
    suAd su2RotZ su2BasisE3 =
      -(120 / 169 : ℝ) • su2BasisE2 + (119 / 169 : ℝ) • su2BasisE3 := by
  have hinv (i j : Fin 2) :
      ((su2RotZ⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i j =
        star ((su2RotZ : Matrix (Fin 2) (Fin 2) ℂ) j i) := rfl
  refine ⟨?_, ?_, ?_⟩ <;> (
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [coe_suAd, su2BasisE1, su2BasisE2, su2BasisE3, offDiagImagFinTwo, Matrix.mul_apply,
        hinv, coe_su2RotZ, diagI_apply, offDiagReal_apply, Complex.real_smul, map_ofNat] <;>
      norm_num)

private lemma suAd_su2RotY_basis :
    suAd su2RotY su2BasisE2 = su2BasisE2 ∧
    suAd su2RotY su2BasisE1 =
      (119 / 169 : ℝ) • su2BasisE1 - (120 / 169 : ℝ) • su2BasisE3 ∧
    suAd su2RotY su2BasisE3 =
      (120 / 169 : ℝ) • su2BasisE1 + (119 / 169 : ℝ) • su2BasisE3 := by
  have hinv (i j : Fin 2) :
      ((su2RotY⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i j =
        star ((su2RotY : Matrix (Fin 2) (Fin 2) ℂ) j i) := rfl
  refine ⟨?_, ?_, ?_⟩ <;> (
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [coe_suAd, su2BasisE1, su2BasisE2, su2BasisE3, offDiagImagFinTwo, Matrix.mul_apply,
        hinv, coe_su2RotY, diagI_apply, offDiagReal_apply, Complex.real_smul, map_ofNat] <;>
      norm_num)

private lemma eq_smul_su2BasisE1_of_suAd_su2RotZ_eq {M : su (Fin 2)}
    (hM : suAd su2RotZ M = M) :
    M = ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im • su2BasisE1 := by
  let a := ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im
  let b := ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re
  let c := ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im
  have hdec : M = a • su2BasisE1 + b • su2BasisE2 + c • su2BasisE3 := su2_basis_decomp M
  have hZ : suAd su2RotZ M =
      a • su2BasisE1 + ((119 / 169 : ℝ) * b - (120 / 169 : ℝ) * c) • su2BasisE2 +
        ((120 / 169 : ℝ) * b + (119 / 169 : ℝ) * c) • su2BasisE3 := by
    conv_lhs => rw [hdec]
    rw [map_add, map_add, map_smul, map_smul, map_smul, suAd_su2RotZ_basis.1,
      suAd_su2RotZ_basis.2.1, suAd_su2RotZ_basis.2.2]
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [su2BasisE1, su2BasisE2, su2BasisE3, offDiagImagFinTwo, diagI_apply, offDiagReal_apply,
        Complex.real_smul] <;> ring
  have ⟨_, hre, him⟩ := (su2_linComb_eq_iff _ _ _ _ _ _).mp (hZ.symm.trans (hM.trans hdec))
  have hb : b = 0 := by linarith
  have hc : c = 0 := by linarith
  conv_lhs => rw [hdec]
  rw [hb, hc, zero_smul, zero_smul, add_zero, add_zero]

private lemma eq_smul_su2BasisE2_of_suAd_su2RotY_eq {M : su (Fin 2)}
    (hM : suAd su2RotY M = M) :
    M = ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re • su2BasisE2 := by
  let a := ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im
  let b := ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re
  let c := ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im
  have hdec : M = a • su2BasisE1 + b • su2BasisE2 + c • su2BasisE3 := su2_basis_decomp M
  have hY : suAd su2RotY M =
      ((119 / 169 : ℝ) * a + (120 / 169 : ℝ) * c) • su2BasisE1 + b • su2BasisE2 +
        (-(120 / 169 : ℝ) * a + (119 / 169 : ℝ) * c) • su2BasisE3 := by
    conv_lhs => rw [hdec]
    rw [map_add, map_add, map_smul, map_smul, map_smul, suAd_su2RotY_basis.2.1,
      suAd_su2RotY_basis.1, suAd_su2RotY_basis.2.2]
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [su2BasisE1, su2BasisE2, su2BasisE3, offDiagImagFinTwo, diagI_apply, offDiagReal_apply,
        Complex.real_smul] <;> ring
  have ⟨ha_eq, _, hc_eq⟩ := (su2_linComb_eq_iff _ _ _ _ _ _).mp (hY.symm.trans (hM.trans hdec))
  have ha : a = 0 := by linarith
  have hc : c = 0 := by linarith
  conv_lhs => rw [hdec]
  rw [ha, hc, zero_smul, zero_smul, zero_add, add_zero]

private lemma suAdCentralizer_su2UniversalGateSet_eq :
    (suAdCentralizer su2UniversalGateSet : Set (Module.End ℝ (su (Fin 2)))) =
      {r • LinearMap.id | r : ℝ} := by
  ext T
  rw [SetLike.mem_coe, mem_suAdCentralizer_iff_apply, Set.mem_ofPred_eq]
  refine ⟨fun hT ↦ ?_, ?_⟩
  · have hZ := hT su2RotZ (mem_su2UniversalGateSet_iff.mpr (Or.inl rfl))
    have hY := hT su2RotY (mem_su2UniversalGateSet_iff.mpr (Or.inr rfl))
    have hTE1_fix : suAd su2RotZ (T su2BasisE1) = T su2BasisE1 := by
      rw [← hZ su2BasisE1, suAd_su2RotZ_basis.1]
    have hTE2_fix : suAd su2RotY (T su2BasisE2) = T su2BasisE2 := by
      rw [← hY su2BasisE2, suAd_su2RotY_basis.1]
    let r₁ : ℝ := ((T su2BasisE1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im
    let r₂ : ℝ := ((T su2BasisE2 : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re
    have hTE1 : T su2BasisE1 = r₁ • su2BasisE1 :=
      eq_smul_su2BasisE1_of_suAd_su2RotZ_eq hTE1_fix
    have hTE2 : T su2BasisE2 = r₂ • su2BasisE2 :=
      eq_smul_su2BasisE2_of_suAd_su2RotY_eq hTE2_fix
    have hYE1 := hY su2BasisE1
    rw [suAd_su2RotY_basis.2.1, map_sub, map_smul, map_smul, hTE1, map_smul,
      suAd_su2RotY_basis.2.1] at hYE1
    have hTE3_smul : (120 / 169 : ℝ) • T su2BasisE3 = (120 / 169 : ℝ) • (r₁ • su2BasisE3) := by
      have hsub : (119 / 169 : ℝ) • (r₁ • su2BasisE1) - (120 / 169 : ℝ) • T su2BasisE3 =
          (119 / 169 : ℝ) • (r₁ • su2BasisE1) - (120 / 169 : ℝ) • (r₁ • su2BasisE3) := by
        simpa only [smul_sub, smul_comm r₁] using hYE1
      exact sub_right_inj.mp hsub
    have hTE3 : T su2BasisE3 = r₁ • su2BasisE3 := by
      have hmul : (169 / 120 : ℝ) • ((120 / 169 : ℝ) • T su2BasisE3) =
          (169 / 120 : ℝ) • ((120 / 169 : ℝ) • (r₁ • su2BasisE3)) :=
        congrArg ((169 / 120 : ℝ) • ·) hTE3_smul
      rw [smul_smul, smul_smul] at hmul
      norm_num at hmul
      exact hmul
    have hZE2 := hZ su2BasisE2
    rw [suAd_su2RotZ_basis.2.1, map_add, map_smul, map_smul, hTE2, hTE3, map_smul,
      suAd_su2RotZ_basis.2.1] at hZE2
    have hZE2_lin :
        (0 : ℝ) • su2BasisE1 + ((119 / 169 : ℝ) * r₂) • su2BasisE2 +
          ((120 / 169 : ℝ) * r₁) • su2BasisE3 =
        (0 : ℝ) • su2BasisE1 + ((119 / 169 : ℝ) * r₂) • su2BasisE2 +
          ((120 / 169 : ℝ) * r₂) • su2BasisE3 := by
      simpa only [zero_smul, zero_add, smul_add, smul_smul, mul_comm r₂] using hZE2
    have ⟨_, _, hr_eq⟩ := (su2_linComb_eq_iff _ _ _ _ _ _).mp hZE2_lin
    have hr12 : r₂ = r₁ := by linarith
    refine ⟨r₁, LinearMap.ext fun M ↦ ?_⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    have hdec := su2_basis_decomp M
    conv_lhs => rw [hdec]
    conv_rhs => rw [hdec]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hTE1, hTE2, hr12, hTE3,
      smul_add, smul_add, smul_comm r₁, smul_comm r₁, smul_comm r₁]
  · rintro ⟨r, rfl⟩ g _ X
    simp

private lemma wordSet_one_su2UniversalGateSet_not_subset_center :
    ¬ (wordSet su2UniversalGateSet 1 ∩ suCenterBall (Fin 2) ⊆
        (Subgroup.center (Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Set (Matrix.specialUnitaryGroup (Fin 2) ℂ))) := by
  intro hsub
  have hz_mem : su2RotZ ∈ wordSet su2UniversalGateSet 1 :=
    subset_wordSet_one su2UniversalGateSet (mem_su2UniversalGateSet_iff.mpr (Or.inl rfl))
  exact su2RotZ_notMem_center (hsub ⟨hz_mem, su2RotZ_mem_suCenterBall⟩)

/-- The explicit two-gate single-qubit set `su2UniversalGateSet` generates a dense subgroup
`gateClosure su2UniversalGateSet = ⊤` of `SU(2)`. -/
@[simp] theorem gateClosure_su2UniversalGateSet : gateClosure su2UniversalGateSet = ⊤ := by
  refine (universality_problem_group_matrix (by decide : 2 ≤ Fintype.card (Fin 2))
    su2UniversalGateSet).mpr ⟨suAdCentralizer_su2UniversalGateSet_eq, fun hsub ↦ ?_⟩
  exact wordSet_one_su2UniversalGateSet_not_subset_center fun g ⟨hgw, hgB⟩ ↦
    hsub ⟨wordSet_subset_gateClosure su2UniversalGateSet 1 hgw, hgB⟩

end FinTwoGatesAndUnitaryRemark

section FinTwoIntrinsicWitness

open TauCeti.Lie LieAlgebra.Unitary Matrix.SpecialUnitaryGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
open scoped Matrix.SpecialUnitaryGroup

/-- **Intended-domain universal gate-set witness on `SU(2)`**: the explicit finite two-gate set
`su2UniversalGateSet = {su2RotZ, su2RotY}` satisfies both the intrinsic `adGroupCentralizer`
scalar-centralizer condition (and its matrix companion `suAdCentralizer`) and the non-central
Frobenius center-ball condition (already at word length `n = 1`), and therefore generates a dense
subgroup `gateClosure su2UniversalGateSet = ⊤` of `SU(2)` by `universality_problem_group`. -/
theorem su_fin_two_universal_gate_set_witness :
    su2UniversalGateSet.Finite ∧
      (adGroupCentralizer
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su (Fin 2))))))
          su2UniversalGateSet :
          Set (Module.End ℝ
            (LeftInvariantDerivation
              𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su (Fin 2)))))
              (Matrix.specialUnitaryGroup (Fin 2) ℂ)))) =
        {r • LinearMap.id | r : ℝ} ∧
      (suAdCentralizer su2UniversalGateSet : Set (Module.End ℝ (su (Fin 2)))) =
        {r • LinearMap.id | r : ℝ} ∧
      ¬ (wordSet su2UniversalGateSet 1 ∩ suCenterBall (Fin 2) ⊆
          (Subgroup.center (Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Set (Matrix.specialUnitaryGroup (Fin 2) ℂ))) ∧
      ¬ ((gateClosure su2UniversalGateSet : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)) ∩
          suCenterBall (Fin 2) ⊆
          (Subgroup.center (Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Set (Matrix.specialUnitaryGroup (Fin 2) ℂ))) ∧
      gateClosure su2UniversalGateSet = ⊤ := by
  have hfin : su2UniversalGateSet.Finite := by
    rw [su2UniversalGateSet_def]; exact (Set.finite_singleton su2RotY).insert su2RotZ
  have hcent_mat := suAdCentralizer_su2UniversalGateSet_eq
  have hcent_ad :=
    (adGroupCentralizer_su_eq_scalar_iff_suAdCentralizer_eq_scalar su2UniversalGateSet).mpr
      hcent_mat
  have hw1 := wordSet_one_su2UniversalGateSet_not_subset_center
  have hball : ¬ ((gateClosure su2UniversalGateSet :
      Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)) ∩ suCenterBall (Fin 2) ⊆
      (Subgroup.center (Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Set (Matrix.specialUnitaryGroup (Fin 2) ℂ))) := fun hsub ↦
    hw1 fun g ⟨hgw, hgB⟩ ↦ hsub ⟨wordSet_subset_gateClosure su2UniversalGateSet 1 hgw, hgB⟩
  have htop : gateClosure su2UniversalGateSet = ⊤ :=
    (universality_problem_group (by decide : 2 ≤ Fintype.card (Fin 2))
      su2UniversalGateSet).mpr ⟨hcent_ad, hball⟩
  exact ⟨hfin, hcent_ad, hcent_mat, hw1, hball, htop⟩

end FinTwoIntrinsicWitness

end Papers.arxiv_2110_04210
