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

public import PaperLib.Algebra.Lie.Compact
public import PaperLib.Analysis.Matrix.FrobeniusCommutator
public import PaperLib.Geometry.Lie.IntegralLeaf.Correspondence
public import PaperLib.Geometry.Lie.IntegralLeaf.Submonoid
public import PaperLib.Geometry.Lie.MostowCompact.SpecialUnitary

import PaperLib.Algebra.Lie.UnitarySimple
import TauCeti.Geometry.Lie.Adjoint.Compact

/-!
# Quantum Gate Words, Adjoint Centralizers, Center Balls, and Finite-Subgroup Commutation

Formalization under standard Lean axioms of the foundational definitions and Section 3.0 lemmas
(`Paper.tex` L232–497) of `arXiv:2110.04210`.

## Main declarations

* `Papers.arxiv_2110_04210.wordSet`, `Papers.arxiv_2110_04210.wordClosure`,
  `Papers.arxiv_2110_04210.wordClosure_eq_submonoid_closure`.
* `Papers.arxiv_2110_04210.adGroupCentralizer`,
  `Papers.arxiv_2110_04210.adGroupCentralizer_wordClosure`,
  `Papers.arxiv_2110_04210.adGroupCentralizer_closure`,
  `Papers.arxiv_2110_04210.gateClosure`,
  `Papers.arxiv_2110_04210.isEmbeddedLieSubgroup_gateClosure`,
  `Papers.arxiv_2110_04210.adGroupCentralizer_gateClosure`.
* `Papers.arxiv_2110_04210.subgroupCentralizer`, `Papers.arxiv_2110_04210.suUnitarySubgroup`,
  `Papers.arxiv_2110_04210.suToUnitarySubgroup`, `Papers.arxiv_2110_04210.suCenterBallAt`,
  `Papers.arxiv_2110_04210.suCenterBall`,
  `Papers.arxiv_2110_04210.commute_inter_centerBall_of_finite`,
  `Papers.arxiv_2110_04210.commute_inter_suCenterBall_of_finite`.
* `Papers.arxiv_2110_04210.suProjX`, `Papers.arxiv_2110_04210.suProjY`,
  `Papers.arxiv_2110_04210.matrix_eq_suProjX_add_I_smul_suProjY_add_trace`,
  `Papers.arxiv_2110_04210.auxSubspace`, `Papers.arxiv_2110_04210.auxLieSubalgebra`.
* `Papers.arxiv_2110_04210.lie_mem_of_adGroupCentralizer_eq_adCommutant`,
  `Papers.arxiv_2110_04210.GroupAlgebraCommute`,
  `Papers.arxiv_2110_04210.groupAlgebraCommute_iff_forall_commute_integralLeafSubgroup`,
  `Papers.arxiv_2110_04210.groupAlgebraCommute_inter_suCenterBall_of_finite`,
  `Papers.arxiv_2110_04210.exists_mem_suCenterBall_notMem_center`.

## Source correspondence

In `Paper.tex` (`arXiv:2110.04210`), Section 3 (L232–497):
* `` (L232–235): `wordSet`, `wordClosure`, `wordClosure_eq_submonoid_closure`.
* `` (L239–276): `adGroupCentralizer`,
  `adGroupCentralizer_wordClosure`.
* `` (L279–298): `adGroupCentralizer_closure`.
* `` (L302–311): `gateClosure`, `isClosed_gateClosure`,
  `isCompact_gateClosure`, `isEmbeddedLieSubgroup_gateClosure`, `adGroupCentralizer_gateClosure`.
* `` (L315–326): `subgroupCentralizer`,
  `subgroupCentralizer_self_eq_center`.
* `` (L330–349): `mem_centerBall_iff_exists_isLeast`, `suUnitarySubgroup`,
  `suToUnitarySubgroup`, `suCenterBallAt`, `suCenterBall`, `suCenterBall_eq_biUnion`,
  `mem_suCenterBall_iff_sInf_lt`.
* ``, Eq. `(2)`, ``, `` (L353–405): `suProjX`, `suProjY`,
  `matrix_eq_suProjX_add_I_smul_suProjY_add_trace`, `coe_suProjX_conj`, `coe_suProjY_conj`,
  `Ad_suEquivLeftInvariantDerivation_suProjX`, `Ad_suEquivLeftInvariantDerivation_suProjY`,
  `auxSubspace`, `conj_mem_auxSubspace`.
* `` (L407–418): `commute_inter_centerBall_of_finite`,
  `commute_inter_suCenterBall_of_finite`.
* `` (L420–422): `lie_eq_zero_of_mem_auxSubspace`, `auxLieSubalgebra`,
  `instIsLieAbelianAuxLieSubalgebra`.
* `` (L426–466): `lie_mem_of_adGroupCentralizer_eq_adCommutant`.
* `` (L467–496): `GroupAlgebraCommute`,
  `groupAlgebraCommute_inter_suCenterBall_of_finite`.

## Formalization Notes

None in Section 3.0 (L232–497); when `N` is empty, `su N` and `SU(N)` are subsingletons.
-/

public section

noncomputable section

open Filter Set Topology Manifold
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2110_04210

/-! ### 1. Words `S^n` and `⟨S⟩` (``) -/

section Words

variable {K : Type*} [Monoid K]

/-- The set `S^n` of words of length `n` constructed from elements of `S`. -/
def wordSet (S : Set K) : ℕ → Set K
  | 0 => {1}
  | n + 1 => {w * s | (w ∈ wordSet S n) (s ∈ S)}

theorem wordSet_def (S : Set K) (n : ℕ) :
    wordSet S n = Nat.rec {1} (fun _ W ↦ {w * s | (w ∈ W) (s ∈ S)}) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wordSet, ih]

@[simp, grind =] theorem wordSet_zero (S : Set K) : wordSet S 0 = {1} := (rfl)
@[simp, grind =] theorem wordSet_succ (S : Set K) (n : ℕ) :
    wordSet S (n + 1) = {w * s | (w ∈ wordSet S n) (s ∈ S)} := (rfl)

theorem one_mem_wordSet_zero (S : Set K) : (1 : K) ∈ wordSet S 0 := by simp
theorem wordSet_one (S : Set K) : wordSet S 1 = S := by ext x; simp
theorem subset_wordSet_one (S : Set K) : S ⊆ wordSet S 1 := by simp

theorem wordSet_mono {S₁ S₂ : Set K} (h : S₁ ⊆ S₂) (n : ℕ) : wordSet S₁ n ⊆ wordSet S₂ n := by
  induction n with
  | zero => simp
  | succ n ih => rintro _ ⟨w, hw, s, hs, rfl⟩; exact ⟨w, ih hw, s, h hs, rfl⟩

theorem mul_mem_wordSet_add {S : Set K} {m n : ℕ} {u v : K}
    (hu : u ∈ wordSet S m) (hv : v ∈ wordSet S n) : u * v ∈ wordSet S (m + n) := by
  induction n generalizing v with
  | zero => rw [wordSet_zero, Set.mem_singleton_iff] at hv; subst hv; simpa using hu
  | succ n ih =>
    obtain ⟨w, hw, s, hs, rfl⟩ := hv
    rw [Nat.add_succ, wordSet_succ]; exact ⟨u * w, ih hw, s, hs, mul_assoc u w s⟩

/-- The set `⟨S⟩ = ⋃ n : ℕ, wordSet S n` of words of all finite lengths over `S`. -/
def wordClosure (S : Set K) : Set K := ⋃ n : ℕ, wordSet S n

theorem wordClosure_def (S : Set K) : wordClosure S = ⋃ n : ℕ, wordSet S n := (rfl)

@[simp, grind =] theorem mem_wordClosure_iff {S : Set K} {g : K} :
    g ∈ wordClosure S ↔ ∃ n : ℕ, g ∈ wordSet S n := by rw [wordClosure_def, Set.mem_iUnion]

theorem one_mem_wordClosure (S : Set K) : (1 : K) ∈ wordClosure S :=
  mem_wordClosure_iff.mpr ⟨0, one_mem_wordSet_zero S⟩

theorem wordSet_subset_wordClosure (S : Set K) (n : ℕ) : wordSet S n ⊆ wordClosure S := by
  rw [wordClosure_def]; exact Set.subset_iUnion (wordSet S) n

theorem subset_wordClosure (S : Set K) : S ⊆ wordClosure S :=
  (subset_wordSet_one S).trans (wordSet_subset_wordClosure S 1)

theorem mul_mem_wordClosure {S : Set K} {x y : K}
    (hx : x ∈ wordClosure S) (hy : y ∈ wordClosure S) : x * y ∈ wordClosure S := by
  obtain ⟨m, hm⟩ := mem_wordClosure_iff.mp hx; obtain ⟨n, hn⟩ := mem_wordClosure_iff.mp hy
  exact mem_wordClosure_iff.mpr ⟨m + n, mul_mem_wordSet_add hm hn⟩

theorem wordClosure_mono {S₁ S₂ : Set K} (h : S₁ ⊆ S₂) : wordClosure S₁ ⊆ wordClosure S₂ := by
  intro g hg; obtain ⟨n, hn⟩ := mem_wordClosure_iff.mp hg
  exact mem_wordClosure_iff.mpr ⟨n, wordSet_mono h n hn⟩

/-- `wordClosure S` coincides with the carrier of `Submonoid.closure S`. -/
theorem wordClosure_eq_submonoid_closure (S : Set K) :
    wordClosure S = (Submonoid.closure S : Set K) := by
  refine Subset.antisymm ?_ ?_
  · rw [wordClosure_def]; refine Set.iUnion_subset fun n ↦ ?_
    induction n with
    | zero => rw [wordSet_zero, Set.singleton_subset_iff]; exact (Submonoid.closure S).one_mem
    | succ n ih =>
      rintro _ ⟨w, hw, s, hs, rfl⟩
      exact (Submonoid.closure S).mul_mem (ih hw) (Submonoid.subset_closure hs)
  · let M : Submonoid K := ⟨⟨wordClosure S, mul_mem_wordClosure⟩, one_mem_wordClosure S⟩
    have hle : Submonoid.closure S ≤ M := Submonoid.closure_le.mpr (subset_wordClosure S)
    exact hle

end Words

/-- If `S` is closed under inversion in a group `K`, `wordClosure S` equals `Subgroup.closure S`. -/
theorem wordClosure_eq_subgroup_closure_of_inv_mem {K : Type*} [Group K] {S : Set K}
    (hinv : ∀ s ∈ S, s⁻¹ ∈ S) : wordClosure S = (Subgroup.closure S : Set K) := by
  rw [wordClosure_eq_submonoid_closure]
  have h1 : Submonoid.closure S ≤ (Subgroup.closure S).toSubmonoid :=
    Submonoid.closure_le.mpr Subgroup.subset_closure
  have hM_inv : ∀ x ∈ Submonoid.closure S, x⁻¹ ∈ Submonoid.closure S := fun x hx ↦ by
    induction hx using Submonoid.closure_induction with
    | mem s hs => exact Submonoid.subset_closure (hinv s hs)
    | one => simp
    | mul _ _ _ _ ha hb => rw [mul_inv_rev]; exact (Submonoid.closure S).mul_mem hb ha
  let G : Subgroup K := { toSubmonoid := Submonoid.closure S, inv_mem' := hM_inv _ }
  have h2 : Subgroup.closure S ≤ G := (Subgroup.closure_le (K := G)).mpr Submonoid.subset_closure
  exact Subset.antisymm h1 h2

/-! ### 2. Group adjoint centralizer & compact gate closure -/

section AdGroupCentralizer

open TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {K : Type*} [TopologicalSpace K] [ChartedSpace M K] [Group K] [LieGroup I ∞ K]

/-- The centralizer `C_{gl(k)}(Ad_S)` in `Module.End ℝ (LeftInvariantDerivation I K)`. -/
def adGroupCentralizer (S : Set K) :
    LieSubalgebra ℝ (Module.End ℝ (LeftInvariantDerivation I K)) :=
  LieAlgebra.endCentralizer ℝ (LeftInvariantDerivation I K)
    ((fun g : K ↦ (Ad (I := I) g).toLinearEquiv.toLinearMap) '' S)

theorem adGroupCentralizer_def (S : Set K) :
    adGroupCentralizer (I := I) S =
      LieAlgebra.endCentralizer ℝ (LeftInvariantDerivation I K)
        ((fun g : K ↦ (Ad (I := I) g).toLinearEquiv.toLinearMap) '' S) := (rfl)

@[simp, grind =] theorem mem_adGroupCentralizer_iff {S : Set K}
    {T : Module.End ℝ (LeftInvariantDerivation I K)} :
    T ∈ adGroupCentralizer (I := I) S ↔
      ∀ g ∈ S, T ∘ₗ (Ad (I := I) g).toLinearEquiv.toLinearMap =
        (Ad (I := I) g).toLinearEquiv.toLinearMap ∘ₗ T := by
  rw [adGroupCentralizer_def, LieAlgebra.mem_endCentralizer_iff_commute]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Commute,
    SemiconjBy, Module.End.mul_eq_comp]

theorem mem_adGroupCentralizer_iff_commute {S : Set K}
    {T : Module.End ℝ (LeftInvariantDerivation I K)} :
    T ∈ adGroupCentralizer (I := I) S ↔
      ∀ g ∈ S, Commute T (Ad (I := I) g).toLinearEquiv.toLinearMap := by
  simp only [mem_adGroupCentralizer_iff, Commute, SemiconjBy, Module.End.mul_eq_comp]

theorem mem_adGroupCentralizer_iff_apply {S : Set K}
    {T : Module.End ℝ (LeftInvariantDerivation I K)} :
    T ∈ adGroupCentralizer (I := I) S ↔
      ∀ g ∈ S, ∀ x : LeftInvariantDerivation I K, T (Ad (I := I) g x) = Ad (I := I) g (T x) := by
  rw [mem_adGroupCentralizer_iff]
  exact forall₂_congr fun _ _ ↦
    ⟨fun h x ↦ LinearMap.congr_fun h x, fun h ↦ LinearMap.ext fun x ↦ h x⟩

theorem adGroupCentralizer_anti {S₁ S₂ : Set K} (h : S₁ ⊆ S₂) :
    adGroupCentralizer (I := I) S₂ ≤ adGroupCentralizer (I := I) S₁ :=
  LieAlgebra.endCentralizer_antitone (Set.image_mono h)

private lemma Ad_linearMap_one : (Ad (I := I) (1 : K)).toLinearEquiv.toLinearMap = 1 :=
  LinearMap.ext fun x ↦ by simp [Ad_one]

private lemma Ad_linearMap_mul (g h : K) :
    (Ad (I := I) (g * h)).toLinearEquiv.toLinearMap =
      (Ad (I := I) g).toLinearEquiv.toLinearMap * (Ad (I := I) h).toLinearEquiv.toLinearMap :=
  LinearMap.ext fun x ↦ by simp [Ad_mul, Module.End.mul_eq_comp]

/-- `C_{gl(k)}(Ad_{⟨S⟩}) = C_{gl(k)}(Ad_S)` (``). -/
@[simp] theorem adGroupCentralizer_wordClosure (S : Set K) :
    adGroupCentralizer (I := I) (wordClosure S) = adGroupCentralizer (I := I) S := by
  refine le_antisymm (adGroupCentralizer_anti (subset_wordClosure S)) fun A hA ↦ ?_
  rw [mem_adGroupCentralizer_iff_commute] at hA ⊢
  have hsub : ∀ n : ℕ, ∀ g ∈ wordSet S n, Commute A (Ad (I := I) g).toLinearEquiv.toLinearMap := by
    intro n; induction n with
    | zero =>
      intro g hg; rw [wordSet_zero, Set.mem_singleton_iff] at hg; subst hg
      rw [Ad_linearMap_one]; exact Commute.one_right A
    | succ n ih =>
      rintro _ ⟨w, hw, s, hs, rfl⟩; rw [Ad_linearMap_mul]; exact (ih w hw).mul_right (hA s hs)
  intro g hg; obtain ⟨n, hn⟩ := mem_wordClosure_iff.mp hg; exact hsub n g hn

theorem adGroupCentralizer_submonoid_closure (S : Set K) :
    adGroupCentralizer (I := I) (Submonoid.closure S : Set K) = adGroupCentralizer (I := I) S := by
  rw [← wordClosure_eq_submonoid_closure, adGroupCentralizer_wordClosure]

theorem adGroupCentralizer_subgroup_closure (S : Set K) :
    adGroupCentralizer (I := I) (Subgroup.closure S : Set K) = adGroupCentralizer (I := I) S := by
  refine le_antisymm (adGroupCentralizer_anti Subgroup.subset_closure) fun A hA ↦ ?_
  rw [mem_adGroupCentralizer_iff_commute] at hA ⊢
  intro g hg; induction hg using Subgroup.closure_induction with
  | mem s hs => exact hA s hs
  | one => rw [Ad_linearMap_one]; exact Commute.one_right A
  | mul _ _ _ _ hx hy => rw [Ad_linearMap_mul]; exact hx.mul_right hy
  | inv x _ hx =>
    have hm1 : (Ad (I := I) x⁻¹).toLinearEquiv.toLinearMap *
        (Ad (I := I) x).toLinearEquiv.toLinearMap = 1 := by
      rw [← Ad_linearMap_mul, inv_mul_cancel, Ad_linearMap_one]
    have hm2 : (Ad (I := I) x).toLinearEquiv.toLinearMap *
        (Ad (I := I) x⁻¹).toLinearEquiv.toLinearMap = 1 := by
      rw [← Ad_linearMap_mul, mul_inv_cancel, Ad_linearMap_one]
    calc A * (Ad (I := I) x⁻¹).toLinearEquiv.toLinearMap
        = (Ad (I := I) x⁻¹).toLinearEquiv.toLinearMap *
            ((Ad (I := I) x).toLinearEquiv.toLinearMap * A) *
            (Ad (I := I) x⁻¹).toLinearEquiv.toLinearMap := by rw [← mul_assoc, hm1, one_mul]
      _ = (Ad (I := I) x⁻¹).toLinearEquiv.toLinearMap * A := by
          rw [← hx.eq, mul_assoc, mul_assoc, hm2, mul_one]

/-- `C_{gl(k)}(Ad_{\overline{U}}) = C_{gl(k)}(Ad_U)` (``). -/
@[simp] theorem adGroupCentralizer_closure (U : Set K) :
    adGroupCentralizer (I := I) (closure U) = adGroupCentralizer (I := I) U := by
  let _ : T2Space K := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I K) :=
    finiteDimensional_leftInvariantDerivation ContMDiffMul.boundarylessManifold.isInteriorPoint
  let +nondep : NormedAlgebra ℚ (LeftInvariantDerivation I K →L[ℝ] LeftInvariantDerivation I K) :=
    .restrictScalars ℚ ℝ _
  refine le_antisymm (adGroupCentralizer_anti subset_closure) fun A hA ↦ ?_
  let A_clm : LeftInvariantDerivation I K →L[ℝ] LeftInvariantDerivation I K :=
    LinearMap.toContinuousLinearMap A
  let ρ := continuousAdjointRepresentation (I := I) (G := K)
  have hρ_cont : Continuous ρ :=
    (contMDiff_continuousAdjointRepresentation (I := I) (G := K)).continuous
  have hcomm_iff (g : K) :
      Commute A (Ad (I := I) g).toLinearEquiv.toLinearMap ↔ Commute (ρ g) A_clm := by
    rw [Commute.symm_iff (a := ρ g)]
    refine ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ ?_, fun h ↦ LinearMap.ext fun x ↦ ?_⟩
    · simpa [A_clm, ρ, Module.End.mul_eq_comp] using LinearMap.congr_fun h.eq x
    · simpa [A_clm, ρ, Module.End.mul_eq_comp] using DFunLike.congr_fun h.eq x
  rw [mem_adGroupCentralizer_iff_commute] at hA ⊢
  have hexp_inv (t : ℝ) :
      NormedSpace.exp ((-t) • A_clm) * NormedSpace.exp (t • A_clm) = 1 ∧
        NormedSpace.exp (t • A_clm) * NormedSpace.exp ((-t) • A_clm) = 1 := by
    have hc : Commute ((-t) • A_clm) (t • A_clm) :=
      (Commute.refl A_clm).smul_left (-t) |>.smul_right t
    exact ⟨by rw [← NormedSpace.exp_add_of_commute hc, ← add_smul, neg_add_cancel, zero_smul,
        NormedSpace.exp_zero],
      by rw [← NormedSpace.exp_add_of_commute hc.symm, ← add_smul, add_neg_cancel, zero_smul,
        NormedSpace.exp_zero]⟩
  have hρ_inv (g : K) : ρ g⁻¹ * ρ g = 1 ∧ ρ g * ρ g⁻¹ = 1 :=
    ⟨by rw [← map_mul, inv_mul_cancel, map_one], by rw [← map_mul, mul_inv_cancel, map_one]⟩
  intro g hg; rw [hcomm_iff, ContinuousLinearMap.commute_iff_forall_commute_exp]; intro t
  have hU_sub : U ⊆ {x : K |
      NormedSpace.exp (t • A_clm) * ρ x * NormedSpace.exp ((-t) • A_clm) * ρ x⁻¹ = 1} := by
    intro x hx
    have hc := (ContinuousLinearMap.commute_iff_forall_commute_exp (ρ x) A_clm).mp
      ((hcomm_iff x).mp (hA x hx)) t
    rw [Set.mem_ofPred_eq, ← hc.eq, mul_assoc (ρ x), (hexp_inv t).2, mul_one, (hρ_inv x).2]
  have hcl : IsClosed {x : K |
      NormedSpace.exp (t • A_clm) * ρ x * NormedSpace.exp ((-t) • A_clm) * ρ x⁻¹ = 1} :=
    isClosed_eq
      (((continuous_const.mul hρ_cont).mul continuous_const).mul (hρ_cont.comp continuous_inv))
      continuous_const
  have hfg := closure_minimal hU_sub hcl hg
  have h1 : NormedSpace.exp (t • A_clm) * ρ g * NormedSpace.exp ((-t) • A_clm) = ρ g := by
    calc NormedSpace.exp (t • A_clm) * ρ g * NormedSpace.exp ((-t) • A_clm)
        = (NormedSpace.exp (t • A_clm) * ρ g * NormedSpace.exp ((-t) • A_clm) * ρ g⁻¹) * ρ g := by
          rw [mul_assoc _ (ρ g⁻¹), (hρ_inv g).1, mul_one]
      _ = ρ g := by rw [hfg, one_mul]
  have h2 : NormedSpace.exp (t • A_clm) * ρ g = ρ g * NormedSpace.exp (t • A_clm) := by
    calc NormedSpace.exp (t • A_clm) * ρ g
        = (NormedSpace.exp (t • A_clm) * ρ g * NormedSpace.exp ((-t) • A_clm)) *
            NormedSpace.exp (t • A_clm) := by
          rw [mul_assoc _ (NormedSpace.exp ((-t) • A_clm)), (hexp_inv t).1, mul_one]
      _ = ρ g * NormedSpace.exp (t • A_clm) := by rw [h1]
  exact h2.symm

/-- `C_{gl(k)}(Ad_G) = C_{gl(k)}(ad_𝔤)` for `G = 𝔤.integralLeafSubgroup`. -/
theorem adGroupCentralizer_integralLeafSubgroup
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I K)) :
    adGroupCentralizer (I := I) (𝔤.integralLeafSubgroup (I := I) : Set K) =
      LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) (𝔤 : Set _) := by
  let _ : T2Space K := I.t2Space_of_lieGroup ∞
  ext T; rw [mem_adGroupCentralizer_iff, LieAlgebra.mem_adCommutant_iff_commute]
  simp only [Commute, SemiconjBy, Module.End.mul_eq_comp]
  exact (𝔤.forall_comp_ad_eq_iff_forall_comp_Ad_eq T).symm

/-- On a connected Lie group `K`, `C_{gl(k)}(Ad_K) = C_{gl(k)}(ad_k)`. -/
theorem adGroupCentralizer_univ [ConnectedSpace K] :
    adGroupCentralizer (I := I) (Set.univ : Set K) =
      LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) Set.univ := by
  let _ : T2Space K := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  have htop : ((⊤ : LieSubalgebra ℝ (LeftInvariantDerivation I K)).integralLeafSubgroup (I := I) :
      Set K) = Set.univ := by
    rw [LieSubalgebra.integralLeafSubgroup_top, Subgroup.connectedComponentOfOne_eq_top,
      Subgroup.coe_top]
  have htop_lie : ((⊤ : LieSubalgebra ℝ (LeftInvariantDerivation I K)) :
      Set (LeftInvariantDerivation I K)) = Set.univ := rfl
  rw [← htop, ← htop_lie]; exact adGroupCentralizer_integralLeafSubgroup (I := I) ⊤

end AdGroupCentralizer

section GateClosure

section Topological

variable {K : Type*} [TopologicalSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]

/-- The gate subgroup `H = \overline{⟨S⟩}` in a compact topological group `K`. -/
def gateClosure (S : Set K) : Subgroup K := Submonoid.closureTopologicalClosure S

theorem gateClosure_def (S : Set K) : gateClosure S = Submonoid.closureTopologicalClosure S := (rfl)

@[simp, grind =] theorem coe_gateClosure (S : Set K) :
    (gateClosure S : Set K) = closure (wordClosure S) := by
  rw [gateClosure_def, Submonoid.coe_closureTopologicalClosure, wordClosure_eq_submonoid_closure]

theorem mem_gateClosure_iff {S : Set K} {g : K} :
    g ∈ gateClosure S ↔ g ∈ closure (wordClosure S) := by rw [← SetLike.mem_coe, coe_gateClosure]

theorem subset_gateClosure (S : Set K) : S ⊆ (gateClosure S : Set K) := by
  rw [gateClosure_def]; exact Submonoid.subset_closureTopologicalClosure S

theorem wordClosure_subset_gateClosure (S : Set K) : wordClosure S ⊆ (gateClosure S : Set K) := by
  rw [coe_gateClosure]; exact subset_closure

theorem wordSet_subset_gateClosure (S : Set K) (n : ℕ) :
    wordSet S n ⊆ (gateClosure S : Set K) :=
  (wordSet_subset_wordClosure S n).trans (wordClosure_subset_gateClosure S)

/-- `gateClosure S` is closed in `K` (``). -/
theorem isClosed_gateClosure (S : Set K) : IsClosed (gateClosure S : Set K) := by
  rw [gateClosure_def]; exact Submonoid.isClosed_closureTopologicalClosure S

/-- `gateClosure S` is compact in `K` (``). -/
theorem isCompact_gateClosure (S : Set K) : IsCompact (gateClosure S : Set K) :=
  (isClosed_gateClosure S).isCompact

theorem gateClosure_eq_topologicalClosure_closure (S : Set K) :
    gateClosure S = (Subgroup.closure S).topologicalClosure := by
  rw [gateClosure_def]; exact Submonoid.closureTopologicalClosure_eq_topologicalClosure_closure S

theorem gateClosure_mono {S₁ S₂ : Set K} (h : S₁ ⊆ S₂) : gateClosure S₁ ≤ gateClosure S₂ := by
  rw [← SetLike.coe_subset_coe, coe_gateClosure, coe_gateClosure]
  exact closure_mono (wordClosure_mono h)

theorem gateClosure_le_iff {S : Set K} {G : Subgroup K} (hG : IsClosed (G : Set K)) :
    gateClosure S ≤ G ↔ S ⊆ (G : Set K) := by
  refine ⟨fun h ↦ (subset_gateClosure S).trans h, fun h ↦ ?_⟩
  rw [gateClosure_eq_topologicalClosure_closure]
  exact Subgroup.topologicalClosure_minimal (Subgroup.closure S)
    ((Subgroup.closure_le (K := G)).mpr h) hG

end Topological

section Lie

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {K : Type*} [TopologicalSpace K] [ChartedSpace M K] [Group K] [IsTopologicalGroup K]
  [LieGroup I ∞ K] [CompactSpace K]

/-- `gateClosure S` is a closed compact embedded Lie subgroup of `K` (``). -/
theorem isEmbeddedLieSubgroup_gateClosure (S : Set K) :
    TauCeti.Lie.IsEmbeddedLieSubgroup (I := I) (gateClosure S) :=
  TauCeti.Lie.isEmbeddedLieSubgroup_of_isClosed (isClosed_gateClosure S)

/-- `C_{gl(k)}(Ad_{\overline{⟨S⟩}}) = C_{gl(k)}(Ad_S)`. -/
theorem adGroupCentralizer_gateClosure (S : Set K) :
    adGroupCentralizer (I := I) (gateClosure S : Set K) = adGroupCentralizer (I := I) S := by
  rw [coe_gateClosure, adGroupCentralizer_closure, adGroupCentralizer_wordClosure]

end Lie

end GateClosure

/-! ### 3. Subgroup centralizer, Frobenius center balls, and finite-subgroup abelianness -/

section SubgroupCentralizer

variable {K : Type*} [Group K]

/-- The centralizer `C_G(S) = {g ∈ G | ∀ h ∈ S, g * h = h * g}` of `S ⊆ K` in `G ≤ K`. -/
def subgroupCentralizer (G : Subgroup K) (S : Set K) : Subgroup G where
  carrier := {g : G | ∀ h ∈ S, (g : K) * h = h * (g : K)}
  one_mem' _ _ := by simp
  mul_mem' {a b} ha hb h hh := by
    simp only [Subgroup.coe_mul]; rw [mul_assoc, hb h hh, ← mul_assoc, ha h hh, mul_assoc]
  inv_mem' {a} ha h hh := by simp only [Subgroup.coe_inv]; exact Commute.inv_left (ha h hh)

theorem subgroupCentralizer_def (G : Subgroup K) (S : Set K) :
    (subgroupCentralizer G S : Set G) = {g : G | ∀ h ∈ S, (g : K) * h = h * (g : K)} := (rfl)

@[simp, grind =] theorem mem_subgroupCentralizer_iff {G : Subgroup K} {S : Set K} {g : G} :
    g ∈ subgroupCentralizer G S ↔ ∀ h ∈ S, (g : K) * h = h * (g : K) := (Iff.rfl)

theorem subgroupCentralizer_anti (G : Subgroup K) {S₁ S₂ : Set K} (h : S₁ ⊆ S₂) :
    subgroupCentralizer G S₂ ≤ subgroupCentralizer G S₁ :=
  fun _ hg x hx ↦ hg x (h hx)

/-- `C_G(G) = Z(G)` (``). -/
@[simp] theorem subgroupCentralizer_self_eq_center (G : Subgroup K) :
    subgroupCentralizer G (G : Set K) = Subgroup.center G := by
  ext g; rw [mem_subgroupCentralizer_iff, Subgroup.mem_center_iff]
  exact ⟨fun h x ↦ Subtype.ext (h x.1 x.2).symm,
    fun h x hx ↦ (congrArg Subtype.val (h ⟨x, hx⟩)).symm⟩

end SubgroupCentralizer

section CenterBalls

open scoped Matrix.Norms.Frobenius

/-- Achieved-minimum characterization of `Matrix.UnitaryGroup.centerBall K` when
`Subgroup.center K` is finite (``). -/
theorem mem_centerBall_iff_exists_isLeast {N : Type*} [Fintype N] [DecidableEq N]
    {K : Subgroup (Matrix.unitaryGroup N ℂ)} [Finite (Subgroup.center K)] {g : K} :
    g ∈ Matrix.UnitaryGroup.centerBall K ↔
      ∃ c₀ ∈ Subgroup.center K,
        IsLeast ((fun c : K ↦ ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ''
          (Subgroup.center K : Set K)) ‖(g : Matrix N N ℂ) - (c₀ : Matrix N N ℂ)‖ ∧
          ‖(g : Matrix N N ℂ) - (c₀ : Matrix N N ℂ)‖ < 1 / Real.sqrt 2 := by
  let D : Set ℝ :=
    (fun c : K ↦ ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) '' (Subgroup.center K : Set K)
  have hfin_D : D.Finite := (Set.toFinite (Subgroup.center K : Set K)).image _
  have hne_D : D.Nonempty := ⟨‖(g : Matrix N N ℂ) - 1‖, 1, Subgroup.one_mem _, rfl⟩
  have hbdd_D : BddBelow D := ⟨0, by rintro _ ⟨c, _, rfl⟩; positivity⟩
  obtain ⟨c₀, hc₀, hmin⟩ := hfin_D.isClosed.csInf_mem hne_D hbdd_D
  dsimp only at hmin
  have hleast : IsLeast D ‖(g : Matrix N N ℂ) - (c₀ : Matrix N N ℂ)‖ :=
    ⟨⟨c₀, hc₀, rfl⟩, fun y hy ↦ by rw [hmin]; exact csInf_le hbdd_D hy⟩
  rw [Matrix.UnitaryGroup.mem_centerBall_iff_sInf_lt]
  refine ⟨fun hlt ↦ ⟨c₀, hc₀, hleast, by rwa [hmin]⟩, ?_⟩
  rintro ⟨_, _, hleast₁, hlt₁⟩; rwa [hleast₁.csInf_eq]

/-- `SU(N)` embedded as the determinant-`1` subgroup of `Matrix.unitaryGroup N ℂ`. -/
def suUnitarySubgroup (N : Type*) [Fintype N] [DecidableEq N] :
    Subgroup (Matrix.unitaryGroup N ℂ) where
  carrier := {U : Matrix.unitaryGroup N ℂ | (U : Matrix N N ℂ).det = 1}
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    change ((A * B : Matrix.unitaryGroup N ℂ) : Matrix N N ℂ).det = 1
    rw [Submonoid.coe_mul, Matrix.det_mul, hA, hB, mul_one]
  inv_mem' {A} hA := by
    have hmul : (A : Matrix N N ℂ) * ((A⁻¹ : Matrix.unitaryGroup N ℂ) : Matrix N N ℂ) = 1 := by
      simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using
        congrArg (fun x : Matrix.unitaryGroup N ℂ ↦ (x : Matrix N N ℂ)) (mul_inv_cancel A)
    have hdet := congrArg Matrix.det hmul
    rwa [Matrix.det_mul, hA, one_mul, Matrix.det_one] at hdet

theorem suUnitarySubgroup_def (N : Type*) [Fintype N] [DecidableEq N] :
    (suUnitarySubgroup N : Set (Matrix.unitaryGroup N ℂ)) =
      {U : Matrix.unitaryGroup N ℂ | (U : Matrix N N ℂ).det = 1} := (rfl)

@[simp, grind =] theorem mem_suUnitarySubgroup_iff {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix.unitaryGroup N ℂ} :
    U ∈ suUnitarySubgroup N ↔ (U : Matrix N N ℂ).det = 1 := (Iff.rfl)

theorem mem_suUnitarySubgroup_iff_mem_specialUnitaryGroup {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix.unitaryGroup N ℂ} :
    U ∈ suUnitarySubgroup N ↔ (U : Matrix N N ℂ) ∈ Matrix.specialUnitaryGroup N ℂ := by
  rw [mem_suUnitarySubgroup_iff, Matrix.mem_specialUnitaryGroup_iff]
  exact ⟨fun h ↦ ⟨U.2, h⟩, fun h ↦ h.2⟩

/-- Continuous multiplicative equivalence between `Matrix.specialUnitaryGroup N ℂ` and
`suUnitarySubgroup N`. -/
def suToUnitarySubgroup (N : Type*) [Fintype N] [DecidableEq N] :
    Matrix.specialUnitaryGroup N ℂ ≃ₜ* suUnitarySubgroup N where
  toFun g := ⟨⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩,
    (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2⟩
  invFun u := ⟨u.1.1, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨u.1.2, u.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
  continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _

theorem suToUnitarySubgroup_def {N : Type*} [Fintype N] [DecidableEq N]
    (g : Matrix.specialUnitaryGroup N ℂ) :
    (((suToUnitarySubgroup N g : suUnitarySubgroup N) : Matrix.unitaryGroup N ℂ) :
      Matrix N N ℂ) = (g : Matrix N N ℂ) := (rfl)

@[simp, grind =] theorem coe_suToUnitarySubgroup {N : Type*} [Fintype N] [DecidableEq N]
    (g : Matrix.specialUnitaryGroup N ℂ) :
    (((suToUnitarySubgroup N g : suUnitarySubgroup N) : Matrix.unitaryGroup N ℂ) :
      Matrix N N ℂ) = (g : Matrix N N ℂ) := (rfl)

@[simp, grind =] theorem coe_suToUnitarySubgroup_symm {N : Type*} [Fintype N] [DecidableEq N]
    (u : suUnitarySubgroup N) :
    (((suToUnitarySubgroup N).symm u : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) =
      ((u : Matrix.unitaryGroup N ℂ) : Matrix N N ℂ) := (rfl)

@[simp] theorem suToUnitarySubgroup_mem_center_iff {N : Type*} [Fintype N] [DecidableEq N]
    {g : Matrix.specialUnitaryGroup N ℂ} :
    suToUnitarySubgroup N g ∈ Subgroup.center (suUnitarySubgroup N) ↔
      g ∈ Subgroup.center (Matrix.specialUnitaryGroup N ℂ) := by
  rw [Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  refine ⟨fun h x ↦ (suToUnitarySubgroup N).injective ?_, fun h u ↦ ?_⟩
  · rw [map_mul, map_mul, h (suToUnitarySubgroup N x)]
  · obtain ⟨x, rfl⟩ := (suToUnitarySubgroup N).surjective u; rw [← map_mul, ← map_mul, h x]

/-- Open Frobenius ball `{g ∈ SU(N) | ‖g - c‖_F < 1 / √2}` around `c ∈ SU(N)`. -/
def suCenterBallAt {N : Type*} [Fintype N] [DecidableEq N]
    (c : Matrix.specialUnitaryGroup N ℂ) : Set (Matrix.specialUnitaryGroup N ℂ) :=
  {g : Matrix.specialUnitaryGroup N ℂ | ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ < 1 / Real.sqrt 2}

theorem suCenterBallAt_def {N : Type*} [Fintype N] [DecidableEq N]
    (c : Matrix.specialUnitaryGroup N ℂ) :
    suCenterBallAt c =
      {g : Matrix.specialUnitaryGroup N ℂ |
        ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ < 1 / Real.sqrt 2} := (rfl)

@[simp, grind =] theorem mem_suCenterBallAt_iff {N : Type*} [Fintype N] [DecidableEq N]
    {c g : Matrix.specialUnitaryGroup N ℂ} :
    g ∈ suCenterBallAt c ↔ ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ < 1 / Real.sqrt 2 := (Iff.rfl)

/-- The Frobenius center ball `B_{SU(N)}` on `Matrix.specialUnitaryGroup N ℂ` (``). -/
def suCenterBall (N : Type*) [Fintype N] [DecidableEq N] :
    Set (Matrix.specialUnitaryGroup N ℂ) :=
  {g : Matrix.specialUnitaryGroup N ℂ |
    ∃ c ∈ Subgroup.center (Matrix.specialUnitaryGroup N ℂ),
      ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ < 1 / Real.sqrt 2}

theorem suCenterBall_def (N : Type*) [Fintype N] [DecidableEq N] :
    suCenterBall N =
      {g : Matrix.specialUnitaryGroup N ℂ |
        ∃ c ∈ Subgroup.center (Matrix.specialUnitaryGroup N ℂ),
          ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ < 1 / Real.sqrt 2} := (rfl)

@[simp, grind =] theorem mem_suCenterBall_iff {N : Type*} [Fintype N] [DecidableEq N]
    {g : Matrix.specialUnitaryGroup N ℂ} :
    g ∈ suCenterBall N ↔
      ∃ c ∈ Subgroup.center (Matrix.specialUnitaryGroup N ℂ),
        ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ < 1 / Real.sqrt 2 := (Iff.rfl)

section SuCenterBallAPI

section ImplicitN

variable {N : Type*} [Fintype N] [DecidableEq N]

theorem suToUnitarySubgroup_mem_centerBallAt_iff {c g : Matrix.specialUnitaryGroup N ℂ} :
    suToUnitarySubgroup N g ∈
        Matrix.UnitaryGroup.centerBallAt (suUnitarySubgroup N) (suToUnitarySubgroup N c) ↔
      g ∈ suCenterBallAt c := by simp

theorem suToUnitarySubgroup_mem_centerBall_iff {g : Matrix.specialUnitaryGroup N ℂ} :
    suToUnitarySubgroup N g ∈ Matrix.UnitaryGroup.centerBall (suUnitarySubgroup N) ↔
      g ∈ suCenterBall N := by
  rw [Matrix.UnitaryGroup.mem_centerBall_iff, mem_suCenterBall_iff]
  refine ⟨fun ⟨u, hu, hlt⟩ ↦ ?_, fun ⟨c, hc, hlt⟩ ↦
    ⟨suToUnitarySubgroup N c, suToUnitarySubgroup_mem_center_iff.mpr hc, hlt⟩⟩
  obtain ⟨c, rfl⟩ := (suToUnitarySubgroup N).surjective u
  exact ⟨c, suToUnitarySubgroup_mem_center_iff.mp hu, hlt⟩

/-- Infimum-distance characterization of `suCenterBall N` (``). -/
theorem mem_suCenterBall_iff_sInf_lt {g : Matrix.specialUnitaryGroup N ℂ} :
    g ∈ suCenterBall N ↔
      sInf ((fun c : Matrix.specialUnitaryGroup N ℂ ↦ ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ''
        (Subgroup.center (Matrix.specialUnitaryGroup N ℂ) :
          Set (Matrix.specialUnitaryGroup N ℂ))) < 1 / Real.sqrt 2 := by
  rw [← suToUnitarySubgroup_mem_centerBall_iff, Matrix.UnitaryGroup.mem_centerBall_iff_sInf_lt]
  have himg : ((fun c : suUnitarySubgroup N ↦
      ‖((suToUnitarySubgroup N g : suUnitarySubgroup N) : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ''
        (Subgroup.center (suUnitarySubgroup N) : Set (suUnitarySubgroup N))) =
      ((fun c : Matrix.specialUnitaryGroup N ℂ ↦ ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ''
        (Subgroup.center (Matrix.specialUnitaryGroup N ℂ) :
          Set (Matrix.specialUnitaryGroup N ℂ))) := by
    ext r; simp only [Set.mem_image]
    refine ⟨fun ⟨u, hu, hr⟩ ↦ ?_, fun ⟨c, hc, hr⟩ ↦
      ⟨suToUnitarySubgroup N c, suToUnitarySubgroup_mem_center_iff.mpr hc, hr⟩⟩
    obtain ⟨c, rfl⟩ := (suToUnitarySubgroup N).surjective u
    exact ⟨c, suToUnitarySubgroup_mem_center_iff.mp hu, hr⟩
  rw [himg]

theorem inv_mem_suCenterBall {g : Matrix.specialUnitaryGroup N ℂ} (hg : g ∈ suCenterBall N) :
    g⁻¹ ∈ suCenterBall N := by
  rw [← suToUnitarySubgroup_mem_centerBall_iff, map_inv]
  exact Matrix.UnitaryGroup.inv_mem_centerBall (suToUnitarySubgroup_mem_centerBall_iff.mpr hg)

theorem inv_mem_suCenterBall_iff {g : Matrix.specialUnitaryGroup N ℂ} :
    g⁻¹ ∈ suCenterBall N ↔ g ∈ suCenterBall N :=
  ⟨fun h ↦ by simpa only [inv_inv] using inv_mem_suCenterBall h, inv_mem_suCenterBall⟩

theorem conj_mem_suCenterBall {g : Matrix.specialUnitaryGroup N ℂ}
    (h : Matrix.specialUnitaryGroup N ℂ) (hg : g ∈ suCenterBall N) :
    h * g * h⁻¹ ∈ suCenterBall N := by
  rw [← suToUnitarySubgroup_mem_centerBall_iff, map_mul, map_mul, map_inv]
  exact Matrix.UnitaryGroup.conj_mem_centerBall (suToUnitarySubgroup N h)
    (suToUnitarySubgroup_mem_centerBall_iff.mpr hg)

theorem conj_mem_suCenterBall_iff {g h : Matrix.specialUnitaryGroup N ℂ} :
    h * g * h⁻¹ ∈ suCenterBall N ↔ g ∈ suCenterBall N :=
  ⟨fun hc ↦ by simpa [mul_assoc] using conj_mem_suCenterBall h⁻¹ hc, conj_mem_suCenterBall h⟩

theorem isOpen_suCenterBallAt (c : Matrix.specialUnitaryGroup N ℂ) :
    IsOpen (suCenterBallAt c) := by
  rw [suCenterBallAt_def]
  exact isOpen_lt ((continuous_subtype_val.sub continuous_const).norm) continuous_const

/-- For `K ≤ U(N)` and finite `H ≤ K`, `H ∩ centerBall K` is abelian (``). -/
theorem commute_inter_centerBall_of_finite (K : Subgroup (Matrix.unitaryGroup N ℂ))
    (H : Subgroup K) [Finite H] {g h : K}
    (hg : g ∈ (H : Set K) ∩ Matrix.UnitaryGroup.centerBall K)
    (hh : h ∈ (H : Set K) ∩ Matrix.UnitaryGroup.centerBall K) : Commute g h :=
  Matrix.UnitaryGroup.mul_comm_of_mem_subgroup_of_mem_centerBall hg.1 hh.1 hg.2 hh.2

/-- For finite `H ≤ SU(N)`, `H ∩ suCenterBall N` is abelian (``). -/
theorem commute_inter_suCenterBall_of_finite
    (H : Subgroup (Matrix.specialUnitaryGroup N ℂ)) [Finite H]
    {g h : Matrix.specialUnitaryGroup N ℂ}
    (hg : g ∈ (H : Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N)
    (hh : h ∈ (H : Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N) : Commute g h := by
  let e := (suToUnitarySubgroup N).toMulEquiv
  let H' : Subgroup (suUnitarySubgroup N) := H.map e.toMonoidHom
  have _ : Finite H' := Finite.of_surjective (fun x : H ↦ (⟨e x.1, x.1, x.2, rfl⟩ : H'))
    (fun ⟨_, x, hx, heq⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext heq⟩)
  have hc := commute_inter_centerBall_of_finite (suUnitarySubgroup N) H'
    ⟨⟨g, hg.1, rfl⟩, suToUnitarySubgroup_mem_centerBall_iff.mpr hg.2⟩
    ⟨⟨h, hh.1, rfl⟩, suToUnitarySubgroup_mem_centerBall_iff.mpr hh.2⟩
  have hmul : e (g * h) = e (h * g) := by rw [e.map_mul, e.map_mul]; exact hc.eq
  exact e.injective hmul

end ImplicitN

section ExplicitN

variable (N : Type*) [Fintype N] [DecidableEq N]

/-- Union-of-balls decomposition of `suCenterBall N` (``). -/
theorem suCenterBall_eq_biUnion :
    suCenterBall N =
      ⋃ c ∈ Subgroup.center (Matrix.specialUnitaryGroup N ℂ), suCenterBallAt c := by ext g; simp

theorem one_mem_suCenterBall :
    (1 : Matrix.specialUnitaryGroup N ℂ) ∈ suCenterBall N := by
  rw [← suToUnitarySubgroup_mem_centerBall_iff, map_one]
  exact Matrix.UnitaryGroup.one_mem_centerBall (suUnitarySubgroup N)

theorem subset_center_suCenterBall :
    (Subgroup.center (Matrix.specialUnitaryGroup N ℂ) : Set (Matrix.specialUnitaryGroup N ℂ)) ⊆
      suCenterBall N :=
  fun c hc ↦ mem_suCenterBall_iff.mpr ⟨c, hc, by rw [sub_self, norm_zero]; positivity⟩

theorem isOpen_suCenterBall : IsOpen (suCenterBall N) := by
  rw [suCenterBall_eq_biUnion]; exact isOpen_biUnion fun c _ ↦ isOpen_suCenterBallAt c

theorem suCenterBall_mem_nhds_one :
    suCenterBall N ∈ 𝓝 (1 : Matrix.specialUnitaryGroup N ℂ) :=
  (isOpen_suCenterBall N).mem_nhds (one_mem_suCenterBall N)

end ExplicitN

end SuCenterBallAPI

end CenterBalls

/-! ### 4. Projections `x(g), y(g)` and auxiliary subspace `𝔞(H)` -/

section AuxSubspaceHelpers

open LieAlgebra.Unitary

attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : Type*} [Fintype N] [DecidableEq N]

private lemma inv_coe_eq_conjTranspose (g : Matrix.specialUnitaryGroup N ℂ) :
    ((g⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) = (g : Matrix N N ℂ)ᴴ := rfl

private lemma half_sub_inv_mem_u (g : Matrix.specialUnitaryGroup N ℂ) :
    (1 / 2 : ℂ) • ((g : Matrix N N ℂ) - (↑g⁻¹ : Matrix N N ℂ)) ∈ u N := by
  rw [mem_u, inv_coe_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose]
  have hs : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hs, ← smul_neg, neg_sub]

private lemma twoI_inv_add_inv_mem_u (g : Matrix.specialUnitaryGroup N ℂ) :
    (1 / (2 * Complex.I)) • ((g : Matrix N N ℂ) + (↑g⁻¹ : Matrix N N ℂ)) ∈ u N := by
  rw [mem_u, inv_coe_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm ((g : Matrix N N ℂ)ᴴ)]
  have hs : star (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by simp [Complex.conj_I]
  rw [hs, neg_smul]

private lemma su_conj_eq_iff_commute (g : Matrix.specialUnitaryGroup N ℂ) (A : Matrix N N ℂ) :
    (g : Matrix N N ℂ) * A * (↑g⁻¹ : Matrix N N ℂ) = A ↔ Commute (g : Matrix N N ℂ) A := by
  have hm1 : (g : Matrix N N ℂ) * (↑g⁻¹ : Matrix N N ℂ) = 1 := by
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using
      congrArg (fun x : Matrix.specialUnitaryGroup N ℂ ↦ (x : Matrix N N ℂ)) (mul_inv_cancel g)
  have hm2 : (↑g⁻¹ : Matrix N N ℂ) * (g : Matrix N N ℂ) = 1 := by
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using
      congrArg (fun x : Matrix.specialUnitaryGroup N ℂ ↦ (x : Matrix N N ℂ)) (inv_mul_cancel g)
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.eq, Matrix.mul_assoc, hm1, Matrix.mul_one]⟩
  calc (g : Matrix N N ℂ) * A
      = ((g : Matrix N N ℂ) * A * (↑g⁻¹ : Matrix N N ℂ)) * (g : Matrix N N ℂ) := by
        rw [Matrix.mul_assoc _ (↑g⁻¹ : Matrix N N ℂ), hm2, Matrix.mul_one]
    _ = A * (g : Matrix N N ℂ) := by rw [h]

private lemma tracelessProj_conj (h : Matrix.specialUnitaryGroup N ℂ) (A : Matrix N N ℂ) :
    tracelessProj ((h : Matrix N N ℂ) * A * (↑h⁻¹ : Matrix N N ℂ)) =
      (h : Matrix N N ℂ) * tracelessProj A * (↑h⁻¹ : Matrix N N ℂ) := by
  have hm1 : (↑h⁻¹ : Matrix N N ℂ) * (h : Matrix N N ℂ) = 1 := by
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using
      congrArg (fun x : Matrix.specialUnitaryGroup N ℂ ↦ (x : Matrix N N ℂ)) (inv_mul_cancel h)
  have hm2 : (h : Matrix N N ℂ) * (↑h⁻¹ : Matrix N N ℂ) = 1 := by
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using
      congrArg (fun x : Matrix.specialUnitaryGroup N ℂ ↦ (x : Matrix N N ℂ)) (mul_inv_cancel h)
  have htr : Matrix.trace ((h : Matrix N N ℂ) * A * (↑h⁻¹ : Matrix N N ℂ)) = Matrix.trace A := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hm1, Matrix.one_mul]
  rw [tracelessProj_def, tracelessProj_def, htr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hm2]

private lemma commute_tracelessProj_of_commute {A B : Matrix N N ℂ} (h : Commute A B) :
    Commute (tracelessProj A) (tracelessProj B) := by
  rw [tracelessProj_def, tracelessProj_def]
  exact (h.sub_right (Commute.one_right A |>.smul_right _)).sub_left
    ((Commute.one_left B |>.smul_left _).sub_right
      ((Commute.one_left (1 : Matrix N N ℂ)).smul_left _ |>.smul_right _))

private lemma commute_linComb_of_commute_su {g h : Matrix.specialUnitaryGroup N ℂ}
    (hc : Commute g h) (a₁ b₁ a₂ b₂ : ℂ) :
    Commute (tracelessProj (a₁ • (g : Matrix N N ℂ) + b₁ • (↑g⁻¹ : Matrix N N ℂ)))
      (tracelessProj (a₂ • (h : Matrix N N ℂ) + b₂ • (↑h⁻¹ : Matrix N N ℂ))) := by
  have toM {u v : Matrix.specialUnitaryGroup N ℂ} (huv : Commute u v) :
      Commute (u : Matrix N N ℂ) (v : Matrix N N ℂ) :=
    congrArg (fun x : Matrix.specialUnitaryGroup N ℂ ↦ (x : Matrix N N ℂ)) huv.eq
  exact commute_tracelessProj_of_commute
    ((((toM hc).smul_left a₁ |>.smul_right a₂).add_right
      ((toM hc.inv_right).smul_left a₁ |>.smul_right b₂)).add_left
      (((toM hc.inv_left).smul_left b₁ |>.smul_right a₂).add_right
        ((toM hc.inv_left.inv_right).smul_left b₁ |>.smul_right b₂)))

end AuxSubspaceHelpers

section AuxSubspace

open LieAlgebra.Unitary Matrix.SpecialUnitaryGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
open scoped Matrix.SpecialUnitaryGroup

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Skew-Hermitian traceless projection `x(g) = (g - g⁻¹)/2 - (tr((g - g⁻¹)/2)/d) • 1`
(``). -/
def suProjX (g : Matrix.specialUnitaryGroup N ℂ) : su N :=
  ⟨tracelessProj ((1 / 2 : ℂ) • ((g : Matrix N N ℂ) - (↑g⁻¹ : Matrix N N ℂ))),
    tracelessProj_mem_su (half_sub_inv_mem_u g)⟩

theorem suProjX_def (g : Matrix.specialUnitaryGroup N ℂ) :
    (suProjX g : Matrix N N ℂ) =
      tracelessProj ((1 / 2 : ℂ) • ((g : Matrix N N ℂ) - (↑g⁻¹ : Matrix N N ℂ))) := (rfl)

@[simp, grind =] theorem coe_suProjX (g : Matrix.specialUnitaryGroup N ℂ) :
    (suProjX g : Matrix N N ℂ) =
      (1 / 2 : ℂ) • ((g : Matrix N N ℂ) - (↑g⁻¹ : Matrix N N ℂ)) -
        (Matrix.trace ((1 / 2 : ℂ) • ((g : Matrix N N ℂ) - (↑g⁻¹ : Matrix N N ℂ))) /
          (Fintype.card N : ℂ)) • (1 : Matrix N N ℂ) := by rw [suProjX_def, tracelessProj_def]

/-- Skew-Hermitian traceless projection `y(g) = (g + g⁻¹)/(2i) - (tr((g + g⁻¹)/(2i))/d) • 1`
(``). -/
def suProjY (g : Matrix.specialUnitaryGroup N ℂ) : su N :=
  ⟨tracelessProj ((1 / (2 * Complex.I)) • ((g : Matrix N N ℂ) + (↑g⁻¹ : Matrix N N ℂ))),
    tracelessProj_mem_su (twoI_inv_add_inv_mem_u g)⟩

theorem suProjY_def (g : Matrix.specialUnitaryGroup N ℂ) :
    (suProjY g : Matrix N N ℂ) =
      tracelessProj ((1 / (2 * Complex.I)) • ((g : Matrix N N ℂ) + (↑g⁻¹ : Matrix N N ℂ))) := (rfl)

@[simp, grind =] theorem coe_suProjY (g : Matrix.specialUnitaryGroup N ℂ) :
    (suProjY g : Matrix N N ℂ) =
      (1 / (2 * Complex.I)) • ((g : Matrix N N ℂ) + (↑g⁻¹ : Matrix N N ℂ)) -
        (Matrix.trace ((1 / (2 * Complex.I)) • ((g : Matrix N N ℂ) + (↑g⁻¹ : Matrix N N ℂ))) /
          (Fintype.card N : ℂ)) • (1 : Matrix N N ℂ) := by rw [suProjY_def, tracelessProj_def]

/-- Reconstruction identity `g = x(g) + i y(g) + (tr(g) / d) • 1` for `g ∈ SU(N)` (Eq. `(2)`). -/
theorem matrix_eq_suProjX_add_I_smul_suProjY_add_trace (g : Matrix.specialUnitaryGroup N ℂ) :
    (suProjX g : Matrix N N ℂ) + Complex.I • (suProjY g : Matrix N N ℂ) +
        (Matrix.trace (g : Matrix N N ℂ) / (Fintype.card N : ℂ)) • (1 : Matrix N N ℂ) =
      (g : Matrix N N ℂ) := by
  have hI : Complex.I * (1 / (2 * Complex.I)) = (1 / 2 : ℂ) := by
    have hne : Complex.I ≠ 0 := Complex.I_ne_zero; field_simp
  have hsum : (1 / 2 : ℂ) • ((g : Matrix N N ℂ) - (↑g⁻¹ : Matrix N N ℂ)) +
      Complex.I • ((1 / (2 * Complex.I)) • ((g : Matrix N N ℂ) + (↑g⁻¹ : Matrix N N ℂ))) =
      (g : Matrix N N ℂ) := by
    rw [smul_smul, hI, ← smul_add, sub_add_add_cancel, ← two_smul ℂ (g : Matrix N N ℂ), smul_smul]
    norm_num
  rw [suProjX_def, suProjY_def, ← tracelessProj_smul, ← tracelessProj_add, hsum,
    tracelessProj_add_scalar]

/-- Conjugation equivariance `x(h g h⁻¹) = h x(g) h⁻¹` (``). -/
theorem coe_suProjX_conj (h g : Matrix.specialUnitaryGroup N ℂ) :
    (suProjX (h * g * h⁻¹) : Matrix N N ℂ) =
      (h : Matrix N N ℂ) * (suProjX g : Matrix N N ℂ) * (↑h⁻¹ : Matrix N N ℂ) := by
  have hinv : ((h * g * h⁻¹)⁻¹ : Matrix.specialUnitaryGroup N ℂ) = h * g⁻¹ * h⁻¹ := by group
  have harg : (1 / 2 : ℂ) •
      (((h * g * h⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) -
        (((h * g * h⁻¹)⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ)) =
      (h : Matrix N N ℂ) * ((1 / 2 : ℂ) • ((g : Matrix N N ℂ) - (↑g⁻¹ : Matrix N N ℂ))) *
        (↑h⁻¹ : Matrix N N ℂ) := by
    rw [hinv]; simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [suProjX_def, suProjX_def, harg, tracelessProj_conj]

/-- Conjugation equivariance `y(h g h⁻¹) = h y(g) h⁻¹` (``). -/
theorem coe_suProjY_conj (h g : Matrix.specialUnitaryGroup N ℂ) :
    (suProjY (h * g * h⁻¹) : Matrix N N ℂ) =
      (h : Matrix N N ℂ) * (suProjY g : Matrix N N ℂ) * (↑h⁻¹ : Matrix N N ℂ) := by
  have hinv : ((h * g * h⁻¹)⁻¹ : Matrix.specialUnitaryGroup N ℂ) = h * g⁻¹ * h⁻¹ := by group
  have harg : (1 / (2 * Complex.I)) •
      (((h * g * h⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) +
        (((h * g * h⁻¹)⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ)) =
      (h : Matrix N N ℂ) *
        ((1 / (2 * Complex.I)) • ((g : Matrix N N ℂ) + (↑g⁻¹ : Matrix N N ℂ))) *
        (↑h⁻¹ : Matrix N N ℂ) := by
    rw [hinv]; simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [suProjY_def, suProjY_def, harg, tracelessProj_conj]

/-- Adjoint equivariance `Ad_h (x(g)) = x(h g h⁻¹)` on `LeftInvariantDerivation` of `SU(N)`. -/
theorem Ad_suEquivLeftInvariantDerivation_suProjX (h g : Matrix.specialUnitaryGroup N ℂ) :
    TauCeti.Lie.Ad
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) h
        (suEquivLeftInvariantDerivation N (suProjX g)) =
      suEquivLeftInvariantDerivation N (suProjX (h * g * h⁻¹)) := by
  rw [Ad_suEquivLeftInvariantDerivation]; congr 1; exact Subtype.ext (coe_suProjX_conj h g).symm

/-- Adjoint equivariance `Ad_h (y(g)) = y(h g h⁻¹)` on `LeftInvariantDerivation` of `SU(N)`. -/
theorem Ad_suEquivLeftInvariantDerivation_suProjY (h g : Matrix.specialUnitaryGroup N ℂ) :
    TauCeti.Lie.Ad
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) h
        (suEquivLeftInvariantDerivation N (suProjY g)) =
      suEquivLeftInvariantDerivation N (suProjY (h * g * h⁻¹)) := by
  rw [Ad_suEquivLeftInvariantDerivation]; congr 1; exact Subtype.ext (coe_suProjY_conj h g).symm

/-- If `x(g) = 0` and `y(g) = 0`, then `g` lies in `Subgroup.center (SU(N))`. -/
theorem mem_center_of_suProjX_eq_zero_of_suProjY_eq_zero {g : Matrix.specialUnitaryGroup N ℂ}
    (hx : suProjX g = 0) (hy : suProjY g = 0) :
    g ∈ Subgroup.center (Matrix.specialUnitaryGroup N ℂ) := by
  have hg : (g : Matrix N N ℂ) =
      (Matrix.trace (g : Matrix N N ℂ) / (Fintype.card N : ℂ)) • (1 : Matrix N N ℂ) := by
    have hrec := matrix_eq_suProjX_add_I_smul_suProjY_add_trace g
    rw [hx, hy] at hrec; simpa using hrec.symm
  rw [Subgroup.mem_center_iff]; intro k; ext i j
  have hcomm : (k : Matrix N N ℂ) * (g : Matrix N N ℂ) =
      (g : Matrix N N ℂ) * (k : Matrix N N ℂ) := by
    rw [hg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  exact congrFun (congrFun hcomm i) j

/-- Auxiliary real subspace `𝔞(H) = span_ℝ {x(g), y(g) | g ∈ H ∩ B_{SU(N)}}` (``). -/
def auxSubspace (H : Subgroup (Matrix.specialUnitaryGroup N ℂ)) : Submodule ℝ (su N) :=
  Submodule.span ℝ
    ({suProjX g | g ∈ (H : Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N} ∪
      {suProjY g | g ∈ (H : Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N})

theorem auxSubspace_def (H : Subgroup (Matrix.specialUnitaryGroup N ℂ)) :
    auxSubspace H = Submodule.span ℝ
      ({suProjX g | g ∈ (H : Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N} ∪
        {suProjY g | g ∈ (H : Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N}) := (rfl)

theorem suProjX_mem_auxSubspace {H : Subgroup (Matrix.specialUnitaryGroup N ℂ)}
    {g : Matrix.specialUnitaryGroup N ℂ}
    (hg : g ∈ (H : Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N) :
    suProjX g ∈ auxSubspace H := by
  rw [auxSubspace_def]; exact Submodule.subset_span (Or.inl ⟨g, hg, rfl⟩)

theorem suProjY_mem_auxSubspace {H : Subgroup (Matrix.specialUnitaryGroup N ℂ)}
    {g : Matrix.specialUnitaryGroup N ℂ}
    (hg : g ∈ (H : Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N) :
    suProjY g ∈ auxSubspace H := by
  rw [auxSubspace_def]; exact Submodule.subset_span (Or.inr ⟨g, hg, rfl⟩)

/-- If `auxSubspace H = ⊥`, then `H ∩ suCenterBall N ⊆ Subgroup.center (SU(N))`. -/
theorem inter_suCenterBall_subset_center_of_auxSubspace_eq_bot
    {H : Subgroup (Matrix.specialUnitaryGroup N ℂ)} (hbot : auxSubspace H = ⊥) :
    (H : Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N ⊆
      (Subgroup.center (Matrix.specialUnitaryGroup N ℂ) :
        Set (Matrix.specialUnitaryGroup N ℂ)) := fun _ hg ↦
  mem_center_of_suProjX_eq_zero_of_suProjY_eq_zero
    ((Submodule.mem_bot ℝ).mp (hbot ▸ suProjX_mem_auxSubspace hg))
    ((Submodule.mem_bot ℝ).mp (hbot ▸ suProjY_mem_auxSubspace hg))

/-- Conjugation by any `h ∈ H` preserves `auxSubspace H`. -/
theorem conj_mem_auxSubspace {H : Subgroup (Matrix.specialUnitaryGroup N ℂ)}
    {h : Matrix.specialUnitaryGroup N ℂ} (hh : h ∈ H) {X : su N} (hX : X ∈ auxSubspace H) :
    (⟨(h : Matrix N N ℂ) * (X : Matrix N N ℂ) * (↑h⁻¹ : Matrix N N ℂ),
      specialUnitaryGroup_conj_mem_su N h X.2⟩ : su N) ∈ auxSubspace H := by
  let conjMap : su N →ₗ[ℝ] su N :=
    { toFun := fun Y ↦ ⟨(h : Matrix N N ℂ) * (Y : Matrix N N ℂ) * (↑h⁻¹ : Matrix N N ℂ),
        specialUnitaryGroup_conj_mem_su N h Y.2⟩
      map_add' := fun A B ↦ Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun r A ↦ Subtype.ext (by
        change (h : Matrix N N ℂ) * (r • (A : Matrix N N ℂ)) * _ =
          r • ((h : Matrix N N ℂ) * (A : Matrix N N ℂ) * _)
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]) }
  change conjMap X ∈ auxSubspace H; rw [auxSubspace_def] at hX
  induction hX using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
    · have hm : h * g * h⁻¹ ∈ (H : Set _) ∩ suCenterBall N :=
        ⟨H.mul_mem (H.mul_mem hh hg.1) (H.inv_mem hh), conj_mem_suCenterBall h hg.2⟩
      have heq : conjMap (suProjX g) = suProjX (h * g * h⁻¹) :=
        Subtype.ext (coe_suProjX_conj h g).symm
      exact heq ▸ suProjX_mem_auxSubspace hm
    · have hm : h * g * h⁻¹ ∈ (H : Set _) ∩ suCenterBall N :=
        ⟨H.mul_mem (H.mul_mem hh hg.1) (H.inv_mem hh), conj_mem_suCenterBall h hg.2⟩
      have heq : conjMap (suProjY g) = suProjY (h * g * h⁻¹) :=
        Subtype.ext (coe_suProjY_conj h g).symm
      exact heq ▸ suProjY_mem_auxSubspace hm
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact (auxSubspace H).add_mem ha hb
  | smul r _ _ ha => rw [map_smul]; exact (auxSubspace H).smul_mem r ha

/-- When `H ≤ SU(N)` is finite, `auxSubspace H` has vanishing Lie bracket (``). -/
theorem lie_eq_zero_of_mem_auxSubspace {H : Subgroup (Matrix.specialUnitaryGroup N ℂ)} [Finite H]
    {X Y : su N} (hX : X ∈ auxSubspace H) (hY : Y ∈ auxSubspace H) : ⁅X, Y⁆ = 0 := by
  have hlin {g : Matrix.specialUnitaryGroup N ℂ} :
      (∃ a b : ℂ, (suProjX g : Matrix N N ℂ) =
        tracelessProj (a • (g : Matrix N N ℂ) + b • (↑g⁻¹ : Matrix N N ℂ))) ∧
      (∃ a b : ℂ, (suProjY g : Matrix N N ℂ) =
        tracelessProj (a • (g : Matrix N N ℂ) + b • (↑g⁻¹ : Matrix N N ℂ))) :=
    ⟨⟨1 / 2, -(1 / 2), by rw [suProjX_def, smul_sub, neg_smul, sub_eq_add_neg]⟩,
     ⟨1 / (2 * Complex.I), 1 / (2 * Complex.I), by rw [suProjY_def, smul_add]⟩⟩
  have hgen : ∀ X₀ ∈ ({suProjX g | g ∈ (H : Set _) ∩ suCenterBall N} ∪
        {suProjY g | g ∈ (H : Set _) ∩ suCenterBall N}),
      ∀ Y₀ ∈ ({suProjX g | g ∈ (H : Set _) ∩ suCenterBall N} ∪
        {suProjY g | g ∈ (H : Set _) ∩ suCenterBall N}), ⁅X₀, Y₀⁆ = 0 := by
    intro X₀ hX₀ Y₀ hY₀
    have hXf : ∃ g ∈ (H : Set _) ∩ suCenterBall N, ∃ a b : ℂ, (X₀ : Matrix N N ℂ) =
        tracelessProj (a • (g : Matrix N N ℂ) + b • (↑g⁻¹ : Matrix N N ℂ)) := by
      rcases hX₀ with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
      · exact ⟨g, hg, hlin.1⟩
      · exact ⟨g, hg, hlin.2⟩
    have hYf : ∃ h ∈ (H : Set _) ∩ suCenterBall N, ∃ a b : ℂ, (Y₀ : Matrix N N ℂ) =
        tracelessProj (a • (h : Matrix N N ℂ) + b • (↑h⁻¹ : Matrix N N ℂ)) := by
      rcases hY₀ with ⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩
      · exact ⟨h, hh, hlin.1⟩
      · exact ⟨h, hh, hlin.2⟩
    obtain ⟨g, hg, a₁, b₁, hX_eq⟩ := hXf; obtain ⟨h, hh, a₂, b₂, hY_eq⟩ := hYf
    apply Subtype.ext
    change (X₀ : Matrix N N ℂ) * (Y₀ : Matrix N N ℂ) -
      (Y₀ : Matrix N N ℂ) * (X₀ : Matrix N N ℂ) = 0
    rw [hX_eq, hY_eq]
    exact sub_eq_zero.mpr
      (commute_linComb_of_commute_su (commute_inter_suCenterBall_of_finite H hg hh) a₁ b₁ a₂ b₂).eq
  rw [auxSubspace_def] at hX hY
  induction hX using Submodule.span_induction with
  | mem x hx =>
    induction hY using Submodule.span_induction with
    | mem y hy => exact hgen x hx y hy
    | zero => exact lie_zero x
    | add _ _ _ _ ha hb => rw [lie_add, ha, hb, add_zero]
    | smul _ _ _ ha => rw [lie_smul, ha, smul_zero]
  | zero => exact zero_lie Y
  | add _ _ _ _ ha hb => rw [add_lie, ha, hb, add_zero]
  | smul _ _ _ ha => rw [smul_lie, ha, smul_zero]

/-- For finite `H ≤ SU(N)`, `auxSubspace H` as an abelian Lie subalgebra of `su N`
(``). -/
def auxLieSubalgebra (H : Subgroup (Matrix.specialUnitaryGroup N ℂ)) [Finite H] :
    LieSubalgebra ℝ (su N) where
  toSubmodule := auxSubspace H
  lie_mem' hx hy := by rw [lie_eq_zero_of_mem_auxSubspace hx hy]; exact (auxSubspace H).zero_mem

theorem auxLieSubalgebra_def (H : Subgroup (Matrix.specialUnitaryGroup N ℂ)) [Finite H] :
    (auxLieSubalgebra H).toSubmodule = auxSubspace H := (rfl)

@[simp] theorem auxLieSubalgebra_toSubmodule (H : Subgroup (Matrix.specialUnitaryGroup N ℂ))
    [Finite H] : (auxLieSubalgebra H).toSubmodule = auxSubspace H := (rfl)

@[simp, grind =] theorem mem_auxLieSubalgebra_iff {H : Subgroup (Matrix.specialUnitaryGroup N ℂ)}
    [Finite H] {X : su N} : X ∈ auxLieSubalgebra H ↔ X ∈ auxSubspace H := (Iff.rfl)

/-- For finite `H ≤ SU(N)`, `auxLieSubalgebra H` is an abelian Lie algebra. -/
instance instIsLieAbelianAuxLieSubalgebra (H : Subgroup (Matrix.specialUnitaryGroup N ℂ))
    [Finite H] : IsLieAbelian (auxLieSubalgebra H) :=
  ⟨fun x y ↦ Subtype.ext (lie_eq_zero_of_mem_auxSubspace x.2 y.2)⟩

end AuxSubspace

/-! ### 5. `Ad_H`-invariant subspaces, `GroupAlgebraCommute`, and finite-subgroup commutation -/

section InvariantSubspaceAndCommute

open TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section GeneralLieGroup

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {K : Type*} [TopologicalSpace K] [ChartedSpace M K] [Group K] [LieGroup I ∞ K]

/-- On a compact smooth finite-dimensional real Lie group `K`, if `C_{gl(k)}(Ad_H) =
C_{gl(k)}(ad_𝔤)`, then any `Ad_H`-invariant subspace `W ≤ Lie(K)` satisfies `[𝔤, W] ⊆ W`
(``). -/
theorem lie_mem_of_adGroupCentralizer_eq_adCommutant [CompactSpace K]
    {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I K)} {H : Subgroup K}
    (hcent : adGroupCentralizer (I := I) (H : Set K) =
      LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) (𝔤 : Set _))
    {W : Submodule ℝ (LeftInvariantDerivation I K)}
    (hW : ∀ h ∈ H, ∀ w ∈ W, Ad (I := I) h w ∈ W) :
    ∀ x ∈ 𝔤, ∀ w ∈ W, ⁅x, w⁆ ∈ W := by
  let _ : T2Space K := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I K) :=
    finiteDimensional_leftInvariantDerivation ContMDiffMul.boundarylessManifold.isInteriorPoint
  obtain ⟨B, hsymm, hpos, hinv⟩ := exists_isSymm_bilinForm_Ad_invariant (I := I) (G := K)
  have hdisj : Disjoint W (B.orthogonal W) := by
    rw [Submodule.disjoint_def]; intro v hvW hvWO; by_contra hv0
    exact (hpos v hv0).ne' ((LinearMap.BilinForm.mem_orthogonal_iff.mp hvWO) v hvW)
  have hcompl : IsCompl W (B.orthogonal W) :=
    (B.isCompl_orthogonal_iff_disjoint hsymm.isRefl).mpr hdisj
  have hWO_inv : ∀ h ∈ H, ∀ u ∈ B.orthogonal W, Ad (I := I) h u ∈ B.orthogonal W := by
    intro h hh u hu; rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro w hw
    have hwinv : Ad (I := I) h⁻¹ w ∈ W := hW h⁻¹ (H.inv_mem hh) w hw
    have hw_eq : Ad (I := I) h (Ad (I := I) h⁻¹ w) = w := by
      calc Ad (I := I) h (Ad (I := I) h⁻¹ w)
          = ((Ad (I := I) h).toLinearEquiv.toLinearMap *
              (Ad (I := I) h⁻¹).toLinearEquiv.toLinearMap) w := rfl
        _ = (1 : Module.End ℝ _) w := by rw [← Ad_linearMap_mul, mul_inv_cancel, Ad_linearMap_one]
        _ = w := rfl
    have hB_eq : B (Ad (I := I) h (Ad (I := I) h⁻¹ w)) (Ad (I := I) h u) =
        B (Ad (I := I) h⁻¹ w) u := by simpa using hinv.apply h (Ad (I := I) h⁻¹ w) u
    rw [← hw_eq, hB_eq]; exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hu) _ hwinv
  let P : Module.End ℝ (LeftInvariantDerivation I K) :=
    W.subtype.comp (W.projectionOnto (B.orthogonal W) hcompl)
  have hP_left : ∀ w ∈ W, P w = w := fun w hw ↦
    congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left hcompl hw)
  have hP_right : ∀ u ∈ B.orthogonal W, P u = 0 := fun u hu ↦ by
    change ((W.projectionOnto (B.orthogonal W) hcompl u : W) : LeftInvariantDerivation I K) = 0
    rw [(Submodule.projectionOnto_apply_eq_zero_iff hcompl).mpr hu, Submodule.coe_zero]
  have hP_cent : P ∈ adGroupCentralizer (I := I) (H : Set K) := by
    rw [mem_adGroupCentralizer_iff_apply]; intro h hh z
    have htop : z ∈ W ⊔ B.orthogonal W := hcompl.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp htop
    calc P (Ad (I := I) h (w + u))
        = P (Ad (I := I) h w) + P (Ad (I := I) h u) := by rw [map_add, map_add]
      _ = Ad (I := I) h w := by
          rw [hP_left _ (hW h hh w hw), hP_right _ (hWO_inv h hh u hu), add_zero]
      _ = Ad (I := I) h (P (w + u)) := by rw [map_add P, hP_left w hw, hP_right u hu, add_zero]
  have hP_ad : P ∈ LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) (𝔤 : Set _) :=
    hcent ▸ hP_cent
  rw [LieAlgebra.mem_adCommutant_iff_commute] at hP_ad
  intro x hx w hw
  have hcomm := LinearMap.congr_fun (hP_ad x hx).eq w
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LieAlgebra.ad_apply] at hcomm
  rw [hP_left w hw] at hcomm; rw [← hcomm]
  exact (W.projectionOnto (B.orthogonal W) hcompl ⁅x, w⁆).2

/-- Group–Lie-algebra commutation: `∀ g ∈ A, ∀ x ∈ X, Ad g x = x`. -/
def GroupAlgebraCommute (A : Set K) (X : Set (LeftInvariantDerivation I K)) : Prop :=
  ∀ g ∈ A, ∀ x ∈ X, Ad (I := I) g x = x

theorem groupAlgebraCommute_def (A : Set K) (X : Set (LeftInvariantDerivation I K)) :
    GroupAlgebraCommute (I := I) A X = ∀ g ∈ A, ∀ x ∈ X, Ad (I := I) g x = x := (rfl)

@[simp, grind =] theorem groupAlgebraCommute_iff {A : Set K}
    {X : Set (LeftInvariantDerivation I K)} :
    GroupAlgebraCommute (I := I) A X ↔ ∀ g ∈ A, ∀ x ∈ X, Ad (I := I) g x = x := (Iff.rfl)

theorem GroupAlgebraCommute.mono {A₁ A₂ : Set K} {X₁ X₂ : Set (LeftInvariantDerivation I K)}
    (hA : A₁ ⊆ A₂) (hX : X₁ ⊆ X₂) (h : GroupAlgebraCommute (I := I) A₂ X₂) :
    GroupAlgebraCommute (I := I) A₁ X₁ :=
  fun g hg x hx ↦ h g (hA hg) x (hX hx)

theorem groupAlgebraCommute_lieSpan_iff (A : Set K)
    (X : Set (LeftInvariantDerivation I K)) :
    GroupAlgebraCommute (I := I) A
        (LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation I K) X : Set _) ↔
      GroupAlgebraCommute (I := I) A X := by
  refine ⟨GroupAlgebraCommute.mono Subset.rfl LieSubalgebra.subset_lieSpan, fun h g hg x hx ↦ ?_⟩
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem y hy => exact h g hg y hy
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, ha, hb]
  | smul _ _ _ ha => rw [map_smul, ha]
  | lie _ _ _ _ ha hb => rw [LieEquiv.map_lie, ha, hb]

/-- `A ⊆ K` and `𝔤 ≤ Lie(K)` commute via `Ad` iff every `a ∈ A` commutes with
`𝔤.integralLeafSubgroup`. -/
theorem groupAlgebraCommute_iff_forall_commute_integralLeafSubgroup
    (A : Set K) (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I K)) :
    GroupAlgebraCommute (I := I) A (𝔤 : Set _) ↔
      ∀ a ∈ A, ∀ g ∈ 𝔤.integralLeafSubgroup (I := I), Commute a g := by
  let _ : T2Space K := I.t2Space_of_lieGroup ∞
  refine ⟨fun h a ha g hg ↦ ?_, fun h a ha x hx ↦ ?_⟩
  · rw [LieSubalgebra.integralLeafSubgroup_eq_closure_lieExp] at hg
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      have hconj : a * lieExp (I := I) x * a⁻¹ = lieExp (I := I) x := by
        rw [conj_lieExp (I := I), h a ha x hx]
      change a * lieExp (I := I) x = lieExp (I := I) x * a
      calc a * lieExp (I := I) x
          = (a * lieExp (I := I) x * a⁻¹) * a := by rw [mul_assoc _ a⁻¹, inv_mul_cancel, mul_one]
        _ = lieExp (I := I) x * a := by rw [hconj]
    | one => exact Commute.one_right a
    | mul _ _ _ _ hu hv => exact hu.mul_right hv
    | inv _ _ hu => exact hu.inv_right
  · apply oneParameterSubgroup_injective (I := I) (G := K)
    apply ContinuousMonoidHom.ext; intro t
    obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective t
    rw [oneParameterSubgroup_apply, oneParameterSubgroup_apply]
    have hs : t • Ad (I := I) a x = Ad (I := I) a (t • x) := (map_smul _ t x).symm
    rw [hs, ← conj_lieExp]
    have hc := h a ha _ (LieSubalgebra.lieExp_mem_integralLeafSubgroup (𝔤.smul_mem t hx))
    rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]

private lemma subgroup_eq_top_of_mem_nhds_one {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [ConnectedSpace G] {Z : Subgroup G} (hZ : (Z : Set G) ∈ 𝓝 (1 : G)) :
    Z = ⊤ :=
  eq_top_iff.mpr ((Subgroup.connectedComponentOfOne_eq_top (G := G)).symm.trans_le
    (Subgroup.connectedComponentOfOne_le_of_mem_nhds_one hZ))

end GeneralLieGroup

section SpecialUnitaryFinite

open LieAlgebra.Unitary Matrix.SpecialUnitaryGroup

open scoped Matrix.SpecialUnitaryGroup

/-- Matrix-commutation characterization of `GroupAlgebraCommute` on `SU(N)`. -/
theorem groupAlgebraCommute_su_iff {N : Type*} [Fintype N] [DecidableEq N]
    (A : Set (Matrix.specialUnitaryGroup N ℂ)) (X : Set (su N)) :
    GroupAlgebraCommute
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) A
        (suEquivLeftInvariantDerivation N '' X) ↔
      ∀ g ∈ A, ∀ Y ∈ X, Commute (g : Matrix N N ℂ) (Y : Matrix N N ℂ) := by
  rw [groupAlgebraCommute_iff]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun g _ ↦ forall₂_congr fun Y _ ↦ ?_
  rw [Ad_suEquivLeftInvariantDerivation]
  exact ⟨fun h ↦ (su_conj_eq_iff_commute g (Y : Matrix N N ℂ)).mp
      (congrArg Subtype.val ((suEquivLeftInvariantDerivation N).injective h)),
    fun h ↦ congrArg (suEquivLeftInvariantDerivation N)
      (Subtype.ext ((su_conj_eq_iff_commute g (Y : Matrix N N ℂ)).mpr h))⟩

private lemma subsingleton_su_of_card_le_one {N : Type*} [Fintype N] [DecidableEq N]
    (hN : Fintype.card N ≤ 1) : Subsingleton (su N) := by
  refine ⟨fun X Y ↦ Subtype.ext ?_⟩
  rcases isEmpty_or_nonempty N with hE | ⟨⟨i₀⟩⟩
  · ext i; exact (hE.false i).elim
  · have _ : Subsingleton N := Fintype.card_le_one_iff_subsingleton.mp hN
    let _ : Unique N := ⟨⟨i₀⟩, fun i ↦ Subsingleton.elim i i₀⟩
    have hX := trace_eq_zero_of_mem_su X.2; have hY := trace_eq_zero_of_mem_su Y.2
    simp only [Matrix.trace, Matrix.diag, Finset.univ_unique, Finset.sum_singleton] at hX hY
    ext i j; rw [Subsingleton.elim i default, Subsingleton.elim j default, hX, hY]

private lemma center_eq_bot_of_isSimple_equiv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂) (hsimple : LieAlgebra.IsSimple ℝ L₁) :
    LieAlgebra.center ℝ L₂ = ⊥ := by
  rw [eq_bot_iff]; intro z hz; rw [LieSubmodule.mem_bot]
  have hz₁ : e.symm z ∈ LieAlgebra.center ℝ L₁ := by
    rw [LieModule.mem_maxTrivSubmodule] at hz ⊢
    intro u; apply e.injective; change e ⁅u, e.symm z⁆ = e 0
    rw [e.map_lie, e.apply_symm_apply, hz (e u), map_zero]
  rcases hsimple.eq_bot_or_eq_top (LieAlgebra.center ℝ L₁) with hc | hc
  · rw [hc, LieSubmodule.mem_bot] at hz₁
    exact e.symm.injective (hz₁.trans (map_zero e.symm).symm)
  · exfalso; refine hsimple.non_abelian ⟨fun a b ↦ ?_⟩
    have hb : b ∈ LieAlgebra.center ℝ L₁ := by rw [hc]; trivial
    exact (LieModule.mem_maxTrivSubmodule _ _ _ b).mp hb a

private def suAuxDerivationSubspace {N : Type*} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.specialUnitaryGroup N ℂ)) :
    Submodule ℝ
      (LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
        (Matrix.specialUnitaryGroup N ℂ)) where
  carrier := {w | ∃ Y ∈ auxSubspace H, suEquivLeftInvariantDerivation N Y = w}
  add_mem' := by
    rintro _ _ ⟨Y₁, hY₁, rfl⟩ ⟨Y₂, hY₂, rfl⟩
    exact ⟨Y₁ + Y₂, (auxSubspace H).add_mem hY₁ hY₂, map_add _ Y₁ Y₂⟩
  zero_mem' := ⟨0, (auxSubspace H).zero_mem, map_zero _⟩
  smul_mem' := by
    rintro r _ ⟨Y, hY, rfl⟩
    exact ⟨r • Y, (auxSubspace H).smul_mem r hY, map_smul _ r Y⟩

private lemma mem_suAuxDerivationSubspace_iff {N : Type*} [Fintype N] [DecidableEq N]
    {H : Subgroup (Matrix.specialUnitaryGroup N ℂ)}
    {w : LeftInvariantDerivation
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
      (Matrix.specialUnitaryGroup N ℂ)} :
    w ∈ suAuxDerivationSubspace H ↔
      ∃ Y ∈ auxSubspace H, suEquivLeftInvariantDerivation N Y = w := Iff.rfl

private lemma Ad_mem_suAuxDerivationSubspace {N : Type*} [Fintype N] [DecidableEq N]
    {H : Subgroup (Matrix.specialUnitaryGroup N ℂ)}
    {h : Matrix.specialUnitaryGroup N ℂ} (hh : h ∈ H)
    {w : LeftInvariantDerivation
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
      (Matrix.specialUnitaryGroup N ℂ)} (hw : w ∈ suAuxDerivationSubspace H) :
    Ad (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) h w ∈
      suAuxDerivationSubspace H := by
  obtain ⟨Y, hY, hYw⟩ := mem_suAuxDerivationSubspace_iff.mp hw
  refine mem_suAuxDerivationSubspace_iff.mpr ⟨_, conj_mem_auxSubspace hh hY, ?_⟩
  exact (Ad_suEquivLeftInvariantDerivation N h Y).symm.trans
    (congrArg
      (fun z ↦
        Ad (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) h z)
      hYw)

private lemma lie_eq_zero_of_mem_suAuxDerivationSubspace {N : Type*} [Fintype N] [DecidableEq N]
    {H : Subgroup (Matrix.specialUnitaryGroup N ℂ)} [Finite H]
    {u v : LeftInvariantDerivation
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
      (Matrix.specialUnitaryGroup N ℂ)}
    (hu : u ∈ suAuxDerivationSubspace H) (hv : v ∈ suAuxDerivationSubspace H) : ⁅u, v⁆ = 0 := by
  obtain ⟨U, hU, hUu⟩ := mem_suAuxDerivationSubspace_iff.mp hu
  obtain ⟨V, hV, hVv⟩ := mem_suAuxDerivationSubspace_iff.mp hv
  rw [← hUu, ← hVv, ← (suEquivLeftInvariantDerivation N).map_lie,
    lie_eq_zero_of_mem_auxSubspace hU hV, map_zero]

private lemma killingForm_lie_eq_zero_of_abelian {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {W : Submodule ℝ L} (hW_ab : ∀ u ∈ W, ∀ v ∈ W, ⁅u, v⁆ = 0)
    {x w : L} (hxw : ⁅x, w⁆ ∈ W) (hw : w ∈ W) :
    killingForm ℝ L ⁅x, w⁆ ⁅x, w⁆ = 0 := by
  have hinv_k : killingForm ℝ L ⁅x, w⁆ ⁅x, w⁆ = killingForm ℝ L x ⁅w, ⁅x, w⁆⁆ :=
    LieModule.traceForm_apply_lie_apply ℝ L L x w ⁅x, w⁆
  rw [hinv_k, hW_ab w hw ⁅x, w⁆ hxw, map_zero]

/-- For `K = SU(N)`, if `H ≤ K` is finite and `C_{gl(k)}(Ad_H) = C_{gl(k)}(ad_𝔤)`, then
`H ∩ B_K` and `𝔤` commute (``). -/
theorem groupAlgebraCommute_inter_suCenterBall_of_finite
    {N : Type*} [Fintype N] [DecidableEq N]
    (𝔤 : LieSubalgebra ℝ
      (LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
        (Matrix.specialUnitaryGroup N ℂ)))
    (H : Subgroup (Matrix.specialUnitaryGroup N ℂ)) [Finite H]
    (hcent : adGroupCentralizer
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
        (H : Set (Matrix.specialUnitaryGroup N ℂ)) =
      LieAlgebra.adCommutant ℝ
        (LeftInvariantDerivation
          𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
          (Matrix.specialUnitaryGroup N ℂ)) (𝔤 : Set _)) :
    GroupAlgebraCommute
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
      ((H : Set (Matrix.specialUnitaryGroup N ℂ)) ∩ suCenterBall N) (𝔤 : Set _) := by
  by_cases hN : Fintype.card N ≤ 1
  · have _ : Subsingleton (su N) := subsingleton_su_of_card_le_one hN
    have _ : Subsingleton
        (LeftInvariantDerivation
          𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
          (Matrix.specialUnitaryGroup N ℂ)) :=
      (suEquivLeftInvariantDerivation N).symm.injective.subsingleton
    exact fun _ _ _ _ ↦ Subsingleton.elim _ _
  · have hcenter_L := center_eq_bot_of_isSimple_equiv (suEquivLeftInvariantDerivation N)
      (isSimple_su (by omega : 2 ≤ Fintype.card N))
    have hbr_mem := lie_mem_of_adGroupCentralizer_eq_adCommutant hcent
      (fun _ hh _ hw ↦ Ad_mem_suAuxDerivationSubspace hh hw)
    have hbr_zero : ∀ x ∈ 𝔤, ∀ w ∈ suAuxDerivationSubspace H, ⁅x, w⁆ = 0 := fun x hx w hw ↦ by
      have hk := killingForm_lie_eq_zero_of_abelian
        (fun _ hu _ hv ↦ lie_eq_zero_of_mem_suAuxDerivationSubspace hu hv) (hbr_mem x hx w hw) hw
      have hzc := (LeftInvariantDerivation.killingForm_self_eq_zero_iff ⁅x, w⁆).mp hk
      rwa [hcenter_L, LieSubmodule.mem_bot] at hzc
    intro g hg x hx
    let e := suEquivLeftInvariantDerivation N
    have hx_eq : x = e (e.symm x) := (e.apply_symm_apply x).symm
    have hcomm_proj (P : su N) (hP : P ∈ auxSubspace H) :
        Commute (e.symm x : Matrix N N ℂ) (P : Matrix N N ℂ) := by
      have hz := hbr_zero x hx (e P) ⟨P, hP, rfl⟩
      rw [hx_eq, ← e.map_lie] at hz
      exact sub_eq_zero.mp (congrArg Subtype.val (e.injective (hz.trans (map_zero e).symm)))
    have hcomm_g : Commute (g : Matrix N N ℂ) (e.symm x : Matrix N N ℂ) := by
      rw [← matrix_eq_suProjX_add_I_smul_suProjY_add_trace g]
      exact (((hcomm_proj _ (suProjX_mem_auxSubspace hg)).symm.add_left
        ((hcomm_proj _ (suProjY_mem_auxSubspace hg)).symm.smul_left Complex.I)).add_left
        ((Commute.one_left (e.symm x : Matrix N N ℂ)).smul_left _))
    rw [hx_eq, Ad_suEquivLeftInvariantDerivation]; congr 1
    exact Subtype.ext ((su_conj_eq_iff_commute g (e.symm x : Matrix N N ℂ)).mpr hcomm_g)

/-- For `2 ≤ Fintype.card N`, `suCenterBall N` contains a gate outside
`Subgroup.center (Matrix.specialUnitaryGroup N ℂ)`. -/
theorem exists_mem_suCenterBall_notMem_center {N : Type*} [Fintype N] [DecidableEq N]
    (hN : 2 ≤ Fintype.card N) :
    ∃ g ∈ suCenterBall N, g ∉ Subgroup.center (Matrix.specialUnitaryGroup N ℂ) := by
  by_contra hsub; push Not at hsub
  let e := suEquivLeftInvariantDerivation N
  have htop : Subgroup.center (Matrix.specialUnitaryGroup N ℂ) = ⊤ :=
    subgroup_eq_top_of_mem_nhds_one (Filter.mem_of_superset (suCenterBall_mem_nhds_one N) hsub)
  obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card N)
  let X := diagISingle i₀ j₀; let Y := offDiagRealSingle i₀ j₀
  have hcomm_all : GroupAlgebraCommute
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
      (Set.univ : Set (Matrix.specialUnitaryGroup N ℂ))
      ((⊤ : LieSubalgebra ℝ
        (LeftInvariantDerivation
          𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
          (Matrix.specialUnitaryGroup N ℂ))) : Set _) := by
    rw [groupAlgebraCommute_iff_forall_commute_integralLeafSubgroup]
    exact fun a _ g _ ↦ (Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top a) g).symm
  have hXY_comm : Commute (Y : Matrix N N ℂ) (X : Matrix N N ℂ) := by
    open scoped Matrix.Norms.L2Operator in
    let +nondep : NormedAlgebra ℚ (Matrix N N ℂ) := .restrictScalars ℚ ℂ (Matrix N N ℂ)
    have hexp_comm : ∀ t : ℝ,
        Commute (NormedSpace.exp (t • (X : Matrix N N ℂ))) (Y : Matrix N N ℂ) := by
      intro t
      have hAd : Ad
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
          (lieExp
            (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
            (e (t • X))) (e Y) = e Y := by
        rw [map_smul]; exact hcomm_all _ (Set.mem_univ _) _ (LieSubalgebra.mem_top _)
      rw [Ad_suEquivLeftInvariantDerivation] at hAd
      have hc := (su_conj_eq_iff_commute
        (lieExp
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
          (e (t • X))) (Y : Matrix N N ℂ)).mp
        (congrArg Subtype.val (e.injective hAd))
      rwa [coe_lieExp_suEquivLeftInvariantDerivation] at hc
    exact (NormedSpace.commute_iff_forall_commute_exp (Y : Matrix N N ℂ) (X : Matrix N N ℂ)).mpr
      fun t ↦ (hexp_comm t).symm
  refine bracket_diagISingle_offDiagRealSingle_ne_zero hij₀ (Subtype.ext ?_)
  change (X : Matrix N N ℂ) * (Y : Matrix N N ℂ) - (Y : Matrix N N ℂ) * (X : Matrix N N ℂ) = 0
  exact sub_eq_zero.mpr hXY_comm.symm.eq

end SpecialUnitaryFinite

end InvariantSubspaceAndCommute

end Papers.arxiv_2110_04210
