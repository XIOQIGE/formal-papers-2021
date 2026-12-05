module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luther Rinehart, "Eigenstates of C*-Algebras", arXiv:2102.07049,
https://arxiv.org/abs/2102.07049. Original paper copyright (c) 2021 Luther Rinehart, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
public import Papers.arxiv_2102_07049.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Spectral Existence, Functional Calculus, and Orthogonality of Eigenstates

This module formalizes the spectral and functional-analytic results for eigenstates of
self-adjoint elements in a unital complex $C^*$-algebra `A`:

* **Continuous functional calculus for eigenstates**: if `x` is self-adjoint and `E` is an
  eigenstate of `x` with eigenvalue `μ`, then for every `f ∈ C(spectrum ℂ x, ℂ)`, `E` is an
  eigenstate of `(@continuousFunctionalCalculus _ _ x hx.isStarNormal f : A)` (equivalently
  `cfcHom hx.isStarNormal f` or `cfc f x`) with eigenvalue `f ⟨μ, hE.mem_spectrum⟩`.
* **Existence of eigenstates across the spectrum**: if `x` is self-adjoint and `μ ∈ spectrum ℂ x`,
  then there exists an eigenstate `E` of `x` with eigenvalue `μ` (in particular,
  `Papers.arxiv_2102_07049.IsEigenvalue x μ`).
* **Orthogonality of positive functionals and eigenstates**:
  `Papers.arxiv_2102_07049.IsOrthogonalFunctional` formalizes `‖ω - φ‖ = ‖ω‖ + ‖φ‖` for
  positive continuous linear functionals `ω, φ : A →P[ℂ] ℂ`, and proves that any two eigenstates
  of a self-adjoint element `x` with distinct eigenvalues are orthogonal.

## Main declarations

* `Papers.arxiv_2102_07049.isEigenstate_continuousFunctionalCalculus`,
  `Papers.arxiv_2102_07049.isEigenstate_cfcHom`,
  `Papers.arxiv_2102_07049.isEigenstate_cfc`
* `Papers.arxiv_2102_07049.leftIdealGen`,
  `Papers.arxiv_2102_07049.exists_isEigenstate_of_mem_spectrum`,
  `Papers.arxiv_2102_07049.isEigenvalue_of_mem_spectrum`
* `Papers.arxiv_2102_07049.IsOrthogonalFunctional`,
  `Papers.arxiv_2102_07049.stateToPositiveContinuousLinearMap`,
  `Papers.arxiv_2102_07049.isOrthogonalFunctional_of_isEigenstate`,
  `Papers.arxiv_2102_07049.norm_toStrongDual_sub_eq_of_isEigenstate`

## Source correspondence

All references are to `main.tex` (`arXiv:2102.07049`):
* Theorem 4 (lines 52–59):
  `Papers.arxiv_2102_07049.isEigenstate_continuousFunctionalCalculus`,
  `Papers.arxiv_2102_07049.isEigenstate_cfcHom`,
  `Papers.arxiv_2102_07049.isEigenstate_cfc`.
* Theorem 5 (``, lines 61–69):
  `Papers.arxiv_2102_07049.exists_isEigenstate_of_mem_spectrum`,
  `Papers.arxiv_2102_07049.isEigenvalue_of_mem_spectrum`.
* Definition 2 (lines 83–85): `Papers.arxiv_2102_07049.IsOrthogonalFunctional`.
* Theorem 7 (lines 86–91):
  `Papers.arxiv_2102_07049.isOrthogonalFunctional_of_isEigenstate`,
  `Papers.arxiv_2102_07049.norm_toStrongDual_sub_eq_of_isEigenstate`.

## Formalization Notes

In the proof of Theorem 5 (``, line 65), the text writes
`0 ∈ σ(y) ⇒ 1 ∈ σ(y - 1)`; the sharp valid implication is `-1 ∈ σ(y - 1)` (proved in
`Papers.arxiv_2102_07049.neg_one_mem_spectrum_sub_one_of_zero_mem`), which yields `1 ≤ ‖y - 1‖`
and leaves the theorem statement unaffected.
-/

public section

namespace Papers.arxiv_2102_07049

open scoped ComplexOrder CStarAlgebra

section FunctionalCalculusHelpers

variable {A : Type*} [CStarAlgebra A] [PartialOrder A]

private lemma isEigenstate_one {E : WeakDual ℂ A} (hE : E ∈ TauCeti.stateSpace A) :
    IsEigenstate E (1 : A) 1 :=
  isEigenstate_iff.mpr ⟨hE, fun y ↦ by rw [mul_one, one_mul]⟩

private lemma isEigenstate_algebraMap {E : WeakDual ℂ A} (hE : E ∈ TauCeti.stateSpace A)
    (c : ℂ) : IsEigenstate E (algebraMap ℂ A c) c :=
  isEigenstate_iff.mpr ⟨hE, fun y ↦ by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, smul_eq_mul]⟩

private lemma isEigenstate_add {E : WeakDual ℂ A} {a b : A} {α β : ℂ}
    (ha : IsEigenstate E a α) (hb : IsEigenstate E b β) :
    IsEigenstate E (a + b) (α + β) :=
  isEigenstate_iff.mpr ⟨ha.mem_stateSpace, fun y ↦ by
    rw [mul_add, map_add, ha.apply_mul y, hb.apply_mul y, add_mul]⟩

private lemma isEigenstate_mul {E : WeakDual ℂ A} {a b : A} {α β : ℂ}
    (ha : IsEigenstate E a α) (hb : IsEigenstate E b β) :
    IsEigenstate E (a * b) (α * β) :=
  isEigenstate_iff.mpr ⟨ha.mem_stateSpace, fun y ↦ by
    rw [← mul_assoc, hb.apply_mul (y * a), ha.apply_mul y]
    ring⟩

end FunctionalCalculusHelpers

section FunctionalCalculus

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma isEigenstate_star_of_isStarNormal {E : WeakDual ℂ A} {a : A} {α : ℂ}
    (ha_norm : IsStarNormal a) (hE : IsEigenstate E a α) :
    IsEigenstate E (star a) (star α) := by
  rw [isEigenstate_iff_map_star_mul_self_eq_zero hE.mem_stateSpace]
  have hcomm : Commute a (star a) := ha_norm.star_comm_self.symm
  have hid : star (star a - algebraMap ℂ A (star α)) * (star a - algebraMap ℂ A (star α)) =
      star (a - algebraMap ℂ A α) * (a - algebraMap ℂ A α) := by
    have h1 : star (algebraMap ℂ A α) = algebraMap ℂ A (star α) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul, star_one]
    have h2 : star (algebraMap ℂ A (star α)) = algebraMap ℂ A α := by
      rw [← h1, star_star]
    rw [star_sub, star_star, h2, star_sub, h1]
    simp only [sub_mul, mul_sub]
    have hm1 : algebraMap ℂ A α * star a = star a * algebraMap ℂ A α :=
      Algebra.commutes α (star a)
    have hm2 : a * algebraMap ℂ A (star α) = algebraMap ℂ A (star α) * a :=
      (Algebra.commutes (star α) a).symm
    have hm3 : algebraMap ℂ A α * algebraMap ℂ A (star α) =
        algebraMap ℂ A (star α) * algebraMap ℂ A α :=
      Algebra.commutes α (algebraMap ℂ A (star α))
    rw [hcomm.eq, hm1, hm2, hm3]
    abel
  rw [hid]
  exact (isEigenstate_iff_map_star_mul_self_eq_zero hE.mem_stateSpace a α).mp hE

/-- Functional calculus for eigenstates: if `x : A` is self-adjoint and `E` is an eigenstate
of `x` with eigenvalue `μ`, then for every continuous function `f : C(spectrum ℂ x, ℂ)`
(identified with an element of `A` via `continuousFunctionalCalculus x`), `E` is an eigenstate
of `(@continuousFunctionalCalculus _ _ x hx.isStarNormal f : A)` with eigenvalue
`f ⟨μ, hE.mem_spectrum⟩`. -/
theorem isEigenstate_continuousFunctionalCalculus
    {E : WeakDual ℂ A} {x : A} {μ : ℂ} (hx : IsSelfAdjoint x)
    (hE : IsEigenstate E x μ) (f : C(spectrum ℂ x, ℂ)) :
    IsEigenstate E ((@continuousFunctionalCalculus A _ x hx.isStarNormal) f : A)
      (f ⟨μ, hE.mem_spectrum⟩) := by
  have hx_norm : IsStarNormal x := hx.isStarNormal
  let zμ : spectrum ℂ x := ⟨μ, hE.mem_spectrum⟩
  let T : StarSubalgebra ℂ C(spectrum ℂ x, ℂ) :=
    { carrier := {g : C(spectrum ℂ x, ℂ) |
        IsEigenstate E (continuousFunctionalCalculus x g : A) (g zμ)}
      mul_mem' := fun {g₁ g₂} hg₁ hg₂ ↦ by
        change IsEigenstate E (continuousFunctionalCalculus x (g₁ * g₂) : A) ((g₁ * g₂) zμ)
        rw [map_mul, MulMemClass.coe_mul, ContinuousMap.mul_apply]
        exact isEigenstate_mul hg₁ hg₂
      one_mem' := by
        change IsEigenstate E (continuousFunctionalCalculus x 1 : A) ((1 : C(spectrum ℂ x, ℂ)) zμ)
        rw [map_one, OneMemClass.coe_one, ContinuousMap.one_apply]
        exact isEigenstate_one hE.mem_stateSpace
      add_mem' := fun {g₁ g₂} hg₁ hg₂ ↦ by
        change IsEigenstate E (continuousFunctionalCalculus x (g₁ + g₂) : A) ((g₁ + g₂) zμ)
        rw [map_add, AddMemClass.coe_add, ContinuousMap.add_apply]
        exact isEigenstate_add hg₁ hg₂
      zero_mem' := by
        change IsEigenstate E (continuousFunctionalCalculus x 0 : A) ((0 : C(spectrum ℂ x, ℂ)) zμ)
        rw [map_zero, ZeroMemClass.coe_zero, ContinuousMap.zero_apply]
        exact isEigenstate_iff.mpr ⟨hE.mem_stateSpace, fun y ↦ by rw [mul_zero, map_zero, zero_mul]⟩
      algebraMap_mem' := fun c ↦ by
        change IsEigenstate E (continuousFunctionalCalculus x (algebraMap ℂ _ c) : A)
          ((algebraMap ℂ C(spectrum ℂ x, ℂ) c) zμ)
        rw [AlgHomClass.commutes]
        have hcoe : ((algebraMap ℂ (StarAlgebra.elemental ℂ x) c : StarAlgebra.elemental ℂ x) : A) =
            algebraMap ℂ A c := by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, SetLike.val_smul,
            OneMemClass.coe_one]
        rw [hcoe]
        exact isEigenstate_algebraMap hE.mem_stateSpace c
      star_mem' := fun {g} hg ↦ by
        change IsEigenstate E (continuousFunctionalCalculus x (star g) : A) ((star g) zμ)
        rw [map_star, StarMemClass.coe_star, ContinuousMap.star_apply]
        have hnorm : IsStarNormal (continuousFunctionalCalculus x g : A) := by
          refine ⟨by
            rw [Commute, SemiconjBy, ← StarMemClass.coe_star, ← MulMemClass.coe_mul,
              ← MulMemClass.coe_mul, ← map_star, ← map_mul, ← map_mul, mul_comm]⟩
        exact isEigenstate_star_of_isStarNormal hnorm hg }
  let idSpec : C(spectrum ℂ x, ℂ) := (ContinuousMap.id ℂ).restrict (spectrum ℂ x)
  let S : StarSubalgebra ℂ C(spectrum ℂ x, ℂ) := StarAlgebra.adjoin ℂ {idSpec}
  have hS_sep : S.SeparatesPoints := fun z₁ z₂ hne ↦ by
    refine ⟨idSpec, ⟨idSpec, StarAlgebra.subset_adjoin ℂ {idSpec} (Set.mem_singleton idSpec), rfl⟩,
      ?_⟩
    exact Subtype.coe_ne_coe.mpr hne
  have hS_dense : S.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hS_sep
  have hid_mem : idSpec ∈ T := by
    change IsEigenstate E (continuousFunctionalCalculus x idSpec : A) (idSpec zμ)
    rw [continuousFunctionalCalculus_map_id]
    exact hE
  have hS_le_T : S ≤ T := StarAlgebra.adjoin_le (Set.singleton_subset_iff.mpr hid_mem)
  have hT_closed : IsClosed (T : Set C(spectrum ℂ x, ℂ)) := by
    have hset : (T : Set C(spectrum ℂ x, ℂ)) =
        ⋂ y : A, {g : C(spectrum ℂ x, ℂ) |
          E (y * (continuousFunctionalCalculus x g : A)) = g zμ * E y} := by
      ext g
      simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun hg y ↦ hg.apply_mul y, fun hy ↦ isEigenstate_iff.mpr ⟨hE.mem_stateSpace, hy⟩⟩
    rw [hset]
    refine isClosed_iInter fun y ↦ isClosed_eq ?_ ?_
    · have hcont_E : Continuous (fun a : A ↦ E a) := (WeakDual.toStrongDual E).continuous
      have hcont_cfc : Continuous (fun g : C(spectrum ℂ x, ℂ) ↦
          (continuousFunctionalCalculus x g : A)) :=
        continuous_subtype_val.comp
          (StarAlgEquiv.isometry (continuousFunctionalCalculus x)).continuous
      exact hcont_E.comp ((continuous_const_mul y).comp hcont_cfc)
    · exact Continuous.mul (by fun_prop) continuous_const
  have htop : T = ⊤ := by
    rw [← top_le_iff, ← hS_dense]
    exact StarSubalgebra.topologicalClosure_minimal hS_le_T hT_closed
  have hf_top : f ∈ (⊤ : StarSubalgebra ℂ C(spectrum ℂ x, ℂ)) := trivial
  rw [← htop] at hf_top
  exact hf_top

/-- `cfcHom` formulation of
`Papers.arxiv_2102_07049.isEigenstate_continuousFunctionalCalculus`. -/
theorem isEigenstate_cfcHom {E : WeakDual ℂ A} {x : A} {μ : ℂ} (hx : IsSelfAdjoint x)
    (hE : IsEigenstate E x μ) (f : C(spectrum ℂ x, ℂ)) :
    IsEigenstate E (cfcHom hx.isStarNormal f) (f ⟨μ, hE.mem_spectrum⟩) := by
  have : IsStarNormal x := hx.isStarNormal
  rw [cfcHom_eq_of_isStarNormal]
  exact isEigenstate_continuousFunctionalCalculus hx hE f

/-- `cfc` formulation of `Papers.arxiv_2102_07049.isEigenstate_continuousFunctionalCalculus`. -/
theorem isEigenstate_cfc {E : WeakDual ℂ A} {x : A} {μ : ℂ}
    (hx : IsSelfAdjoint x) (hE : IsEigenstate E x μ) (f : ℂ → ℂ)
    (hf : ContinuousOn f (spectrum ℂ x) := by cfc_cont_tac) :
    IsEigenstate E (cfc f x) (f μ) := by
  have : IsStarNormal x := hx.isStarNormal
  rw [cfc_apply f x hx.isStarNormal hf]
  exact isEigenstate_cfcHom hx hE
    ⟨(spectrum ℂ x).domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩

end FunctionalCalculus

section SpectralExistence

variable {A : Type*} [CStarAlgebra A]

/-- The left ideal `{y * a | y : A}` generated by `a : A`, bundled as a complex submodule. -/
def leftIdealGen (a : A) : Submodule ℂ A where
  carrier := {z : A | ∃ y : A, z = y * a}
  add_mem' := by
    rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
    exact ⟨y₁ + y₂, (add_mul y₁ y₂ a).symm⟩
  zero_mem' := ⟨0, (zero_mul a).symm⟩
  smul_mem' := by
    rintro c _ ⟨y, rfl⟩
    exact ⟨c • y, (smul_mul_assoc c y a).symm⟩

/-- Membership characterization of `Papers.arxiv_2102_07049.leftIdealGen`. -/
@[simp, grind =]
theorem mem_leftIdealGen_iff {a z : A} : z ∈ leftIdealGen a ↔ ∃ y : A, z = y * a :=
  Iff.rfl

/-- If `0 ∈ spectrum ℂ y`, then `-1 ∈ spectrum ℂ (y - 1)`. -/
theorem neg_one_mem_spectrum_sub_one_of_zero_mem {y : A} (hy : (0 : ℂ) ∈ spectrum ℂ y) :
    (-1 : ℂ) ∈ spectrum ℂ (y - 1) := by
  rw [spectrum.mem_iff] at hy ⊢
  intro hunit
  simp only [map_zero, zero_sub, IsUnit.neg_iff] at hy
  have h1 : algebraMap ℂ A (-1) - (y - 1) = -y := by
    simp only [map_neg, map_one]
    abel
  rw [h1, IsUnit.neg_iff] at hunit
  exact hy hunit

/-- If `0 ∈ spectrum ℂ y`, then `1 ≤ ‖y - 1‖`. -/
theorem one_le_norm_sub_one_of_zero_mem_spectrum {y : A} (hy : (0 : ℂ) ∈ spectrum ℂ y) :
    1 ≤ ‖y - 1‖ := by
  have hnt : Nontrivial A := by
    refine ⟨1, 0, fun h10 ↦ (spectrum.mem_iff.mp hy) ?_⟩
    have hsub : Subsingleton A := (subsingleton_iff_zero_eq_one (M₀ := A)).mp h10.symm
    exact isUnit_of_subsingleton _
  have hmem := neg_one_mem_spectrum_sub_one_of_zero_mem hy
  have hle := spectrum.norm_le_norm_mul_of_mem hmem
  simpa [norm_one] using hle

/-- Every element of the spectrum of a self-adjoint element `x` admits an eigenstate. -/
theorem exists_isEigenstate_of_mem_spectrum [PartialOrder A] [StarOrderedRing A]
    {x : A} {μ : ℂ} (hx : IsSelfAdjoint x) (hμ : μ ∈ spectrum ℂ x) :
    ∃ E : WeakDual ℂ A, IsEigenstate E x μ := by
  have hμ_re : μ = (μ.re : ℂ) := hx.mem_spectrum_eq_re hμ
  let a : A := x - algebraMap ℂ A μ
  have ha_sa : IsSelfAdjoint a := by
    refine hx.sub ?_
    rw [hμ_re, Algebra.algebraMap_eq_smul_one, IsSelfAdjoint, star_smul, star_one,
      Complex.star_def, Complex.conj_ofReal]
  have ha_notUnit : ¬ IsUnit a := by
    intro hu
    rw [spectrum.mem_iff] at hμ
    exact hμ (by simpa only [a, neg_sub] using hu.neg)
  let J : Submodule ℂ A := leftIdealGen a
  have h1_notMem : (1 : A) ∉ J := by
    rintro ⟨y, hy⟩
    have hy_right : a * star y = 1 := by
      have hstar := congrArg star hy
      rw [star_one, star_mul, ha_sa.star_eq] at hstar
      exact hstar.symm
    have hy_eq : star y = y := by
      calc
        star y = (y * a) * star y := by rw [← hy, one_mul]
        _ = y * (a * star y) := mul_assoc y a (star y)
        _ = y := by rw [hy_right, mul_one]
    have hy_right' : a * y = 1 := hy_eq ▸ hy_right
    exact ha_notUnit ⟨⟨a, y, hy_right', hy.symm⟩, rfl⟩
  have hJ_notUnit : ∀ y ∈ J, ¬ IsUnit y := by
    rintro y ⟨u, rfl⟩ hu
    apply h1_notMem
    let v := hu.unit
    have hv : (v : A) = u * a := hu.unit_spec
    refine ⟨((v⁻¹ : Aˣ) : A) * u, ?_⟩
    rw [mul_assoc, ← hv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hJ_bound : ∀ y ∈ J, 1 ≤ ‖y - 1‖ := fun y hy ↦ by
    refine one_le_norm_sub_one_of_zero_mem_spectrum ?_
    rw [spectrum.mem_iff]
    simpa only [map_zero, zero_sub, IsUnit.neg_iff] using hJ_notUnit y hy
  have hcl_bound : ∀ w ∈ J.topologicalClosure, 1 ≤ ‖w - 1‖ := by
    have hsub : (J : Set A) ⊆ {w : A | 1 ≤ ‖w - 1‖} := fun y hy ↦ hJ_bound y hy
    have hclosed : IsClosed {w : A | 1 ≤ ‖w - 1‖} :=
      isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    intro w hw
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hw
    exact closure_minimal hsub hclosed hw
  have hnt : Nontrivial A := by
    refine ⟨1, 0, fun h10 ↦ h1_notMem ?_⟩
    rw [h10]
    exact J.zero_mem
  let Jbar := J.topologicalClosure
  let q1 : A ⧸ Jbar := Submodule.Quotient.mk 1
  have hq1_ge : 1 ≤ ‖q1‖ := by
    change 1 ≤ ‖QuotientAddGroup.mk' Jbar.toAddSubgroup 1‖
    rw [quotient_norm_mk_eq]
    refine le_csInf ⟨‖(1 : A) + 0‖, ⟨0, Jbar.zero_mem, rfl⟩⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    have hnw : -w ∈ Jbar := Jbar.neg_mem hw
    have hlb := hcl_bound (-w) hnw
    calc
      1 ≤ ‖-w - 1‖ := hlb
      _ = ‖-(1 + w)‖ := by congr 1; abel
      _ = ‖1 + w‖ := norm_neg _
  have hq1_le : ‖q1‖ ≤ 1 := by
    calc
      ‖q1‖ ≤ ‖(1 : A)‖ := Submodule.Quotient.norm_mk_le Jbar 1
      _ = 1 := norm_one
  have hq1_norm : ‖q1‖ = 1 := le_antisymm hq1_le hq1_ge
  obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector ℂ q1 (by rw [hq1_norm]; exact one_ne_zero)
  let qMap : A →L[ℂ] (A ⧸ Jbar) :=
    Jbar.mkQ.mkContinuous 1 fun z ↦ by
      change ‖Submodule.Quotient.mk (p := Jbar) z‖ ≤ 1 * ‖z‖
      rw [one_mul]
      exact Submodule.Quotient.norm_mk_le Jbar z
  let g : StrongDual ℂ A := φ.comp qMap
  have hg1 : g 1 = 1 := by
    change φ (Submodule.Quotient.mk 1) = 1
    rw [hφ_val, hq1_norm]
    simp
  have hg_norm : ‖g‖ = 1 := by
    refine le_antisymm ?_ ?_
    · calc
        ‖g‖ ≤ ‖φ‖ * ‖qMap‖ := φ.opNorm_comp_le qMap
        _ ≤ 1 * 1 := mul_le_mul hφ_norm.le (LinearMap.mkContinuous_norm_le _ zero_le_one _)
          (norm_nonneg qMap) zero_le_one
        _ = 1 := one_mul 1
    · have hle := g.le_opNorm (1 : A)
      rw [hg1, norm_one, norm_one, mul_one] at hle
      exact hle
  let E : WeakDual ℂ A := StrongDual.toWeakDual g
  have hnorm_E : ‖WeakDual.toStrongDual E‖ = 1 := by
    simpa only [E, StrongDual.toStrongDual_toWeakDual] using hg_norm
  have hE_state : E ∈ TauCeti.stateSpace A :=
    TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mpr ⟨hnorm_E, hg1⟩
  refine ⟨E, isEigenstate_iff.mpr ⟨hE_state, fun y ↦ ?_⟩⟩
  have hmem : y * a ∈ Jbar := J.le_topologicalClosure (mem_leftIdealGen_iff.mpr ⟨y, rfl⟩)
  have hker : E (y * a) = 0 := by
    change φ (Submodule.Quotient.mk (p := Jbar) (y * a)) = 0
    rw [(Submodule.Quotient.mk_eq_zero Jbar).mpr hmem, map_zero]
  rw [show y * a = y * x - y * algebraMap ℂ A μ by simp only [a, mul_sub], map_sub,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, smul_eq_mul,
    sub_eq_zero] at hker
  exact hker

/-- Every element of the spectrum of a self-adjoint element `x` is an eigenvalue of `x`. -/
theorem isEigenvalue_of_mem_spectrum [PartialOrder A] [StarOrderedRing A]
    {x : A} {μ : ℂ} (hx : IsSelfAdjoint x) (hμ : μ ∈ spectrum ℂ x) :
    IsEigenvalue x μ :=
  isEigenvalue_iff.mpr (exists_isEigenstate_of_mem_spectrum hx hμ)

end SpectralExistence

section Orthogonality

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

/-- Two positive continuous linear functionals `ω, φ : A →P[ℂ] ℂ` are **orthogonal** if
`‖(ω : A →L[ℂ] ℂ) - (φ : A →L[ℂ] ℂ)‖ = ‖(ω : A →L[ℂ] ℂ)‖ + ‖(φ : A →L[ℂ] ℂ)‖`. -/
def IsOrthogonalFunctional (ω φ : A →P[ℂ] ℂ) : Prop :=
  ‖(ω : A →L[ℂ] ℂ) - (φ : A →L[ℂ] ℂ)‖ = ‖(ω : A →L[ℂ] ℂ)‖ + ‖(φ : A →L[ℂ] ℂ)‖

/-- Definitional unfolding of `Papers.arxiv_2102_07049.IsOrthogonalFunctional`. -/
theorem isOrthogonalFunctional_def (ω φ : A →P[ℂ] ℂ) :
    IsOrthogonalFunctional ω φ ↔
      ‖(ω : A →L[ℂ] ℂ) - (φ : A →L[ℂ] ℂ)‖ = ‖(ω : A →L[ℂ] ℂ)‖ + ‖(φ : A →L[ℂ] ℂ)‖ :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2102_07049.IsOrthogonalFunctional`. -/
@[simp, grind =]
theorem isOrthogonalFunctional_iff (ω φ : A →P[ℂ] ℂ) :
    IsOrthogonalFunctional ω φ ↔
      ‖(ω : A →L[ℂ] ℂ) - (φ : A →L[ℂ] ℂ)‖ = ‖(ω : A →L[ℂ] ℂ)‖ + ‖(φ : A →L[ℂ] ℂ)‖ :=
  Iff.rfl

/-- Bundle a state `E ∈ TauCeti.stateSpace A` as a positive continuous linear functional
`A →P[ℂ] ℂ`. -/
noncomputable def stateToPositiveContinuousLinearMap [StarOrderedRing A] (E : WeakDual ℂ A)
    (hE : E ∈ TauCeti.stateSpace A) : A →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.mk₀ (WeakDual.toStrongDual E) fun _ ha ↦
    TauCeti.map_nonneg_of_mem_stateSpace hE ha

/-- Definitional underlying continuous linear map of
`Papers.arxiv_2102_07049.stateToPositiveContinuousLinearMap`. -/
theorem stateToPositiveContinuousLinearMap_def [StarOrderedRing A] (E : WeakDual ℂ A)
    (hE : E ∈ TauCeti.stateSpace A) :
    ((stateToPositiveContinuousLinearMap E hE : A →P[ℂ] ℂ) : A →L[ℂ] ℂ) =
      WeakDual.toStrongDual E := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2102_07049.stateToPositiveContinuousLinearMap`. -/
@[simp, grind =]
theorem stateToPositiveContinuousLinearMap_apply [StarOrderedRing A] (E : WeakDual ℂ A)
    (hE : E ∈ TauCeti.stateSpace A) (a : A) :
    stateToPositiveContinuousLinearMap E hE a = E a := by
  rfl

end Orthogonality

section OrthogonalityEigenstates

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- If `x : A` is self-adjoint, then any two eigenstates `E₁, E₂` of `x` with distinct
eigenvalues `μ₁ ≠ μ₂` satisfy
`‖toStrongDual E₁ - toStrongDual E₂‖ = ‖toStrongDual E₁‖ + ‖toStrongDual E₂‖`. -/
theorem norm_toStrongDual_sub_eq_of_isEigenstate {x : A}
    {E₁ E₂ : WeakDual ℂ A} {μ₁ μ₂ : ℂ} (hx : IsSelfAdjoint x)
    (hE₁ : IsEigenstate E₁ x μ₁) (hE₂ : IsEigenstate E₂ x μ₂) (hne : μ₁ ≠ μ₂) :
    ‖WeakDual.toStrongDual E₁ - WeakDual.toStrongDual E₂‖ =
      ‖WeakDual.toStrongDual E₁‖ + ‖WeakDual.toStrongDual E₂‖ := by
  have hx_norm : IsStarNormal x := hx.isStarNormal
  have h1_re : μ₁ = (μ₁.re : ℂ) := hx.mem_spectrum_eq_re hE₁.mem_spectrum
  have h2_re : μ₂ = (μ₂.re : ℂ) := hx.mem_spectrum_eq_re hE₂.mem_spectrum
  have hre_ne : μ₁.re - μ₂.re ≠ 0 := by
    intro h0
    apply hne
    rw [h1_re, h2_re, sub_eq_zero.mp h0]
  let g : ℝ → ℝ := fun t ↦ max (-1) (min 1 ((2 * t - (μ₁.re + μ₂.re)) / (μ₁.re - μ₂.re)))
  have hg_cont : Continuous g := by fun_prop
  have hg_bound : ∀ t : ℝ, ‖(g t : ℂ)‖ ≤ 1 := fun t ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hg1 : g μ₁.re = 1 := by
    have hq : (2 * μ₁.re - (μ₁.re + μ₂.re)) / (μ₁.re - μ₂.re) = 1 := by
      rw [show 2 * μ₁.re - (μ₁.re + μ₂.re) = μ₁.re - μ₂.re by ring, div_self hre_ne]
    simp [g, hq]
  have hg2 : g μ₂.re = -1 := by
    have hq : (2 * μ₂.re - (μ₁.re + μ₂.re)) / (μ₁.re - μ₂.re) = -1 := by
      rw [show 2 * μ₂.re - (μ₁.re + μ₂.re) = -(μ₁.re - μ₂.re) by ring, neg_div, div_self hre_ne]
    simp [g, hq]
  let f : C(spectrum ℂ x, ℂ) := ⟨fun z ↦ (g z.1.re : ℂ), Complex.continuous_ofReal.comp
    (hg_cont.comp (Complex.continuous_re.comp continuous_subtype_val))⟩
  have hf1 : f ⟨μ₁, hE₁.mem_spectrum⟩ = 1 := by simp [f, hg1]
  have hf2 : f ⟨μ₂, hE₂.mem_spectrum⟩ = -1 := by simp [f, hg2]
  let a : A := ((@continuousFunctionalCalculus A _ x hx_norm) f : A)
  have ha_norm : ‖a‖ ≤ 1 := by
    have hfn : ‖f‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun z ↦ hg_bound z.1.re
    have hiso : Isometry (fun g : C(spectrum ℂ x, ℂ) ↦
        ((@continuousFunctionalCalculus A _ x hx_norm) g : A)) :=
      isometry_subtype_coe.comp (StarAlgEquiv.isometry (continuousFunctionalCalculus x))
    have hnorm_eq : ‖a‖ = ‖f‖ := hiso.norm_map_of_map_zero (by simp) f
    exact hnorm_eq ▸ hfn
  have hEa1 : E₁ a = 1 :=
    (isEigenstate_continuousFunctionalCalculus hx hE₁ f).apply_self.trans hf1
  have hEa2 : E₂ a = -1 :=
    (isEigenstate_continuousFunctionalCalculus hx hE₂ f).apply_self.trans hf2
  have hdiff_val : (WeakDual.toStrongDual E₁ - WeakDual.toStrongDual E₂) a = 2 := by
    rw [sub_apply, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, hEa1, hEa2]
    norm_num
  have hlower : 2 ≤ ‖WeakDual.toStrongDual E₁ - WeakDual.toStrongDual E₂‖ := by
    calc
      (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
      _ = ‖(WeakDual.toStrongDual E₁ - WeakDual.toStrongDual E₂) a‖ := by rw [hdiff_val]
      _ ≤ ‖WeakDual.toStrongDual E₁ - WeakDual.toStrongDual E₂‖ * ‖a‖ :=
        (WeakDual.toStrongDual E₁ - WeakDual.toStrongDual E₂).le_opNorm a
      _ ≤ ‖WeakDual.toStrongDual E₁ - WeakDual.toStrongDual E₂‖ * 1 :=
        mul_le_mul_of_nonneg_left ha_norm (norm_nonneg _)
      _ = ‖WeakDual.toStrongDual E₁ - WeakDual.toStrongDual E₂‖ := mul_one _
  have hupper : ‖WeakDual.toStrongDual E₁ - WeakDual.toStrongDual E₂‖ ≤
      ‖WeakDual.toStrongDual E₁‖ + ‖WeakDual.toStrongDual E₂‖ := norm_sub_le _ _
  have hn1 : ‖WeakDual.toStrongDual E₁‖ = 1 :=
    TauCeti.norm_toStrongDual_of_mem_stateSpace hE₁.mem_stateSpace
  have hn2 : ‖WeakDual.toStrongDual E₂‖ = 1 :=
    TauCeti.norm_toStrongDual_of_mem_stateSpace hE₂.mem_stateSpace
  linarith

/-- If `x : A` is self-adjoint, then any two eigenstates of `x` with distinct eigenvalues are
orthogonal as positive continuous linear functionals. -/
theorem isOrthogonalFunctional_of_isEigenstate {x : A}
    {E₁ E₂ : WeakDual ℂ A} {μ₁ μ₂ : ℂ} (hx : IsSelfAdjoint x)
    (hE₁ : IsEigenstate E₁ x μ₁) (hE₂ : IsEigenstate E₂ x μ₂) (hne : μ₁ ≠ μ₂) :
    IsOrthogonalFunctional
      (stateToPositiveContinuousLinearMap E₁ hE₁.mem_stateSpace)
      (stateToPositiveContinuousLinearMap E₂ hE₂.mem_stateSpace) := by
  rw [isOrthogonalFunctional_iff, stateToPositiveContinuousLinearMap_def,
    stateToPositiveContinuousLinearMap_def]
  exact norm_toStrongDual_sub_eq_of_isEigenstate hx hE₁ hE₂ hne

end OrthogonalityEigenstates

end Papers.arxiv_2102_07049
