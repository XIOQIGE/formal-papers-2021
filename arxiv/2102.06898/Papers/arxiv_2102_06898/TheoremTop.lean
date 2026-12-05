module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McCarthy, Kalle Mikkola, Teruji
   Thomas, "Expected utility theory on mixture spaces without the completeness axiom",
   arXiv:2102.06898 (v1), https://arxiv.org/abs/2102.06898. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2102_06898.KleeExample2
public import Papers.arxiv_2102_06898.MixturePreorder
public import Papers.arxiv_2102_06898.MixtureSpace
public import Papers.arxiv_2102_06898.WeakTopology
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_2102_06898.ConeCharacterization
import Papers.arxiv_2102_06898.CountableDomination
import Papers.arxiv_2102_06898.EfficientEmbedding
import Papers.arxiv_2102_06898.KleeCone
import Papers.arxiv_2102_06898.PositiveCone

/-!
# Theorem `t:top` and Section 3.2 Finite-Dimensional Contour-Set Refutation

This module completes the topological classification theorem (`Theorem \ref{t:top}`) and the
Section 3.2 finite-dimensional contour-set refutation (`main.tex` lines 1346–1350) in McCarthy,
Mikkola, and Thomas (`arXiv:2102.06898v1`):
1. Every upper and lower contour set `upperContour p₀` and `lowerContour p₀` in `Klee2Space b i₀`
   has finite mixture dimension (`klee2_upperContour_mixDim_lt_aleph0`,
   `klee2_lowerContour_mixDim_lt_aleph0`), yet `Klee2Space b i₀` violates countable domination
   `CD` when `ι` is uncountable (`klee2_not_hasCountableDomination`,
   `not_forall_countable_contour_mixDim_imp_hasCountableDomination`).
2. `KleeCone` on `ULift ℝ →₀ ℝ` witnesses `MC ⇏ Con` under `mixtureWeakTopology`
   (`exists_isMixtureContinuous_not_isOrderContinuous_weak`).
3. Full `Theorem \ref{t:top}` (`theorem_top`): `MR → Cl → Con → MC` under `mixtureWeakTopology`,
   while both `Con ⇏ Cl` and `MC ⇏ Con`.

## Main declarations

* `upperContour`, `lowerContour`, `klee2_upperContour_mixDim_lt_aleph0`,
  `klee2_lowerContour_mixDim_lt_aleph0`, `klee2_not_hasCountableDomination`,
  `not_forall_countable_contour_mixDim_imp_hasCountableDomination`: Section 3.2 contour-set
  counterexample.
* `exists_isMixtureContinuous_not_isOrderContinuous_weak`,
  `not_forall_isMixtureContinuous_imp_isOrderContinuous_weak`, `theorem_top`:
  `Theorem \ref{t:top}`.

## Source correspondence

* `main.tex`:
  * Section 2 & Section 4.2.3 (lines 944–950, 1923–1936): `theorem_top`,
    `exists_isMixtureContinuous_not_isOrderContinuous_weak`.
  * Section 3.2 (lines 1346–1350): `upperContour`, `lowerContour`,
    `not_forall_countable_contour_mixDim_imp_hasCountableDomination`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06898

open Set

universe u v

section ContourSets

/-- Upper contour set `{y ∈ M | x ≤ y}` as a `MixtureSubspace` of `M`. -/
def upperContour {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M] (x : M) :
    MixtureSubspace M where
  carrier := {y : M | x ≤ y}
  nonempty' := ⟨x, le_rfl⟩
  mix_mem' {y₁ y₂} hy₁ hy₂ α := by
    change x ≤ MixtureSpace.mix y₁ y₂ α
    rw [← MixtureSpace.mix_self x α]
    exact mix_le_mix_of_le hy₁ hy₂ α

/-- Lower contour set `{y ∈ M | y ≤ x}` as a `MixtureSubspace` of `M`. -/
def lowerContour {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M] (x : M) :
    MixtureSubspace M where
  carrier := {y : M | y ≤ x}
  nonempty' := ⟨x, le_rfl⟩
  mix_mem' {y₁ y₂} hy₁ hy₂ α := by
    change MixtureSpace.mix y₁ y₂ α ≤ x
    rw [← MixtureSpace.mix_self x α]
    exact mix_le_mix_of_le hy₁ hy₂ α

@[simp]
theorem mem_upperContour_iff {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M]
    (x y : M) : y ∈ upperContour x ↔ x ≤ y :=
  Iff.rfl

@[simp]
theorem mem_lowerContour_iff {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M]
    (x y : M) : y ∈ lowerContour x ↔ y ≤ x :=
  Iff.rfl

private theorem mixDim_lt_aleph0_of_injective_affine
    {M : Type u} {W : Type v} [MixtureSpace M] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (f : M → W) (hf_inj : Function.Injective f)
    (hf_mix : ∀ (x y : M) (α : unitInterval),
      f (MixtureSpace.mix x y α) = (α : ℝ) • f x + (1 - (α : ℝ)) • f y) :
    mixDim M < Cardinal.aleph0 := by
  let e := EfficientEmbedding.canonicalEfficientEmbedding M
  let V := EfficientEmbedding.EfficientVectorSpace M
  let L : V →ₗ[ℝ] W := e.linearExtendOfMix f hf_mix
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rcases e.eq_pos_smul_sub v with ⟨l, hl, x, y, rfl⟩
    rw [map_smul, e.linearExtendOfMix_sub, smul_eq_zero] at hv
    rcases hv with hl0 | hxy
    · exact absurd hl0 hl.ne'
    · have hfx : f x = f y := sub_eq_zero.mp hxy
      have hxy' : x = y := hf_inj hfx
      subst hxy'
      simp
  have : Module.Finite ℝ V := Module.Finite.of_injective L hLinj
  rw [mixDim_eq_rank e]
  exact Module.rank_lt_aleph0 ℝ V

/-- Every upper contour set `{q | p₀ ≤ q}` in `Klee2Space b i₀` has finite mixture dimension
(`main.tex` line 1349). -/
theorem klee2_upperContour_mixDim_lt_aleph0
    {V : Type u} {ι : Type v} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (i₀ : ι) (p₀ : Klee2Space b i₀) :
    mixDim (upperContour p₀) < Cardinal.aleph0 := by
  classical
  have hfin : FiniteDimensional ℝ (kleeSubspace b i₀ (kleeActiveIndices b i₀ p₀.fst)) := by
    rw [kleeSubspace_def]
    exact FiniteDimensional.span_of_finite ℝ
      (((kleeActiveIndices b i₀ p₀.fst).finite_toSet.insert i₀).image b)
  let f : upperContour p₀ → kleeSubspace b i₀ (kleeActiveIndices b i₀ p₀.fst) :=
    fun q ↦ ⟨q.1.snd, by
      have hpq : q.1.fst = p₀.fst := ((klee2Space_le_iff b i₀ p₀ q.1).mp q.2).1
      rw [← hpq]
      exact q.1.snd_mem⟩
  refine mixDim_lt_aleph0_of_injective_affine f ?_ ?_
  · intro q₁ q₂ hq
    apply Subtype.ext
    apply Klee2Space.ext
    · exact (((klee2Space_le_iff b i₀ p₀ q₁.1).mp q₁.2).1).trans
        (((klee2Space_le_iff b i₀ p₀ q₂.1).mp q₂.2).1).symm
    · exact congrArg Subtype.val hq
  · intro q₁ q₂ α
    ext
    rfl

/-- Every lower contour set `{q | q ≤ p₀}` in `Klee2Space b i₀` has finite mixture dimension
(`main.tex` line 1349). -/
theorem klee2_lowerContour_mixDim_lt_aleph0
    {V : Type u} {ι : Type v} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (i₀ : ι) (p₀ : Klee2Space b i₀) :
    mixDim (lowerContour p₀) < Cardinal.aleph0 := by
  classical
  have hfin : FiniteDimensional ℝ (kleeSubspace b i₀ (kleeActiveIndices b i₀ p₀.fst)) := by
    rw [kleeSubspace_def]
    exact FiniteDimensional.span_of_finite ℝ
      (((kleeActiveIndices b i₀ p₀.fst).finite_toSet.insert i₀).image b)
  let f : lowerContour p₀ → kleeSubspace b i₀ (kleeActiveIndices b i₀ p₀.fst) :=
    fun q ↦ ⟨q.1.snd, by
      have hqp : p₀.fst = q.1.fst := ((klee2Space_le_iff b i₀ q.1 p₀).mp q.2).1
      rw [hqp]
      exact q.1.snd_mem⟩
  refine mixDim_lt_aleph0_of_injective_affine f ?_ ?_
  · intro q₁ q₂ hq
    apply Subtype.ext
    apply Klee2Space.ext
    · exact (((klee2Space_le_iff b i₀ q₁.1 p₀).mp q₁.2).1).symm.trans
        ((klee2Space_le_iff b i₀ q₂.1 p₀).mp q₂.2).1
    · exact congrArg Subtype.val hq
  · intro q₁ q₂ α
    ext
    rfl

/-- When `ι` is uncountable, `Klee2Space b i₀` violates countable domination (`CD`)
(`main.tex` line 1348). -/
theorem klee2_not_hasCountableDomination
    {V : Type u} {ι : Type v} [AddCommGroup V] [Module ℝ V]
    [Uncountable ι] (b : Module.Basis ι ℝ V) (i₀ : ι) :
    ¬ HasCountableDomination (Klee2Space b i₀) := by
  intro hCD
  have hMC : IsMixtureContinuous (Klee2Space b i₀) :=
    isOrderContinuous_imp_isMixtureContinuous_weak (klee2_isOrderContinuous b i₀)
  have hMR : HasMultiRep (Klee2Space b i₀) :=
    isMixtureContinuous_and_hasCountableDomination_imp_hasMultiRep hMC hCD
  exact klee2_not_isOrderClosed b i₀ (hasMultiRep_imp_isOrderClosed_weak hMR)

/-- Refutation of the Section 3.2 contour-dimension conjecture (`main.tex` lines 1346–1350):
even when every upper and lower contour set `{y | x ≤ y}` and `{y | y ≤ x}` has finite mixture
dimension (and even when `Con` and `MC` hold), countable domination `CD` can fail. -/
theorem not_forall_countable_contour_mixDim_imp_hasCountableDomination :
    ¬ ∀ (M : Type u) [MixtureSpace M] [Preorder M] [IsMixturePreorder M],
      (∀ x : M, mixDim (upperContour x) ≤ Cardinal.aleph0 ∧
        mixDim (lowerContour x) ≤ Cardinal.aleph0) →
      HasCountableDomination M := by
  intro h
  let V := ULift.{u} ℝ →₀ ℝ
  let b := Module.Basis.ofVectorSpace ℝ V
  let ι := Module.Basis.ofVectorSpaceIndex ℝ V
  have hrank : Cardinal.aleph0 < Module.rank ℝ V := by
    rw [rank_finsupp_self, Cardinal.aleph0_lt_lift, Cardinal.aleph0_lt_mk_iff]
    exact Equiv.ulift.symm.injective.uncountable
  have hunc : Uncountable ι := by
    rw [← Cardinal.aleph0_lt_mk_iff]
    rwa [b.mk_eq_rank'']
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  refine klee2_not_hasCountableDomination b i₀ (h (Klee2Space b i₀) fun p₀ ↦ ?_)
  exact ⟨(klee2_upperContour_mixDim_lt_aleph0 b i₀ p₀).le,
    (klee2_lowerContour_mixDim_lt_aleph0 b i₀ p₀).le⟩

end ContourSets

section TheoremTop

/-- Counterexample showing `MC ⇏ Con` in `Theorem \ref{t:top}` (`main.tex` lines 1926–1932):
Klee's cone `kleeCone b i₀` on `ULift.{u} ℝ →₀ ℝ` induces a mixture preorder satisfying `MC`
that is not order continuous (`Con`) in the mixture weak topology. -/
theorem exists_isMixtureContinuous_not_isOrderContinuous_weak :
    ∃ (M : Type u) (_ : MixtureSpace M) (P : Preorder M) (_ : @IsMixturePreorder M _ P),
      @IsMixtureContinuous M _ P ∧ ¬ @IsOrderContinuous M (mixtureWeakTopology M) _ := by
  let V := ULift.{u} ℝ →₀ ℝ
  let _ : MixtureSpace V := MixtureSpace.ofModule
  let _ : MixtureSpace.IsModuleMixtureSpace V := MixtureSpace.isModuleMixtureSpace_ofModule V
  let b := Module.Basis.ofVectorSpace ℝ V
  let ι := Module.Basis.ofVectorSpaceIndex ℝ V
  have hrank : Cardinal.aleph0 < Module.rank ℝ V := by
    rw [rank_finsupp_self, Cardinal.aleph0_lt_lift, Cardinal.aleph0_lt_mk_iff]
    exact Equiv.ulift.symm.injective.uncountable
  have hunc : Uncountable ι := by
    rw [← Cardinal.aleph0_lt_mk_iff]
    rwa [b.mk_eq_rank'']
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  let P : Preorder V := preorderOfCone (kleeCone b i₀)
  let hLin : @IsLinearPreorder V _ _ P := isLinearPreorder_preorderOfCone (kleeCone b i₀)
  let hMP : @IsMixturePreorder V MixtureSpace.ofModule P :=
    @IsLinearPreorder.toIsMixturePreorder V _ _ MixtureSpace.ofModule
      (MixtureSpace.isModuleMixtureSpace_ofModule V) P hLin
  let e := EfficientEmbedding.self V
  have hpos : (@positiveCone V V _ _ _ e P hMP : Set V) = (kleeCone b i₀ : Set V) := by
    ext v
    rw [SetLike.mem_coe, SetLike.mem_coe]
    have hv : e v - e 0 = v := by simp [e]
    calc v ∈ @positiveCone V V _ _ _ e P hMP
        ↔ e v - e 0 ∈ @positiveCone V V _ _ _ e P hMP := by rw [hv]
      _ ↔ P.le 0 v := (@le_iff_sub_mem_positiveCone V V _ _ _ e P hMP v 0).symm
      _ ↔ v ∈ kleeCone b i₀ := by
          change (@preorderOfCone V _ _ (kleeCone b i₀)).le 0 v ↔ v ∈ kleeCone b i₀
          simp
  have hMC : @IsMixtureContinuous V MixtureSpace.ofModule P := by
    rw [@isMixtureContinuous_iff_isAlgebraicallyClosed V V _ _ _ e P hMP, hpos]
    exact isAlgebraicallyClosed_kleeCone b i₀
  have hnotCon : ¬ @IsOrderContinuous V (@mixtureWeakTopology V MixtureSpace.ofModule) P := by
    intro hCon
    rw [mixtureWeakTopology_eq_weakTopology V, @isOrderContinuous_iff V (weakTopology V) P] at hCon
    have hcl0 : @IsClosed V (weakTopology V) {v : V | P.le 0 v} := (hCon 0).1
    have hset : {v : V | P.le 0 v} = (kleeCone b i₀ : Set V) := by
      ext v
      change (@preorderOfCone V _ _ (kleeCone b i₀)).le 0 v ↔ v ∈ kleeCone b i₀
      simp
    rw [hset] at hcl0
    exact not_isWeaklyClosed_kleeCone b i₀ hcl0
  exact ⟨V, MixtureSpace.ofModule, P, hMP, hMC, hnotCon⟩

/-- `MC ⇏ Con` in `Theorem \ref{t:top}`. -/
theorem not_forall_isMixtureContinuous_imp_isOrderContinuous_weak :
    ¬ ∀ (M : Type u) [MixtureSpace M] [Preorder M] [IsMixturePreorder M],
      IsMixtureContinuous M → @IsOrderContinuous M (mixtureWeakTopology M) _ := by
  intro h
  obtain ⟨M, _, P, _, hMC, hnotCon⟩ := exists_isMixtureContinuous_not_isOrderContinuous_weak.{u}
  exact hnotCon (h M hMC)

/-- Theorem `\ref{t:top}` (`main.tex` lines 944–950): for any preordered mixture space `(M, ≤)`
with the mixture weak topology, `MR → Cl → Con → MC`, and the second and third implications
(`Con → Cl` and `MC → Con`) are not reversible. -/
theorem theorem_top :
    (∀ (M : Type u) [MixtureSpace M] [Preorder M],
      HasMultiRep M → @IsOrderClosed M (mixtureWeakTopology M) _) ∧
    (∀ (M : Type u) [MixtureSpace M] [Preorder M],
      @IsOrderClosed M (mixtureWeakTopology M) _ →
        @IsOrderContinuous M (mixtureWeakTopology M) _) ∧
    (∀ (M : Type u) [MixtureSpace M] [Preorder M],
      @IsOrderContinuous M (mixtureWeakTopology M) _ → IsMixtureContinuous M) ∧
    (¬ ∀ (M : Type u) [MixtureSpace M] [Preorder M] [IsMixturePreorder M],
      @IsOrderContinuous M (mixtureWeakTopology M) _ →
        @IsOrderClosed M (mixtureWeakTopology M) _) ∧
    (¬ ∀ (M : Type u) [MixtureSpace M] [Preorder M] [IsMixturePreorder M],
      IsMixtureContinuous M → @IsOrderContinuous M (mixtureWeakTopology M) _) :=
  ⟨fun _ _ _ hMR ↦ hasMultiRep_imp_isOrderClosed_weak hMR,
    fun _ _ _ hCl ↦ isOrderClosed_imp_isOrderContinuous_weak hCl,
    fun _ _ _ hCon ↦ isOrderContinuous_imp_isMixtureContinuous_weak hCon,
    not_forall_isOrderContinuous_weak_imp_isOrderClosed_weak,
    not_forall_isMixtureContinuous_imp_isOrderContinuous_weak⟩

end TheoremTop

end Papers.arxiv_2102_06898
