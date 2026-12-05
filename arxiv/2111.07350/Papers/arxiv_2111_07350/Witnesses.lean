module

/- Source paper attribution (adapted work):
   Adapted from: Alexander L. Gavrilyuk, Klaus Metsch, and Francesco Pavese,
   "A modular equality for m-ovoids of elliptic quadrics",
   arXiv:2111.07350 (v1), https://arxiv.org/abs/2111.07350.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2111_07350.Characterization

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import TauCeti.FieldTheory.Finite.Four

/-!
# Nontrivial Intended-Domain Witnesses via Kelly's Field Reduction on $Q^-(7, 2)$ and $Q^-(7, 3)$

This module exhibits explicit nontrivial `m`-ovoids and `1`-systems on the standard models of
$Q^-(7, 2)$ and $Q^-(7, 3)$ via Kelly's field reduction from the ovoids $Q^-(3, 4)$ and
$Q^-(3, 9)$, verifying joint satisfiability of the main theorems of Gavrilyuk–Metsch–Pavese (2021)
on genuine nontrivial objects in the paper's domain:

1. **Field-reduction $1$-system construction**:
   `isOneSystem_kellyFieldReduction` transports any maximal ovoid $Q^-(3, q^2)$ along a quadratic
   field extension `F / K` whose trace pulls back the target form on $Q^-(7, q)$.
2. **$Q^-(7, 2)$ (`stdEllipticQuadricForm (K := ZMod 2) 3 1 1`)**:
   `Papers.arxiv_2111_07350.isEllipticQuadricForm_qminus7_zmod_two` and
   `Papers.arxiv_2111_07350.exists_kelly_mOvoid_qminus7_two` construct a `17`-line `1`-system, a
   nontrivial `3`-ovoid (`51` points), and its complementary `4`-ovoid (`68` points).
3. **$Q^-(7, 3)$ (`stdEllipticQuadricForm (K := ZMod 3) 3 2 0`)**:
   `Papers.arxiv_2111_07350.isEllipticQuadricForm_qminus7_zmod_three` and
   `Papers.arxiv_2111_07350.exists_kelly_mOvoid_qminus7_three` construct an `82`-line `1`-system,
   a nontrivial `4`-ovoid (`328` points), and its complementary `9`-ovoid (`738` points).
4. **Joint theorem instantiation**:
   `Papers.arxiv_2111_07350.intended_domain_joint_witness` simultaneously verifies the modular
   equality (`\ref{th:1}`), improved lower bound (`\ref{theorembound}`), $Q^-(7, 2)$
   classification, $Q^-(7, 3)$ characterization (`\ref{th:qminus73}`), and lower
   Eisfeld / De Bruyn–Suzuki spectral bound equality on both nontrivial examples.

## Main declarations

- `Papers.arxiv_2111_07350.isEllipticQuadricForm_qminus7_zmod_two`,
  `Papers.arxiv_2111_07350.exists_kelly_mOvoid_qminus7_two`,
  `Papers.arxiv_2111_07350.isEllipticQuadricForm_qminus7_zmod_three`,
  `Papers.arxiv_2111_07350.exists_kelly_mOvoid_qminus7_three`,
  `Papers.arxiv_2111_07350.intended_domain_joint_witness`.

## Source correspondence

- `text12.tex` (`\label{sect:intro}`, Remark `\ref{rm:1}`,
  lines 79–90; `\label{sect:ineq}`, lines 934–1017).

## Formalization Notes

None.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization
open Polynomial

namespace Papers.arxiv_2111_07350

open Projectivization

/-! ### 1. Generic Kelly field-reduction lemma -/

section KellyFieldReduction

private lemma polar_trace_comp_eq {K F V : Type*} [Field K] [Field F] [Algebra K F]
    [AddCommGroup V] [Module K V] {α β : F} {Q_K : QuadraticForm K V}
    (e : (Fin 4 → F) ≃ₗ[K] V)
    (hcomp : ∀ v : Fin 4 → F, Q_K (e v) = Algebra.trace K F (ellipticFourForm α β v))
    (u v : Fin 4 → F) :
    QuadraticMap.polar Q_K (e u) (e v) =
      Algebra.trace K F (QuadraticMap.polar (ellipticFourForm α β) u v) := by
  simp only [QuadraticMap.polar, ← map_add, hcomp, ← map_sub]

private lemma eq_mk_of_mem_submodule {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {P : ℙ F V} {v : V} (hv : v ≠ 0) (hm : v ∈ P.submodule) : P = mk F v hv := by
  rw [P.submodule_eq, Submodule.mem_span_singleton] at hm
  obtain ⟨c, hc⟩ := hm
  rw [← P.mk_rep]
  exact ((mk_eq_mk_iff' F v P.rep hv P.rep_ne_zero).mpr ⟨c, hc⟩).symm

private lemma isOneSystem_kellyFieldReduction
    {K F V : Type*} [Field K] [Finite K] [Field F] [Finite F] [Algebra K F]
    [AddCommGroup V] [Module K V]
    (hfin : Module.finrank K F = 2)
    (htr : ∃ z : F, Algebra.trace K F z ≠ 0)
    {α β : F} (han : (anisoBinaryForm α β).Anisotropic)
    {Q_K : QuadraticForm K V} (hQK : IsEllipticQuadricForm 3 Q_K)
    (e : (Fin 4 → F) ≃ₗ[K] V)
    (hcomp : ∀ v : Fin 4 → F, Q_K (e v) = Algebra.trace K F (ellipticFourForm α β v)) :
    IsOneSystem Q_K
      (Set.range fun P : projectiveQuadric (ellipticFourForm α β) ↦
        ((P.1.submodule.restrictScalars K).map e.toLinearMap).projectivization) := by
  have : FiniteDimensional K V := hQK.finiteDimensional
  have : Finite V := Module.finite_of_finite K
  have : Finite (ℙ K V) := Quotient.finite _
  have : Finite (ℙ F (Fin 4 → F)) := Quotient.finite _
  let Q_F := ellipticFourForm α β
  let kellyLine : projectiveQuadric Q_F → Projectivization.Subspace K V := fun P ↦
    ((P.1.submodule.restrictScalars K).map e.toLinearMap).projectivization
  let L : Set (Projectivization.Subspace K V) := Set.range kellyLine
  have hsub_eq : ∀ P : projectiveQuadric Q_F,
      (kellyLine P).submodule = (P.1.submodule.restrictScalars K).map e.toLinearMap :=
    fun P ↦ Subspace.submodule.apply_symm_apply _
  have hdim_kelly : ∀ P : projectiveQuadric Q_F,
      Module.finrank K (kellyLine P).submodule = 2 := fun P ↦ by
    rw [hsub_eq, LinearEquiv.finrank_map_eq]
    have : Module.Finite K F := Module.finite_of_finrank_pos (by rw [hfin]; omega)
    have : Module.Finite F P.1.submodule :=
      Module.finite_of_finrank_pos (by rw [P.1.finrank_submodule]; omega)
    have hm := Module.finrank_mul_finrank K F P.1.submodule
    rw [hfin, P.1.finrank_submodule, mul_one] at hm
    exact hm.symm
  have hlines : ∀ ℓ ∈ L, IsQuadricLine Q_K ℓ := by
    rintro _ ⟨P, rfl⟩
    refine isQuadricLine_iff.mpr ⟨hdim_kelly P, ?_⟩
    rw [subset_projectiveQuadric_iff_isTotallyIsotropic, QuadraticMap.isTotallyIsotropic_iff]
    intro y hy
    rw [hsub_eq, Submodule.mem_map] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    change Q_K (e v) = 0
    rw [hcomp, mem_projectiveQuadric_iff.mp P.2 v hv, map_zero]
  have hkelly_inj : Function.Injective kellyLine := by
    intro P₁ P₂ h
    have hsub : (kellyLine P₁).submodule = (kellyLine P₂).submodule :=
      congrArg Subspace.submodule h
    have hmem : e P₁.1.rep ∈ (P₂.1.submodule.restrictScalars K).map e.toLinearMap := by
      rw [← hsub_eq P₂, ← hsub, hsub_eq P₁]
      exact Submodule.mem_map_of_mem (P₁.1.submodule_eq ▸ Submodule.mem_span_singleton_self _)
    rw [Submodule.mem_map] at hmem
    obtain ⟨v, hv, hev⟩ := hmem
    have hrep : P₁.1.rep ∈ P₂.1.submodule := e.injective hev ▸ hv
    have hle : P₁.1.submodule ≤ P₂.1.submodule := by
      rw [P₁.1.submodule_eq, Submodule.span_singleton_le_iff_mem]
      exact hrep
    have : Module.Finite F P₁.1.submodule :=
      Module.finite_of_finrank_pos (by rw [P₁.1.finrank_submodule]; omega)
    have : Module.Finite F P₂.1.submodule :=
      Module.finite_of_finrank_pos (by rw [P₂.1.finrank_submodule]; omega)
    have hmod := Submodule.eq_of_le_of_finrank_eq hle
      (by rw [P₁.1.finrank_submodule, P₂.1.finrank_submodule])
    exact Subtype.ext (Projectivization.submodule_injective hmod)
  have hcardF : Nat.card F = Nat.card K ^ 2 := by
    cases nonempty_fintype K
    cases nonempty_fintype F
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := K) (V := F), hfin]
  have hLcard : L.ncard = Nat.card K ^ 4 + 1 := by
    rw [Set.ncard_range_of_injective hkelly_inj, Nat.card_coe_set_eq,
      ncard_projectiveQuadric_ellipticFourForm han, hcardF]
    ring
  have hdisj : L.PairwiseDisjoint (fun ℓ ↦ (ℓ : Set (ℙ K V))) := by
    rintro _ ⟨P₁, rfl⟩ _ ⟨P₂, rfl⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    intro R hR₁ hR₂
    have hPne : P₁ ≠ P₂ := fun h ↦ hne (congrArg kellyLine h)
    have hv₁_mem : R.rep ∈ (kellyLine P₁).submodule :=
      (Subspace.mem_submodule_iff (kellyLine P₁) R.rep_ne_zero).mpr (by rwa [R.mk_rep])
    have hv₂_mem : R.rep ∈ (kellyLine P₂).submodule :=
      (Subspace.mem_submodule_iff (kellyLine P₂) R.rep_ne_zero).mpr (by rwa [R.mk_rep])
    rw [hsub_eq, Submodule.mem_map] at hv₁_mem hv₂_mem
    obtain ⟨v₁, hv₁, he₁⟩ := hv₁_mem
    obtain ⟨v₂, hv₂, he₂⟩ := hv₂_mem
    have hv_eq : v₁ = v₂ := e.injective (he₁.trans he₂.symm)
    have hv₁0 : v₁ ≠ 0 := fun h0 ↦ R.rep_ne_zero (by rw [← he₁, h0, map_zero])
    have hP₁ : P₁.1 = mk F v₁ hv₁0 := eq_mk_of_mem_submodule hv₁0 hv₁
    have hP₂ : P₂.1 = mk F v₁ hv₁0 := eq_mk_of_mem_submodule hv₁0 (hv_eq ▸ hv₂)
    exact hPne (Subtype.ext (hP₁.trans hP₂.symm))
  have hplane : ∀ ℓ ∈ L, ∀ π : Projectivization.Subspace K V, Module.finrank K π.submodule = 3 →
      (π : Set (ℙ K V)) ⊆ projectiveQuadric Q_K → ℓ ≤ π →
      ∀ ℓ' ∈ L, ℓ' ≠ ℓ → Disjoint (π : Set (ℙ K V)) (ℓ' : Set (ℙ K V)) := by
    rintro _ ⟨P₁, rfl⟩ π _ hπQ hℓπ _ ⟨P₂, rfl⟩ hne
    have hPne : P₁ ≠ P₂ := fun h ↦ hne (congrArg kellyLine h.symm)
    rw [Set.disjoint_left]
    intro R hRπ hRℓ₂
    have hRrep_π : R.rep ∈ π.submodule :=
      (Subspace.mem_submodule_iff π R.rep_ne_zero).mpr (by rwa [R.mk_rep])
    have hRrep_ℓ₂ : R.rep ∈ (kellyLine P₂).submodule :=
      (Subspace.mem_submodule_iff (kellyLine P₂) R.rep_ne_zero).mpr (by rwa [R.mk_rep])
    rw [hsub_eq, Submodule.mem_map] at hRrep_ℓ₂
    obtain ⟨v₂, hv₂, he₂⟩ := hRrep_ℓ₂
    have hv₂0 : v₂ ≠ 0 := fun h0 ↦ R.rep_ne_zero (by rw [← he₂, h0, map_zero])
    have hP₂_eq : P₂.1 = mk F v₂ hv₂0 := eq_mk_of_mem_submodule hv₂0 hv₂
    have hπTI : Q_K.IsTotallyIsotropic π.submodule :=
      subset_projectiveQuadric_iff_isTotallyIsotropic.mp hπQ
    have hpol_tr : ∀ c : F,
        Algebra.trace K F (c * QuadraticMap.polar Q_F P₁.1.rep v₂) = 0 := fun c ↦ by
      have hc_mem : c • P₁.1.rep ∈ P₁.1.submodule :=
        P₁.1.submodule.smul_mem c (P₁.1.submodule_eq ▸ Submodule.mem_span_singleton_self _)
      have he_mem : e (c • P₁.1.rep) ∈ π.submodule := by
        refine (Subspace.submodule.monotone hℓπ) ?_
        rw [hsub_eq]
        exact Submodule.mem_map_of_mem hc_mem
      have hpolK : QuadraticMap.polar Q_K (e (c • P₁.1.rep)) (e v₂) = 0 :=
        hπTI.polar_eq_zero he_mem (he₂.symm ▸ hRrep_π)
      rw [polar_trace_comp_eq e hcomp, QuadraticMap.polar_smul_left, smul_eq_mul] at hpolK
      exact hpolK
    have hpolF : QuadraticMap.polar Q_F P₁.1.rep v₂ = 0 := by
      by_contra hnz
      obtain ⟨z₀, hz₀⟩ := htr
      have h0 := hpol_tr (z₀ * (QuadraticMap.polar Q_F P₁.1.rep v₂)⁻¹)
      rw [mul_assoc, inv_mul_cancel₀ hnz, mul_one] at h0
      exact hz₀ h0
    have hpo := isPartialOvoid_projectiveQuadric_ellipticFourForm han
    refine hpo.2 P₁.1 P₁.2 P₂.1 P₂.2 (Subtype.coe_ne_coe.mpr hPne) ?_
    rw [hP₂_eq, ← P₁.1.mk_rep, arePolarOrthogonal_mk_iff P₁.1.rep_ne_zero hv₂0]
    exact hpolF
  exact isOneSystem_iff.mpr ⟨inferInstance, hlines, hLcard, hdisj, hplane⟩

end KellyFieldReduction

/-! ### 2. Nontrivial Kelly `3`-ovoid and `4`-ovoid on $Q^-(7, 2)$ -/

section QMinus7TwoWitness

private lemma anisotropic_anisoBinaryForm_one_one_zmod_two :
    (anisoBinaryForm (1 : ZMod 2) 1).Anisotropic := by
  rintro ⟨x, y⟩ hxy
  rw [anisoBinaryForm_apply] at hxy
  fin_cases x <;> fin_cases y
  · rfl
  · exact absurd hxy (by decide)
  · exact absurd hxy (by decide)
  · exact absurd hxy (by decide)

/-- The standard coordinate form `stdEllipticQuadricForm (K := ZMod 2) 3 1 1` is an elliptic
quadric form of rank `3` representing $Q^-(7, 2)$. -/
theorem isEllipticQuadricForm_qminus7_zmod_two :
    IsEllipticQuadricForm 3 (stdEllipticQuadricForm (K := ZMod 2) 3 1 1) :=
  isEllipticQuadricForm_stdEllipticQuadricForm 3 (by decide)
    anisotropic_anisoBinaryForm_one_one_zmod_two

private lemma anisotropic_gf4 {F : Type*} [Field F] [Finite F] (hF4 : Nat.card F = 4)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) : (anisoBinaryForm ω 1).Anisotropic := by
  classical
  cases nonempty_fintype F
  have h2 : (2 : F) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hF4
  have h01 := (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF4).mp hω
  have huniv := TauCeti.univ_eq_zero_one_root_sq hF4 hω
  have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  intro ⟨z, t⟩ hzt
  rw [anisoBinaryForm_apply] at hzt
  by_cases hz : z = 0
  · subst hz
    exact Prod.ext rfl (by simpa using hzt)
  · exfalso
    set x : F := t / z
    have hx_eq : x ^ 2 + x + ω = 0 := by
      have hm : z ^ 2 * (x ^ 2 + x + ω) = 0 := by
        calc z ^ 2 * (x ^ 2 + x + ω)
            = z ^ 2 * ((t / z) ^ 2 + (t / z) + ω) := rfl
          _ = t ^ 2 - 1 * z * t - ω * z ^ 2 + 2 * (z * t) + 2 * (ω * z ^ 2) := by
              field_simp [hz]; ring
          _ = 0 := by rw [hzt, h2]; ring
      exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero 2 hz)
    have hmem : x ∈ ({0, 1, ω, ω ^ 2} : Finset F) := by rw [← huniv]; exact Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hx | hx | hx | hx <;> rw [hx] at hx_eq
    · exact h01.1 (by simpa using hx_eq)
    · apply h01.1
      linear_combination hx_eq - h2
    · apply h01.1
      have hsq : ω ^ 2 = 0 := by linear_combination hx_eq - ω * h2
      exact sq_eq_zero_iff.mp hsq
    · apply h01.2
      have h4 : (ω ^ 2) ^ 2 = ω := by linear_combination ω * hω3
      linear_combination hx_eq - h4 - hω

private lemma trace_gf4_basis {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hF4 : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    Algebra.trace (ZMod 2) F 1 = 0 ∧
    Algebra.trace (ZMod 2) F ω = 1 ∧
    Algebra.trace (ZMod 2) F (ω ^ 2) = 1 ∧
    Algebra.trace (ZMod 2) F (ω ^ 3) = 0 := by
  have h2 : (2 : F) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hF4
  have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have inj := (algebraMap (ZMod 2) F).injective
  have htr1 : Algebra.trace (ZMod 2) F 1 = 0 := inj <| by
    rw [TauCeti.algebraMap_trace_eq_add_sq_of_natCard_eq_four hF4, map_zero]
    linear_combination h2
  have htrω : Algebra.trace (ZMod 2) F ω = 1 := inj <| by
    rw [TauCeti.algebraMap_trace_eq_add_sq_of_natCard_eq_four hF4, map_one]
    linear_combination hω - h2
  have htrω2 : Algebra.trace (ZMod 2) F (ω ^ 2) = 1 := inj <| by
    rw [TauCeti.algebraMap_trace_eq_add_sq_of_natCard_eq_four hF4, map_one]
    linear_combination ω * hω3 + hω - h2
  exact ⟨htr1, htrω, htrω2, by rw [hω3, htr1]⟩

private noncomputable def gf4LinearEquiv {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hF4 : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    F ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2) where
  toAddEquiv := (TauCeti.zmodTwoProdAddEquiv hF4 hω).symm
  map_smul' c x := by
    fin_cases c
    · change (TauCeti.zmodTwoProdAddEquiv hF4 hω).symm ((0 : ZMod 2) • x) =
        (0 : ZMod 2) • (TauCeti.zmodTwoProdAddEquiv hF4 hω).symm x
      rw [zero_smul, map_zero, zero_smul]
    · change (TauCeti.zmodTwoProdAddEquiv hF4 hω).symm ((1 : ZMod 2) • x) =
        (1 : ZMod 2) • (TauCeti.zmodTwoProdAddEquiv hF4 hω).symm x
      rw [one_smul, one_smul]

private lemma gf4LinearEquiv_apply {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hF4 : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (x : F) :
    gf4LinearEquiv hF4 hω x = (TauCeti.zmodTwoProdAddEquiv hF4 hω).symm x := rfl

private lemma gf4LinearEquiv_reconstruct {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hF4 : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (x : F) :
    x = algebraMap (ZMod 2) F (gf4LinearEquiv hF4 hω x).1 +
      algebraMap (ZMod 2) F (gf4LinearEquiv hF4 hω x).2 * ω := by
  have h1 : x = ((TauCeti.zmodTwoProdAddEquiv hF4 hω).symm x).1.val +
      ((TauCeti.zmodTwoProdAddEquiv hF4 hω).symm x).2.val * ω := by
    calc x = TauCeti.zmodTwoProdAddEquiv hF4 hω
          ((TauCeti.zmodTwoProdAddEquiv hF4 hω).symm x) :=
          ((TauCeti.zmodTwoProdAddEquiv hF4 hω).apply_symm_apply x).symm
      _ = _ := TauCeti.zmodTwoProdAddEquiv_apply hF4 hω _ _
  have hval : ∀ c : ZMod 2, (c.val : F) = algebraMap (ZMod 2) F c := fun c ↦ by
    rw [← map_natCast (algebraMap (ZMod 2) F), ZMod.natCast_zmod_val]
  rw [gf4LinearEquiv_apply, ← hval, ← hval]
  exact h1

private noncomputable def kellyEquivTwo {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hF4 : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (Fin 4 → F) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  let s := gf4LinearEquiv hF4 hω
  { toFun := fun v ↦
      ![(s (v 0)).1, (s (v 3)).2, (s (v 0)).2, (s (v 3)).1 + (s (v 3)).2,
        (s (v 1)).2, (s (v 2)).1 + (s (v 2)).2, (s (v 1)).1, (s (v 2)).2]
    invFun := fun y ↦ ![s.symm (y 0, y 2), s.symm (y 6, y 4),
      s.symm (y 5 + y 7, y 7), s.symm (y 3 + y 1, y 1)]
    left_inv := fun v ↦ by
      have h2z : ∀ a b : ZMod 2, a + b + b = a := by decide
      ext i
      fin_cases i <;>
        simp [h2z, LinearEquiv.symm_apply_apply]
    right_inv := fun y ↦ by
      have h2z : ∀ a b : ZMod 2, a + b + b = a := by decide
      ext j
      fin_cases j <;>
        simp [h2z, LinearEquiv.apply_symm_apply]
    map_add' := fun u v ↦ by ext j; fin_cases j <;> simp [map_add, add_add_add_comm]
    map_smul' := fun c u ↦ by ext j; fin_cases j <;> simp [map_smul, mul_add] }

private lemma kellyEquivTwo_trace_comp {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hF4 : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (v : Fin 4 → F) :
    stdEllipticQuadricForm (K := ZMod 2) 3 1 1 (kellyEquivTwo hF4 hω v) =
      Algebra.trace (ZMod 2) F (ellipticFourForm ω 1 v) := by
  let s := gf4LinearEquiv hF4 hω
  set a₀ := (s (v 0)).1; set b₀ := (s (v 0)).2
  set z₁ := (s (v 1)).1; set t₁ := (s (v 1)).2
  set z₂ := (s (v 2)).1; set t₂ := (s (v 2)).2
  set a₃ := (s (v 3)).1; set b₃ := (s (v 3)).2
  have hv0 := gf4LinearEquiv_reconstruct hF4 hω (v 0)
  have hv1 := gf4LinearEquiv_reconstruct hF4 hω (v 1)
  have hv2 := gf4LinearEquiv_reconstruct hF4 hω (v 2)
  have hv3 := gf4LinearEquiv_reconstruct hF4 hω (v 3)
  obtain ⟨htr1, htrω, htrω2, htrω3⟩ := trace_gf4_basis hF4 hω
  let tr := Algebra.trace (ZMod 2) F
  have hsm : ∀ (c : ZMod 2) (x : F),
      algebraMap (ZMod 2) F c * x = c • x := fun c x ↦ (Algebra.smul_def c x).symm
  have htr_cast : ∀ c : ZMod 2, tr (algebraMap (ZMod 2) F c) = 0 := fun c ↦ by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (LinearMap.map_smul tr c 1).trans (by rw [htr1, smul_zero])
  have htr_cω : ∀ c : ZMod 2, tr (algebraMap (ZMod 2) F c * ω) = c := fun c ↦ by
    rw [hsm]; exact (LinearMap.map_smul tr c ω).trans (by rw [htrω, smul_eq_mul, mul_one])
  have htr_cω2 : ∀ c : ZMod 2, tr (algebraMap (ZMod 2) F c * ω ^ 2) = c := fun c ↦ by
    rw [hsm]; exact (LinearMap.map_smul tr c (ω ^ 2)).trans (by rw [htrω2, smul_eq_mul, mul_one])
  have htr_cω3 : ∀ c : ZMod 2, tr (algebraMap (ZMod 2) F c * ω ^ 3) = 0 := fun c ↦ by
    rw [hsm]; exact (LinearMap.map_smul tr c (ω ^ 3)).trans (by rw [htrω3, smul_zero])
  have hexp : ellipticFourForm ω 1 v =
      algebraMap (ZMod 2) F (z₂ ^ 2 - z₁ * z₂ - a₀ * a₃) +
      algebraMap (ZMod 2) F (2 * z₂ * t₂ - z₁ * t₂ - t₁ * z₂ - z₁ ^ 2 -
        a₀ * b₃ - b₀ * a₃) * ω +
      algebraMap (ZMod 2) F (t₂ ^ 2 - t₁ * t₂ - 2 * z₁ * t₁ - b₀ * b₃) * ω ^ 2 -
      algebraMap (ZMod 2) F (t₁ ^ 2) * ω ^ 3 := by
    rw [ellipticFourForm_apply, hv0, hv1, hv2, hv3]
    simp only [map_sub, map_mul, map_pow, map_ofNat, a₀, b₀, z₁, t₁, z₂, t₂, a₃, b₃]
    ring
  change _ = tr (ellipticFourForm ω 1 v)
  rw [hexp, map_sub, map_add, map_add, htr_cast, htr_cω, htr_cω2, htr_cω3, zero_add, sub_zero]
  rw [stdEllipticQuadricForm_apply, Fin.sum_univ_three, anisoBinaryForm_apply]
  have he0 : kellyEquivTwo hF4 hω v ⟨2 * ↑(0 : Fin 3), by omega⟩ = a₀ := rfl
  have he1 : kellyEquivTwo hF4 hω v ⟨2 * ↑(0 : Fin 3) + 1, by omega⟩ = b₃ := rfl
  have he2 : kellyEquivTwo hF4 hω v ⟨2 * ↑(1 : Fin 3), by omega⟩ = b₀ := rfl
  have he3 : kellyEquivTwo hF4 hω v ⟨2 * ↑(1 : Fin 3) + 1, by omega⟩ = a₃ + b₃ := rfl
  have he4 : kellyEquivTwo hF4 hω v ⟨2 * ↑(2 : Fin 3), by omega⟩ = t₁ := rfl
  have he5 : kellyEquivTwo hF4 hω v ⟨2 * ↑(2 : Fin 3) + 1, by omega⟩ = z₂ + t₂ := rfl
  have he6 : kellyEquivTwo hF4 hω v ⟨2 * 3, by omega⟩ = z₁ := rfl
  have he7 : kellyEquivTwo hF4 hω v ⟨2 * 3 + 1, by omega⟩ = t₂ := rfl
  rw [he0, he1, he2, he3, he4, he5, he6, he7]
  have hZ2_sq : ∀ c : ZMod 2, c ^ 2 = c := by decide
  have hZ2_2 : (2 : ZMod 2) = 0 := rfl
  simp only [hZ2_2, zero_mul, hZ2_sq]
  linear_combination (a₀ * b₃ + b₃ * b₀ + b₀ * a₃ + t₁ * z₂ + t₁ * t₂) * hZ2_2

/-- Concrete Kelly field reduction constructing a `1`-system, nontrivial `3`-ovoid (`51` points),
and nontrivial `4`-ovoid (`68` points) on $Q^-(7, 2)$ (`stdEllipticQuadricForm 3 1 1`). -/
theorem exists_kelly_mOvoid_qminus7_two :
    let Q := stdEllipticQuadricForm (K := ZMod 2) 3 1 1
    ∃ (L : Set (Projectivization.Subspace (ZMod 2) (Fin 8 → ZMod 2)))
      (O₃ O₄ : Set (ℙ (ZMod 2) (Fin 8 → ZMod 2))),
      IsOneSystem Q L ∧
      O₃ = ⋃ ℓ ∈ L, (ℓ : Set (ℙ (ZMod 2) (Fin 8 → ZMod 2))) ∧
      IsMOvoid Q O₃ 3 ∧ O₃.Nonempty ∧ O₃ ≠ projectiveQuadric Q ∧ O₃.ncard = 51 ∧
      O₄ = projectiveQuadric Q \ O₃ ∧
      IsMOvoid Q O₄ 4 ∧ O₄.Nonempty ∧ O₄ ≠ projectiveQuadric Q ∧ O₄.ncard = 68 := by
  classical
  let F := GaloisField 2 2
  have hF4 : Nat.card F = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hF4
  have han : (anisoBinaryForm ω 1).Anisotropic := anisotropic_gf4 hF4 hω
  let e := kellyEquivTwo hF4 hω
  have hfin : Module.finrank (ZMod 2) F = 2 := by
    let := Fintype.ofFinite F
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_zmod, hF4] at hc
    exact Nat.pow_right_injective (by decide) hc.symm
  have htrω := (trace_gf4_basis hF4 hω).2.1
  have hQ2 := isEllipticQuadricForm_qminus7_zmod_two
  have hL := isOneSystem_kellyFieldReduction hfin ⟨ω, by rw [htrω]; exact one_ne_zero⟩
    han hQ2 e (kellyEquivTwo_trace_comp hF4 hω)
  let Q := stdEllipticQuadricForm (K := ZMod 2) 3 1 1
  let L := Set.range fun P : projectiveQuadric (ellipticFourForm ω 1) ↦
    ((P.1.submodule.restrictScalars (ZMod 2)).map e.toLinearMap).projectivization
  let O₃ := ⋃ ℓ ∈ L, (ℓ : Set (ℙ (ZMod 2) (Fin 8 → ZMod 2)))
  let O₄ := projectiveQuadric Q \ O₃
  have hO₃ : IsMOvoid Q O₃ 3 := by
    have hraw := isMOvoid_biUnion_of_isOneSystem hQ2 hL
    rw [Nat.card_zmod] at hraw
    exact hraw
  have hO₄ : IsMOvoid Q O₄ 4 := by
    have hgen : generatorPointCard (Nat.card (ZMod 2)) 3 = 7 := by
      rw [Nat.card_zmod, generatorPointCard_def]; decide
    have hraw := hO₃.sdiff hQ2
    rw [hgen] at hraw
    exact hraw
  have hnt₃ : O₃.Nonempty ∧ O₃ ≠ projectiveQuadric Q :=
    (hO₃.nontrivial_iff hQ2).mpr ⟨by omega, by
      rw [Nat.card_zmod, generatorPointCard_def]; decide⟩
  have hnt₄ : O₄.Nonempty ∧ O₄ ≠ projectiveQuadric Q :=
    (hO₄.nontrivial_iff hQ2).mpr ⟨by omega, by
      rw [Nat.card_zmod, generatorPointCard_def]; decide⟩
  have hO₃_card : O₃.ncard = 51 := by rw [hO₃.ncard_eq hQ2, Nat.card_zmod]; norm_num
  have hO₄_card : O₄.ncard = 68 := by rw [hO₄.ncard_eq hQ2, Nat.card_zmod]; norm_num
  exact ⟨L, O₃, O₄, hL, rfl, hO₃, hnt₃.1, hnt₃.2, hO₃_card, rfl, hO₄, hnt₄.1, hnt₄.2, hO₄_card⟩

end QMinus7TwoWitness

/-! ### 3. Nontrivial Kelly `4`-ovoid and `9`-ovoid on $Q^-(7, 3)$ -/

section QMinus7ThreeWitness

private lemma anisotropic_anisoBinaryForm_two_zero_zmod_three :
    (anisoBinaryForm (2 : ZMod 3) 0).Anisotropic := by
  rintro ⟨x, y⟩ hxy
  rw [anisoBinaryForm_apply] at hxy
  fin_cases x <;> fin_cases y <;> first | rfl | exact absurd hxy (by decide)

/-- The standard coordinate form `stdEllipticQuadricForm (K := ZMod 3) 3 2 0` is an elliptic
quadric form of rank `3` representing $Q^-(7, 3)$. -/
theorem isEllipticQuadricForm_qminus7_zmod_three :
    IsEllipticQuadricForm 3 (stdEllipticQuadricForm (K := ZMod 3) 3 2 0) :=
  isEllipticQuadricForm_stdEllipticQuadricForm 3 (by decide)
    anisotropic_anisoBinaryForm_two_zero_zmod_three

private lemma exists_sq_eq_neg_one_gf9 : ∃ i : GaloisField 3 2, i ^ 2 = -1 := by
  have : CharP (GaloisField 3 2) 3 :=
    (Algebra.charP_iff (ZMod 3) (GaloisField 3 2) 3).mp inferInstance
  let := Fintype.ofFinite (GaloisField 3 2)
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
    norm_num
  have hchar : ringChar (GaloisField 3 2) = 3 := ringChar.eq_iff.mpr inferInstance
  have h3 : (3 : GaloisField 3 2) = 0 := by simpa using CharP.cast_eq_zero (GaloisField 3 2) 3
  have hneg1 : (-1 : GaloisField 3 2) ≠ 0 := fun h ↦ by
    have h2 : (2 : GaloisField 3 2) = 0 := by linear_combination h3 + h
    exact one_ne_zero (by linear_combination h3 - h2)
  have hsq : IsSquare (-1 : GaloisField 3 2) :=
    (FiniteField.isSquare_iff (by rw [hchar]; decide) hneg1).mpr (by rw [hcard]; norm_num)
  obtain ⟨i, hi⟩ := hsq
  exact ⟨i, by rw [sq, ← hi]⟩

private lemma not_isSquare_one_add_gf9 {i : GaloisField 3 2} (hi : i ^ 2 = -1) :
    ¬ IsSquare (1 + i) := by
  have : CharP (GaloisField 3 2) 3 :=
    (Algebra.charP_iff (ZMod 3) (GaloisField 3 2) 3).mp inferInstance
  let := Fintype.ofFinite (GaloisField 3 2)
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
    norm_num
  have h3 : (3 : GaloisField 3 2) = 0 := by simpa using CharP.cast_eq_zero (GaloisField 3 2) 3
  have hne : (1 + i : GaloisField 3 2) ≠ 0 := fun h0 ↦ by
    have h2 : (2 : GaloisField 3 2) = 0 := by linear_combination -(i - 1) * h0 + hi
    exact one_ne_zero (by linear_combination h3 - h2)
  rintro ⟨z, hz⟩
  have hz0 : z ≠ 0 := fun h0 ↦ hne (by rw [hz, h0, mul_zero])
  have hz8 : z ^ 8 = 1 := by
    simpa [hcard] using FiniteField.pow_card_sub_one_eq_one z hz0
  have hpow4 : (1 + i) ^ 4 = -1 := by
    calc (1 + i) ^ 4 = (2 * i + (i ^ 2 + 1)) ^ 2 := by ring
      _ = (2 * i + (-1 + 1)) ^ 2 := by rw [hi]
      _ = 4 * i ^ 2 := by ring
      _ = 4 * (-1) := by rw [hi]
      _ = -1 := by linear_combination -h3
  have h1 : (-1 : GaloisField 3 2) = 1 := by
    calc (-1 : GaloisField 3 2) = (1 + i) ^ 4 := hpow4.symm
      _ = (z * z) ^ 4 := by rw [hz]
      _ = z ^ 8 := by ring
      _ = 1 := hz8
  have h2 : (2 : GaloisField 3 2) = 0 := by linear_combination -h1
  exact one_ne_zero (by linear_combination h3 - h2)

private lemma anisotropic_gf9 {i : GaloisField 3 2} (hi : i ^ 2 = -1) :
    (anisoBinaryForm (1 + i) 0).Anisotropic := by
  have hnsq := not_isSquare_one_add_gf9 hi
  rintro ⟨z, t⟩ hzt
  rw [anisoBinaryForm_apply, zero_mul, zero_mul, sub_zero] at hzt
  by_cases hz : z = 0
  · subst hz
    exact Prod.ext rfl (by simpa using hzt)
  · exfalso
    refine hnsq ⟨t / z, ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hz)]
    linear_combination -hzt

private noncomputable def gf9LinearEquiv {i : GaloisField 3 2} (hi : i ^ 2 = -1) :
    GaloisField 3 2 ≃ₗ[ZMod 3] (ZMod 3 × ZMod 3) := by
  let de : (ZMod 3 × ZMod 3) →ₗ[ZMod 3] GaloisField 3 2 :=
    { toFun := fun p ↦ algebraMap (ZMod 3) (GaloisField 3 2) p.1 +
        algebraMap (ZMod 3) (GaloisField 3 2) p.2 * i
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun c p ↦ by
        simp only [RingHom.id_apply]
        change algebraMap (ZMod 3) (GaloisField 3 2) (c * p.1) +
            algebraMap (ZMod 3) (GaloisField 3 2) (c * p.2) * i =
          c • (algebraMap (ZMod 3) (GaloisField 3 2) p.1 +
            algebraMap (ZMod 3) (GaloisField 3 2) p.2 * i)
        rw [map_mul, map_mul, Algebra.smul_def]
        ring }
  have hinj : Function.Injective de := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    change algebraMap (ZMod 3) (GaloisField 3 2) a +
      algebraMap (ZMod 3) (GaloisField 3 2) b * i = 0 at hab
    by_cases hb : b = 0
    · subst hb
      simp only [map_zero, zero_mul, add_zero] at hab
      exact Prod.ext ((algebraMap (ZMod 3) (GaloisField 3 2)).injective (by simpa using hab)) rfl
    · exfalso
      have hsq : (-1 : ZMod 3) = (-a * b⁻¹) ^ 2 := by
        apply (algebraMap (ZMod 3) (GaloisField 3 2)).injective
        have hbi : i = algebraMap (ZMod 3) (GaloisField 3 2) (-a * b⁻¹) := by
          have hbF : algebraMap (ZMod 3) (GaloisField 3 2) b ≠ 0 :=
            fun h ↦ hb ((algebraMap (ZMod 3) (GaloisField 3 2)).injective (by simpa using h))
          have h1 : algebraMap (ZMod 3) (GaloisField 3 2) b *
              (i - algebraMap (ZMod 3) (GaloisField 3 2) (-a * b⁻¹)) = 0 := by
            simp only [map_mul, map_neg]
            calc algebraMap (ZMod 3) (GaloisField 3 2) b *
                  (i - -algebraMap (ZMod 3) (GaloisField 3 2) a *
                    algebraMap (ZMod 3) (GaloisField 3 2) b⁻¹)
                = algebraMap (ZMod 3) (GaloisField 3 2) a *
                    algebraMap (ZMod 3) (GaloisField 3 2) (b * b⁻¹) +
                    algebraMap (ZMod 3) (GaloisField 3 2) b * i := by
                      rw [map_mul]; ring
              _ = 0 := by rw [mul_inv_cancel₀ hb, map_one, mul_one]; exact hab
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hbF)
        rw [map_neg, map_one, ← hi, hbi, ← map_pow]
      have hno : ∀ x : ZMod 3, (-1 : ZMod 3) ≠ x ^ 2 := by decide
      exact hno _ hsq
  let := Fintype.ofFinite (GaloisField 3 2)
  have hbij : Function.Bijective de :=
    (Fintype.bijective_iff_injective_and_card de).mpr ⟨hinj, by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_zmod, GaloisField.card 3 2 (by decide)]
      norm_num⟩
  exact (LinearEquiv.ofBijective de hbij).symm

private lemma gf9LinearEquiv_reconstruct {i : GaloisField 3 2} (hi : i ^ 2 = -1)
    (x : GaloisField 3 2) :
    x = algebraMap (ZMod 3) (GaloisField 3 2) (gf9LinearEquiv hi x).1 +
      algebraMap (ZMod 3) (GaloisField 3 2) (gf9LinearEquiv hi x).2 * i :=
  ((gf9LinearEquiv hi).symm_apply_apply x).symm

private lemma trace_gf9_basis {i : GaloisField 3 2} (hi : i ^ 2 = -1) :
    Algebra.trace (ZMod 3) (GaloisField 3 2) 1 = 2 ∧
    Algebra.trace (ZMod 3) (GaloisField 3 2) i = 0 ∧
    Algebra.trace (ZMod 3) (GaloisField 3 2) (i ^ 2) = 1 ∧
    Algebra.trace (ZMod 3) (GaloisField 3 2) (i ^ 3) = 0 := by
  have : CharP (GaloisField 3 2) 3 :=
    (Algebra.charP_iff (ZMod 3) (GaloisField 3 2) 3).mp inferInstance
  have hfin : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 := by
    let := Fintype.ofFinite (GaloisField 3 2)
    have hc := Module.card_eq_pow_finrank (K := ZMod 3) (V := GaloisField 3 2)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_zmod,
      GaloisField.card 3 2 (by decide)] at hc
    exact Nat.pow_right_injective (by decide) hc.symm
  have htr : ∀ z : GaloisField 3 2,
      algebraMap (ZMod 3) (GaloisField 3 2) (Algebra.trace (ZMod 3) (GaloisField 3 2) z) =
        z + z ^ 3 := fun z ↦ by
    rw [FiniteField.algebraMap_trace_eq_sum_pow, hfin, Nat.card_zmod]
    simp [Finset.sum_range_succ]
  have inj := (algebraMap (ZMod 3) (GaloisField 3 2)).injective
  have hi3 : i ^ 3 = -i := by linear_combination i * hi
  have htr1 : Algebra.trace (ZMod 3) (GaloisField 3 2) 1 = 2 := inj <| by
    have hmap2 : algebraMap (ZMod 3) (GaloisField 3 2) 2 = 2 := map_ofNat _ 2
    rw [htr, hmap2]; norm_num
  have htri : Algebra.trace (ZMod 3) (GaloisField 3 2) i = 0 := inj <| by
    rw [htr, map_zero, hi3, add_neg_cancel]
  have htri2 : Algebra.trace (ZMod 3) (GaloisField 3 2) (i ^ 2) = 1 := inj <| by
    have hneg2 : (-2 : ZMod 3) = 1 := by decide
    rw [hi, map_neg, htr1, hneg2]
  have htri3 : Algebra.trace (ZMod 3) (GaloisField 3 2) (i ^ 3) = 0 := by
    rw [hi3, map_neg, htri, neg_zero]
  exact ⟨htr1, htri, htri2, htri3⟩

private noncomputable def kellyEquivThree {i : GaloisField 3 2} (hi : i ^ 2 = -1) :
    (Fin 4 → GaloisField 3 2) ≃ₗ[ZMod 3] (Fin 8 → ZMod 3) :=
  let s := gf9LinearEquiv hi
  { toFun := fun v ↦
      ![(s (v 0)).1, (s (v 3)).1, (s (v 0)).2, -(s (v 3)).2,
        (s (v 2)).2 - (s (v 2)).1, (s (v 2)).2 + (s (v 2)).1,
        (s (v 1)).2, (s (v 1)).1 - (s (v 1)).2]
    invFun := fun w ↦
      ![s.symm (w 0, w 2), s.symm (w 7 + w 6, w 6),
        s.symm ((w 5 - w 4) * 2, (w 4 + w 5) * 2), s.symm (w 1, -w 3)]
    left_inv := fun v ↦ by
      have h2m : ∀ a : ZMod 3, (a + a) * 2 = a := by decide
      ext k
      fin_cases k <;>
        simp [h2m, LinearEquiv.symm_apply_apply]
    right_inv := fun w ↦ by
      have hid1 : ∀ a b : ZMod 3, (a + b) * 2 - (b - a) * 2 = a := by decide
      have hid2 : ∀ a b : ZMod 3, (a + b) * 2 + (b - a) * 2 = b := by decide
      ext j
      fin_cases j <;>
        simp [hid1, hid2, LinearEquiv.apply_symm_apply]
    map_add' := fun u v ↦ by ext j; fin_cases j <;> simp [map_add] <;> ring
    map_smul' := fun c u ↦ by ext j; fin_cases j <;> simp [map_smul] <;> ring }

private lemma kellyEquivThree_trace_comp {i : GaloisField 3 2} (hi : i ^ 2 = -1)
    (v : Fin 4 → GaloisField 3 2) :
    stdEllipticQuadricForm (K := ZMod 3) 3 2 0 (kellyEquivThree hi v) =
      Algebra.trace (ZMod 3) (GaloisField 3 2) (ellipticFourForm (1 + i) 0 v) := by
  let s := gf9LinearEquiv hi
  set x₀ := (s (v 0)).1; set y₀ := (s (v 0)).2
  set x₁ := (s (v 1)).1; set y₁ := (s (v 1)).2
  set x₂ := (s (v 2)).1; set y₂ := (s (v 2)).2
  set x₃ := (s (v 3)).1; set y₃ := (s (v 3)).2
  have hv0 := gf9LinearEquiv_reconstruct hi (v 0)
  have hv1 := gf9LinearEquiv_reconstruct hi (v 1)
  have hv2 := gf9LinearEquiv_reconstruct hi (v 2)
  have hv3 := gf9LinearEquiv_reconstruct hi (v 3)
  obtain ⟨htr1, htri, htri2, htri3⟩ := trace_gf9_basis hi
  let tr := Algebra.trace (ZMod 3) (GaloisField 3 2)
  have hsm : ∀ (c : ZMod 3) (x : GaloisField 3 2),
      algebraMap (ZMod 3) (GaloisField 3 2) c * x = c • x :=
    fun c x ↦ (Algebra.smul_def c x).symm
  have htr_cast : ∀ c : ZMod 3, tr (algebraMap (ZMod 3) (GaloisField 3 2) c) = 2 * c :=
    fun c ↦ by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (LinearMap.map_smul tr c 1).trans (by rw [htr1, smul_eq_mul, mul_comm])
  have htr_ci : ∀ c : ZMod 3, tr (algebraMap (ZMod 3) (GaloisField 3 2) c * i) = 0 :=
    fun c ↦ by rw [hsm]; exact (LinearMap.map_smul tr c i).trans (by rw [htri, smul_zero])
  have htr_ci2 : ∀ c : ZMod 3, tr (algebraMap (ZMod 3) (GaloisField 3 2) c * i ^ 2) = c :=
    fun c ↦ by
      rw [hsm]; exact (LinearMap.map_smul tr c (i ^ 2)).trans (by rw [htri2, smul_eq_mul, mul_one])
  have htr_ci3 : ∀ c : ZMod 3, tr (algebraMap (ZMod 3) (GaloisField 3 2) c * i ^ 3) = 0 :=
    fun c ↦ by
      rw [hsm]; exact (LinearMap.map_smul tr c (i ^ 3)).trans (by rw [htri3, smul_zero])
  have hexp : ellipticFourForm (1 + i) 0 v =
      algebraMap (ZMod 3) (GaloisField 3 2) (x₂ ^ 2 - x₁ ^ 2 - x₀ * x₃) +
      algebraMap (ZMod 3) (GaloisField 3 2)
        (2 * x₂ * y₂ - x₁ ^ 2 - 2 * x₁ * y₁ - x₀ * y₃ - y₀ * x₃) * i +
      algebraMap (ZMod 3) (GaloisField 3 2)
        (y₂ ^ 2 - 2 * x₁ * y₁ - y₁ ^ 2 - y₀ * y₃) * i ^ 2 -
      algebraMap (ZMod 3) (GaloisField 3 2) (y₁ ^ 2) * i ^ 3 := by
    rw [ellipticFourForm_apply, hv0, hv1, hv2, hv3]
    simp only [zero_mul, sub_zero, map_sub, map_mul, map_pow, map_ofNat,
      x₀, y₀, x₁, y₁, x₂, y₂, x₃, y₃]
    ring
  change _ = tr (ellipticFourForm (1 + i) 0 v)
  rw [hexp, map_sub, map_add, map_add, htr_cast, htr_ci, htr_ci2, htr_ci3, add_zero, sub_zero]
  rw [stdEllipticQuadricForm_apply, Fin.sum_univ_three, anisoBinaryForm_apply]
  have he0 : kellyEquivThree hi v ⟨2 * ↑(0 : Fin 3), by omega⟩ = x₀ := rfl
  have he1 : kellyEquivThree hi v ⟨2 * ↑(0 : Fin 3) + 1, by omega⟩ = x₃ := rfl
  have he2 : kellyEquivThree hi v ⟨2 * ↑(1 : Fin 3), by omega⟩ = y₀ := rfl
  have he3 : kellyEquivThree hi v ⟨2 * ↑(1 : Fin 3) + 1, by omega⟩ = -y₃ := rfl
  have he4 : kellyEquivThree hi v ⟨2 * ↑(2 : Fin 3), by omega⟩ = y₂ - x₂ := rfl
  have he5 : kellyEquivThree hi v ⟨2 * ↑(2 : Fin 3) + 1, by omega⟩ = y₂ + x₂ := rfl
  have he6 : kellyEquivThree hi v ⟨2 * 3, by omega⟩ = y₁ := rfl
  have he7 : kellyEquivThree hi v ⟨2 * 3 + 1, by omega⟩ = x₁ - y₁ := rfl
  rw [he0, he1, he2, he3, he4, he5, he6, he7]
  have h3z : (3 : ZMod 3) = 0 := rfl
  linear_combination (x₀ * x₃ + x₁ ^ 2 - x₂ ^ 2) * h3z

/-- Concrete Kelly field reduction constructing a `1`-system, nontrivial `4`-ovoid (`328` points),
and nontrivial `9`-ovoid (`738` points) on $Q^-(7, 3)$ (`stdEllipticQuadricForm 3 2 0`). -/
theorem exists_kelly_mOvoid_qminus7_three :
    let Q := stdEllipticQuadricForm (K := ZMod 3) 3 2 0
    ∃ (L : Set (Projectivization.Subspace (ZMod 3) (Fin 8 → ZMod 3)))
      (O₄ O₉ : Set (ℙ (ZMod 3) (Fin 8 → ZMod 3))),
      IsOneSystem Q L ∧
      O₄ = ⋃ ℓ ∈ L, (ℓ : Set (ℙ (ZMod 3) (Fin 8 → ZMod 3))) ∧
      IsMOvoid Q O₄ 4 ∧ O₄.Nonempty ∧ O₄ ≠ projectiveQuadric Q ∧ O₄.ncard = 328 ∧
      O₉ = projectiveQuadric Q \ O₄ ∧
      IsMOvoid Q O₉ 9 ∧ O₉.Nonempty ∧ O₉ ≠ projectiveQuadric Q ∧ O₉.ncard = 738 := by
  classical
  let F := GaloisField 3 2
  have hF9 : Nat.card F = 9 := GaloisField.card 3 2 (by decide)
  obtain ⟨i, hi⟩ := exists_sq_eq_neg_one_gf9
  have han : (anisoBinaryForm (1 + i) 0).Anisotropic := anisotropic_gf9 hi
  let e := kellyEquivThree hi
  have hfin : Module.finrank (ZMod 3) F = 2 := by
    let := Fintype.ofFinite F
    have hc := Module.card_eq_pow_finrank (K := ZMod 3) (V := F)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_zmod, hF9] at hc
    exact Nat.pow_right_injective (by decide) hc.symm
  have htr1 := (trace_gf9_basis hi).1
  have hQ3 := isEllipticQuadricForm_qminus7_zmod_three
  have hL := isOneSystem_kellyFieldReduction hfin ⟨1, by rw [htr1]; decide⟩
    han hQ3 e (kellyEquivThree_trace_comp hi)
  let Q := stdEllipticQuadricForm (K := ZMod 3) 3 2 0
  let L := Set.range fun P : projectiveQuadric (ellipticFourForm (1 + i) 0) ↦
    ((P.1.submodule.restrictScalars (ZMod 3)).map e.toLinearMap).projectivization
  let O₄ := ⋃ ℓ ∈ L, (ℓ : Set (ℙ (ZMod 3) (Fin 8 → ZMod 3)))
  let O₉ := projectiveQuadric Q \ O₄
  have hO₄ : IsMOvoid Q O₄ 4 := by
    have hraw := isMOvoid_biUnion_of_isOneSystem hQ3 hL
    rw [Nat.card_zmod] at hraw
    exact hraw
  have hO₉ : IsMOvoid Q O₉ 9 := by
    have hgen : generatorPointCard (Nat.card (ZMod 3)) 3 = 13 := by
      rw [Nat.card_zmod, generatorPointCard_def]; decide
    have hraw := hO₄.sdiff hQ3
    rw [hgen] at hraw
    exact hraw
  have hnt₄ : O₄.Nonempty ∧ O₄ ≠ projectiveQuadric Q :=
    (hO₄.nontrivial_iff hQ3).mpr ⟨by omega, by
      rw [Nat.card_zmod, generatorPointCard_def]; decide⟩
  have hnt₉ : O₉.Nonempty ∧ O₉ ≠ projectiveQuadric Q :=
    (hO₉.nontrivial_iff hQ3).mpr ⟨by omega, by
      rw [Nat.card_zmod, generatorPointCard_def]; decide⟩
  have hO₄_card : O₄.ncard = 328 := by rw [hO₄.ncard_eq hQ3, Nat.card_zmod]; norm_num
  have hO₉_card : O₉.ncard = 738 := by rw [hO₉.ncard_eq hQ3, Nat.card_zmod]; norm_num
  exact ⟨L, O₄, O₉, hL, rfl, hO₄, hnt₄.1, hnt₄.2, hO₄_card, rfl, hO₉, hnt₉.1, hnt₉.2, hO₉_card⟩

end QMinus7ThreeWitness

/-! ### 4. Joint intended-domain instantiation witness -/

section JointWitness

/-- **Joint intended-domain non-vacuity witness**: the nontrivial Kelly `3`-ovoid (`51` points)
and `4`-ovoid (`68` points) on $Q^-(7, 2)$ and `4`-ovoid (`328` points) and `9`-ovoid (`738` points)
on $Q^-(7, 3)$ jointly satisfy Theorem `\ref{th:1}`, Theorem `\ref{theorembound}`, the $Q^-(7, 2)$
classification, Theorem `\ref{th:qminus73}`, and equality in the lower Eisfeld / De Bruyn–Suzuki
spectral bound on `ellipticCollinearityGraph`. -/
theorem intended_domain_joint_witness :
    let Q₂ := stdEllipticQuadricForm (K := ZMod 2) 3 1 1
    let Q₃ := stdEllipticQuadricForm (K := ZMod 3) 3 2 0
    (∃ (O₂ : Set (ℙ (ZMod 2) (Fin 8 → ZMod 2)))
       (Y₂ : Finset ↥(projectiveQuadric Q₂)),
      IsEllipticQuadricForm 3 Q₂ ∧
      IsMOvoid Q₂ O₂ 3 ∧ O₂.Nonempty ∧ O₂ ≠ projectiveQuadric Q₂ ∧ O₂.ncard = 51 ∧
      ellipticModularPoly 3 (Nat.card (ZMod 2)) 3 ≡ 0 [ZMOD ((Nat.card (ZMod 2) : ℤ) + 1)] ∧
      (Real.sqrt (4 * (Nat.card (ZMod 2) : ℝ) ^ (3 + 1) + 4 * (Nat.card (ZMod 2) : ℝ) + 1) -
        3) / (2 * ((Nat.card (ZMod 2) : ℝ) - 1)) ≤ (3 : ℝ) ∧
      Subtype.val '' (Y₂ : Set ↥(projectiveQuadric Q₂)) = O₂ ∧
      (-((Nat.card (ZMod 2) : ℝ) ^ 3 + 1)) * (Y₂.card : ℝ) +
        (((Nat.card (ZMod 2) : ℝ) ^ 3 + 1) / ((Nat.card (ZMod 2) : ℝ) ^ (3 + 1) + 1)) *
          (Y₂.card : ℝ) ^ 2 = (orderedAdjPairs (ellipticCollinearityGraph Q₂) Y₂ : ℝ)) ∧
    (∃ (O₃ : Set (ℙ (ZMod 3) (Fin 8 → ZMod 3)))
       (Y₃ : Finset ↥(projectiveQuadric Q₃)),
      IsEllipticQuadricForm 3 Q₃ ∧
      IsMOvoid Q₃ O₃ 4 ∧ O₃.Nonempty ∧ O₃ ≠ projectiveQuadric Q₃ ∧ O₃.ncard = 328 ∧
      ellipticModularPoly 3 (Nat.card (ZMod 3)) 4 ≡ 0 [ZMOD ((Nat.card (ZMod 3) : ℤ) + 1)] ∧
      (Real.sqrt (4 * (Nat.card (ZMod 3) : ℝ) ^ (3 + 1) + 4 * (Nat.card (ZMod 3) : ℝ) + 1) -
        3) / (2 * ((Nat.card (ZMod 3) : ℝ) - 1)) ≤ (4 : ℝ) ∧
      Subtype.val '' (Y₃ : Set ↥(projectiveQuadric Q₃)) = O₃ ∧
      (-((Nat.card (ZMod 3) : ℝ) ^ 3 + 1)) * (Y₃.card : ℝ) +
        (((Nat.card (ZMod 3) : ℝ) ^ 3 + 1) / ((Nat.card (ZMod 3) : ℝ) ^ (3 + 1) + 1)) *
          (Y₃.card : ℝ) ^ 2 = (orderedAdjPairs (ellipticCollinearityGraph Q₃) Y₃ : ℝ)) := by
  classical
  let Q₂ := stdEllipticQuadricForm (K := ZMod 2) 3 1 1
  let Q₃ := stdEllipticQuadricForm (K := ZMod 3) 3 2 0
  have hQ₂ := isEllipticQuadricForm_qminus7_zmod_two
  have hQ₃ := isEllipticQuadricForm_qminus7_zmod_three
  have : Finite (ℙ (ZMod 2) (Fin 8 → ZMod 2)) := Quotient.finite _
  have : Finite (ℙ (ZMod 3) (Fin 8 → ZMod 3)) := Quotient.finite _
  cases nonempty_fintype ↥(projectiveQuadric Q₂)
  cases nonempty_fintype ↥(projectiveQuadric Q₃)
  obtain ⟨_, O₂, _, _, _, hO₂, hne₂, hneq₂, hc₂, _⟩ := exists_kelly_mOvoid_qminus7_two
  obtain ⟨_, O₃, _, _, _, hO₃, hne₃, hneq₃, hc₃, _⟩ := exists_kelly_mOvoid_qminus7_three
  let Y₂ : Finset ↥(projectiveQuadric Q₂) := (Subtype.val ⁻¹' O₂).toFinset
  let Y₃ : Finset ↥(projectiveQuadric Q₃) := (Subtype.val ⁻¹' O₃).toFinset
  have himg₂ : Subtype.val '' (Y₂ : Set ↥(projectiveQuadric Q₂)) = O₂ := by
    ext P; simp only [Y₂, Set.mem_image, Finset.mem_coe, Set.mem_toFinset, Set.mem_preimage]
    exact ⟨fun ⟨_, hx, heq⟩ ↦ heq ▸ hx, fun hP ↦ ⟨⟨P, hO₂.1 hP⟩, hP, rfl⟩⟩
  have himg₃ : Subtype.val '' (Y₃ : Set ↥(projectiveQuadric Q₃)) = O₃ := by
    ext P; simp only [Y₃, Set.mem_image, Finset.mem_coe, Set.mem_toFinset, Set.mem_preimage]
    exact ⟨fun ⟨_, hx, heq⟩ ↦ heq ▸ hx, fun hP ↦ ⟨⟨P, hO₃.1 hP⟩, hP, rfl⟩⟩
  refine ⟨⟨O₂, Y₂, hQ₂, hO₂, hne₂, hneq₂, hc₂, ellipticQuadric_mOvoid_modular hQ₂ hO₂,
      m_ge_lowerBound_of_isMOvoid hQ₂ hO₂ (by decide), himg₂,
      (ellipticCollinearityGraph_lower_eq_iff_isMOvoid hQ₂ (by decide) Y₂).mpr
        ⟨3, himg₂.symm ▸ hO₂⟩⟩,
    ⟨O₃, Y₃, hQ₃, hO₃, hne₃, hneq₃, hc₃, ellipticQuadric_mOvoid_modular hQ₃ hO₃,
      m_ge_lowerBound_of_isMOvoid hQ₃ hO₃ (by decide), himg₃,
      (ellipticCollinearityGraph_lower_eq_iff_isMOvoid hQ₃ (by decide) Y₃).mpr
        ⟨4, himg₃.symm ▸ hO₃⟩⟩⟩

end JointWitness

end Papers.arxiv_2111_07350
