/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Karameris, "A computational proof of the
   existence of the Dual Isogeny", arXiv:2104.09213, https://arxiv.org/abs/2104.09213. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Perfect
public import Papers.arxiv_2104_09213.VeluFactorization
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.MapsInfinity

import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Commute
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Comp
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation

/-!
# Dual Isogeny Existence and Explicit Computational Algorithm

Formalizes the dual isogeny existence theorem (`Dual_Iso.tex:50`) and Section 3's computational
algorithm for computing the dual isogeny via Vélu's formulae (`Dual_Iso.tex:88-116`) of Markos
Karameris, *"A computational proof of the existence of the Dual Isogeny"*, `arXiv:2104.09213`,
under standard Lean axioms over arbitrary (perfect) fields `F`.

## Main declarations

* `Papers.arxiv_2104_09213.exists_dualFrobenius_from_mulByInt_p`: Step 2 (`Dual_Iso.tex:92, 99`),
  extracting `π̂ = [p]_sep ∘ π^{k - 1}` from `[p] = [p]_sep ∘ π^k` in characteristic `p` (covering
  both ordinary `k = 1` and supersingular `k = 2` curves).
* `Papers.arxiv_2104_09213.exists_iteratedVerschiebung_comp`: existence of the `r`-fold dual
  Frobenius `V` with `V ∘ π^r = [p^r]`, constructed by iterating Step 2
  (`exists_dualFrobenius_from_mulByInt_p`).
* `Papers.arxiv_2104_09213.existsUnique_dual_of_isSeparable`: existence and uniqueness of the
  dual isogeny for any separable isogeny over an arbitrary perfect field via `existsUnique_comp_eq`
  and Lagrange's theorem on the geometric kernel.
* `Papers.arxiv_2104_09213.existsUnique_dual`: existence and uniqueness of the dual isogeny for
  an arbitrary isogeny over an arbitrary perfect field.
* `Papers.arxiv_2104_09213.isogenyDifferentialScale_mulByIntIsogenyOfNeZero` and
  `Papers.arxiv_2104_09213.isNormalized_variableChangeIsogeny_inv_comp_mulByInt`: differential
  scale `(m : F)` and normalizing scaling `u = (m : F)` for `[m]` when `(m : F) ≠ 0`.
* `Papers.arxiv_2104_09213.computational_dual_primeToChar`: explicit computational dual
  algorithm in the prime-to-`p` separable case over an arbitrary field (`Dual_Iso.tex:89-99,
  111-116`).
* `Papers.arxiv_2104_09213.computational_dual_general`: full Steps 1–7 computational dual
  algorithm for an arbitrary isogeny over an arbitrary perfect field, with Step 2 iterated dual
  Frobenius, repaired Step 7 composition order `χ_sep = π^e ∘ i_[m]⁻¹ ∘ λ ∘ i_φ`, and true
  differential scales.

## Source correspondence

* Section 1 (`Dual_Iso.tex:50`): `existsUnique_dual_of_isSeparable`, `existsUnique_dual`.
* Section 3 Step 2 (`Dual_Iso.tex:92, 99`): `exists_dualFrobenius_from_mulByInt_p`,
  `exists_iteratedVerschiebung_comp`.
* Section 3 `[m]` normalization (`Dual_Iso.tex:113`):
  `isogenyDifferentialScale_mulByIntIsogenyOfNeZero`,
  `isNormalized_variableChangeIsogeny_inv_comp_mulByInt`.
* Section 3 Steps 1–7 (`Dual_Iso.tex:89-99, 111-116`): `computational_dual_primeToChar`,
  `computational_dual_general`.

## Formalization Notes

See `README.md#formalization-notes` for the reciprocal scaling factor (`u = c` vs. `u = c⁻¹`),
the inseparable exponent and differential scale of `[m]_sep` when `p ∣ m`, and the Step 7
composition order (`π^e ∘ i_[m]⁻¹ ∘ λ ∘ i_φ` vs. `i_[m]⁻¹ ∘ π^e ∘ λ ∘ i_φ`), all repaired in
`computational_dual_primeToChar` and `computational_dual_general`.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny

namespace Papers.arxiv_2104_09213

section Helpers

variable {F : Type*} [Field F]

private lemma fieldPullback_variableChangeIsogeny_one_genericX
    {U V : WeierstrassCurve.Affine F} (h : (1 : VariableChange F) • U = V) :
    (variableChangeIsogeny 1 h).fieldPullback V.genericX = U.genericX := by
  have hUV : U = V := by simpa using h
  subst hUV
  rw [variableChangeIsogeny_one, Isogeny.id_fieldPullback, AlgHom.id_apply]

private lemma fieldPullback_variableChangeIsogeny_one_genericY
    {U V : WeierstrassCurve.Affine F} (h : (1 : VariableChange F) • U = V) :
    (variableChangeIsogeny 1 h).fieldPullback V.genericY = U.genericY := by
  have hUV : U = V := by simpa using h
  subst hUV
  rw [variableChangeIsogeny_one, Isogeny.id_fieldPullback, AlgHom.id_apply]

private lemma variableChangeIsogeny_comp_inv {W₁ W₂ : WeierstrassCurve.Affine F}
    (C : VariableChange F) (h : C⁻¹ • W₁ = W₂) (h' : C • W₂ = W₁) :
    (variableChangeIsogeny C h').comp (variableChangeIsogeny C⁻¹ h) = Isogeny.id W₁ := by
  rw [variableChangeIsogeny_comp C⁻¹ C h h']
  convert variableChangeIsogeny_one (one_smul _ W₁) using 2
  exact mul_inv_cancel C

private lemma eq_of_fieldPullback_generic {U V : WeierstrassCurve.Affine F}
    {φ ψ : Isogeny U V}
    (hx : φ.fieldPullback V.genericX = ψ.fieldPullback V.genericX)
    (hy : φ.fieldPullback V.genericY = ψ.fieldPullback V.genericY) :
    φ = ψ := by
  apply Isogeny.eq_of_pullback_coords rfl
  · rwa [← Isogeny.fieldPullback_algebraMap, ← Isogeny.fieldPullback_algebraMap,
      ← AdjoinRoot.mk_C, ← Affine.genericX_def]
  · rwa [← Isogeny.fieldPullback_algebraMap, ← Isogeny.fieldPullback_algebraMap,
      ← AdjoinRoot.mk_X, ← Affine.genericY_def]

private lemma ker_le_ker_mulByInt_degree {K : Type*} [Field K] [IsSepClosed K] [DecidableEq K]
    {W W₁ : WeierstrassCurve.Affine K} [W.IsElliptic] [W₁.IsElliptic]
    (φ : Isogeny W W₁)
    (hφ_sep : Algebra.IsSeparable φ.fieldPullback.fieldRange W.FunctionField) :
    φ.ker ≤ (mulByIntIsogenyOfNeZero W (n := (φ.degree : ℤ))
      (mod_cast φ.degree_ne_zero)).ker := by
  have := hφ_sep
  intro P hP
  rw [Isogeny.mem_ker_mulByIntIsogenyOfNeZero_iff, natCast_zsmul]
  have hcard : Nat.card φ.ker = φ.degree := Isogeny.card_ker_eq_degree φ
  let _ : Fintype φ.ker := Fintype.ofFinite φ.ker
  have hlag : Fintype.card φ.ker • (⟨P, hP⟩ : φ.ker) = 0 := card_nsmul_eq_zero
  have hval := congrArg Subtype.val hlag
  rwa [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, ← Nat.card_eq_fintype_card, hcard] at hval

private lemma geometricKer_le_geometricKer_mulByInt_degree
    {W W₁ : WeierstrassCurve F} [W.IsElliptic] [W₁.IsElliptic]
    (φ : Isogeny W.toAffine W₁.toAffine)
    (hφ_sep : Algebra.IsSeparable φ.fieldPullback.fieldRange W.toAffine.FunctionField) :
    geometricKer φ ≤
      geometricKer (mulByIntIsogenyOfNeZero W.toAffine (n := (φ.degree : ℤ))
        (mod_cast φ.degree_ne_zero)) := by
  classical
  let ι : F →+* SeparableClosure F := algebraMap F (SeparableClosure F)
  have hsepK : Algebra.IsSeparable (φ.map ι).fieldPullback.fieldRange
      (W.toAffine.map ι).FunctionField :=
    Isogeny.isSeparable_map φ ι
  have hdegK : (φ.map ι).degree = φ.degree := Isogeny.degree_map φ ι
  have hmulK : (mulByIntIsogenyOfNeZero W.toAffine (n := (φ.degree : ℤ))
      (mod_cast φ.degree_ne_zero)).map ι =
      mulByIntIsogenyOfNeZero (W.toAffine.map ι) (n := (φ.degree : ℤ))
        (mod_cast φ.degree_ne_zero) :=
    Isogeny.mulByIntIsogeny_map W.toAffine ι _
  intro P hP
  rw [mem_geometricKer_iff] at hP ⊢
  change P ∈ ((mulByIntIsogenyOfNeZero W.toAffine (n := (φ.degree : ℤ))
    (mod_cast φ.degree_ne_zero)).map ι).ker
  rw [hmulK]
  have hle := ker_le_ker_mulByInt_degree (φ.map ι) hsepK
  simp only [hdegK] at hle
  exact hle hP

end Helpers

section StepTwoDualFrobenius

variable {F : Type*} [Field F]

/-- **Section 3 Step 2 (`Dual_Iso.tex:92, 99`)**: in prime characteristic `p`, factoring
`[p] = [p]_sep ∘ π^k` yields `1 ≤ k ≤ 2` (with `k = 1` for ordinary curves and `k = 2` for
supersingular curves) and defines the dual Frobenius isogeny `π̂ := [p]_sep ∘ π^{k - 1}`
satisfying `π̂ ∘ π = [p]`. -/
theorem exists_dualFrobenius_from_mulByInt_p (p : ℕ) [ExpChar F p] (hp : p.Prime)
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    ∃ (k : ℕ) (p_sep : Isogeny (W.map (iterateFrobenius F p k)) W)
      (hW : (W.map (frobenius F p)).map (iterateFrobenius F p (k - 1)) =
        W.map (iterateFrobenius F p k)),
      1 ≤ k ∧ k ≤ 2 ∧
      Algebra.IsSeparable p_sep.fieldPullback.fieldRange
        (W.map (iterateFrobenius F p k)).FunctionField ∧
      p_sep.comp (iterateRelativeFrobeniusIsogeny p W k) =
        mulByIntIsogenyOfNeZero W (n := (p : ℤ)) (mod_cast hp.ne_zero) ∧
      let πhat : Isogeny (W.map (frobenius F p)) W :=
        p_sep.comp ((variableChangeIsogeny 1 (by rw [one_smul, hW])).comp
          (iterateRelativeFrobeniusIsogeny p (W.map (frobenius F p)) (k - 1)))
      πhat.comp (relativeFrobeniusIsogeny p W) =
        mulByIntIsogenyOfNeZero W (n := (p : ℤ)) (mod_cast hp.ne_zero) := by
  have hchar : CharP F p := by
    rcases ‹ExpChar F p› with _ | _
    · exact absurd rfl hp.ne_one
    · assumption
  set mulp := mulByIntIsogenyOfNeZero W (n := (p : ℤ)) (mod_cast hp.ne_zero)
  obtain ⟨k, p_sep, hsep, hfac⟩ :=
    exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq p mulp
  have := hsep
  have hinsep : mulp.inseparableDegree = p ^ k :=
    inseparableDegree_eq_pow_of_comp_iterateRelativeFrobeniusIsogeny_eq hfac
  have hk1 : 1 ≤ k := by
    have hdvd : p ∣ mulp.inseparableDegree :=
      dvd_inseparableDegree_mulByIntIsogeny W p _ (by simp)
    rw [hinsep] at hdvd
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, pow_zero] at hdvd
    exact hp.not_dvd_one hdvd
  have hk2 : k ≤ 2 := by
    have hdvd_deg : p ^ k ∣ p ^ 2 := by
      have hmul : mulp.separableDegree * mulp.inseparableDegree = mulp.degree :=
        mulp.separableDegree_mul_inseparableDegree
      have hdeg : mulp.degree = p ^ 2 := by
        simp [mulp]
      rw [hinsep, hdeg] at hmul
      exact ⟨mulp.separableDegree, by rw [← hmul, mul_comm]⟩
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd_deg
  have hpow : p * p ^ (k - 1) = p ^ k := by
    conv_rhs => rw [← Nat.add_sub_of_le hk1]
    rw [pow_add, pow_one]
  have hW : (W.map (frobenius F p)).map (iterateFrobenius F p (k - 1)) =
      W.map (iterateFrobenius F p k) := by
    change W.map ((iterateFrobenius F p (k - 1)).comp (frobenius F p)) =
      W.map (iterateFrobenius F p k)
    congr 1
    ext x
    simp only [RingHom.comp_apply, iterateFrobenius_def, frobenius_def, ← pow_mul, hpow]
  have h1 : (1 : VariableChange F) • (W.map (frobenius F p)).map (iterateFrobenius F p (k - 1)) =
      W.map (iterateFrobenius F p k) := by rw [one_smul, hW]
  have hfrob :
      (variableChangeIsogeny 1 h1).comp
          ((iterateRelativeFrobeniusIsogeny p (W.map (frobenius F p)) (k - 1)).comp
            (relativeFrobeniusIsogeny p W)) =
        iterateRelativeFrobeniusIsogeny p W k := by
    apply eq_of_fieldPullback_generic
    · rw [Isogeny.comp_fieldPullback, Isogeny.comp_fieldPullback,
        AlgHom.comp_apply, AlgHom.comp_apply,
        fieldPullback_variableChangeIsogeny_one_genericX h1,
        fieldPullback_iterateRelativeFrobeniusIsogeny_genericX, map_pow,
        fieldPullback_relativeFrobeniusIsogeny_genericX, ← pow_mul, hpow,
        fieldPullback_iterateRelativeFrobeniusIsogeny_genericX]
    · rw [Isogeny.comp_fieldPullback, Isogeny.comp_fieldPullback,
        AlgHom.comp_apply, AlgHom.comp_apply,
        fieldPullback_variableChangeIsogeny_one_genericY h1,
        fieldPullback_iterateRelativeFrobeniusIsogeny_genericY, map_pow,
        fieldPullback_relativeFrobeniusIsogeny_genericY, ← pow_mul, hpow,
        fieldPullback_iterateRelativeFrobeniusIsogeny_genericY]
  refine ⟨k, p_sep, hW, hk1, hk2, hsep, hfac, ?_⟩
  calc (p_sep.comp ((variableChangeIsogeny 1 h1).comp
          (iterateRelativeFrobeniusIsogeny p (W.map (frobenius F p)) (k - 1)))).comp
          (relativeFrobeniusIsogeny p W)
    _ = p_sep.comp ((variableChangeIsogeny 1 h1).comp
          ((iterateRelativeFrobeniusIsogeny p (W.map (frobenius F p)) (k - 1)).comp
            (relativeFrobeniusIsogeny p W))) := by
        simp only [Isogeny.comp_assoc]
    _ = p_sep.comp (iterateRelativeFrobeniusIsogeny p W k) := by rw [hfrob]
    _ = mulp := hfac

/-- Existence of the `r`-fold dual Frobenius isogeny `V : W⁽ᵖʳ⁾ → W` satisfying
`V ∘ π^r = [p^r]` in exponential characteristic `p`, constructed by iterating Step 2
(`exists_dualFrobenius_from_mulByInt_p`). -/
theorem exists_iteratedVerschiebung_comp (p : ℕ) [ExpChar F p]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] (r : ℕ) :
    ∃ V : Isogeny (W.map (iterateFrobenius F p r)) W,
      V.comp (iterateRelativeFrobeniusIsogeny p W r) =
        mulByIntIsogenyOfNeZero W (n := ((p ^ r : ℕ) : ℤ))
          (mod_cast pow_ne_zero r (expChar_ne_zero F p)) := by
  induction r with
  | zero =>
    have hW : (1 : VariableChange F) • W.map (iterateFrobenius F p 0) = W := by
      rw [one_smul, iterateFrobenius_zero]
      rfl
    refine ⟨variableChangeIsogeny 1 hW, ?_⟩
    have hmul1 : mulByIntIsogenyOfNeZero W (n := ((p ^ 0 : ℕ) : ℤ))
        (mod_cast pow_ne_zero 0 (expChar_ne_zero F p)) = Isogeny.id W := by
      simp
    rw [hmul1]
    apply eq_of_fieldPullback_generic
    · rw [Isogeny.comp_fieldPullback, AlgHom.comp_apply,
        Isogeny.id_fieldPullback, AlgHom.id_apply,
        fieldPullback_variableChangeIsogeny_one_genericX hW,
        fieldPullback_iterateRelativeFrobeniusIsogeny_genericX, pow_zero, pow_one]
    · rw [Isogeny.comp_fieldPullback, AlgHom.comp_apply,
        Isogeny.id_fieldPullback, AlgHom.id_apply,
        fieldPullback_variableChangeIsogeny_one_genericY hW,
        fieldPullback_iterateRelativeFrobeniusIsogeny_genericY, pow_zero, pow_one]
  | succ n ih =>
    rcases ‹ExpChar F p› with _ | hp
    · have hf1 : iterateFrobenius F 1 (n + 1) = RingHom.id F := by
        ext x
        simp [iterateFrobenius_def]
      have hW : (1 : VariableChange F) • W.map (iterateFrobenius F 1 (n + 1)) = W := by
        rw [one_smul, hf1]
        rfl
      refine ⟨variableChangeIsogeny 1 hW, ?_⟩
      have hmul1 : mulByIntIsogenyOfNeZero W (n := ((1 ^ (n + 1) : ℕ) : ℤ))
          (mod_cast pow_ne_zero (n + 1) (expChar_ne_zero F 1)) = Isogeny.id W := by
        simp
      rw [hmul1]
      apply eq_of_fieldPullback_generic
      · rw [Isogeny.comp_fieldPullback, AlgHom.comp_apply,
          Isogeny.id_fieldPullback, AlgHom.id_apply,
          fieldPullback_variableChangeIsogeny_one_genericX hW,
          fieldPullback_iterateRelativeFrobeniusIsogeny_genericX, one_pow, pow_one]
      · rw [Isogeny.comp_fieldPullback, AlgHom.comp_apply,
          Isogeny.id_fieldPullback, AlgHom.id_apply,
          fieldPullback_variableChangeIsogeny_one_genericY hW,
          fieldPullback_iterateRelativeFrobeniusIsogeny_genericY, one_pow, pow_one]
    · obtain ⟨Vₙ, hVₙ⟩ := ih
      let Wₙ := W.map (iterateFrobenius F p n)
      have : Wₙ.IsElliptic := inferInstance
      obtain ⟨k, p_sep, hW', _, _, _, _, hπhat⟩ := exists_dualFrobenius_from_mulByInt_p p hp Wₙ
      let πhat : Isogeny (Wₙ.map (frobenius F p)) Wₙ :=
        p_sep.comp ((variableChangeIsogeny 1 (by rw [one_smul, hW'])).comp
          (iterateRelativeFrobeniusIsogeny p (Wₙ.map (frobenius F p)) (k - 1)))
      have hmap_succ : W.map (iterateFrobenius F p (n + 1)) = Wₙ.map (frobenius F p) := by
        change W.map (iterateFrobenius F p (n + 1)) =
          W.map ((frobenius F p).comp (iterateFrobenius F p n))
        congr 1
        ext x
        simp only [RingHom.comp_apply, iterateFrobenius_def, frobenius_def, ← pow_mul, pow_succ]
      have h1 : (1 : VariableChange F) • W.map (iterateFrobenius F p (n + 1)) =
          Wₙ.map (frobenius F p) := by rw [one_smul, hmap_succ]
      have hstep : (variableChangeIsogeny 1 h1).comp
          (iterateRelativeFrobeniusIsogeny p W (n + 1)) =
          (relativeFrobeniusIsogeny p Wₙ).comp (iterateRelativeFrobeniusIsogeny p W n) := by
        apply eq_of_fieldPullback_generic
        · rw [Isogeny.comp_fieldPullback, Isogeny.comp_fieldPullback,
            AlgHom.comp_apply, AlgHom.comp_apply,
            fieldPullback_relativeFrobeniusIsogeny_genericX, map_pow,
            fieldPullback_iterateRelativeFrobeniusIsogeny_genericX, ← pow_mul, ← pow_succ,
            fieldPullback_variableChangeIsogeny_one_genericX h1,
            fieldPullback_iterateRelativeFrobeniusIsogeny_genericX]
        · rw [Isogeny.comp_fieldPullback, Isogeny.comp_fieldPullback,
            AlgHom.comp_apply, AlgHom.comp_apply,
            fieldPullback_relativeFrobeniusIsogeny_genericY, map_pow,
            fieldPullback_iterateRelativeFrobeniusIsogeny_genericY, ← pow_mul, ← pow_succ,
            fieldPullback_variableChangeIsogeny_one_genericY h1,
            fieldPullback_iterateRelativeFrobeniusIsogeny_genericY]
      refine ⟨Vₙ.comp (πhat.comp (variableChangeIsogeny 1 h1)), ?_⟩
      calc (Vₙ.comp (πhat.comp (variableChangeIsogeny 1 h1))).comp
              (iterateRelativeFrobeniusIsogeny p W (n + 1))
        _ = Vₙ.comp (πhat.comp ((variableChangeIsogeny 1 h1).comp
                (iterateRelativeFrobeniusIsogeny p W (n + 1)))) := by
            rw [Isogeny.comp_assoc, Isogeny.comp_assoc]
        _ = Vₙ.comp ((πhat.comp (relativeFrobeniusIsogeny p Wₙ)).comp
              (iterateRelativeFrobeniusIsogeny p W n)) := by
            rw [hstep, ← Isogeny.comp_assoc πhat]
        _ = Vₙ.comp ((mulByIntIsogenyOfNeZero Wₙ (n := p) (mod_cast expChar_ne_zero F p)).comp
              (iterateRelativeFrobeniusIsogeny p W n)) := by
            rw [hπhat]
        _ = (Vₙ.comp (iterateRelativeFrobeniusIsogeny p W n)).comp
              (mulByIntIsogenyOfNeZero W (n := p) (mod_cast expChar_ne_zero F p)) := by
            rw [← Isogeny.comp_mulByIntIsogenyOfNeZero, ← Isogeny.comp_assoc]
        _ = (mulByIntIsogenyOfNeZero W (n := ((p ^ n : ℕ) : ℤ))
                (mod_cast pow_ne_zero n (expChar_ne_zero F p))).comp
              (mulByIntIsogenyOfNeZero W (n := p) (mod_cast expChar_ne_zero F p)) := by
            rw [hVₙ]
        _ = mulByIntIsogenyOfNeZero W (n := ((p ^ (n + 1) : ℕ) : ℤ))
              (mod_cast pow_ne_zero (n + 1) (expChar_ne_zero F p)) := by
            rw [mulByIntIsogenyOfNeZero_comp_mulByIntIsogenyOfNeZero]
            congr 1

end StepTwoDualFrobenius

section DualIsogeny

variable {F : Type*} [Field F]

/-- **Existence of the Dual Isogeny for separable `φ`** (`Dual_Iso.tex:50`): over an arbitrary
perfect field `F`, every separable isogeny `φ : W → W₁` admits a unique dual `χ : W₁ → W` over `F`
satisfying `χ ∘ φ = [deg φ]`. Proved by applying `existsUnique_comp_eq` to `ψ = [deg φ]` using
Lagrange's theorem on `geometricKer φ`. -/
theorem existsUnique_dual_of_isSeparable [PerfectField F]
    {W W₁ : WeierstrassCurve F} [W.IsElliptic] [W₁.IsElliptic]
    (φ : Isogeny W.toAffine W₁.toAffine)
    (hφ_sep : Algebra.IsSeparable φ.fieldPullback.fieldRange W.toAffine.FunctionField) :
    ∃! χ : Isogeny W₁.toAffine W.toAffine,
      χ.comp φ = mulByIntIsogenyOfNeZero W.toAffine (n := (φ.degree : ℤ))
        (mod_cast φ.degree_ne_zero) :=
  existsUnique_comp_eq hφ_sep (geometricKer_le_geometricKer_mulByInt_degree φ hφ_sep)

/-- **Existence of the Dual Isogeny** (`Dual_Iso.tex:50`): over an arbitrary perfect field `F`,
every isogeny `φ : W → W₁` admits a unique dual isogeny `χ : W₁ → W` over `F` satisfying
`χ ∘ φ = [deg φ]`. Proved by factoring `φ = φ_sep ∘ π^r` and combining
`existsUnique_dual_of_isSeparable` with the iterated Step 2 dual Frobenius isogeny. -/
theorem existsUnique_dual [PerfectField F]
    {W W₁ : WeierstrassCurve F} [W.IsElliptic] [W₁.IsElliptic]
    (φ : Isogeny W.toAffine W₁.toAffine) :
    ∃! χ : Isogeny W₁.toAffine W.toAffine,
      χ.comp φ = mulByIntIsogenyOfNeZero W.toAffine (n := (φ.degree : ℤ))
        (mod_cast φ.degree_ne_zero) := by
  obtain ⟨p, _⟩ := ExpChar.exists F
  obtain ⟨r, φ_sep, hsep, hcomp_φ⟩ :=
    exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq p φ
  let W_r : WeierstrassCurve F := W.map (iterateFrobenius F p r)
  have : W_r.IsElliptic := inferInstance
  obtain ⟨χ_sep, hχ_sep, _⟩ := existsUnique_dual_of_isSeparable (W := W_r) φ_sep hsep
  obtain ⟨V_r, hV_r⟩ := exists_iteratedVerschiebung_comp p W.toAffine r
  let χ : Isogeny W₁.toAffine W.toAffine := V_r.comp χ_sep
  have hdeg : ((p ^ r : ℕ) : ℤ) * (φ_sep.degree : ℤ) = (φ.degree : ℤ) := by
    have h : φ.degree = φ_sep.degree * p ^ r := by
      rw [← hcomp_φ, Isogeny.degree_comp, degree_iterateRelativeFrobeniusIsogeny]
    rw [h]
    push_cast
    ring
  have hcomp : χ.comp φ =
      mulByIntIsogenyOfNeZero W.toAffine (n := (φ.degree : ℤ)) (mod_cast φ.degree_ne_zero) := by
    calc χ.comp φ
      _ = V_r.comp ((χ_sep.comp φ_sep).comp
            (iterateRelativeFrobeniusIsogeny p W.toAffine r)) := by
          rw [← hcomp_φ]
          simp only [χ, Isogeny.comp_assoc]
      _ = V_r.comp ((mulByIntIsogenyOfNeZero W_r.toAffine (n := (φ_sep.degree : ℤ))
            (mod_cast φ_sep.degree_ne_zero)).comp
            (iterateRelativeFrobeniusIsogeny p W.toAffine r)) := by
          rw [hχ_sep]
      _ = (V_r.comp (iterateRelativeFrobeniusIsogeny p W.toAffine r)).comp
            (mulByIntIsogenyOfNeZero W.toAffine (n := (φ_sep.degree : ℤ))
              (mod_cast φ_sep.degree_ne_zero)) := by
          rw [← Isogeny.comp_mulByIntIsogenyOfNeZero, ← Isogeny.comp_assoc]
      _ = (mulByIntIsogenyOfNeZero W.toAffine (n := ((p ^ r : ℕ) : ℤ))
              (mod_cast pow_ne_zero r (expChar_ne_zero F p))).comp
            (mulByIntIsogenyOfNeZero W.toAffine (n := (φ_sep.degree : ℤ))
              (mod_cast φ_sep.degree_ne_zero)) := by
          rw [hV_r]
      _ = mulByIntIsogenyOfNeZero W.toAffine (n := (φ.degree : ℤ))
            (mod_cast φ.degree_ne_zero) := by
          rw [mulByIntIsogenyOfNeZero_comp_mulByIntIsogenyOfNeZero]
          congr 1
  exact ⟨χ, hcomp, fun χ' hcomp' ↦ Isogeny.comp_right_inj.mp (hcomp'.trans hcomp.symm)⟩

end DualIsogeny

section MulByIntNormalization

variable {F : Type*} [Field F]

/-- The invariant-differential pullback scalar of multiplication by `m ≠ 0` is `(m : F)`. -/
theorem isogenyDifferentialScale_mulByIntIsogenyOfNeZero
    {W : WeierstrassCurve F} [W.IsElliptic] {m : ℤ} (hm : m ≠ 0) :
    isogenyDifferentialScale (mulByIntIsogenyOfNeZero W.toAffine hm) = (m : F) := by
  apply isogenyDifferentialScale_eq_of_smul
  rw [pullbackDifferential_mulByIntIsogeny_invariantDifferential,
    Int.cast_smul_eq_zsmul]

/-- **Section 3 `[m]` normalization (`Dual_Iso.tex:113`, repaired `u = m`)**: when `(m : F) ≠ 0`,
Karameris's scaling `i(x, y) = (u²x + t₁, u³y + t₂u²x + t₃)` with `u = (m : F)` normalizes
`i ∘ [m]`. -/
theorem isNormalized_variableChangeIsogeny_inv_comp_mulByInt
    {W : WeierstrassCurve F} [W.IsElliptic] {m : ℤ} (hm : m ≠ 0) (hmF : (m : F) ≠ 0)
    (t₁ t₂ t₃ : F) {W' : WeierstrassCurve.Affine F}
    (h : (⟨Units.mk0 (m : F) hmF, t₁, t₂, t₃⟩ : VariableChange F)⁻¹ • W.toAffine = W') :
    IsNormalized ((variableChangeIsogeny
      (⟨Units.mk0 (m : F) hmF, t₁, t₂, t₃⟩ : VariableChange F)⁻¹ h).comp
        (mulByIntIsogenyOfNeZero W.toAffine hm)) := by
  rw [isNormalized_variableChangeIsogeny_inv_comp_iff,
    isogenyDifferentialScale_mulByIntIsogenyOfNeZero, Units.val_mk0]

end MulByIntNormalization

section ComputationalDual

variable {F : Type*} [Field F]

/-- **Section 3 computational dual algorithm — prime-to-`p` separable case**
(`Dual_Iso.tex:89-99, 111-116`): for a separable isogeny `φ : W → W₁` over an arbitrary field `F`
with `(φ.degree : F) ≠ 0`, exhibits `cφ := isogenyDifferentialScale φ ≠ 0`, the explicit
normalizing scalings `i_φ` (with `u = cφ`) and `i_[m]` (with `u = (φ.degree : F)`), the normalized
Vélu factor `λ` over `F` satisfying `λ ∘ (i_φ ∘ φ) = i_[m] ∘ [m]`, and verifies that
`χ := i_[m]⁻¹ ∘ λ ∘ i_φ` satisfies `χ ∘ φ = [φ.degree]`. -/
theorem computational_dual_primeToChar
    {W W₁ : WeierstrassCurve F} [W.IsElliptic] [W₁.IsElliptic]
    (φ : Isogeny W.toAffine W₁.toAffine)
    (hφ_sep : Algebra.IsSeparable φ.fieldPullback.fieldRange W.toAffine.FunctionField)
    (hmF : (φ.degree : F) ≠ 0) :
    ∃ (hcφ : isogenyDifferentialScale φ ≠ 0),
      let Cφ : VariableChange F := ⟨Units.mk0 (isogenyDifferentialScale φ) hcφ, 0, 0, 0⟩
      let Cm : VariableChange F := ⟨Units.mk0 (φ.degree : F) hmF, 0, 0, 0⟩
      let iφ : Isogeny W₁.toAffine (Cφ⁻¹ • W₁).toAffine := variableChangeIsogeny Cφ⁻¹ rfl
      let im : Isogeny W.toAffine (Cm⁻¹ • W).toAffine := variableChangeIsogeny Cm⁻¹ rfl
      let iminv : Isogeny (Cm⁻¹ • W).toAffine W.toAffine :=
        variableChangeIsogeny Cm
          (by change Cm • (Cm⁻¹ • W.toAffine) = W.toAffine; rw [smul_inv_smul])
      let mulm : Isogeny W.toAffine W.toAffine :=
        mulByIntIsogenyOfNeZero W.toAffine (n := (φ.degree : ℤ)) (mod_cast φ.degree_ne_zero)
      IsNormalized (iφ.comp φ) ∧
      IsNormalized (im.comp mulm) ∧
      ∃ lam : Isogeny (Cφ⁻¹ • W₁).toAffine (Cm⁻¹ • W).toAffine,
        IsNormalized lam ∧
        lam.comp (iφ.comp φ) = im.comp mulm ∧
        (iminv.comp (lam.comp iφ)).comp φ = mulm := by
  have hcφ : isogenyDifferentialScale φ ≠ 0 :=
    (isSeparable_iff_ne_zero_of_pullbackDifferential_eq_smul φ
      (pullbackDifferential_invariantDifferential_eq_isogenyDifferentialScale φ)).mp hφ_sep
  refine ⟨hcφ, ?_⟩
  let Cφ : VariableChange F := ⟨Units.mk0 (isogenyDifferentialScale φ) hcφ, 0, 0, 0⟩
  let Cm : VariableChange F := ⟨Units.mk0 (φ.degree : F) hmF, 0, 0, 0⟩
  let iφ : Isogeny W₁.toAffine (Cφ⁻¹ • W₁).toAffine := variableChangeIsogeny Cφ⁻¹ rfl
  let im : Isogeny W.toAffine (Cm⁻¹ • W).toAffine := variableChangeIsogeny Cm⁻¹ rfl
  have hCm_inv : Cm • (Cm⁻¹ • W).toAffine = W.toAffine := by
    change Cm • (Cm⁻¹ • W.toAffine) = W.toAffine
    rw [smul_inv_smul]
  let iminv : Isogeny (Cm⁻¹ • W).toAffine W.toAffine := variableChangeIsogeny Cm hCm_inv
  let mulm : Isogeny W.toAffine W.toAffine :=
    mulByIntIsogenyOfNeZero W.toAffine (n := (φ.degree : ℤ)) (mod_cast φ.degree_ne_zero)
  have hφ_norm : IsNormalized (iφ.comp φ) := by
    rw [isNormalized_variableChangeIsogeny_inv_comp_iff, Units.val_mk0]
  have hm_norm : IsNormalized (im.comp mulm) := by
    rw [isNormalized_variableChangeIsogeny_inv_comp_iff,
      isogenyDifferentialScale_mulByIntIsogenyOfNeZero, Units.val_mk0, Int.cast_natCast]
  have hker : geometricKer (iφ.comp φ) ≤ geometricKer (im.comp mulm) := by
    rw [geometricKer_variableChangeIsogeny_comp, geometricKer_variableChangeIsogeny_comp]
    exact geometricKer_le_geometricKer_mulByInt_degree φ hφ_sep
  obtain ⟨lam, ⟨hlam_comp, hlam_norm⟩, _⟩ :=
    existsUnique_comp_eq_of_isNormalized hφ_norm hm_norm hker
  refine ⟨hφ_norm, hm_norm, lam, hlam_norm, hlam_comp, ?_⟩
  calc (iminv.comp (lam.comp iφ)).comp φ
    _ = iminv.comp (lam.comp (iφ.comp φ)) := by simp only [Isogeny.comp_assoc]
    _ = iminv.comp (im.comp mulm) := by rw [hlam_comp]
    _ = (iminv.comp im).comp mulm := (Isogeny.comp_assoc _ _ _).symm
    _ = mulm := by
        rw [variableChangeIsogeny_comp_inv Cm rfl hCm_inv, Isogeny.id_comp]

/-- **Section 3 computational dual algorithm — general case (Steps 1–7, repaired)**
(`Dual_Iso.tex:89-99, 111-116`): over an arbitrary perfect field `F` of exponential characteristic
`p`, packages Steps 1–7 explicitly for any isogeny `φ : W → W₁`:
1. `φ = φ_sep ∘ π^n` on `W_n := W.map (iterateFrobenius F p n)` with `φ_sep` separable;
2. `V_n : W_n → W` with `V_n ∘ π^n = [p^n]`, built by iterating Step 2's `π̂ = [p]_sep ∘ π^{k - 1}`;
3. `[m] = π^e ∘ [m]_sep` on `W_n` (`m := φ_sep.degree`, `[m]_sep` separable);
4. normalizing scaling `i_φ` for `φ_sep` with `u = isogenyDifferentialScale φ_sep`;
5. normalizing scaling `i_[m]` for `[m]_sep` with `u = isogenyDifferentialScale [m]_sep`;
6. normalized Vélu factor `λ` over `F` with `λ ∘ (i_φ ∘ φ_sep) = i_[m] ∘ [m]_sep`;
7. repaired composition order `χ_sep := π^e ∘ i_[m]⁻¹ ∘ λ ∘ i_φ` satisfying `χ_sep ∘ φ_sep = [m]`
   and `χ := V_n ∘ χ_sep` satisfying `χ ∘ φ = [φ.degree]`. -/
theorem computational_dual_general (p : ℕ) [ExpChar F p] [PerfectField F]
    {W W₁ : WeierstrassCurve F} [W.IsElliptic] [W₁.IsElliptic]
    (φ : Isogeny W.toAffine W₁.toAffine) :
    ∃ (n : ℕ)
      (φ_sep : Isogeny (W.map (iterateFrobenius F p n)).toAffine W₁.toAffine)
      (V_n : Isogeny (W.map (iterateFrobenius F p n)).toAffine W.toAffine)
      (e : ℕ) (W_m : WeierstrassCurve F) (_ : W_m.IsElliptic)
      (hW_m : W_m.toAffine.map (iterateFrobenius F p e) =
        (W.map (iterateFrobenius F p n)).toAffine)
      (mulm_sep : Isogeny (W.map (iterateFrobenius F p n)).toAffine W_m.toAffine)
      (hcφ : isogenyDifferentialScale φ_sep ≠ 0)
      (hcm : isogenyDifferentialScale mulm_sep ≠ 0),
      let W_n : WeierstrassCurve F := W.map (iterateFrobenius F p n)
      let mulm : Isogeny W_n.toAffine W_n.toAffine :=
        mulByIntIsogenyOfNeZero W_n.toAffine (n := (φ_sep.degree : ℤ))
          (mod_cast φ_sep.degree_ne_zero)
      let Cφ : VariableChange F := ⟨Units.mk0 (isogenyDifferentialScale φ_sep) hcφ, 0, 0, 0⟩
      let Cm : VariableChange F := ⟨Units.mk0 (isogenyDifferentialScale mulm_sep) hcm, 0, 0, 0⟩
      let iφ : Isogeny W₁.toAffine (Cφ⁻¹ • W₁).toAffine := variableChangeIsogeny Cφ⁻¹ rfl
      let im : Isogeny W_m.toAffine (Cm⁻¹ • W_m).toAffine := variableChangeIsogeny Cm⁻¹ rfl
      let iminv : Isogeny (Cm⁻¹ • W_m).toAffine W_m.toAffine :=
        variableChangeIsogeny Cm
          (by change Cm • (Cm⁻¹ • W_m.toAffine) = W_m.toAffine; rw [smul_inv_smul])
      let π_e : Isogeny W_m.toAffine W_n.toAffine :=
        (variableChangeIsogeny 1 (by simpa using hW_m)).comp
          (iterateRelativeFrobeniusIsogeny p W_m.toAffine e)
      Algebra.IsSeparable φ_sep.fieldPullback.fieldRange W_n.toAffine.FunctionField ∧
      φ_sep.comp (iterateRelativeFrobeniusIsogeny p W.toAffine n) = φ ∧
      V_n.comp (iterateRelativeFrobeniusIsogeny p W.toAffine n) =
        mulByIntIsogenyOfNeZero W.toAffine (n := ((p ^ n : ℕ) : ℤ))
          (mod_cast pow_ne_zero n (expChar_ne_zero F p)) ∧
      Algebra.IsSeparable mulm_sep.fieldPullback.fieldRange W_n.toAffine.FunctionField ∧
      π_e.comp mulm_sep = mulm ∧
      IsNormalized (iφ.comp φ_sep) ∧
      IsNormalized (im.comp mulm_sep) ∧
      ∃ lam : Isogeny (Cφ⁻¹ • W₁).toAffine (Cm⁻¹ • W_m).toAffine,
        IsNormalized lam ∧
        lam.comp (iφ.comp φ_sep) = im.comp mulm_sep ∧
        let χ_sep : Isogeny W₁.toAffine W_n.toAffine := π_e.comp (iminv.comp (lam.comp iφ))
        χ_sep.comp φ_sep = mulm ∧
        (V_n.comp χ_sep).comp φ =
          mulByIntIsogenyOfNeZero W.toAffine (n := (φ.degree : ℤ))
            (mod_cast φ.degree_ne_zero) := by
  -- Step 1: factor `φ = φ_sep ∘ π^n`
  obtain ⟨n, φ_sep, hφ_sep, hStep1⟩ :=
    exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq p φ
  let W_n : WeierstrassCurve F := W.map (iterateFrobenius F p n)
  have : W_n.IsElliptic := inferInstance
  -- Step 2: construct `V_n` with `V_n ∘ π^n = [p^n]` by iterating `π̂ = [p]_sep ∘ π^{k - 1}`
  obtain ⟨V_n, hStep2⟩ := exists_iteratedVerschiebung_comp p W.toAffine n
  -- Step 3: factor `[m] = π^e ∘ [m]_sep` on `W_n`
  let mulm : Isogeny W_n.toAffine W_n.toAffine :=
    mulByIntIsogenyOfNeZero W_n.toAffine (n := (φ_sep.degree : ℤ))
      (mod_cast φ_sep.degree_ne_zero)
  obtain ⟨e, W_m, hEll_m, hW_m, mulm_sep, hmulm_sep, hStep3, hker_m⟩ :=
    exists_iterateRelativeFrobeniusIsogeny_comp_isSeparable_eq p mulm
  have := hEll_m
  -- Steps 4 & 5: nonzero differential scales and normalizing variable changes
  have hcφ : isogenyDifferentialScale φ_sep ≠ 0 :=
    (isSeparable_iff_ne_zero_of_pullbackDifferential_eq_smul φ_sep
      (pullbackDifferential_invariantDifferential_eq_isogenyDifferentialScale φ_sep)).mp hφ_sep
  have hcm : isogenyDifferentialScale mulm_sep ≠ 0 :=
    (isSeparable_iff_ne_zero_of_pullbackDifferential_eq_smul mulm_sep
      (pullbackDifferential_invariantDifferential_eq_isogenyDifferentialScale mulm_sep)).mp
      hmulm_sep
  refine ⟨n, φ_sep, V_n, e, W_m, hEll_m, hW_m, mulm_sep, hcφ, hcm, ?_⟩
  let Cφ : VariableChange F := ⟨Units.mk0 (isogenyDifferentialScale φ_sep) hcφ, 0, 0, 0⟩
  let Cm : VariableChange F := ⟨Units.mk0 (isogenyDifferentialScale mulm_sep) hcm, 0, 0, 0⟩
  let iφ : Isogeny W₁.toAffine (Cφ⁻¹ • W₁).toAffine := variableChangeIsogeny Cφ⁻¹ rfl
  let im : Isogeny W_m.toAffine (Cm⁻¹ • W_m).toAffine := variableChangeIsogeny Cm⁻¹ rfl
  have hCm_inv : Cm • (Cm⁻¹ • W_m).toAffine = W_m.toAffine := by
    change Cm • (Cm⁻¹ • W_m.toAffine) = W_m.toAffine
    rw [smul_inv_smul]
  let iminv : Isogeny (Cm⁻¹ • W_m).toAffine W_m.toAffine := variableChangeIsogeny Cm hCm_inv
  let π_e : Isogeny W_m.toAffine W_n.toAffine :=
    (variableChangeIsogeny 1 (by simpa using hW_m)).comp
      (iterateRelativeFrobeniusIsogeny p W_m.toAffine e)
  have hStep3' : π_e.comp mulm_sep = mulm := by
    simpa only [π_e, Isogeny.comp_assoc] using hStep3
  have hStep4 : IsNormalized (iφ.comp φ_sep) := by
    rw [isNormalized_variableChangeIsogeny_inv_comp_iff, Units.val_mk0]
  have hStep5 : IsNormalized (im.comp mulm_sep) := by
    rw [isNormalized_variableChangeIsogeny_inv_comp_iff, Units.val_mk0]
  -- Step 6: normalized Vélu factor `λ`
  have hker : geometricKer (iφ.comp φ_sep) ≤ geometricKer (im.comp mulm_sep) := by
    rw [geometricKer_variableChangeIsogeny_comp, geometricKer_variableChangeIsogeny_comp, hker_m]
    exact geometricKer_le_geometricKer_mulByInt_degree φ_sep hφ_sep
  obtain ⟨lam, ⟨hStep6, hlam_norm⟩, _⟩ :=
    existsUnique_comp_eq_of_isNormalized hStep4 hStep5 hker
  -- Step 7: repaired composition order `χ_sep = π^e ∘ i_[m]⁻¹ ∘ λ ∘ i_φ` and `χ = V_n ∘ χ_sep`
  let χ_sep : Isogeny W₁.toAffine W_n.toAffine := π_e.comp (iminv.comp (lam.comp iφ))
  have hχ_sep : χ_sep.comp φ_sep = mulm := by
    calc χ_sep.comp φ_sep
      _ = π_e.comp (iminv.comp (lam.comp (iφ.comp φ_sep))) := by
          simp only [χ_sep, Isogeny.comp_assoc]
      _ = π_e.comp (iminv.comp (im.comp mulm_sep)) := by rw [hStep6]
      _ = π_e.comp ((iminv.comp im).comp mulm_sep) := by rw [← Isogeny.comp_assoc iminv im mulm_sep]
      _ = π_e.comp mulm_sep := by
          rw [variableChangeIsogeny_comp_inv Cm rfl hCm_inv, Isogeny.id_comp]
      _ = mulm := hStep3'
  have hdeg : ((p ^ n : ℕ) : ℤ) * (φ_sep.degree : ℤ) = (φ.degree : ℤ) := by
    have h : φ.degree = φ_sep.degree * p ^ n := by
      rw [← hStep1, Isogeny.degree_comp, degree_iterateRelativeFrobeniusIsogeny]
    rw [h]
    push_cast
    ring
  have hχ : (V_n.comp χ_sep).comp φ =
      mulByIntIsogenyOfNeZero W.toAffine (n := (φ.degree : ℤ)) (mod_cast φ.degree_ne_zero) := by
    calc (V_n.comp χ_sep).comp φ
      _ = V_n.comp ((χ_sep.comp φ_sep).comp
            (iterateRelativeFrobeniusIsogeny p W.toAffine n)) := by
          rw [← hStep1]
          simp only [Isogeny.comp_assoc]
      _ = V_n.comp (mulm.comp (iterateRelativeFrobeniusIsogeny p W.toAffine n)) := by
          rw [hχ_sep]
      _ = (V_n.comp (iterateRelativeFrobeniusIsogeny p W.toAffine n)).comp
            (mulByIntIsogenyOfNeZero W.toAffine (n := (φ_sep.degree : ℤ))
              (mod_cast φ_sep.degree_ne_zero)) := by
          rw [← Isogeny.comp_mulByIntIsogenyOfNeZero, ← Isogeny.comp_assoc]
      _ = (mulByIntIsogenyOfNeZero W.toAffine (n := ((p ^ n : ℕ) : ℤ))
              (mod_cast pow_ne_zero n (expChar_ne_zero F p))).comp
            (mulByIntIsogenyOfNeZero W.toAffine (n := (φ_sep.degree : ℤ))
              (mod_cast φ_sep.degree_ne_zero)) := by
          rw [hStep2]
      _ = mulByIntIsogenyOfNeZero W.toAffine (n := (φ.degree : ℤ))
            (mod_cast φ.degree_ne_zero) := by
          rw [mulByIntIsogenyOfNeZero_comp_mulByIntIsogenyOfNeZero]
          congr 1
  exact ⟨hφ_sep, hStep1, hStep2, hmulm_sep, hStep3', hStep4, hStep5,
    lam, hlam_norm, hStep6, hχ_sep, hχ⟩

end ComputationalDual

end Papers.arxiv_2104_09213
