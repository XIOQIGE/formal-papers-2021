module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan, "Free Hom-groups, Hom-rings
and Semisimple modules", arXiv:2101.03333 (arXiv:2101.03333v1),
https://arxiv.org/abs/2101.03333. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.SimpleModule.Basic
public import Papers.arxiv_2101_03333.SemisimpleHomModule

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring

/-!
# The Polynomial-Shift Hom-Ring Counterexample and Semisimple Module Repairs

Formalization of the counterexample and sharp repairs for Theorem `\label{modmod1}`
(`main.tex:2842–2847`) in Section 8 of Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, and
Esmael Peyghan, *Free Hom-groups, Hom-rings and Semisimple modules* (`arXiv:2101.03333v1`,
`main.tex`, lines 2841–2847).

## Main declarations

- `polyAddOneEquiv`, `PolyShiftHomRing`, `polyShiftHomRing_isSimpleHomRing`,
  `polyShiftCompatRingEquiv`, `polyShiftHomRing_not_isSemisimpleRing`,
  `polyShiftHomRing_not_isSemisimpleModule`, `modmod1_module_counterexample`: infinite-order
  polynomial-shift counterexample `ℚ[X]_{σ, σ}` (`σ(p(X)) = p(X + 1)`) showing that a simple
  regular left module over a unitary regular `α`-Hom-ring need not have a semisimple compatible
  module.
- `isSemisimpleModule_compat_iff_exists_simple`,
  `isSemisimpleModule_compat_of_isSimple_of_isArtinian`,
  `isSemisimpleModule_compat_of_isSimple_of_finite`: sharp repairs for Theorem `\label{modmod1}`
  (`main.tex:2842–2847`).

## Source correspondence

- Theorem `\label{modmod1}` (lines 2842–2847): `modmod1_module_counterexample`,
  `isSemisimpleModule_compat_iff_exists_simple`,
  `isSemisimpleModule_compat_of_isSimple_of_isArtinian`,
  `isSemisimpleModule_compat_of_isSimple_of_finite`.

## Formalization notes

- Theorem `\label{modmod1}` (`main.tex:2842–2847`): the printed proof assumes `β` has finite
  order and `A ▷ m` is simple over the compatible ring. On `PolyShiftHomRing = ℚ[X]_{σ, σ}`
  with `σ(p(X)) = p(X + 1)`, the ring itself is a simple regular left Hom-module
  (`polyShiftHomRing_isSimpleHomRing`), yet its compatible module over
  `CompatRingType1 PolyShiftHomRing ≃+* ℚ[X]` is not semisimple (`modmod1_module_counterexample`).
  Semisimplicity holds iff `RegularCompatAddGroup M` contains a simple submodule (in particular
  when `RegularCompatAddGroup M` is Artinian or `M` is finite).
-/

public section

namespace Papers.arxiv_2101_03333

open Function

universe u v

/-! ### Theorem `\label{modmod1}` (`main.tex:2842–2847`): `PolyShiftHomRing` and Repairs -/

section ModMod1Module

/-- Ring automorphism `p(X) ↦ p(X + 1)` on `ℚ[X]`. -/
@[expose] noncomputable def polyAddOneEquiv : Polynomial ℚ ≃+* Polynomial ℚ where
  toFun p := p.comp (Polynomial.X + 1)
  invFun p := p.comp (Polynomial.X - 1)
  left_inv p := by
    change (p.comp (Polynomial.X + 1)).comp (Polynomial.X - 1) = p
    rw [Polynomial.comp_assoc]
    simp
  right_inv p := by
    change (p.comp (Polynomial.X - 1)).comp (Polynomial.X + 1) = p
    rw [Polynomial.comp_assoc]
    simp
  map_mul' p q := Polynomial.mul_comp p q (Polynomial.X + 1)
  map_add' _ _ := Polynomial.add_comp

@[simp] theorem polyAddOneEquiv_apply (p : Polynomial ℚ) :
    polyAddOneEquiv p = p.comp (Polynomial.X + 1) := rfl

@[simp] theorem polyAddOneEquiv_symm_apply (p : Polynomial ℚ) :
    polyAddOneEquiv.symm p = p.comp (Polynomial.X - 1) := rfl

private lemma polyAddOneEquiv_iterate (k : ℕ) (p : Polynomial ℚ) :
    polyAddOneEquiv.toRingHom^[k] p = p.comp (Polynomial.X + Polynomial.C (k : ℚ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change (p.comp (Polynomial.X + Polynomial.C (k : ℚ))).comp (Polynomial.X + 1) = _
      rw [Polynomial.comp_assoc]
      congr 1
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_succ, map_add,
        map_one]
      ring

private lemma polyAddOne_not_associated_iterate {q : Polynomial ℚ} (hq : Irreducible q)
    {d : ℕ} (hd : 1 ≤ d) : ¬ Associated q (polyAddOneEquiv.toRingHom^[d] q) := by
  rintro ⟨u, hu⟩
  have hu_deg : (u : Polynomial ℚ).degree = 0 :=
    Polynomial.isUnit_iff_degree_eq_zero.mp u.isUnit
  have huC : (u : Polynomial ℚ) = Polynomial.C ((u : Polynomial ℚ).coeff 0) :=
    Polynomial.eq_C_of_degree_le_zero hu_deg.le
  set c := (u : Polynomial ℚ).coeff 0
  have hlc : (q * Polynomial.C c).leadingCoeff =
      (polyAddOneEquiv.toRingHom^[d] q).leadingCoeff := by
    rw [← huC, hu]
  have hd_iter := polyAddOneEquiv_iterate d q
  have hdegX : (Polynomial.X + Polynomial.C (d : ℚ)).natDegree = 1 :=
    Polynomial.natDegree_X_add_C (d : ℚ)
  have hlcX : (Polynomial.X + Polynomial.C (d : ℚ)).leadingCoeff = 1 :=
    Polynomial.leadingCoeff_X_add_C (d : ℚ)
  have hlc_rhs : (polyAddOneEquiv.toRingHom^[d] q).leadingCoeff = q.leadingCoeff := by
    rw [hd_iter, Polynomial.leadingCoeff_comp (by rw [hdegX]; decide), hlcX, one_pow, mul_one]
  have hc_ne : c ≠ 0 := fun hc => by
    rw [huC, hc, map_zero, mul_zero] at hu
    have := congrArg Polynomial.leadingCoeff hu
    rw [hlc_rhs, Polynomial.leadingCoeff_zero] at this
    exact hq.ne_zero (Polynomial.leadingCoeff_eq_zero.mp this.symm)
  have hlc_lhs : (q * Polynomial.C c).leadingCoeff = q.leadingCoeff * c := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  rw [hlc_lhs, hlc_rhs] at hlc
  have hc1 : c = 1 := by
    have hq0 : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq.ne_zero
    exact mul_left_cancel₀ hq0 (hlc.trans (mul_one _).symm)
  have hqeq : q = q.comp (Polynomial.X + Polynomial.C (d : ℚ)) := by
    rw [← hd_iter, ← hu, huC, hc1, map_one, mul_one]
  have heval : ∀ m : ℕ, q.eval ((m : ℚ) * (d : ℚ)) = q.eval 0 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
        have h := congrArg (Polynomial.eval ((m : ℚ) * (d : ℚ))) hqeq
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          ih] at h
        rw [Nat.cast_succ, add_mul, one_mul, ← h]
  have hinf : Set.Infinite {x : ℚ | q.eval x = (Polynomial.C (q.eval 0)).eval x} := by
    have hinj : Injective fun m : ℕ => (m : ℚ) * (d : ℚ) := by
      intro m₁ m₂ hm
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact Nat.cast_injective (mul_right_cancel₀ hd0 hm)
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨m, rfl⟩
    simp [heval m]
  have hqC : q = Polynomial.C (q.eval 0) := Polynomial.eq_of_infinite_eval_eq _ _ hinf
  by_cases hz : q.eval 0 = 0
  · rw [hz, map_zero] at hqC
    exact hq.ne_zero hqC
  · rw [hqC] at hq
    exact hq.not_isUnit (Polynomial.isUnit_C.mpr (Ne.isUnit hz))

private lemma exists_isCoprime_iterate_polyAddOne (f : Polynomial ℚ) (hf : f ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ IsCoprime f (polyAddOneEquiv.toRingHom^[k] f) := by
  classical
  by_contra hnone
  push Not at hnone
  let S : Finset (Polynomial ℚ) := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
  have hpick : ∀ n : ℕ, ∃ q ∈ S, q ∣ polyAddOneEquiv.toRingHom^[n + 1] f := fun n => by
    have hnc : ¬ IsCoprime f (polyAddOneEquiv.toRingHom^[n + 1] f) := hnone (n + 1) (by omega)
    have hnr : ¬ IsRelPrime f (polyAddOneEquiv.toRingHom^[n + 1] f) :=
      fun hr => hnc hr.isCoprime
    simp only [IsRelPrime, not_forall] at hnr
    obtain ⟨d, hdf, hdσ, hdnu⟩ := hnr
    have hd0 : d ≠ 0 := fun h => hf (by rw [h] at hdf; exact zero_dvd_iff.mp hdf)
    obtain ⟨p, hp_irred, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hdnu hd0
    obtain ⟨q, hqmem, hpq⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hf hp_irred (hpd.trans hdf)
    exact ⟨q, Multiset.mem_toFinset.mpr hqmem, hpq.dvd_iff_dvd_left.mp (hpd.trans hdσ)⟩
  choose g hgS hgdvd using hpick
  let T₀ : Finset ℕ := Finset.range (S.card * S.card + 1)
  have hgt : ∃ q ∈ S, S.card < (T₀.filter fun n => g n = q).card := by
    by_contra hle
    push Not at hle
    have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := T₀) (t := S) fun n _ => hgS n
    have hbound : ∑ q ∈ S, (T₀.filter fun n => g n = q).card ≤ ∑ _q ∈ S, S.card :=
      Finset.sum_le_sum fun q hq => hle q hq
    rw [Finset.sum_const, smul_eq_mul, ← hsum, Finset.card_range] at hbound
    omega
  obtain ⟨q, hqS, hcard⟩ := hgt
  let t : Finset ℕ := T₀.filter fun n => g n = q
  have hqirred : Irreducible q :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hqS)
  have hmap : ∀ n : ℕ, ∃ r : Polynomial ℚ,
      (n ∈ t → r ∈ S ∧ Associated (polyAddOneEquiv.symm.toRingHom^[n + 1] q) r) :=
    fun n => by
      by_cases hn : n ∈ t
      · have hgn : g n = q := (Finset.mem_filter.mp hn).2
        have hqd : q ∣ polyAddOneEquiv.toRingHom^[n + 1] f := hgn ▸ hgdvd n
        have hsymm_dvd : polyAddOneEquiv.symm.toRingHom^[n + 1] q ∣ f := by
          have hm := map_dvd (polyAddOneEquiv.symm.toRingHom ^ (n + 1)) hqd
          have hiter : ∀ (k : ℕ) (p : Polynomial ℚ),
              (polyAddOneEquiv.symm.toRingHom ^ k) p =
                polyAddOneEquiv.symm.toRingHom^[k] p := fun k p => by
            induction k with
            | zero => rfl
            | succ k ih =>
                rw [pow_succ', RingHom.coe_mul, Function.comp_apply,
                  Function.iterate_succ_apply', ih]
          have hcancel : ∀ (k : ℕ) (p : Polynomial ℚ),
              polyAddOneEquiv.symm.toRingHom^[k]
                (polyAddOneEquiv.toRingHom^[k] p) = p := fun k p => by
            induction k generalizing p with
            | zero => rfl
            | succ k ih =>
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih]
                exact polyAddOneEquiv.left_inv p
          rw [hiter, hiter, hcancel] at hm
          exact hm
        have hirr_n : Irreducible (polyAddOneEquiv.symm.toRingHom^[n + 1] q) := by
          have hind : ∀ k : ℕ, Irreducible (polyAddOneEquiv.symm.toRingHom^[k] q) := fun k => by
            induction k with
            | zero => exact hqirred
            | succ k ih =>
                rw [Function.iterate_succ_apply']
                exact (MulEquiv.irreducible_iff polyAddOneEquiv.symm.toMulEquiv).mpr ih
          exact hind (n + 1)
        obtain ⟨r, hr_mem, hqr⟩ :=
          UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hf hirr_n hsymm_dvd
        exact ⟨r, fun _ => ⟨Multiset.mem_toFinset.mpr hr_mem, hqr⟩⟩
      · exact ⟨0, fun h => absurd h hn⟩
  choose ψ hψspec using hmap
  obtain ⟨n₁, hn₁, n₂, hn₂, hne, hψeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard fun n hn => (hψspec n hn).1
  have hassoc_symm : Associated (polyAddOneEquiv.symm.toRingHom^[n₁ + 1] q)
      (polyAddOneEquiv.symm.toRingHom^[n₂ + 1] q) :=
    (hψspec n₁ hn₁).2.trans (hψeq ▸ (hψspec n₂ hn₂).2.symm)
  have hshift : ∀ (k₁ k₂ : ℕ), k₁ < k₂ →
      Associated (polyAddOneEquiv.symm.toRingHom^[k₁] q)
        (polyAddOneEquiv.symm.toRingHom^[k₂] q) →
      Associated q (polyAddOneEquiv.toRingHom^[k₂ - k₁] q) := fun k₁ k₂ hk h => by
    have hmap2 := Associated.map (polyAddOneEquiv.toRingHom ^ k₂) h
    have hpow : ∀ (k : ℕ) (p : Polynomial ℚ),
        (polyAddOneEquiv.toRingHom ^ k) p = polyAddOneEquiv.toRingHom^[k] p := fun k p => by
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [pow_succ', RingHom.coe_mul, Function.comp_apply, Function.iterate_succ_apply', ih]
    have hcancel_rs : ∀ (k : ℕ) (p : Polynomial ℚ),
        polyAddOneEquiv.toRingHom^[k] (polyAddOneEquiv.symm.toRingHom^[k] p) = p := fun k p => by
      induction k generalizing p with
      | zero => rfl
      | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih]
          exact polyAddOneEquiv.right_inv p
    have hdiff : polyAddOneEquiv.toRingHom^[k₂] (polyAddOneEquiv.symm.toRingHom^[k₁] q) =
        polyAddOneEquiv.toRingHom^[k₂ - k₁] q := by
      have hk_eq : k₂ = (k₂ - k₁) + k₁ := (Nat.sub_add_cancel hk.le).symm
      conv_lhs => rw [hk_eq, Function.iterate_add_apply, hcancel_rs]
    simp only [hpow] at hmap2
    rw [hdiff, hcancel_rs] at hmap2
    exact hmap2.symm
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact polyAddOne_not_associated_iterate hqirred (by omega)
      (hshift (n₁ + 1) (n₂ + 1) (by omega) hassoc_symm)
  · exact polyAddOne_not_associated_iterate hqirred (by omega)
      (hshift (n₂ + 1) (n₁ + 1) (by omega) hassoc_symm.symm)

/-- The unitary regular `α`-Hom-ring `ℚ[X]_{σ, σ}` for `σ(p(X)) = p(X + 1)`. -/
abbrev PolyShiftHomRing : Type :=
  TwistHomRingType1 polyAddOneEquiv.toRingHom polyAddOneEquiv.toRingHom

/-- `PolyShiftHomRing` is a simple (and hence semisimple) unitary regular `α`-Hom-ring. -/
theorem polyShiftHomRing_isSimpleHomRing : IsSimpleHomRing PolyShiftHomRing := by
  refine ⟨⟨0, 1, fun h => by
    have hv := congrArg TwistHomRingType1.val h
    simp at hv⟩, fun I => ?_⟩
  by_cases htriv : ∀ x : PolyShiftHomRing, x ∈ I → x = 0
  · left; apply Set.ext; intro x
    exact ⟨htriv x, fun hx => hx ▸ I.zero_mem⟩
  · push Not at htriv; obtain ⟨⟨p⟩, hpI, hp0⟩ := htriv; right
    have hpne : p ≠ 0 := fun h => hp0 (TwistHomRingType1.ext h)
    have hiter : ∀ n : ℕ, (⟨polyAddOneEquiv.toRingHom^[n] p⟩ : PolyShiftHomRing) ∈ I := fun n => by
      induction n with
      | zero => exact hpI
      | succ n ih =>
          have hs : (1 : PolyShiftHomRing) • ⟨polyAddOneEquiv.toRingHom^[n] p⟩ ∈ I :=
            I.smul_mem 1 ih
          convert hs using 1
          apply TwistHomRingType1.ext
          change polyAddOneEquiv.toRingHom^[n + 1] p =
            polyAddOneEquiv (1 * polyAddOneEquiv.toRingHom^[n] p)
          rw [one_mul, Function.iterate_succ_apply']
          rfl
    have hmul_iter : ∀ (n : ℕ) (r : Polynomial ℚ),
        (⟨r * polyAddOneEquiv.toRingHom^[n + 1] p⟩ : PolyShiftHomRing) ∈ I := fun n r => by
      have hs : (⟨polyAddOneEquiv.symm r⟩ : PolyShiftHomRing) •
          ⟨polyAddOneEquiv.toRingHom^[n] p⟩ ∈ I := I.smul_mem _ (hiter n)
      convert hs using 1
      apply TwistHomRingType1.ext
      change r * polyAddOneEquiv.toRingHom^[n + 1] p =
        polyAddOneEquiv (polyAddOneEquiv.symm r * polyAddOneEquiv.toRingHom^[n] p)
      rw [map_mul, polyAddOneEquiv.apply_symm_apply, Function.iterate_succ_apply']
      rfl
    let f := polyAddOneEquiv.toRingHom^[2] p
    have hfne : f ≠ 0 := by
      have hind : ∀ k : ℕ, polyAddOneEquiv.toRingHom^[k] p ≠ 0 := fun k => by
        induction k with
        | zero => exact hpne
        | succ k ih =>
            rw [Function.iterate_succ_apply']
            exact mt (map_eq_zero_iff polyAddOneEquiv.toRingHom polyAddOneEquiv.injective).mp ih
      exact hind 2
    obtain ⟨k, hk, u, v, huv⟩ := exists_isCoprime_iterate_polyAddOne f hfne
    have hf_eq : polyAddOneEquiv.toRingHom^[k] f = polyAddOneEquiv.toRingHom^[k + 2] p := by
      dsimp [f]
    have haI : (⟨polyAddOneEquiv.symm u * polyAddOneEquiv.toRingHom^[1] p⟩ :
        PolyShiftHomRing) ∈ I := hmul_iter 0 (polyAddOneEquiv.symm u)
    have hbI : (⟨polyAddOneEquiv.symm v * polyAddOneEquiv.toRingHom^[k + 1] p⟩ :
        PolyShiftHomRing) ∈ I := hmul_iter k (polyAddOneEquiv.symm v)
    have h1I : (1 : PolyShiftHomRing) ∈ I := by
      convert I.add_mem haI hbI using 1
      apply TwistHomRingType1.ext
      change (1 : Polynomial ℚ) =
        polyAddOneEquiv (polyAddOneEquiv.symm u * polyAddOneEquiv.toRingHom^[1] p +
          polyAddOneEquiv.symm v * polyAddOneEquiv.toRingHom^[k + 1] p)
      rw [map_add, map_mul, map_mul, polyAddOneEquiv.apply_symm_apply,
        polyAddOneEquiv.apply_symm_apply]
      have h12 : polyAddOneEquiv (polyAddOneEquiv.toRingHom^[1] p) = f := rfl
      have hk12 : polyAddOneEquiv (polyAddOneEquiv.toRingHom^[k + 1] p) =
          polyAddOneEquiv.toRingHom^[k] f := by
        change polyAddOneEquiv.toRingHom (polyAddOneEquiv.toRingHom^[k + 1] p) = _
        rw [hf_eq, show k + 2 = (k + 1) + 1 by omega]
        exact (Function.iterate_succ_apply' polyAddOneEquiv.toRingHom (k + 1) p).symm
      rw [h12, hk12, huv]
    ext ⟨z⟩
    simp only [LeftHomSubmodule.mem_top, iff_true]
    have hzI := I.smul_mem ⟨polyAddOneEquiv.symm z⟩ h1I
    convert hzI using 1
    apply TwistHomRingType1.ext
    change z = polyAddOneEquiv (polyAddOneEquiv.symm z * 1)
    rw [mul_one, polyAddOneEquiv.apply_symm_apply]

/-- Canonical ring isomorphism `CompatRingType1 PolyShiftHomRing ≃+* ℚ[X]`. -/
noncomputable def polyShiftCompatRingEquiv : CompatRingType1 PolyShiftHomRing ≃+* Polynomial ℚ where
  toFun x := x.val.val
  invFun r := ⟨⟨r⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    change ((HomRingType1.mulTwistEquiv PolyShiftHomRing).symm (x.val * y.val)).val =
      x.val.val * y.val.val
    apply polyAddOneEquiv.injective
    have h := congrArg TwistHomRingType1.val
      (HomRingType1.mulTwist_mulTwistEquiv_symm (x.val * y.val))
    simp only [HomRingType1.mulTwist_eq_twist_apply, TwistHomRingType1.val_twist,
      TwistHomRingType1.val_mul] at h
    exact h
  map_add' x y := by
    change ((AddHomGroup.twistEquiv PolyShiftHomRing).symm (x.val + y.val)).val =
      x.val.val + y.val.val
    apply polyAddOneEquiv.injective
    have h := congrArg TwistHomRingType1.val
      (AddHomGroup.twist_twistEquiv_symm (x.val + y.val))
    simp only [TwistHomRingType1.val_twist, TwistHomRingType1.val_add] at h
    exact h

private lemma polyRat_not_isSemisimpleRing : ¬ IsSemisimpleRing (Polynomial ℚ) := by
  intro hss
  let I : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X}
  obtain ⟨J, hcompl⟩ := exists_isCompl I
  by_cases hJ : J = ⊥
  · rw [hJ] at hcompl
    have htop : I = ⊤ := by simpa using hcompl.sup_eq_top
    have h1 : (1 : Polynomial ℚ) ∈ I := by rw [htop]; trivial
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
    have h0 := congrArg (Polynomial.eval 0) hq
    simp at h0
  · obtain ⟨q, hqJ, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    have hmemI : Polynomial.X * q ∈ I :=
      Ideal.mul_mem_right q I (Ideal.subset_span (Set.mem_singleton _))
    have hmemJ : Polynomial.X * q ∈ J := J.smul_mem Polynomial.X hqJ
    have hbot : Polynomial.X * q ∈ I ⊓ J := ⟨hmemI, hmemJ⟩
    rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hbot
    exact hq0 ((mul_eq_zero.mp hbot).resolve_left Polynomial.X_ne_zero)

/-- `CompatRingType1 PolyShiftHomRing` is not a semisimple ring. -/
theorem polyShiftHomRing_not_isSemisimpleRing :
    ¬ IsSemisimpleRing (CompatRingType1 PolyShiftHomRing) := by
  intro h
  have : IsSemisimpleRing (CompatRingType1 PolyShiftHomRing) := h
  exact polyRat_not_isSemisimpleRing polyShiftCompatRingEquiv.isSemisimpleRing

/-- `RegularCompatAddGroup PolyShiftHomRing` is not a semisimple compatible module. -/
theorem polyShiftHomRing_not_isSemisimpleModule :
    ¬ IsSemisimpleModule (CompatRingType1 PolyShiftHomRing)
      (RegularCompatAddGroup PolyShiftHomRing) := by
  intro hmod
  let σ : CompatRingType1 PolyShiftHomRing →+* Polynomial ℚ := polyShiftCompatRingEquiv.toRingHom
  have : RingHomSurjective σ := ⟨polyShiftCompatRingEquiv.surjective⟩
  let l : RegularCompatAddGroup PolyShiftHomRing →ₛₗ[σ] Polynomial ℚ :=
    { toFun := fun m => m.val.val
      map_add' := fun x y => by
        change ((AddHomGroup.twistEquiv PolyShiftHomRing).symm (x.val + y.val)).val =
          x.val.val + y.val.val
        apply polyAddOneEquiv.injective
        have h := congrArg TwistHomRingType1.val
          (AddHomGroup.twist_twistEquiv_symm (x.val + y.val))
        simp only [TwistHomRingType1.val_twist, TwistHomRingType1.val_add] at h
        exact h
      map_smul' := fun a m => by
        change ((AddHomGroup.twistEquiv PolyShiftHomRing).symm (a.val * m.val)).val =
          σ a * m.val.val
        apply polyAddOneEquiv.injective
        have h := congrArg TwistHomRingType1.val
          (AddHomGroup.twist_twistEquiv_symm (a.val * m.val))
        simp only [TwistHomRingType1.val_twist, TwistHomRingType1.val_mul] at h
        exact h }
  have hbij : Bijective l :=
    ⟨fun ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ h => by change a = b at h; rw [h], fun p => ⟨⟨⟨p⟩⟩, rfl⟩⟩
  exact polyRat_not_isSemisimpleRing
    ((LinearMap.isSemisimpleModule_iff_of_bijective l hbij).mp hmod)

/-- Counterexample to literal Theorem `\label{modmod1}` (`main.tex:2842–2847`): a regular
simple left module over a unitary regular `α`-Hom-ring whose compatible module is not
semisimple. -/
theorem modmod1_module_counterexample :
    ∃ (A : Type) (_ : UnitaryHomRingType1 A) (_ : IsAlphaHomRingType1 A)
        (_ : IsRegularHomRingType1 A) (M : Type) (_ : AddHomGroup M)
        (_ : IsAddCommHomGroup M) (_ : IsRegularAddHomGroup M) (_ : LeftHomModule A M),
      IsSimpleHomModule A M ∧ ¬ IsSemisimpleModule (CompatRingType1 A) (RegularCompatAddGroup M) :=
  ⟨PolyShiftHomRing, inferInstance, inferInstance, inferInstance, PolyShiftHomRing,
    inferInstance, inferInstance, inferInstance, inferInstance,
    polyShiftHomRing_isSimpleHomRing, polyShiftHomRing_not_isSemisimpleModule⟩

/-- Sharp repair for Theorem `\label{modmod1}` (`main.tex:2842–2847`): for a simple regular
left `A`-Hom-module `M` over a unitary regular `α`-Hom-ring `A`, `RegularCompatAddGroup M` is
semisimple iff it contains at least one simple `CompatRingType1 A`-submodule. -/
theorem isSemisimpleModule_compat_iff_exists_simple {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] [IsRegularHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M]
    (hM : IsSimpleHomModule A M) :
    IsSemisimpleModule (CompatRingType1 A) (RegularCompatAddGroup M) ↔
      ∃ S₀ : Submodule (CompatRingType1 A) (RegularCompatAddGroup M),
        IsSimpleModule (CompatRingType1 A) S₀ := by
  constructor
  · intro hss
    have : Nontrivial (RegularCompatAddGroup M) := by
      obtain ⟨x, y, hxy⟩ := hM.1
      exact ⟨⟨⟨x⟩, ⟨y⟩, fun h => hxy (congrArg RegularCompatAddGroup.val h)⟩⟩
    exact IsSemisimpleModule.exists_simple_submodule
      (CompatRingType1 A) (RegularCompatAddGroup M)
  · rintro ⟨S₀, hS₀⟩
    let α' := CompatRingType1.alphaRingEquiv A
    let β' := RegularCompatAddGroup.twistAddEquiv M
    have : RingHomSurjective α'.toRingHom := ⟨α'.surjective⟩
    let l : RegularCompatAddGroup M →ₛₗ[α'.toRingHom] RegularCompatAddGroup M :=
      { toAddHom := β'.toAddMonoidHom
        map_smul' := fun a m => compat_twist_smul a m }
    have hstep : ∀ P : Submodule (CompatRingType1 A) (RegularCompatAddGroup M),
        IsSimpleModule (CompatRingType1 A) ↥P →
          IsSimpleModule (CompatRingType1 A) ↥(P.map l) := fun P hP => by
      have hbij : Bijective (l.submoduleMap P) :=
        ⟨LinearMap.submoduleMap_injective β'.injective P,
          LinearMap.submoduleMap_surjective l P⟩
      exact (LinearMap.isSimpleModule_iff_of_bijective (l.submoduleMap P) hbij).mp hP
    let KP : ℕ → { P : Submodule (CompatRingType1 A) (RegularCompatAddGroup M) //
        IsSimpleModule (CompatRingType1 A) ↥P } :=
      Nat.rec ⟨S₀, hS₀⟩ fun _ p => ⟨p.1.map l, hstep p.1 p.2⟩
    let K : ℕ → Submodule (CompatRingType1 A) (RegularCompatAddGroup M) := fun n => (KP n).1
    have hKsimple : ∀ n : ℕ, IsSimpleModule (CompatRingType1 A) ↥(K n) := fun n => (KP n).2
    let S : Submodule (CompatRingType1 A) (RegularCompatAddGroup M) := ⨆ n : ℕ, K n
    have hSl : S.map l ≤ S := by
      rw [Submodule.map_le_iff_le_comap]
      refine iSup_le fun n => ?_
      rw [← Submodule.map_le_iff_le_comap]
      exact le_iSup K (n + 1)
    let N : LeftHomSubmodule A M :=
      { carrier := {m : M | (⟨m⟩ : RegularCompatAddGroup M) ∈ S}
        zero_mem' := S.zero_mem
        add_mem' := fun {x y} hx hy => by
          have hx' : (⟨x⟩ : RegularCompatAddGroup M) ∈ S := hx
          have hy' : (⟨y⟩ : RegularCompatAddGroup M) ∈ S := hy
          have hsum : (⟨x⟩ + ⟨y⟩ : RegularCompatAddGroup M) ∈ S := S.add_mem hx' hy'
          have him : l (⟨x⟩ + ⟨y⟩ : RegularCompatAddGroup M) ∈ S := hSl ⟨_, hsum, rfl⟩
          have heq : l (⟨x⟩ + ⟨y⟩ : RegularCompatAddGroup M) = ⟨x + y⟩ := by
            apply RegularCompatAddGroup.ext
            change AddHomGroup.twist ((AddHomGroup.twistEquiv M).symm (x + y)) = x + y
            exact AddHomGroup.twist_twistEquiv_symm (x + y)
          change (⟨x + y⟩ : RegularCompatAddGroup M) ∈ S
          rwa [← heq]
        neg_mem' := fun {x} hx => S.neg_mem hx
        smul_mem' := fun a {x} hx => by
          have hx' : (⟨x⟩ : RegularCompatAddGroup M) ∈ S := hx
          have hsm : (⟨a⟩ : CompatRingType1 A) • (⟨x⟩ : RegularCompatAddGroup M) ∈ S :=
            S.smul_mem ⟨a⟩ hx'
          have him : l ((⟨a⟩ : CompatRingType1 A) • (⟨x⟩ : RegularCompatAddGroup M)) ∈ S :=
            hSl ⟨_, hsm, rfl⟩
          have heq : l ((⟨a⟩ : CompatRingType1 A) • (⟨x⟩ : RegularCompatAddGroup M)) =
              ⟨a • x⟩ := by
            apply RegularCompatAddGroup.ext
            exact (CompatRingType1.hom_smul_eq ⟨a⟩ ⟨x⟩).symm
          change (⟨a • x⟩ : RegularCompatAddGroup M) ∈ S
          rwa [← heq] }
    have hNne : (N : Set M) ≠ {(0 : M)} := fun hbot => by
      have hnt : Nontrivial S₀ := hS₀.nontrivial
      obtain ⟨⟨⟨x⟩, hx0⟩, hxne⟩ := exists_ne (0 : S₀)
      have hxN : x ∈ (N : Set M) := le_iSup K 0 hx0
      rw [hbot, Set.mem_singleton_iff] at hxN
      exact hxne (Subtype.ext (RegularCompatAddGroup.ext hxN))
    have hNtop : N = ⊤ := (hM.2 N).resolve_left hNne
    have hStop : S = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨m⟩ _
      have hm : m ∈ N := by rw [hNtop]; trivial
      exact hm
    apply IsSemisimpleModule.of_sSup_simples_eq_top
    rw [eq_top_iff, ← hStop]
    exact iSup_le fun n => le_sSup (hKsimple n)

/-- Sharp repair for `\label{modmod1}`: every simple regular left `A`-Hom-module whose
compatible module is Artinian is semisimple over `CompatRingType1 A`. -/
theorem isSemisimpleModule_compat_of_isSimple_of_isArtinian {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] [IsRegularHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M]
    (hM : IsSimpleHomModule A M) [IsArtinian (CompatRingType1 A) (RegularCompatAddGroup M)] :
    IsSemisimpleModule (CompatRingType1 A) (RegularCompatAddGroup M) := by
  refine (isSemisimpleModule_compat_iff_exists_simple hM).mpr ?_
  let nonZero := {L : Submodule (CompatRingType1 A) (RegularCompatAddGroup M) | L ≠ ⊥}
  have hne : nonZero.Nonempty := ⟨⊤, fun hbot => by
    obtain ⟨x, y, hxy⟩ := hM.1
    have hx : (⟨x⟩ : RegularCompatAddGroup M) ∈ (⊥ : Submodule (CompatRingType1 A)
        (RegularCompatAddGroup M)) := by rw [← hbot]; trivial
    have hy : (⟨y⟩ : RegularCompatAddGroup M) ∈ (⊥ : Submodule (CompatRingType1 A)
        (RegularCompatAddGroup M)) := by rw [← hbot]; trivial
    rw [Submodule.mem_bot] at hx hy
    exact hxy (congrArg RegularCompatAddGroup.val (hx.trans hy.symm))⟩
  obtain ⟨S₀, hS₀ne, hmin⟩ := IsArtinian.set_has_minimal nonZero hne
  have : Nontrivial ↥S₀ := Submodule.nontrivial_iff_ne_bot.mpr hS₀ne
  refine ⟨S₀, ?_⟩
  rw [isSimpleModule_iff, isSimpleOrder_iff]
  refine ⟨⟨⟨⊥, ⊤, bot_ne_top⟩⟩, fun K => ?_⟩
  by_cases hK : K = ⊥
  · exact Or.inl hK
  · right
    have hK' : (K.map S₀.subtype) ∈ nonZero := fun hbot => hK <| by
      rw [eq_bot_iff]
      intro y hyK
      have hy0 : (y : RegularCompatAddGroup M) ∈ (⊥ : Submodule (CompatRingType1 A)
          (RegularCompatAddGroup M)) := hbot ▸ Submodule.mem_map_of_mem hyK
      rw [Submodule.mem_bot] at hy0
      exact Subtype.ext hy0
    have hle : K.map S₀.subtype ≤ S₀ := Submodule.map_subtype_le S₀ K
    have heq : K.map S₀.subtype = S₀ := by
      by_contra hne'
      exact hmin _ hK' (lt_of_le_of_ne hle hne')
    rw [eq_top_iff]
    intro x _
    have hx : (x : RegularCompatAddGroup M) ∈ K.map S₀.subtype := by rw [heq]; exact x.2
    obtain ⟨y, hyK, hyx⟩ := Submodule.mem_map.mp hx
    exact (Subtype.ext hyx) ▸ hyK

/-- Sharp repair for `\label{modmod1}`: every finite simple regular left `A`-Hom-module has a
semisimple compatible module over `CompatRingType1 A`. -/
theorem isSemisimpleModule_compat_of_isSimple_of_finite {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] [IsRegularHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M]
    [Finite M] (hM : IsSimpleHomModule A M) :
    IsSemisimpleModule (CompatRingType1 A) (RegularCompatAddGroup M) := by
  have : Finite (RegularCompatAddGroup M) :=
    Finite.of_equiv M ⟨RegularCompatAddGroup.mk, RegularCompatAddGroup.val,
      fun _ => rfl, fun _ => rfl⟩
  have : IsArtinian (CompatRingType1 A) (RegularCompatAddGroup M) := isArtinian_of_finite
  exact isSemisimpleModule_compat_of_isSimple_of_isArtinian hM

end ModMod1Module

end Papers.arxiv_2101_03333

end
