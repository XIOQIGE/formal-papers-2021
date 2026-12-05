module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giordano Santilli, Daniele Taufer,
   "First-degree prime ideals of composite extensions", arXiv:2111.04660,
   https://arxiv.org/abs/2111.04660, DOI: https://doi.org/10.1515/jmc-2024-0036. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.NumberTheory.NumberField.Basic

import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Local Irreducible Factor Degrees and Global Splitting-Field Degree

Formalization of the local-to-global polynomial factor degree divisibility result of Giordano
Santilli and Daniele Taufer, *First-degree prime ideals of composite extensions*
(`arXiv:2111.04660v3`, `main.tex`, lines 440–465).

Given an integer polynomial `f : ℤ[X]` whose reduction modulo a prime `p` is nonzero, every
irreducible factor `h : (ZMod p)[X]` of `f mod p` has degree dividing the global splitting-field
degree `[SplittingField (f_ℚ) : ℚ]`, proved via the Galois ramification-inertia identity
`[L : ℚ] = e f g` on a prime ideal of `𝓞 L` lying over `(p)`.

## Main declarations

* `not_forall_natDegree_dvd_finrank_splittingField`: counterexample when `f mod p = 0`, witnessed
  by `f = 2(X - 1)`, `p = 2`, and `h = X^2 + X + 1`.
* `natDegree_dvd_finrank_splittingField_of_irreducible_dvd_mod`: if `f mod p ≠ 0` and `h` is an
  irreducible divisor of `f mod p`, then `h.natDegree` divides
  `Module.finrank ℚ (f.map (Int.castRingHom ℚ)).SplittingField`.
* `natDegree_dvd_finrank_splittingField_of_monic`: unconditional specialization to monic
  polynomials `f : ℤ[X]`.

## Source correspondence

* `main.tex`, Proposition 3.9 (lines 440–465):
  `not_forall_natDegree_dvd_finrank_splittingField`,
  `natDegree_dvd_finrank_splittingField_of_irreducible_dvd_mod`,
  `natDegree_dvd_finrank_splittingField_of_monic`.

## Formalization Notes

* `main.tex`, Proposition 3.9 (lines 440–465,
  `arXiv:2111.04660v3`): the statement omits the nonvanishing condition `f mod p ≠ 0`. For
  `f(x) = 2(x - 1) ∈ ℤ[x]`, `p = 2`, and `h(x) = x^2 + x + 1 ∈ 𝔽_2[x]`, one has `f ≠ 0`, `h`
  irreducible, and `h ∣ 0 = f mod 2`, whereas the splitting field of `f` over `ℚ` is `ℚ` of degree
  `1` and `deg h = 2 ∤ 1` (`not_forall_natDegree_dvd_finrank_splittingField`). Repaired with
  `f.map (Int.castRingHom (ZMod p)) ≠ 0` in
  `natDegree_dvd_finrank_splittingField_of_irreducible_dvd_mod`, which holds automatically when `f`
  is monic (`natDegree_dvd_finrank_splittingField_of_monic`).
-/

public section

namespace Papers.arxiv_2111_04660

open Polynomial
open scoped NumberField IntermediateField nonZeroDivisors

private lemma splits_of_natDegree_le_one_field {F : Type*} [Field F] {q : F[X]}
    (hq : q.natDegree ≤ 1) : q.Splits := by
  by_cases hlc : q.leadingCoeff = 0
  · rw [leadingCoeff_eq_zero.mp hlc]; exact Splits.zero
  · let _ : Invertible q.leadingCoeff := invertibleOfNonzero hlc
    exact Splits.of_natDegree_le_one_of_invertible hq inferInstance

private lemma splits_map_residue_of_splits_fractionRing {R K : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K] :
    ∀ {n : ℕ} {g : R[X]}, g.natDegree ≤ n → (g.map (algebraMap R K)).Splits →
      (g.map (IsLocalRing.residue R)).Splits
  | 0, g, hdeg, _ =>
      Splits.of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (natDegree_map_le.trans hdeg))
  | n + 1, g, hdeg, hg => by
      by_cases hg0 : g = 0
      · simp [hg0, Splits.zero]
      by_cases hg_deg0 : g.natDegree = 0
      · exact splits_map_residue_of_splits_fractionRing (n := 0) (Nat.le_of_eq hg_deg0) hg
      have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
      have hgK_deg : (g.map (algebraMap R K)).degree ≠ 0 := by
        rw [degree_map_eq_of_injective hinj, degree_eq_natDegree hg0]
        exact Nat.cast_ne_zero.mpr hg_deg0
      obtain ⟨α, hα⟩ := hg.exists_eval_eq_zero hgK_deg
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj R⁰ α
      have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
      let _ : NormalizedGCDMonoid R := Nonempty.some inferInstance
      let q₀ : R[X] := C (b : R) * X - C a
      have hq₀_deg : q₀.natDegree = 1 := by
        dsimp [q₀]; rw [sub_eq_add_neg, ← C_neg, natDegree_add_C, natDegree_C_mul hb0, natDegree_X]
      have hq₀_ne : q₀ ≠ 0 := fun h ↦ by simp [h] at hq₀_deg
      let q : R[X] := q₀.primPart
      have hq_prim : q.IsPrimitive := q₀.isPrimitive_primPart
      have hq_ne : q ≠ 0 := hq_prim.ne_zero
      have hq₀_eq : C q₀.content * q = q₀ := q₀.eq_C_content_mul_primPart.symm
      have hc0 : q₀.content ≠ 0 := content_eq_zero_iff.not.mpr hq₀_ne
      have hq_deg : q.natDegree = 1 := by
        have h1 : (C q₀.content * q).natDegree = 1 := by rw [hq₀_eq]; exact hq₀_deg
        rwa [natDegree_C_mul hc0] at h1
      have hqK_dvd : q.map (algebraMap R K) ∣ g.map (algebraMap R K) := by
        obtain ⟨d, hd⟩ := dvd_iff_isRoot.mpr hα
        have hq₀_map : q₀.map (algebraMap R K) = C (algebraMap R K (b : R)) * (X - C α) := by
          dsimp [q₀]
          rw [Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, map_C, mul_sub, ← C_mul,
            mul_comm (algebraMap R K (b : R)) α, hab]
        have hm := congr_arg (Polynomial.map (algebraMap R K)) hq₀_eq
        rw [Polynomial.map_mul, map_C, hq₀_map] at hm
        have hbK0 : algebraMap R K (b : R) ≠ 0 :=
          map_ne_zero_of_mem_nonZeroDivisors (algebraMap R K) hinj b.2
        refine ⟨C (algebraMap R K q₀.content) * C (algebraMap R K (b : R))⁻¹ * d, ?_⟩
        calc
          g.map (algebraMap R K)
              = C (algebraMap R K (b : R))⁻¹ * (C (algebraMap R K (b : R)) * (X - C α)) * d := by
                rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hbK0, C_1, one_mul, ← hd]
          _ = C (algebraMap R K (b : R))⁻¹ *
                (C (algebraMap R K q₀.content) * q.map (algebraMap R K)) * d := by rw [hm]
          _ = q.map (algebraMap R K) *
                (C (algebraMap R K q₀.content) * C (algebraMap R K (b : R))⁻¹ * d) := by ring
      obtain ⟨r, hgr⟩ := hq_prim.dvd_of_fraction_map_dvd_fraction_map hqK_dvd
      have hr_ne : r ≠ 0 := right_ne_zero_of_mul (hgr ▸ hg0)
      have hr_deg : r.natDegree ≤ n := by
        have hsum : g.natDegree = q.natDegree + r.natDegree := by
          rw [hgr, natDegree_mul hq_ne hr_ne]
        omega
      have hrK_splits : (r.map (algebraMap R K)).Splits := by
        have hgK_mul : (q.map (algebraMap R K) * r.map (algebraMap R K)).Splits := by
          rwa [← Polynomial.map_mul, ← hgr]
        exact ((splits_mul ((Polynomial.map_ne_zero_iff hinj).mpr hq_ne)
          ((Polynomial.map_ne_zero_iff hinj).mpr hr_ne)).mp hgK_mul).2
      rw [hgr, Polynomial.map_mul]
      exact (splits_of_natDegree_le_one_field (natDegree_map_le.trans hq_deg.le)).mul
        (splits_map_residue_of_splits_fractionRing hr_deg hrK_splits)

/-- Counterexample to the unguarded degree-divisibility statement when `f mod p = 0`: for
`f = 2(X - 1) ∈ ℤ[X]`, `p = 2`, and `h = X^2 + X + 1 ∈ (ZMod 2)[X]`, `f ≠ 0`, `p` is prime, `h`
is irreducible, and `h ∣ f mod 2 = 0`, yet `h.natDegree = 2` does not divide
`[SplittingField (f_ℚ) : ℚ] = 1`. -/
theorem not_forall_natDegree_dvd_finrank_splittingField :
    ¬ ∀ (f : ℤ[X]) (p : ℕ) (h : (ZMod p)[X]),
      f ≠ 0 → p.Prime → Irreducible h → h ∣ f.map (Int.castRingHom (ZMod p)) →
        h.natDegree ∣ Module.finrank ℚ (f.map (Int.castRingHom ℚ)).SplittingField := by
  intro H
  let f : ℤ[X] := (2 : ℤ[X]) * (X - 1)
  let h : (ZMod 2)[X] := X ^ 2 + X + 1
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hc : f.eval 0 = -2 := by simp [f]
    rw [h0, eval_zero] at hc; omega
  have hf_mod : f.map (Int.castRingHom (ZMod 2)) = 0 := by
    have h2 : (2 : ℤ[X]).map (Int.castRingHom (ZMod 2)) = 0 := by
      rw [← C_ofNat, map_C, (show Int.castRingHom (ZMod 2) 2 = 0 by decide), C_0]
    dsimp [f]; rw [Polynomial.map_mul, h2, zero_mul]
  have hh_deg : h.natDegree = 2 := by dsimp [h]; compute_degree!
  have hh_noroot : ∀ x : ZMod 2, h.eval x ≠ 0 := fun x ↦ by
    dsimp [h]; rw [eval_add, eval_add, eval_pow, eval_X, eval_one]; fin_cases x <;> decide
  have hh_irr : Irreducible h := by
    refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
    by_cases ha0 : a = 0
    · exfalso; exact hh_noroot 0 (by simp [hab, ha0])
    by_cases hb0 : b = 0
    · exfalso; exact hh_noroot 0 (by simp [hab, hb0])
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← natDegree_mul ha0 hb0, ← hab, hh_deg]
    by_cases ha_deg : a.natDegree = 0
    · left; rw [eq_C_of_natDegree_eq_zero ha_deg] at ha0 ⊢
      exact isUnit_C.mpr (IsUnit.mk0 _ (C_ne_zero.mp ha0))
    by_cases hb_deg : b.natDegree = 0
    · right; rw [eq_C_of_natDegree_eq_zero hb_deg] at hb0 ⊢
      exact isUnit_C.mpr (IsUnit.mk0 _ (C_ne_zero.mp hb0))
    exfalso
    have ha1 : a.natDegree = 1 := by omega
    obtain ⟨u, v, huv⟩ := exists_eq_X_add_C_of_natDegree_le_one ha1.le
    have hu0 : u ≠ 0 := fun hu0 ↦ by rw [huv, hu0] at ha1; simp at ha1
    have ha_eval : a.eval (-v * u⁻¹) = 0 := by
      rw [huv, eval_add, eval_mul, eval_C, eval_X, eval_C, mul_comm (-v) u⁻¹, ← mul_assoc,
        mul_inv_cancel₀ hu0, one_mul, neg_add_cancel]
    exact hh_noroot (-v * u⁻¹) (by rw [hab, eval_mul, ha_eval, zero_mul])
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  have hfQ_splits : (fQ.map (algebraMap ℚ ℚ)).Splits := by
    have hfQ_eq : fQ.map (algebraMap ℚ ℚ) = C (2 : ℚ) * (X - C 1) := by
      dsimp [fQ, f]
      rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_ofNat, map_X, Polynomial.map_one,
        Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_ofNat, map_X, Polynomial.map_one,
        C_ofNat, C_1]
    rw [hfQ_eq]; exact (Splits.C 2).mul (Splits.X_sub_C 1)
  have hbot : (⊤ : Subalgebra ℚ fQ.SplittingField) = ⊥ :=
    (IsSplittingField.splits_iff fQ.SplittingField fQ).mp (by simpa using hfQ_splits)
  have hfinrank : Module.finrank ℚ fQ.SplittingField = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      ⟨RingHom.injective _, fun y ↦ Algebra.mem_bot.mp (hbot ▸ Algebra.mem_top)⟩
  have hdiv := H f 2 h hf_ne Nat.prime_two hh_irr (hf_mod ▸ dvd_zero h)
  rw [hh_deg, hfinrank] at hdiv; omega

private lemma natDegree_dvd_finrank_of_irreducible_of_splits {F K : Type*} [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] {h : F[X]} (hh : Irreducible h)
    (hs : (h.map (algebraMap F K)).Splits) :
    h.natDegree ∣ Module.finrank F K := by
  have hh_K_deg : (h.map (algebraMap F K)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (RingHom.injective (algebraMap F K)),
      degree_eq_natDegree hh.ne_zero]
    exact Nat.cast_ne_zero.mpr hh.natDegree_pos.ne'
  obtain ⟨α₀, hα₀⟩ := hs.exists_eval_eq_zero hh_K_deg
  have hα₀_aeval : aeval α₀ h = 0 := by rwa [aeval_def, ← eval_map]
  have hα₀_int : IsIntegral F α₀ := Algebra.IsIntegral.isIntegral α₀
  have hmin_dvd : minpoly F α₀ ∣ h := minpoly.dvd F α₀ hα₀_aeval
  have hdeg_eq : h.natDegree = (minpoly F α₀).natDegree :=
    le_antisymm (natDegree_le_of_dvd
      (Irreducible.dvd_symm (minpoly.irreducible hα₀_int) hh hmin_dvd) (minpoly.ne_zero hα₀_int))
      (natDegree_le_of_dvd hmin_dvd hh.ne_zero)
  rw [hdeg_eq, ← IntermediateField.adjoin.finrank hα₀_int]
  exact ⟨Module.finrank F⟮α₀⟯ K, (Module.finrank_mul_finrank F F⟮α₀⟯ K).symm⟩

private lemma splits_quotient_of_splits_fractionRing {B L : Type*} [CommRing B]
    [IsDedekindDomain B] [Field L] [Algebra B L] [IsFractionRing B L] {P : Ideal B}
    [hP_prime : P.IsPrime] (hP : P ≠ ⊥) {g : B[X]} (hg : (g.map (algebraMap B L)).Splits) :
    (g.map (Ideal.Quotient.mk P)).Splits := by
  have _ : P.IsMaximal := hP_prime.isMaximal hP
  let R := Localization.AtPrime P
  have hdvr : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hP R
  let _ : IsPrincipalIdealRing R := hdvr.toIsPrincipalIdealRing
  let _ : UniqueFactorizationMonoid R := PrincipalIdealRing.to_uniqueFactorizationMonoid
  let _ : NormalizedGCDMonoid R := Nonempty.some inferInstance
  let fRL : R →+* L :=
    IsLocalization.map (M := P.primeCompl) L (T := B⁰) (RingHom.id B)
      P.primeCompl_le_nonZeroDivisors
  let _ : Algebra R L := fRL.toAlgebra
  have _ : IsScalarTower B R L :=
    IsLocalization.localization_isScalarTower_of_submonoid_le R L P.primeCompl B⁰
      P.primeCompl_le_nonZeroDivisors
  have _ : IsFractionRing R L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl R L
  have hgR_L : ((g.map (algebraMap B R)).map (algebraMap R L)).Splits := by
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hres : ((g.map (algebraMap B R)).map (IsLocalRing.residue R)).Splits :=
    splits_map_residue_of_splits_fractionRing le_rfl hgR_L
  let eQ : (B ⧸ P) ≃+* P.ResidueField :=
    RingEquiv.ofBijective _ P.bijective_algebraMap_quotient_residueField
  have heq : g.map (Ideal.Quotient.mk P) =
      (((g.map (algebraMap B R)).map (IsLocalRing.residue R)).map eQ.symm.toRingHom) := by
    simp only [Polynomial.map_map]; congr 1; ext b; apply eQ.injective
    have h1 : eQ (Ideal.Quotient.mk P b) = algebraMap B P.ResidueField b :=
      P.algebraMap_quotient_residueField_mk b
    have h2 : eQ ((eQ.symm.toRingHom.comp ((IsLocalRing.residue R).comp (algebraMap B R))) b) =
        IsLocalRing.residue R (algebraMap B R b) := eQ.apply_symm_apply _
    rw [h1, h2, ← IsLocalRing.ResidueField.algebraMap_eq]
    exact IsScalarTower.algebraMap_apply B R P.ResidueField b
  rw [heq]; exact hres.map eQ.symm.toRingHom

/-- If `f : ℤ[X]` has nonzero reduction modulo a prime `p` and `h : (ZMod p)[X]` is an
irreducible divisor of `f mod p`, then `h.natDegree` divides the global degree
`[SplittingField (f_ℚ) : ℚ]`. -/
theorem natDegree_dvd_finrank_splittingField_of_irreducible_dvd_mod {f : ℤ[X]} {p : ℕ}
    (hp : p.Prime) (hf_mod : f.map (Int.castRingHom (ZMod p)) ≠ 0) {h : (ZMod p)[X]}
    (hh : Irreducible h) (hdvd : h ∣ f.map (Int.castRingHom (ZMod p))) :
    h.natDegree ∣ Module.finrank ℚ (f.map (Int.castRingHom ℚ)).SplittingField := by
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  let L := fQ.SplittingField
  let _ : NumberField L := {}
  let _ : IsGalois ℚ L := {}
  let B := 𝓞 L
  let G := L ≃ₐ[ℚ] L
  let _ : MulSemiringAction G B := IsIntegralClosure.MulSemiringAction ℤ ℚ L B
  have _ : IsGaloisGroup G ℤ B := IsGaloisGroup.of_isFractionRing G ℤ B ℚ L
  let p₀ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have _ : p₀.IsPrime := (Ideal.span_singleton_prime (Int.ofNat_ne_zero.mpr hp.ne_zero)).mpr hp_int
  have _ : p₀.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_int.irreducible
  obtain ⟨P, hP_prime, hP_over⟩ := (inferInstance : Nonempty (p₀.primesOver B))
  have hinertia_dvd : P.inertiaDeg ℤ ∣ Module.finrank ℚ L := by
    have hgal := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p₀ B G
    rw [IsGaloisGroup.card_eq_finrank G ℚ L, Ideal.inertiaDegIn_eq_inertiaDeg p₀ P G] at hgal
    exact ⟨(p₀.primesOver B).ncard * p₀.ramificationIdxIn B, by linear_combination -hgal⟩
  have hp_in_P : (p : B) ∈ P := by
    have hp_mem : (p : ℤ) ∈ P.under ℤ := hP_over.over ▸ Ideal.mem_span_singleton_self (p : ℤ)
    simpa [Ideal.under] using hp_mem
  have hP_ne_bot : P ≠ ⊥ := fun hbot ↦
    hp.ne_zero (Nat.cast_eq_zero.mp (Ideal.mem_bot.mp (hbot ▸ hp_in_P)))
  have _ : P.IsMaximal := hP_prime.isMaximal hP_ne_bot
  let _ : Field (ℤ ⧸ p₀) := Ideal.Quotient.field p₀
  let _ : Field (B ⧸ P) := Ideal.Quotient.field P
  let gB : B[X] := f.map (algebraMap ℤ B)
  have hgB_L : (gB.map (algebraMap B L)).Splits := by
    have hg_eq : gB.map (algebraMap B L) = fQ.map (algebraMap ℚ L) := by
      simp only [gB, fQ, Polynomial.map_map]; congr 1
    rw [hg_eq]; exact Polynomial.SplittingField.splits fQ
  have hg_quot_splits : (gB.map (Ideal.Quotient.mk P)).Splits :=
    splits_quotient_of_splits_fractionRing hP_ne_bot hgB_L
  let eFp : ZMod p ≃+* (ℤ ⧸ p₀) := (Int.quotientSpanNatEquivZMod p).symm
  let ι : ZMod p →+* (B ⧸ P) := (algebraMap (ℤ ⧸ p₀) (B ⧸ P)).comp eFp.toRingHom
  have hmap_eq : (f.map (Int.castRingHom (ZMod p))).map ι = gB.map (Ideal.Quotient.mk P) := by
    simp only [gB, Polynomial.map_map]; congr 1; exact Subsingleton.elim _ _
  have hι_inj : Function.Injective ι :=
    (RingHom.injective (algebraMap (ℤ ⧸ p₀) (B ⧸ P))).comp eFp.injective
  have hf_BP_ne : gB.map (Ideal.Quotient.mk P) ≠ 0 := by
    rw [← hmap_eq]; exact (Polynomial.map_ne_zero_iff hι_inj).mpr hf_mod
  obtain ⟨q, hfq⟩ := hdvd
  have hmul_BP : gB.map (Ideal.Quotient.mk P) = h.map ι * q.map ι := by
    rw [← hmap_eq, hfq, Polynomial.map_mul]
  have hh_BP_ne : h.map ι ≠ 0 := (Polynomial.map_ne_zero_iff hι_inj).mpr hh.ne_zero
  have hq_BP_ne : q.map ι ≠ 0 := right_ne_zero_of_mul (hmul_BP ▸ hf_BP_ne)
  have hh_splits_ι : (h.map ι).Splits :=
    ((splits_mul hh_BP_ne hq_BP_ne).mp (hmul_BP ▸ hg_quot_splits)).1
  let h₀ : (ℤ ⧸ p₀)[X] := h.map eFp.toRingHom
  have hh₀_splits : (h₀.map (algebraMap (ℤ ⧸ p₀) (B ⧸ P))).Splits := by
    simpa [h₀, ι, Polynomial.map_map] using hh_splits_ι
  have hh₀_irr : Irreducible h₀ := by
    let Φ : (ZMod p)[X] ≃+* (ℤ ⧸ p₀)[X] := Polynomial.mapEquiv eFp
    change Irreducible (Φ h)
    have hunit : ∀ x, IsUnit (Φ.symm x) → IsUnit x := fun x hx ↦ by
      have hx' : IsUnit (Φ (Φ.symm x)) := Φ.toRingHom.isUnit_map hx
      rwa [Φ.apply_symm_apply] at hx'
    refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · have hu' : IsUnit (Φ.symm (Φ h)) := Φ.symm.toRingHom.isUnit_map hu
      rw [Φ.symm_apply_apply] at hu'; exact hh.not_isUnit hu'
    · have hab' : h = Φ.symm a * Φ.symm b := by rw [← map_mul, ← hab, Φ.symm_apply_apply]
      exact (hh.isUnit_or_isUnit hab').imp (hunit a) (hunit b)
  have hh₀_deg : h₀.natDegree = h.natDegree := natDegree_map_eq_of_injective eFp.injective h
  have hdeg_dvd_BP : h.natDegree ∣ Module.finrank (ℤ ⧸ p₀) (B ⧸ P) := by
    rw [← hh₀_deg]; exact natDegree_dvd_finrank_of_irreducible_of_splits hh₀_irr hh₀_splits
  rw [← Ideal.inertiaDeg_eq_of_isMaximal p₀ P] at hdeg_dvd_BP
  exact hdeg_dvd_BP.trans hinertia_dvd

/-- For a monic integer polynomial `f : ℤ[X]`, a prime `p`, and an irreducible factor
`h : (ZMod p)[X]` of `f mod p`, `h.natDegree` divides `[SplittingField (f_ℚ) : ℚ]`. -/
theorem natDegree_dvd_finrank_splittingField_of_monic {f : ℤ[X]} (hf : f.Monic) {p : ℕ}
    (hp : p.Prime) {h : (ZMod p)[X]} (hh : Irreducible h)
    (hdvd : h ∣ f.map (Int.castRingHom (ZMod p))) :
    h.natDegree ∣ Module.finrank ℚ (f.map (Int.castRingHom ℚ)).SplittingField := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact natDegree_dvd_finrank_splittingField_of_irreducible_dvd_mod hp
    (hf.map (Int.castRingHom (ZMod p))).ne_zero hh hdvd

end Papers.arxiv_2111_04660

end
