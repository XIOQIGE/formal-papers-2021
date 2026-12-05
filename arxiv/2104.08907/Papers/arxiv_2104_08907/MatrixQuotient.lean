module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surdive Atamewoue Tsafack, Arnaud Fobasso
   Tchinda, Yuming Feng, Selestin Ndjeya, "A non commutative generalization BL-rings",
   arXiv:2104.08907v1, https://arxiv.org/abs/2104.08907v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Papers.arxiv_2104_08907.Defs

import PaperLib.Algebra.PseudoMVAlgebra.PartialAdd

/-!
# Matrix Rings, Quotient Rings, and Annihilator Comaximality for Pseudo BL-Rings

This module formalizes Section 3 results on matrix rings and quotient rings from Tsafack, Tchinda,
Feng, and Ndjeya, *A non commutative generalization BL-rings* (`arXiv:2104.08907`):

- Preservation of multiplication rings (`\label{lem2}`), `PBLR-1` (`\label{lem3}`), ideal sums and
  residuations (`\label{lem4}`), and the pseudo BL-ring property under full matrix rings
  `Matrix n n R`.
- Application to Noetherian commutative multiplication rings, discrete valuation rings, and
  (generalized) Łukasiewicz rings (Example 3.11), yielding the concrete noncommutative pseudo
  BL-ring `Matrix (Fin 2) (Fin 2) ℤ`.
- Compatibility of annihilators and residuations with quotient rings `R ⧸ I` (`\label{lem5}`),
  implication `PBLR-2 → PBLR-3` (`\label{prop2'''}`), characterization of `PBLR-2` via `PBLR-3` in
  all quotients (`\label{prop2'}`), quotient closure of multiplication rings (`\label{prop2''}`),
  global-from-quotient `PBLR-3` (`\label{prop3}`), global equivalence between `PBLR-2` and `PBLR-3`
  across multiplication rings (`\label{cor1}`), and quotient closure of pseudo BL-rings
  (`\label{cor2}`).

## Main declarations

- `Papers.arxiv_2104_08907.IsMultiplicationRing.matrix`,
  `Papers.arxiv_2104_08907.satisfiesPBLR1_matrix_of_isMultiplicationRing`,
  `Papers.arxiv_2104_08907.matrix_sup`, `Papers.arxiv_2104_08907.matrix_impL`,
  `Papers.arxiv_2104_08907.matrix_impR`, `Papers.arxiv_2104_08907.IsPseudoBLRing.matrix`.
- `Papers.arxiv_2104_08907.isPseudoBLRing_of_isNoetherianRing_of_isMultiplicationRing`,
  `Papers.arxiv_2104_08907.IsPseudoBLRing.matrix_of_isNoetherianRing_of_isMultiplicationRing`,
  `Papers.arxiv_2104_08907.isPseudoBLRing_of_isDiscreteValuationRing`,
  `Papers.arxiv_2104_08907.IsPseudoBLRing.matrix_of_isDiscreteValuationRing`,
  `Papers.arxiv_2104_08907.IsGeneralizedLukasiewiczRing`,
  `Papers.arxiv_2104_08907.IsGeneralizedLukasiewiczRing.isPseudoBLRing`,
  `Papers.arxiv_2104_08907.IsGeneralizedLukasiewiczRing.isPseudoBLRing_matrix`,
  `Papers.arxiv_2104_08907.isGeneralizedLukasiewiczRing_zmod_four`,
  `Papers.arxiv_2104_08907.isPseudoBLRing_matrix_fin_two_int`.
- `Papers.arxiv_2104_08907.quotient_annihilatorL`,
  `Papers.arxiv_2104_08907.quotient_annihilatorR`, `Papers.arxiv_2104_08907.quotient_impL`,
  `Papers.arxiv_2104_08907.quotient_impR`.
- `Papers.arxiv_2104_08907.SatisfiesPBLR2.satisfiesPBLR3`,
  `Papers.arxiv_2104_08907.satisfiesPBLR2_iff_forall_quotient_satisfiesPBLR3`,
  `Papers.arxiv_2104_08907.IsMultiplicationRing.quotient`,
  `Papers.arxiv_2104_08907.satisfiesPBLR3_of_isMultiplicationRing_of_quotient`,
  `Papers.arxiv_2104_08907.forall_isMultiplicationRing_pblr2_iff_pblr3`,
  `Papers.arxiv_2104_08907.IsPseudoBLRing.quotient`.

## Source correspondence

- `A_Non_Commutative_generalization_BL-ring.tex`
  (`arXiv:2104.08907`):
  - Section 3 (`\label{lem2}`, `\label{lem3}`, `\label{lem4}`, Example 3.11):
    `IsMultiplicationRing.matrix`, `satisfiesPBLR1_matrix_of_isMultiplicationRing`, `matrix_sup`,
    `matrix_impL`, `matrix_impR`, `IsPseudoBLRing.matrix`,
    `isPseudoBLRing_of_isNoetherianRing_of_isMultiplicationRing`,
    `IsPseudoBLRing.matrix_of_isNoetherianRing_of_isMultiplicationRing`,
    `isPseudoBLRing_of_isDiscreteValuationRing`, `IsPseudoBLRing.matrix_of_isDiscreteValuationRing`,
    `IsGeneralizedLukasiewiczRing`, `IsGeneralizedLukasiewiczRing.isPseudoBLRing`,
    `IsGeneralizedLukasiewiczRing.isPseudoBLRing_matrix`,
    `isGeneralizedLukasiewiczRing_zmod_four`, `isPseudoBLRing_matrix_fin_two_int`.
  - Section 3 (`\label{lem5}`, `\label{prop2'''}`, `\label{prop2'}`, `\label{prop2''}`,
    `\label{prop3}`, `\label{cor1}`, `\label{cor2}`):
    `quotient_annihilatorL`, `quotient_annihilatorR`, `quotient_impL`, `quotient_impR`,
    `SatisfiesPBLR2.satisfiesPBLR3`, `satisfiesPBLR2_iff_forall_quotient_satisfiesPBLR3`,
    `IsMultiplicationRing.quotient`, `satisfiesPBLR3_of_isMultiplicationRing_of_quotient`,
    `forall_isMultiplicationRing_pblr2_iff_pblr3`, `IsPseudoBLRing.quotient`.

## Formalization Notes

Example 3.11(1) restricts to commutative Noetherian multiplication rings (`[CommRing C]`); see
`README.md` (`## Formalization Notes`) and `Papers.arxiv_2104_08907.NoetherianCounterexample` for a
noncommutative left and right Noetherian multiplication-ring counterexample. See also
`README.md` (`## Formalization Notes`) for discrepancies in later sections.
-/

@[expose] public section

namespace Papers.arxiv_2104_08907

section MatrixRings

variable {R : Type*} [Ring R] {n : Type*} [Fintype n]

private lemma twoSidedIdeal_eq_bot_of_subsingleton {A : Type*} [NonUnitalNonAssocRing A]
    [Subsingleton A] (I : TwoSidedIdeal A) : I = ⊥ :=
  TwoSidedIdeal.ext fun x ↦ by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ ↦ (⊥ : TwoSidedIdeal A).zero_mem, fun _ ↦ I.zero_mem⟩

/-- Lemma 3.8 (`\label{lem2}`): if `R` is a unital multiplication ring, then `Matrix n n R` is
a multiplication ring. -/
theorem IsMultiplicationRing.matrix (hmul : IsMultiplicationRing R) :
    IsMultiplicationRing (Matrix n n R) := by
  classical
  by_cases hne : Nonempty n
  · let e : TwoSidedIdeal R ≃o TwoSidedIdeal (Matrix n n R) := TwoSidedIdeal.orderIsoMatrix
    intro ℐ 𝒥 hℐ𝒥
    have hIJ : e.symm ℐ ≤ e.symm 𝒥 := e.symm.monotone hℐ𝒥
    obtain ⟨K, K', hK, hK'⟩ := hmul (e.symm ℐ) (e.symm 𝒥) hIJ
    refine ⟨e K, e K', ?_, ?_⟩
    · calc
        ℐ = e (e.symm ℐ) := (e.apply_symm_apply ℐ).symm
        _ = (e.symm 𝒥 * K).matrix n := congrArg e hK
        _ = (e.symm 𝒥).matrix n * e K := TwoSidedIdeal.matrix_mul n (e.symm 𝒥) K
        _ = 𝒥 * e K := by rw [show (e.symm 𝒥).matrix n = e (e.symm 𝒥) from rfl, e.apply_symm_apply]
    · calc
        ℐ = e (e.symm ℐ) := (e.apply_symm_apply ℐ).symm
        _ = (K' * e.symm 𝒥).matrix n := congrArg e hK'
        _ = e K' * (e.symm 𝒥).matrix n := TwoSidedIdeal.matrix_mul n K' (e.symm 𝒥)
        _ = e K' * 𝒥 := by rw [show (e.symm 𝒥).matrix n = e (e.symm 𝒥) from rfl, e.apply_symm_apply]
  · rw [not_nonempty_iff] at hne
    intro ℐ 𝒥 _
    have hℐ : ℐ = ⊥ := twoSidedIdeal_eq_bot_of_subsingleton ℐ
    have h𝒥 : 𝒥 = ⊥ := twoSidedIdeal_eq_bot_of_subsingleton 𝒥
    subst hℐ h𝒥
    exact ⟨⊥, ⊥, by rw [TwoSidedIdeal.bot_mul], by rw [TwoSidedIdeal.bot_mul]⟩

/-- Lemma 3.9 (`\label{lem3}`): if `R` is a unital multiplication ring, then `Matrix n n R`
satisfies `PBLR-1`. -/
theorem satisfiesPBLR1_matrix_of_isMultiplicationRing (hmul : IsMultiplicationRing R) :
    SatisfiesPBLR1 (Matrix n n R) :=
  satisfiesPBLR1_iff_isMultiplicationRing.mpr hmul.matrix

/-- Lemma 3.10(1) (`\label{lem4}`): forming matrix two-sided ideals commutes with ideal sums:
`(I ⊔ J).matrix n = I.matrix n ⊔ J.matrix n`. -/
theorem matrix_sup (I J : TwoSidedIdeal R) :
    (I ⊔ J).matrix n = I.matrix n ⊔ J.matrix n := by
  classical
  by_cases hne : Nonempty n
  · exact (TwoSidedIdeal.orderIsoMatrix (R := R) (n := n)).map_sup I J
  · rw [not_nonempty_iff] at hne
    rw [twoSidedIdeal_eq_bot_of_subsingleton ((I ⊔ J).matrix n),
      twoSidedIdeal_eq_bot_of_subsingleton (I.matrix n),
      twoSidedIdeal_eq_bot_of_subsingleton (J.matrix n), bot_sup_eq]

/-- Lemma 3.10(2) (`\label{lem4}`, left residuation):
`(impL I J).matrix n = impL (I.matrix n) (J.matrix n)`. -/
theorem matrix_impL (I J : TwoSidedIdeal R) :
    (impL I J).matrix n = impL (I.matrix n) (J.matrix n) := by
  classical
  refine TwoSidedIdeal.ext fun A ↦ ?_
  simp only [TwoSidedIdeal.mem_matrix, mem_impL_iff]
  refine ⟨fun h B hB i j ↦ ?_, fun h i j a ha ↦ ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_induction _ (· ∈ J) (fun _ _ ↦ J.add_mem) J.zero_mem fun t _ ↦
      h i t (B t j) (hB t j)
  · have hB : ∀ p q, Matrix.single j j a p q ∈ I := fun p q ↦ by
      rw [Matrix.single_apply]; split_ifs; exacts [ha, I.zero_mem]
    simpa [Matrix.mul_apply, Matrix.single_apply] using h _ hB i j

/-- Lemma 3.10(2) (`\label{lem4}`, right residuation):
`(impR I J).matrix n = impR (I.matrix n) (J.matrix n)`. -/
theorem matrix_impR (I J : TwoSidedIdeal R) :
    (impR I J).matrix n = impR (I.matrix n) (J.matrix n) := by
  classical
  refine TwoSidedIdeal.ext fun B ↦ ?_
  simp only [TwoSidedIdeal.mem_matrix, mem_impR_iff]
  refine ⟨fun h A hA i j ↦ ?_, fun h i j a ha ↦ ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_induction _ (· ∈ J) (fun _ _ ↦ J.add_mem) J.zero_mem fun t _ ↦
      h t j (A i t) (hA i t)
  · have hA : ∀ p q, Matrix.single i i a p q ∈ I := fun p q ↦ by
      rw [Matrix.single_apply]; split_ifs; exacts [ha, I.zero_mem]
    simpa [Matrix.mul_apply, Matrix.single_apply] using h _ hA i j

/-- Matrix ring closure of pseudo BL-rings: if `R` is a unital pseudo BL-ring, then
`Matrix n n R` is a pseudo BL-ring for any finite index type `n`. -/
theorem IsPseudoBLRing.matrix (h : IsPseudoBLRing R) :
    IsPseudoBLRing (Matrix n n R) := by
  classical
  refine ⟨isGeneratedByIdempotents_of_ring (Matrix n n R),
    satisfiesPBLR1_matrix_of_isMultiplicationRing
      (satisfiesPBLR1_iff_isMultiplicationRing.mp h.satisfiesPBLR1), ?_⟩
  by_cases hne : Nonempty n
  · let e : TwoSidedIdeal R ≃o TwoSidedIdeal (Matrix n n R) := TwoSidedIdeal.orderIsoMatrix
    intro ℐ 𝒥
    have hℐ : ℐ = (e.symm ℐ).matrix n := (e.apply_symm_apply ℐ).symm
    have h𝒥 : 𝒥 = (e.symm 𝒥).matrix n := (e.apply_symm_apply 𝒥).symm
    rw [hℐ, h𝒥, ← matrix_impL, ← matrix_impL, ← matrix_impR, ← matrix_impR,
      ← matrix_sup, ← matrix_sup, (h.satisfiesPBLR2 _ _).1, (h.satisfiesPBLR2 _ _).2,
      TwoSidedIdeal.matrix_top]
    exact ⟨rfl, rfl⟩
  · rw [not_nonempty_iff] at hne
    intro ℐ 𝒥
    have h1 : (⊥ : TwoSidedIdeal (Matrix n n R)) = ⊤ :=
      (twoSidedIdeal_eq_bot_of_subsingleton ⊤).symm
    exact ⟨by rw [twoSidedIdeal_eq_bot_of_subsingleton (impL ℐ 𝒥 ⊔ impL 𝒥 ℐ), h1],
      by rw [twoSidedIdeal_eq_bot_of_subsingleton (impR ℐ 𝒥 ⊔ impR 𝒥 ℐ), h1]⟩

/-- Every discrete valuation ring is a commutative unital pseudo BL-ring. -/
theorem isPseudoBLRing_of_isDiscreteValuationRing (D : Type*) [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] : IsPseudoBLRing D := by
  have htot : ∀ I J : TwoSidedIdeal D, I ≤ J ∨ J ≤ I := by
    intro I J
    let e := IsDiscreteValuationRing.idealOrderIsoENat D
    rcases le_total (e I.asIdeal) (e J.asIdeal) with hle | hle
    · left; intro x hx
      rw [← TwoSidedIdeal.mem_asIdeal] at hx ⊢
      exact (e.map_rel_iff.mp hle) hx
    · right; intro x hx
      rw [← TwoSidedIdeal.mem_asIdeal] at hx ⊢
      exact (e.map_rel_iff.mp hle) hx
  refine ⟨isGeneratedByIdempotents_of_ring D, ?_, ?_⟩
  · rw [satisfiesPBLR1_iff_isMultiplicationRing]
    intro I J hIJ
    obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal I.asIdeal
    obtain ⟨b, hb⟩ := Submodule.IsPrincipal.principal J.asIdeal
    have hab : Ideal.span {a} ≤ Ideal.span {b} := by
      simpa only [← ha, ← hb] using TwoSidedIdeal.asIdeal.monotone hIJ
    obtain ⟨c, rfl⟩ := Ideal.span_singleton_le_span_singleton.mp hab
    let K : TwoSidedIdeal D := (Ideal.span {c}).toTwoSided
    have hmul : I = J * K := by
      apply TwoSidedIdeal.asIdeal_injective
      rw [TwoSidedIdeal.asIdeal_mul, ha, hb]
      have hK : K.asIdeal = Ideal.span {c} :=
        Submodule.ext fun _ ↦ TwoSidedIdeal.mem_asIdeal.trans Ideal.mem_toTwoSided
      rw [hK]
      exact (Ideal.span_singleton_mul_span_singleton b c).symm
    exact ⟨K, K, hmul, mul_comm J K ▸ hmul⟩
  · intro I J
    suffices hL : impL I J ⊔ impL J I = ⊤ by
      exact ⟨hL, by rw [← commRing_impL_eq_impR I J, ← commRing_impL_eq_impR J I]; exact hL⟩
    rcases htot I J with hIJ | hJI
    · rw [le_impL_of_le hIJ, top_sup_eq]
    · rw [le_impL_of_le hJI, sup_top_eq]

/-- Example 3.11: for any discrete valuation ring `D`, the matrix ring `Matrix n n D` is a
pseudo BL-ring. -/
theorem IsPseudoBLRing.matrix_of_isDiscreteValuationRing (D : Type*) [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] : IsPseudoBLRing (Matrix n n D) :=
  (isPseudoBLRing_of_isDiscreteValuationRing D).matrix

/-- Every Noetherian commutative unital multiplication ring is a pseudo BL-ring. -/
theorem isPseudoBLRing_of_isNoetherianRing_of_isMultiplicationRing {C : Type*} [CommRing C]
    [IsNoetherianRing C] (hmul : IsMultiplicationRing C) : IsPseudoBLRing C := by
  have hp1 : SatisfiesPBLR1 C := satisfiesPBLR1_iff_isMultiplicationRing.mpr hmul
  refine ⟨isGeneratedByIdempotents_of_ring C, hp1, ?_⟩
  intro I J
  suffices hL : impL I J ⊔ impL J I = ⊤ by
    exact ⟨hL, by rw [← commRing_impL_eq_impR I J, ← commRing_impL_eq_impR J I]; exact hL⟩
  by_contra hne
  obtain ⟨M, hMmax, hleM⟩ := TwoSidedIdeal.exists_le_isMaximal hne
  have himpLJ_le : impL I J ≤ M := le_sup_left.trans hleM
  have himpJI_le : impL J I ≤ M := le_sup_right.trans hleM
  have hfg : (I ⊔ J).asIdeal.FG := IsNoetherian.noetherian (I ⊔ J).asIdeal
  have hsmul : (I ⊔ J).asIdeal ≤ M.asIdeal • (I ⊔ J).asIdeal := by
    have hIJ_le : I ⊔ J ≤ M * (I ⊔ J) := by
      calc
        I ⊔ J = (I ⊔ J) ⊓ I ⊔ (I ⊔ J) ⊓ J := by
          rw [inf_eq_right.mpr le_sup_left, inf_eq_right.mpr le_sup_right]
        _ = impL (I ⊔ J) I * (I ⊔ J) ⊔ impL (I ⊔ J) J * (I ⊔ J) := by
          rw [(hp1 (I ⊔ J) I).2, (hp1 (I ⊔ J) J).2]
        _ = impL J I * (I ⊔ J) ⊔ impL I J * (I ⊔ J) := by
          rw [sup_impL_left, sup_impL_right]
        _ ≤ M * (I ⊔ J) ⊔ M * (I ⊔ J) := sup_le_sup
          (TwoSidedIdeal.mul_le_mul_right himpJI_le (I ⊔ J))
          (TwoSidedIdeal.mul_le_mul_right himpLJ_le (I ⊔ J))
        _ = M * (I ⊔ J) := sup_idem _
    simpa only [smul_eq_mul, ← TwoSidedIdeal.asIdeal_mul] using
      TwoSidedIdeal.asIdeal.monotone hIJ_le
  obtain ⟨r, hr1, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    M.asIdeal (I ⊔ J).asIdeal hfg hsmul
  have hr_imp : r ∈ impL I J := by
    rw [mem_impL_iff]
    intro a ha
    have ha_sup : a ∈ (I ⊔ J).asIdeal :=
      TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.mem_sup_left ha)
    have h0 : r * a = 0 := by simpa only [smul_eq_mul] using hr0 a ha_sup
    rw [h0]
    exact J.zero_mem
  have hrM : r ∈ M := himpLJ_le hr_imp
  have h1M : (1 : C) ∈ M := by
    have hr1' : r - 1 ∈ M := TwoSidedIdeal.mem_asIdeal.mp hr1
    have hneg : -(r - 1) ∈ M := M.neg_mem hr1'
    have hsum : r + -(r - 1) ∈ M := M.add_mem hrM hneg
    simpa using hsum
  exact hMmax.ne_top ((TwoSidedIdeal.one_mem_iff M).mp h1M)

/-- Example 3.11(1): for any Noetherian commutative unital multiplication ring `C`, the matrix
ring `Matrix n n C` is a pseudo BL-ring. -/
theorem IsPseudoBLRing.matrix_of_isNoetherianRing_of_isMultiplicationRing {C : Type*} [CommRing C]
    [IsNoetherianRing C] (hmul : IsMultiplicationRing C) : IsPseudoBLRing (Matrix n n C) :=
  (isPseudoBLRing_of_isNoetherianRing_of_isMultiplicationRing hmul).matrix

/-- A unital ring `U` is a *generalized Łukasiewicz ring* (Kadji–Lele–Nganou 2016; commutative
Łukasiewicz rings of Belluce–Di Nola 2009) if `TwoSidedIdeal U` is order-isomorphic to a
`PseudoMVAlgebra` `M` under a bijection sending ideal multiplication to `PseudoMVAlgebra.pMul`. -/
def IsGeneralizedLukasiewiczRing.{u} (U : Type u) [Ring U] : Prop :=
  ∃ (M : Type u) (_ : PseudoMVAlgebra M) (e : TwoSidedIdeal U ≃o M),
    ∀ I J : TwoSidedIdeal U, e (I * J) = PseudoMVAlgebra.pMul (e I) (e J)

open PaperLib in
/-- Every generalized Łukasiewicz ring (in particular, every commutative Łukasiewicz ring, such as
`ZMod 4`) is a pseudo BL-ring. -/
theorem IsGeneralizedLukasiewiczRing.isPseudoBLRing {U : Type*} [Ring U]
    (h : IsGeneralizedLukasiewiczRing U) : IsPseudoBLRing U := by
  obtain ⟨M, hMV, e, hmul⟩ := h
  let L : PseudoBLAlgebra M := @PseudoMVAlgebra.toPseudoBLAlgebra M hMV
  have hmulL : ∀ I J : TwoSidedIdeal U,
      e (I * J) = @HMul.hMul M M M (@instHMul M L.toMonoid.toMul) (e I) (e J) := hmul
  have himpL : ∀ I J : TwoSidedIdeal U, e (impL I J) = @PseudoBLAlgebra.impL M L (e I) (e J) := by
    intro I J
    refine le_antisymm ?_ ?_
    · rw [@PseudoBLAlgebra.le_impL_iff M L, ← hmulL]
      exact e.monotone (le_impL_iff.mp le_rfl)
    · rw [← e.symm_apply_le]
      refine le_impL_iff.mpr ?_
      rw [← e.map_rel_iff, hmulL, e.apply_symm_apply]
      exact @PseudoBLAlgebra.impL_mul_le M L (e I) (e J)
  have himpR : ∀ I J : TwoSidedIdeal U, e (impR I J) = @PseudoBLAlgebra.impR M L (e I) (e J) := by
    intro I J
    refine le_antisymm ?_ ?_
    · rw [@PseudoBLAlgebra.le_impR_iff M L, ← hmulL]
      exact e.monotone (le_impR_iff.mp le_rfl)
    · rw [← e.symm_apply_le]
      refine le_impR_iff.mpr ?_
      rw [← e.map_rel_iff, hmulL, e.apply_symm_apply]
      exact @PseudoBLAlgebra.mul_impR_le M L (e I) (e J)
  rw [isPseudoBLRing_iff_pseudoBLAlgebra_axioms]
  refine ⟨fun I J ↦ ⟨?_, ?_⟩, fun I J ↦ ⟨?_, ?_⟩⟩
  · apply e.injective
    rw [e.map_inf, hmulL, himpL]
    exact @PseudoBLAlgebra.inf_eq_impL_mul M L (e I) (e J)
  · apply e.injective
    rw [e.map_inf, hmulL, himpR]
    exact @PseudoBLAlgebra.inf_eq_mul_impR M L (e I) (e J)
  · apply e.injective
    rw [e.map_sup, e.map_top, himpL, himpL, @PseudoBLAlgebra.impL_sup_impL M L]
    exact @PseudoBLAlgebra.one_eq_top M L
  · apply e.injective
    rw [e.map_sup, e.map_top, himpR, himpR, @PseudoBLAlgebra.impR_sup_impR M L]
    exact @PseudoBLAlgebra.one_eq_top M L

/-- Example 3.11(2): for any generalized Łukasiewicz ring `U`, the matrix ring `Matrix n n U`
is a pseudo BL-ring. -/
theorem IsGeneralizedLukasiewiczRing.isPseudoBLRing_matrix {U : Type*} [Ring U]
    (h : IsGeneralizedLukasiewiczRing U) : IsPseudoBLRing (Matrix n n U) :=
  h.isPseudoBLRing.matrix

/-- Concrete intended-domain witness for generalized Łukasiewicz rings: `ZMod 4` is a
generalized Łukasiewicz ring via `TwoSidedIdeal (ZMod 4) ≃o PseudoMVAlgebra.ThreeChain`. -/
theorem isGeneralizedLukasiewiczRing_zmod_four : IsGeneralizedLukasiewiczRing (ZMod 4) := by
  classical
  let I2 : TwoSidedIdeal (ZMod 4) := (Ideal.span {(2 : ZMod 4)}).toTwoSided
  have hz4 : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  have hbot_lt : (⊥ : TwoSidedIdeal (ZMod 4)) ≠ I2 := fun h ↦ by
    have h2 : (2 : ZMod 4) ∈ I2 := Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton_self 2)
    rw [← h, TwoSidedIdeal.mem_bot] at h2
    exact (by decide : (2 : ZMod 4) ≠ 0) h2
  have hI2_ne_top : I2 ≠ ⊤ := fun h ↦ by
    have h1 : (1 : ZMod 4) ∈ I2 := by rw [h]; trivial
    rcases Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp h1) with ⟨k, hk⟩
    exact (by decide : ∀ k : ZMod 4, 2 * k ≠ 1) k hk.symm
  have hideal_cases : ∀ I : TwoSidedIdeal (ZMod 4), I = ⊥ ∨ I = I2 ∨ I = ⊤ := by
    intro I
    by_cases h1 : (1 : ZMod 4) ∈ I
    · right; right; exact (TwoSidedIdeal.one_mem_iff I).mp h1
    · by_cases h2 : (2 : ZMod 4) ∈ I
      · right; left
        refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
        · rcases hz4 x with rfl | rfl | rfl | rfl
          · exact I2.zero_mem
          · exact False.elim (h1 hx)
          · exact Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton_self 2)
          · exfalso; apply h1
            have h33 : (3 : ZMod 4) * 3 = 1 := by decide
            exact h33 ▸ I.mul_mem_left 3 3 hx
        · rcases Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp hx) with ⟨k, rfl⟩
          exact I.mul_mem_right 2 k h2
      · left
        ext x; rw [TwoSidedIdeal.mem_bot]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ I.zero_mem⟩
        rcases hz4 x with rfl | rfl | rfl | rfl
        · rfl
        · exact False.elim (h1 hx)
        · exact False.elim (h2 hx)
        · exfalso; apply h2
          have h23 : (2 : ZMod 4) * 3 = 2 := by decide
          exact h23 ▸ I.mul_mem_left 2 3 hx
  let toChain (I : TwoSidedIdeal (ZMod 4)) : PseudoMVAlgebra.ThreeChain :=
    if (1 : ZMod 4) ∈ I then .one else if (2 : ZMod 4) ∈ I then .half else .zero
  let ofChain : PseudoMVAlgebra.ThreeChain → TwoSidedIdeal (ZMod 4)
    | .zero => ⊥
    | .half => I2
    | .one => ⊤
  have hto_bot : toChain ⊥ = .zero := by
    simp [toChain, TwoSidedIdeal.mem_bot,
      show (1 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 0 by decide]
  have hto_I2 : toChain I2 = .half := by
    have h1 : (1 : ZMod 4) ∉ I2 := fun h ↦ hI2_ne_top ((TwoSidedIdeal.one_mem_iff I2).mp h)
    have h2 : (2 : ZMod 4) ∈ I2 := Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton_self 2)
    simp [toChain, h1, h2]
  have hto_top : toChain ⊤ = .one := by
    simp [toChain]
  have hchain_order : ∀ a b : PseudoMVAlgebra.ThreeChain,
      a ≤ b ↔ (a = .zero ∨ (a = .half ∧ b ≠ .zero) ∨ b = .one) := by
    intro a b
    rw [PseudoMVAlgebra.le_iff_pNegL_add_eq_one]
    cases a <;> cases b <;> decide
  have hle_chain : ∀ a b : PseudoMVAlgebra.ThreeChain, a ≤ b ↔ ofChain a ≤ ofChain b := by
    intro a b
    rw [hchain_order]
    cases a <;> cases b
    · exact ⟨fun _ ↦ le_rfl, fun _ ↦ Or.inl rfl⟩
    · exact ⟨fun _ ↦ bot_le, fun _ ↦ Or.inl rfl⟩
    · exact ⟨fun _ ↦ bot_le, fun _ ↦ Or.inl rfl⟩
    · exact ⟨fun h ↦ by simp at h, fun h ↦ False.elim (hbot_lt (le_antisymm bot_le h))⟩
    · exact ⟨fun _ ↦ le_rfl, fun _ ↦ Or.inr (Or.inl ⟨rfl, nofun⟩)⟩
    · exact ⟨fun _ ↦ le_top, fun _ ↦ Or.inr (Or.inr rfl)⟩
    · exact ⟨fun h ↦ by simp at h,
        fun h ↦ False.elim (hbot_lt (le_antisymm bot_le (le_top.trans h)))⟩
    · exact ⟨fun h ↦ by simp at h, fun h ↦ False.elim (hI2_ne_top (top_le_iff.mp h))⟩
    · exact ⟨fun _ ↦ le_rfl, fun _ ↦ Or.inr (Or.inr rfl)⟩
  let e : TwoSidedIdeal (ZMod 4) ≃o PseudoMVAlgebra.ThreeChain :=
    { toFun := toChain
      invFun := ofChain
      left_inv I := by
        rcases hideal_cases I with rfl | rfl | rfl
        · rw [hto_bot]
        · rw [hto_I2]
        · rw [hto_top]
      right_inv c := by
        cases c
        · exact hto_bot
        · exact hto_I2
        · exact hto_top
      map_rel_iff' {I J} := by
        change toChain I ≤ toChain J ↔ I ≤ J
        rcases hideal_cases I with rfl | rfl | rfl <;>
          rcases hideal_cases J with rfl | rfl | rfl <;>
          simp only [hto_bot, hto_I2, hto_top] <;>
          rw [hle_chain] }
  have hI2_mul : I2 * I2 = ⊥ := by
    refine le_bot_iff.mp (TwoSidedIdeal.mul_le.mpr fun x hx y hy ↦ ?_)
    rcases Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp hx) with ⟨a, rfl⟩
    rcases Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp hy) with ⟨b, rfl⟩
    rw [TwoSidedIdeal.mem_bot]
    have h4 : (2 : ZMod 4) * 2 = 0 := by decide
    calc
      (2 * a) * (2 * b) = ((2 : ZMod 4) * 2) * (a * b) := by ring
      _ = 0 := by rw [h4, zero_mul]
  refine ⟨PseudoMVAlgebra.ThreeChain, PseudoMVAlgebra.ThreeChain.instPseudoMVAlgebra, e, ?_⟩
  intro I J
  change toChain (I * J) = PseudoMVAlgebra.pMul (toChain I) (toChain J)
  rcases hideal_cases I with rfl | rfl | rfl <;>
    rcases hideal_cases J with rfl | rfl | rfl <;>
    simp only [TwoSidedIdeal.bot_mul, TwoSidedIdeal.mul_bot, TwoSidedIdeal.top_mul,
      TwoSidedIdeal.mul_top, hI2_mul, hto_bot, hto_I2, hto_top] <;>
    rfl

/-- Noncommutative intended-domain witness: `Matrix (Fin 2) (Fin 2) ℤ` is a noncommutative
pseudo BL-ring. -/
theorem isPseudoBLRing_matrix_fin_two_int : IsPseudoBLRing (Matrix (Fin 2) (Fin 2) ℤ) :=
  isPseudoBLRing_int.matrix

end MatrixRings

section QuotientsAndPBLR3

variable {R : Type*} [NonUnitalRing R]

/-- Generatedness by idempotents passes to quotient rings `R ⧸ I`. -/
theorem IsGeneratedByIdempotents.quotient (hgen : IsGeneratedByIdempotents R)
    (I : TwoSidedIdeal R) : IsGeneratedByIdempotents (R ⧸ I) := by
  refine TwoSidedIdeal.Quotient.forall.mpr fun x ↦ ?_
  obtain ⟨e, he2, hex, hxe⟩ := hgen x
  refine ⟨TwoSidedIdeal.Quotient.mk I e, ?_, ?_, ?_⟩
  · rw [← map_mul, he2]
  · rw [← map_mul, hex]
  · rw [← map_mul, hxe]

/-- Lemma 3.12(2) (`\label{lem5}`, left residuation): for `I ≤ K` in `R`,
`impL (J.map (Quotient.mk I)) (K.map (Quotient.mk I)) = (impL J K).map (Quotient.mk I)`. -/
theorem quotient_impL {I K : TwoSidedIdeal R} (J : TwoSidedIdeal R) (hIK : I ≤ K) :
    impL (J.map (TwoSidedIdeal.Quotient.mk I)) (K.map (TwoSidedIdeal.Quotient.mk I)) =
      (impL J K).map (TwoSidedIdeal.Quotient.mk I) := by
  have hsurj := TwoSidedIdeal.Quotient.mk_surjective I
  refine TwoSidedIdeal.ext fun z ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj z
  rw [mem_impL_iff, TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj]
  refine ⟨fun h ↦ ⟨x, mem_impL_iff.mpr fun a ha ↦ ?_, rfl⟩, ?_⟩
  · have hxa := h (TwoSidedIdeal.Quotient.mk I a)
      ((TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj).mpr ⟨a, ha, rfl⟩)
    rw [← map_mul, TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj] at hxa
    rcases hxa with ⟨b, hb, hbx⟩
    have hdiff : x * a - b ∈ I := TwoSidedIdeal.Quotient.eq.mp hbx.symm
    simpa using K.add_mem (hIK hdiff) hb
  · rintro ⟨y, hy, hyx⟩ w hw
    rw [TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj] at hw ⊢
    rcases hw with ⟨a, ha, rfl⟩
    refine ⟨y * a, mem_impL_iff.mp hy a ha, ?_⟩
    rw [map_mul, hyx]

/-- Lemma 3.12(2) (`\label{lem5}`, right residuation): for `I ≤ K` in `R`,
`impR (J.map (Quotient.mk I)) (K.map (Quotient.mk I)) = (impR J K).map (Quotient.mk I)`. -/
theorem quotient_impR {I K : TwoSidedIdeal R} (J : TwoSidedIdeal R) (hIK : I ≤ K) :
    impR (J.map (TwoSidedIdeal.Quotient.mk I)) (K.map (TwoSidedIdeal.Quotient.mk I)) =
      (impR J K).map (TwoSidedIdeal.Quotient.mk I) := by
  have hsurj := TwoSidedIdeal.Quotient.mk_surjective I
  refine TwoSidedIdeal.ext fun z ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj z
  rw [mem_impR_iff, TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj]
  refine ⟨fun h ↦ ⟨x, mem_impR_iff.mpr fun a ha ↦ ?_, rfl⟩, ?_⟩
  · have hax := h (TwoSidedIdeal.Quotient.mk I a)
      ((TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj).mpr ⟨a, ha, rfl⟩)
    rw [← map_mul, TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj] at hax
    rcases hax with ⟨b, hb, hbx⟩
    have hdiff : a * x - b ∈ I := TwoSidedIdeal.Quotient.eq.mp hbx.symm
    simpa using K.add_mem (hIK hdiff) hb
  · rintro ⟨y, hy, hyx⟩ w hw
    rw [TwoSidedIdeal.mem_map_iff_of_surjective _ hsurj] at hw ⊢
    rcases hw with ⟨a, ha, rfl⟩
    refine ⟨a * y, mem_impR_iff.mp hy a ha, ?_⟩
    rw [map_mul, hyx]

/-- Lemma 3.12(1) (`\label{lem5}`, left annihilator): for any two-sided ideals `I, J`,
`annihilatorL (J.map (Quotient.mk I)) = (impL J I).map (Quotient.mk I)`. -/
theorem quotient_annihilatorL (I J : TwoSidedIdeal R) :
    annihilatorL (J.map (TwoSidedIdeal.Quotient.mk I)) =
      (impL J I).map (TwoSidedIdeal.Quotient.mk I) := by
  have hmapI : I.map (TwoSidedIdeal.Quotient.mk I) = ⊥ := by
    rw [eq_bot_iff, TwoSidedIdeal.map, TwoSidedIdeal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hx]
    exact (⊥ : TwoSidedIdeal (R ⧸ I)).zero_mem
  rw [annihilatorL_def, ← hmapI, quotient_impL J le_rfl]

/-- Lemma 3.12(1) (`\label{lem5}`, right annihilator): for any two-sided ideals `I, J`,
`annihilatorR (J.map (Quotient.mk I)) = (impR J I).map (Quotient.mk I)`. -/
theorem quotient_annihilatorR (I J : TwoSidedIdeal R) :
    annihilatorR (J.map (TwoSidedIdeal.Quotient.mk I)) =
      (impR J I).map (TwoSidedIdeal.Quotient.mk I) := by
  have hmapI : I.map (TwoSidedIdeal.Quotient.mk I) = ⊥ := by
    rw [eq_bot_iff, TwoSidedIdeal.map, TwoSidedIdeal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hx]
    exact (⊥ : TwoSidedIdeal (R ⧸ I)).zero_mem
  rw [annihilatorR_def, ← hmapI, quotient_impR J le_rfl]

/-- Proposition 3.13 (`\label{prop2'''}`): `PBLR-2` implies `PBLR-3`. -/
theorem SatisfiesPBLR2.satisfiesPBLR3 (hp2 : SatisfiesPBLR2 R) : SatisfiesPBLR3 R := by
  intro I J hIJ
  have hJI : J ⊓ I = ⊥ := by rw [inf_comm]; exact hIJ
  have hL1 : annihilatorL I = impL I J := by
    rw [annihilatorL_def, ← hIJ, ← impL_inf_self]
  have hL2 : annihilatorL J = impL J I := by
    rw [annihilatorL_def, ← hJI, ← impL_inf_self]
  have hR1 : annihilatorR I = impR I J := by
    rw [annihilatorR_def, ← hIJ, ← impR_inf_self]
  have hR2 : annihilatorR J = impR J I := by
    rw [annihilatorR_def, ← hJI, ← impR_inf_self]
  exact ⟨by rw [hL1, hL2]; exact (hp2 I J).1, by rw [hR1, hR2]; exact (hp2 I J).2⟩

/-- Proposition 3.14 (`\label{prop2'}`): a ring `R` satisfies `PBLR-2` if and only if every
quotient `R ⧸ I` satisfies `PBLR-3`. -/
theorem satisfiesPBLR2_iff_forall_quotient_satisfiesPBLR3 :
    SatisfiesPBLR2 R ↔ ∀ I : TwoSidedIdeal R, SatisfiesPBLR3 (R ⧸ I) := by
  refine ⟨fun hp2 I ↦ ?_, fun hq J K ↦ ?_⟩
  · intro 𝒥 𝒦 h𝒥𝒦
    let e := TwoSidedIdeal.quotientOrderIsoIci I
    have hsurj := TwoSidedIdeal.Quotient.mk_surjective I
    set J : TwoSidedIdeal R := (e 𝒥).1
    set K : TwoSidedIdeal R := (e 𝒦).1
    have h𝒥 : 𝒥 = J.map (TwoSidedIdeal.Quotient.mk I) := by
      have h0 : e.symm (e 𝒥) = 𝒥 := e.symm_apply_apply 𝒥
      rw [TwoSidedIdeal.quotientOrderIsoIci_symm_apply] at h0
      exact h0.symm
    have h𝒦 : 𝒦 = K.map (TwoSidedIdeal.Quotient.mk I) := by
      have h0 : e.symm (e 𝒦) = 𝒦 := e.symm_apply_apply 𝒦
      rw [TwoSidedIdeal.quotientOrderIsoIci_symm_apply] at h0
      exact h0.symm
    have hJK : J ⊓ K = I := by
      have h0 : (e (𝒥 ⊓ 𝒦)).1 = (e 𝒥 ⊓ e 𝒦).1 := congrArg Subtype.val (e.map_inf 𝒥 𝒦)
      rw [h𝒥𝒦] at h0
      have hbot : (e (⊥ : TwoSidedIdeal (R ⧸ I))).1 = I := by
        rw [TwoSidedIdeal.coe_quotientOrderIsoIci_apply, TwoSidedIdeal.comap_bot_eq_ker,
          TwoSidedIdeal.Quotient.ker_mk]
      rw [hbot] at h0
      exact h0.symm
    have hKJ : K ⊓ J = I := by rw [inf_comm]; exact hJK
    have himpL1 : impL J I = impL J K := by rw [← hJK, ← impL_inf_self]
    have himpL2 : impL K I = impL K J := by rw [← hKJ, ← impL_inf_self]
    have himpR1 : impR J I = impR J K := by rw [← hJK, ← impR_inf_self]
    have himpR2 : impR K I = impR K J := by rw [← hKJ, ← impR_inf_self]
    refine ⟨?_, ?_⟩
    · rw [h𝒥, h𝒦, quotient_annihilatorL I J, quotient_annihilatorL I K,
        ← TwoSidedIdeal.map_sup, himpL1, himpL2,
        (hp2 J K).1, TwoSidedIdeal.map_top_of_surjective _ hsurj]
    · rw [h𝒥, h𝒦, quotient_annihilatorR I J, quotient_annihilatorR I K,
        ← TwoSidedIdeal.map_sup, himpR1, himpR2,
        (hp2 J K).2, TwoSidedIdeal.map_top_of_surjective _ hsurj]
  · set I := J ⊓ K
    have hsurj := TwoSidedIdeal.Quotient.mk_surjective I
    let e := TwoSidedIdeal.quotientOrderIsoIci I
    let 𝒥 := e.symm ⟨J, (inf_le_left : I ≤ J)⟩
    let 𝒦 := e.symm ⟨K, (inf_le_right : I ≤ K)⟩
    have h𝒥𝒦 : 𝒥 ⊓ 𝒦 = ⊥ := by
      apply e.injective
      apply Subtype.ext
      have hmap : (e (𝒥 ⊓ 𝒦)).1 = (e 𝒥 ⊓ e 𝒦).1 := congrArg Subtype.val (e.map_inf 𝒥 𝒦)
      have hbot : (e (⊥ : TwoSidedIdeal (R ⧸ I))).1 = I := by
        rw [TwoSidedIdeal.coe_quotientOrderIsoIci_apply, TwoSidedIdeal.comap_bot_eq_ker,
          TwoSidedIdeal.Quotient.ker_mk]
      have hJ' : (e 𝒥).1 = J :=
        congrArg Subtype.val (e.apply_symm_apply ⟨J, (inf_le_left : I ≤ J)⟩)
      have hK' : (e 𝒦).1 = K :=
        congrArg Subtype.val (e.apply_symm_apply ⟨K, (inf_le_right : I ≤ K)⟩)
      rw [hmap, hbot]
      change (e 𝒥).1 ⊓ (e 𝒦).1 = J ⊓ K
      rw [hJ', hK']
    obtain ⟨hL, hR⟩ := hq I 𝒥 𝒦 h𝒥𝒦
    have h𝒥eq : 𝒥 = J.map (TwoSidedIdeal.Quotient.mk I) :=
      TwoSidedIdeal.quotientOrderIsoIci_symm_apply I ⟨J, (inf_le_left : I ≤ J)⟩
    have h𝒦eq : 𝒦 = K.map (TwoSidedIdeal.Quotient.mk I) :=
      TwoSidedIdeal.quotientOrderIsoIci_symm_apply I ⟨K, (inf_le_right : I ≤ K)⟩
    have hJI : K ⊓ J = I := inf_comm K J
    have himpLK : impL K I = impL K J := by rw [← hJI, ← impL_inf_self]
    have himpRK : impR K I = impR K J := by rw [← hJI, ← impR_inf_self]
    rw [h𝒥eq, h𝒦eq, quotient_annihilatorL I J, quotient_annihilatorL I K,
      ← TwoSidedIdeal.map_sup, ← impL_inf_self J K, himpLK] at hL
    rw [h𝒥eq, h𝒦eq, quotient_annihilatorR I J, quotient_annihilatorR I K,
      ← TwoSidedIdeal.map_sup, ← impR_inf_self J K, himpRK] at hR
    refine ⟨?_, ?_⟩
    · have hkerL : TwoSidedIdeal.ker (TwoSidedIdeal.Quotient.mk I) ≤ impL J K ⊔ impL K J := by
        rw [TwoSidedIdeal.Quotient.ker_mk]
        intro x hx
        refine TwoSidedIdeal.mem_sup_left (mem_impL_iff.mpr fun a _ ↦ ?_)
        exact K.mul_mem_right x a ((TwoSidedIdeal.mem_inf R).mp hx).2
      have htop := congrArg (fun X ↦ X.comap (TwoSidedIdeal.Quotient.mk I)) hL
      rw [TwoSidedIdeal.comap_map_eq_self_of_ker_le _ hsurj hkerL, TwoSidedIdeal.comap_top] at htop
      exact htop
    · have hkerR : TwoSidedIdeal.ker (TwoSidedIdeal.Quotient.mk I) ≤ impR J K ⊔ impR K J := by
        rw [TwoSidedIdeal.Quotient.ker_mk]
        intro x hx
        refine TwoSidedIdeal.mem_sup_left (mem_impR_iff.mpr fun a _ ↦ ?_)
        exact K.mul_mem_left a x ((TwoSidedIdeal.mem_inf R).mp hx).2
      have htop := congrArg (fun X ↦ X.comap (TwoSidedIdeal.Quotient.mk I)) hR
      rw [TwoSidedIdeal.comap_map_eq_self_of_ker_le _ hsurj hkerR, TwoSidedIdeal.comap_top] at htop
      exact htop

/-- Proposition 3.15 (`\label{prop2''}`): every quotient of a multiplication ring is a
multiplication ring. -/
theorem IsMultiplicationRing.quotient (hmul : IsMultiplicationRing R) (K : TwoSidedIdeal R) :
    IsMultiplicationRing (R ⧸ K) := by
  let e := TwoSidedIdeal.quotientOrderIsoIci K
  have hsurj := TwoSidedIdeal.Quotient.mk_surjective K
  intro ℐ 𝒥 hℐ𝒥
  have hIJ : (e ℐ).1 ≤ (e 𝒥).1 := e.monotone hℐ𝒥
  obtain ⟨T, T', hT, hT'⟩ := hmul (e ℐ).1 (e 𝒥).1 hIJ
  have hℐ : ℐ = (e ℐ).1.map (TwoSidedIdeal.Quotient.mk K) := by
    have h0 : e.symm (e ℐ) = ℐ := e.symm_apply_apply ℐ
    rw [TwoSidedIdeal.quotientOrderIsoIci_symm_apply] at h0
    exact h0.symm
  have h𝒥 : 𝒥 = (e 𝒥).1.map (TwoSidedIdeal.Quotient.mk K) := by
    have h0 : e.symm (e 𝒥) = 𝒥 := e.symm_apply_apply 𝒥
    rw [TwoSidedIdeal.quotientOrderIsoIci_symm_apply] at h0
    exact h0.symm
  refine ⟨T.map (TwoSidedIdeal.Quotient.mk K), T'.map (TwoSidedIdeal.Quotient.mk K), ?_, ?_⟩
  · calc
      ℐ = (e ℐ).1.map (TwoSidedIdeal.Quotient.mk K) := hℐ
      _ = ((e 𝒥).1 * T).map (TwoSidedIdeal.Quotient.mk K) := congrArg _ hT
      _ = (e 𝒥).1.map (TwoSidedIdeal.Quotient.mk K) * T.map (TwoSidedIdeal.Quotient.mk K) :=
          TwoSidedIdeal.map_mul_of_surjective _ hsurj _ _
      _ = 𝒥 * T.map (TwoSidedIdeal.Quotient.mk K) := by rw [← h𝒥]
  · calc
      ℐ = (e ℐ).1.map (TwoSidedIdeal.Quotient.mk K) := hℐ
      _ = (T' * (e 𝒥).1).map (TwoSidedIdeal.Quotient.mk K) := congrArg _ hT'
      _ = T'.map (TwoSidedIdeal.Quotient.mk K) * (e 𝒥).1.map (TwoSidedIdeal.Quotient.mk K) :=
          TwoSidedIdeal.map_mul_of_surjective _ hsurj _ _
      _ = T'.map (TwoSidedIdeal.Quotient.mk K) * 𝒥 := by rw [← h𝒥]

/-- Proposition 3.16 (`\label{prop3}`): if `R` is a multiplication ring whose quotients satisfy
`PBLR-3`, then `R` satisfies `PBLR-3`. -/
theorem satisfiesPBLR3_of_isMultiplicationRing_of_quotient (_hmul : IsMultiplicationRing R)
    (hq : ∀ I : TwoSidedIdeal R, SatisfiesPBLR3 (R ⧸ I)) : SatisfiesPBLR3 R :=
  (satisfiesPBLR2_iff_forall_quotient_satisfiesPBLR3.mpr hq).satisfiesPBLR3

/-- Corollary 3.16.1 (`\label{cor1}`): every multiplication ring satisfies `PBLR-2` if and only if
every multiplication ring satisfies `PBLR-3`. -/
theorem forall_isMultiplicationRing_pblr2_iff_pblr3.{u} :
    (∀ (A : Type u) [NonUnitalRing A], IsMultiplicationRing A → SatisfiesPBLR2 A) ↔
      (∀ (A : Type u) [NonUnitalRing A], IsMultiplicationRing A → SatisfiesPBLR3 A) := by
  refine ⟨fun h A _ hmul ↦ (h A hmul).satisfiesPBLR3, fun h A _ hmul ↦ ?_⟩
  exact satisfiesPBLR2_iff_forall_quotient_satisfiesPBLR3.mpr fun I ↦ h (A ⧸ I) (hmul.quotient I)

/-- Corollary 3.16.2 (`\label{cor2}`): any quotient of a pseudo BL-ring by an ideal is again a
pseudo BL-ring. -/
theorem IsPseudoBLRing.quotient (h : IsPseudoBLRing R) (I : TwoSidedIdeal R) :
    IsPseudoBLRing (R ⧸ I) := by
  refine ⟨h.isGeneratedByIdempotents.quotient I, ?_, ?_⟩
  · exact satisfiesPBLR1_iff_isMultiplicationRing.mpr
      ((satisfiesPBLR1_iff_isMultiplicationRing.mp h.satisfiesPBLR1).quotient I)
  · intro 𝒥 𝒦
    let e := TwoSidedIdeal.quotientOrderIsoIci I
    have hsurj := TwoSidedIdeal.Quotient.mk_surjective I
    have h𝒥 : 𝒥 = (e 𝒥).1.map (TwoSidedIdeal.Quotient.mk I) := by
      have h0 : e.symm (e 𝒥) = 𝒥 := e.symm_apply_apply 𝒥
      rw [TwoSidedIdeal.quotientOrderIsoIci_symm_apply] at h0
      exact h0.symm
    have h𝒦 : 𝒦 = (e 𝒦).1.map (TwoSidedIdeal.Quotient.mk I) := by
      have h0 : e.symm (e 𝒦) = 𝒦 := e.symm_apply_apply 𝒦
      rw [TwoSidedIdeal.quotientOrderIsoIci_symm_apply] at h0
      exact h0.symm
    refine ⟨?_, ?_⟩
    · rw [h𝒥, h𝒦, quotient_impL (e 𝒥).1 (e 𝒦).2, quotient_impL (e 𝒦).1 (e 𝒥).2,
        ← TwoSidedIdeal.map_sup, (h.satisfiesPBLR2 (e 𝒥).1 (e 𝒦).1).1,
        TwoSidedIdeal.map_top_of_surjective _ hsurj]
    · rw [h𝒥, h𝒦, quotient_impR (e 𝒥).1 (e 𝒦).2, quotient_impR (e 𝒦).1 (e 𝒥).2,
        ← TwoSidedIdeal.map_sup, (h.satisfiesPBLR2 (e 𝒥).1 (e 𝒦).1).2,
        TwoSidedIdeal.map_top_of_surjective _ hsurj]

end QuotientsAndPBLR3

end Papers.arxiv_2104_08907
