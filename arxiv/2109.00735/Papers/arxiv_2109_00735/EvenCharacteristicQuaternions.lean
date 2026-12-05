module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lance Tan, Virgilio Sison,
   "Quaternions over Galois rings and their codes", arXiv:2109.00735 (v1),
   https://arxiv.org/abs/2109.00735. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Papers.arxiv_2109_00735.QuaternionsOverGaloisRings

import Mathlib.Tactic.LinearCombination

/-!
# Unique Minimal Ideal Homogeneous Weights and Even-Characteristic Quaternion Rings

Formalization of the second part of Section 3.1 (Theorem 3.8, Theorems 3.9–3.10, and
Corollaries 3.11–3.12) of Pierre Lance A. Tan and Virgilio P. Sison, *Quaternions over Galois
rings and their codes* (`arXiv:2109.00735v1`), under standard Lean axioms.

## Main declarations
- `uniqueMinimalIdealHomogeneousWeight`, `isUniqueMinimalLeftIdeal_iff_le_all`,
  `isLeftHomogeneousWeight_uniqueMinimalIdealHomogeneousWeight`,
  `eq_uniqueMinimalIdealHomogeneousWeight`,
  `isRightHomogeneousWeight_of_unique_minimal_rightIdeal`,
  `isRightHomogeneousWeight_uniqueMinimalIdealHomogeneousWeight`,
  `isHomogeneousWeight_uniqueMinimalIdealHomogeneousWeight`,
  `isHomogeneousWeight_uniqueMinimalIdealHomogeneousWeight_of_isFrobeniusRing`,
  `galoisRingHomogeneousWeight_eq_uniqueMinimalIdealHomogeneousWeight`.
- `allOnesQuat`, `mul_smul_allOnesQuat_of_add_self_eq_zero`,
  `principalLeftIdeal_smul_allOnesQuat_carrier`, `principalRightIdeal_smul_allOnesQuat_carrier`,
  `exists_mul_eq_smul_allOnesQuat_of_add_self_eq_zero`,
  `mul_comm_hamiltonQuaternionRing_of_charTwo`, `commRingHamiltonQuaternionRingOfCharTwo`,
  `principalLeftIdeal_allOnesQuat_carrier`, `card_principalLeftIdeal_allOnesQuat`,
  `minimal_leftIdeal_hamiltonQuaternionRing_of_charTwo`,
  `twoSidedIdeal_span_allOnesQuat_asIdeal`, `twoSidedIdeal_span_allOnesQuat_carrier`,
  `card_twoSidedIdeal_span_allOnesQuat`,
  `minimal_twoSidedIdeal_hamiltonQuaternionRing_of_charTwo`,
  `socle_hamiltonQuaternionRing_of_charTwo_eq_minimal`,
  `isFrobeniusRing_hamiltonQuaternionRing_of_charTwo_via_socle`.
- `zmodTwoPowMinQuat`, `principalLeftIdeal_zmodTwoPowMinQuat_carrier`,
  `principalRightIdeal_zmodTwoPowMinQuat_carrier`, `zmodTwoPowMinQuat_ne_zero`,
  `card_principalLeftIdeal_zmodTwoPowMinQuat`,
  `twoSidedIdeal_span_zmodTwoPowMinQuat_asIdeal`,
  `twoSidedIdeal_span_zmodTwoPowMinQuat_carrier`, `card_twoSidedIdeal_span_zmodTwoPowMinQuat`,
  `minimal_leftIdeal_hamiltonQuaternionRing_zmodTwoPow`,
  `minimal_rightIdeal_hamiltonQuaternionRing_zmodTwoPow`,
  `minimal_twoSidedIdeal_hamiltonQuaternionRing_zmodTwoPow`,
  `socle_hamiltonQuaternionRing_zmodTwoPow_eq_minimal`,
  `isFrobeniusRing_hamiltonQuaternionRing_zmodTwoPow_via_socle`.
- `galoisRingTwoOmegaSum`, `galoisRingTwoMinQuat`, `isUnit_galoisRingTwoOmegaSum`,
  `principalLeftIdeal_galoisRingTwoMinQuat_carrier`,
  `principalRightIdeal_galoisRingTwoMinQuat_carrier`,
  `card_principalLeftIdeal_galoisRingTwoMinQuat`,
  `minimal_leftIdeal_hamiltonQuaternionRing_galoisRingTwo`,
  `minimal_rightIdeal_hamiltonQuaternionRing_galoisRingTwo`,
  `principalLeftIdeal_galoisRingTwoMinQuat_eq_pair_iff`,
  `twoSidedIdeal_span_galoisRingTwoMinQuat_asIdeal`,
  `twoSidedIdeal_span_galoisRingTwoMinQuat_carrier`,
  `card_twoSidedIdeal_span_galoisRingTwoMinQuat`,
  `minimal_twoSidedIdeal_hamiltonQuaternionRing_galoisRingTwo`,
  `twoSidedIdeal_span_galoisRingTwoMinQuat_eq_pair_iff`, `polyGR4_2`,
  `isBasicIrreducible_polyGR4_2`, `counterexample_corollary_3_11_gr4_2`.
- `f2QuaternionNormalizedWeight`, `isHomogeneousWeight_f2QuaternionNormalizedWeight`,
  `eq_f2QuaternionNormalizedWeight`, `zmodTwoPowQuaternionNormalizedWeight`,
  `isLeftHomogeneousWeight_zmodTwoPowQuaternionNormalizedWeight`,
  `isHomogeneousWeight_zmodTwoPowQuaternionNormalizedWeight`,
  `eq_zmodTwoPowQuaternionNormalizedWeight`.

## Source correspondence
- Section 3.1, Theorem 3.8 (lines 207–242): `uniqueMinimalIdealHomogeneousWeight`,
  `isLeftHomogeneousWeight_uniqueMinimalIdealHomogeneousWeight`,
  `isHomogeneousWeight_uniqueMinimalIdealHomogeneousWeight`,
  `isHomogeneousWeight_uniqueMinimalIdealHomogeneousWeight_of_isFrobeniusRing`,
  `galoisRingHomogeneousWeight_eq_uniqueMinimalIdealHomogeneousWeight`.
- Section 3.1, Theorems 3.9, 3.10, and Corollaries 3.11, 3.12 (lines 245–290):
  `minimal_leftIdeal_hamiltonQuaternionRing_of_charTwo`,
  `minimal_twoSidedIdeal_hamiltonQuaternionRing_of_charTwo`,
  `socle_hamiltonQuaternionRing_of_charTwo_eq_minimal`,
  `isFrobeniusRing_hamiltonQuaternionRing_of_charTwo_via_socle`,
  `minimal_leftIdeal_hamiltonQuaternionRing_zmodTwoPow`,
  `minimal_rightIdeal_hamiltonQuaternionRing_zmodTwoPow`,
  `minimal_twoSidedIdeal_hamiltonQuaternionRing_zmodTwoPow`,
  `socle_hamiltonQuaternionRing_zmodTwoPow_eq_minimal`,
  `isFrobeniusRing_hamiltonQuaternionRing_zmodTwoPow_via_socle`,
  `minimal_leftIdeal_hamiltonQuaternionRing_galoisRingTwo`,
  `minimal_rightIdeal_hamiltonQuaternionRing_galoisRingTwo`,
  `minimal_twoSidedIdeal_hamiltonQuaternionRing_galoisRingTwo`,
  `principalLeftIdeal_galoisRingTwoMinQuat_eq_pair_iff`,
  `twoSidedIdeal_span_galoisRingTwoMinQuat_eq_pair_iff`,
  `counterexample_corollary_3_11_gr4_2`,
  `isHomogeneousWeight_f2QuaternionNormalizedWeight`,
  `isHomogeneousWeight_zmodTwoPowQuaternionNormalizedWeight`.

## Formalization notes
- Section 3.1, Corollary 3.11 (lines 269–277) states that for a Galois ring $R = GR(2^r, m)$ with
  $r > 1$, the unique minimal nonzero ideal of $\mathcal{H}(R)$ generated by
  $x = 2^{r-1}(1 + \omega + \dots + \omega^{m-1})(1 + i + j + k)$ is the two-element set
  $(x) = \{0, x\}$. Since $1 + \omega + \dots + \omega^{m-1}$ is a unit in $GR(2^r, m)$
  (`isUnit_galoisRingTwoOmegaSum`), the two-sided principal ideal $(x)$ consists of all multiples
  $a(1 + i + j + k)$ with $a \in (2^{r-1}) \subseteq GR(2^r, m)$, which is indeed the unique
  minimal nonzero two-sided (as well as left and right) ideal of $\mathcal{H}(R)$
  (`minimal_twoSidedIdeal_hamiltonQuaternionRing_galoisRingTwo`,
  `minimal_leftIdeal_hamiltonQuaternionRing_galoisRingTwo`) and has cardinality
  $|(2^{r-1})| = 2^m$ (`card_twoSidedIdeal_span_galoisRingTwoMinQuat`,
  `card_principalLeftIdeal_galoisRingTwoMinQuat`). Thus $(x) = \{0, x\}$ holds if and only if
  $m = 1$ (`twoSidedIdeal_span_galoisRingTwoMinQuat_eq_pair_iff`,
  `principalLeftIdeal_galoisRingTwoMinQuat_eq_pair_iff`), and has $4$ elements when $r = 2, m = 2$
  (`counterexample_corollary_3_11_gr4_2`).
-/

public section

open scoped Matrix Quaternion Papers.arxiv_2109_00735
open Polynomial

namespace Papers.arxiv_2109_00735

/-! ### Theorem 3.8: Homogeneous weight on finite rings with a unique minimal ideal -/

private lemma natCard_submodule_eq_ncard_even {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (I : Submodule R M) : Nat.card I = (I : Set M).ncard :=
  Nat.card_coe_set_eq (I : Set M)

private lemma natCard_twoSidedIdeal_eq_ncard {R : Type*} [NonUnitalNonAssocRing R]
    (I : TwoSidedIdeal R) : Nat.card I = (I : Set R).ncard :=
  Nat.card_coe_set_eq (I : Set R)

private lemma card_lt_of_submodule_lt_even {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Finite M] {I J : Submodule R M} (h : I < J) :
    Nat.card I < Nat.card J := by
  have : Finite (J : Set M) := Set.toFinite _
  rw [natCard_submodule_eq_ncard_even, natCard_submodule_eq_ncard_even]
  exact Set.ncard_lt_ncard (show (I : Set M) ⊂ (J : Set M) from h)

/-- The homogeneous weight formula on a finite ring `R` possessing a unique minimal nonzero ideal
`I`: `w(0) = 0`, `w(x) = Γ * |I| / (|I| - 1)` for `x ∈ I \ {0}`, and `w(x) = Γ` for `x ∉ I`. -/
noncomputable def uniqueMinimalIdealHomogeneousWeight {R : Type*} [Ring R]
    (I : Set R) (Γ : ℝ) (x : R) : ℝ := by
  classical
  exact if x = 0 then 0
    else if x ∈ I then Γ * ((Nat.card I : ℝ) / ((Nat.card I : ℝ) - 1))
    else Γ

/-- In any finite ring `R`, a left ideal `I : Submodule R R` is the unique minimal nonzero left
ideal (`IsAtom I ∧ ∀ J, IsAtom J → J = I`) if and only if `I ≠ ⊥` and `I` is contained in every
nonzero left ideal `J ≠ ⊥`. -/
theorem isUniqueMinimalLeftIdeal_iff_le_all {R : Type*} [Ring R] [Finite R]
    (I : Submodule R R) :
    (IsAtom I ∧ ∀ J : Submodule R R, IsAtom J → J = I) ↔
      (I ≠ ⊥ ∧ ∀ J : Submodule R R, J ≠ ⊥ → I ≤ J) := by
  refine ⟨fun ⟨hI_atom, huniq⟩ ↦ ⟨hI_atom.1, fun J hJ ↦ ?_⟩,
    fun ⟨hI_ne, hle⟩ ↦ ⟨⟨hI_ne, fun K hKI ↦ ?_⟩, fun J hJ ↦ ?_⟩⟩
  · have hmin : ∀ n : ℕ, ∀ K : Submodule R R, Nat.card K = n → K ≠ ⊥ → I ≤ K := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro K hcard hK_ne
        by_cases hK_atom : IsAtom K
        · rw [huniq K hK_atom]
        · rw [isAtom_iff_le_of_ge] at hK_atom
          push Not at hK_atom
          obtain ⟨L, hL_ne, hLK⟩ := hK_atom hK_ne
          have hlt : L < K := lt_of_le_not_ge hLK.1 hLK.2
          exact (ih (Nat.card L) (hcard ▸ card_lt_of_submodule_lt_even hlt) L rfl hL_ne).trans
            hLK.1
    exact hmin (Nat.card J) J rfl hJ
  · by_contra hK_ne
    exact hKI.not_ge (hle K hK_ne)
  · exact ((hJ.le_iff.mp (hle J hJ.1)).resolve_left hI_ne).symm

/-- On any finite ring `R` with a unique minimal nonzero left ideal `I` (equivalently, `I ≠ ⊥` and
`I ≤ J` for every nonzero left ideal `J`), `uniqueMinimalIdealHomogeneousWeight (I : Set R) Γ` is a
left homogeneous weight with average value `Γ ≥ 0`. -/
theorem isLeftHomogeneousWeight_uniqueMinimalIdealHomogeneousWeight {R : Type*} [Ring R] [Finite R]
    (I : Submodule R R) (hI_ne : I ≠ ⊥) (hI_min : ∀ J : Submodule R R, J ≠ ⊥ → I ≤ J)
    {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    IsLeftHomogeneousWeight (uniqueMinimalIdealHomogeneousWeight (I : Set R) Γ) Γ :=
  isLeftHomogeneousWeight_of_unique_minimal_leftIdeal I hI_ne
    (fun x hx ↦ hI_min (principalLeftIdeal x) hx) hΓ
    (uniqueMinimalIdealHomogeneousWeight (I : Set R) Γ)
    (by simp [uniqueMinimalIdealHomogeneousWeight])
    (fun x hxI hx0 ↦ by simp [uniqueMinimalIdealHomogeneousWeight, hx0, hxI])
    (fun x hxNotI ↦ by
      have hx0 : x ≠ 0 := fun h0 ↦ hxNotI (h0 ▸ I.zero_mem)
      simp [uniqueMinimalIdealHomogeneousWeight, hx0, hxNotI])

/-- Uniqueness of the homogeneous weight on a finite ring `R` with a unique minimal nonzero left
ideal `I`: every left homogeneous weight `w` on `R` with average value `Γ` equals
`uniqueMinimalIdealHomogeneousWeight (I : Set R) Γ`. -/
theorem eq_uniqueMinimalIdealHomogeneousWeight {R : Type*} [Ring R] [Finite R]
    (I : Submodule R R) (hI_ne : I ≠ ⊥) (hI_min : ∀ J : Submodule R R, J ≠ ⊥ → I ≤ J)
    {w : R → ℝ} {Γ : ℝ} (hw : IsLeftHomogeneousWeight w Γ) :
    w = uniqueMinimalIdealHomogeneousWeight (I : Set R) Γ :=
  hw.eq_of_isLeftHomogeneousWeight
    (isLeftHomogeneousWeight_uniqueMinimalIdealHomogeneousWeight I hI_ne hI_min hw.average_nonneg)

/-- Right-ideal counterpart of `isLeftHomogeneousWeight_of_unique_minimal_leftIdeal`: on any finite
ring `R` possessing a nonzero right ideal `I` contained in every nonzero principal right ideal,
the function assigning `0` to `0`, `Γ * |I| / (|I| - 1)` to `x ∈ I \ {0}`, and `Γ` to `x ∉ I` is
the unique right homogeneous weight on `R` with average value `Γ ≥ 0`. -/
theorem isRightHomogeneousWeight_of_unique_minimal_rightIdeal {R : Type*} [Ring R] [Finite R]
    (I : Submodule Rᵐᵒᵖ R) (hI_ne : I ≠ ⊥)
    (hI_min : ∀ x : R, principalRightIdeal x ≠ ⊥ → I ≤ principalRightIdeal x)
    {Γ : ℝ} (hΓ : 0 ≤ Γ) (w : R → ℝ) (hw0 : w 0 = 0)
    (hwI : ∀ x : R, x ∈ I → x ≠ 0 → w x = Γ * ((Nat.card I : ℝ) / ((Nat.card I : ℝ) - 1)))
    (hwNotI : ∀ x : R, x ∉ I → w x = Γ) :
    IsRightHomogeneousWeight w Γ := by
  have : Finite Rᵐᵒᵖ := Finite.of_equiv R MulOpposite.opEquiv
  let o := rightIdealEquivOpLeftIdeal R
  have hI_op_ne : o I ≠ ⊥ := fun h ↦ hI_ne (o.injective (h.trans o.map_bot.symm))
  have hcard_eq : Nat.card (o I) = Nat.card I := card_rightIdealEquivOpLeftIdeal I
  have hleft : IsLeftHomogeneousWeight (fun y : Rᵐᵒᵖ ↦ w y.unop) Γ :=
    isLeftHomogeneousWeight_of_unique_minimal_leftIdeal (o I) hI_op_ne
      (fun y hy ↦ by
        have hy' : principalRightIdeal y.unop ≠ ⊥ := fun h ↦ hy <| by
          rw [← MulOpposite.op_unop y, ← rightIdealEquivOpLeftIdeal_principalRightIdeal, h,
            OrderIso.map_bot]
        rw [← MulOpposite.op_unop y, ← rightIdealEquivOpLeftIdeal_principalRightIdeal]
        exact o.monotone (hI_min y.unop hy'))
      hΓ (fun y : Rᵐᵒᵖ ↦ w y.unop) hw0
      (fun y hyI hy0 ↦ by
        rw [hcard_eq]
        exact hwI y.unop ((mem_rightIdealEquivOpLeftIdeal I y).mp hyI)
          (fun h ↦ hy0 (MulOpposite.unop_injective h)))
      (fun y hyNotI ↦
        hwNotI y.unop (fun h ↦ hyNotI ((mem_rightIdealEquivOpLeftIdeal I y).mpr h)))
  refine ⟨hw0, fun x y hxy ↦ ?_, hΓ, fun x hx ↦ ?_⟩
  · have hop : principalLeftIdeal (MulOpposite.op x) = principalLeftIdeal (MulOpposite.op y) := by
      rw [← rightIdealEquivOpLeftIdeal_principalRightIdeal,
        ← rightIdealEquivOpLeftIdeal_principalRightIdeal, hxy]
    exact hleft.eq_of_principalLeftIdeal_eq _ _ hop
  · have hx' : principalLeftIdeal (MulOpposite.op x) ≠ ⊥ := fun h ↦ hx <| by
      apply o.injective
      rw [rightIdealEquivOpLeftIdeal_principalRightIdeal, h, OrderIso.map_bot]
    have hsum : rightIdealWeightSum w (principalRightIdeal x) =
        leftIdealWeightSum (fun y : Rᵐᵒᵖ ↦ w y.unop) (principalLeftIdeal (MulOpposite.op x)) := by
      classical
      let _ : Fintype R := Fintype.ofFinite R
      let _ : Fintype Rᵐᵒᵖ := Fintype.ofFinite Rᵐᵒᵖ
      rw [rightIdealWeightSum_def, leftIdealWeightSum_def]
      refine Finset.sum_bij (fun y _ ↦ MulOpposite.op y)
        (fun y hy ↦ by
          rw [Finset.mem_filter] at hy ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← rightIdealEquivOpLeftIdeal_principalRightIdeal, mem_rightIdealEquivOpLeftIdeal]
          exact hy.2)
        (fun _ _ _ _ h ↦ MulOpposite.op_injective h)
        (fun y hy ↦ ⟨y.unop, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Finset.mem_filter, ← rightIdealEquivOpLeftIdeal_principalRightIdeal,
            mem_rightIdealEquivOpLeftIdeal] at hy
          exact hy.2⟩, MulOpposite.op_unop y⟩)
        (fun _ _ ↦ rfl)
    rw [hsum, ← card_rightIdealEquivOpLeftIdeal, rightIdealEquivOpLeftIdeal_principalRightIdeal]
    exact hleft.average_eq (MulOpposite.op x) hx'

/-- On any finite ring `R` possessing a two-sided subset `I : Set R` that is the carrier of both
the unique minimal nonzero left ideal `I_L` and the unique minimal nonzero right ideal `I_R`,
`uniqueMinimalIdealHomogeneousWeight I Γ` is a two-sided homogeneous weight with average value
`Γ ≥ 0`. -/
theorem isHomogeneousWeight_uniqueMinimalIdealHomogeneousWeight {R : Type*} [Ring R] [Finite R]
    (I_L : Submodule R R) (I_R : Submodule Rᵐᵒᵖ R)
    (hcarrier : (I_R : Set R) = (I_L : Set R))
    (hIL_ne : I_L ≠ ⊥) (hIL_min : ∀ J : Submodule R R, J ≠ ⊥ → I_L ≤ J)
    (hIR_ne : I_R ≠ ⊥) (hIR_min : ∀ J : Submodule Rᵐᵒᵖ R, J ≠ ⊥ → I_R ≤ J)
    {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    IsHomogeneousWeight (uniqueMinimalIdealHomogeneousWeight (I_L : Set R) Γ) Γ := by
  rw [isHomogeneousWeight_def]
  refine ⟨isLeftHomogeneousWeight_uniqueMinimalIdealHomogeneousWeight I_L hIL_ne hIL_min hΓ, ?_⟩
  have hcard : Nat.card I_R = Nat.card (I_L : Set R) := by
    rw [← hcarrier]; rfl
  exact isRightHomogeneousWeight_of_unique_minimal_rightIdeal I_R hIR_ne
    (fun x hx ↦ hIR_min (principalRightIdeal x) hx) hΓ
    (uniqueMinimalIdealHomogeneousWeight (I_L : Set R) Γ)
    (by simp [uniqueMinimalIdealHomogeneousWeight])
    (fun x hxI hx0 ↦ by
      have hxIL : x ∈ (I_L : Set R) := hcarrier ▸ hxI
      simp [uniqueMinimalIdealHomogeneousWeight, hx0, hxIL, hcard])
    (fun x hxNotI ↦ by
      have hxNotIL : x ∉ (I_L : Set R) := fun h ↦
        hxNotI (show x ∈ (I_R : Set R) from hcarrier.symm ▸ h)
      have hx0 : x ≠ 0 := fun h0 ↦ hxNotIL (h0 ▸ I_L.zero_mem)
      simp [uniqueMinimalIdealHomogeneousWeight, hx0, hxNotIL])

/-- Specializing Theorem 3.8 to the Galois ring `GaloisRing h` with unique minimal ideal
`I = ((p : GaloisRing h) ^ (r - 1))` recovers `galoisRingHomogeneousWeight hh`. -/
theorem galoisRingHomogeneousWeight_eq_uniqueMinimalIdealHomogeneousWeight {p r m : ℕ}
    [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))} (hh : IsBasicIrreducible m h) :
    have : Finite (GaloisRing h) := finite_galoisRing hh
    galoisRingHomogeneousWeight hh =
      uniqueMinimalIdealHomogeneousWeight
        (Ideal.span {((p : GaloisRing h) ^ (r - 1))} : Set (GaloisRing h))
        (galoisRingGamma p r m) := by
  let _ : Finite (GaloisRing h) := finite_galoisRing hh
  obtain ⟨hmin_ne, _, hmin_le⟩ := minimal_ideal_galoisRing hh
  exact eq_uniqueMinimalIdealHomogeneousWeight
    (Ideal.span {((p : GaloisRing h) ^ (r - 1))}) hmin_ne hmin_le
    ((isHomogeneousWeight_def _ _).mp (isHomogeneousWeight_galoisRingHomogeneousWeight hh)).1

/-- On any finite Frobenius ring `R` possessing a unique minimal nonzero left ideal `I`,
`uniqueMinimalIdealHomogeneousWeight (I : Set R) Γ` is a two-sided homogeneous weight with average
value `Γ ≥ 0`. -/
theorem isHomogeneousWeight_uniqueMinimalIdealHomogeneousWeight_of_isFrobeniusRing
    {R : Type*} [Ring R] [Finite R] (hR : IsFrobeniusRing R) (I : Submodule R R)
    (hI_ne : I ≠ ⊥) (hI_min : ∀ J : Submodule R R, J ≠ ⊥ → I ≤ J) {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    IsHomogeneousWeight (uniqueMinimalIdealHomogeneousWeight (I : Set R) Γ) Γ :=
  (isHomogeneousWeight_iff_isLeftHomogeneousWeight_of_isFrobeniusRing hR).mpr
    (isLeftHomogeneousWeight_uniqueMinimalIdealHomogeneousWeight I hI_ne hI_min hΓ)

/-- Right-ideal counterpart of Theorem 3.8: on any finite Frobenius ring `R` possessing a unique
minimal nonzero right ideal `I`, `uniqueMinimalIdealHomogeneousWeight (I : Set R) Γ` is a two-sided
homogeneous weight with average value `Γ ≥ 0`. -/
theorem isHomogeneousWeight_uniqueMinimalRightIdeal_of_isFrobeniusRing
    {R : Type*} [Ring R] [Finite R] (hR : IsFrobeniusRing R) (I : Submodule Rᵐᵒᵖ R)
    (hI_ne : I ≠ ⊥) (hI_min : ∀ J : Submodule Rᵐᵒᵖ R, J ≠ ⊥ → I ≤ J) {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    IsHomogeneousWeight (uniqueMinimalIdealHomogeneousWeight (I : Set R) Γ) Γ := by
  refine (isHomogeneousWeight_iff_isRightHomogeneousWeight_of_isFrobeniusRing hR).mpr ?_
  exact isRightHomogeneousWeight_of_unique_minimal_rightIdeal I hI_ne
    (fun x hx ↦ hI_min (principalRightIdeal x) hx) hΓ
    (uniqueMinimalIdealHomogeneousWeight (I : Set R) Γ)
    (by simp [uniqueMinimalIdealHomogeneousWeight])
    (fun x hxI hx0 ↦ by
      have hx' : x ∈ (I : Set R) := hxI
      simp [uniqueMinimalIdealHomogeneousWeight, hx0, hx'])
    (fun x hxNotI ↦ by
      have hx' : x ∉ (I : Set R) := hxNotI
      have hx0 : x ≠ 0 := fun h0 ↦ hxNotI (h0 ▸ I.zero_mem)
      simp [uniqueMinimalIdealHomogeneousWeight, hx0, hx'])

/-! ### Theorems 3.9, 3.10, and Corollaries 3.11, 3.12: Characteristic `2` and `2^r` -/

/-- The quaternion `1 + i + j + k = ⟨1, 1, 1, 1⟩` in `HamiltonQuaternionRing R`. -/
@[expose] def allOnesQuat {R : Type*} [CommRing R] : HamiltonQuaternionRing R := ⟨1, 1, 1, 1⟩
/-- Unfolding lemma for `allOnesQuat`. -/
theorem allOnesQuat_def {R : Type*} [CommRing R] :
    (allOnesQuat : HamiltonQuaternionRing R) = ⟨1, 1, 1, 1⟩ := rfl

private lemma two_eq_zero_of_charTwo (R : Type*) [AddGroupWithOne R] [CharP R 2] :
    (2 : R) = 0 := by
  simpa using (CharP.cast_eq_zero R 2)

/-- If `c ∈ R` satisfies `c + c = 0`, then for every quaternion `y ∈ HamiltonQuaternionRing R`,
both `y * (c • allOnesQuat)` and `(c • allOnesQuat) * y` equal
`((y.re + y.imI + y.imJ + y.imK) * c) • allOnesQuat`. -/
theorem mul_smul_allOnesQuat_of_add_self_eq_zero {R : Type*} [CommRing R] {c : R}
    (hc : c + c = 0) (y : HamiltonQuaternionRing R) :
    y * (c • allOnesQuat) = ((y.re + y.imI + y.imJ + y.imK) * c) • allOnesQuat ∧
      (c • allOnesQuat) * y = ((y.re + y.imI + y.imJ + y.imK) * c) • allOnesQuat := by
  constructor
  · ext <;> dsimp [allOnesQuat]
    · linear_combination -(y.imI + y.imJ + y.imK) * hc
    · linear_combination -y.imK * hc
    · linear_combination -y.imI * hc
    · linear_combination -y.imJ * hc
  · ext <;> dsimp [allOnesQuat]
    · linear_combination -(y.imI + y.imJ + y.imK) * hc
    · linear_combination -y.imJ * hc
    · linear_combination -y.imK * hc
    · linear_combination -y.imI * hc

/-- If `c ∈ R` satisfies `c + c = 0`, the carrier of `principalLeftIdeal (c • allOnesQuat)` in
`HamiltonQuaternionRing R` is `{ (r * c) • allOnesQuat | r : R }`. -/
theorem principalLeftIdeal_smul_allOnesQuat_carrier {R : Type*} [CommRing R] {c : R}
    (hc : c + c = 0) :
    (principalLeftIdeal (c • (allOnesQuat : HamiltonQuaternionRing R)) :
      Set (HamiltonQuaternionRing R)) =
      Set.range (fun r : R ↦ (r * c) • (allOnesQuat : HamiltonQuaternionRing R)) := by
  ext z
  simp only [SetLike.mem_coe, mem_principalLeftIdeal_iff, Set.mem_range]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y.re + y.imI + y.imJ + y.imK, by
      rw [← hy, (mul_smul_allOnesQuat_of_add_self_eq_zero hc y).1]⟩,
    fun ⟨r, hr⟩ ↦ ⟨algebraMap R (HamiltonQuaternionRing R) r, by
      rw [← hr, ← Algebra.smul_def, smul_smul]⟩⟩

/-- If `c ∈ R` satisfies `c + c = 0`, the carrier of `principalRightIdeal (c • allOnesQuat)` in
`HamiltonQuaternionRing R` is `{ (r * c) • allOnesQuat | r : R }`. -/
theorem principalRightIdeal_smul_allOnesQuat_carrier {R : Type*} [CommRing R] {c : R}
    (hc : c + c = 0) :
    (principalRightIdeal (c • (allOnesQuat : HamiltonQuaternionRing R)) :
      Set (HamiltonQuaternionRing R)) =
      Set.range (fun r : R ↦ (r * c) • (allOnesQuat : HamiltonQuaternionRing R)) := by
  ext z
  simp only [SetLike.mem_coe, mem_principalRightIdeal_iff, Set.mem_range]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y.re + y.imI + y.imJ + y.imK, by
      rw [← hy, (mul_smul_allOnesQuat_of_add_self_eq_zero hc y).2]⟩,
    fun ⟨r, hr⟩ ↦ ⟨algebraMap R (HamiltonQuaternionRing R) r, by
      rw [← hr, ← Algebra.commutes, ← Algebra.smul_def, smul_smul]⟩⟩

private lemma twoSidedIdeal_span_smul_allOnesQuat_asIdeal {R : Type*} [CommRing R] {c : R}
    (hc : c + c = 0) :
    (TwoSidedIdeal.span ({c • (allOnesQuat : HamiltonQuaternionRing R)} : Set _)).asIdeal =
      principalLeftIdeal (c • allOnesQuat) := by
  let x : HamiltonQuaternionRing R := c • allOnesQuat
  let I : Submodule (HamiltonQuaternionRing R) (HamiltonQuaternionRing R) :=
    principalLeftIdeal x
  have hright : ∀ a b : HamiltonQuaternionRing R, a ∈ I → a * b ∈ I := by
    intro a b ha
    have haR : a ∈ principalRightIdeal x := by
      rw [← SetLike.mem_coe, principalRightIdeal_smul_allOnesQuat_carrier hc,
        ← principalLeftIdeal_smul_allOnesQuat_carrier hc]
      exact ha
    have habR : a * b ∈ principalRightIdeal x :=
      (principalRightIdeal x).smul_mem (MulOpposite.op b) haR
    rw [← SetLike.mem_coe, principalRightIdeal_smul_allOnesQuat_carrier hc,
      ← principalLeftIdeal_smul_allOnesQuat_carrier hc] at habR
    exact habR
  let T : TwoSidedIdeal (HamiltonQuaternionRing R) :=
    TwoSidedIdeal.mk' (I : Set (HamiltonQuaternionRing R)) I.zero_mem I.add_mem I.neg_mem
      (fun {a b} hb ↦ I.smul_mem a hb) (fun {a b} ha ↦ hright a b ha)
  refine le_antisymm ?_ (principalLeftIdeal_le_iff.mpr
    (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (Set.mem_singleton x))))
  have hle : TwoSidedIdeal.span ({x} : Set (HamiltonQuaternionRing R)) ≤ T :=
    TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr
      ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr (self_mem_principalLeftIdeal x)))
  intro z hz
  exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp (hle (TwoSidedIdeal.mem_asIdeal.mp hz))

private lemma minimal_twoSidedIdeal_of_minimal_principalLeftIdeal {S : Type*} [Ring S] {x : S}
    (has : (TwoSidedIdeal.span ({x} : Set S)).asIdeal = principalLeftIdeal x)
    (hmin : principalLeftIdeal x ≠ ⊥ ∧ ∀ I : Submodule S S, I ≠ ⊥ → principalLeftIdeal x ≤ I) :
    TwoSidedIdeal.span ({x} : Set S) ≠ ⊥ ∧
      ∀ J : TwoSidedIdeal S, J ≠ ⊥ → TwoSidedIdeal.span ({x} : Set S) ≤ J := by
  refine ⟨fun hbot ↦ hmin.1 ?_, fun J hJ ↦ ?_⟩
  · rw [← has, hbot, TwoSidedIdeal.bot_asIdeal]
  · have hJ_ne : J.asIdeal ≠ ⊥ := fun hbot ↦ hJ (TwoSidedIdeal.ext fun z ↦ by
      rw [← TwoSidedIdeal.mem_asIdeal, hbot, ← TwoSidedIdeal.mem_asIdeal,
        TwoSidedIdeal.bot_asIdeal])
    exact TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr
      (TwoSidedIdeal.mem_asIdeal.mp (hmin.2 J.asIdeal hJ_ne (self_mem_principalLeftIdeal x))))

/-- Universal elimination lemma for 2-torsion quaternions: if `z ∈ HamiltonQuaternionRing R`
satisfies `z + z = 0` and `z ≠ 0`, there exist `q ∈ HamiltonQuaternionRing R` and a nonzero scalar
`c ∈ R` (lying in any ideal of `R` containing the 4 coordinates of `z`) such that
`q * z = c • allOnesQuat` and `z * q = c • allOnesQuat`. -/
theorem exists_mul_eq_smul_allOnesQuat_of_add_self_eq_zero {R : Type*} [CommRing R]
    {z : HamiltonQuaternionRing R} (hz2 : z + z = 0) (hz0 : z ≠ 0) :
    ∃ q : HamiltonQuaternionRing R, ∃ c : R, c ≠ 0 ∧
      (∀ J : Ideal R, z.re ∈ J → z.imI ∈ J → z.imJ ∈ J → z.imK ∈ J → c ∈ J) ∧
      q * z = c • allOnesQuat ∧ z * q = c • allOnesQuat := by
  have h0 : z.re + z.re = 0 := congrArg QuaternionAlgebra.re hz2
  have h1 : z.imI + z.imI = 0 := congrArg QuaternionAlgebra.imI hz2
  have h2 : z.imJ + z.imJ = 0 := congrArg QuaternionAlgebra.imJ hz2
  have h3 : z.imK + z.imK = 0 := congrArg QuaternionAlgebra.imK hz2
  by_cases hc1 : z.re + z.imI + z.imJ + z.imK ≠ 0
  · refine ⟨allOnesQuat, z.re + z.imI + z.imJ + z.imK, hc1,
      fun J hr hi hj hk ↦ J.add_mem (J.add_mem (J.add_mem hr hi) hj) hk, ?_, ?_⟩
    · ext <;> dsimp [allOnesQuat]
      · linear_combination -h1 - h2 - h3
      · linear_combination -h2
      · linear_combination -h3
      · linear_combination -h1
    · ext <;> dsimp [allOnesQuat]
      · linear_combination -h1 - h2 - h3
      · linear_combination -h3
      · linear_combination -h1
      · linear_combination -h2
  · push Not at hc1
    by_cases hc2 : z.re + z.imJ ≠ 0
    · refine ⟨⟨1, 0, 1, 0⟩, z.re + z.imJ, hc2, fun J hr _ hj _ ↦ J.add_mem hr hj, ?_, ?_⟩
      · ext <;> dsimp [allOnesQuat]
        · linear_combination -h2
        · linear_combination hc1 - h0 - h2
        · ring
        · linear_combination hc1 - h0 - h1 - h2
      · ext <;> dsimp [allOnesQuat]
        · linear_combination -h2
        · linear_combination hc1 - h0 - h2 - h3
        · ring
        · linear_combination hc1 - h0 - h2
    · push Not at hc2
      by_cases hc3 : z.re + z.imI ≠ 0
      · refine ⟨⟨1, 1, 0, 0⟩, z.re + z.imI, hc3, fun J hr hi _ _ ↦ J.add_mem hr hi, ?_, ?_⟩
        · ext <;> dsimp [allOnesQuat]
          · linear_combination -h1
          · ring
          · linear_combination hc1 - h0 - h1 - h3
          · linear_combination hc1 - h0 - h1
        · ext <;> dsimp [allOnesQuat]
          · linear_combination -h1
          · ring
          · linear_combination hc1 - h0 - h1
          · linear_combination hc1 - h0 - h1 - h2
      · push Not at hc3
        have hi : z.imI = z.re := by linear_combination hc3 - h0
        have hj : z.imJ = z.re := by linear_combination hc2 - h0
        have hk : z.imK = z.re := by linear_combination hc1 - hc2 - hc3
        have hre : z.re ≠ 0 := fun h ↦ hz0 (by ext <;> simp [hi, hj, hk, h])
        have hz_eq : z = z.re • allOnesQuat := by ext <;> simp [allOnesQuat, hi, hj, hk]
        exact ⟨1, z.re, hre, fun J hr _ _ _ ↦ hr,
          by rw [one_mul, ← hz_eq], by rw [mul_one, ← hz_eq]⟩

/-- Over any commutative ring `R` of characteristic `2`, Hamilton's quaternion ring
`HamiltonQuaternionRing R` is commutative. -/
theorem mul_comm_hamiltonQuaternionRing_of_charTwo {R : Type*} [CommRing R] [CharP R 2]
    (x y : HamiltonQuaternionRing R) : x * y = y * x := by
  obtain ⟨z, hz⟩ := exists_commutator_eq_two_mul x y
  have h2 : (2 : HamiltonQuaternionRing R) = 0 := by
    rw [← map_ofNat (algebraMap R (HamiltonQuaternionRing R)) 2,
      two_eq_zero_of_charTwo R, map_zero]
  rw [h2, zero_mul] at hz
  exact sub_eq_zero.mp hz

/-- Commutative ring structure on `HamiltonQuaternionRing R` when `CharP R 2`. -/
@[instance_reducible]
def commRingHamiltonQuaternionRingOfCharTwo (R : Type*) [CommRing R] [CharP R 2] :
    CommRing (HamiltonQuaternionRing R) :=
  { (inferInstance : Ring (HamiltonQuaternionRing R)) with
    mul_comm := mul_comm_hamiltonQuaternionRing_of_charTwo }

/-- Over a ring `R` of characteristic `2`, the principal ideal `(allOnesQuat)` of
`HamiltonQuaternionRing R` equals `{ c • allOnesQuat | c : R }`. -/
theorem principalLeftIdeal_allOnesQuat_carrier {R : Type*} [CommRing R] [CharP R 2] :
    (principalLeftIdeal (allOnesQuat : HamiltonQuaternionRing R) :
      Set (HamiltonQuaternionRing R)) =
      Set.range (fun c : R ↦ c • (allOnesQuat : HamiltonQuaternionRing R)) := by
  have h1 : (1 : R) + 1 = 0 := by
    rw [one_add_one_eq_two]; exact two_eq_zero_of_charTwo R
  simpa only [one_smul, mul_one] using principalLeftIdeal_smul_allOnesQuat_carrier h1

/-- Over a finite commutative ring `R` of characteristic `2`, the principal ideal `(allOnesQuat)`
of `HamiltonQuaternionRing R` has cardinality `|R|`. -/
theorem card_principalLeftIdeal_allOnesQuat (R : Type*) [CommRing R] [CharP R 2] :
    Nat.card (principalLeftIdeal (allOnesQuat : HamiltonQuaternionRing R)) = Nat.card R := by
  have hcar := principalLeftIdeal_allOnesQuat_carrier (R := R)
  let e : R ≃ principalLeftIdeal (allOnesQuat : HamiltonQuaternionRing R) :=
    { toFun := fun c ↦ ⟨c • allOnesQuat, by rw [← SetLike.mem_coe, hcar]; exact ⟨c, rfl⟩⟩
      invFun := fun x ↦ x.1.re
      left_inv := fun c ↦ by simp [allOnesQuat]
      right_inv := fun ⟨x, hx⟩ ↦ by
        rw [← SetLike.mem_coe, hcar] at hx
        obtain ⟨c, rfl⟩ := hx
        ext <;> simp [allOnesQuat] }
  exact (Nat.card_congr e).symm

/-- Over any field `F` of characteristic `2`, `principalLeftIdeal allOnesQuat` is nonzero and is
contained in every nonzero ideal of `HamiltonQuaternionRing F` (hence is the unique minimal
nonzero ideal of `HamiltonQuaternionRing F`). -/
theorem minimal_leftIdeal_hamiltonQuaternionRing_of_charTwo {F : Type*} [Field F] [CharP F 2] :
    principalLeftIdeal (allOnesQuat : HamiltonQuaternionRing F) ≠ ⊥ ∧
      ∀ I : Submodule (HamiltonQuaternionRing F) (HamiltonQuaternionRing F),
        I ≠ ⊥ → principalLeftIdeal (allOnesQuat : HamiltonQuaternionRing F) ≤ I := by
  have hne : (allOnesQuat : HamiltonQuaternionRing F) ≠ 0 := fun h ↦
    one_ne_zero (congrArg QuaternionAlgebra.re h)
  refine ⟨principalLeftIdeal_eq_bot_iff.not.mpr hne, fun I hI ↦ ?_⟩
  rw [principalLeftIdeal_le_iff]
  obtain ⟨z, hzI, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hz2 : z + z = 0 := by
    ext <;> [change z.re + z.re = 0; change z.imI + z.imI = 0;
      change z.imJ + z.imJ = 0; change z.imK + z.imK = 0] <;>
      rw [← two_mul, two_eq_zero_of_charTwo F, zero_mul]
  obtain ⟨q, c, hc0, _, hqz, _⟩ := exists_mul_eq_smul_allOnesQuat_of_add_self_eq_zero hz2 hz0
  have hmem : (c⁻¹ • q) * z ∈ I := I.smul_mem (c⁻¹ • q) hzI
  rwa [smul_mul_assoc, hqz, smul_smul, inv_mul_cancel₀ hc0, one_smul] at hmem

/-- Over a ring `R` of characteristic `2`, the left ideal underlying the two-sided principal
ideal `TwoSidedIdeal.span {allOnesQuat}` equals `principalLeftIdeal allOnesQuat`. -/
theorem twoSidedIdeal_span_allOnesQuat_asIdeal {R : Type*} [CommRing R] [CharP R 2] :
    (TwoSidedIdeal.span ({(allOnesQuat : HamiltonQuaternionRing R)} : Set _)).asIdeal =
      principalLeftIdeal allOnesQuat := by
  have h1 : (1 : R) + 1 = 0 := by
    rw [one_add_one_eq_two]; exact two_eq_zero_of_charTwo R
  simpa only [one_smul] using twoSidedIdeal_span_smul_allOnesQuat_asIdeal h1

/-- Over a ring `R` of characteristic `2`, the two-sided principal ideal `(allOnesQuat)` of
`HamiltonQuaternionRing R` equals `{ c • allOnesQuat | c : R }`. -/
theorem twoSidedIdeal_span_allOnesQuat_carrier {R : Type*} [CommRing R] [CharP R 2] :
    (TwoSidedIdeal.span ({(allOnesQuat : HamiltonQuaternionRing R)} : Set _) :
      Set (HamiltonQuaternionRing R)) =
      Set.range (fun c : R ↦ c • (allOnesQuat : HamiltonQuaternionRing R)) := by
  rw [← TwoSidedIdeal.coe_asIdeal, twoSidedIdeal_span_allOnesQuat_asIdeal,
    principalLeftIdeal_allOnesQuat_carrier]

/-- Over a commutative ring `R` of characteristic `2`, the two-sided principal ideal
`TwoSidedIdeal.span {allOnesQuat}` of `HamiltonQuaternionRing R` has cardinality `|R|`. -/
theorem card_twoSidedIdeal_span_allOnesQuat (R : Type*) [CommRing R] [CharP R 2] :
    Nat.card (TwoSidedIdeal.span ({(allOnesQuat : HamiltonQuaternionRing R)} : Set _)) =
      Nat.card R := by
  rw [natCard_twoSidedIdeal_eq_ncard, twoSidedIdeal_span_allOnesQuat_carrier,
    ← principalLeftIdeal_allOnesQuat_carrier, ← natCard_submodule_eq_ncard_even,
    card_principalLeftIdeal_allOnesQuat]

/-- Over any field `F` of characteristic `2`, `TwoSidedIdeal.span {allOnesQuat}` is nonzero and
is contained in every nonzero two-sided ideal of `HamiltonQuaternionRing F` (hence is the unique
minimal nonzero two-sided ideal of `HamiltonQuaternionRing F`). -/
theorem minimal_twoSidedIdeal_hamiltonQuaternionRing_of_charTwo {F : Type*} [Field F] [CharP F 2] :
    TwoSidedIdeal.span ({(allOnesQuat : HamiltonQuaternionRing F)} : Set _) ≠ ⊥ ∧
      ∀ J : TwoSidedIdeal (HamiltonQuaternionRing F),
        J ≠ ⊥ → TwoSidedIdeal.span ({(allOnesQuat : HamiltonQuaternionRing F)} : Set _) ≤ J :=
  minimal_twoSidedIdeal_of_minimal_principalLeftIdeal
    twoSidedIdeal_span_allOnesQuat_asIdeal minimal_leftIdeal_hamiltonQuaternionRing_of_charTwo

/-- The generator `x = 2^{r-1}(1 + i + j + k)` of the unique minimal nonzero ideal of
`HamiltonQuaternionRing (ZMod (2 ^ r))`. -/
@[expose] def zmodTwoPowMinQuat (r : ℕ) : HamiltonQuaternionRing (ZMod (2 ^ r)) :=
  ((2 : ZMod (2 ^ r)) ^ (r - 1)) • allOnesQuat

private lemma zmod_two_pow_pred_add_self {r : ℕ} (hr : 0 < r) :
    ((2 : ZMod (2 ^ r)) ^ (r - 1)) + ((2 : ZMod (2 ^ r)) ^ (r - 1)) = 0 := by
  have h0 : ((2 ^ r : ℕ) : ZMod (2 ^ r)) = 0 := ZMod.natCast_self (2 ^ r)
  push_cast at h0
  rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hr, h0]

private lemma zmod_two_pow_pred_ne_zero {r : ℕ} (hr : 0 < r) :
    ((2 : ZMod (2 ^ r)) ^ (r - 1)) ≠ 0 := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  intro h0
  have hcast : ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) = (2 : ZMod (2 ^ r)) ^ (r - 1) := by
    push_cast; rfl
  rw [← hcast] at h0
  have hval := congrArg ZMod.val h0
  have hlt : 2 ^ (r - 1) < 2 ^ r :=
    Nat.pow_lt_pow_right (by decide) (Nat.sub_lt hr Nat.one_pos)
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
  exact pow_ne_zero (r - 1) (by decide) hval

private lemma zmod_mul_two_pow_pred_eq {r : ℕ} (hr : 0 < r) (a : ZMod (2 ^ r)) :
    a * (2 : ZMod (2 ^ r)) ^ (r - 1) = 0 ∨
      a * (2 : ZMod (2 ^ r)) ^ (r - 1) = (2 : ZMod (2 ^ r)) ^ (r - 1) := by
  have hdecomp : (a.val : ZMod (2 ^ r)) =
      2 * ((a.val / 2 : ℕ) : ZMod (2 ^ r)) + ((a.val % 2 : ℕ) : ZMod (2 ^ r)) := by
    have h := congrArg (Nat.cast : ℕ → ZMod (2 ^ r)) (Nat.div_add_mod a.val 2).symm
    push_cast at h; exact h
  have h20 : (2 : ZMod (2 ^ r)) * (2 : ZMod (2 ^ r)) ^ (r - 1) = 0 := by
    rw [two_mul, zmod_two_pow_pred_add_self hr]
  have hmul : a * (2 : ZMod (2 ^ r)) ^ (r - 1) =
      ((a.val % 2 : ℕ) : ZMod (2 ^ r)) * (2 : ZMod (2 ^ r)) ^ (r - 1) := by
    calc a * (2 : ZMod (2 ^ r)) ^ (r - 1)
        = (a.val : ZMod (2 ^ r)) * (2 : ZMod (2 ^ r)) ^ (r - 1) := by
            rw [ZMod.natCast_zmod_val]
      _ = (2 * ((a.val / 2 : ℕ) : ZMod (2 ^ r)) + ((a.val % 2 : ℕ) : ZMod (2 ^ r))) *
            (2 : ZMod (2 ^ r)) ^ (r - 1) := by rw [hdecomp]
      _ = ((a.val / 2 : ℕ) : ZMod (2 ^ r)) * ((2 : ZMod (2 ^ r)) * (2 : ZMod (2 ^ r)) ^ (r - 1)) +
            ((a.val % 2 : ℕ) : ZMod (2 ^ r)) * (2 : ZMod (2 ^ r)) ^ (r - 1) := by ring
      _ = ((a.val % 2 : ℕ) : ZMod (2 ^ r)) * (2 : ZMod (2 ^ r)) ^ (r - 1) := by
            rw [h20, mul_zero, zero_add]
  rw [hmul]
  rcases Nat.mod_two_eq_zero_or_one a.val with h0 | h1
  · left; rw [h0]; simp
  · right; rw [h1]; simp

/-- For `r > 0`, the carrier of `principalLeftIdeal (zmodTwoPowMinQuat r)` in
`HamiltonQuaternionRing (ZMod (2 ^ r))` is `{0, zmodTwoPowMinQuat r}`. -/
theorem principalLeftIdeal_zmodTwoPowMinQuat_carrier {r : ℕ} (hr : 0 < r) :
    (principalLeftIdeal (zmodTwoPowMinQuat r) : Set (HamiltonQuaternionRing (ZMod (2 ^ r)))) =
      {0, zmodTwoPowMinQuat r} := by
  rw [zmodTwoPowMinQuat,
    principalLeftIdeal_smul_allOnesQuat_carrier (zmod_two_pow_pred_add_self hr)]
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, ?_⟩
  · rcases zmod_mul_two_pow_pred_eq hr a with h0 | h1
    · left; rw [← ha, h0, zero_smul]
    · right; rw [← ha, h1]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- For `r > 0`, the carrier of `principalRightIdeal (zmodTwoPowMinQuat r)` in
`HamiltonQuaternionRing (ZMod (2 ^ r))` is `{0, zmodTwoPowMinQuat r}`. -/
theorem principalRightIdeal_zmodTwoPowMinQuat_carrier {r : ℕ} (hr : 0 < r) :
    (principalRightIdeal (zmodTwoPowMinQuat r) : Set (HamiltonQuaternionRing (ZMod (2 ^ r)))) =
      {0, zmodTwoPowMinQuat r} := by
  rw [zmodTwoPowMinQuat,
    principalRightIdeal_smul_allOnesQuat_carrier (zmod_two_pow_pred_add_self hr),
    ← principalLeftIdeal_smul_allOnesQuat_carrier (zmod_two_pow_pred_add_self hr),
    ← zmodTwoPowMinQuat, principalLeftIdeal_zmodTwoPowMinQuat_carrier hr]

theorem zmodTwoPowMinQuat_ne_zero {r : ℕ} (hr : 0 < r) : zmodTwoPowMinQuat r ≠ 0 := fun h0 ↦
  zmod_two_pow_pred_ne_zero hr
    (by simpa [zmodTwoPowMinQuat, allOnesQuat] using congrArg QuaternionAlgebra.re h0)

/-- For `r > 0`, the principal ideal `(zmodTwoPowMinQuat r)` has cardinality `2`. -/
theorem card_principalLeftIdeal_zmodTwoPowMinQuat {r : ℕ} (hr : 0 < r) :
    Nat.card (principalLeftIdeal (zmodTwoPowMinQuat r)) = 2 := by
  have hne : (0 : HamiltonQuaternionRing (ZMod (2 ^ r))) ≠ zmodTwoPowMinQuat r :=
    (zmodTwoPowMinQuat_ne_zero hr).symm
  rw [natCard_submodule_eq_ncard_even, principalLeftIdeal_zmodTwoPowMinQuat_carrier hr,
    Set.ncard_pair hne]

/-- For `r > 0`, the left ideal underlying the two-sided principal ideal
`TwoSidedIdeal.span {zmodTwoPowMinQuat r}` equals `principalLeftIdeal (zmodTwoPowMinQuat r)`. -/
theorem twoSidedIdeal_span_zmodTwoPowMinQuat_asIdeal {r : ℕ} (hr : 0 < r) :
    (TwoSidedIdeal.span ({zmodTwoPowMinQuat r} : Set _)).asIdeal =
      principalLeftIdeal (zmodTwoPowMinQuat r) :=
  twoSidedIdeal_span_smul_allOnesQuat_asIdeal (zmod_two_pow_pred_add_self hr)

/-- For `r > 0`, the carrier of the two-sided principal ideal
`TwoSidedIdeal.span {zmodTwoPowMinQuat r}` in `HamiltonQuaternionRing (ZMod (2 ^ r))` is
`{0, zmodTwoPowMinQuat r}`. -/
theorem twoSidedIdeal_span_zmodTwoPowMinQuat_carrier {r : ℕ} (hr : 0 < r) :
    (TwoSidedIdeal.span ({zmodTwoPowMinQuat r} : Set _) :
      Set (HamiltonQuaternionRing (ZMod (2 ^ r)))) =
      {0, zmodTwoPowMinQuat r} := by
  rw [← TwoSidedIdeal.coe_asIdeal, twoSidedIdeal_span_zmodTwoPowMinQuat_asIdeal hr,
    principalLeftIdeal_zmodTwoPowMinQuat_carrier hr]

/-- For `r > 0`, the two-sided principal ideal `TwoSidedIdeal.span {zmodTwoPowMinQuat r}` has
cardinality `2`. -/
theorem card_twoSidedIdeal_span_zmodTwoPowMinQuat {r : ℕ} (hr : 0 < r) :
    Nat.card (TwoSidedIdeal.span ({zmodTwoPowMinQuat r} : Set _)) = 2 := by
  have hne : (0 : HamiltonQuaternionRing (ZMod (2 ^ r))) ≠ zmodTwoPowMinQuat r :=
    (zmodTwoPowMinQuat_ne_zero hr).symm
  rw [natCard_twoSidedIdeal_eq_ncard, twoSidedIdeal_span_zmodTwoPowMinQuat_carrier hr,
    Set.ncard_pair hne]

/-- The sum `1 + ω + ... + ω^{m-1}` in `GaloisRing h` (`p = 2`). -/
noncomputable def galoisRingTwoOmegaSum {r : ℕ} (m : ℕ) (h : Polynomial (ZMod (2 ^ r))) :
    GaloisRing h :=
  ∑ i : Fin m, (galoisRingOmega h) ^ (i : ℕ)

/-- The generator `x = 2^{r-1}(1 + ω + ... + ω^{m-1})(1 + i + j + k)` of the unique minimal
nonzero ideal of `HamiltonQuaternionRing (GaloisRing h)` (`p = 2`). -/
noncomputable def galoisRingTwoMinQuat {r m : ℕ} {h : Polynomial (ZMod (2 ^ r))}
    (_hh : IsBasicIrreducible m h) : HamiltonQuaternionRing (GaloisRing h) :=
  ((2 : GaloisRing h) ^ (r - 1) * galoisRingTwoOmegaSum m h) • allOnesQuat

/-- In `GaloisRing h` (`p = 2`), `1 + ω + ... + ω^{m-1}` is a unit. -/
theorem isUnit_galoisRingTwoOmegaSum {r m : ℕ} {h : Polynomial (ZMod (2 ^ r))}
    (hh : IsBasicIrreducible m h) : IsUnit (galoisRingTwoOmegaSum m h) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hnu
  have hmem := (mem_span_p_iff_not_isUnit hh _).mpr hnu
  rw [show ((2 : ℕ) : GaloisRing h) = ((2 : ℕ) : GaloisRing h) ^ 1 by rw [pow_one],
    mem_span_p_pow_iff_forall_dvd_coeff hh 1, pow_one] at hmem
  let i0 : Fin m := ⟨0, hh.m_pos⟩
  have hdvd := hmem i0
  have hcoeff : galoisRingCoeff hh (galoisRingTwoOmegaSum m h) i0 = 1 := by
    have heq : galoisRingTwoOmegaSum m h =
        ∑ j : Fin m, (1 : ZMod (2 ^ r)) • (galoisRingOmega h) ^ (j : ℕ) := by
      simp [galoisRingTwoOmegaSum]
    rw [heq, galoisRingCoeff_sum_pow hh]
  rw [hcoeff] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  rw [Nat.cast_two] at hc
  let ψ := ZMod.castHom (dvd_pow_self 2 hh.r_pos.ne') (ZMod 2)
  have hψ := congrArg ψ hc
  rw [map_one, map_mul, map_ofNat, two_eq_zero_of_charTwo (ZMod 2), zero_mul] at hψ
  exact one_ne_zero hψ

private lemma galoisRingTwo_two_pow_pred_add_self {r m : ℕ} {h : Polynomial (ZMod (2 ^ r))}
    (hh : IsBasicIrreducible m h) (u : GaloisRing h) :
    ((2 : GaloisRing h) ^ (r - 1) * u) + ((2 : GaloisRing h) ^ (r - 1) * u) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp0 : (2 : GaloisRing h) ^ r = 0 := by simpa using p_pow_r_eq_zero_galoisRing hh
  rw [← two_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hh.r_pos, hp0, zero_mul]

/-- The carrier of `principalLeftIdeal (galoisRingTwoMinQuat hh)` is the set of all multiples
`a • allOnesQuat` for `a ∈ Ideal.span {((2 : GaloisRing h) ^ (r - 1))}`. -/
theorem principalLeftIdeal_galoisRingTwoMinQuat_carrier {r m : ℕ} {h : Polynomial (ZMod (2 ^ r))}
    (hh : IsBasicIrreducible m h) :
    (principalLeftIdeal (galoisRingTwoMinQuat hh) :
      Set (HamiltonQuaternionRing (GaloisRing h))) =
      Set.range (fun a : Ideal.span {((2 : GaloisRing h) ^ (r - 1))} ↦
        (a : GaloisRing h) • (allOnesQuat : HamiltonQuaternionRing (GaloisRing h))) := by
  have hu := isUnit_galoisRingTwoOmegaSum hh
  rw [galoisRingTwoMinQuat,
    principalLeftIdeal_smul_allOnesQuat_carrier (galoisRingTwo_two_pow_pred_add_self hh _)]
  ext z
  simp only [Set.mem_range, Subtype.exists, Ideal.mem_span_singleton]
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨s * ((2 : GaloisRing h) ^ (r - 1) * galoisRingTwoOmegaSum m h),
    ⟨s * galoisRingTwoOmegaSum m h, by ring⟩, hs⟩, ?_⟩
  rintro ⟨a, ⟨b, rfl⟩, rfl⟩
  exact ⟨b * ↑hu.unit⁻¹, by
    rw [show b * ↑hu.unit⁻¹ * ((2 : GaloisRing h) ^ (r - 1) * galoisRingTwoOmegaSum m h) =
      (2 : GaloisRing h) ^ (r - 1) * b * (galoisRingTwoOmegaSum m h * ↑hu.unit⁻¹) by ring,
      IsUnit.mul_val_inv, mul_one]⟩

/-- The carrier of `principalRightIdeal (galoisRingTwoMinQuat hh)` equals the carrier of
`principalLeftIdeal (galoisRingTwoMinQuat hh)`. -/
theorem principalRightIdeal_galoisRingTwoMinQuat_carrier {r m : ℕ} {h : Polynomial (ZMod (2 ^ r))}
    (hh : IsBasicIrreducible m h) :
    (principalRightIdeal (galoisRingTwoMinQuat hh) :
      Set (HamiltonQuaternionRing (GaloisRing h))) =
      (principalLeftIdeal (galoisRingTwoMinQuat hh) :
        Set (HamiltonQuaternionRing (GaloisRing h))) := by
  rw [galoisRingTwoMinQuat,
    principalRightIdeal_smul_allOnesQuat_carrier (galoisRingTwo_two_pow_pred_add_self hh _),
    ← principalLeftIdeal_smul_allOnesQuat_carrier (galoisRingTwo_two_pow_pred_add_self hh _)]

/-- The minimal ideal `principalLeftIdeal (galoisRingTwoMinQuat hh)` of
`HamiltonQuaternionRing (GaloisRing h)` (`p = 2`) has cardinality `2 ^ m`. -/
theorem card_principalLeftIdeal_galoisRingTwoMinQuat {r m : ℕ} {h : Polynomial (ZMod (2 ^ r))}
    (hh : IsBasicIrreducible m h) :
    Nat.card (principalLeftIdeal (galoisRingTwoMinQuat hh)) = 2 ^ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcar := principalLeftIdeal_galoisRingTwoMinQuat_carrier hh
  let e : Ideal.span {((2 : GaloisRing h) ^ (r - 1))} ≃
      principalLeftIdeal (galoisRingTwoMinQuat hh) :=
    { toFun := fun a ↦ ⟨(a : GaloisRing h) • allOnesQuat, by
        rw [← SetLike.mem_coe, hcar]; exact ⟨a, rfl⟩⟩
      invFun := fun z ↦ ⟨z.1.re, by
        have hz := z.2
        rw [← SetLike.mem_coe, hcar] at hz
        obtain ⟨a, ha⟩ := hz
        have hre : z.1.re = (a : GaloisRing h) := by
          simpa [allOnesQuat] using congrArg QuaternionAlgebra.re ha.symm
        rw [hre]; exact a.2⟩
      left_inv := fun a ↦ Subtype.ext (by simp [allOnesQuat])
      right_inv := fun ⟨z, hz⟩ ↦ by
        rw [← SetLike.mem_coe, hcar] at hz
        obtain ⟨a, rfl⟩ := hz
        ext <;> simp [allOnesQuat] }
  have hcard_min : Nat.card (Ideal.span {((2 : GaloisRing h) ^ (r - 1))}) = 2 ^ m := by
    simpa using (minimal_ideal_galoisRing hh).2.1
  rw [← Nat.card_congr e, hcard_min]

/-- In `HamiltonQuaternionRing (GaloisRing h)` (`p = 2`),
`principalLeftIdeal (galoisRingTwoMinQuat hh)` is nonzero and is contained in every nonzero left
ideal (hence is the unique minimal nonzero left ideal). -/
theorem minimal_leftIdeal_hamiltonQuaternionRing_galoisRingTwo {r m : ℕ}
    {h : Polynomial (ZMod (2 ^ r))} (hh : IsBasicIrreducible m h) :
    principalLeftIdeal (galoisRingTwoMinQuat hh) ≠ ⊥ ∧
      ∀ I : Submodule (HamiltonQuaternionRing (GaloisRing h))
        (HamiltonQuaternionRing (GaloisRing h)),
        I ≠ ⊥ → principalLeftIdeal (galoisRingTwoMinQuat hh) ≤ I := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard := card_principalLeftIdeal_galoisRingTwoMinQuat hh
  have hne_bot : principalLeftIdeal (galoisRingTwoMinQuat hh) ≠ ⊥ := fun hbot ↦ by
    have hc1 : Nat.card (principalLeftIdeal (galoisRingTwoMinQuat hh)) = 1 := by
      rw [hbot]; exact Nat.card_unique
    have hgt : 1 < 2 ^ m := one_lt_pow₀ (by decide) hh.m_pos.ne'
    omega
  refine ⟨hne_bot, fun I hI ↦ ?_⟩
  obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let J : Ideal (GaloisRing h) := Ideal.span {y.re, y.imI, y.imJ, y.imK}
  have hJ_ne : J ≠ ⊥ := fun hbot ↦ hy0 <| by
    have hmem : ∀ s ∈ ({y.re, y.imI, y.imJ, y.imK} : Set (GaloisRing h)), s = 0 := fun s hs ↦ by
      have h1 : s ∈ (⊥ : Ideal (GaloisRing h)) := hbot ▸ Ideal.subset_span hs
      rwa [Ideal.mem_bot] at h1
    ext <;> [exact hmem y.re (by simp); exact hmem y.imI (by simp);
      exact hmem y.imJ (by simp); exact hmem y.imK (by simp)]
  obtain ⟨k, ⟨hk_le, hk_eq⟩, _⟩ := existsUnique_ideal_galoisRing_eq_span_pow hh J
  have hk_lt : k < r := lt_of_le_of_ne hk_le fun hkr ↦ hJ_ne <| by
    rw [hk_eq, hkr, p_pow_r_eq_zero_galoisRing hh, Ideal.span_singleton_eq_bot]
  let p_pow : GaloisRing h := (2 : GaloisRing h) ^ (r - 1 - k)
  let z : HamiltonQuaternionRing (GaloisRing h) :=
    algebraMap (GaloisRing h) (HamiltonQuaternionRing (GaloisRing h)) p_pow * y
  have hzI : z ∈ I := I.smul_mem _ hyI
  have hcoord_mem : ∀ s ∈ ({y.re, y.imI, y.imJ, y.imK} : Set (GaloisRing h)),
      p_pow * s ∈ Ideal.span {((2 : GaloisRing h) ^ (r - 1))} := fun s hs ↦ by
    have hsJ : s ∈ Ideal.span {((2 : GaloisRing h) ^ k)} := by
      simpa using (hk_eq ▸ Ideal.subset_span hs)
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hsJ
    refine Ideal.mem_span_singleton.mpr ⟨t, ?_⟩
    dsimp [p_pow]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hcoord_2 : ∀ a ∈ Ideal.span {((2 : GaloisRing h) ^ (r - 1))}, a + a = 0 := fun a ha ↦ by
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp ha
    exact galoisRingTwo_two_pow_pred_add_self hh t
  have hz_re : z.re = p_pow * y.re := by simp [z]
  have hz_imI : z.imI = p_pow * y.imI := by simp [z]
  have hz_imJ : z.imJ = p_pow * y.imJ := by simp [z]
  have hz_imK : z.imK = p_pow * y.imK := by simp [z]
  have hz2 : z + z = 0 := by
    ext <;> dsimp
    · rw [hz_re]; exact hcoord_2 _ (hcoord_mem y.re (by simp))
    · rw [hz_imI]; exact hcoord_2 _ (hcoord_mem y.imI (by simp))
    · rw [hz_imJ]; exact hcoord_2 _ (hcoord_mem y.imJ (by simp))
    · rw [hz_imK]; exact hcoord_2 _ (hcoord_mem y.imK (by simp))
  have hz0 : z ≠ 0 := fun h0 ↦ by
    let Ann : Ideal (GaloisRing h) :=
      { carrier := {x : GaloisRing h | p_pow * x = 0}
        add_mem' := fun {a b} ha hb ↦ by change p_pow * (a + b) = 0; rw [mul_add, ha, hb, add_zero]
        zero_mem' := mul_zero p_pow
        smul_mem' := fun c {a} ha ↦ by
          change p_pow * (c * a) = 0; rw [mul_left_comm, ha, mul_zero] }
    have hJ_le : J ≤ Ann := by
      rw [Ideal.span_le]
      rintro s (rfl | rfl | rfl | rfl)
      · simpa [Ann, hz_re] using congrArg QuaternionAlgebra.re h0
      · simpa [Ann, hz_imI] using congrArg QuaternionAlgebra.imI h0
      · simpa [Ann, hz_imJ] using congrArg QuaternionAlgebra.imJ h0
      · simpa [Ann, hz_imK] using congrArg QuaternionAlgebra.imK h0
    have h2k_mem : ((2 : GaloisRing h) ^ k) ∈ Ann :=
      hJ_le (by rw [hk_eq]; exact Ideal.subset_span (by simp))
    have h2r1 : ((2 : GaloisRing h) ^ (r - 1)) = 0 := by
      change p_pow * (2 : GaloisRing h) ^ k = 0 at h2k_mem
      rwa [show p_pow * (2 : GaloisRing h) ^ k = (2 : GaloisRing h) ^ (r - 1) by
        dsimp [p_pow]; rw [← pow_add, Nat.sub_add_cancel (by omega)]] at h2k_mem
    exact (minimal_ideal_galoisRing hh).1 (by simp [h2r1])
  obtain ⟨q, c, hc0, hc_mem, hqz, _⟩ := exists_mul_eq_smul_allOnesQuat_of_add_self_eq_zero hz2 hz0
  have hc_span : c ∈ Ideal.span {(((2 : ℕ) : GaloisRing h) ^ (r - 1))} := by
    simpa using hc_mem _ (hz_re ▸ hcoord_mem y.re (by simp))
      (hz_imI ▸ hcoord_mem y.imI (by simp))
      (hz_imJ ▸ hcoord_mem y.imJ (by simp)) (hz_imK ▸ hcoord_mem y.imK (by simp))
  have hc_not : c ∉ Ideal.span {(((2 : ℕ) : GaloisRing h) ^ (r - 1 + 1))} := by
    rw [Nat.sub_add_cancel hh.r_pos, p_pow_r_eq_zero_galoisRing hh]
    simp [hc0]
  obtain ⟨⟨u, hu⟩, _⟩ := exists_unit_mul_p_pow_of_mem_not_mem hh hc_span hc_not
  rw [Nat.cast_two] at hu
  rw [principalLeftIdeal_le_iff]
  have hmem : ((galoisRingTwoOmegaSum m h * ↑u⁻¹) • q) * z ∈ I :=
    I.smul_mem _ (I.smul_mem _ hyI)
  rw [smul_mul_assoc, hqz, smul_smul, hu] at hmem
  convert hmem using 1
  dsimp [galoisRingTwoMinQuat]
  congr 1
  rw [show galoisRingTwoOmegaSum m h * ↑u⁻¹ * ((u : GaloisRing h) * (2 : GaloisRing h) ^ (r - 1)) =
    galoisRingTwoOmegaSum m h * (↑u⁻¹ * (u : GaloisRing h)) * (2 : GaloisRing h) ^ (r - 1) by ring,
    Units.inv_mul, mul_one, mul_comm]

/-- In `HamiltonQuaternionRing (ZMod (2 ^ r))` (`r > 0`), `principalLeftIdeal (zmodTwoPowMinQuat r)`
is nonzero and is contained in every nonzero left ideal (hence is the unique minimal nonzero left
ideal). -/
theorem minimal_leftIdeal_hamiltonQuaternionRing_zmodTwoPow {r : ℕ} (hr : 0 < r) :
    principalLeftIdeal (zmodTwoPowMinQuat r) ≠ ⊥ ∧
      ∀ I : Submodule (HamiltonQuaternionRing (ZMod (2 ^ r)))
        (HamiltonQuaternionRing (ZMod (2 ^ r))),
        I ≠ ⊥ → principalLeftIdeal (zmodTwoPowMinQuat r) ≤ I := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨h, hh⟩ := exists_isBasicIrreducible 2 r 1 hr Nat.one_pos
  let eR : GaloisRing h ≃+* ZMod (2 ^ r) := galoisRingEquivZMod hh
  let eQ : HamiltonQuaternionRing (GaloisRing h) ≃+* HamiltonQuaternionRing (ZMod (2 ^ r)) :=
    { toFun := fun x ↦ ⟨eR x.re, eR x.imI, eR x.imJ, eR x.imK⟩
      invFun := fun x ↦ ⟨eR.symm x.re, eR.symm x.imI, eR.symm x.imJ, eR.symm x.imK⟩
      left_inv := fun x ↦ by ext <;> simp
      right_inv := fun x ↦ by ext <;> simp
      map_mul' := fun x y ↦ by ext <;> simp <;> ring
      map_add' := fun x y ↦ by ext <;> simp }
  let o := mapLeftIdealOrderIso eQ
  have hmin := minimal_leftIdeal_hamiltonQuaternionRing_galoisRingTwo hh
  have heQ_min : eQ (galoisRingTwoMinQuat hh) = zmodTwoPowMinQuat r := by
    ext <;> simp [eQ, galoisRingTwoMinQuat, galoisRingTwoOmegaSum, zmodTwoPowMinQuat, allOnesQuat,
      map_ofNat]
  have hI_eq : o (principalLeftIdeal (galoisRingTwoMinQuat hh)) =
      principalLeftIdeal (zmodTwoPowMinQuat r) := by
    rw [mapLeftIdealOrderIso_principalLeftIdeal, heQ_min]
  refine ⟨principalLeftIdeal_eq_bot_iff.not.mpr (zmodTwoPowMinQuat_ne_zero hr), fun I hI ↦ ?_⟩
  rw [← hI_eq]
  have hIo : o.symm I ≠ ⊥ := fun h ↦ hI (o.symm.injective (by rw [h, OrderIso.map_bot]))
  simpa using o.monotone (hmin.2 (o.symm I) hIo)

/-- In `HamiltonQuaternionRing (GaloisRing h)` (`p = 2`),
`principalRightIdeal (galoisRingTwoMinQuat hh)` is nonzero and is contained in every nonzero right
ideal (hence is the unique minimal nonzero right ideal). -/
theorem minimal_rightIdeal_hamiltonQuaternionRing_galoisRingTwo {r m : ℕ}
    {h : Polynomial (ZMod (2 ^ r))} (hh : IsBasicIrreducible m h) :
    principalRightIdeal (galoisRingTwoMinQuat hh) ≠ ⊥ ∧
      ∀ I : Submodule (HamiltonQuaternionRing (GaloisRing h))ᵐᵒᵖ
        (HamiltonQuaternionRing (GaloisRing h)),
        I ≠ ⊥ → principalRightIdeal (galoisRingTwoMinQuat hh) ≤ I := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne_bot : principalRightIdeal (galoisRingTwoMinQuat hh) ≠ ⊥ := by
    rw [ne_eq, principalRightIdeal_eq_bot_iff, ← principalLeftIdeal_eq_bot_iff]
    exact (minimal_leftIdeal_hamiltonQuaternionRing_galoisRingTwo hh).1
  refine ⟨hne_bot, fun I hI ↦ ?_⟩
  obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let J : Ideal (GaloisRing h) := Ideal.span {y.re, y.imI, y.imJ, y.imK}
  have hJ_ne : J ≠ ⊥ := fun hbot ↦ hy0 <| by
    have hmem : ∀ s ∈ ({y.re, y.imI, y.imJ, y.imK} : Set (GaloisRing h)), s = 0 := fun s hs ↦ by
      have h1 : s ∈ (⊥ : Ideal (GaloisRing h)) := hbot ▸ Ideal.subset_span hs
      rwa [Ideal.mem_bot] at h1
    ext <;> [exact hmem y.re (by simp); exact hmem y.imI (by simp);
      exact hmem y.imJ (by simp); exact hmem y.imK (by simp)]
  obtain ⟨k, ⟨hk_le, hk_eq⟩, _⟩ := existsUnique_ideal_galoisRing_eq_span_pow hh J
  have hk_lt : k < r := lt_of_le_of_ne hk_le fun hkr ↦ hJ_ne <| by
    rw [hk_eq, hkr, p_pow_r_eq_zero_galoisRing hh, Ideal.span_singleton_eq_bot]
  let p_pow : GaloisRing h := (2 : GaloisRing h) ^ (r - 1 - k)
  let z : HamiltonQuaternionRing (GaloisRing h) :=
    algebraMap (GaloisRing h) (HamiltonQuaternionRing (GaloisRing h)) p_pow * y
  have hzI : z ∈ I := by
    have hmul : y * algebraMap (GaloisRing h) (HamiltonQuaternionRing (GaloisRing h)) p_pow ∈ I :=
      I.smul_mem (MulOpposite.op _) hyI
    rwa [← Algebra.commutes] at hmul
  have hcoord_mem : ∀ s ∈ ({y.re, y.imI, y.imJ, y.imK} : Set (GaloisRing h)),
      p_pow * s ∈ Ideal.span {((2 : GaloisRing h) ^ (r - 1))} := fun s hs ↦ by
    have hsJ : s ∈ Ideal.span {((2 : GaloisRing h) ^ k)} := by
      simpa using (hk_eq ▸ Ideal.subset_span hs)
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hsJ
    refine Ideal.mem_span_singleton.mpr ⟨t, ?_⟩
    dsimp [p_pow]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hcoord_2 : ∀ a ∈ Ideal.span {((2 : GaloisRing h) ^ (r - 1))}, a + a = 0 := fun a ha ↦ by
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp ha
    exact galoisRingTwo_two_pow_pred_add_self hh t
  have hz_re : z.re = p_pow * y.re := by simp [z]
  have hz_imI : z.imI = p_pow * y.imI := by simp [z]
  have hz_imJ : z.imJ = p_pow * y.imJ := by simp [z]
  have hz_imK : z.imK = p_pow * y.imK := by simp [z]
  have hz2 : z + z = 0 := by
    ext <;> dsimp
    · rw [hz_re]; exact hcoord_2 _ (hcoord_mem y.re (by simp))
    · rw [hz_imI]; exact hcoord_2 _ (hcoord_mem y.imI (by simp))
    · rw [hz_imJ]; exact hcoord_2 _ (hcoord_mem y.imJ (by simp))
    · rw [hz_imK]; exact hcoord_2 _ (hcoord_mem y.imK (by simp))
  have hz0 : z ≠ 0 := fun h0 ↦ by
    let Ann : Ideal (GaloisRing h) :=
      { carrier := {x : GaloisRing h | p_pow * x = 0}
        add_mem' := fun {a b} ha hb ↦ by change p_pow * (a + b) = 0; rw [mul_add, ha, hb, add_zero]
        zero_mem' := mul_zero p_pow
        smul_mem' := fun c {a} ha ↦ by
          change p_pow * (c * a) = 0; rw [mul_left_comm, ha, mul_zero] }
    have hJ_le : J ≤ Ann := by
      rw [Ideal.span_le]
      rintro s (rfl | rfl | rfl | rfl)
      · simpa [Ann, hz_re] using congrArg QuaternionAlgebra.re h0
      · simpa [Ann, hz_imI] using congrArg QuaternionAlgebra.imI h0
      · simpa [Ann, hz_imJ] using congrArg QuaternionAlgebra.imJ h0
      · simpa [Ann, hz_imK] using congrArg QuaternionAlgebra.imK h0
    have h2k_mem : ((2 : GaloisRing h) ^ k) ∈ Ann :=
      hJ_le (by rw [hk_eq]; exact Ideal.subset_span (by simp))
    have h2r1 : ((2 : GaloisRing h) ^ (r - 1)) = 0 := by
      change p_pow * (2 : GaloisRing h) ^ k = 0 at h2k_mem
      rwa [show p_pow * (2 : GaloisRing h) ^ k = (2 : GaloisRing h) ^ (r - 1) by
        dsimp [p_pow]; rw [← pow_add, Nat.sub_add_cancel (by omega)]] at h2k_mem
    exact (minimal_ideal_galoisRing hh).1 (by simp [h2r1])
  obtain ⟨q, c, hc0, hc_mem, _, hzq⟩ := exists_mul_eq_smul_allOnesQuat_of_add_self_eq_zero hz2 hz0
  have hc_span : c ∈ Ideal.span {(((2 : ℕ) : GaloisRing h) ^ (r - 1))} := by
    simpa using hc_mem _ (hz_re ▸ hcoord_mem y.re (by simp))
      (hz_imI ▸ hcoord_mem y.imI (by simp))
      (hz_imJ ▸ hcoord_mem y.imJ (by simp)) (hz_imK ▸ hcoord_mem y.imK (by simp))
  have hc_not : c ∉ Ideal.span {(((2 : ℕ) : GaloisRing h) ^ (r - 1 + 1))} := by
    rw [Nat.sub_add_cancel hh.r_pos, p_pow_r_eq_zero_galoisRing hh]
    simp [hc0]
  obtain ⟨⟨u, hu⟩, _⟩ := exists_unit_mul_p_pow_of_mem_not_mem hh hc_span hc_not
  rw [Nat.cast_two] at hu
  rw [principalRightIdeal_le_iff]
  have hmem : (z * q) *
      algebraMap (GaloisRing h) (HamiltonQuaternionRing (GaloisRing h))
        (galoisRingTwoOmegaSum m h * ↑u⁻¹) ∈ I :=
    I.smul_mem (MulOpposite.op _) (I.smul_mem (MulOpposite.op q) hzI)
  rw [hzq, ← Algebra.commutes, ← Algebra.smul_def, smul_smul, hu] at hmem
  convert hmem using 1
  dsimp [galoisRingTwoMinQuat]
  congr 1
  rw [show galoisRingTwoOmegaSum m h * ↑u⁻¹ * ((u : GaloisRing h) * (2 : GaloisRing h) ^ (r - 1)) =
    galoisRingTwoOmegaSum m h * (↑u⁻¹ * (u : GaloisRing h)) * (2 : GaloisRing h) ^ (r - 1) by ring,
    Units.inv_mul, mul_one, mul_comm]

/-- In `HamiltonQuaternionRing (ZMod (2 ^ r))` (`r > 0`),
`principalRightIdeal (zmodTwoPowMinQuat r)` is nonzero and is contained in every nonzero right
ideal (hence is the unique minimal nonzero right ideal). -/
theorem minimal_rightIdeal_hamiltonQuaternionRing_zmodTwoPow {r : ℕ} (hr : 0 < r) :
    principalRightIdeal (zmodTwoPowMinQuat r) ≠ ⊥ ∧
      ∀ I : Submodule (HamiltonQuaternionRing (ZMod (2 ^ r)))ᵐᵒᵖ
        (HamiltonQuaternionRing (ZMod (2 ^ r))),
        I ≠ ⊥ → principalRightIdeal (zmodTwoPowMinQuat r) ≤ I := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨h, hh⟩ := exists_isBasicIrreducible 2 r 1 hr Nat.one_pos
  let eR : GaloisRing h ≃+* ZMod (2 ^ r) := galoisRingEquivZMod hh
  let eQ : HamiltonQuaternionRing (GaloisRing h) ≃+* HamiltonQuaternionRing (ZMod (2 ^ r)) :=
    { toFun := fun x ↦ ⟨eR x.re, eR x.imI, eR x.imJ, eR x.imK⟩
      invFun := fun x ↦ ⟨eR.symm x.re, eR.symm x.imI, eR.symm x.imJ, eR.symm x.imK⟩
      left_inv := fun x ↦ by ext <;> simp
      right_inv := fun x ↦ by ext <;> simp
      map_mul' := fun x y ↦ by ext <;> simp <;> ring
      map_add' := fun x y ↦ by ext <;> simp }
  let o := (rightIdealEquivOpLeftIdeal (HamiltonQuaternionRing (GaloisRing h))).trans
    ((mapLeftIdealOrderIso eQ.op).trans
      (rightIdealEquivOpLeftIdeal (HamiltonQuaternionRing (ZMod (2 ^ r)))).symm)
  have hmin := minimal_rightIdeal_hamiltonQuaternionRing_galoisRingTwo hh
  have heQ_min : eQ (galoisRingTwoMinQuat hh) = zmodTwoPowMinQuat r := by
    ext <;> simp [eQ, galoisRingTwoMinQuat, galoisRingTwoOmegaSum, zmodTwoPowMinQuat, allOnesQuat,
      map_ofNat]
  have hI_eq : o (principalRightIdeal (galoisRingTwoMinQuat hh)) =
      principalRightIdeal (zmodTwoPowMinQuat r) := by
    simp only [o, OrderIso.trans_apply]
    rw [rightIdealEquivOpLeftIdeal_principalRightIdeal, mapLeftIdealOrderIso_principalLeftIdeal]
    apply (rightIdealEquivOpLeftIdeal (HamiltonQuaternionRing (ZMod (2 ^ r)))).injective
    rw [OrderIso.apply_symm_apply, rightIdealEquivOpLeftIdeal_principalRightIdeal, ← heQ_min]
    rfl
  refine ⟨principalRightIdeal_eq_bot_iff.not.mpr (zmodTwoPowMinQuat_ne_zero hr), fun I hI ↦ ?_⟩
  rw [← hI_eq]
  have hIo : o.symm I ≠ ⊥ := fun h ↦ hI (o.symm.injective (by rw [h, OrderIso.map_bot]))
  simpa using o.monotone (hmin.2 (o.symm I) hIo)

/-- In `HamiltonQuaternionRing (ZMod (2 ^ r))` (`r > 0`),
`TwoSidedIdeal.span {zmodTwoPowMinQuat r}` is nonzero and is contained in every nonzero two-sided
ideal (hence is the unique minimal nonzero two-sided ideal). -/
theorem minimal_twoSidedIdeal_hamiltonQuaternionRing_zmodTwoPow {r : ℕ} (hr : 0 < r) :
    TwoSidedIdeal.span ({zmodTwoPowMinQuat r} : Set _) ≠ ⊥ ∧
      ∀ J : TwoSidedIdeal (HamiltonQuaternionRing (ZMod (2 ^ r))),
        J ≠ ⊥ → TwoSidedIdeal.span ({zmodTwoPowMinQuat r} : Set _) ≤ J :=
  minimal_twoSidedIdeal_of_minimal_principalLeftIdeal
    (twoSidedIdeal_span_zmodTwoPowMinQuat_asIdeal hr)
    (minimal_leftIdeal_hamiltonQuaternionRing_zmodTwoPow hr)

private lemma leftSocle_eq_of_unique_minimal_leftIdeal {R : Type*} [Ring R]
    (I : Submodule R R) (hne : I ≠ ⊥) (hmin : ∀ J : Submodule R R, J ≠ ⊥ → I ≤ J) :
    TauCeti.socle R R = I := by
  refine le_antisymm (TauCeti.socle_le fun M hM ↦ ?_) (TauCeti.le_socle ?_)
  · have hM_atom : IsAtom M := isSimpleModule_iff_isAtom.mp hM
    exact ((hM_atom.le_iff.mp (hmin M hM_atom.1)).resolve_left hne).ge
  · exact isSimpleModule_iff_isAtom.mpr
      ⟨hne, fun K hK ↦ by by_contra hK0; exact hK.not_ge (hmin K hK0)⟩

/-- Over any field `F` of characteristic `2`, the left socle of `HamiltonQuaternionRing F` equals
the unique minimal nonzero ideal `principalLeftIdeal allOnesQuat`. -/
theorem socle_hamiltonQuaternionRing_of_charTwo_eq_minimal {F : Type*} [Field F] [CharP F 2] :
    TauCeti.socle (HamiltonQuaternionRing F) (HamiltonQuaternionRing F) =
      principalLeftIdeal allOnesQuat := by
  obtain ⟨hne, hmin⟩ := minimal_leftIdeal_hamiltonQuaternionRing_of_charTwo (F := F)
  exact leftSocle_eq_of_unique_minimal_leftIdeal _ hne hmin

/-- Socle proof that `HamiltonQuaternionRing F` over a finite field `F` of characteristic `2` is a
Frobenius ring: its left socle is the principal left ideal `principalLeftIdeal allOnesQuat`. -/
theorem isFrobeniusRing_hamiltonQuaternionRing_of_charTwo_via_socle {F : Type*} [Field F] [Finite F]
    [CharP F 2] : IsFrobeniusRing (HamiltonQuaternionRing F) :=
  (isFrobeniusRing_iff_exists_leftSocle_eq_principal (R := HamiltonQuaternionRing F)).mpr
    ⟨allOnesQuat, socle_hamiltonQuaternionRing_of_charTwo_eq_minimal⟩

/-- For `r > 0`, the left socle of `HamiltonQuaternionRing (ZMod (2 ^ r))` equals the unique
minimal nonzero left ideal `principalLeftIdeal (zmodTwoPowMinQuat r)`. -/
theorem socle_hamiltonQuaternionRing_zmodTwoPow_eq_minimal {r : ℕ} (hr : 0 < r) :
    have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
    TauCeti.socle (HamiltonQuaternionRing (ZMod (2 ^ r)))
      (HamiltonQuaternionRing (ZMod (2 ^ r))) =
      principalLeftIdeal (zmodTwoPowMinQuat r) := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  obtain ⟨hne, hmin⟩ := minimal_leftIdeal_hamiltonQuaternionRing_zmodTwoPow hr
  exact leftSocle_eq_of_unique_minimal_leftIdeal _ hne hmin

/-- Socle proof that `HamiltonQuaternionRing (ZMod (2 ^ r))` (`r > 0`) is a Frobenius ring: its
left socle is the principal left ideal `principalLeftIdeal (zmodTwoPowMinQuat r)`. -/
theorem isFrobeniusRing_hamiltonQuaternionRing_zmodTwoPow_via_socle {r : ℕ} (hr : 0 < r) :
    IsFrobeniusRing (HamiltonQuaternionRing (ZMod (2 ^ r))) := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  exact (isFrobeniusRing_iff_exists_leftSocle_eq_principal
    (R := HamiltonQuaternionRing (ZMod (2 ^ r)))).mpr
    ⟨zmodTwoPowMinQuat r, socle_hamiltonQuaternionRing_zmodTwoPow_eq_minimal hr⟩

/-- In `HamiltonQuaternionRing (GaloisRing h)` (`p = 2`), the minimal ideal
`principalLeftIdeal (galoisRingTwoMinQuat hh)` equals `{0, galoisRingTwoMinQuat hh}` if and only
if `m = 1`. -/
theorem principalLeftIdeal_galoisRingTwoMinQuat_eq_pair_iff {r m : ℕ}
    {h : Polynomial (ZMod (2 ^ r))} (hh : IsBasicIrreducible m h) :
    (principalLeftIdeal (galoisRingTwoMinQuat hh) :
      Set (HamiltonQuaternionRing (GaloisRing h))) =
      {0, galoisRingTwoMinQuat hh} ↔ m = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard := card_principalLeftIdeal_galoisRingTwoMinQuat hh
  have hne : (0 : HamiltonQuaternionRing (GaloisRing h)) ≠ galoisRingTwoMinQuat hh := fun h0 ↦
    (minimal_leftIdeal_hamiltonQuaternionRing_galoisRingTwo hh).1
      (principalLeftIdeal_eq_bot_iff.mpr h0.symm)
  refine ⟨fun hset ↦ ?_, fun hm1 ↦ ?_⟩
  · have hc2 : Nat.card (principalLeftIdeal (galoisRingTwoMinQuat hh)) = 2 := by
      rw [natCard_submodule_eq_ncard_even, hset, Set.ncard_pair hne]
    rw [hcard] at hc2
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa using hc2)
  · have := finite_galoisRing hh
    have hsub : ({0, galoisRingTwoMinQuat hh} :
        Set (HamiltonQuaternionRing (GaloisRing h))) ⊆
        (principalLeftIdeal (galoisRingTwoMinQuat hh) : Set _) := by
      rintro z (rfl | rfl)
      · exact Submodule.zero_mem _
      · exact self_mem_principalLeftIdeal _
    refine (Set.eq_of_subset_of_ncard_le hsub ?_).symm
    rw [Set.ncard_pair hne, ← natCard_submodule_eq_ncard_even, hcard, hm1, pow_one]

/-- The left ideal underlying the two-sided principal ideal
`TwoSidedIdeal.span {galoisRingTwoMinQuat hh}` equals
`principalLeftIdeal (galoisRingTwoMinQuat hh)`. -/
theorem twoSidedIdeal_span_galoisRingTwoMinQuat_asIdeal {r m : ℕ}
    {h : Polynomial (ZMod (2 ^ r))} (hh : IsBasicIrreducible m h) :
    (TwoSidedIdeal.span ({galoisRingTwoMinQuat hh} : Set _)).asIdeal =
      principalLeftIdeal (galoisRingTwoMinQuat hh) :=
  twoSidedIdeal_span_smul_allOnesQuat_asIdeal (galoisRingTwo_two_pow_pred_add_self hh _)

/-- The carrier of the two-sided principal ideal `TwoSidedIdeal.span {galoisRingTwoMinQuat hh}`
equals the carrier of `principalLeftIdeal (galoisRingTwoMinQuat hh)`. -/
theorem twoSidedIdeal_span_galoisRingTwoMinQuat_carrier {r m : ℕ}
    {h : Polynomial (ZMod (2 ^ r))} (hh : IsBasicIrreducible m h) :
    (TwoSidedIdeal.span ({galoisRingTwoMinQuat hh} : Set _) :
      Set (HamiltonQuaternionRing (GaloisRing h))) =
      (principalLeftIdeal (galoisRingTwoMinQuat hh) :
        Set (HamiltonQuaternionRing (GaloisRing h))) := by
  rw [← TwoSidedIdeal.coe_asIdeal, twoSidedIdeal_span_galoisRingTwoMinQuat_asIdeal hh]

/-- The minimal two-sided ideal `TwoSidedIdeal.span {galoisRingTwoMinQuat hh}` of
`HamiltonQuaternionRing (GaloisRing h)` (`p = 2`) has cardinality `2 ^ m`. -/
theorem card_twoSidedIdeal_span_galoisRingTwoMinQuat {r m : ℕ}
    {h : Polynomial (ZMod (2 ^ r))} (hh : IsBasicIrreducible m h) :
    Nat.card (TwoSidedIdeal.span ({galoisRingTwoMinQuat hh} : Set _)) = 2 ^ m := by
  rw [natCard_twoSidedIdeal_eq_ncard, twoSidedIdeal_span_galoisRingTwoMinQuat_carrier hh,
    ← natCard_submodule_eq_ncard_even, card_principalLeftIdeal_galoisRingTwoMinQuat hh]

/-- In `HamiltonQuaternionRing (GaloisRing h)` (`p = 2`),
`TwoSidedIdeal.span {galoisRingTwoMinQuat hh}` is nonzero and is contained in every nonzero
two-sided ideal (hence is the unique minimal nonzero two-sided ideal). -/
theorem minimal_twoSidedIdeal_hamiltonQuaternionRing_galoisRingTwo {r m : ℕ}
    {h : Polynomial (ZMod (2 ^ r))} (hh : IsBasicIrreducible m h) :
    TwoSidedIdeal.span ({galoisRingTwoMinQuat hh} : Set _) ≠ ⊥ ∧
      ∀ J : TwoSidedIdeal (HamiltonQuaternionRing (GaloisRing h)),
        J ≠ ⊥ → TwoSidedIdeal.span ({galoisRingTwoMinQuat hh} : Set _) ≤ J :=
  minimal_twoSidedIdeal_of_minimal_principalLeftIdeal
    (twoSidedIdeal_span_galoisRingTwoMinQuat_asIdeal hh)
    (minimal_leftIdeal_hamiltonQuaternionRing_galoisRingTwo hh)

/-- In `HamiltonQuaternionRing (GaloisRing h)` (`p = 2`), the two-sided principal ideal
`TwoSidedIdeal.span {galoisRingTwoMinQuat hh}` equals `{0, galoisRingTwoMinQuat hh}` if and
only if `m = 1`. -/
theorem twoSidedIdeal_span_galoisRingTwoMinQuat_eq_pair_iff {r m : ℕ}
    {h : Polynomial (ZMod (2 ^ r))} (hh : IsBasicIrreducible m h) :
    (TwoSidedIdeal.span ({galoisRingTwoMinQuat hh} : Set _) :
      Set (HamiltonQuaternionRing (GaloisRing h))) =
      {0, galoisRingTwoMinQuat hh} ↔ m = 1 := by
  rw [twoSidedIdeal_span_galoisRingTwoMinQuat_carrier hh]
  exact principalLeftIdeal_galoisRingTwoMinQuat_eq_pair_iff hh

/-- The basic irreducible polynomial `X^2 + X + 1` over `ZMod (2 ^ 2)` defining `GR(4, 2)`. -/
noncomputable def polyGR4_2 : Polynomial (ZMod (2 ^ 2)) := X ^ 2 + X + 1

/-- `polyGR4_2 = X^2 + X + 1` is basic irreducible of degree `2` over `ZMod (2 ^ 2)`. -/
theorem isBasicIrreducible_polyGR4_2 : IsBasicIrreducible 2 polyGR4_2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (1 < 2 ^ 2) := ⟨by decide⟩
  have hr : 0 < 2 := by decide
  have hd1 : (X + 1 : Polynomial (ZMod (2 ^ 2))).degree <
      (X ^ 2 : Polynomial (ZMod (2 ^ 2))).degree := by
    rw [show (1 : Polynomial (ZMod (2 ^ 2))) = C 1 from rfl, degree_X_pow, degree_X_add_C]; decide
  have hmonic : polyGR4_2.Monic := by
    dsimp [polyGR4_2]; rw [add_assoc]; exact (monic_X_pow 2).add_of_left hd1
  have hdeg : polyGR4_2.natDegree = 2 := by
    dsimp [polyGR4_2]; rw [add_assoc, natDegree_add_eq_left_of_degree_lt hd1, natDegree_X_pow]
  refine ⟨hr, hmonic, hdeg, ?_⟩
  let ψ := ZMod.castHom (dvd_pow_self 2 hr.ne') (ZMod 2)
  let f := polyGR4_2.map ψ
  have hf_monic : f.Monic := hmonic.map ψ
  have hf_deg : f.natDegree = 2 := by rw [hmonic.natDegree_map, hdeg]
  have hf_eval : ∀ x : ZMod 2, f.eval x ≠ 0 := by
    have hf_eq : f = X ^ 2 + X + 1 := by simp [f, polyGR4_2]
    intro x
    have hx : x = 0 ∨ x = 1 := by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hx with rfl | rfl <;> rw [hf_eq]
    · simp
    · simp [show (1 : ZMod 2) + 1 = 0 from rfl]
  refine ⟨fun hu ↦ by
      have h0 := natDegree_eq_zero_of_isUnit hu
      rw [hf_deg] at h0
      exact absurd h0 (by decide),
    fun a b hab ↦ ?_⟩
  change f = a * b at hab
  by_contra! hnot
  obtain ⟨ha_nu, hb_nu⟩ := hnot
  have ha0 : a ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hab; exact hf_monic.ne_zero hab
  have hb0 : b ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hab; exact hf_monic.ne_zero hab
  have ha_pos : 0 < a.natDegree := Nat.pos_of_ne_zero fun h0 ↦
    ha_nu (isUnit_iff_degree_eq_zero.mpr (natDegree_eq_zero_iff_degree_le_zero.mp h0
      |>.antisymm (Nat.WithBot.coe_nonneg.trans_eq (degree_eq_natDegree ha0).symm)))
  have hb_pos : 0 < b.natDegree := Nat.pos_of_ne_zero fun h0 ↦
    hb_nu (isUnit_iff_degree_eq_zero.mpr (natDegree_eq_zero_iff_degree_le_zero.mp h0
      |>.antisymm (Nat.WithBot.coe_nonneg.trans_eq (degree_eq_natDegree hb0).symm)))
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← natDegree_mul ha0 hb0, ← hab, hf_deg]
  have ha1 : a.natDegree = 1 := by omega
  have hlc : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha0
  let root : ZMod 2 := - a.coeff 0 * (a.leadingCoeff)⁻¹
  have ha_eval : a.eval root = 0 := by
    have hcoeff1 : a.coeff 1 = a.leadingCoeff := by rw [leadingCoeff, ha1]
    rw [eq_X_add_C_of_natDegree_le_one ha1.le, hcoeff1]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    dsimp [root]
    rw [mul_comm a.leadingCoeff, mul_assoc, inv_mul_cancel₀ hlc, mul_one, neg_add_cancel]
  exact hf_eval root (by rw [hab, eval_mul, ha_eval, zero_mul])

/-- Explicit counterexample to `(x) = {0, x}` in Corollary 3.11 for `r = 2 > 1, m = 2`
(`GR(4, 2)`): `1 < 2` and `IsBasicIrreducible 2 polyGR4_2` hold, while the unique minimal nonzero
two-sided ideal `TwoSidedIdeal.span {galoisRingTwoMinQuat isBasicIrreducible_polyGR4_2}` (and
`principalLeftIdeal (galoisRingTwoMinQuat isBasicIrreducible_polyGR4_2)`) has cardinality `4` and
is strictly larger than `{0, galoisRingTwoMinQuat isBasicIrreducible_polyGR4_2}`. -/
theorem counterexample_corollary_3_11_gr4_2 :
    1 < 2 ∧ IsBasicIrreducible 2 polyGR4_2 ∧
      Nat.card (TwoSidedIdeal.span ({galoisRingTwoMinQuat isBasicIrreducible_polyGR4_2} : Set _)) =
        4 ∧
      (TwoSidedIdeal.span ({galoisRingTwoMinQuat isBasicIrreducible_polyGR4_2} : Set _) :
        Set (HamiltonQuaternionRing (GaloisRing polyGR4_2))) ≠
        {0, galoisRingTwoMinQuat isBasicIrreducible_polyGR4_2} ∧
      Nat.card (principalLeftIdeal (galoisRingTwoMinQuat isBasicIrreducible_polyGR4_2)) = 4 ∧
      (principalLeftIdeal (galoisRingTwoMinQuat isBasicIrreducible_polyGR4_2) :
        Set (HamiltonQuaternionRing (GaloisRing polyGR4_2))) ≠
        {0, galoisRingTwoMinQuat isBasicIrreducible_polyGR4_2} :=
  ⟨by decide, isBasicIrreducible_polyGR4_2,
    card_twoSidedIdeal_span_galoisRingTwoMinQuat isBasicIrreducible_polyGR4_2,
    (twoSidedIdeal_span_galoisRingTwoMinQuat_eq_pair_iff isBasicIrreducible_polyGR4_2).not.mpr
      (by decide),
    card_principalLeftIdeal_galoisRingTwoMinQuat isBasicIrreducible_polyGR4_2,
    (principalLeftIdeal_galoisRingTwoMinQuat_eq_pair_iff isBasicIrreducible_polyGR4_2).not.mpr
      (by decide)⟩

/-- The normalized homogeneous weight on `HamiltonQuaternionRing (ZMod 2)`
(`\mathcal{H}(\mathbb{F}_2)`), assigning `0` to `0`, `2` to `1 + i + j + k`, and `1` to all other
elements. -/
@[expose] noncomputable def f2QuaternionNormalizedWeight (x : HamiltonQuaternionRing (ZMod 2)) :
    ℝ := by
  classical
  exact if x = 0 then 0 else if x = allOnesQuat then 2 else 1

/-- Unfolding lemma for `f2QuaternionNormalizedWeight`. -/
theorem f2QuaternionNormalizedWeight_def (x : HamiltonQuaternionRing (ZMod 2)) :
    f2QuaternionNormalizedWeight x = @ite ℝ (x = 0) (Classical.propDecidable _) 0
      (@ite ℝ (x = allOnesQuat) (Classical.propDecidable _) 2 1) := by
  dsimp [f2QuaternionNormalizedWeight]

/-- `f2QuaternionNormalizedWeight` is the unique homogeneous weight on
`HamiltonQuaternionRing (ZMod 2)` with average value `1`. -/
theorem isHomogeneousWeight_f2QuaternionNormalizedWeight :
    IsHomogeneousWeight f2QuaternionNormalizedWeight 1 := by
  let _ : CommRing (HamiltonQuaternionRing (ZMod 2)) :=
    commRingHamiltonQuaternionRingOfCharTwo (ZMod 2)
  rw [isHomogeneousWeight_iff_isLeftHomogeneousWeight]
  obtain ⟨hne, hmin⟩ := minimal_leftIdeal_hamiltonQuaternionRing_of_charTwo (F := ZMod 2)
  have hcard : Nat.card (principalLeftIdeal (allOnesQuat : HamiltonQuaternionRing (ZMod 2))) =
      2 := by
    rw [card_principalLeftIdeal_allOnesQuat (ZMod 2), Nat.card_zmod]
  have hmem_iff : ∀ x : HamiltonQuaternionRing (ZMod 2),
      x ∈ principalLeftIdeal (allOnesQuat : HamiltonQuaternionRing (ZMod 2)) ↔
        x = 0 ∨ x = allOnesQuat := fun x ↦ by
    rw [← SetLike.mem_coe, principalLeftIdeal_allOnesQuat_carrier]
    simp only [Set.mem_range]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, ?_⟩
    · have hc2 : c = 0 ∨ c = 1 := by
        fin_cases c
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hc2 with rfl | rfl
      · left; rw [← hc, zero_smul]
      · right; rw [← hc, one_smul]
    · rintro (rfl | rfl)
      · exact ⟨0, zero_smul _ _⟩
      · exact ⟨1, one_smul _ _⟩
  exact isLeftHomogeneousWeight_of_unique_minimal_leftIdeal
    (principalLeftIdeal (allOnesQuat : HamiltonQuaternionRing (ZMod 2))) hne
    (fun x hx ↦ hmin (principalLeftIdeal x) hx) zero_le_one f2QuaternionNormalizedWeight
    (by simp [f2QuaternionNormalizedWeight])
    (fun x hxI hx0 ↦ by
      classical
      have hx1 : x = allOnesQuat := ((hmem_iff x).mp hxI).resolve_left hx0
      rw [hcard]; dsimp [f2QuaternionNormalizedWeight]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hx0 h).elim), ite_eq_left_iff.mpr (fun h ↦ (h hx1).elim)]
      norm_num)
    (fun x hxNotI ↦ by
      have hx0 : x ≠ 0 := fun h0 ↦ hxNotI ((hmem_iff x).mpr (Or.inl h0))
      have hx1 : x ≠ allOnesQuat := fun h1 ↦ hxNotI ((hmem_iff x).mpr (Or.inr h1))
      simp [f2QuaternionNormalizedWeight, hx0, hx1])

/-- Every left homogeneous weight on `HamiltonQuaternionRing (ZMod 2)` with average value `1`
equals `f2QuaternionNormalizedWeight`. -/
theorem eq_f2QuaternionNormalizedWeight {w : HamiltonQuaternionRing (ZMod 2) → ℝ}
    (hw : IsLeftHomogeneousWeight w 1) :
    w = f2QuaternionNormalizedWeight := by
  let _ : CommRing (HamiltonQuaternionRing (ZMod 2)) :=
    commRingHamiltonQuaternionRingOfCharTwo (ZMod 2)
  exact hw.eq_of_isLeftHomogeneousWeight
    (isHomogeneousWeight_iff_isLeftHomogeneousWeight.mp
      isHomogeneousWeight_f2QuaternionNormalizedWeight)

/-- The normalized homogeneous weight on `HamiltonQuaternionRing (ZMod (2 ^ r))`, assigning `0` to
`0`, `2` to `zmodTwoPowMinQuat r = 2^{r-1}(1 + i + j + k)`, and `1` to all other elements. -/
@[expose] noncomputable def zmodTwoPowQuaternionNormalizedWeight (r : ℕ)
    (x : HamiltonQuaternionRing (ZMod (2 ^ r))) : ℝ := by
  classical
  exact if x = 0 then 0 else if x = zmodTwoPowMinQuat r then 2 else 1

/-- Unfolding lemma for `zmodTwoPowQuaternionNormalizedWeight`. -/
theorem zmodTwoPowQuaternionNormalizedWeight_def (r : ℕ)
    (x : HamiltonQuaternionRing (ZMod (2 ^ r))) :
    zmodTwoPowQuaternionNormalizedWeight r x = @ite ℝ (x = 0) (Classical.propDecidable _) 0
      (@ite ℝ (x = zmodTwoPowMinQuat r) (Classical.propDecidable _) 2 1) := by
  dsimp [zmodTwoPowQuaternionNormalizedWeight]

/-- For `r > 0`, `zmodTwoPowQuaternionNormalizedWeight r` is the unique left homogeneous weight on
`HamiltonQuaternionRing (ZMod (2 ^ r))` with average value `1`. -/
theorem isLeftHomogeneousWeight_zmodTwoPowQuaternionNormalizedWeight {r : ℕ} (hr : 0 < r) :
    have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
    IsLeftHomogeneousWeight (zmodTwoPowQuaternionNormalizedWeight r) 1 := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  obtain ⟨hne, hmin⟩ := minimal_leftIdeal_hamiltonQuaternionRing_zmodTwoPow hr
  have hcard := card_principalLeftIdeal_zmodTwoPowMinQuat hr
  have hmem_iff : ∀ x : HamiltonQuaternionRing (ZMod (2 ^ r)),
      x ∈ principalLeftIdeal (zmodTwoPowMinQuat r) ↔
        x = 0 ∨ x = zmodTwoPowMinQuat r := fun x ↦ by
    rw [← SetLike.mem_coe, principalLeftIdeal_zmodTwoPowMinQuat_carrier hr]
    simp
  exact isLeftHomogeneousWeight_of_unique_minimal_leftIdeal
    (principalLeftIdeal (zmodTwoPowMinQuat r)) hne
    (fun x hx ↦ hmin (principalLeftIdeal x) hx) zero_le_one
    (zmodTwoPowQuaternionNormalizedWeight r)
    (by simp [zmodTwoPowQuaternionNormalizedWeight])
    (fun x hxI hx0 ↦ by
      classical
      have hx1 : x = zmodTwoPowMinQuat r := ((hmem_iff x).mp hxI).resolve_left hx0
      rw [hcard]; dsimp [zmodTwoPowQuaternionNormalizedWeight]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hx0 h).elim), ite_eq_left_iff.mpr (fun h ↦ (h hx1).elim)]
      norm_num)
    (fun x hxNotI ↦ by
      have hx0 : x ≠ 0 := fun h0 ↦ hxNotI ((hmem_iff x).mpr (Or.inl h0))
      have hx1 : x ≠ zmodTwoPowMinQuat r := fun h1 ↦ hxNotI ((hmem_iff x).mpr (Or.inr h1))
      simp [zmodTwoPowQuaternionNormalizedWeight, hx0, hx1])

/-- Every left homogeneous weight on `HamiltonQuaternionRing (ZMod (2 ^ r))` (`r > 0`) with average
value `1` equals `zmodTwoPowQuaternionNormalizedWeight r`. -/
theorem eq_zmodTwoPowQuaternionNormalizedWeight {r : ℕ} (hr : 0 < r)
    [NeZero (2 ^ r)] {w : HamiltonQuaternionRing (ZMod (2 ^ r)) → ℝ}
    (hw : IsLeftHomogeneousWeight w 1) :
    w = zmodTwoPowQuaternionNormalizedWeight r :=
  hw.eq_of_isLeftHomogeneousWeight
    (isLeftHomogeneousWeight_zmodTwoPowQuaternionNormalizedWeight hr)

/-- For `r > 0`, `zmodTwoPowQuaternionNormalizedWeight r` is the unique two-sided homogeneous
weight on `HamiltonQuaternionRing (ZMod (2 ^ r))` with average value `1`. -/
theorem isHomogeneousWeight_zmodTwoPowQuaternionNormalizedWeight {r : ℕ} (hr : 0 < r) :
    have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
    IsHomogeneousWeight (zmodTwoPowQuaternionNormalizedWeight r) 1 := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  exact (isHomogeneousWeight_iff_isLeftHomogeneousWeight_of_isFrobeniusRing
    (isFrobeniusRing_hamiltonQuaternionRing_zmodTwoPow_via_socle hr)).mpr
    (isLeftHomogeneousWeight_zmodTwoPowQuaternionNormalizedWeight hr)

end Papers.arxiv_2109_00735
