module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johansen, Georg
   Struth, Krzysztof Ziemiański, "lr-Multisemigroups and Modal Convolution Algebras",
   arXiv:2105.00188 (v1), https://arxiv.org/abs/2105.00188. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00188.Carriers
public import Papers.arxiv_2105_00188.LRMultisemigroup
public import Papers.arxiv_2105_00188.ModalQuantale
public import Papers.arxiv_2105_00188.ValueQuantales

/-!
# Convolution Quantales and Modal Convolution Quantales

This module formalizes the convolution quantale and modal convolution quantale constructions of
Uli Fahrenberg, Christian Johansen, Georg Struth, and Krzysztof Ziemiański, *$\ell
r$-Multisemigroups
and Modal Convolution Algebras* (`arXiv:2105.00188v1`). Finitary semiring and modal-semiring
convolutions on `FinConv X S` live in `Papers.arxiv_2105_00188.FinitaryConvolution`.

## Main declarations

- `Papers.arxiv_2105_00188.Conv.sdelta_eq_smul_delta`, `Conv.sdelta_one`, `Conv.eq_iSup_sdelta`,
  `Conv.one_eq_iSup_delta`, `Conv.mul_apply_propVal`, `Conv.mul_eq_iSup_sdelta`,
  `Conv.sdelta_mul_sdelta`: point-mass delta calculus and basis expansions on `Conv X Q`.
- `Papers.arxiv_2105_00188.Conv.instNonUnitalPrequantale`, `Conv.instMulOneClass`,
  `Conv.instPrequantale`, `Conv.instSemigroup`, `Conv.instIsQuantale`, `Conv.instMonoid`,
  `Conv.instUnitalQuantale`: prequantale and quantale hierarchy on `Conv X Q`.
- `Papers.arxiv_2105_00188.powQuantaleEquivConvBool`, `powQuantaleMulEquivConvBool`: order and
  multiplicative modal isomorphism between `PowQuantale X` and `Conv X BoolQuantale`.
- `Papers.arxiv_2105_00188.Conv.instModalPrequantale`, `Conv.instWeaklyLocalModalQuantale`,
  `Conv.instModalQuantale`, `Conv.mem_domElements_iff`, `trivialModalQuantaleOfNoZeroDivisors`:
  modal convolution lifting hierarchy and zero-divisor-free trivial modal quantales.

## Source correspondence

- `chantale.tex` (`arXiv:2105.00188v1`):
  - Section 4 (Theorem 4.5, lines 1032–1110).
  - Section 7 (Theorem 7.1, Remark 7.2, lines 1584–1813).

## Formalization notes

- Theorem 7.1: lifting domain locality requires `LocalLRMultisemigroup X` and arbitrary supremum
  preservation `dom_sSup`/`cod_sSup` in `Q`; Remark 7.2's trivial modal structure additionally
  requires no zero divisors (`hno_zd`). See `README.md` and `Errata.lean`.
-/

public section

namespace Papers.arxiv_2105_00188

open Multimagma (mcomp)
open LRMultimagma (leftMap rightMap)

universe u v

/-! ### 1. Section 4 Delta Calculus and Basis Expansions on `Conv X Q` -/

namespace Conv

section DeltaCalculus

variable {X : Type u} {Q : Type v}

/-- Scalar point-mass with weight `⊥` vanishes identically. -/
@[simp]
theorem sdelta_bot [Bot Q] (x : X) : sdelta x (⊥ : Q) = ⊥ := by
  ext y
  by_cases h : y = x
  · subst h
    simp
  · simp [sdelta_apply_of_ne h]

/-- Scalar point-mass with unit weight `1` equals the indicator `delta x`. -/
@[simp]
theorem sdelta_one [Bot Q] [One Q] (x : X) : sdelta x (1 : Q) = delta x := by
  ext y
  by_cases h : y = x
  · subst h
    simp
  · simp [sdelta_apply_of_ne h, propVal_neg h]

/-- In a prequantale `Q`, `sdelta x a` agrees pointwise with left scalar multiplication
`a * delta x y`. -/
theorem sdelta_eq_smul_delta [CompleteLattice Q] [Prequantale Q] (x : X) (a : Q) (y : X) :
    sdelta x a y = a * delta x y := by
  by_cases h : y = x
  · subst h
    simp
  · simp [sdelta_apply_of_ne h, propVal_neg h]

/-- Scalar point-mass preserves binary suprema in the weight argument. -/
theorem sdelta_sup [SemilatticeSup Q] [OrderBot Q] (x : X) (a b : Q) :
    sdelta x (a ⊔ b) = sdelta x a ⊔ sdelta x b := by
  ext y
  by_cases h : y = x
  · subst h
    simp
  · simp [sdelta_apply_of_ne h]

/-- Scalar point-mass preserves arbitrary indexed suprema in the weight argument. -/
theorem sdelta_iSup [CompleteLattice Q] {ι : Sort*} (x : X) (g : ι → Q) :
    sdelta x (⨆ i, g i) = ⨆ i, sdelta x (g i) := by
  ext y
  rw [iSup_apply]
  by_cases h : y = x
  · subst h
    simp
  · simp [sdelta_apply_of_ne h]

/-- Scalar point-mass preserves set suprema in the weight argument. -/
theorem sdelta_sSup [CompleteLattice Q] (x : X) (S : Set Q) :
    sdelta x (sSup S) = ⨆ a ∈ S, sdelta x a := by
  rw [sSup_eq_iSup, sdelta_iSup]
  refine iSup_congr fun a ↦ sdelta_iSup x _

/-- Pointwise delta expansion `f x = ⨆ y, f y * delta y x` in a prequantale. -/
theorem apply_eq_iSup_mul_delta [CompleteLattice Q] [Prequantale Q] (f : Conv X Q) (x : X) :
    f x = ⨆ y : X, f y * delta y x := by
  apply le_antisymm
  · refine le_iSup_of_le x ?_
    simp
  · refine iSup_le fun y ↦ ?_
    by_cases h : x = y
    · subst h
      simp
    · simp [propVal_neg h]

/-- Basis expansion `f = ⨆ x, sdelta x (f x)` of any function `f : Conv X Q`. -/
theorem eq_iSup_sdelta [CompleteLattice Q] (f : Conv X Q) :
    f = ⨆ x : X, sdelta x (f x) := by
  ext y
  rw [iSup_apply]
  apply le_antisymm
  · exact le_iSup_of_le y (by simp)
  · refine iSup_le fun x ↦ ?_
    by_cases h : y = x
    · subst h
      simp
    · simp [sdelta_apply_of_ne h]

/-- Basis expansion of binary join `f ⊔ g` in terms of `sdelta`. -/
theorem sup_eq_iSup_sdelta [CompleteLattice Q] (f g : Conv X Q) :
    f ⊔ g = ⨆ x : X, sdelta x (f x ⊔ g x) := by
  exact eq_iSup_sdelta (f ⊔ g)

/-- Basis expansion of arbitrary supremum `sSup F` in terms of `sdelta`. -/
theorem sSup_eq_iSup_sdelta [CompleteLattice Q] (F : Set (Conv X Q)) :
    sSup F = ⨆ x : X, sdelta x (⨆ f ∈ F, f x) := by
  conv_lhs => rw [eq_iSup_sdelta (sSup F)]
  simp only [sSup_apply]

/-- Basis expansion `(1 : Conv X Q) = ⨆ e ∈ leftUnits X, delta e` of the convolution unit. -/
theorem one_eq_iSup_delta [LRMultimagma X] [CompleteLattice Q] [One Q] :
    (1 : Conv X Q) = ⨆ (e : X) (_ : e ∈ leftUnits X), delta e := by
  ext x
  simp only [one_apply, iSup_apply, delta_apply]
  by_cases hx : x ∈ leftUnits X
  · rw [propVal_pos hx]
    refine le_antisymm ?_ ?_
    · refine le_iSup₂_of_le x hx ?_
      rw [propVal_pos rfl]
    · refine iSup₂_le fun e _ ↦ ?_
      by_cases hxe : x = e
      · rw [propVal_pos hxe]
      · rw [propVal_neg hxe]
        exact bot_le
  · rw [propVal_neg hx]
    refine le_antisymm bot_le (iSup₂_le fun e he ↦ ?_)
    have hne : x ≠ e := fun h ↦ hx (h ▸ he)
    rw [propVal_neg hne]

/-- Iverson-bracket formula `(f * g) x = ⨆ y z, f y * g z * [x ∈ y ⊙ z]` in a prequantale. -/
theorem mul_apply_propVal [Multimagma X] [CompleteLattice Q] [Prequantale Q]
    (f g : Conv X Q) (x : X) :
    (f * g) x = ⨆ (y : X) (z : X), f y * g z * propVal Q (x ∈ mcomp y z) := by
  rw [mul_apply]
  refine iSup_congr fun y ↦ iSup_congr fun z ↦ ?_
  by_cases h : x ∈ mcomp y z <;> simp [h]

/-- Full basis expansion `f * g = ⨆ x y z, sdelta x (f y * g z * [x ∈ y ⊙ z])` of convolution. -/
theorem mul_eq_iSup_sdelta [Multimagma X] [CompleteLattice Q] [Prequantale Q] (f g : Conv X Q) :
    f * g = ⨆ (x : X) (y : X) (z : X), sdelta x (f y * g z * propVal Q (x ∈ mcomp y z)) := by
  conv_lhs => rw [eq_iSup_sdelta (f * g)]
  refine iSup_congr fun x ↦ ?_
  rw [mul_apply_propVal]
  simp only [sdelta_iSup]

/-- Convolution of scalar point-masses `sdelta x a * sdelta y b = ⨆ z ∈ x ⊙ y, sdelta z (a * b)`. -/
theorem sdelta_mul_sdelta [Multimagma X] [CompleteLattice Q] [NonUnitalPrequantale Q]
    (x y : X) (a b : Q) :
    sdelta x a * sdelta y b = ⨆ z ∈ mcomp x y, sdelta z (a * b) := by
  ext w
  rw [mul_apply]
  simp only [iSup_apply]
  apply le_antisymm
  · refine iSup₂_le fun u v ↦ iSup_le fun hw ↦ ?_
    by_cases hux : u = x
    · subst hux
      by_cases hvy : v = y
      · subst hvy
        rw [sdelta_apply_self, sdelta_apply_self]
        exact le_iSup₂_of_le w hw (by rw [sdelta_apply_self])
      · rw [sdelta_apply_of_ne hvy, NonUnitalPrequantale.mul_bot]
        exact bot_le
    · rw [sdelta_apply_of_ne hux, NonUnitalPrequantale.bot_mul]
      exact bot_le
  · refine iSup₂_le fun z hz ↦ ?_
    by_cases hwz : w = z
    · subst hwz
      rw [sdelta_apply_self]
      refine le_iSup₂_of_le x y (le_iSup_of_le hz ?_)
      rw [sdelta_apply_self, sdelta_apply_self]
    · rw [sdelta_apply_of_ne hwz]
      exact bot_le

/-- Convolution of unit point-masses `delta x * delta y = ⨆ z ∈ x ⊙ y, delta z`. -/
theorem delta_mul_delta [Multimagma X] [CompleteLattice Q] [Prequantale Q] (x y : X) :
    (delta x : Conv X Q) * delta y = ⨆ z ∈ mcomp x y, delta z := by
  simp only [← sdelta_one, sdelta_mul_sdelta, mul_one]

end DeltaCalculus

/-! ### 2. Section 4 Prequantale and Quantale Hierarchy on `Conv X Q` -/

section ConvolutionQuantale

variable {X : Type u} {Q : Type v}

/-- Over any multimagma `X` and non-unital prequantale `Q`, `Conv X Q` is a non-unital
prequantale. -/
instance instNonUnitalPrequantale [Multimagma X] [CompleteLattice Q] [NonUnitalPrequantale Q] :
    NonUnitalPrequantale (Conv X Q) where
  mul_sSup_distrib f S := by
    ext x
    simp only [mul_apply, sSup_apply, iSup_apply, NonUnitalPrequantale.mul_iSup_distrib]
    apply le_antisymm
    · exact iSup₂_le fun y z ↦ iSup_le fun hx ↦ iSup₂_le fun g hg ↦
        le_iSup₂_of_le g hg (le_iSup₂_of_le y z (le_iSup_of_le hx le_rfl))
    · exact iSup₂_le fun g hg ↦ iSup₂_le fun y z ↦ iSup_le fun hx ↦
        le_iSup₂_of_le y z (le_iSup_of_le hx (le_iSup₂_of_le g hg le_rfl))
  sSup_mul_distrib S g := by
    ext x
    simp only [mul_apply, sSup_apply, iSup_apply, NonUnitalPrequantale.iSup_mul_distrib]
    apply le_antisymm
    · exact iSup₂_le fun y z ↦ iSup_le fun hx ↦ iSup₂_le fun f hf ↦
        le_iSup₂_of_le f hf (le_iSup₂_of_le y z (le_iSup_of_le hx le_rfl))
    · exact iSup₂_le fun f hf ↦ iSup₂_le fun y z ↦ iSup_le fun hx ↦
        le_iSup₂_of_le y z (le_iSup_of_le hx (le_iSup₂_of_le f hf le_rfl))

/-- Over an $\ell r$-multimagma `X` and unital prequantale `Q`, `Conv X Q` is a `MulOneClass` with
identity `idSet (leftUnits X)`. -/
noncomputable instance instMulOneClass [LRMultimagma X] [CompleteLattice Q] [Prequantale Q] :
    MulOneClass (Conv X Q) where
  one_mul f := by
    ext x
    rw [mul_apply]
    apply le_antisymm
    · refine iSup₂_le fun y z ↦ iSup_le fun hxyz ↦ ?_
      rw [one_apply]
      by_cases hy : y ∈ leftUnits X
      · rcases (mem_mcomp_of_mem_leftUnits hy).mp hxyz with ⟨_, rfl⟩
        rw [propVal_pos hy, one_mul]
      · rw [propVal_neg hy, NonUnitalPrequantale.bot_mul]
        exact bot_le
    · have hlx : leftMap x ∈ leftUnits X := mem_leftUnits_iff.mpr (leftMap_idem x)
      have hx : x ∈ mcomp (leftMap x) x := by
        rw [LRMultimagma.leftMap_mcomp_self]
        exact Set.mem_singleton x
      refine le_iSup₂_of_le (leftMap x) x (le_iSup_of_le hx ?_)
      rw [one_apply, propVal_pos hlx, one_mul]
  mul_one f := by
    ext x
    rw [mul_apply]
    apply le_antisymm
    · refine iSup₂_le fun y z ↦ iSup_le fun hxyz ↦ ?_
      rw [one_apply]
      by_cases hz : z ∈ leftUnits X
      · have hzr : z ∈ rightUnits X := leftUnits_eq_rightUnits (X := X) ▸ hz
        rcases (mem_mcomp_of_mem_rightUnits hzr).mp hxyz with ⟨_, rfl⟩
        rw [propVal_pos hz, mul_one]
      · rw [propVal_neg hz, NonUnitalPrequantale.mul_bot]
        exact bot_le
    · have hrx : rightMap x ∈ leftUnits X := by
        rw [leftUnits_eq_rightUnits]
        exact mem_rightUnits_iff.mpr (rightMap_idem x)
      have hx : x ∈ mcomp x (rightMap x) := by
        rw [LRMultimagma.self_mcomp_rightMap]
        exact Set.mem_singleton x
      refine le_iSup₂_of_le x (rightMap x) (le_iSup_of_le hx ?_)
      rw [one_apply, propVal_pos hrx, mul_one]

/-- Over an $\ell r$-multimagma `X` and prequantale `Q`, `Conv X Q` is a prequantale. -/
noncomputable instance instPrequantale [LRMultimagma X] [CompleteLattice Q] [Prequantale Q] :
    Prequantale (Conv X Q) where
  mul_sSup_distrib := NonUnitalPrequantale.mul_sSup_distrib
  sSup_mul_distrib := NonUnitalPrequantale.sSup_mul_distrib

/-- Over a multisemigroup `X` and quantale `Q`, convolution on `Conv X Q` is associative. -/
instance instSemigroup [Multisemigroup X] [CompleteLattice Q] [Semigroup Q] [IsQuantale Q] :
    Semigroup (Conv X Q) where
  mul_assoc f g h := by
    let _ : NonUnitalPrequantale Q := ⟨IsQuantale.mul_sSup_distrib, IsQuantale.sSup_mul_distrib⟩
    ext x
    apply le_antisymm
    · rw [mul_apply]
      refine iSup₂_le fun u z ↦ iSup_le fun huz ↦ ?_
      rw [mul_apply]
      simp only [NonUnitalPrequantale.iSup_mul_distrib]
      refine iSup₂_le fun a b ↦ iSup_le fun hab ↦ ?_
      have hmem : x ∈ Hyperop.hopRight mcomp (mcomp a b) z :=
        Hyperop.mem_hopRight_iff.mpr ⟨u, hab, huz⟩
      rw [Multisemigroup.mcomp_assoc a b z, Hyperop.mem_hopLeft_iff] at hmem
      rcases hmem with ⟨v, hvb, hxv⟩
      rw [mul_assoc]
      refine (NonUnitalPrequantale.mul_mono_right (f a) ?_).trans
        (le_iSup₂_of_le a v (le_iSup_of_le hxv le_rfl))
      exact le_iSup₂_of_le b z (le_iSup_of_le hvb le_rfl)
    · rw [mul_apply]
      refine iSup₂_le fun a v ↦ iSup_le fun hxv ↦ ?_
      rw [mul_apply]
      simp only [NonUnitalPrequantale.mul_iSup_distrib]
      refine iSup₂_le fun b z ↦ iSup_le fun hvb ↦ ?_
      have hmem : x ∈ Hyperop.hopLeft mcomp a (mcomp b z) :=
        Hyperop.mem_hopLeft_iff.mpr ⟨v, hvb, hxv⟩
      rw [← Multisemigroup.mcomp_assoc a b z, Hyperop.mem_hopRight_iff] at hmem
      rcases hmem with ⟨u, hab, huz⟩
      rw [← mul_assoc]
      refine (NonUnitalPrequantale.mul_mono_left ?_ (h z)).trans
        (le_iSup₂_of_le u z (le_iSup_of_le huz le_rfl))
      exact le_iSup₂_of_le a b (le_iSup_of_le hab le_rfl)

/-- Over a multisemigroup `X` and quantale `Q`, `Conv X Q` satisfies `IsQuantale`. -/
instance instIsQuantale [Multisemigroup X] [CompleteLattice Q] [Semigroup Q] [IsQuantale Q] :
    IsQuantale (Conv X Q) :=
  let _ : NonUnitalPrequantale Q := ⟨IsQuantale.mul_sSup_distrib, IsQuantale.sSup_mul_distrib⟩
  { mul_sSup_distrib := NonUnitalPrequantale.mul_sSup_distrib
    sSup_mul_distrib := NonUnitalPrequantale.sSup_mul_distrib }

/-- Over an $\ell r$-multisemigroup `X` and unital quantale `Q`, `Conv X Q` is a monoid. -/
noncomputable instance instMonoid [LRMultisemigroup X] [CompleteLattice Q] [UnitalQuantale Q] :
    Monoid (Conv X Q) where
  __ := (inferInstance : Semigroup (Conv X Q))
  __ := (inferInstance : MulOneClass (Conv X Q))

/-- Over an $\ell r$-multisemigroup `X` and unital quantale `Q`, `Conv X Q` is a unital quantale. -/
noncomputable instance instUnitalQuantale [LRMultisemigroup X] [CompleteLattice Q]
    [UnitalQuantale Q] : UnitalQuantale (Conv X Q) where
  __ := (inferInstance : Monoid (Conv X Q))
  __ := (inferInstance : IsQuantale (Conv X Q))

end ConvolutionQuantale

end Conv

section BoolIsomorphism

/-- Order isomorphism between the powerset carrier `PowQuantale X` and Boolean-valued functions
`Conv X BoolQuantale`. -/
noncomputable def powQuantaleEquivConvBool {X : Type u} : PowQuantale X ≃o Conv X BoolQuantale where
  toFun A := Conv.idSet A.toSet
  invFun f := PowQuantale.ofSet {x : X | f x = ⊤}
  left_inv A := by
    apply PowQuantale.ext
    ext x
    change Conv.idSet A.toSet x = ⊤ ↔ x ∈ A.toSet
    rw [Conv.idSet_apply]
    by_cases hx : x ∈ A.toSet
    · rw [Conv.propVal_pos hx, BoolQuantale.one_def]
      exact iff_of_true rfl hx
    · rw [Conv.propVal_neg hx]
      exact iff_of_false BoolQuantale.top_ne_bot.symm hx
  right_inv f := by
    apply Conv.ext
    funext x
    change Conv.idSet {x : X | f x = ⊤} x = f x
    rw [Conv.idSet_apply, Set.mem_ofPred_eq]
    rcases BoolQuantale.eq_bot_or_eq_top (f x) with h | h
    · rw [h, Conv.propVal_neg BoolQuantale.top_ne_bot.symm]
    · rw [h, Conv.propVal_pos rfl, BoolQuantale.one_def]
  map_rel_iff' {A B} := by
    change (∀ x, Conv.idSet A.toSet x ≤ Conv.idSet B.toSet x) ↔ A.toSet ⊆ B.toSet
    simp only [Conv.idSet_apply]
    refine forall_congr' fun x ↦ ?_
    by_cases hx : x ∈ A.toSet <;> by_cases hy : x ∈ B.toSet
    · rw [Conv.propVal_pos hx, Conv.propVal_pos hy, BoolQuantale.one_def]
      exact iff_of_true le_rfl (fun _ ↦ hy)
    · rw [Conv.propVal_pos hx, Conv.propVal_neg hy, BoolQuantale.one_def]
      exact iff_of_false (fun h ↦ BoolQuantale.top_ne_bot (le_bot_iff.mp h)) (fun h ↦ hy (h hx))
    · rw [Conv.propVal_neg hx]
      exact iff_of_true bot_le (fun h ↦ False.elim (hx h))
    · rw [Conv.propVal_neg hx]
      exact iff_of_true bot_le (fun h ↦ False.elim (hx h))

@[simp]
lemma powQuantaleEquivConvBool_apply {X : Type u} (A : PowQuantale X) (x : X) :
    powQuantaleEquivConvBool A x = Conv.propVal BoolQuantale (x ∈ A) := by
  change Conv.idSet A.toSet x = Conv.propVal BoolQuantale (x ∈ A)
  rw [Conv.idSet_apply]
  rfl

@[simp]
lemma mem_powQuantaleEquivConvBool_symm {X : Type u} {f : Conv X BoolQuantale} {x : X} :
    x ∈ powQuantaleEquivConvBool.symm f ↔ f x = ⊤ := by
  rfl

/-- `powQuantaleEquivConvBool` commutes with setwise composition and Boolean convolution. -/
@[simp]
theorem powQuantaleEquivConvBool_mul {X : Type u} [Multimagma X] (A B : PowQuantale X) :
    powQuantaleEquivConvBool (A * B) =
      powQuantaleEquivConvBool A * powQuantaleEquivConvBool B := by
  apply Conv.ext
  funext x
  rw [powQuantaleEquivConvBool_apply, Conv.mul_apply]
  by_cases hx : x ∈ A * B
  · rw [Conv.propVal_pos hx, BoolQuantale.one_def]
    have hx' : x ∈ mcompSet A.toSet B.toSet := by
      simpa [← PowQuantale.mem_toSet, PowQuantale.toSet_mul] using hx
    rcases mem_mcompSet_iff.mp hx' with ⟨y, hy, z, hz, hxyz⟩
    symm
    apply top_unique
    refine le_iSup₂_of_le y z (le_iSup_of_le hxyz ?_)
    rw [powQuantaleEquivConvBool_apply, powQuantaleEquivConvBool_apply,
      Conv.propVal_pos (PowQuantale.mem_toSet.mp hy),
      Conv.propVal_pos (PowQuantale.mem_toSet.mp hz), mul_one, BoolQuantale.one_def]
  · rw [Conv.propVal_neg hx]
    apply le_antisymm bot_le
    refine iSup₂_le fun y z ↦ iSup_le fun hxyz ↦ ?_
    by_cases hy : y ∈ A
    · have hz : z ∉ B := fun hzB ↦ hx (by
        rw [← PowQuantale.mem_toSet, PowQuantale.toSet_mul]
        exact mem_mcompSet_iff.mpr ⟨y, hy, z, hzB, hxyz⟩)
      rw [powQuantaleEquivConvBool_apply B z, Conv.propVal_neg hz, NonUnitalPrequantale.mul_bot]
    · rw [powQuantaleEquivConvBool_apply A y, Conv.propVal_neg hy, NonUnitalPrequantale.bot_mul]

/-- Multiplicative equivalence between `PowQuantale X` and `Conv X BoolQuantale` over any
multimagma `X`. -/
noncomputable def powQuantaleMulEquivConvBool {X : Type u} [Multimagma X] :
    PowQuantale X ≃* Conv X BoolQuantale where
  __ := powQuantaleEquivConvBool.toEquiv
  map_mul' := powQuantaleEquivConvBool_mul

/-- `powQuantaleEquivConvBool` preserves the unit over any $\ell r$-multimagma `X`. -/
@[simp]
theorem powQuantaleEquivConvBool_one {X : Type u} [LRMultimagma X] :
    powQuantaleEquivConvBool (1 : PowQuantale X) = 1 := by
  rfl

end BoolIsomorphism

/-! ### 3. Section 7 Modal Convolution Quantales -/

namespace Conv

section ModalDomCodProps

variable {X : Type u} {Q : Type v} [LRMultimagma X] [CompleteLattice Q]

/-- `convDom` vanishes outside `leftUnits X`. -/
theorem convDom_apply_of_not_mem_leftUnits (dom : Q → Q) (f : Conv X Q) {x : X}
    (hx : x ∉ leftUnits X) : convDom leftMap dom f x = ⊥ := by
  rw [convDom_apply]
  refine le_antisymm (iSup₂_le fun y hy ↦ ?_) bot_le
  exact False.elim (hx (mem_leftUnits_iff.mpr (by rw [← hy, leftMap_idem])))

/-- `convCod` vanishes outside `rightUnits X`. -/
theorem convCod_apply_of_not_mem_rightUnits (cod : Q → Q) (f : Conv X Q) {x : X}
    (hx : x ∉ rightUnits X) : convCod rightMap cod f x = ⊥ := by
  rw [convCod_apply]
  refine le_antisymm (iSup₂_le fun y hy ↦ ?_) bot_le
  exact False.elim (hx (mem_rightUnits_iff.mpr (by rw [← hy, rightMap_idem])))

/-- For `f` supported on `leftUnits X` and strict `dom`,
`convDom leftMap dom f (ℓ x) = dom (f (ℓ x))`. -/
theorem convDom_leftMap_of_support_leftUnits {dom : Q → Q} (hbot : dom ⊥ = ⊥) {f : Conv X Q}
    (hf : ∀ x ∉ leftUnits X, f x = ⊥) (x : X) :
    convDom leftMap dom f (leftMap x) = dom (f (leftMap x)) := by
  rw [convDom_apply]
  apply le_antisymm
  · refine iSup₂_le fun y hy ↦ ?_
    by_cases hyu : y ∈ leftUnits X
    · rw [mem_leftUnits_iff.mp hyu] at hy
      rw [hy]
    · rw [hf y hyu, hbot]
      exact bot_le
  · exact le_iSup₂_of_le (leftMap x) (leftMap_idem x) le_rfl

/-- For `f` supported on `leftUnits X` and strict `dom`, `convDom leftMap dom f e = dom (f e)` on
`e ∈ leftUnits X`. -/
theorem convDom_apply_of_mem_leftUnits {dom : Q → Q} (hbot : dom ⊥ = ⊥) {f : Conv X Q}
    (hf : ∀ x ∉ leftUnits X, f x = ⊥) {e : X} (he : e ∈ leftUnits X) :
    convDom leftMap dom f e = dom (f e) := by
  simpa [mem_leftUnits_iff.mp he] using convDom_leftMap_of_support_leftUnits hbot hf e

/-- For `f` supported on `rightUnits X` and strict `cod`,
`convCod rightMap cod f (r x) = cod (f (r x))`. -/
theorem convCod_rightMap_of_support_rightUnits {cod : Q → Q} (hbot : cod ⊥ = ⊥) {f : Conv X Q}
    (hf : ∀ x ∉ rightUnits X, f x = ⊥) (x : X) :
    convCod rightMap cod f (rightMap x) = cod (f (rightMap x)) := by
  rw [convCod_apply]
  apply le_antisymm
  · refine iSup₂_le fun y hy ↦ ?_
    by_cases hyu : y ∈ rightUnits X
    · rw [mem_rightUnits_iff.mp hyu] at hy
      rw [hy]
    · rw [hf y hyu, hbot]
      exact bot_le
  · exact le_iSup₂_of_le (rightMap x) (rightMap_idem x) le_rfl

/-- For `f` supported on `rightUnits X` and strict `cod`, `convCod rightMap cod f e = cod (f e)` on
`e ∈ rightUnits X`. -/
theorem convCod_apply_of_mem_rightUnits {cod : Q → Q} (hbot : cod ⊥ = ⊥) {f : Conv X Q}
    (hf : ∀ x ∉ rightUnits X, f x = ⊥) {e : X} (he : e ∈ rightUnits X) :
    convCod rightMap cod f e = cod (f e) := by
  simpa [mem_rightUnits_iff.mp he] using convCod_rightMap_of_support_rightUnits hbot hf e

end ModalDomCodProps

section ModalConvolutionLifting

variable {X : Type u} {Q : Type v}

/-- Over an $\ell r$-multimagma `X` and modal prequantale `Q`, `Conv X Q` is a modal
prequantale. -/
noncomputable instance instModalPrequantale [LRMultimagma X] [CompleteLattice Q]
    [ModalPrequantale Q] : ModalPrequantale (Conv X Q) where
  dom := convDom leftMap ModalPrequantale.dom
  cod := convCod rightMap ModalPrequantale.cod
  le_dom_mul f y := by
    have hy : y ∈ mcomp (leftMap y) y := by
      rw [LRMultimagma.leftMap_mcomp_self]
      exact Set.mem_singleton y
    refine (ModalPrequantale.le_dom_mul (f y)).trans ?_
    refine (NonUnitalPrequantale.mul_mono_left ?_ (f y)).trans
      (le_iSup₂_of_le (leftMap y) y (le_iSup_of_le hy le_rfl))
    rw [convDom_apply]
    exact le_iSup₂_of_le y rfl le_rfl
  dom_export f g := by
    ext y
    rw [convDom_apply, mul_apply]
    apply le_antisymm
    · refine iSup₂_le fun x hx ↦ ?_
      rw [mul_apply]
      simp only [convDom_apply, NonUnitalPrequantale.iSup_mul_distrib, ModalPrequantale.dom_iSup]
      refine iSup₂_le fun u z ↦ iSup_le fun hxuz ↦ iSup₂_le fun w hw ↦ ?_
      subst hw
      have hy : y ∈ mcomp (leftMap w) (leftMap z) :=
        leftImage_mcomp_leftMap w z ▸ mem_leftImage_iff.mpr ⟨x, hxuz, hx⟩
      rw [ModalPrequantale.dom_export]
      refine le_iSup₂_of_le (leftMap w) (leftMap z) (le_iSup_of_le hy ?_)
      refine le_iSup₂_of_le w rfl ?_
      exact NonUnitalPrequantale.mul_mono_right (ModalPrequantale.dom (f w))
        (le_iSup₂_of_le (f := fun x _ ↦ ModalPrequantale.dom (g x)) z rfl le_rfl)
    · refine iSup₂_le fun a b ↦ iSup_le fun hyab ↦ ?_
      simp only [convDom_apply, NonUnitalPrequantale.iSup_mul_distrib,
        NonUnitalPrequantale.mul_iSup_distrib]
      refine iSup₂_le fun z hz ↦ iSup₂_le fun w hw ↦ ?_
      subst hw hz
      have hy : y ∈ leftImage (mcomp (leftMap w) z) := by
        rwa [leftImage_mcomp_leftMap]
      rcases mem_leftImage_iff.mp hy with ⟨x, hxz, hx⟩
      rw [← ModalPrequantale.dom_export]
      refine le_iSup₂_of_le x hx (ModalPrequantale.dom_mono ?_)
      rw [mul_apply]
      refine le_iSup₂_of_le (leftMap w) z (le_iSup_of_le hxz ?_)
      have h1 : ModalPrequantale.dom (f w) ≤
          convDom leftMap ModalPrequantale.dom f (leftMap w) := by
        rw [convDom_apply]
        exact le_iSup₂_of_le w rfl le_rfl
      exact NonUnitalPrequantale.mul_mono_left h1 (g z)
  dom_le_one f y := by
    rw [convDom_apply, one_apply]
    refine iSup₂_le fun x hx ↦ ?_
    have hy : y ∈ leftUnits X := mem_leftUnits_iff.mpr (by rw [← hx, leftMap_idem])
    rw [propVal_pos hy]
    exact ModalPrequantale.dom_le_one (f x)
  dom_sSup S := by
    ext y
    simp only [convDom_apply, sSup_apply, iSup_apply, ModalPrequantale.dom_iSup]
    apply le_antisymm
    · exact iSup₂_le fun x hx ↦ iSup₂_le fun f hf ↦
        le_iSup₂_of_le f hf (le_iSup₂_of_le x hx le_rfl)
    · exact iSup₂_le fun f hf ↦ iSup₂_le fun x hx ↦
        le_iSup₂_of_le x hx (le_iSup₂_of_le f hf le_rfl)
  le_mul_cod f y := by
    have hy : y ∈ mcomp y (rightMap y) := by
      rw [LRMultimagma.self_mcomp_rightMap]
      exact Set.mem_singleton y
    refine (ModalPrequantale.le_mul_cod (f y)).trans ?_
    refine (NonUnitalPrequantale.mul_mono_right (f y) ?_).trans
      (le_iSup₂_of_le y (rightMap y) (le_iSup_of_le hy le_rfl))
    rw [convCod_apply]
    exact le_iSup₂_of_le y rfl le_rfl
  cod_export f g := by
    ext y
    rw [convCod_apply, mul_apply]
    apply le_antisymm
    · refine iSup₂_le fun x hx ↦ ?_
      rw [mul_apply]
      simp only [convCod_apply, NonUnitalPrequantale.mul_iSup_distrib, ModalPrequantale.cod_iSup]
      refine iSup₂_le fun z u ↦ iSup_le fun hxzu ↦ iSup₂_le fun w hw ↦ ?_
      subst hw
      have hy : y ∈ mcomp (rightMap z) (rightMap w) :=
        rightImage_mcomp_rightMap z w ▸ mem_rightImage_iff.mpr ⟨x, hxzu, hx⟩
      rw [ModalPrequantale.cod_export]
      refine le_iSup₂_of_le (rightMap z) (rightMap w) (le_iSup_of_le hy ?_)
      refine le_iSup₂_of_le w rfl ?_
      exact NonUnitalPrequantale.mul_mono_left
        (le_iSup₂_of_le (f := fun x (_ : rightMap x = rightMap z) ↦ ModalPrequantale.cod (f x))
          z rfl le_rfl)
        (ModalPrequantale.cod (g w))
    · refine iSup₂_le fun a b ↦ iSup_le fun hyab ↦ ?_
      simp only [convCod_apply, NonUnitalPrequantale.iSup_mul_distrib,
        NonUnitalPrequantale.mul_iSup_distrib]
      refine iSup₂_le fun w hw ↦ iSup₂_le fun z hz ↦ ?_
      subst hw hz
      have hy : y ∈ rightImage (mcomp z (rightMap w)) := by
        rwa [rightImage_mcomp_rightMap]
      rcases mem_rightImage_iff.mp hy with ⟨x, hxz, hx⟩
      rw [← ModalPrequantale.cod_export]
      refine le_iSup₂_of_le x hx (ModalPrequantale.cod_mono ?_)
      rw [mul_apply]
      refine le_iSup₂_of_le z (rightMap w) (le_iSup_of_le hxz ?_)
      have h2 : ModalPrequantale.cod (g w) ≤
          convCod rightMap ModalPrequantale.cod g (rightMap w) := by
        rw [convCod_apply]
        exact le_iSup₂_of_le w rfl le_rfl
      exact NonUnitalPrequantale.mul_mono_right (f z) h2
  cod_le_one f y := by
    rw [convCod_apply, one_apply]
    refine iSup₂_le fun x hx ↦ ?_
    have hy : y ∈ leftUnits X := by
      rw [leftUnits_eq_rightUnits]
      exact mem_rightUnits_iff.mpr (by rw [← hx, rightMap_idem])
    rw [propVal_pos hy]
    exact ModalPrequantale.cod_le_one (f x)
  cod_sSup S := by
    ext y
    simp only [convCod_apply, sSup_apply, iSup_apply, ModalPrequantale.cod_iSup]
    apply le_antisymm
    · exact iSup₂_le fun x hx ↦ iSup₂_le fun f hf ↦
        le_iSup₂_of_le f hf (le_iSup₂_of_le x hx le_rfl)
    · exact iSup₂_le fun f hf ↦ iSup₂_le fun x hx ↦
        le_iSup₂_of_le x hx (le_iSup₂_of_le f hf le_rfl)
  dom_cod f := by
    ext y
    simp only [convDom_apply, convCod_apply, ModalPrequantale.dom_iSup, ModalPrequantale.dom_cod]
    apply le_antisymm
    · refine iSup₂_le fun x hx ↦ iSup₂_le fun z hz ↦ ?_
      have hzy : rightMap z = y := by rw [← hx, ← hz, leftMap_rightMap]
      exact le_iSup₂_of_le z hzy le_rfl
    · refine iSup₂_le fun z hz ↦ ?_
      exact le_iSup₂_of_le (rightMap z) (by rw [leftMap_rightMap, hz]) (le_iSup₂_of_le z rfl le_rfl)
  cod_dom f := by
    ext y
    simp only [convDom_apply, convCod_apply, ModalPrequantale.cod_iSup, ModalPrequantale.cod_dom]
    apply le_antisymm
    · refine iSup₂_le fun x hx ↦ iSup₂_le fun z hz ↦ ?_
      have hzy : leftMap z = y := by rw [← hx, ← hz, rightMap_leftMap]
      exact le_iSup₂_of_le z hzy le_rfl
    · refine iSup₂_le fun z hz ↦ ?_
      exact le_iSup₂_of_le (leftMap z) (by rw [rightMap_leftMap, hz]) (le_iSup₂_of_le z rfl le_rfl)

lemma dom_def [LRMultimagma X] [CompleteLattice Q] [ModalPrequantale Q] (f : Conv X Q) :
    ModalPrequantale.dom f = convDom leftMap ModalPrequantale.dom f := by
  rfl

@[simp]
lemma dom_apply [LRMultimagma X] [CompleteLattice Q] [ModalPrequantale Q] (f : Conv X Q) (y : X) :
    ModalPrequantale.dom f y = ⨆ (x : X) (_ : leftMap x = y), ModalPrequantale.dom (f x) := by
  exact convDom_apply leftMap ModalPrequantale.dom f y

lemma cod_def [LRMultimagma X] [CompleteLattice Q] [ModalPrequantale Q] (f : Conv X Q) :
    ModalPrequantale.cod f = convCod rightMap ModalPrequantale.cod f := by
  rfl

@[simp]
lemma cod_apply [LRMultimagma X] [CompleteLattice Q] [ModalPrequantale Q] (f : Conv X Q) (y : X) :
    ModalPrequantale.cod f y = ⨆ (x : X) (_ : rightMap x = y), ModalPrequantale.cod (f x) := by
  exact convCod_apply rightMap ModalPrequantale.cod f y

/-- Over an $\ell r$-multisemigroup `X` and weakly local modal quantale `Q`, `Conv X Q` is a
weakly local modal quantale. -/
noncomputable instance instWeaklyLocalModalQuantale [LRMultisemigroup X] [CompleteLattice Q]
    [WeaklyLocalModalQuantale Q] : WeaklyLocalModalQuantale (Conv X Q) where
  __ := (inferInstance : ModalPrequantale (Conv X Q))
  __ := (inferInstance : UnitalQuantale (Conv X Q))

/-- Over a local $\ell r$-multisemigroup `X` and modal quantale `Q`, `Conv X Q` is a modal
quantale. -/
noncomputable instance instModalQuantale [LocalLRMultisemigroup X] [CompleteLattice Q]
    [ModalQuantale Q] : ModalQuantale (Conv X Q) where
  dom_locality f g := by
    apply le_antisymm ?_ (WeaklyLocalModalQuantale.dom_mul_le f g)
    intro e
    rw [dom_apply]
    refine iSup₂_le fun x hx ↦ ?_
    rw [mul_apply]
    simp only [dom_apply, NonUnitalPrequantale.mul_iSup_distrib, ModalPrequantale.dom_iSup]
    refine iSup₂_le fun y u ↦ iSup_le fun hxyu ↦ iSup₂_le fun z hz ↦ ?_
    subst hz
    have he : e ∈ leftImage (mcomp y z) := by
      rw [locality_left y z]
      exact mem_leftImage_iff.mpr ⟨x, hxyu, hx⟩
    rcases mem_leftImage_iff.mp he with ⟨w, hwyz, hwe⟩
    rw [ModalQuantale.dom_locality]
    exact le_iSup₂_of_le w hwe (ModalPrequantale.dom_mono
      (le_iSup₂_of_le y z (le_iSup_of_le hwyz le_rfl)))
  cod_locality f g := by
    apply le_antisymm ?_ (WeaklyLocalModalQuantale.cod_mul_le f g)
    intro e
    rw [cod_apply]
    refine iSup₂_le fun x hx ↦ ?_
    rw [mul_apply]
    simp only [cod_apply, NonUnitalPrequantale.iSup_mul_distrib, ModalPrequantale.cod_iSup]
    refine iSup₂_le fun u z ↦ iSup_le fun hxuz ↦ iSup₂_le fun y hy ↦ ?_
    subst hy
    have he : e ∈ rightImage (mcomp y z) := by
      rw [locality_right y z]
      exact mem_rightImage_iff.mpr ⟨x, hxuz, hx⟩
    rcases mem_rightImage_iff.mp he with ⟨w, hwyz, hwe⟩
    rw [ModalQuantale.cod_locality]
    exact le_iSup₂_of_le w hwe (ModalPrequantale.cod_mono
      (le_iSup₂_of_le y z (le_iSup_of_le hwyz le_rfl)))

/-- Domain elements of `Conv X Q` are the functions vanishing outside `leftUnits X` whose values on
`leftUnits X` lie in `domElements Q`. -/
theorem mem_domElements_iff [LRMultimagma X] [CompleteLattice Q] [ModalPrequantale Q]
    {f : Conv X Q} :
    f ∈ domElements (Conv X Q) ↔
      (∀ x ∉ leftUnits X, f x = ⊥) ∧ ∀ e ∈ leftUnits X, f e ∈ domElements Q := by
  rw [Papers.arxiv_2105_00188.mem_domElements_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hout, hin⟩ ↦ ?_⟩
  · have hout : ∀ x ∉ leftUnits X, f x = ⊥ := fun x hx ↦ by
      rw [← h, dom_def]
      exact convDom_apply_of_not_mem_leftUnits ModalPrequantale.dom f hx
    refine ⟨hout, fun e he ↦ Papers.arxiv_2105_00188.mem_domElements_iff.mpr ?_⟩
    have heq := convDom_apply_of_mem_leftUnits ModalPrequantale.dom_bot hout he
    rw [← dom_def, h] at heq
    exact heq.symm
  · ext x
    by_cases hx : x ∈ leftUnits X
    · rw [dom_def, convDom_apply_of_mem_leftUnits ModalPrequantale.dom_bot hout hx]
      exact Papers.arxiv_2105_00188.mem_domElements_iff.mp (hin x hx)
    · rw [dom_def, convDom_apply_of_not_mem_leftUnits ModalPrequantale.dom f hx, hout x hx]

/-- Codomain elements of `Conv X Q` are the functions vanishing outside `rightUnits X` whose values
on `rightUnits X` lie in `codElements Q`. -/
theorem mem_codElements_iff [LRMultimagma X] [CompleteLattice Q] [ModalPrequantale Q]
    {f : Conv X Q} :
    f ∈ codElements (Conv X Q) ↔
      (∀ x ∉ rightUnits X, f x = ⊥) ∧ ∀ e ∈ rightUnits X, f e ∈ codElements Q := by
  rw [← domElements_eq_codElements, Conv.mem_domElements_iff, leftUnits_eq_rightUnits]
  simp only [domElements_eq_codElements]

end ModalConvolutionLifting

end Conv

section TrivialModalAndBoolDom

/-- `powQuantaleEquivConvBool` intertwines `PowQuantale.powDom` with `ModalPrequantale.dom`. -/
@[simp]
theorem powQuantaleEquivConvBool_powDom {X : Type u} [LRMultimagma X] (A : PowQuantale X) :
    powQuantaleEquivConvBool (PowQuantale.powDom A) =
      ModalPrequantale.dom (powQuantaleEquivConvBool A) := by
  apply Conv.ext
  funext y
  rw [powQuantaleEquivConvBool_apply, Conv.dom_apply]
  by_cases hy : y ∈ PowQuantale.powDom A
  · rw [Conv.propVal_pos hy, BoolQuantale.one_def]
    have hy' : y ∈ leftImage A.toSet := by
      simpa [← PowQuantale.mem_toSet, PowQuantale.toSet_powDom] using hy
    rcases mem_leftImage_iff.mp hy' with ⟨x, hx, hxy⟩
    symm
    apply top_unique
    refine le_iSup₂_of_le x hxy ?_
    rw [powQuantaleEquivConvBool_apply, Conv.propVal_pos (PowQuantale.mem_toSet.mp hx),
      BoolQuantale.dom_apply, BoolQuantale.one_def]
  · rw [Conv.propVal_neg hy]
    apply le_antisymm bot_le
    refine iSup₂_le fun x hxy ↦ ?_
    have hx : x ∉ A := fun hxA ↦ hy (by
      rw [← PowQuantale.mem_toSet, PowQuantale.toSet_powDom]
      exact mem_leftImage_iff.mpr ⟨x, hxA, hxy⟩)
    rw [powQuantaleEquivConvBool_apply, Conv.propVal_neg hx, BoolQuantale.dom_apply]

/-- `powQuantaleEquivConvBool` intertwines `PowQuantale.powCod` with `ModalPrequantale.cod`. -/
@[simp]
theorem powQuantaleEquivConvBool_powCod {X : Type u} [LRMultimagma X] (A : PowQuantale X) :
    powQuantaleEquivConvBool (PowQuantale.powCod A) =
      ModalPrequantale.cod (powQuantaleEquivConvBool A) := by
  apply Conv.ext
  funext y
  rw [powQuantaleEquivConvBool_apply, Conv.cod_apply]
  by_cases hy : y ∈ PowQuantale.powCod A
  · rw [Conv.propVal_pos hy, BoolQuantale.one_def]
    have hy' : y ∈ rightImage A.toSet := by
      simpa [← PowQuantale.mem_toSet, PowQuantale.toSet_powCod] using hy
    rcases mem_rightImage_iff.mp hy' with ⟨x, hx, hxy⟩
    symm
    apply top_unique
    refine le_iSup₂_of_le x hxy ?_
    rw [powQuantaleEquivConvBool_apply, Conv.propVal_pos (PowQuantale.mem_toSet.mp hx),
      BoolQuantale.cod_apply, BoolQuantale.one_def]
  · rw [Conv.propVal_neg hy]
    apply le_antisymm bot_le
    refine iSup₂_le fun x hxy ↦ ?_
    have hx : x ∉ A := fun hxA ↦ hy (by
      rw [← PowQuantale.mem_toSet, PowQuantale.toSet_powCod]
      exact mem_rightImage_iff.mpr ⟨x, hxA, hxy⟩)
    rw [powQuantaleEquivConvBool_apply, Conv.propVal_neg hx, BoolQuantale.cod_apply]

/-- Trivial modal operator mapping `⊥` to `⊥` and every nonzero element to `1`. -/
noncomputable def trivialModalDom {Q : Type u} [Bot Q] [One Q] (a : Q) : Q :=
  have := Classical.propDecidable (a = ⊥)
  if a = ⊥ then ⊥ else 1

@[simp]
lemma trivialModalDom_bot {Q : Type u} [Bot Q] [One Q] : trivialModalDom (⊥ : Q) = ⊥ := by
  simp [trivialModalDom]

lemma trivialModalDom_of_ne_bot {Q : Type u} [Bot Q] [One Q] {a : Q} (ha : a ≠ ⊥) :
    trivialModalDom a = 1 := by
  simp [trivialModalDom, ha]

/-- Any unital quantale `Q` without zero divisors (`a * b = ⊥ → a = ⊥ ∨ b = ⊥`) carries a canonical
modal quantale structure with `dom = cod = trivialModalDom`. -/
@[instance_reducible]
noncomputable def trivialModalQuantaleOfNoZeroDivisors {Q : Type u} [CompleteLattice Q]
    [UnitalQuantale Q] (hno_zd : ∀ a b : Q, a * b = ⊥ → a = ⊥ ∨ b = ⊥) : ModalQuantale Q where
  dom := trivialModalDom
  cod := trivialModalDom
  le_dom_mul a := by
    by_cases ha : a = ⊥
    · subst ha
      simp
    · rw [trivialModalDom_of_ne_bot ha, one_mul]
  dom_export a b := by
    by_cases ha : a = ⊥
    · subst ha
      simp
    · rw [trivialModalDom_of_ne_bot ha, one_mul, one_mul]
  dom_le_one a := by
    by_cases ha : a = ⊥
    · subst ha
      simp
    · rw [trivialModalDom_of_ne_bot ha]
  dom_sSup s := by
    by_cases hs : sSup s = ⊥
    · rw [hs, trivialModalDom_bot]
      refine le_antisymm bot_le (iSup₂_le fun a ha ↦ ?_)
      have ha0 : a = ⊥ := le_bot_iff.mp (hs ▸ le_sSup ha)
      rw [ha0, trivialModalDom_bot]
    · rw [trivialModalDom_of_ne_bot hs]
      have hex : ∃ a ∈ s, a ≠ ⊥ := by
        by_contra! hall
        exact hs (le_bot_iff.mp (sSup_le fun a ha ↦ (hall a ha).le))
      rcases hex with ⟨a₀, ha₀, hne⟩
      refine le_antisymm ?_ (iSup₂_le fun a _ ↦ ?_)
      · exact le_iSup₂_of_le a₀ ha₀ (by rw [trivialModalDom_of_ne_bot hne])
      · by_cases ha : a = ⊥
        · rw [ha, trivialModalDom_bot]
          exact bot_le
        · rw [trivialModalDom_of_ne_bot ha]
  le_mul_cod a := by
    by_cases ha : a = ⊥
    · subst ha
      simp
    · rw [trivialModalDom_of_ne_bot ha, mul_one]
  cod_export a b := by
    by_cases hb : b = ⊥
    · subst hb
      simp
    · rw [trivialModalDom_of_ne_bot hb, mul_one, mul_one]
  cod_le_one a := by
    by_cases ha : a = ⊥
    · subst ha
      simp
    · rw [trivialModalDom_of_ne_bot ha]
  cod_sSup s := by
    by_cases hs : sSup s = ⊥
    · rw [hs, trivialModalDom_bot]
      refine le_antisymm bot_le (iSup₂_le fun a ha ↦ ?_)
      have ha0 : a = ⊥ := le_bot_iff.mp (hs ▸ le_sSup ha)
      rw [ha0, trivialModalDom_bot]
    · rw [trivialModalDom_of_ne_bot hs]
      have hex : ∃ a ∈ s, a ≠ ⊥ := by
        by_contra! hall
        exact hs (le_bot_iff.mp (sSup_le fun a ha ↦ (hall a ha).le))
      rcases hex with ⟨a₀, ha₀, hne⟩
      refine le_antisymm ?_ (iSup₂_le fun a _ ↦ ?_)
      · exact le_iSup₂_of_le a₀ ha₀ (by rw [trivialModalDom_of_ne_bot hne])
      · by_cases ha : a = ⊥
        · rw [ha, trivialModalDom_bot]
          exact bot_le
        · rw [trivialModalDom_of_ne_bot ha]
  dom_cod a := by
    by_cases ha : a = ⊥
    · subst ha
      simp
    · rw [trivialModalDom_of_ne_bot ha]
      by_cases h1 : (1 : Q) = ⊥
      · rw [h1, trivialModalDom_bot]
      · rw [trivialModalDom_of_ne_bot h1]
  cod_dom a := by
    by_cases ha : a = ⊥
    · subst ha
      simp
    · rw [trivialModalDom_of_ne_bot ha]
      by_cases h1 : (1 : Q) = ⊥
      · rw [h1, trivialModalDom_bot]
      · rw [trivialModalDom_of_ne_bot h1]
  dom_locality a b := by
    by_cases hb : b = ⊥
    · subst hb
      simp
    · rw [trivialModalDom_of_ne_bot hb, mul_one]
      by_cases ha : a = ⊥
      · subst ha
        simp
      · have hab : a * b ≠ ⊥ := fun h ↦ (hno_zd a b h).elim ha hb
        rw [trivialModalDom_of_ne_bot ha, trivialModalDom_of_ne_bot hab]
  cod_locality a b := by
    by_cases ha : a = ⊥
    · subst ha
      simp
    · rw [trivialModalDom_of_ne_bot ha, one_mul]
      by_cases hb : b = ⊥
      · subst hb
        simp
      · have hab : a * b ≠ ⊥ := fun h ↦ (hno_zd a b h).elim ha hb
        rw [trivialModalDom_of_ne_bot hb, trivialModalDom_of_ne_bot hab]

end TrivialModalAndBoolDom

end Papers.arxiv_2105_00188
