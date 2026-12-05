module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johnsen, Georg
   Struth, Krzysztof Ziemiański, "lr-Multisemigroups and Modal Convolution Algebras",
   arXiv:2105.00188 (v1), https://arxiv.org/abs/2105.00188. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00188.Convolution
public import Papers.arxiv_2105_00188.LRMultisemigroup
public import Papers.arxiv_2105_00188.ModalQuantale
public import Papers.arxiv_2105_00188.PowersetQuantale

/-!
# Correspondence Theory Between $\ell r$-Multisemigroups, $Q$, and $Q^X$

Formalizes the correspondence triangle of Section 8 of Uli Fahrenberg, Christian Johnsen, Georg
Struth, and Krzysztof Ziemiański, *$\ell r$-Multisemigroups and Modal Convolution Algebras*
(`arXiv:2105.00188v1`), under standard Lean axioms:

- **Unit correspondences (`P:lr-correspondence2`)**: `unitalMultimagmaOfConvUnit`,
  `convUnit_eq_on_leftUnits`, `exists_one_of_convUnit`, `prequantaleOfConvUnit`.
- **Auxiliary $\delta$-calculus (`P:lr-correspondence-aux`)**: `Conv.convDom_sdelta_of_bot`,
  `Conv.convCod_sdelta_of_bot`, `Conv.sdelta_mul_sdelta_eq_iSup_sdelta`,
  `lrCorrespondenceAux_dom`, `lrCorrespondenceAux_cod`.
- **Associativity & locality (`P:assoc-correspondence`, `P:lr-correspondence2-thm`)**:
  `multisemigroupOfConvAssoc`, `multimonoidOfConvQuantale`, `lrMultisemigroupOfConvQuantale`,
  `lrMultisemigroupOfUnitalQuantaleConv`, `isLRLocal_of_modalQuantaleConv`,
  `localLRMultisemigroupOfModalQuantaleConv`, `localLRMultisemigroupOfModalQuantale`.
- **Value-algebra correspondences (`T:correspondence-X+QX->Q`)**: `conv_one_ne_bot_imp`,
  `modalPrequantaleOfConv`, `weaklyLocalModalQuantaleOfConv`, `modalQuantaleOfConv`.
- **Non-degenerate joint-hypothesis witnesses**:
  `correspondences_pairGroupoid_nondegenerate_witness`,
  `correspondences_modal_recovery_witness`.

## Source correspondence & errata

- `chantale.tex` (`arXiv:2105.00188v1`, Section 8, lines 1864–2104).
- `\ref{P:lr-correspondence2}`(1) (lines 1880–1881) yields a `UnitalMultimagma` rather than an
  `LRMultimagma` (`Errata.lean`: `threeUnitMagma_no_lrMultimagma`).
- `\ref{P:lr-correspondence-aux}` (lines 1923–1986) requires `dom ⊥ = ⊥`, `cod ⊥ = ⊥`,
  `ℓ (ℓ x) = ℓ x`, and `r (r x) = r x`; line 1959's $\delta_z$ matches
  line 1933's $\delta_{\ell(z)}$.
-/

public section

namespace Papers.arxiv_2105_00188

open Multimagma (mcomp)
open LRMultimagma (leftMap rightMap)

universe u v

/-! ### 1. Iverson-Bracket and Point-Mass Delta Helpers -/

section DeltaHelpers

variable {X : Type u} {Q : Type v}

private lemma one_le_biSup_propVal_iff [CompleteLattice Q] [One Q] (h1 : (1 : Q) ≠ ⊥)
    {ι : Type*} (S : Set ι) (P : ι → Prop) :
    (1 : Q) ≤ (⨆ i ∈ S, Conv.propVal Q (P i)) ↔ ∃ i ∈ S, P i := by
  refine ⟨fun hle ↦ ?_, fun ⟨i, hi, hp⟩ ↦ le_iSup₂_of_le i hi (Conv.propVal_pos hp).ge⟩
  by_contra! hnone
  exact h1 (le_bot_iff.mp (hle.trans (iSup₂_le fun i hi ↦ (Conv.propVal_neg (hnone i hi)).le)))

private lemma biSup_sdelta_apply_of_mem [CompleteLattice Q] {S : Set X} {c : Q} {w : X}
    (hw : w ∈ S) : (⨆ z ∈ S, Conv.sdelta z c) w = c := by
  simp only [Conv.iSup_apply]
  refine le_antisymm (iSup₂_le fun z _ ↦ ?_) (le_iSup₂_of_le w hw (by rw [Conv.sdelta_apply_self]))
  if hwz : w = z then subst hwz; rw [Conv.sdelta_apply_self]
  else rw [Conv.sdelta_apply_of_ne hwz]; exact bot_le

private lemma biSup_sdelta_apply_of_notMem [CompleteLattice Q] {S : Set X} {c : Q} {w : X}
    (hw : w ∉ S) : (⨆ z ∈ S, Conv.sdelta z c) w = ⊥ := by
  simp only [Conv.iSup_apply]
  exact le_antisymm
    (iSup₂_le fun z hz ↦ by rw [Conv.sdelta_apply_of_ne (fun (h : w = z) ↦ hw (h ▸ hz))]) bot_le

private lemma biSup_sdelta_eq_iSup_map_propVal [CompleteLattice Q] [Prequantale Q]
    {f : X → X} (hf : ∀ x, f (f x) = f x) (S : Set X) (c : Q) :
    (⨆ z ∈ f '' S, Conv.sdelta z c) =
      ⨆ z : X, Conv.sdelta (f z) (c * Conv.propVal Q (z ∈ f '' S)) := by
  ext w; by_cases hw : w ∈ f '' S
  · rw [biSup_sdelta_apply_of_mem hw, Conv.iSup_apply]; rcases hw with ⟨u, hu, rfl⟩
    refine le_antisymm (le_iSup_of_le (f u) ?_) (iSup_le fun z ↦ ?_)
    · rw [hf u, Conv.sdelta_apply_self, Conv.propVal_pos ⟨u, hu, rfl⟩, mul_one]
    · if hfz : f u = f z then
        rw [hfz, Conv.sdelta_apply_self]
        if hz : z ∈ f '' S then rw [Conv.propVal_pos hz, mul_one]
        else rw [Conv.propVal_neg hz, NonUnitalPrequantale.mul_bot]; exact bot_le
      else rw [Conv.sdelta_apply_of_ne hfz]; exact bot_le
  · rw [biSup_sdelta_apply_of_notMem hw, Conv.iSup_apply]
    refine le_antisymm bot_le (iSup_le fun z ↦ ?_)
    if hwf : w = f z then
      have hznot : z ∉ f '' S := fun ⟨u, hu, hfu⟩ ↦ hw ⟨u, hu, by rw [← hf u, hfu, ← hwf]⟩
      rw [hwf, Conv.sdelta_apply_self, Conv.propVal_neg hznot, NonUnitalPrequantale.mul_bot]
    else rw [Conv.sdelta_apply_of_ne hwf]

private lemma biSup_sdelta_eq_iSup_propVal [CompleteLattice Q] [Prequantale Q]
    (S : Set X) (c : Q) :
    (⨆ z ∈ S, Conv.sdelta z c) = ⨆ z : X, Conv.sdelta z (c * Conv.propVal Q (z ∈ S)) := by
  simpa using biSup_sdelta_eq_iSup_map_propVal (f := id) (fun _ ↦ rfl) S c

namespace Conv

private lemma convCod_eq_convDom [CompleteLattice Q] (r : X → X) (cod : Q → Q) (f : Conv X Q) :
    convCod r cod f = convDom r cod f := by ext y; rw [convCod_apply, convDom_apply]

/-- Under `dom ⊥ = ⊥`, `convDom ℓ dom` maps `sdelta x a` to `sdelta (ℓ x) (dom a)`. -/
theorem convDom_sdelta_of_bot [CompleteLattice Q] {ℓ : X → X} {dom : Q → Q}
    (hdom_bot : dom ⊥ = ⊥) (x : X) (a : Q) :
    convDom ℓ dom (sdelta x a) = sdelta (ℓ x) (dom a) := by
  ext y; rw [convDom_apply]; by_cases hy : y = ℓ x
  · subst hy; rw [sdelta_apply_self]
    refine le_antisymm (iSup₂_le fun u _ ↦ ?_) (le_iSup₂_of_le x rfl (by rw [sdelta_apply_self]))
    if hux : u = x then subst hux; rw [sdelta_apply_self]
    else rw [sdelta_apply_of_ne hux, hdom_bot]; exact bot_le
  · rw [sdelta_apply_of_ne hy]
    exact le_antisymm (iSup₂_le fun u hu ↦ by
      rw [sdelta_apply_of_ne (fun (h : u = x) ↦ hy (by rw [← hu, h])), hdom_bot]) bot_le

/-- Under `cod ⊥ = ⊥`, `convCod r cod` maps `sdelta x a` to `sdelta (r x) (cod a)`. -/
theorem convCod_sdelta_of_bot [CompleteLattice Q] {r : X → X} {cod : Q → Q}
    (hcod_bot : cod ⊥ = ⊥) (x : X) (a : Q) :
    convCod r cod (sdelta x a) = sdelta (r x) (cod a) := by
  rw [convCod_eq_convDom, convDom_sdelta_of_bot hcod_bot]

/-- Iverson-bracket expansion of `sdelta x a * sdelta y b` in a prequantale. -/
theorem sdelta_mul_sdelta_eq_iSup_sdelta [Multimagma X] [CompleteLattice Q] [Prequantale Q]
    (x y : X) (a b : Q) :
    sdelta x a * sdelta y b = ⨆ z : X, sdelta z (a * b * propVal Q (z ∈ mcomp x y)) := by
  rw [sdelta_mul_sdelta, biSup_sdelta_eq_iSup_propVal]

private theorem convDom_biSup_sdelta [CompleteLattice Q] {ℓ : X → X} {dom : Q → Q}
    (hdom_bot : dom ⊥ = ⊥) (S : Set X) (c : Q) :
    convDom ℓ dom (⨆ z ∈ S, sdelta z c) = ⨆ z ∈ ℓ '' S, sdelta z (dom c) := by
  ext w; rw [convDom_apply]; by_cases hw : w ∈ ℓ '' S
  · rw [biSup_sdelta_apply_of_mem hw]; rcases hw with ⟨u, hu, rfl⟩
    refine le_antisymm (iSup₂_le fun v _ ↦ ?_)
      (le_iSup₂_of_le u rfl (by rw [biSup_sdelta_apply_of_mem hu]))
    if hv : v ∈ S then rw [biSup_sdelta_apply_of_mem hv]
    else rw [biSup_sdelta_apply_of_notMem hv, hdom_bot]; exact bot_le
  · rw [biSup_sdelta_apply_of_notMem hw]
    exact le_antisymm (iSup₂_le fun v hv ↦ by
      rw [biSup_sdelta_apply_of_notMem fun hvs ↦ hw ⟨v, hvs, hv⟩, hdom_bot]) bot_le

end Conv

end DeltaHelpers

/-! ### 2. Unit Correspondences (Proposition `P:lr-correspondence2`) -/

section UnitCorrespondences

variable {X : Type u} {Q : Type v}

private lemma mul_sdelta_eq_iSup_mul [Multimagma X] [CompleteLattice Q] [Prequantale Q]
    (u : Conv X Q) (x : X) (a : Q) (z : X) :
    (u * Conv.sdelta x a) z = ⨆ (y : X) (_ : z ∈ mcomp y x), u y * a := by
  rw [Conv.mul_apply]
  refine le_antisymm (iSup₂_le fun y w ↦ iSup_le fun hzw ↦ ?_)
    (iSup₂_le fun y hzx ↦ le_iSup₂_of_le y x (le_iSup_of_le hzx (by rw [Conv.sdelta_apply_self])))
  if hwx : w = x then subst hwx; rw [Conv.sdelta_apply_self]; exact le_iSup₂_of_le y hzw le_rfl
  else rw [Conv.sdelta_apply_of_ne hwx, NonUnitalPrequantale.mul_bot]; exact bot_le

private lemma sdelta_mul_eq_iSup_mul [Multimagma X] [CompleteLattice Q] [Prequantale Q]
    (u : Conv X Q) (x : X) (a : Q) (z : X) :
    (Conv.sdelta x a * u) z = ⨆ (w : X) (_ : z ∈ mcomp x w), a * u w := by
  rw [Conv.mul_apply]
  refine le_antisymm (iSup₂_le fun y w ↦ iSup_le fun hzw ↦ ?_)
    (iSup₂_le fun w hzw ↦ le_iSup₂_of_le x w (le_iSup_of_le hzw (by rw [Conv.sdelta_apply_self])))
  if hyx : y = x then subst hyx; rw [Conv.sdelta_apply_self]; exact le_iSup₂_of_le w hzw le_rfl
  else rw [Conv.sdelta_apply_of_ne hyx, NonUnitalPrequantale.bot_mul]; exact bot_le

/-- From a two-sided convolution unit `u : Conv X Q` over a multimagma `X` and a nontrivial
prequantale `Q` (`1 ≠ ⊥`), construct a `UnitalMultimagma X` structure extending `Multimagma X`
with `units := {e : X | u e ≠ ⊥}`. -/
@[instance_reducible]
def unitalMultimagmaOfConvUnit [Multimagma X] [CompleteLattice Q] [Prequantale Q]
    (h1 : (1 : Q) ≠ ⊥) (u : Conv X Q) (huL : ∀ f : Conv X Q, u * f = f)
    (huR : ∀ f : Conv X Q, f * u = f) : UnitalMultimagma X where
  units := {e : X | u e ≠ ⊥}
  units_mcompLeft x := Set.ext fun z ↦ by
    rw [mem_mcompRight_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨e, he, hze⟩ ↦ by_contra fun hzx ↦ he (le_bot_iff.mp ?_), fun hzx ↦ ?_⟩
    · have heq := congrArg (fun f : Conv X Q ↦ f z) (huL (Conv.delta x))
      rw [← Conv.sdelta_one, Conv.sdelta_apply_of_ne hzx, mul_sdelta_eq_iSup_mul] at heq
      simpa only [mul_one] using (le_iSup₂_of_le e hze le_rfl).trans_eq heq
    · subst hzx; by_contra! hno
      have heq := congrArg (fun f : Conv X Q ↦ f z) (huL (Conv.delta z))
      rw [← Conv.sdelta_one, Conv.sdelta_apply_self, mul_sdelta_eq_iSup_mul] at heq
      exact h1 (heq.symm.trans (le_bot_iff.mp (iSup₂_le fun y hy ↦ by
        rw [(by_contra fun h ↦ hno y h hy : u y = ⊥), NonUnitalPrequantale.bot_mul])))
  mcompLeft_units x := Set.ext fun z ↦ by
    rw [mem_mcompLeft_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨e, he, hze⟩ ↦ by_contra fun hzx ↦ he (le_bot_iff.mp ?_), fun hzx ↦ ?_⟩
    · have heq := congrArg (fun f : Conv X Q ↦ f z) (huR (Conv.delta x))
      rw [← Conv.sdelta_one, Conv.sdelta_apply_of_ne hzx, sdelta_mul_eq_iSup_mul] at heq
      simpa only [one_mul] using (le_iSup₂_of_le e hze le_rfl).trans_eq heq
    · subst hzx; by_contra! hno
      have heq := congrArg (fun f : Conv X Q ↦ f z) (huR (Conv.delta z))
      rw [← Conv.sdelta_one, Conv.sdelta_apply_self, sdelta_mul_eq_iSup_mul] at heq
      exact h1 (heq.symm.trans (le_bot_iff.mp (iSup₂_le fun w hw ↦ by
        rw [(by_contra fun h ↦ hno w h hw : u w = ⊥), NonUnitalPrequantale.mul_bot])))

@[simp]
theorem unitalMultimagmaOfConvUnit_units [Multimagma X] [CompleteLattice Q] [Prequantale Q]
    (h1 : (1 : Q) ≠ ⊥) (u : Conv X Q) (huL : ∀ f : Conv X Q, u * f = f)
    (huR : ∀ f : Conv X Q, f * u = f) :
    @UnitalMultimagma.units X (unitalMultimagmaOfConvUnit h1 u huL huR) = {e : X | u e ≠ ⊥} := by
  rfl

private lemma convUnit_mul_eq_bot_of_not_mem_leftUnits [LRMultimagma X] [CompleteLattice Q]
    [NonUnitalPrequantale Q] (u : Conv X Q) (huL : ∀ f : Conv X Q, u * f = f)
    {y : X} (hy : y ∉ leftUnits X) (a : Q) : u y * a = ⊥ := by
  have hne : y ≠ rightMap y :=
    fun h ↦ hy (mem_leftUnits_iff.mpr (leftMap_eq_self_iff_rightMap_eq_self.mpr h.symm))
  have heq := congrArg (fun f : Conv X Q ↦ f y) (huL (Conv.sdelta (rightMap y) a))
  rw [Conv.sdelta_apply_of_ne hne, Conv.mul_apply] at heq
  exact le_bot_iff.mp ((le_iSup₂_of_le y (rightMap y) (le_iSup_of_le
    (LRMultimagma.self_mcomp_rightMap y ▸ Set.mem_singleton y)
    (by rw [Conv.sdelta_apply_self]))).trans heq.le)

private lemma mul_convUnit_eq_bot_of_not_mem_rightUnits [LRMultimagma X] [CompleteLattice Q]
    [NonUnitalPrequantale Q] (u : Conv X Q) (huR : ∀ f : Conv X Q, f * u = f)
    {y : X} (hy : y ∉ rightUnits X) (a : Q) : a * u y = ⊥ := by
  have hne : y ≠ leftMap y :=
    fun h ↦ hy (mem_rightUnits_iff.mpr (leftMap_eq_self_iff_rightMap_eq_self.mp h.symm))
  have heq := congrArg (fun f : Conv X Q ↦ f y) (huR (Conv.sdelta (leftMap y) a))
  rw [Conv.sdelta_apply_of_ne hne, Conv.mul_apply] at heq
  exact le_bot_iff.mp ((le_iSup₂_of_le (leftMap y) y (le_iSup_of_le
    (LRMultimagma.leftMap_mcomp_self y ▸ Set.mem_singleton y)
    (by rw [Conv.sdelta_apply_self]))).trans heq.le)

/-- Left unit multiplication identity `u (leftMap x) * a = a` for a two-sided convolution unit
over an $\ell r$-multimagma `X` and non-unital prequantale `Q`. -/
theorem convUnit_leftMap_mul [LRMultimagma X] [CompleteLattice Q] [NonUnitalPrequantale Q]
    (u : Conv X Q) (huL : ∀ f : Conv X Q, u * f = f) (x : X) (a : Q) :
    u (leftMap x) * a = a := by
  have heq := congrArg (fun f : Conv X Q ↦ f x) (huL (Conv.sdelta x a))
  rw [Conv.sdelta_apply_self, Conv.mul_apply] at heq
  refine le_antisymm ((le_iSup₂_of_le (leftMap x) x (le_iSup_of_le
    (LRMultimagma.leftMap_mcomp_self x ▸ Set.mem_singleton x)
    (by rw [Conv.sdelta_apply_self]))).trans heq.le)
    (heq.symm.le.trans (iSup₂_le fun y w ↦ iSup_le fun hxw ↦ ?_))
  if hwx : w = x then
    subst hwx; by_cases hy : y ∈ leftUnits X
    · rcases (mem_mcomp_of_mem_leftUnits hy).mp hxw with ⟨rfl, _⟩; rw [Conv.sdelta_apply_self]
    · rw [Conv.sdelta_apply_self, convUnit_mul_eq_bot_of_not_mem_leftUnits u huL hy a]; exact bot_le
  else rw [Conv.sdelta_apply_of_ne hwx, NonUnitalPrequantale.mul_bot]; exact bot_le

/-- Right unit multiplication identity `a * u (rightMap x) = a` for a two-sided convolution unit
over an $\ell r$-multimagma `X` and non-unital prequantale `Q`. -/
theorem mul_convUnit_rightMap [LRMultimagma X] [CompleteLattice Q] [NonUnitalPrequantale Q]
    (u : Conv X Q) (huR : ∀ f : Conv X Q, f * u = f) (x : X) (a : Q) :
    a * u (rightMap x) = a := by
  have heq := congrArg (fun f : Conv X Q ↦ f x) (huR (Conv.sdelta x a))
  rw [Conv.sdelta_apply_self, Conv.mul_apply] at heq
  refine le_antisymm ((le_iSup₂_of_le x (rightMap x) (le_iSup_of_le
    (LRMultimagma.self_mcomp_rightMap x ▸ Set.mem_singleton x)
    (by rw [Conv.sdelta_apply_self]))).trans heq.le)
    (heq.symm.le.trans (iSup₂_le fun y w ↦ iSup_le fun hxw ↦ ?_))
  if hyx : y = x then
    subst hyx; by_cases hw : w ∈ rightUnits X
    · rcases (mem_mcomp_of_mem_rightUnits hw).mp hxw with ⟨rfl, _⟩; rw [Conv.sdelta_apply_self]
    · rw [Conv.sdelta_apply_self, mul_convUnit_eq_bot_of_not_mem_rightUnits u huR hw a]
      exact bot_le
  else rw [Conv.sdelta_apply_of_ne hyx, NonUnitalPrequantale.bot_mul]; exact bot_le

/-- A two-sided convolution unit `u : Conv X Q` over an $\ell r$-multimagma `X` and non-unital
prequantale `Q` takes a single constant value on all unit elements `e ∈ leftUnits X`. -/
theorem convUnit_eq_on_leftUnits [LRMultimagma X] [CompleteLattice Q] [NonUnitalPrequantale Q]
    (u : Conv X Q) (huL : ∀ f : Conv X Q, u * f = f) (huR : ∀ f : Conv X Q, f * u = f)
    {e₁ e₂ : X} (he₁ : e₁ ∈ leftUnits X) (he₂ : e₂ ∈ leftUnits X) : u e₁ = u e₂ := by
  have h1 := convUnit_leftMap_mul u huL e₁ (u e₂); rw [mem_leftUnits_iff.mp he₁] at h1
  have h2 := mul_convUnit_rightMap u huR e₂ (u e₁)
  rw [mem_rightUnits_iff.mp (leftUnits_eq_rightUnits (X := X) ▸ he₂)] at h2
  exact h2.symm.trans h1

/-- If `Conv X Q` has a two-sided unit `u` over a nonempty $\ell r$-multimagma `X` and
non-unital prequantale `Q`, then `Q` admits a two-sided multiplicative identity `q₁` agreeing with
`u e` for all `e ∈ leftUnits X`. -/
theorem exists_one_of_convUnit [LRMultimagma X] [Nonempty X] [CompleteLattice Q]
    [NonUnitalPrequantale Q] (u : Conv X Q) (huL : ∀ f : Conv X Q, u * f = f)
    (huR : ∀ f : Conv X Q, f * u = f) :
    ∃ q₁ : Q, (∀ e ∈ leftUnits X, u e = q₁) ∧ ∀ a : Q, q₁ * a = a ∧ a * q₁ = a := by
  let e₀ : X := leftMap (Classical.arbitrary X)
  refine ⟨u e₀, fun e he ↦ convUnit_eq_on_leftUnits u huL huR he (by simp [e₀]),
    fun a ↦ ⟨convUnit_leftMap_mul u huL (Classical.arbitrary X) a, ?_⟩⟩
  have hm := mul_convUnit_rightMap u huR e₀ a; rwa [rightMap_leftMap] at hm

/-- From a two-sided convolution unit `u : Conv X Q` over a nonempty $\ell r$-multimagma `X` and
non-unital prequantale `Q`, equip `Q` with a unital `Prequantale Q` structure with identity
`u (leftMap (Classical.arbitrary X))`. -/
@[instance_reducible]
noncomputable def prequantaleOfConvUnit [LRMultimagma X] [Nonempty X] [CompleteLattice Q]
    [NonUnitalPrequantale Q] (u : Conv X Q) (huL : ∀ f : Conv X Q, u * f = f)
    (huR : ∀ f : Conv X Q, f * u = f) : Prequantale Q where
  one := u (leftMap (Classical.arbitrary X))
  one_mul a := convUnit_leftMap_mul u huL (Classical.arbitrary X) a
  mul_one a := by
    have hm := mul_convUnit_rightMap u huR (leftMap (Classical.arbitrary X)) a
    rwa [rightMap_leftMap] at hm
  mul_sSup_distrib := NonUnitalPrequantale.mul_sSup_distrib
  sSup_mul_distrib := NonUnitalPrequantale.sSup_mul_distrib

end UnitCorrespondences

/-! ### 3. Auxiliary Delta Identities (Lemma `P:lr-correspondence-aux`) -/

section AuxiliaryDeltaLemma

variable {X : Type u} {Q : Type v} [Multimagma X] [CompleteLattice Q] [Prequantale Q]

/-- Part (1) of the auxiliary $\delta$-calculus: `Dom(δ^α_x) * δ^α_x`. -/
theorem convDom_sdelta_mul_sdelta_self {ℓ : X → X} {dom : Q → Q} (hdom_bot : dom ⊥ = ⊥)
    (x : X) (a : Q) :
    Conv.convDom ℓ dom (Conv.sdelta x a) * Conv.sdelta x a =
      ⨆ y : X, Conv.sdelta y (dom a * a * Conv.propVal Q (y ∈ mcomp (ℓ x) x)) := by
  rw [Conv.convDom_sdelta_of_bot hdom_bot, Conv.sdelta_mul_sdelta_eq_iSup_sdelta]

/-- Part (2) of the auxiliary $\delta$-calculus: `Dom(Dom(δ^α_x) * δ^β_y)`. -/
theorem convDom_convDom_sdelta_mul_sdelta {ℓ : X → X} {dom : Q → Q} (hdom_bot : dom ⊥ = ⊥)
    (hℓ_idem : ∀ x : X, ℓ (ℓ x) = ℓ x) (x y : X) (a b : Q) :
    Conv.convDom ℓ dom (Conv.convDom ℓ dom (Conv.sdelta x a) * Conv.sdelta y b) =
      ⨆ z : X,
        Conv.sdelta (ℓ z) (dom (dom a * b) * Conv.propVal Q (z ∈ ℓ '' mcomp (ℓ x) y)) := by
  rw [Conv.convDom_sdelta_of_bot hdom_bot, Conv.sdelta_mul_sdelta,
    Conv.convDom_biSup_sdelta hdom_bot, biSup_sdelta_eq_iSup_map_propVal hℓ_idem]

/-- Part (3) of the auxiliary $\delta$-calculus: `Dom(δ^α_x) * Dom(δ^β_y)`. -/
theorem convDom_sdelta_mul_convDom_sdelta {ℓ : X → X} {dom : Q → Q} (hdom_bot : dom ⊥ = ⊥)
    (x y : X) (a b : Q) :
    Conv.convDom ℓ dom (Conv.sdelta x a) * Conv.convDom ℓ dom (Conv.sdelta y b) =
      ⨆ z : X, Conv.sdelta z (dom a * dom b * Conv.propVal Q (z ∈ mcomp (ℓ x) (ℓ y))) := by
  rw [Conv.convDom_sdelta_of_bot hdom_bot, Conv.convDom_sdelta_of_bot hdom_bot,
    Conv.sdelta_mul_sdelta_eq_iSup_sdelta]

/-- Part (4) of the auxiliary $\delta$-calculus: `Dom(δ^α_x * Dom(δ^β_y))`. -/
theorem convDom_sdelta_mul_convDom_sdelta_right {ℓ : X → X} {dom : Q → Q}
    (hdom_bot : dom ⊥ = ⊥) (hℓ_idem : ∀ x : X, ℓ (ℓ x) = ℓ x) (x y : X) (a b : Q) :
    Conv.convDom ℓ dom (Conv.sdelta x a * Conv.convDom ℓ dom (Conv.sdelta y b)) =
      ⨆ z : X,
        Conv.sdelta (ℓ z) (dom (a * dom b) * Conv.propVal Q (z ∈ ℓ '' mcomp x (ℓ y))) := by
  rw [Conv.convDom_sdelta_of_bot hdom_bot, Conv.sdelta_mul_sdelta,
    Conv.convDom_biSup_sdelta hdom_bot, biSup_sdelta_eq_iSup_map_propVal hℓ_idem]

/-- Part (5) of the auxiliary $\delta$-calculus: `Dom(δ^α_x * δ^β_y)`. -/
theorem convDom_sdelta_mul_sdelta {ℓ : X → X} {dom : Q → Q} (hdom_bot : dom ⊥ = ⊥)
    (hℓ_idem : ∀ x : X, ℓ (ℓ x) = ℓ x) (x y : X) (a b : Q) :
    Conv.convDom ℓ dom (Conv.sdelta x a * Conv.sdelta y b) =
      ⨆ z : X, Conv.sdelta (ℓ z) (dom (a * b) * Conv.propVal Q (z ∈ ℓ '' mcomp x y)) := by
  rw [Conv.sdelta_mul_sdelta, Conv.convDom_biSup_sdelta hdom_bot,
    biSup_sdelta_eq_iSup_map_propVal hℓ_idem]

/-- Combined domain identities (parts (1)–(5)) of the auxiliary $\delta$-calculus. -/
theorem lrCorrespondenceAux_dom {ℓ : X → X} {dom : Q → Q} (hdom_bot : dom ⊥ = ⊥)
    (hℓ_idem : ∀ x : X, ℓ (ℓ x) = ℓ x) (a b : Q) (x y : X) :
    (Conv.convDom ℓ dom (Conv.sdelta x a) * Conv.sdelta x a =
      ⨆ z : X, Conv.sdelta z (dom a * a * Conv.propVal Q (z ∈ mcomp (ℓ x) x))) ∧
    (Conv.convDom ℓ dom (Conv.convDom ℓ dom (Conv.sdelta x a) * Conv.sdelta y b) =
      ⨆ z : X, Conv.sdelta (ℓ z) (dom (dom a * b) * Conv.propVal Q (z ∈ ℓ '' mcomp (ℓ x) y))) ∧
    (Conv.convDom ℓ dom (Conv.sdelta x a) * Conv.convDom ℓ dom (Conv.sdelta y b) =
      ⨆ z : X, Conv.sdelta z (dom a * dom b * Conv.propVal Q (z ∈ mcomp (ℓ x) (ℓ y)))) ∧
    (Conv.convDom ℓ dom (Conv.sdelta x a * Conv.convDom ℓ dom (Conv.sdelta y b)) =
      ⨆ z : X, Conv.sdelta (ℓ z) (dom (a * dom b) * Conv.propVal Q (z ∈ ℓ '' mcomp x (ℓ y)))) ∧
    (Conv.convDom ℓ dom (Conv.sdelta x a * Conv.sdelta y b) =
      ⨆ z : X, Conv.sdelta (ℓ z) (dom (a * b) * Conv.propVal Q (z ∈ ℓ '' mcomp x y))) :=
  ⟨convDom_sdelta_mul_sdelta_self hdom_bot x a,
   convDom_convDom_sdelta_mul_sdelta hdom_bot hℓ_idem x y a b,
   convDom_sdelta_mul_convDom_sdelta hdom_bot x y a b,
   convDom_sdelta_mul_convDom_sdelta_right hdom_bot hℓ_idem x y a b,
   convDom_sdelta_mul_sdelta hdom_bot hℓ_idem x y a b⟩

/-- Dual codomain identities (part (6)) of the auxiliary $\delta$-calculus for `convCod r cod`. -/
theorem lrCorrespondenceAux_cod {r : X → X} {cod : Q → Q} (hcod_bot : cod ⊥ = ⊥)
    (hr_idem : ∀ x : X, r (r x) = r x) (a b : Q) (x y : X) :
    (Conv.sdelta x a * Conv.convCod r cod (Conv.sdelta x a) =
      ⨆ z : X, Conv.sdelta z (a * cod a * Conv.propVal Q (z ∈ mcomp x (r x)))) ∧
    (Conv.convCod r cod (Conv.sdelta x a * Conv.convCod r cod (Conv.sdelta y b)) =
      ⨆ z : X, Conv.sdelta (r z) (cod (a * cod b) * Conv.propVal Q (z ∈ r '' mcomp x (r y)))) ∧
    (Conv.convCod r cod (Conv.sdelta x a) * Conv.convCod r cod (Conv.sdelta y b) =
      ⨆ z : X, Conv.sdelta z (cod a * cod b * Conv.propVal Q (z ∈ mcomp (r x) (r y)))) ∧
    (Conv.convCod r cod (Conv.convCod r cod (Conv.sdelta x a) * Conv.sdelta y b) =
      ⨆ z : X, Conv.sdelta (r z) (cod (cod a * b) * Conv.propVal Q (z ∈ r '' mcomp (r x) y))) ∧
    (Conv.convCod r cod (Conv.sdelta x a * Conv.sdelta y b) =
      ⨆ z : X, Conv.sdelta (r z) (cod (a * b) * Conv.propVal Q (z ∈ r '' mcomp x y))) := by
  simp only [Conv.convCod_eq_convDom]
  refine ⟨?_, convDom_sdelta_mul_convDom_sdelta_right hcod_bot hr_idem x y a b,
    convDom_sdelta_mul_convDom_sdelta hcod_bot x y a b,
    convDom_convDom_sdelta_mul_sdelta hcod_bot hr_idem x y a b,
    convDom_sdelta_mul_sdelta hcod_bot hr_idem x y a b⟩
  rw [Conv.convDom_sdelta_of_bot hcod_bot, Conv.sdelta_mul_sdelta_eq_iSup_sdelta]

end AuxiliaryDeltaLemma

/-! ### 4. Associativity & Locality (`P:assoc-correspondence`, `P:lr-correspondence2-thm`) -/

section AssocAndLocalityCorrespondences

variable {X : Type u} {Q : Type v}

private lemma biSup_delta_apply_eq_propVal [CompleteLattice Q] [Prequantale Q]
    (S : Set X) (w : X) : (⨆ u ∈ S, (Conv.delta u : Conv X Q) w) = Conv.propVal Q (w ∈ S) := by
  refine le_antisymm (iSup₂_le fun u hu ↦ ?_) ?_
  · by_cases hwu : w = u
    · subst hwu; rw [Conv.delta_apply, Conv.propVal_pos rfl, Conv.propVal_pos hu]
    · rw [Conv.delta_apply, Conv.propVal_neg hwu]; exact bot_le
  · by_cases hw : w ∈ S
    · rw [Conv.propVal_pos hw]
      exact le_iSup₂_of_le w hw (by rw [Conv.delta_apply, Conv.propVal_pos rfl])
    · rw [Conv.propVal_neg hw]; exact bot_le

private lemma delta_mul_delta_mul_delta_apply [Multimagma X] [CompleteLattice Q] [Prequantale Q]
    (x y z w : X) :
    ((((Conv.delta x : Conv X Q) * Conv.delta y) * Conv.delta z : Conv X Q) w) =
      ⨆ u ∈ mcomp x y, Conv.propVal Q (w ∈ mcomp u z) := by
  rw [Conv.delta_mul_delta]
  simp only [NonUnitalPrequantale.iSup_mul_distrib, Conv.delta_mul_delta, Conv.iSup_apply]
  exact iSup_congr fun u ↦ iSup_congr fun _ ↦ biSup_delta_apply_eq_propVal (mcomp u z) w

private lemma delta_mul_delta_mul_delta_apply_right [Multimagma X] [CompleteLattice Q]
    [Prequantale Q] (x y z w : X) :
    (((Conv.delta x : Conv X Q) * (Conv.delta y * Conv.delta z) : Conv X Q) w) =
      ⨆ v ∈ mcomp y z, Conv.propVal Q (w ∈ mcomp x v) := by
  rw [Conv.delta_mul_delta]
  simp only [NonUnitalPrequantale.mul_iSup_distrib, Conv.delta_mul_delta, Conv.iSup_apply]
  exact iSup_congr fun v ↦ iSup_congr fun _ ↦ biSup_delta_apply_eq_propVal (mcomp x v) w

/-- Associativity of convolution on `Conv X Q` with `1 ≠ ⊥` in `Q` forces `mcomp` on `X` to
form a `Multisemigroup X`. -/
@[instance_reducible]
def multisemigroupOfConvAssoc [Multimagma X] [CompleteLattice Q] [Prequantale Q]
    (h1 : (1 : Q) ≠ ⊥) (hassoc : ∀ f g h : Conv X Q, (f * g) * h = f * (g * h)) :
    Multisemigroup X where
  mcomp_assoc x y z := Set.ext fun w ↦ by
    have heq := congrArg (fun f : Conv X Q ↦ f w)
      (hassoc (Conv.delta x) (Conv.delta y) (Conv.delta z))
    rw [delta_mul_delta_mul_delta_apply, delta_mul_delta_mul_delta_apply_right] at heq
    rw [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff]
    exact ⟨fun ⟨u, hu, hwu⟩ ↦ (one_le_biSup_propVal_iff h1 (mcomp y z) (fun v ↦ w ∈ mcomp x v)).mp
        (heq.symm ▸ le_iSup₂_of_le u hu (Conv.propVal_pos hwu).ge),
      fun ⟨v, hv, hwv⟩ ↦ (one_le_biSup_propVal_iff h1 (mcomp x y) (fun u ↦ w ∈ mcomp u z)).mp
        (heq ▸ le_iSup₂_of_le v hv (Conv.propVal_pos hwv).ge)⟩

/-- A two-sided convolution unit `u : Conv X Q` and associative convolution over a multimagma `X`
and prequantale `Q` with `1 ≠ ⊥` induce a `Multimonoid X` structure. -/
@[instance_reducible]
def multimonoidOfConvQuantale [Multimagma X] [CompleteLattice Q] [Prequantale Q]
    (h1 : (1 : Q) ≠ ⊥) (u : Conv X Q) (huL : ∀ f : Conv X Q, u * f = f)
    (huR : ∀ f : Conv X Q, f * u = f)
    (hassoc : ∀ f g h : Conv X Q, (f * g) * h = f * (g * h)) : Multimonoid X :=
  { __ := multisemigroupOfConvAssoc h1 hassoc
    __ := unitalMultimagmaOfConvUnit h1 u huL huR }

/-- Induced `LRMultisemigroup X` from a two-sided convolution unit and associative convolution on
`Conv X Q` when `1 ≠ ⊥` in `Q`. -/
@[instance_reducible]
noncomputable def lrMultisemigroupOfConvQuantale [Multimagma X] [CompleteLattice Q] [Prequantale Q]
    (h1 : (1 : Q) ≠ ⊥) (u : Conv X Q) (huL : ∀ f : Conv X Q, u * f = f)
    (huR : ∀ f : Conv X Q, f * u = f)
    (hassoc : ∀ f g h : Conv X Q, (f * g) * h = f * (g * h)) : LRMultisemigroup X :=
  @Multimonoid.toLRMultisemigroup X (multimonoidOfConvQuantale h1 u huL huR hassoc)

/-- Corollary for a `UnitalQuantale` structure on `Conv X Q` compatible with `Conv.instMul`: when
`Q` is a unital quantale with `1 ≠ ⊥`, `X` acquires an `LRMultisemigroup X` structure. -/
@[instance_reducible]
noncomputable def lrMultisemigroupOfUnitalQuantaleConv [Multimagma X] [CompleteLattice Q]
    [UnitalQuantale Q] (h1 : (1 : Q) ≠ ⊥) (qConv : UnitalQuantale (Conv X Q))
    (hmul : ∀ f g : Conv X Q, @HMul.hMul _ _ _ (@instHMul _ qConv.toMul) f g = f * g) :
    LRMultisemigroup X :=
  lrMultisemigroupOfConvQuantale h1 (@One.one (Conv X Q) qConv.toOne)
    (fun f ↦ (hmul _ f).symm.trans (@Monoid.one_mul _ qConv.toMonoid f))
    (fun f ↦ (hmul f _).symm.trans (@Monoid.mul_one _ qConv.toMonoid f))
    (fun f g h ↦ by
      have ha := @Monoid.mul_assoc _ qConv.toMonoid f g h; rwa [hmul, hmul, hmul, hmul] at ha)

private lemma dom_locality_delta_eq [Multimagma X] [CompleteLattice Q] [ModalQuantale Q]
    (ℓ : X → X) (mqConv : ModalQuantale (Conv X Q))
    (hmul : ∀ f g : Conv X Q, @HMul.hMul _ _ _ (@instHMul _ mqConv.toMul) f g = f * g)
    (hdom : ∀ f : Conv X Q, mqConv.dom f = Conv.convDom ℓ ModalPrequantale.dom f) (x y : X) :
    (⨆ z ∈ ℓ '' mcomp x (ℓ y), Conv.sdelta z (1 : Q)) =
      ⨆ z ∈ ℓ '' mcomp x y, Conv.sdelta z (1 : Q) := by
  simpa only [hmul, hdom, ← Conv.sdelta_one, Conv.convDom_sdelta_of_bot ModalPrequantale.dom_bot,
    ModalPrequantale.dom_one, Conv.sdelta_mul_sdelta, mul_one,
    Conv.convDom_biSup_sdelta ModalPrequantale.dom_bot]
    using @ModalQuantale.dom_locality (Conv X Q) _ mqConv (Conv.delta x) (Conv.delta y)

/-- Over an $\ell r$-multisemigroup `X` and modal quantale `Q` with `1 ≠ ⊥`, if `Conv X Q` admits
a `ModalQuantale` structure compatible with convolution and `Conv.convDom`, then `X` is
$\ell r$-local. -/
theorem isLRLocal_of_modalQuantaleConv [LRMultisemigroup X] [CompleteLattice Q] [ModalQuantale Q]
    (h1 : (1 : Q) ≠ ⊥) (mqConv : ModalQuantale (Conv X Q))
    (hmul : ∀ f g : Conv X Q, @HMul.hMul _ _ _ (@instHMul _ mqConv.toMul) f g = f * g)
    (hdom : ∀ f : Conv X Q, mqConv.dom f = Conv.convDom leftMap ModalPrequantale.dom f) :
    IsLRLocal X := by
  refine isLRLocal_of_leftImage_subset fun x y w hw ↦ by_contra fun hw' ↦ ?_
  rw [leftImage_def] at hw hw'
  have heq := congrArg (fun f : Conv X Q ↦ f w) (dom_locality_delta_eq leftMap mqConv hmul hdom x y)
  rw [biSup_sdelta_apply_of_mem hw, biSup_sdelta_apply_of_notMem hw'] at heq; exact h1 heq

/-- Construct a `LocalLRMultisemigroup X` instance from `ModalQuantale (Conv X Q)` over an
$\ell r$-multisemigroup `X` and modal quantale `Q` with `1 ≠ ⊥`. -/
@[instance_reducible]
def localLRMultisemigroupOfModalQuantaleConv [LRMultisemigroup X] [CompleteLattice Q]
    [ModalQuantale Q] (h1 : (1 : Q) ≠ ⊥) (mqConv : ModalQuantale (Conv X Q))
    (hmul : ∀ f g : Conv X Q, @HMul.hMul _ _ _ (@instHMul _ mqConv.toMul) f g = f * g)
    (hdom : ∀ f : Conv X Q, mqConv.dom f = Conv.convDom leftMap ModalPrequantale.dom f) :
    LocalLRMultisemigroup X where
  lr_local := isLRLocal_of_modalQuantaleConv h1 mqConv hmul hdom

/-- Full modal correspondence from `Q^X` and `Q` to `X`: given a multimagma `X`, a modal quantale
`Q` with `1 ≠ ⊥`, and a modal quantale structure on `Conv X Q` with multiplication `Conv.instMul`
and modal operators `Conv.convDom ℓ ModalPrequantale.dom` and `Conv.convCod r ModalPrequantale.cod`,
`(X, ⊙, ℓ, r)` is a `LocalLRMultisemigroup X` (with idempotence of `ℓ`, `r` derived
automatically). -/
@[instance_reducible]
noncomputable def localLRMultisemigroupOfModalQuantale [Multimagma X] [CompleteLattice Q]
    [ModalQuantale Q] (h1 : (1 : Q) ≠ ⊥) (ℓ r : X → X) (mqConv : ModalQuantale (Conv X Q))
    (hmul : ∀ f g : Conv X Q, @HMul.hMul _ _ _ (@instHMul _ mqConv.toMul) f g = f * g)
    (hdom : ∀ f : Conv X Q, mqConv.dom f = Conv.convDom ℓ ModalPrequantale.dom f)
    (hcod : ∀ f : Conv X Q, mqConv.cod f = Conv.convCod r ModalPrequantale.cod f) :
    LocalLRMultisemigroup X :=
  let u : Conv X Q := @One.one (Conv X Q) mqConv.toOne
  have huL : ∀ f : Conv X Q, u * f = f :=
    fun f ↦ (hmul _ f).symm.trans (@Monoid.one_mul _ mqConv.toMonoid f)
  have huR : ∀ f : Conv X Q, f * u = f :=
    fun f ↦ (hmul f _).symm.trans (@Monoid.mul_one _ mqConv.toMonoid f)
  have hass : ∀ f g h : Conv X Q, (f * g) * h = f * (g * h) := fun f g h ↦ by
    have ha := @Monoid.mul_assoc _ mqConv.toMonoid f g h; rwa [hmul, hmul, hmul, hmul] at ha
  let um := unitalMultimagmaOfConvUnit h1 u huL huR
  let ms := multisemigroupOfConvAssoc h1 hass
  have hℓu : ∀ x : X, u (ℓ x) ≠ ⊥ := fun x heq ↦ by
    have h := @ModalPrequantale.dom_le_one (Conv X Q) _ mqConv.toModalPrequantale (Conv.delta x)
    rw [hdom, ← Conv.sdelta_one, Conv.convDom_sdelta_of_bot ModalPrequantale.dom_bot,
      ModalPrequantale.dom_one, Conv.sdelta_one] at h
    have hx := Conv.le_iff.mp (show Conv.delta (ℓ x) ≤ u from h) (ℓ x)
    rw [Conv.delta_apply, Conv.propVal_pos rfl, heq] at hx; exact h1 (le_bot_iff.mp hx)
  have hℓm : ∀ x : X, x ∈ mcomp (ℓ x) x := fun x ↦ by
    have h := @ModalPrequantale.le_dom_mul (Conv X Q) _ mqConv.toModalPrequantale (Conv.delta x)
    rw [hmul, hdom, ← Conv.sdelta_one, Conv.convDom_sdelta_of_bot ModalPrequantale.dom_bot,
      ModalPrequantale.dom_one, Conv.sdelta_mul_sdelta, mul_one] at h
    by_contra hnot; have hx := Conv.le_iff.mp h x
    rw [Conv.sdelta_apply_self, biSup_sdelta_apply_of_notMem hnot] at hx
    exact h1 (le_bot_iff.mp hx)
  have hru : ∀ x : X, u (r x) ≠ ⊥ := fun x heq ↦ by
    have h := @ModalPrequantale.cod_le_one (Conv X Q) _ mqConv.toModalPrequantale (Conv.delta x)
    rw [hcod, ← Conv.sdelta_one, Conv.convCod_sdelta_of_bot ModalPrequantale.cod_bot,
      ModalPrequantale.cod_one, Conv.sdelta_one] at h
    have hx := Conv.le_iff.mp (show Conv.delta (r x) ≤ u from h) (r x)
    rw [Conv.delta_apply, Conv.propVal_pos rfl, heq] at hx; exact h1 (le_bot_iff.mp hx)
  have hrm : ∀ x : X, x ∈ mcomp x (r x) := fun x ↦ by
    have h := @ModalPrequantale.le_mul_cod (Conv X Q) _ mqConv.toModalPrequantale (Conv.delta x)
    rw [hmul, hcod, ← Conv.sdelta_one, Conv.convCod_sdelta_of_bot ModalPrequantale.cod_bot,
      ModalPrequantale.cod_one, Conv.sdelta_mul_sdelta, mul_one] at h
    by_contra hnot; have hx := Conv.le_iff.mp h x
    rw [Conv.sdelta_apply_self, biSup_sdelta_apply_of_notMem hnot] at hx
    exact h1 (le_bot_iff.mp hx)
  have eq_ul : ∀ {e a b : X}, u e ≠ ⊥ → b ∈ mcomp e a → b = a := fun {e a b} he hb ↦
    Set.mem_singleton_iff.mp (um.units_mcompLeft a ▸ mem_mcompRight_iff.mpr ⟨e, he, hb⟩)
  have eq_ur : ∀ {e a b : X}, u e ≠ ⊥ → b ∈ mcomp a e → b = a := fun {e a b} he hb ↦
    Set.mem_singleton_iff.mp (um.mcompLeft_units a ▸ mem_mcompLeft_iff.mpr ⟨e, he, hb⟩)
  let lr : LRMultisemigroup X :=
    { mcomp_assoc := ms.mcomp_assoc, leftMap := ℓ, rightMap := r
      defined_imp_right_eq_left := fun x y hxy ↦ by
        rcases defined_iff.mp hxy with ⟨z, hz⟩
        have hz' : z ∈ Hyperop.hopRight mcomp (mcomp x (r x)) y :=
          Hyperop.mem_hopRight_iff.mpr ⟨x, hrm x, hz⟩
        rw [ms.mcomp_assoc, Hyperop.mem_hopLeft_iff] at hz'
        rcases hz' with ⟨w, hwy, _⟩
        have hyw : w = y := eq_ul (hru x) hwy; subst w
        have hy' : y ∈ Hyperop.hopLeft mcomp (r x) (mcomp (ℓ y) y) :=
          Hyperop.mem_hopLeft_iff.mpr ⟨y, hℓm y, hwy⟩
        rw [← ms.mcomp_assoc, Hyperop.mem_hopRight_iff] at hy'
        rcases hy' with ⟨e, he, _⟩
        exact (eq_ur (hℓu y) he).symm.trans (eq_ul (hru x) he)
      leftMap_mcomp_self := fun x ↦
        Set.eq_singleton_iff_unique_mem.mpr ⟨hℓm x, fun _ hz ↦ eq_ul (hℓu x) hz⟩
      self_mcomp_rightMap := fun x ↦
        Set.eq_singleton_iff_unique_mem.mpr ⟨hrm x, fun _ hz ↦ eq_ur (hru x) hz⟩ }
  { __ := lr
    lr_local := (@isLRLocal_iff X lr.toLRMultimagma).mpr fun x y hxy ↦ by
      change r x = ℓ y at hxy
      have heq := congrArg (fun f : Conv X Q ↦ f (ℓ x))
        (dom_locality_delta_eq ℓ mqConv hmul hdom x y)
      rw [biSup_sdelta_apply_of_mem (S := ℓ '' mcomp x (ℓ y)) ⟨x, hxy ▸ hrm x, rfl⟩] at heq
      by_contra hnot; exact h1 (heq.trans (biSup_sdelta_apply_of_notMem fun ⟨z, hz, _⟩ ↦
        hnot (defined_iff.mpr ⟨z, hz⟩))) }

end AssocAndLocalityCorrespondences

/-! ### 5. Correspondences from `X` and `Q^X` to `Q` (`T:correspondence-X+QX->Q`) -/

section ValueQuantaleCorrespondences

variable {X : Type u} {Q : Type v}

/-- Non-triviality `(1 : Conv X Q) ≠ ⊥` forces `(1 : Q) ≠ ⊥` and `(leftUnits X).Nonempty`. -/
theorem conv_one_ne_bot_imp [LRMultimagma X] [CompleteLattice Q] [Prequantale Q]
    (hne : (1 : Conv X Q) ≠ ⊥) : (1 : Q) ≠ ⊥ ∧ (leftUnits X).Nonempty := by
  refine ⟨fun h1 ↦ hne (Conv.ext (funext fun a ↦ ?_)),
    by_contra fun hne_E ↦ hne (Conv.ext (funext fun a ↦ ?_))⟩
  · rw [Conv.one_apply, Conv.bot_apply]; by_cases ha : a ∈ leftUnits X <;> simp [ha, h1]
  · rw [Set.not_nonempty_iff_eq_empty] at hne_E
    rw [Conv.one_apply, Conv.bot_apply, Conv.propVal_neg (by rw [hne_E]; simp)]

private lemma dom_bot_of_convModal [LRMultimagma X] [CompleteLattice Q]
    {dom : Q → Q} (mpConv : ModalPrequantale (Conv X Q))
    (hdom : ∀ f : Conv X Q, mpConv.dom f = Conv.convDom leftMap dom f) (x : X) : dom ⊥ = ⊥ := by
  have heq :=
    congrArg (fun f : Conv X Q ↦ f (leftMap x)) (@ModalPrequantale.dom_bot _ _ mpConv)
  rw [hdom] at heq; simp only [Conv.convDom_apply, Conv.bot_apply] at heq
  refine le_bot_iff.mp (le_trans ?_ heq.le)
  exact le_iSup₂_of_le (leftMap x) (leftMap_idem x) le_rfl

private lemma cod_bot_of_convModal [LRMultimagma X] [CompleteLattice Q]
    {cod : Q → Q} (mpConv : ModalPrequantale (Conv X Q))
    (hcod : ∀ f : Conv X Q, mpConv.cod f = Conv.convCod rightMap cod f) (x : X) : cod ⊥ = ⊥ := by
  have heq :=
    congrArg (fun f : Conv X Q ↦ f (rightMap x)) (@ModalPrequantale.cod_bot _ _ mpConv)
  rw [hcod] at heq; simp only [Conv.convCod_apply, Conv.bot_apply] at heq
  refine le_bot_iff.mp (le_trans ?_ heq.le)
  exact le_iSup₂_of_le (rightMap x) (rightMap_idem x) le_rfl

/-- Part (1) of the correspondence from `X` and `Q^X` to `Q`: if `X` is an $\ell r$-multimagma
with elements witnessing `(leftMap x ⊙ leftMap y).Nonempty`, `Q` is a prequantale, and `Conv X Q`
carries a compatible `ModalPrequantale` structure, then `(Q, dom, cod)` is a
`ModalPrequantale Q`. (See `conv_one_ne_bot_imp` for `(1 : Conv X Q) ≠ ⊥`.) -/
@[instance_reducible]
def modalPrequantaleOfConv [LRMultimagma X] [CompleteLattice Q] [Prequantale Q]
    (x y : X) (hxy : Defined (leftMap x) (leftMap y))
    {dom cod : Q → Q} (mpConv : ModalPrequantale (Conv X Q))
    (hmul : ∀ f g : Conv X Q, @HMul.hMul _ _ _ (@instHMul _ mpConv.toMul) f g = f * g)
    (hone : @One.one (Conv X Q) mpConv.toOne = (1 : Conv X Q))
    (hdom : ∀ f : Conv X Q, mpConv.dom f = Conv.convDom leftMap dom f)
    (hcod : ∀ f : Conv X Q, mpConv.cod f = Conv.convCod rightMap cod f) :
    ModalPrequantale Q :=
  have hdbot : dom ⊥ = ⊥ := dom_bot_of_convModal mpConv hdom x
  have hcbot : cod ⊥ = ⊥ := cod_bot_of_convModal mpConv hcod x
  { dom := dom, cod := cod
    le_dom_mul a := by
      have h := mpConv.le_dom_mul (Conv.sdelta x a)
      rw [hmul, hdom, Conv.convDom_sdelta_of_bot hdbot, Conv.sdelta_mul_sdelta,
        LRMultimagma.leftMap_mcomp_self] at h
      simpa only [Conv.sdelta_apply_self, biSup_sdelta_apply_of_mem (Set.mem_singleton x)]
        using Conv.le_iff.mp h x
    dom_export a b := by
      rcases defined_iff.mp hxy with ⟨u, hu⟩
      have hu' : u ∈ leftMap '' mcomp (leftMap x) y := by
        rw [← leftImage_def, leftImage_mcomp_leftMap]; exact hu
      have h := mpConv.dom_export (Conv.sdelta x a) (Conv.sdelta y b)
      simp only [hmul, hdom, Conv.convDom_sdelta_of_bot hdbot, Conv.sdelta_mul_sdelta,
        Conv.convDom_biSup_sdelta hdbot] at h
      simpa only [biSup_sdelta_apply_of_mem hu', biSup_sdelta_apply_of_mem hu]
        using congrArg (fun f : Conv X Q ↦ f u) h
    dom_le_one a := by
      have h : mpConv.dom (Conv.sdelta x a) ≤ @One.one (Conv X Q) mpConv.toOne :=
        mpConv.dom_le_one _
      rw [hdom, hone, Conv.convDom_sdelta_of_bot hdbot] at h
      simpa only [Conv.sdelta_apply_self, Conv.one_apply,
        Conv.propVal_pos (by simp : leftMap x ∈ leftUnits X)]
        using Conv.le_iff.mp h (leftMap x)
    dom_sSup s := by
      simpa only [sSup_image, ← Conv.sdelta_sSup, Conv.iSup_apply, iSup_image, hdom,
        Conv.convDom_sdelta_of_bot hdbot, Conv.sdelta_apply_self] using
        congrArg (fun f : Conv X Q ↦ f (leftMap x)) (mpConv.dom_sSup (Conv.sdelta x '' s))
    le_mul_cod a := by
      have h := mpConv.le_mul_cod (Conv.sdelta x a)
      rw [hmul, hcod, Conv.convCod_sdelta_of_bot hcbot, Conv.sdelta_mul_sdelta,
        LRMultimagma.self_mcomp_rightMap] at h
      simpa only [Conv.sdelta_apply_self, biSup_sdelta_apply_of_mem (Set.mem_singleton x)]
        using Conv.le_iff.mp h x
    cod_export a b := by
      rcases defined_iff.mp hxy with ⟨u, hu⟩
      have huR : u ∈ mcomp (rightMap (leftMap x)) (rightMap (leftMap y)) := by
        simpa only [rightMap_leftMap] using hu
      have hu'' : u ∈ rightMap '' mcomp (leftMap x) (rightMap (leftMap y)) := by
        rcases (mem_mcomp_of_mem_leftUnits (by simp)).mp hu with ⟨_, rfl⟩
        exact ⟨leftMap y, by rwa [rightMap_leftMap], rightMap_leftMap y⟩
      have h := mpConv.cod_export (Conv.sdelta (leftMap x) a) (Conv.sdelta (leftMap y) b)
      simp only [hmul, hcod, Conv.convCod_sdelta_of_bot hcbot, Conv.sdelta_mul_sdelta,
        Conv.convCod_eq_convDom, Conv.convDom_biSup_sdelta hcbot] at h
      simpa only [biSup_sdelta_apply_of_mem hu'', biSup_sdelta_apply_of_mem huR]
        using congrArg (fun f : Conv X Q ↦ f u) h
    cod_le_one a := by
      have h : mpConv.cod (Conv.sdelta x a) ≤ @One.one (Conv X Q) mpConv.toOne :=
        mpConv.cod_le_one _
      rw [hcod, hone, Conv.convCod_sdelta_of_bot hcbot] at h
      simpa only [Conv.sdelta_apply_self, Conv.one_apply,
        Conv.propVal_pos (by rw [leftUnits_eq_rightUnits]; simp : rightMap x ∈ leftUnits X)]
        using Conv.le_iff.mp h (rightMap x)
    cod_sSup s := by
      simpa only [sSup_image, ← Conv.sdelta_sSup, Conv.iSup_apply, iSup_image, hcod,
        Conv.convCod_sdelta_of_bot hcbot, Conv.sdelta_apply_self] using
        congrArg (fun f : Conv X Q ↦ f (rightMap x)) (mpConv.cod_sSup (Conv.sdelta x '' s))
    dom_cod a := by
      simpa only [hdom, hcod, Conv.convCod_sdelta_of_bot hcbot, Conv.convDom_sdelta_of_bot hdbot,
        leftMap_rightMap, Conv.sdelta_apply_self] using
        congrArg (fun f : Conv X Q ↦ f (rightMap x)) (mpConv.dom_cod (Conv.sdelta x a))
    cod_dom a := by
      simpa only [hdom, hcod, Conv.convDom_sdelta_of_bot hdbot, Conv.convCod_sdelta_of_bot hcbot,
        rightMap_leftMap, Conv.sdelta_apply_self] using
        congrArg (fun f : Conv X Q ↦ f (leftMap x)) (mpConv.cod_dom (Conv.sdelta x a)) }

/-- Part (2) of the correspondence from `X` and `Q^X` to `Q`: when `X` is an
$\ell r$-multisemigroup with witnessing `(z ⊙ w).Nonempty` and `Conv X Q` carries a compatible
`WeaklyLocalModalQuantale` structure, `(Q, dom, cod)` is a `WeaklyLocalModalQuantale Q`. -/
@[instance_reducible]
def weaklyLocalModalQuantaleOfConv [LRMultisemigroup X] [CompleteLattice Q] [Prequantale Q]
    (x y z w : X) (hxy : Defined (leftMap x) (leftMap y)) (hzw : Defined z w)
    {dom cod : Q → Q} (wlConv : WeaklyLocalModalQuantale (Conv X Q))
    (hmul : ∀ f g : Conv X Q, @HMul.hMul _ _ _ (@instHMul _ wlConv.toMul) f g = f * g)
    (hone : @One.one (Conv X Q) wlConv.toOne = (1 : Conv X Q))
    (hdom : ∀ f : Conv X Q, wlConv.dom f = Conv.convDom leftMap dom f)
    (hcod : ∀ f : Conv X Q, wlConv.cod f = Conv.convCod rightMap cod f) :
    WeaklyLocalModalQuantale Q where
  __ := modalPrequantaleOfConv x y hxy wlConv.toModalPrequantale hmul hone hdom hcod
  mul_assoc a b c := by
    rcases defined_iff.mp hzw with ⟨u, hu⟩
    have hass := congrArg (fun f : Conv X Q ↦ f u) (@Monoid.mul_assoc _ wlConv.toMonoid
      (Conv.sdelta z a) (Conv.sdelta w b) (Conv.sdelta (rightMap w) c))
    simp only [hmul] at hass
    have hlhs : ((Conv.sdelta z a * Conv.sdelta w b) * Conv.sdelta (rightMap w) c) u =
        (a * b) * c := by
      rw [Conv.mul_apply]; have hru : rightMap u = rightMap w := rightMap_eq_of_mem_mcomp hu
      refine le_antisymm (iSup₂_le fun p q ↦ iSup_le fun hupq ↦ ?_) (le_iSup₂_of_le u
        (rightMap w) (le_iSup_of_le (by rw [← hru, LRMultimagma.self_mcomp_rightMap]; simp)
          (by rw [Conv.sdelta_apply_self, Conv.sdelta_mul_sdelta, biSup_sdelta_apply_of_mem hu])))
      if hq : q = rightMap w then
        subst hq; rcases (mem_mcomp_of_mem_rightUnits (by simp)).mp hupq with ⟨_, rfl⟩
        rw [Conv.sdelta_apply_self, Conv.sdelta_mul_sdelta, biSup_sdelta_apply_of_mem hu]
      else rw [Conv.sdelta_apply_of_ne hq, NonUnitalPrequantale.mul_bot]; exact bot_le
    have hrhs : (Conv.sdelta z a * (Conv.sdelta w b * Conv.sdelta (rightMap w) c)) u =
        a * (b * c) := by rw [Conv.sdelta_mul_sdelta, LRMultimagma.self_mcomp_rightMap,
      iSup_singleton, Conv.sdelta_mul_sdelta, biSup_sdelta_apply_of_mem hu]
    exact hlhs.symm.trans (hass.trans hrhs)

/-- Part (3) of the correspondence from `X` and `Q^X` to `Q`: when `X` is a
`LocalLRMultisemigroup` and `Conv X Q` carries a compatible `ModalQuantale` structure,
`(Q, dom, cod)` is a `ModalQuantale Q`. -/
@[instance_reducible]
def modalQuantaleOfConv [LocalLRMultisemigroup X] [CompleteLattice Q] [Prequantale Q]
    (x y z w : X) (hxy : Defined (leftMap x) (leftMap y)) (hzw : Defined z w)
    {dom cod : Q → Q} (mqConv : ModalQuantale (Conv X Q))
    (hmul : ∀ f g : Conv X Q, @HMul.hMul _ _ _ (@instHMul _ mqConv.toMul) f g = f * g)
    (hone : @One.one (Conv X Q) mqConv.toOne = (1 : Conv X Q))
    (hdom : ∀ f : Conv X Q, mqConv.dom f = Conv.convDom leftMap dom f)
    (hcod : ∀ f : Conv X Q, mqConv.cod f = Conv.convCod rightMap cod f) :
    ModalQuantale Q where
  __ := weaklyLocalModalQuantaleOfConv x y z w hxy hzw mqConv.toWeaklyLocalModalQuantale
    hmul hone hdom hcod
  dom_locality a b := by
    have hdbot := dom_bot_of_convModal mqConv.toModalPrequantale hdom x
    rcases defined_iff.mp hzw with ⟨u, hu⟩
    have h1 : leftMap z ∈ leftMap '' mcomp z w := ⟨u, hu, leftMap_eq_of_mem_mcomp hu⟩
    have h2 : leftMap z ∈ leftMap '' mcomp z (leftMap w) := by
      rw [← leftImage_def, ← locality_left z w, leftImage_def]; exact h1
    have h := @ModalQuantale.dom_locality (Conv X Q) _ mqConv (Conv.sdelta z a) (Conv.sdelta w b)
    simp only [hmul, hdom, Conv.convDom_sdelta_of_bot hdbot, Conv.sdelta_mul_sdelta,
      Conv.convDom_biSup_sdelta hdbot] at h
    have heq := congrArg (fun f : Conv X Q ↦ f (leftMap z)) h
    rwa [biSup_sdelta_apply_of_mem h2, biSup_sdelta_apply_of_mem h1] at heq
  cod_locality a b := by
    have hcbot := cod_bot_of_convModal mqConv.toModalPrequantale hcod x
    rcases defined_iff.mp hzw with ⟨u, hu⟩
    have h1 : rightMap w ∈ rightMap '' mcomp z w := ⟨u, hu, rightMap_eq_of_mem_mcomp hu⟩
    have h2 : rightMap w ∈ rightMap '' mcomp (rightMap z) w := by
      rw [← rightImage_def, ← locality_right z w, rightImage_def]; exact h1
    have h := @ModalQuantale.cod_locality (Conv X Q) _ mqConv (Conv.sdelta z a) (Conv.sdelta w b)
    simp only [hmul, hcod, Conv.convCod_sdelta_of_bot hcbot, Conv.sdelta_mul_sdelta,
      Conv.convCod_eq_convDom, Conv.convDom_biSup_sdelta hcbot] at h
    have heq := congrArg (fun f : Conv X Q ↦ f (rightMap w)) h
    rwa [biSup_sdelta_apply_of_mem h2, biSup_sdelta_apply_of_mem h1] at heq

end ValueQuantaleCorrespondences

/-! ### 6. Non-Degenerate Joint-Hypothesis Witnesses on `Bool × Bool` -/

section PairGroupoidWitnesses

private lemma pairBool_leftUnits_iff {p : Bool × Bool} :
    p ∈ leftUnits (Bool × Bool) ↔ p.1 = p.2 := by
  rw [mem_leftUnits_iff]
  change (p.1, p.1) = p ↔ p.1 = p.2
  cases p; simp

private lemma pairBool_leftMap_eq (p : Bool × Bool) : leftMap p = (p.1, p.1) := by
  rcases mem_pairGroupoid_leftImage_iff.mp ((mem_leftImage_iff (A := {p})).mpr ⟨p, rfl, rfl⟩)
    with ⟨h12, _, hy⟩
  have h1 := congrArg Prod.fst (Set.mem_singleton_iff.mp hy)
  exact Prod.ext h1 (h12.symm.trans h1)

private lemma pairBool_rightMap_eq (p : Bool × Bool) : rightMap p = (p.2, p.2) := by
  rcases mem_pairGroupoid_rightImage_iff.mp ((mem_rightImage_iff (A := {p})).mpr ⟨p, rfl, rfl⟩)
    with ⟨h12, _, hx⟩
  have h2 := congrArg Prod.snd (Set.mem_singleton_iff.mp hx)
  exact Prod.ext h2 (h12.symm.trans h2)

private lemma powPairBool_one_ne_bot : (1 : PowQuantale (Bool × Bool)) ≠ ⊥ := by
  intro h
  have hm := congrArg (fun A : PowQuantale (Bool × Bool) ↦ (false, false) ∈ A.toSet) h
  have h1 : (false, false) ∈ (1 : PowQuantale (Bool × Bool)).toSet := by
    rw [PowQuantale.toSet_one, pairBool_leftUnits_iff]
  rw [hm] at h1; exact h1

private lemma powPairBool_one_ne_top : (1 : PowQuantale (Bool × Bool)) ≠ ⊤ := by
  intro h
  have hm := congrArg (fun A : PowQuantale (Bool × Bool) ↦ (false, true) ∈ A.toSet) h
  have htop : (false, true) ∈ (⊤ : PowQuantale (Bool × Bool)).toSet := trivial
  rw [← hm, PowQuantale.toSet_one, pairBool_leftUnits_iff] at htop
  cases htop

private lemma convPairBool_one_ne_bot :
    (1 : Conv (Bool × Bool) (PowQuantale (Bool × Bool))) ≠ ⊥ := by
  intro h
  have hv := congrArg
    (fun f : Conv (Bool × Bool) (PowQuantale (Bool × Bool)) ↦ f (false, false)) h
  rw [Conv.one_apply, Conv.bot_apply,
    Conv.propVal_pos (pairBool_leftUnits_iff.mpr rfl)] at hv
  exact powPairBool_one_ne_bot hv

private lemma powPairBool_mul_noncomm :
    (PowQuantale.ofSet {(false, false)} : PowQuantale (Bool × Bool)) *
        PowQuantale.ofSet {(false, true)} ≠
      PowQuantale.ofSet {(false, true)} * PowQuantale.ofSet {(false, false)} := by
  intro h
  have hm := congrArg (fun A : PowQuantale (Bool × Bool) ↦ (false, true) ∈ A.toSet) h
  have h1 : (false, true) ∈
      ((PowQuantale.ofSet {(false, false)} : PowQuantale (Bool × Bool)) *
        PowQuantale.ofSet {(false, true)}).toSet := by
    rw [PowQuantale.toSet_mul, mem_pairGroupoid_mcompSet_iff]; exact ⟨false, rfl, rfl⟩
  rw [hm, PowQuantale.toSet_mul, mem_pairGroupoid_mcompSet_iff] at h1
  rcases h1 with ⟨y, hy1, hy2⟩
  simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hy1 hy2
  exact Bool.false_ne_true.symm (hy1.2.symm.trans hy2.1)

private lemma powPairBool_modal_nontrivial :
    PowQuantale.powDom (PowQuantale.ofSet {(false, true)}) ≠
        PowQuantale.ofSet {(false, true)} ∧
      PowQuantale.powCod (PowQuantale.ofSet {(false, true)}) ≠
        PowQuantale.ofSet {(false, true)} := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := congrArg (fun A : PowQuantale (Bool × Bool) ↦ (false, false) ∈ A.toSet) h
    have h1 : (false, false) ∈
        (PowQuantale.powDom (PowQuantale.ofSet {(false, true)})).toSet := by
      rw [PowQuantale.toSet_powDom, mem_pairGroupoid_leftImage_iff]; exact ⟨rfl, true, rfl⟩
    rw [hm] at h1; simp at h1
  · have hm := congrArg (fun A : PowQuantale (Bool × Bool) ↦ (true, true) ∈ A.toSet) h
    have h1 : (true, true) ∈
        (PowQuantale.powCod (PowQuantale.ofSet {(false, true)})).toSet := by
      rw [PowQuantale.toSet_powCod, mem_pairGroupoid_rightImage_iff]; exact ⟨rfl, false, rfl⟩
    rw [hm] at h1; simp at h1

private lemma pairBool_lr_recovered_maps
    (h1 : (1 : PowQuantale (Bool × Bool)) ≠ ⊥)
    (u : Conv (Bool × Bool) (PowQuantale (Bool × Bool)))
    (hu : u = 1) (huL : ∀ f, u * f = f) (huR : ∀ f, f * u = f)
    (hass : ∀ f g h : Conv (Bool × Bool) (PowQuantale (Bool × Bool)), (f * g) * h = f * (g * h)) :
    let lr := lrMultisemigroupOfConvQuantale h1 u huL huR hass
    lr.leftMap = leftMap ∧ lr.rightMap = rightMap := by
  subst hu
  let mm := multimonoidOfConvQuantale h1
    (1 : Conv (Bool × Bool) (PowQuantale (Bool × Bool))) huL huR hass
  have hunits : mm.units = leftUnits (Bool × Bool) := by
    ext e
    change e ∈ (unitalMultimagmaOfConvUnit h1
      (1 : Conv (Bool × Bool) (PowQuantale (Bool × Bool))) huL huR).units ↔
      e ∈ leftUnits (Bool × Bool)
    rw [unitalMultimagmaOfConvUnit_units, Set.mem_ofPred_eq, Conv.one_apply]
    by_cases he : e ∈ leftUnits (Bool × Bool)
    · rw [Conv.propVal_pos he]; exact iff_of_true h1 he
    · rw [Conv.propVal_neg he]; exact iff_of_false (fun h ↦ h rfl) he
  refine ⟨funext fun p ↦ ?_, funext fun p ↦ ?_⟩
  · change (@Multimonoid.toLRMultisemigroup (Bool × Bool) mm).leftMap p = leftMap p
    rw [← @LRMultisemigroup.toMultimonoid_leftMap _ (@Multimonoid.toLRMultisemigroup _ mm) p,
      @Multimonoid.toLRMultisemigroup_toMultimonoid _ mm]
    exact ((@Multimonoid.eq_leftMap_iff _ mm _ _).mpr ⟨by rw [hunits]; simp, by
      change p ∈ mcomp (leftMap p) p
      rw [LRMultimagma.leftMap_mcomp_self]; rfl⟩).symm
  · change (@Multimonoid.toLRMultisemigroup (Bool × Bool) mm).rightMap p = rightMap p
    rw [← @LRMultisemigroup.toMultimonoid_rightMap _ (@Multimonoid.toLRMultisemigroup _ mm) p,
      @Multimonoid.toLRMultisemigroup_toMultimonoid _ mm]
    exact ((@Multimonoid.eq_rightMap_iff _ mm _ _).mpr ⟨by
      rw [hunits, leftUnits_eq_rightUnits]; simp, by
      change p ∈ mcomp p (rightMap p)
      rw [LRMultimagma.self_mcomp_rightMap]; rfl⟩).symm

/-- Unconditional non-degenerate joint-hypothesis witness for Section 8 unit, associativity,
and $\ell r$-recovery correspondences (`unitalMultimagmaOfConvUnit`, `exists_one_of_convUnit`,
`prequantaleOfConvUnit`, `multisemigroupOfConvAssoc`, `multimonoidOfConvQuantale`,
`lrMultisemigroupOfConvQuantale`, `lrMultisemigroupOfUnitalQuantaleConv`,
`isLRLocal_of_modalQuantaleConv`, `localLRMultisemigroupOfModalQuantaleConv`) on
`Bool × Bool` and `PowQuantale (Bool × Bool)`. -/
theorem correspondences_pairGroupoid_nondegenerate_witness :
    let Q := PowQuantale (Bool × Bool)
    (false, false) ∈ leftUnits (Bool × Bool) ∧
    (true, true) ∈ leftUnits (Bool × Bool) ∧
    ((false : Bool), false) ≠ (true, true) ∧
    (PowQuantale.ofSet {(false, false)} : Q) * PowQuantale.ofSet {(false, true)} ≠
      PowQuantale.ofSet {(false, true)} * PowQuantale.ofSet {(false, false)} ∧
    (∃ (h1 : (1 : Q) ≠ ⊥),
      (unitalMultimagmaOfConvUnit h1 (1 : Conv (Bool × Bool) Q) one_mul mul_one).units =
        leftUnits (Bool × Bool) ∧
      (∀ f g h : Conv (Bool × Bool) Q, (f * g) * h = f * (g * h)) ∧
      IsLRLocal (Bool × Bool)) ∧
    (∃ q₁ : Q, q₁ = 1 ∧
      (∀ e ∈ leftUnits (Bool × Bool), (1 : Conv (Bool × Bool) Q) e = q₁) ∧
      ∀ a : Q, q₁ * a = a ∧ a * q₁ = a) ∧
    (let pq := prequantaleOfConvUnit (X := Bool × Bool) (1 : Conv (Bool × Bool) Q) one_mul mul_one
     @One.one _ pq.toOne = (1 : Q) ∧ ∀ a b : Q, @Mul.mul _ pq.toMul a b = a * b) ∧
    (∀ (h1 : (1 : Q) ≠ ⊥) (hassoc : ∀ f g h : Conv (Bool × Bool) Q, (f * g) * h = f * (g * h)),
      (@Multimagma.mcomp _ (multisemigroupOfConvAssoc h1 hassoc).toMultimagma = mcomp) ∧
      ((multimonoidOfConvQuantale h1 (1 : Conv (Bool × Bool) Q) one_mul mul_one hassoc).units =
        leftUnits (Bool × Bool) ∧
      @Multimagma.mcomp _
        (multimonoidOfConvQuantale h1 (1 : Conv (Bool × Bool) Q)
          one_mul mul_one hassoc).toMultimagma = mcomp) ∧
      (@LRMultimagma.leftMap _ (lrMultisemigroupOfConvQuantale h1 (1 : Conv (Bool × Bool) Q)
        one_mul mul_one hassoc).toLRMultimagma = leftMap ∧
      @LRMultimagma.rightMap _ (lrMultisemigroupOfConvQuantale h1 (1 : Conv (Bool × Bool) Q)
        one_mul mul_one hassoc).toLRMultimagma = rightMap) ∧
      (@LRMultimagma.leftMap (Bool × Bool)
        (lrMultisemigroupOfUnitalQuantaleConv (X := Bool × Bool) (Q := Q) h1
          Conv.instUnitalQuantale (fun _ _ ↦ rfl)).toLRMultimagma = leftMap ∧
      @LRMultimagma.rightMap (Bool × Bool)
        (lrMultisemigroupOfUnitalQuantaleConv (X := Bool × Bool) (Q := Q) h1
          Conv.instUnitalQuantale (fun _ _ ↦ rfl)).toLRMultimagma = rightMap) ∧
      (@LRMultimagma.leftMap (Bool × Bool)
        (localLRMultisemigroupOfModalQuantaleConv (X := Bool × Bool) (Q := Q) h1
          Conv.instModalQuantale (fun _ _ ↦ rfl) (fun _ ↦ rfl)).toLRMultimagma = leftMap ∧
      @LRMultimagma.rightMap (Bool × Bool)
        (localLRMultisemigroupOfModalQuantaleConv (X := Bool × Bool) (Q := Q) h1
          Conv.instModalQuantale (fun _ _ ↦ rfl) (fun _ ↦ rfl)).toLRMultimagma = rightMap)) := by
  have hunits : ∀ (h1 : (1 : PowQuantale (Bool × Bool)) ≠ ⊥),
      (unitalMultimagmaOfConvUnit h1
        (1 : Conv (Bool × Bool) (PowQuantale (Bool × Bool))) one_mul mul_one).units =
        leftUnits (Bool × Bool) := by
    intro h1
    ext e; rw [unitalMultimagmaOfConvUnit_units, Set.mem_ofPred_eq, Conv.one_apply]
    by_cases he : e ∈ leftUnits (Bool × Bool)
    · rw [Conv.propVal_pos he]; exact iff_of_true h1 he
    · rw [Conv.propVal_neg he]; exact iff_of_false (fun h ↦ h rfl) he
  have hloc_from_conv : IsLRLocal (Bool × Bool) :=
    isLRLocal_of_modalQuantaleConv powPairBool_one_ne_bot (Q := PowQuantale (Bool × Bool))
      Conv.instModalQuantale (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨pairBool_leftUnits_iff.mpr rfl, pairBool_leftUnits_iff.mpr rfl,
    by decide, powPairBool_mul_noncomm,
    ⟨powPairBool_one_ne_bot, hunits powPairBool_one_ne_bot,
      fun f g h ↦ mul_assoc f g h, hloc_from_conv⟩,
    ?_, ⟨?_, fun _ _ ↦ rfl⟩, fun h1 hassoc ↦ ?_⟩
  · rcases exists_one_of_convUnit (1 : Conv (Bool × Bool) (PowQuantale (Bool × Bool)))
      one_mul mul_one with ⟨q₁, hconst, hmul⟩
    have hq : q₁ = 1 := by
      have hc := hconst (false, false) (pairBool_leftUnits_iff.mpr rfl)
      rw [Conv.one_apply, Conv.propVal_pos (pairBool_leftUnits_iff.mpr rfl)] at hc
      exact hc.symm
    exact ⟨q₁, hq, hconst, hmul⟩
  · change (1 : Conv (Bool × Bool) (PowQuantale (Bool × Bool)))
      (leftMap (Classical.arbitrary (Bool × Bool))) = 1
    rw [Conv.one_apply, Conv.propVal_pos (by simp)]
  · have hmaps₁ := pairBool_lr_recovered_maps h1 1 rfl one_mul mul_one hassoc
    have hmaps₂ := pairBool_lr_recovered_maps h1
      (@One.one (Conv (Bool × Bool) (PowQuantale (Bool × Bool))) Conv.instUnitalQuantale.toOne) rfl
      (fun f ↦ @Monoid.one_mul _ Conv.instUnitalQuantale.toMonoid f)
      (fun f ↦ @Monoid.mul_one _ Conv.instUnitalQuantale.toMonoid f)
      (fun f g h ↦ @Monoid.mul_assoc _ Conv.instUnitalQuantale.toMonoid f g h)
    exact ⟨rfl, ⟨hunits h1, rfl⟩, ⟨hmaps₁.1, hmaps₁.2⟩, ⟨hmaps₂.1, hmaps₂.2⟩, ⟨rfl, rfl⟩⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `localLRMultisemigroupOfModalQuantale`
and `modalQuantaleOfConv` (plus `modalPrequantaleOfConv`, `weaklyLocalModalQuantaleOfConv`, and
`conv_one_ne_bot_imp`) on `Bool × Bool` and `PowQuantale (Bool × Bool)`. -/
theorem correspondences_modal_recovery_witness :
    let Q := PowQuantale (Bool × Bool)
    (1 : Conv (Bool × Bool) Q) ≠ ⊥ ∧
    ((1 : Q) ≠ ⊥ ∧ (leftUnits (Bool × Bool)).Nonempty) ∧
    (1 : Q) ≠ ⊤ ∧
    Defined (leftMap (false, false)) (leftMap (false, true)) ∧
    Defined (false, true) (true, true) ∧
    (∀ (h1 : (1 : Q) ≠ ⊥),
      let loc := localLRMultisemigroupOfModalQuantale h1
        (fun p : Bool × Bool ↦ (p.1, p.1)) (fun p : Bool × Bool ↦ (p.2, p.2))
        (Conv.instModalQuantale (X := Bool × Bool) (Q := Q)) (fun _ _ ↦ rfl)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
      (∀ x y : Bool × Bool, @mcomp (Bool × Bool) loc.toMultimagma x y = mcomp x y) ∧
      (∀ p : Bool × Bool, @leftMap (Bool × Bool) loc.toLRMultimagma p = (p.1, p.1)) ∧
      (∀ p : Bool × Bool, @rightMap (Bool × Bool) loc.toLRMultimagma p = (p.2, p.2)) ∧
      @IsLRLocal (Bool × Bool) loc.toLRMultimagma) ∧
    (∀ (hxy : Defined (leftMap (false, false)) (leftMap (false, true)))
      (hzw : Defined (false, true) (true, true)),
      let mpQ := modalPrequantaleOfConv (X := Bool × Bool) (Q := Q)
        (false, false) (false, true) hxy (dom := PowQuantale.powDom) (cod := PowQuantale.powCod)
        Conv.instModalPrequantale (fun _ _ ↦ rfl) rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
      let wlQ := weaklyLocalModalQuantaleOfConv (X := Bool × Bool) (Q := Q)
        (false, false) (false, true) (false, true) (true, true) hxy hzw
        (dom := PowQuantale.powDom) (cod := PowQuantale.powCod)
        Conv.instWeaklyLocalModalQuantale (fun _ _ ↦ rfl) rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
      let mqQ := @modalQuantaleOfConv (Bool × Bool) Q instPairGroupoidLocalLRMultisemigroup _ _
        (false, false) (false, true) (false, true) (true, true) hxy hzw
        PowQuantale.powDom PowQuantale.powCod Conv.instModalQuantale
        (fun _ _ ↦ rfl) rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
      (@ModalPrequantale.dom Q _ mpQ = PowQuantale.powDom ∧
        @ModalPrequantale.cod Q _ mpQ = PowQuantale.powCod) ∧
      (@ModalPrequantale.dom Q _ wlQ.toModalPrequantale = PowQuantale.powDom ∧
        @ModalPrequantale.cod Q _ wlQ.toModalPrequantale = PowQuantale.powCod) ∧
      (@ModalPrequantale.dom Q _ mqQ.toModalPrequantale = PowQuantale.powDom ∧
        @ModalPrequantale.cod Q _ mqQ.toModalPrequantale = PowQuantale.powCod)) ∧
    PowQuantale.powDom (PowQuantale.ofSet {(false, true)}) ≠
      PowQuantale.ofSet {(false, true)} ∧
    PowQuantale.powCod (PowQuantale.ofSet {(false, true)}) ≠
      PowQuantale.ofSet {(false, true)} := by
  have hxy : Defined (leftMap (false, false)) (leftMap (false, true)) :=
    defined_iff.mpr ⟨(false, false), rfl, rfl⟩
  have hzw : Defined (false, true) (true, true) :=
    defined_iff.mpr ⟨(false, true), rfl, rfl⟩
  refine ⟨convPairBool_one_ne_bot, conv_one_ne_bot_imp convPairBool_one_ne_bot,
    powPairBool_one_ne_top, hxy, hzw, fun h1 ↦ ?_, fun _ _ ↦ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
    powPairBool_modal_nontrivial.1, powPairBool_modal_nontrivial.2⟩
  let loc := localLRMultisemigroupOfModalQuantale h1
    (fun p : Bool × Bool ↦ (p.1, p.1)) (fun p : Bool × Bool ↦ (p.2, p.2))
    (Conv.instModalQuantale (X := Bool × Bool) (Q := PowQuantale (Bool × Bool)))
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, loc.lr_local⟩

end PairGroupoidWitnesses

end Papers.arxiv_2105_00188
