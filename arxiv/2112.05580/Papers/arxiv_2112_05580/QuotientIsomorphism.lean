module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Tolerances on
   posets", arXiv:2112.05580, https://arxiv.org/abs/2112.05580. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Hom.Basic
public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2112_05580.Defs
public import Papers.arxiv_2112_05580.QuotientPoset

/-!
# Tolerance Ordering, Quotient Relations, and Iterated Quotient Poset Homomorphisms

This module formalizes the Grygiel–Radelecki-style ordering $S \leq T$ on tolerances of a poset,
the quotient relation $T / S$ on the quotient poset $\mathbf{P} / S$, the injective embedding of
$P / T$ into $(P / S) / (T / S)$ with the resulting cardinal inequality
$|(P / S) / (T / S)| \geq |P / T|$, and the bijective order-preserving homomorphism from
$(\mathbf{P} / S) / (T / S)$ onto $\mathbf{P} / T$ from Ivan Chajda and Helmut Länger,
*Tolerances on posets* (`arXiv:2112.05580`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_05580.tolLe`, `tolLe_sUnion_subblocks`, `tolLe_iff_sUnion_subblocks`,
  `subset_of_forall_exists_block_superset`, `tolLe_subset`, `tolLe_refl`, `tolLe_antisymm`:
  the ordering $S \leq T$ on tolerances defined via unique block containment and block-union
  refinement, together with inclusion $S \subseteq T$, reflexivity, and antisymmetry.
- `Papers.arxiv_2112_05580.quotientRel`, `isRelRefl_quotientRel`, `isRelSymm_quotientRel`,
  `isRelRefl_and_isRelSymm_quotientRel`, `isRelTrans_quotientRel_of_tolLe`: the induced binary
  relation $T / S$ on $\mathbf{P} / S$ and its reflexivity, symmetry, and transitivity under
  $S \leq T$.
- `Papers.arxiv_2112_05580.subblocksSet`, `isBlock_subblocksSet`,
  `subblocksSet_injective_on_blocks`, `quotientRel_mem_tol`, `quotientToIteratedQuotient`,
  `quotientToIteratedQuotient_injective`, `card_quotientPoset_le_iteratedQuotient`,
  `card_blocks_le_iterated_blocks`: tolerance membership $T / S \in \mathrm{Tol}(\mathbf{P} / S)$
  under conditions (1)–(4), the canonical block-inclusion embedding
  $f(B_1) = \{B_2 \in P / S \mid B_2 \subseteq B_1\}$ from $P / T$ into $(P / S) / (T / S)$, and
  the cardinal bound $|(P / S) / (T / S)| \geq |P / T|$.
- `Papers.arxiv_2112_05580.exists_subblocksSet_eq_of_mem_blocks`,
  `blocks_quotientRel_eq_image_subblocksSet`, `sUnion_carrier_mem_blocks`,
  `iteratedQuotientToQuotient`, `iteratedQuotientToQuotient_bijective`,
  `iteratedQuotientToQuotient_monotone`, `iteratedQuotientOrderHom`,
  `exists_bijective_orderHom_iteratedQuotient`: the inverse union map
  $f(\mathcal{D}) = \bigcup_{C \in \mathcal{D}} C$ from $(\mathbf{P} / S) / (T / S)$ onto
  $\mathbf{P} / T$, its two-sided inverse identities with `quotientToIteratedQuotient`, its
  bijectivity and monotonicity, and the bundled bijective order homomorphism for congruences
  $S, T \in \mathrm{Con}\,\mathbf{P}$.

## Source correspondence

- Lines 479–484: `tolLe`, `tolLe_def`, `subset_of_forall_exists_block_superset`, `tolLe_subset`,
  `tolLe_refl`, `tolLe_antisymm`.
- Line 486: `quotientRel`, `quotientRel_def`, `mem_quotientRel_iff`.
- Lemma 14 (lines 490–496): `isRelRefl_quotientRel`, `isRelSymm_quotientRel`,
  `isRelRefl_and_isRelSymm_quotientRel`.
- Theorem 15 (lines 500–514): `subblocksSet`, `isBlock_subblocksSet`,
  `subblocksSet_injective_on_blocks`, `quotientRel_mem_tol`, `quotientToIteratedQuotient`,
  `quotientToIteratedQuotient_injective`, `card_quotientPoset_le_iteratedQuotient`,
  `card_blocks_le_iterated_blocks`.
- Theorem 17 (lines 581–588): `sUnion_carrier_mem_blocks`,
  `iteratedQuotientToQuotient`, `iteratedQuotientToQuotient_bijective`,
  `iteratedQuotientToQuotient_monotone`, `iteratedQuotientOrderHom`,
  `exists_bijective_orderHom_iteratedQuotient`.

## Formalization Notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2112_05580

/-! ### Tolerance Ordering `tolLe` -/

section ToleranceOrder

/-- The block-refinement ordering `S ≤ T` (`tolLe S T`) on binary relations on `P`: every block of
`S` is contained in a unique block of `T`, and every block of `T` is a union of blocks of `S`. -/
def tolLe {P : Type*} (S T : Set (P × P)) : Prop :=
  (∀ B₁ ∈ blocks P S, ∃! B₂ : Set P, B₂ ∈ blocks P T ∧ B₁ ⊆ B₂) ∧
    (∀ B₂ ∈ blocks P T, ∃ 𝒜 ⊆ blocks P S, B₂ = ⋃₀ 𝒜)

/-- Unfolding characterization of `tolLe`. -/
theorem tolLe_def {P : Type*} {S T : Set (P × P)} :
    tolLe S T ↔
      (∀ B₁ ∈ blocks P S, ∃! B₂ : Set P, B₂ ∈ blocks P T ∧ B₁ ⊆ B₂) ∧
        (∀ B₂ ∈ blocks P T, ∃ 𝒜 ⊆ blocks P S, B₂ = ⋃₀ 𝒜) := by
  rfl

/-- Under `tolLe S T`, every block `B₁ ∈ blocks P S` is contained in a unique block
`B₂ ∈ blocks P T`. -/
theorem tolLe_existsUnique_block {P : Type*} {S T : Set (P × P)} (hST : tolLe S T) {B₁ : Set P}
    (hB₁ : B₁ ∈ blocks P S) : ∃! B₂ : Set P, B₂ ∈ blocks P T ∧ B₁ ⊆ B₂ :=
  (tolLe_def.mp hST).1 B₁ hB₁

/-- Under `tolLe S T`, any two blocks of `T` containing the same block `B₁` of `S` are equal. -/
theorem tolLe_eq_of_subset {P : Type*} {S T : Set (P × P)} (hST : tolLe S T)
    {B₁ B₂ B₂' : Set P} (hB₁ : B₁ ∈ blocks P S) (hB₂ : B₂ ∈ blocks P T)
    (hB₂' : B₂' ∈ blocks P T) (hsub : B₁ ⊆ B₂) (hsub' : B₁ ⊆ B₂') : B₂ = B₂' :=
  (tolLe_existsUnique_block hST hB₁).unique ⟨hB₂, hsub⟩ ⟨hB₂', hsub'⟩

/-- Under `tolLe S T`, every block `B₂ ∈ blocks P T` is the union `⋃₀ 𝒜` of some family
`𝒜 ⊆ blocks P S`. -/
theorem tolLe_exists_sUnion_blocks {P : Type*} {S T : Set (P × P)} (hST : tolLe S T) {B₂ : Set P}
    (hB₂ : B₂ ∈ blocks P T) : ∃ 𝒜 ⊆ blocks P S, B₂ = ⋃₀ 𝒜 :=
  (tolLe_def.mp hST).2 B₂ hB₂

/-- Under `tolLe S T`, every block `B₂ ∈ blocks P T` equals the union of all blocks of `S`
contained in `B₂`. -/
theorem tolLe_sUnion_subblocks {P : Type*} {S T : Set (P × P)} (hST : tolLe S T) {B₂ : Set P}
    (hB₂ : B₂ ∈ blocks P T) : B₂ = ⋃₀ {B₁ ∈ blocks P S | B₁ ⊆ B₂} := by
  obtain ⟨𝒜, h𝒜S, hB₂_eq⟩ := tolLe_exists_sUnion_blocks hST hB₂
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.sUnion_subset fun _ h ↦ h.2)
  rw [hB₂_eq, Set.mem_sUnion] at hx
  obtain ⟨B₁, hB₁𝒜, hxB₁⟩ := hx
  refine Set.mem_sUnion.mpr ⟨B₁, ⟨h𝒜S hB₁𝒜, ?_⟩, hxB₁⟩
  rw [hB₂_eq]
  exact Set.subset_sUnion_of_mem hB₁𝒜

/-- Equivalent characterization of `tolLe S T` replacing existential block families by the canonical
family `{B₁ ∈ blocks P S | B₁ ⊆ B₂}` of `S`-subblocks. -/
theorem tolLe_iff_sUnion_subblocks {P : Type*} {S T : Set (P × P)} :
    tolLe S T ↔
      (∀ B₁ ∈ blocks P S, ∃! B₂ : Set P, B₂ ∈ blocks P T ∧ B₁ ⊆ B₂) ∧
        (∀ B₂ ∈ blocks P T, B₂ = ⋃₀ {B₁ ∈ blocks P S | B₁ ⊆ B₂}) := by
  refine ⟨fun hST ↦ ⟨(tolLe_def.mp hST).1, fun _ hB₂ ↦ tolLe_sUnion_subblocks hST hB₂⟩, ?_⟩
  rintro ⟨h₁, h₂⟩
  exact tolLe_def.mpr ⟨h₁, fun B₂ hB₂ ↦ ⟨{B₁ ∈ blocks P S | B₁ ⊆ B₂}, fun _ h ↦ h.1, h₂ B₂ hB₂⟩⟩

/-- If `S` is reflexive and symmetric and every block of `S` is contained in some block of `T`,
then `S ⊆ T`. -/
theorem subset_of_forall_exists_block_superset {P : Type*} {S T : Set (P × P)}
    (hRefl : isRelRefl S) (hSymm : isRelSymm S)
    (h : ∀ B₁ ∈ blocks P S, ∃ B₂ ∈ blocks P T, B₁ ⊆ B₂) : S ⊆ T := by
  rintro ⟨x, y⟩ hxy
  obtain ⟨B₁, hB₁, hx, hy⟩ := exists_block_pair_of_mem hRefl hSymm hxy
  obtain ⟨B₂, hB₂, hB₁₂⟩ := h B₁ hB₁
  exact pair_mem_of_isBlock (mem_blocks_iff.mp hB₂) (hB₁₂ hx) (hB₁₂ hy)

/-- For any tolerance `S ∈ tol P` on a poset `P`, `tolLe S T` implies `S ⊆ T`. -/
theorem tolLe_subset {P : Type*} [PartialOrder P] {S T : Set (P × P)} (hS : S ∈ tol P)
    (hST : tolLe S T) : S ⊆ T := by
  have hTol : isTolerance S := mem_tol_iff.mp hS
  refine subset_of_forall_exists_block_superset (isTolerance_refl hTol) (isTolerance_symm hTol)
    fun B₁ hB₁ ↦ ?_
  obtain ⟨B₂, ⟨hB₂, hsub⟩, _⟩ := tolLe_existsUnique_block hST hB₁
  exact ⟨B₂, hB₂, hsub⟩

/-- If `S ∈ tol P` and `tolLe S T`, then `T` is reflexive. -/
theorem isRelRefl_of_tolLe {P : Type*} [PartialOrder P] {S T : Set (P × P)} (hS : S ∈ tol P)
    (hST : tolLe S T) : isRelRefl T := by
  have hReflS : isRelRefl S := isTolerance_refl (mem_tol_iff.mp hS)
  have hSub : S ⊆ T := tolLe_subset hS hST
  exact isRelRefl_def.mpr fun x ↦ hSub (isRelRefl_def.mp hReflS x)

/-- Reflexivity of `tolLe` on arbitrary binary relations. -/
@[simp]
theorem tolLe_refl {P : Type*} (S : Set (P × P)) : tolLe S S := by
  rw [tolLe_def]
  refine ⟨fun B₁ hB₁ ↦ ⟨B₁, ⟨hB₁, Set.Subset.rfl⟩, ?_⟩, fun B₂ hB₂ ↦ ?_⟩
  · rintro B₂ ⟨hB₂, hsub⟩
    exact (eq_of_mem_blocks_of_subset hB₁ hB₂ hsub).symm
  · exact ⟨{B₂}, Set.singleton_subset_iff.mpr hB₂, (Set.sUnion_singleton B₂).symm⟩

/-- Antisymmetry of `tolLe` on tolerances `S, T ∈ tol P` of a poset `P`. -/
theorem tolLe_antisymm {P : Type*} [PartialOrder P] {S T : Set (P × P)} (hS : S ∈ tol P)
    (hT : T ∈ tol P) (hST : tolLe S T) (hTS : tolLe T S) : S = T :=
  Set.Subset.antisymm (tolLe_subset hS hST) (tolLe_subset hT hTS)

end ToleranceOrder

/-! ### Quotient Relation `quotientRel` ($T / S$) and Basic Properties -/

section QuotientRelation

/-- The quotient binary relation $T / S$ on the quotient poset $\mathbf{P} / S$
(`QuotientPoset P S hS`), under which `(B₁, B₂) ∈ T / S` holds if and only if there exists a block
`B₃ ∈ blocks P T` containing both `B₁.carrier` and `B₂.carrier`. -/
def quotientRel {P : Type*} [PartialOrder P] {S : Set (P × P)} (hS : S ∈ tol P)
    (T : Set (P × P)) : Set (QuotientPoset P S hS × QuotientPoset P S hS) :=
  {p | ∃ B₃ ∈ blocks P T, p.1.carrier ⊆ B₃ ∧ p.2.carrier ⊆ B₃}

/-- Unfolding definition of `quotientRel`. -/
theorem quotientRel_def {P : Type*} [PartialOrder P] {S : Set (P × P)} (hS : S ∈ tol P)
    (T : Set (P × P)) :
    quotientRel hS T = {p | ∃ B₃ ∈ blocks P T, p.1.carrier ⊆ B₃ ∧ p.2.carrier ⊆ B₃} := by
  rfl

/-- Membership characterization for `quotientRel hS T` on pairs of `S`-blocks. -/
@[simp]
theorem mem_quotientRel_iff {P : Type*} [PartialOrder P] {S : Set (P × P)} {hS : S ∈ tol P}
    {T : Set (P × P)} {B₁ B₂ : QuotientPoset P S hS} :
    (B₁, B₂) ∈ quotientRel hS T ↔ ∃ B₃ ∈ blocks P T, B₁.carrier ⊆ B₃ ∧ B₂.carrier ⊆ B₃ := by
  rfl

/-- For `S ∈ tol P` with `tolLe S T`, the quotient relation `quotientRel hS T` on
`QuotientPoset P S hS` is reflexive. -/
theorem isRelRefl_quotientRel {P : Type*} [PartialOrder P] {S T : Set (P × P)} (hS : S ∈ tol P)
    (hST : tolLe S T) : isRelRefl (quotientRel hS T) := by
  rw [isRelRefl_def]
  intro B₁
  rw [mem_quotientRel_iff]
  obtain ⟨B₂, ⟨hB₂, hsub⟩, _⟩ := tolLe_existsUnique_block hST B₁.carrier_mem_blocks
  exact ⟨B₂, hB₂, hsub, hsub⟩

/-- For any `S ∈ tol P` and `T : Set (P × P)`, the quotient relation `quotientRel hS T` on
`QuotientPoset P S hS` is symmetric. -/
@[simp]
theorem isRelSymm_quotientRel {P : Type*} [PartialOrder P] {S T : Set (P × P)} (hS : S ∈ tol P) :
    isRelSymm (quotientRel hS T) := by
  rw [isRelSymm_def]
  intro B₁ B₂ h
  rw [mem_quotientRel_iff] at h ⊢
  obtain ⟨B₃, hB₃, h₁, h₂⟩ := h
  exact ⟨B₃, hB₃, h₂, h₁⟩

/-- For `S ∈ tol P` with `tolLe S T`, the quotient relation `quotientRel hS T` is both reflexive
and symmetric. -/
theorem isRelRefl_and_isRelSymm_quotientRel {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hST : tolLe S T) :
    isRelRefl (quotientRel hS T) ∧ isRelSymm (quotientRel hS T) :=
  ⟨isRelRefl_quotientRel hS hST, isRelSymm_quotientRel hS⟩

/-- For `S ∈ tol P` with `tolLe S T`, the quotient relation `quotientRel hS T` is transitive,
since the middle `S`-block is contained in a unique `T`-block. -/
theorem isRelTrans_quotientRel_of_tolLe {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hST : tolLe S T) : isRelTrans (quotientRel hS T) := by
  rw [isRelTrans_def]
  intro B₁ B₂ B₃ h₁₂ h₂₃
  rw [mem_quotientRel_iff] at h₁₂ h₂₃ ⊢
  obtain ⟨C₁, hC₁, hB₁C₁, hB₂C₁⟩ := h₁₂
  obtain ⟨C₂, hC₂, hB₂C₂, hB₃C₂⟩ := h₂₃
  have hC_eq : C₁ = C₂ :=
    tolLe_eq_of_subset hST B₂.carrier_mem_blocks hC₁ hC₂ hB₂C₁ hB₂C₂
  exact ⟨C₁, hC₁, hB₁C₁, hC_eq ▸ hB₃C₂⟩

end QuotientRelation

/-! ### Embedding $P / T \hookrightarrow (P / S) / (T / S)$ and Cardinal Bound -/

section QuotientEmbedding

/-- For a subset `B₁ : Set P`, the set `{B₂ ∈ P / S | B₂ ⊆ B₁}` of elements of
`QuotientPoset P S hS` whose underlying block is contained in `B₁`. -/
def subblocksSet {P : Type*} [PartialOrder P] {S : Set (P × P)} (hS : S ∈ tol P)
    (B₁ : Set P) : Set (QuotientPoset P S hS) :=
  {B₂ | B₂.carrier ⊆ B₁}

/-- Unfolding definition of `subblocksSet`. -/
theorem subblocksSet_def {P : Type*} [PartialOrder P] {S : Set (P × P)} (hS : S ∈ tol P)
    (B₁ : Set P) : subblocksSet hS B₁ = {B₂ | B₂.carrier ⊆ B₁} := by
  rfl

/-- Membership characterization for `subblocksSet hS B₁`. -/
@[simp]
theorem mem_subblocksSet_iff {P : Type*} [PartialOrder P] {S : Set (P × P)} {hS : S ∈ tol P}
    {B₁ : Set P} {B₂ : QuotientPoset P S hS} :
    B₂ ∈ subblocksSet hS B₁ ↔ B₂.carrier ⊆ B₁ := by
  rfl

/-- Under `S ∈ tol P` and `tolLe S T`, for every block `B₁ ∈ blocks P T` the set
`subblocksSet hS B₁` of `S`-subblocks of `B₁` is nonempty. -/
theorem subblocksSet_nonempty {P : Type*} [PartialOrder P] {S T : Set (P × P)} (hS : S ∈ tol P)
    (hST : tolLe S T) {B₁ : Set P} (hB₁ : B₁ ∈ blocks P T) :
    (subblocksSet hS B₁).Nonempty := by
  by_cases hne : Nonempty P
  · obtain ⟨x, hx⟩ := block_nonempty_of_nonempty (isRelRefl_of_tolLe hS hST) hB₁
    rw [tolLe_sUnion_subblocks hST hB₁, Set.mem_sUnion] at hx
    obtain ⟨C, ⟨hCS, hCB₁⟩, _⟩ := hx
    exact ⟨⟨C, mem_blocks_iff.mp hCS⟩, mem_subblocksSet_iff.mpr hCB₁⟩
  · rw [not_nonempty_iff] at hne
    obtain ⟨B₂⟩ := ( inferInstance : Nonempty (QuotientPoset P S hS) )
    exact ⟨B₂, mem_subblocksSet_iff.mpr fun x _ ↦ IsEmpty.elim hne x⟩

/-- Under `S ∈ tol P` and `tolLe S T`, for every block `B₁ ∈ blocks P T` the family
`subblocksSet hS B₁` is a block of the quotient relation `quotientRel hS T` on
`QuotientPoset P S hS`. -/
theorem isBlock_subblocksSet {P : Type*} [PartialOrder P] {S T : Set (P × P)} (hS : S ∈ tol P)
    (hST : tolLe S T) {B₁ : Set P} (hB₁ : B₁ ∈ blocks P T) :
    isBlock (quotientRel hS T) (subblocksSet hS B₁) := by
  rw [isBlock_iff]
  refine ⟨?_, fun 𝒞 h𝒞 hsub ↦ Set.Subset.antisymm (fun B₄ hB₄𝒞 ↦ ?_) hsub⟩
  · rintro ⟨B₂, B₃⟩ ⟨hB₂, hB₃⟩
    rw [mem_subblocksSet_iff] at hB₂ hB₃
    exact mem_quotientRel_iff.mpr ⟨B₁, hB₁, hB₂, hB₃⟩
  · obtain ⟨B₅, hB₅⟩ := subblocksSet_nonempty hS hST hB₁
    have h₄₅ : (B₄, B₅) ∈ quotientRel hS T := h𝒞 ⟨hB₄𝒞, hsub hB₅⟩
    obtain ⟨B₆, hB₆, hB₄₆, hB₅₆⟩ := mem_quotientRel_iff.mp h₄₅
    have hB₁_eq_B₆ : B₁ = B₆ :=
      tolLe_eq_of_subset hST B₅.carrier_mem_blocks hB₁ hB₆
        (mem_subblocksSet_iff.mp hB₅) hB₅₆
    exact mem_subblocksSet_iff.mpr (hB₁_eq_B₆ ▸ hB₄₆)

/-- `blocks`-membership form of `isBlock_subblocksSet`. -/
theorem subblocksSet_mem_blocks {P : Type*} [PartialOrder P] {S T : Set (P × P)} (hS : S ∈ tol P)
    (hST : tolLe S T) {B₁ : Set P} (hB₁ : B₁ ∈ blocks P T) :
    subblocksSet hS B₁ ∈ blocks (QuotientPoset P S hS) (quotientRel hS T) :=
  mem_blocks_iff.mpr (isBlock_subblocksSet hS hST hB₁)

/-- Under `S ∈ tol P` and `tolLe S T`, the union of the carriers of all `B₂ ∈ subblocksSet hS B₁`
recovers `B₁` for every `B₁ ∈ blocks P T`. -/
theorem biUnion_carrier_subblocksSet {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hST : tolLe S T) {B₁ : Set P} (hB₁ : B₁ ∈ blocks P T) :
    (⋃ B₂ ∈ subblocksSet hS B₁, B₂.carrier) = B₁ := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun _ hB₂ ↦ mem_subblocksSet_iff.mp hB₂) ?_
  intro x hx
  rw [tolLe_sUnion_subblocks hST hB₁, Set.mem_sUnion] at hx
  obtain ⟨C, ⟨hCS, hCB₁⟩, hxC⟩ := hx
  exact Set.mem_biUnion (x := (⟨C, mem_blocks_iff.mp hCS⟩ : QuotientPoset P S hS))
    (mem_subblocksSet_iff.mpr hCB₁) hxC

/-- Under `S ∈ tol P` and `tolLe S T`, `subblocksSet hS` is injective on `blocks P T`. -/
theorem subblocksSet_injective_on_blocks {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hST : tolLe S T) :
    Set.InjOn (subblocksSet hS) (blocks P T) := by
  intro B₁ hB₁ B₁' hB₁' heq
  rw [← biUnion_carrier_subblocksSet hS hST hB₁, ← biUnion_carrier_subblocksSet hS hST hB₁', heq]

/-- If `S ∈ tol P`, `tolLe S T`, and `quotientRel hS T` satisfies the four poset tolerance
conditions (`posetToleranceConds`), then `quotientRel hS T` is a tolerance on
`QuotientPoset P S hS`. -/
theorem quotientRel_mem_tol {P : Type*} [PartialOrder P] {S T : Set (P × P)} (hS : S ∈ tol P)
    (hST : tolLe S T) (hConds : posetToleranceConds (quotientRel hS T)) :
    quotientRel hS T ∈ tol (QuotientPoset P S hS) :=
  mem_tol_iff.mpr (isTolerance_mk (isRelRefl_quotientRel hS hST) (isRelSymm_quotientRel hS) hConds)

/-- Whenever `S ∈ tol P`, `tolLe S T`, and `quotientRel hS T ∈ tol (QuotientPoset P S hS)`, the
quotient relation `quotientRel hS T` is in fact a congruence on `QuotientPoset P S hS`. -/
theorem quotientRel_mem_con_of_mem_tol {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hST : tolLe S T)
    (hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS)) :
    quotientRel hS T ∈ con (QuotientPoset P S hS) :=
  mem_con_iff.mpr
    (isCongruence_def.mpr ⟨mem_tol_iff.mp hTS, isRelTrans_quotientRel_of_tolLe hS hST⟩)

/-- Canonical embedding $f : P / T \to (P / S) / (T / S)$ sending a `T`-block `B₁` to the
`(T / S)`-block `subblocksSet hS B₁.carrier = {B₂ ∈ P / S | B₂ ⊆ B₁}`. -/
def quotientToIteratedQuotient {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hT : T ∈ tol P) (hST : tolLe S T)
    {hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS)}
    (B₁ : QuotientPoset P T hT) :
    QuotientPoset (QuotientPoset P S hS) (quotientRel hS T) hTS :=
  ⟨subblocksSet hS B₁.carrier, isBlock_subblocksSet hS hST B₁.carrier_mem_blocks⟩

/-- Unfolding definition of `quotientToIteratedQuotient`. -/
theorem quotientToIteratedQuotient_def {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hT : T ∈ tol P) (hST : tolLe S T)
    {hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS)}
    (B₁ : QuotientPoset P T hT) :
    quotientToIteratedQuotient (hTS := hTS) hS hT hST B₁ =
      ⟨subblocksSet hS B₁.carrier, isBlock_subblocksSet hS hST B₁.carrier_mem_blocks⟩ := by
  rfl

/-- Underlying carrier of `quotientToIteratedQuotient hS hT hST B₁`. -/
@[simp]
theorem carrier_quotientToIteratedQuotient {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    {hS : S ∈ tol P} {hT : T ∈ tol P} {hST : tolLe S T}
    {hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS)}
    (B₁ : QuotientPoset P T hT) :
    (quotientToIteratedQuotient (hTS := hTS) hS hT hST B₁).carrier =
      subblocksSet hS B₁.carrier := by
  rfl

/-- Injectivity of the canonical map `quotientToIteratedQuotient` from `QuotientPoset P T hT` into
`QuotientPoset (QuotientPoset P S hS) (quotientRel hS T) hTS`. -/
theorem quotientToIteratedQuotient_injective {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hT : T ∈ tol P) (hST : tolLe S T)
    {hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS)} :
    Function.Injective (quotientToIteratedQuotient (hTS := hTS) hS hT hST) := by
  intro B₁ B₂ h
  have hcar : subblocksSet hS B₁.carrier = subblocksSet hS B₂.carrier :=
    congrArg QuotientPoset.carrier h
  exact QuotientPoset.ext
    (subblocksSet_injective_on_blocks hS hST B₁.carrier_mem_blocks B₂.carrier_mem_blocks hcar)

/-- If `S, T ∈ tol P` satisfy `tolLe S T` and `quotientRel hS T` satisfies conditions (1)–(4)
(`posetToleranceConds`), then the cardinality of `P / T` does not exceed the cardinality of
`(P / S) / (T / S)`. -/
theorem card_quotientPoset_le_iteratedQuotient {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hT : T ∈ tol P) (hST : tolLe S T)
    (hConds : posetToleranceConds (quotientRel hS T)) :
    Cardinal.mk (QuotientPoset P T hT) ≤
      Cardinal.mk
        (QuotientPoset (QuotientPoset P S hS) (quotientRel hS T)
          (quotientRel_mem_tol hS hST hConds)) :=
  Cardinal.mk_le_of_injective
    (quotientToIteratedQuotient_injective hS hT hST
      (hTS := quotientRel_mem_tol hS hST hConds))

/-- Set-level cardinal inequality `|P / T| ≤ |(P / S) / (T / S)|` on block sets whenever
`S ∈ tol P` and `tolLe S T`. -/
theorem card_blocks_le_iterated_blocks {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hST : tolLe S T) :
    Cardinal.mk (blocks P T) ≤
      Cardinal.mk (blocks (QuotientPoset P S hS) (quotientRel hS T)) := by
  refine Cardinal.mk_le_of_injective
    (f := fun B : blocks P T ↦ ⟨subblocksSet hS B.1, subblocksSet_mem_blocks hS hST B.2⟩) ?_
  intro B₁ B₂ h
  exact Subtype.ext
    (subblocksSet_injective_on_blocks hS hST B₁.2 B₂.2 (congrArg Subtype.val h))

end QuotientEmbedding

/-! ### Bijective Order-Preserving Homomorphism $(\mathbf{P} / S) / (T / S) \to \mathbf{P} / T$ -/

section IteratedQuotientHomomorphism

/-- Every block `𝒟` of `quotientRel hS T` on `QuotientPoset P S hS` (for `S ∈ tol P` and
`tolLe S T`) has the form `subblocksSet hS B` for some `B ∈ blocks P T`. -/
theorem exists_subblocksSet_eq_of_mem_blocks {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hST : tolLe S T) {𝒟 : Set (QuotientPoset P S hS)}
    (h𝒟 : 𝒟 ∈ blocks (QuotientPoset P S hS) (quotientRel hS T)) :
    ∃ B ∈ blocks P T, 𝒟 = subblocksSet hS B := by
  obtain ⟨C₀, hC₀⟩ := block_nonempty_of_nonempty (isRelRefl_quotientRel hS hST) h𝒟
  have h𝒟_eq : 𝒟 = {C : QuotientPoset P S hS | (C₀, C) ∈ quotientRel hS T} :=
    eq_equivClass_of_mem_blocks (isRelSymm_quotientRel hS)
      (isRelTrans_quotientRel_of_tolLe hS hST) h𝒟 hC₀
  obtain ⟨B, ⟨hB, hC₀B⟩, hB_uniq⟩ := tolLe_existsUnique_block hST C₀.carrier_mem_blocks
  refine ⟨B, hB, ?_⟩
  rw [h𝒟_eq]
  ext C
  simp only [Set.mem_ofPred_eq, mem_quotientRel_iff, mem_subblocksSet_iff]
  refine ⟨?_, fun hCB ↦ ⟨B, hB, hC₀B, hCB⟩⟩
  rintro ⟨B', hB', hC₀B', hCB'⟩
  have hBB' : B' = B := hB_uniq B' ⟨hB', hC₀B'⟩
  exact hBB' ▸ hCB'

/-- Under `S ∈ tol P` and `tolLe S T`, the blocks of `quotientRel hS T` on `QuotientPoset P S hS`
are precisely the sets `subblocksSet hS B` for `B ∈ blocks P T`. -/
theorem blocks_quotientRel_eq_image_subblocksSet {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hST : tolLe S T) :
    blocks (QuotientPoset P S hS) (quotientRel hS T) = subblocksSet hS '' blocks P T := by
  ext 𝒟
  simp only [Set.mem_image]
  refine ⟨fun h𝒟 ↦ ?_, ?_⟩
  · obtain ⟨B, hB, rfl⟩ := exists_subblocksSet_eq_of_mem_blocks hS hST h𝒟
    exact ⟨B, hB, rfl⟩
  · rintro ⟨B, hB, rfl⟩
    exact subblocksSet_mem_blocks hS hST hB

/-- For any element `𝒟` of the iterated quotient poset
`QuotientPoset (QuotientPoset P S hS) (quotientRel hS T) hTS` (with `S ∈ tol P` and `tolLe S T`),
the union `⋃ C ∈ 𝒟.carrier, C.carrier` of its constituent `S`-blocks is a block of `T`. -/
theorem sUnion_carrier_mem_blocks {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hST : tolLe S T)
    {hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS)}
    (𝒟 : QuotientPoset (QuotientPoset P S hS) (quotientRel hS T) hTS) :
    (⋃ C ∈ 𝒟.carrier, C.carrier) ∈ blocks P T := by
  obtain ⟨B, hB, h𝒟_eq⟩ := exists_subblocksSet_eq_of_mem_blocks hS hST 𝒟.carrier_mem_blocks
  rw [h𝒟_eq, biUnion_carrier_subblocksSet hS hST hB]
  exact hB

/-- Canonical map $f : (P / S) / (T / S) \to P / T$ sending a block `𝒟` of `T / S` to the union
`⋃ C ∈ 𝒟.carrier, C.carrier` of all `S`-blocks belonging to `𝒟`. -/
def iteratedQuotientToQuotient {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hT : T ∈ tol P) (hST : tolLe S T)
    (hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS))
    (𝒟 : QuotientPoset (QuotientPoset P S hS) (quotientRel hS T) hTS) :
    QuotientPoset P T hT :=
  ⟨⋃ C ∈ 𝒟.carrier, C.carrier, mem_blocks_iff.mp (sUnion_carrier_mem_blocks hS hST 𝒟)⟩

/-- Unfolding definition of `iteratedQuotientToQuotient`. -/
theorem iteratedQuotientToQuotient_def {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hT : T ∈ tol P) (hST : tolLe S T)
    (hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS))
    (𝒟 : QuotientPoset (QuotientPoset P S hS) (quotientRel hS T) hTS) :
    iteratedQuotientToQuotient hS hT hST hTS 𝒟 =
      ⟨⋃ C ∈ 𝒟.carrier, C.carrier, mem_blocks_iff.mp (sUnion_carrier_mem_blocks hS hST 𝒟)⟩ := by
  rfl

/-- Underlying carrier of `iteratedQuotientToQuotient hS hT hST hTS 𝒟`. -/
@[simp]
theorem carrier_iteratedQuotientToQuotient {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    {hS : S ∈ tol P} {hT : T ∈ tol P} {hST : tolLe S T}
    {hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS)}
    (𝒟 : QuotientPoset (QuotientPoset P S hS) (quotientRel hS T) hTS) :
    (iteratedQuotientToQuotient hS hT hST hTS 𝒟).carrier = ⋃ C ∈ 𝒟.carrier, C.carrier := by
  rfl

/-- `iteratedQuotientToQuotient` is a left inverse to `quotientToIteratedQuotient`. -/
@[simp]
theorem iteratedQuotientToQuotient_quotientToIteratedQuotient {P : Type*} [PartialOrder P]
    {S T : Set (P × P)} {hS : S ∈ tol P} {hT : T ∈ tol P} {hST : tolLe S T}
    {hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS)}
    (B₁ : QuotientPoset P T hT) :
    iteratedQuotientToQuotient hS hT hST hTS
      (quotientToIteratedQuotient (hTS := hTS) hS hT hST B₁) = B₁ := by
  apply QuotientPoset.ext
  rw [carrier_iteratedQuotientToQuotient, carrier_quotientToIteratedQuotient]
  exact biUnion_carrier_subblocksSet hS hST B₁.carrier_mem_blocks

/-- `quotientToIteratedQuotient` is a left inverse to `iteratedQuotientToQuotient`. -/
@[simp]
theorem quotientToIteratedQuotient_iteratedQuotientToQuotient {P : Type*} [PartialOrder P]
    {S T : Set (P × P)} {hS : S ∈ tol P} {hT : T ∈ tol P} {hST : tolLe S T}
    {hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS)}
    (𝒟 : QuotientPoset (QuotientPoset P S hS) (quotientRel hS T) hTS) :
    quotientToIteratedQuotient (hTS := hTS) hS hT hST
      (iteratedQuotientToQuotient hS hT hST hTS 𝒟) = 𝒟 := by
  obtain ⟨B, hB, h𝒟_eq⟩ := exists_subblocksSet_eq_of_mem_blocks hS hST 𝒟.carrier_mem_blocks
  apply QuotientPoset.ext
  rw [carrier_quotientToIteratedQuotient, carrier_iteratedQuotientToQuotient, h𝒟_eq,
    biUnion_carrier_subblocksSet hS hST hB]

/-- Canonical equivalence of types between the iterated quotient `(P / S) / (T / S)` and `P / T`
given by `iteratedQuotientToQuotient` and `quotientToIteratedQuotient`. -/
def iteratedQuotientEquivQuotient {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hT : T ∈ tol P) (hST : tolLe S T)
    (hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS)) :
    QuotientPoset (QuotientPoset P S hS) (quotientRel hS T) hTS ≃ QuotientPoset P T hT where
  toFun := iteratedQuotientToQuotient hS hT hST hTS
  invFun := quotientToIteratedQuotient (hTS := hTS) hS hT hST
  left_inv := quotientToIteratedQuotient_iteratedQuotientToQuotient
  right_inv := iteratedQuotientToQuotient_quotientToIteratedQuotient

/-- Evaluation of `iteratedQuotientEquivQuotient` on `𝒟`. -/
@[simp]
theorem iteratedQuotientEquivQuotient_apply {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    {hS : S ∈ tol P} {hT : T ∈ tol P} {hST : tolLe S T}
    {hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS)}
    (𝒟 : QuotientPoset (QuotientPoset P S hS) (quotientRel hS T) hTS) :
    iteratedQuotientEquivQuotient hS hT hST hTS 𝒟 =
      iteratedQuotientToQuotient hS hT hST hTS 𝒟 := by
  rfl

/-- Evaluation of `(iteratedQuotientEquivQuotient hS hT hST hTS).symm` on `B₁`. -/
@[simp]
theorem iteratedQuotientEquivQuotient_symm_apply {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    {hS : S ∈ tol P} {hT : T ∈ tol P} {hST : tolLe S T}
    {hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS)}
    (B₁ : QuotientPoset P T hT) :
    (iteratedQuotientEquivQuotient hS hT hST hTS).symm B₁ =
      quotientToIteratedQuotient (hTS := hTS) hS hT hST B₁ := by
  rfl

/-- Bijectivity of `iteratedQuotientToQuotient` from `(P / S) / (T / S)` onto `P / T`. -/
theorem iteratedQuotientToQuotient_bijective {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hT : T ∈ tol P) (hST : tolLe S T)
    (hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS)) :
    Function.Bijective (iteratedQuotientToQuotient hS hT hST hTS) :=
  (iteratedQuotientEquivQuotient hS hT hST hTS).bijective

/-- Monotonicity (order preservation with respect to `blockLe`) of `iteratedQuotientToQuotient`
from `(P / S) / (T / S)` to `P / T`. -/
theorem iteratedQuotientToQuotient_monotone {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hT : T ∈ tol P) (hST : tolLe S T)
    (hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS)) :
    Monotone (iteratedQuotientToQuotient hS hT hST hTS) := by
  intro 𝒟₁ 𝒟₂ h₁₂
  rw [QuotientPoset.le_iff, blockLe_def] at h₁₂
  rw [QuotientPoset.le_iff, carrier_iteratedQuotientToQuotient,
    carrier_iteratedQuotientToQuotient, blockLe_def]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [Set.mem_iUnion₂] at ha
    obtain ⟨B₃, hB₃, haB₃⟩ := ha
    obtain ⟨B₄, hB₄, hB₃₄⟩ := h₁₂.1 B₃ hB₃
    rw [QuotientPoset.le_iff, blockLe_def] at hB₃₄
    obtain ⟨b, hbB₄, hab⟩ := hB₃₄.1 a haB₃
    exact ⟨b, Set.mem_biUnion hB₄ hbB₄, hab⟩
  · rw [Set.mem_iUnion₂] at hb
    obtain ⟨B₄, hB₄, hbB₄⟩ := hb
    obtain ⟨B₃, hB₃, hB₃₄⟩ := h₁₂.2 B₄ hB₄
    rw [QuotientPoset.le_iff, blockLe_def] at hB₃₄
    obtain ⟨a, haB₃, hab⟩ := hB₃₄.2 b hbB₄
    exact ⟨a, Set.mem_biUnion hB₃ haB₃, hab⟩

/-- If the inverse map `quotientToIteratedQuotient` is also monotone, then
`iteratedQuotientToQuotient` upgrades to an order isomorphism
`(P / S) / (T / S) ≃o P / T`. -/
def iteratedQuotientOrderIsoOfMonotoneInv {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ tol P) (hT : T ∈ tol P) (hST : tolLe S T)
    (hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS))
    (hMono : Monotone (quotientToIteratedQuotient (hTS := hTS) hS hT hST)) :
    QuotientPoset (QuotientPoset P S hS) (quotientRel hS T) hTS ≃o QuotientPoset P T hT where
  toEquiv := iteratedQuotientEquivQuotient hS hT hST hTS
  map_rel_iff' :=
    ⟨fun h ↦ by
      simpa only [iteratedQuotientEquivQuotient_apply,
        quotientToIteratedQuotient_iteratedQuotientToQuotient] using hMono h,
      fun h ↦ iteratedQuotientToQuotient_monotone hS hT hST hTS h⟩

/-- Evaluation of `iteratedQuotientOrderIsoOfMonotoneInv` on `𝒟`. -/
@[simp]
theorem iteratedQuotientOrderIsoOfMonotoneInv_apply {P : Type*} [PartialOrder P]
    {S T : Set (P × P)} {hS : S ∈ tol P} {hT : T ∈ tol P} {hST : tolLe S T}
    {hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS)}
    {hMono : Monotone (quotientToIteratedQuotient (hTS := hTS) hS hT hST)}
    (𝒟 : QuotientPoset (QuotientPoset P S hS) (quotientRel hS T) hTS) :
    iteratedQuotientOrderIsoOfMonotoneInv hS hT hST hTS hMono 𝒟 =
      iteratedQuotientToQuotient hS hT hST hTS 𝒟 := by
  rfl

/-- Evaluation of `(iteratedQuotientOrderIsoOfMonotoneInv hS hT hST hTS hMono).symm` on `B₁`. -/
@[simp]
theorem iteratedQuotientOrderIsoOfMonotoneInv_symm_apply {P : Type*} [PartialOrder P]
    {S T : Set (P × P)} {hS : S ∈ tol P} {hT : T ∈ tol P} {hST : tolLe S T}
    {hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS)}
    {hMono : Monotone (quotientToIteratedQuotient (hTS := hTS) hS hT hST)}
    (B₁ : QuotientPoset P T hT) :
    (iteratedQuotientOrderIsoOfMonotoneInv hS hT hST hTS hMono).symm B₁ =
      quotientToIteratedQuotient (hTS := hTS) hS hT hST B₁ := by
  rfl

/-- Bundled order-preserving homomorphism $(\mathbf{P} / S) / (T / S) \to \mathbf{P} / T$ for
congruences `S, T ∈ con P` satisfying `tolLe S T` and `T / S ∈ tol (P / S)`. -/
def iteratedQuotientOrderHom {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ con P) (hT : T ∈ con P) (hST : tolLe S T)
    (hTS : quotientRel (mem_tol_of_mem_con hS) T ∈
      tol (QuotientPoset P S (mem_tol_of_mem_con hS))) :
    QuotientPoset (QuotientPoset P S (mem_tol_of_mem_con hS))
      (quotientRel (mem_tol_of_mem_con hS) T) hTS →o
    QuotientPoset P T (mem_tol_of_mem_con hT) where
  toFun := iteratedQuotientToQuotient (mem_tol_of_mem_con hS) (mem_tol_of_mem_con hT) hST hTS
  monotone' :=
    iteratedQuotientToQuotient_monotone (mem_tol_of_mem_con hS) (mem_tol_of_mem_con hT) hST hTS

/-- Evaluation of `iteratedQuotientOrderHom` on `𝒟`. -/
@[simp]
theorem iteratedQuotientOrderHom_apply {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    {hS : S ∈ con P} {hT : T ∈ con P} {hST : tolLe S T}
    {hTS : quotientRel (mem_tol_of_mem_con hS) T ∈
      tol (QuotientPoset P S (mem_tol_of_mem_con hS))}
    (𝒟 : QuotientPoset (QuotientPoset P S (mem_tol_of_mem_con hS))
      (quotientRel (mem_tol_of_mem_con hS) T) hTS) :
    iteratedQuotientOrderHom hS hT hST hTS 𝒟 =
      iteratedQuotientToQuotient (mem_tol_of_mem_con hS) (mem_tol_of_mem_con hT) hST hTS 𝒟 := by
  rfl

/-- Underlying carrier of `iteratedQuotientOrderHom hS hT hST hTS 𝒟`. -/
theorem carrier_iteratedQuotientOrderHom_apply {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    {hS : S ∈ con P} {hT : T ∈ con P} {hST : tolLe S T}
    {hTS : quotientRel (mem_tol_of_mem_con hS) T ∈
      tol (QuotientPoset P S (mem_tol_of_mem_con hS))}
    (𝒟 : QuotientPoset (QuotientPoset P S (mem_tol_of_mem_con hS))
      (quotientRel (mem_tol_of_mem_con hS) T) hTS) :
    (iteratedQuotientOrderHom hS hT hST hTS 𝒟).carrier = ⋃ C ∈ 𝒟.carrier, C.carrier := by
  rfl

/-- Bijectivity of `iteratedQuotientOrderHom hS hT hST hTS`. -/
theorem iteratedQuotientOrderHom_bijective {P : Type*} [PartialOrder P] {S T : Set (P × P)}
    (hS : S ∈ con P) (hT : T ∈ con P) (hST : tolLe S T)
    (hTS : quotientRel (mem_tol_of_mem_con hS) T ∈
      tol (QuotientPoset P S (mem_tol_of_mem_con hS))) :
    Function.Bijective (iteratedQuotientOrderHom hS hT hST hTS) :=
  iteratedQuotientToQuotient_bijective (mem_tol_of_mem_con hS) (mem_tol_of_mem_con hT) hST hTS

/-- For any poset `P` and congruences `S, T ∈ con P` with `tolLe S T` and
`T / S ∈ tol (P / S)`, there exists a bijective order-preserving mapping from
`(P / S) / (T / S)` onto `P / T`. -/
theorem exists_bijective_orderHom_iteratedQuotient {P : Type*} [PartialOrder P]
    {S T : Set (P × P)} (hS : S ∈ con P) (hT : T ∈ con P) (hST : tolLe S T)
    (hTS : quotientRel (mem_tol_of_mem_con hS) T ∈
      tol (QuotientPoset P S (mem_tol_of_mem_con hS))) :
    ∃ f :
      QuotientPoset (QuotientPoset P S (mem_tol_of_mem_con hS))
        (quotientRel (mem_tol_of_mem_con hS) T) hTS →o
      QuotientPoset P T (mem_tol_of_mem_con hT),
      Function.Bijective f :=
  ⟨iteratedQuotientOrderHom hS hT hST hTS, iteratedQuotientOrderHom_bijective hS hT hST hTS⟩

end IteratedQuotientHomomorphism

end Papers.arxiv_2112_05580
