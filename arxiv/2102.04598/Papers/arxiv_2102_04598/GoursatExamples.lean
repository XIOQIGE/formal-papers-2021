module
/-
Source paper attribution (adapted work):
- Marius Tărnăuceanu, "Isolated subgroups of finite abelian groups",
  arXiv:2102.04598 (v1, 2021), https://arxiv.org/abs/2102.04598.
- Copyright © 2021 Marius Tărnăuceanu; licensed under CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode), provided without
  warranties (Section 5, Disclaimer of Warranties and Limitation of Liability).
- Adapted work: Lean 4 formalization modified from the preprint above; no
  endorsement by the original author is implied.
-/

public import PaperLib.GroupTheory.Subgroup.Isolated

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finiteness
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.GroupTheory.PGroup

/-!
# Goursat Subgroup Enumeration and Explicit Isolated Subgroup Counts

For a finite elementary abelian `p`-group `B` (`p` prime) paired with a finite commutative `p`-group
`A` whose prime-exponent socle `(⊤ : Subgroup A).ohm p 1` lies inside `(⊤ : Subgroup A).agemo p 1`
(such as any direct product of cyclic factors `Multiplicative (ZMod (p ^ m))` with `2 ≤ m`), the
proper isolated subgroups of `B × A` are precisely the subgroups meeting `⊥ × ⊤` trivially, i.e.,
the Goursat graph subgroups `Subgroup.graphSubgroup U φ` indexed by pairs `(U : Subgroup B)` and
`(φ : U →* A)`. When `A` is nontrivial, adjoining `⊤` yields an explicit equivalence with
`Option ((U : Subgroup B) × (U →* A))`, exact total and per-order isolated subgroup enumeration
formulas, and complete classifications for three parametric prime-power direct-product families
together with their concrete specialization at `p = 3, m = 2`.

## Main declarations

- `Papers.arxiv_2102_04598.isIsolated_prod_iff_eq_top_or_inf_prod_bot_top_eq_bot`: on `B × A`
  with `B` elementary abelian of prime exponent `p` and `A` a finite commutative `p`-group
  satisfying `(⊤).ohm p 1 ≤ (⊤).agemo p 1`, a subgroup `H ≤ B × A` is isolated iff `H = ⊤` or
  `H ⊓ Subgroup.prod ⊥ ⊤ = ⊥`.
- `Papers.arxiv_2102_04598.isolatedProdOptionEquiv`,
  `Papers.arxiv_2102_04598.isolatedProdOptionEquiv_def`,
  `Papers.arxiv_2102_04598.isolatedProdOptionEquiv_symm_none`,
  `Papers.arxiv_2102_04598.isolatedProdOptionEquiv_symm_some`: explicit equivalence between
  `{H : Subgroup (B × A) // H.IsIsolated}` and `Option ((U : Subgroup B) × (U →* A))` sending `⊤`
  to `none` and proper isolated subgroups to `some` via `Subgroup.disjointRightProdEquiv`.
- `Papers.arxiv_2102_04598.natCard_isolated_prod_eq_one_add_sum_hom`,
  `Papers.arxiv_2102_04598.natCard_isolated_prod_card_eq`: exact total count
  `1 + ∑ U : Subgroup B, Nat.card (U →* A)` and per-order count for `d < |B × A|`.
- `Papers.arxiv_2102_04598.natCard_isolated_zmod_prime_prod_pow`: total count `p + 2`,
  order-`p` count `p`, and exhaustive isolated subgroup classification for
  `Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ m))` (`p` prime, `2 ≤ m`).
- `Papers.arxiv_2102_04598.natCard_isolated_zmod_prime_prod_pow_prod_pow`: total count
  `p ^ 2 + 2`, order-`p` count `p ^ 2`, and exhaustive isolated subgroup classification for
  `Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ m)) × Multiplicative (ZMod (p ^ n))`
  (`p` prime, `2 ≤ m`, `2 ≤ n`).
- `Papers.arxiv_2102_04598.natCard_isolated_zmod_prime_prod_prime_prod_pow`: total count
  `2 * p ^ 2 + p + 2`, order-`p` count `p ^ 2 + p`, order-`p ^ 2` count `p ^ 2`, and exhaustive
  isolated subgroup classification for `Multiplicative (ZMod p) × Multiplicative (ZMod p) ×
  Multiplicative (ZMod (p ^ m))` (`p` prime, `2 ≤ m`).
- `Papers.arxiv_2102_04598.zmod_three_three_nine_goursat_witness`: concrete `[Nontrivial]`
  specialization at `p = 3, m = 2` on
  `Multiplicative (ZMod 3) × Multiplicative (ZMod 3) × Multiplicative (ZMod 9)` of order `81`
  (`23` isolated subgroups: `1` trivial, `1` whole group, `12` of order `3`, and `9` of order `9`).

## Source correspondence

Corresponds to Marius Tărnăuceanu, *Isolated subgroups of finite abelian groups*,
`arXiv:2102.04598v1` (2021), Section 2 (lines 185–194):

- Section 2, Goursat enumeration remark (lines 185–186):
  `Papers.arxiv_2102_04598.isIsolated_prod_iff_eq_top_or_inf_prod_bot_top_eq_bot`,
  `Papers.arxiv_2102_04598.isolatedProdOptionEquiv`,
  `Papers.arxiv_2102_04598.isolatedProdOptionEquiv_def`,
  `Papers.arxiv_2102_04598.isolatedProdOptionEquiv_symm_none`,
  `Papers.arxiv_2102_04598.isolatedProdOptionEquiv_symm_some`,
  `Papers.arxiv_2102_04598.natCard_isolated_prod_eq_one_add_sum_hom`,
  `Papers.arxiv_2102_04598.natCard_isolated_prod_card_eq`.
- Example 2.6, item 1 (line 189):
  `Papers.arxiv_2102_04598.natCard_isolated_zmod_prime_prod_pow`.
- Example 2.6, item 2 (line 190):
  `Papers.arxiv_2102_04598.natCard_isolated_zmod_prime_prod_pow_prod_pow`.
- Example 2.6, item 3 (line 191):
  `Papers.arxiv_2102_04598.natCard_isolated_zmod_prime_prod_prime_prod_pow`,
  `Papers.arxiv_2102_04598.zmod_three_three_nine_goursat_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_04598

/-! ### 1. Goursat Graph-Subgroup Enumeration on `B × A` -/

section GoursatProdAux

variable {p : ℕ} {B A : Type*} [CommGroup B] [CommGroup A]

private lemma isPGroup_prod_of_isElemAbelian (hB : (⊤ : Subgroup B).IsElemAbelian p)
    (hA : IsPGroup p A) : IsPGroup p (B × A) := fun x ↦ by
  obtain ⟨k, hk⟩ := hA x.2
  refine ⟨k + 1, Prod.ext ?_ ?_⟩
  · change x.1 ^ p ^ (k + 1) = 1
    rw [pow_succ', pow_mul, hB.pow_eq_one (Subgroup.mem_top x.1), one_pow]
  · change x.2 ^ p ^ (k + 1) = 1
    rw [pow_succ, pow_mul, hk, one_pow]

private lemma top_agemo_one_prod_eq_of_isElemAbelian (hB : (⊤ : Subgroup B).IsElemAbelian p) :
    (⊤ : Subgroup (B × A)).agemo p 1 = Subgroup.prod ⊥ ((⊤ : Subgroup A).agemo p 1) := by
  ext ⟨b, a⟩
  rw [Subgroup.mem_prod, Subgroup.mem_bot, Subgroup.mem_top_agemo_iff_exists_pow,
    Subgroup.mem_top_agemo_iff_exists_pow]
  refine ⟨fun ⟨⟨y₁, y₂⟩, hy⟩ ↦ ?_, fun ⟨hb, y₂, hy₂⟩ ↦ ?_⟩
  · have hfst : y₁ ^ p ^ 1 = b := congrArg Prod.fst hy
    have hsnd : y₂ ^ p ^ 1 = a := congrArg Prod.snd hy
    rw [pow_one, hB.pow_eq_one (Subgroup.mem_top y₁)] at hfst
    exact ⟨hfst.symm, y₂, hsnd⟩
  · subst hb
    exact ⟨(1, y₂), Prod.ext (one_pow _) hy₂⟩

private lemma ne_top_of_inf_prod_bot_top_eq_bot [Nontrivial A] {H : Subgroup (B × A)}
    (hH : H ⊓ Subgroup.prod ⊥ ⊤ = ⊥) : H ≠ ⊤ := by
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  intro htop
  have hmem : ((1 : B), a) ∈ H ⊓ Subgroup.prod ⊥ ⊤ :=
    ⟨htop ▸ Subgroup.mem_top _, Subgroup.mem_bot.mpr rfl, Subgroup.mem_top a⟩
  rw [hH, Subgroup.mem_bot, Prod.ext_iff] at hmem
  exact ha hmem.2

end GoursatProdAux

section GoursatProd

variable {p : ℕ} {B A : Type*} [CommGroup B] [Finite B] [CommGroup A] [Finite A]

/-- On a finite product `B × A` where `B` is elementary abelian of prime exponent `p` and `A` is a
commutative `p`-group satisfying `(⊤).ohm p 1 ≤ (⊤).agemo p 1`, a subgroup `H ≤ B × A` is isolated
if and only if either `H = ⊤` or `H` meets `⊥ × ⊤` trivially. -/
theorem isIsolated_prod_iff_eq_top_or_inf_prod_bot_top_eq_bot (hp : p.Prime)
    (hB : (⊤ : Subgroup B).IsElemAbelian p) (hA : IsPGroup p A)
    (hleA : (⊤ : Subgroup A).ohm p 1 ≤ (⊤ : Subgroup A).agemo p 1) (H : Subgroup (B × A)) :
    H.IsIsolated ↔ H = ⊤ ∨ H ⊓ Subgroup.prod ⊥ ⊤ = ⊥ := by
  have hBA : IsPGroup p (B × A) := isPGroup_prod_of_isElemAbelian hB hA
  refine ⟨fun hiso ↦ ?_, fun h ↦ ?_⟩
  · by_cases htop : H = ⊤
    · exact Or.inl htop
    · refine Or.inr (eq_bot_iff.mpr ?_)
      have hle_ohm := (hBA.lt_top_ohm_one_of_ne_top_of_isIsolated hp htop hiso).le
      have hdisj_ag :=
        ((hBA.isIsolated_iff_eq_top_or_inf_top_agemo_one_eq_bot hp).mp hiso).resolve_left htop
      rw [top_agemo_one_prod_eq_of_isElemAbelian hB] at hdisj_ag
      rintro ⟨b, a⟩ ⟨hH, hb, -⟩
      obtain rfl : b = 1 := Subgroup.mem_bot.mp hb
      have ha_pow : a ^ p ^ 1 = 1 :=
        congrArg Prod.snd (Subgroup.mem_top_ohm_iff_pow_eq_one.mp (hle_ohm hH))
      have ha_ag : a ∈ (⊤ : Subgroup A).agemo p 1 :=
        hleA (Subgroup.mem_top_ohm_iff_pow_eq_one.mpr ha_pow)
      exact hdisj_ag ▸ ⟨hH, Subgroup.mem_bot.mpr rfl, ha_ag⟩
  · rw [hBA.isIsolated_iff_eq_top_or_inf_top_agemo_one_eq_bot hp]
    rcases h with rfl | hdisj
    · exact Or.inl rfl
    · refine Or.inr (le_bot_iff.mp ?_)
      rw [top_agemo_one_prod_eq_of_isElemAbelian hB, ← hdisj]
      exact inf_le_inf_left H (Subgroup.prod_mono le_rfl le_top)

/-- Explicit equivalence between the isolated subgroups of `B × A` and
`Option ((U : Subgroup B) × (U →* A))`, sending `⊤` to `none` and every proper isolated subgroup
`H` to `some (Subgroup.disjointRightProdEquiv B A ⟨H, _⟩)`. -/
noncomputable def isolatedProdOptionEquiv [Nontrivial A] (hp : p.Prime)
    (hB : (⊤ : Subgroup B).IsElemAbelian p) (hA : IsPGroup p A)
    (hleA : (⊤ : Subgroup A).ohm p 1 ≤ (⊤ : Subgroup A).agemo p 1) :
    {H : Subgroup (B × A) // H.IsIsolated} ≃ Option ((U : Subgroup B) × (U →* A)) where
  toFun H :=
    @dite _ (H.1 = ⊤) (Classical.dec (H.1 = ⊤)) (fun _ ↦ none) fun hne ↦
      some (Subgroup.disjointRightProdEquiv B A
        ⟨H.1, ((isIsolated_prod_iff_eq_top_or_inf_prod_bot_top_eq_bot hp hB hA hleA H.1).mp
          H.2).resolve_left hne⟩)
  invFun
    | none => ⟨⊤, Subgroup.isIsolated_top⟩
    | some x =>
      ⟨Subgroup.graphSubgroup x.1 x.2,
        (isIsolated_prod_iff_eq_top_or_inf_prod_bot_top_eq_bot hp hB hA hleA _).mpr
          (Or.inr (Subgroup.graphSubgroup_inf_prod_bot_top x.1 x.2))⟩
  left_inv H := by
    dsimp only
    split_ifs with htop
    · exact Subtype.ext htop.symm
    · apply Subtype.ext
      let hdisj : H.1 ⊓ Subgroup.prod ⊥ ⊤ = ⊥ :=
        ((isIsolated_prod_iff_eq_top_or_inf_prod_bot_top_eq_bot hp hB hA hleA H.1).mp
          H.2).resolve_left htop
      change Subgroup.graphSubgroup (Subgroup.disjointRightProdEquiv B A ⟨H.1, hdisj⟩).1
        (Subgroup.disjointRightProdEquiv B A ⟨H.1, hdisj⟩).2 = H.1
      have hsymm := (Subgroup.disjointRightProdEquiv B A).symm_apply_apply ⟨H.1, hdisj⟩
      rw [Subgroup.disjointRightProdEquiv_symm_apply] at hsymm
      exact congrArg Subtype.val hsymm
  right_inv o := by
    cases o with
    | none =>
      dsimp only
      split_ifs with htop
      · rfl
      · exact (htop rfl).elim
    | some x =>
      dsimp only
      have hne : Subgroup.graphSubgroup x.1 x.2 ≠ ⊤ :=
        ne_top_of_inf_prod_bot_top_eq_bot (Subgroup.graphSubgroup_inf_prod_bot_top x.1 x.2)
      split_ifs with htop
      · exact (hne htop).elim
      · congr 1
        have hsub :
            (⟨Subgroup.graphSubgroup x.1 x.2, Subgroup.graphSubgroup_inf_prod_bot_top x.1 x.2⟩ :
              {K : Subgroup (B × A) // K ⊓ Subgroup.prod ⊥ ⊤ = ⊥}) =
              (Subgroup.disjointRightProdEquiv B A).symm x :=
          (Subgroup.disjointRightProdEquiv_symm_apply x).symm
        exact hsub ▸ (Subgroup.disjointRightProdEquiv B A).apply_symm_apply x

/-- Definitional unfolding of `isolatedProdOptionEquiv` on an isolated subgroup `H`. -/
theorem isolatedProdOptionEquiv_def [Nontrivial A] (hp : p.Prime)
    (hB : (⊤ : Subgroup B).IsElemAbelian p) (hA : IsPGroup p A)
    (hleA : (⊤ : Subgroup A).ohm p 1 ≤ (⊤ : Subgroup A).agemo p 1)
    (H : {H : Subgroup (B × A) // H.IsIsolated}) :
    isolatedProdOptionEquiv hp hB hA hleA H =
      @dite _ (H.1 = ⊤) (Classical.dec (H.1 = ⊤)) (fun _ ↦ none) fun hne ↦
        some (Subgroup.disjointRightProdEquiv B A
          ⟨H.1, ((isIsolated_prod_iff_eq_top_or_inf_prod_bot_top_eq_bot hp hB hA hleA H.1).mp
            H.2).resolve_left hne⟩) := by
  rfl

/-- `(isolatedProdOptionEquiv ...).symm` sends `none` to `⊤`. -/
@[simp]
theorem isolatedProdOptionEquiv_symm_none [Nontrivial A] (hp : p.Prime)
    (hB : (⊤ : Subgroup B).IsElemAbelian p) (hA : IsPGroup p A)
    (hleA : (⊤ : Subgroup A).ohm p 1 ≤ (⊤ : Subgroup A).agemo p 1) :
    (isolatedProdOptionEquiv hp hB hA hleA).symm none = ⟨⊤, Subgroup.isIsolated_top⟩ := by
  rfl

/-- `(isolatedProdOptionEquiv ...).symm` sends `some x` to `Subgroup.graphSubgroup`. -/
@[simp]
theorem isolatedProdOptionEquiv_symm_some [Nontrivial A] (hp : p.Prime)
    (hB : (⊤ : Subgroup B).IsElemAbelian p) (hA : IsPGroup p A)
    (hleA : (⊤ : Subgroup A).ohm p 1 ≤ (⊤ : Subgroup A).agemo p 1)
    (x : (U : Subgroup B) × (U →* A)) :
    (isolatedProdOptionEquiv hp hB hA hleA).symm (some x) =
      ⟨Subgroup.graphSubgroup x.1 x.2,
        (isIsolated_prod_iff_eq_top_or_inf_prod_bot_top_eq_bot hp hB hA hleA _).mpr
          (Or.inr (Subgroup.graphSubgroup_inf_prod_bot_top x.1 x.2))⟩ := by
  rfl

/-- Total number of isolated subgroups of `B × A` equals `1 + ∑ U : Subgroup B, Nat.card (U →* A)`
when `B` is elementary abelian of prime exponent `p` and `A` is a nontrivial finite commutative
`p`-group satisfying `(⊤).ohm p 1 ≤ (⊤).agemo p 1`. -/
theorem natCard_isolated_prod_eq_one_add_sum_hom [Nontrivial A] [Fintype (Subgroup B)]
    (hp : p.Prime) (hB : (⊤ : Subgroup B).IsElemAbelian p) (hA : IsPGroup p A)
    (hleA : (⊤ : Subgroup A).ohm p 1 ≤ (⊤ : Subgroup A).agemo p 1) :
    Nat.card {H : Subgroup (B × A) // H.IsIsolated} =
      1 + ∑ U : Subgroup B, Nat.card (U →* A) := by
  classical
  have hfinHom : ∀ U : Subgroup B, Finite (U →* A) := fun U ↦
    Finite.of_injective (fun f : U →* A ↦ (f : U → A)) DFunLike.coe_injective
  let _ : ∀ U : Subgroup B, Fintype (U →* A) := fun U ↦ @Fintype.ofFinite (U →* A) (hfinHom U)
  rw [Nat.card_congr (isolatedProdOptionEquiv hp hB hA hleA), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_sigma, add_comm 1]
  congr 1
  exact Finset.sum_congr rfl fun U _ ↦ (Nat.card_eq_fintype_card (α := U →* A)).symm

/-- For any order `d < Nat.card (B × A)`, the number of isolated subgroups of `B × A` of cardinality
`d` equals `∑ U ∈ Finset.univ.filter (fun U ↦ Nat.card U = d), Nat.card (U →* A)`. -/
theorem natCard_isolated_prod_card_eq [Nontrivial A] [Fintype (Subgroup B)] (hp : p.Prime)
    (hB : (⊤ : Subgroup B).IsElemAbelian p) (hA : IsPGroup p A)
    (hleA : (⊤ : Subgroup A).ohm p 1 ≤ (⊤ : Subgroup A).agemo p 1)
    {d : ℕ} (hd : d < Nat.card (B × A)) :
    Nat.card {H : Subgroup (B × A) // H.IsIsolated ∧ Nat.card H = d} =
      ∑ U ∈ Finset.univ.filter (fun U : Subgroup B ↦ Nat.card U = d), Nat.card (U →* A) := by
  classical
  let eOpt := isolatedProdOptionEquiv hp hB hA hleA
  have hcard_symm_some : ∀ x : (U : Subgroup B) × (U →* A),
      Nat.card ↥(eOpt.symm (some x)).1 = Nat.card x.1 := fun x ↦ by
    rw [isolatedProdOptionEquiv_symm_some, Subgroup.natCard_graphSubgroup]
  have hcard_symm_none : Nat.card ↥(eOpt.symm none).1 ≠ d := by
    rw [isolatedProdOptionEquiv_symm_none, Subgroup.card_top]
    exact hd.ne'
  let e₁ : {H : Subgroup (B × A) // H.IsIsolated ∧ Nat.card H = d} ≃
      {o : Option ((U : Subgroup B) × (U →* A)) // Nat.card ↥(eOpt.symm o).1 = d} :=
    { toFun := fun H ↦
        ⟨eOpt ⟨H.1, H.2.1⟩, by
          have h := congrArg (fun S : {K : Subgroup (B × A) // K.IsIsolated} ↦ Nat.card ↥S.1)
            (eOpt.symm_apply_apply ⟨H.1, H.2.1⟩)
          exact h.trans H.2.2⟩
      invFun := fun o ↦ ⟨(eOpt.symm o.1).1, (eOpt.symm o.1).2, o.2⟩
      left_inv := fun H ↦ by
        refine @Subtype.ext (Subgroup (B × A)) (fun K ↦ K.IsIsolated ∧ Nat.card K = d) _ _ ?_
        exact congrArg (fun S : {K : Subgroup (B × A) // K.IsIsolated} ↦ S.1)
          (eOpt.symm_apply_apply ⟨H.1, H.2.1⟩)
      right_inv := fun o ↦ Subtype.ext (eOpt.apply_symm_apply o.1) }
  let s : Finset (Subgroup B) := Finset.univ.filter (fun U : Subgroup B ↦ Nat.card U = d)
  let e₂ : {o : Option ((U : Subgroup B) × (U →* A)) // Nat.card ↥(eOpt.symm o).1 = d} ≃
      (U : ↥s) × (U.1 →* A) :=
    { toFun
        | ⟨none, h⟩ => (hcard_symm_none h).elim
        | ⟨some x, h⟩ =>
          ⟨⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcard_symm_some x).symm.trans h⟩⟩,
            x.2⟩
      invFun := fun y ↦
        ⟨some ⟨y.1.1, y.2⟩,
          (hcard_symm_some ⟨y.1.1, y.2⟩).trans (Finset.mem_filter.mp y.1.2).2⟩
      left_inv
        | ⟨none, h⟩ => (hcard_symm_none h).elim
        | ⟨some _, _⟩ => rfl
      right_inv := fun _ ↦ rfl }
  have hfinHom : ∀ U : Subgroup B, Finite (U →* A) := fun U ↦
    Finite.of_injective (fun f : U →* A ↦ (f : U → A)) DFunLike.coe_injective
  let _ : ∀ U : Subgroup B, Fintype (U →* A) := fun U ↦ @Fintype.ofFinite (U →* A) (hfinHom U)
  rw [Nat.card_congr (e₁.trans e₂), Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_coe_sort s (fun U ↦ Fintype.card (↥U →* A))]
  exact Finset.sum_congr rfl fun U _ ↦ (Nat.card_eq_fintype_card (α := ↥U →* A)).symm

end GoursatProd

/-! ### 2. Explicit Isolated Subgroup Counts for Prime-Power Direct Products -/

section Helpers

private lemma natCard_multiplicative_zmod {k : ℕ} [NeZero k] :
    Nat.card (Multiplicative (ZMod k)) = k := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private lemma nontrivial_multiplicative_zmod_pow {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    Nontrivial (Multiplicative (ZMod (p ^ m))) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  refine Finite.one_lt_card_iff_nontrivial.mp ?_
  rw [natCard_multiplicative_zmod]
  exact one_lt_pow₀ hp.one_lt (by omega)

private lemma isPGroup_multiplicative_zmod_pow {p : ℕ} (hp : p.Prime) (m : ℕ) :
    IsPGroup p (Multiplicative (ZMod (p ^ m))) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  exact IsPGroup.of_card natCard_multiplicative_zmod

private lemma isPGroup_prod {p : ℕ} {A₁ A₂ : Type*} [Group A₁] [Group A₂]
    (h₁ : IsPGroup p A₁) (h₂ : IsPGroup p A₂) : IsPGroup p (A₁ × A₂) := fun x ↦ by
  obtain ⟨k₁, hk₁⟩ := h₁ x.1
  obtain ⟨k₂, hk₂⟩ := h₂ x.2
  refine ⟨k₁ + k₂, Prod.ext ?_ ?_⟩
  · change x.1 ^ p ^ (k₁ + k₂) = 1
    rw [pow_add, pow_mul, hk₁, one_pow]
  · change x.2 ^ p ^ (k₁ + k₂) = 1
    rw [add_comm, pow_add, pow_mul, hk₂, one_pow]

private lemma top_ohm_one_le_agemo_one_zmod_pow {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) :
    (⊤ : Subgroup (Multiplicative (ZMod (p ^ m)))).ohm p 1 ≤
      (⊤ : Subgroup (Multiplicative (ZMod (p ^ m)))).agemo p 1 := by
  have hpow : p * p ^ (m - 1) = p ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  refine Subgroup.ohm_le_iff.mpr fun x _ hx ↦ ?_
  rw [pow_one, ← ofAdd_toAdd x, ← ofAdd_nsmul, ofAdd_eq_one, nsmul_eq_mul] at hx
  have hcast := (ZMod.natCast_mul_eq_zero_iff (p ^ (m - 1)) hpow hp.ne_zero
    (Multiplicative.toAdd x)).mp hx
  obtain ⟨c, hc⟩ := (ZMod.exact_mulCastHom_castHom (p ^ (m - 1)) hpow
    (Multiplicative.toAdd x)).mp hcast
  have hq : ((p ^ (m - 1) : ℕ) : ZMod (p ^ m)) = p * p ^ (m - 2) := by
    rw [show m - 1 = m - 2 + 1 by omega, pow_succ', Nat.cast_mul, Nat.cast_pow]
  rw [ZMod.mulCastHom_apply, hq] at hc
  refine Subgroup.mem_top_agemo_iff_exists_pow.mpr
    ⟨Multiplicative.ofAdd (c.cast * p ^ (m - 2)), ?_⟩
  rw [pow_one, ← ofAdd_nsmul, nsmul_eq_mul, ← mul_assoc, mul_comm (p : ZMod (p ^ m)),
    mul_assoc, hc, ofAdd_toAdd]

private lemma natCard_top_ohm_one_zmod_pow {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    Nat.card ↥((⊤ : Subgroup (Multiplicative (ZMod (p ^ m)))).ohm p 1) = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpow : p * p ^ (m - 1) = p ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
  have hinj : Function.Injective (ZMod.mulCastHom (p ^ (m - 1)) hpow) :=
    ZMod.mulCastHom_injective (p ^ (m - 1)) hpow (pow_ne_zero _ hp.ne_zero)
  let f : ZMod p → ↥((⊤ : Subgroup (Multiplicative (ZMod (p ^ m)))).ohm p 1) := fun c ↦
    ⟨Multiplicative.ofAdd (ZMod.mulCastHom (p ^ (m - 1)) hpow c), by
      rw [Subgroup.mem_top_ohm_iff_pow_eq_one, pow_one, ← ofAdd_nsmul, ofAdd_eq_one,
        ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ hinj (Multiplicative.ofAdd.injective (congrArg Subtype.val hab)), ?_⟩
    rintro ⟨y, hy⟩
    rw [Subgroup.mem_top_ohm_iff_pow_eq_one, pow_one, ← ofAdd_toAdd y, ← ofAdd_nsmul,
      ofAdd_eq_one, nsmul_eq_mul] at hy
    have hcast := (ZMod.natCast_mul_eq_zero_iff (p ^ (m - 1)) hpow hp.ne_zero
      (Multiplicative.toAdd y)).mp hy
    obtain ⟨c, hc⟩ := (ZMod.exact_mulCastHom_castHom (p ^ (m - 1)) hpow
      (Multiplicative.toAdd y)).mp hcast
    exact ⟨c, Subtype.ext (by change Multiplicative.ofAdd _ = y; rw [hc, ofAdd_toAdd])⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_zmod]

private lemma top_ohm_one_le_agemo_one_prod {p : ℕ} {A₁ A₂ : Type*} [CommGroup A₁] [CommGroup A₂]
    (h₁ : (⊤ : Subgroup A₁).ohm p 1 ≤ (⊤ : Subgroup A₁).agemo p 1)
    (h₂ : (⊤ : Subgroup A₂).ohm p 1 ≤ (⊤ : Subgroup A₂).agemo p 1) :
    (⊤ : Subgroup (A₁ × A₂)).ohm p 1 ≤ (⊤ : Subgroup (A₁ × A₂)).agemo p 1 := by
  refine Subgroup.ohm_le_iff.mpr ?_
  rintro ⟨a₁, a₂⟩ _ hpow
  have ha₁ : a₁ ∈ (⊤ : Subgroup A₁).ohm p 1 :=
    Subgroup.mem_top_ohm_iff_pow_eq_one.mpr (congrArg Prod.fst hpow)
  have ha₂ : a₂ ∈ (⊤ : Subgroup A₂).ohm p 1 :=
    Subgroup.mem_top_ohm_iff_pow_eq_one.mpr (congrArg Prod.snd hpow)
  obtain ⟨y₁, hy₁⟩ := Subgroup.mem_top_agemo_iff_exists_pow.mp (h₁ ha₁)
  obtain ⟨y₂, hy₂⟩ := Subgroup.mem_top_agemo_iff_exists_pow.mp (h₂ ha₂)
  exact Subgroup.mem_top_agemo_iff_exists_pow.mpr ⟨(y₁, y₂), Prod.ext hy₁ hy₂⟩

private lemma natCard_top_ohm_one_prod {p : ℕ} (A₁ A₂ : Type*) [CommGroup A₁] [CommGroup A₂] :
    Nat.card ↥((⊤ : Subgroup (A₁ × A₂)).ohm p 1) =
      Nat.card ↥((⊤ : Subgroup A₁).ohm p 1) * Nat.card ↥((⊤ : Subgroup A₂).ohm p 1) := by
  have heq : (⊤ : Subgroup (A₁ × A₂)).ohm p 1 =
      ((⊤ : Subgroup A₁).ohm p 1).prod ((⊤ : Subgroup A₂).ohm p 1) := by
    ext ⟨a₁, a₂⟩
    simp only [Subgroup.mem_prod, Subgroup.mem_top_ohm_iff_pow_eq_one]
    exact ⟨fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
      fun ⟨h₁, h₂⟩ ↦ Prod.ext h₁ h₂⟩
  rw [heq, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod]

private lemma natCard_monoidHom_quillen {p k : ℕ} {B A : Type*} [Group B] [Finite B]
    [Group A] [Finite A] (hp : p.Prime) (UO : QuillenCategory p B) (EO : QuillenCategory p A)
    (hcard : Nat.card ↥UO.subgroup = p ^ k) :
    Nat.card (UO.subgroup →* EO.subgroup) = Nat.card ↥EO.subgroup ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  let eLin : (UO.subgroup →* EO.subgroup) ≃
      (Additive ↥UO.subgroup →ₗ[ZMod p] Additive ↥EO.subgroup) :=
    { toFun := MonoidHom.toZModLinearMap p
      invFun := fun f ↦
        { toFun := fun u ↦ Additive.toMul (f (Additive.ofMul u))
          map_one' := by rw [ofMul_one, map_zero, toMul_zero]
          map_mul' := fun u v ↦ by rw [ofMul_mul, map_add, toMul_add] }
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hdimU : Module.finrank (ZMod p) (Additive ↥UO.subgroup) = k := by
    refine Nat.pow_right_injective hp.two_le ?_
    dsimp only
    rw [← hcard, Nat.card_congr (Additive.ofMul (α := ↥UO.subgroup)),
      Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hcardE : Nat.card ↥EO.subgroup = p ^ Module.finrank (ZMod p) (Additive ↥EO.subgroup) := by
    rw [Nat.card_congr (Additive.ofMul (α := ↥EO.subgroup)),
      Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  rw [Nat.card_congr eLin, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    Module.finrank_linearMap, hdimU, mul_comm, pow_mul, ← hcardE]

private lemma natCard_monoidHom_eq_of_natCard_eq_pow {p k : ℕ} {B A : Type*} [CommGroup B]
    [Finite B] [CommGroup A] [Finite A] (hp : p.Prime) (hB : (⊤ : Subgroup B).IsElemAbelian p)
    {U : Subgroup B} (hcard : Nat.card U = p ^ k) :
    Nat.card (U →* A) = Nat.card ↥((⊤ : Subgroup A).ohm p 1) ^ k := by
  have hU : U.IsElemAbelian p := hB.mono le_top
  let UO : QuillenCategory p B := ⟨U, hU⟩
  have hE : ((⊤ : Subgroup A).ohm p 1).IsElemAbelian p := Subgroup.isElemAbelian_iff.mpr
    ⟨inferInstance, fun x hx ↦ by rwa [Subgroup.mem_top_ohm_iff_pow_eq_one, pow_one] at hx⟩
  let EO : QuillenCategory p A := ⟨(⊤ : Subgroup A).ohm p 1, hE⟩
  let eCod : (U →* A) ≃ (UO.subgroup →* EO.subgroup) :=
    { toFun := fun φ ↦
        { toFun := fun u ↦ ⟨φ u, Subgroup.mem_top_ohm_iff_pow_eq_one.mpr
            (by rw [pow_one, ← map_pow, hU.coe_pow_eq_one u, map_one])⟩
          map_one' := Subtype.ext (map_one φ)
          map_mul' := fun u v ↦ Subtype.ext (map_mul φ u v) }
      invFun := fun ψ ↦
        { toFun := fun u ↦ (ψ u).1
          map_one' := congrArg Subtype.val (map_one ψ)
          map_mul' := fun u v ↦ congrArg Subtype.val (map_mul ψ u v) }
      left_inv := fun _ ↦ MonoidHom.ext fun _ ↦ rfl
      right_inv := fun _ ↦ MonoidHom.ext fun _ ↦ Subtype.ext rfl }
  exact (Nat.card_congr eCod).trans (natCard_monoidHom_quillen hp UO EO hcard)

private lemma zmod_prime_prod_isolated_summary {p : ℕ} {A : Type*} [CommGroup A] [Finite A]
    [Nontrivial A] (hp : p.Prime) (hA : IsPGroup p A)
    (hleA : (⊤ : Subgroup A).ohm p 1 ≤ (⊤ : Subgroup A).agemo p 1) :
    let G := Multiplicative (ZMod p) × A
    let q := Nat.card ↥((⊤ : Subgroup A).ohm p 1)
    Nat.card {H : Subgroup G // H.IsIsolated} = q + 2 ∧
    (⊥ : Subgroup G).IsIsolated ∧ (⊤ : Subgroup G).IsIsolated ∧ (⊥ : Subgroup G) ≠ ⊤ ∧
    Nat.card {H : Subgroup G // H.IsIsolated ∧ Nat.card H = p} = q ∧
    ∀ H : Subgroup G, H.IsIsolated →
      H = ⊥ ∨ H = ⊤ ∨ (H ≠ ⊥ ∧ H ≠ ⊤ ∧ Nat.card H = p) := by
  classical
  dsimp only
  have : Fact p.Prime := ⟨hp⟩
  let B := Multiplicative (ZMod p)
  have hB : (⊤ : Subgroup B).IsElemAbelian p := Subgroup.isElemAbelian_top_multiplicative p (ZMod p)
  have hcardB : Nat.card B = p := natCard_multiplicative_zmod
  have hbot_ne_top_B : (⊥ : Subgroup B) ≠ ⊤ := fun h ↦ by
    have hc := congrArg (fun U : Subgroup B ↦ Nat.card U) h
    rw [Subgroup.card_bot, Subgroup.card_top, hcardB] at hc
    exact hp.ne_one hc.symm
  have hU_cases : ∀ U : Subgroup B, U = ⊥ ∨ U = ⊤ := fun U ↦ by
    rcases hp.eq_one_or_self_of_dvd _ (hcardB ▸ U.card_subgroup_dvd_card) with h1 | hpU
    · exact Or.inl (U.eq_bot_iff_card.mpr h1)
    · exact Or.inr (U.card_eq_iff_eq_top.mp (hpU.trans hcardB.symm))
  have huniv : (Finset.univ : Finset (Subgroup B)) = {⊥, ⊤} := by
    ext U; simp [hU_cases U]
  have hfilt : Finset.univ.filter (fun U : Subgroup B ↦ Nat.card U = p) = {⊤} := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases hU_cases U with rfl | rfl
    · rw [Subgroup.card_bot]
      exact ⟨fun h ↦ (hp.ne_one h.symm).elim, fun h ↦ (hbot_ne_top_B h).elim⟩
    · rw [Subgroup.card_top, hcardB]; simp
  have hhom_bot : Nat.card ((⊥ : Subgroup B) →* A) = 1 := by
    simpa only [pow_zero] using
      natCard_monoidHom_eq_of_natCard_eq_pow (A := A) hp hB
        (show Nat.card (⊥ : Subgroup B) = p ^ 0 by simp)
  have hhom_top : Nat.card ((⊤ : Subgroup B) →* A) = Nat.card ↥((⊤ : Subgroup A).ohm p 1) := by
    simpa only [pow_one] using
      natCard_monoidHom_eq_of_natCard_eq_pow (A := A) hp hB
        (show Nat.card (⊤ : Subgroup B) = p ^ 1 by rw [Subgroup.card_top, hcardB, pow_one])
  have hcardA_gt : 1 < Nat.card A := Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial A›
  have hp_lt_prod : p < Nat.card (B × A) := by
    rw [Nat.card_prod, hcardB]
    exact lt_mul_of_one_lt_right hp.pos hcardA_gt
  have htot : Nat.card {H : Subgroup (B × A) // H.IsIsolated} =
      Nat.card ↥((⊤ : Subgroup A).ohm p 1) + 2 := by
    rw [natCard_isolated_prod_eq_one_add_sum_hom hp hB hA hleA, huniv,
      Finset.sum_pair hbot_ne_top_B, hhom_bot, hhom_top]
    omega
  have hord_p : Nat.card {H : Subgroup (B × A) // H.IsIsolated ∧ Nat.card H = p} =
      Nat.card ↥((⊤ : Subgroup A).ohm p 1) := by
    rw [natCard_isolated_prod_card_eq hp hB hA hleA hp_lt_prod, hfilt,
      Finset.sum_singleton, hhom_top]
  have hbot_ne_top_G : (⊥ : Subgroup (B × A)) ≠ ⊤ := fun h ↦ by
    have hc := congrArg (fun H : Subgroup (B × A) ↦ Nat.card H) h
    rw [Subgroup.card_bot, Subgroup.card_top] at hc
    exact (lt_of_lt_of_le hp.one_lt hp_lt_prod.le).ne hc
  refine ⟨htot, Subgroup.isIsolated_bot, Subgroup.isIsolated_top, hbot_ne_top_G, hord_p,
    fun H hiso ↦ ?_⟩
  rcases (isIsolated_prod_iff_eq_top_or_inf_prod_bot_top_eq_bot hp hB hA hleA H).mp hiso
    with rfl | hdisj
  · exact Or.inr (Or.inl rfl)
  · have hcardH := Subgroup.natCard_eq_of_inf_prod_bot_top_eq_bot hdisj
    rcases hU_cases (H.map (MonoidHom.fst B A)) with hmap_bot | hmap_top
    · rw [hmap_bot, Subgroup.card_bot] at hcardH
      exact Or.inl (H.eq_bot_iff_card.mpr hcardH)
    · rw [hmap_top, Subgroup.card_top, hcardB] at hcardH
      have hne_bot : H ≠ ⊥ := fun h ↦ hp.ne_one (hcardH.symm.trans (h ▸ Subgroup.card_bot))
      have hne_top : H ≠ ⊤ := fun h ↦ hp_lt_prod.ne (hcardH.symm.trans (h ▸ Subgroup.card_top))
      exact Or.inr (Or.inr ⟨hne_bot, hne_top, hcardH⟩)

end Helpers

/-- For every prime `p` and exponent `2 ≤ m`, `G = Multiplicative (ZMod p) ×
Multiplicative (ZMod (p ^ m))` has exactly `p + 2` isolated subgroups: `⊥`, `⊤`, and `p` proper
nontrivial isolated subgroups of order `p`. -/
theorem natCard_isolated_zmod_prime_prod_pow {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) :
    let G := Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ m))
    Nat.card {H : Subgroup G // H.IsIsolated} = p + 2 ∧
    (⊥ : Subgroup G).IsIsolated ∧ (⊤ : Subgroup G).IsIsolated ∧ (⊥ : Subgroup G) ≠ ⊤ ∧
    Nat.card {H : Subgroup G // H.IsIsolated ∧ Nat.card H = p} = p ∧
    ∀ H : Subgroup G, H.IsIsolated →
      H = ⊥ ∨ H = ⊤ ∨ (H ≠ ⊥ ∧ H ≠ ⊤ ∧ Nat.card H = p) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : Nontrivial (Multiplicative (ZMod (p ^ m))) :=
    nontrivial_multiplicative_zmod_pow hp (by omega)
  have hsum := zmod_prime_prod_isolated_summary hp (isPGroup_multiplicative_zmod_pow hp m)
    (top_ohm_one_le_agemo_one_zmod_pow hp hm)
  rwa [natCard_top_ohm_one_zmod_pow hp (by omega)] at hsum

/-- For every prime `p` and exponents `2 ≤ m`, `2 ≤ n`, `G = Multiplicative (ZMod p) ×
Multiplicative (ZMod (p ^ m)) × Multiplicative (ZMod (p ^ n))` has exactly `p ^ 2 + 2` isolated
subgroups: `⊥`, `⊤`, and `p ^ 2` proper nontrivial isolated subgroups of order `p`. -/
theorem natCard_isolated_zmod_prime_prod_pow_prod_pow {p m n : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hn : 2 ≤ n) :
    let G := Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ m)) ×
      Multiplicative (ZMod (p ^ n))
    Nat.card {H : Subgroup G // H.IsIsolated} = p ^ 2 + 2 ∧
    (⊥ : Subgroup G).IsIsolated ∧ (⊤ : Subgroup G).IsIsolated ∧ (⊥ : Subgroup G) ≠ ⊤ ∧
    Nat.card {H : Subgroup G // H.IsIsolated ∧ Nat.card H = p} = p ^ 2 ∧
    ∀ H : Subgroup G, H.IsIsolated →
      H = ⊥ ∨ H = ⊤ ∨ (H ≠ ⊥ ∧ H ≠ ⊤ ∧ Nat.card H = p) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have : Nontrivial (Multiplicative (ZMod (p ^ m))) :=
    nontrivial_multiplicative_zmod_pow hp (by omega)
  have hA : IsPGroup p (Multiplicative (ZMod (p ^ m)) × Multiplicative (ZMod (p ^ n))) :=
    isPGroup_prod (isPGroup_multiplicative_zmod_pow hp m) (isPGroup_multiplicative_zmod_pow hp n)
  have hleA := top_ohm_one_le_agemo_one_prod
    (top_ohm_one_le_agemo_one_zmod_pow hp hm) (top_ohm_one_le_agemo_one_zmod_pow hp hn)
  have hsum := zmod_prime_prod_isolated_summary hp hA hleA
  rwa [natCard_top_ohm_one_prod, natCard_top_ohm_one_zmod_pow hp (by omega),
    natCard_top_ohm_one_zmod_pow hp (by omega), ← sq] at hsum

private lemma natCard_subgroup_quillen_eq_qBinom {p r : ℕ} {B : Type*} [Group B] [Finite B]
    (hp : p.Prime) (BO : QuillenCategory p B) (heq : BO.subgroup = ⊤)
    (hcardB : Nat.card B = p ^ r) (k : ℕ) :
    Nat.card {U : Subgroup B // Nat.card U = p ^ k} = qBinom p r k := by
  have : Fact p.Prime := ⟨hp⟩
  let eTop : ↥BO.subgroup ≃* B := (MulEquiv.subgroupCongr heq).trans Subgroup.topEquiv
  let eSub : Subgroup B ≃ Submodule (ZMod p) (Additive ↥BO.subgroup) :=
    { toFun := fun U ↦
        let V : Subgroup ↥BO.subgroup := U.comap eTop.toMonoidHom
        { V.toAddSubgroup with
          smul_mem' := fun c x hx ↦ by
            rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
            exact V.toAddSubgroup.nsmul_mem hx c.val }
      invFun := fun M ↦ (Subgroup.toAddSubgroup.symm M.toAddSubgroup).map eTop.toMonoidHom
      left_inv := fun U ↦ by
        change (Subgroup.toAddSubgroup.symm (U.comap eTop.toMonoidHom).toAddSubgroup).map
          eTop.toMonoidHom = U
        rw [Subgroup.toAddSubgroup.symm_apply_apply,
          Subgroup.map_comap_eq_self_of_surjective eTop.surjective]
      right_inv := fun M ↦ Submodule.toAddSubgroup_injective (by
        change Subgroup.toAddSubgroup
          (((Subgroup.toAddSubgroup.symm M.toAddSubgroup).map eTop.toMonoidHom).comap
            eTop.toMonoidHom) = M.toAddSubgroup
        rw [Subgroup.comap_map_eq_self_of_injective eTop.injective,
          Subgroup.toAddSubgroup.apply_symm_apply]) }
  have hcard_iff : ∀ U : Subgroup B,
      Nat.card U = p ^ k ↔ Module.finrank (ZMod p) (eSub U) = k := fun U ↦ by
    have hcard_eq : Nat.card U = p ^ Module.finrank (ZMod p) (eSub U) := by
      have heq_card : Nat.card U = Nat.card ↥(eSub U) :=
        Nat.card_congr
          { toFun := fun u ↦ ⟨Additive.ofMul (eTop.symm u.1), by
              change eTop (eTop.symm u.1) ∈ U; rw [eTop.apply_symm_apply]; exact u.2⟩
            invFun := fun v ↦ ⟨eTop (Additive.toMul v.1), v.2⟩
            left_inv := fun u ↦ Subtype.ext (eTop.apply_symm_apply u.1)
            right_inv := fun v ↦ Subtype.ext (Additive.toMul.injective
              (eTop.symm_apply_apply (Additive.toMul v.1))) }
      rw [heq_card, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    rw [hcard_eq]
    exact (Nat.pow_right_injective hp.two_le).eq_iff
  have hbij : {U : Subgroup B // Nat.card U = p ^ k} ≃
      {M : Submodule (ZMod p) (Additive ↥BO.subgroup) // Module.finrank (ZMod p) M = k} :=
    { toFun := fun U ↦ ⟨eSub U.1, (hcard_iff U.1).mp U.2⟩
      invFun := fun M ↦ ⟨eSub.symm M.1,
        (hcard_iff (eSub.symm M.1)).mpr (by rw [eSub.apply_symm_apply]; exact M.2)⟩
      left_inv := fun U ↦ Subtype.ext (eSub.symm_apply_apply U.1)
      right_inv := fun M ↦ Subtype.ext (eSub.apply_symm_apply M.1) }
  have hdimB : Module.finrank (ZMod p) (Additive ↥BO.subgroup) = r := by
    refine Nat.pow_right_injective hp.two_le ?_
    dsimp only
    rw [← hcardB, ← Nat.card_congr eTop.toEquiv,
      Nat.card_congr (Additive.ofMul (α := ↥BO.subgroup)),
      Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  rw [Nat.card_congr hbij, Submodule.natCard_finrank_eq, Nat.card_zmod, hdimB]

private lemma card_filter_subgroup_eq_qBinom {p r : ℕ} {B : Type*} [Group B] [Fintype B]
    (hp : p.Prime) (hB : (⊤ : Subgroup B).IsElemAbelian p) (hcardB : Nat.card B = p ^ r)
    (k : ℕ) :
    (Finset.univ.filter (fun U : Subgroup B ↦ Nat.card U = p ^ k)).card = qBinom p r k := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact natCard_subgroup_quillen_eq_qBinom hp ⟨⊤, hB⟩ rfl hcardB k

private lemma map_symm_map_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (H : Subgroup G₁) : (H.map (e : G₁ →* G₂)).map (e.symm : G₂ →* G₁) = H := by
  rw [Subgroup.map_map]
  have hcomp : (e.symm : G₂ →* G₁).comp (e : G₁ →* G₂) = MonoidHom.id G₁ :=
    MonoidHom.ext e.symm_apply_apply
  rw [hcomp, Subgroup.map_id]

private def mulEquivIsolatedEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    {H : Subgroup G₁ // H.IsIsolated} ≃ {K : Subgroup G₂ // K.IsIsolated} where
  toFun H := ⟨H.1.map (e : G₁ →* G₂), (Subgroup.isIsolated_map_mulEquiv_iff e).mpr H.2⟩
  invFun K := ⟨K.1.map (e.symm : G₂ →* G₁), (Subgroup.isIsolated_map_mulEquiv_iff e.symm).mpr K.2⟩
  left_inv H := Subtype.ext (map_symm_map_mulEquiv e H.1)
  right_inv K := Subtype.ext (map_symm_map_mulEquiv e.symm K.1)

private lemma natCard_map_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (H : Subgroup G₁) : Nat.card ↥(H.map (e : G₁ →* G₂)) = Nat.card H :=
  (Nat.card_congr (H.equivMapOfInjective (e : G₁ →* G₂) e.injective).toEquiv).symm

/-- For every prime `p` and exponent `2 ≤ m`, `G = Multiplicative (ZMod p) ×
Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ m))` has `2 * p ^ 2 + p + 2` isolated
subgroups: `⊥`, `⊤`, `p ^ 2 + p` isolated subgroups of order `p`, and `p ^ 2` isolated subgroups
of order `p ^ 2`. -/
theorem natCard_isolated_zmod_prime_prod_prime_prod_pow {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) :
    let G := Multiplicative (ZMod p) × Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ m))
    Nat.card {H : Subgroup G // H.IsIsolated} = 2 * p ^ 2 + p + 2 ∧
    (⊥ : Subgroup G).IsIsolated ∧ (⊤ : Subgroup G).IsIsolated ∧ (⊥ : Subgroup G) ≠ ⊤ ∧
    Nat.card {H : Subgroup G // H.IsIsolated ∧ Nat.card H = p} = p ^ 2 + p ∧
    Nat.card {H : Subgroup G // H.IsIsolated ∧ Nat.card H = p ^ 2} = p ^ 2 ∧
    ∀ H : Subgroup G, H.IsIsolated →
      H = ⊥ ∨ H = ⊤ ∨ (H ≠ ⊥ ∧ H ≠ ⊤ ∧ Nat.card H = p) ∨
        (H ≠ ⊥ ∧ H ≠ ⊤ ∧ Nat.card H = p ^ 2) := by
  classical
  dsimp only
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  let C := Multiplicative (ZMod p)
  let B := C × C
  let A := Multiplicative (ZMod (p ^ m))
  let G := C × C × A
  have : Nontrivial A := nontrivial_multiplicative_zmod_pow hp (by omega)
  have hC : (⊤ : Subgroup C).IsElemAbelian p := Subgroup.isElemAbelian_top_multiplicative p (ZMod p)
  have hB : (⊤ : Subgroup B).IsElemAbelian p := Subgroup.isElemAbelian_iff.mpr
    ⟨inferInstance, fun x _ ↦ Prod.ext (hC.pow_eq_one (Subgroup.mem_top x.1))
      (hC.pow_eq_one (Subgroup.mem_top x.2))⟩
  have hA : IsPGroup p A := isPGroup_multiplicative_zmod_pow hp m
  have hleA := top_ohm_one_le_agemo_one_zmod_pow hp hm
  have hohmA : Nat.card ↥((⊤ : Subgroup A).ohm p 1) = p :=
    natCard_top_ohm_one_zmod_pow hp (by omega)
  have hcardB : Nat.card B = p ^ 2 := by
    rw [Nat.card_prod, natCard_multiplicative_zmod, sq]
  have hcardA_gt : 1 < Nat.card A := Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial A›
  have hp2_lt : p ^ 2 < Nat.card (B × A) := by
    rw [Nat.card_prod, hcardB]
    exact lt_mul_of_one_lt_right (pow_pos hp.pos 2) hcardA_gt
  have hp_lt : p < Nat.card (B × A) :=
    lt_trans (by simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 2))
      hp2_lt
  have hcnt : ∀ k : ℕ,
      (Finset.univ.filter (fun U : Subgroup B ↦ Nat.card U = p ^ k)).card = qBinom p 2 k :=
    card_filter_subgroup_eq_qBinom hp hB hcardB
  have hsum_k : ∀ k : ℕ,
      ∑ U ∈ Finset.univ.filter (fun U : Subgroup B ↦ Nat.card U = p ^ k), Nat.card (U →* A) =
        qBinom p 2 k * p ^ k := fun k ↦ by
    have hcongr : ∀ U ∈ Finset.univ.filter (fun U : Subgroup B ↦ Nat.card U = p ^ k),
        Nat.card (U →* A) = p ^ k := fun U hU ↦ by
      rw [natCard_monoidHom_eq_of_natCard_eq_pow hp hB (Finset.mem_filter.mp hU).2, hohmA]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, hcnt k]
  have hq0 : qBinom p 2 0 = 1 := qBinom_zero_right p 2
  have hq1 : qBinom p 2 1 = p + 1 := by
    rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have hq2 : qBinom p 2 2 = 1 := qBinom_self p 2
  have hord_p_BA :
      Nat.card {K : Subgroup (B × A) // K.IsIsolated ∧ Nat.card K = p} = p ^ 2 + p := by
    have hfilt1 : Finset.univ.filter (fun U : Subgroup B ↦ Nat.card U = p) =
        Finset.univ.filter (fun U : Subgroup B ↦ Nat.card U = p ^ 1) :=
      Finset.filter_congr fun U _ ↦ by rw [pow_one]
    rw [natCard_isolated_prod_card_eq hp hB hA hleA hp_lt, hfilt1, hsum_k 1, hq1]
    ring
  have hord_p2_BA :
      Nat.card {K : Subgroup (B × A) // K.IsIsolated ∧ Nat.card K = p ^ 2} = p ^ 2 := by
    rw [natCard_isolated_prod_card_eq hp hB hA hleA hp2_lt, hsum_k 2, hq2, one_mul]
  have hU_part : ∀ U : Subgroup B,
      Nat.card U = p ^ 0 ∨ Nat.card U = p ^ 1 ∨ Nat.card U = p ^ 2 := fun U ↦ by
    obtain ⟨k, hk, hU⟩ := (Nat.dvd_prime_pow hp).mp (hcardB ▸ U.card_subgroup_dvd_card)
    interval_cases k
    · exact Or.inl hU
    · exact Or.inr (Or.inl hU)
    · exact Or.inr (Or.inr hU)
  have htot_BA : Nat.card {K : Subgroup (B × A) // K.IsIsolated} = 2 * p ^ 2 + p + 2 := by
    rw [natCard_isolated_prod_eq_one_add_sum_hom hp hB hA hleA]
    have huniv_biUnion : (Finset.univ : Finset (Subgroup B)) =
        (Finset.range 3).biUnion (fun k ↦ Finset.univ.filter (fun U : Subgroup B ↦
          Nat.card U = p ^ k)) := by
      ext U
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        true_and, true_iff]
      rcases hU_part U with h0 | h1 | h2
      · exact ⟨0, by decide, h0⟩
      · exact ⟨1, by decide, h1⟩
      · exact ⟨2, by decide, h2⟩
    have hdisj : (↑(Finset.range 3) : Set ℕ).PairwiseDisjoint
        (fun k ↦ Finset.univ.filter (fun U : Subgroup B ↦ Nat.card U = p ^ k)) := by
      intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun U hi hj ↦ hij ?_
      exact Nat.pow_right_injective hp.two_le
        ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
    rw [huniv_biUnion, Finset.sum_biUnion hdisj, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hsum_k 0, hsum_k 1, hsum_k 2, hq0, hq1, hq2]
    ring
  let e : G ≃* B × A := (MulEquiv.prodAssoc (M := C) (N := C) (P := A)).symm
  have htot_G : Nat.card {H : Subgroup G // H.IsIsolated} = 2 * p ^ 2 + p + 2 :=
    (Nat.card_congr (mulEquivIsolatedEquiv e)).trans htot_BA
  have hcard_congr_d : ∀ d : ℕ,
      Nat.card {H : Subgroup G // H.IsIsolated ∧ Nat.card H = d} =
        Nat.card {K : Subgroup (B × A) // K.IsIsolated ∧ Nat.card K = d} := fun d ↦
    Nat.card_congr
      { toFun := fun H ↦
          ⟨H.1.map (e : G →* B × A), (Subgroup.isIsolated_map_mulEquiv_iff e).mpr H.2.1,
            (natCard_map_mulEquiv e H.1).trans H.2.2⟩
        invFun := fun K ↦
          ⟨K.1.map (e.symm : B × A →* G),
            (Subgroup.isIsolated_map_mulEquiv_iff e.symm).mpr K.2.1,
            (natCard_map_mulEquiv e.symm K.1).trans K.2.2⟩
        left_inv := fun H ↦ Subtype.ext (map_symm_map_mulEquiv e H.1)
        right_inv := fun K ↦ Subtype.ext (map_symm_map_mulEquiv e.symm K.1) }
  have hcardG_gt : 1 < Nat.card G := by
    rw [Nat.card_congr e.toEquiv]
    exact lt_trans hp.one_lt hp_lt
  have hbot_ne_top_G : (⊥ : Subgroup G) ≠ ⊤ := fun h ↦ by
    have hc := congrArg (fun H : Subgroup G ↦ Nat.card H) h
    rw [Subgroup.card_bot, Subgroup.card_top] at hc
    exact hcardG_gt.ne hc
  refine ⟨htot_G, Subgroup.isIsolated_bot, Subgroup.isIsolated_top, hbot_ne_top_G,
    (hcard_congr_d p).trans hord_p_BA, (hcard_congr_d (p ^ 2)).trans hord_p2_BA, fun H hiso ↦ ?_⟩
  let K : Subgroup (B × A) := H.map (e : G →* B × A)
  have hK_iso : K.IsIsolated := (Subgroup.isIsolated_map_mulEquiv_iff e).mpr hiso
  rcases (isIsolated_prod_iff_eq_top_or_inf_prod_bot_top_eq_bot hp hB hA hleA K).mp hK_iso
    with hK_top | hdisj
  · refine Or.inr (Or.inl ?_)
    have hmap := congrArg (fun L : Subgroup (B × A) ↦ L.map (e.symm : B × A →* G)) hK_top
    rwa [map_symm_map_mulEquiv e H, Subgroup.map_top_of_surjective _ e.symm.surjective] at hmap
  · have hcardH : Nat.card H = Nat.card ↥(K.map (MonoidHom.fst B A)) :=
      (natCard_map_mulEquiv e H).symm.trans (Subgroup.natCard_eq_of_inf_prod_bot_top_eq_bot hdisj)
    have hH_ne_top : H ≠ ⊤ := fun htop ↦
      ne_top_of_inf_prod_bot_top_eq_bot hdisj
        (by rw [show K = H.map (e : G →* B × A) from rfl, htop,
          Subgroup.map_top_of_surjective _ e.surjective])
    rcases hU_part (K.map (MonoidHom.fst B A)) with h0 | h1 | h2
    · rw [h0, pow_zero] at hcardH
      exact Or.inl (H.eq_bot_iff_card.mpr hcardH)
    · rw [h1, pow_one] at hcardH
      have hne_bot : H ≠ ⊥ := fun h ↦ hp.ne_one (hcardH.symm.trans (h ▸ Subgroup.card_bot))
      exact Or.inr (Or.inr (Or.inl ⟨hne_bot, hH_ne_top, hcardH⟩))
    · rw [h2] at hcardH
      have hne_bot : H ≠ ⊥ := fun h ↦
        (one_lt_pow₀ hp.one_lt (by decide : 2 ≠ 0)).ne'
          (hcardH.symm.trans (h ▸ Subgroup.card_bot))
      exact Or.inr (Or.inr (Or.inr ⟨hne_bot, hH_ne_top, hcardH⟩))

/-- Concrete `[Nontrivial]` Goursat enumeration witness on
`G = Multiplicative (ZMod 3) × Multiplicative (ZMod 3) × Multiplicative (ZMod 9)` of order `81`:
`G` has `23` isolated subgroups in total, consisting of `1` trivial subgroup of order `1`, `1`
whole-group subgroup of order `81`, `12` isolated subgroups of order `3`, and `9` isolated
subgroups of order `9`. -/
theorem zmod_three_three_nine_goursat_witness :
    let G := Multiplicative (ZMod 3) × Multiplicative (ZMod 3) × Multiplicative (ZMod 9)
    Nontrivial G ∧
    Nat.card G = 81 ∧
    Nat.card {H : Subgroup G // H.IsIsolated} = 23 ∧
    (⊥ : Subgroup G).IsIsolated ∧ (⊤ : Subgroup G).IsIsolated ∧ (⊥ : Subgroup G) ≠ ⊤ ∧
    Nat.card {H : Subgroup G // H.IsIsolated ∧ Nat.card H = 1} = 1 ∧
    Nat.card {H : Subgroup G // H.IsIsolated ∧ Nat.card H = 81} = 1 ∧
    Nat.card {H : Subgroup G // H.IsIsolated ∧ Nat.card H = 3} = 12 ∧
    Nat.card {H : Subgroup G // H.IsIsolated ∧ Nat.card H = 9} = 9 ∧
    ∀ H : Subgroup G, H.IsIsolated →
      H = ⊥ ∨ H = ⊤ ∨ (H ≠ ⊥ ∧ H ≠ ⊤ ∧ Nat.card H = 3) ∨
        (H ≠ ⊥ ∧ H ≠ ⊤ ∧ Nat.card H = 9) := by
  dsimp only
  let G := Multiplicative (ZMod 3) × Multiplicative (ZMod 3) × Multiplicative (ZMod 9)
  have hex := natCard_isolated_zmod_prime_prod_prime_prod_pow Nat.prime_three (le_refl 2)
  dsimp only at hex
  rcases hex with ⟨htot, hbot_iso, htop_iso, hbot_ne_top, hord3, hord9, hclass⟩
  have hcardG : Nat.card G = 81 := by
    rw [Nat.card_prod, Nat.card_prod, natCard_multiplicative_zmod, natCard_multiplicative_zmod]
  have hntG : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hord1 : Nat.card {H : Subgroup G // H.IsIsolated ∧ Nat.card H = 1} = 1 := by
    have : Unique {H : Subgroup G // H.IsIsolated ∧ Nat.card H = 1} :=
      { default := ⟨⊥, Subgroup.isIsolated_bot, Subgroup.card_bot⟩
        uniq := fun H ↦ Subtype.ext (H.1.eq_bot_iff_card.mpr H.2.2) }
    exact Nat.card_unique
  have hord81 : Nat.card {H : Subgroup G // H.IsIsolated ∧ Nat.card H = 81} = 1 := by
    have : Unique {H : Subgroup G // H.IsIsolated ∧ Nat.card H = 81} :=
      { default := ⟨⊤, Subgroup.isIsolated_top, Subgroup.card_top.trans hcardG⟩
        uniq := fun H ↦ Subtype.ext (H.1.card_eq_iff_eq_top.mp (H.2.2.trans hcardG.symm)) }
    exact Nat.card_unique
  exact ⟨hntG, hcardG, htot, hbot_iso, htop_iso, hbot_ne_top, hord1, hord81, hord3, hord9, hclass⟩

end Papers.arxiv_2102_04598
