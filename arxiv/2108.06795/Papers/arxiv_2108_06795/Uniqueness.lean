module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Jozef Širáň,
   "Fragments in symmetric configurations with block size 3", arXiv:2108.06795,
   https://arxiv.org/abs/2108.06795. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06795.BipartiteGirthEight
public import Papers.arxiv_2108_06795.ExtremalUpper
public import Papers.arxiv_2108_06795.Cyclic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Isomorphism Uniqueness for Small Configurations ($7_3$, $8_3$, Cyclic $9_3$, and $15_3$)

Formalization in Lean under standard Lean axioms of the configuration-isomorphism uniqueness
statements used in Sections 1–4 of Erskine, Griggs, and Širáň, *"Fragments in symmetric
configurations with block size 3"* (`arXiv:2108.06795v1`, `arXiv:2108.06795`):

1. **Uniqueness of $7_3$**: every partial linear `3`-symmetric configuration on `7` points is
   isomorphic to the cyclic Fano plane `(ZMod 7, Configuration.FanoCyclicLine)`, is connected, and
   contains `28` triangles.
2. **Uniqueness of $8_3$**: every partial linear `3`-symmetric configuration on `8` points is
   isomorphic to the Möbius–Kantor configuration `(ZMod 8, MobiusKantorLine)`, is connected, and
   contains `24` triangles.
3. **Uniqueness of cyclic $9_3$**: every cyclic connected symmetric configuration `9_3` is
   isomorphic to `(ZMod 9, Configuration.CyclicLine 9 {0, 1, 3})`.
4. **Cremona–Richmond vs $W(2)$**: explicit configuration isomorphism between the `6`-element
   pair/partition model `(CremonaRichmondPoint, CremonaRichmondLine)` and the symplectic
   generalized quadrangle `GQ(2, 2)` (`(SymplecticTwoPoint, SymplecticTwoLine)`).

## Main declarations

- `Papers.arxiv_2108_06795.iso_fanoCyclic_of_card_seven`,
  `Papers.arxiv_2108_06795.isConnectedSymmetricConfig_of_card_seven`,
  `Papers.arxiv_2108_06795.triangleCount_eq_twentyEight_of_card_seven`:
  uniqueness of the Fano plane $7_3$ up to `Configuration.Iso`, automatic connectivity,
  and `t = 28`.
- `Papers.arxiv_2108_06795.iso_mobiusKantor_of_card_eight`,
  `Papers.arxiv_2108_06795.isConnectedSymmetricConfig_of_card_eight`,
  `Papers.arxiv_2108_06795.triangleCount_eq_twentyFour_of_card_eight`:
  uniqueness of the Möbius–Kantor configuration $8_3$ up to `Configuration.Iso`, automatic
  connectivity, and `t = 24`.
- `Papers.arxiv_2108_06795.iso_cyclicNine_of_isCyclicConfig`:
  uniqueness of the cyclic configuration $9_3$ up to `Configuration.Iso`.
- `Papers.arxiv_2108_06795.cremonaRichmondIsoSymplecticTwo`,
  `Papers.arxiv_2108_06795.nonempty_iso_cremonaRichmond_symplecticTwo`:
  explicit isomorphism between the Cremona–Richmond configuration $15_3$ and `GQ(2, 2)`.

## Source correspondence

- `Fragments.tex` (`arXiv:2108.06795v1`):
  - Section `` (line 97), Section `` (lines 164, 170, 178),
    and Section `` (line 204): uniqueness up to isomorphism of `7_3`, `8_3`,
    and the single cyclic `9_3` configuration.
  - Section `` (line 127): equivalence of the `6`-set Cremona–Richmond model
    and generalized quadrangle `GQ(2, 2)` (`W(2)`).

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_06795

section CollinearityAndLineHelpers

private lemma card_pointsOn_three {P L : Type*} [Membership P L] [Fintype P]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [Configuration.IsSymmetricConfig P L 3] (l : L) :
    (Finset.univ.filter fun p : P ↦ p ∈ l).card = 3 := by
  simpa [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
    Configuration.IsLineRegular.pointCount_eq (P := P) (k := 3) l

private lemma card_linesThrough_three {P L : Type*} [Membership P L] [Fintype L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [Configuration.IsSymmetricConfig P L 3] (p : P) :
    (Finset.univ.filter fun l : L ↦ p ∈ l).card = 3 := by
  simpa [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
    Configuration.IsPointRegular.lineCount_eq (L := L) (r := 3) p

private def collinearNeighbors {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [DecidableEq P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)] (p : P) : Finset P :=
  (Finset.univ.filter fun l : L ↦ p ∈ l).biUnion fun l ↦
    (Finset.univ.filter fun q : P ↦ q ∈ l).erase p

private lemma mem_collinearNeighbors {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [DecidableEq P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)] {p q : P} :
    q ∈ collinearNeighbors (L := L) p ↔ q ≠ p ∧ ∃ l : L, p ∈ l ∧ q ∈ l := by
  simp only [collinearNeighbors, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_erase, ne_eq]
  exact ⟨fun ⟨l, hpl, hqp, hql⟩ ↦ ⟨hqp, l, hpl, hql⟩, fun ⟨hqp, l, hpl, hql⟩ ↦ ⟨l, hpl, hqp, hql⟩⟩

private lemma card_collinearNeighbors {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [DecidableEq P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3] (p : P) :
    (collinearNeighbors (L := L) p).card = 6 := by
  classical
  rw [collinearNeighbors, Finset.card_biUnion]
  · have hfib : ∀ l ∈ Finset.univ.filter (fun l : L ↦ p ∈ l),
        ((Finset.univ.filter fun q : P ↦ q ∈ l).erase p).card = 2 := fun l hl ↦ by
      rw [Finset.card_erase_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩),
        card_pointsOn_three l]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, card_linesThrough_three p, smul_eq_mul]
  · intro l₁ hl₁ l₂ hl₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq₁ hq₂
    obtain ⟨hqne, hql₁⟩ := Finset.mem_erase.mp hq₁
    have hql₂ := (Finset.mem_erase.mp hq₂).2
    exact hne (Configuration.PartialLinear.eq_of_ne_point hqne
      (Finset.mem_filter.mp hql₁).2 (Finset.mem_filter.mp hl₁).2
      (Finset.mem_filter.mp hql₂).2 (Finset.mem_filter.mp hl₂).2)

private lemma third_point_of_line {P L : Type*} [Membership P L]
    [hSym : Configuration.IsSymmetricConfig P L 3]
    {l : L} {p₁ p₂ : P} (hne : p₁ ≠ p₂) (h₁ : p₁ ∈ l) (h₂ : p₂ ∈ l) :
    ∃ x : P, x ≠ p₁ ∧ x ≠ p₂ ∧ x ∈ l ∧ ∀ q : P, q ∈ l → q = p₁ ∨ q = p₂ ∨ q = x := by
  classical
  let _ : Finite {q : P // q ∈ l} := hSym.finite_pointsOn l
  let _ : Fintype {q : P // q ∈ l} := Fintype.ofFinite {q : P // q ∈ l}
  have hcard : Fintype.card {q : P // q ∈ l} = 3 := by
    rw [← Nat.card_eq_fintype_card, ← Configuration.pointCount, hSym.pointCount_eq l]
  let u₁ : {q : P // q ∈ l} := ⟨p₁, h₁⟩
  let u₂ : {q : P // q ∈ l} := ⟨p₂, h₂⟩
  have hu₁₂ : u₂ ≠ u₁ := fun h ↦ hne (Subtype.mk.inj h).symm
  let R : Finset {q : P // q ∈ l} := (Finset.univ.erase u₁).erase u₂
  have hc : R.card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu₁₂, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  obtain ⟨⟨x, hxl⟩, hx⟩ := Finset.card_eq_one.mp hc
  have hxm : (⟨x, hxl⟩ : {q : P // q ∈ l}) ∈ R := hx ▸ Finset.mem_singleton_self _
  have hx₂ : x ≠ p₂ := fun h ↦ (Finset.mem_erase.mp hxm).1 (Subtype.ext h)
  have hx₁ : x ≠ p₁ := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase hxm)).1 (Subtype.ext h)
  refine ⟨x, hx₁, hx₂, hxl, fun q hql ↦ ?_⟩
  by_cases hq1 : q = p₁
  · exact Or.inl hq1
  · by_cases hq2 : q = p₂
    · exact Or.inr (Or.inl hq2)
    · have hqs : (⟨q, hql⟩ : {r : P // r ∈ l}) ∈ R :=
        Finset.mem_erase.mpr ⟨fun h ↦ hq2 (Subtype.mk.inj h),
          Finset.mem_erase.mpr ⟨fun h ↦ hq1 (Subtype.mk.inj h), Finset.mem_univ _⟩⟩
      rw [hx, Finset.mem_singleton] at hqs
      exact Or.inr (Or.inr (Subtype.mk.inj hqs))

private lemma not_mem_of_shared_other {P L : Type*} [Membership P L]
    [Configuration.PartialLinear P L] {a b x : P} {l l' : L}
    (hax : a ≠ x) (hal : a ∈ l) (hbl : b ∈ l) (hal' : a ∈ l') (hxl' : x ∈ l') (hb_not : b ∉ l') :
    x ∉ l := fun hxl ↦
  hb_not ((Configuration.PartialLinear.eq_of_ne_point hax hal hxl hal' hxl') ▸ hbl)

private lemma mem_unique_third_point {P L : Type*} [Membership P L]
    [Configuration.IsSymmetricConfig P L 3]
    {l : L} {a b c : P} (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l)
    (havoid : ∀ x : P, x ≠ a → x ≠ b → x ≠ c → x ∉ l) : c ∈ l := by
  obtain ⟨x, hxa, hxb, hxl, _⟩ := third_point_of_line hab ha hb
  by_cases hxc : x = c
  · exact hxc ▸ hxl
  · exact False.elim (havoid x hxa hxb hxc hxl)

private lemma injective_of_triple_cover {n : ℕ} {P L : Type*}
    [Membership P L] [hSym : Configuration.IsSymmetricConfig P L 3]
    (f : ZMod n → P) (hf : Function.Injective f) (g : ZMod n → L)
    (hcov : ∀ k : ZMod n, f k ∈ g k ∧ f (k + 1) ∈ g k ∧ f (k + 3) ∈ g k)
    (hun : ∀ k₁ k₂ : ZMod n, k₁ ≠ k₂ →
      4 ≤ (({k₁, k₁ + 1, k₁ + 3} : Finset (ZMod n)) ∪ {k₂, k₂ + 1, k₂ + 3}).card) :
    Function.Injective g := by
  classical
  intro k₁ k₂ hgeq
  by_contra hne
  let _ : Finite {p : P // p ∈ g k₁} := hSym.finite_pointsOn (g k₁)
  let _ : Fintype {p : P // p ∈ g k₁} := Fintype.ofFinite {p : P // p ∈ g k₁}
  have hcard : Fintype.card {p : P // p ∈ g k₁} = 3 := by
    rw [← Nat.card_eq_fintype_card, ← Configuration.pointCount, hSym.pointCount_eq (g k₁)]
  let S : Finset (ZMod n) := {k₁, k₁ + 1, k₁ + 3} ∪ {k₂, k₂ + 1, k₂ + 3}
  have hmem : ∀ x ∈ S, f x ∈ g k₁ := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_insert.mp hx1 with h | hx1
      · rw [h]; exact (hcov k₁).1
      · rcases Finset.mem_insert.mp hx1 with h | hx1
        · rw [h]; exact (hcov k₁).2.1
        · rw [Finset.mem_singleton.mp hx1]; exact (hcov k₁).2.2
    · rw [hgeq]
      rcases Finset.mem_insert.mp hx2 with h | hx2
      · rw [h]; exact (hcov k₂).1
      · rcases Finset.mem_insert.mp hx2 with h | hx2
        · rw [h]; exact (hcov k₂).2.1
        · rw [Finset.mem_singleton.mp hx2]; exact (hcov k₂).2.2
  have hle : S.card ≤ (Finset.univ : Finset {p : P // p ∈ g k₁}).card :=
    Finset.card_le_card_of_injOn
      (fun x ↦ if hx : f x ∈ g k₁ then ⟨f x, hx⟩ else ⟨f k₁, (hcov k₁).1⟩)
      (fun x hx ↦ Finset.mem_univ _)
      (fun x hx y hy hxy ↦ by
        dsimp only at hxy
        simp only [hmem x hx, hmem y hy, ↓reduceDIte] at hxy
        exact hf (Subtype.mk.inj hxy))
  rw [Finset.card_univ, hcard] at hle
  dsimp only [S] at hle
  have h4 := hun k₁ k₂ hne
  omega

private lemma iso_of_cyclic013 {n : ℕ} [NeZero n] {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [Configuration.IsSymmetricConfig P L 3]
    {S : Finset (ZMod n)} (hS : S = {0, 1, 3}) (hS3 : S.card = 3)
    (hcardP : Fintype.card P = n) (hcardL : Fintype.card L = n)
    (f : ZMod n → P) (hf : Function.Injective f) (g : ZMod n → L)
    (hcov : ∀ k : ZMod n, f k ∈ g k ∧ f (k + 1) ∈ g k ∧ f (k + 3) ∈ g k)
    (hun : ∀ k₁ k₂ : ZMod n, k₁ ≠ k₂ →
      4 ≤ (({k₁, k₁ + 1, k₁ + 3} : Finset (ZMod n)) ∪ {k₂, k₂ + 1, k₂ + 3}).card) :
    Nonempty (Configuration.Iso P L (ZMod n) (Configuration.CyclicLine n S)) := by
  classical
  have hg : Function.Injective g := injective_of_triple_cover f hf g hcov hun
  let eP : ZMod n ≃ P := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, (ZMod.card n).trans hcardP.symm⟩)
  let gL : Configuration.CyclicLine n S → L := fun d ↦ g d.shift
  have hgL : Function.Injective gL := fun d₁ d₂ h ↦ Configuration.CyclicLine.ext (hg h)
  have hcardCL : Fintype.card (Configuration.CyclicLine n S) = n := by
    rw [Fintype.card_congr (Configuration.CyclicLine.equiv n S), ZMod.card]
  let eL : Configuration.CyclicLine n S ≃ L := Equiv.ofBijective gL
    ((Fintype.bijective_iff_injective_and_card gL).mpr ⟨hgL, hcardCL.trans hcardL.symm⟩)
  refine ⟨⟨eP.symm, eL.symm, fun {p l} ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := eP.surjective p
  obtain ⟨d, rfl⟩ := eL.surjective l
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change x ∈ d ↔ f x ∈ g d.shift
  let A₁ : Finset (ZMod n) := Finset.univ.filter fun y : ZMod n ↦ y ∈ d
  let A₂ : Finset (ZMod n) := Finset.univ.filter fun y : ZMod n ↦ f y ∈ g d.shift
  have hsub : A₁ ⊆ A₂ := fun y hy ↦ by
    have hym := (Finset.mem_filter.mp hy).2
    rw [Configuration.CyclicLine.mem_iff] at hym
    have hym' : y - d.shift ∈ ({0, 1, 3} : Finset (ZMod n)) := by
      simpa only [hS] using hym
    simp only [Finset.mem_insert, Finset.mem_singleton] at hym'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hym' with h | h | h
    · have hyk : y = d.shift := by linear_combination h
      exact hyk ▸ (hcov d.shift).1
    · have hyk : y = d.shift + 1 := by linear_combination h
      exact hyk ▸ (hcov d.shift).2.1
    · have hyk : y = d.shift + 3 := by linear_combination h
      exact hyk ▸ (hcov d.shift).2.2
  have hA₁ : A₁.card = 3 := by
    have hp := Configuration.CyclicLine.pointCount_eq S d
    rw [hS3] at hp
    simpa [A₁, Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using hp
  have hA₂ : A₂.card = 3 := by
    have hbij : A₂.card = (Finset.univ.filter fun q : P ↦ q ∈ g d.shift).card :=
      Finset.card_bij (fun y _ ↦ f y)
        (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ _ _ h ↦ hf h)
        (fun q hq ↦ ⟨eP.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [show f (eP.symm q) = q from eP.apply_symm_apply q]
          exact (Finset.mem_filter.mp hq).2⟩, eP.apply_symm_apply q⟩)
    exact hbij.trans (card_pointsOn_three (g d.shift))
  have hAeq : A₁ = A₂ := Finset.eq_of_subset_of_card_le hsub (by rw [hA₁, hA₂])
  have heq : x ∈ A₁ ↔ x ∈ A₂ := by rw [hAeq]
  simpa only [A₁, A₂, Finset.mem_filter, Finset.mem_univ, true_and] using heq

end CollinearityAndLineHelpers

section FanoUniqueness

private lemma fano_triple_union_card_ge_four :
    ∀ k₁ k₂ : ZMod 7, k₁ ≠ k₂ →
      4 ≤ (({k₁, k₁ + 1, k₁ + 3} : Finset (ZMod 7)) ∪ {k₂, k₂ + 1, k₂ + 3}).card := by
  decide

private lemma zmod7_table_injective {P : Type*} (p₀ p₁ p₂ p₃ p₄ p₅ p₆ : P)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h03 : p₀ ≠ p₃) (h04 : p₀ ≠ p₄) (h05 : p₀ ≠ p₅)
    (h06 : p₀ ≠ p₆) (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄) (h15 : p₁ ≠ p₅)
    (h16 : p₁ ≠ p₆) (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h25 : p₂ ≠ p₅) (h26 : p₂ ≠ p₆)
    (h34 : p₃ ≠ p₄) (h35 : p₃ ≠ p₅) (h36 : p₃ ≠ p₆) (h45 : p₄ ≠ p₅) (h46 : p₄ ≠ p₆)
    (h56 : p₅ ≠ p₆) :
    Function.Injective (fun k : ZMod 7 ↦ match k.val with
      | 0 => p₀ | 1 => p₁ | 2 => p₂ | 3 => p₃ | 4 => p₄ | 5 => p₅ | _ => p₆) := by
  let L : List P := [p₀, p₁, p₂, p₃, p₄, p₅, p₆]
  have hnd : L.Nodup := by
    simp only [L, List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or, ← ne_eq, not_false_eq_true, and_true]
    exact ⟨⟨h01, h02, h03, h04, h05, h06⟩, ⟨h12, h13, h14, h15, h16⟩,
      ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩
  have heq : ∀ k : ZMod 7, (match k.val with
      | 0 => p₀ | 1 => p₁ | 2 => p₂ | 3 => p₃ | 4 => p₄ | 5 => p₅ | _ => p₆) =
      L[k.val]'(k.val_lt) := fun k ↦ by
    fin_cases k <;> rfl
  intro x y hxy
  dsimp only at hxy
  rw [heq x, heq y, hnd.getElem_inj_iff] at hxy
  exact ZMod.val_injective 7 hxy

/-- Every finite partial linear `3`-symmetric configuration on `7` points is isomorphic to the
cyclic Fano plane `(ZMod 7, Configuration.FanoCyclicLine)`. -/
theorem iso_fanoCyclic_of_card_seven {P L : Type*} [Membership P L] [Fintype P] [Finite L]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    (hcard : Fintype.card P = 7) :
    Nonempty (Configuration.Iso P L (ZMod 7) Configuration.FanoCyclicLine) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype L
  have hcardL : Fintype.card L = 7 :=
    (Configuration.IsSymmetricConfig.fintypeCard_points_eq_fintypeCard_lines
      (P := P) (L := L) (k := 3) (by decide)).symm.trans hcard
  have hcollinear : ∀ p q : P, p ≠ q → ∃ l : L, p ∈ l ∧ q ∈ l := fun p q hne ↦ by
    have heq : collinearNeighbors (L := L) p = Finset.univ.erase p :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ Finset.mem_erase.mpr ⟨(mem_collinearNeighbors.mp hx).1, Finset.mem_univ x⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, hcard,
          card_collinearNeighbors (P := P) (L := L) p])
    have hq : q ∈ collinearNeighbors (L := L) p := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ q⟩
    exact (mem_collinearNeighbors.mp hq).2
  obtain ⟨p₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card P)
  obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp
    (by rw [card_linesThrough_three (P := P) p₀]; decide :
      0 < (Finset.univ.filter fun l : L ↦ p₀ ∈ l).card)
  have hp₀l₀ : p₀ ∈ l₀ := (Finset.mem_filter.mp hl₀).2
  obtain ⟨p₁, p₃, h13, h10, h30, hp₁l₀_mem, hp₃l₀_mem, hl₀_pts⟩ :=
    exists_two_other_of_card_three (card_pointsOn_three (P := P) (L := L) l₀)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀l₀⟩)
  have hp₁l₀ : p₁ ∈ l₀ := (Finset.mem_filter.mp hp₁l₀_mem).2
  have hp₃l₀ : p₃ ∈ l₀ := (Finset.mem_filter.mp hp₃l₀_mem).2
  have h01 : p₀ ≠ p₁ := h10.symm
  have h03 : p₀ ≠ p₃ := h30.symm
  have h31 : p₃ ≠ p₁ := h13.symm
  obtain ⟨l₁, hl₁⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hl₀, card_linesThrough_three (P := P) p₀]
    decide : 0 < ((Finset.univ.filter fun l : L ↦ p₀ ∈ l).erase l₀).card)
  obtain ⟨hl₁₀, hl₁m⟩ := Finset.mem_erase.mp hl₁
  have hp₀l₁ : p₀ ∈ l₁ := (Finset.mem_filter.mp hl₁m).2
  obtain ⟨p₂, p₆, h26, h20, h60, hp₂l₁_mem, hp₆l₁_mem, hl₁_pts⟩ :=
    exists_two_other_of_card_three (card_pointsOn_three (P := P) (L := L) l₁)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀l₁⟩)
  have hp₂l₁ : p₂ ∈ l₁ := (Finset.mem_filter.mp hp₂l₁_mem).2
  have hp₆l₁ : p₆ ∈ l₁ := (Finset.mem_filter.mp hp₆l₁_mem).2
  have h02 : p₀ ≠ p₂ := h20.symm
  have h06 : p₀ ≠ p₆ := h60.symm
  have h62 : p₆ ≠ p₂ := h26.symm
  have h12 : p₁ ≠ p₂ := fun h ↦
    hl₁₀.symm (Configuration.PartialLinear.eq_of_ne_point h01 hp₀l₀ hp₁l₀ hp₀l₁ (h ▸ hp₂l₁))
  have h16 : p₁ ≠ p₆ := fun h ↦
    hl₁₀.symm (Configuration.PartialLinear.eq_of_ne_point h01 hp₀l₀ hp₁l₀ hp₀l₁ (h ▸ hp₆l₁))
  have h32 : p₃ ≠ p₂ := fun h ↦
    hl₁₀.symm (Configuration.PartialLinear.eq_of_ne_point h03 hp₀l₀ hp₃l₀ hp₀l₁ (h ▸ hp₂l₁))
  have h36 : p₃ ≠ p₆ := fun h ↦
    hl₁₀.symm (Configuration.PartialLinear.eq_of_ne_point h03 hp₀l₀ hp₃l₀ hp₀l₁ (h ▸ hp₆l₁))
  have h21 : p₂ ≠ p₁ := h12.symm
  have h61 : p₆ ≠ p₁ := h16.symm
  have h23 : p₂ ≠ p₃ := h32.symm
  have h63 : p₆ ≠ p₃ := h36.symm
  obtain ⟨m, hp₁m, hp₂m⟩ := hcollinear p₁ p₂ h12
  have hm_ne_l₀ : m ≠ l₀ := fun h ↦ by
    have hmem : p₂ ∈ ({p₀, p₁, p₃} : Finset P) := by
      rw [← hl₀_pts]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hp₂m⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h' | h' | h'
    · exact h20 h'
    · exact h21 h'
    · exact h23 h'
  have hm_ne_l₁ : m ≠ l₁ := fun h ↦ by
    have hmem : p₁ ∈ ({p₀, p₂, p₆} : Finset P) := by
      rw [← hl₁_pts]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hp₁m⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h' | h' | h'
    · exact h10 h'
    · exact h12 h'
    · exact h16 h'
  obtain ⟨p₄, h41, h42, hp₄m, hm_pts⟩ := third_point_of_line h12 hp₁m hp₂m
  have h40 : p₄ ≠ p₀ := fun h ↦
    hm_ne_l₀ (Configuration.PartialLinear.eq_of_ne_point h10 hp₁m (h ▸ hp₄m) hp₁l₀ hp₀l₀)
  have h43 : p₄ ≠ p₃ := fun h ↦
    hm_ne_l₀ (Configuration.PartialLinear.eq_of_ne_point h13 hp₁m (h ▸ hp₄m) hp₁l₀ hp₃l₀)
  have h46 : p₄ ≠ p₆ := fun h ↦
    hm_ne_l₁ (Configuration.PartialLinear.eq_of_ne_point h26 hp₂m (h ▸ hp₄m) hp₂l₁ hp₆l₁)
  have h04 : p₀ ≠ p₄ := h40.symm
  have h14 : p₁ ≠ p₄ := h41.symm
  have h24 : p₂ ≠ p₄ := h42.symm
  have h34 : p₃ ≠ p₄ := h43.symm
  have h64 : p₆ ≠ p₄ := h46.symm
  have hS6_card : ({p₀, p₁, p₂, p₃, p₄, p₆} : Finset P).card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h46]
    · simp [h34, h36]
    · simp [h23, h24, h26]
    · simp [h12, h13, h14, h16]
    · simp [h01, h02, h03, h04, h06]
  have hrem1 : (Finset.univ \ ({p₀, p₁, p₂, p₃, p₄, p₆} : Finset P)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hS6_card]
  obtain ⟨p₅, hp₅_eq⟩ := Finset.card_eq_one.mp hrem1
  have hp₅_not : p₅ ∉ ({p₀, p₁, p₂, p₃, p₄, p₆} : Finset P) := by
    have hm : p₅ ∈ Finset.univ \ ({p₀, p₁, p₂, p₃, p₄, p₆} : Finset P) := by
      rw [hp₅_eq]; exact Finset.mem_singleton_self p₅
    exact (Finset.mem_sdiff.mp hm).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hp₅_not
  rcases hp₅_not with ⟨h50, h51, h52, h53, h54, h56⟩
  have h05 : p₀ ≠ p₅ := h50.symm
  have h15 : p₁ ≠ p₅ := h51.symm
  have h25 : p₂ ≠ p₅ := h52.symm
  have h35 : p₃ ≠ p₅ := h53.symm
  have h45 : p₄ ≠ p₅ := h54.symm
  have h65 : p₆ ≠ p₅ := h56.symm
  have hp_cases : ∀ x : P, x = p₀ ∨ x = p₁ ∨ x = p₂ ∨ x = p₃ ∨ x = p₄ ∨ x = p₅ ∨ x = p₆ := by
    intro x
    by_contra hnot
    simp only [not_or] at hnot
    have hmS : x ∈ Finset.univ \ ({p₀, p₁, p₂, p₃, p₄, p₆} : Finset P) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hnot.1, hnot.2]⟩
    rw [hp₅_eq, Finset.mem_singleton] at hmS
    exact hnot.2.2.2.2.2.1 hmS
  have hp₀_not_m : p₀ ∉ m := fun h ↦ by rcases hm_pts p₀ h with rfl | rfl | rfl <;> contradiction
  have hp₃_not_m : p₃ ∉ m := fun h ↦ by rcases hm_pts p₃ h with rfl | rfl | rfl <;> contradiction
  have hp₆_not_m : p₆ ∉ m := fun h ↦ by rcases hm_pts p₆ h with rfl | rfl | rfl <;> contradiction
  have hp₁_not_l₁ : p₁ ∉ l₁ := fun h ↦ by
    have : p₁ ∈ ({p₀, p₂, p₆} : Finset P) := hl₁_pts ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    simp [h10, h12, h16] at this
  have hp₃_not_l₁ : p₃ ∉ l₁ := fun h ↦ by
    have : p₃ ∈ ({p₀, p₂, p₆} : Finset P) := hl₁_pts ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    simp [h30, h32, h36] at this
  have hp₄_not_l₁ : p₄ ∉ l₁ := fun h ↦ by
    have : p₄ ∈ ({p₀, p₂, p₆} : Finset P) := hl₁_pts ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    simp [h40, h42, h46] at this
  have hp₅_not_l₁ : p₅ ∉ l₁ := fun h ↦ by
    have : p₅ ∈ ({p₀, p₂, p₆} : Finset P) := hl₁_pts ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    simp [h50, h52, h56] at this
  have hp₂_not_l₀ : p₂ ∉ l₀ := fun h ↦ by
    have : p₂ ∈ ({p₀, p₁, p₃} : Finset P) := hl₀_pts ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    simp [h20, h21, h23] at this
  have hp₄_not_l₀ : p₄ ∉ l₀ := fun h ↦ by
    have : p₄ ∈ ({p₀, p₁, p₃} : Finset P) := hl₀_pts ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    simp [h40, h41, h43] at this
  have hp₆_not_l₀ : p₆ ∉ l₀ := fun h ↦ by
    have : p₆ ∈ ({p₀, p₁, p₃} : Finset P) := hl₀_pts ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    simp [h60, h61, h63] at this
  obtain ⟨l₄, hp₄l₄, hp₀l₄⟩ := hcollinear p₄ p₀ h40
  have hp₅l₄ : p₅ ∈ l₄ := mem_unique_third_point h40 hp₄l₄ hp₀l₄ fun x hx4 hx0 hx5 ↦ by
    rcases hp_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hx0
    · exact not_mem_of_shared_other h01 hp₀l₄ hp₄l₄ hp₀l₀ hp₁l₀ hp₄_not_l₀
    · exact not_mem_of_shared_other h42 hp₄l₄ hp₀l₄ hp₄m hp₂m hp₀_not_m
    · exact not_mem_of_shared_other h03 hp₀l₄ hp₄l₄ hp₀l₀ hp₃l₀ hp₄_not_l₀
    · exact absurd rfl hx4
    · exact absurd rfl hx5
    · exact not_mem_of_shared_other h06 hp₀l₄ hp₄l₄ hp₀l₁ hp₆l₁ hp₄_not_l₁
  obtain ⟨l₂, hp₂l₂, hp₃l₂⟩ := hcollinear p₂ p₃ h23
  have hp₅l₂ : p₅ ∈ l₂ := mem_unique_third_point h23 hp₂l₂ hp₃l₂ fun x hx2 hx3 hx5 ↦ by
    rcases hp_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_mem_of_shared_other h20 hp₂l₂ hp₃l₂ hp₂l₁ hp₀l₁ hp₃_not_l₁
    · exact not_mem_of_shared_other h31 hp₃l₂ hp₂l₂ hp₃l₀ hp₁l₀ hp₂_not_l₀
    · exact absurd rfl hx2
    · exact absurd rfl hx3
    · exact not_mem_of_shared_other h24 hp₂l₂ hp₃l₂ hp₂m hp₄m hp₃_not_m
    · exact absurd rfl hx5
    · exact not_mem_of_shared_other h26 hp₂l₂ hp₃l₂ hp₂l₁ hp₆l₁ hp₃_not_l₁
  have hp₃_not_l₄ : p₃ ∉ l₄ :=
    not_mem_of_shared_other h03 hp₀l₄ hp₄l₄ hp₀l₀ hp₃l₀ hp₄_not_l₀
  have hp₆_not_l₄ : p₆ ∉ l₄ :=
    not_mem_of_shared_other h06 hp₀l₄ hp₄l₄ hp₀l₁ hp₆l₁ hp₄_not_l₁
  have hp₆_not_l₂ : p₆ ∉ l₂ :=
    not_mem_of_shared_other h26 hp₂l₂ hp₃l₂ hp₂l₁ hp₆l₁ hp₃_not_l₁
  obtain ⟨l₃, hp₃l₃, hp₄l₃⟩ := hcollinear p₃ p₄ h34
  have hp₆l₃ : p₆ ∈ l₃ := mem_unique_third_point h34 hp₃l₃ hp₄l₃ fun x hx3 hx4 hx6 ↦ by
    rcases hp_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_mem_of_shared_other h30 hp₃l₃ hp₄l₃ hp₃l₀ hp₀l₀ hp₄_not_l₀
    · exact not_mem_of_shared_other h31 hp₃l₃ hp₄l₃ hp₃l₀ hp₁l₀ hp₄_not_l₀
    · exact not_mem_of_shared_other h42 hp₄l₃ hp₃l₃ hp₄m hp₂m hp₃_not_m
    · exact absurd rfl hx3
    · exact absurd rfl hx4
    · exact not_mem_of_shared_other h45 hp₄l₃ hp₃l₃ hp₄l₄ hp₅l₄ hp₃_not_l₄
    · exact absurd rfl hx6
  obtain ⟨l₅, hp₅l₅, hp₆l₅⟩ := hcollinear p₅ p₆ h56
  have hp₁l₅ : p₁ ∈ l₅ := mem_unique_third_point h56 hp₅l₅ hp₆l₅ fun x hx5 hx6 hx1 ↦ by
    rcases hp_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_mem_of_shared_other h60 hp₆l₅ hp₅l₅ hp₆l₁ hp₀l₁ hp₅_not_l₁
    · exact absurd rfl hx1
    · exact not_mem_of_shared_other h62 hp₆l₅ hp₅l₅ hp₆l₁ hp₂l₁ hp₅_not_l₁
    · exact not_mem_of_shared_other h53 hp₅l₅ hp₆l₅ hp₅l₂ hp₃l₂ hp₆_not_l₂
    · exact not_mem_of_shared_other h54 hp₅l₅ hp₆l₅ hp₅l₄ hp₄l₄ hp₆_not_l₄
    · exact absurd rfl hx5
    · exact absurd rfl hx6
  let f : ZMod 7 → P := fun k ↦ match k.val with
    | 0 => p₀ | 1 => p₁ | 2 => p₂ | 3 => p₃ | 4 => p₄ | 5 => p₅ | _ => p₆
  let g : ZMod 7 → L := fun k ↦ match k.val with
    | 0 => l₀ | 1 => m | 2 => l₂ | 3 => l₃ | 4 => l₄ | 5 => l₅ | _ => l₁
  have hf : Function.Injective f := zmod7_table_injective p₀ p₁ p₂ p₃ p₄ p₅ p₆
    h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
  have hcov : ∀ k : ZMod 7, f k ∈ g k ∧ f (k + 1) ∈ g k ∧ f (k + 3) ∈ g k := fun k ↦ by
    fin_cases k
    · exact ⟨hp₀l₀, hp₁l₀, hp₃l₀⟩
    · exact ⟨hp₁m, hp₂m, hp₄m⟩
    · exact ⟨hp₂l₂, hp₃l₂, hp₅l₂⟩
    · exact ⟨hp₃l₃, hp₄l₃, hp₆l₃⟩
    · exact ⟨hp₄l₄, hp₅l₄, hp₀l₄⟩
    · exact ⟨hp₅l₅, hp₆l₅, hp₁l₅⟩
    · exact ⟨hp₆l₁, hp₀l₁, hp₂l₁⟩
  exact iso_of_cyclic013 Configuration.fanoDiffSet_def
    (by rw [Configuration.fanoDiffSet_def]; decide) hcard hcardL f hf g hcov
    fano_triple_union_card_ge_four

/-- Every finite partial linear `3`-symmetric configuration on `7` points is automatically
connected (`IsConnectedSymmetricConfig`). -/
theorem isConnectedSymmetricConfig_of_card_seven {P L : Type*} [Membership P L]
    [Fintype P] [Finite L] [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3] (hcard : Fintype.card P = 7) :
    IsConnectedSymmetricConfig P L := by
  obtain ⟨iso⟩ := iso_fanoCyclic_of_card_seven (L := L) hcard
  exact (Iso.isConnectedSymmetricConfig_iff iso).mpr fanoCyclic_counts.1

/-- Every finite partial linear `3`-symmetric configuration on `7` points contains `28` triangles.
-/
theorem triangleCount_eq_twentyEight_of_card_seven {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    (hcard : Fintype.card P = 7) :
    triangleCount P L = 28 := by
  obtain ⟨iso⟩ := iso_fanoCyclic_of_card_seven (L := L) hcard
  exact (Iso.triangleCount_eq iso).trans fanoCyclic_counts.2.2.1

end FanoUniqueness

section MobiusKantorUniqueness

private lemma mobius_triple_union_card_ge_four :
    ∀ k₁ k₂ : ZMod 8, k₁ ≠ k₂ →
      4 ≤ (({k₁, k₁ + 1, k₁ + 3} : Finset (ZMod 8)) ∪ {k₂, k₂ + 1, k₂ + 3}).card := by
  decide

private noncomputable def antipode {P : Type*} (L : Type*) [Membership P L] [Fintype P]
    [Fintype L] [DecidableEq P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    (hcard : Fintype.card P = 8) (p : P) : P := by
  classical
  have hsub : collinearNeighbors (L := L) p ⊆ Finset.univ.erase p := fun q hq ↦
    Finset.mem_erase.mpr ⟨(mem_collinearNeighbors.mp hq).1, Finset.mem_univ q⟩
  have hc1 : (Finset.univ.erase p \ collinearNeighbors (L := L) p).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ, hcard, card_collinearNeighbors (P := P) (L := L) p]
  exact (Finset.card_eq_one.mp hc1).choose

private lemma antipode_spec {P : Type*} (L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [DecidableEq P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    (hcard : Fintype.card P = 8) (p : P) :
    antipode L hcard p ≠ p ∧ ¬ ∃ l : L, p ∈ l ∧ antipode L hcard p ∈ l := by
  classical
  have hsub : collinearNeighbors (L := L) p ⊆ Finset.univ.erase p := fun q hq ↦
    Finset.mem_erase.mpr ⟨(mem_collinearNeighbors.mp hq).1, Finset.mem_univ q⟩
  have hc1 : (Finset.univ.erase p \ collinearNeighbors (L := L) p).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ, hcard, card_collinearNeighbors (P := P) (L := L) p]
  have hsing := (Finset.card_eq_one.mp hc1).choose_spec
  have hmem : antipode L hcard p ∈ Finset.univ.erase p \ collinearNeighbors (L := L) p := by
    have h0 : (Finset.card_eq_one.mp hc1).choose ∈
        ({(Finset.card_eq_one.mp hc1).choose} : Finset P) := Finset.mem_singleton_self _
    rwa [← hsing] at h0
  rw [Finset.mem_sdiff, Finset.mem_erase, mem_collinearNeighbors] at hmem
  exact ⟨hmem.1.1, fun ⟨l, hpl, hql⟩ ↦ hmem.2 ⟨hmem.1.1, l, hpl, hql⟩⟩

private lemma antipode_unique {P : Type*} (L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [DecidableEq P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    (hcard : Fintype.card P = 8) {p q : P} (hne : q ≠ p) (hnc : ¬ ∃ l : L, p ∈ l ∧ q ∈ l) :
    q = antipode L hcard p := by
  classical
  have hsub : collinearNeighbors (L := L) p ⊆ Finset.univ.erase p := fun r hr ↦
    Finset.mem_erase.mpr ⟨(mem_collinearNeighbors.mp hr).1, Finset.mem_univ r⟩
  have hc1 : (Finset.univ.erase p \ collinearNeighbors (L := L) p).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ, hcard, card_collinearNeighbors (P := P) (L := L) p]
  have hsing := (Finset.card_eq_one.mp hc1).choose_spec
  have hq : q ∈ Finset.univ.erase p \ collinearNeighbors (L := L) p :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ q⟩,
      fun h ↦ hnc (mem_collinearNeighbors.mp h).2⟩
  rw [hsing, Finset.mem_singleton] at hq
  exact hq

private lemma antipode_involutive {P : Type*} (L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [DecidableEq P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    (hcard : Fintype.card P = 8) (p : P) :
    antipode L hcard (antipode L hcard p) = p :=
  (antipode_unique L hcard (antipode_spec L hcard p).1.symm
    (fun ⟨l, h1, h2⟩ ↦ (antipode_spec L hcard p).2 ⟨l, h2, h1⟩)).symm

private lemma collinear_of_ne_antipode {P : Type*} (L : Type*) [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    (hcard : Fintype.card P = 8) {p q : P} (hqp : q ≠ p) (hqa : q ≠ antipode L hcard p) :
    ∃ l : L, p ∈ l ∧ q ∈ l := by
  by_contra hnc
  exact hqa (antipode_unique L hcard hqp hnc)

private lemma not_mem_of_antipode {P : Type*} (L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [DecidableEq P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    (hcard : Fintype.card P = 8) {p : P} {l : L} (hp : p ∈ l) :
    antipode L hcard p ∉ l := fun ha ↦
  (antipode_spec L hcard p).2 ⟨l, hp, ha⟩

private lemma zmod8_table_injective {P : Type*} (p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ : P)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h03 : p₀ ≠ p₃) (h04 : p₀ ≠ p₄) (h05 : p₀ ≠ p₅)
    (h06 : p₀ ≠ p₆) (h07 : p₀ ≠ p₇) (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h15 : p₁ ≠ p₅) (h16 : p₁ ≠ p₆) (h17 : p₁ ≠ p₇) (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄)
    (h25 : p₂ ≠ p₅) (h26 : p₂ ≠ p₆) (h27 : p₂ ≠ p₇) (h34 : p₃ ≠ p₄) (h35 : p₃ ≠ p₅)
    (h36 : p₃ ≠ p₆) (h37 : p₃ ≠ p₇) (h45 : p₄ ≠ p₅) (h46 : p₄ ≠ p₆) (h47 : p₄ ≠ p₇)
    (h56 : p₅ ≠ p₆) (h57 : p₅ ≠ p₇) (h67 : p₆ ≠ p₇) :
    Function.Injective (fun k : ZMod 8 ↦ match k.val with
      | 0 => p₀ | 1 => p₁ | 2 => p₂ | 3 => p₃ | 4 => p₄ | 5 => p₅ | 6 => p₆ | _ => p₇) := by
  let L : List P := [p₀, p₁, p₂, p₃, p₄, p₅, p₆, p₇]
  have hnd : L.Nodup := by
    simp only [L, List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or, ← ne_eq, not_false_eq_true, and_true]
    exact ⟨⟨h01, h02, h03, h04, h05, h06, h07⟩, ⟨h12, h13, h14, h15, h16, h17⟩,
      ⟨h23, h24, h25, h26, h27⟩, ⟨h34, h35, h36, h37⟩, ⟨h45, h46, h47⟩, ⟨h56, h57⟩, h67⟩
  have heq : ∀ k : ZMod 8, (match k.val with
      | 0 => p₀ | 1 => p₁ | 2 => p₂ | 3 => p₃ | 4 => p₄ | 5 => p₅ | 6 => p₆ | _ => p₇) =
      L[k.val]'(k.val_lt) := fun k ↦ by
    fin_cases k <;> rfl
  intro x y hxy
  dsimp only at hxy
  rw [heq x, heq y, hnd.getElem_inj_iff] at hxy
  exact ZMod.val_injective 8 hxy

private lemma mobius_split_pencil {P L : Type*} [Membership P L] [Fintype P] [DecidableEq P]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    (opp : P → P) (hopp_invol : ∀ p : P, opp (opp p) = p)
    (hnot_opp : ∀ {p : P} {l : L}, p ∈ l → opp p ∉ l)
    {p₀ p₁ p₃ p₄ p₅ p₇ u v : P} (hp₄ : p₄ = opp p₀)
    (h50 : p₅ ≠ p₀) (h70 : p₇ ≠ p₀) (huv : u ≠ v)
    {l₀ : L} (hp₀l₀ : p₀ ∈ l₀) (hp₁l₀ : p₁ ∈ l₀) (hp₃l₀ : p₃ ∈ l₀)
    (huv_eq : Finset.univ \ ({p₀, p₁, p₃, p₄, p₅, p₇} : Finset P) = {u, v})
    (hopp_u_eq : opp u = v)
    (a₁ a₂ : L) (ha₁₂ : a₁ ≠ a₂) (ha₁l₀ : a₁ ≠ l₀) (ha₂l₀ : a₂ ≠ l₀)
    (hp₀a₁ : p₀ ∈ a₁) (hp₀a₂ : p₀ ∈ a₂) (hp₇a₁ : p₇ ∈ a₁) :
    ∃ p₂ ∈ a₁, (p₂ = u ∨ p₂ = v) ∧ opp p₂ ∈ a₂ ∧ p₅ ∈ a₂ := by
  classical
  let S₆ : Finset P := {p₀, p₁, p₃, p₄, p₅, p₇}
  have hsub_line : ∀ (a : L), a ≠ l₀ → p₀ ∈ a →
      (Finset.univ.filter fun q : P ↦ q ∈ a).erase p₀ ⊆ {p₅, p₇, u, v} := by
    intro a hal₀ hp₀a q hq
    obtain ⟨hq0, hqf⟩ := Finset.mem_erase.mp hq
    have hqa : q ∈ a := (Finset.mem_filter.mp hqf).2
    have hq4 : q ≠ p₄ := fun h ↦ hnot_opp hp₀a (hp₄ ▸ (h ▸ hqa))
    have hq1 : q ≠ p₁ := fun h ↦
      hal₀ (Configuration.PartialLinear.eq_of_ne_point hq0 hqa hp₀a (h ▸ hp₁l₀) hp₀l₀)
    have hq3 : q ≠ p₃ := fun h ↦
      hal₀ (Configuration.PartialLinear.eq_of_ne_point hq0 hqa hp₀a (h ▸ hp₃l₀) hp₀l₀)
    by_cases hqS : q ∈ S₆
    · simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hqS
      rcases hqS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hq0
      · exact absurd rfl hq1
      · exact absurd rfl hq3
      · exact absurd rfl hq4
      · simp
      · simp
    · have hm : q ∈ ({u, v} : Finset P) := by
        rw [← huv_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqS⟩
      rcases Finset.mem_insert.mp hm with rfl | hqv
      · simp
      · rw [Finset.mem_singleton.mp hqv]; simp
  have ha₁_sub := hsub_line a₁ ha₁l₀ hp₀a₁
  have ha₂_sub := hsub_line a₂ ha₂l₀ hp₀a₂
  have hdisj : Disjoint ((Finset.univ.filter fun q : P ↦ q ∈ a₁).erase p₀)
      ((Finset.univ.filter fun q : P ↦ q ∈ a₂).erase p₀) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    obtain ⟨hq0, h1f⟩ := Finset.mem_erase.mp h1
    have h2f := (Finset.mem_erase.mp h2).2
    exact ha₁₂ (Configuration.PartialLinear.eq_of_ne_point hq0
      (Finset.mem_filter.mp h1f).2 hp₀a₁ (Finset.mem_filter.mp h2f).2 hp₀a₂)
  have hunion_eq : (Finset.univ.filter fun q : P ↦ q ∈ a₁).erase p₀ ∪
      (Finset.univ.filter fun q : P ↦ q ∈ a₂).erase p₀ = {p₅, p₇, u, v} := by
    refine Finset.eq_of_subset_of_card_le (Finset.union_subset ha₁_sub ha₂_sub) ?_
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀a₁⟩),
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀a₂⟩),
      card_pointsOn_three a₁, card_pointsOn_three a₂]
    exact (Finset.card_le_four : ({p₅, p₇, u, v} : Finset P).card ≤ 4).trans (by decide)
  have hp₅_not_a₁ : p₅ ∉ a₁ := fun hp₅a₁ ↦ by
    have ha₂_sub2 : (Finset.univ.filter fun q : P ↦ q ∈ a₂).erase p₀ ⊆ {u, v} := by
      intro q hq
      have hqm : q ∈ ({p₅, p₇, u, v} : Finset P) := ha₂_sub hq
      have hq5 : q ≠ p₅ := fun h ↦ Finset.disjoint_left.mp hdisj
        (Finset.mem_erase.mpr ⟨h50, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₅a₁⟩⟩) (h ▸ hq)
      have hq7 : q ≠ p₇ := fun h ↦ Finset.disjoint_left.mp hdisj
        (Finset.mem_erase.mpr ⟨h70, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₇a₁⟩⟩) (h ▸ hq)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
      rcases hqm with rfl | rfl | rfl | rfl
      · exact absurd rfl hq5
      · exact absurd rfl hq7
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hc2 : ((Finset.univ.filter fun q : P ↦ q ∈ a₂).erase p₀).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀a₂⟩),
        card_pointsOn_three a₂]
    have heq_uv : (Finset.univ.filter fun q : P ↦ q ∈ a₂).erase p₀ = {u, v} :=
      Finset.eq_of_subset_of_card_le ha₂_sub2 (by rw [hc2, Finset.card_pair huv])
    have hua₂ : u ∈ a₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp
      (heq_uv ▸ Finset.mem_insert_self u {v})).2).2
    have hva₂ : v ∈ a₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp
      (heq_uv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2).2
    exact hnot_opp hua₂ (hopp_u_eq.symm ▸ hva₂)
  obtain ⟨z, hz7, hz0, hza₁, _⟩ := third_point_of_line h70 hp₇a₁ hp₀a₁
  have hzm : z ∈ ({p₅, p₇, u, v} : Finset P) :=
    ha₁_sub (Finset.mem_erase.mpr ⟨hz0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hza₁⟩⟩)
  have hzuv : z = u ∨ z = v := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
    rcases hzm with rfl | rfl | rfl | rfl
    · exact absurd hza₁ hp₅_not_a₁
    · exact absurd rfl hz7
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hoppz : opp z ∈ a₂ := by
    have hopp_uv : opp z ∈ ({u, v} : Finset P) := by
      rcases hzuv with rfl | rfl
      · simp [hopp_u_eq]
      · rw [← hopp_u_eq, hopp_invol]; simp
    have hopp_union : opp z ∈ (Finset.univ.filter fun q : P ↦ q ∈ a₁).erase p₀ ∪
        (Finset.univ.filter fun q : P ↦ q ∈ a₂).erase p₀ := by
      rw [hunion_eq]
      rcases Finset.mem_insert.mp hopp_uv with h | h
      · simp [h]
      · simp [Finset.mem_singleton.mp h]
    rcases Finset.mem_union.mp hopp_union with h1 | h2
    · exact False.elim (hnot_opp hza₁ (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2)
    · exact (Finset.mem_filter.mp (Finset.mem_erase.mp h2).2).2
  have hp₅a₂ : p₅ ∈ a₂ := by
    have hm5 : p₅ ∈ (Finset.univ.filter fun q : P ↦ q ∈ a₁).erase p₀ ∪
        (Finset.univ.filter fun q : P ↦ q ∈ a₂).erase p₀ := by rw [hunion_eq]; simp
    rcases Finset.mem_union.mp hm5 with h1 | h2
    · exact False.elim (hp₅_not_a₁ (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2)
    · exact (Finset.mem_filter.mp (Finset.mem_erase.mp h2).2).2
  exact ⟨z, hza₁, hzuv, hoppz, hp₅a₂⟩

private lemma mobius_complete_lines {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    (hcard : Fintype.card P = 8) (hcardL : Fintype.card L = 8)
    (opp : P → P) (hopp_invol : ∀ p : P, opp (opp p) = p)
    (hcol : ∀ p q : P, q ≠ p → q ≠ opp p → ∃ l : L, p ∈ l ∧ q ∈ l)
    (hnot_opp : ∀ {p : P} {l : L}, p ∈ l → opp p ∉ l)
    {p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ : P} {l₀ l₅ l₇ : L}
    (hp₄_eq : p₄ = opp p₀) (hp₅_eq : p₅ = opp p₁) (hp₆_eq : p₆ = opp p₂) (hp₇_eq : p₇ = opp p₃)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h03 : p₀ ≠ p₃) (h04 : p₀ ≠ p₄) (h05 : p₀ ≠ p₅)
    (h06 : p₀ ≠ p₆) (h07 : p₀ ≠ p₇) (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h15 : p₁ ≠ p₅) (h16 : p₁ ≠ p₆) (h17 : p₁ ≠ p₇) (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄)
    (h25 : p₂ ≠ p₅) (h26 : p₂ ≠ p₆) (h27 : p₂ ≠ p₇) (h34 : p₃ ≠ p₄) (h35 : p₃ ≠ p₅)
    (h36 : p₃ ≠ p₆) (h37 : p₃ ≠ p₇) (h45 : p₄ ≠ p₅) (h46 : p₄ ≠ p₆) (h47 : p₄ ≠ p₇)
    (h56 : p₅ ≠ p₆) (h57 : p₅ ≠ p₇) (h67 : p₆ ≠ p₇)
    (hp_cases : ∀ x : P,
      x = p₀ ∨ x = p₁ ∨ x = p₂ ∨ x = p₃ ∨ x = p₄ ∨ x = p₅ ∨ x = p₆ ∨ x = p₇)
    (hp₀l₀ : p₀ ∈ l₀) (hp₁l₀ : p₁ ∈ l₀) (hp₃l₀ : p₃ ∈ l₀)
    (hp₀l₇ : p₀ ∈ l₇) (hp₇l₇ : p₇ ∈ l₇) (hp₂l₇ : p₂ ∈ l₇)
    (hp₀l₅ : p₀ ∈ l₅) (hp₅l₅ : p₅ ∈ l₅) (hp₆l₅ : p₆ ∈ l₅) :
    Nonempty (Configuration.Iso P L (ZMod 8) MobiusKantorLine) := by
  have h10 := h01.symm; have h20 := h02.symm; have h21 := h12.symm; have h31 := h13.symm
  have h32 := h23.symm; have h42 := h24.symm; have h43 := h34.symm; have h50 := h05.symm
  have h53 := h35.symm; have h54 := h45.symm; have h60 := h06.symm; have h61 := h16.symm
  have h70 := h07.symm; have h72 := h27.symm
  have hopp₄ : opp p₄ = p₀ := hp₄_eq ▸ hopp_invol p₀
  have hopp₆ : opp p₆ = p₂ := hp₆_eq ▸ hopp_invol p₂
  have hnot04 : ∀ {l : L}, p₀ ∈ l → p₄ ∉ l := fun h ↦ hp₄_eq ▸ hnot_opp h
  have hnot40 : ∀ {l : L}, p₄ ∈ l → p₀ ∉ l := fun h ↦ hopp₄ ▸ hnot_opp h
  have hnot15 : ∀ {l : L}, p₁ ∈ l → p₅ ∉ l := fun h ↦ hp₅_eq ▸ hnot_opp h
  have hnot51 : ∀ {l : L}, p₅ ∈ l → p₁ ∉ l := fun h ↦ (hp₅_eq ▸ hopp_invol p₁) ▸ hnot_opp h
  have hnot26 : ∀ {l : L}, p₂ ∈ l → p₆ ∉ l := fun h ↦ hp₆_eq ▸ hnot_opp h
  have hnot62 : ∀ {l : L}, p₆ ∈ l → p₂ ∉ l := fun h ↦ hopp₆ ▸ hnot_opp h
  have hnot37 : ∀ {l : L}, p₃ ∈ l → p₇ ∉ l := fun h ↦ hp₇_eq ▸ hnot_opp h
  have hnot73 : ∀ {l : L}, p₇ ∈ l → p₃ ∉ l := fun h ↦ (hp₇_eq ▸ hopp_invol p₃) ▸ hnot_opp h
  have hp₀_not_from : ∀ {l : L} {a b c : P}, a ∈ l → b ∈ l → c ∈ l →
      a ≠ b → a ≠ c → b ≠ c → ∀ q : P, q ∈ l → q = a ∨ q = b ∨ q = c := by
    intro l a b c ha hb hc hab hac hbc q hq
    obtain ⟨x, _, _, _, hpts⟩ := third_point_of_line hab ha hb
    have hx_eq : x = c := by
      rcases hpts c hc with rfl | rfl | rfl
      · exact absurd rfl hac.symm
      · exact absurd rfl hbc.symm
      · rfl
    exact hx_eq ▸ hpts q hq
  have hp₂_not_l₀ : p₂ ∉ l₀ := fun h ↦ by
    rcases hp₀_not_from hp₀l₀ hp₁l₀ hp₃l₀ h01 h03 h13 p₂ h with rfl | rfl | rfl <;> contradiction
  have hp₄_not_l₀ : p₄ ∉ l₀ := hnot04 hp₀l₀
  have hp₅_not_l₀ : p₅ ∉ l₀ := hnot15 hp₁l₀
  have hp₆_not_l₀ : p₆ ∉ l₀ := fun h ↦ by
    rcases hp₀_not_from hp₀l₀ hp₁l₀ hp₃l₀ h01 h03 h13 p₆ h with rfl | rfl | rfl <;> contradiction
  have hp₁_not_l₇ : p₁ ∉ l₇ := fun h ↦ by
    rcases hp₀_not_from hp₇l₇ hp₀l₇ hp₂l₇ h70 h72 h02 p₁ h with rfl | rfl | rfl <;> contradiction
  have hp₃_not_l₇ : p₃ ∉ l₇ := hnot73 hp₇l₇
  have hp₄_not_l₇ : p₄ ∉ l₇ := hnot04 hp₀l₇
  have hp₅_not_l₇ : p₅ ∉ l₇ := fun h ↦ by
    rcases hp₀_not_from hp₇l₇ hp₀l₇ hp₂l₇ h70 h72 h02 p₅ h with rfl | rfl | rfl <;> contradiction
  have hp₆_not_l₇ : p₆ ∉ l₇ := hnot26 hp₂l₇
  have hp₁_not_l₅ : p₁ ∉ l₅ := hnot51 hp₅l₅
  have hp₂_not_l₅ : p₂ ∉ l₅ := hnot62 hp₆l₅
  have hp₃_not_l₅ : p₃ ∉ l₅ := fun h ↦ by
    rcases hp₀_not_from hp₅l₅ hp₆l₅ hp₀l₅ h56 h50 h60 p₃ h with rfl | rfl | rfl <;> contradiction
  have hp₄_not_l₅ : p₄ ∉ l₅ := hnot04 hp₀l₅
  have hp₇_not_l₅ : p₇ ∉ l₅ := fun h ↦ by
    rcases hp₀_not_from hp₅l₅ hp₆l₅ hp₀l₅ h56 h50 h60 p₇ h with rfl | rfl | rfl <;> contradiction
  obtain ⟨l₁, hp₁l₁, hp₂l₁⟩ := hcol p₁ p₂ h21 (hp₅_eq ▸ h25)
  have hp₄l₁ : p₄ ∈ l₁ := mem_unique_third_point h12 hp₁l₁ hp₂l₁ fun x hx1 hx2 hx4 ↦ by
    rcases hp_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_mem_of_shared_other h10 hp₁l₁ hp₂l₁ hp₁l₀ hp₀l₀ hp₂_not_l₀
    · exact absurd rfl hx1
    · exact absurd rfl hx2
    · exact not_mem_of_shared_other h13 hp₁l₁ hp₂l₁ hp₁l₀ hp₃l₀ hp₂_not_l₀
    · exact absurd rfl hx4
    · exact hnot15 hp₁l₁
    · exact hnot26 hp₂l₁
    · exact not_mem_of_shared_other h27 hp₂l₁ hp₁l₁ hp₂l₇ hp₇l₇ hp₁_not_l₇
  have hp₃_not_l₁ : p₃ ∉ l₁ :=
    not_mem_of_shared_other h13 hp₁l₁ hp₂l₁ hp₁l₀ hp₃l₀ hp₂_not_l₀
  have hp₆_not_l₁ : p₆ ∉ l₁ := hnot26 hp₂l₁
  have hp₅_not_l₁ : p₅ ∉ l₁ := hnot15 hp₁l₁
  have hp₀_not_l₁ : p₀ ∉ l₁ := hnot40 hp₄l₁
  obtain ⟨l₆, hp₆l₆, hp₁l₆⟩ := hcol p₆ p₁ h16 (hopp₆ ▸ h12)
  have hp₇l₆ : p₇ ∈ l₆ := mem_unique_third_point h61 hp₆l₆ hp₁l₆ fun x hx6 hx1 hx7 ↦ by
    rcases hp_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_mem_of_shared_other h60 hp₆l₆ hp₁l₆ hp₆l₅ hp₀l₅ hp₁_not_l₅
    · exact absurd rfl hx1
    · exact hnot62 hp₆l₆
    · exact not_mem_of_shared_other h13 hp₁l₆ hp₆l₆ hp₁l₀ hp₃l₀ hp₆_not_l₀
    · exact not_mem_of_shared_other h14 hp₁l₆ hp₆l₆ hp₁l₁ hp₄l₁ hp₆_not_l₁
    · exact hnot15 hp₁l₆
    · exact absurd rfl hx6
    · exact absurd rfl hx7
  obtain ⟨l₂, hp₂l₂, hp₃l₂⟩ := hcol p₂ p₃ h32 (hp₆_eq ▸ h36)
  have hp₅l₂ : p₅ ∈ l₂ := mem_unique_third_point h23 hp₂l₂ hp₃l₂ fun x hx2 hx3 hx5 ↦ by
    rcases hp_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_mem_of_shared_other h20 hp₂l₂ hp₃l₂ hp₂l₇ hp₀l₇ hp₃_not_l₇
    · exact not_mem_of_shared_other h31 hp₃l₂ hp₂l₂ hp₃l₀ hp₁l₀ hp₂_not_l₀
    · exact absurd rfl hx2
    · exact absurd rfl hx3
    · exact not_mem_of_shared_other h24 hp₂l₂ hp₃l₂ hp₂l₁ hp₄l₁ hp₃_not_l₁
    · exact absurd rfl hx5
    · exact hnot26 hp₂l₂
    · exact hnot37 hp₃l₂
  have hp₁_not_l₂ : p₁ ∉ l₂ :=
    not_mem_of_shared_other h31 hp₃l₂ hp₂l₂ hp₃l₀ hp₁l₀ hp₂_not_l₀
  have hp₄_not_l₂ : p₄ ∉ l₂ :=
    not_mem_of_shared_other h24 hp₂l₂ hp₃l₂ hp₂l₁ hp₄l₁ hp₃_not_l₁
  obtain ⟨l₃, hp₃l₃, hp₄l₃⟩ := hcol p₃ p₄ h43 (hp₇_eq ▸ h47)
  have hp₆l₃ : p₆ ∈ l₃ := mem_unique_third_point h34 hp₃l₃ hp₄l₃ fun x hx3 hx4 hx6 ↦ by
    rcases hp_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot40 hp₄l₃
    · exact not_mem_of_shared_other h31 hp₃l₃ hp₄l₃ hp₃l₀ hp₁l₀ hp₄_not_l₀
    · exact not_mem_of_shared_other h42 hp₄l₃ hp₃l₃ hp₄l₁ hp₂l₁ hp₃_not_l₁
    · exact absurd rfl hx3
    · exact absurd rfl hx4
    · exact not_mem_of_shared_other h35 hp₃l₃ hp₄l₃ hp₃l₂ hp₅l₂ hp₄_not_l₂
    · exact absurd rfl hx6
    · exact hnot37 hp₃l₃
  have hp₂_not_l₃ : p₂ ∉ l₃ :=
    not_mem_of_shared_other h42 hp₄l₃ hp₃l₃ hp₄l₁ hp₂l₁ hp₃_not_l₁
  have hp₅_not_l₃ : p₅ ∉ l₃ :=
    not_mem_of_shared_other h35 hp₃l₃ hp₄l₃ hp₃l₂ hp₅l₂ hp₄_not_l₂
  obtain ⟨l₄, hp₄l₄, hp₅l₄⟩ := hcol p₄ p₅ h54 (hopp₄ ▸ h50)
  have hp₇l₄ : p₇ ∈ l₄ := mem_unique_third_point h45 hp₄l₄ hp₅l₄ fun x hx4 hx5 hx7 ↦ by
    rcases hp_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot40 hp₄l₄
    · exact hnot51 hp₅l₄
    · exact not_mem_of_shared_other h42 hp₄l₄ hp₅l₄ hp₄l₁ hp₂l₁ hp₅_not_l₁
    · exact not_mem_of_shared_other h53 hp₅l₄ hp₄l₄ hp₅l₂ hp₃l₂ hp₄_not_l₂
    · exact absurd rfl hx4
    · exact absurd rfl hx5
    · exact not_mem_of_shared_other h46 hp₄l₄ hp₅l₄ hp₄l₃ hp₆l₃ hp₅_not_l₃
    · exact absurd rfl hx7
  let f : ZMod 8 → P := fun k ↦ match k.val with
    | 0 => p₀ | 1 => p₁ | 2 => p₂ | 3 => p₃ | 4 => p₄ | 5 => p₅ | 6 => p₆ | _ => p₇
  let g : ZMod 8 → L := fun k ↦ match k.val with
    | 0 => l₀ | 1 => l₁ | 2 => l₂ | 3 => l₃ | 4 => l₄ | 5 => l₅ | 6 => l₆ | _ => l₇
  have hf : Function.Injective f := zmod8_table_injective p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇
    h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15 h16 h17
    h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67
  have hcov : ∀ k : ZMod 8, f k ∈ g k ∧ f (k + 1) ∈ g k ∧ f (k + 3) ∈ g k := fun k ↦ by
    fin_cases k
    · exact ⟨hp₀l₀, hp₁l₀, hp₃l₀⟩
    · exact ⟨hp₁l₁, hp₂l₁, hp₄l₁⟩
    · exact ⟨hp₂l₂, hp₃l₂, hp₅l₂⟩
    · exact ⟨hp₃l₃, hp₄l₃, hp₆l₃⟩
    · exact ⟨hp₄l₄, hp₅l₄, hp₇l₄⟩
    · exact ⟨hp₅l₅, hp₆l₅, hp₀l₅⟩
    · exact ⟨hp₆l₆, hp₇l₆, hp₁l₆⟩
    · exact ⟨hp₇l₇, hp₀l₇, hp₂l₇⟩
  exact iso_of_cyclic013 (n := 8) (S := {0, 1, 3}) rfl (by decide) hcard hcardL f hf g hcov
    mobius_triple_union_card_ge_four

private lemma iso_mobiusKantor_of_antipode {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    (hcard : Fintype.card P = 8) (hcardL : Fintype.card L = 8)
    (opp : P → P) (hopp_ne : ∀ p : P, opp p ≠ p) (hopp_invol : ∀ p : P, opp (opp p) = p)
    (hcol : ∀ p q : P, q ≠ p → q ≠ opp p → ∃ l : L, p ∈ l ∧ q ∈ l)
    (hnot_opp : ∀ {p : P} {l : L}, p ∈ l → opp p ∉ l) :
    Nonempty (Configuration.Iso P L (ZMod 8) MobiusKantorLine) := by
  classical
  have hopp_inj : Function.Injective opp := fun x y h ↦ by
    have := congrArg opp h
    rwa [hopp_invol, hopp_invol] at this
  obtain ⟨p₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card P)
  let p₄ := opp p₀
  have h40 : p₄ ≠ p₀ := hopp_ne p₀
  have h04 : p₀ ≠ p₄ := h40.symm
  obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp
    (by rw [card_linesThrough_three (P := P) (L := L) p₀]; decide :
      0 < (Finset.univ.filter fun l : L ↦ p₀ ∈ l).card)
  have hp₀l₀ : p₀ ∈ l₀ := (Finset.mem_filter.mp hl₀).2
  obtain ⟨p₁, p₃, h13, h10, h30, hp₁l₀_mem, hp₃l₀_mem, hl₀_pts⟩ :=
    exists_two_other_of_card_three (card_pointsOn_three (P := P) (L := L) l₀)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀l₀⟩)
  have hp₁l₀ : p₁ ∈ l₀ := (Finset.mem_filter.mp hp₁l₀_mem).2
  have hp₃l₀ : p₃ ∈ l₀ := (Finset.mem_filter.mp hp₃l₀_mem).2
  have h01 : p₀ ≠ p₁ := h10.symm
  have h03 : p₀ ≠ p₃ := h30.symm
  have h31 : p₃ ≠ p₁ := h13.symm
  have h41 : p₄ ≠ p₁ := fun h ↦ by
    have hp4 : p₄ ∈ l₀ := h ▸ hp₁l₀
    exact hnot_opp hp₀l₀ hp4
  have h43 : p₄ ≠ p₃ := fun h ↦ by
    have hp4 : p₄ ∈ l₀ := h ▸ hp₃l₀
    exact hnot_opp hp₀l₀ hp4
  have h14 : p₁ ≠ p₄ := h41.symm
  have h34 : p₃ ≠ p₄ := h43.symm
  let p₅ := opp p₁
  let p₇ := opp p₃
  have h51 : p₅ ≠ p₁ := hopp_ne p₁
  have h15 : p₁ ≠ p₅ := h51.symm
  have h73 : p₇ ≠ p₃ := hopp_ne p₃
  have h37 : p₃ ≠ p₇ := h73.symm
  have h50 : p₅ ≠ p₀ := fun h ↦ by
    have hp5 : p₅ ∈ l₀ := h ▸ hp₀l₀
    exact hnot_opp hp₁l₀ hp5
  have h53 : p₅ ≠ p₃ := fun h ↦ by
    have hp5 : p₅ ∈ l₀ := h ▸ hp₃l₀
    exact hnot_opp hp₁l₀ hp5
  have h54 : p₅ ≠ p₄ := fun h ↦ h10 (hopp_inj h)
  have h05 : p₀ ≠ p₅ := h50.symm
  have h35 : p₃ ≠ p₅ := h53.symm
  have h45 : p₄ ≠ p₅ := h54.symm
  have h70 : p₇ ≠ p₀ := fun h ↦ by
    have hp7 : p₇ ∈ l₀ := h ▸ hp₀l₀
    exact hnot_opp hp₃l₀ hp7
  have h71 : p₇ ≠ p₁ := fun h ↦ by
    have hp7 : p₇ ∈ l₀ := h ▸ hp₁l₀
    exact hnot_opp hp₃l₀ hp7
  have h74 : p₇ ≠ p₄ := fun h ↦ h30 (hopp_inj h)
  have h75 : p₇ ≠ p₅ := fun h ↦ h31 (hopp_inj h)
  have h07 : p₀ ≠ p₇ := h70.symm
  have h17 : p₁ ≠ p₇ := h71.symm
  have h47 : p₄ ≠ p₇ := h74.symm
  have h57 : p₅ ≠ p₇ := h75.symm
  let S₆ : Finset P := {p₀, p₁, p₃, p₄, p₅, p₇}
  have hS₆_card : S₆.card = 6 := by
    dsimp [S₆]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h57]
    · simp [h45, h47]
    · simp [h34, h35, h37]
    · simp [h13, h14, h15, h17]
    · simp [h01, h03, h04, h05, h07]
  have hrem2 : (Finset.univ \ S₆).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hS₆_card]
  obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hrem2
  have hu_not : u ∉ S₆ := (Finset.mem_sdiff.mp (huv_eq ▸ Finset.mem_insert_self u {v})).2
  have hv_not : v ∉ S₆ :=
    (Finset.mem_sdiff.mp (huv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
  have hopp_S₆ : opp u ∉ S₆ := fun h ↦ by
    have : opp u ∈ ({p₀, p₁, p₃, p₄, p₅, p₇} : Finset P) := h
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h | h | h | h
    · exact hu_not (by rw [← hopp_invol u, h]; simp [S₆, p₄])
    · exact hu_not (by rw [← hopp_invol u, h]; simp [S₆, p₅])
    · exact hu_not (by rw [← hopp_invol u, h]; simp [S₆, p₇])
    · exact hu_not (by rw [← hopp_invol u, h, hopp_invol]; simp [S₆])
    · exact hu_not (by rw [← hopp_invol u, h, hopp_invol]; simp [S₆])
    · exact hu_not (by rw [← hopp_invol u, h, hopp_invol]; simp [S₆])
  have hopp_u_eq : opp u = v := by
    have hm : opp u ∈ ({u, v} : Finset P) := by
      rw [← huv_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hopp_S₆⟩
    rcases Finset.mem_insert.mp hm with h | h
    · exact absurd h (hopp_ne u)
    · exact Finset.mem_singleton.mp h
  have hcard_er : ((Finset.univ.filter fun l : L ↦ p₀ ∈ l).erase l₀).card = 2 := by
    rw [Finset.card_erase_of_mem hl₀, card_linesThrough_three (P := P) (L := L) p₀]
  obtain ⟨m₁, m₂, hm₁₂, hm_eq⟩ := Finset.card_eq_two.mp hcard_er
  have hm₁m : m₁ ∈ (Finset.univ.filter fun l : L ↦ p₀ ∈ l).erase l₀ :=
    hm_eq ▸ Finset.mem_insert_self m₁ {m₂}
  have hm₂m : m₂ ∈ (Finset.univ.filter fun l : L ↦ p₀ ∈ l).erase l₀ :=
    hm_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂)
  obtain ⟨hm₁l₀, hm₁f⟩ := Finset.mem_erase.mp hm₁m
  obtain ⟨hm₂l₀, hm₂f⟩ := Finset.mem_erase.mp hm₂m
  have hp₀m₁ : p₀ ∈ m₁ := (Finset.mem_filter.mp hm₁f).2
  have hp₀m₂ : p₀ ∈ m₂ := (Finset.mem_filter.mp hm₂f).2
  have hp₇_other : p₇ ∈ m₁ ∨ p₇ ∈ m₂ := by
    obtain ⟨l, hp₀l, hp₇l⟩ := hcol p₀ p₇ h70 h74
    have hmem : l ∈ Finset.univ.filter fun l' : L ↦ p₀ ∈ l' :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀l⟩
    have hnel₀ : l ≠ l₀ := fun h ↦ by
      have : p₇ ∈ ({p₀, p₁, p₃} : Finset P) :=
        hl₀_pts ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hp₇l⟩
      simp [h70, h71, h73] at this
    have her : l ∈ (Finset.univ.filter fun l' : L ↦ p₀ ∈ l').erase l₀ :=
      Finset.mem_erase.mpr ⟨hnel₀, hmem⟩
    rw [hm_eq, Finset.mem_insert, Finset.mem_singleton] at her
    rcases her with rfl | rfl
    · exact Or.inl hp₇l
    · exact Or.inr hp₇l
  obtain ⟨l₇, l₅, hl₇₅, hp₀l₇, hp₀l₅, hp₇l₇, p₂, hp₂l₇, hp₂uv, hp₆l₅, hp₅l₅⟩ :
      ∃ (l₇ l₅ : L), l₇ ≠ l₅ ∧ p₀ ∈ l₇ ∧ p₀ ∈ l₅ ∧ p₇ ∈ l₇ ∧
        ∃ p₂ ∈ l₇, (p₂ = u ∨ p₂ = v) ∧ opp p₂ ∈ l₅ ∧ p₅ ∈ l₅ := by
    rcases hp₇_other with h | h
    · obtain ⟨p₂, h1, h2, h3, h4⟩ := mobius_split_pencil opp hopp_invol hnot_opp
        (rfl : p₄ = opp p₀) h50 h70 huv hp₀l₀ hp₁l₀ hp₃l₀ huv_eq hopp_u_eq
        m₁ m₂ hm₁₂ hm₁l₀ hm₂l₀ hp₀m₁ hp₀m₂ h
      exact ⟨m₁, m₂, hm₁₂, hp₀m₁, hp₀m₂, h, p₂, h1, h2, h3, h4⟩
    · obtain ⟨p₂, h1, h2, h3, h4⟩ := mobius_split_pencil opp hopp_invol hnot_opp
        (rfl : p₄ = opp p₀) h50 h70 huv hp₀l₀ hp₁l₀ hp₃l₀ huv_eq hopp_u_eq
        m₂ m₁ hm₁₂.symm hm₂l₀ hm₁l₀ hp₀m₂ hp₀m₁ h
      exact ⟨m₂, m₁, hm₁₂.symm, hp₀m₂, hp₀m₁, h, p₂, h1, h2, h3, h4⟩
  let p₆ := opp p₂
  have h2_not_S₆ : p₂ ∉ S₆ := by rcases hp₂uv with rfl | rfl <;> assumption
  have h6_not_S₆ : p₆ ∉ S₆ := by
    rcases hp₂uv with rfl | rfl
    · simpa [p₆, hopp_u_eq] using hv_not
    · simpa [p₆, ← hopp_u_eq, hopp_invol] using hu_not
  have hp_cases : ∀ x : P,
      x = p₀ ∨ x = p₁ ∨ x = p₂ ∨ x = p₃ ∨ x = p₄ ∨ x = p₅ ∨ x = p₆ ∨ x = p₇ := fun x ↦ by
    by_cases hxS : x ∈ S₆
    · simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hxS
      rcases hxS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    · have hm : x ∈ ({u, v} : Finset P) := by
        rw [← huv_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS⟩
      rcases hp₂uv with rfl | rfl <;> rcases Finset.mem_insert.mp hm with rfl | hxm
      · exact Or.inr (Or.inr (Or.inl rfl))
      · have hx6 : x = p₆ := (Finset.mem_singleton.mp hxm).trans hopp_u_eq.symm
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx6))))))
      · have hx6 : x = p₆ := by
          dsimp [p₆]
          rw [← hopp_u_eq, hopp_invol]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx6))))))
      · rw [Finset.mem_singleton.mp hxm]
        exact Or.inr (Or.inr (Or.inl rfl))
  have h62 : p₆ ≠ p₂ := hopp_ne p₂
  have h26 : p₂ ≠ p₆ := h62.symm
  have h20 : p₂ ≠ p₀ := fun h ↦ h2_not_S₆ (by simp [S₆, h])
  have h21 : p₂ ≠ p₁ := fun h ↦ h2_not_S₆ (by simp [S₆, h])
  have h23 : p₂ ≠ p₃ := fun h ↦ h2_not_S₆ (by simp [S₆, h])
  have h24 : p₂ ≠ p₄ := fun h ↦ h2_not_S₆ (by simp [S₆, h])
  have h25 : p₂ ≠ p₅ := fun h ↦ h2_not_S₆ (by simp [S₆, h])
  have h27 : p₂ ≠ p₇ := fun h ↦ h2_not_S₆ (by simp [S₆, h])
  have h02 : p₀ ≠ p₂ := h20.symm
  have h12 : p₁ ≠ p₂ := h21.symm
  have h32 : p₃ ≠ p₂ := h23.symm
  have h42 : p₄ ≠ p₂ := h24.symm
  have h52 : p₅ ≠ p₂ := h25.symm
  have h72 : p₇ ≠ p₂ := h27.symm
  have h60 : p₆ ≠ p₀ := fun h ↦ h6_not_S₆ (by simp [S₆, h])
  have h61 : p₆ ≠ p₁ := fun h ↦ h6_not_S₆ (by simp [S₆, h])
  have h63 : p₆ ≠ p₃ := fun h ↦ h6_not_S₆ (by simp [S₆, h])
  have h64 : p₆ ≠ p₄ := fun h ↦ h6_not_S₆ (by simp [S₆, h])
  have h65 : p₆ ≠ p₅ := fun h ↦ h6_not_S₆ (by simp [S₆, h])
  have h67 : p₆ ≠ p₇ := fun h ↦ h6_not_S₆ (by simp [S₆, h])
  have h06 : p₀ ≠ p₆ := h60.symm
  have h16 : p₁ ≠ p₆ := h61.symm
  have h36 : p₃ ≠ p₆ := h63.symm
  have h46 : p₄ ≠ p₆ := h64.symm
  have h56 : p₅ ≠ p₆ := h65.symm
  have h76 : p₇ ≠ p₆ := h67.symm
  exact mobius_complete_lines hcard hcardL opp hopp_invol hcol hnot_opp
    (rfl : p₄ = opp p₀) (rfl : p₅ = opp p₁) (rfl : p₆ = opp p₂) (rfl : p₇ = opp p₃)
    h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15 h16 h17
    h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67
    hp_cases hp₀l₀ hp₁l₀ hp₃l₀ hp₀l₇ hp₇l₇ hp₂l₇ hp₀l₅ hp₅l₅ hp₆l₅

/-- Every finite partial linear `3`-symmetric configuration on `8` points is isomorphic to the
Möbius–Kantor configuration `(ZMod 8, MobiusKantorLine)`. -/
theorem iso_mobiusKantor_of_card_eight {P L : Type*} [Membership P L] [Fintype P] [Finite L]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    (hcard : Fintype.card P = 8) :
    Nonempty (Configuration.Iso P L (ZMod 8) MobiusKantorLine) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype L
  have hcardL : Fintype.card L = 8 :=
    (Configuration.IsSymmetricConfig.fintypeCard_points_eq_fintypeCard_lines
      (P := P) (L := L) (k := 3) (by decide)).symm.trans hcard
  exact iso_mobiusKantor_of_antipode hcard hcardL (antipode L hcard)
    (fun p ↦ (antipode_spec L hcard p).1) (antipode_involutive L hcard)
    (fun _ _ h1 h2 ↦ collinear_of_ne_antipode L hcard h1 h2) (not_mem_of_antipode L hcard)

/-- Every finite partial linear `3`-symmetric configuration on `8` points is automatically
connected (`IsConnectedSymmetricConfig`). -/
theorem isConnectedSymmetricConfig_of_card_eight {P L : Type*} [Membership P L]
    [Fintype P] [Finite L] [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3] (hcard : Fintype.card P = 8) :
    IsConnectedSymmetricConfig P L := by
  obtain ⟨iso⟩ := iso_mobiusKantor_of_card_eight (L := L) hcard
  exact (Iso.isConnectedSymmetricConfig_iff iso).mpr isConnectedSymmetricConfig_mobiusKantor

/-- Every finite partial linear `3`-symmetric configuration on `8` points contains `24` triangles.
-/
theorem triangleCount_eq_twentyFour_of_card_eight {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    (hcard : Fintype.card P = 8) :
    triangleCount P L = 24 := by
  obtain ⟨iso⟩ := iso_mobiusKantor_of_card_eight (L := L) hcard
  exact (Iso.triangleCount_eq iso).trans mobiusKantor_triangleCount_eq

end MobiusKantorUniqueness

section CyclicNineUniqueness

private lemma zmod9_cyclic_affine_exists :
    ∀ a b : ZMod 9,
      ({a, -a, b, -b, a + b, -(a + b)} : Finset (ZMod 9)).card = 6 →
      ∃ u v s : ZMod 9, u * v = 1 ∧
        ({s, u * a + s, u * (a + b) + s} : Finset (ZMod 9)) = {0, 1, 3} := by
  decide

private def cyclicAffineIso {n : ℕ} {D D' : Finset (ZMod n)} (u v s : ZMod n)
    (huv : u * v = 1) (himg : D.image (fun x ↦ u * x + s) = D') :
    Configuration.Iso (ZMod n) (Configuration.CyclicLine n D)
      (ZMod n) (Configuration.CyclicLine n D') where
  pointEquiv :=
    { toFun := fun x ↦ u * x + s
      invFun := fun y ↦ v * (y - s)
      left_inv := fun x ↦ by
        calc v * (u * x + s - s) = (u * v) * x := by ring
          _ = x := by rw [huv, one_mul]
      right_inv := fun y ↦ by
        calc u * (v * (y - s)) + s = (u * v) * (y - s) + s := by ring
          _ = y := by rw [huv, one_mul]; ring }
  lineEquiv :=
    { toFun := fun l ↦ ⟨u * l.shift⟩
      invFun := fun l ↦ ⟨v * l.shift⟩
      left_inv := fun ⟨k⟩ ↦ by
        ext
        calc v * (u * k) = (u * v) * k := by ring
          _ = k := by rw [huv, one_mul]
      right_inv := fun ⟨k⟩ ↦ by
        ext
        calc u * (v * k) = (u * v) * k := by ring
          _ = k := by rw [huv, one_mul] }
  mem_iff' {p l} := by
    dsimp only [Equiv.coe_fn_mk]
    rw [Configuration.CyclicLine.mem_iff, Configuration.CyclicLine.mem_iff, ← himg,
      Finset.mem_image]
    have hmul : (u * p + s) - u * l.shift = u * (p - l.shift) + s := by ring
    rw [hmul]
    constructor
    · rintro ⟨x, hx, hxeq⟩
      have heq : x = p - l.shift := by
        have h1 := congrArg (fun z ↦ v * (z - s)) hxeq
        have hL : v * (u * x + s - s) = x := by
          calc v * (u * x + s - s) = (u * v) * x := by ring
            _ = x := by rw [huv, one_mul]
        have hR : v * (u * (p - l.shift) + s - s) = p - l.shift := by
          calc v * (u * (p - l.shift) + s - s) = (u * v) * (p - l.shift) := by ring
            _ = p - l.shift := by rw [huv, one_mul]
        exact hL.symm.trans (h1.trans hR)
      exact heq ▸ hx
    · intro hp
      exact ⟨p - l.shift, hp, rfl⟩

/-- Every cyclic connected symmetric configuration `9_3` is isomorphic to
`(ZMod 9, Configuration.CyclicLine 9 {0, 1, 3})`. -/
theorem iso_cyclicNine_of_isCyclicConfig {P L : Type*} [Membership P L] [Fintype P]
    [Finite L] (hCyc : IsCyclicConfig P L) (hcard : Fintype.card P = 9) :
    Nonempty (Configuration.Iso P L (ZMod 9) (Configuration.CyclicLine 9 {0, 1, 3})) := by
  obtain ⟨σ, hord⟩ := (isCyclicConfig_iff.mp hCyc).2
  obtain ⟨a, b, hD, _, ⟨iso₁⟩⟩ := exists_iso_cyclicLine hCyc.isConnectedSymmetricConfig hord
  suffices h : ∀ (n : ℕ), n = 9 → ∀ (a b : ZMod n),
      ({0, a, a + b} : Finset (ZMod n)).card = 3 →
      Configuration.Iso P L (ZMod n) (Configuration.CyclicLine n {0, a, a + b}) →
      Nonempty (Configuration.Iso P L (ZMod 9) (Configuration.CyclicLine 9 {0, 1, 3})) from
    h (Fintype.card P) hcard a b hD iso₁
  rintro n rfl a b hD iso₁
  have hConn' := (Iso.isConnectedSymmetricConfig_iff iso₁).mp hCyc.isConnectedSymmetricConfig
  have hPL' := hConn'.partialLinear
  have hsub : ∀ x₁ ∈ ({0, a, a + b} : Finset (ZMod 9)),
      ∀ y₁ ∈ ({0, a, a + b} : Finset (ZMod 9)),
      ∀ x₂ ∈ ({0, a, a + b} : Finset (ZMod 9)),
      ∀ y₂ ∈ ({0, a, a + b} : Finset (ZMod 9)),
        x₁ ≠ y₁ → x₁ - y₁ = x₂ - y₂ → x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hne hsub_eq
    let l₁ : Configuration.CyclicLine 9 {0, a, a + b} := ⟨0⟩
    let l₂ : Configuration.CyclicLine 9 {0, a, a + b} := ⟨x₁ - x₂⟩
    have h11 : x₁ ∈ l₁ := by rw [Configuration.CyclicLine.mem_iff, sub_zero]; exact hx₁
    have h21 : y₁ ∈ l₁ := by rw [Configuration.CyclicLine.mem_iff, sub_zero]; exact hy₁
    have h12 : x₁ ∈ l₂ := by
      rw [Configuration.CyclicLine.mem_iff, show x₁ - (x₁ - x₂) = x₂ by ring]; exact hx₂
    have h22 : y₁ ∈ l₂ := by
      rw [Configuration.CyclicLine.mem_iff, show y₁ - (x₁ - x₂) = y₂ by linear_combination -hsub_eq]
      exact hy₂
    have hleq : l₁ = l₂ := @Configuration.PartialLinear.eq_of_ne_point _ _ _ hPL'
      x₁ y₁ l₁ l₂ hne h11 h21 h12 h22
    have hx : x₁ = x₂ := by
      have := congrArg Configuration.CyclicLine.shift hleq
      dsimp only [l₁, l₂] at this
      linear_combination -this
    exact ⟨hx, by linear_combination -hsub_eq + hx⟩
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, zero_add] at hD
    have hle : ({0, 0, b} : Finset (ZMod 9)).card ≤ 2 := by
      have : ({0, 0, b} : Finset (ZMod 9)) = {0, b} := by simp
      rw [this]
      exact Finset.card_le_two
    omega
  have hb0 : b ≠ 0 := by
    intro hb
    rw [hb, add_zero] at hD
    have hle : ({0, a, a} : Finset (ZMod 9)).card ≤ 2 := by
      have : ({0, a, a} : Finset (ZMod 9)) = {0, a} := by simp
      rw [this]
      exact Finset.card_le_two
    omega
  have hab0 : a + b ≠ 0 := by
    intro hab
    rw [hab] at hD
    have hle : ({0, a, 0} : Finset (ZMod 9)).card ≤ 2 := by
      have : ({0, a, 0} : Finset (ZMod 9)) = {a, 0} := by
        ext x; simp [or_comm]
      rw [this]
      exact Finset.card_le_two
    omega
  let p : Fin 6 → ZMod 9 × ZMod 9 :=
    ![(a, 0), (0, a), (a + b, a), (a, a + b), (a + b, 0), (0, a + b)]
  let g : Fin 6 → ZMod 9 := ![a, -a, b, -b, a + b, -(a + b)]
  have hp_mem : ∀ i : Fin 6,
      (p i).1 ∈ ({0, a, a + b} : Finset (ZMod 9)) ∧
      (p i).2 ∈ ({0, a, a + b} : Finset (ZMod 9)) := fun i ↦ by
    fin_cases i <;> simp [p]
  have hp_ne : ∀ i : Fin 6, (p i).1 ≠ (p i).2 := fun i ↦ by
    fin_cases i <;> dsimp [p]
    · exact ha0
    · exact ha0.symm
    · exact fun h ↦ hb0 (by linear_combination h)
    · exact fun h ↦ hb0 (by linear_combination -h)
    · exact hab0
    · exact hab0.symm
  have hg_sub : ∀ i : Fin 6, g i = (p i).1 - (p i).2 := fun i ↦ by
    fin_cases i <;> simp [g, p]
  have hp_inj : Function.Injective p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    all_goals first
      | decide
      | (dsimp [p] at hij
         rcases Prod.ext_iff.mp hij with ⟨h1, h2⟩
         exact False.elim (by
           first
           | exact ha0 (by linear_combination h1)
           | exact ha0 (by linear_combination -h1)
           | exact ha0 (by linear_combination h2)
           | exact ha0 (by linear_combination -h2)
           | exact hb0 (by linear_combination h1)
           | exact hb0 (by linear_combination -h1)
           | exact hb0 (by linear_combination h2)
           | exact hb0 (by linear_combination -h2)
           | exact hab0 (by linear_combination h1)
           | exact hab0 (by linear_combination -h1)
           | exact hab0 (by linear_combination h2)
           | exact hab0 (by linear_combination -h2)))
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    apply hp_inj
    have heq := hsub (p i).1 (hp_mem i).1 (p i).2 (hp_mem i).2
      (p j).1 (hp_mem j).1 (p j).2 (hp_mem j).2 (hp_ne i)
      (by rw [← hg_sub i, ← hg_sub j, hij])
    exact Prod.ext heq.1 heq.2
  have hset : ({a, -a, b, -b, a + b, -(a + b)} : Finset (ZMod 9)) = Finset.univ.image g := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [g]
  have hdiff6 : ({a, -a, b, -b, a + b, -(a + b)} : Finset (ZMod 9)).card = 6 := by
    rw [hset, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨u, v, s, huv, himg'⟩ := zmod9_cyclic_affine_exists a b hdiff6
  have himg : ({0, a, a + b} : Finset (ZMod 9)).image (fun x ↦ u * x + s) = {0, 1, 3} := by
    simpa [Finset.image_insert, Finset.image_singleton, mul_zero, zero_add] using himg'
  exact ⟨iso₁.trans (cyclicAffineIso u v s huv himg)⟩

end CyclicNineUniqueness

section CremonaRichmondSymplecticTwoIso

private def crPairIso (a b : Fin 6) : Finset (Fin 6) := {a, b}

private def crPointTableIso : Fin 15 → Finset (Fin 6) :=
  ![crPairIso 0 1, crPairIso 0 2, crPairIso 0 3, crPairIso 0 4, crPairIso 0 5,
    crPairIso 1 2, crPairIso 1 3, crPairIso 1 4, crPairIso 1 5,
    crPairIso 2 3, crPairIso 2 4, crPairIso 2 5,
    crPairIso 3 4, crPairIso 3 5,
    crPairIso 4 5]

private def crTripleIso (p₁ p₂ p₃ : Finset (Fin 6)) : Finset (Finset (Fin 6)) := {p₁, p₂, p₃}

private def crLineIdxIso : Fin 15 → Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  ![(0, 1, 2, 3, 4, 5), (0, 1, 2, 4, 3, 5), (0, 1, 2, 5, 3, 4),
    (0, 2, 1, 3, 4, 5), (0, 2, 1, 4, 3, 5), (0, 2, 1, 5, 3, 4),
    (0, 3, 1, 2, 4, 5), (0, 3, 1, 4, 2, 5), (0, 3, 1, 5, 2, 4),
    (0, 4, 1, 2, 3, 5), (0, 4, 1, 3, 2, 5), (0, 4, 1, 5, 2, 3),
    (0, 5, 1, 2, 3, 4), (0, 5, 1, 3, 2, 4), (0, 5, 1, 4, 2, 3)]

private def crLineTableIso (j : Fin 15) : Finset (Finset (Fin 6)) :=
  let (a₁, b₁, a₂, b₂, a₃, b₃) := crLineIdxIso j
  crTripleIso (crPairIso a₁ b₁) (crPairIso a₂ b₂) (crPairIso a₃ b₃)

private lemma crPointTableIso_card : ∀ i : Fin 15, (crPointTableIso i).card = 2 := by decide
private lemma crPointTableIso_inj : Function.Injective crPointTableIso := by decide
private lemma crLineTableIso_inj : Function.Injective crLineTableIso := by decide

private lemma isSyntheme_crTripleIso {a₁ b₁ a₂ b₂ a₃ b₃ : Fin 6}
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂) (h3 : a₃ ≠ b₃)
    (hd12 : Disjoint (crPairIso a₁ b₁) (crPairIso a₂ b₂))
    (hd23 : Disjoint (crPairIso a₂ b₂) (crPairIso a₃ b₃))
    (hd31 : Disjoint (crPairIso a₃ b₃) (crPairIso a₁ b₁)) :
    IsSyntheme (crTripleIso (crPairIso a₁ b₁) (crPairIso a₂ b₂) (crPairIso a₃ b₃)) := by
  have h12 : crPairIso a₁ b₁ ≠ crPairIso a₂ b₂ := fun h ↦
    Finset.disjoint_left.mp hd12 (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
  have h23 : crPairIso a₂ b₂ ≠ crPairIso a₃ b₃ := fun h ↦
    Finset.disjoint_left.mp hd23 (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
  have h13 : crPairIso a₁ b₁ ≠ crPairIso a₃ b₃ := fun h ↦
    Finset.disjoint_left.mp hd31.symm (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
  rw [isSyntheme_iff]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [crTripleIso]
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  · intro s hs
    dsimp [crTripleIso] at hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact Finset.card_pair h1
    · rcases Finset.mem_insert.mp hs with rfl | hs
      · exact Finset.card_pair h2
      · rw [Finset.mem_singleton.mp hs]; exact Finset.card_pair h3
  · intro x hx y hy hxy
    dsimp [crTripleIso] at hx hy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hd12
    · exact hd31.symm
    · exact hd12.symm
    · exact absurd rfl hxy
    · exact hd23
    · exact hd31
    · exact hd23.symm
    · exact absurd rfl hxy

private lemma crLineTableIso_isSyntheme (j : Fin 15) : IsSyntheme (crLineTableIso j) := by
  have hvalid : ∀ j : Fin 15,
      let (a₁, b₁, a₂, b₂, a₃, b₃) := crLineIdxIso j
      a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ a₃ ≠ b₃ ∧
        Disjoint (crPairIso a₁ b₁) (crPairIso a₂ b₂) ∧
        Disjoint (crPairIso a₂ b₂) (crPairIso a₃ b₃) ∧
        Disjoint (crPairIso a₃ b₃) (crPairIso a₁ b₁) := by decide
  obtain ⟨h1, h2, h3, hd12, hd23, hd31⟩ := hvalid j
  exact isSyntheme_crTripleIso h1 h2 h3 hd12 hd23 hd31

private noncomputable def crPtEquivFin : Fin 15 ≃ CremonaRichmondPoint :=
  Equiv.ofBijective (fun i ↦ ⟨crPointTableIso i, crPointTableIso_card i⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ crPointTableIso_inj (Subtype.ext_iff.mp h),
       (Fintype.card_fin 15).trans card_cremonaRichmondPoint.symm⟩

private lemma exists_crLineTableIso_mem (l : CremonaRichmondLine) :
    ∃ j : Fin 15, crLineTableIso j = l.1 := by
  by_contra hnone
  have hsub : ∀ j : Fin 15, ¬ (crLineTableIso j = l.1) := fun j hj ↦ hnone ⟨j, hj⟩
  have hbiUnion : l.1.biUnion id = Finset.univ := by
    have hcard6 : (l.1.biUnion id).card = 6 := by
      rw [Finset.card_biUnion l.2.2.2,
        show ∑ s ∈ l.1, (id s).card = ∑ _ ∈ l.1, 2 from
          Finset.sum_congr rfl fun s hs ↦ l.2.2.1 s hs,
        Finset.sum_const, l.2.1, smul_eq_mul]
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hcard6])
  have h0 : (0 : Fin 6) ∈ l.1.biUnion id := by rw [hbiUnion]; exact Finset.mem_univ 0
  obtain ⟨s₁, hs₁, h0s₁⟩ := Finset.mem_biUnion.mp h0
  obtain ⟨x, y, hxy, hs₁_eq⟩ := Finset.card_eq_two.mp (l.2.2.1 s₁ hs₁)
  obtain ⟨b, hb0, rfl⟩ : ∃ b : Fin 6, b ≠ 0 ∧ s₁ = crPairIso 0 b := by
    rcases Finset.mem_insert.mp (hs₁_eq ▸ h0s₁) with rfl | h0y
    · exact ⟨y, hxy.symm, hs₁_eq⟩
    · obtain rfl : (0 : Fin 6) = y := Finset.mem_singleton.mp h0y
      exact ⟨x, hxy, hs₁_eq.trans (Finset.pair_comm x 0)⟩
  have hrest : (l.1.erase (crPairIso 0 b)).card = 2 := by
    rw [Finset.card_erase_of_mem hs₁, l.2.1]
  obtain ⟨s₂, s₃, hs₂₃, hpair_eq⟩ := Finset.card_eq_two.mp hrest
  have hs₂ : s₂ ∈ l.1 := (Finset.mem_erase.mp (hpair_eq ▸ Finset.mem_insert_self s₂ {s₃})).2
  have hs₃ : s₃ ∈ l.1 :=
    (Finset.mem_erase.mp (hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s₃))).2
  have hs₂_ne : s₂ ≠ crPairIso 0 b :=
    (Finset.mem_erase.mp (hpair_eq ▸ Finset.mem_insert_self s₂ {s₃})).1
  have hs₃_ne : s₃ ≠ crPairIso 0 b :=
    (Finset.mem_erase.mp (hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s₃))).1
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp (l.2.2.1 s₂ hs₂)
  obtain ⟨e, f', hef, rfl⟩ := Finset.card_eq_two.mp (l.2.2.1 s₃ hs₃)
  have hl_eq : l.1 = crTripleIso (crPairIso 0 b) (crPairIso c d) (crPairIso e f') := by
    rw [← Finset.insert_erase hs₁, hpair_eq]; rfl
  have hd12 := l.2.2.2 hs₁ hs₂ hs₂_ne.symm
  have hd13 := l.2.2.2 hs₁ hs₃ hs₃_ne.symm
  have hd23 := l.2.2.2 hs₂ hs₃ hs₂₃
  have htab : ∀ b c d e f' : Fin 6, b ≠ 0 → c ≠ d → e ≠ f' →
      Disjoint (crPairIso 0 b) (crPairIso c d) →
      Disjoint (crPairIso 0 b) (crPairIso e f') →
      Disjoint (crPairIso c d) (crPairIso e f') →
      ∃ j : Fin 15, crLineTableIso j =
        crTripleIso (crPairIso 0 b) (crPairIso c d) (crPairIso e f') := by decide
  obtain ⟨j, hj⟩ := htab b c d e f' hb0 hcd hef hd12 hd13 hd23
  exact hsub j (hj.trans hl_eq.symm)

private noncomputable def crLnEquivFin : Fin 15 ≃ CremonaRichmondLine :=
  Equiv.ofBijective (fun j ↦ ⟨crLineTableIso j, crLineTableIso_isSyntheme j⟩)
    ⟨fun _ _ h ↦ crLineTableIso_inj (Subtype.ext_iff.mp h),
     fun l ↦ let ⟨j, hj⟩ := exists_crLineTableIso_mem l; ⟨j, Subtype.ext hj⟩⟩

private def crToSympPtTable : Fin 15 → Fin 15 :=
  ![0, 1, 6, 10, 14, 2, 5, 9, 13, 4, 8, 12, 11, 7, 3]

private def crToSympLnTable : Fin 15 → Fin 15 :=
  ![0, 3, 4, 7, 1, 9, 8, 13, 6, 5, 10, 12, 14, 2, 11]

private lemma crToSympPtTable_inj : Function.Injective crToSympPtTable := by decide
private lemma crToSympLnTable_inj : Function.Injective crToSympLnTable := by decide

private lemma crToSymp_mem_iff : ∀ i j : Fin 15,
    (crPointTableIso i ∈ crLineTableIso j) ↔
      Configuration.symplecticTwoInc (crToSympPtTable i) (crToSympLnTable j) = true := by
  decide

/-- Explicit configuration isomorphism between the `6`-element subset/partition Cremona–Richmond
model `(CremonaRichmondPoint, CremonaRichmondLine)` and the symplectic generalized quadrangle
`GQ(2, 2)` (`(Configuration.SymplecticTwoPoint, Configuration.SymplecticTwoLine)`). -/
noncomputable def cremonaRichmondIsoSymplecticTwo :
    Configuration.Iso CremonaRichmondPoint CremonaRichmondLine
      Configuration.SymplecticTwoPoint Configuration.SymplecticTwoLine where
  pointEquiv := crPtEquivFin.symm.trans
    (Equiv.ofBijective crToSympPtTable
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨crToSympPtTable_inj, rfl⟩))
  lineEquiv := crLnEquivFin.symm.trans
    ((Equiv.ofBijective crToSympLnTable
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨crToSympLnTable_inj, rfl⟩)).trans
      ⟨Configuration.SymplecticTwoLine.mk, Configuration.SymplecticTwoLine.idx,
        fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩)
  mem_iff' {p l} := by
    obtain ⟨i, rfl⟩ := crPtEquivFin.surjective p
    obtain ⟨j, rfl⟩ := crLnEquivFin.surjective l
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk]
    change Configuration.symplecticTwoInc (crToSympPtTable i) (crToSympLnTable j) = true ↔
      crPointTableIso i ∈ crLineTableIso j
    exact (crToSymp_mem_iff i j).symm

/-- The `6`-element Cremona–Richmond configuration $15_3$ and `GQ(2, 2)` (`W(2)`) are
isomorphic. -/
theorem nonempty_iso_cremonaRichmond_symplecticTwo :
    Nonempty (Configuration.Iso CremonaRichmondPoint CremonaRichmondLine
      Configuration.SymplecticTwoPoint Configuration.SymplecticTwoLine) :=
  ⟨cremonaRichmondIsoSymplecticTwo⟩

end CremonaRichmondSymplecticTwoIso

end Papers.arxiv_2108_06795

end
