module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, R. Raveendra Prathap, T.
   Tamizh Chelvam, "Subgroup sum graphs of finite abelian groups", arXiv:2111.05748,
   https://arxiv.org/abs/2111.05748, DOI: https://doi.org/10.1007/s00373-022-02515-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05748.Defs

import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Coset Pairing and Parameter Identities for Subgroup Sum Graphs

This module establishes the combinatorial and group-theoretic identities relating the three coset
types in $G / H$, the pair quotient `Type1CosetPair`, and the $2$-torsion counts $s(G)$, $s(H)$,
and $s(G / H)$, together with explicit $2$-element-orbit pairings on Type 2 cosets and the
non-torsion part of Type 3 cosets.

All results are proved under standard Lean axioms.

## Main declarations

* Involution pairing: `exists_equiv_fin_prod_bool_of_involutive`, `Type1CosetPair`,
  `two_dvd_type1CosetCount`, `natCard_type1CosetPair`, `type1PairRep`.
* Coset count identities: `type1_add_type2_add_type3`,
  `type2_add_type3_eq_twoTorsionCard`, `one_le_type3CosetCount`,
  `two_dvd_card_of_pos_type2CosetCount`, `natCard_twoTorsion_in_coset`,
  `type3CosetCount_mul_twoTorsionCard`, `twoTorsionCard_le_card`,
  `two_dvd_card_sub_twoTorsionCard`, `card_subgroup_mul_card_quotient`.
* Coset coordinate bijections: `exists_type2_coset_pair_equiv`,
  `exists_type3_coset_split_equiv`.

## Source correspondence

`main.tex` (`arXiv:2111.05748`), Section 3 (pp. 3–4, lines
109–127):
* Definition and parity of $m_1$: `Type1CosetPair`, `two_dvd_type1CosetCount`.
* Partition equations $m_1 + m_2 + m_3 = |G / H|$ and $m_2 + m_3 = s(G / H)$:
  `type1_add_type2_add_type3`, `type2_add_type3_eq_twoTorsionCard`.
* Evenness of $|H|$ when $m_2 > 0$: `two_dvd_card_of_pos_type2CosetCount`.
* Solutions of $2x = 0$ in a coset and $m_3 s(H) = s(G)$: `natCard_twoTorsion_in_coset`,
  `type3CosetCount_mul_twoTorsionCard`.

## Formalization Notes

None in this module. (Note: Type 2 cosets can mathematically occur when $|H| = 2$; in that case
$|H| / 2 = 1$ and the corresponding component is two isolated vertices.)
-/

public section

namespace Papers.arxiv_2111_05748

/-! ### 1. Fixed-point-free involution pairing -/

section InvolutionPairing

private def involutionSetoid {α : Type*} (f : α → α) (hf : Function.Involutive f) :
    Setoid α where
  r x y := x = y ∨ x = f y
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (hf _).symm
      trans := by
        rintro x y z (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (hf z) }

private lemma involutionSetoid_iff {α : Type*} (f : α → α) (hf : Function.Involutive f)
    {x y : α} : (involutionSetoid f hf).r x y ↔ x = y ∨ x = f y := Iff.rfl

private noncomputable def involutionBoolFun {α : Type*} (f : α → α) (hf : Function.Involutive f)
    (p : Quotient (involutionSetoid f hf) × Bool) : α :=
  if p.2 then f (Quotient.out p.1) else Quotient.out p.1

private lemma involutionBoolFun_bijective {α : Type*} (f : α → α)
    (hf : Function.Involutive f) (hne : ∀ x, f x ≠ x) :
    Function.Bijective (involutionBoolFun f hf) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h
    dsimp [involutionBoolFun] at h
    have hrel : (involutionSetoid f hf).r (Quotient.out p₁) (Quotient.out p₂) := by
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr (by rw [← h, hf])
      · exact Or.inl (by rw [← hf (Quotient.out p₁), ← hf (Quotient.out p₂), h])
    have hp : p₁ = p₂ := by
      rw [← Quotient.out_eq p₁, ← Quotient.out_eq p₂]
      exact Quotient.sound hrel
    subst hp
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
    · rfl
    · exact absurd h.symm (hne _)
    · exact absurd h (hne _)
    · rfl
  · intro y
    have hy : (involutionSetoid f hf).r y (Quotient.out (Quotient.mk (involutionSetoid f hf) y)) :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (involutionSetoid f hf) y)).symm
    rcases hy with h | h
    · refine ⟨(Quotient.mk (involutionSetoid f hf) y, false), ?_⟩
      dsimp [involutionBoolFun]
      exact h.symm
    · refine ⟨(Quotient.mk (involutionSetoid f hf) y, true), ?_⟩
      dsimp [involutionBoolFun]
      exact h.symm

private noncomputable def involutionBoolEquiv {α : Type*} (f : α → α)
    (hf : Function.Involutive f) (hne : ∀ x, f x ≠ x) :
    Quotient (involutionSetoid f hf) × Bool ≃ α :=
  Equiv.ofBijective (involutionBoolFun f hf) (involutionBoolFun_bijective f hf hne)

private lemma involutionBoolEquiv_apply {α : Type*} (f : α → α)
    (hf : Function.Involutive f) (hne : ∀ x, f x ≠ x)
    (p : Quotient (involutionSetoid f hf)) (b : Bool) :
    involutionBoolEquiv f hf hne (p, b) =
      if b then f (Quotient.out p) else Quotient.out p := rfl

/-- Any finite type equipped with a fixed-point-free involution `f` has even cardinality and
admits an equivalence from `Fin (Nat.card α / 2) × Bool` pairing `(i, false)` with `(i, true)`
via `f`. -/
theorem exists_equiv_fin_prod_bool_of_involutive {α : Type*} [Finite α]
    (f : α → α) (hf : Function.Involutive f) (hne : ∀ x, f x ≠ x) :
    2 ∣ Nat.card α ∧ ∃ e : Fin (Nat.card α / 2) × Bool ≃ α,
      ∀ i : Fin (Nat.card α / 2), e (i, true) = f (e (i, false)) := by
  let e0 := involutionBoolEquiv f hf hne
  have hcard : Nat.card (Quotient (involutionSetoid f hf)) * 2 = Nat.card α := by
    have h := Nat.card_congr e0
    simpa [Nat.card_prod] using h
  refine ⟨⟨Nat.card (Quotient (involutionSetoid f hf)), by omega⟩, ?_⟩
  have hdiv : Nat.card (Quotient (involutionSetoid f hf)) = Nat.card α / 2 := by omega
  have : Finite (Quotient (involutionSetoid f hf)) :=
    Finite.of_injective (fun q ↦ (q, false)) fun _ _ h ↦ (Prod.ext_iff.mp h).1
  let eQ : Fin (Nat.card α / 2) ≃ Quotient (involutionSetoid f hf) :=
    (Finite.equivFinOfCardEq hdiv).symm
  refine ⟨(eQ.prodCongr (Equiv.refl Bool)).trans e0, fun i ↦ ?_⟩
  change e0 (eQ i, true) = f (e0 (eQ i, false))
  simp only [e0, involutionBoolEquiv_apply, ↓reduceIte, Bool.false_eq_true]

end InvolutionPairing

/-! ### 2. Type 1 coset pairs and coset count identities -/

section CosetCounts

variable {G : Type*} [AddCommGroup G] (H : AddSubgroup G)

/-- A coset $q$ has Type 1 iff $-q$ has Type 1. -/
theorem isType1Coset_neg_iff {q : G ⧸ H} :
    IsType1Coset H (-q) ↔ IsType1Coset H q := by
  simp [isType1Coset_def, smul_neg]

/-- For a Type 1 coset $q$, $-q \neq q$. -/
theorem neg_ne_self_of_isType1Coset {q : G ⧸ H} (hq : IsType1Coset H q) : -q ≠ q := by
  intro h
  apply (isType1Coset_def H q).mp hq
  rw [two_zsmul]
  exact neg_eq_iff_add_eq_zero.mp h

private def type1PairSetoid : Setoid {q : G ⧸ H // IsType1Coset H q} :=
  involutionSetoid (fun q ↦ ⟨-q.1, (isType1Coset_neg_iff H).mpr q.2⟩)
    (fun q ↦ Subtype.ext (neg_neg q.1))

/-- The quotient of Type 1 cosets by $\{q, -q\}$, indexing the bipartite components of
$\Gamma^+_{G,H}$ and $\Gamma_{G,H}$. -/
def Type1CosetPair : Type _ :=
  Quotient (type1PairSetoid H)

/-- The chosen Type 1 coset representative in $G / H$ for a `Type1CosetPair H`. -/
noncomputable def type1PairCoset (p : Type1CosetPair H) : G ⧸ H :=
  (@Quotient.out _ (type1PairSetoid H) p).1

/-- The chosen coset `type1PairCoset H p` has Type 1. -/
theorem isType1Coset_type1PairCoset (p : Type1CosetPair H) :
    IsType1Coset H (type1PairCoset H p) :=
  (@Quotient.out _ (type1PairSetoid H) p).2

/-- A chosen representative element in $G$ of `type1PairCoset H p`. -/
noncomputable def type1PairRep (p : Type1CosetPair H) : G :=
  @Quotient.out G (QuotientAddGroup.leftRel H) (type1PairCoset H p)

/-- The chosen representative `type1PairRep H p` projects to `type1PairCoset H p` in $G / H$. -/
@[simp]
theorem coe_type1PairRep (p : Type1CosetPair H) :
    QuotientAddGroup.mk (s := H) (type1PairRep H p) = type1PairCoset H p := by
  exact @Quotient.out_eq G (QuotientAddGroup.leftRel H) (type1PairCoset H p)

/-- The coset of `type1PairRep H p` is of Type 1. -/
theorem isType1Coset_type1PairRep (p : Type1CosetPair H) :
    IsType1Coset H (QuotientAddGroup.mk (s := H) (type1PairRep H p)) := by
  rw [coe_type1PairRep]
  exact isType1Coset_type1PairCoset H p

/-- The complement coset `-(type1PairCoset H p)` is distinct from `type1PairCoset H p`. -/
theorem neg_type1PairCoset_ne (p : Type1CosetPair H) :
    -type1PairCoset H p ≠ type1PairCoset H p :=
  neg_ne_self_of_isType1Coset H (isType1Coset_type1PairCoset H p)

/-- Bijection between `Type1CosetPair H × Bool` and Type 1 cosets, sending `(p, false)` to
`type1PairCoset H p` and `(p, true)` to `-type1PairCoset H p`. -/
noncomputable def type1CosetPairBoolEquiv :
    Type1CosetPair H × Bool ≃ {q : G ⧸ H // IsType1Coset H q} :=
  involutionBoolEquiv (fun q : {q : G ⧸ H // IsType1Coset H q} ↦
      ⟨-q.1, (isType1Coset_neg_iff H).mpr q.2⟩)
    (fun q ↦ Subtype.ext (neg_neg q.1))
    (fun q h ↦ neg_ne_self_of_isType1Coset H q.2 (congr_arg Subtype.val h))

@[simp]
theorem type1CosetPairBoolEquiv_false (p : Type1CosetPair H) :
    (type1CosetPairBoolEquiv H (p, false)).1 = type1PairCoset H p := by rfl

@[simp]
theorem type1CosetPairBoolEquiv_true (p : Type1CosetPair H) :
    (type1CosetPairBoolEquiv H (p, true)).1 = -type1PairCoset H p := by rfl

/-- For finite $G$, `Type1CosetPair H` is finite. -/
instance instFiniteType1CosetPair [Finite G] : Finite (Type1CosetPair H) :=
  Finite.of_injective (fun p ↦ type1CosetPairBoolEquiv H (p, false)) fun _ _ h ↦
    (Prod.ext_iff.mp ((type1CosetPairBoolEquiv H).injective h)).1

/-- The number of Type 1 cosets is `2 * Nat.card (Type1CosetPair H)`. -/
theorem two_mul_natCard_type1CosetPair :
    2 * Nat.card (Type1CosetPair H) = type1CosetCount H := by
  rw [type1CosetCount_def, ← Nat.card_congr (type1CosetPairBoolEquiv H), Nat.card_prod]
  simp [Nat.mul_comm]

/-- For every subgroup $H \le G$, $2 \mid m_1$. -/
theorem two_dvd_type1CosetCount : 2 ∣ type1CosetCount H :=
  ⟨Nat.card (Type1CosetPair H), (two_mul_natCard_type1CosetPair H).symm⟩

/-- `Nat.card (Type1CosetPair H) = m₁ / 2`. -/
theorem natCard_type1CosetPair :
    Nat.card (Type1CosetPair H) = type1CosetCount H / 2 := by
  rw [← two_mul_natCard_type1CosetPair H]
  omega

/-- $|H| \cdot |G / H| = |G|$. -/
theorem card_subgroup_mul_card_quotient :
    Nat.card H * Nat.card (G ⧸ H) = Nat.card G := by
  have h := AddSubgroup.card_mul_index H
  rwa [AddSubgroup.index_eq_card] at h

/-- Equivalence between $H$ and any coset $\{x : G \mid \pi(x) = q\}$ given a representative. -/
private def cosetEquivSubgroup {q : G ⧸ H} (a : G) (ha : (a : G ⧸ H) = q) :
    H ≃ {x : G // (x : G ⧸ H) = q} where
  toFun h := ⟨a + h.1, by
    rw [QuotientAddGroup.mk_add, ha, (QuotientAddGroup.eq_zero_iff h.1).mpr h.2, add_zero]⟩
  invFun x := ⟨x.1 - a, by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, x.2, ha, sub_self]⟩
  left_inv h := by ext; simp
  right_inv x := by ext; simp

/-- Every coset of $H$ has cardinality $|H|$. -/
theorem natCard_coset (q : G ⧸ H) :
    Nat.card {x : G // (x : G ⧸ H) = q} = Nat.card H := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective q
  exact (Nat.card_congr (cosetEquivSubgroup H a ha)).symm

/-- The number of solutions of $2x = 0$ in a coset $q \in G / H$ is $s(H)$ if $q$ has Type 3,
and $0$ otherwise. -/
theorem natCard_twoTorsion_in_coset (q : G ⧸ H) [Decidable (IsType3Coset H q)] :
    Nat.card {x : twoTorsionSubgroup G // (x.1 : G ⧸ H) = q} =
      if IsType3Coset H q then twoTorsionCard H else 0 := by
  split_ifs with h3
  · obtain ⟨x₀, hx₀q, hx₀2⟩ := (isType3Coset_iff H).mp h3
    rw [twoTorsionCard_def]
    refine (Nat.card_congr ?_).symm
    refine
      { toFun := fun h ↦ ⟨⟨x₀ + h.1.1, ?_⟩, ?_⟩
        invFun := fun x ↦ ⟨⟨x.1.1 - x₀, ?_⟩, ?_⟩
        left_inv := fun h ↦ by ext; simp
        right_inv := fun x ↦ by ext; simp }
    · rw [mem_twoTorsionSubgroup_iff, smul_add, hx₀2, zero_add]
      have h2 : (2 : ℤ) • h.1 = 0 := (mem_twoTorsionSubgroup_iff (G := H)).mp h.2
      exact congr_arg Subtype.val h2
    · rw [QuotientAddGroup.mk_add, hx₀q, (QuotientAddGroup.eq_zero_iff h.1.1).mpr h.1.2, add_zero]
    · rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, x.2, hx₀q, sub_self]
    · have hx2 : (2 : ℤ) • x.1.1 = 0 := mem_twoTorsionSubgroup_iff.mp x.1.2
      rw [mem_twoTorsionSubgroup_iff]
      ext
      simp [smul_sub, hx2, hx₀2]
  · have : IsEmpty {x : twoTorsionSubgroup G // (x.1 : G ⧸ H) = q} := by
      refine ⟨fun ⟨⟨x, hx2⟩, hxq⟩ ↦ h3 ?_⟩
      exact (isType3Coset_iff H).mpr ⟨x, hxq, mem_twoTorsionSubgroup_iff.mp hx2⟩
    exact Nat.card_of_isEmpty

section FiniteCosetCounts

variable [Finite G]

/-- $m_1 + m_2 + m_3 = |G / H|$. -/
theorem type1_add_type2_add_type3 :
    type1CosetCount H + type2CosetCount H + type3CosetCount H = Nat.card (G ⧸ H) := by
  classical
  rw [type1CosetCount_def, type2CosetCount_def, type3CosetCount_def]
  let inv : G ⧸ H →
      ({q : G ⧸ H // IsType1Coset H q} ⊕ {q : G ⧸ H // IsType2Coset H q}) ⊕
        {q : G ⧸ H // IsType3Coset H q} := fun q ↦
    if h1 : IsType1Coset H q then .inl (.inl ⟨q, h1⟩)
    else if h2 : IsType2Coset H q then .inl (.inr ⟨q, h2⟩)
    else .inr ⟨q, ((isType1_or_isType2_or_isType3 H q).resolve_left h1).resolve_left h2⟩
  let e :
      ({q : G ⧸ H // IsType1Coset H q} ⊕ {q : G ⧸ H // IsType2Coset H q}) ⊕
        {q : G ⧸ H // IsType3Coset H q} ≃ G ⧸ H :=
    { toFun := fun
        | .inl (.inl q) => q.1
        | .inl (.inr q) => q.1
        | .inr q => q.1
      invFun := inv
      left_inv := by
        rintro ((⟨q, h⟩ | ⟨q, h⟩) | ⟨q, h⟩)
        · dsimp [inv]
          rw [dite_eq_left_of_eq_true (eq_true h)]
        · have h1 : ¬ IsType1Coset H q := fun hc ↦
            (isType1Coset_def H q).mp hc ((isType2Coset_def H q).mp h).1
          dsimp [inv]
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h)]
        · have h1 : ¬ IsType1Coset H q := fun hc ↦
            (isType1Coset_def H q).mp hc ((isType3Coset_def H q).mp h).1
          have h2 : ¬ IsType2Coset H q := fun hc ↦
            ((isType2Coset_def H q).mp hc).2 ((isType3Coset_iff H).mp h)
          dsimp [inv]
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
      right_inv := by
        intro q
        dsimp [inv]
        split_ifs <;> rfl }
  have hc := Nat.card_congr e
  simpa [Nat.card_sum, add_assoc] using hc

/-- $m_2 + m_3 = s(G / H)$. -/
theorem type2_add_type3_eq_twoTorsionCard :
    type2CosetCount H + type3CosetCount H = twoTorsionCard (G ⧸ H) := by
  classical
  rw [type2CosetCount_def, type3CosetCount_def, twoTorsionCard_def]
  let inv : twoTorsionSubgroup (G ⧸ H) →
      {q : G ⧸ H // IsType2Coset H q} ⊕ {q : G ⧸ H // IsType3Coset H q} := fun q ↦
    if h3 : ∃ x : G, (x : G ⧸ H) = q.1 ∧ (2 : ℤ) • x = 0 then
      .inr ⟨q.1, (isType3Coset_def H q.1).mpr ⟨mem_twoTorsionSubgroup_iff.mp q.2, h3⟩⟩
    else
      .inl ⟨q.1, (isType2Coset_def H q.1).mpr ⟨mem_twoTorsionSubgroup_iff.mp q.2, h3⟩⟩
  let e :
      {q : G ⧸ H // IsType2Coset H q} ⊕ {q : G ⧸ H // IsType3Coset H q} ≃
        twoTorsionSubgroup (G ⧸ H) :=
    { toFun := fun
        | .inl q => ⟨q.1, mem_twoTorsionSubgroup_iff.mpr ((isType2Coset_def H q.1).mp q.2).1⟩
        | .inr q => ⟨q.1, mem_twoTorsionSubgroup_iff.mpr ((isType3Coset_def H q.1).mp q.2).1⟩
      invFun := inv
      left_inv := by
        rintro (⟨q, h2⟩ | ⟨q, h3⟩)
        · have hn : ¬ ∃ x : G, (x : G ⧸ H) = q ∧ (2 : ℤ) • x = 0 :=
            ((isType2Coset_def H q).mp h2).2
          dsimp [inv]
          rw [dite_eq_right_of_eq_false (eq_false hn)]
        · have hy : ∃ x : G, (x : G ⧸ H) = q ∧ (2 : ℤ) • x = 0 :=
            ((isType3Coset_def H q).mp h3).2
          dsimp [inv]
          rw [dite_eq_left_of_eq_true (eq_true hy)]
      right_inv := by
        intro ⟨q, hq⟩
        dsimp [inv]
        split_ifs <;> rfl }
  have hc := Nat.card_congr e
  simpa [Nat.card_sum] using hc

/-- There is always at least one Type 3 coset (namely $H$ itself), so $1 \le m_3$. -/
theorem one_le_type3CosetCount : 1 ≤ type3CosetCount H := by
  rw [type3CosetCount_def]
  have : Nonempty {q : G ⧸ H // IsType3Coset H q} :=
    ⟨⟨0, (isType3Coset_iff H).mpr ⟨0, QuotientAddGroup.mk_zero H, smul_zero _⟩⟩⟩
  exact Nat.card_pos

/-- If $m_2 > 0$, then $|H|$ is even, and any Type 2 coset admits a pairing `Fin (|H|/2) × Bool`. -/
theorem exists_type2_coset_pair_equiv {q : G ⧸ H} (hq : IsType2Coset H q) :
    2 ∣ Nat.card H ∧ ∃ e : Fin (Nat.card H / 2) × Bool ≃ {x : G // (x : G ⧸ H) = q},
      ∀ i : Fin (Nat.card H / 2), (e (i, true)).1 = -(e (i, false)).1 := by
  have hneg : ∀ x : G, (x : G ⧸ H) = q → ((-x : G) : G ⧸ H) = q := by
    intro x hx
    rw [QuotientAddGroup.mk_neg, hx]
    have hq0 := ((isType2Coset_def H q).mp hq).1
    exact neg_eq_iff_add_eq_zero.mpr (by simpa [two_zsmul] using hq0)
  have hf : Function.Involutive (fun x : {x : G // (x : G ⧸ H) = q} ↦ ⟨-x.1, hneg x.1 x.2⟩) :=
    fun x ↦ Subtype.ext (neg_neg x.1)
  have hne : ∀ x : {x : G // (x : G ⧸ H) = q},
      (⟨-x.1, hneg x.1 x.2⟩ : {x : G // (x : G ⧸ H) = q}) ≠ x := by
    intro x h
    have hx : -x.1 = x.1 := congr_arg Subtype.val h
    exact ((isType2Coset_iff H).mp hq).2 x.1 x.2 (by
      rw [two_zsmul]
      exact neg_eq_iff_add_eq_zero.mp hx)
  obtain ⟨hdvd, e, he⟩ := exists_equiv_fin_prod_bool_of_involutive _ hf hne
  have hcard : Nat.card {x : G // (x : G ⧸ H) = q} = Nat.card H := natCard_coset H q
  refine ⟨hcard ▸ hdvd, ?_⟩
  let ec : Fin (Nat.card H / 2) ≃ Fin (Nat.card {x : G // (x : G ⧸ H) = q} / 2) :=
    finCongr (by rw [hcard])
  refine ⟨(ec.prodCongr (Equiv.refl Bool)).trans e, fun i ↦ ?_⟩
  simpa using congr_arg Subtype.val (he (ec i))

/-- If $m_2 > 0$, then $2 \mid |H|$. -/
theorem two_dvd_card_of_pos_type2CosetCount (hm2 : 0 < type2CosetCount H) :
    2 ∣ Nat.card H := by
  rw [type2CosetCount_def] at hm2
  obtain ⟨⟨q, hq⟩⟩ := (Nat.card_pos_iff.mp hm2).1
  exact (exists_type2_coset_pair_equiv H hq).1

/-- $m_3 \cdot s(H) = s(G)$. -/
theorem type3CosetCount_mul_twoTorsionCard :
    type3CosetCount H * twoTorsionCard H = twoTorsionCard G := by
  classical
  rw [type3CosetCount_def, twoTorsionCard_def (G := G)]
  let _ : Fintype (twoTorsionSubgroup G) := Fintype.ofFinite _
  let _ : Fintype {q : G ⧸ H // IsType3Coset H q} := Fintype.ofFinite _
  let π : twoTorsionSubgroup G → {q : G ⧸ H // IsType3Coset H q} :=
    fun x ↦ ⟨(x.1 : G ⧸ H), (isType3Coset_iff H).mpr
      ⟨x.1, rfl, mem_twoTorsionSubgroup_iff.mp x.2⟩⟩
  have hfib : ∀ q : {q : G ⧸ H // IsType3Coset H q},
      Nat.card {x : twoTorsionSubgroup G // π x = q} = twoTorsionCard H := by
    intro ⟨q, hq⟩
    have heq : {x : twoTorsionSubgroup G // π x = ⟨q, hq⟩} ≃
        {x : twoTorsionSubgroup G // (x.1 : G ⧸ H) = q} :=
      Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff
    rw [Nat.card_congr heq, natCard_twoTorsion_in_coset H q,
      ite_eq_left_iff.mpr fun h ↦ absurd hq h]
  have hsum : Nat.card (twoTorsionSubgroup G) =
      Nat.card (Σ q : {q : G ⧸ H // IsType3Coset H q}, {x : twoTorsionSubgroup G // π x = q}) :=
    Nat.card_congr (Equiv.sigmaFiberEquiv π).symm
  rw [hsum, Nat.card_sigma]
  have hfib' : ∀ q : {q : G ⧸ H // IsType3Coset H q},
      Fintype.card {x : twoTorsionSubgroup G // π x = q} = twoTorsionCard H := by
    intro q
    rw [← Nat.card_eq_fintype_card]
    exact hfib q
  simp only [Nat.card_eq_fintype_card, hfib', Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- $s(H) \le |H|$. -/
theorem twoTorsionCard_le_card : twoTorsionCard H ≤ Nat.card H :=
  Nat.le_of_dvd Nat.card_pos (twoTorsionCard_dvd_card (G := H))

/-- In any Type 3 coset $q$, $2 \mid (|H| - s(H))$ and $q$ decomposes into `(Fin ((|H| - s(H)) / 2)
× Bool) ⊕ Fin (s(H))` pairing non-torsion elements `{x, -x}` and mapping torsion elements. -/
theorem exists_type3_coset_split_equiv {q : G ⧸ H} (hq : IsType3Coset H q) :
    2 ∣ Nat.card H - twoTorsionCard H ∧
      Nonempty (Fin (twoTorsionCard H) ≃ {x : G // (x : G ⧸ H) = q ∧ (2 : ℤ) • x = 0}) ∧
      ∃ (e₁ : Fin ((Nat.card H - twoTorsionCard H) / 2) × Bool ≃
            {x : G // (x : G ⧸ H) = q ∧ (2 : ℤ) • x ≠ 0}),
        ∀ i, (e₁ (i, true)).1 = -(e₁ (i, false)).1 := by
  classical
  have hsplit : Nat.card {x : G // (x : G ⧸ H) = q ∧ (2 : ℤ) • x ≠ 0} +
      Nat.card {x : G // (x : G ⧸ H) = q ∧ (2 : ℤ) • x = 0} = Nat.card H := by
    rw [← natCard_coset H q]
    let eS : {x : G // (x : G ⧸ H) = q ∧ (2 : ℤ) • x ≠ 0} ⊕
        {x : G // (x : G ⧸ H) = q ∧ (2 : ℤ) • x = 0} ≃ {x : G // (x : G ⧸ H) = q} :=
      { toFun := fun
          | .inl x => ⟨x.1, x.2.1⟩
          | .inr x => ⟨x.1, x.2.1⟩
        invFun := fun x ↦
          if h2 : (2 : ℤ) • x.1 = 0 then .inr ⟨x.1, x.2, h2⟩ else .inl ⟨x.1, x.2, h2⟩
        left_inv := by rintro (⟨x, hx, h2⟩ | ⟨x, hx, h2⟩) <;> simp [h2]
        right_inv := fun x ↦ by dsimp; split_ifs <;> rfl }
    simpa [Nat.card_sum] using Nat.card_congr eS
  have ht : Nat.card {x : G // (x : G ⧸ H) = q ∧ (2 : ℤ) • x = 0} = twoTorsionCard H := by
    have heq : {x : G // (x : G ⧸ H) = q ∧ (2 : ℤ) • x = 0} ≃
        {x : twoTorsionSubgroup G // (x.1 : G ⧸ H) = q} :=
      { toFun := fun x ↦ ⟨⟨x.1, mem_twoTorsionSubgroup_iff.mpr x.2.2⟩, x.2.1⟩
        invFun := fun x ↦ ⟨x.1.1, x.2, mem_twoTorsionSubgroup_iff.mp x.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, natCard_twoTorsion_in_coset H q,
      ite_eq_left_iff.mpr fun h ↦ absurd hq h]
  have hsub : Nat.card {x : G // (x : G ⧸ H) = q ∧ (2 : ℤ) • x ≠ 0} =
      Nat.card H - twoTorsionCard H := by
    omega
  have hneg : ∀ x : G, (x : G ⧸ H) = q ∧ (2 : ℤ) • x ≠ 0 →
      ((-x : G) : G ⧸ H) = q ∧ (2 : ℤ) • (-x) ≠ 0 := by
    rintro x ⟨hx, h2⟩
    refine ⟨?_, by simp [smul_neg, h2]⟩
    rw [QuotientAddGroup.mk_neg, hx]
    have hq0 := ((isType3Coset_def H q).mp hq).1
    exact neg_eq_iff_add_eq_zero.mpr (by simpa [two_zsmul] using hq0)
  have hf : Function.Involutive
      (fun x : {x : G // (x : G ⧸ H) = q ∧ (2 : ℤ) • x ≠ 0} ↦
        ⟨-x.1, hneg x.1 x.2⟩) := fun x ↦ Subtype.ext (neg_neg x.1)
  have hne : ∀ x : {x : G // (x : G ⧸ H) = q ∧ (2 : ℤ) • x ≠ 0},
      (⟨-x.1, hneg x.1 x.2⟩ : {x : G // (x : G ⧸ H) = q ∧ (2 : ℤ) • x ≠ 0}) ≠ x := by
    intro x h
    have hx : -x.1 = x.1 := congr_arg Subtype.val h
    exact x.2.2 (by rw [two_zsmul]; exact neg_eq_iff_add_eq_zero.mp hx)
  obtain ⟨hdvd, e₁, he₁⟩ := exists_equiv_fin_prod_bool_of_involutive _ hf hne
  let ec : Fin ((Nat.card H - twoTorsionCard H) / 2) ≃
      Fin (Nat.card {x : G // (x : G ⧸ H) = q ∧ (2 : ℤ) • x ≠ 0} / 2) :=
    finCongr (by rw [hsub])
  have e₂ : Fin (twoTorsionCard H) ≃ {x : G // (x : G ⧸ H) = q ∧ (2 : ℤ) • x = 0} :=
    (Finite.equivFinOfCardEq ht).symm
  refine ⟨hsub ▸ hdvd, ⟨e₂⟩, (ec.prodCongr (Equiv.refl Bool)).trans e₁, fun i ↦ ?_⟩
  simpa using congr_arg Subtype.val (he₁ (ec i))

/-- $2 \mid (|H| - s(H))$ for any finite abelian group $H$. -/
theorem two_dvd_card_sub_twoTorsionCard : 2 ∣ Nat.card H - twoTorsionCard H := by
  have h0 : IsType3Coset H (0 : G ⧸ H) :=
    (isType3Coset_iff H).mpr ⟨0, QuotientAddGroup.mk_zero H, smul_zero _⟩
  exact (exists_type3_coset_split_equiv H h0).1

end FiniteCosetCounts

end CosetCounts

end Papers.arxiv_2111_05748
