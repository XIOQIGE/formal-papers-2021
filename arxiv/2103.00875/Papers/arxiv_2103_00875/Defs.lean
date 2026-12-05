module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: John Baptist Gauci and Jean Paul Zerafa,
"The Erdős–Faber–Lovász Conjecture revisited", Note Mat. 41(2), 1–8 (2021), arXiv:2103.00875,
https://arxiv.org/abs/2103.00875 (DOI: 10.1285/i15900932v41n2p1).
Original paper copyright © 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.ErdosFaberLovasz.Basic

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases

/-!
# Canonical Maximal Shared-Vertex EFL Graph and Modular Coloring Maps

This module defines the canonical maximal shared-vertex graph and modular coloring formulas from
Section 2 of John Baptist Gauci and Jean Paul Zerafa, *The Erdős–Faber–Lovász Conjecture revisited*
(`arXiv:2103.00875`, `Note Mat. 41, No. 2, 1–8 (2021)`;
`EFLnote7DEC2021.tex`), verified under standard Lean axioms:

1. **Positive-residue modular representatives (`modResidueOne`)**: the unique representative in
   `{1, ..., t}` congruent to `x` modulo `t` (`0 < t`).
2. **The canonical maximal shared-vertex graph $\mathcal{G}_n$ (`sharedPairFinset`,
   `CanonicalEFLVertex`, `canonicalEFLCliques`, `canonicalEFLGraph`, `sharedPairGraph`)**: the
   unique graph in $\mathbb{EFL}_n$ with $\binom{n}{2}$ shared vertices indexed by ordered pairs
   $(i, j)$ with $1 \le i < j \le n$, together with its linear $n$-clique family, multiplicity-`2`
   shared-vertex property, and uniqueness up to clique-preserving graph isomorphism.
3. **Explicit modular coloring maps (`evenSharedColorNat`, `evenSharedColor`, `oddSharedColorNat`,
   `oddSharedColor`)**: the piecewise-modular `(n - 1)`-coloring for even `n` and sum-modular
   `n`-coloring for odd `n`.

## Main declarations

- `Papers.arxiv_2103_00875.modResidueOne`, `Papers.arxiv_2103_00875.modResidueOne_def`,
  `Papers.arxiv_2103_00875.one_le_modResidueOne`, `Papers.arxiv_2103_00875.modResidueOne_le`,
  `Papers.arxiv_2103_00875.modResidueOne_modEq`,
  `Papers.arxiv_2103_00875.modResidueOne_eq_iff_modEq`.
- `Papers.arxiv_2103_00875.sharedPairFinset`, `Papers.arxiv_2103_00875.mem_sharedPairFinset`,
  `Papers.arxiv_2103_00875.card_sharedPairFinset`, `Papers.arxiv_2103_00875.sharedPairGraph`,
  `Papers.arxiv_2103_00875.sharedPairGraph_adj`.
- `Papers.arxiv_2103_00875.CanonicalEFLVertex`, `Papers.arxiv_2103_00875.canonicalEFLCliques`,
  `Papers.arxiv_2103_00875.mem_canonicalEFLCliques_inl`,
  `Papers.arxiv_2103_00875.mem_canonicalEFLCliques_inr`,
  `Papers.arxiv_2103_00875.canonicalEFLGraph`,
  `Papers.arxiv_2103_00875.isLinearNCliqueFamily_canonicalEFLCliques`,
  `Papers.arxiv_2103_00875.isEFLGraph_canonicalEFLGraph`,
  `Papers.arxiv_2103_00875.sharedVertices_canonicalEFLCliques`,
  `Papers.arxiv_2103_00875.unsharedVertices_canonicalEFLCliques`,
  `Papers.arxiv_2103_00875.hasSharedMultiplicityTwo_canonicalEFLCliques`,
  `Papers.arxiv_2103_00875.ncard_sharedVertices_canonicalEFLCliques`,
  `Papers.arxiv_2103_00875.card_canonicalEFLVertex`,
  `Papers.arxiv_2103_00875.induceSharedVerticesCanonicalEFLIso`,
  `Papers.arxiv_2103_00875.induceSharedVerticesCanonicalEFLIso_apply_inl`,
  `Papers.arxiv_2103_00875.exists_iso_canonicalEFLGraph_of_ncard_sharedVertices_eq`.
- `Papers.arxiv_2103_00875.evenSharedColorNat`, `Papers.arxiv_2103_00875.evenSharedColor`,
  `Papers.arxiv_2103_00875.oddSharedColorNat`, `Papers.arxiv_2103_00875.oddSharedColor`.

## Source correspondence

Corresponds to `EFLnote7DEC2021.tex` (Section 2, line 58, and
the residue/coloring definitions in Lemma ``, Proposition
``, and Theorem ``).

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2103_00875

/-! ### 1. Positive-Residue Modular Representatives `{1, ..., t}` -/

section ModResidueOne

/-- The unique representative of `x` modulo `t` in the positive complete residue system
`{1, ..., t}` (`0 < t`), namely `t` when `t ∣ x` and `x % t` otherwise. -/
@[expose] def modResidueOne (t x : ℕ) : ℕ :=
  if x % t = 0 then t else x % t

/-- Definitional expansion of `modResidueOne`. -/
lemma modResidueOne_def (t x : ℕ) :
    modResidueOne t x = if x % t = 0 then t else x % t :=
  rfl

/-- For `0 < t`, `modResidueOne t x` is at least `1`. -/
theorem one_le_modResidueOne {t : ℕ} (ht : 0 < t) (x : ℕ) : 1 ≤ modResidueOne t x := by
  unfold modResidueOne
  split_ifs with h
  · exact ht
  · exact Nat.pos_of_ne_zero h

/-- For `0 < t`, `modResidueOne t x` is at most `t`. -/
theorem modResidueOne_le {t : ℕ} (ht : 0 < t) (x : ℕ) : modResidueOne t x ≤ t := by
  unfold modResidueOne
  split_ifs with h
  · exact le_rfl
  · exact (Nat.mod_lt x ht).le

/-- Membership of `modResidueOne t x` in `Set.Icc 1 t` for `0 < t`. -/
theorem modResidueOne_mem_Icc {t : ℕ} (ht : 0 < t) (x : ℕ) :
    modResidueOne t x ∈ Set.Icc 1 t :=
  ⟨one_le_modResidueOne ht x, modResidueOne_le ht x⟩

/-- `modResidueOne t x` is congruent to `x` modulo `t`. -/
theorem modResidueOne_modEq (t x : ℕ) : modResidueOne t x ≡ x [MOD t] := by
  unfold modResidueOne
  split_ifs with h
  · rw [Nat.ModEq, Nat.mod_self, h]
  · rw [Nat.ModEq, Nat.mod_mod]

/-- Two integers have the same positive modular representative modulo `t` iff `x ≡ y [MOD t]`. -/
theorem modResidueOne_eq_iff_modEq {t : ℕ} (x y : ℕ) :
    modResidueOne t x = modResidueOne t y ↔ x ≡ y [MOD t] := by
  constructor
  · intro heq
    exact (modResidueOne_modEq t x).symm.trans (heq ▸ modResidueOne_modEq t y)
  · intro hmod
    have hxy : x % t = y % t := hmod
    simp [modResidueOne, hxy]

/-- Any integer `x ∈ Set.Icc 1 t` is its own representative `modResidueOne t x = x`. -/
@[simp]
theorem modResidueOne_eq_self {t x : ℕ} (hx1 : 1 ≤ x) (hxt : x ≤ t) :
    modResidueOne t x = x := by
  unfold modResidueOne
  rcases eq_or_lt_of_le hxt with rfl | hlt
  · simp
  · have hmod : x % t = x := Nat.mod_eq_of_lt hlt
    have hne : x ≠ 0 := by omega
    simp [hmod, hne]

end ModResidueOne

/-! ### 2. The Canonical Maximal Shared-Vertex EFL Graph $\mathcal{G}_n$ -/

section CanonicalEFLGraph

/-- The finset of ordered pairs `(i, j)` with `1 ≤ i < j ≤ n`, indexing the `n.choose 2`
shared vertices of $\mathcal{G}_n$. -/
def sharedPairFinset (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 < p.2)

/-- Membership characterization of `sharedPairFinset`. -/
@[simp, grind =]
theorem mem_sharedPairFinset {n : ℕ} {p : ℕ × ℕ} :
    p ∈ sharedPairFinset n ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n := by
  simp only [sharedPairFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- Cardinality of `sharedPairFinset n` is `n.choose 2`. -/
@[simp]
theorem card_sharedPairFinset (n : ℕ) : (sharedPairFinset n).card = n.choose 2 := by
  have hbij : (sharedPairFinset n).card = (Finset.powersetCard 2 (Finset.Icc 1 n)).card := by
    refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      rw [mem_sharedPairFinset] at hp
      rw [Finset.mem_powersetCard, Finset.card_pair hp.2.1.ne]
      refine ⟨fun x hx ↦ ?_, rfl⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_Icc.mpr ⟨hp.1, hp.2.1.le.trans hp.2.2⟩
      · rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_Icc.mpr ⟨hp.1.trans hp.2.1.le, hp.2.2⟩
    · intro p hp q hq heq
      rw [mem_sharedPairFinset] at hp hq
      have hp1 : p.1 ∈ ({q.1, q.2} : Finset ℕ) := heq ▸ Finset.mem_insert_self p.1 {p.2}
      have hp2 : p.2 ∈ ({q.1, q.2} : Finset ℕ) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)
      have hq1 : q.1 ∈ ({p.1, p.2} : Finset ℕ) :=
        heq.symm ▸ Finset.mem_insert_self q.1 {q.2}
      have hq2 : q.2 ∈ ({p.1, p.2} : Finset ℕ) :=
        heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q.2)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2 hq1 hq2
      ext <;> omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      have ha' := Finset.mem_Icc.mp (hs.1 (Finset.mem_insert_self a {b}))
      have hb' :=
        Finset.mem_Icc.mp (hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), mem_sharedPairFinset.mpr ⟨ha'.1, hlt, hb'.2⟩, rfl⟩
      · exact ⟨(b, a), mem_sharedPairFinset.mpr ⟨hb'.1, hgt, ha'.2⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Nat.card_Icc]
  simp

/-- The induced graph on shared pairs `(i, j)` (`1 ≤ i < j ≤ n`): two distinct pairs are adjacent
iff they share a coordinate. -/
def sharedPairGraph (n : ℕ) : SimpleGraph ↥(sharedPairFinset n) where
  Adj p q := p ≠ q ∧ (p.1.1 = q.1.1 ∨ p.1.1 = q.1.2 ∨ p.1.2 = q.1.1 ∨ p.1.2 = q.1.2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `sharedPairGraph`. -/
@[simp, grind =]
theorem sharedPairGraph_adj {n : ℕ} (p q : ↥(sharedPairFinset n)) :
    (sharedPairGraph n).Adj p q ↔
      p ≠ q ∧ (p.1.1 = q.1.1 ∨ p.1.1 = q.1.2 ∨ p.1.2 = q.1.1 ∨ p.1.2 = q.1.2) := by
  rfl

/-- Decidable adjacency instance for `sharedPairGraph`. -/
instance instDecidableRelSharedPairGraphAdj (n : ℕ) :
    DecidableRel (sharedPairGraph n).Adj := fun p q ↦
  inferInstanceAs
    (Decidable (p ≠ q ∧ (p.1.1 = q.1.1 ∨ p.1.1 = q.1.2 ∨ p.1.2 = q.1.1 ∨ p.1.2 = q.1.2)))

/-- Vertex type of the canonical maximal shared-vertex EFL graph $\mathcal{G}_n$:
`Sum.inl p` for shared vertices `(i, j)` (`1 ≤ i < j ≤ n`) and `Sum.inr k` for the unique
unshared vertex of `Q_{k+1}`. -/
abbrev CanonicalEFLVertex (n : ℕ) : Type :=
  ↥(sharedPairFinset n) ⊕ Fin n

/-- The defining `n`-cliques of $\mathcal{G}_n$: `Q k` consists of all shared pairs containing
`k.val + 1` together with the private vertex `Sum.inr k`. -/
def canonicalEFLCliques (n : ℕ) (k : Fin n) : Finset (CanonicalEFLVertex n) :=
  (Finset.univ.filter (fun p : ↥(sharedPairFinset n) ↦
    p.1.1 = k.val + 1 ∨ p.1.2 = k.val + 1)).image Sum.inl ∪ {Sum.inr k}

/-- Membership of a shared pair `Sum.inl p` in `canonicalEFLCliques n k`. -/
@[simp, grind =]
theorem mem_canonicalEFLCliques_inl {n : ℕ} {k : Fin n} {p : ↥(sharedPairFinset n)} :
    Sum.inl p ∈ canonicalEFLCliques n k ↔ p.1.1 = k.val + 1 ∨ p.1.2 = k.val + 1 := by
  simp [canonicalEFLCliques]

/-- Membership of an unshared vertex `Sum.inr m` in `canonicalEFLCliques n k`. -/
@[simp, grind =]
theorem mem_canonicalEFLCliques_inr {n : ℕ} {k m : Fin n} :
    Sum.inr m ∈ canonicalEFLCliques n k ↔ m = k := by
  simp [canonicalEFLCliques]

/-- Cardinality of each defining clique `canonicalEFLCliques n k` is `n`. -/
@[simp]
theorem card_canonicalEFLCliques (n : ℕ) (k : Fin n) :
    (canonicalEFLCliques n k).card = n := by
  let s := Finset.univ.filter (fun p : ↥(sharedPairFinset n) ↦
    p.1.1 = k.val + 1 ∨ p.1.2 = k.val + 1)
  have hdisj : Disjoint (s.image Sum.inl) ({Sum.inr k} : Finset (CanonicalEFLVertex n)) := by
    rw [Finset.disjoint_singleton_right]
    simp
  have hcard_s : s.card = n - 1 := by
    have hbij : s.card = (Finset.univ.erase k).card := by
      refine Finset.card_bij (fun p _ ↦
        if _ : p.1.1 = k.val + 1 then ⟨p.1.2 - 1, by
          have hp := mem_sharedPairFinset.mp p.2; omega⟩
        else ⟨p.1.1 - 1, by
          have hp := mem_sharedPairFinset.mp p.2; omega⟩) ?_ ?_ ?_
      · intro p hp
        have hp' := mem_sharedPairFinset.mp p.2
        have hor : p.1.1 = k.val + 1 ∨ p.1.2 = k.val + 1 := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        split_ifs with h
        · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      · intro p₁ hp₁ p₂ hp₂ heq
        have hp₁' := mem_sharedPairFinset.mp p₁.2
        have hp₂' := mem_sharedPairFinset.mp p₂.2
        have hor₁ := (Finset.mem_filter.mp hp₁).2
        have hor₂ := (Finset.mem_filter.mp hp₂).2
        apply Subtype.ext
        ext <;> split_ifs at heq with h₁ h₂ <;>
          have hv := congrArg Fin.val heq <;> dsimp at hv <;> omega
      · intro m hm
        have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
        have hlt_or : m.val < k.val ∨ k.val < m.val :=
          lt_or_gt_of_ne (fun h ↦ hmk (Fin.ext h))
        rcases hlt_or with hlt | hgt
        · have hmem : (m.val + 1, k.val + 1) ∈ sharedPairFinset n :=
            mem_sharedPairFinset.mpr ⟨by omega, by omega, k.isLt⟩
          refine ⟨⟨(m.val + 1, k.val + 1), hmem⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, ?_⟩
          dsimp
          split_ifs with h
          · exact False.elim (hmk (Fin.ext (by omega)))
          · rfl
        · have hmem : (k.val + 1, m.val + 1) ∈ sharedPairFinset n :=
            mem_sharedPairFinset.mpr ⟨by omega, by omega, m.isLt⟩
          refine ⟨⟨(k.val + 1, m.val + 1), hmem⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, ?_⟩
          simp
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
  rw [canonicalEFLCliques, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_singleton, hcard_s]
  have hn : 1 ≤ n := k.pos
  omega

/-- The canonical maximal shared-vertex graph $\mathcal{G}_n \in \mathbb{EFL}_n$. -/
def canonicalEFLGraph (n : ℕ) : SimpleGraph (CanonicalEFLVertex n) where
  Adj u v := u ≠ v ∧ ∃ k : Fin n, u ∈ canonicalEFLCliques n k ∧ v ∈ canonicalEFLCliques n k
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `canonicalEFLGraph`. -/
@[simp, grind =]
theorem canonicalEFLGraph_adj {n : ℕ} (u v : CanonicalEFLVertex n) :
    (canonicalEFLGraph n).Adj u v ↔
      u ≠ v ∧ ∃ k : Fin n, u ∈ canonicalEFLCliques n k ∧ v ∈ canonicalEFLCliques n k := by
  rfl

/-- Decidable adjacency instance for `canonicalEFLGraph`. -/
instance instDecidableRelCanonicalEFLGraphAdj (n : ℕ) :
    DecidableRel (canonicalEFLGraph n).Adj := fun u v ↦
  inferInstanceAs
    (Decidable (u ≠ v ∧ ∃ k : Fin n, u ∈ canonicalEFLCliques n k ∧ v ∈ canonicalEFLCliques n k))

/-- `canonicalEFLCliques n` is a linear `n`-clique family for `canonicalEFLGraph n`. -/
theorem isLinearNCliqueFamily_canonicalEFLCliques (n : ℕ) :
    (canonicalEFLGraph n).IsLinearNCliqueFamily (canonicalEFLCliques n) := by
  refine ⟨?_, fun _ _ ↦ Iff.rfl, card_canonicalEFLCliques n, ?_⟩
  · rintro (p | k)
    · have hp := mem_sharedPairFinset.mp p.2
      exact ⟨⟨p.1.1 - 1, by omega⟩, mem_canonicalEFLCliques_inl.mpr (Or.inl (by dsimp; omega))⟩
    · exact ⟨k, mem_canonicalEFLCliques_inr.mpr rfl⟩
  · intro i j hij a ha b hb
    rw [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_coe] at ha hb
    rcases a with pa | ka <;> rcases b with pb | kb
    · simp only [mem_canonicalEFLCliques_inl] at ha hb
      have hpa := mem_sharedPairFinset.mp pa.2
      have hpb := mem_sharedPairFinset.mp pb.2
      have hij' : i.val + 1 ≠ j.val + 1 := fun h ↦ hij (Fin.ext (by omega))
      have heq : pa.1 = pb.1 := by
        ext
        · rcases ha with ⟨ha1, ha2⟩; rcases hb with ⟨hb1, hb2⟩
          rcases ha1 with h | h <;> rcases ha2 with h' | h' <;>
            rcases hb1 with g | g <;> rcases hb2 with g' | g' <;> omega
        · rcases ha with ⟨ha1, ha2⟩; rcases hb with ⟨hb1, hb2⟩
          rcases ha1 with h | h <;> rcases ha2 with h' | h' <;>
            rcases hb1 with g | g <;> rcases hb2 with g' | g' <;> omega
      exact congrArg Sum.inl (Subtype.ext heq)
    · simp only [mem_canonicalEFLCliques_inr] at hb
      exact False.elim (hij (hb.1.symm.trans hb.2))
    · simp only [mem_canonicalEFLCliques_inr] at ha
      exact False.elim (hij (ha.1.symm.trans ha.2))
    · simp only [mem_canonicalEFLCliques_inr] at ha
      exact False.elim (hij (ha.1.symm.trans ha.2))

/-- `canonicalEFLGraph n` belongs to $\mathbb{EFL}_n$. -/
theorem isEFLGraph_canonicalEFLGraph (n : ℕ) : (canonicalEFLGraph n).IsEFLGraph n :=
  (isEFLGraph_iff _ _).mpr ⟨canonicalEFLCliques n, isLinearNCliqueFamily_canonicalEFLCliques n⟩

/-- The shared vertices of `canonicalEFLCliques n` are precisely the `Sum.inl p` vertices. -/
@[simp]
theorem sharedVertices_canonicalEFLCliques (n : ℕ) :
    sharedVertices (canonicalEFLCliques n) = Set.range Sum.inl := by
  ext v
  rcases v with p | k
  · constructor
    · intro _
      exact ⟨p, rfl⟩
    · intro _
      rw [mem_sharedVertices]
      have hp := mem_sharedPairFinset.mp p.2
      refine ⟨⟨p.1.1 - 1, by omega⟩, ⟨p.1.2 - 1, by omega⟩, ?_, ?_, ?_⟩
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · rw [mem_canonicalEFLCliques_inl]; left; dsimp; omega
      · rw [mem_canonicalEFLCliques_inl]; right; dsimp; omega
  · simp only [mem_sharedVertices, mem_canonicalEFLCliques_inr, Set.mem_range, reduceCtorEq,
      exists_false, iff_false, not_exists, not_and]
    rintro i j hij rfl rfl
    exact hij rfl

/-- The unshared vertices of `canonicalEFLCliques n` are precisely the `Sum.inr k` vertices. -/
@[simp]
theorem unsharedVertices_canonicalEFLCliques (n : ℕ) :
    unsharedVertices (canonicalEFLCliques n) = Set.range Sum.inr := by
  ext (p | k)
  · simp [unsharedVertices_def]
  · simp [unsharedVertices_def]

/-- Every shared vertex of `canonicalEFLCliques n` belongs to exactly two defining cliques. -/
theorem hasSharedMultiplicityTwo_canonicalEFLCliques (n : ℕ) :
    HasSharedMultiplicityTwo (canonicalEFLCliques n) := by
  rw [hasSharedMultiplicityTwo_def]
  intro v hv
  rw [sharedVertices_canonicalEFLCliques] at hv
  obtain ⟨p, rfl⟩ := hv
  have hp := mem_sharedPairFinset.mp p.2
  let i : Fin n := ⟨p.1.1 - 1, by omega⟩
  let j : Fin n := ⟨p.1.2 - 1, by omega⟩
  have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [i, j] at this; omega
  have hcl : cliqueIndices (canonicalEFLCliques n) (Sum.inl p) = {i, j} := by
    ext k
    simp only [mem_cliqueIndices, mem_canonicalEFLCliques_inl, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, i, j]
    omega
  rw [hcl, Finset.card_pair hij]

/-- The shared vertex set of `canonicalEFLCliques n` has cardinality `n.choose 2`. -/
theorem ncard_sharedVertices_canonicalEFLCliques (n : ℕ) :
    (sharedVertices (canonicalEFLCliques n)).ncard = n.choose 2 := by
  rw [sharedVertices_canonicalEFLCliques, Set.ncard_range_of_injective Sum.inl_injective,
    Nat.card_eq_fintype_card, Fintype.card_coe, card_sharedPairFinset]

/-- The vertex count of `CanonicalEFLVertex n` is `n.choose 2 + n`. -/
theorem card_canonicalEFLVertex (n : ℕ) :
    Fintype.card (CanonicalEFLVertex n) = n.choose 2 + n := by
  rw [Fintype.card_sum, Fintype.card_coe, card_sharedPairFinset, Fintype.card_fin]

/-- The induced subgraph of `canonicalEFLGraph n` on its shared vertices is canonically isomorphic
to `sharedPairGraph n`. -/
noncomputable def induceSharedVerticesCanonicalEFLIso (n : ℕ) :
    (canonicalEFLGraph n).induce (sharedVertices (canonicalEFLCliques n)) ≃g sharedPairGraph n :=
  have hmem : ∀ v : ↥(sharedVertices (canonicalEFLCliques n)),
      ∃ p : ↥(sharedPairFinset n), Sum.inl p = v.1 := fun v ↦
    (sharedVertices_canonicalEFLCliques n).subset v.2
  let toFun : ↥(sharedVertices (canonicalEFLCliques n)) → ↥(sharedPairFinset n) :=
    fun v ↦ (hmem v).choose
  let invFun : ↥(sharedPairFinset n) → ↥(sharedVertices (canonicalEFLCliques n)) :=
    fun p ↦ ⟨Sum.inl p, (sharedVertices_canonicalEFLCliques n).symm ▸ ⟨p, rfl⟩⟩
  let eqv : ↥(sharedVertices (canonicalEFLCliques n)) ≃ ↥(sharedPairFinset n) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun v ↦ Subtype.ext (hmem v).choose_spec
      right_inv := fun p ↦ Sum.inl.inj (hmem (invFun p)).choose_spec }
  { toEquiv := eqv
    map_rel_iff' := by
      intro u v
      let p := eqv u
      let q := eqv v
      have hp : Sum.inl p = u.1 := (hmem u).choose_spec
      have hq : Sum.inl q = v.1 := (hmem v).choose_spec
      change (sharedPairGraph n).Adj p q ↔ (canonicalEFLGraph n).Adj u.1 v.1
      rw [← hp, ← hq]
      simp only [sharedPairGraph_adj, canonicalEFLGraph, mem_canonicalEFLCliques_inl, ne_eq,
        Sum.inl.injEq]
      refine and_congr Iff.rfl ⟨?_, ?_⟩
      · intro hor
        have hp' := mem_sharedPairFinset.mp p.2
        have hq' := mem_sharedPairFinset.mp q.2
        rcases hor with h | h | h | h
        · exact ⟨⟨p.1.1 - 1, by omega⟩, Or.inl (by dsimp; omega), Or.inl (by dsimp; omega)⟩
        · exact ⟨⟨p.1.1 - 1, by omega⟩, Or.inl (by dsimp; omega), Or.inr (by dsimp; omega)⟩
        · exact ⟨⟨p.1.2 - 1, by omega⟩, Or.inr (by dsimp; omega), Or.inl (by dsimp; omega)⟩
        · exact ⟨⟨p.1.2 - 1, by omega⟩, Or.inr (by dsimp; omega), Or.inr (by dsimp; omega)⟩
      · rintro ⟨k, hp', hq'⟩
        rcases hp' with hp' | hp' <;> rcases hq' with hq' | hq' <;> omega }

/-- Inverse evaluation of `induceSharedVerticesCanonicalEFLIso`. -/
@[simp]
theorem induceSharedVerticesCanonicalEFLIso_symm_apply (n : ℕ)
    (p : ↥(sharedPairFinset n)) :
    ((induceSharedVerticesCanonicalEFLIso n).symm p).1 = Sum.inl p := by
  rfl

/-- Forward evaluation of `induceSharedVerticesCanonicalEFLIso` on a shared vertex `Sum.inl p`. -/
@[simp]
theorem induceSharedVerticesCanonicalEFLIso_apply_inl (n : ℕ)
    (p : ↥(sharedPairFinset n))
    (hp : Sum.inl p ∈ sharedVertices (canonicalEFLCliques n)) :
    induceSharedVerticesCanonicalEFLIso n ⟨Sum.inl p, hp⟩ = p :=
  (induceSharedVerticesCanonicalEFLIso n).apply_symm_apply p

/-- **Uniqueness of $\mathcal{G}_n$**: any graph `G` with a linear `n`-clique family `Q` attaining
`(sharedVertices Q).ncard = n.choose 2` is isomorphic to `canonicalEFLGraph n` by a graph
isomorphism sending each `Q k` to `canonicalEFLCliques n k`. -/
theorem exists_iso_canonicalEFLGraph_of_ncard_sharedVertices_eq {V : Type*} {G : SimpleGraph V}
    {n : ℕ} {Q : Fin n → Finset V} (hQ : G.IsLinearNCliqueFamily Q)
    (hcard : (sharedVertices Q).ncard = n.choose 2) :
    ∃ e : G ≃g canonicalEFLGraph n,
      ∀ k : Fin n, (Q k).map e.toEquiv.toEmbedding = canonicalEFLCliques n k := by
  classical
  have hfinV : Finite V := hQ.finite_vertices
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨hmult, hinter⟩ := hQ.ncard_sharedVertices_eq_choose_two_iff.mp hcard
  have hex_shared : ∀ p : ↥(sharedPairFinset n), ∃! v : V,
      v ∈ Q ⟨p.1.1 - 1, by have hp := mem_sharedPairFinset.mp p.2; omega⟩ ∧
      v ∈ Q ⟨p.1.2 - 1, by have hp := mem_sharedPairFinset.mp p.2; omega⟩ := by
    intro p
    have hp := mem_sharedPairFinset.mp p.2
    have hne : (⟨p.1.1 - 1, by omega⟩ : Fin n) ≠ ⟨p.1.2 - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    obtain ⟨v, hvi, hvj⟩ := hinter _ _ hne
    exact ⟨v, ⟨hvi, hvj⟩, fun w ⟨hwi, hwj⟩ ↦ hQ.inter_subsingleton hne ⟨hwi, hwj⟩ ⟨hvi, hvj⟩⟩
  have hex_unshared : ∀ k : Fin n, ∃! u : V, u ∈ Q k ∧ u ∈ unsharedVertices Q := by
    intro k
    obtain ⟨u, huQ, huU⟩ := hQ.nonempty_clique_inter_unsharedVertices k
    refine ⟨u, ⟨huQ, huU⟩, fun w ⟨hwQ, hwU⟩ ↦ ?_⟩
    by_contra hne
    let f : Finset.univ.erase k → V :=
      fun j ↦ (hinter k j.1 (Finset.mem_erase.mp j.2).1.symm).choose
    have hf_mem : ∀ j : Finset.univ.erase k, f j ∈ (Q k).filter (· ∈ sharedVertices Q) := by
      intro j
      have hspec := (hinter k j.1 (Finset.mem_erase.mp j.2).1.symm).choose_spec
      exact Finset.mem_filter.mpr
        ⟨hspec.1, k, j.1, (Finset.mem_erase.mp j.2).1.symm, hspec.1, hspec.2⟩
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ heq
      have hs₁ := (hinter k j₁.1 (Finset.mem_erase.mp j₁.2).1.symm).choose_spec
      have hs₂ := (hinter k j₂.1 (Finset.mem_erase.mp j₂.2).1.symm).choose_spec
      have hvS : f j₁ ∈ sharedVertices Q :=
        ⟨k, j₁.1, (Finset.mem_erase.mp j₁.2).1.symm, hs₁.1, hs₁.2⟩
      have h2 := (hasSharedMultiplicityTwo_def Q).mp hmult (f j₁) hvS
      have hcl : ({k, j₁.1} : Finset (Fin n)) = cliqueIndices Q (f j₁) :=
        Finset.eq_of_subset_of_card_le (fun m hm ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact mem_cliqueIndices.mpr hs₁.1
          · exact mem_cliqueIndices.mpr hs₁.2)
          (by rw [h2, Finset.card_pair (Finset.mem_erase.mp j₁.2).1.symm])
      have hj2_mem : j₂.1 ∈ cliqueIndices Q (f j₁) := mem_cliqueIndices.mpr (heq ▸ hs₂.2)
      rw [← hcl, Finset.mem_insert, Finset.mem_singleton] at hj2_mem
      rcases hj2_mem with hjk | hj12
      · exact False.elim ((Finset.mem_erase.mp j₂.2).1 hjk)
      · exact Subtype.ext hj12.symm
    have hcard_sh : n - 1 ≤ ((Q k).filter (· ∈ sharedVertices Q)).card := by
      calc n - 1 = Fintype.card (Finset.univ.erase k) := by
            rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
        _ ≤ ((Q k).filter (· ∈ sharedVertices Q)).card := by
            rw [← Fintype.card_coe]
            exact Fintype.card_le_of_injective
              (fun j ↦ ⟨f j, hf_mem j⟩) (fun j₁ j₂ h ↦ hf_inj (congrArg Subtype.val h))
    have hpart :=
      Finset.card_filter_add_card_filter_not (s := Q k) (p := fun v ↦ v ∈ sharedVertices Q)
    have hcard_unsh : ((Q k).filter (· ∉ sharedVertices Q)).card ≤ 1 := by
      rw [hQ.card_eq k] at hpart
      omega
    have hu_mem : u ∈ (Q k).filter (· ∉ sharedVertices Q) := Finset.mem_filter.mpr ⟨huQ, huU⟩
    have hw_mem : w ∈ (Q k).filter (· ∉ sharedVertices Q) := Finset.mem_filter.mpr ⟨hwQ, hwU⟩
    exact hne (Finset.card_le_one.mp hcard_unsh w hw_mem u hu_mem)
  let φ : CanonicalEFLVertex n → V
    | Sum.inl p => (hex_shared p).exists.choose
    | Sum.inr k => (hex_unshared k).exists.choose
  have hφ_inl : ∀ p : ↥(sharedPairFinset n),
      φ (Sum.inl p) ∈ Q ⟨p.1.1 - 1, by have hp := mem_sharedPairFinset.mp p.2; omega⟩ ∧
      φ (Sum.inl p) ∈ Q ⟨p.1.2 - 1, by have hp := mem_sharedPairFinset.mp p.2; omega⟩ :=
    fun p ↦ (hex_shared p).exists.choose_spec
  have hφ_inr : ∀ k : Fin n, φ (Sum.inr k) ∈ Q k ∧ φ (Sum.inr k) ∈ unsharedVertices Q :=
    fun k ↦ (hex_unshared k).exists.choose_spec
  have hφ_mem_iff : ∀ k : Fin n, ∀ u : CanonicalEFLVertex n,
      φ u ∈ Q k ↔ u ∈ canonicalEFLCliques n k := by
    intro k u
    rcases u with p | m
    · have hp := mem_sharedPairFinset.mp p.2
      let i : Fin n := ⟨p.1.1 - 1, by omega⟩
      let j : Fin n := ⟨p.1.2 - 1, by omega⟩
      have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [i, j] at this; omega
      have hS : φ (Sum.inl p) ∈ sharedVertices Q :=
        ⟨i, j, hij, (hφ_inl p).1, (hφ_inl p).2⟩
      have h2 := (hasSharedMultiplicityTwo_def Q).mp hmult _ hS
      have hcl : ({i, j} : Finset (Fin n)) = cliqueIndices Q (φ (Sum.inl p)) :=
        Finset.eq_of_subset_of_card_le (fun t ht ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact mem_cliqueIndices.mpr (hφ_inl p).1
          · exact mem_cliqueIndices.mpr (hφ_inl p).2)
          (by rw [h2, Finset.card_pair hij])
      rw [← mem_cliqueIndices, ← hcl, Finset.mem_insert, Finset.mem_singleton,
        mem_canonicalEFLCliques_inl, Fin.ext_iff, Fin.ext_iff]
      dsimp [i, j]
      omega
    · rw [mem_canonicalEFLCliques_inr]
      constructor
      · intro hmk
        by_contra hne
        exact (mem_unsharedVertices.mp (hφ_inr m).2) m k hne (hφ_inr m).1 hmk
      · rintro rfl
        exact (hφ_inr m).1
  have hφ_inj : Function.Injective φ := by
    rintro (p₁ | k₁) (p₂ | k₂) heq
    · have hp₁ := mem_sharedPairFinset.mp p₁.2
      have hp₂ := mem_sharedPairFinset.mp p₂.2
      have h1 : Sum.inl p₂ ∈ canonicalEFLCliques n ⟨p₁.1.1 - 1, by omega⟩ :=
        (hφ_mem_iff _ _).mp (heq ▸ (hφ_inl p₁).1)
      have h2 : Sum.inl p₂ ∈ canonicalEFLCliques n ⟨p₁.1.2 - 1, by omega⟩ :=
        (hφ_mem_iff _ _).mp (heq ▸ (hφ_inl p₁).2)
      rw [mem_canonicalEFLCliques_inl] at h1 h2
      dsimp at h1 h2
      have hpeq : p₁.1 = p₂.1 := by ext <;> omega
      exact congrArg Sum.inl (Subtype.ext hpeq)
    · have hp₁ := mem_sharedPairFinset.mp p₁.2
      let i : Fin n := ⟨p₁.1.1 - 1, by omega⟩
      let j : Fin n := ⟨p₁.1.2 - 1, by omega⟩
      have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [i, j] at this; omega
      exact False.elim ((mem_unsharedVertices.mp (hφ_inr k₂).2) i j hij
        (heq ▸ (hφ_inl p₁).1) (heq ▸ (hφ_inl p₁).2))
    · have hp₂ := mem_sharedPairFinset.mp p₂.2
      let i : Fin n := ⟨p₂.1.1 - 1, by omega⟩
      let j : Fin n := ⟨p₂.1.2 - 1, by omega⟩
      have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [i, j] at this; omega
      exact False.elim ((mem_unsharedVertices.mp (hφ_inr k₁).2) i j hij
        (heq.symm ▸ (hφ_inl p₂).1) (heq.symm ▸ (hφ_inl p₂).2))
    · have hm : Sum.inr k₂ ∈ canonicalEFLCliques n k₁ := (hφ_mem_iff k₁ (Sum.inr k₂)).mp
        (heq ▸ (hφ_inr k₁).1)
      rw [mem_canonicalEFLCliques_inr] at hm
      exact congrArg Sum.inr hm.symm
  have hφ_surj : Function.Surjective φ := by
    intro v
    by_cases hv : v ∈ sharedVertices Q
    · obtain ⟨i, j, hij, hmem⟩ :=
        (hasSharedMultiplicityTwo_iff_exists_unique_pair Q).mp hmult v hv
      have hvi : v ∈ Q i := (hmem i).mpr (Or.inl rfl)
      have hvj : v ∈ Q j := (hmem j).mpr (Or.inr rfl)
      have hp : (i.val + 1, j.val + 1) ∈ sharedPairFinset n :=
        mem_sharedPairFinset.mpr ⟨by omega, by omega, j.isLt⟩
      let p : ↥(sharedPairFinset n) := ⟨(i.val + 1, j.val + 1), hp⟩
      refine ⟨Sum.inl p, ?_⟩
      exact (hex_shared p).unique ⟨(hφ_inl p).1, (hφ_inl p).2⟩
        ⟨by simpa [p] using hvi, by simpa [p] using hvj⟩
    · obtain ⟨k, hk, _⟩ := hQ.existsUnique_mem_of_mem_unsharedVertices hv
      exact ⟨Sum.inr k, (hex_unshared k).unique (hφ_inr k) ⟨hk, hv⟩⟩
  let eqv : CanonicalEFLVertex n ≃ V := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  let iso : canonicalEFLGraph n ≃g G :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro u v
        rw [hQ.adj_iff]
        change eqv u ≠ eqv v ∧ (∃ k : Fin n, eqv u ∈ Q k ∧ eqv v ∈ Q k) ↔
          u ≠ v ∧ ∃ k : Fin n, u ∈ canonicalEFLCliques n k ∧ v ∈ canonicalEFLCliques n k
        refine and_congr eqv.injective.ne_iff (exists_congr fun k ↦ ?_)
        change φ u ∈ Q k ∧ φ v ∈ Q k ↔ _
        rw [hφ_mem_iff k u, hφ_mem_iff k v] }
  refine ⟨iso.symm, fun k ↦ ?_⟩
  ext w
  rw [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (hφ_mem_iff k (iso.symm v)).mp (by
      have hvw : eqv (eqv.symm v) = v := eqv.apply_symm_apply v
      change φ (eqv.symm v) ∈ Q k
      change eqv (eqv.symm v) ∈ Q k
      rw [hvw]
      exact hv)
  · intro hw
    refine ⟨eqv w, (hφ_mem_iff k w).mpr hw, ?_⟩
    exact eqv.symm_apply_apply w

end CanonicalEFLGraph

/-! ### 3. Explicit Modular Coloring Maps -/

section ModularColorMaps

/-- Raw natural-number coloring formula for even `n ≥ 2` on shared vertex `(i, j)`
(`1 ≤ i < j ≤ n`): `i + j (mod n - 1)` if `j < n`, and `2i (mod n - 1)` if `j = n`, valued in
`{1, ..., n - 1}`. -/
@[expose] def evenSharedColorNat (n i j : ℕ) : ℕ :=
  modResidueOne (n - 1) (if j < n then i + j else 2 * i)

/-- Evaluates `evenSharedColorNat` as a palette element in `Set.Icc 1 (n - 1)` for `2 ≤ n`. -/
def evenSharedColor (n : ℕ) (hn : 2 ≤ n) (p : ↥(sharedPairFinset n)) : Set.Icc 1 (n - 1) :=
  ⟨evenSharedColorNat n p.1.1 p.1.2, modResidueOne_mem_Icc (by omega) _⟩

/-- Definitional expansion of `evenSharedColorNat`. -/
lemma evenSharedColorNat_def (n i j : ℕ) :
    evenSharedColorNat n i j = modResidueOne (n - 1) (if j < n then i + j else 2 * i) :=
  rfl

/-- Unfolding the subtype value of `evenSharedColor`. -/
@[simp]
theorem evenSharedColor_val (n : ℕ) (hn : 2 ≤ n) (p : ↥(sharedPairFinset n)) :
    (evenSharedColor n hn p : ℕ) = evenSharedColorNat n p.1.1 p.1.2 := by
  rfl

/-- Raw natural-number coloring formula for odd `n` on shared vertex `(i, j)`:
`i + j (mod n)` valued in `{1, ..., n}`. -/
@[expose] def oddSharedColorNat (n i j : ℕ) : ℕ :=
  modResidueOne n (i + j)

/-- Evaluates `oddSharedColorNat` as a palette element in `Set.Icc 1 n` for `1 ≤ n`. -/
def oddSharedColor (n : ℕ) (hn : 1 ≤ n) (p : ↥(sharedPairFinset n)) : Set.Icc 1 n :=
  ⟨oddSharedColorNat n p.1.1 p.1.2, modResidueOne_mem_Icc hn _⟩

/-- Definitional expansion of `oddSharedColorNat`. -/
lemma oddSharedColorNat_def (n i j : ℕ) :
    oddSharedColorNat n i j = modResidueOne n (i + j) :=
  rfl

/-- Unfolding the subtype value of `oddSharedColor`. -/
@[simp]
theorem oddSharedColor_val (n : ℕ) (hn : 1 ≤ n) (p : ↥(sharedPairFinset n)) :
    (oddSharedColor n hn p : ℕ) = oddSharedColorNat n p.1.1 p.1.2 := by
  rfl

end ModularColorMaps

end Papers.arxiv_2103_00875
