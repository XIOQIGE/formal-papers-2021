module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valdigleis S. Costa, Benjamín C. Bedregal,
   Regivan H. N. Santiago, "On Typical Hesitant Fuzzy Languages and Automata", arXiv:2102.09347,
   https://arxiv.org/abs/2102.09347. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.UnitInterval

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# Typical Hesitant Fuzzy Elements and Sets

Formalization of Section 2.2 (Typical Hesitant Fuzzy Elements, Typical Hesitant Fuzzy Sets,
and Typical Hesitant Fuzzy Languages) of *On Typical Hesitant Fuzzy Languages and Automata*
(`arXiv:2102.09347`, `main.tex:167-289`).

## Main definitions

* `Papers.arxiv_2102_09347.THFE`: finite non-empty subsets of `[0, 1]` (`\mathbb{H}`).
* `Papers.arxiv_2102_09347.THFE.infComb`, `Papers.arxiv_2102_09347.THFE.supComb`:
  the inf-combination (`⊗`) and sup-combination (`⊔`) operations on `THFE`.
* `Papers.arxiv_2102_09347.THFE.bigSup`, `Papers.arxiv_2102_09347.THFE.finInfComb`:
  n-ary sup-combination and finite-family inf-combination.
* `Papers.arxiv_2102_09347.THFS`, `Papers.arxiv_2102_09347.THFL`: typical hesitant fuzzy sets
  and typical hesitant fuzzy languages (`List α → THFE`).
* `Papers.arxiv_2102_09347.rangeTHFS`, `Papers.arxiv_2102_09347.cutTHFS`: image `R_f` and
  upper cut `S_f^k`.

## Main results

* Monoid, idempotency, and annihilator laws `(H1)`–`(H2)`.
* Counterexamples and degenerate-element repairs for distributivity `(H3)` (`main.tex:204`).
* `PartialOrder`, `SemilatticeSup`, and `BoundedOrder` structure on `THFE` (`prop:Ordem`, `(R1)`,
  `(R3)`, `rema:MenorQueOperacao`, `teo:CotaSuperior`).
* Order embedding of `[0, 1]` into `THFE` via singletons (`main.tex:241`).
* Counterexample and sharp repairs for `(R2)` (`main.tex:255`), together with an unconditional
  proof of `prop:AbsorcaoDireita` (`main.tex:259`).
* Finiteness of elements generated from a finite subset of `THFE` (`rema:elementosGerados`).
-/

public section

namespace Papers.arxiv_2102_09347

/-- A Typical Hesitant Fuzzy Element (THFE), i.e., a finite non-empty subset of `[0, 1]`
(`main.tex:171`). -/
@[ext]
structure THFE where
  /-- The underlying finite set of membership degrees in `[0, 1]`. -/
  toFinset : Finset unitInterval
  /-- Non-emptiness of the underlying finite set. -/
  nonempty : toFinset.Nonempty

namespace THFE

instance : Membership unitInterval THFE where
  mem X x := x ∈ X.toFinset

@[simp]
theorem mem_toFinset {X : THFE} {x : unitInterval} : x ∈ X.toFinset ↔ x ∈ X :=
  Iff.rfl

@[simp]
theorem mem_mk {s : Finset unitInterval} {h : s.Nonempty} {x : unitInterval} :
    x ∈ THFE.mk s h ↔ x ∈ s :=
  Iff.rfl

theorem ext_mem {X Y : THFE} (h : ∀ x : unitInterval, x ∈ X ↔ x ∈ Y) : X = Y := by
  ext x
  exact h x

/-- Singleton (degenerate) THFE `{x}` for `x ∈ [0, 1]`. -/
def singleton (x : unitInterval) : THFE :=
  ⟨{x}, Finset.singleton_nonempty x⟩

@[simp]
theorem toFinset_singleton (x : unitInterval) : (singleton x).toFinset = {x} := by
  rfl

@[simp]
theorem mem_singleton {x y : unitInterval} : y ∈ singleton x ↔ y = x := by
  simp [← mem_toFinset]

theorem singleton_injective : Function.Injective singleton := by
  intro x y h
  have hx : x ∈ singleton y := h ▸ (mem_singleton.mpr rfl)
  exact mem_singleton.mp hx

/-- Predicate expressing that a THFE is degenerate (a singleton, `main.tex:179`). -/
def IsDegenerate (X : THFE) : Prop :=
  X.toFinset.card = 1

/-- The set `\mathbb{H}_1` of degenerate THFEs (`main.tex:179`). -/
def Degenerate : Set THFE :=
  {X : THFE | X.IsDegenerate}

theorem isDegenerate_iff_exists_singleton {X : THFE} :
    X.IsDegenerate ↔ ∃ x : unitInterval, X = singleton x := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
    exact ⟨x, THFE.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact Finset.card_singleton x

/-- The bottom element `{0} ∈ \mathbb{H}`. -/
def zero : THFE :=
  singleton 0

/-- The top element `{1} ∈ \mathbb{H}`. -/
def one : THFE :=
  singleton 1

@[simp]
theorem singleton_zero : singleton 0 = zero := by
  rfl

@[simp]
theorem singleton_one : singleton 1 = one := by
  rfl

@[simp]
theorem toFinset_zero : zero.toFinset = {0} := by
  rfl

@[simp]
theorem toFinset_one : one.toFinset = {1} := by
  rfl

@[simp]
theorem mem_zero {x : unitInterval} : x ∈ zero ↔ x = 0 := by
  rw [← singleton_zero, mem_singleton]

@[simp]
theorem mem_one {x : unitInterval} : x ∈ one ↔ x = 1 := by
  rw [← singleton_one, mem_singleton]

instance : Inhabited THFE :=
  ⟨zero⟩

instance : Nontrivial THFE :=
  ⟨⟨zero, one, fun h ↦ by
    have h0 : (0 : unitInterval) ∈ one := h ▸ mem_zero.mpr rfl
    exact zero_ne_one (mem_one.mp h0)⟩⟩

/-- The minimum element of a THFE `X`. -/
noncomputable def minElem (X : THFE) : unitInterval :=
  X.toFinset.min' X.nonempty

/-- The maximum element of a THFE `X`. -/
noncomputable def maxElem (X : THFE) : unitInterval :=
  X.toFinset.max' X.nonempty

theorem minElem_mem (X : THFE) : X.minElem ∈ X :=
  Finset.min'_mem X.toFinset X.nonempty

theorem maxElem_mem (X : THFE) : X.maxElem ∈ X :=
  Finset.max'_mem X.toFinset X.nonempty

theorem minElem_le {X : THFE} {x : unitInterval} (hx : x ∈ X) : X.minElem ≤ x :=
  Finset.min'_le X.toFinset x hx

theorem le_maxElem {X : THFE} {x : unitInterval} (hx : x ∈ X) : x ≤ X.maxElem :=
  Finset.le_max' X.toFinset x hx

@[simp]
theorem minElem_singleton (x : unitInterval) : (singleton x).minElem = x := by
  simp [minElem]

@[simp]
theorem maxElem_singleton (x : unitInterval) : (singleton x).maxElem = x := by
  simp [maxElem]

/-- Inf-combination `X ⊗ Y = {x ∧ y | x ∈ X, y ∈ Y}` (`main.tex:181`). -/
noncomputable def infComb (X Y : THFE) : THFE :=
  ⟨(X.toFinset ×ˢ Y.toFinset).image (fun p ↦ p.1 ⊓ p.2),
    (X.nonempty.product Y.nonempty).image _⟩

/-- Sup-combination `X ⊔ Y = {x ∨ y | x ∈ X, y ∈ Y}` (`main.tex:189`). -/
noncomputable def supComb (X Y : THFE) : THFE :=
  ⟨(X.toFinset ×ˢ Y.toFinset).image (fun p ↦ p.1 ⊔ p.2),
    (X.nonempty.product Y.nonempty).image _⟩

/-- Scoped notation `X ⊗ Y` for inf-combination on `THFE`. -/
scoped infixl:70 " ⊗ " => THFE.infComb

theorem mem_infComb {X Y : THFE} {z : unitInterval} :
    z ∈ X ⊗ Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x ⊓ y = z := by
  dsimp only [infComb]
  rw [mem_mk, Finset.mem_image]
  simp only [Finset.mem_product, Prod.exists, mem_toFinset]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, hxy⟩
    exact ⟨x, hx, y, hy, hxy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, y, ⟨hx, hy⟩, hxy⟩

theorem mem_supComb {X Y : THFE} {z : unitInterval} :
    z ∈ supComb X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x ⊔ y = z := by
  dsimp only [supComb]
  rw [mem_mk, Finset.mem_image]
  simp only [Finset.mem_product, Prod.exists, mem_toFinset]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, hxy⟩
    exact ⟨x, hx, y, hy, hxy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, y, ⟨hx, hy⟩, hxy⟩

theorem inf_mem_infComb {X Y : THFE} {x y : unitInterval} (hx : x ∈ X) (hy : y ∈ Y) :
    x ⊓ y ∈ X ⊗ Y :=
  mem_infComb.mpr ⟨x, hx, y, hy, rfl⟩

theorem sup_mem_supComb {X Y : THFE} {x y : unitInterval} (hx : x ∈ X) (hy : y ∈ Y) :
    x ⊔ y ∈ supComb X Y :=
  mem_supComb.mpr ⟨x, hx, y, hy, rfl⟩

/-- Property `(H1)`: commutativity of inf-combination (`main.tex:202`). -/
theorem infComb_comm (X Y : THFE) : X ⊗ Y = Y ⊗ X := by
  apply ext_mem
  intro z
  simp only [mem_infComb]
  constructor <;> rintro ⟨a, ha, b, hb, rfl⟩ <;> exact ⟨b, hb, a, ha, inf_comm _ _⟩

/-- Property `(H1)`: associativity of inf-combination (`main.tex:202`). -/
theorem infComb_assoc (X Y Z : THFE) : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) := by
  apply ext_mem
  intro w
  simp only [mem_infComb]
  constructor
  · rintro ⟨xy, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
    exact ⟨x, hx, y ⊓ z, ⟨y, hy, z, hz, rfl⟩, (inf_assoc x y z).symm⟩
  · rintro ⟨x, hx, yz, ⟨y, hy, z, hz, rfl⟩, rfl⟩
    exact ⟨x ⊓ y, ⟨x, hx, y, hy, rfl⟩, z, hz, inf_assoc x y z⟩

/-- Property `(H1)`: idempotency of inf-combination (`main.tex:202`). -/
@[simp]
theorem infComb_idem (X : THFE) : X ⊗ X = X := by
  apply ext_mem
  intro z
  simp only [mem_infComb]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rcases le_total x y with h | h
    · simpa [inf_eq_left.mpr h] using hx
    · simpa [inf_eq_right.mpr h] using hy
  · intro hz
    exact ⟨z, hz, z, hz, inf_idem z⟩

/-- Property `(H1)`: right identity `{1}` of inf-combination (`main.tex:202`). -/
@[simp]
theorem infComb_one (X : THFE) : X ⊗ one = X := by
  apply ext_mem
  intro z
  simp only [mem_infComb, mem_one]
  constructor
  · rintro ⟨x, hx, y, rfl, rfl⟩
    have hle : x ≤ 1 := unitInterval.le_one'
    simpa [inf_eq_left.mpr hle] using hx
  · intro hz
    have hle : z ≤ 1 := unitInterval.le_one'
    exact ⟨z, hz, 1, rfl, inf_eq_left.mpr hle⟩

/-- Property `(H1)`: left identity `{1}` of inf-combination (`main.tex:202`). -/
@[simp]
theorem one_infComb (X : THFE) : one ⊗ X = X := by
  rw [infComb_comm, infComb_one]

/-- Property `(H2)`: right annihilator `{0}` of inf-combination (`main.tex:203`). -/
@[simp]
theorem infComb_zero (X : THFE) : X ⊗ zero = zero := by
  apply ext_mem
  intro z
  simp only [mem_infComb, mem_zero]
  constructor
  · rintro ⟨x, _, y, rfl, rfl⟩
    have hge : (0 : unitInterval) ≤ x := unitInterval.nonneg'
    exact inf_eq_right.mpr hge
  · rintro rfl
    obtain ⟨x, hx⟩ := X.nonempty
    have hge : (0 : unitInterval) ≤ x := unitInterval.nonneg'
    exact ⟨x, hx, 0, rfl, inf_eq_right.mpr hge⟩

/-- Property `(H2)`: left annihilator `{0}` of inf-combination (`main.tex:203`). -/
@[simp]
theorem zero_infComb (X : THFE) : zero ⊗ X = zero := by
  rw [infComb_comm, infComb_zero]

/-- Property `(H1)`: commutativity of sup-combination (`main.tex:202`). -/
theorem supComb_comm (X Y : THFE) : supComb X Y = supComb Y X := by
  apply ext_mem
  intro z
  simp only [mem_supComb]
  constructor <;> rintro ⟨a, ha, b, hb, rfl⟩ <;> exact ⟨b, hb, a, ha, sup_comm _ _⟩

/-- Property `(H1)`: associativity of sup-combination (`main.tex:202`). -/
theorem supComb_assoc (X Y Z : THFE) : supComb (supComb X Y) Z = supComb X (supComb Y Z) := by
  apply ext_mem
  intro w
  simp only [mem_supComb]
  constructor
  · rintro ⟨xy, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
    exact ⟨x, hx, y ⊔ z, ⟨y, hy, z, hz, rfl⟩, (sup_assoc x y z).symm⟩
  · rintro ⟨x, hx, yz, ⟨y, hy, z, hz, rfl⟩, rfl⟩
    exact ⟨x ⊔ y, ⟨x, hx, y, hy, rfl⟩, z, hz, sup_assoc x y z⟩

/-- Property `(H1)`: idempotency of sup-combination (`main.tex:202`). -/
@[simp]
theorem supComb_idem (X : THFE) : supComb X X = X := by
  apply ext_mem
  intro z
  simp only [mem_supComb]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rcases le_total x y with h | h
    · simpa [sup_eq_right.mpr h] using hy
    · simpa [sup_eq_left.mpr h] using hx
  · intro hz
    exact ⟨z, hz, z, hz, sup_idem z⟩

/-- Property `(H1)`: right identity `{0}` of sup-combination (`main.tex:202`). -/
@[simp]
theorem supComb_zero (X : THFE) : supComb X zero = X := by
  apply ext_mem
  intro z
  simp only [mem_supComb, mem_zero]
  constructor
  · rintro ⟨x, hx, y, rfl, rfl⟩
    have hge : (0 : unitInterval) ≤ x := unitInterval.nonneg'
    simpa [sup_eq_left.mpr hge] using hx
  · intro hz
    have hge : (0 : unitInterval) ≤ z := unitInterval.nonneg'
    exact ⟨z, hz, 0, rfl, sup_eq_left.mpr hge⟩

/-- Property `(H1)`: left identity `{0}` of sup-combination (`main.tex:202`). -/
@[simp]
theorem zero_supComb (X : THFE) : supComb zero X = X := by
  rw [supComb_comm, supComb_zero]

/-- Property `(H2)`: right annihilator `{1}` of sup-combination (`main.tex:203`). -/
@[simp]
theorem supComb_one (X : THFE) : supComb X one = one := by
  apply ext_mem
  intro z
  simp only [mem_supComb, mem_one]
  constructor
  · rintro ⟨x, _, y, rfl, rfl⟩
    have hle : x ≤ 1 := unitInterval.le_one'
    exact sup_eq_right.mpr hle
  · rintro rfl
    obtain ⟨x, hx⟩ := X.nonempty
    have hle : x ≤ 1 := unitInterval.le_one'
    exact ⟨x, hx, 1, rfl, sup_eq_right.mpr hle⟩

/-- Property `(H2)`: left annihilator `{1}` of sup-combination (`main.tex:203`). -/
@[simp]
theorem one_supComb (X : THFE) : supComb one X = one := by
  rw [supComb_comm, supComb_one]

@[simp]
theorem singleton_infComb_singleton (x y : unitInterval) :
    singleton x ⊗ singleton y = singleton (x ⊓ y) := by
  apply ext_mem
  intro z
  simp [mem_infComb, eq_comm]

@[simp]
theorem singleton_supComb_singleton (x y : unitInterval) :
    supComb (singleton x) (singleton y) = singleton (x ⊔ y) := by
  apply ext_mem
  intro z
  simp [mem_supComb, eq_comm]

/-- Partial order, join-semilattice, and bounded order on `THFE` induced by `supComb`:
`X ≤ Y ↔ supComb X Y = Y` (`main.tex:222-239`,
`main.tex:254, 256` `(R1)` and `(R3)`). -/
noncomputable instance : SemilatticeSup THFE where
  sup := supComb
  le X Y := supComb X Y = Y
  le_refl X := supComb_idem X
  le_trans X Y Z hXY hYZ := by
    calc supComb X Z = supComb X (supComb Y Z) := by rw [hYZ]
      _ = supComb (supComb X Y) Z := (supComb_assoc X Y Z).symm
      _ = supComb Y Z := by rw [hXY]
      _ = Z := hYZ
  le_antisymm X Y hXY hYX := by
    calc X = supComb Y X := hYX.symm
      _ = supComb X Y := supComb_comm Y X
      _ = Y := hXY
  le_sup_left X Y := by
    calc supComb X (supComb X Y) = supComb (supComb X X) Y := (supComb_assoc X X Y).symm
      _ = supComb X Y := by rw [supComb_idem]
  le_sup_right X Y := by
    calc supComb Y (supComb X Y) = supComb Y (supComb Y X) := by rw [supComb_comm X Y]
      _ = supComb (supComb Y Y) X := (supComb_assoc Y Y X).symm
      _ = supComb Y X := by rw [supComb_idem]
      _ = supComb X Y := supComb_comm Y X
  sup_le X Y Z hXZ hYZ := by
    calc supComb (supComb X Y) Z = supComb X (supComb Y Z) := supComb_assoc X Y Z
      _ = supComb X Z := by rw [hYZ]
      _ = Z := hXZ

noncomputable instance : BoundedOrder THFE where
  bot := zero
  bot_le X := zero_supComb X
  top := one
  le_top X := supComb_one X

theorem sup_eq_supComb (X Y : THFE) : X ⊔ Y = supComb X Y := by
  rfl

@[simp]
theorem bot_eq_zero : (⊥ : THFE) = zero := by
  rfl

@[simp]
theorem top_eq_one : (⊤ : THFE) = one := by
  rfl

/-- Definition `\label{Defi:Order}` (`main.tex:222`): `X ≤ Y ↔ X ⊔ Y = Y`. -/
theorem le_iff_sup_eq {X Y : THFE} : X ≤ Y ↔ X ⊔ Y = Y := by
  rfl

theorem mem_sup {X Y : THFE} {z : unitInterval} :
    z ∈ X ⊔ Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x ⊔ y = z :=
  mem_supComb

/-- Property `(R1)` (`main.tex:254`): monotonicity of `⊔` in the left argument. -/
@[gcongr]
theorem sup_le_sup_right_thfe {X Y : THFE} (h : X ≤ Y) (Z : THFE) : X ⊔ Z ≤ Y ⊔ Z :=
  sup_le_sup_right h Z

/-- Property `(R3)` (`main.tex:256`): `{0} ⊑ X ⊑ {1}` for all `X ∈ \mathbb{H}`. -/
theorem zero_le_and_le_one (X : THFE) : zero ≤ X ∧ X ≤ one :=
  ⟨bot_le, le_top⟩

/-- Remark `\label{rema:MenorQueOperacao}` (`main.tex:267`): `X ⊑ X ⊔ Y`. -/
theorem le_sup_left_thfe (X Y : THFE) : X ≤ X ⊔ Y :=
  le_sup_left

/-- Theorem (`main.tex:241-249`): the partial order `⊑` generalizes the usual order `≤` on
`[0, 1]` via degenerate (singleton) elements. -/
theorem singleton_le_singleton_iff (x y : unitInterval) :
    singleton x ≤ singleton y ↔ x ≤ y := by
  rw [le_iff_sup_eq, sup_eq_supComb, singleton_supComb_singleton]
  constructor
  · intro h
    exact sup_eq_right.mp (singleton_injective h)
  · intro h
    rw [sup_eq_right.mpr h]

/-- Order embedding of `[0, 1]` into `THFE` as degenerate elements (`main.tex:241-249`). -/
def singletonOrderEmbedding : unitInterval ↪o THFE where
  toFun := singleton
  inj' := singleton_injective
  map_rel_iff' := singleton_le_singleton_iff _ _

/-- Concrete characterization of the partial order `X ≤ Y` on `THFE`:
`X ≤ Y` iff `min X ≤ min Y` and every element of `X` at least `min Y` belongs to `Y`. -/
theorem le_iff_minElem_le_and_mem {X Y : THFE} :
    X ≤ Y ↔ X.minElem ≤ Y.minElem ∧ ∀ x ∈ X, Y.minElem ≤ x → x ∈ Y := by
  rw [le_iff_sup_eq]
  constructor
  · intro hXY
    have hmin_le : X.minElem ≤ Y.minElem := by
      have hy : Y.minElem ∈ X ⊔ Y := by rw [hXY]; exact Y.minElem_mem
      rcases mem_sup.mp hy with ⟨x, hx, _, _, hxy⟩
      exact (minElem_le hx).trans (hxy ▸ le_sup_left)
    refine ⟨hmin_le, fun x hx hge ↦ ?_⟩
    have hmem : x ⊔ Y.minElem ∈ X ⊔ Y :=
      mem_sup.mpr ⟨x, hx, Y.minElem, Y.minElem_mem, rfl⟩
    rw [hXY, sup_eq_left.mpr hge] at hmem
    exact hmem
  · rintro ⟨hmin, hmem⟩
    apply ext_mem
    intro z
    rw [mem_sup]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      rcases le_total x y with h | h
      · simpa [sup_eq_right.mpr h] using hy
      · rw [sup_eq_left.mpr h]
        exact hmem x hx ((minElem_le hy).trans h)
    · intro hz
      have hle : X.minElem ≤ z := hmin.trans (minElem_le hz)
      exact ⟨X.minElem, X.minElem_mem, z, hz, sup_eq_right.mpr hle⟩

/-- Proposition `\label{prop:AbsorcaoDireita}` (`main.tex:259-265`) for `⊗`:
if `X ⊑ Y`, then `X ⊑ X ⊗ Y`. Proved directly without relying on the false property `(R2)`. -/
theorem le_infComb_of_le {X Y : THFE} (h : X ≤ Y) : X ≤ X ⊗ Y := by
  obtain ⟨hmin, hmem⟩ := le_iff_minElem_le_and_mem.mp h
  rw [le_iff_minElem_le_and_mem]
  have hmin_eq : (X ⊗ Y).minElem = X.minElem := by
    apply le_antisymm
    · have hmem' : X.minElem ∈ X ⊗ Y := by
        rw [← inf_eq_left.mpr hmin]
        exact inf_mem_infComb X.minElem_mem Y.minElem_mem
      exact minElem_le hmem'
    · rcases mem_infComb.mp (X ⊗ Y).minElem_mem with ⟨x, hx, y, hy, hxy⟩
      rw [← hxy]
      exact le_inf (minElem_le hx) (hmin.trans (minElem_le hy))
  refine ⟨by rw [hmin_eq], fun x hx _ ↦ ?_⟩
  rcases le_total x Y.minElem with hle | hge
  · rw [← inf_eq_left.mpr hle]
    exact inf_mem_infComb hx Y.minElem_mem
  · have hxY : x ∈ Y := hmem x hx hge
    rw [← inf_idem x]
    exact inf_mem_infComb hx hxY

/-- Proposition `\label{prop:AbsorcaoDireita}` (`main.tex:259-265`):
for `∘ ∈ {⊗, ⊔}`, if `X ⊑ Y`, then `X ⊑ (X ∘ Y)`. -/
theorem le_infComb_and_sup_of_le {X Y : THFE} (h : X ≤ Y) :
    X ≤ X ⊗ Y ∧ X ≤ X ⊔ Y :=
  ⟨le_infComb_of_le h, le_sup_left⟩

/-- Left-recursive `n`-ary sup-combination on a list (`main.tex:209-214`). -/
noncomputable def bigSup (xs : List THFE) : THFE :=
  xs.foldl (· ⊔ ·) ⊥

@[simp]
theorem bigSup_nil : bigSup [] = ⊥ := by
  rfl

@[simp]
theorem bigSup_append_singleton (xs : List THFE) (X : THFE) :
    bigSup (xs ++ [X]) = bigSup xs ⊔ X := by
  simp [bigSup]

/-- Theorem `\label{teo:CotaSuperior}` (`main.tex:271-277`): every member of a finite family is
bounded above by its finite sup-combination. -/
theorem le_finset_sup {ι : Type*} (s : Finset ι) (f : ι → THFE) {j : ι} (hj : j ∈ s) :
    f j ≤ s.sup f :=
  Finset.le_sup hj

instance : Std.Commutative infComb :=
  ⟨infComb_comm⟩

instance : Std.Associative infComb :=
  ⟨infComb_assoc⟩

/-- Finite-family inf-combination `\bigotimes_{i ∈ s} f i`, with empty product `{1}`. -/
noncomputable def finInfComb {ι : Type*} (s : Finset ι) (f : ι → THFE) : THFE :=
  s.fold infComb one f

@[simp]
theorem finInfComb_empty {ι : Type*} (f : ι → THFE) : finInfComb ∅ f = one := by
  exact Finset.fold_empty

@[simp]
theorem finInfComb_singleton {ι : Type*} (i : ι) (f : ι → THFE) :
    finInfComb {i} f = f i := by
  simp [finInfComb]

theorem finInfComb_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (f : ι → THFE) : finInfComb (insert i s) f = f i ⊗ finInfComb s f := by
  exact Finset.fold_insert hi

theorem finInfComb_congr {ι : Type*} {s : Finset ι} {f g : ι → THFE}
    (h : ∀ i ∈ s, f i = g i) : finInfComb s f = finInfComb s g := by
  exact Finset.fold_congr h

/-- Remark `\label{rema:elementosGerados}` (`main.tex:216-218`): for any finite set `S ⊆ [0, 1]`,
the set of THFEs whose elements lie in `S` is finite and closed under `⊗` and `⊔`. -/
theorem finite_subset_finset (S : Finset unitInterval) :
    {X : THFE | X.toFinset ⊆ S}.Finite := by
  refine Set.Finite.of_finite_image
    (f := fun X : THFE ↦ X.toFinset) ?_ (fun X _ Y _ h ↦ THFE.ext h)
  refine (S.powerset.finite_toSet).subset ?_
  rintro _ ⟨X, hX, rfl⟩
  exact Finset.mem_powerset.mpr hX

theorem infComb_subset_of_subset {S : Finset unitInterval} {X Y : THFE}
    (hX : X.toFinset ⊆ S) (hY : Y.toFinset ⊆ S) :
    (X ⊗ Y).toFinset ⊆ S := by
  intro z hz
  rcases mem_infComb.mp hz with ⟨x, hx, y, hy, rfl⟩
  rcases le_total x y with h | h
  · rw [inf_eq_left.mpr h]; exact hX hx
  · rw [inf_eq_right.mpr h]; exact hY hy

theorem supComb_subset_of_subset {S : Finset unitInterval} {X Y : THFE}
    (hX : X.toFinset ⊆ S) (hY : Y.toFinset ⊆ S) :
    (X ⊔ Y).toFinset ⊆ S := by
  intro z hz
  rcases mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
  rcases le_total x y with h | h
  · rw [sup_eq_right.mpr h]; exact hY hy
  · rw [sup_eq_left.mpr h]; exact hX hx

/-- Inductive closure of a subset `κ ⊆ THFE` under `⊗` and `⊔`. -/
inductive GeneratedBy (κ : Set THFE) : THFE → Prop
  | of_mem {X : THFE} : X ∈ κ → GeneratedBy κ X
  | infComb {X Y : THFE} : GeneratedBy κ X → GeneratedBy κ Y → GeneratedBy κ (X ⊗ Y)
  | supComb {X Y : THFE} : GeneratedBy κ X → GeneratedBy κ Y → GeneratedBy κ (X ⊔ Y)

/-- Remark `\label{rema:elementosGerados}` (`main.tex:216-218`): the set of elements generated from
a finite subset `κ ⊆ \mathbb{H}` by `⊗` and `⊔` is finite. -/
theorem finite_generatedBy {κ : Set THFE} (hκ : κ.Finite) :
    {X : THFE | GeneratedBy κ X}.Finite := by
  classical
  let S : Finset unitInterval := hκ.toFinset.biUnion THFE.toFinset
  refine (finite_subset_finset S).subset ?_
  intro X hX
  induction hX with
  | of_mem hmem =>
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨_, hκ.mem_toFinset.mpr hmem, hx⟩
  | infComb _ _ ihX ihY => exact infComb_subset_of_subset ihX ihY
  | supComb _ _ ihX ihY => exact supComb_subset_of_subset ihX ihY

/-! ### Source Notes: Counterexamples and Sharp Repairs for `(H3)` and `(R2)` -/

/-- Counterexample to property `(H3)` (`main.tex:204`): `⊗` does not distribute over `⊔` in general
on `THFE`. Witness: `X = {0, 1}`, `Y = {1/3}`, `Z = {2/3}`. -/
theorem not_infComb_distrib_supComb :
    ¬ ∀ X Y Z : THFE, X ⊗ (Y ⊔ Z) = (X ⊗ Y) ⊔ (X ⊗ Z) := by
  classical
  intro h
  let a : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let b : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  let X : THFE := ⟨{0, 1}, by simp⟩
  let Y : THFE := singleton a
  let Z : THFE := singleton b
  have hspec := h X Y Z
  have ha_rhs : a ∈ (X ⊗ Y) ⊔ (X ⊗ Z) := by
    refine mem_sup.mpr ⟨a, ?_, 0, ?_, ?_⟩
    · refine mem_infComb.mpr ⟨1, ?_, a, mem_singleton.mpr rfl, ?_⟩
      · simp [X, mem_mk]
      · exact inf_eq_right.mpr unitInterval.le_one'
    · refine mem_infComb.mpr ⟨0, ?_, b, mem_singleton.mpr rfl, ?_⟩
      · simp [X, mem_mk]
      · exact inf_eq_left.mpr unitInterval.nonneg'
    · exact sup_eq_left.mpr unitInterval.nonneg'
  rw [← hspec] at ha_rhs
  rcases mem_infComb.mp ha_rhs with ⟨x, hx, yz, hyz, hxy⟩
  rcases mem_sup.mp hyz with ⟨y, hy, z, hz, rfl⟩
  rw [mem_singleton] at hy hz
  subst hy; subst hz
  have hab : a ≤ b := by change (1 / 3 : ℝ) ≤ 2 / 3; norm_num
  rw [sup_eq_right.mpr hab] at hxy
  have hx' : x = 0 ∨ x = 1 := by simpa [X, mem_mk] using hx
  rcases hx' with rfl | rfl
  · rw [inf_eq_left.mpr unitInterval.nonneg'] at hxy
    have : (0 : ℝ) = 1 / 3 := congrArg Subtype.val hxy
    norm_num at this
  · rw [inf_eq_right.mpr unitInterval.le_one'] at hxy
    have : (2 / 3 : ℝ) = 1 / 3 := congrArg Subtype.val hxy
    norm_num at this

/-- Counterexample to property `(H3)` (`main.tex:204`): `⊔` does not distribute over `⊗` in general
on `THFE`. Witness: `X = {0, 1}`, `Y = {1/3}`, `Z = {2/3}`. -/
theorem not_supComb_distrib_infComb :
    ¬ ∀ X Y Z : THFE, X ⊔ (Y ⊗ Z) = (X ⊔ Y) ⊗ (X ⊔ Z) := by
  classical
  intro h
  let a : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let b : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  let X : THFE := ⟨{0, 1}, by simp⟩
  let Y : THFE := singleton a
  let Z : THFE := singleton b
  have hspec := h X Y Z
  have hb_rhs : b ∈ (X ⊔ Y) ⊗ (X ⊔ Z) := by
    refine mem_infComb.mpr ⟨1, ?_, b, ?_, ?_⟩
    · refine mem_sup.mpr ⟨1, ?_, a, mem_singleton.mpr rfl, ?_⟩
      · simp [X, mem_mk]
      · exact sup_eq_left.mpr unitInterval.le_one'
    · refine mem_sup.mpr ⟨0, ?_, b, mem_singleton.mpr rfl, ?_⟩
      · simp [X, mem_mk]
      · exact sup_eq_right.mpr unitInterval.nonneg'
    · exact inf_eq_right.mpr unitInterval.le_one'
  rw [← hspec] at hb_rhs
  rcases mem_sup.mp hb_rhs with ⟨x, hx, yz, hyz, hxy⟩
  rcases mem_infComb.mp hyz with ⟨y, hy, z, hz, rfl⟩
  rw [mem_singleton] at hy hz
  subst hy; subst hz
  have hab : a ≤ b := by change (1 / 3 : ℝ) ≤ 2 / 3; norm_num
  rw [inf_eq_left.mpr hab] at hxy
  have hx' : x = 0 ∨ x = 1 := by simpa [X, mem_mk] using hx
  rcases hx' with rfl | rfl
  · rw [sup_eq_right.mpr unitInterval.nonneg'] at hxy
    have : (1 / 3 : ℝ) = 2 / 3 := congrArg Subtype.val hxy
    norm_num at this
  · rw [sup_eq_left.mpr unitInterval.le_one'] at hxy
    have : (1 : ℝ) = 2 / 3 := congrArg Subtype.val hxy
    norm_num at this

/-- Sharp repair of `(H3)` for degenerate elements: `{x} ⊗ (Y ⊔ Z) = ({x} ⊗ Y) ⊔ ({x} ⊗ Z)`. -/
theorem singleton_infComb_sup (x : unitInterval) (Y Z : THFE) :
    singleton x ⊗ (Y ⊔ Z) = (singleton x ⊗ Y) ⊔ (singleton x ⊗ Z) := by
  apply ext_mem
  intro w
  simp only [mem_infComb, mem_sup, mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨yz, ⟨y, hy, z, hz, rfl⟩, rfl⟩
    exact ⟨x ⊓ y, ⟨y, hy, rfl⟩, x ⊓ z, ⟨z, hz, rfl⟩, (inf_sup_left x y z).symm⟩
  · rintro ⟨xy, ⟨y, hy, rfl⟩, xz, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨y ⊔ z, ⟨y, hy, z, hz, rfl⟩, inf_sup_left x y z⟩

/-- Sharp repair of `(H3)` for degenerate elements: `{x} ⊔ (Y ⊗ Z) = ({x} ⊔ Y) ⊗ ({x} ⊔ Z)`. -/
theorem singleton_sup_infComb (x : unitInterval) (Y Z : THFE) :
    singleton x ⊔ (Y ⊗ Z) = (singleton x ⊔ Y) ⊗ (singleton x ⊔ Z) := by
  apply ext_mem
  intro w
  simp only [mem_infComb, mem_sup, mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨yz, ⟨y, hy, z, hz, rfl⟩, rfl⟩
    exact ⟨x ⊔ y, ⟨y, hy, rfl⟩, x ⊔ z, ⟨z, hz, rfl⟩, (sup_inf_left x y z).symm⟩
  · rintro ⟨xy, ⟨y, hy, rfl⟩, xz, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨y ⊓ z, ⟨y, hy, z, hz, rfl⟩, sup_inf_left x y z⟩

/-- Counterexample to property `(R2)` (`main.tex:255`): `X ⊑ Y` does not imply
`X ⊗ Z ⊑ Y ⊗ Z` in general on `THFE`. Witness: `X = {0, 1/2}`, `Y = {1}`, `Z = {0, 1}`. -/
theorem not_infComb_mono_left :
    ¬ ∀ X Y Z : THFE, X ≤ Y → X ⊗ Z ≤ Y ⊗ Z := by
  classical
  intro h
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let X : THFE := ⟨{0, half}, by simp⟩
  let Z : THFE := ⟨{0, 1}, by simp⟩
  have hXY : X ≤ one := le_top
  have hle := h X one Z hXY
  have hhalf_mem : half ∈ X ⊗ Z := by
    refine mem_infComb.mpr ⟨half, ?_, 1, ?_, inf_eq_left.mpr unitInterval.le_one'⟩
    · simp [X, mem_mk]
    · simp [Z, mem_mk]
  have hhalf_rhs : half ∈ one ⊗ Z := by
    have hmem := (le_iff_minElem_le_and_mem.mp hle).2 half hhalf_mem
    have hmin_zero : (one ⊗ Z).minElem = 0 := by
      apply le_antisymm
      · refine minElem_le (mem_infComb.mpr ⟨1, mem_one.mpr rfl, 0, ?_, ?_⟩)
        · simp [Z, mem_mk]
        · exact inf_eq_right.mpr unitInterval.nonneg'
      · exact unitInterval.nonneg'
    exact hmem (hmin_zero.symm ▸ unitInterval.nonneg')
  rw [one_infComb] at hhalf_rhs
  have hcases : half = 0 ∨ half = 1 := by simpa [Z, mem_mk] using hhalf_rhs
  rcases hcases with h0 | h1
  · have : (1 / 2 : ℝ) = 0 := congrArg Subtype.val h0
    norm_num at this
  · have : (1 / 2 : ℝ) = 1 := congrArg Subtype.val h1
    norm_num at this

/-- Sharp repair of `(R2)` when `min Y ≤ min Z`: `X ⊑ Y` implies `X ⊗ Z ⊑ Y ⊗ Z`. -/
theorem infComb_le_infComb_of_minElem_le {X Y Z : THFE} (hXY : X ≤ Y)
    (hYZ : Y.minElem ≤ Z.minElem) : X ⊗ Z ≤ Y ⊗ Z := by
  obtain ⟨hmin, hmem⟩ := le_iff_minElem_le_and_mem.mp hXY
  rw [le_iff_minElem_le_and_mem]
  have hmin_YZ : (Y ⊗ Z).minElem = Y.minElem := by
    apply le_antisymm
    · rw [← inf_eq_left.mpr hYZ]
      exact minElem_le (inf_mem_infComb Y.minElem_mem Z.minElem_mem)
    · rcases mem_infComb.mp (Y ⊗ Z).minElem_mem with ⟨y, hy, z, hz, hzy⟩
      rw [← hzy]
      exact le_inf (minElem_le hy) (hYZ.trans (minElem_le hz))
  have hmin_XZ : (X ⊗ Z).minElem = X.minElem := by
    have hXZ : X.minElem ≤ Z.minElem := hmin.trans hYZ
    apply le_antisymm
    · rw [← inf_eq_left.mpr hXZ]
      exact minElem_le (inf_mem_infComb X.minElem_mem Z.minElem_mem)
    · rcases mem_infComb.mp (X ⊗ Z).minElem_mem with ⟨x, hx, z, hz, hxz⟩
      rw [← hxz]
      exact le_inf (minElem_le hx) (hXZ.trans (minElem_le hz))
  refine ⟨by rw [hmin_XZ, hmin_YZ]; exact hmin, fun w hw hge ↦ ?_⟩
  rw [hmin_YZ] at hge
  rcases mem_infComb.mp hw with ⟨x, hx, z, hz, rfl⟩
  have hx_ge : Y.minElem ≤ x := hge.trans inf_le_left
  exact inf_mem_infComb (hmem x hx hx_ge) hz

/-- Sharp repair of `(R2)` for degenerate `Z = {z}`: `X ⊑ Y` implies `X ⊗ {z} ⊑ Y ⊗ {z}`. -/
theorem infComb_le_infComb_singleton {X Y : THFE} (hXY : X ≤ Y) (z : unitInterval) :
    X ⊗ singleton z ≤ Y ⊗ singleton z := by
  rcases le_total Y.minElem z with hle | hge
  · exact infComb_le_infComb_of_minElem_le hXY (by simpa using hle)
  · have hYz : Y ⊗ singleton z = singleton z := by
      apply ext_mem
      intro w
      simp only [mem_infComb, mem_singleton, exists_eq_left]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact inf_eq_right.mpr (hge.trans (minElem_le hy))
      · rintro rfl
        exact ⟨Y.minElem, Y.minElem_mem, inf_eq_right.mpr hge⟩
    rw [hYz]
    rw [le_iff_minElem_le_and_mem]
    refine ⟨?_, ?_⟩
    · rw [minElem_singleton]
      rcases mem_infComb.mp (X ⊗ singleton z).minElem_mem with ⟨x, _, _, hz', hxz⟩
      rw [mem_singleton] at hz'
      subst hz'
      rw [← hxz]
      exact inf_le_right
    · intro w hw hge'
      rw [minElem_singleton] at hge'
      rcases mem_infComb.mp hw with ⟨x, _, _, hz', rfl⟩
      rw [mem_singleton] at hz'
      subst hz'
      exact mem_singleton.mpr (le_antisymm inf_le_right hge')

end THFE

/-- A Typical Hesitant Fuzzy Set (THFS) on a universe `U` (`main.tex:172`). -/
abbrev THFS (U : Type*) := U → THFE

/-- The range `R_f = {X ∈ \mathbb{H} | ∃ x, f(x) = X}` of a THFS (`main.tex:282`). -/
def rangeTHFS {U : Type*} (f : THFS U) : Set THFE :=
  Set.range f

/-- The upper cut `S_f^k = {x ∈ U | k ⊑ f(x)}` of a THFS (`main.tex:283`). -/
def cutTHFS {U : Type*} (f : THFS U) (k : THFE) : Set U :=
  {x : U | k ≤ f x}

@[simp]
theorem mem_rangeTHFS {U : Type*} {f : THFS U} {X : THFE} :
    X ∈ rangeTHFS f ↔ ∃ x : U, f x = X :=
  Iff.rfl

@[simp]
theorem mem_cutTHFS {U : Type*} {f : THFS U} {k : THFE} {x : U} :
    x ∈ cutTHFS f k ↔ k ≤ f x :=
  Iff.rfl

/-- A Typical Hesitant Fuzzy Language (THFL) over an alphabet `α` (`main.tex:287-289`). -/
abbrev THFL (α : Type*) := THFS (List α)

end Papers.arxiv_2102_09347
