module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swaraj Dash, Sam Staton, "Monads for
   Measurable Queries in Probabilistic Databases", arXiv:2112.14048,
   https://arxiv.org/abs/2112.14048, DOI: https://doi.org/10.4204/EPTCS.351.3. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14048.BagMonad

import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Multiset.UnionInter

/-!
# Measurable Query Operations on Bags (BALG and Grouping)

Formalization of Section 4 ("Measurable query operations on bags") of Swaraj Dash and Sam Staton,
*Monads for Measurable Queries in Probabilistic Databases* (`arXiv:2112.14048`):
the ten primitive BALG operations (`singleton`, `flatten`, `map`, `product`, `project`, `select`,
`dunion`, `difference`, `powerbag`, `dedup`), derived BALG operations (`powerset`, `union`,
`intersect`), the nested BALG query language and its measurability (Theorem 4, ),
and grouping and aggregation (`group`, `group'`, `size`, `the`, Definition 9).

## Main definitions

* `balgSingleton`, `balgFlatten`, `balgMap`, `balgProduct`, `balgSchemaProduct`, `balgProject`,
  `balgSelect`, `balgDunion`, `remAcc`, `bagRemove`, `balgDifference`, `powerAcc`, `balgPowerbag`,
  `dedupAcc`, `balgDedup`: the ten minimal BALG operations (Section 4.1).
* `balgPowerset`, `balgUnion`, `balgIntersect`: derived BALG operations (`main.tex:494-499`).
* `BalgQuery`, `BalgQuery.denote`: full nested BALG query language over `StdBorel` and its
  denotational semantics.
* `balgGroup`, `balgGroup'`, `bagSize`, `bagThe`: grouping and aggregation (Section 4.2,
  Definition 9).

## Main results

* `measurable_balgSingleton` … `measurable_balgDedup`, `measurable_balgPowerset`,
  `measurable_balgUnion`, `measurable_balgIntersect`: measurability and exact multiset semantics
  of every BALG operation.
* `measurable_balgQuery`: Theorem 4 (all BALG queries yield measurable
  functions on bags).
* `measurable_balgGroup`, `measurable_balgGroup'`, `measurable_bagSize`, `measurable_bagThe`:
  measurability of grouping and aggregation (Section 4.2).
-/

public section

open CategoryTheory MeasureTheory Set

namespace Papers.arxiv_2112_14048

universe u v w

/-! ### Section 4.1: Primitive BALG Operations via Monads and Fold -/

/-- `⟦singleton⟧ : X → BX` (`main.tex:533-535`). -/
def balgSingleton {X : Type u} : X → Bag X :=
  bagUnit

/-- `⟦flatten⟧ : B²X → BX` (`main.tex:534-536`). -/
def balgFlatten {X : Type u} : Bag (Bag X) → Bag X :=
  bagJoin

/-- `⟦map_f⟧ : BX → BY` (`main.tex:547-550`). -/
def balgMap {X : Type u} {Y : Type v} (f : X → Y) : Bag X → Bag Y :=
  bagMap f

@[fun_prop]
theorem measurable_balgSingleton {X : Type u} [MeasurableSpace X] :
    Measurable (balgSingleton (X := X)) :=
  measurable_bagUnit

@[fun_prop]
theorem measurable_balgFlatten {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] :
    Measurable (balgFlatten (X := X)) :=
  measurable_bagJoin

@[fun_prop]
theorem measurable_balgMap {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) : Measurable (balgMap f) :=
  measurable_bagMap hf

/-- `⟦product⟧ : BX × BY → B(X × Y)` defined as the monad comprehension
`⦃ (x, y) | x ← b₁, y ← b₂ ⦄` (`main.tex:557-560`). -/
def balgProduct {X : Type u} {Y : Type v} (p : Bag X × Bag Y) : Bag (X × Y) :=
  bagJoin (bagMap (fun q : Bag Y × X ↦ bagStrength (q.2, q.1)) (bagStrength (p.2, p.1)))

/-- Pointwise formula for `balgProduct (b₁, b₂)`. -/
theorem balgProduct_eq_bind {X : Type u} {Y : Type v} (b₁ : Bag X) (b₂ : Bag Y) :
    balgProduct (b₁, b₂) = bagBind (fun x ↦ bagMap (Prod.mk x) b₂) b₁ := by
  simp only [balgProduct, bagStrength_eq_map, ← bagMap_comp, bagBind_eq_bagJoin_bagMap]
  rfl

/-- `balgProduct` agrees with `Multiset.product`. -/
theorem toMultiset_balgProduct {X : Type u} {Y : Type v} (b₁ : Bag X) (b₂ : Bag Y) :
    (balgProduct (b₁, b₂)).toMultiset = b₁.toMultiset.product b₂.toMultiset := by
  rw [balgProduct_eq_bind, toMultiset_bagBind]
  simp [toMultiset_bagMap, Multiset.product]

/-- Measurability of `⟦product⟧ : BX × BY → B(X × Y)` (`main.tex:554-560`). -/
@[fun_prop]
theorem measurable_balgProduct {X : Type u} {Y : Type v}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] :
    Measurable (balgProduct (X := X) (Y := Y)) := by
  have hstep : Measurable (fun q : Bag Y × X ↦ bagStrength (q.2, q.1)) :=
    measurable_bagStrength.comp (measurable_snd.prodMk measurable_fst)
  exact measurable_bagJoin.comp <| (measurable_bagMap hstep).comp <|
    measurable_bagStrength.comp (measurable_snd.prodMk measurable_fst)

private def schemaCast {A B : StdBorel.{u}} (h : A = B) (a : A) : B :=
  h ▸ a

private theorem measurable_schemaCast {A B : StdBorel.{u}} (h : A = B) :
    Measurable (schemaCast h) := by
  subst h
  exact measurable_id

/-- Schema-arity version of `⟦product⟧` on tuple schemas `X₁ × ⋯ × Xₘ` and `Y₁ × ⋯ × Yₙ`
(`main.tex:557-560`). -/
def balgSchemaProduct {m n : ℕ} {X : Fin m → StdBorel.{u}} {Y : Fin n → StdBorel.{u}}
    (p : Bag ((i : Fin m) → X i) × Bag ((j : Fin n) → Y j)) :
    Bag ((k : Fin (m + n)) → (Fin.append X Y k : StdBorel.{u})) :=
  bagMap (fun q k ↦ Fin.addCases (motive := fun k ↦ (Fin.append X Y k : StdBorel.{u}).carrier)
    (fun i ↦ schemaCast (Fin.append_left X Y i).symm (q.1 i))
    (fun j ↦ schemaCast (Fin.append_right X Y j).symm (q.2 j)) k) (balgProduct p)

@[fun_prop]
theorem measurable_balgSchemaProduct {m n : ℕ}
    {X : Fin m → StdBorel.{u}} {Y : Fin n → StdBorel.{u}} :
    Measurable (balgSchemaProduct (X := X) (Y := Y)) := by
  have happ : Measurable (fun q : ((i : Fin m) → X i) × ((j : Fin n) → Y j) ↦
      fun k : Fin (m + n) ↦
        Fin.addCases (motive := fun k ↦ (Fin.append X Y k : StdBorel.{u}).carrier)
          (fun i ↦ schemaCast (Fin.append_left X Y i).symm (q.1 i))
          (fun j ↦ schemaCast (Fin.append_right X Y j).symm (q.2 j)) k) := by
    refine Measurable.of_eval fun k ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Fin.addCases_left]
      exact (measurable_schemaCast _).comp ((measurable_pi_apply i).comp measurable_fst)
    · simp only [Fin.addCases_right]
      exact (measurable_schemaCast _).comp ((measurable_pi_apply j).comp measurable_snd)
  exact (measurable_bagMap happ).comp measurable_balgProduct

/-- `⟦project_{i₁,…,iₖ}⟧ : B(X₁ × ⋯ × Xₙ) → B(X_{i₁} × ⋯ × X_{iₖ})` (`main.tex:565-568`). -/
def balgProject {n k : ℕ} {X : Fin n → Type u} (ι : Fin k → Fin n)
    (b : Bag ((i : Fin n) → X i)) : Bag ((j : Fin k) → X (ι j)) :=
  bagMap (fun row j ↦ row (ι j)) b

@[fun_prop]
theorem measurable_balgProject {n k : ℕ} {X : Fin n → Type u} [∀ i, MeasurableSpace (X i)]
    (ι : Fin k → Fin n) : Measurable (balgProject (X := X) ι) := by
  refine measurable_bagMap ?_
  exact Measurable.of_eval fun j ↦ measurable_pi_apply (ι j)

/-- Lift `ψ̂ : X → B(1)` of a Boolean predicate `ψ : X → Bool` (`main.tex:573-575`). -/
def predLift {X : Type u} (ψ : X → Bool) (x : X) : Bag PUnit.{u + 1} :=
  if ψ x then Bag.singleton PUnit.unit else 0

@[fun_prop]
theorem measurable_predLift {X : Type u} [MeasurableSpace X] {ψ : X → Bool}
    (hψ : Measurable ψ) : Measurable (predLift ψ) := by
  have hset : MeasurableSet { x : X | ψ x = true } := hψ (measurableSet_singleton true)
  exact Measurable.ite hset measurable_const measurable_const

/-- `⟦select_ψ⟧ = filter_ψ : BX → BX` defined as the monad comprehension
`⦃ x | x ← b, ⋆ ← ψ̂(x) ⦄` (`main.tex:570-580`). -/
def balgSelect {X : Type u} (ψ : X → Bool) (b : Bag X) : Bag X :=
  bagBind (fun x ↦ bagMap Prod.fst (bagStrength (x, predLift ψ x))) b

/-- `balgSelect ψ` agrees with `Multiset.filter (fun x ↦ ψ x = true)`. -/
theorem toMultiset_balgSelect {X : Type u} (ψ : X → Bool) (b : Bag X) :
    (balgSelect ψ b).toMultiset = b.toMultiset.filter (fun x ↦ ψ x = true) := by
  induction b using Bag.induction with
  | empty =>
    simp [balgSelect]
  | cons x b ih =>
    simp only [balgSelect, bagBind_cons, bagStrength_eq_map, ← bagMap_comp, Bag.toMultiset_add,
      Bag.toMultiset_cons, Multiset.filter_cons] at ih ⊢
    rw [ih]
    cases h : ψ x <;> simp [predLift, h, Bag.toMultiset_singleton]

@[simp]
theorem balgSelect_zero {X : Type u} (ψ : X → Bool) : balgSelect ψ 0 = 0 := by
  simp [balgSelect]

@[simp]
theorem balgSelect_cons {X : Type u} (ψ : X → Bool) (x : X) (b : Bag X) :
    balgSelect ψ (Bag.cons x b) =
      if ψ x then Bag.cons x (balgSelect ψ b) else balgSelect ψ b := by
  apply Bag.ext
  rw [toMultiset_balgSelect, Bag.toMultiset_cons, Multiset.filter_cons]
  cases h : ψ x <;> simp [toMultiset_balgSelect]

@[simp]
theorem balgSelect_add {X : Type u} (ψ : X → Bool) (b₁ b₂ : Bag X) :
    balgSelect ψ (b₁ + b₂) = balgSelect ψ b₁ + balgSelect ψ b₂ := by
  apply Bag.ext
  simp [toMultiset_balgSelect]

/-- Measurability of `⟦select_ψ⟧ = filter_ψ : BX → BX` (`main.tex:570-580`). -/
@[fun_prop]
theorem measurable_balgSelect {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {ψ : X → Bool} (hψ : Measurable ψ) : Measurable (balgSelect ψ) := by
  refine measurable_bagBind ?_
  exact (measurable_bagMap measurable_fst).comp <|
    measurable_bagStrength.comp (measurable_id.prodMk (measurable_predLift hψ))

/-- `⟦dunion⟧ : BX × BX → BX` (`main.tex:586-590`). -/
def balgDunion {X : Type u} : Bag X × Bag X → Bag X :=
  bagUnion

@[fun_prop]
theorem measurable_balgDunion {X : Type u} [MeasurableSpace X] :
    Measurable (balgDunion (X := X)) :=
  measurable_bagUnion

/-! ### Bag Difference via `remAcc` and `remove` -/

/-- Accumulating function `remAcc : X × ((X × Bool) × BX) → (X × Bool) × BX`
(`main.tex:612-618`). -/
def remAcc {X : Type u} [DecidableEq X]
    (p : X × ((X × Bool) × Bag X)) : (X × Bool) × Bag X :=
  let x := p.1
  let x_rem := p.2.1.1
  let c := p.2.1.2
  let b := p.2.2
  if c then ((x_rem, true), bagAdd (x, b))
  else if x = x_rem then ((x_rem, true), b)
  else ((x_rem, false), bagAdd (x, b))

/-- `remAcc` is commutative (`main.tex:524-526`, `612-618`). -/
theorem isCommutative_remAcc {X : Type u} [DecidableEq X] :
    IsCommutative (remAcc (X := X)) := by
  rw [isCommutative_iff]
  intro x₁ x₂ ⟨⟨x_rem, c⟩, b⟩
  cases c with
  | true =>
    simp only [remAcc, ↓reduceIte, Prod.mk.injEq, true_and, bagAdd_apply]
    exact Bag.cons_swap x₁ x₂ b
  | false =>
    by_cases h₁ : x₁ = x_rem <;> by_cases h₂ : x₂ = x_rem
    · subst h₁; subst h₂
      simp [remAcc]
    · subst h₁
      simp [remAcc, h₂]
    · subst h₂
      simp [remAcc, h₁]
    · simp only [remAcc, Bool.false_eq_true, ↓reduceIte, h₁, h₂, Prod.mk.injEq, true_and,
        bagAdd_apply]
      exact Bag.cons_swap x₁ x₂ b

/-- Measurability of `remAcc` on any standard Borel space (`main.tex:609-610`). -/
@[fun_prop]
theorem measurable_remAcc {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [DecidableEq X] : Measurable (remAcc (X := X)) := by
  have hx : Measurable (fun p : X × ((X × Bool) × Bag X) ↦ p.1) := measurable_fst
  have hxrem : Measurable (fun p : X × ((X × Bool) × Bag X) ↦ p.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hc : Measurable (fun p : X × ((X × Bool) × Bag X) ↦ p.2.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_snd)
  have hb : Measurable (fun p : X × ((X × Bool) × Bag X) ↦ p.2.2) :=
    measurable_snd.comp measurable_snd
  have hadd : Measurable (fun p : X × ((X × Bool) × Bag X) ↦ bagAdd (p.1, p.2.2)) :=
    measurable_bagAdd.comp (hx.prodMk hb)
  have hS1 : MeasurableSet { p : X × ((X × Bool) × Bag X) | p.2.1.2 = true } :=
    hc (measurableSet_singleton true)
  have hS2 : MeasurableSet { p : X × ((X × Bool) × Bag X) | p.1 = p.2.1.1 } :=
    measurableSet_eq_fun hx hxrem
  have hbranch1 : Measurable (fun p : X × ((X × Bool) × Bag X) ↦
      ((p.2.1.1, true), bagAdd (p.1, p.2.2))) :=
    (hxrem.prodMk measurable_const).prodMk hadd
  have hbranch2 : Measurable (fun p : X × ((X × Bool) × Bag X) ↦
      ((p.2.1.1, true), p.2.2)) :=
    (hxrem.prodMk measurable_const).prodMk hb
  have hbranch3 : Measurable (fun p : X × ((X × Bool) × Bag X) ↦
      ((p.2.1.1, false), bagAdd (p.1, p.2.2))) :=
    (hxrem.prodMk measurable_const).prodMk hadd
  exact Measurable.ite hS1 hbranch1 (Measurable.ite hS2 hbranch2 hbranch3)

/-- `remove : X × BX → BX` removing at most one occurrence of an element (`main.tex:622-624`). -/
def bagRemove {X : Type u} [DecidableEq X] (p : X × Bag X) : Bag X :=
  (bagFold remAcc isCommutative_remAcc (((p.1, false), 0), p.2)).2

private theorem bagFold_remAcc_true {X : Type u} [DecidableEq X]
    (x_rem : X) (acc b : Bag X) :
    bagFold remAcc isCommutative_remAcc (((x_rem, true), acc), b) =
      ((x_rem, true), acc + b) := by
  induction b using Bag.induction with
  | empty =>
    simp
  | cons x b ih =>
    simp only [bagFold_cons, ih, remAcc, ↓reduceIte, bagAdd_apply, Prod.mk.injEq, true_and]
    rw [Bag.cons_eq_singleton_add, Bag.cons_eq_singleton_add, add_left_comm]

private theorem bagFold_remAcc_false {X : Type u} [DecidableEq X]
    (x_rem : X) (b : Bag X) :
    bagFold remAcc isCommutative_remAcc (((x_rem, false), 0), b) =
      ((x_rem, decide (x_rem ∈ b)), ⟨b.toMultiset.erase x_rem⟩) := by
  induction b using Bag.induction with
  | empty =>
    simp only [bagFold_zero, Prod.mk.injEq, true_and]
    exact ⟨by simp [Bag.mem_iff], Bag.ext (by simp)⟩
  | cons x b ih =>
    rw [bagFold_cons, ih]
    by_cases hmem : x_rem ∈ b
    · have hmem' : x_rem ∈ Bag.cons x b := by
        simp only [Bag.mem_iff, Bag.toMultiset_cons, Multiset.mem_cons]
        exact Or.inr hmem
      simp only [hmem, hmem', decide_true, remAcc, ↓reduceIte, bagAdd_apply, Prod.mk.injEq,
        true_and]
      apply Bag.ext
      simp only [Bag.toMultiset_cons]
      by_cases hxx : x = x_rem
      · subst hxx
        rw [Multiset.erase_cons_head, Multiset.cons_erase hmem]
      · rw [Multiset.erase_cons_tail _ hxx]
    · by_cases hxx : x = x_rem
      · subst hxx
        have hmem' : x ∈ Bag.cons x b := by
          simp [Bag.mem_iff]
        simp only [hmem, hmem', decide_false, decide_true, remAcc, Bool.false_eq_true, ↓reduceIte,
          Prod.mk.injEq, true_and]
        apply Bag.ext
        rw [Bag.toMultiset_cons, Multiset.erase_cons_head, Multiset.erase_of_notMem hmem]
      · have hmem' : x_rem ∉ Bag.cons x b := by
          simp only [Bag.mem_iff, Bag.toMultiset_cons, Multiset.mem_cons, not_or]
          exact ⟨Ne.symm hxx, hmem⟩
        simp only [hmem, hmem', decide_false, remAcc, Bool.false_eq_true, ↓reduceIte, hxx,
          bagAdd_apply, Prod.mk.injEq, true_and]
        apply Bag.ext
        simp only [Bag.toMultiset_cons]
        rw [Multiset.erase_cons_tail _ hxx]

/-- `bagRemove (x, b)` equals multiset single-element erasure `⟨b.toMultiset.erase x⟩`. -/
@[simp]
theorem toMultiset_bagRemove {X : Type u} [DecidableEq X] (x : X) (b : Bag X) :
    (bagRemove (x, b)).toMultiset = b.toMultiset.erase x := by
  simp [bagRemove, bagFold_remAcc_false]

/-- `bagRemove` is commutative (`main.tex:629`). -/
theorem isCommutative_bagRemove {X : Type u} [DecidableEq X] :
    IsCommutative (bagRemove (X := X)) := by
  rw [isCommutative_iff]
  intro x₁ x₂ b
  apply Bag.ext
  simp only [toMultiset_bagRemove]
  exact (Multiset.erase_comm b.toMultiset x₁ x₂).symm

/-- Measurability of `bagRemove : X × BX → BX` (`main.tex:622-624`). -/
@[fun_prop]
theorem measurable_bagRemove {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [DecidableEq X] : Measurable (bagRemove (X := X)) :=
  measurable_snd.comp <|
    (measurable_bagFold isCommutative_remAcc measurable_remAcc).comp <|
      ((measurable_fst.prodMk measurable_const).prodMk measurable_const).prodMk measurable_snd

/-- `⟦difference⟧ : BX × BX → BX` defined as `fold_remove` (`main.tex:633`). -/
def balgDifference {X : Type u} [DecidableEq X] (p : Bag X × Bag X) : Bag X :=
  bagFold bagRemove isCommutative_bagRemove p

/-- `balgDifference (b₁, b₂)` equals multiset subtraction `b₁ - b₂`. -/
@[simp]
theorem toMultiset_balgDifference {X : Type u} [DecidableEq X] (b₁ b₂ : Bag X) :
    (balgDifference (b₁, b₂)).toMultiset = b₁.toMultiset - b₂.toMultiset := by
  induction b₂ using Bag.induction with
  | empty =>
    simp [balgDifference]
  | cons x b₂ ih =>
    simp only [balgDifference, bagFold_cons, toMultiset_bagRemove, Bag.toMultiset_cons] at ih ⊢
    rw [ih]
    ext a
    by_cases hax : a = x
    · subst hax
      simp only [Multiset.count_erase_self, Multiset.count_sub, Multiset.count_cons_self]
      omega
    · simp only [Multiset.count_erase_of_ne hax, Multiset.count_sub, Multiset.count_cons_of_ne hax]

/-- Measurability of `⟦difference⟧ : BX × BX → BX` (`main.tex:628-633`). -/
@[fun_prop]
theorem measurable_balgDifference {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [DecidableEq X] : Measurable (balgDifference (X := X)) :=
  measurable_bagFold isCommutative_bagRemove measurable_bagRemove

/-! ### Powerbag via `powerAcc` -/

/-- Accumulating function `powerAcc : X × B²X → B²X` (`main.tex:645-646`):
`powerAcc(x, b₀) = b₀ ⊎ B(add_x)(b₀)`. -/
def powerAcc {X : Type u} (p : X × Bag (Bag X)) : Bag (Bag X) :=
  bagUnion (p.2, bagMap (fun b ↦ bagAdd (p.1, b)) p.2)

/-- `powerAcc` is commutative (`main.tex:524-526`, `645-646`). -/
theorem isCommutative_powerAcc {X : Type u} : IsCommutative (powerAcc (X := X)) := by
  rw [isCommutative_iff]
  intro x₁ x₂ b₀
  simp only [powerAcc, bagUnion_eq_add, bagMap_add, ← bagMap_comp]
  have hswap : ((fun b : Bag X ↦ bagAdd (x₁, b)) ∘ fun b : Bag X ↦ bagAdd (x₂, b)) =
      ((fun b : Bag X ↦ bagAdd (x₂, b)) ∘ fun b : Bag X ↦ bagAdd (x₁, b)) := by
    funext b
    simp only [Function.comp_apply, bagAdd_apply]
    exact Bag.cons_swap x₁ x₂ b
  rw [hswap]
  ac_rfl

/-- Joint measurability of `powerAcc : X × B²X → B²X` via `bagStrength` (`main.tex:638-646`). -/
@[fun_prop]
theorem measurable_powerAcc {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] :
    Measurable (powerAcc (X := X)) := by
  have hfun : (fun p : X × Bag (Bag X) ↦ bagMap (fun b ↦ bagAdd (p.1, b)) p.2) =
      fun p ↦ bagMap bagAdd (bagStrength p) := by
    funext ⟨x, b₀⟩
    simp [← bagMap_comp, Function.comp_def]
  have hmap : Measurable (fun p : X × Bag (Bag X) ↦ bagMap (fun b ↦ bagAdd (p.1, b)) p.2) := by
    rw [hfun]
    exact (measurable_bagMap measurable_bagAdd).comp measurable_bagStrength
  exact measurable_bagUnion.comp (measurable_snd.prodMk hmap)

/-- `⟦powerbag⟧ : BX → B²X` defined as `fold_{powerAcc}(⦃∅⦄, b)` (`main.tex:645-647`). -/
def balgPowerbag {X : Type u} (b : Bag X) : Bag (Bag X) :=
  bagFold powerAcc isCommutative_powerAcc (Bag.singleton 0, b)

/-- `balgPowerbag b` agrees with Mathlib's `Multiset.powerset`. -/
theorem toMultiset_balgPowerbag {X : Type u} (b : Bag X) :
    (balgPowerbag b).toMultiset = b.toMultiset.powerset.map Bag.mk := by
  induction b using Bag.induction with
  | empty =>
    simp only [balgPowerbag, bagFold_zero, Bag.toMultiset_singleton, Bag.toMultiset_zero,
      Multiset.powerset_zero, Multiset.map_singleton]
    rfl
  | cons x b ih =>
    simp only [balgPowerbag, bagFold_cons, powerAcc, bagUnion_eq_add, Bag.toMultiset_add,
      Bag.toMultiset_cons, Multiset.powerset_cons, Multiset.map_add] at ih ⊢
    rw [ih]
    congr 1
    rw [toMultiset_bagMap, ih, Multiset.map_map, Multiset.map_map]
    congr 1
    funext s
    apply Bag.ext
    simp [bagAdd_apply]

/-- Measurability of `⟦powerbag⟧ : BX → B²X` (`main.tex:638-647`). -/
@[fun_prop]
theorem measurable_balgPowerbag {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] :
    Measurable (balgPowerbag (X := X)) :=
  (measurable_bagFold isCommutative_powerAcc measurable_powerAcc).comp
    (measurable_const.prodMk measurable_id)

/-! ### Deduplication via `dedupAcc` -/

/-- Accumulating function `dedupAcc : X × BX → BX` (`main.tex:655-657`):
`dedupAcc(x, b) = add(x, filter_{≠ x}(b))`. -/
def dedupAcc {X : Type u} [DecidableEq X] (p : X × Bag X) : Bag X :=
  bagAdd (p.1, balgSelect (fun y ↦ !decide (y = p.1)) p.2)

/-- `dedupAcc` is commutative (`main.tex:524-526`, `655-657`). -/
theorem isCommutative_dedupAcc {X : Type u} [DecidableEq X] :
    IsCommutative (dedupAcc (X := X)) := by
  rw [isCommutative_iff]
  intro x₁ x₂ b
  apply Bag.ext
  simp only [dedupAcc, bagAdd_apply, Bag.toMultiset_cons, toMultiset_balgSelect,
    Multiset.filter_cons, Multiset.filter_filter]
  by_cases h12 : x₁ = x₂
  · subst h12
    simp
  · have h21 : x₂ ≠ x₁ := Ne.symm h12
    simp only [h12, h21, decide_false, Bool.not_false, ↓reduceIte, Multiset.singleton_add]
    rw [Multiset.cons_swap]
    congr 2
    ext y
    by_cases hy1 : y = x₁ <;> by_cases hy2 : y = x₂ <;> simp [hy1, hy2]

/-- Joint measurability of `dedupAcc : X × BX → BX` (`main.tex:655-665`). -/
@[fun_prop]
theorem measurable_dedupAcc {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [DecidableEq X] : Measurable (dedupAcc (X := X)) := by
  have hfilt_eq : (fun p : X × Bag X ↦ balgSelect (fun y ↦ !decide (y = p.1)) p.2) =
      fun p ↦ bagMap Prod.snd
        (balgSelect (fun q : X × X ↦ !decide (q.2 = q.1)) (bagStrength p)) := by
    funext ⟨x, b⟩
    apply Bag.ext
    induction b using Bag.induction with
    | empty =>
      simp
    | cons y b ih =>
      simp only [balgSelect_cons, bagStrength_eq_map, bagMap_cons] at ih ⊢
      by_cases hyx : y = x <;> simp [hyx, ih]
  have hpred : Measurable (fun q : X × X ↦ !decide (q.2 = q.1)) :=
    measurable_from_top.comp (measurable_eq_bool.comp measurable_swap)
  have hfilt : Measurable (fun p : X × Bag X ↦ balgSelect (fun y ↦ !decide (y = p.1)) p.2) := by
    rw [hfilt_eq]
    exact (measurable_bagMap measurable_snd).comp <|
      (measurable_balgSelect hpred).comp measurable_bagStrength
  exact measurable_bagAdd.comp (measurable_fst.prodMk hfilt)

/-- `⟦dedup⟧ : BX → BX` defined as `fold_{dedupAcc}(∅, b)` (`main.tex:655-659`). -/
def balgDedup {X : Type u} [DecidableEq X] (b : Bag X) : Bag X :=
  bagFold dedupAcc isCommutative_dedupAcc (0, b)

/-- `balgDedup b` agrees with `Multiset.dedup`. -/
theorem toMultiset_balgDedup {X : Type u} [DecidableEq X] (b : Bag X) :
    (balgDedup b).toMultiset = b.toMultiset.dedup := by
  induction b using Bag.induction with
  | empty =>
    simp [balgDedup]
  | cons x b ih =>
    simp only [balgDedup, bagFold_cons, dedupAcc, bagAdd_apply, Bag.toMultiset_cons,
      toMultiset_balgSelect] at ih ⊢
    rw [ih]
    by_cases hmem : x ∈ b.toMultiset
    · rw [Multiset.dedup_cons_of_mem hmem]
      have hnodup : b.toMultiset.dedup.Nodup := Multiset.nodup_dedup _
      have hmem' : x ∈ b.toMultiset.dedup := Multiset.mem_dedup.mpr hmem
      have hfilt : b.toMultiset.dedup.filter (fun y ↦ (!decide (y = x)) = true) =
          b.toMultiset.dedup.erase x := by
        ext y
        by_cases hyx : y = x
        · subst hyx
          rw [Multiset.count_filter, Multiset.count_erase_self]
          simp [Multiset.nodup_iff_count_le_one.mp hnodup y]
        · rw [Multiset.count_filter, Multiset.count_erase_of_ne hyx]
          simp [hyx]
      rw [hfilt, Multiset.cons_erase hmem']
    · rw [Multiset.dedup_cons_of_notMem hmem]
      congr 1
      rw [Multiset.filter_eq_self]
      intro y hy
      have hyx : y ≠ x := fun h ↦ hmem (h ▸ Multiset.mem_dedup.mp hy)
      simp [hyx]

/-- Measurability of `⟦dedup⟧ : BX → BX` (`main.tex:650-665`). -/
@[fun_prop]
theorem measurable_balgDedup {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [DecidableEq X] : Measurable (balgDedup (X := X)) :=
  (measurable_bagFold isCommutative_dedupAcc measurable_dedupAcc).comp
    (measurable_const.prodMk measurable_id)

/-! ### Derived BALG Operations (`powerset`, `union`, `intersect`) -/

/-- `⟦powerset⟧ : BX → B²X` defined as `dedup ∘ powerbag` (`main.tex:495-496`). -/
def balgPowerset {X : Type u} [DecidableEq X] (b : Bag X) : Bag (Bag X) :=
  balgDedup (balgPowerbag b)

/-- `⟦union⟧ : BX × BX → BX` defined via `dunion` and `difference` (`main.tex:497-498`):
`b₁ ∪ b₂ = b₁ ⊎ (b₂ \ b₁)`. -/
def balgUnion {X : Type u} [DecidableEq X] (p : Bag X × Bag X) : Bag X :=
  balgDunion (p.1, balgDifference (p.2, p.1))

/-- `⟦intersect⟧ : BX × BX → BX` defined via `difference` (`main.tex:497-498`):
`b₁ ∩ b₂ = b₁ \ (b₁ \ b₂)`. -/
def balgIntersect {X : Type u} [DecidableEq X] (p : Bag X × Bag X) : Bag X :=
  balgDifference (p.1, balgDifference (p.1, p.2))

theorem toMultiset_balgUnion {X : Type u} [DecidableEq X] (b₁ b₂ : Bag X) :
    (balgUnion (b₁, b₂)).toMultiset = b₁.toMultiset ∪ b₂.toMultiset := by
  simp only [balgUnion, balgDunion, bagUnion_eq_add, Bag.toMultiset_add, toMultiset_balgDifference]
  ext x
  simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_union]
  omega

theorem toMultiset_balgIntersect {X : Type u} [DecidableEq X] (b₁ b₂ : Bag X) :
    (balgIntersect (b₁, b₂)).toMultiset = b₁.toMultiset ∩ b₂.toMultiset := by
  simp only [balgIntersect, toMultiset_balgDifference]
  ext x
  simp only [Multiset.count_sub, Multiset.count_inter]
  omega

@[fun_prop]
theorem measurable_balgPowerset {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [DecidableEq X] : Measurable (balgPowerset (X := X)) :=
  measurable_balgDedup.comp measurable_balgPowerbag

@[fun_prop]
theorem measurable_balgUnion {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [DecidableEq X] : Measurable (balgUnion (X := X)) :=
  measurable_balgDunion.comp <|
    measurable_fst.prodMk (measurable_balgDifference.comp measurable_swap)

@[fun_prop]
theorem measurable_balgIntersect {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [DecidableEq X] : Measurable (balgIntersect (X := X)) :=
  measurable_balgDifference.comp (measurable_fst.prodMk measurable_balgDifference)

/-! ### Section 4.2: Grouping and Aggregation -/

/-- Definition 9 (`main.tex:679-702`): The grouping query `⟦group_{p₁, p₂}⟧ : BX → B(Y₁ × BY₂)`
grouping elements of a bag by their `p₁`-key and collecting their `p₂`-values into a sub-bag. -/
def balgGroup {X : Type u} {Y₁ : Type v} {Y₂ : Type w} [DecidableEq Y₁]
    (p₁ : X → Y₁) (p₂ : X → Y₂) (b : Bag X) : Bag (Y₁ × Bag Y₂) :=
  bagMap (fun i ↦ (i, bagMap p₂ (balgSelect (fun x ↦ decide (p₁ x = i)) b)))
    (balgDedup (bagMap p₁ b))

/-- Measurability of `⟦group_{p₁, p₂}⟧` (Section 4.2, `main.tex:707-708`). -/
@[fun_prop]
theorem measurable_balgGroup {X : Type u} {Y₁ : Type v} {Y₂ : Type w}
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y₁] [StandardBorelSpace Y₁] [DecidableEq Y₁]
    [MeasurableSpace Y₂]
    {p₁ : X → Y₁} {p₂ : X → Y₂} (hp₁ : Measurable p₁) (hp₂ : Measurable p₂) :
    Measurable (balgGroup p₁ p₂) := by
  let slice : Bag X × Y₁ → Y₁ × Bag Y₂ :=
    fun q ↦ (q.2, bagMap p₂ (balgSelect (fun x ↦ decide (p₁ x = q.2)) q.1))
  have hslice_eq : slice = fun q : Bag X × Y₁ ↦
      (q.2, bagMap (p₂ ∘ Prod.snd)
        (balgSelect (fun r : Y₁ × X ↦ decide (p₁ r.2 = r.1)) (bagStrength (q.2, q.1)))) := by
    funext ⟨b, i⟩
    simp only [slice, Prod.mk.injEq, true_and]
    apply Bag.ext
    induction b using Bag.induction with
    | empty =>
      simp
    | cons x b ih =>
      simp only [balgSelect_cons, bagStrength_eq_map, bagMap_cons] at ih ⊢
      by_cases hx : p₁ x = i
      · simp only [hx, decide_true, ↓reduceIte, bagMap_cons, Bag.toMultiset_cons,
          Function.comp_apply]
        exact congrArg (p₂ x ::ₘ ·) ih
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih
  have hpred : Measurable (fun r : Y₁ × X ↦ decide (p₁ r.2 = r.1)) :=
    measurable_eq_bool_comp (hp₁.comp measurable_snd) measurable_fst
  have hslice : Measurable slice := by
    rw [hslice_eq]
    refine measurable_snd.prodMk ?_
    exact (measurable_bagMap (hp₂.comp measurable_snd)).comp <|
      (measurable_balgSelect hpred).comp (measurable_bagStrength.comp measurable_swap)
  have hgroup_eq : balgGroup p₁ p₂ =
      fun b ↦ bagMap slice (bagStrength (b, balgDedup (bagMap p₁ b))) := by
    funext b
    simp [balgGroup, slice, ← bagMap_comp, Function.comp_def]
  rw [hgroup_eq]
  exact (measurable_bagMap hslice).comp <|
    measurable_bagStrength.comp <|
      measurable_id.prodMk (measurable_balgDedup.comp (measurable_bagMap hp₁))

/-- Haskell-style grouping `⟦group'⟧ : BX → B²X` partitioning a bag into sub-bags of equal
elements (`main.tex:722-726`). -/
def balgGroup' {X : Type u} [DecidableEq X] (b : Bag X) : Bag (Bag X) :=
  bagMap Prod.snd (balgGroup id id b)

theorem balgGroup'_eq {X : Type u} [DecidableEq X] (b : Bag X) :
    balgGroup' b = bagMap (fun i ↦ balgSelect (fun x ↦ decide (x = i)) b) (balgDedup b) := by
  simp only [balgGroup', balgGroup, ← bagMap_comp, bagMap_id]
  rfl

/-- Measurability of `⟦group'⟧ : BX → B²X` (`main.tex:722-726`). -/
@[fun_prop]
theorem measurable_balgGroup' {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [DecidableEq X] : Measurable (balgGroup' (X := X)) :=
  (measurable_bagMap measurable_snd).comp (measurable_balgGroup measurable_id measurable_id)

/-- Step function for `size` as a fold (`main.tex:715, 733`). -/
private def sizeAcc {X : Type u} (p : X × ℕ) : ℕ :=
  p.2 + 1

private theorem isCommutative_sizeAcc {X : Type u} : IsCommutative (sizeAcc (X := X)) :=
  isCommutative_iff.mpr fun _ _ _ ↦ rfl

/-- Aggregation function `size : BX → ℕ` defined as a fold (`main.tex:715, 733`). -/
def bagSize {X : Type u} (b : Bag X) : ℕ :=
  bagFold sizeAcc isCommutative_sizeAcc (0, b)

@[simp]
theorem bagSize_eq_card {X : Type u} (b : Bag X) : bagSize b = b.card := by
  induction b using Bag.induction with
  | empty => simp [bagSize]
  | cons x b ih =>
    simp only [bagSize, bagFold_cons, sizeAcc, Bag.card_cons] at ih ⊢
    exact congrArg (· + 1) ih

@[fun_prop]
theorem measurable_bagSize {X : Type u} [MeasurableSpace X] : Measurable (bagSize (X := X)) := by
  have h : (bagSize (X := X)) = Bag.card := funext bagSize_eq_card
  rw [h]
  exact Bag.measurable_card

/-- Aggregation function `the : BX → X` (`main.tex:734`): returns the first element of the sorted
tuple `bagSection` for a nonempty bag, and an arbitrary element for the empty bag. -/
noncomputable def bagThe {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (b : Bag X) : X :=
  match hn : b.card with
  | 0 => Classical.arbitrary X
  | n + 1 => bagSection (n + 1) ⟨b, hn⟩ 0

/-- Correctness of `the` (`main.tex:734`): if `b` is nonempty and contains only copies of `x`,
then `bagThe b = x`. -/
theorem bagThe_of_forall_eq {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {b : Bag X} {x : X} (hb : b ≠ 0) (hall : ∀ y ∈ b, y = x) : bagThe b = x := by
  unfold bagThe
  split
  · rename_i hn
    exact absurd (Bag.card_eq_zero.mp hn) hb
  · rename_i n hn
    have hmem : bagSection (n + 1) ⟨b, hn⟩ 0 ∈
        (bagQuotient (n + 1) (bagSection (n + 1) ⟨b, hn⟩)).toBag :=
      mem_bagQuotient (n + 1) (bagSection (n + 1) ⟨b, hn⟩) 0
    rw [congrArg BagN.toBag (bagQuotient_bagSection (n + 1) ⟨b, hn⟩)] at hmem
    exact hall _ hmem

/-- Measurability of `the : BX → X` (`main.tex:734`). -/
@[fun_prop]
theorem measurable_bagThe {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] :
    Measurable (bagThe (X := X)) := by
  let f : ((n : ℕ) × BagN X n) → X := fun p ↦ match p with
    | ⟨0, _⟩ => Classical.arbitrary X
    | ⟨n + 1, bn⟩ => bagSection (n + 1) bn 0
  have hf : Measurable f := by
    refine measurable_from_sigma fun n ↦ ?_
    cases n with
    | zero => exact measurable_const
    | succ n => exact (measurable_pi_apply 0).comp (measurable_bagSection (n + 1))
  have hsigma : ∀ (b : Bag X) {k : ℕ} (hk : b.card = k),
      (⟨b.card, ⟨b, rfl⟩⟩ : (m : ℕ) × BagN X m) = ⟨k, ⟨b, hk⟩⟩ := by
    intro b k hk
    cases hk
    rfl
  have hcomp : bagThe (X := X) = f ∘ bagEquivSigmaBagN X := by
    funext b
    rw [Function.comp_apply, bagEquivSigmaBagN_apply]
    unfold bagThe
    split
    · rename_i hn
      rw [hsigma b hn]
    · rename_i n hn
      rw [hsigma b hn]
  rw [hcomp]
  exact hf.comp (bagEquivSigmaBagN X).measurable

/-! ### Full Nested BALG Query Language and Theorem 4 -/

/-- Well-typed nested BALG query expressions between standard Borel schemas (including all ten
minimal BALG primitives, derived operations, composition, tupling, and grouping; Section 4). -/
inductive BalgQuery : StdBorel.{u} → StdBorel.{u} → Type (u + 1)
  | id (X : StdBorel.{u}) : BalgQuery X X
  | comp {X Y Z : StdBorel.{u}} : BalgQuery Y Z → BalgQuery X Y → BalgQuery X Z
  | pair {A X Y : StdBorel.{u}} : BalgQuery A X → BalgQuery A Y → BalgQuery A (X.prod Y)
  | fst (X Y : StdBorel.{u}) : BalgQuery (X.prod Y) X
  | snd (X Y : StdBorel.{u}) : BalgQuery (X.prod Y) Y
  | singleton (X : StdBorel.{u}) : BalgQuery X X.bag
  | flatten (X : StdBorel.{u}) : BalgQuery X.bag.bag X.bag
  | map {X Y : StdBorel.{u}} : (X ⟶ Y) → BalgQuery X.bag Y.bag
  | mapQuery {X Y : StdBorel.{u}} : BalgQuery X Y → BalgQuery X.bag Y.bag
  | product (X Y : StdBorel.{u}) : BalgQuery (X.bag.prod Y.bag) (X.prod Y).bag
  | project {n k : ℕ} (X : Fin n → StdBorel.{u}) (ι : Fin k → Fin n) :
      BalgQuery (StdBorel.finPi X).bag (StdBorel.finPi (X ∘ ι)).bag
  | select {X : StdBorel.{u}} (ψ : X ⟶ StdBorel.bool.{u}) : BalgQuery X.bag X.bag
  | dunion (X : StdBorel.{u}) : BalgQuery (X.bag.prod X.bag) X.bag
  | difference (X : StdBorel.{u}) : BalgQuery (X.bag.prod X.bag) X.bag
  | powerbag (X : StdBorel.{u}) : BalgQuery X.bag X.bag.bag
  | dedup (X : StdBorel.{u}) : BalgQuery X.bag X.bag
  | group {X Y₁ Y₂ : StdBorel.{u}} (p₁ : X ⟶ Y₁) (p₂ : X ⟶ Y₂) :
      BalgQuery X.bag (Y₁.prod Y₂.bag).bag

/-- Denotational semantics `⟦q⟧ : X → Y` of a nested BALG query `q : BalgQuery X Y`
(Section 4.1–4.2). -/
noncomputable def BalgQuery.denote {X Y : StdBorel.{u}} : BalgQuery X Y → (X → Y)
  | .id _ => _root_.id
  | .comp q₂ q₁ => q₂.denote ∘ q₁.denote
  | .pair q₁ q₂ => fun a ↦ (q₁.denote a, q₂.denote a)
  | .fst _ _ => Prod.fst
  | .snd _ _ => Prod.snd
  | .singleton _ => balgSingleton
  | .flatten _ => balgFlatten
  | .map f => balgMap f
  | .mapQuery q => balgMap q.denote
  | .product _ _ => balgProduct
  | .project _ ι => balgProject ι
  | .select ψ => balgSelect (fun x ↦ (ψ x).down)
  | .dunion _ => balgDunion
  | .difference _ => by classical exact balgDifference
  | .powerbag _ => balgPowerbag
  | .dedup _ => by classical exact balgDedup
  | .group p₁ p₂ => by classical exact balgGroup p₁ p₂

/-- Theorem 4 (`main.tex:666-668`, ): Every BALG query (at arbitrary bag nesting
depth, including grouping) yields a measurable function on bags. -/
@[fun_prop]
theorem measurable_balgQuery {X Y : StdBorel.{u}} (q : BalgQuery X Y) :
    Measurable q.denote := by
  induction q with
  | id _ => exact measurable_id
  | comp _ _ ih₂ ih₁ => exact ih₂.comp ih₁
  | pair _ _ ih₁ ih₂ => exact ih₁.prodMk ih₂
  | fst _ _ => exact measurable_fst
  | snd _ _ => exact measurable_snd
  | singleton _ => exact measurable_balgSingleton
  | flatten _ => exact measurable_balgFlatten
  | map f => exact measurable_balgMap f.measurable_toFun
  | mapQuery _ ih => exact measurable_balgMap ih
  | product _ _ => exact measurable_balgProduct
  | project _ ι => exact measurable_balgProject ι
  | select ψ =>
    refine measurable_balgSelect ?_
    exact measurable_from_top.comp ψ.measurable_toFun
  | dunion _ => exact measurable_balgDunion
  | difference _ =>
    classical
    exact measurable_balgDifference
  | powerbag _ => exact measurable_balgPowerbag
  | dedup _ =>
    classical
    exact measurable_balgDedup
  | group p₁ p₂ =>
    classical
    exact measurable_balgGroup p₁.measurable_toFun p₂.measurable_toFun

/-- Every BALG query induces a morphism in `StdBorel`. -/
noncomputable def BalgQuery.toHom {X Y : StdBorel.{u}} (q : BalgQuery X Y) : X ⟶ Y :=
  ⟨q.denote, measurable_balgQuery q⟩

/-! ### Concrete Paper Examples from Section 4 -/

/-- Paper example (`main.tex:596`): `⟦difference⟧(⦃1, 1, 2⦄, ⦃1, 2, 3⦄) = ⦃1⦄`. -/
theorem example_balgDifference :
    balgDifference (⟨({1, 1, 2} : Multiset ℕ)⟩, ⟨({1, 2, 3} : Multiset ℕ)⟩) =
      ⟨({1} : Multiset ℕ)⟩ := by
  apply Bag.ext
  rw [toMultiset_balgDifference]
  decide

/-- Paper example (`main.tex:636-637`):
`⟦powerbag⟧(⦃1, 1⦄) = ⦃∅, ⦃1⦄, ⦃1⦄, ⦃1, 1⦄⦄`. -/
theorem example_balgPowerbag :
    balgPowerbag ⟨({1, 1} : Multiset ℕ)⟩ =
      ⟨({(0 : Bag ℕ), Bag.singleton 1, Bag.singleton 1, ⟨({1, 1} : Multiset ℕ)⟩} :
        Multiset (Bag ℕ))⟩ := by
  apply Bag.ext
  rw [toMultiset_balgPowerbag]
  have h0 : (0 : Bag ℕ) = ⟨0⟩ := Bag.ext Bag.toMultiset_zero
  have h1 : Bag.singleton (1 : ℕ) = ⟨{1}⟩ := Bag.ext (Bag.toMultiset_singleton 1)
  rw [h0, h1]
  simp only [Multiset.insert_eq_cons, Multiset.powerset_cons, Multiset.map_add]
  ac_rfl

/-- Actor-movie count query (`main.tex:710-716`): maps a table `B(Actor × Movie)` to a bag
`B(Actor × ℕ)` recording how many movies each actor appeared in. -/
def actorMovieCount {Actor Movie : Type u} [DecidableEq Actor]
    (b : Bag (Actor × Movie)) : Bag (Actor × ℕ) :=
  balgMap (fun p : Actor × Bag Movie ↦ (p.1, bagSize p.2)) (balgGroup Prod.fst Prod.snd b)

/-- Measurability of the actor-movie count query (`main.tex:710-716`). -/
@[fun_prop]
theorem measurable_actorMovieCount {Actor Movie : Type u}
    [MeasurableSpace Actor] [StandardBorelSpace Actor] [DecidableEq Actor]
    [MeasurableSpace Movie] [StandardBorelSpace Movie] :
    Measurable (actorMovieCount (Actor := Actor) (Movie := Movie)) :=
  (measurable_balgMap (measurable_fst.prodMk (measurable_bagSize.comp measurable_snd))).comp
    (measurable_balgGroup measurable_fst measurable_snd)

/-- Equivalent `group by` / `the` / `size` version of the actor-movie count query
(`main.tex:727-735`). -/
noncomputable def actorMovieCountByGroup' {Actor Movie : Type u}
    [MeasurableSpace Actor] [StandardBorelSpace Actor] [Nonempty Actor] [DecidableEq Actor]
    (b : Bag (Actor × Movie)) : Bag (Actor × ℕ) :=
  balgMap
    (fun g : Bag (Actor × Movie) ↦ (bagThe (balgMap Prod.fst g), bagSize (balgMap Prod.snd g)))
    (balgMap Prod.snd (balgGroup Prod.fst id b))

@[fun_prop]
theorem measurable_actorMovieCountByGroup' {Actor Movie : Type u}
    [MeasurableSpace Actor] [StandardBorelSpace Actor] [Nonempty Actor] [DecidableEq Actor]
    [MeasurableSpace Movie] [StandardBorelSpace Movie] :
    Measurable (actorMovieCountByGroup' (Actor := Actor) (Movie := Movie)) := by
  refine (measurable_balgMap ?_).comp ?_
  · exact (measurable_bagThe.comp (measurable_bagMap measurable_fst)).prodMk
      (measurable_bagSize.comp (measurable_bagMap measurable_snd))
  · exact (measurable_bagMap measurable_snd).comp
      (measurable_balgGroup measurable_fst measurable_id)

end Papers.arxiv_2112_14048
