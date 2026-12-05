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

public import Papers.arxiv_2112_14048.Bag

import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold

/-!
# The Free Commutative Monoid of Bags and the Strong Bag Monad

Formalization of Sections 3.2 and 3.3 of Swaraj Dash and Sam Staton,
*Monads for Measurable Queries in Probabilistic Databases* (`arXiv:2112.14048`):
measurability of single-element insertion `add` (Proposition 2), the free measurable commutative
monoid structure `(BX, ⊎, ∅)` (Theorem 2), and the strong monad `(B, η, μ)` on the category of
standard Borel spaces (Theorem 3).

## Main definitions

* `Papers.arxiv_2112_14048.bagAdd`: single-element insertion `add : X × BX → BX`.
* `Papers.arxiv_2112_14048.bagUnion`: bag disjoint union `⊎ : BX × BX → BX` defined via
  `bagFold bagAdd`.
* `Papers.arxiv_2112_14048.bagLift`: the unique measurable commutative monoid homomorphism
  `f* : BX →+ Y` induced by a measurable map `f : X → Y` (Theorem 2).
* `Papers.arxiv_2112_14048.bagUnit`, `Papers.arxiv_2112_14048.bagBind`,
  `Papers.arxiv_2112_14048.bagJoin`, `Papers.arxiv_2112_14048.bagMap`,
  `Papers.arxiv_2112_14048.bagStrength`: the bag monad operations and tensorial strength.
* `Papers.arxiv_2112_14048.bagMonad`: `(B, η, μ)` as a `StrongMonad` on `StdBorel` (Theorem 3,
  ).

## Main results

* `measurable_bagAdd`: Proposition 2 (`add : X × BX → BX` is measurable).
* `bag_free_comm_monoid`: Theorem 2 (`(BX, ⊎, ∅)` is a free commutative
  monoid on standard Borel spaces).
* `bagMonad`: Theorem 3 (`(B, η, μ)` is a strong monad on `StdBorel`).
-/

public section

open CategoryTheory MeasureTheory Set

namespace Papers.arxiv_2112_14048

universe u v

/-! ### Section 3.2: Insertion `add`, Disjoint Union `⊎`, and Free Commutative Monoid -/

/-- Single-element bag insertion `add : X × BX → BX` (`main.tex:375-380`). -/
def bagAdd {X : Type u} (p : X × Bag X) : Bag X :=
  Bag.cons p.1 p.2

@[simp]
theorem bagAdd_apply {X : Type u} (x : X) (b : Bag X) :
    bagAdd (x, b) = Bag.cons x b := by
  rfl

/-- `add : X × BX → BX` is commutative (`main.tex:377`). -/
theorem isCommutative_bagAdd {X : Type u} : IsCommutative (bagAdd (X := X)) :=
  isCommutative_iff.mpr fun x₁ x₂ b ↦ Bag.cons_swap x₁ x₂ b

/-- Preimage of `A_0^U` under `add` is `Uᶜ × A_0^U` (Proposition 2 proof, `main.tex:392-395`). -/
theorem preimage_bagAdd_genSet_zero {X : Type u} (U : Set X) :
    bagAdd ⁻¹' Bag.genSet U 0 = Uᶜ ×ˢ Bag.genSet U 0 := by
  ext ⟨x, b⟩
  simp only [mem_preimage, Bag.mem_genSet, bagAdd_apply, Bag.countIn_cons, mem_prod, mem_compl_iff]
  classical
  split_ifs with hx <;> simp [hx]

/-- Preimage of `A_{k+1}^U` under `add` is `(Uᶜ × A_{k+1}^U) ∪ (U × A_k^U)`
(Proposition 2 proof, `main.tex:396-404`). -/
theorem preimage_bagAdd_genSet_succ {X : Type u} (U : Set X) (k : ℕ) :
    bagAdd ⁻¹' Bag.genSet U (k + 1) =
      (Uᶜ ×ˢ Bag.genSet U (k + 1)) ∪ (U ×ˢ Bag.genSet U k) := by
  ext ⟨x, b⟩
  simp only [mem_preimage, Bag.mem_genSet, bagAdd_apply, Bag.countIn_cons, mem_union, mem_prod,
    mem_compl_iff]
  classical
  split_ifs with hx <;> simp [hx]

/-- Proposition 2 (`main.tex:382-405`, ): `add : X × BX → BX` is measurable
for every measurable space `X`. -/
@[fun_prop]
theorem measurable_bagAdd {X : Type u} [MeasurableSpace X] :
    Measurable (bagAdd (X := X)) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, k, rfl⟩
  cases k with
  | zero =>
    rw [preimage_bagAdd_genSet_zero]
    exact hU.compl.prod (Bag.measurableSet_genSet hU 0)
  | succ k =>
    rw [preimage_bagAdd_genSet_succ]
    exact (hU.compl.prod (Bag.measurableSet_genSet hU (k + 1))).union
      (hU.prod (Bag.measurableSet_genSet hU k))

/-- Disjoint union of bags `⊎ : BX × BX → BX` defined as `fold_add` (`main.tex:411-414`). -/
def bagUnion {X : Type u} (p : Bag X × Bag X) : Bag X :=
  bagFold bagAdd isCommutative_bagAdd p

/-- `bagUnion (b₁, b₂)` equals multiset addition `b₁ + b₂`. -/
@[simp]
theorem bagUnion_eq_add {X : Type u} (b₁ b₂ : Bag X) :
    bagUnion (b₁, b₂) = b₁ + b₂ := by
  induction b₂ using Bag.induction with
  | empty =>
    simp [bagUnion]
  | cons x b₂ ih =>
    simp only [bagUnion, bagFold_cons, bagAdd_apply] at ih ⊢
    rw [ih, Bag.cons_eq_singleton_add, Bag.cons_eq_singleton_add, add_left_comm]

/-- Disjoint union `⊎ : BX × BX → BX` is measurable (Section 3.2, `main.tex:407-414`). -/
@[fun_prop]
theorem measurable_bagUnion {X : Type u} [MeasurableSpace X] :
    Measurable (bagUnion (X := X)) := by
  rw [Bag.measurable_iff]
  intro U hU
  have hfun : (fun p : Bag X × Bag X ↦ Bag.countIn U (bagUnion p)) =
      fun p ↦ Bag.countIn U p.1 + Bag.countIn U p.2 :=
    funext fun ⟨b₁, b₂⟩ ↦ by rw [bagUnion_eq_add, Bag.countIn_add]
  rw [hfun]
  exact ((Bag.measurable_countIn hU).comp measurable_fst).add
    ((Bag.measurable_countIn hU).comp measurable_snd)

instance instMeasurableAdd₂Bag {X : Type u} [MeasurableSpace X] : MeasurableAdd₂ (Bag X) := by
  refine ⟨?_⟩
  have h : (fun p : Bag X × Bag X ↦ p.1 + p.2) = bagUnion :=
    funext fun ⟨b₁, b₂⟩ ↦ (bagUnion_eq_add b₁ b₂).symm
  rw [h]
  exact measurable_bagUnion

/-- `bagUnion` is commutative as an accumulating function `BX × BX → BX`. -/
theorem isCommutative_bagUnion {X : Type u} : IsCommutative (bagUnion (X := X)) := by
  rw [isCommutative_iff]
  intro b₁ b₂ b₃
  simp only [bagUnion_eq_add]
  ac_rfl

/-- Accumulator `monAcc : X × Y → Y` used in Theorem 2 (`main.tex:423-424`). -/
def monAcc {X : Type u} {Y : Type v} [AddCommMonoid Y] (f : X → Y) (p : X × Y) : Y :=
  f p.1 + p.2

/-- `monAcc f` is commutative for any commutative monoid `Y`. -/
theorem isCommutative_monAcc {X : Type u} {Y : Type v} [AddCommMonoid Y] (f : X → Y) :
    IsCommutative (monAcc f) := by
  rw [isCommutative_iff]
  intro x₁ x₂ y
  simp only [monAcc]
  ac_rfl

@[fun_prop]
theorem measurable_monAcc {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    [AddCommMonoid Y] [MeasurableAdd₂ Y] {f : X → Y} (hf : Measurable f) :
    Measurable (monAcc f) :=
  (hf.comp measurable_fst).add measurable_snd

/-- Induced commutative monoid homomorphism `f* : BX →+ Y` defined via `fold_{monAcc}`
(Theorem 2 proof, `main.tex:422-425`). -/
def bagLift {X : Type u} {Y : Type v} [AddCommMonoid Y] (f : X → Y) : Bag X →+ Y where
  toFun b := bagFold (monAcc f) (isCommutative_monAcc f) (0, b)
  map_zero' := bagFold_zero (monAcc f) (isCommutative_monAcc f) 0
  map_add' b₁ b₂ := by
    induction b₁ using Bag.induction with
    | empty =>
      simp
    | cons x b₁ ih =>
      have hcons : Bag.cons x b₁ + b₂ = Bag.cons x (b₁ + b₂) := by
        rw [Bag.cons_eq_singleton_add, Bag.cons_eq_singleton_add, add_assoc]
      rw [hcons, bagFold_cons, bagFold_cons, ih]
      simp [monAcc, add_assoc]

@[simp]
theorem bagLift_singleton {X : Type u} {Y : Type v} [AddCommMonoid Y] (f : X → Y) (x : X) :
    bagLift f (Bag.singleton x) = f x := by
  simp [bagLift, monAcc]

@[simp]
theorem bagLift_cons {X : Type u} {Y : Type v} [AddCommMonoid Y] (f : X → Y)
    (x : X) (b : Bag X) :
    bagLift f (Bag.cons x b) = f x + bagLift f b := by
  change bagFold (monAcc f) (isCommutative_monAcc f) (0, Bag.cons x b) =
    f x + bagFold (monAcc f) (isCommutative_monAcc f) (0, b)
  rw [bagFold_cons]
  rfl

/-- Measurability of `f* : BX →+ Y` when `X` is standard Borel and `(Y, +, 0)` is a measurable
commutative monoid (Theorem 2 proof, `main.tex:422-425`). -/
@[fun_prop]
theorem measurable_bagLift {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [AddCommMonoid Y] [MeasurableAdd₂ Y]
    {f : X → Y} (hf : Measurable f) : Measurable (bagLift f) := by
  change Measurable (fun b : Bag X ↦ bagFold (monAcc f) (isCommutative_monAcc f) (0, b))
  exact (measurable_bagFold (isCommutative_monAcc f) (measurable_monAcc hf)).comp
    (measurable_const.prodMk measurable_id)

/-- Uniqueness of the commutative monoid homomorphism extending `f : X → Y` to `BX`. -/
theorem bagLift_unique {X : Type u} {Y : Type v} [AddCommMonoid Y] (f : X → Y)
    (g : Bag X →+ Y) (hg : ∀ x : X, g (Bag.singleton x) = f x) : g = bagLift f := by
  ext b
  induction b using Bag.induction with
  | empty =>
    simp
  | cons x b ih =>
    rw [Bag.cons_eq_singleton_add, map_add, hg x, ih, ← Bag.cons_eq_singleton_add, bagLift_cons]

/-- Theorem 2 (`main.tex:416-426`, ): For any standard Borel space `X`,
`(BX, ⊎, ∅)` is a free measurable commutative monoid: for every measurable commutative monoid
`(Y, +, 0)` and measurable map `f : X → Y`, there exists a unique measurable commutative monoid
homomorphism `φ : BX →+ Y` such that `φ(⦃x⦄) = f(x)` for all `x ∈ X`. -/
theorem bag_free_comm_monoid {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [AddCommMonoid Y] [MeasurableAdd₂ Y]
    {f : X → Y} (hf : Measurable f) :
    ∃! φ : { g : Bag X →+ Y // Measurable g }, ∀ x : X, φ.1 (Bag.singleton x) = f x := by
  refine ⟨⟨bagLift f, measurable_bagLift hf⟩, bagLift_singleton f, ?_⟩
  rintro ⟨g, _⟩ hg
  exact Subtype.ext (bagLift_unique f g hg)

/-! ### Section 3.3: The Bag Monad `(B, η, μ)` -/

/-- Unit `η : X → BX` of the bag monad, mapping `x` to the singleton bag `⦃x⦄`
(`main.tex:442-445`). -/
def bagUnit {X : Type u} (x : X) : Bag X :=
  Bag.singleton x

@[simp]
theorem bagUnit_eq_singleton {X : Type u} (x : X) : bagUnit x = Bag.singleton x := by
  rfl

/-- Preimage of `A_k^U` under `η` (`main.tex:444-445`): `Uᶜ` if `k = 0`, `U` if `k = 1`, `∅`
otherwise. -/
theorem preimage_bagUnit_genSet {X : Type u} (U : Set X) (k : ℕ) :
    bagUnit ⁻¹' Bag.genSet U k =
      match k with
      | 0 => Uᶜ
      | 1 => U
      | _ + 2 => ∅ := by
  ext x
  simp only [mem_preimage, Bag.mem_genSet, bagUnit_eq_singleton, ← Bag.cons_zero, Bag.countIn_cons,
    Bag.countIn_zero, zero_add]
  classical
  cases k with
  | zero =>
    split_ifs with hx <;> simp [hx]
  | succ k =>
    cases k with
    | zero =>
      split_ifs with hx <;> simp [hx]
    | succ k =>
      split_ifs with hx <;> simp

/-- Measurability of the bag monad unit `η : X → BX` (`main.tex:444-445`). -/
@[fun_prop]
theorem measurable_bagUnit {X : Type u} [MeasurableSpace X] :
    Measurable (bagUnit (X := X)) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, k, rfl⟩
  rw [preimage_bagUnit_genSet]
  cases k with
  | zero => exact hU.compl
  | succ k =>
    cases k with
    | zero => exact hU
    | succ _ => exact MeasurableSet.empty

/-- Functorial action `B(f) : BX → BY` of the bag functor on a function `f : X → Y`. -/
def bagMap {X : Type u} {Y : Type v} (f : X → Y) (b : Bag X) : Bag Y :=
  ⟨b.toMultiset.map f⟩

@[simp]
theorem toMultiset_bagMap {X : Type u} {Y : Type v} (f : X → Y) (b : Bag X) :
    (bagMap f b).toMultiset = b.toMultiset.map f := by
  rfl

@[simp]
theorem bagMap_zero {X : Type u} {Y : Type v} (f : X → Y) : bagMap f 0 = 0 := by
  apply Bag.ext
  simp

@[simp]
theorem bagMap_cons {X : Type u} {Y : Type v} (f : X → Y) (x : X) (b : Bag X) :
    bagMap f (Bag.cons x b) = Bag.cons (f x) (bagMap f b) := by
  apply Bag.ext
  simp

@[simp]
theorem bagMap_singleton {X : Type u} {Y : Type v} (f : X → Y) (x : X) :
    bagMap f (Bag.singleton x) = Bag.singleton (f x) := by
  apply Bag.ext
  simp

@[simp]
theorem bagMap_add {X : Type u} {Y : Type v} (f : X → Y) (b₁ b₂ : Bag X) :
    bagMap f (b₁ + b₂) = bagMap f b₁ + bagMap f b₂ := by
  apply Bag.ext
  simp

@[simp]
theorem bagMap_id {X : Type u} (b : Bag X) : bagMap id b = b := by
  apply Bag.ext
  simp

theorem bagMap_comp {X : Type u} {Y : Type v} {Z : Type*} (g : Y → Z) (f : X → Y) (b : Bag X) :
    bagMap (g ∘ f) b = bagMap g (bagMap f b) := by
  apply Bag.ext
  simp [Multiset.map_map]

theorem countIn_bagMap {X : Type u} {Y : Type v} (f : X → Y) (U : Set Y) (b : Bag X) :
    Bag.countIn U (bagMap f b) = Bag.countIn (f ⁻¹' U) b := by
  classical
  induction b using Bag.induction with
  | empty =>
    simp
  | cons x b ih =>
    simp [Bag.countIn_cons, ih]

/-- Measurability of `B(f) : BX → BY` for any measurable `f : X → Y`. -/
@[fun_prop]
theorem measurable_bagMap {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) : Measurable (bagMap f) := by
  rw [Bag.measurable_iff]
  intro U hU
  have hfun : (fun b : Bag X ↦ Bag.countIn U (bagMap f b)) = Bag.countIn (f ⁻¹' U) :=
    funext (countIn_bagMap f U)
  rw [hfun]
  exact Bag.measurable_countIn (hf hU)

/-- Kleisli bind `f =<<< : BX → BY` defined via `fold` of `(x, b) ↦ f x ⊎ b`
(`main.tex:446-451`). -/
def bagBind {X : Type u} {Y : Type v} (f : X → Bag Y) (b : Bag X) : Bag Y :=
  bagLift f b

@[simp]
theorem bagBind_zero {X : Type u} {Y : Type v} (f : X → Bag Y) : bagBind f 0 = 0 := by
  exact map_zero (bagLift f)

@[simp]
theorem bagBind_cons {X : Type u} {Y : Type v} (f : X → Bag Y) (x : X) (b : Bag X) :
    bagBind f (Bag.cons x b) = f x + bagBind f b := by
  exact bagLift_cons f x b

@[simp]
theorem bagBind_singleton {X : Type u} {Y : Type v} (f : X → Bag Y) (x : X) :
    bagBind f (Bag.singleton x) = f x := by
  exact bagLift_singleton f x

@[simp]
theorem bagBind_add {X : Type u} {Y : Type v} (f : X → Bag Y) (b₁ b₂ : Bag X) :
    bagBind f (b₁ + b₂) = bagBind f b₁ + bagBind f b₂ := by
  exact map_add (bagLift f) b₁ b₂

/-- `bagBind f` agrees with `Multiset.bind`. -/
theorem toMultiset_bagBind {X : Type u} {Y : Type v} (f : X → Bag Y) (b : Bag X) :
    (bagBind f b).toMultiset = b.toMultiset.bind (fun x ↦ (f x).toMultiset) := by
  induction b using Bag.induction with
  | empty => simp
  | cons x b ih =>
    simp [ih]

/-- Measurability of `bagBind f : BX → BY` when `X` is standard Borel and `f` is measurable
(`main.tex:449-451`). -/
@[fun_prop]
theorem measurable_bagBind {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] {f : X → Bag Y} (hf : Measurable f) : Measurable (bagBind f) := by
  exact measurable_bagLift hf

/-- Monad multiplication `μ : B(BX) → BX` defined by folding `⊎` with initial bag `∅`
(`main.tex:452-454`). -/
def bagJoin {X : Type u} (bb : Bag (Bag X)) : Bag X :=
  bagFold bagUnion isCommutative_bagUnion (0, bb)

theorem bagJoin_eq_bagBind_id {X : Type u} (bb : Bag (Bag X)) :
    bagJoin bb = bagBind id bb := by
  induction bb using Bag.induction with
  | empty =>
    simp [bagJoin]
  | cons b bb ih =>
    simp only [bagJoin, bagFold_cons, bagUnion_eq_add, bagBind_cons, id_eq] at ih ⊢
    rw [ih]

@[simp]
theorem bagJoin_zero {X : Type u} : bagJoin (0 : Bag (Bag X)) = 0 := by
  simp [bagJoin]

@[simp]
theorem bagJoin_cons {X : Type u} (b : Bag X) (bb : Bag (Bag X)) :
    bagJoin (Bag.cons b bb) = b + bagJoin bb := by
  rw [bagJoin_eq_bagBind_id, bagBind_cons, id_eq, ← bagJoin_eq_bagBind_id]

@[simp]
theorem bagJoin_singleton {X : Type u} (b : Bag X) :
    bagJoin (Bag.singleton b) = b := by
  simp [bagJoin_eq_bagBind_id]

@[simp]
theorem bagJoin_add {X : Type u} (bb₁ bb₂ : Bag (Bag X)) :
    bagJoin (bb₁ + bb₂) = bagJoin bb₁ + bagJoin bb₂ := by
  simp [bagJoin_eq_bagBind_id]

/-- Measurability of monad multiplication `μ : B(BX) → BX` (`main.tex:452-454`). -/
@[fun_prop]
theorem measurable_bagJoin {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] :
    Measurable (bagJoin (X := X)) := by
  exact (measurable_bagFold isCommutative_bagUnion measurable_bagUnion).comp
    (measurable_const.prodMk measurable_id)

/-- Relation `f =<<< b = μ(B(f)(b))` between Kleisli bind and monad multiplication. -/
theorem bagBind_eq_bagJoin_bagMap {X : Type u} {Y : Type v} (f : X → Bag Y) (b : Bag X) :
    bagBind f b = bagJoin (bagMap f b) := by
  induction b using Bag.induction with
  | empty => simp
  | cons x b ih =>
    simp [ih]

theorem bagJoin_bagMap_bagUnit {X : Type u} (b : Bag X) :
    bagJoin (bagMap bagUnit b) = b := by
  induction b using Bag.induction with
  | empty => simp
  | cons x b ih =>
    simp [Bag.cons_eq_singleton_add, ih]

theorem bagJoin_bagMap_bagJoin {X : Type u} (bbb : Bag (Bag (Bag X))) :
    bagJoin (bagMap bagJoin bbb) = bagJoin (bagJoin bbb) := by
  induction bbb using Bag.induction with
  | empty => simp
  | cons bb bbb ih =>
    simp [ih]

theorem bagMap_bagJoin {X : Type u} {Y : Type v} (f : X → Y) (bb : Bag (Bag X)) :
    bagMap f (bagJoin bb) = bagJoin (bagMap (bagMap f) bb) := by
  induction bb using Bag.induction with
  | empty => simp
  | cons b bb ih =>
    simp [ih]

/-- Accumulating step `Y × (B(X × Y) × X) → B(X × Y) × X` used to define the tensorial strength
of `B` via `fold` (`main.tex:455-458`). -/
def bagStrengthAcc {X : Type u} {Y : Type v} (p : Y × (Bag (X × Y) × X)) : Bag (X × Y) × X :=
  (bagAdd ((p.2.2, p.1), p.2.1), p.2.2)

theorem isCommutative_bagStrengthAcc {X : Type u} {Y : Type v} :
    IsCommutative (bagStrengthAcc (X := X) (Y := Y)) := by
  rw [isCommutative_iff]
  intro y₁ y₂ ⟨b, x⟩
  simp only [bagStrengthAcc, bagAdd_apply, Prod.mk.injEq, and_true]
  exact Bag.cons_swap (x, y₁) (x, y₂) b

@[fun_prop]
theorem measurable_bagStrengthAcc {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] :
    Measurable (bagStrengthAcc (X := X) (Y := Y)) := by
  have hx : Measurable (fun p : Y × (Bag (X × Y) × X) ↦ p.2.2) :=
    measurable_snd.comp measurable_snd
  have hb : Measurable (fun p : Y × (Bag (X × Y) × X) ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  exact (measurable_bagAdd.comp ((hx.prodMk measurable_fst).prodMk hb)).prodMk hx

/-- Tensorial strength `X × BY → B(X × Y)` defined via `bagFold` of `bagStrengthAcc`
(`main.tex:455-458`). -/
def bagStrength {X : Type u} {Y : Type v} (p : X × Bag Y) : Bag (X × Y) :=
  (bagFold bagStrengthAcc isCommutative_bagStrengthAcc ((0, p.1), p.2)).1

private theorem bagFold_bagStrengthAcc {X : Type u} {Y : Type v} (x : X) (b : Bag Y) :
    bagFold bagStrengthAcc isCommutative_bagStrengthAcc ((0, x), b) =
      (bagMap (Prod.mk x) b, x) := by
  induction b using Bag.induction with
  | empty =>
    simp
  | cons y b ih =>
    simp [bagFold_cons, ih, bagStrengthAcc]

/-- Pointwise formula for the bag strength: `bagStrength (x, b) = B(y ↦ (x, y))(b)`. -/
@[simp]
theorem bagStrength_eq_map {X : Type u} {Y : Type v} (x : X) (b : Bag Y) :
    bagStrength (x, b) = bagMap (Prod.mk x) b := by
  simp [bagStrength, bagFold_bagStrengthAcc]

/-- Measurability of the bag tensorial strength `X × BY → B(X × Y)` (`main.tex:455-458`). -/
@[fun_prop]
theorem measurable_bagStrength {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] : Measurable (bagStrength (X := X) (Y := Y)) := by
  exact measurable_fst.comp <|
    (measurable_bagFold isCommutative_bagStrengthAcc measurable_bagStrengthAcc).comp <|
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd

/-- Theorem 3 (`main.tex:462-464`, ): `(B, η, μ)` is a strong monad on
the category `StdBorel` of standard Borel spaces. -/
@[expose]
def bagMonad : StrongMonad.{u} where
  obj X := X.bag
  map f := ⟨bagMap f, measurable_bagMap f.measurable_toFun⟩
  map_id X := StdBorel.Hom.ext (funext bagMap_id)
  map_comp f g := StdBorel.Hom.ext (funext fun b ↦ bagMap_comp g f b)
  η :=
    { app := fun X ↦ ⟨bagUnit, measurable_bagUnit⟩
      naturality := fun _ _ f ↦ StdBorel.Hom.ext (funext fun x ↦ by
        change bagUnit (f x) = bagMap f (bagUnit x)
        simp) }
  μ :=
    { app := fun X ↦ ⟨bagJoin, measurable_bagJoin⟩
      naturality := fun _ _ f ↦ StdBorel.Hom.ext (funext fun bb ↦ (bagMap_bagJoin f bb).symm) }
  assoc X := StdBorel.Hom.ext (funext fun bbb ↦ bagJoin_bagMap_bagJoin bbb)
  left_unit X := StdBorel.Hom.ext (funext fun b ↦ by
    change bagJoin (bagUnit b) = b
    rw [bagUnit_eq_singleton, bagJoin_singleton])
  right_unit X := StdBorel.Hom.ext (funext fun b ↦ bagJoin_bagMap_bagUnit b)
  strength X Y := ⟨bagStrength, measurable_bagStrength⟩
  strength_naturality f g := by
    apply StdBorel.hom_ext
    intro ⟨x, b⟩
    rw [StdBorel.comp_apply, StdBorel.comp_apply, StdBorel.prodMap_apply]
    change bagMap (StdBorel.prodMap f g) (bagStrength (x, b)) = bagStrength (f x, bagMap g b)
    simp only [bagStrength_eq_map, ← bagMap_comp]
    congr 1
    funext y
    exact StdBorel.prodMap_apply f g (x, y)
  strength_left_unitor X := by
    apply StdBorel.hom_ext
    intro ⟨u, b⟩
    rw [StdBorel.comp_apply, StdBorel.snd_apply]
    change bagMap (StdBorel.unit.snd X) (bagStrength (u, b)) = b
    simp only [bagStrength_eq_map, ← bagMap_comp]
    have hcomp : (⇑(StdBorel.unit.snd X) ∘ Prod.mk u) = id := by
      funext y
      exact StdBorel.snd_apply StdBorel.unit X (u, y)
    rw [hcomp]
    exact bagMap_id b
  strength_assoc X Y Z := by
    apply StdBorel.hom_ext
    intro ⟨⟨x, y⟩, b⟩
    rw [StdBorel.comp_apply, StdBorel.comp_apply, StdBorel.comp_apply,
      StdBorel.prodAssoc_apply, StdBorel.prodMap_apply, StdBorel.id_apply]
    change bagMap (X.prodAssoc Y Z) (bagStrength ((x, y), b)) =
      bagStrength (x, bagStrength (y, b))
    simp only [bagStrength_eq_map, ← bagMap_comp]
    congr 1
    funext z
    exact StdBorel.prodAssoc_apply X Y Z ((x, y), z)
  strength_unit X Y := by
    apply StdBorel.hom_ext
    intro ⟨x, y⟩
    rw [StdBorel.comp_apply, StdBorel.prodMap_apply, StdBorel.id_apply]
    change bagStrength (x, bagUnit y) = bagUnit (x, y)
    simp only [bagStrength_eq_map, bagUnit_eq_singleton, bagMap_singleton]
  strength_mul X Y := by
    apply StdBorel.hom_ext
    intro ⟨x, bb⟩
    rw [StdBorel.comp_apply, StdBorel.comp_apply, StdBorel.comp_apply,
      StdBorel.prodMap_apply, StdBorel.id_apply]
    change bagStrength (x, bagJoin bb) =
      bagJoin (bagMap bagStrength (bagStrength (x, bb)))
    simp only [bagStrength_eq_map, bagMap_bagJoin, ← bagMap_comp]
    congr 2
    funext b
    simp [bagStrength_eq_map]

@[simp]
theorem bagMonad_obj (X : StdBorel.{u}) : bagMonad.obj X = X.bag := by
  rfl

@[simp]
theorem bagMonad_map_apply {X Y : StdBorel.{u}} (f : X ⟶ Y) (b : Bag X) :
    (bagMonad.map f) b = bagMap f b := by
  rfl

theorem bagMonad_η_apply (X : StdBorel.{u}) (x : X) :
    (bagMonad.η.app X) x = bagUnit x := by
  rfl

theorem bagMonad_μ_apply (X : StdBorel.{u}) (bb : Bag (Bag X)) :
    (bagMonad.μ.app X) bb = bagJoin bb := by
  rfl

@[simp]
theorem bagMonad_strength_apply (X Y : StdBorel.{u}) (p : X × Bag Y) :
    (bagMonad.strength X Y) p = bagStrength p := by
  rfl

@[simp]
theorem bagMonad_bind_apply {X Y : StdBorel.{u}} (f : X ⟶ bagMonad.obj Y) (b : bagMonad.obj X) :
    (bagMonad.bind f) b = bagBind f b := by
  rw [StrongMonad.bind_eq, StdBorel.comp_apply]
  exact (bagBind_eq_bagJoin_bagMap f b).symm

end Papers.arxiv_2112_14048
